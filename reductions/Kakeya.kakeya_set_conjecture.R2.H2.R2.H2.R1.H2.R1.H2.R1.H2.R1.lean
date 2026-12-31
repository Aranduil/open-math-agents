import OMAReductions.R_Kakeya_kakeya_set_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean 4.33.1 skeleton block R_A R: R5..R8)
-/

-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Energy.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Energy
open Matrix Set _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Green
open scoped MatrixOrder ComplexOrder
theorem continuous_integrableOn_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {S : Set E} (hb : Bornology.IsBounded S)
    {f : E → ℝ} (hf : Continuous f) : IntegrableOn f S := by
  have hk : IsCompact (closure S) := Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hb.closure
  exact (hf.continuousOn.integrableOn_compact hk).mono_set subset_closure
public def determinantMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)
public def determinantSegmentEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, u x * ∫ t in (0 : ℝ)..1,
    OAI.LinearAlgebra.Moore.mooreDet n (t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
      (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)
public def cofactorBackgroundMass {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : ℝ :=
  ∫ x in S, (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)
section HessianContinuity
open scoped Matrix.Norms.Elementwise
end HessianContinuity
end OAI.Analysis.PDE.Energy
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Square ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Set
open scoped MatrixOrder ComplexOrder
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Blocks ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet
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
public def normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  normalBlock (s • (1 : Matrix Unit Unit (Quaternion ℝ))) 0 0 D
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Schur ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet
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
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Energy.CurrentInequality ===
section
noncomputable section
namespace OAI.Analysis.PDE.Energy
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Energy
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.MatrixBounds ===
section
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Gradient ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CoerciveData ===
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Gradient ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end NormedSpace
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Normal ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LevelSet ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Green.Cutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def transitionSlope (t : ℝ) : ℝ := t * deriv Real.smoothTransition t
theorem transition_deriv_zero_left {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [he.deriv_eq, deriv_const]
theorem transition_deriv_zero_right {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]
theorem transitionSlope_zero_nonpos {t : ℝ} (ht : t ≤ 0) : transitionSlope t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [transitionSlope]
  · simp [transitionSlope, transition_deriv_zero_left ht]
theorem transitionSlope_zero_right {t : ℝ} (ht : 1 < t) : transitionSlope t = 0 := by
  simp [transitionSlope, transition_deriv_zero_right ht]
theorem continuous_transitionSlope : Continuous transitionSlope := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  exact continuous_id.mul hd
theorem exists_transitionSlope_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖transitionSlope t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image continuous_transitionSlope).isBounded.exists_norm_le
  have h0 : 0 ≤ C := by
    have h := hC _ (mem_image_of_mem transitionSlope (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    simpa [transitionSlope] using h
  refine ⟨C,h0,?_⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hC _ (mem_image_of_mem transitionSlope ht)
  · rcases not_and_or.mp ht with hleft | hright
    · rw [transitionSlope_zero_nonpos (le_of_lt (lt_of_not_ge hleft)), norm_zero]
      exact h0
    · rw [transitionSlope_zero_right (lt_of_not_ge hright), norm_zero]
      exact h0
public def boundaryCutoff (r : ℝ) (k : ℕ) : ℝ := Real.smoothTransition (-((k : ℝ) + 1) * r)
theorem boundaryCutoff_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : boundaryCutoff r k = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hr
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CutoffIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {S : Set E}
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.TangentialFlux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory Measure
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiff_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r) (k : ℕ) :
    ContDiff ℝ 1 (fun x ↦ boundaryCutoff (r x) k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul hr)
theorem fderiv_boundaryCutoff {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (k : ℕ) (x v : E) :
    fderiv ℝ (fun y ↦ boundaryCutoff (r y) k) x v =
      (-((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r x)) *
        fderiv ℝ r x v := by
  have hi := ((hr.differentiable (by norm_num)) x).hasFDerivAt.const_mul (-((k : ℝ) + 1))
  have ho := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    (-((k : ℝ) + 1) * r x)).hasDerivAt
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (ho.comp_hasFDerivAt x hi).fderiv
  simpa only [boundaryCutoff, Function.comp_def, _root_.smul_apply,
    smul_eq_mul, mul_assoc, mul_left_comm]
    using he
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.RegularBoundary ===
section
noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology NNReal
namespace OAI.Analysis.PDE.Green
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.BoxGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem integral_divergence_box_zero {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0 := by
  have hc : Continuous (fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i => fderiv ℝ (F i)) ∅ Set.countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable (by norm_num) x).hasFDerivAt)
    hc.integrableOn_Icc]
  apply Finset.sum_eq_zero
  intro i _
  rw [setIntegral_congr_fun measurableSet_Icc (hface i), sub_self]
theorem product_divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} [Fintype I] (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (x : E) :
    (∑ i, fderiv ℝ (fun y => φ y * F i y) x (d i)) =
      φ x * (∑ i, fderiv ℝ (F i) x (d i)) +
        ∑ i, fderiv ℝ φ x (d i) * F i x := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (φ * F i) x) (d i) = _
  rw [fderiv_mul (hφ.differentiable (by norm_num) x)
    ((hF i).differentiable (by norm_num) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
theorem integral_product_divergence_box {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      φ (i.insertNth (b i) y) * F i (i.insertNth (b i) y) =
        φ (i.insertNth (a i) y) * F i (i.insertNth (a i) y)) :
    (∫ x in Icc a b, φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      -(∫ x in Icc a b, ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) := by
  have hz := integral_divergence_box_zero a b hab (fun i y => φ y * F i y)
    (fun i => hφ.mul (hF i)) hface
  simp_rw [product_divergence (fun i => Pi.single i 1) F hF hφ] at hz
  have hleft : Continuous (fun x => φ x * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) :=
    hφ.continuous.mul (continuous_finsetSum _
      (fun i _ => continuous_directional (hF i) (Pi.single i 1)))
  have hright : Continuous (fun x => ∑ i, fderiv ℝ φ x (Pi.single i 1) * F i x) :=
    continuous_finsetSum _ (fun i _ =>
      (continuous_directional hφ (Pi.single i 1)).mul (hF i).continuous)
  rw [integral_add hleft.integrableOn_Icc hright.integrableOn_Icc] at hz
  linarith
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.SecondGreen ===
section
noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology
namespace OAI.Analysis.PDE.Green
section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
public def secondGreenFlux (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ)
    (i : I) (x : E) : ℝ := u x * realFlux d K v i x - v x * realFlux d K u i x
end Differential
section Boundary
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Fintype I]
end Boundary
section Integral
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)] [Fintype I]
end Integral
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.EuclideanCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1)) :
    EuclideanSpace ℝ ι ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + 1) => ℝ) c)
theorem measurePreserving_euclideanCoordinates {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) : MeasurePreserving (euclideanCoordinates c) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) c).comp
    (PiLp.volume_preserving_ofLp ι)
  simpa only [euclideanCoordinates] using! h
public def CompatibleCellFaces {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        r ((euclideanCoordinates c).symm (i.insertNth (a i) y)) ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) =
        F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      F (c.symm i) ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)
theorem isBounded_euclidean_cell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) :
    Bornology.IsBounded (euclideanCoordinates c ⁻¹' Icc a b) := by
  apply (isCompact_Icc.image (euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨euclideanCoordinates c x, hx, (euclideanCoordinates c).symm_apply_apply x⟩
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Hessian ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Normed
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Normal ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Green.SecondGreenQuaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.PencilBoundary ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Variation ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Green.PencilIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory Measure OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
section Fubini
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]
end Fubini
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellQuaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.TimeTest ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
public def timeProjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s where
  toFun x := WithLp.toLp 2 (fun p => x (0, p.2))
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl
public def timeProjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s :=
  (timeProjectionLinear n s).toContinuousLinearMap
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeakLaplacian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
public def spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  u x * ∫ t in (0 : ℝ)..1, OAI.LinearAlgebra.Moore.mooreDet n
    ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix Fin.succ Fin.succ)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellPencil ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
public def timeSpaceIndexEquiv (n s : ℕ) :
    (Fin 1 × Fin s) ⊕ (Fin n × Fin s) ≃ Fin (n + 1) × Fin s where
  toFun := Sum.elim (fun p => (0, p.2)) (fun p => (p.1.succ, p.2))
  invFun p := Fin.cases (Sum.inl (0, p.2)) (fun i => Sum.inr (i, p.2)) p.1
  left_inv p := by
    rcases p with ⟨i, α⟩ | ⟨i, α⟩
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    · rfl
  right_inv p := by
    rcases p with ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
public def timeSpaceEquiv (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ᵐ
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s :=
  (MeasurableEquiv.toLp 2 ((Fin (n + 1) × Fin s) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.toLp 2 ((Fin 1 × Fin s) → ℝ)).prodCongr
      (MeasurableEquiv.toLp 2 ((Fin n × Fin s) → ℝ)))
theorem measurePreserving_timeSpaceEquiv (n s : ℕ) :
    MeasurePreserving (timeSpaceEquiv n s) := by
  exact (((PiLp.volume_preserving_ofLp (Fin (n + 1) × Fin s)).trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm)).trans
    (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))).trans
    ((PiLp.volume_preserving_toLp (Fin 1 × Fin s)).prod
      (PiLp.volume_preserving_toLp (Fin n × Fin s)))
theorem timeSpaceEquiv_fst (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    (timeSpaceEquiv n s x).1 = timeProjection n s x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Fin.eq_zero i
  subst i
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (0, α)) = x (0, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
theorem timeSpaceEquiv_snd_apply (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin n) (α : Fin s) :
    (timeSpaceEquiv n s x).2 (i, α) = x (i.succ, α) := by
  change MeasurableEquiv.piCongrLeft (fun _ => ℝ) (timeSpaceIndexEquiv n s).symm
    (WithLp.ofLp x) ((timeSpaceIndexEquiv n s).symm (i.succ, α)) = x (i.succ, α)
  exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
public def spatialInjectionLinear (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun x := WithLp.toLp 2 (fun p => Fin.cases 0 (fun i => x (i, p.2)) p.1)
  map_add' x y := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c x := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
public def spatialInjection (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  (spatialInjectionLinear n s).toContinuousLinearMap
public def timeInjection (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s :=
  WithLp.toLp 2 (fun p => Fin.cases (z (0, p.2)) (fun _ => 0) p.1)
public def fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s := timeInjection n s z + spatialInjection n s y
theorem timeSpaceEquiv_symm_apply (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpaceEquiv n s).symm (z, y) = fiberEmbedding n s z y := by
  apply (timeSpaceEquiv n s).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [timeSpaceEquiv_fst]
    ext ⟨i, α⟩
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [timeProjection, timeProjectionLinear, fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]
  · ext ⟨i, α⟩
    rw [timeSpaceEquiv_snd_apply]
    simp [fiberEmbedding, timeInjection,
      spatialInjection, spatialInjectionLinear]
theorem timeProjection_fiberEmbedding (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) : timeProjection n s (fiberEmbedding n s z y) = z := by
  rw [← timeSpaceEquiv_fst, ← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]
theorem continuous_fiberEmbedding (n s : ℕ) :
    Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s => fiberEmbedding n s p.1 p.2) := by
  have ht : Continuous (timeInjection n s) := by
    unfold timeInjection
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) × Fin s => ℝ)).comp
    apply continuous_pi
    intro p
    refine Fin.cases ?_ (fun i => ?_) p.1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 1 × Fin s => ℝ) (0, p.2)
    · exact continuous_const
  exact (ht.comp continuous_fst).add ((spatialInjection n s).continuous.comp continuous_snd)
theorem integral_fiberEmbedding {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : Integrable f) :
    (∫ x, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
      f (fiberEmbedding n s z y) := by
  have hmp := (measurePreserving_timeSpaceEquiv n s).symm
  have hi : Integrable (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      f ((timeSpaceEquiv n s).symm p)) := hmp.integrable_comp_of_integrable hf
  calc
    _ = ∫ p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s, f ((timeSpaceEquiv n s).symm p) :=
      (hmp.integral_comp (timeSpaceEquiv n s).symm.measurableEmbedding f).symm
    _ = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ∫ y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s,
        f ((timeSpaceEquiv n s).symm (z, y)) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod _ hi
    _ = _ := by simp only [timeSpaceEquiv_symm_apply]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
public def fiberDeterminantEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in {y | r (fiberEmbedding n s z y) < 0},
    spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)
public def fiberDeterminantDifference {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in {y | r (fiberEmbedding n s z y) < 0},
    OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => B x + u x) (fiberEmbedding n s z y)) -
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B (fiberEmbedding n s z y))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellFiber ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem integral_set_fibers {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hf : IntegrableOn f S) :
    (∫ x in S, f x) = ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s,
      ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [← integral_indicator hS,
    integral_fiberEmbedding ((integrable_indicator_iff hS).2 hf)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hz : Continuous (fun y => fiberEmbedding n s z y) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  rw [← integral_indicator (hS.preimage hz.measurable)]
  apply integral_congr_ae
  filter_upwards [] with y
  rfl
theorem integral_set_time_weight {n s : ℕ} {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hS : MeasurableSet S) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (ρ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ)
    (hf : IntegrableOn (fun x => ρ (timeProjection n s x) * f x) S) :
    (∫ x in S, ρ (timeProjection n s x) * f x) =
      ∫ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, ρ z *
        ∫ y in (fiberEmbedding n s z) ⁻¹' S, f (fiberEmbedding n s z y) := by
  rw [integral_set_fibers hS hf]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [timeProjection_fiberEmbedding]
  rw [integral_const_mul]
public def setFiberDeterminantEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)
public def setFiberDeterminantDifference {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S,
    OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => B x + u x) (fiberEmbedding n s z y)) -
      OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B (fiberEmbedding n s z y))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CombinedDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
public def combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) : ℝ :=
  -u x * (A x 0 0).re + lam⁻¹ * spatialPencilEnergyDensity e B u x
public def setFiberCombinedEnergy {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s))
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) : ℝ :=
  ∫ y in (fiberEmbedding n s z) ⁻¹' S, combinedEnergyDensity e lam A B u (fiberEmbedding n s z y)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ParametricIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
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
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ParametricSet ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory
open scoped ContDiff Topology
universe u
variable {E A F : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.DensitySmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Height ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def imaginaryTime {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (z none - z (some none)) / (Real.sqrt 2 : ℂ)
theorem fiberDenominator_mul_height {d : ℕ} (z : Index d → ℂ) :
    fiberDenominator (ratio z) * z none = z none - z (some none) + phi z := by
  by_cases hY : z none = 0
  · simp [fiberDenominator, fiberQuadratic, ratio, phi, hY]
  · simp only [fiberDenominator, fiberQuadratic, ratio, phi]
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div]
    field_simp
    ring
theorem fiber_phase_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) : ‖phi z‖ ≤ a / 10 := by
  have hf := fiberMap_coordinate_norm_le_one (1 / 10) a z hr none
  have hf' : 10 * ‖phi z‖ / a ≤ 1 := by
    simpa [fiberMap, norm_div, norm_mul, abs_of_pos ha] using hf
  have := (div_le_iff₀ ha).mp hf'
  linarith
theorem fiberDenominator_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberDenominator (ratio z)‖ ≤ 201 / 200 := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖fiberQuadratic (ratio z) / 2‖ := norm_add_le _ _
    _ ≤ _ := by simp only [norm_one, norm_div]; norm_num; linarith
theorem fiber_time_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none - z (some none)‖ ≤ (201 / 200) * ‖z none‖ + a / 10 := by
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    rw [fiberDenominator_mul_height]
    ring
  rw [he]
  calc
    _ ≤ ‖fiberDenominator (ratio z) * z none‖ + ‖phi z‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (fiberDenominator_norm_le a z hr)
        (norm_nonneg _)) (fiber_phase_norm_le a ha z hr)
theorem fiber_height_lower_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : (6 / 5) * a ≤ ‖z none - z (some none)‖) : a ≤ ‖z none‖ := by
  have hu := fiber_time_norm_le a ha z hr
  nlinarith [norm_nonneg (z none)]
theorem fiber_height_ge_scale {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : a ≤ ‖z none‖ := by
  apply fiber_height_lower_of_null_time a ha z hr
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs' : (6 / 5 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht' : a ≤ ‖z none - z (some none)‖ / Real.sqrt 2 := by
    simpa [imaginaryTime, norm_div, abs_of_pos hs] using ht
  have hmul := (le_div_iff₀ hs).mp ht'
  nlinarith [mul_le_mul_of_nonneg_right hs' ha.le]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.TimeBounds ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
theorem fiberDenominator_norm_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    (199 / 200 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hd : ‖(1 : ℂ) - fiberDenominator (ratio z)‖ ≤ (1 / 200 : ℝ) := by
    have he : (1 : ℂ) - fiberDenominator (ratio z) = - (fiberQuadratic (ratio z) / 2) := by
      unfold fiberDenominator
      ring
    rw [he, norm_neg, norm_div]
    norm_num
    linarith
  have hn := norm_sub_norm_le (1 : ℂ) (fiberDenominator (ratio z))
  norm_num at hn
  linarith
theorem fiber_height_upper_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖z none - z (some none)‖) :
    ‖z none‖ ≤ 2 * ‖z none - z (some none)‖ := by
  have he := congrArg norm (fiberDenominator_mul_height z)
  rw [norm_mul] at he
  have hb := norm_add_le (z none - z (some none)) (phi z)
  rw [← he] at hb
  have hl := mul_le_mul_of_nonneg_right (fiberDenominator_norm_lower a z hr) (norm_nonneg (z none))
  have hf := fiber_phase_norm_le a ha z hr
  nlinarith [norm_nonneg (z none - z (some none))]
theorem imaginaryTime_norm {d : ℕ} (z : Index d → ℂ) :
    ‖z none - z (some none)‖ = ‖imaginaryTime z‖ * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [imaginaryTime, abs_of_nonneg (Real.sqrt_nonneg _), hs]
theorem fiber_height_le_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hs₁ : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hs₂ : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have ht' : a ≤ ‖z none - z (some none)‖ := by
    rw [imaginaryTime_norm]
    exact ht.trans (le_mul_of_one_le_right (norm_nonneg _) hs₁)
  have hy := fiber_height_upper_of_null_time a ha z hr ht'
  rw [imaginaryTime_norm] at hy
  nlinarith [mul_le_mul_of_nonneg_left hs₂ (norm_nonneg (imaginaryTime z))]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Transverse ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def radialHeight {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (phi z - z none * fiberQuadratic (ratio z)) / fiberDenominator (ratio z)
public def fiberRadialField {d : ℕ} (z : Index d → ℂ) : Index d → ℂ
  | none => radialHeight z
  | some none => radialHeight z
  | some (some i) => ratio z i * (z none + radialHeight z)
theorem ratioRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Fin d) :
    ∑ b, ratioRow z i b * fiberRadialField z b = ratio z i := by
  simp [ratioRow, fiberRadialField, Fintype.sum_option]
  field_simp
  ring
theorem phaseRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hD : fiberDenominator (ratio z) ≠ 0) :
    ∑ b, phaseRow (ratio z) b * fiberRadialField z b = phi z := by
  simp only [Fintype.sum_option, phaseRow, fiberRadialField, one_mul]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change -(fiberQuadratic (ratio z)) / 2 * radialHeight z +
    (radialHeight z + fiberQuadratic (ratio z) * (z none + radialHeight z)) = _
  unfold radialHeight
  have he : fiberDenominator (ratio z) = 1 + fiberQuadratic (ratio z) / 2 := rfl
  rw [he] at hD ⊢
  have h₂ : 2 + fiberQuadratic (ratio z) ≠ 0 := by
    intro h
    apply hD
    linear_combination h / 2
  field_simp [h₂]
  ring
theorem fiberJacobian_fiberRadialField {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fiberJacobian w a z *ᵥ fiberRadialField z = fiberMap w a z := by
  funext i
  cases i with
  | none =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      phaseRow_fiberRadialField z hD, fiberMap]
    ring
  | some i =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      ratioRow_fiberRadialField z hY i, fiberMap]
    ring
theorem fderiv_fiberDefining_radial {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberDefining w a) z (fiberRadialField z) = 2 * (fiberDefining w a z + 1) := by
  have hf (i : Option (Fin d)) :=
    (contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)
  have hd (i : Option (Fin d)) :
      fderiv ℝ (fun q => ‖fiberMap w a q i‖ ^ 2) z (fiberRadialField z) =
        2 * ‖fiberMap w a z i‖ ^ 2 := by
    rw [(hf i |>.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul]
    change inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) +
      inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) = _
    rw [fderiv_fiberMap w a z _ hY i, congrFun (fiberJacobian_fiberRadialField w a z hY hD) i]
    simp [] ; ring
  unfold fiberDefining
  rw [fderiv_sub_const, fderiv_fun_sum]
  · simp only [sum_apply, hd, ← Finset.mul_sum]
    ring
  · intro i _
    exact ((hf i).restrictScalars ℝ).norm_sq ℂ
theorem contDiffAt_radialHeight {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (radialHeight : (Index d → ℂ) → ℂ) z := by
  have hQ : ContDiffAt ℝ ⊤ (fun q => fiberQuadratic (ratio q)) z := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_ratio z hY i).mul (contDiffAt_ratio z hY i)
  have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
  have hDf : ContDiffAt ℝ ⊤ (fun q => fiberDenominator (ratio q)) z := by
    exact contDiffAt_const.add (hQ.div_const 2)
  have hN : ContDiffAt ℝ ⊤ (fun q => phi q - q none * fiberQuadratic (ratio q)) z :=
    (contDiffAt_phi_real z hY).sub (hYf.mul hQ)
  simpa only [radialHeight, div_eq_mul_inv, Pi.inv_apply] using! hN.mul (hDf.inv hD)
theorem contDiffAt_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none => exact contDiffAt_radialHeight z hY hD
  | some i =>
    cases i with
    | none => exact contDiffAt_radialHeight z hY hD
    | some i =>
      have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
      exact (contDiffAt_ratio z hY i).mul (hYf.add (contDiffAt_radialHeight z hY hD))
theorem radialHeight_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖radialHeight z‖ ≤ ‖z none‖ := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hD := fiberDenominator_norm_lower a z hr
  have hDpos : 0 < ‖fiberDenominator (ratio z)‖ := by linarith
  unfold radialHeight
  rw [norm_div, div_le_iff₀ hDpos]
  calc
    ‖phi z - z none * fiberQuadratic (ratio z)‖ ≤
        ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ := by
      simpa only [norm_mul] using norm_sub_le (phi z) (z none * fiberQuadratic (ratio z))
    _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 :=
      add_le_add hP (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ ≤ ‖z none‖ * ‖fiberDenominator (ratio z)‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hD (norm_nonneg (z none))]
theorem fiberRadialField_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberRadialField z‖ ≤ 2 * ‖z none‖ := by
  have hH := radialHeight_norm_le a z ha hay hr
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖z none‖)).mpr
  intro i
  cases i with
  | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
  | some i =>
    cases i with
    | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
    | some i =>
      change ‖ratio z i * (z none + radialHeight z)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ 1 * (‖z none‖ + ‖radialHeight z‖) :=
          mul_le_mul (fiber_ratio_coordinate_le_one a z hr i) (norm_add_le _ _)
            (norm_nonneg _) (by norm_num)
        _ ≤ _ := by linarith
theorem fiberRadialField_norm_le_on_time_strip {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) (ht' : ‖imaginaryTime z‖ ≤ 4) :
    ‖fiberRadialField z‖ ≤ 24 := by
  have hb := fiberRadialField_norm_le a z ha (fiber_height_ge_scale a ha z hr ht) hr
  have hy := fiber_height_le_time a ha z hr ht
  linarith
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.RadialBounds ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
theorem ratio_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    ratio (c • z) = ratio z := by
  funext i
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp [ratio, Complex.real_smul, mul_div_mul_left _ _ hc']
theorem phi_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    phi (c • z) = c • phi z := by
  have h := fiberDenominator_mul_height (c • z)
  rw [ratio_smul_real c hc z] at h
  have h' := fiberDenominator_mul_height z
  simp only [Pi.smul_apply, Complex.real_smul] at h ⊢
  linear_combination -h + (c : ℂ) * h'
theorem radialHeight_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    radialHeight (c • z) = c • radialHeight z := by
  unfold radialHeight
  rw [ratio_smul_real c hc z, phi_smul_real c hc z]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring
theorem fiberRadialField_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    fiberRadialField (c • z) = c • fiberRadialField z := by
  funext i
  cases i with
  | none => exact radialHeight_smul_real c hc z
  | some i =>
    cases i with
    | none => exact radialHeight_smul_real c hc z
    | some i =>
      simp only [fiberRadialField, ratio_smul_real c hc z,
        radialHeight_smul_real c hc z, Pi.smul_apply, Complex.real_smul]
      ring
theorem homogeneous_one_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : ℝ) (hc : c ≠ 0) (x : E)
    (hhom : ∀ q, f (c • q) = c • f q)
    (hf : DifferentiableAt ℝ f x) (hfc : DifferentiableAt ℝ f (c • x)) :
    fderiv ℝ f (c • x) = fderiv ℝ f x := by
  have hl := hfc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hr : HasFDerivAt (fun q => f (c • q)) (c • fderiv ℝ f x) x := by
    simpa only [hhom, Pi.smul_def] using! hf.hasFDerivAt.const_smul c
  have he := hl.unique hr
  ext v
  have hev := congrArg (fun L : E →L[ℝ] F => L v) he
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hev
  have := congrArg (fun w : F => c⁻¹ • w) hev
  simpa only [inv_smul_smul₀ hc] using this
theorem fiberRadialField_fderiv_smul {d : ℕ} (c : ℝ) (hc : c ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) (c • z) =
      fderiv ℝ fiberRadialField z := by
  apply homogeneous_one_fderiv _ c hc z (fiberRadialField_smul_real c hc)
  · exact (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
  · apply (contDiffAt_fiberRadialField (c • z) _ _).differentiableAt (by norm_num)
    · intro hz
      have hh := congrArg norm hz
      simp only [Pi.smul_apply, norm_smul, norm_zero] at hh
      exact (mul_ne_zero (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hY)) hh
    · simpa only [ratio_smul_real c hc z] using hD
theorem fiber_norm_eq_height {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z‖ = ‖z none‖ := by
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (ha.trans_le hay))
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hS : z (some none) = phi z - z none * fiberQuadratic (ratio z) / 2 := by
    have h := fiberDenominator_mul_height z
    unfold fiberDenominator at h
    linear_combination h
  apply le_antisymm _ (norm_le_pi_norm z none)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  cases i with
  | none => exact le_rfl
  | some i =>
    cases i with
    | none =>
      rw [hS]
      calc
        _ ≤ ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ / 2 := by
          convert norm_sub_le (phi z) (z none * fiberQuadratic (ratio z) / 2) using 1 ;
            simp []
        _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 / 2 := by
          gcongr
        _ ≤ ‖z none‖ := by nlinarith [norm_nonneg (z none)]
    | some i =>
      have he : z (some (some i)) = ratio z i * z none := by simp [ratio, hY]
      rw [he, norm_mul]
      exact (mul_le_mul_of_nonneg_right (fiber_ratio_coordinate_le_one a z hr i)
        (norm_nonneg _)).trans_eq (one_mul _)
public def normalizedRadialSet (d : ℕ) : Set (Index d → ℂ) :=
  {z | ‖z‖ ≤ 1 ∧ ‖z none‖ = 1 ∧ (∑ i : Fin d, ‖z (some (some i))‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}
theorem isCompact_normalizedRadialSet (d : ℕ) : IsCompact (normalizedRadialSet d) := by
  have hp : Continuous (fun z : Index d → ℂ => ∑ i : Fin d, ‖z (some (some i))‖ ^ 2) := by fun_prop
  have hc : IsClosed (normalizedRadialSet d) := by
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    exact (isClosed_eq (continuous_apply none |>.norm) continuous_const).inter
      (isClosed_le hp continuous_const)
  apply (isCompact_closedBall (0 : Index d → ℂ) 1).of_isClosed_subset hc
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
theorem normalizedRadialSet_domain {d : ℕ} {z : Index d → ℂ}
    (hz : z ∈ normalizedRadialSet d) : z none ≠ 0 ∧ fiberDenominator (ratio z) ≠ 0 := by
  have hY : z none ≠ 0 := by
    intro h
    have := hz.2.1
    simp [h] at this
  refine ⟨hY, fiberDenominator_ne_zero _ ?_⟩
  have hs : (∑ i : Fin d, ‖ratio z i‖ ^ 2) = ∑ i : Fin d, ‖z (some (some i))‖ ^ 2 := by
    simp [ratio, hz.2.1]
  rw [hs]
  exact lt_of_le_of_lt hz.2.2 (by norm_num)
theorem normalize_mem_radialSet {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none‖⁻¹ • z ∈ normalizedRadialSet d := by
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hc : ‖z none‖⁻¹ ≠ 0 := inv_ne_zero hy.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [norm_smul, fiber_norm_eq_height a z ha hay hr, hy.ne']
  · simp [Pi.smul_apply, hy.ne']
  · have hb := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
    have hi (i : Fin d) : ‖(‖z none‖⁻¹ • z) (some (some i))‖ = ‖ratio z i‖ := by
      simp [Pi.smul_apply, ratio, div_eq_mul_inv, mul_comm]
    simpa only [hi] using hb
theorem fiberRadialField_fderiv_uniform_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : Index d → ℂ),
      0 < a → a ≤ ‖z none‖ → fiberDefining (1 / 10) a z ≤ 0 →
      ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖ ≤ C := by
  have hcont : ContinuousOn
      (fun z => ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖)
      (normalizedRadialSet d) := by
    intro z hz
    obtain ⟨hY, hD⟩ := normalizedRadialSet_domain hz
    exact ((contDiffAt_fiberRadialField z hY hD).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_normalizedRadialSet d).exists_bound_of_continuousOn hcont
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro a z ha hay hr
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hY := norm_ne_zero_iff.mp hy.ne'
  have hz := normalize_mem_radialSet a z ha hay hr
  have hb := hB _ hz
  rw [fiberRadialField_fderiv_smul _ (inv_ne_zero hy.ne') z hY
    (fiberDenominator_ne_zero_on_fiber a z hr)] at hb
  exact (le_abs_self _).trans (hb.trans (by linarith [le_abs_self B]))
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Fiber ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
public def physicalLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℝ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)
public def physicalProjection (d : ℕ) : (Index d → ℂ) →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => Real.sqrt 2 • ContinuousLinearMap.proj none
    | some i => ContinuousLinearMap.proj (some (some i))
public def physicalTimeOffset {d : ℕ} (τ : ℂ) : Index d → ℂ
  | none => (Real.sqrt 2)⁻¹ • τ
  | some none => -(Real.sqrt 2)⁻¹ • τ
  | some (some _) => 0
public def physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Index d → ℂ :=
  physicalLift d q + physicalTimeOffset τ
public def physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) : ℝ :=
  fiberDefining w a (physicalEmbedding τ q)
public def physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Option (Fin d) → ℂ :=
  physicalProjection d (fiberRadialField (physicalEmbedding τ q))
theorem imaginaryTime_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    imaginaryTime (physicalEmbedding τ q) = τ := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [imaginaryTime, physicalEmbedding, physicalLift, physicalTimeOffset,
    ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg]
  field_simp
  linear_combination -τ * hs
theorem hasFDerivAt_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    HasFDerivAt (physicalEmbedding τ) (physicalLift d) q :=
  (physicalLift d).hasFDerivAt.add_const _
theorem contDiff_physicalEmbedding {d : ℕ} (τ : ℂ) :
    ContDiff ℝ ⊤ (physicalEmbedding (d := d) τ) :=
  (physicalLift d).contDiff.add contDiff_const
theorem physicalLift_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    physicalLift d (physicalRadialField τ q) = fiberRadialField (physicalEmbedding τ q) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  funext b
  cases b with
  | none => simp [physicalLift, physicalProjection, physicalRadialField, hs]
  | some b =>
    cases b with
    | none => simp [physicalLift, physicalProjection, physicalRadialField, fiberRadialField, hs]
    | some i => rfl
theorem fderiv_physicalFiberDefining_radial {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    fderiv ℝ (physicalFiberDefining w a τ) q (physicalRadialField τ q) =
      2 * (physicalFiberDefining w a τ q + 1) := by
  have hr := (contDiffAt_fiberDefining w a (physicalEmbedding τ q) hY).differentiableAt (by norm_num)
  have he := hasFDerivAt_physicalEmbedding τ q
  have hh := hr.hasFDerivAt.comp q he
  rw [show physicalFiberDefining w a τ = fiberDefining w a ∘ physicalEmbedding τ from rfl,
    hh.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, physicalLift_physicalRadialField,
    Function.comp_apply] using fderiv_fiberDefining_radial w a (physicalEmbedding τ q) hY hD
theorem physical_radial_transverse_coefficient {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q (physicalRadialField τ q) +
      (physicalFiberDefining (1 / 10) a τ q) ^ 2 := by
  rw [fderiv_physicalFiberDefining_radial _ _ _ _ hY
    (fiberDenominator_ne_zero_on_fiber _ _ hr)]
  nlinarith [sq_nonneg (physicalFiberDefining (1 / 10) a τ q + 1)]
theorem contDiffAt_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalRadialField τ) q :=
  (physicalProjection d).contDiff.contDiffAt.comp q
    ((contDiffAt_fiberRadialField _ hY hD).comp q (contDiff_physicalEmbedding τ).contDiffAt)
theorem contDiffAt_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalFiberDefining w a τ) q :=
  (contDiffAt_fiberDefining w a _ hY).comp q (contDiff_physicalEmbedding τ).contDiffAt
theorem physicalFiberDefining_ge_neg_one {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) : -1 ≤ physicalFiberDefining w a τ q := by
  have : 0 ≤ ∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change -1 ≤ (∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2) - 1
  linarith
theorem physicalLift_norm_le (d : ℕ) : ‖physicalLift d‖ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp only [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  have h0 : ‖(Real.sqrt 2)⁻¹ • v none‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc
      _ ≤ 1 * ‖v none‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) (norm_nonneg _)
      _ ≤ ‖v‖ := by simpa only [one_mul] using norm_le_pi_norm v none
  cases b with
  | none => exact h0
  | some b =>
    cases b with
    | none => exact h0
    | some i => exact norm_le_pi_norm v (some i)
theorem physicalProjection_norm_le (d : ℕ) : ‖physicalProjection d‖ ≤ 2 := by
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    change ‖Real.sqrt 2 • v none‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs (norm_le_pi_norm v none) (norm_nonneg _) (by norm_num)
  | some i =>
    exact (norm_le_pi_norm v (some (some i))).trans (by nlinarith [norm_nonneg v])
theorem physicalRadialField_uniform_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ‖physicalRadialField τ q‖ ≤ 48 ∧ ‖fderiv ℝ (physicalRadialField τ) q‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := fiberRadialField_fderiv_uniform_bound d
  refine ⟨2 * B, by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  have hay : a ≤ ‖z none‖ := fiber_height_ge_scale a ha z hr (by simpa only [htime] using ht)
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hD := fiberDenominator_ne_zero_on_fiber a z hr
  have hnorm : ‖fiberRadialField z‖ ≤ 24 := fiberRadialField_norm_le_on_time_strip a z ha hr
    (by simpa only [htime] using ht) (by simpa only [htime] using ht')
  constructor
  · exact ((physicalProjection d).le_opNorm _).trans
      ((mul_le_mul (physicalProjection_norm_le d) hnorm (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  · have hv := (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
    have hh := (physicalProjection d).hasFDerivAt.comp q
      (hv.hasFDerivAt.comp q (hasFDerivAt_physicalEmbedding τ q))
    change ‖fderiv ℝ (physicalProjection d ∘ fiberRadialField ∘ physicalEmbedding τ) q‖ ≤ 2 * B
    rw [hh.fderiv]
    calc
      _ ≤ ‖physicalProjection d‖ * (‖fderiv ℝ fiberRadialField z‖ * ‖physicalLift d‖) :=
        ((physicalProjection d).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * (B * 1) := by
        gcongr
        · exact physicalProjection_norm_le d
        · exact hb a z ha hay hr
        · exact physicalLift_norm_le d
      _ = _ := by ring
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Compact ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
theorem fiber_collar_ratio_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (∑ i, ‖ratio z i‖ ^ 2) ≤ (1 / 50 : ℝ) := by
  rw [fiberDefining_formula] at hr
  have hp : 0 ≤ 100 * ‖phi z‖ ^ 2 / a ^ 2 := by positivity
  norm_num at hr
  linarith
theorem fiber_collar_phase_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (hr : fiberDefining (1 / 10) a z ≤ 1) : ‖phi z‖ ≤ a / 5 := by
  rw [fiberDefining_formula] at hr
  have hW : 0 ≤ (∑ i, ‖ratio z i‖ ^ 2) / (1 / 10 : ℝ) ^ 2 := by positivity
  have hp : 100 * ‖phi z‖ ^ 2 / a ^ 2 ≤ 2 := by linarith
  have hp' := (div_le_iff₀ (sq_pos_of_pos ha)).mp hp
  nlinarith [norm_nonneg (phi z)]
theorem fiber_collar_denominator_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ ∧
      ‖fiberDenominator (ratio z)‖ ≤ (101 / 100 : ℝ) := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_collar_ratio_bound a z hr)
  have hq : ‖fiberQuadratic (ratio z) / 2‖ ≤ (1 / 100 : ℝ) := by
    rw [norm_div]
    norm_num
    linarith
  have hu := norm_add_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  have hl := norm_sub_norm_le (1 : ℂ) (-(fiberQuadratic (ratio z) / 2))
  simp only [norm_one, norm_neg, sub_neg_eq_add] at hu hl
  change (99 / 100 : ℝ) ≤ ‖1 + fiberQuadratic (ratio z) / 2‖ ∧
    ‖1 + fiberQuadratic (ratio z) / 2‖ ≤ (101 / 100 : ℝ)
  constructor <;> linarith
theorem fiber_collar_height_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (ht : a ≤ ‖imaginaryTime z‖) (hr : fiberDefining (1 / 10) a z ≤ 1) :
    a ≤ ‖z none‖ ∧ ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hP := fiber_collar_phase_bound a z ha hr
  obtain ⟨hDl, hDu⟩ := fiber_collar_denominator_bounds a z hr
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    linear_combination -(fiberDenominator_mul_height z)
  have hT : ‖z none - z (some none)‖ ≤ ‖fiberDenominator (ratio z)‖ * ‖z none‖ + ‖phi z‖ := by
    rw [he]
    simpa only [norm_mul] using norm_sub_le (fiberDenominator (ratio z) * z none) (phi z)
  have hY : ‖fiberDenominator (ratio z)‖ * ‖z none‖ ≤ ‖z none - z (some none)‖ + ‖phi z‖ := by
    rw [← norm_mul, fiberDenominator_mul_height]
    exact norm_add_le _ _
  rw [imaginaryTime_norm] at hT hY
  have hsl : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hTlower := mul_le_mul_of_nonneg_left hsl (norm_nonneg (imaginaryTime z))
  have hTupper := mul_le_mul_of_nonneg_left hsu (norm_nonneg (imaginaryTime z))
  have hDlower := mul_le_mul_of_nonneg_right hDl (norm_nonneg (z none))
  have hDupper := mul_le_mul_of_nonneg_right hDu (norm_nonneg (z none))
  constructor <;> nlinarith
theorem physicalEmbedding_first {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Real.sqrt 2 • physicalEmbedding τ q none - τ = q none := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp [physicalEmbedding, physicalLift, physicalTimeOffset, smul_add, hs]
theorem physical_fiber_collar_norm_bound {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) : ‖q‖ ≤ 7 * ‖τ‖ := by
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  obtain ⟨hyl, hyu⟩ := fiber_collar_height_bounds a z ha (by simpa only [htime] using ht) hr
  rw [htime] at hyu
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hyl).ne'
  have hW := fiber_collar_ratio_bound a z hr
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    rw [← physicalEmbedding_first τ q]
    calc
      _ ≤ ‖Real.sqrt 2 • z none‖ + ‖τ‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z none‖ + ‖τ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
      _ ≤ _ := by linarith
  | some i =>
    have hi : ‖ratio z i‖ ^ 2 ≤ ∑ j, ‖ratio z j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖ratio z j‖) (Finset.mem_univ i)
    have hi' : ‖ratio z i‖ ≤ 1 := by nlinarith [norm_nonneg (ratio z i)]
    have he : q (some i) = ratio z i * z none := by
      calc
        q (some i) = z (some (some i)) := by
          simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]
        _ = ratio z i * z none := by simp [ratio, hY]
    rw [he, norm_mul]
    have hb := mul_le_mul_of_nonneg_right hi' (norm_nonneg (z none))
    nlinarith [norm_nonneg τ]
theorem isClosed_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsClosed {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  let S : Set (Option (Fin d) → ℂ) := {q | a ≤ ‖physicalEmbedding τ q none‖}
  have hS : IsClosed S := isClosed_le continuous_const
    (((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).norm)
  have hc : ContinuousOn (physicalFiberDefining (1 / 10) a τ) S := by
    intro q hq
    exact (contDiffAt_physicalFiberDefining (1 / 10) a τ q
      (norm_ne_zero_iff.mp (ha.trans_le hq).ne')).continuousAt.continuousWithinAt
  have he : {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} =
      {q ∈ S | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
    ext q
    constructor
    · intro hq
      refine ⟨?_, hq⟩
      exact (fiber_collar_height_bounds a (physicalEmbedding τ q) ha
        (by simpa only [imaginaryTime_physicalEmbedding] using ht) (hq.trans hb)).1
    · exact fun hq => hq.2
  rw [he]
  exact hS.isClosed_le hc continuousOn_const
theorem isCompact_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsCompact {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) (7 * ‖τ‖)).of_isClosed_subset
    (isClosed_physical_fiber_sublevel a τ ha ht b hb)
  intro q hq
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    physical_fiber_collar_norm_bound a τ q ha ht (hq.trans hb)
theorem physical_fiber_collar_separation {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (q : Option (Fin d) → ℂ)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) :
    a ≤ ‖physicalEmbedding τ q none‖ ∧
      (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ :=
  ⟨(fiber_collar_height_bounds a (physicalEmbedding τ q) ha
      (by simpa only [imaginaryTime_physicalEmbedding] using ht) hr).1,
    (fiber_collar_denominator_bounds a (physicalEmbedding τ q) hr).1⟩
public def physicalRegularDomain {d : ℕ} (τ : ℂ) : Set (Option (Fin d) → ℂ) :=
  {q | physicalEmbedding τ q none ≠ 0 ∧ fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0}
theorem isOpen_physicalRegularDomain {d : ℕ} (τ : ℂ) :
    IsOpen (physicalRegularDomain (d := d) τ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hY : ContinuousAt (fun p => physicalEmbedding τ p none) q :=
    ((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).continuousAt
  have hQ : ContinuousAt (fun z : Index d → ℂ => fiberDenominator (ratio z))
      (physicalEmbedding τ q) := by
    have hp : ContDiffAt ℝ ⊤ (fun z : Index d → ℂ => fiberQuadratic (ratio z))
        (physicalEmbedding τ q) := by
      apply ContDiffAt.sum
      intro i _
      exact (contDiffAt_ratio _ hq.1 i).mul (contDiffAt_ratio _ hq.1 i)
    exact (contDiffAt_const.add (hp.div_const 2)).continuousAt
  have hD := hQ.comp (contDiff_physicalEmbedding τ).continuous.continuousAt
  exact Filter.inter_mem (hY.eventually_ne hq.1) (hD.eventually_ne hq.2)
theorem physical_fiber_collar_subset_regular {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ 1} ⊆
      physicalRegularDomain τ := by
  intro q hq
  obtain ⟨hy, hd⟩ := physical_fiber_collar_separation a τ ha ht q hq
  exact ⟨norm_ne_zero_iff.mp (ha.trans_le hy).ne',
    norm_ne_zero_iff.mp (show 0 < ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ by linarith).ne'⟩
theorem contDiffOn_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalFiberDefining (d := d) w a τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalFiberDefining w a τ q hq.1).contDiffWithinAt
theorem contDiffOn_physicalRadialField {d : ℕ} (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalRadialField (d := d) τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalRadialField τ q hq.1 hq.2).contDiffWithinAt
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Symbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Coercivity ===
section
open Set Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def inversePrincipalSymbol {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (ξ : CoordinateSpace n s) : ℝ :=
  (quaternionForm C (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Coercivity ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion Set Metric
open scoped Matrix Matrix.Norms.Elementwise
public def admissibleRatios (d : ℕ) : Set (Fin d → ℂ) :=
  {W | (∑ i, ‖W i‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}
public def modelFiberPoint {d : ℕ} (W : Fin d → ℂ) : Index d → ℂ
  | none => 1
  | some none => 0
  | some (some i) => W i
public def baseFiberJacobian {d : ℕ} (W : Fin d → ℂ) : Matrix (Option (Fin d)) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  quaternionFiberJacobian 1 10 (modelFiberPoint W)
public def fiberSpatialLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q
  | none => v none
  | some none => v none
  | some (some i) => v (some i)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Rescale ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def fiberRowScale {d : ℕ} (a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (a : ℂ) / 10
  | some _ => z none / 10
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Fiber.Ellipticity ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def fiberSpatialForm {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : ℝ :=
  (star (fiberSpatialLift v) ⬝ᵥ
    (fiberHessian (1 / 10) a z *ᵥ fiberSpatialLift v)).re
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Hessian ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
public def physicalComplexLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℂ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)
public def physicalFiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ := fun i b => match b with
  | none => (Real.sqrt 2)⁻¹ • (fiberJacobian w a z i none + fiberJacobian w a z i (some none))
  | some j => fiberJacobian w a z i (some (some j))
public def physicalQuaternionJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := fun i b => complexK (physicalFiberJacobian w a z i b)
public def physicalFiberHessian {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := OAI.Analysis.Calculus.Quaternion.imaginaryHessian (physicalFiberDefining w a τ) q
public def physicalQuaternionScale {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q
  | none => (Real.sqrt 2)⁻¹ • v none
  | some i => v (some i)
public def physicalQuaternionLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q :=
  fiberSpatialLift (physicalQuaternionScale v)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Inverse ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
public def physicalFiberCoordinates {d : ℕ} (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => phi (physicalEmbedding τ q) / a
  | some i => ratio (physicalEmbedding τ q) i
public def inverseHeight {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℂ :=
  (Real.sqrt 2 • τ + a • u none) / fiberDenominator (fun i => u (some i))
public def physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => Real.sqrt 2 • inverseHeight a τ u - τ
  | some i => u (some i) * inverseHeight a τ u
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Jacobian ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open scoped Topology
public def physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℝ :=
  (fderiv ℝ (physicalFiberInverse a τ) u).det
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Parameters ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
public def fiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ)}
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Change ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
public def openFiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ)}
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.JacobianSmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.MovingFiberSmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff Topology
public def physicalParameterDomain (d : ℕ) (a : ℝ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | Real.sqrt 2 • p.1 + a • p.2 none ≠ 0 ∧
    OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i)) ≠ 0}
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Periodic ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise
public def periodicPhysicalFiberIntegral {E : Type} {d k : ℕ}
    (a : ℝ) (τ : E → ℂ)
    (f : (E × (Fin k → ℝ)) × (Option (Fin d) → ℂ) → ℝ) (z : E) : ℝ :=
  ∫ x in Icc (0 : Fin k → ℝ) 1,
    ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (τ z) q < 0}, f ((z, x), q)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ProductVolume ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory
open scoped ContDiff
public def complexRealCoordinates (ι : Type*) : (ι → ℂ) ≃ᵐ (ι × Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : ι => Complex.measurableEquivPi)).trans
    (MeasurableEquiv.curry ι (Fin 2) ℝ).symm
public def spatialRealComplexIndex (ι : Type*) : (ι ⊕ (ι × Fin 2)) ≃ (ι × Fin 3) where
  toFun := Sum.elim (fun i => (i, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; refine Fin.cases ?_ (fun j => ?_) j <;> rfl
public def spatialRealComplexEquiv (ι : Type*) :
    EuclideanSpace ℝ (ι × Fin 3) ≃ᵐ ((ι → ℝ) × (ι → ℂ)) :=
  (MeasurableEquiv.toLp 2 ((ι × Fin 3) → ℝ)).symm |>.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (spatialRealComplexIndex ι).symm) |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) |>.trans
    ((MeasurableEquiv.refl (ι → ℝ)).prodCongr (complexRealCoordinates ι).symm)
public def spatialRealComplexEmbedding (ι : Type*) (x : ι → ℝ) (q : ι → ℂ) :
    EuclideanSpace ℝ (ι × Fin 3) := (spatialRealComplexEquiv ι).symm (x, q)
theorem spatialRealComplexEmbedding_apply (ι : Type*) (x : ι → ℝ) (q : ι → ℂ)
    (i : ι) (j : Fin 3) :
    spatialRealComplexEmbedding ι x q (i, j) = ![x i, (q i).re, (q i).im] j := by
  fin_cases j <;> rfl
public def spatialRealComplexEmbeddingLinear (ι : Type*) [Fintype ι] :
    ((ι → ℝ) × (ι → ℂ)) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin 3) where
  toFun p := spatialRealComplexEmbedding ι p.1 p.2
  map_add' p q := by
    ext ⟨i, j⟩
    simp only [PiLp.add_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> rfl
  map_smul' c p := by
    ext ⟨i, j⟩
    simp only [PiLp.smul_apply, spatialRealComplexEmbedding_apply]
    fin_cases j <;> simp
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Fubini ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff
public def physicalSpatialEquiv (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  (spatialRealComplexEquiv (Fin (d + 1))).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finSuccEquiv d)))
public def physicalSpatialEmbedding (d : ℕ) (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 := (physicalSpatialEquiv d).symm (x, q)
theorem physicalSpatialEmbedding_eq (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialEmbedding d x q =
      spatialRealComplexEmbedding (Fin (d + 1)) x (fun i => q (finSuccEquiv d i)) := rfl
public def physicalSpatialFiber (d : ℕ) (a : ℝ) (τ : ℂ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :=
  (physicalSpatialEquiv d) ⁻¹'
    (Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ActualSmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise
public def energyTimeInjectionLinear (n s : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s where
  toFun := timeInjection n s
  map_add' x y := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]
  map_smul' c x := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [timeInjection]
public def energyComplexTime (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) : ℂ :=
  (z (0, 1) : ℂ) + Complex.I * (z (0, 2) : ℂ)
public def physicalEnergyCell (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {v | (timeSpaceEquiv (d + 1) 3 v).2 ∈
    physicalSpatialFiber d a (energyComplexTime (timeSpaceEquiv (d + 1) 3 v).1)}
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Periodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FluxEstimate ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def boxBoundaryNorm {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
  ∑ i, ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ‖F i (i.insertNth (b i) y)‖) +
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), ‖F i (i.insertNth (a i) y)‖)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.NormalCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def normalCutoffWeight (r : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * deriv Real.smoothTransition (-((k : ℝ) + 1) * r)
theorem normalCutoffWeight_nonneg (r : ℝ) (k : ℕ) : 0 ≤ normalCutoffWeight r k :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
theorem continuous_normalCutoffWeight (k : ℕ) : Continuous (fun r => normalCutoffWeight r k) :=
  continuous_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
    (by norm_num)).comp (continuous_const.mul continuous_id))
theorem normalCutoffWeight_mul (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r = -transitionSlope (-((k : ℝ) + 1) * r) := by
  unfold normalCutoffWeight transitionSlope
  ring
theorem normalCutoffWeight_square_bound {C : ℝ}
    (hC : ∀ t, ‖transitionSlope t‖ ≤ C) (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * r ^ 2 ≤ C * ‖r‖ := by
  calc
    _ = ‖normalCutoffWeight r k * r‖ * ‖r‖ := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (normalCutoffWeight_nonneg r k)]
      rw [mul_assoc, ← pow_two, sq_abs]
    _ = ‖transitionSlope (-((k : ℝ) + 1) * r)‖ * ‖r‖ := by
      rw [normalCutoffWeight_mul, norm_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg r)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.QuantitativeCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
public def boxVolume {m : ℕ} (a b : Fin m → ℝ) : ℝ := ∫ _x in Icc a b, (1 : ℝ)
public def boxBoundaryVolume {m : ℕ} (a b : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), (boxVolume (a ∘ i.succAbove) (b ∘ i.succAbove) +
    boxVolume (a ∘ i.succAbove) (b ∘ i.succAbove))
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.BoundaryBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.SmallFlux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
public def CompatibleBoxFaces {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (r : (Fin (m + 1) → ℝ) → ℝ)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r (i.insertNth (b i) y) = r (i.insertNth (a i) y) ∧
      F i (i.insertNth (b i) y) = F i (i.insertNth (a i) y)) ∨
    (0 ≤ r (i.insertNth (b i) y) ∧ 0 ≤ r (i.insertNth (a i) y)) ∨
    (F i (i.insertNth (b i) y) = 0 ∧ F i (i.insertNth (a i) y) = 0)
theorem cutoff_divergence_formula {m : ℕ} (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, boundaryCutoff (r x) k * ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) =
      ∫ x in Icc a b, normalCutoffWeight (r x) k *
        ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x := by
  have hg := integral_product_divergence_box a b hab F hF (contDiff_boundaryCutoff hr k) (by
    intro i y hy
    rcases hface i y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [boundaryCutoff_zero h1, boundaryCutoff_zero h2]
      simp
    · rw [h1, h2]
      simp)
  have hflux (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => boundaryCutoff (r y) k) x (Pi.single i 1) * F i x) =
        -(normalCutoffWeight (r x) k * ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) := by
    simp_rw [fderiv_boundaryCutoff hr]
    unfold normalCutoffWeight
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [hflux, integral_neg, neg_neg] using hg
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.InteriorCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
theorem transition_deriv_zero_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · have hm : IsLocalMin Real.smoothTransition 0 := by
      filter_upwards [] with x
      simpa only [Real.smoothTransition.zero_of_nonpos le_rfl] using Real.smoothTransition.nonneg x
    exact hm.deriv_eq_zero
  · exact transition_deriv_zero_left ht
theorem normalCutoffWeight_zero {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    normalCutoffWeight r k = 0 := by
  unfold normalCutoffWeight
  have ht : -((k : ℝ) + 1) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr
  rw [transition_deriv_zero_nonpos ht, mul_zero]
theorem normalCutoffWeight_integral_bound_on_sublevel {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r)
    {c C D R : ℝ} (hc : 0 < c) (hC : ∀ t, ‖transitionSlope t‖ ≤ C)
    (hD0 : 0 ≤ D) (hR0 : 0 ≤ R)
    (hmin : ∀ x ∈ Icc a b, r x < 0 →
      c ≤ (∑ i, fderiv ℝ r x (Pi.single i 1) * F i x) + r x ^ 2)
    (hD : ∀ x ∈ Icc a b, r x < 0 →
      ‖∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ D)
    (hR : ∀ x ∈ Icc a b, r x < 0 → ‖r x‖ ≤ R)
    (hface : CompatibleBoxFaces a b r F) (k : ℕ) :
    (∫ x in Icc a b, normalCutoffWeight (r x) k) ≤
      ((D + C * R) * boxVolume a b) / c := by
  let g := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hC0 : 0 ≤ C := (norm_nonneg (transitionSlope 0)).trans (hC 0)
  have hg : Continuous g := continuous_finsetSum _ (fun i _ =>
    (continuous_directional hr (Pi.single i 1)).mul (hF i).continuous)
  have hd : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr.continuous
  have hwg : Continuous (fun x => normalCutoffWeight (r x) k * g x) := hw.mul hg
  have hright : Continuous (fun x => normalCutoffWeight (r x) k * g x + C * R) :=
    hwg.add continuous_const
  have hmain : (∫ x in Icc a b, c * normalCutoffWeight (r x) k) ≤
      ∫ x in Icc a b, normalCutoffWeight (r x) k * g x + C * R := by
    apply setIntegral_mono_on (continuous_const.mul hw).integrableOn_Icc hright.integrableOn_Icc
      measurableSet_Icc
    intro x hx
    change c * normalCutoffWeight (r x) k ≤ normalCutoffWeight (r x) k * g x + C * R
    by_cases hneg : r x < 0
    · have hh := mul_le_mul_of_nonneg_left (hmin x hx hneg) (normalCutoffWeight_nonneg (r x) k)
      have hs := (normalCutoffWeight_square_bound hC (r x) k).trans
        (mul_le_mul_of_nonneg_left (hR x hx hneg) hC0)
      change normalCutoffWeight (r x) k * c ≤ normalCutoffWeight (r x) k * (g x + r x ^ 2) at hh
      nlinarith
    · rw [normalCutoffWeight_zero (le_of_not_gt hneg), mul_zero, zero_mul, zero_add]
      exact mul_nonneg hC0 hR0
  have hchi : Continuous (fun x => boundaryCutoff (r x) k) := (contDiff_boundaryCutoff hr k).continuous
  have hchiD : Continuous (fun x => boundaryCutoff (r x) k * divF x) := hchi.mul hd
  have hdiv : (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤ D * boxVolume a b := by
    change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) ≤
      D * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    apply setIntegral_mono_on hchiD.integrableOn_Icc continuous_const.integrableOn_Icc measurableSet_Icc
    intro x hx
    change boundaryCutoff (r x) k * divF x ≤ D * 1
    rw [mul_one]
    by_cases hneg : r x < 0
    · have hchi0 : 0 ≤ boundaryCutoff (r x) k := Real.smoothTransition.nonneg _
      have hchi1 : boundaryCutoff (r x) k ≤ 1 := Real.smoothTransition.le_one _
      have hnorm : ‖boundaryCutoff (r x) k * divF x‖ ≤ D := by
        rw [norm_mul, Real.norm_of_nonneg hchi0]
        calc
          _ ≤ boundaryCutoff (r x) k * D := mul_le_mul_of_nonneg_left (hD x hx hneg) hchi0
          _ ≤ 1 * D := mul_le_mul_of_nonneg_right hchi1 hD0
          _ = D := one_mul D
      exact (le_abs_self _).trans hnorm
    · rw [boundaryCutoff_zero (le_of_not_gt hneg), zero_mul]
      exact hD0
  have hconst : (∫ x in Icc a b, C * R) = C * R * boxVolume a b := by
    change _ = C * R * (∫ x in Icc a b, (1 : ℝ))
    rw [← integral_const_mul]
    simp only [mul_one]
  rw [integral_const_mul, integral_add hwg.integrableOn_Icc continuous_const.integrableOn_Icc,
    hconst] at hmain
  have hformula := cutoff_divergence_formula a b hab F hF hr hface k
  change (∫ x in Icc a b, boundaryCutoff (r x) k * divF x) =
    ∫ x in Icc a b, normalCutoffWeight (r x) k * g x at hformula
  rw [← hformula] at hmain
  apply (le_div_iff₀ hc).mpr
  nlinarith
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.LocalExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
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
theorem exists_global_sublevel_extension {U : Set E} (hU : IsOpen U)
    {r : E → ℝ} {k : ℕ∞} (hr : ContDiffOn ℝ k r U)
    {δ : ℝ} (hδ : 0 ≤ δ) (hK : IsCompact {x | r x ≤ δ})
    (hKU : {x | r x ≤ δ} ⊆ U) :
    ∃ R : E → ℝ, ContDiff ℝ k R ∧
      (∀ x, r x ≤ 0 → R =ᶠ[𝓝 x] r) ∧
      (∀ x, R x < 0 ↔ r x < 0) ∧ (∀ x, R x ≤ 0 ↔ r x ≤ 0) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ := exists_smooth_cutoff_near_compact hK hU hKU (k := k)
  let R : E → ℝ := fun x => χ x * (r x - 1) + 1
  have hR : ContDiff ℝ k R := by
    exact (contDiff_cutoff_smul hU hχ hχzero (hr.sub contDiffOn_const)).add contDiff_const
  have hsame (x : E) (hx : r x ≤ 0) : R =ᶠ[𝓝 x] r := by
    filter_upwards [hχone x (hx.trans hδ)] with y hy
    dsimp only [R]
    rw [hy]
    ring
  have hpos (x : E) (hx : 0 < r x) : 0 < R x := by
    have hχ0 := (hχrange x).1
    have hχ1 := (hχrange x).2
    dsimp only [R]
    by_cases hc : χ x = 1
    · simpa only [hc, one_mul, sub_add_cancel] using hx
    · have hlt : χ x < 1 := lt_of_le_of_ne hχ1 hc
      have hn := mul_nonneg hχ0 hx.le
      nlinarith
  refine ⟨R, hR, hsame, ?_, ?_⟩
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · have hp := hpos x (lt_of_not_ge hx)
      exact iff_of_false (not_lt.mpr hp.le) (not_lt.mpr (lt_of_not_ge hx).le)
  · intro x
    by_cases hx : r x ≤ 0
    · rw [(hsame x hx).eq_of_nhds]
    · exact iff_of_false (not_le.mpr (hpos x (lt_of_not_ge hx))) hx
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Extension ===
section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Green
open OAI.Analysis.Calculus.Current
theorem exists_physical_global_extensions {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  let K : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1}
  have hK : IsCompact K := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 1 le_rfl
  have hU := OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain (d := d) τ
  have hKU : K ⊆ OAI.Analysis.Calculus.Current.physicalRegularDomain τ := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
  obtain ⟨R, hR, hReq, hRneg, hRnonpos⟩ :=
    exists_global_sublevel_extension (k := (3 : ℕ∞)) hU
      ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).of_le (by norm_num))
      (show (0 : ℝ) ≤ 1 by norm_num) hK hKU
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    exists_smooth_cutoff_near_compact (k := (3 : ℕ∞)) hK hU hKU
  let V := fun q => χ q • OAI.Analysis.Calculus.Current.physicalRadialField (d := d) τ q
  have hV : ContDiff ℝ 3 V := contDiff_cutoff_smul hU hχ hχzero
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalRadialField (d := d) τ).of_le (by norm_num))
  refine ⟨R, V, hR, hV, ?_, hRneg, hRnonpos⟩
  intro q hq
  refine ⟨hReq q hq, ?_⟩
  have hqK : q ∈ K := hq.trans (by norm_num)
  filter_upwards [hχone q hqK] with p hp
  simp only [V, hp, one_smul]
theorem exists_physical_bounded_extensions (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) ∧
      (∀ q, R q ≤ 0 →
        1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
        ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28) := by
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.Calculus.Current.physicalRadialField_uniform_bounds d
  refine ⟨C, hC, ?_⟩
  intro a τ ha ht ht'
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos⟩ :=
    exists_physical_global_extensions (d := d) a τ ha ht
  refine ⟨R, V, hR, hV, heq, hneg, hnonpos, ?_⟩
  intro q hq
  have hq' := (hnonpos q).mp hq
  obtain ⟨heR, heV⟩ := heq q hq'
  have hRq := heR.eq_of_nhds
  have hVq := heV.eq_of_nhds
  have hdR : fderiv ℝ R q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) q := heR.fderiv_eq
  have hdV : fderiv ℝ V q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalRadialField τ) q := heV.fderiv_eq
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq'.trans (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdR, hRq, hVq]
    exact OAI.Analysis.Calculus.Current.physical_radial_transverse_coefficient a τ q hreg.1 hq'
  · rw [hdV]
    exact (hbound a τ q ha ht ht' hq').2
  · rw [hRq, Real.norm_eq_abs]
    exact abs_le.mpr ⟨OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ q,
      hq'.trans (by norm_num)⟩
  · have hb := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ q ha ht
      (hq'.trans (show (0 : ℝ) ≤ 1 by norm_num))
    linarith
end OAI.Analysis.PDE.Green
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
public def complexSpatialProjection (c : (ι × Fin 3) ≃ Fin N) :
    (Fin N → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 1))) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (c (i, 2)))
public def realSpatialLift (c : (ι × Fin 3) ≃ Fin N) :
    (ι → ℂ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if (c.symm j).2 = 1 then Complex.reCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else if (c.symm j).2 = 2 then Complex.imCLM.comp (ContinuousLinearMap.proj (c.symm j).1)
    else 0
omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_apply (c : (ι × Fin 3) ≃ Fin N) (x : Fin N → ℝ) (i : ι) :
    complexSpatialProjection c x i = (x (c (i, 1)) : ℂ) + Complex.I * x (c (i, 2)) := rfl
omit [Fintype ι] [DecidableEq ι] in
theorem complexSpatialProjection_realSpatialLift (c : (ι × Fin 3) ≃ Fin N) (v : ι → ℂ) :
    complexSpatialProjection c (realSpatialLift c v) = v := by
  ext i
  simp [complexSpatialProjection, realSpatialLift, Complex.ext_iff]
omit [DecidableEq ι] in
theorem complexSpatialProjection_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖complexSpatialProjection c‖ ≤ 2 := by
  apply (complexSpatialProjection c).opNorm_le_bound (by norm_num)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [complexSpatialProjection_apply]
  calc
    _ ≤ ‖(x (c (i, 1)) : ℂ)‖ + ‖Complex.I * x (c (i, 2))‖ := norm_add_le _ _
    _ = ‖x (c (i, 1))‖ + ‖x (c (i, 2))‖ := by simp
    _ ≤ 2 * ‖x‖ := by linarith [norm_le_pi_norm x (c (i, 1)), norm_le_pi_norm x (c (i, 2))]
omit [DecidableEq ι] in
theorem realSpatialLift_norm_le (c : (ι × Fin 3) ≃ Fin N) :
    ‖realSpatialLift c‖ ≤ 1 := by
  apply (realSpatialLift c).opNorm_le_bound (by norm_num)
  intro v
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  simp only [realSpatialLift, ContinuousLinearMap.pi_apply]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm v _)
  · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v _)
  · simp
theorem sum_coordinate_derivative (L : (Fin N → ℝ) →L[ℝ] ℝ) (v : Fin N → ℝ) :
    (∑ i, L (Pi.single i 1) * v i) = L v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i, L (v i • Pi.single i (1 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = L (∑ i, v i • Pi.single i (1 : ℝ)) := (map_sum L _ _).symm
    _ = L v := congrArg L hv
public def liftedSpatialField (c : (ι × Fin 3) ≃ Fin N) (V : (ι → ℂ) → (ι → ℂ)) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  fun x => realSpatialLift c (V (complexSpatialProjection c x))
omit [DecidableEq ι] in
theorem contDiff_liftedSpatialField (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} {k : WithTop ℕ∞} (hV : ContDiff ℝ k V) :
    ContDiff ℝ k (liftedSpatialField c V) :=
  (realSpatialLift c).contDiff.comp (hV.comp (complexSpatialProjection c).contDiff)
omit [DecidableEq ι] in
theorem liftedSpatialField_fderiv (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x)) :
    fderiv ℝ (liftedSpatialField c V) x = (realSpatialLift c).comp
      ((fderiv ℝ V (complexSpatialProjection c x)).comp (complexSpatialProjection c)) :=
  ((realSpatialLift c).hasFDerivAt.comp x
    (hV.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt)).fderiv
omit [DecidableEq ι] in
theorem liftedSpatialField_derivative_norm_le (c : (ι × Fin 3) ≃ Fin N)
    {V : (ι → ℂ) → (ι → ℂ)} (x : Fin N → ℝ)
    (hV : DifferentiableAt ℝ V (complexSpatialProjection c x))
    {C : ℝ} (hC : ‖fderiv ℝ V (complexSpatialProjection c x)‖ ≤ C) :
    ‖fderiv ℝ (liftedSpatialField c V) x‖ ≤ 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  rw [liftedSpatialField_fderiv c x hV]
  calc
    _ ≤ ‖realSpatialLift c‖ *
        (‖fderiv ℝ V (complexSpatialProjection c x)‖ * ‖complexSpatialProjection c‖) :=
      ((realSpatialLift c).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (C * 2) := by
      gcongr
      · exact realSpatialLift_norm_le c
      · exact complexSpatialProjection_norm_le c
    _ = 2 * C := by ring
omit [DecidableEq ι] in
theorem liftedSpatialField_transverse (c : (ι × Fin 3) ≃ Fin N)
    {R : (ι → ℂ) → ℝ} (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ)
    (hR : DifferentiableAt ℝ R (complexSpatialProjection c x)) :
    (∑ i, fderiv ℝ (R ∘ complexSpatialProjection c) x (Pi.single i 1) *
      liftedSpatialField c V x i) =
      fderiv ℝ R (complexSpatialProjection c x) (V (complexSpatialProjection c x)) := by
  rw [sum_coordinate_derivative,
    (hR.hasFDerivAt.comp x (complexSpatialProjection c).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, liftedSpatialField,
    complexSpatialProjection_realSpatialLift]
theorem vectorField_divergence_norm_le {W : (Fin N → ℝ) → (Fin N → ℝ)}
    {x : Fin N → ℝ} (hW : DifferentiableAt ℝ W x)
    {C : ℝ} (hC : ‖fderiv ℝ W x‖ ≤ C) :
    ‖∑ i, fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ ≤ (N : ℝ) * C := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fun y => W y i) x (Pi.single i 1)‖ :=
      norm_sum_le Finset.univ (fun i : Fin N =>
        (fderiv ℝ (fun y => W y i) x) (Pi.single i (1 : ℝ)))
    _ ≤ ∑ _i : Fin N, C := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x hW.hasFDerivAt
      change ‖fderiv ℝ ((ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ) ∘ W) x
        (Pi.single i 1)‖ ≤ C
      rw [hi.fderiv]
      change ‖(fderiv ℝ W x (Pi.single i 1)) i‖ ≤ C
      have hsingle : ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
        intro j
        by_cases hj : i = j <;> simp [hj]
      calc
        _ ≤ ‖fderiv ℝ W x (Pi.single i 1)‖ := norm_le_pi_norm _ _
        _ ≤ ‖fderiv ℝ W x‖ * ‖(Pi.single i (1 : ℝ) : Fin N → ℝ)‖ :=
          (fderiv ℝ W x).le_opNorm _
        _ ≤ ‖fderiv ℝ W x‖ * 1 := by
          exact mul_le_mul_of_nonneg_left hsingle (norm_nonneg _)
        _ ≤ C := by simpa only [mul_one] using hC
    _ = (N : ℝ) * C := by simp
omit [DecidableEq ι] in
theorem abs_coordinate_le_complexProjection_norm (c : (ι × Fin 3) ≃ Fin N)
    (x : Fin N → ℝ) (j : Fin N) (hj : (c.symm j).2 ≠ 0) :
    ‖x j‖ ≤ ‖complexSpatialProjection c x‖ := by
  rcases c.surjective j with ⟨⟨i, k⟩, rfl⟩
  simp only [Equiv.symm_apply_apply] at hj
  fin_cases k
  · exact False.elim (hj rfl)
  · have h := Complex.abs_re_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)
  · have h := Complex.abs_im_le_norm (complexSpatialProjection c x i)
    simp only [complexSpatialProjection_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add] at h
    exact h.trans (norm_le_pi_norm (complexSpatialProjection c x) i)
omit [Fintype ι] [DecidableEq ι] in
theorem liftedSpatialField_zero_real (c : (ι × Fin 3) ≃ Fin N)
    (V : (ι → ℂ) → (ι → ℂ)) (x : Fin N → ℝ) (j : Fin N)
    (hj : (c.symm j).2 = 0) : liftedSpatialField c V x j = 0 := by
  simp [liftedSpatialField, realSpatialLift, hj]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Cutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
public def physicalBoxLower (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 0 else -29
public def physicalBoxUpper (c : (ι × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).2 = 0 then 1 else 29
omit [Fintype ι] [DecidableEq ι] in
theorem physicalBoxLower_le_upper (c : (ι × Fin 3) ≃ Fin (m + 1)) :
    physicalBoxLower c ≤ physicalBoxUpper c := by
  intro j
  simp only [physicalBoxLower, physicalBoxUpper]
  split_ifs <;> norm_num
omit [DecidableEq ι] in
theorem physicalBox_compatible_faces (c : (ι × Fin 3) ≃ Fin (m + 1))
    (R : (ι → ℂ) → ℝ) (V : (ι → ℂ) → (ι → ℂ))
    (hbounded : ∀ q, R q ≤ 0 → ‖q‖ ≤ 28) :
    CompatibleBoxFaces (physicalBoxLower c) (physicalBoxUpper c)
      (R ∘ complexSpatialProjection c) (fun i x => liftedSpatialField c V x i) := by
  intro i y hy
  by_cases hi : (c.symm i).2 = 0
  · exact Or.inr (Or.inr ⟨liftedSpatialField_zero_real c V _ i hi,
      liftedSpatialField_zero_real c V _ i hi⟩)
  · apply Or.inr ∘ Or.inl
    constructor
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxUpper c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxUpper, if_neg hi, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxUpper, if_neg hi] at hb
      linarith
    · by_contra hn
      have hb := hbounded _ (le_of_lt (lt_of_not_ge hn))
      have hc := abs_coordinate_le_complexProjection_norm c
        (i.insertNth (physicalBoxLower c i) y) i hi
      simp only [Fin.insertNth_apply_same, physicalBoxLower, if_neg hi, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 29 by norm_num)] at hc
      simp only [physicalBoxLower, if_neg hi] at hb
      linarith
omit [DecidableEq ι] in
theorem physical_extension_cutoff_bound (c : (ι × Fin 3) ≃ Fin (m + 1))
    {R : (ι → ℂ) → ℝ} {V : (ι → ℂ) → (ι → ℂ)}
    (hR : ContDiff ℝ 3 R) (hV : ContDiff ℝ 3 V)
    {C S : ℝ} (hC : 0 ≤ C) (hS : ∀ t, ‖transitionSlope t‖ ≤ S)
    (hgeom : ∀ q, R q ≤ 0 →
      1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
      ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28)
    (k : ℕ) :
    (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
      normalCutoffWeight (R (complexSpatialProjection c x)) k) ≤
      ((m + 1 : ℝ) * (2 * C) + S) *
        boxVolume (physicalBoxLower c) (physicalBoxUpper c) := by
  have hW := contDiff_liftedSpatialField c hV
  have hR' : ContDiff ℝ 1 (R ∘ complexSpatialProjection c) :=
    (hR.of_le (by norm_num)).comp (complexSpatialProjection c).contDiff
  have hF : ∀ i, ContDiff ℝ 1 (fun x => liftedSpatialField c V x i) := fun i =>
    (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp
      (hW.of_le (by norm_num))
  have hbound := normalCutoffWeight_integral_bound_on_sublevel
    (physicalBoxLower c) (physicalBoxUpper c) (physicalBoxLower_le_upper c)
    (fun i x => liftedSpatialField c V x i) hF hR'
    (c := 1) (C := S) (D := (m + 1 : ℝ) * (2 * C)) (R := 1)
    (by norm_num) hS (by positivity) (by norm_num) ?_ ?_ ?_
    (physicalBox_compatible_faces c R V (fun q hq => (hgeom q hq).2.2.2)) k
  · simpa only [mul_one, div_one, Function.comp_apply] using hbound
  · intro x hx hneg
    rw [liftedSpatialField_transverse c V x (hR.differentiable (by norm_num) _)]
    exact (hgeom _ (le_of_lt hneg)).1
  · intro x hx hneg
    have hd := vectorField_divergence_norm_le (hW.differentiable (by norm_num) x)
      (liftedSpatialField_derivative_norm_le c x (hV.differentiable (by norm_num) _)
        (hgeom _ (le_of_lt hneg)).2.1)
    simpa only [Nat.cast_add, Nat.cast_one] using hd
  · intro x hx hneg
    exact (hgeom _ (le_of_lt hneg)).2.2.1
theorem exists_uniform_physical_cutoff_bound (d : ℕ)
    (c : (Option (Fin d) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (complexSpatialProjection c x)) k) ≤ M := by
  obtain ⟨C, hC, hCbound⟩ := exists_physical_bounded_extensions d
  obtain ⟨S, hS0, hS⟩ := exists_transitionSlope_bound
  let M := ((m + 1 : ℝ) * (2 * C) + S) * boxVolume (physicalBoxLower c) (physicalBoxUpper c)
  have hvol : 0 ≤ boxVolume (physicalBoxLower c) (physicalBoxUpper c) :=
    integral_nonneg (fun _ => by norm_num)
  refine ⟨M, mul_nonneg (by positivity) hvol, ?_⟩
  intro a τ ha ht ht' k
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos, hgeom⟩ := hCbound a τ ha ht ht'
  have hw (q : Option (Fin d) → ℂ) :
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q) k =
        normalCutoffWeight (R q) k := by
    by_cases hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0
    · rw [((heq q (le_of_lt hq)).1).eq_of_nhds]
    · rw [normalCutoffWeight_zero (le_of_not_gt hq), normalCutoffWeight_zero
        (le_of_not_gt (fun h => hq ((hneg q).mp h)))]
  calc
    _ = ∫ x in Icc (physicalBoxLower c) (physicalBoxUpper c),
        normalCutoffWeight (R (complexSpatialProjection c x)) k :=
      setIntegral_congr_fun measurableSet_Icc (fun x _ => hw _)
    _ ≤ M := physical_extension_cutoff_bound c hR hV hC.le hS hgeom k
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.CellGeometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff
public def physicalSpatialProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj ((finSuccEquiv d).symm i, 1)) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj ((finSuccEquiv d).symm i, 2))
theorem physicalSpatialProjection_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Option (Fin d)) :
    physicalSpatialProjection d y i =
      (y ((finSuccEquiv d).symm i, 1) : ℂ) +
        Complex.I * (y ((finSuccEquiv d).symm i, 2) : ℂ) := rfl
theorem physicalSpatialProjection_embedding (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    physicalSpatialProjection d (physicalSpatialEmbedding d x q) = q := by
  ext i
  simp [physicalSpatialProjection_apply, physicalSpatialEmbedding_eq,
    spatialRealComplexEmbedding_apply, Complex.ext_iff]
theorem physicalSpatialProjection_eq (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialProjection d y = (physicalSpatialEquiv d y).2 := by
  have h := physicalSpatialProjection_embedding d (physicalSpatialEquiv d y).1
    (physicalSpatialEquiv d y).2
  simpa only [physicalSpatialEmbedding, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply] using h
theorem physicalSpatialEquiv_fst (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (i : Fin (d + 1)) : (physicalSpatialEquiv d y).1 i = y (i, 0) := by
  have h : physicalSpatialEmbedding d (physicalSpatialEquiv d y).1
      (physicalSpatialEquiv d y).2 = y :=
    (physicalSpatialEquiv d).symm_apply_apply y
  have hi := congrArg (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 => z (i, 0)) h
  simpa only [physicalSpatialEmbedding_eq, spatialRealComplexEmbedding_apply,
    Matrix.cons_val_zero] using hi
public def physicalOptionCoordinates {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    (Option (Fin d) × Fin 3) ≃ Fin (m + 1) :=
  (Equiv.prodCongr (finSuccEquiv d).symm (Equiv.refl (Fin 3))).trans c
theorem physical_euclideanCoordinates_apply {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (j : Fin (m + 1)) :
    euclideanCoordinates c x j = x (c.symm j) := by
  obtain ⟨i, rfl⟩ := c.surjective j
  simp [euclideanCoordinates, ContinuousLinearEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
theorem complexSpatialProjection_euclidean {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    complexSpatialProjection (physicalOptionCoordinates c) (euclideanCoordinates c x) =
      physicalSpatialProjection d x := by
  ext i
  simp [complexSpatialProjection_apply, physicalSpatialProjection_apply,
    physicalOptionCoordinates, physical_euclideanCoordinates_apply]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.ParameterExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.JointExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter OAI.Analysis.Calculus.Current
open scoped Topology ContDiff
public def physicalJointSublevel {d : ℕ} (a : ℝ) (T : Set ℂ) :
    Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2 ≤ 0}
public def physicalJointRegularDomain (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2 none ≠ 0}
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.FullProjection ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology
public def fullPhysicalProjection (d : ℕ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 →L[ℝ] (ℂ × (Option (Fin d) → ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj ((0 : Fin (d + 2)), (1 : Fin 3))) +
    Complex.I • Complex.ofRealCLM.comp
      (EuclideanSpace.proj ((0 : Fin (d + 2)), (2 : Fin 3)))).prod
  (ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (1 : Fin 3))) +
      Complex.I • Complex.ofRealCLM.comp
        (EuclideanSpace.proj (((finSuccEquiv d).symm i).succ, (2 : Fin 3))))
theorem fullPhysicalProjection_fiber (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y) =
      (energyComplexTime z, physicalSpatialProjection d y) := by
  apply Prod.ext
  · change ((fiberEmbedding (d + 1) 3 z y (0, 1) : ℂ) +
        Complex.I * (fiberEmbedding (d + 1) 3 z y (0, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      energyComplexTime]
  · ext i
    change ((fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 1) : ℂ) +
      Complex.I * (fiberEmbedding (d + 1) 3 z y (((finSuccEquiv d).symm i).succ, 2) : ℂ)) = _
    simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear,
      physicalSpatialProjection_apply]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Matrix ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
public def physicalMatrix {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Background ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ContDiff
public def physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  ‖OAI.Analysis.Calculus.Current.phi (physicalToNullCurrentPoint d x).2‖ ^ 2
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.RankOne ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix
public def physicalVector {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) : Fin (d + 2) → Quaternion ℝ :=
  (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *ᵥ (v ∘ nullIndexEquiv d)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Vector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NullGradient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.BoundaryTransfer ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology Matrix.Norms.Elementwise
public def physicalFullDefining (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (fullPhysicalProjection d x).1 (fullPhysicalProjection d x).2
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Geometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Positivity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Time ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeCurrent ===
section
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ) :=
  rotatedCurrent (nullRotation d) (nullIndexedCurrent
    (fun q => latticeRegularizedCurrent R h a κ cR cI v q.1 q.2))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Periodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix
public def physicalSpatialTranslate {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm
    (fun p => if p.2 = 0 then Fin.cases 0 (fun j => -y (finSuccEquiv d j)) p.1 else 0)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Frequency ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
public def packetSpatialFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm
    (fun i => Option.casesOn i (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2)
      (fun j => κ * v j))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Phase ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
public def packetCycleFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (2 * Real.pi)⁻¹ • packetSpatialFrequency κ v
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FourierPeriodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianJets ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory FourierTransform Real
open scoped FourierTransform ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
public def standardGaussian (x : E) : ℂ := Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianScaling ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.InverseGaussian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
public def inverseStandardGaussian (x : F) : ℂ := Complex.exp ((Real.pi : ℂ) * ‖x‖ ^ 2)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactJets ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set
open scoped ContDiff
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Concentration
end
end


-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Concentration.GaussianFamily ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianPhase ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public abbrev TransverseSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)
public def gaussianFrequencyK {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (η none + ‖η‖) / Real.sqrt 2
public def transverseFrequency {d : ℕ} : OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj (some i)))
public def gaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  (gaussianFrequencyK η)⁻¹ • transverseFrequency η
public def gaussianPhaseMap {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  Real.sqrt (gaussianFrequencyK p.2 / (2 * Real.pi)) • (p.1 - gaussianVelocity p.2)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ScaledSymbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SymbolProduct ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.AngularCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public def radialAngularCutoff {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (scale : ℝ) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ρ η * χ (scale • gaussianVelocity η)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianPrefactor ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public def gaussianB0 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (1 + inner ℝ (gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2
public def gaussianB1 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (inner ℝ (Complex.I • gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2
public def gaussianB {d : ℕ} (j : Fin 2) (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  if j = 0 then gaussianB0 p else gaussianB1 p
public def gaussianForwardAmplitude {d : ℕ} (j : Fin 2)
    (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  (gaussianB j p * (gaussianFrequencyK p.2) ^ ((d : ℝ) / 2) : ℝ)
public def gaussianInverseAmplitude {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ((gaussianB0 p)⁻¹ * (gaussianFrequencyK p.2) ^ (-(d : ℝ) / 2) : ℝ)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ForwardSymbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public def gaussianForwardCore {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianForwardAmplitude j (W, η) * Complex.exp
      (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))
public def gaussianForwardSymbol {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) • gaussianForwardCore j ρ χ L W
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.TorusL2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory
open scoped ComplexConjugate ContDiff
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def torusFiniteWave {D : Type*} [Fintype D] (s : Finset (D → ℤ)) (a : (D → ℤ) → ℂ) :
    C(UnitAddTorus D, ℂ) := ∑ k ∈ s, a k • UnitAddTorus.mFourier k
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialL2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory Set
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) : C(UnitAddTorus D, ℂ) :=
  ∑ i, a i • UnitAddTorus.mFourier (m i)
public def spatialFromCoordinates {d : ℕ} (x : Option (Fin d) → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm x
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.FiniteFourier ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ComplexConjugate
local instance finiteFourierCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance finiteFourierCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance finiteFourierCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Smoothing ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Recovery ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff
public noncomputable def smoothedSquare {d : ℕ} (h : ℝ) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Smoothing ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Current ===
section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
public noncomputable def movingEmbedAddHom (e : ℂ) : ℂ →+ Quaternion ℝ where
  toFun := OAI.Analysis.Calculus.Current.movingEmbed e
  map_zero' := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi]
  map_add' c d := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi] <;> ring
public noncomputable def currentTimeFactor {d : ℕ} (W v : Fin d → ℂ) : ℂ :=
  (1 + (∑ i, W i * v i) / 2) / (Real.sqrt 2 : ℂ)
public noncomputable def currentTimeColumn {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → Quaternion ℝ) : Quaternion ℝ :=
  (Real.sqrt 2)⁻¹ • (OAI.Analysis.Calculus.Current.currentColumn W v a none - OAI.Analysis.Calculus.Current.currentColumn W v a (some none))
public noncomputable def currentModeScalar {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  (((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
    Real.exp (-κ * ‖z none‖ / 2 * OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v) : ℝ) : ℂ) *
    OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) x
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Periodized ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff
public noncomputable def spatialIntegerLattice (d : ℕ) : Submodule ℤ (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Option (Fin d)) ℝ).toBasis)
public instance (d : ℕ) : DiscreteTopology (spatialIntegerLattice d) := by
  unfold spatialIntegerLattice
  infer_instance
public instance (d : ℕ) : IsZLattice ℝ (spatialIntegerLattice d) := by
  unfold spatialIntegerLattice
  infer_instance
public noncomputable def periodicSmoothingKernel (d : ℕ) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  ∑' k : spatialIntegerLattice d, OAI.Analysis.Calculus.Current.smoothingKernel d h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.InverseSymbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public def gaussianInverseCore {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianInverseAmplitude (W, η) * Complex.exp
      ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))
public def gaussianInverseSymbol {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  (h ^ d * L ^ ((d : ℝ) / 2)) • gaussianInverseCore ρ χ L W
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SymbolNormalization ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianKernel ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory
open scoped ContDiff
open OAI.Analysis.Calculus.Current
public def gaussianDerivativeOrder (d : ℕ) : ℕ := 2 * (d + 3)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.KernelScale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.RotatedKernel ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
public def rotatedPeriodicSmoothingKernel {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  periodicSmoothingKernel d h (R.symm x)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.AngularKernel ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set
open scoped ContDiff
open OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WaveBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
open OAI.Analysis.Calculus.Current
public def gaussianWaveOutput {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ) (h L : ℝ)
    (W : TransverseSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave ξ (fun i => gaussianForwardSymbol j ρ χ h L W ((2 * Real.pi * h) • ξ i) * a i)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianCurrent ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Gaussian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Multiplier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
public def transverseRatio {d : ℕ} (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm (OAI.Analysis.Calculus.Current.ratio z)
public def currentScalarPart {d : ℕ} (j : Fin 2) (W v : Fin d → ℂ) : ℝ :=
  if j = 0 then (currentTimeFactor W v).re else (currentTimeFactor W v).im
public def packetScalarCurrent {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  ∑ i, (currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun k => (v i k : ℂ)) : ℂ) *
    currentModeScalar (κ i) (cR i) (cI i) (v i) x z
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.RegularizedDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : ContinuousENorm (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (ι → ι → Quaternion ℝ))
public def timeComponentCLM (d : ℕ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • OAI.Analysis.Calculus.Quaternion.currentQuadraticCLM (OAI.Analysis.Calculus.Current.timeVector d)
public def packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  gaussianWaveOutput j ρ χ h L (transverseRatio z)
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.DensityBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff
public def packetBaseWave {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialCellL2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory Set
public def spatialUnitCell (d : ℕ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) := {x | ∀ i, x i ∈ Ioc 0 1}
public def spatialCellMap {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d := (100 : ℝ) • R.toContinuousLinearMap
public def physicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  spatialCellMap R '' spatialUnitCell d
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.L2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Background ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix
public def physicalPhaseRow {d : ℕ} (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (Real.sqrt 2)⁻¹ • (1 - fiberQuadratic (ratio z) / 2)
  | some i => ratio z i
public def physicalBackgroundHessian {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun p => ‖phi (physicalEmbedding τ p)‖ ^ 2) q
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BarrierDeterminant ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Barrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Determinant ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
public def spatialDefiningMatrix (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)
public def spatialBackgroundMatrix (d : ℕ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialHessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix ComplexOrder
public def spatialDefiningFunction (d : ℕ) (a : ℝ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d
public def spatialBackgroundFunction (d : ℕ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2) ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Maximum ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Representatives ===
section
open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def latticeRepresentative (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (x : E) : E :=
  e.symm (ZSpan.fract b (e x).1, (e x).2)
public def LatticePeriodic {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x
public def latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (C : Set V)
    (r : E → ℝ) : Set E :=
  e.symm '' ((parallelepiped b) ×ˢ C) ∩ {x | r x ≤ 0}
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialSplit ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def physicalSpatialSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃L[ℝ]
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (x + y) = OAI.Analysis.PDE.Green.physicalSpatialEquiv d x + OAI.Analysis.PDE.Green.physicalSpatialEquiv d y
      apply Prod.ext
      · ext i
        simp only [Prod.fst_add, Pi.add_apply, OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.add_apply]
      · simp only [Prod.snd_add, ← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x) = c • OAI.Analysis.PDE.Green.physicalSpatialEquiv d x
      apply Prod.ext
      · ext i
        change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).1 i = c * (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).1 i
        simp only [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.smul_apply, smul_eq_mul]
      · change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).2 = c • (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).2
        simp only [← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_smul]
  }
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Fiber ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def physicalSpatialRealVector (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  WithLp.toLp 2 (fun i => y ((finSuccEquiv d).symm i, 0))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def spatialPacketEmbedding (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 :=
  OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (fun i => y (finSuccEquiv d i)) q
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def physicalNullTime (d : ℕ) (t : ℝ) : OAI.Analysis.Calculus.Current.Index d → ℝ
  | none => t / Real.sqrt 2
  | some none => -t / Real.sqrt 2
  | some (some _) => 0
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.HalfWave ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Scaling ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
public def packetSupNorm {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) : ℝ :=
  sSup (Set.range (fun y => ‖packetBaseWave κ cR cI v 0 y‖))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.TorusPacket ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
local instance torusPacketCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusPacketCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusPacketCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def torusPacket {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : C(UnitAddTorus (Option (Fin d)), ℂ) :=
  torusIndexedWave m (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PeriodicPacket ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets
local instance periodicPacketCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicPacketCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicPacketCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FrequencyParameters ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets
public def realGaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) : ℝ :=
  η (some i) / gaussianFrequencyK η
public def spatialFinIsometry (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv d).symm
public def orientedPeriodicFrequency {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Fin (d + 1) → ℤ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  R ((spatialFinIsometry d).symm (OAI.Analysis.Fourier.WavePackets.periodicFrequency m))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularGeometry ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped RealInnerProductSpace
public def angularChartAxis {d : ℕ} (c : Fin d → ℝ) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases 1 c)
public def angularChartRotation {d : ℕ} (c : Fin d → ℝ) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
  Submodule.reflection (ℝ ∙ (angularChartAxis c -
    ‖angularChartAxis c‖ • EuclideanSpace.single 0 1))ᗮ
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularCompact ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform
public def angularPacketCompact (d : ℕ) (ε B : ℝ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  {η | ‖η‖ ≤ B ∧ ε ≤ η none ∧
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ OAI.Analysis.PDE.Concentration.gaussianFrequencyK η / 40}
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.CapPhase ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
public def capAxis {d : ℕ} (c : Fin d → ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 1 c)
public def capTransverse {d : ℕ} (ξ : Space (d+1)) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 0 (fun i => ξ i.succ))
@[simp] theorem capTransverse_zero {d : ℕ} (ξ : Space (d+1)) : capTransverse ξ 0 = 0 := rfl
@[simp] theorem capTransverse_succ {d : ℕ} (ξ : Space (d+1)) (i : Fin d) :
    capTransverse ξ i.succ = ξ i.succ := by simp [capTransverse]
public def capLinearPhase {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  (ξ 0)*‖capAxis c‖ + γ*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖)
public def capPhaseRemainder {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  let r := (ξ 0)*‖capAxis c‖
  let q := inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖
  let D := ‖angularChartRescale γ c ξ‖+r
  ‖capTransverse ξ‖^2/D-q*(2*r*q+γ*‖capTransverse ξ‖^2)/D^2
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.CapSmooth ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology
public def capWaveFamily {d : ℕ} (b : Space (d+1) → ℂ)
    (p : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1)) : ℂ :=
  angularChartFamily b (p.1.2,p.2) *
    Complex.exp (-Complex.I * (p.1.1*capPhaseRemainder p.1.2.1 p.1.2.2 p.2 : ℝ))
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.Modulation ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff FourierTransform RealInnerProductSpace
theorem capTransverse_add {d : ℕ} (x y : Space (d+1)) :
    capTransverse (x+y) = capTransverse x+capTransverse y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem capTransverse_smul {d : ℕ} (c : ℝ) (x : Space (d+1)) :
    capTransverse (c • x) = c • capTransverse x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
public def capLinearPhaseLinear {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →ₗ[ℝ] ℝ where
  toFun := capLinearPhase γ c
  map_add' x y := by
    simp only [capLinearPhase,PiLp.add_apply,capTransverse_add,inner_add_right,add_div]
    ring
  map_smul' a x := by
    simp only [capLinearPhase,PiLp.smul_apply,capTransverse_smul,real_inner_smul_right,
      smul_eq_mul,RingHom.id_apply]
    ring
public def capLinearPhaseCLM {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →L[ℝ] ℝ :=
  (capLinearPhaseLinear γ c).toContinuousLinearMap
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.CapKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.ChartSum ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.AnnularKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.NormalizedKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal RealInnerProductSpace
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Young ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Endpoints ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
public structure FrequencyEndpoints (n : ℕ) (φ : Space n → ℂ) where
  twoConstant : ℝ
  criticalConstant : ℝ
  infinityConstant : ℝ
  two_pos : 0 < twoConstant
  critical_pos : 0 < criticalConstant
  infinity_pos : 0 < infinityConstant
  two : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f 2 volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2 (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal twoConstant * eLpNorm f 2 volume
  critical : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (criticalConstant * (1 + Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
  infinity : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → ∀ M : ℝ, 0 < M → (∀ x, ‖f x‖ ≤ M) →
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤
      (infinityConstant * h ^ (-((n:ℝ)-1)/2)) * M
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.High ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
public def infinityInterpolationConstant (q p : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q))) ^ (1 / p)
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Bounds ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Basic ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.LocalSmoothingLowFrequencyCore ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
public def unweightedCutoff {n : ℕ} (χ : Space n → ℂ) (m : Space n → ℝ) (ξ : Space n) : ℂ :=
  (m ξ)⁻¹ • χ ξ
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.LocalSmoothingLowFrequencyWeights ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowFamily ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
public def lowWaveFamily {n : ℕ} (b χ : Space n → ℂ)
    (p : (ℝ × ℝ) × Space n) : ℂ :=
  b p.2 * χ (p.1.2 • p.2) * (-Complex.I * (p.1.1 * ‖p.2‖ : ℝ)) *
    dslope Complex.exp 0 (-Complex.I * (p.1.1 * p.1.2 * ‖p.2‖ : ℝ))
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowAnnulus ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
public def lowWaveAnnulus {n : ℕ} (b χ : Space n → ℂ) (r T : ℝ) (ξ : Space n) : ℂ :=
  b (r⁻¹ • ξ) * χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ)) - 1)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowPartition ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
public def inwardAnnulus {n : ℕ} (ξ : Space n) : ℂ := OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ)
public def lowRemainder {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) : ℂ :=
  χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) * OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowSummation ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
public def lowCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
public def highCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*(1-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.LocalSmoothingLowFrequency ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.FromLogarithmic ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Homogeneity ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
local instance homogeneityCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance homogeneityCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance homogeneityCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Far ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
public noncomputable def spatialTailWeight {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖X‖) ^ (-(n + 1 : ℝ))
public noncomputable def farWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2 - nearWave φ h f q
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Euclidean ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Logarithmic ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def PeriodicLogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g →
      MemLp g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (periodicSpacetimeMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularPartition ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Volume ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
public def normalizedInverseParameters (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {τ : ℂ | 1 ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4} ×ˢ fiberParameterBall d
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FiberVolume ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Geometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Scale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SmoothingMass ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.IntegratedDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Density ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SectorCutoffs ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric OAI.Analysis.Calculus.Current
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Sector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Sup ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Exponent ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Slope ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Normed
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end InnerProduct
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalBarrier ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Patch ===
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def sublevelPatch (r : E → ℝ) (R : ℝ) : Set E :=
  {x | r x ≤ 0} ∩ closedBall 0 R
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Translation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end Normed
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Calculus ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Comparison ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end Lattice
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Contact ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def lowerContactSet (K : Set E) (f : E → ℝ) : Set E :=
  {y | y ∈ interior K ∧ ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.ContactMeasure ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Determinant ===
section
open Matrix
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HessianTrace ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TraceCoercivity ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def ellipticTrace (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient f) x)).toLinearMap
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LinearCalculus ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Scaling ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def rescalePoint (z : E) (r : ℝ) (x : E) : E := z + r • x
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Quadratic ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def quadraticBarrier (z : E) (R : ℝ) (x : E) : ℝ := R ^ 2 - ‖x - z‖ ^ 2
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Gaussian ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def radialGaussian (a : ℝ) (x : E) : ℝ := Real.exp (-a * ‖x‖ ^ 2)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.GaussianBarrier ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def gaussianBarrier (a R : ℝ) (x : E) : ℝ := Real.exp (-a * R ^ 2) - radialGaussian a x
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.GaussianHopf ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def hopfBarrier (a R l k : ℝ) (x : E) : ℝ :=
  (-l) • gaussianBarrier a R x + (-k) • quadraticBarrier 0 R x
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HalfBall ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
public def closedHalfBall (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ inner ℝ v x}
public def openHalfBall (v : E) : Set E := {x | ‖x‖ < 1 ∧ 0 < inner ℝ v x}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.ABP ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.NegativeABP ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def negativeContactSet (K : Set E) (f : E → ℝ) : Set E :=
  lowerContactSet K f ∩ {x | f x < 0}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LocalizedABP ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Growth ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end


-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Elliptic.GrowthFraction ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.RescaleMeasure ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Pointwise
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.GrowthBalls ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LaminarCover ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X I : Type*}
public def maximalMembers (Q : I → Set X) (S : Set I) : Set I :=
  {i | i ∈ S ∧ ∀ j ∈ S, Q i ⊆ Q j → j = i}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DyadicBoxes ===
section
open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*}
public def dyadicBox (B : Box ι) : List (Set ι) → Box ι
  | [] => B
  | s :: w => dyadicBox (B.splitCenterBox s) w
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DyadicNeighborhoods ===
section
open Set BoxIntegral Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DyadicCover ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeGeometry ===
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
public def euclideanBox (B : Box ι) : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' (B : Set (ι → ℝ))
public def cubeCenter (B : Box ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (B.lower i + B.upper i) / 2)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeParents ===
section
open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeDomains ===
section
open Set BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.EuclideanCover ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeMeasure ===
section
open Set BoxIntegral _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Superlevel ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LevelMeasure ===
section
open Set _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X : Type*} [MeasurableSpace X]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CubeGrowth ===
section
open Set BoxIntegral _root_.MeasureTheory
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.MeasureDecay ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.GeometricTail ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TailPointwise ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TailIntegral ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X : Type*} [MeasurableSpace X]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TailMoment ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {X : Type*} [MeasurableSpace X]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.WeakHarnack ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HarnackScaling ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HarnackSource ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.CommonPoint ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.MomentPoint ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HarnackPair ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.RankOneFrame ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FrameCompletion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.DeficitComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.OscillationMoment ===
section
open Set _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.CubeOscillation ===
section
open Set BoxIntegral _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.BallExtrema ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [MetricSpace E] [ProperSpace E]
public def ballUpper (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sSup (w '' closedBall z r)
public def ballLower (w : E → ℝ) (z : E) (r : ℝ) : ℝ := sInf (w '' closedBall z r)
public def familyOscillation {J : Type*} [Fintype J] (w : J → E → ℝ) (z : E) (r : ℝ) : ℝ :=
  ∑ j, (ballUpper (w j) z r - ballLower (w j) z r)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.CenteredCube ===
section
open Set Metric BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
public def centeredCube (z : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 < r) : Box ι where
  lower i := z i - r
  upper i := z i + r
  lower_lt_upper i := by linarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HalfBallPair ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace BoxIntegral
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Slope ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
section LinearHeight
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end LinearHeight
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Quotient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def boundaryQuotientSet (v : E) (u : E → ℝ) (r : ℝ) : Set ℝ :=
  (fun x => u x / inner ℝ v x) '' {x | ‖x‖ ≤ r ∧ 0 < inner ℝ v x}
public def boundarySlopeInf (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sInf (boundaryQuotientSet v u r)
public def boundarySlopeSup (v : E) (u : E → ℝ) (r : ℝ) : ℝ := sSup (boundaryQuotientSet v u r)
public def boundarySlopeOsc (v : E) (u : E → ℝ) (r : ℝ) : ℝ :=
  boundarySlopeSup v u r - boundarySlopeInf v u r
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.SlopeScaling ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.GeometricIteration ===
section
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.HolderDecay ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HolderOscillation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Holder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Translate ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.CenteredHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.NormalHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LocalExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ComparisonLocal ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ContinuousComparison ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end Lattice
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.DirichletComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialBarrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff Matrix ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff Matrix ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Solution ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Integrability ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  (fun q => spatialCellMap R (spatialFromCoordinates q)) '' Icc (0 : Option (Fin d) → ℝ) 1
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeightedInput ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.X0 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FrequencyCount ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Normalization ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current _root_.MeasureTheory
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Normalized ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CellBoundary ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Piola ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory
public def coordinateDivergence {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ F x (Pi.single i 1)) i
public def linearPiola {m : ℕ} (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) : (Fin m → ℝ) → (Fin m → ℝ) :=
  L.symm ∘ F ∘ L
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Parallelepiped ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Faces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.EuclideanLattice ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.PDE.Green
public def euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Set (EuclideanSpace ℝ ι) :=
  OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' (L '' Icc a b)
public def latticeCoordinateField {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (F : ι → EuclideanSpace ℝ ι → ℝ)
    (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  F (c.symm i) ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)
public def CompatibleLatticeFaces {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) =
        r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i =
        linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i) ∨
    (0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) ∧
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)))) ∨
    (linearPiola L (latticeCoordinateField c F) (i.insertNth (b i) y) i = 0 ∧
      linearPiola L (latticeCoordinateField c F) (i.insertNth (a i) y) i = 0)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Chart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
public abbrev RealSlotCoordinates (d : ℕ) := Fin (d + 2) × Fin 3 → ℝ
public def spatialRealChange {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (p : Fin (d + 2) × Fin 3) : ℝ :=
  if p.2 = 0 then Fin.cases (x (0, 0)) (fun i => L (fun j => x (j.succ, 0)) i) p.1
  else x p
@[simp] theorem spatialRealChange_time {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) (x : RealSlotCoordinates d) :
    spatialRealChange L x (0, 0) = x (0, 0) := by simp [spatialRealChange]
@[simp] theorem spatialRealChange_spatial {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 1)) :
    spatialRealChange L x (i.succ, 0) = L (fun j => x (j.succ, 0)) i := by
  simp [spatialRealChange]
@[simp] theorem spatialRealChange_other {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : RealSlotCoordinates d) (i : Fin (d + 2)) (α : Fin 3) (hα : α ≠ 0) :
    spatialRealChange L x (i, α) = x (i, α) := by simp [spatialRealChange, hα]
public def spatialRealLinearEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃ₗ[ℝ] RealSlotCoordinates d where
  toFun := spatialRealChange L
  invFun := spatialRealChange L.symm
  left_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  right_inv x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp [hα]
  map_add' x y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => x (k.succ, 0) + y (k.succ, 0)) j =
          L (fun k => x (k.succ, 0)) j + L (fun k => y (k.succ, 0)) j
        exact congrFun (L.map_add (fun k => x (k.succ, 0)) (fun k => y (k.succ, 0))) j
    · simp [spatialRealChange, hα]
  map_smul' c x := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spatialRealChange]
      · change L (fun k => c * x (k.succ, 0)) j = c * L (fun k => x (k.succ, 0)) j
        exact congrFun (L.map_smul c (fun k => x (k.succ, 0))) j
    · simp [spatialRealChange, hα]
public def spatialRealEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    RealSlotCoordinates d ≃L[ℝ] RealSlotCoordinates d :=
  (spatialRealLinearEquiv L).toContinuousLinearEquiv
public def physicalLatticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
      OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).trans
    ((spatialRealEquiv L).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 2) × Fin 3 => ℝ)).symm)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Scale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
public def sideHundredLattice {d : ℕ}
    (R : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  R.trans ((LinearEquiv.smulOfNeZero ℝ (Fin (d + 1) → ℝ) 100 (by norm_num)).toContinuousLinearEquiv)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeChart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def spatialPiCoordinates (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (d + 1) => ℝ) (finSuccEquiv d).symm)
public def spatialFramePi {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
  (spatialPiCoordinates d).symm.trans (R.trans (spatialPiCoordinates d))
public def physicalCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans
    ((physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Measure ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def physicalPacketSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃ᵐ
    (OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ)) :=
  (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).trans
    (((spatialPiCoordinates d).symm.toHomeomorph.toMeasurableEquiv).prodCongr
      (MeasurableEquiv.refl _))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.FiberCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
theorem weighted_normalCutoff_bound_of_active_fibers {n s : ℕ}
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hr : Continuous r)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hηc : Continuous η) (hηi : Integrable η)
    {M : ℝ}
    (hM : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s, η z ≠ 0 → ∀ k : ℕ,
      (∫ y in (fiberEmbedding n s z) ⁻¹' S,
        normalCutoffWeight (r (fiberEmbedding n s z y)) k) ≤ M)
    (k : ℕ) :
    (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) ≤
      M * ∫ z, ‖η z‖ := by
  have hw : Continuous (fun x => normalCutoffWeight (r x) k) :=
    (continuous_normalCutoffWeight k).comp hr
  have hi : IntegrableOn (fun x => ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      ((hηc.comp (timeProjection n s).continuous).norm.mul hw)
  have he := integral_set_time_weight hS (fun z => ‖η z‖) hi
  have hreorder : (∫ x in S, normalCutoffWeight (r x) k * ‖η (timeProjection n s x)‖) =
      ∫ x in S, ‖η (timeProjection n s x)‖ * normalCutoffWeight (r x) k := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hreorder, he, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _)
      (integral_nonneg (fun y => normalCutoffWeight_nonneg _ _)))) (hηi.norm.const_mul M) ?_
  apply Filter.Eventually.of_forall
  intro z
  by_cases hz : η z = 0
  · simp only [hz, norm_zero, zero_mul, mul_zero, le_refl]
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM z hz k) (norm_nonneg (η z))
theorem exists_uniform_physical_spatial_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
      ∀ k : ℕ, (∫ y in euclideanCoordinates c ⁻¹'
          Icc (physicalBoxLower (physicalOptionCoordinates c))
            (physicalBoxUpper (physicalOptionCoordinates c)),
        normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
          (physicalSpatialProjection d y)) k) ≤ M := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_cutoff_bound d (physicalOptionCoordinates c)
  refine ⟨M, hM, ?_⟩
  intro a τ ha ht ht' k
  have heq := (measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
    (euclideanCoordinates c).toHomeomorph.measurableEmbedding
    (fun x => normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
      (complexSpatialProjection (physicalOptionCoordinates c) x)) k)
    (Icc (physicalBoxLower (physicalOptionCoordinates c))
      (physicalBoxUpper (physicalOptionCoordinates c)))
  simp only [complexSpatialProjection_euclidean] at heq
  rw [heq]
  exact hbound a τ ha ht ht' k
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.LocalizedCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology
theorem normalCutoffWeight_eq_of_sublevel {r R : ℝ}
    (heq : r < 0 → R = r) (hneg : R < 0 ↔ r < 0) (k : ℕ) :
    normalCutoffWeight R k = normalCutoffWeight r k := by
  by_cases h : r < 0
  · rw [heq h]
  · rw [normalCutoffWeight_zero (le_of_not_gt h),
      normalCutoffWeight_zero (le_of_not_gt (fun hR => h (hneg.mp hR)))]
theorem physical_extension_cutoff_weight {d : ℕ}
    (a : ℝ) (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hneg : ∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0)
    {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz : energyComplexTime z ∈ T)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (k : ℕ) :
    normalCutoffWeight (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) k =
      normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z)
        (physicalSpatialProjection d y)) k := by
  rw [fullPhysicalProjection_fiber]
  exact normalCutoffWeight_eq_of_sublevel
    (fun h => (heq _ hz _ h.le).eq_of_nhds) (hneg _ hz _) k
theorem exists_uniform_physical_weighted_cutoff_bound {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℝ), 0 < a →
      ∀ (T : Set ℂ), (∀ τ ∈ T, a ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4) →
      ∀ (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ), Continuous R →
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) →
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) →
      ∀ (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)), MeasurableSet S → Bornology.IsBounded S →
      (∀ z, (fiberEmbedding (d + 1) 3 z) ⁻¹' S ⊆
        euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) →
      ∀ (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ), Continuous η → Integrable η →
      (energyComplexTime '' tsupport η ⊆ T) → ∀ k : ℕ,
      (∫ x in S, normalCutoffWeight (R (fullPhysicalProjection d x)) k *
        ‖η (timeProjection (d + 1) 3 x)‖) ≤ M * ∫ z, ‖η z‖ := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_physical_spatial_cutoff_bound c
  refine ⟨M, hM, ?_⟩
  intro a ha T hT R hR heq hneg S hS hSb hsubset η hη hηi hsupport k
  apply weighted_normalCutoff_bound_of_active_fibers hS hSb
    (hR.comp (fullPhysicalProjection d).continuous) hη hηi _ k
  intro z hz j
  have hzT : energyComplexTime z ∈ T :=
    hsupport (mem_image_of_mem energyComplexTime (subset_tsupport _ hz))
  let V := euclideanCoordinates c ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates c))
    (physicalBoxUpper (physicalOptionCoordinates c))
  have hw : Continuous (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) :=
    (continuous_normalCutoffWeight j).comp
      (hR.comp ((fullPhysicalProjection d).continuous.comp
        ((continuous_fiberEmbedding (d + 1) 3).comp
          (continuous_const.prodMk continuous_id))))
  have hi : IntegrableOn (fun y => normalCutoffWeight
      (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (isBounded_euclidean_cell c _ _) hw
  calc
    _ ≤ ∫ y in V, normalCutoffWeight
        (R (fullPhysicalProjection d (fiberEmbedding (d + 1) 3 z y))) j := by
      apply setIntegral_mono_set hi
      · exact Filter.Eventually.of_forall (fun y => normalCutoffWeight_nonneg _ _)
      · exact Filter.Eventually.of_forall (hsubset z)
    _ = ∫ y in V, normalCutoffWeight (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a
        (energyComplexTime z) (physicalSpatialProjection d y)) j := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => physical_extension_cutoff_weight a R heq hneg hzT y j)
    _ ≤ M := hbound a _ ha (hT _ hzT).1 (hT _ hzT).2 j
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.TimeBox ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
public def physicalTimeBoxLower {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then -L else if (c.symm j).2 = 0 then 0 else -29
public def physicalTimeBoxUpper {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ) (j : Fin (m + 1)) : ℝ :=
  if (c.symm j).1 = 0 then L else if (c.symm j).2 = 0 then 1 else 29
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.TimeSupport ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.EnergyCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def physicalLatticeEnergyCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalEnergyCell d a
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.FiberMap ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def spatialFiberChange {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : Fin n × Fin 3 → ℝ) (p : Fin n × Fin 3) : ℝ :=
  if p.2 = 0 then L (fun i => y (i, 0)) p.1 else y p
public def spatialFiberLinearEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    (Fin n × Fin 3 → ℝ) ≃ₗ[ℝ] (Fin n × Fin 3 → ℝ) where
  toFun := spatialFiberChange L
  invFun := spatialFiberChange L.symm
  left_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  right_inv y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0 <;> simp [spatialFiberChange, hα]
  map_add' y z := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_add (fun k => y (k, 0)) (fun k => z (k, 0))) i
    · simp [spatialFiberChange, hα]
  map_smul' r y := by
    funext ⟨i, α⟩
    by_cases hα : α = 0
    · subst α
      exact congrFun (L.map_smul r (fun k => y (k, 0))) i
    · simp [spatialFiberChange, hα]
public def spatialFiberEquiv {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).trans
    ((spatialFiberLinearEquiv L).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)).symm)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellFaces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
public def cellPeriod {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : EuclideanSpace ℝ ι :=
  (euclideanCoordinates c).symm (Pi.single i (b i - a i))
public def CompatiblePencilData {n s m : ℕ} (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : Prop :=
  ∀ i,
    (∀ x, r (x + cellPeriod c a b i) = r x ∧
      B (x + cellPeriod c a b i) = B x ∧
      u (x + cellPeriod c a b i) = u x ∧
      v (x + cellPeriod c a b i) = v x) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      v ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      fderiv ℝ v ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      v ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0 ∧
      fderiv ℝ v ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Periodicity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
public def latticeCellPeriod {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : EuclideanSpace ℝ ι :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (Pi.single i (b i - a i)))
public def CompatibleLatticePencilData {n s m : ℕ} (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : Prop :=
  ∀ i,
    (∀ x, r (x + latticeCellPeriod c L a b i) = r x ∧
      B (x + latticeCellPeriod c L a b i) = B x ∧
      u (x + latticeCellPeriod c L a b i) = u x ∧
      v (x + latticeCellPeriod c L a b i) = v x) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) ∧
      0 ≤ r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y)))) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) = 0 ∧
      fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (b i) y))) = 0 ∧
      v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) = 0 ∧
      fderiv ℝ v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (i.insertNth (a i) y))) = 0)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.FluxPullback ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.PDE.Green
public def pulledLatticeFlux {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (p : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  linearPiola L (latticeCoordinateField c F) (OAI.Analysis.PDE.Green.euclideanCoordinates c x) (c p)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialLatticeCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def spatialCellLatticeMap {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.trans ((spatialFiberEquiv L).trans (OAI.Analysis.PDE.Green.euclideanCoordinates c))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Cell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Jacobian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def timeSpatialSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃ₗ[ℝ]
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := {
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [Prod.snd_add, PiLp.add_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).1 = c • (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        change (OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x)).2 (i, α) = c * (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α)
        simp only [PiLp.smul_apply, OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, smul_eq_mul]
  }
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise
public def latticeWavePart {d : ℕ} {ι : Type*} [Fintype ι]
    (L : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Current.cutoffCurrent OAI.Analysis.Calculus.Current.phaseCutoff a
    (OAI.Analysis.Calculus.Current.averagedWaveCurrent (latticeKernelMeasure L h) (latticeCubeShift L) κ cR cI v) x z
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Crude ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CrudeDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Normalization ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.AwayZeroExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
public def awayZeroBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℂ) where
  rIn := a / 4
  rOut := a / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
public def awayZeroCutoff (a : ℝ) (ha : 0 < a) (z : ℂ) : ℝ := 1 - awayZeroBump a ha z
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def awayZeroExtension (a : ℝ) (ha : 0 < a) (Y : E → ℂ) (f : E → F) : E → F :=
  fun x => awayZeroCutoff a ha (Y x) • f x
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Extension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
local instance physicalExtensionMatrixNormedAddCommGroup {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance physicalExtensionMatrixNormedSpace {ι : Type*} [Fintype ι] :
    NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def physicalNullHeight (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℂ :=
  (physicalToNullCurrentPoint d x).2 none
public def extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalLatticeCurrent R h a κ cR cI v)
public def extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :=
  awayZeroExtension a ha (physicalNullHeight d) (physicalBackground d)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Divergence ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeightedFlux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Flux ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeightedCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.FluxCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Green ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.SmallGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
section NormalFlux
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
public def normalRealFlux (d : ι → E) (K : ι → ι → E → ℝ) (r u : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ r x (d i) * realFlux d K u i x
end NormalFlux
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.SmallGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.NormalPairing ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Current ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Boundary ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Pencil ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Laplacian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.SmallQuaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.CurrentTime ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.WeakPropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Localized.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Faces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.FluxFaces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
public def physicalCutoffConstant {d k : ℕ} (c : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) : ℝ :=
  Classical.choose (exists_uniform_physical_weighted_cutoff_bound c)
public def physicalPropagationDomain (d : ℕ) (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :=
  {x | (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) ∧
    physicalFullDefining d a x < 0}
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BoundaryGeometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LargeBackground ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def largeBackground (d : ℕ) (h : ℝ) : ℝ := (h ^ (30 * (d + 1)))⁻¹
end OAI.Analysis.PDE.Concentration
end
end


-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Concentration.PatchVolume ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
public def outputParameterPatch (d : ℕ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  Set.pi univ (fun i => Metric.closedBall 0 (i.elim (1 / 400) (fun _ => γ / (d + 1))))
public def physicalOutputPatch {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' outputParameterPatch d γ
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ParameterStability ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Threshold ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactLipschitz ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Lipschitz ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff
public def normalizedPhysicalFiber (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  (fun p : ℂ × (Option (Fin d) → ℂ) => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 p.1 p.2)) ''
    OAI.Analysis.Calculus.Current.normalizedInverseParameters d
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.BallGeometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Sector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric Filter OAI.Analysis.Calculus.Current
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Recovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallBarrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallDeterminant ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PositiveDeterminant ===
section
open Set Filter
open scoped Matrix ComplexOrder Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.BallEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Pointwise ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Scale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Compact ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PatchIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.X0 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Normalized ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeakLaplacian ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory InnerProductSpace Laplacian Filter
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalLaplacian ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.MeanKernel ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public noncomputable def meanPotential (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)
public noncomputable def meanWeight (x : E) : ℝ := 2 * deriv expNegInvGlue (1 - ‖x‖ ^ 2)
variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.MeanIdentity ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set InnerProductSpace Laplacian
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeightedAverage ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
public noncomputable def weightedBallAverage (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ y, meanWeight y * f (x + r • y)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalSupermean ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Annulus ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped Topology ContDiff
public noncomputable def annulusLog (a b : ℝ) (z : ℂ) : ℝ :=
  (Real.log ‖z‖ - Real.log a) / (Real.log b - Real.log a)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.RadialBarrier ===
section
namespace OAI.Analysis.PDE.Concentration
open Set
public noncomputable def cylinderRadialBarrier (r : ℝ) : ℝ :=
  (1 + r ^ 2 / 100) * (Real.log 3 - Real.log r) + (r ^ 2 - 9) / 100
public noncomputable def cylinderRadialBarrierDeriv (r : ℝ) : ℝ :=
  r / 50 * (Real.log 3 - Real.log r) + r / 100 - 1 / r
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.RadialComparison ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped Topology ContDiff
public noncomputable def radialHelmholtz (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r - f r / 100
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Calculus ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff
public abbrev CylinderSpace := EuclideanSpace ℝ (Fin 3)
public noncomputable def cylinderAxis (i : Fin 3) : CylinderSpace :=
  EuclideanSpace.basisFun (Fin 3) ℝ i
public noncomputable def cylinderRadial (θ : ℝ) : CylinderSpace :=
  Real.cos θ • cylinderAxis 1 + Real.sin θ • cylinderAxis 2
public noncomputable def cylinderAngular (θ : ℝ) : CylinderSpace :=
  -Real.sin θ • cylinderAxis 1 + Real.cos θ • cylinderAxis 2
public noncomputable def cylinderPoint (t r θ : ℝ) : CylinderSpace :=
  t • cylinderAxis 0 + r • cylinderRadial θ
section Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Curve
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.IntervalAverage ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.PDE.Green
open scoped ContDiff Topology
section Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end Smooth
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.AngularAverage ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff
public noncomputable def cylinderAngularAverage (f : CylinderSpace → ℝ) (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f (cylinderPoint t r θ)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Coordinates ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
public noncomputable def cylinderCartesianEquiv : CylinderSpace ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))
public noncomputable def cylinderComplexEquiv : CylinderSpace ≃ᵐ ℝ × ℂ :=
  cylinderCartesianEquiv.trans ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivRealProd.symm)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.PolarIntegral ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Volume ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
public noncomputable def cylinderShell (t₀ t₁ a b : ℝ) : Set CylinderSpace :=
  cylinderComplexEquiv ⁻¹' (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallMean ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactChain ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Metric
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.SmoothExtension ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallChain ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactMixing ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalMixing ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.OuterRegion ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff
public noncomputable def outerAnnulus : Set CylinderSpace :=
  {x | 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Boundary ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.EscapeBarrier ===
section
namespace OAI.Analysis.PDE.Concentration
open Set
open scoped ContDiff
public noncomputable def cylinderEscapeBarrier (ρ r : ℝ) : ℝ :=
  Real.log r - Real.log ρ + (-Real.log ρ) * (r ^ 2 - ρ ^ 2)
public noncomputable def cylinderEscapeBarrierDeriv (ρ r : ℝ) : ℝ :=
  1 / r + 2 * (-Real.log ρ) * r
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Maximum ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.LocalCalculus ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Separable ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
public noncomputable def cylinderAxisComplement : Set CylinderSpace :=
  {x | (cylinderComplexEquiv x).2 ≠ 0}
public noncomputable def cylinderSeparable (w S : ℝ → ℝ) (x : CylinderSpace) : ℝ :=
  w (x 0) * S ‖(cylinderComplexEquiv x).2‖
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.TimeWeight ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
public noncomputable def cylinderTimeWeight (t : ℝ) : ℝ := Real.cos (t / 10)
public noncomputable def cylinderTimeWeightDeriv (t : ℝ) : ℝ := -Real.sin (t / 10) / 10
public noncomputable def cylinderTimeEnd : ℝ := 5 * Real.pi
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.EscapeFunction ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
public noncomputable def cylinderEscapeFunction (ρ : ℝ) : CylinderSpace → ℝ :=
  cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Average ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff
public noncomputable def cylinderAverage (f : CylinderSpace → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
    cylinderTimeWeight t * cylinderAngularAverage f t r
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalCylinder ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.RadialVolume ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Trace ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.OuterTrace ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Lower ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
public noncomputable def cylinderAnnulus (a : ℝ) : Set CylinderSpace :=
  {x | a < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LogLoss ===
section
namespace OAI.Analysis.PDE.Concentration
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.TimeTrace ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Estimate ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Monotone ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Basic ===
section
namespace OAI.Analysis.PDE.Concentration
public noncomputable def gaussianDensity (T s : ℝ) : ℝ :=
  Real.exp (-(T ^ 2) / (2 * s)) / Real.sqrt (2 * Real.pi * s)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Harmonic ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory ProbabilityTheory
open scoped ENNReal
public noncomputable def gaussianExitMixture (ν : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun T => ∫⁻ s, ENNReal.ofReal (gaussianDensity T s) ∂ν)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Supermean ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Filter InnerProductSpace Laplacian
open scoped ENNReal Topology
public def cylinderCorrection (z : EuclideanSpace ℝ (Fin 3)) : ℝ := 16 - (z 1) ^ 2 - (z 2) ^ 2
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CorrectedEnergy ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory InnerProductSpace Laplacian Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def coordinateCylinderCorrection (i j : ι) (z : EuclideanSpace ℝ ι) : ℝ :=
  16 - (z i) ^ 2 - (z j) ^ 2
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.ActualEnergy ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise
public def physicalEnergyAnnulus (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :=
  {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4}
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.EnergyCoordinates ===
section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green InnerProductSpace Laplacian Set
open scoped ContDiff
public noncomputable def cylinderEnergyEquiv : CylinderSpace ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin 3) (Fin 1)).symm
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.EnergySmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Classical ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Cylinder ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian InnerProductSpace Set
open scoped ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Variational.Periodization ===
section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
public def discretePeriodization (L : T →+ E) (φ : E → ℝ) (x : E) : ℝ :=
  ∑' z, φ (x + L z)
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Sum ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Variational
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
public def smoothReciprocal (t : ℝ) : ℝ := Real.smoothTransition (2*t-1) / t
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalPeriodicExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Green
open scoped Topology ContDiff Manifold
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalLatticeExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def splitLatticeShift (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun z := e.symm (z, 0)
  map_zero' := by simp
  map_add' z w := by
    simp only [Submodule.coe_add, ← map_add, Prod.mk_add_mk, add_zero]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ExtendedEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeFaces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
  OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
public def physicalCellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
    (physicalCellLatticeMap c R (OAI.Analysis.PDE.Green.euclideanCoordinates c (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0))))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.CellPeriod ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ExtendedCurrentFacts ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellFirstGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Green ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellCofactor ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Quaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Energy.CellComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Energy
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
  OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Energy
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberHessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.FiberComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.PDE.Green Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.IntegrableEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.IntegrableEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Hessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.PeriodBasis ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module Function OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def packetSpatialBasis {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) :=
  (Pi.basisFun ℝ (Fin (d + 1))).map (sideHundredLattice (spatialFramePi R)).toLinearEquiv
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FullSplit ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff
public def timeSpaceSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃L[ℝ]
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s where
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.add_apply, Prod.snd_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · simp only [Prod.smul_fst, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.smul_apply, Prod.smul_snd]
    continuous_toFun := by
      change Continuous (fun x => OAI.Analysis.PDE.Green.timeSpaceEquiv n s x)
      apply Continuous.prodMk
      · change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1)
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst] using (OAI.Analysis.PDE.Green.timeProjection n s).continuous
      · apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin s => ℝ)).comp
        apply continuous_pi
        intro ⟨i, α⟩
        change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α))
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply] using
          (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) × Fin s => ℝ) (i.succ, α))
    continuous_invFun := by
      change Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
        (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm (p.1, p.2))
      simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply] using OAI.Analysis.PDE.Green.continuous_fiberEmbedding n s
public def fullPhysicalSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
    (Fin (d + 1) → ℝ) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  (timeSpaceSplit (d + 1) 3).trans
    (((ContinuousLinearEquiv.refl ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)).prodCongr (physicalSpatialSplit d)).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)
      (Option (Fin d) → ℂ)).symm.trans
    (((ContinuousLinearEquiv.prodComm ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Option (Fin d) → ℂ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin (d + 1) → ℝ) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
      (Option (Fin d) → ℂ)))))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalRegularity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
public def PacketLocalSmooth (d : ℕ) (a : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) : Prop :=
  ∃ U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3), IsOpen U ∧ ContDiffOn ℝ ∞ u U ∧
    ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 → x ∈ U
public def packetCompactTransverse (d : ℕ) (a : ℝ) (T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalEnergyCylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian InnerProductSpace Set
open scoped ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Cylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian
open scoped ContDiff Topology Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeightedLattice ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Localized ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.LocalGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology
end OAI.Analysis.PDE.Concentration
end
end


section
open scoped Classical ComplexConjugate ComplexOrder ContDiff ENNReal FourierTransform Matrix Matrix.Norms.Elementwise MatrixOrder NNReal Pointwise RealInnerProductSpace Topology
noncomputable local instance (priority := high) _restr_uac_ms : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
public class RestrCutA : Prop where
  t0 : ∀ {d : Nat} (a : Real) (τ : Complex) (u : Option (Fin d) → Complex), Ne (OAI.Analysis.Calculus.Current.fiberDenominator fun (i : Fin d) => u (Option.some i)) (0 : Complex) → ContDiffAt Complex Top.top (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) u
  t1 : ∀ {d : Nat} (a : Real) (τ : Complex) (u : Option (Fin d) → Complex), Ne (OAI.Analysis.Calculus.Current.fiberDenominator fun (i : Fin d) => u (Option.some i)) (0 : Complex) → ContDiffAt Complex Top.top (fun (p : Prod Complex (Option (Fin d) → Complex)) => OAI.Analysis.Calculus.Current.physicalFiberInverse a (Prod.fst p) (Prod.snd p)) { fst := τ, snd := u }
  t2 : ∀ {d : Nat} {u : Option (Fin d) → Complex}, Membership.mem (OAI.Analysis.Calculus.Current.fiberParameterBall d) u → Ne (OAI.Analysis.Calculus.Current.fiberDenominator fun (i : Fin d) => u (Option.some i)) (0 : Complex)
  t3 : ∀ (d : Nat), Set.Nonempty (OAI.Analysis.Calculus.Current.fiberParameterBall d)
  t4 : ∀ {d : Nat} (a : Real) (τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → ∀ {u : Option (Fin d) → Complex}, Membership.mem (OAI.Analysis.Calculus.Current.fiberParameterBall d) u → Ne (HAdd.hAdd (HSMul.hSMul (Real.sqrt (2 : Real)) τ) (HSMul.hSMul a (u Option.none))) (0 : Complex)
  t5 : ∀ {d : Nat} (a : Real) (τ : Complex) (q : Option (Fin d) → Complex), Ne a (0 : Real) → Ne (OAI.Analysis.Calculus.Current.physicalEmbedding τ q Option.none) (0 : Complex) → Ne (OAI.Analysis.Calculus.Current.fiberDenominator (OAI.Analysis.Calculus.Current.ratio (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) (0 : Complex) → Eq (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q)) q
  t6 : ∀ {d : Nat} (a : Real) (τ : Complex) (u : Option (Fin d) → Complex), Ne a (0 : Real) → Ne (HAdd.hAdd (HSMul.hSMul (Real.sqrt (2 : Real)) τ) (HSMul.hSMul a (u Option.none))) (0 : Complex) → Ne (OAI.Analysis.Calculus.Current.fiberDenominator fun (i : Fin d) => u (Option.some i)) (0 : Complex) → Eq (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u)) u
  t7 : ∀ {d : Nat} (a : Real) (τ : Complex) (q : Option (Fin d) → Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → LE.le (Norm.norm τ) (4 : Real) → LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → LE.le (Neg.neg (1 / 2 : Real)) (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) → LE.le (1 / 48 : Real) (Norm.norm (fderiv Real (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ) q))
  t8 : ∀ {d : Nat} (w a : Real) (τ : Complex) (q : Option (Fin d) → Complex), Ne (OAI.Analysis.Calculus.Current.physicalEmbedding τ q Option.none) (0 : Complex) → Eq (OAI.Analysis.Calculus.Current.physicalFiberHessian w a τ q) (HSMul.hSMul (4 : Real) (HMul.hMul (Matrix.conjTranspose (OAI.Analysis.Calculus.Current.physicalQuaternionJacobian w a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) (OAI.Analysis.Calculus.Current.physicalQuaternionJacobian w a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))))
  t9 : ∀ (d : Nat), Exists fun (c : Real) => And (LT.lt (0 : Real) c) (∀ (a : Real) (τ : Complex) (q : Option (Fin d) → Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → LE.le (Norm.norm τ) (4 : Real) → LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → ∀ (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q), LE.le (HMul.hMul c (HPow.hPow (Norm.norm v) (2 : Nat))) (QuaternionAlgebra.re (dotProduct (Star.star v) (Matrix.mulVec (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10 : Real) a τ q) v))))
  t10 : ∀ {d : Nat} (a : Real) (τ : Complex) (u : Option (Fin d) → Complex), Ne a (0 : Real) → Ne (HAdd.hAdd (HSMul.hSMul (Real.sqrt (2 : Real)) τ) (HSMul.hSMul a (u Option.none))) (0 : Complex) → Ne (OAI.Analysis.Calculus.Current.fiberDenominator fun (i : Fin d) => u (Option.some i)) (0 : Complex) → Eq (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u)) (HSub.hSub (HMul.hMul (100 : Real) (Finset.sum Finset.univ fun (i : Option (Fin d)) => HPow.hPow (Norm.norm (u i)) (2 : Nat))) (1 : Real))
  t11 : ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : AddCommGroup T] (L : AddMonoidHom T E), (∀ (R : Real), Set.Finite (Set.ofPred fun (z : T) => LE.le (Norm.norm (DFunLike.coe L z)) R)) → ∀ {φ : E → Real} {q : Nat}, ContDiff Real (Nat.cast q) φ → HasCompactSupport φ → ContDiff Real (Nat.cast q) (OAI.Analysis.PDE.Variational.discretePeriodization L φ)
  t12 : ContDiff Real (WithTop.some Top.top) OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal
  t13 : ∀ {t : Real}, LE.le (1 : Real) t → Eq (HMul.hMul (OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal t) t) (1 : Real)
  t14 : ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : AddCommGroup T] (L : AddMonoidHom T E), (∀ (R : Real), Set.Finite (Set.ofPred fun (z : T) => LE.le (Norm.norm (DFunLike.coe L z)) R)) → ∀ {φ : E → Real}, HasCompactSupport φ → ∀ (x : E), Summable fun (z : T) => φ (HAdd.hAdd x (DFunLike.coe L z))
  t15 : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement → OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing
  t16 : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement → OAI.Analysis.Fourier.LocalSmoothing.LogarithmicSobolev
  t17 : OAI.Analysis.Fourier.WavePackets.PeriodicLogarithmicRefinement → OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement
  t18 : ∀ {D : Type 0} {ι : Type 0} [inst : Fintype D] [inst_1 : Fintype ι] (m : ι → D → Int), Function.Injective m → ∀ (a : ι → Complex) (i : ι), Eq (UnitAddTorus.mFourierCoeff (DFunLike.coe (OAI.Analysis.PDE.Concentration.torusIndexedWave m a)) (m i)) (a i)
  t19 : ∀ {D : Type 0} {ι : Type 0} [inst : Fintype D] [inst_1 : Fintype ι] (m : ι → D → Int) (a : ι → Complex) (k : D → Int), Not (Membership.mem (Set.range m) k) → Eq (UnitAddTorus.mFourierCoeff (DFunLike.coe (OAI.Analysis.PDE.Concentration.torusIndexedWave m a)) k) (0 : Complex)
  t20 : ∀ {n : Nat}, LE.le (2 : Nat) n → LE.le (1 : Real) (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)
  t21 : ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] (φ : EuclideanSpace Real (Fin n) → Complex) (h t : Real) (m : ι → Fin n → Int), Function.Injective m → ∀ (a : ι → Complex) (x : UnitAddTorus (Fin n)), Eq (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t (DFunLike.coe (OAI.Analysis.PDE.Concentration.torusIndexedWave m a)) x) (Finset.sum Finset.univ fun (i : ι) => HMul.hMul (HMul.hMul (OAI.Analysis.Fourier.WavePackets.periodicSymbol φ h t (m i)) (a i)) (DFunLike.coe (UnitAddTorus.mFourier (m i)) x))
  t22 : ∀ {n : Nat} (φ : OAI.Analysis.Fourier.Wave.Space n → Complex) (h : Real) (μ : MeasureTheory.Measure (Prod Real (UnitAddTorus (Fin n)))) {p C : ENNReal}, Ne p (0 : ENNReal) → (∀ (g : UnitAddTorus (Fin n) → Complex), Measurable g → MeasureTheory.Integrable g MeasureTheory.MeasureSpace.volume → LE.le (MeasureTheory.eLpNorm g p MeasureTheory.MeasureSpace.volume) (1 : ENNReal) → LE.le (MeasureTheory.eLpNorm (fun (q : Prod Real (UnitAddTorus (Fin n))) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h (Prod.fst q) g (Prod.snd q)) p μ) C) → ∀ (f : UnitAddTorus (Fin n) → Complex), Measurable f → MeasureTheory.Integrable f MeasureTheory.MeasureSpace.volume → MeasureTheory.MemLp f p MeasureTheory.MeasureSpace.volume → LE.le (MeasureTheory.eLpNorm (fun (q : Prod Real (UnitAddTorus (Fin n))) => OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h (Prod.fst q) f (Prod.snd q)) p μ) (HMul.hMul C (MeasureTheory.eLpNorm f p MeasureTheory.MeasureSpace.volume))
  t23 : ∀ {d : Nat} {φ : OAI.Analysis.Fourier.Wave.Space (HAdd.hAdd d (1 : Nat)) → Complex}, ContDiff Real (WithTop.some Top.top) φ → HasCompactSupport φ → Not (Membership.mem (tsupport φ) (0 : OAI.Analysis.Fourier.Wave.Space (HAdd.hAdd d (1 : Nat)))) → Exists fun (Ccount : Real) => Exists fun (Ckernel : Real) => Exists fun (γ₀ : Real) => Exists fun (K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)) => And (LT.lt (0 : Real) Ccount) (And (LE.le (0 : Real) Ckernel) (And (LT.lt (0 : Real) γ₀) (And (IsCompact K) (And (∀ (η : OAI.Analysis.Calculus.Current.SpatialSpace d), Membership.mem K η → LT.lt (0 : Real) (OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)) (And (∀ (η : OAI.Analysis.Calculus.Current.SpatialSpace d), Membership.mem K η → LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.gaussianVelocity η)) (1 / 40 : Real)) (∀ (γ : Real), LT.lt (0 : Real) γ → LE.le γ γ₀ → Exists fun (I : Type) => Exists fun (x : Fintype I) => Exists fun (ψ : I → OAI.Analysis.Fourier.Wave.Space (HAdd.hAdd d (1 : Nat)) → Complex) => Exists fun (R : I → LinearIsometryEquiv (RingHom.id Real) (OAI.Analysis.Fourier.Wave.Space (HAdd.hAdd d (1 : Nat))) (OAI.Analysis.Fourier.Wave.Space (HAdd.hAdd d (1 : Nat)))) => And (LE.le (Nat.cast (Fintype.card I)) (HMul.hMul Ccount (HPow.hPow (Inv.inv γ) d))) (And (Eq (fun (ξ : OAI.Analysis.Fourier.Wave.Space (HAdd.hAdd d (1 : Nat))) => Finset.sum Finset.univ fun (i : I) => ψ i ξ) φ) (∀ (i : I), And (ContDiff Real (WithTop.some Top.top) (ψ i)) (And (HasCompactSupport (ψ i)) (And (LE.le (tsupport (ψ i)) (tsupport φ)) (And (LE.le (MeasureTheory.eLpNorm (FourierTransformInv.fourierInv (ψ i)) (1 : ENNReal) MeasureTheory.MeasureSpace.volume) (ENNReal.ofReal Ckernel)) (∀ (ξ : OAI.Analysis.Fourier.Wave.Space (HAdd.hAdd d (1 : Nat))), Membership.mem (tsupport (ψ i)) ξ → And (Membership.mem K (DFunLike.coe (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Concentration.spatialFinIsometry d)) (DFunLike.coe (R i) ξ))) (LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.gaussianVelocity (DFunLike.coe (LinearIsometryEquiv.symm (OAI.Analysis.PDE.Concentration.spatialFinIsometry d)) (DFunLike.coe (R i) ξ)))) (HMul.hMul (HMul.hMul (4 : Real) (Nat.cast d)) γ))))))))))))))
  t24 : ∀ {d : Nat} {a : Real} {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, OAI.Analysis.PDE.Concentration.PacketLocalSmooth d a u → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)}, And (LT.lt a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)))) (LT.lt (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) (4 : Real)) → LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → ContDiffAt Real (WithTop.some Top.top) u x
  t25 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)), Eq (abs (DFunLike.coe LinearMap.det (LinearEquiv.toLinearMap (ContinuousLinearEquiv.toLinearEquiv (OAI.Analysis.PDE.Concentration.physicalCellLatticeMap c R))))) (MeasureTheory.Measure.real MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R))
  t26 :    ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι]
     (R :
       ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))
         (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))))
     (h a : Real),
     LT.lt (0 : Real) h →
       LT.lt (0 : Real) a →
         ∀ (κ cR cI : ι → Real) (v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real) (lam : Real),
           LT.lt (0 : Real) lam →
             ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)),
               LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) →
                 LE.le (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) (4 : Real) →
                   ∀ {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (3 : Nat)) (3 : Nat) → Real},
                     ContDiff Real (3 : WithTop ENat) u →
                       (∀ (j : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)))
                           (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (3 : Nat)),
                           Eq
                             (u
                               (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z
                                 (HAdd.hAdd y
                                   (DFunLike.coe
                                     (OAI.Analysis.PDE.Concentration.spatialFiberEquiv
                                       (OAI.Analysis.PDE.Concentration.sideHundredLattice
                                         (OAI.Analysis.PDE.Concentration.spatialFramePi R)))
                                     (OAI.Analysis.PDE.Dirichlet.coordinateVector
                                       { fst := j, snd := (0 : Fin (3 : Nat)) })))))
                             (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y))) →
                         (∀
                             (y :
                               OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat))
                                 (3 : Nat)),
                             Eq
                                 (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) a
                                   (OAI.Analysis.PDE.Green.energyComplexTime z) y)
                                 (0 : Real) →
                               Eq (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y))
                                 (0 : Real)) →
                           (∀
                               (y :
                                 OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat))
                                   (3 : Nat)),
                               Membership.mem
                                   (Set.image
                                     (DFunLike.coe
                                       (OAI.Analysis.PDE.Concentration.spatialFiberEquiv
                                         (OAI.Analysis.PDE.Concentration.sideHundredLattice
                                           (OAI.Analysis.PDE.Concentration.spatialFramePi R))))
                                     (OAI.Analysis.PDE.Green.physicalSpatialFiber (HAdd.hAdd n (1 : Nat)) a
                                       (OAI.Analysis.PDE.Green.energyComplexTime z)))
                                   y →
                                 LE.le (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y))
                                   (0 : Real)) →
                             (∀
                                 (y :
                                   OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat))
                                     (3 : Nat)),
                                 Membership.mem
                                     (Set.image
                                       (DFunLike.coe
                                         (OAI.Analysis.PDE.Concentration.spatialFiberEquiv
                                           (OAI.Analysis.PDE.Concentration.sideHundredLattice
                                             (OAI.Analysis.PDE.Concentration.spatialFramePi R))))
                                       (OAI.Analysis.PDE.Green.physicalSpatialFiber (HAdd.hAdd n (1 : Nat)) a
                                         (OAI.Analysis.PDE.Green.energyComplexTime z)))
                                     y →
                                   Matrix.PosSemidef
                                     (OAI.LinearAlgebra.Moore.complexify
                                       (OAI.Analysis.PDE.Dirichlet.quaternionHessian
                                         OAI.Analysis.Calculus.Quaternion.threeSlots
                                         (fun
                                             (y :
                                               OAI.Analysis.PDE.Dirichlet.CoordinateSpace
                                                 (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)) =>
                                           HAdd.hAdd
                                             (HMul.hMul lam
                                               (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction
                                                 (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Green.energyComplexTime z) y))
                                             (u
                                               (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z
                                                 y)))
                                         y))) →
                               (∀
                                   (y :
                                     OAI.Analysis.PDE.Dirichlet.CoordinateSpace
                                       (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)),
                                   Membership.mem
                                       (Set.image
                                         (DFunLike.coe
                                           (OAI.Analysis.PDE.Concentration.spatialFiberEquiv
                                             (OAI.Analysis.PDE.Concentration.sideHundredLattice
                                               (OAI.Analysis.PDE.Concentration.spatialFramePi R))))
                                         (OAI.Analysis.PDE.Green.physicalSpatialFiber (HAdd.hAdd n (1 : Nat)) a
                                           (OAI.Analysis.PDE.Green.energyComplexTime z)))
                                       y →
                                     Eq
                                       (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (2 : Nat))
                                         (OAI.Analysis.PDE.Dirichlet.quaternionHessian
                                           OAI.Analysis.Calculus.Quaternion.threeSlots
                                           (fun
                                               (y :
                                                 OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat))
                                                   (3 : Nat)) =>
                                             HAdd.hAdd
                                               (HMul.hMul lam
                                                 (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction
                                                   (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Green.energyComplexTime z) y))
                                               (u
                                                 (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z
                                                   y)))
                                           y))
                                       (HMul.hMul lam
                                         (QuaternionAlgebra.re
                                           (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
                                             (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y)
                                             (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat)))
                                             (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat))))))) →
                                 have X₀ :=
                                   MeasureTheory.integral
                                     (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                                       (Set.image
                                         (DFunLike.coe
                                           (OAI.Analysis.PDE.Concentration.spatialFiberEquiv
                                             (OAI.Analysis.PDE.Concentration.sideHundredLattice
                                               (OAI.Analysis.PDE.Concentration.spatialFramePi R))))
                                         (OAI.Analysis.PDE.Green.physicalSpatialFiber (HAdd.hAdd n (1 : Nat)) a
                                           (OAI.Analysis.PDE.Green.energyComplexTime z))))
                                     fun
                                       (y :
                                         OAI.Analysis.PDE.Dirichlet.CoordinateSpace
                                           (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)) =>
                                     HMul.hMul
                                       (Neg.neg
                                         (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y)))
                                       (QuaternionAlgebra.re
                                         (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
                                           (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y)
                                           (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat)))
                                           (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat)))));
                                 have F :=
                                   OAI.Analysis.PDE.Green.setFiberCombinedEnergy
                                     OAI.Analysis.Calculus.Quaternion.threeSlots lam
                                     (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a)
                                     (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v)
                                     (fun
                                         (x :
                                           OAI.Analysis.PDE.Dirichlet.CoordinateSpace
                                             (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (1 : Nat))
                                             (3 : Nat)) =>
                                       HMul.hMul lam
                                         (OAI.Analysis.PDE.Concentration.physicalBackground (HAdd.hAdd n (1 : Nat)) x))
                                     u z;
                                 And (LE.le (0 : Real) F)
                                   (And
                                     (LE.le
                                       (HMul.hMul
                                         (HDiv.hDiv (HAdd.hAdd (Nat.cast n) (1 : Real))
                                           (HAdd.hAdd (Nat.cast n) (3 : Real)))
                                         X₀)
                                       F)
                                     (LE.le F X₀))
  t27 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) u → ∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (u (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (u x)
  t28 : ∀ {d : Nat} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}, IsCompact K → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)), (∀ (j : Option (Fin d)), LE.le (Norm.norm (DFunLike.coe R (EuclideanSpace.single j (1 : Real)))) (1 : Real)) → ∀ (h : Real), LT.lt (0 : Real) h → LE.le h (1 : Real) → ∀ {ι : Type} [inst : Fintype ι] (_ω : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (m : ι → Option (Fin d) → Int) (a : ι → Complex), Function.Injective m → (∀ (i : ι), Membership.mem K (HSMul.hSMul h (_ω i))) → (∀ (i : ι) (j : Option (Fin d)), Eq (Inner.inner Real (_ω i) (DFunLike.coe R (EuclideanSpace.single j (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m i j)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → (∀ (b : Real), LT.lt b (1 : Real) → Exists fun (x : OAI.Analysis.Calculus.Current.SpatialSpace d) => LT.lt b (HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.finiteWave (fun (i : ι) => HSMul.hSMul (Inv.inv (HMul.hMul (2 : Real) Real.pi)) (_ω i)) a x)) (2 : Nat))) → LE.le (HMul.hMul (MeasureTheory.Measure.real MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) (HPow.hPow h (HAdd.hAdd d (1 : Nat)))) (HMul.hMul C (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) fun (x : OAI.Analysis.Calculus.Current.SpatialSpace d) => HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.finiteWave (fun (i : ι) => HSMul.hSMul (Inv.inv (HMul.hMul (2 : Real) Real.pi)) (_ω i)) a x)) (2 : Nat))))
  t29 : ∀ {d : Nat} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}, IsCompact K → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)), (∀ (j : Option (Fin d)), LE.le (Norm.norm (DFunLike.coe R (EuclideanSpace.single j (1 : Real)))) (1 : Real)) → ∀ (h : Real), LT.lt (0 : Real) h → LE.le h (1 : Real) → ∀ {ι : Type} [inst : Fintype ι] (_ω : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (m : ι → Option (Fin d) → Int), Function.Injective m → (∀ (i : ι), Membership.mem K (HSMul.hSMul h (_ω i))) → (∀ (i : ι) (j : Option (Fin d)), Eq (Inner.inner Real (_ω i) (DFunLike.coe R (EuclideanSpace.single j (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m i j)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → LE.le (HMul.hMul (Nat.cast (Fintype.card ι)) (HPow.hPow h (HAdd.hAdd d (1 : Nat)))) C)
  t30 : ∀ {d : Nat} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}, IsCompact K → Exists fun (F : Real) => And (LT.lt (0 : Real) F) (∀ {h κ : Real} (v : Fin d → Real), LT.lt (0 : Real) h → LT.lt (0 : Real) κ → Membership.mem K (HSMul.hSMul h (OAI.Analysis.PDE.Concentration.packetSpatialFrequency κ v)) → LE.le κ (HDiv.hDiv F h))
  t31 : ∀ {ι : Type 0} [inst : Fintype ι] [inst_1 : DecidableEq ι] [Nonempty ι] (A : Matrix ι ι (Quaternion Real)), Matrix.IsHermitian A → ∀ {c : Real}, LE.le (0 : Real) c → (∀ (v : ι → Quaternion Real), LE.le (HMul.hMul c (HPow.hPow (Norm.norm v) (2 : Nat))) (QuaternionAlgebra.re (dotProduct (Star.star v) (Matrix.mulVec A v)))) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub A (HSMul.hSMul (HDiv.hDiv c (Nat.cast (Fintype.card ι))) (1 : Matrix ι ι (Quaternion Real)))))
  t32 : ∀ {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real} {a : Real}, ContDiffOn Real (WithTop.some Top.top) f (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) → ContDiffOn Real (WithTop.some Top.top) (Function.comp f (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv)) (OAI.Analysis.PDE.Concentration.cylinderAnnulus a)
  t33 : ∀ {d m : Nat} {ι : Type 0} [inst : Fintype ι] (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → LT.lt (0 : Real) a → ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (e : Fin (3 : Nat) → Quaternion Real) (lam : Real) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, OAI.Analysis.PDE.Concentration.PacketLocalSmooth d a u → (∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (u (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (u x)) → ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v) (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.physicalBackground d x)) u) (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
  t34 : ∀ {f : OAI.Analysis.PDE.Concentration.CylinderSpace → Real}, ContDiff Real (WithTop.some Top.top) f → ContDiff Real (WithTop.some Top.top) fun (p : Prod Real Real) => OAI.Analysis.PDE.Concentration.cylinderAngularAverage f (Prod.fst p) (Prod.snd p)
  t35 : ∀ {f : OAI.Analysis.PDE.Concentration.CylinderSpace → Real}, ContDiff Real (WithTop.some Top.top) f → ∀ (r : Real), ContDiff Real (WithTop.some Top.top) fun (p : Prod Real Real) => f (OAI.Analysis.PDE.Concentration.cylinderPoint (Prod.fst p) r (Prod.snd p))
  t36 : ∀ (d : Nat) (a : Real) (ha : LT.lt (0 : Real) a), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground d a ha)
  t37 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → ∀ (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin d → Real), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
  t38 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin d → Real), (∀ (i : ι), LE.le (0 : Real) (κ i)) → ContDiff Real (WithTop.some Top.top) fun (p : Prod Real (OAI.Analysis.Calculus.Current.SpatialSpace d)) => OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (OAI.Analysis.PDE.Concentration.physicalNullTime d (Prod.fst p)) (Prod.snd p)
  t39 : ∀ (t r θ : Real), Eq (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderComplexEquiv (OAI.Analysis.PDE.Concentration.cylinderPoint t r θ)) { fst := t, snd := OpenPartialHomeomorph.toFun' (OpenPartialHomeomorph.symm Complex.polarCoord) { fst := r, snd := θ } }
  t40 : ∀ {t₀ t₁ a b t r θ : Real}, Membership.mem (Set.Icc t₀ t₁) t → Membership.mem (Set.Icc a b) r → LE.le (0 : Real) r → Membership.mem (OAI.Analysis.PDE.Concentration.cylinderShell t₀ t₁ a b) (OAI.Analysis.PDE.Concentration.cylinderPoint t r θ)
  t41 : ∀ (x : OAI.Analysis.PDE.Concentration.CylinderSpace), Eq (OAI.Analysis.PDE.Green.energyComplexTime (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv x)) (Prod.snd (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderComplexEquiv x))
  t42 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] {K U : Set E}, IsCompact K → IsOpen U → LE.le K U → Exists fun (f : E → Complex) => And (ContDiff Real (WithTop.some Top.top) f) (And (HasCompactSupport f) (And (LE.le (tsupport f) U) (∀ (x : E), Membership.mem K x → Eq (f x) (1 : Complex))))
  t43 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] {f : E → Real} {K U : Set E}, IsClosed K → IsOpen U → LE.le K U → ContDiffOn Real (WithTop.some Top.top) f U → Exists fun (F : E → Real) => And (ContDiff Real (WithTop.some Top.top) F) (∀ (x : E), Membership.mem K x → Filter.EventuallyEq (nhds x) F f)
  t44 : Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (a : Real), LT.lt (0 : Real) a → LE.le (HMul.hMul (4 : Real) a) (1 : Real) → ∀ (F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real), ContDiffOn Real (WithTop.some Top.top) F (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) → ∀ (δ : Real), LE.le (0 : Real) δ → (∀ (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real), ContDiff Real (WithTop.some Top.top) η → HasCompactSupport η → LE.le (tsupport η) (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) → (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le (0 : Real) (η z)) → LE.le (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) => HMul.hMul (Laplacian.laplacian η z) (F z)) (HMul.hMul δ (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) => η z))) → (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) z → LE.le (0 : Real) (F z)) → ∀ (θ : Real), LE.le (intervalIntegral (fun (t : Real) => intervalIntegral (fun (φ : Real) => F (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv (OAI.Analysis.PDE.Concentration.cylinderPoint t (HMul.hMul (2 : Real) a) φ))) (0 : Real) (HMul.hMul (2 : Real) Real.pi) MeasureTheory.MeasureSpace.volume) (1 : Real) (2 : Real) MeasureTheory.MeasureSpace.volume) (HMul.hMul (HMul.hMul C (HPow.hPow (HAdd.hAdd (1 : Real) (abs (Real.log (HMul.hMul (2 : Real) a)))) (3 : Nat))) (HAdd.hAdd (F (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv (OAI.Analysis.PDE.Concentration.cylinderPoint (0 : Real) (HMul.hMul (4 : Real) a) θ))) (HMul.hMul (4 : Real) δ))))
  t45 :    Exists fun (C : Real) =>
     And (LT.lt (0 : Real) C)
       (∀ (d : Nat) (ι : Type) [inst : Fintype ι]
         (R :
           ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d)
             (OAI.Analysis.Calculus.Current.SpatialSpace d))
         (h a : Real),
         LT.lt (0 : Real) h →
           LT.lt (0 : Real) a →
             LE.le (HMul.hMul (4 : Real) a) (1 : Real) →
               ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (e : Fin (3 : Nat) → Quaternion Real) (lam : Real)
                 (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real),
                 ContDiff Real (WithTop.some Top.top) u →
                   have F :=
                     OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
                       (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a)
                       (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v)
                       (fun
                           (x :
                             OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat))
                               (3 : Nat)) =>
                         HMul.hMul lam (OAI.Analysis.PDE.Concentration.physicalBackground d x))
                       u;
                   ∀ (δ : Real),
                     LE.le (0 : Real) δ →
                       (∀ (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real),
                           ContDiff Real (WithTop.some Top.top) η →
                             HasCompactSupport η →
                               LE.le (tsupport η) (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) →
                                 (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)),
                                     LE.le (0 : Real) (η z)) →
                                   LE.le
                                     (MeasureTheory.integral MeasureTheory.MeasureSpace.volume
                                       fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) =>
                                       HMul.hMul (Laplacian.laplacian η z) (F z))
                                     (HMul.hMul δ
                                       (MeasureTheory.integral MeasureTheory.MeasureSpace.volume
                                         fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) =>
                                         η z))) →
                         (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)),
                             Membership.mem (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) z →
                               LE.le (0 : Real) (F z)) →
                           ∀ (θ : Real),
                             LE.le
                               (intervalIntegral
                                 (fun (t : Real) =>
                                   intervalIntegral
                                     (fun (φ : Real) =>
                                       F
                                         (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv
                                           (OAI.Analysis.PDE.Concentration.cylinderPoint t (HMul.hMul (2 : Real) a) φ)))
                                     (0 : Real) (HMul.hMul (2 : Real) Real.pi) MeasureTheory.MeasureSpace.volume)
                                 (1 : Real) (2 : Real) MeasureTheory.MeasureSpace.volume)
                               (HMul.hMul
                                 (HMul.hMul C
                                   (HPow.hPow (HAdd.hAdd (1 : Real) (abs (Real.log (HMul.hMul (2 : Real) a)))) (3 : Nat)))
                                 (HAdd.hAdd
                                   (F
                                     (DFunLike.coe OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv
                                       (OAI.Analysis.PDE.Concentration.cylinderPoint (0 : Real) (HMul.hMul (4 : Real) a)
                                         θ)))
                                   (HMul.hMul (4 : Real) δ))))
  t46 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) {a : Real}, LT.lt (0 : Real) a → ∀ {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, OAI.Analysis.PDE.Concentration.PacketLocalSmooth d a u → (∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (u (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (u x)) → ∀ {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))}, IsCompact T → (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem T z → And (LT.lt a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z))) (LT.lt (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) (4 : Real))) → Exists fun (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real) => And (ContDiff Real (WithTop.some Top.top) g) (And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) g) (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)), Membership.mem T (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) x) → LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → Filter.EventuallyEq (nhds x) g u))
  t47 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [FiniteDimensional Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {U : Set E}, IsOpen U → (∀ (x : E), Membership.mem C (Prod.snd (DFunLike.coe e x)) → Membership.mem U x) → ∀ (u : E → Real), ContDiffOn Real (WithTop.some Top.top) u U → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u → Exists fun (g : E → Real) => And (ContDiff Real (WithTop.some Top.top) g) (And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g) (∀ (x : E), Membership.mem C (Prod.snd (DFunLike.coe e x)) → Filter.EventuallyEq (nhds x) g u))
  t48 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (a : Real) (ha : LT.lt (0 : Real) a) (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground d a ha (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground d a ha x)
  t49 : ∀ {d : Nat} (a : Real) (ha : LT.lt (0 : Real) a) (lam : Real), LE.le (0 : Real) lam → ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), LE.le (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real) → Exists fun (w : Fin (HAdd.hAdd d (1 : Nat)) → Quaternion Real) => Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground d a ha (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y))) y) (OAI.Analysis.Calculus.Quaternion.outer w)
  t50 : ∀ {d : Nat} (a : Real) (ha : LT.lt (0 : Real) a) (lam : Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), LE.le a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) → LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground d a ha y)) x) (HSMul.hSMul lam (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalBackground d) x))
  t51 : ∀ {d m : Nat} {ι : Type 0} [inst : Fintype ι] (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real) (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (j : Fin (HAdd.hAdd d (1 : Nat))), (∀ (k : ι), Exists fun (l : Int) => Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ k) (v k)) (DFunLike.coe R (EuclideanSpace.single (DFunLike.coe (finSuccEquiv d) j) (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast l) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v x)
  t52 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → ∀ (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Matrix.IsHermitian (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v x)
  t53 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real) (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (e : Fin (3 : Nat) → Quaternion Real) (lam : Real) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → Eq (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v) (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground d a ha x)) u z) (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v) (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.physicalBackground d x)) u z)
  t54 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real) (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), LE.le a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) → LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → And (Filter.EventuallyEq (nhds x) (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v) (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v)) (Filter.EventuallyEq (nhds x) (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground d a ha) (OAI.Analysis.PDE.Concentration.physicalBackground d))
  t55 : ∀ (d : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x) { fst := OAI.Analysis.PDE.Green.energyComplexTime (Prod.fst (Prod.snd (DFunLike.coe (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) x))), snd := Prod.snd (Prod.snd (DFunLike.coe (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) x)) }
  t56 : ∀ (d : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (Prod.fst (Prod.snd (DFunLike.coe (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) x))) (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) x)
  t57 : ∀ (d : Nat) (p : Fin (HAdd.hAdd d (1 : Nat)) → Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (q : Option (Fin d) → Complex), Eq (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d)) { fst := p, snd := { fst := z, snd := q } }) (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d p q))
  t58 : ∀ {d : Nat} {h : Real}, LE.le (0 : Real) h → ∀ (η : OAI.Analysis.Calculus.Current.SpatialSpace d), Eq (OAI.Analysis.PDE.Concentration.gaussianFrequencyK (HSMul.hSMul h η)) (HMul.hMul h (OAI.Analysis.PDE.Concentration.gaussianFrequencyK η))
  t59 : ∀ (d : Nat) {h L V E C : Real}, LT.lt (0 : Real) h → LE.le h (1 : Real) → LE.le (1 : Real) L → LE.le (0 : Real) V → LE.le (0 : Real) E → LE.le (0 : Real) C → LE.le (HMul.hMul V (HPow.hPow h (HAdd.hAdd d (1 : Nat)))) (HMul.hMul C E) → LE.le (HMul.hMul V (HPow.hPow h (HMul.hMul (50 : Nat) (HAdd.hAdd d (1 : Nat))))) (HMul.hMul C (HMul.hMul (HMul.hMul (HPow.hPow h (2 : Nat)) (HPow.hPow L (HAdd.hAdd d (2 : Nat)))) E))
  t60 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → LT.lt (0 : Real) a → ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → ∀ {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat) → Real}, ContinuousOn u (Set.ofPred fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => LE.le (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real)) → MeasureTheory.IntegrableOn (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => HMul.hMul (Neg.neg (u y)) (QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y) (0 : Fin (HAdd.hAdd d (2 : Nat))) (0 : Fin (HAdd.hAdd d (2 : Nat)))))) (Set.image (DFunLike.coe (OAI.Analysis.PDE.Concentration.spatialFiberEquiv (OAI.Analysis.PDE.Concentration.sideHundredLattice (OAI.Analysis.PDE.Concentration.spatialFramePi R)))) (OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z))) MeasureTheory.MeasureSpace.volume
  t61 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → Real), Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.closedPhysicalSpatialCell R)) fun (x : OAI.Analysis.Calculus.Current.SpatialSpace d) => f x) (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) fun (x : OAI.Analysis.Calculus.Current.SpatialSpace d) => f x)
  t62 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (m : ι → Option (Fin d) → Int), (∀ (j : ι) (i : Option (Fin d)), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ j) (v j)) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m j i)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → ∀ (x : OAI.Analysis.Calculus.Current.Index d → Real) (F : Complex → Real), Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) fun (y : OAI.Analysis.Calculus.Current.SpatialSpace d) => F (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v x y)) (HMul.hMul (abs (DFunLike.coe LinearMap.det (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Concentration.spatialCellMap R)))) (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (z : UnitAddTorus (Option (Fin d))) => F (DFunLike.coe (OAI.Analysis.PDE.Concentration.torusPacket κ cR cI v m x) z)))
  t63 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (a : Real) (τ : Complex), MeasurableSet (Set.ofPred fun (q : Option (Fin d) → Complex) => LT.lt (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real)) → ∀ {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat) → Real}, MeasureTheory.IntegrableOn f (Set.image (DFunLike.coe (OAI.Analysis.PDE.Concentration.spatialFiberEquiv (OAI.Analysis.PDE.Concentration.sideHundredLattice (OAI.Analysis.PDE.Concentration.spatialFramePi R)))) (OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ)) MeasureTheory.MeasureSpace.volume → Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.image (DFunLike.coe (OAI.Analysis.PDE.Concentration.spatialFiberEquiv (OAI.Analysis.PDE.Concentration.sideHundredLattice (OAI.Analysis.PDE.Concentration.spatialFramePi R)))) (OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ))) fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => f y) (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.ofPred fun (q : Option (Fin d) → Complex) => LT.lt (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))) fun (q : Option (Fin d) → Complex) => MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) fun (x : OAI.Analysis.Calculus.Current.SpatialSpace d) => f (OAI.Analysis.PDE.Concentration.spatialPacketEmbedding d x q))
  t64 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin d → Real) {s : Real}, LE.le (0 : Real) s → ∀ (q : Real) (x : OAI.Analysis.Calculus.Current.Index d → Real) (μ : MeasureTheory.Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)), Eq (MeasureTheory.integral μ fun (y : OAI.Analysis.Calculus.Current.SpatialSpace d) => HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ (fun (i : ι) => HMul.hMul s (cR i)) (fun (i : ι) => HMul.hMul s (cI i)) v x y)) q) (HMul.hMul (HPow.hPow s q) (MeasureTheory.integral μ fun (y : OAI.Analysis.Calculus.Current.SpatialSpace d) => HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v x y)) q))
  t65 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (m : ι → Option (Fin d) → Int), Function.Injective m → (∀ (j : ι) (i : Option (Fin d)), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ j) (v j)) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m j i)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → ∀ (x : OAI.Analysis.Calculus.Current.Index d → Real), Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) fun (y : OAI.Analysis.Calculus.Current.SpatialSpace d) => HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v x y)) (2 : Nat)) (HMul.hMul (abs (DFunLike.coe LinearMap.det (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Concentration.spatialCellMap R)))) (Finset.sum Finset.univ fun (j : ι) => HPow.hPow (Norm.norm ({ re := cR j, im := cI j  } : Complex)) (2 : Nat)))
  t66 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin d → Real) {s : Real}, LE.le (0 : Real) s → ∀ (x : OAI.Analysis.Calculus.Current.Index d → Real) (μ : MeasureTheory.Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)), Eq (MeasureTheory.integral μ fun (y : OAI.Analysis.Calculus.Current.SpatialSpace d) => HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ (fun (i : ι) => HMul.hMul s (cR i)) (fun (i : ι) => HMul.hMul s (cI i)) v x y)) (2 : Nat)) (HMul.hMul (HPow.hPow s (2 : Nat)) (MeasureTheory.integral μ fun (y : OAI.Analysis.Calculus.Current.SpatialSpace d) => HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v x y)) (2 : Nat)))
  t67 : ∀ {ι : Type 0} [inst : Fintype ι] {m : Nat} (c : Equiv ι (Fin (HAdd.hAdd m (1 : Nat)))) (L : ContinuousLinearEquiv (RingHom.id Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real)) (a b : Fin (HAdd.hAdd m (1 : Nat)) → Real), Bornology.IsBounded (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c L a b)
  t68 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)), IsCompact (OAI.Analysis.PDE.Concentration.closedPhysicalSpatialCell R)
  t69 : ∀ (t₀ t₁ a b : Real), IsCompact (OAI.Analysis.PDE.Concentration.cylinderShell t₀ t₁ a b)
  t70 : ∀ (d : Nat) (a : Real), LT.lt (0 : Real) a → ∀ {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))}, IsCompact T → (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem T z → LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z))) → IsCompact (OAI.Analysis.PDE.Concentration.packetCompactTransverse d a T)
  t71 : ∀ (a : Real), IsOpen (OAI.Analysis.PDE.Concentration.cylinderAnnulus a)
  t72 : ∀ (a : Real), IsOpen (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
  t73 : ∀ (d : Nat) {h : Real}, LT.lt (0 : Real) h → LT.lt (0 : Real) (OAI.Analysis.PDE.Concentration.largeBackground d h)
  t74 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, (∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (u (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (u x)) → ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)
  t75 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {W : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {f : E → W}, (∀ (i : ι), Function.Periodic f (DFunLike.coe (ContinuousLinearEquiv.symm e) { fst := DFunLike.coe b i, snd := (0 : V) })) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f
  t76 : ∀ {D : Type 0} {E : Type 0} [inst : Fintype D] [inst_1 : Fintype E] (e : Equiv D E) (m : E → Int) (x : UnitAddTorus D), Eq (DFunLike.coe (UnitAddTorus.mFourier fun (i : D) => m (DFunLike.coe e i)) x) (DFunLike.coe (UnitAddTorus.mFourier m) fun (i : E) => x (DFunLike.coe (Equiv.symm e) i))
  t77 : ∀ {ι : Type 0} [inst : Fintype ι] {m : Nat} (c : Equiv ι (Fin (HAdd.hAdd m (1 : Nat)))) (L : ContinuousLinearEquiv (RingHom.id Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real)) (a b : Fin (HAdd.hAdd m (1 : Nat)) → Real), MeasurableSet (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c L a b)
  t78 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin d → Real) (y : OAI.Analysis.Calculus.Current.SpatialSpace d), LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (0 : OAI.Analysis.Calculus.Current.Index d → Real) y)) (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v)
  t79 : ∀ {d : Nat} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}, IsCompact K → (∀ (η : OAI.Analysis.Calculus.Current.SpatialSpace d), Membership.mem K η → LT.lt (0 : Real) (OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)) → (∀ (η : OAI.Analysis.Calculus.Current.SpatialSpace d), Membership.mem K η → LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.gaussianVelocity η)) (1 / 40 : Real)) → ∀ (J : Nat), Exists fun (h₀ : Real) => Exists fun (B : Real) => And (LT.lt (0 : Real) h₀) (And (LE.le h₀ (1 : Real)) (And (LT.lt (0 : Real) B) (∀ (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)), (∀ (j : Option (Fin d)), LE.le (Norm.norm (DFunLike.coe R (EuclideanSpace.single j (1 : Real)))) (1 : Real)) → ∀ {ι : Type} [inst : Fintype ι] (h L : Real) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (m : ι → Option (Fin d) → Int), LT.lt (0 : Real) h → LE.le h h₀ → LE.le (1 : Real) L → LE.le (HMul.hMul B (Real.log (Inv.inv h))) L → Function.Injective m → (∀ (j : ι), LT.lt (0 : Real) (κ j)) → (∀ (j : ι) (i : Option (Fin d)), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ j) (v j)) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m j i)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → (∀ (j : ι), Membership.mem K (HSMul.hSMul h (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ j) (v j)))) → (∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace d), LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (0 : OAI.Analysis.Calculus.Current.Index d → Real) y)) (1 : Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), LE.le (HMul.hMul h L) (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) → Eq (OAI.Analysis.PDE.Green.physicalFullDefining d (HMul.hMul h L) x) (0 : Real) → LE.le (Norm.norm (Matrix.vecMul (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d (HMul.hMul h L)) x)) (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h (HMul.hMul h L) κ cR cI v x))) (HMul.hMul (HMul.hMul (HMul.hMul (40 : Real) (HAdd.hAdd (Nat.cast d) (2 : Real))) (HPow.hPow (HAdd.hAdd (Nat.cast d) (1 : Real)) (2 : Nat))) (HPow.hPow h J)))))
  t80 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin d → Real), LT.lt (0 : Real) (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v) → ∀ {b : Real}, LT.lt b (1 : Real) → Exists fun (y : OAI.Analysis.Calculus.Current.SpatialSpace d) => LT.lt b (HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ (fun (i : ι) => HMul.hMul (Inv.inv (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v)) (cR i)) (fun (i : ι) => HMul.hMul (Inv.inv (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v)) (cI i)) v (0 : OAI.Analysis.Calculus.Current.Index d → Real) y)) (2 : Nat))
  t81 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin d → Real), LT.lt (0 : Real) (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v) → ∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace d), LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ (fun (i : ι) => HMul.hMul (Inv.inv (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v)) (cR i)) (fun (i : ι) => HMul.hMul (Inv.inv (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v)) (cI i)) v (0 : OAI.Analysis.Calculus.Current.Index d → Real) y)) (1 : Real)
  t82 : ∀ {d : Nat} (R : LinearIsometryEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (m : Fin (HAdd.hAdd d (1 : Nat)) → Int) (i : Option (Fin d)), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R m) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m (DFunLike.coe (Equiv.symm (finSuccEquiv d)) i))) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))
  t83 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) a → ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (e : Fin (3 : Nat) → Quaternion Real) (lam : Real) {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) (0 : Real) → Filter.EventuallyEq (nhds (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) u g) → Eq (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v) (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.physicalBackground d x)) u z) (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v) (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.physicalBackground d x)) g z)
  t84 : ∀ {d : Nat} (lam : Real) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) u → ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Ne (OAI.Analysis.PDE.Concentration.physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) (0 : Complex) → Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => HAdd.hAdd (HMul.hMul lam (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) w)) (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z w))) y) (Matrix.submatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => HAdd.hAdd (HMul.hMul lam (OAI.Analysis.PDE.Concentration.physicalBackground d x)) (u x)) (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) Fin.succ Fin.succ)
  t85 : ∀ {d : Nat} (lam : Real) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), ContDiffAt Real (2 : WithTop ENat) u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y) → Ne (OAI.Analysis.PDE.Concentration.physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) (0 : Complex) → Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => HAdd.hAdd (HMul.hMul lam (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) w)) (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z w))) y) (Matrix.submatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => HAdd.hAdd (HMul.hMul lam (OAI.Analysis.PDE.Concentration.physicalBackground d x)) (u x)) (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) Fin.succ Fin.succ)
  t86 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (m : ι → Option (Fin d) → Int), (∀ (j : ι) (i : Option (Fin d)), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ j) (v j)) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m j i)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → Eq (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v) (Norm.norm (OAI.Analysis.PDE.Concentration.torusPacket κ cR cI v m (0 : OAI.Analysis.Calculus.Current.Index d → Real)))
  t87 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin d → Real), LE.le (0 : Real) (OAI.Analysis.PDE.Concentration.packetSupNorm κ cR cI v)
  t88 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (m : ι → Option (Fin d) → Int), Function.Injective m → (∀ (j : ι) (i : Option (Fin d)), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ j) (v j)) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m j i)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → (∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace d), LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (0 : OAI.Analysis.Calculus.Current.Index d → Real) y)) (1 : Real)) → ∀ (k : ι), LE.le (Norm.norm ({ re := cR k, im := cI k  } : Complex)) (1 : Real)
  t89 : ∀ {d : Nat} (η : OAI.Analysis.Calculus.Current.SpatialSpace d), LT.lt (0 : Real) (OAI.Analysis.PDE.Concentration.gaussianFrequencyK η) → Eq (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (OAI.Analysis.PDE.Concentration.gaussianFrequencyK η) (OAI.Analysis.PDE.Concentration.realGaussianVelocity η)) η
  t90 : ∀ {n : Nat} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))}, IsCompact K → (∀ (η : OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))), Membership.mem K η → LT.lt (0 : Real) (OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)) → ∀ (A : Real), LE.le (0 : Real) A → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))), (∀ (j : Option (Fin (HAdd.hAdd n (1 : Nat)))), LE.le (Norm.norm (DFunLike.coe R (EuclideanSpace.single j (1 : Real)))) (1 : Real)) → ∀ (h L : Real), LT.lt (0 : Real) h → LE.le h (1 : Real) → LE.le (1 : Real) L → ∀ {ι : Type} [inst : Fintype ι] (κ cR cI : ι → Real) (v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real) (m : ι → Option (Fin (HAdd.hAdd n (1 : Nat))) → Int), Function.Injective m → (∀ (k : ι), LT.lt (0 : Real) (κ k)) → (∀ (k : ι) (i : Option (Fin (HAdd.hAdd n (1 : Nat)))), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ k) (v k)) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m k i)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → (∀ (k : ι), Membership.mem K (HSMul.hSMul h (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ k) (v k)))) → (∀ (k : ι), LE.le (HMul.hMul (Real.sqrt L) (Norm.norm (OAI.Analysis.PDE.Concentration.gaussianVelocity (HSMul.hSMul h (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ k) (v k)))))) A) → (∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))), LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (0 : OAI.Analysis.Calculus.Current.Index (HAdd.hAdd n (1 : Nat)) → Real) y)) (1 : Real)) → (∀ (b : Real), LT.lt b (1 : Real) → Exists fun (y : OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) => LT.lt b (HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (0 : OAI.Analysis.Calculus.Current.Index (HAdd.hAdd n (1 : Nat)) → Real) y)) (2 : Nat))) → ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Eq (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := (0 : Fin (3 : Nat)) }) (0 : (fun (x : Prod (Fin (1 : Nat)) (Fin (3 : Nat))) => Real) { fst := (0 : Fin (1 : Nat)), snd := (0 : Fin (3 : Nat)) }) → LE.le (HMul.hMul h L) (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → LE.le (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) (HMul.hMul (4 : Real) (HMul.hMul h L)) → ∀ (basis : Module.Basis (Fin (HAdd.hAdd n (2 : Nat))) Real (Fin (HAdd.hAdd n (2 : Nat)) → Real)) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (3 : Nat) → Real) (lam : Real), LE.le (0 : Real) lam → ContDiffOn Real (2 : WithTop ENat) u (Set.ofPred fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (3 : Nat)) => LT.lt (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) (HMul.hMul h L) (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real)) → ContinuousOn u (Set.ofPred fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (3 : Nat)) => LE.le (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) (HMul.hMul h L) (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (HAdd.hAdd n (1 : Nat))) basis u → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)), Eq (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) (HMul.hMul h L) (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real) → Eq (u y) (0 : Real)) → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)), LT.lt (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) (HMul.hMul h L) (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real) → LE.le (u y) (0 : Real)) → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)), LT.lt (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) (HMul.hMul h L) (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (2 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (3 : Nat)) => HAdd.hAdd (HMul.hMul lam (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Green.energyComplexTime z) w)) (u w)) y)) (HMul.hMul lam (QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h (HMul.hMul h L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat))) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat))))))) → LE.le (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.ofPred fun (q : Option (Fin (HAdd.hAdd n (1 : Nat))) → Complex) => LT.lt (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) (HMul.hMul h L) (OAI.Analysis.PDE.Green.energyComplexTime z) q) (0 : Real))) fun (q : Option (Fin (HAdd.hAdd n (1 : Nat))) → Complex) => MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) fun (y : OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) => HMul.hMul (Neg.neg (u (OAI.Analysis.PDE.Concentration.spatialPacketEmbedding (HAdd.hAdd n (1 : Nat)) y q))) (QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h (HMul.hMul h L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z (OAI.Analysis.PDE.Concentration.spatialPacketEmbedding (HAdd.hAdd n (1 : Nat)) y q)) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat))) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat)))))) (HMul.hMul (HMul.hMul (HMul.hMul C (HPow.hPow h (2 : Nat))) (HPow.hPow L (HAdd.hAdd (HAdd.hAdd (Nat.cast n) (4 : Real)) (HDiv.hDiv (Nat.cast (OAI.Analysis.PDE.Concentration.gaussianDerivativeOrder (HAdd.hAdd n (1 : Nat)))) (HAdd.hAdd (Nat.cast n) (1 : Real)))))) (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) fun (y : OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) => HPow.hPow (Norm.norm (OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (0 : OAI.Analysis.Calculus.Current.Index (HAdd.hAdd n (1 : Nat)) → Real) y)) (2 : Nat))))
  t91 : ∀ {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))} (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η) (hcap : ∀ η ∈ K, ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A), ∃ c h₀ L₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)), (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) → ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L → ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m → (∀ k, 0 < κ k) → (∀ k i, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) → (∀ k, h • OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ k) (v k) ∈ K) → (∀ k, Real.sqrt L * ‖OAI.Analysis.PDE.Concentration.gaussianVelocity (h • OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ k) (v k))‖ ≤ A) → (∀ y, ‖OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v 0 y‖ ≤ 1) → ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ → ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) → ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ, ContDiffOn ℝ 2 u {x | OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} → ContinuousOn u {x | OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0} → (∀ x, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 → u x ≤ 0) → (∀ x, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w => OAI.Analysis.PDE.Concentration.largeBackground (n + 1) h * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x)).PosSemidef) → (∀ x, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w => OAI.Analysis.PDE.Concentration.largeBackground (n + 1) h * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x) = OAI.Analysis.PDE.Concentration.largeBackground (n + 1) h * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) → c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (OAI.Analysis.PDE.Concentration.gaussianDerivativeOrder (n + 1) : ℝ)) * (∫ y in OAI.Analysis.PDE.Concentration.physicalSpatialCell R, ‖OAI.Analysis.PDE.Concentration.packetBaseWave κ cR cI v (OAI.Analysis.PDE.Concentration.physicalNullTime (n + 1) (z (0, 0))) y‖ ^ (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤ ∫ x in OAI.Analysis.PDE.Concentration.spatialFiberEquiv (OAI.Analysis.PDE.Concentration.sideHundredLattice (OAI.Analysis.PDE.Concentration.spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z), (-u x) * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re
  t92 : ∀ {d : Nat} {h κ : Real} (v : Fin d → Real), LT.lt (0 : Real) h → LT.lt (0 : Real) κ → LE.le (Norm.norm (OAI.Analysis.PDE.Concentration.gaussianVelocity (HSMul.hSMul h (OAI.Analysis.PDE.Concentration.packetSpatialFrequency κ v)))) (1 / 40 : Real) → LE.le (Finset.sum Finset.univ fun (i : Fin d) => HPow.hPow (abs (v i)) (2 : Nat)) (1 / 1600 : Real)
  t93 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : LinearIsometryEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (m : ι → Option (Fin d) → Int), Function.Injective m → (∀ (i : ι), LE.le (0 : Real) (κ i)) → (∀ (j : ι) (i : Option (Fin d)), Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ j) (v j)) (DFunLike.coe R (EuclideanSpace.single i (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast (m j i)) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → ∀ (φ : EuclideanSpace Real (Fin (HAdd.hAdd d (1 : Nat))) → Complex) (h t : Real), (∀ (j : ι), Eq (φ (HSMul.hSMul h (OAI.Analysis.Fourier.WavePackets.periodicFrequency fun (i : Fin (HAdd.hAdd d (1 : Nat))) => m j (DFunLike.coe (finSuccEquiv d) i)))) (1 : Complex)) → ∀ (x : UnitAddTorus (Fin (HAdd.hAdd d (1 : Nat)))), Eq (OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t (DFunLike.coe (OAI.Analysis.PDE.Concentration.torusIndexedWave (fun (j : ι) (i : Fin (HAdd.hAdd d (1 : Nat))) => m j (DFunLike.coe (finSuccEquiv d) i)) fun (j : ι) => HAdd.hAdd (Complex.ofReal (cR j)) (HMul.hMul (Complex.ofReal (cI j)) Complex.I))) x) (DFunLike.coe (OAI.Analysis.PDE.Concentration.torusPacket κ cR cI v m (OAI.Analysis.PDE.Concentration.physicalNullTime d t)) fun (i : Option (Fin d)) => x (DFunLike.coe (Equiv.symm (finSuccEquiv d)) i))
  t94 : ∀ {d : Nat} (cR cI : Real) (L x : OAI.Analysis.Calculus.Current.Index d → Real), Eq (OAI.Analysis.Calculus.Current.phaseComplex cR cI L x) (HMul.hMul (HAdd.hAdd (Complex.ofReal cR) (HMul.hMul (Complex.ofReal cI) Complex.I)) (Complex.exp (HMul.hMul (Complex.ofReal (OAI.Analysis.Calculus.Current.phaseArgument L x)) Complex.I)))
  t95 : ∀ (d : Nat) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Eq (OAI.Analysis.PDE.Concentration.physicalBackground d (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) y)
  t96 : ∀ {d : Nat} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Ne (OAI.Analysis.PDE.Concentration.physicalNullHeight d x) (0 : Complex) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalBackground d) x))
  t97 : ∀ (d : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Ne (Prod.snd (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d x) Option.none) (0 : Complex) → Eq (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd d (2 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalBackground d) x)) (0 : Real)
  t98 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → Ne a (0 : Real) → ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Ne (Prod.snd (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d x) Option.none) (0 : Complex) → Eq (HMul.hMul (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalBackground d) x) (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v x)) (0 : Matrix (Fin (HAdd.hAdd d (2 : Nat))) (Fin (HAdd.hAdd d (2 : Nat))) (Quaternion Real))
  t99 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (r : Prod Complex (Option (Fin d) → Complex) → Real) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real) (k : Nat) (x : Fin (HAdd.hAdd m (1 : Nat)) → Real), Eq (HMul.hMul (OAI.Analysis.PDE.Green.normalCutoffWeight (r (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Green.euclideanCoordinates c)) (DFunLike.coe (OAI.Analysis.PDE.Concentration.physicalCellLatticeMap c R) x)))) k) (Norm.norm (η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Green.euclideanCoordinates c)) (DFunLike.coe (OAI.Analysis.PDE.Concentration.physicalCellLatticeMap c R) x)))))) (HMul.hMul (OAI.Analysis.PDE.Green.normalCutoffWeight (r (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Green.euclideanCoordinates c)) x))) k) (Norm.norm (η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Green.euclideanCoordinates c)) x)))))
  t100 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, (∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (u (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (u x)) → ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (j : Fin (HAdd.hAdd d (1 : Nat))) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Eq (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z (HAdd.hAdd y (DFunLike.coe (OAI.Analysis.PDE.Concentration.spatialFiberEquiv (OAI.Analysis.PDE.Concentration.sideHundredLattice (OAI.Analysis.PDE.Concentration.spatialFramePi R))) (OAI.Analysis.PDE.Dirichlet.coordinateVector { fst := j, snd := (0 : Fin (3 : Nat)) }))))) (u (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y))
  t101 : ∀ (d : Nat) (a : Real), Ne a (0 : Real) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Ne (Prod.snd (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d x) Option.none) (0 : Complex) → Exists fun (w : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real) => And (Ne w (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) w) (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalBackground d) x) w) (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (Eq (dotProduct (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x)) w) (0 : Quaternion Real))))
  t102 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Ne (Prod.snd (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d x) Option.none) (0 : Complex) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v x))
  t103 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Membership.mem (OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d x) → ∀ (b : Fin (HAdd.hAdd d (2 : Nat))), Eq (OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun (p : Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) => DFunLike.coe (fderiv Real (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b) (0 : OAI.Analysis.Calculus.Quaternion.Q)
  t104 : ∀ {d : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (h a : Real), LT.lt (0 : Real) h → Ne a (0 : Real) → ∀ (κ cR cI : ι → Real) (v : ι → Fin d → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Ne (Prod.snd (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d x) Option.none) (0 : Complex) → LE.le (OAI.Analysis.Calculus.Current.fiberDefining (1 / 10 : Real) a (Prod.snd (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d x))) (0 : Real) → LT.lt (0 : Real) (QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v x (0 : Fin (HAdd.hAdd d (2 : Nat))) (0 : Fin (HAdd.hAdd d (2 : Nat)))))
  t105 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (a : Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Eq (Set.preimage (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z) (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a)) (Set.image (DFunLike.coe (OAI.Analysis.PDE.Concentration.spatialFiberEquiv (OAI.Analysis.PDE.Concentration.sideHundredLattice (OAI.Analysis.PDE.Concentration.spatialFramePi R)))) (OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z)))
  t106 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (a : Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)}, Membership.mem (Set.preimage (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z) (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a)) y → LT.lt (OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) (0 : Real)
  t107 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (a : Real), LT.lt (0 : Real) a → ∀ (e : Fin (3 : Nat) → Quaternion Real) (lam : Real) (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Matrix (Fin (HAdd.hAdd d (2 : Nat))) (Fin (HAdd.hAdd d (2 : Nat))) (Quaternion Real)) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real) {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) (0 : Real) → Filter.EventuallyEq (nhds (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y)) u g) → Eq (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) A B u z) (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) A B g z)
  t108 : ∀ {d m k : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (b : Equiv (Prod (Fin (HAdd.hAdd d (1 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd k (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (H a : Real), LT.lt (0 : Real) a → ∀ (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real), (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem (tsupport η) z → And (LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z))) (LE.le (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) (4 : Real))) → (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem (tsupport η) z → ∀ (j : Fin (3 : Nat)), And (LE.le (Neg.neg H) (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := j })) (LE.le (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := j }) H)) → ∀ (r : Prod Complex (Option (Fin d) → Complex) → Real), (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem (tsupport η) z → ∀ (q : Option (Fin d) → Complex), Iff (LT.lt (r { fst := OAI.Analysis.PDE.Green.energyComplexTime z, snd := q }) (0 : Real)) (LT.lt (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a (OAI.Analysis.PDE.Green.energyComplexTime z) q) (0 : Real))) → ∀ (e : Fin (3 : Nat) → Quaternion Real) (lam : Real) (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Matrix (Fin (HAdd.hAdd d (2 : Nat))) (Fin (HAdd.hAdd d (2 : Nat))) (Quaternion Real)) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real), Eq (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) => HMul.hMul (Laplacian.laplacian η z) (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (Inter.inter (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c (OAI.Analysis.PDE.Concentration.physicalCellLatticeMap c R) (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)) => LT.lt (r (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : Real))) A B u z)) (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) => HMul.hMul (Laplacian.laplacian η z) (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Concentration.physicalLatticeEnergyCell R a) A B u z))
  t109 : ∀ {d : Nat} {a : Real}, LT.lt (0 : Real) a → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)}, Membership.mem (OAI.Analysis.PDE.Green.physicalPropagationDomain d a) x → Ne (OAI.Analysis.PDE.Concentration.physicalNullHeight d x) (0 : Complex)
  t110 : ∀ (d : Nat) (a : Real), LT.lt (0 : Real) a → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), LE.le a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) → LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → LE.le a (Norm.norm (OAI.Analysis.PDE.Concentration.physicalNullHeight d x))
  t111 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (a : Real) (τ : Complex), Eq (Set.image (DFunLike.coe (OAI.Analysis.PDE.Concentration.spatialFiberEquiv (OAI.Analysis.PDE.Concentration.sideHundredLattice (OAI.Analysis.PDE.Concentration.spatialFramePi R)))) (OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ)) (Set.preimage (DFunLike.coe (OAI.Analysis.PDE.Concentration.physicalPacketSplit d)) (SProd.sprod (OAI.Analysis.PDE.Concentration.closedPhysicalSpatialCell R) (Set.ofPred fun (q : Option (Fin d) → Complex) => LT.lt (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))))
  t112 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)), Eq (MeasureTheory.Measure.real MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R)) (abs (DFunLike.coe LinearMap.det (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Concentration.spatialCellMap R))))
  t113 : ∀ {d : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)), LT.lt (0 : Real) (MeasureTheory.Measure.real MeasureTheory.MeasureSpace.volume (OAI.Analysis.PDE.Concentration.physicalSpatialCell R))
  t114 : ∀ (d : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Eq (Prod.snd (DFunLike.coe (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) x)) (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) x)
  t115 : ∀ (d : Nat) (x : Fin (HAdd.hAdd d (1 : Nat)) → Real) (q : Option (Fin d) → Complex), Eq (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d)) { fst := x, snd := q }) (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q)
  t116 : ∀ (d : Nat) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Eq (Prod.snd (OAI.Analysis.PDE.Concentration.physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z y))) (OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) y))
  t117 : ∀ {d : Nat} {a B : Real}, LT.lt (0 : Real) a → LE.le (0 : Real) B → ∀ {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real}, (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), And (LT.lt a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)))) (LT.lt (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) (4 : Real)) → LE.le (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → DifferentiableAt Real u x) → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Membership.mem (OAI.Analysis.PDE.Green.physicalPropagationDomain d a) y → And (LE.le (HMul.hMul B (OAI.Analysis.PDE.Green.physicalFullDefining d a y)) (u y)) (LE.le (u y) (0 : Real))) → (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), And (LT.lt a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y)))) (LT.lt (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y))) (4 : Real)) → Eq (OAI.Analysis.PDE.Green.physicalFullDefining d a y) (0 : Real) → Eq (u y) (0 : Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), And (LT.lt a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)))) (LT.lt (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) (4 : Real)) → Eq (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x)) (HMul.hMul B (HDiv.hDiv (HMul.hMul (40 : Real) (HPow.hPow (HAdd.hAdd (Nat.cast d) (1 : Real)) (2 : Nat))) a))
  t118 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (H : Real) (r : Prod Complex (Option (Fin d) → Complex) → Real) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real), (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem (tsupport η) z → ∀ (s : Fin (3 : Nat)), And (LT.lt (Neg.neg H) (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := s })) (LT.lt (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := s }) H)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)), Membership.mem (tsupport η) (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) x) → LE.le (r (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : Real) → LE.le (Norm.norm (Prod.snd (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) (28 : Real)) → ∀ (e : Fin (3 : Nat) → Quaternion Real) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real), (∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (B (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (B x)) → (∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (u (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (u x)) → ∀ (t : Real), OAI.Analysis.PDE.Concentration.CompatibleLatticeFaces c (OAI.Analysis.PDE.Concentration.physicalCellLatticeMap c R) (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H) (fun (x : EuclideanSpace Real (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat)))) => r (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun (p q : Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (x : EuclideanSpace Real (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat)))) => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (HAdd.hAdd d (2 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => HAdd.hAdd (B y) (HMul.hMul t (u y))) x)) p q) u fun (x : EuclideanSpace Real (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat)))) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) x))
  t119 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) (H : Real) (r : Prod Complex (Option (Fin d) → Complex) → Real) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real), (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem (tsupport η) z → ∀ (s : Fin (3 : Nat)), And (LT.lt (Neg.neg H) (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := s })) (LT.lt (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := s }) H)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd d (1 : Nat)) (1 : Nat)) (3 : Nat)), Membership.mem (tsupport η) (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) x) → LE.le (r (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : Real) → LE.le (Norm.norm (Prod.snd (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) (28 : Real)) → ∀ (K : Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat)) → Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat)) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real), (∀ (p q : Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (K p q (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (K p q x)) → (∀ (j : Fin (HAdd.hAdd d (1 : Nat))) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (u (HAdd.hAdd x (OAI.Analysis.PDE.Concentration.physicalCellPeriod c R j))) (u x)) → OAI.Analysis.PDE.Concentration.CompatibleLatticeFaces c (OAI.Analysis.PDE.Concentration.physicalCellLatticeMap c R) (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H) (fun (x : EuclideanSpace Real (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat)))) => r (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector K u fun (x : EuclideanSpace Real (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat)))) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) x))
  t120 : ∀ (d : Nat) (N K C : Real), LE.le (0 : Real) N → LE.le (0 : Real) K → LE.le (0 : Real) C → Exists fun (D : Real) => And (LT.lt (0 : Real) D) (∀ (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace d) (OAI.Analysis.Calculus.Current.SpatialSpace d)) {ι : Type} [inst : Fintype ι] (h a : Real) (κ cR cI : ι → Real) (v : ι → Fin d → Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), LT.lt (0 : Real) h → LE.le h (1 : Real) → LE.le h a → LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → (∀ (j : ι), LT.lt (0 : Real) (κ j)) → LE.le (Nat.cast (Fintype.card ι)) (HDiv.hDiv N (HPow.hPow h (HAdd.hAdd d (1 : Nat)))) → (∀ (j : ι), LE.le (κ j) (HDiv.hDiv K h)) → (∀ (j : ι), LE.le (Norm.norm ({ re := cR j, im := cI j  } : Complex)) C) → (∀ (j : ι), LE.le (Finset.sum Finset.univ fun (i : Fin d) => HPow.hPow (abs (v j i)) (2 : Nat)) (1 / 1600 : Real)) → LE.le (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) x) (0 : Real) → LE.le (QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z x) (0 : Fin (HAdd.hAdd d (2 : Nat))) (0 : Fin (HAdd.hAdd d (2 : Nat))))) (HDiv.hDiv D (HPow.hPow h (HMul.hMul (5 : Nat) (HAdd.hAdd d (1 : Nat))))))
  t121 : ∀ {n s : Nat} (slots : Fin s → Quaternion Real) {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}, ContDiffAt Real (2 : WithTop ENat) f x → ContDiffAt Real (2 : WithTop ENat) g x → ∀ (a b : Real), Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => HAdd.hAdd (HMul.hMul a (f y)) (HMul.hMul b (g y))) x) (HAdd.hAdd (HSMul.hSMul a (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x)) (HSMul.hSMul b (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots g x)))
  t122 : ∀ (d : Nat) (τ : Complex) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Ne (OAI.Analysis.Calculus.Current.physicalEmbedding τ (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) x) Option.none) (0 : Complex) → Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction d τ) x) (OAI.Analysis.PDE.Concentration.spatialBackgroundMatrix d τ (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) x))
  t123 : ∀ (d : Nat) (a : Real) (τ : Complex) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Membership.mem (OAI.Analysis.Calculus.Current.physicalRegularDomain τ) (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) x) → Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ) x) (OAI.Analysis.PDE.Concentration.spatialDefiningMatrix d a τ (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) x))
  t124 : ∀ (n : Nat) (A R : Matrix (Fin (HAdd.hAdd n (2 : Nat))) (Fin (HAdd.hAdd n (2 : Nat))) (Quaternion Real)), (Exists fun (v : Fin (HAdd.hAdd n (2 : Nat)) → OAI.Analysis.Calculus.Quaternion.Q) => Eq A (OAI.Analysis.Calculus.Quaternion.outer v)) → ∀ {α b lam t : Real}, LT.lt (0 : Real) α → LT.lt (0 : Real) b → LE.le (0 : Real) lam → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub R (HSMul.hSMul α (1 : Matrix (Fin (HAdd.hAdd n (2 : Nat))) (Fin (HAdd.hAdd n (2 : Nat))) (Quaternion Real))))) → LE.le t (Finset.sum Finset.univ fun (i : Fin (HAdd.hAdd n (2 : Nat))) => QuaternionAlgebra.re (A i i)) → LE.le (HMul.hMul (HMul.hMul lam (HPow.hPow (HMul.hMul b α) (HAdd.hAdd n (1 : Nat)))) t) (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (2 : Nat)) (HAdd.hAdd (HSMul.hSMul lam A) (HSMul.hSMul b R)))
  t125 : ∀ {ι : Type 0} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : Nat} (c : Equiv ι (Fin (HAdd.hAdd m (1 : Nat)))) (L : ContinuousLinearEquiv (RingHom.id Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real)) (a b : Fin (HAdd.hAdd m (1 : Nat)) → Real), LE.le a b → ∀ (K : ι → ι → EuclideanSpace Real ι → Real) {r u v : EuclideanSpace Real ι → Real}, (∀ (i j : ι), ContDiff Real (1 : WithTop ENat) (K i j)) → ContDiff Real (2 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) v → ContDiff Real (2 : WithTop ENat) r → (∀ (i j : ι) (x : EuclideanSpace Real ι), Eq (K i j x) (K j i x)) → (∀ (x : EuclideanSpace Real ι) (j : ι), Eq (Finset.sum Finset.univ fun (i : ι) => DFunLike.coe (fderiv Real (K i j) x) (EuclideanSpace.single i (1 : Real))) (0 : Real)) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c L a b) x → Eq (r x) (0 : Real) → Or (Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real ι) Real)) (Filter.EventuallyEq (nhds x) v fun (x : EuclideanSpace Real ι) => (0 : Real))) → (∀ (x : EuclideanSpace Real ι), Eq (r x) (0 : Real) → Eq (Finset.sum Finset.univ fun (i : ι) => HMul.hMul (DFunLike.coe (fderiv Real r x) (EuclideanSpace.single i (1 : Real))) (OAI.Analysis.PDE.Green.secondGreenFlux (fun (i : ι) => EuclideanSpace.single i (1 : Real)) K u v i x)) (0 : Real)) → OAI.Analysis.PDE.Concentration.CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux (fun (i : ι) => EuclideanSpace.single i (1 : Real)) K u v) → Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Inter.inter (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c L a b) (Set.ofPred fun (x : EuclideanSpace Real ι) => LT.lt (r x) (0 : Real)))) fun (x : EuclideanSpace Real ι) => HMul.hMul (u x) (Finset.sum Finset.univ fun (i : ι) => Finset.sum Finset.univ fun (j : ι) => HMul.hMul (K i j x) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real v) x) (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real))))) (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Inter.inter (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c L a b) (Set.ofPred fun (x : EuclideanSpace Real ι) => LT.lt (r x) (0 : Real)))) fun (x : EuclideanSpace Real ι) => HMul.hMul (v x) (Finset.sum Finset.univ fun (i : ι) => Finset.sum Finset.univ fun (j : ι) => HMul.hMul (K i j x) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real)))))
  t126 : ∀ {n s : Nat}, LE.le (1 : Nat) n → ∀ (slots : Fin s → Quaternion Real) {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiffOn Real (2 : WithTop ENat) f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => LT.lt (r x) (0 : Real)) → ContDiffOn Real (2 : WithTop ENat) g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => LT.lt (r x) (0 : Real)) → ContDiff Real (2 : WithTop ENat) r → ContinuousOn f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => LE.le (r x) (0 : Real)) → ContinuousOn g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), LT.lt (r x) (0 : Real) → LE.le (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots g x)) (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (r x) (0 : Real) → LE.le (f x) (g x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), LE.le (r x) (0 : Real) → LE.le (f x) (g x)
  t127 : ∀ (d : Nat) (τ : Complex) (q : Option (Fin d) → Complex), Ne (OAI.Analysis.Calculus.Current.physicalEmbedding τ q Option.none) (0 : Complex) → Exists fun (v : Fin (HAdd.hAdd d (1 : Nat)) → Quaternion Real) => Eq (OAI.Analysis.PDE.Concentration.spatialBackgroundMatrix d τ q) (OAI.Analysis.Calculus.Quaternion.outer v)
  t128 : ∀ (d : Nat) (a : Real) (τ : Complex) (q : Option (Fin d) → Complex), Ne (OAI.Analysis.Calculus.Current.physicalEmbedding τ q Option.none) (0 : Complex) → LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → LE.le (1 : Real) (Finset.sum Finset.univ fun (i : Fin (HAdd.hAdd d (1 : Nat))) => QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.spatialBackgroundMatrix d τ q i i))
  t129 : ∀ (d : Nat) (a : Real) (τ : Complex) (q : Option (Fin d) → Complex) (c : Real), Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10 : Real) a τ q) (HSMul.hSMul c (1 : Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q)))) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Concentration.spatialDefiningMatrix d a τ q) (HSMul.hSMul c (1 : Matrix (Fin (HAdd.hAdd d (1 : Nat))) (Fin (HAdd.hAdd d (1 : Nat))) (Quaternion Real)))))
  t130 : ∀ (d : Nat) (a : Real) (τ : Complex) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)), Membership.mem (OAI.Analysis.Calculus.Current.physicalRegularDomain τ) (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) x) → And (ContDiffAt Real (2 : WithTop ENat) (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ) x) (ContDiffAt Real (2 : WithTop ENat) (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction d τ) x)
  t131 : ∀ (n s : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s), Eq (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Concentration.timeSpaceSplit n s) x)) (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) x)
  t132 : ∀ (n s : Nat) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Concentration.timeSpaceSplit n s)) { fst := z, snd := y }) (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)
  t133 : ∀ {d : Nat} {W : Type 0} (b : Module.Basis (Fin (HAdd.hAdd d (1 : Nat))) Real (Fin (HAdd.hAdd d (1 : Nat)) → Real)) (f : (Option (Fin d) → Complex) → W), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (3 : Nat)) => f (DFunLike.coe (OAI.Analysis.PDE.Green.physicalSpatialProjection d) x)
  t134 : ∀ {ι : Type 0} [inst : Fintype ι] [inst_1 : DecidableEq ι] {m : Nat} (c : Equiv ι (Fin (HAdd.hAdd m (1 : Nat)))) (L : ContinuousLinearEquiv (RingHom.id Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real) (Fin (HAdd.hAdd m (1 : Nat)) → Real)) (a b : Fin (HAdd.hAdd m (1 : Nat)) → Real), LE.le a b → ∀ (F : ι → EuclideanSpace Real ι → Real), (∀ (i : ι), ContDiff Real (1 : WithTop ENat) (F i)) → ∀ {r v : EuclideanSpace Real ι → Real}, ContDiff Real (1 : WithTop ENat) r → Continuous v → ∀ {ε W C : Real}, LE.le (0 : Real) ε → (∀ (k : Nat), LE.le (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Icc a b)) fun (x : Fin (HAdd.hAdd m (1 : Nat)) → Real) => HMul.hMul (OAI.Analysis.PDE.Green.normalCutoffWeight (r (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Green.euclideanCoordinates c)) (DFunLike.coe L x))) k) (Norm.norm (v (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.PDE.Green.euclideanCoordinates c)) (DFunLike.coe L x))))) W) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c L a b) x → LE.le (Norm.norm (Finset.sum Finset.univ fun (i : ι) => HMul.hMul (DFunLike.coe (fderiv Real r x) (EuclideanSpace.single i (1 : Real))) (F i x))) (HAdd.hAdd (HMul.hMul ε (Norm.norm (v x))) (HMul.hMul C (Norm.norm (r x))))) → OAI.Analysis.PDE.Concentration.CompatibleLatticeFaces c L a b r F → LE.le (Norm.norm (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Inter.inter (OAI.Analysis.PDE.Concentration.euclideanLatticeCell c L a b) (Set.ofPred fun (x : EuclideanSpace Real ι) => LT.lt (r x) (0 : Real)))) fun (x : EuclideanSpace Real ι) => Finset.sum Finset.univ fun (i : ι) => DFunLike.coe (fderiv Real (F i) x) (EuclideanSpace.single i (1 : Real)))) (HMul.hMul (abs (DFunLike.coe LinearMap.det (LinearEquiv.toLinearMap (ContinuousLinearEquiv.toLinearEquiv L)))) (HMul.hMul ε W))
  t135 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {f g : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => HAdd.hAdd (f x) (g x)
  t136 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {W : Type 0} {X : Type 0} {f : E → W}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (g : W → X), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => g (f x)
  t137 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {F : Type 0} [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] {f : E → F}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fderiv Real f)
  t138 : ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] {n s : Nat} {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (Prod P V)} {b : Module.Basis ι Real P} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (slots : Fin s → Quaternion Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f)
  t139 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : Fintype ι] {W : Type 0} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {f : E → W}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (x : E), Eq (f (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)) (f x)
  t140 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {f : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (c : Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => HSMul.hSMul c (f x)
  t141 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (f : E → Real) (a e x : E) (A : ContinuousLinearMap (RingHom.id Real) E E), Eq (OAI.Analysis.PDE.Dirichlet.affineDerivative (fun (y : E) => f (HAdd.hAdd a y)) e A x) (OAI.Analysis.PDE.Dirichlet.affineDerivative f (HSub.hSub e (DFunLike.coe A a)) A (HAdd.hAdd a x))
  t142 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u r : E → Real} {K : Set E} {x : E} {b B : Real}, DifferentiableAt Real u x → DifferentiableAt Real r x → Eq (u x) (0 : Real) → Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real) → LE.le (0 : Real) b → LE.le b B → (∀ (y : E), Membership.mem K y → And (LE.le (HMul.hMul B (r y)) (u y)) (LE.le (u y) (HMul.hMul b (r y)))) → Filter.Eventually (fun (y : E) => LT.lt (r y) (0 : Real) → Membership.mem K y) (nhds x) → Exists fun (a : Real) => And (LE.le b a) (And (LE.le a B) (Eq (fderiv Real u x) (HSMul.hSMul a (fderiv Real r x))))
  t143 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f u r : E → Real} {K : Set E} {x : E} {b B : Real}, DifferentiableAt Real f x → DifferentiableAt Real u x → DifferentiableAt Real r x → Eq (u x) (0 : Real) → Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real) → LE.le (0 : Real) b → LE.le b B → (∀ (y : E), Membership.mem K y → And (LE.le (HMul.hMul B (r y)) (u y)) (LE.le (u y) (HMul.hMul b (r y)))) → Filter.Eventually (fun (y : E) => LT.lt (r y) (0 : Real) → Membership.mem K y) (nhds x) → LE.le (Norm.norm (fderiv Real (fun (y : E) => HAdd.hAdd (f y) (u y)) x)) (HAdd.hAdd (Norm.norm (fderiv Real f x)) (HMul.hMul B (Norm.norm (fderiv Real r x))))
  t144 : ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Matrix (Fin n) (Fin n) (Quaternion Real)} {u r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {e v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)} {B : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))} {a R C D F r₀ : Real}, LT.lt (0 : Real) R → LE.le (0 : Real) C → LE.le (0 : Real) D → LE.le (0 : Real) F → LT.lt (0 : Real) r₀ → ContDiff Real (3 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) r → Eq (r (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) (0 : Real) → Eq (fderiv Real u (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) (HSMul.hSMul a (fderiv Real r (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)))) → Eq (DFunLike.coe (fderiv Real r (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) e) (0 : Real) → Eq (DFunLike.coe (fderiv Real r (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) (DFunLike.coe B v)) (0 : Real) → LT.lt (DFunLike.coe (fderiv Real r (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) v) (0 : Real) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (OAI.Analysis.PDE.Dirichlet.sublevelPatch r R)) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (A x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (OAI.Analysis.PDE.Dirichlet.sublevelPatch r R)) x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (OAI.Analysis.PDE.Dirichlet.sublevelPatch r R)) x → LE.le (abs (OAI.Analysis.PDE.Dirichlet.mooreLinearization A (OAI.Analysis.PDE.Dirichlet.affineDerivative u e B) x)) (HMul.hMul F (OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (1 : Matrix (Fin n) (Fin n) (Quaternion Real))))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (OAI.Analysis.PDE.Dirichlet.sublevelPatch r R) x → Eq (r x) (0 : Real) → LE.le (abs (OAI.Analysis.PDE.Dirichlet.affineDerivative u e B x)) (HMul.hMul C (HPow.hPow (Norm.norm x) (2 : Nat)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (OAI.Analysis.PDE.Dirichlet.sublevelPatch r R) x → LE.le (abs (OAI.Analysis.PDE.Dirichlet.affineDerivative u e B x)) D) → LE.le (abs (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) v) e)) (HMul.hMul (Neg.neg (HDiv.hDiv (HAdd.hAdd F (HMul.hMul (8 : Real) (HAdd.hAdd C (HDiv.hDiv D (HPow.hPow R (2 : Nat)))))) r₀)) (DFunLike.coe (fderiv Real r (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))) v))
  t145 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} {a : Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) u → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) Real) → Filter.Eventually (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => Eq (r y) (r x) → Eq (u y) (0 : Real)) (nhds x) → Eq (fderiv Real u x) (HSMul.hSMul a (fderiv Real r x)) → ∀ (z : Fin n → Quaternion Real), Eq (Finset.sum Finset.univ fun (i : Fin n) => HMul.hMul (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i)) (z i)) (0 : Quaternion Real) → Eq (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) z) (HSMul.hSMul a (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x) z))
  t146 : ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q), Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify A) → LT.lt (0 : Real) (OAI.LinearAlgebra.Moore.mooreDet n A) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A)
  t147 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] {f : E → Real} {k : Nat} {x : E}, ContDiffAt Real (Nat.cast k) f x → Exists fun (g : E → Real) => And (ContDiff Real (Nat.cast k) g) (Filter.EventuallyEq (nhds x) g f)
  t148 : ∀ {n : Nat}, LE.le (1 : Nat) n → Set.Nonempty (Metric.sphere (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (1 : Real))
  t149 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) (r : Real) (ξ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (OAI.Analysis.Calculus.Quaternion.gradientMap e (WithLp.ofLp (HSMul.hSMul r ξ))) (HSMul.hSMul r (OAI.Analysis.Calculus.Quaternion.gradientMap e (WithLp.ofLp ξ)))
  t150 : ∀ {X : Type 0} [inst : TopologicalSpace X] {n : Nat}, LE.le (1 : Nat) n → ∀ {K : Set X}, IsCompact K → Set.Nonempty K → ∀ (C : X → Matrix (Fin n) (Fin n) (Quaternion Real)), Continuous C → (∀ (x : X), Membership.mem K x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (C x))) → Exists fun (c : Real) => And (LT.lt (0 : Real) c) (∀ (x : X), Membership.mem K x → ∀ (ξ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (HMul.hMul c (HPow.hPow (Norm.norm ξ) (2 : Nat))) (OAI.Analysis.PDE.Dirichlet.inversePrincipalSymbol OAI.Analysis.Calculus.Quaternion.fourSlots (C x) ξ))
  t151 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r : E → Real}, Continuous r → IsCompact (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b C r)
  t152 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {C : Set V} {r : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → ∀ {x : E}, LE.le (r x) (0 : Real) → Membership.mem (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b C r) (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)
  t153 : ∀ {E : Type 0} {P : Type 0} {V : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (x : E) (l : P), Eq (DFunLike.coe (ContinuousLinearEquiv.symm e) { fst := HAdd.hAdd (Prod.fst (DFunLike.coe e x)) l, snd := Prod.snd (DFunLike.coe e x) }) (HAdd.hAdd (DFunLike.coe (ContinuousLinearEquiv.symm e) { fst := l, snd := (0 : V) }) x)
  t154 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [CompleteSpace E] {F : Type 0} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {r : E → Real} {r' : ContinuousLinearMap (RingHom.id Real) E Real} {f : E → F} {f' : ContinuousLinearMap (RingHom.id Real) E F} {x v : E}, HasStrictFDerivAt r r' x → Ne r' (0 : ContinuousLinearMap (RingHom.id Real) E Real) → HasFDerivAt f f' x → Filter.Eventually (fun (y : E) => Eq (r y) (r x) → Eq (f y) (0 : F)) (nhds x) → Eq (DFunLike.coe r' v) (0 : Real) → Eq (DFunLike.coe f' v) (0 : F)
  t155 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [CompleteSpace E] {r u : E → Real} {x : E}, HasStrictFDerivAt r (fderiv Real r x) x → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real) → DifferentiableAt Real u x → Filter.Eventually (fun (y : E) => Eq (r y) (r x) → Eq (u y) (0 : Real)) (nhds x) → Exists fun (a : Real) => Eq (fderiv Real u x) (HSMul.hSMul a (fderiv Real r x))
  t156 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [CompleteSpace E] {r u : E → Real} {x v z : E} {a : Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) u → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real) → Filter.Eventually (fun (y : E) => Eq (r y) (r x) → Eq (u y) (0 : Real)) (nhds x) → Eq (fderiv Real u x) (HSMul.hSMul a (fderiv Real r x)) → Eq (DFunLike.coe (fderiv Real r x) v) (0 : Real) → Eq (DFunLike.coe (fderiv Real r x) z) (0 : Real) → Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real u) x) v) z) (HMul.hMul a (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real r) x) v) z))
  t157 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (g : ContinuousLinearMap (RingHom.id Real) E Real), Ne g (0 : ContinuousLinearMap (RingHom.id Real) E Real) → Exists fun (w : E) => LT.lt (DFunLike.coe g w) (0 : Real)
  t158 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (f g : ContinuousLinearMap (RingHom.id Real) E Real), Ne g (0 : ContinuousLinearMap (RingHom.id Real) E Real) → (∀ (v : E), Eq (DFunLike.coe g v) (0 : Real) → Eq (DFunLike.coe f v) (0 : Real)) → Exists fun (a : Real) => Eq f (HSMul.hSMul a g)
  t159 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] {r f : E → Real} {K : Set E} (p : E → E), Continuous r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (p x)) → (∀ (x : E), LE.le (r x) (0 : Real) → Eq (f (p x)) (f x)) → ∀ {y : E}, LT.lt (r y) (0 : Real) → IsMaxOn f K y → IsLocalMax f y
  t160 : ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ (A R : Matrix (Fin n) (Fin n) (Quaternion Real)), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → ∀ {m M r₀ : Real}, LT.lt (0 : Real) r₀ → LE.le m (OAI.LinearAlgebra.Moore.mooreDet n A) → LE.le (OAI.LinearAlgebra.Moore.mooreDet n A) M → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub R (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) (Quaternion Real))))) → LE.le (HMul.hMul r₀ (HDiv.hDiv m (HMul.hMul (2 : Real) (HAdd.hAdd (HPow.hPow M (2 : Nat)) (1 : Real))))) (OAI.LinearAlgebra.Moore.mooreDifferential n A R)
  t161 : ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ (A : Matrix (Fin n) (Fin n) (Quaternion Real)), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → ∀ {M : Real}, LE.le (OAI.LinearAlgebra.Moore.mooreDet n A) M → LE.le (HDiv.hDiv (OAI.LinearAlgebra.Moore.mooreDet n A) (HMul.hMul (2 : Real) (HAdd.hAdd (HPow.hPow M (2 : Nat)) (1 : Real)))) (OAI.LinearAlgebra.Moore.mooreDifferential n A (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))
  t162 : ∀ {n : Nat} (A C : Matrix (Fin n) (Fin n) (Quaternion Real)) (g : Fin n → Quaternion Real), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → Eq (HMul.hMul A C) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)) → Eq (HMul.hMul C A) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)) → LT.lt (0 : Real) (OAI.LinearAlgebra.Moore.mooreDet n A) → Ne g (0 : Fin n → Quaternion Real) → LT.lt (0 : Real) (OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer g))
  t163 : ∀ {n : Nat} (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Matrix (Fin n) (Fin n) (Quaternion Real)) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real) (a x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (OAI.Analysis.PDE.Dirichlet.mooreLinearization (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => A (HAdd.hAdd a y)) (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => f (HAdd.hAdd a y)) x) (OAI.Analysis.PDE.Dirichlet.mooreLinearization A f (HAdd.hAdd a x))
  t164 : ∀ {n : Nat} (A C : Matrix (Fin n) (Fin n) (Quaternion Real)), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → Eq (HMul.hMul A C) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)) → Eq (HMul.hMul C A) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)) → LT.lt (0 : Real) (OAI.LinearAlgebra.Moore.mooreDet n A) → ∀ (ξ : Prod (Fin n) (Fin (4 : Nat)) → Real), Ne ξ (0 : Prod (Fin n) (Fin (4 : Nat)) → Real) → LT.lt (0 : Real) (OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots fun (i j : Prod (Fin n) (Fin (4 : Nat))) => HMul.hMul (ξ i) (ξ j)))
  t165 : ∀ {n : Nat} (a : Real) (A : Matrix (Fin n) (Fin n) (Quaternion Real)) (z : Fin n → Quaternion Real), Eq (OAI.Analysis.PDE.Dirichlet.quaternionForm (HSMul.hSMul a A) z) (HSMul.hSMul a (OAI.Analysis.PDE.Dirichlet.quaternionForm A z))
  t166 : ∀ {n : Nat} (C : Matrix (Fin n) (Fin n) (Quaternion Real)) (r : Real) (g : Fin n → Quaternion Real), Eq (OAI.Analysis.PDE.Dirichlet.quaternionForm C (HSMul.hSMul r g)) (HSMul.hSMul (HPow.hPow r (2 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionForm C g))
  t167 : ∀ {n : Nat} (g l z : Fin n → Quaternion Real), Eq (OAI.Analysis.PDE.Dirichlet.quaternionForm (DFunLike.coe Matrix.of fun (i j : Fin n) => HMul.hMul (g i) (Star.star (l j))) z) (HMul.hMul (Finset.sum Finset.univ fun (i : Fin n) => HMul.hMul (Star.star (z i)) (g i)) (Finset.sum Finset.univ fun (j : Fin n) => HMul.hMul (Star.star (l j)) (z j)))
  t168 : ∀ {m s : Nat} (e : Fin s → Quaternion Real) {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}, Filter.EventuallyEq (nhds x) f g → Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x)
  t169 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real) (a x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => f (HAdd.hAdd a y)) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (HAdd.hAdd a x))
  t170 : ∀ {n : Nat} (C : Matrix (Fin n) (Fin n) (Quaternion Real)) (g : Fin n → Quaternion Real), Eq (Finset.sum Finset.univ fun (i : Fin n) => QuaternionAlgebra.re (HMul.hMul C (OAI.Analysis.Calculus.Quaternion.outer g) i i)) (QuaternionAlgebra.re (OAI.Analysis.PDE.Dirichlet.quaternionForm C g))
  t171 : ∀ {ι : Type 0} (s : Finset ι) (f : ι → Quaternion Real), Eq (QuaternionAlgebra.re (Finset.sum s fun (i : ι) => f i)) (Finset.sum s fun (i : ι) => QuaternionAlgebra.re (f i))
  t172 : ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiffOn Real (2 : WithTop ENat) f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) → ContDiffOn Real (2 : WithTop ENat) g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) → ContDiff Real (2 : WithTop ENat) r → ContinuousOn f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → ContinuousOn g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → LE.le (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)) (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → LE.le (f x) (g x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (f x) (g x)
  t173 : ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) f → ContDiff Real (2 : WithTop ENat) g → ContDiff Real (2 : WithTop ENat) r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → LE.le (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)) (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → LE.le (f x) (g x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (f x) (g x)
  t174 : ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiffOn Real (2 : WithTop ENat) f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) → ContDiffOn Real (2 : WithTop ENat) g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) → ContDiff Real (2 : WithTop ENat) r → ContinuousOn f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → ContinuousOn g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (f x) (g x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Eq (f x) (g x)
  t175 : ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))}, IsCompact K → ∀ {ψ r F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) ψ → ContDiff Real (2 : WithTop ENat) r → DifferentiableOn Real F (interior K) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) (F x)) → ∀ {m M r₀ L B : Real}, LT.lt (0 : Real) m → LT.lt (0 : Real) r₀ → LE.le (0 : Real) L → LE.le (0 : Real) B → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → And (LE.le m (F x)) (LE.le (F x) M)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → LE.le (Norm.norm (fderiv Real F x)) L) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Not (Membership.mem (interior K) x) → LE.le (Norm.norm (fderiv Real ψ x)) B) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Not (Membership.mem (interior K) x) → Eq (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → LE.le (r x) (0 : Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → LE.le (Norm.norm (fderiv Real ψ x)) (HSub.hSub B (HMul.hMul (HDiv.hDiv L (HMul.hMul r₀ (HDiv.hDiv m (HMul.hMul (2 : Real) (HAdd.hAdd (HPow.hPow M (2 : Nat)) (1 : Real)))))) (r x)))
  t176 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (g : ContinuousLinearMap (RingHom.id Real) E Real), Ne g (0 : ContinuousLinearMap (RingHom.id Real) E Real) → Eq (LinearMap.range (ContinuousLinearMap.toLinearMap g)) Top.top
  t177 : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (f : E → F) (a x : E), Eq (fderiv Real (fderiv Real fun (y : E) => f (HAdd.hAdd a y)) x) (fderiv Real (fderiv Real f) (HAdd.hAdd a x))
  t178 : ∀ {X : Type 0} {E : Type 0} [inst : TopologicalSpace X] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace Real E] [ProperSpace E] {K : Set X}, IsCompact K → Set.Nonempty K → Set.Nonempty (Metric.sphere (0 : E) (1 : Real)) → ∀ (q : X → E → Real), ContinuousOn (fun (p : Prod X E) => q (Prod.fst p) (Prod.snd p)) (SProd.sprod K (Metric.sphere (0 : E) (1 : Real))) → (∀ (x : X), Membership.mem K x → ∀ (v : E), Ne v (0 : E) → LT.lt (0 : Real) (q x v)) → (∀ (x : X), Membership.mem K x → ∀ (r : Real) (v : E), Eq (q x (HSMul.hSMul r v)) (HMul.hMul (HPow.hPow r (2 : Nat)) (q x v))) → Exists fun (c : Real) => And (LT.lt (0 : Real) c) (∀ (x : X), Membership.mem K x → ∀ (v : E), LE.le (HMul.hMul c (HPow.hPow (Norm.norm v) (2 : Nat))) (q x v))
  t179 : ∀ {X : Type 0} {E : Type 0} [inst : TopologicalSpace X] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace Real E] [ProperSpace E] {K : Set X}, IsCompact K → Set.Nonempty K → Set.Nonempty (Metric.sphere (0 : E) (1 : Real)) → ∀ (q : X → E → Real), ContinuousOn (fun (p : Prod X E) => q (Prod.fst p) (Prod.snd p)) (SProd.sprod K (Metric.sphere (0 : E) (1 : Real))) → (∀ (x : X), Membership.mem K x → ∀ (r : Real) (v : E), Eq (q x (HSMul.hSMul r v)) (HMul.hMul (HPow.hPow r (2 : Nat)) (q x v))) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (x : X), Membership.mem K x → ∀ (v : E), LE.le (q x v) (HMul.hMul C (HPow.hPow (Norm.norm v) (2 : Nat))))
  t180 : ∀ {E : Type 0} [inst : MetricSpace E] [ProperSpace E] {w : E → Real}, Continuous w → ∀ {z x y : E} {r : Real}, Membership.mem (Metric.closedBall z r) x → Membership.mem (Metric.closedBall z r) y → LE.le (abs (HSub.hSub (w x) (w y))) (HSub.hSub (OAI.Analysis.PDE.Elliptic.ballUpper w z r) (OAI.Analysis.PDE.Elliptic.ballLower w z r))
  t181 : ∀ {E : Type 0} [inst : MetricSpace E] [ProperSpace E] {w : E → Real}, Continuous w → ∀ {z x : E} {r : Real}, Membership.mem (Metric.closedBall z r) x → And (LE.le (OAI.Analysis.PDE.Elliptic.ballLower w z r) (w x)) (LE.le (w x) (OAI.Analysis.PDE.Elliptic.ballUpper w z r))
  t182 : ∀ {E : Type 0} [inst : MetricSpace E] [ProperSpace E] {w : E → Real}, Continuous w → ∀ (z : E) {r s : Real}, LE.le (0 : Real) r → LE.le r s → And (LE.le (OAI.Analysis.PDE.Elliptic.ballLower w z s) (OAI.Analysis.PDE.Elliptic.ballLower w z r)) (LE.le (OAI.Analysis.PDE.Elliptic.ballUpper w z r) (OAI.Analysis.PDE.Elliptic.ballUpper w z s))
  t183 : ∀ {ι : Type 0} [inst : Fintype ι] [Nonempty ι] {lam L : Real}, LT.lt (0 : Real) lam → LT.lt (0 : Real) L → Exists fun (α : Real) => And (LT.lt (0 : Real) α) (And (LT.lt α (1 : Real)) (∀ (m M K : Real), LE.le m M → LE.le (0 : Real) K → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (v : EuclideanSpace Real ι), Eq (Norm.norm v) (1 : Real) → ∀ (A : EuclideanSpace Real ι → ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real ι) (EuclideanSpace Real ι)) (u : EuclideanSpace Real ι → Real), ContDiff Real (2 : WithTop ENat) u → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → And (LE.le (HMul.hMul m (Inner.inner Real v x)) (u x)) (LE.le (u x) (HMul.hMul M (Inner.inner Real v x)))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → ∀ (w : EuclideanSpace Real ι), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm w) (2 : Nat))) (Inner.inner Real w (DFunLike.coe (A x) w))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → ∀ (w : EuclideanSpace Real ι), LE.le (Inner.inner Real w (DFunLike.coe (A x) w)) (HMul.hMul L (HPow.hPow (Norm.norm w) (2 : Nat)))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.openHalfBall v) x → LE.le (abs (OAI.Analysis.PDE.Elliptic.ellipticTrace A u x)) (HMul.hMul (HMul.hMul (HMul.hMul (2 : Real) K) lam) (Nat.cast (Fintype.card ι)))) → ∀ (z : EuclideanSpace Real ι), LE.le (Norm.norm z) (1 / 4 : Real) → Eq (Inner.inner Real v z) (0 : Real) → ∀ (r : Real), LT.lt (0 : Real) r → LE.le r (1 : Real) → ∀ (x : EuclideanSpace Real ι), LE.le (Norm.norm (HSub.hSub x z)) (HDiv.hDiv r (2 : Real)) → LE.le (0 : Real) (Inner.inner Real v x) → LE.le (abs (HSub.hSub (u x) (HMul.hMul (DFunLike.coe (fderiv Real u z) v) (Inner.inner Real v x)))) (HMul.hMul (HMul.hMul C (HPow.hPow r α)) (Inner.inner Real v x)))))
  t184 : ∀ {ι : Type 0} [inst : Fintype ι] [Nonempty ι] {lam L : Real}, LT.lt (0 : Real) lam → LT.lt (0 : Real) L → Exists fun (α : Real) => And (LT.lt (0 : Real) α) (And (LT.lt α (1 : Real)) (∀ (m M K : Real), LE.le m M → LE.le (0 : Real) K → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (v : EuclideanSpace Real ι), Eq (Norm.norm v) (1 : Real) → ∀ (A : EuclideanSpace Real ι → ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real ι) (EuclideanSpace Real ι)) (u : EuclideanSpace Real ι → Real), (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → ContDiffAt Real (2 : WithTop ENat) u x) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → And (LE.le (HMul.hMul m (Inner.inner Real v x)) (u x)) (LE.le (u x) (HMul.hMul M (Inner.inner Real v x)))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → ∀ (w : EuclideanSpace Real ι), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm w) (2 : Nat))) (Inner.inner Real w (DFunLike.coe (A x) w))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.closedHalfBall v) x → ∀ (w : EuclideanSpace Real ι), LE.le (Inner.inner Real w (DFunLike.coe (A x) w)) (HMul.hMul L (HPow.hPow (Norm.norm w) (2 : Nat)))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.openHalfBall v) x → LE.le (abs (OAI.Analysis.PDE.Elliptic.ellipticTrace A u x)) (HMul.hMul (HMul.hMul (HMul.hMul (2 : Real) K) lam) (Nat.cast (Fintype.card ι)))) → ∀ (z z' : EuclideanSpace Real ι), LE.le (Norm.norm z) (1 / 8 : Real) → LE.le (Norm.norm z') (1 / 8 : Real) → Eq (Inner.inner Real v z) (0 : Real) → Eq (Inner.inner Real v z') (0 : Real) → LE.le (abs (HSub.hSub (DFunLike.coe (fderiv Real u z) v) (DFunLike.coe (fderiv Real u z') v))) (HMul.hMul C (HPow.hPow (Norm.norm (HSub.hSub z z')) α)))))
  t185 : ∀ {ι : Type 0} (z : EuclideanSpace Real ι) {r : Real} (hr : LT.lt (0 : Real) r), Eq (OAI.Analysis.PDE.Elliptic.cubeCenter (OAI.Analysis.PDE.Elliptic.centeredCube z r hr)) z
  t186 : ∀ {ι : Type 0} (z : EuclideanSpace Real ι) {r : Real} (hr : LT.lt (0 : Real) r) (i : ι), Eq (HSub.hSub (BoxIntegral.Box.upper (OAI.Analysis.PDE.Elliptic.centeredCube z r hr) i) (BoxIntegral.Box.lower (OAI.Analysis.PDE.Elliptic.centeredCube z r hr) i)) (HMul.hMul (2 : Real) r)
  t187 : ∀ {ι : Type 0} [inst : Fintype ι] (z : EuclideanSpace Real ι) {r : Real} (hr : LT.lt (0 : Real) r), LE.le (Metric.closedBall z r) (OAI.Analysis.PDE.Elliptic.euclideanBox (OAI.Analysis.PDE.Elliptic.centeredCube z (HMul.hMul (2 : Real) r) (mul_pos (Mathlib.Meta.Positivity.pos_of_isNat (Mathlib.Meta.NormNum.isNat_ofNat Real (Eq.refl (2 : Real))) (Eq.refl (Nat.ble (1 : Nat) (nat_lit 2)))) hr)))
  t188 : ∀ {ι : Type 0} {J : Type 0} [inst : Fintype ι] [Nonempty ι] [inst_2 : Fintype J] [Nonempty J] {lam L δ C F : Real}, LT.lt (0 : Real) lam → LT.lt (0 : Real) L → LT.lt (0 : Real) δ → LT.lt (0 : Real) C → LE.le (0 : Real) F → Exists fun (θ : Real) => And (LT.lt (0 : Real) θ) (And (LT.lt θ (1 : Real)) (∀ (B : BoxIntegral.Box ι) (R K : Real), LT.lt (0 : Real) R → LE.le (0 : Real) K → (∀ (i : ι), Eq (HSub.hSub (BoxIntegral.Box.upper B i) (BoxIntegral.Box.lower B i)) (HMul.hMul (2 : Real) R)) → ∀ (A : EuclideanSpace Real ι → ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real ι) (EuclideanSpace Real ι)) (w : J → EuclideanSpace Real ι → Real) (M m Msmall msmall : J → Real), (∀ (j : J), ContDiff Real (2 : WithTop ENat) (w j)) → (∀ (x : EuclideanSpace Real ι), Membership.mem (Metric.closedBall (OAI.Analysis.PDE.Elliptic.cubeCenter B) (HMul.hMul (HMul.hMul (8 : Real) (Nat.cast (Fintype.card ι))) R)) x → ∀ (z : EuclideanSpace Real ι), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm z) (2 : Nat))) (Inner.inner Real z (DFunLike.coe (A x) z))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (Metric.closedBall (OAI.Analysis.PDE.Elliptic.cubeCenter B) (HMul.hMul (HMul.hMul (8 : Real) (Nat.cast (Fintype.card ι))) R)) x → ∀ (z : EuclideanSpace Real ι), LE.le (Inner.inner Real z (DFunLike.coe (A x) z)) (HMul.hMul L (HPow.hPow (Norm.norm z) (2 : Nat)))) → (∀ (j : J) (x : EuclideanSpace Real ι), Membership.mem (Metric.closedBall (OAI.Analysis.PDE.Elliptic.cubeCenter B) (HMul.hMul (HMul.hMul (8 : Real) (Nat.cast (Fintype.card ι))) R)) x → And (LE.le (m j) (w j x)) (LE.le (w j x) (M j))) → (∀ (j : J) (x : EuclideanSpace Real ι), Membership.mem (Metric.ball (OAI.Analysis.PDE.Elliptic.cubeCenter B) (HMul.hMul (HMul.hMul (8 : Real) (Nat.cast (Fintype.card ι))) R)) x → LE.le (Neg.neg (HMul.hMul (HMul.hMul (HMul.hMul (2 : Real) K) lam) (Nat.cast (Fintype.card ι)))) (OAI.Analysis.PDE.Elliptic.ellipticTrace A (w j) x)) → (∀ (j : J), And (LE.le (m j) (msmall j)) (And (LE.le (msmall j) (Msmall j)) (LE.le (Msmall j) (M j)))) → (∀ (j : J), Exists fun (x : EuclideanSpace Real ι) => And (Membership.mem (OAI.Analysis.PDE.Elliptic.euclideanBox B) x) (Eq (w j x) (Msmall j))) → (∀ (j : J), Exists fun (x : EuclideanSpace Real ι) => And (Membership.mem (OAI.Analysis.PDE.Elliptic.euclideanBox B) x) (Eq (w j x) (msmall j))) → (∀ (x : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.euclideanBox B) x → ∀ (y : EuclideanSpace Real ι), Membership.mem (OAI.Analysis.PDE.Elliptic.euclideanBox B) y → Exists fun (a : J → Real) => And (∀ (j : J), And (LE.le δ (a j)) (LE.le (a j) C)) (LE.le (Neg.neg (HMul.hMul F R)) (Finset.sum Finset.univ fun (j : J) => HMul.hMul (a j) (HSub.hSub (w j x) (w j y))))) → LE.le (Finset.sum Finset.univ fun (j : J) => HSub.hSub (Msmall j) (msmall j)) (HAdd.hAdd (HMul.hMul θ (Finset.sum Finset.univ fun (j : J) => HSub.hSub (M j) (m j))) (HAdd.hAdd R (HMul.hMul K (HPow.hPow (HMul.hMul (HMul.hMul (8 : Real) (Nat.cast (Fintype.card ι))) R) (2 : Nat)))))))
  t189 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real}, ContDiff Real (2 : WithTop ENat) f → Differentiable Real (gradient f)
  t190 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (z x : E) {r : Real}, LE.le (0 : Real) r → Eq (Dist.dist (OAI.Analysis.PDE.Elliptic.rescalePoint z r x) z) (HMul.hMul r (Norm.norm x))
  t191 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A A_1 : E → ContinuousLinearMap (RingHom.id Real) E E), Eq A A_1 → ∀ (f f_1 : E → Real), Eq f f_1 → ∀ (x x_1 : E), Eq x x_1 → Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace A f x) (OAI.Analysis.PDE.Elliptic.ellipticTrace A_1 f_1 x_1)
  t192 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A : E → ContinuousLinearMap (RingHom.id Real) E E) (f : E → Real) (x : E), Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace A f x) (DFunLike.coe (LinearMap.trace Real E) (ContinuousLinearMap.toLinearMap (ContinuousLinearMap.comp (A x) (fderiv Real (gradient f) x))))
  t193 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A : E → ContinuousLinearMap (RingHom.id Real) E E) {f g : E → Real}, ContDiff Real (2 : WithTop ENat) f → ContDiff Real (2 : WithTop ENat) g → ∀ (c : Real) (x : E), Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace A (fun (y : E) => HAdd.hAdd (f y) (HSMul.hSMul c (g y))) x) (HAdd.hAdd (OAI.Analysis.PDE.Elliptic.ellipticTrace A f x) (HMul.hMul c (OAI.Analysis.PDE.Elliptic.ellipticTrace A g x)))
  t194 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (A : E → ContinuousLinearMap (RingHom.id Real) E E) {f g : E → Real} {x : E}, Filter.EventuallyEq (nhds x) f g → Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace A f x) (OAI.Analysis.PDE.Elliptic.ellipticTrace A g x)
  t195 : ∀ {ι : Type 0} [inst : Fintype ι] [Nonempty ι] (B : BoxIntegral.Box ι) {r : Real}, LE.le (0 : Real) r → (∀ (i : ι), Eq (HSub.hSub (BoxIntegral.Box.upper B i) (BoxIntegral.Box.lower B i)) (HMul.hMul (2 : Real) r)) → LE.le (OAI.Analysis.PDE.Elliptic.euclideanBox B) (Metric.closedBall (OAI.Analysis.PDE.Elliptic.cubeCenter B) (HMul.hMul (Nat.cast (Fintype.card ι)) r))
  t196 : ∀ {E : Type 0} [inst : MetricSpace E] [ProperSpace E] {w : E → Real}, Continuous w → ∀ (z : E) {r : Real}, LE.le (0 : Real) r → Exists fun (x : E) => And (Membership.mem (Metric.closedBall z r) x) (Eq (w x) (OAI.Analysis.PDE.Elliptic.ballLower w z r))
  t197 : ∀ {E : Type 0} [inst : MetricSpace E] [ProperSpace E] {w : E → Real}, Continuous w → ∀ (z : E) {r : Real}, LE.le (0 : Real) r → Exists fun (x : E) => And (Membership.mem (Metric.closedBall z r) x) (Eq (w x) (OAI.Analysis.PDE.Elliptic.ballUpper w z r))
  t198 : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {K : Set E}, IsCompact K → ∀ {f : E → F} {k : Nat}, (∀ (x : E), Membership.mem K x → ContDiffAt Real (Nat.cast k) f x) → Exists fun (g : E → F) => And (ContDiff Real (Nat.cast k) g) (∀ (x : E), Membership.mem K x → Filter.EventuallyEq (nhds x) g f)
  t199 : ∀ {E : Type 0} [inst : MetricSpace E] [ProperSpace E] {J : Type 0} [inst_2 : Fintype J] {w : J → E → Real}, (∀ (j : J), Continuous (w j)) → ∀ (z : E) {r W : Real}, LE.le (0 : Real) r → (∀ (j : J) (x : E), Membership.mem (Metric.closedBall z r) x → LE.le (abs (w j x)) W) → LE.le (OAI.Analysis.PDE.Elliptic.familyOscillation w z r) (HMul.hMul (HMul.hMul (2 : Real) W) (Nat.cast (Fintype.card J)))
  t200 : ∀ {E : Type 0} [inst : MetricSpace E] [ProperSpace E] {J : Type 0} [inst_2 : Fintype J] {w : J → E → Real}, (∀ (j : J), Continuous (w j)) → ∀ (z : E) {r s : Real}, LE.le (0 : Real) r → LE.le r s → LE.le (OAI.Analysis.PDE.Elliptic.familyOscillation w z r) (OAI.Analysis.PDE.Elliptic.familyOscillation w z s)
  t201 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x : E), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (fderiv Real (gradient f) x))
  t202 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (z : E) (r : Real) (x : E), Eq (fderiv Real (gradient fun (y : E) => f (OAI.Analysis.PDE.Elliptic.rescalePoint z r y)) x) (HSMul.hSMul (HPow.hPow r (2 : Nat)) (fderiv Real (gradient f) (OAI.Analysis.PDE.Elliptic.rescalePoint z r x)))
  t203 : ∀ {B : Type 0} {J : Type 0} {V : Type 0} [inst : Fintype B] [Nonempty B] [inst_2 : Fintype J] [inst_3 : AddCommGroup V] [inst_4 : Module Real V] (v : B → J → V) (P : V), (∀ (b : B), Eq (Finset.sum Finset.univ fun (j : J) => v b j) P) → ∀ {m M : Real}, LT.lt (0 : Real) m → LE.le m M → Exists fun (δ : Real) => And (GT.gt δ (0 : Real)) (∀ (b₀ : B) (a : J → Real), (∀ (j : J), And (LE.le m (a j)) (LE.le (a j) M)) → Exists fun (c : B → J → Real) => And (∀ (b : B) (j : J), And (LE.le δ (c b j)) (LE.le (c b j) M)) (Eq (Finset.sum Finset.univ fun (b : B) => Finset.sum Finset.univ fun (j : J) => HSMul.hSMul (c b j) (v b j)) (Finset.sum Finset.univ fun (j : J) => HSMul.hSMul (a j) (v b₀ j))))
  t204 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f g : E → Real}, Differentiable Real f → Differentiable Real g → ∀ (c : Real) (x : E), Eq (gradient (fun (y : E) => HAdd.hAdd (f y) (HSMul.hSMul c (g y))) x) (HAdd.hAdd (gradient f x) (HSMul.hSMul c (gradient g x)))
  t205 : ∀ {ρ θ : Real}, LT.lt (0 : Real) ρ → LT.lt ρ (1 : Real) → LE.le (0 : Real) θ → LT.lt θ (1 : Real) → Exists fun (α : Real) => And (LT.lt (0 : Real) α) (And (LT.lt α (1 : Real)) (∀ (A B : Real), LE.le (0 : Real) A → LE.le (0 : Real) B → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (_ω : Real → Real), LE.le (_ω (1 : Real)) A → (∀ (r s : Real), LT.lt (0 : Real) r → LE.le r s → LE.le s (1 : Real) → LE.le (_ω r) (_ω s)) → (∀ (r : Real), LT.lt (0 : Real) r → LE.le r (1 : Real) → LE.le (_ω (HMul.hMul ρ r)) (HAdd.hAdd (HMul.hMul θ (_ω r)) (HMul.hMul B r))) → ∀ (r : Real), LT.lt (0 : Real) r → LE.le r (1 : Real) → LE.le (_ω r) (HMul.hMul C (HPow.hPow r α)))))
  t206 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x v w : E), Eq (Inner.inner Real (DFunLike.coe (fderiv Real (gradient f) x) v) w) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) x) v) w)
  t207 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (v x : E), Eq (Norm.norm v) (1 : Real) → LE.le (Norm.norm (HSub.hSub x (HSMul.hSMul (Inner.inner Real v x) v))) (Norm.norm x)
  t208 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {I : Type 0} [inst_2 : Fintype I] (b : OrthonormalBasis I Real E) (A : ContinuousLinearMap (RingHom.id Real) E E), Eq A (Finset.sum Finset.univ fun (j : I) => Finset.sum Finset.univ fun (i : I) => HSMul.hSMul (Inner.inner Real (DFunLike.coe b i) (DFunLike.coe A (DFunLike.coe b j))) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (DFunLike.coe b i)) (DFunLike.coe b j)))
  t209 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (z : E) (r : Real), ContDiff Real Top.top (OAI.Analysis.PDE.Elliptic.rescalePoint z r)
  t210 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (z x : E) {r : Real}, Ne r (0 : Real) → Eq (OAI.Analysis.PDE.Elliptic.rescalePoint z r (HSMul.hSMul (Inv.inv r) (HSub.hSub x z))) x
  t211 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {I : Type 0} [inst_2 : Fintype I] (b : OrthonormalBasis I Real E), Eq (HAdd.hAdd (Finset.sum Finset.univ fun (i : I) => DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (DFunLike.coe b i)) (DFunLike.coe b i)) (Finset.sum Finset.univ fun (i : I) => Finset.sum Finset.univ fun (j : I) => HAdd.hAdd (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (HAdd.hAdd (DFunLike.coe b i) (DFunLike.coe b j))) (HAdd.hAdd (DFunLike.coe b i) (DFunLike.coe b j))) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (HSub.hSub (DFunLike.coe b i) (DFunLike.coe b j))) (HSub.hSub (DFunLike.coe b i) (DFunLike.coe b j))))) (HSMul.hSMul (HAdd.hAdd (1 : Real) (HMul.hMul (4 : Real) (Nat.cast (Fintype.card I)))) (ContinuousLinearMap.id Real E))
  t212 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (3 : WithTop ENat) ψ → Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ)
  t213 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s → Real}, ContDiff Real (2 : WithTop ENat) B → ContDiff Real (2 : WithTop ENat) u → ∀ (A : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)), Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify A) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (Matrix.submatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => HAdd.hAdd (B y) (u y)) x) Fin.succ Fin.succ)) → ∀ {lam : Real}, LT.lt (0 : Real) lam → Eq (OAI.LinearAlgebra.Moore.mooreDet n (Matrix.submatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => HAdd.hAdd (B y) (u y)) x) Fin.succ Fin.succ)) (HMul.hMul lam (QuaternionAlgebra.re (A (0 : Fin (HAdd.hAdd n (1 : Nat))) (0 : Fin (HAdd.hAdd n (1 : Nat)))))) → Eq (OAI.LinearAlgebra.Moore.realTrace (HMul.hMul A (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x))) (0 : Real) → LE.le (HMul.hMul (Inv.inv lam) (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => HAdd.hAdd (B y) (u y)) x))) (OAI.LinearAlgebra.Moore.realTrace (HMul.hMul A (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)))
  t214 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (2 : WithTop ENat) B → ContDiff Real (2 : WithTop ENat) u → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => HAdd.hAdd (B y) (u y)) x) (HAdd.hAdd (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x))
  t215 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) B → ∀ (t : Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (r x) (0 : Real) → Filter.Eventually (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => Eq (r y) (0 : Real) → Eq (u y) (0 : Real)) (nhds x) → (Exists fun (v : Fin n → Quaternion Real) => And (Ne v (0 : Fin n → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x) v) (0 : Fin n → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) v) (0 : Fin n → Quaternion Real)) (Eq (dotProduct (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)) v) (0 : Quaternion Real))))) → Eq (QuaternionAlgebra.re (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => HAdd.hAdd (B y) (HMul.hMul t (u y))) x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x))) (0 : Real)
  t216 : ∀ {E A F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup A] [inst_3 : NormedSpace Real A] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace Real F] {Ω : Set (Prod E A)}, IsOpen Ω → ∀ {f : Prod E A → F}, ContDiffOn Real (WithTop.some Top.top) f Ω → ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Green.partialFirstDerivative f) Ω
  t217 : ∀ (E : Type 0) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] (k : WithTop ENat), ContDiff Real k fun (L : ContinuousLinearMap (RingHom.id Real) E E) => ContinuousLinearMap.det L
  t218 : ∀ (k : WithTop ENat), ContDiff Real k OAI.Analysis.PDE.Green.energyComplexTime
  t219 : ∀ (n s : Nat) (k : WithTop ENat), ContDiff Real k fun (p : Prod (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) s) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) => OAI.Analysis.PDE.Green.fiberEmbedding n s (Prod.fst p) (Prod.snd p)
  t220 : ∀ {E : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : Fintype ι] (d : ι → E) (K : ι → ι → E → Real) {r u : E → Real}, (∀ (i j : ι), ContDiff Real (1 : WithTop ENat) (K i j)) → ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) u → ContDiff Real (1 : WithTop ENat) (OAI.Analysis.PDE.Green.normalRealFlux d K r u)
  t221 : ∀ (d : Nat) (k : WithTop ENat), ContDiff Real k fun (p : Prod Complex (Option (Fin d) → Complex)) => OAI.Analysis.Calculus.Current.physicalEmbedding (Prod.fst p) (Prod.snd p)
  t222 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (WithTop.some Top.top) ψ → ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ)
  t223 : ∀ (k : WithTop ENat), ContDiff Real k fun (q : Quaternion Real) => QuaternionAlgebra.re q
  t224 : ∀ {E : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : Fintype I] (d : I → E) (K : I → I → E → Real) {u v : E → Real}, (∀ (i j : I), ContDiff Real (1 : WithTop ENat) (K i j)) → ContDiff Real (2 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) v → ∀ (i : I), ContDiff Real (1 : WithTop ENat) (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i)
  t225 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) (lam : Real) {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s → Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)}, Continuous A → ∀ {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s → Real}, ContDiff Real (3 : WithTop ENat) B → ContDiff Real (3 : WithTop ENat) u → Continuous (OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u)
  t226 : ∀ {n s : Nat} {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s → Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)}, Continuous A → Continuous fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => QuaternionAlgebra.re (A x (0 : Fin (HAdd.hAdd n (1 : Nat))) (0 : Fin (HAdd.hAdd n (1 : Nat))))
  t227 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion Real)}, Continuous A → ∀ {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (3 : WithTop ENat) u → Continuous fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => OAI.LinearAlgebra.Moore.realTrace (HMul.hMul (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x))
  t228 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s → Real}, ContDiff Real (3 : WithTop ENat) B → ContDiff Real (3 : WithTop ENat) u → Continuous (OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u)
  t229 : ∀ {s : Nat} (e : Fin s → Quaternion Real), (∀ (α β : Fin s), Eq (QuaternionAlgebra.re (HMul.hMul (e α) (Star.star (e β)))) (ite (Eq α β) (1 : Real) (0 : Real))) → ∀ {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) s → Real}, ContDiff Real (3 : WithTop ENat) η → Continuous (Laplacian.laplacian η)
  t230 : ∀ {d : Nat} (a : Real), LT.lt (0 : Real) a → ∀ {T : Set Complex}, IsCompact T → (∀ (τ : Complex), Membership.mem T τ → LE.le a (Norm.norm τ)) → Exists fun (R : Prod Complex (Option (Fin d) → Complex) → Real) => And (ContDiff Real (3 : WithTop ENat) R) (And (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → Filter.EventuallyEq (nhds { fst := τ, snd := q }) R fun (p : Prod Complex (Option (Fin d) → Complex)) => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a (Prod.fst p) (Prod.snd p)) (And (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), Iff (LT.lt (R { fst := τ, snd := q }) (0 : Real)) (LT.lt (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))) (And (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), Iff (LE.le (R { fst := τ, snd := q }) (0 : Real)) (LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))) (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), Eq (R { fst := τ, snd := q }) (0 : Real) → Ne (fderiv Real R { fst := τ, snd := q }) (0 : ContinuousLinearMap (RingHom.id Real) (Prod Complex (Option (Fin d) → Complex)) Real)))))
  t231 : ∀ {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real}, HasCompactSupport η → Exists fun (L : Real) => And (LT.lt (0 : Real) L) (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem (tsupport η) z → ∀ (j : Fin (3 : Nat)), And (LT.lt (Neg.neg L) (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := j })) (LT.lt (WithLp.ofLp z { fst := (0 : Fin (1 : Nat)), snd := j }) L))
  t232 : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (L : ContinuousLinearMap (RingHom.id Real) E F), Function.Surjective (DFunLike.coe L) → ∀ {f : F → Real} {x : E}, DifferentiableAt Real f (DFunLike.coe L x) → Ne (fderiv Real f (DFunLike.coe L x)) (0 : ContinuousLinearMap (RingHom.id Real) F Real) → Ne (fderiv Real (fun (y : E) => f (DFunLike.coe L y)) x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)
  t233 : ∀ (d : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (OAI.Analysis.PDE.Green.energyComplexTime (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) x))
  t234 : ∀ {d : Nat} {R : Prod Complex (Option (Fin d) → Complex) → Real}, ContDiff Real (1 : WithTop ENat) R → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)}, Ne (fderiv Real R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : ContinuousLinearMap (RingHom.id Real) (Prod Complex (Option (Fin d) → Complex)) Real) → Ne (fderiv Real (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y)) x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) Real)
  t235 : ∀ {d : Nat} {R : Prod Complex (Option (Fin d) → Complex) → Real}, ContDiff Real (1 : WithTop ENat) R → ∀ {T : Set Complex} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real}, LE.le (Set.image OAI.Analysis.PDE.Green.energyComplexTime (tsupport η)) T → (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), Eq (R { fst := τ, snd := q }) (0 : Real) → Ne (fderiv Real R { fst := τ, snd := q }) (0 : ContinuousLinearMap (RingHom.id Real) (Prod Complex (Option (Fin d) → Complex)) Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), Eq (R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : Real) → Or (Ne (fderiv Real (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y)) x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) Real)) (Filter.EventuallyEq (nhds x) (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) y)) fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => (0 : Real))
  t236 : ∀ {E A F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup A] [inst_3 : NormedSpace Real A] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace Real F] {Ω : Set (Prod E A)}, IsOpen Ω → ∀ {f : Prod E A → F}, ContDiffOn Real (WithTop.some Top.top) f Ω → ∀ (x : E) (a : A), Membership.mem Ω { fst := x, snd := a } → HasFDerivAt (fun (y : E) => f { fst := y, snd := a }) (OAI.Analysis.PDE.Green.partialFirstDerivative f { fst := x, snd := a }) x
  t237 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : MeasureTheory.MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] {n : Nat} {S : Set E}, Bornology.IsBounded S → ∀ {u v : E → Real} {A D V : E → Matrix (Fin n) (Fin n) (Quaternion Real)}, Continuous u → Continuous v → Continuous A → Continuous D → Continuous V → (∀ (t : Real), Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume S) fun (x : E) => HMul.hMul (u x) (OAI.LinearAlgebra.Moore.mooreDifferential n (HAdd.hAdd (A x) (HSMul.hSMul t (D x))) (V x))) (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume S) fun (x : E) => HMul.hMul (v x) (OAI.LinearAlgebra.Moore.mooreDifferential n (HAdd.hAdd (A x) (HSMul.hSMul t (D x))) (D x)))) → Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume S) fun (x : E) => intervalIntegral (fun (t : Real) => HMul.hMul (u x) (OAI.LinearAlgebra.Moore.mooreDifferential n (HAdd.hAdd (A x) (HSMul.hSMul t (D x))) (V x))) (0 : Real) (1 : Real) MeasureTheory.MeasureSpace.volume) (MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume S) fun (x : E) => HMul.hMul (v x) (HSub.hSub (OAI.LinearAlgebra.Moore.mooreDet n (HAdd.hAdd (A x) (D x))) (OAI.LinearAlgebra.Moore.mooreDet n (A x))))
  t238 : ∀ {d : Nat} (a : Real) (τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → IsOpen (Set.ofPred fun (q : Option (Fin d) → Complex) => LT.lt (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))
  t239 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] {f : E → Real} {x : E}, Ne (Laplacian.laplacian f x) (0 : Real) → Membership.mem (tsupport f) x
  t240 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [CompleteSpace E] {K : Set E}, IsCompact K → ∀ {r q₀ q₁ v : E → Real}, ContDiff Real (1 : WithTop ENat) r → ContDiff Real (1 : WithTop ENat) q₀ → ContDiff Real (1 : WithTop ENat) q₁ → Continuous v → ∀ {ε : Real}, LE.le (0 : Real) ε → (∀ (x : E), Membership.mem K x → Eq (r x) (0 : Real) → Or (And (Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) (And (Filter.Eventually (fun (y : E) => Eq (r y) (0 : Real) → LE.le (Norm.norm (q₀ y)) ε) (nhds x)) (Filter.Eventually (fun (y : E) => Eq (r y) (0 : Real) → Eq (q₁ y) (0 : Real)) (nhds x)))) (And (Filter.EventuallyEq (nhds x) v fun (x : E) => (0 : Real)) (Filter.EventuallyEq (nhds x) q₁ fun (x : E) => (0 : Real)))) → Exists fun (C : Real) => And (LE.le (0 : Real) C) (∀ (x : E), Membership.mem K x → LE.le (Norm.norm (HAdd.hAdd (HMul.hMul (v x) (q₀ x)) (q₁ x))) (HAdd.hAdd (HMul.hMul ε (Norm.norm (v x))) (HMul.hMul C (Norm.norm (r x)))))
  t241 : ∀ {n s : Nat} (e : Fin s → Quaternion Real), (∀ (α β : Fin s), Eq (QuaternionAlgebra.re (HMul.hMul (e α) (Star.star (e β)))) (ite (Eq α β) (1 : Real) (0 : Real))) → ∀ {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) s → Real}, ContDiff Real (2 : WithTop ENat) η → ∀ (A : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)), Matrix.IsHermitian A → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (Matrix.submatrix A Fin.succ Fin.succ)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s), Eq (OAI.LinearAlgebra.Moore.mooreDifferential (HAdd.hAdd n (1 : Nat)) A (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) y)) x)) (HMul.hMul (Laplacian.laplacian η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) x)) (OAI.LinearAlgebra.Moore.mooreDet n (Matrix.submatrix A Fin.succ Fin.succ)))
  t242 : ∀ (n : Nat) (A : Matrix (Fin n) (Fin n) (Quaternion Real)), Eq (OAI.LinearAlgebra.Moore.mooreDifferential n A (0 : Matrix (Fin n) (Fin n) (Quaternion Real))) (0 : Real)
  t243 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion Real)) (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) {ε G : Real}, LE.le (Norm.norm (Matrix.vecMul (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)) (A x))) ε → LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)) G → LE.le (Norm.norm (OAI.Analysis.PDE.Green.normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun (p q : Prod (Fin n) (Fin s)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x)) (HMul.hMul (HMul.hMul (Nat.cast n) ε) G)
  t244 : ∀ {d k : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (1 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd k (1 : Nat)))), LE.le (0 : Real) (OAI.Analysis.PDE.Green.physicalCutoffConstant c)
  t245 : ∀ {d : Nat} (a : Real) (τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → Eq (Set.image (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) (OAI.Analysis.Calculus.Current.fiberParameterBall d)) (Set.ofPred fun (q : Option (Fin d) → Complex) => LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))
  t246 : ∀ {d m : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) {L : Real}, LE.le (0 : Real) L → LE.le (OAI.Analysis.PDE.Green.physicalTimeBoxLower c L) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c L)
  t247 : ∀ {d m k : Nat} (c : Equiv (Prod (Fin (HAdd.hAdd d (2 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd m (1 : Nat)))) (b : Equiv (Prod (Fin (HAdd.hAdd d (1 : Nat))) (Fin (3 : Nat))) (Fin (HAdd.hAdd k (1 : Nat)))) (L : Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le (Set.preimage (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd d (1 : Nat)) (3 : Nat) z) (Set.preimage (DFunLike.coe (OAI.Analysis.PDE.Green.euclideanCoordinates c)) (Set.Icc (OAI.Analysis.PDE.Green.physicalTimeBoxLower c L) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c L)))) (Set.preimage (DFunLike.coe (OAI.Analysis.PDE.Green.euclideanCoordinates b)) (Set.Icc (OAI.Analysis.PDE.Green.physicalBoxLower (OAI.Analysis.PDE.Green.physicalOptionCoordinates b)) (OAI.Analysis.PDE.Green.physicalBoxUpper (OAI.Analysis.PDE.Green.physicalOptionCoordinates b))))
  t248 : ∀ {d : Nat} (a : Real) (τ : Complex) (q : Option (Fin d) → Complex), Eq (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (HSub.hSub (HMul.hMul (100 : Real) (Finset.sum Finset.univ fun (i : Option (Fin d)) => HPow.hPow (Norm.norm (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i)) (2 : Nat))) (1 : Real))
  t249 : ∀ {d : Nat} (a : Real) (R : Prod Complex (Option (Fin d) → Complex) → Real) {T : Set Complex}, (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → Filter.EventuallyEq (nhds { fst := τ, snd := q }) R fun (p : Prod Complex (Option (Fin d) → Complex)) => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a (Prod.fst p) (Prod.snd p)) → (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), Iff (LE.le (R { fst := τ, snd := q }) (0 : Real)) (LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)}, Membership.mem T (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) → Eq (R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : Real) → Filter.EventuallyEq (nhds x) (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y)) (OAI.Analysis.PDE.Green.physicalFullDefining d a)
  t250 : ∀ {d : Nat} (a : Real) (R : Prod Complex (Option (Fin d) → Complex) → Real) {T : Set Complex}, (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → Filter.EventuallyEq (nhds { fst := τ, snd := q }) R fun (p : Prod Complex (Option (Fin d) → Complex)) => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a (Prod.fst p) (Prod.snd p)) → (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), Iff (LE.le (R { fst := τ, snd := q }) (0 : Real)) (LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))) → ∀ (e : Fin (3 : Nat) → Quaternion Real) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)}, Membership.mem T (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) → Eq (R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : Real) → (Exists fun (w : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real) => And (Ne w (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) w) (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) w) (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (Eq (dotProduct (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x)) w) (0 : Quaternion Real))))) → Exists fun (w : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real) => And (Ne w (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y)) x) w) (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (And (Eq (Matrix.mulVec (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) w) (0 : Fin (HAdd.hAdd d (2 : Nat)) → Quaternion Real)) (Eq (dotProduct (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y)) x)) w) (0 : Quaternion Real))))
  t251 : ∀ {d : Nat} (a : Real) (R : Prod Complex (Option (Fin d) → Complex) → Real) {T : Set Complex}, (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → Filter.EventuallyEq (nhds { fst := τ, snd := q }) R fun (p : Prod Complex (Option (Fin d) → Complex)) => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a (Prod.fst p) (Prod.snd p)) → (∀ (τ : Complex), Membership.mem T τ → ∀ (q : Option (Fin d) → Complex), Iff (LE.le (R { fst := τ, snd := q }) (0 : Real)) (LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real))) → (∀ (τ : Complex), Membership.mem T τ → And (LT.lt a (Norm.norm τ)) (LT.lt (Norm.norm τ) (4 : Real))) → ∀ (e : Fin (3 : Nat) → Quaternion Real) (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Matrix (Fin (HAdd.hAdd d (2 : Nat))) (Fin (HAdd.hAdd d (2 : Nat))) (Quaternion Real)) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat) → Real) (ε G : Real), (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)), And (LT.lt a (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)))) (LT.lt (Norm.norm (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) (4 : Real)) → Eq (OAI.Analysis.PDE.Green.physicalFullDefining d a x) (0 : Real) → And (Eq (u x) (0 : Real)) (And (LE.le (Norm.norm (Matrix.vecMul (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x)) (A x))) ε) (LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)) G))) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)}, Membership.mem T (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) → Eq (R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x)) (0 : Real) → Filter.Eventually (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => Eq (R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) y)) (0 : Real) → And (Eq (u y) (0 : Real)) (And (LE.le (Norm.norm (Matrix.vecMul (Star.star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => R (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) z)) y)) (A y))) ε) (LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y)) G))) (nhds x)
  t252 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}, Filter.EventuallyEq (nhds x) f g → Eq (OAI.Analysis.PDE.Dirichlet.quaternionGradient e f x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e g x)
  t253 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (2 : WithTop ENat) B → ContDiff Real (2 : WithTop ENat) u → ∀ (t : Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => HAdd.hAdd (B y) (HMul.hMul t (u y))) x) (HAdd.hAdd (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) (HSMul.hSMul t (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)))
  t254 : ∀ {n s : Nat} (e : Fin s → Quaternion Real), (∀ (α β : Fin s), Eq (QuaternionAlgebra.re (HMul.hMul (e α) (Star.star (e β)))) (ite (Eq α β) (1 : Real) (0 : Real))) → ∀ {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) s → Real}, ContDiff Real (2 : WithTop ENat) η → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s), Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) y)) x) (HSMul.hSMul (Laplacian.laplacian η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) x)) (OAI.LinearAlgebra.Moore.coordinateProjector (HAdd.hAdd n (1 : Nat)) (0 : Fin (HAdd.hAdd n (1 : Nat)))))
  t255 : ∀ {E : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : Fintype I] (d : I → E) (K : I → I → E → Real) {v : E → Real}, (∀ (i j : I), ContDiff Real (1 : WithTop ENat) (K i j)) → ContDiff Real (2 : WithTop ENat) v → ∀ (x : E), (∀ (j : I), Eq (Finset.sum Finset.univ fun (i : I) => DFunLike.coe (fderiv Real (K i j) x) (d i)) (0 : Real)) → Eq (Finset.sum Finset.univ fun (i : I) => DFunLike.coe (fderiv Real (OAI.Analysis.PDE.Green.realFlux d K v i) x) (d i)) (Finset.sum Finset.univ fun (i : I) => Finset.sum Finset.univ fun (j : I) => HMul.hMul (K i j x) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real v) x) (d i)) (d j)))
  t256 : ∀ {n s : Nat} (e : Fin s → Quaternion Real), (∀ (α β : Fin s), Eq (QuaternionAlgebra.re (HMul.hMul (e α) (Star.star (e β)))) (ite (Eq α β) (1 : Real) (0 : Real))) → ∀ {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) s → Real}, ContDiff Real (2 : WithTop ENat) η → ∀ (A : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s), Eq (OAI.LinearAlgebra.Moore.realTrace (HMul.hMul A (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) y)) x))) (HMul.hMul (Laplacian.laplacian η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) x)) (QuaternionAlgebra.re (A (0 : Fin (HAdd.hAdd n (1 : Nat))) (0 : Fin (HAdd.hAdd n (1 : Nat))))))
  t257 : ∀ {x y c : Real}, LE.le (Norm.norm (HSub.hSub x y)) c → LE.le (HSub.hSub y x) c
  t258 : ∀ {E : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : Fintype I] (d : I → E) (K : I → I → E → Real) {u v : E → Real}, (∀ (i j : I), ContDiff Real (1 : WithTop ENat) (K i j)) → ContDiff Real (2 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) v → (∀ (i j : I) (x : E), Eq (K i j x) (K j i x)) → ∀ (x : E), Eq (Finset.sum Finset.univ fun (i : I) => DFunLike.coe (fderiv Real (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x) (d i)) (HSub.hSub (HMul.hMul (u x) (Finset.sum Finset.univ fun (i : I) => DFunLike.coe (fderiv Real (OAI.Analysis.PDE.Green.realFlux d K v i) x) (d i))) (HMul.hMul (v x) (Finset.sum Finset.univ fun (i : I) => DFunLike.coe (fderiv Real (OAI.Analysis.PDE.Green.realFlux d K u i) x) (d i))))
  t259 : ∀ {E : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : Fintype I] (d : I → E) (K : I → I → E → Real) (u v : E → Real) (x : E), (Filter.EventuallyEq (nhds x) v fun (x : E) => (0 : Real)) → Filter.Eventually (fun (y : E) => ∀ (i : I), Eq (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i y) (0 : Real)) (nhds x)
  t260 : ∀ {E : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : Fintype ι] (d : ι → E) (K : ι → ι → E → Real) (r u v : E → Real) (x : E), Eq (Finset.sum Finset.univ fun (i : ι) => HMul.hMul (DFunLike.coe (fderiv Real r x) (d i)) (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i x)) (HAdd.hAdd (HMul.hMul (v x) (Neg.neg (OAI.Analysis.PDE.Green.normalRealFlux d K r u x))) (HMul.hMul (u x) (OAI.Analysis.PDE.Green.normalRealFlux d K r v x)))
  t261 : ∀ {E : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [CompleteSpace E] [inst_3 : Fintype I] (d : I → E) (K : I → I → E → Real) {r u v : E → Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (2 : WithTop ENat) u → ∀ (x : E), Eq (r x) (0 : Real) → Filter.Eventually (fun (y : E) => Eq (r y) (0 : Real) → Eq (u y) (0 : Real)) (nhds x) → Eq (Finset.sum Finset.univ fun (i : I) => Finset.sum Finset.univ fun (j : I) => HMul.hMul (K i j x) (HMul.hMul (DFunLike.coe (fderiv Real r x) (d i)) (DFunLike.coe (fderiv Real r x) (d j)))) (0 : Real) → Eq (Finset.sum Finset.univ fun (i : I) => HMul.hMul (DFunLike.coe (fderiv Real r x) (d i)) (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i x)) (0 : Real)
  t262 : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (L : ContinuousLinearMap (RingHom.id Real) E F) {f : F → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x a b : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real fun (y : E) => f (DFunLike.coe L y)) x) a) b) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) (DFunLike.coe L x)) (DFunLike.coe L a)) (DFunLike.coe L b))
  t263 : ∀ {n s : Nat} (e : Fin s → Quaternion Real) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s → Real}, ContDiff Real (2 : WithTop ENat) B → ContDiff Real (2 : WithTop ENat) u → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s), Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (Matrix.submatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) Fin.succ Fin.succ)) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (Matrix.submatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => HAdd.hAdd (B y) (u y)) x) Fin.succ Fin.succ)) → ∀ {t : Real}, Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (Matrix.submatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => HAdd.hAdd (B y) (HMul.hMul t (u y))) x) Fin.succ Fin.succ))
  t264 : ∀ {d : Nat} {T : Set Complex} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat) → Real}, LE.le (Set.image OAI.Analysis.PDE.Green.energyComplexTime (tsupport η)) T → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)}, Not (Membership.mem T (Prod.fst (DFunLike.coe (OAI.Analysis.PDE.Green.fullPhysicalProjection d) x))) → Filter.EventuallyEq (nhds x) (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection (HAdd.hAdd d (1 : Nat)) (3 : Nat)) y)) fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (2 : Nat)) (3 : Nat)) => (0 : Real)
  t265 : ∀ {n s : Nat} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) s → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s}, Not (Membership.mem (tsupport η) (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) x)) → Filter.EventuallyEq (nhds x) (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => η (DFunLike.coe (OAI.Analysis.PDE.Green.timeProjection n s) y)) fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) s) => (0 : Real)
  t266 : ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : AddCommGroup T] (L : AddMonoidHom T E), (∀ (R : Real), Set.Finite (Set.ofPred fun (z : T) => LE.le (Norm.norm (DFunLike.coe L z)) R)) → ∀ {φ : E → Real}, ContDiff Real (WithTop.some Top.top) φ → HasCompactSupport φ → ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Variational.discretePeriodization L φ)
  t267 : ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : AddCommGroup T] (L : AddMonoidHom T E) (φ : E → Real) (k : T) (x : E), Eq (OAI.Analysis.PDE.Variational.discretePeriodization L φ (HAdd.hAdd x (DFunLike.coe L k))) (OAI.Analysis.PDE.Variational.discretePeriodization L φ x)
  t268 : ∀ {E : Type 0} {T : Type 0} [inst : NormedAddCommGroup E] [inst_1 : AddCommGroup T] (L : AddMonoidHom T E) (φ : E → Real) (x : E), (∀ (z : T), Ne z (0 : T) → Eq (φ (HAdd.hAdd x (DFunLike.coe L z))) (0 : Real)) → Eq (OAI.Analysis.PDE.Variational.discretePeriodization L φ x) (φ x)
  t269 : ∀ {n : Nat} (ell : Real) (c : Fin n → Quaternion Real) (D C : Matrix (Fin n) (Fin n) (Quaternion Real)), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify D) → Eq (HMul.hMul D C) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)) → Eq (HMul.hMul C D) (1 : Matrix (Fin n) (Fin n) (Quaternion Real)) → Eq ell (HAdd.hAdd (HDiv.hDiv (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (OAI.LinearAlgebra.Moore.hermitianBlock ell c D)) (OAI.LinearAlgebra.Moore.mooreDet n D)) (QuaternionAlgebra.re (OAI.Analysis.PDE.Dirichlet.quaternionForm C c)))
  t270 : ∀ {n : Nat} (A : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)), Matrix.IsHermitian A → Eq A (OAI.LinearAlgebra.Moore.hermitianBlock (QuaternionAlgebra.re (A (0 : Fin (HAdd.hAdd n (1 : Nat))) (0 : Fin (HAdd.hAdd n (1 : Nat))))) (fun (i : Fin n) => A (Fin.succ i) (0 : Fin (HAdd.hAdd n (1 : Nat)))) (Matrix.submatrix A Fin.succ Fin.succ))
  t271 : ∀ {n : Nat} (ell : Real) (c : Fin n → Quaternion Real) (D : Matrix (Fin n) (Fin n) (Quaternion Real)), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify D) → Eq (QuaternionAlgebra.re (OAI.LinearAlgebra.Moore.mooreCofactor (HAdd.hAdd n (1 : Nat)) (OAI.LinearAlgebra.Moore.hermitianBlock ell c D) (0 : Fin (HAdd.hAdd n (1 : Nat))) (0 : Fin (HAdd.hAdd n (1 : Nat))))) (OAI.LinearAlgebra.Moore.mooreDet n D)
end

section
namespace OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := RestrCutA
def H2 : Prop := RestrCutA → OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ S : Set (EuclideanSpace ℝ (Fin n)), Kakeya.IsKakeya S → (n : ENNReal) ≤ dimH S
theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 => h2 h1
end OMA.R_Kakeya_kakeya_set_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
end
