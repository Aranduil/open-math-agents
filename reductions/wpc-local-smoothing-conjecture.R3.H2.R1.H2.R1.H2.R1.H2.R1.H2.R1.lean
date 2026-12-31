import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean 4.33.1 skeleton block R_B R: R9..R10)
-/

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA]
namespace OAI.Analysis.PDE.Concentration
private theorem latticePeriodic_of_basis_periods : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {W : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {f : E → W}, (∀ (i : ι), Function.Periodic f (DFunLike.coe (ContinuousLinearEquiv.symm e) (DFunLike.coe b i, (0 : V)))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f := _ca.t75
end OAI.Analysis.PDE.Concentration
namespace OAI.Analysis.PDE.Dirichlet.LatticePeriodic
private theorem add : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {f g : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => HAdd.hAdd (f x) (g x) := _ca.t135
end OAI.Analysis.PDE.Dirichlet.LatticePeriodic
namespace OAI.Analysis.PDE.Dirichlet.LatticePeriodic
private theorem comp : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {W : Type 0} {X : Type 0} {f : E → W}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (g : W → X), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => g (f x) := _ca.t136
end OAI.Analysis.PDE.Dirichlet.LatticePeriodic
namespace OAI.Analysis.PDE.Dirichlet.LatticePeriodic
private theorem quaternionHessian : ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] {n s : Nat} {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (Prod P V)} {b : Module.Basis ι Real P} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (slots : Fin s → Quaternion Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f) := _ca.t138
end OAI.Analysis.PDE.Dirichlet.LatticePeriodic
namespace OAI.Analysis.PDE.Dirichlet.LatticePeriodic
private theorem smul : ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {f : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ (c : Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => HSMul.hSMul c (f x) := _ca.t140
end OAI.Analysis.PDE.Dirichlet.LatticePeriodic
namespace OAI.Analysis.PDE.Dirichlet
private theorem lattice_translate_eq : ∀ {E : Type 0} {P : Type 0} {V : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (x : E) (l : P), Eq (DFunLike.coe (ContinuousLinearEquiv.symm e) (HAdd.hAdd (Prod.fst (DFunLike.coe e x)) l, Prod.snd (DFunLike.coe e x))) (HAdd.hAdd (DFunLike.coe (ContinuousLinearEquiv.symm e) (l, (0 : V))) x) := _ca.t153
end OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Dirichlet
private theorem quaternionHessian_congr_germ : ∀ {m s : Nat} (e : Fin s → Quaternion Real) {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s}, Filter.EventuallyEq (nhds x) f g → Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x) := _ca.t168
end OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Dirichlet
private theorem quaternionHessian_translation : ∀ {n s : Nat} (e : Fin s → Quaternion Real) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real) (a x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) => f (HAdd.hAdd a y)) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (HAdd.hAdd a x)) := _ca.t169
end OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Dirichlet
private theorem quaternionic_dirichlet_uniqueness_continuous_lattice : ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] {n : Nat}, LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiffOn Real (2 : WithTop ENat) f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) → ContDiffOn Real (2 : WithTop ENat) g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) → ContDiff Real (2 : WithTop ENat) r → ContinuousOn f (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → ContinuousOn g (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (f x) (g x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Eq (f x) (g x) := _ca.t174
end OAI.Analysis.PDE.Dirichlet
namespace OAI.Analysis.PDE.Green
private theorem second_fderiv_comp_linear : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (L : ContinuousLinearMap (RingHom.id Real) E F) {f : F → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x a b : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real fun (y : E) => f (DFunLike.coe L y)) x) a) b) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) (DFunLike.coe L x)) (DFunLike.coe L a)) (DFunLike.coe L b)) := _ca.t262
end OAI.Analysis.PDE.Green

-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.LocalPencil ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.LocalLaplacian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.SmallGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.SmallCurrent ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise Topology
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticePropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Propagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.EnergyCylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
public def packetEnergy {d : ℕ} {ι : Type 0} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (lam : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :=
  OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
    (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u
public def packetPropagationError {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ε G : ℝ) : ℝ :=
  |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
    ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeLocalPropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalPropagation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalCylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Solution ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
public def packetFullCoordinates (n : ℕ) : (Fin (n + 3) × Fin 3) ≃ Fin ((3 * n + 8) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))
public def packetSpatialCoordinates (n : ℕ) : (Fin (n + 2) × Fin 3) ≃ Fin ((3 * n + 5) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))
public structure PhysicalPacketSolution {n : ℕ} {ι : Type 0} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ
  smooth : PacketLocalSmooth (n + 1) a u
  periodic : ∀ (j : Fin (n + 2)) x,
    u (x + physicalCellPeriod (packetFullCoordinates n) R j) = u x
  nonpositive : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0
  boundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
    ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0
  admissible : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ)).PosDef
  equation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun y => lam * physicalBackground (n + 1) y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re
variable {n : ℕ} {ι : Type 0} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ} {lam : ℝ}
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.UniformBarrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.UniformBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Gradient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff MatrixOrder ComplexOrder Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Error ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology Matrix.Norms.Elementwise
public def packetFluxConstant (d : ℕ) : ℝ := 40 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2
public def packetErrorConstant (n : ℕ) (G C : ℝ) : ℝ :=
  ((n : ℝ) + 3) * packetFluxConstant (n + 1) * G *
    OAI.Analysis.PDE.Green.physicalCutoffConstant (packetSpatialCoordinates n) * C
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.GreenCell ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.EnergyBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WaveIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Restricted ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NormalizedPacket ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LogarithmicScale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology
public def packetLogScale (D h : ℝ) : ℝ := D * (1 + Real.log h⁻¹)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorScale ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped Topology
public def packetFrame {d : ℕ} (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)) :
    OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).trans (R.trans (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm)
public def logarithmicSectorWidth (γ₀ L : ℝ) : ℝ := γ₀ / Real.sqrt L
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.LogarithmicFactors ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open scoped ENNReal
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SpectralPolynomial ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
local instance spectralPolynomialCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance spectralPolynomialCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance spectralPolynomialCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    C(UnitAddTorus (Fin n), ℂ) :=
  OAI.Analysis.PDE.Concentration.torusIndexedWave (fun k : s => k.val)
    (fun k => φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LogBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Zero ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.MixedBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.TorusCoordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets
local instance torusCoordinatesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusCoordinatesCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusCoordinatesCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PeriodicMixed ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
local instance periodicMixedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicMixedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicMixedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FiniteSector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
local instance finiteSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance finiteSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance finiteSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ProjectedSector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
local instance projectedSectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance projectedSectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance projectedSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public abbrev SectorPolynomialSolution {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h L : ℝ) (s : Finset (Fin (n + 2) → ℤ))
    (φ : EuclideanSpace ℝ (Fin (n + 2)) → ℂ) (f : UnitAddTorus (Fin (n + 2)) → ℂ) :=
  let κ := fun j : s => gaussianFrequencyK (orientedPeriodicFrequency R j.val)
  let v := fun j : s => realGaussianVelocity (orientedPeriodicFrequency R j.val)
  let a := fun j : s => φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency j.val) * UnitAddTorus.mFourierCoeff f j.val
  let P := packetSupNorm κ (fun j => (a j).re) (fun j => (a j).im) v
  PhysicalPacketSolution R.toContinuousLinearEquiv h (h * L) κ
    (fun j => P⁻¹ * (a j).re) (fun j => P⁻¹ * (a j).im) v (largeBackground (n + 1) h)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.NormConversion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory
open scoped ENNReal
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PeriodicNorm ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Fourier.WavePackets
open scoped ENNReal
local instance periodicNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicNormCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicNormCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Bernstein ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal
local instance bernsteinCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance bernsteinCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance bernsteinCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def frequencyBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AmplitudeCount ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
local instance amplitudeCountCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance amplitudeCountCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance amplitudeCountCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Preprojection ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ENNReal FourierTransform ContDiff
local instance preprojectionCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance preprojectionCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance preprojectionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Amplitude ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
public noncomputable def amplitudeTruncation {X : Type 0} (a : ℝ) (f : X → ℂ) : X → ℂ :=
  {x | ‖f x‖ < a}.indicator f
public noncomputable def amplitudePiece {X : Type 0} (j : ℕ) (f : X → ℂ) : X → ℂ :=
  {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)}.indicator f
section Periodic
noncomputable local instance amplitudeCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance amplitudeCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance amplitudeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end Periodic
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorAssembly ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform
noncomputable local instance assemblyCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance assemblyCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance assemblyCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.RestrictedSector ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff
noncomputable local instance restrictedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance restrictedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance restrictedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.PDE.Concentration.SectorNormBound ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Fourier.WavePackets
open scoped ENNReal
local instance sectorNormCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorNormCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorNormCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.SectorFromPDE ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ENNReal
local instance sectorFromPDECircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorFromPDECircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorFromPDECircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def PositivePacketSolvability (n : ℕ) : Prop :=
  ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (h L : ℝ),
    0 < h → 1 ≤ L → h * L ≤ 1 / 4 →
    ∀ (s : Finset (Fin (n + 2) → ℤ)) (φ : Space (n + 2) → ℂ),
      (∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)) →
      ∀ f : UnitAddTorus (Fin (n + 2)) → ℂ,
        Nonempty (OAI.Analysis.PDE.Concentration.SectorPolynomialSolution R h L s φ f)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.NormalizedCritical ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ENNReal ContDiff
local instance normalizedCriticalCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance normalizedCriticalCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance normalizedCriticalCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AllScales ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
local instance allScalesCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance allScalesCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance allScalesCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.QuaternionPadding ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology
public def dropFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 where
  toFun x := WithLp.toLp 2 (fun i => x (i.1, i.2.castSucc))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
public def dropFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 :=
  (dropFourthLinear m).toContinuousLinearMap
public def insertFourthLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun x := WithLp.toLp 2 (fun i => Fin.lastCases 0 (fun a => x (i.1, a)) i.2)
  map_add' x y := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b) + y (i, b)) a =
      Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a +
        Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => y (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c x := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => c * x (i, b)) a =
      c * Fin.lastCases (motive := fun _ => ℝ) 0 (fun b => x (i, b)) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]
public def insertFourth (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (insertFourthLinear m).toContinuousLinearMap
@[simp] theorem dropFourth_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) (a : Fin 3) :
    dropFourth m x (i, a) = x (i, a.castSucc) := rfl
@[simp] theorem insertFourth_castSucc (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) (a : Fin 3) :
    insertFourth m x (i, a.castSucc) = x (i, a) := by
  change Fin.lastCases 0 (fun a => x (i, a)) a.castSucc = x (i, a)
  exact Fin.lastCases_castSucc a
@[simp] theorem insertFourth_last (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (i : Fin m) :
    insertFourth m x (i, Fin.last 3) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) 0 (fun a => x (i, a)) (Fin.last 3) = 0
  exact Fin.lastCases_last
@[simp] theorem dropFourth_insertFourth (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    dropFourth m (insertFourth m x) = x := by ext ⟨i, a⟩; simp
@[simp] theorem dropFourth_coordinate_castSucc (m : ℕ) (i : Fin m) (a : Fin 3) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a.castSucc)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (i, a) := by
  ext ⟨j, b⟩
  simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]
@[simp] theorem dropFourth_coordinate_last (m : ℕ) (i : Fin m) :
    dropFourth m (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, Fin.last 3)) = 0 := by
  ext ⟨j, b⟩
  simp only [dropFourth_apply, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply, Prod.mk.injEq,
    Fin.castSucc_ne_last, and_false, ite_false, PiLp.zero_apply]
@[simp] theorem fourSlots_castSucc (a : Fin 3) : OAI.Analysis.Calculus.Quaternion.fourSlots a.castSucc = OAI.Analysis.Calculus.Quaternion.threeSlots a := by
  fin_cases a <;> rfl
theorem quaternionHessian_dropFourth {m : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => f (dropFourth m y)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots f (dropFourth m x) := by
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    OAI.Analysis.PDE.Green.second_fderiv_comp_linear (dropFourth m) hf]
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Fin.sum_univ_castSucc]
  simp only [dropFourth_coordinate_last, map_zero, zero_smul, add_zero,
    dropFourth_coordinate_castSucc, fourSlots_castSucc]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PaddingLattice ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Concentration
public def fourthCoordinatesLinear (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x (i, Fin.last 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
public def fourthCoordinates (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] (Fin m → ℝ) :=
  (fourthCoordinatesLinear m).toContinuousLinearMap
public def fourthInjectionLinear (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 where
  toFun d := WithLp.toLp 2 (fun i => Fin.lastCases (d i.1) (fun _ => 0) i.2)
  map_add' d e := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (d i + e i) (fun _ => 0) a =
      Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a +
        Fin.lastCases (motive := fun _ => ℝ) (e i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  map_smul' c d := by
    ext ⟨i, a⟩
    change Fin.lastCases (motive := fun _ => ℝ) (c * d i) (fun _ => 0) a =
      c * Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a
    refine Fin.lastCases ?_ (fun a => ?_) a <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero]
public def fourthInjection (m : ℕ) : (Fin m → ℝ) →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 :=
  (fourthInjectionLinear m).toContinuousLinearMap
@[simp] theorem fourthCoordinates_apply (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (i : Fin m) :
    fourthCoordinates m x i = x (i, Fin.last 3) := rfl
@[simp] theorem fourthInjection_last (m : ℕ) (d : Fin m → ℝ) (i : Fin m) :
    fourthInjection m d (i, Fin.last 3) = d i := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) (Fin.last 3) = d i
  exact Fin.lastCases_last
@[simp] theorem fourthInjection_castSucc (m : ℕ) (d : Fin m → ℝ) (i : Fin m) (a : Fin 3) :
    fourthInjection m d (i, a.castSucc) = 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (d i) (fun _ => 0) a.castSucc = 0
  exact Fin.lastCases_castSucc a
@[simp] theorem dropFourth_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    dropFourth m (fourthInjection m d) = 0 := by ext ⟨i,a⟩; simp
@[simp] theorem fourthCoordinates_insertFourth (m : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) :
    fourthCoordinates m (insertFourth m y) = 0 := by
  ext i
  exact insertFourth_last m y i
@[simp] theorem fourthCoordinates_fourthInjection (m : ℕ) (d : Fin m → ℝ) :
    fourthCoordinates m (fourthInjection m d) = d := by
  ext i
  exact fourthInjection_last m d i
theorem insertFourth_dropFourth_add (m : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) :
    insertFourth m (dropFourth m x) + fourthInjection m (fourthCoordinates m x) = x := by
  ext ⟨i,a⟩
  refine Fin.lastCases ?_ (fun a => ?_) a <;>
    simp only [PiLp.add_apply, insertFourth_last, fourthInjection_last,
      fourthCoordinates_apply, zero_add, insertFourth_castSucc, fourthInjection_castSucc,
      dropFourth_apply, add_zero]
public def fourthSplit (m : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 × (Fin m → ℝ) where
  toFun x := (dropFourth m x, fourthCoordinates m x)
  invFun p := insertFourth m p.1 + fourthInjection m p.2
  left_inv := insertFourth_dropFourth_add m
  right_inv p := by
    apply Prod.ext
    · simp only [map_add, dropFourth_insertFourth, dropFourth_fourthInjection, add_zero]
    · simp only [map_add, fourthCoordinates_insertFourth, fourthCoordinates_fourthInjection, zero_add]
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := (dropFourth m).continuous.prodMk (fourthCoordinates m).continuous
  continuous_invFun := ((insertFourth m).continuous.comp continuous_fst).add
    ((fourthInjection m).continuous.comp continuous_snd)
variable {m : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def paddedLatticeSplit (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] (P × (Fin m → ℝ)) × V :=
  (fourthSplit m).trans ((e.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin m → ℝ))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ P V (Fin m → ℝ)).trans
    (((ContinuousLinearEquiv.refl ℝ P).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ V (Fin m → ℝ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ P (Fin m → ℝ) V).symm)))
theorem paddedLatticeSplit_symm (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (p : P) (d : Fin m → ℝ) (v : V) :
    (paddedLatticeSplit e).symm ((p,d),v) =
      insertFourth m (e.symm (p,v)) + fourthInjection m d := rfl
public def paddedLatticeBasis (b : Basis ι ℝ P) : Basis (ι ⊕ Fin m) ℝ (P × (Fin m → ℝ)) :=
  b.prod (Pi.basisFun ℝ (Fin m))
omit [Fintype ι] in
theorem latticePeriodic_dropFourth {W : Type 0} (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V)
    (b : Basis ι ℝ P) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
      (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 => f (dropFourth m x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  rcases i with i | i
  · have hper := hf (dropFourth m x) ⟨b i, Submodule.subset_span (mem_range_self i)⟩
    have he : e.symm ((e (dropFourth m x)).1 + b i, (e (dropFourth m x)).2) =
        dropFourth m x + e.symm (b i, 0) := by
      apply e.injective
      simp only [ContinuousLinearEquiv.apply_symm_apply, map_add]
      apply Prod.ext <;> simp
    rw [he] at hper
    simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_insertFourth,
      dropFourth_fourthInjection, add_zero] using hper
  · simp only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      paddedLatticeSplit_symm, map_add, dropFourth_fourthInjection, add_zero, Prod.mk_zero_zero, map_zero]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.DummyIndependence ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder
theorem latticePeriodic_translate {E P V W ι : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (c : E) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (c + x)) := by
  intro x l
  have he : c + e.symm ((e x).1 + (l : P), (e x).2) =
      e.symm ((e (c + x)).1 + (l : P), (e (c + x)).2) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add]
    apply Prod.ext <;> simp [add_assoc]
  simpa only [he] using hf (c + x) l
theorem dirichlet_translation_invariance {m : ℕ} (hm : 1 ≤ m)
    {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r B F u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hBper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B)
    (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hupos : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B y + u y) x) = F x)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (c : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)
    (hrc : ∀ x, r (c + x) = r x) (hBc : ∀ x, B (c + x) = B x)
    (hFc : ∀ x, F (c + x) = F x) :
    ∀ x, r x ≤ 0 → u (c + x) = u x := by
  let v := fun x => B x + u x
  have hv : ContDiff ℝ 2 v := hB.add hu
  have hvc : ContDiff ℝ 2 (fun x => v (c + x)) := hv.comp (contDiff_const.add contDiff_id)
  have hpv : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b v := hBper.add huper
  have hpositive : ∀ x, r x < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x)).PosDef := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation]
    exact hupos _ (by simpa only [hrc] using hx)
  have hdet : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet m
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => v (c + y)) x) =
        OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) := by
    intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation, heq _ (by simpa only [hrc] using hx), heq _ hx, hFc]
  have hbd : ∀ x, r x = 0 → v (c + x) = v x := by
    intro x hx
    simp only [v, hBc, hzero x hx, hzero (c + x) (by simpa only [hrc] using hx)]
  have huniq := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice hm e b hC
    hvc.contDiffOn hv.contDiffOn hr hvc.continuous.continuousOn hv.continuous.continuousOn
    hbounded hrper (latticePeriodic_translate e b hpv c) hpv hrpos hpositive hupos hdet hbd
  intro x hx
  have he := huniq x hx
  simpa only [v, hBc, add_right_inj] using he
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PeriodicDirichlet ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder
public structure PeriodicQuaternionicData {m s : ℕ} (slots : Fin s → Quaternion ℝ)
    {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  dimension : 1 ≤ m
  defining : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  background : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  density : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  transverse : Set V
  compact : IsCompact transverse
  bounded : ∀ x, defining x ≤ 0 → (e x).2 ∈ transverse
  defining_smooth : ContDiff ℝ ∞ defining
  background_smooth : ContDiff ℝ ∞ background
  density_smooth : ContDiff ℝ ∞ density
  defining_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b defining
  background_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b background
  density_periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b density
  regular : ∀ x, defining x = 0 → fderiv ℝ defining x ≠ 0
  defining_positive : ∀ x, defining x ≤ 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots defining x)).PosDef
  background_nonnegative : ∀ x, defining x ≤ 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x)).PosSemidef
  background_degenerate : ∀ x, defining x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots background x) = 0
  density_positive : ∀ x, defining x ≤ 0 → 0 < density x
public structure PeriodicQuaternionicSolution {m s : ℕ} {slots : Fin s → Quaternion ℝ}
    {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData slots e b) where
  u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → ℝ
  smooth : ContDiff ℝ ∞ u
  periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u
  boundary : ∀ x, D.defining x = 0 → u x = 0
  admissible : ∀ x, D.defining x < 0 →
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x)).PosDef
  equation : ∀ x, D.defining x < 0 →
    OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots (fun y => D.background y + u y) x) = D.density x
public def FourSlotDirichletExistence : Prop :=
  ∀ (m : ℕ) (P V ι : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b), Nonempty (PeriodicQuaternionicSolution D)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Padding ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder
variable {m : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
public def PeriodicQuaternionicData.padFourth (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    PeriodicQuaternionicData (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      OAI.Analysis.Calculus.Quaternion.fourSlots (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) where
  dimension := D.dimension
  defining x := D.defining (dropFourth m x)
  background x := D.background (dropFourth m x)
  density x := D.density (dropFourth m x)
  transverse := D.transverse
  compact := D.compact
  bounded x hx := D.bounded _ hx
  defining_smooth := D.defining_smooth.comp (dropFourth m).contDiff
  background_smooth := D.background_smooth.comp (dropFourth m).contDiff
  density_smooth := D.density_smooth.comp (dropFourth m).contDiff
  defining_periodic := latticePeriodic_dropFourth e b D.defining_periodic
  background_periodic := latticePeriodic_dropFourth e b D.background_periodic
  density_periodic := latticePeriodic_dropFourth e b D.density_periodic
  regular x hx hzero := by
    apply D.regular _ hx
    ext v
    have hz := congrArg (fun L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →L[ℝ] ℝ => L (insertFourth m v)) hzero
    have hd := fderiv_comp x (D.defining_smooth.differentiable (by simp) _)
      (dropFourth m).differentiableAt
    change fderiv ℝ (fun y => D.defining (dropFourth m y)) x = _ at hd
    rw [hd] at hz
    simpa only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      dropFourth_insertFourth, zero_apply] using hz
  defining_positive x hx := by
    rw [quaternionHessian_dropFourth (D.defining_smooth.of_le (by norm_cast))]
    exact D.defining_positive _ hx
  background_nonnegative x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by norm_cast))]
    exact D.background_nonnegative _ hx
  background_degenerate x hx := by
    rw [quaternionHessian_dropFourth (D.background_smooth.of_le (by norm_cast))]
    exact D.background_degenerate _ hx
  density_positive x hx := D.density_positive _ hx
theorem PeriodicQuaternionicSolution.dummy_translation
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (d : Fin m → ℝ) : ∀ x, D.defining (dropFourth m x) ≤ 0 →
      S.u (fourthInjection m d + x) = S.u x := by
  apply dirichlet_translation_invariance (m := m) (P := P × (Fin m → ℝ))
    (V := V) (ι := ι ⊕ Fin m) D.dimension
    (paddedLatticeSplit e) (paddedLatticeBasis (m := m) b) D.compact
    (D.padFourth.defining_smooth.of_le (by norm_cast))
    (D.padFourth.background_smooth.of_le (by norm_cast)) (S.smooth.of_le (by norm_cast))
    D.padFourth.bounded D.padFourth.defining_periodic D.padFourth.background_periodic S.periodic
    (fun x hx => D.padFourth.defining_positive x hx.le) S.admissible S.equation S.boundary
  all_goals intro x; simp only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, map_add,
    dropFourth_fourthInjection, zero_add]
theorem PeriodicQuaternionicSolution.independent_fourth
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hx : D.defining (dropFourth m x) ≤ 0) :
    S.u x = S.u (insertFourth m (dropFourth m x)) := by
  have he := S.dummy_translation D (fourthCoordinates m x) (insertFourth m (dropFourth m x))
    (by simpa only [dropFourth_insertFourth] using hx)
  rw [add_comm, insertFourth_dropFourth_add] at he
  exact he
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Descent ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Concentration
open scoped ContDiff Topology ComplexOrder
variable {m : ℕ} {P V ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
theorem latticePeriodic_basis_add {E P V ι W : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (i : ι) (x : E) : f (x + e.symm (b i,0)) = f x := by
  have h := hf x ⟨b i, Submodule.subset_span (mem_range_self i)⟩
  have he : e.symm ((e x).1 + b i, (e x).2) = x + e.symm (b i,0) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  simpa only [he] using h
theorem latticePeriodic_insertFourth {W : Type} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → W}
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b) f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun y => f (insertFourth m y)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i y
  have h := latticePeriodic_basis_add (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
    (paddedLatticeSplit (m := m) (P := P) (V := V) e) (paddedLatticeBasis (m := m) b)
    hf (Sum.inl i) (insertFourth m y)
  simpa only [paddedLatticeBasis, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, paddedLatticeSplit_symm, map_zero, add_zero, ← map_add] using h
theorem PeriodicQuaternionicSolution.descended_potential_hessian
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3) (hy : D.defining y < 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun z => D.background z + S.u (insertFourth m z)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun x => D.padFourth.background x + S.u x) (insertFourth m y) := by
  have hf : ContDiff ℝ 2 (fun z => D.background z + S.u (insertFourth m z)) :=
    (D.background_smooth.add (S.smooth.comp (insertFourth m).contDiff)).of_le (by norm_cast)
  have he := quaternionHessian_dropFourth hf (insertFourth m y)
  have hmem : {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 | D.defining (dropFourth m x) < 0} ∈ 𝓝 (insertFourth m y) :=
    (isOpen_lt (D.defining_smooth.continuous.comp (dropFourth m).continuous) continuous_const).mem_nhds
      (by change D.defining (dropFourth m (insertFourth m y)) < 0
          simpa only [dropFourth_insertFourth] using hy)
  have hg : (fun x => D.background (dropFourth m x) + S.u (insertFourth m (dropFourth m x))) =ᶠ[𝓝 (insertFourth m y)]
      (fun x => D.padFourth.background x + S.u x) := by
    filter_upwards [hmem] with x hx
    exact congrArg (fun t => D.background (dropFourth m x) + t)
      (S.independent_fourth D x hx.le).symm
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hg, dropFourth_insertFourth] at he
  exact he.symm
public def PeriodicQuaternionicSolution.descend
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b)
    (S : PeriodicQuaternionicSolution (m := m) (s := 4) (slots := OAI.Analysis.Calculus.Quaternion.fourSlots)
      (P := P × (Fin m → ℝ)) (V := V) (ι := ι ⊕ Fin m)
      (e := paddedLatticeSplit e) (b := paddedLatticeBasis (m := m) b) D.padFourth) :
    PeriodicQuaternionicSolution D where
  u y := S.u (insertFourth m y)
  smooth := S.smooth.comp (insertFourth m).contDiff
  periodic := latticePeriodic_insertFourth S.periodic
  boundary y hy := S.boundary _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  admissible y hy := by
    rw [S.descended_potential_hessian D y hy]
    exact S.admissible _ (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
  equation y hy := by
    rw [S.descended_potential_hessian D y hy]
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using
      S.equation (insertFourth m y) (by simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, dropFourth_insertFourth] using hy)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PhysicalFixedGeometry ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FixedData ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
local instance {ι : Type 0} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type 0} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.FixedSolution ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DataGradient ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.AdaptedBasis ===
section
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def normalShearRow {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Fin n → Q :=
  fun j ↦ if j = k then 0 else star (ν j)
public def normalShearNilpotent {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  Matrix.vecMulVec (Pi.single k 1) (normalShearRow ν k)
public def adaptedNormalBasis {n : ℕ} (ν : Fin n → Q) (k : Fin n) : Matrix (Fin n) (Fin n) Q :=
  OAI.LinearAlgebra.Moore.columnExtension ν k * (1 - normalShearNilpotent ν k)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalEntry ===
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalCoefficient ===
section
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalCompact ===
section
open Set
open scoped Matrix ComplexOrder MatrixOrder Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalBounded ===
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def quaternionTangentProjection {n : ℕ} (ν z : Fin n → Q) : Fin n → Q :=
  fun i ↦ z i - ν i * quaternionPairing ν z
public def boundedNormalData (n : ℕ) (K L c : ℝ) :
    Set (Matrix (Fin (n + 1)) (Fin (n + 1)) Q × (Fin (n + 1) → Q)) :=
  {p | ‖p.1‖ ≤ K ∧ ‖p.2‖ ≤ L ∧ p.1.IsHermitian ∧ quaternionPairing p.2 p.2 = 1 ∧
    ∀ z, c * (quaternionForm 1 (quaternionTangentProjection p.2 z)).re ≤
      (quaternionForm p.1 (quaternionTangentProjection p.2 z)).re}
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SublevelClosure ===
section
open Set Filter
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Domain ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.EllipticData ===
section
open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def boundedPositiveData (n : ℕ) (R m : ℝ) : Set (Matrix (Fin n) (Fin n) Q) :=
  {A | ‖A‖ ≤ R ∧ A.IsHermitian ∧ (∀ z, 0 ≤ (quaternionForm A z).re) ∧ m ≤ OAI.LinearAlgebra.Moore.mooreDet n A}
public def logPrincipalSymbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) : ℝ :=
  OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) / OAI.LinearAlgebra.Moore.mooreDet n A
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.LinearAlgebra.Moore.Concavity ===
section
noncomputable section
namespace OAI.LinearAlgebra.Moore
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator Topology
public def complexMatrixTraceRealLinear (I : Type 0) [Fintype I] : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp
  map_smul' r A := by simp
public def complexMatrixTraceRealCLM (I : Type 0) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →L[ℝ] ℝ := (complexMatrixTraceRealLinear I).toContinuousLinearMap
public def quaternionMatrixEntryLinear (a b : Fin 2) : Quaternion ℝ →ₗ[ℝ] ℂ where
  toFun q := quaternionMatrix q a b
  map_add' p q := by rw [quaternionMatrix_add]; rfl
  map_smul' s q := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M a b) (quaternionMatrix_real_smul s q)
    simpa only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply] using h
public def quaternionMatrixEntryCLM (a b : Fin 2) : Quaternion ℝ →L[ℝ] ℂ :=
  (quaternionMatrixEntryLinear a b).toContinuousLinearMap
end OAI.LinearAlgebra.Moore
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SecondDerivative ===
section
open Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.HessianBounds ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.QuaternionCoordinates ===
section
open scoped Matrix RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
public def realVectorLift {ι : Type 0} (x : ι → ℝ) : ι → Q := fun i ↦ algebraMap ℝ Q (x i)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.NormalRemainder ===
section
open scoped InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
section Inner
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def realTangentProjection (ν v : E) : E := v - ⟪ν, v⟫_ℝ • ν
end Inner
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.HessianMapNorm ===
section
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
local instance hessianMatrixOperatorNorm {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm
public def hessianMatrixLinear {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := OAI.Analysis.Calculus.Quaternion.hessianMap e
  map_add' := OAI.Analysis.Calculus.Quaternion.hessianMap_add e
  map_smul' c A := OAI.Analysis.Calculus.Quaternion.hessianMap_smul e A c
public def hessianMatrixCLM {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := hessianMatrixLinear e
  cont := (hessianMatrixLinear e).continuous_of_finiteDimensional
public def hessianMapBound {n s : ℕ} (e : Fin s → Q) : ℝ := ‖hessianMatrixCLM (n := n) e‖
public def gradientCoordinateLinear {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →ₗ[ℝ] (Fin n → Q) where
  toFun := fun x ↦ OAI.Analysis.Calculus.Quaternion.gradientMap e x
  map_add' := by
    intro x y
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.smul_apply, Finset.smul_sum, smul_smul]
public def gradientCoordinateCLM {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →L[ℝ] (Fin n → Q) where
  toLinearMap := gradientCoordinateLinear e
  cont := (gradientCoordinateLinear e).continuous_of_finiteDimensional
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TraceDual ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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
public def symmetricTraceDual {I : Type 0} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : E →L[ℝ] E :=
  ∑ j, ∑ i, (L (rankOne ℝ (b i) (b j)) / 2) •
    (rankOne ℝ (b j) (b i) + rankOne ℝ (b i) (b j))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RealOperator ===
section
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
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
public def logOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ • (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)
public def logRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (logOperatorFunctional A)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FrameSums ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FrameDecomposition ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {I : Type 0} [Fintype I] [DecidableEq I]
public def offDiagonal (a : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else a i j
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FiniteBasisCover ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def frameNeighborhood (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (eps : ℝ) : Set (E →L[ℝ] E) :=
  {A | ∀ i j, i ≠ j → |inner ℝ (b i) (A (b j))| < eps}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.CompactOperators ===
section
open Set InnerProductSpace Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.Admissible ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
public abbrev DistinctPairs (X : Type 0) := {p : X × X // p.1 ≠ p.2}
variable (X F : Type 0) [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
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
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Construct ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {X F : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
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
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Norm ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
theorem norm_le_of_bounds {X F : Type 0} [MetricSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (f : HolderMap X F α)
    (hv : ∀ x, ‖HolderMap.value f x‖ ≤ C)
    (hh : ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤ C * (dist x y) ^ α) : ‖f‖ ≤ C := by
  have heq : f = HolderMap.ofBounded hα (HolderMap.value f) hh := HolderMap.value_injective rfl
  have hb := HolderMap.norm_ofBounded_le hα (HolderMap.value f) hC hh
  rw [← heq] at hb
  exact hb.trans (max_le ((BoundedContinuousFunction.norm_le hC).mpr hv) le_rfl)
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Maps ===
section
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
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
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DerivativeLimit ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RigidEquation ===
section
open Filter Set
open scoped Matrix Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RigidBounds ===
section
open Filter Set
open scoped Topology ComplexOrder Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.FixedData ===
section
open Set Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end


-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Dirichlet.EquationLimit ===
section
open Set Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.HolderCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.JetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CompactLimit ===
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
public def zeroExtend {E Y : Type 0} [Zero Y] {K : Set E} (f : K → Y) (x : E) : Y := by
  classical
  exact if hx : x ∈ K then f ⟨x, hx⟩ else 0
theorem zeroExtend_apply {E Y : Type 0} [Zero Y] {K : Set E}
    (f : K → Y) {x : E} (hx : x ∈ K) : zeroExtend f x = f ⟨x, hx⟩ := by
  simp only [zeroExtend, dif_pos hx]
theorem uniform_limit_zeroExtend {E Y : Type 0} [UniformSpace Y] [Zero Y]
    {K : Set E} {u : ℕ → E → Y} {v : K → Y}
    (h : TendstoUniformly (fun k (x : K) ↦ u k x) v atTop) :
    TendstoUniformlyOn u (zeroExtend v) atTop K := by
  intro U hU
  filter_upwards [h U hU] with k hk
  intro x hx
  simpa only [zeroExtend_apply v hx] using hk ⟨x, hx⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.DerivativeBanach ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open OAI.Analysis.PDE.Dirichlet
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def boundedZeroExtension {K : Set E} (f : K →ᵇ F) : E → F := OAI.Analysis.PDE.Dirichlet.zeroExtend (fun x ↦ f x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_apply {K : Set E} (f : K →ᵇ F) {x : E} (hx : x ∈ K) :
    boundedZeroExtension f x = f ⟨x, hx⟩ := OAI.Analysis.PDE.Dirichlet.zeroExtend_apply _ hx
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_zero {K : Set E} :
    boundedZeroExtension (0 : K →ᵇ F) = 0 := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem boundedZeroExtension_add {K : Set E} (f g : K →ᵇ F) :
    boundedZeroExtension (f + g) = boundedZeroExtension f + boundedZeroExtension g := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
omit [NormedSpace ℝ E] in
theorem boundedZeroExtension_smul {K : Set E} (c : ℝ) (f : K →ᵇ F) :
    boundedZeroExtension (c • f) = c • boundedZeroExtension f := by
  ext x
  by_cases hx : x ∈ K <;> simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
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
      (boundedZeroExtension q.1) atTop Ω := (OAI.Analysis.PDE.Dirichlet.uniform_limit_zeroExtend hf').mono hΩK
  have hDlim : TendstoLocallyUniformlyOn (fun k ↦ boundedZeroExtension (p k).2)
      (boundedZeroExtension q.2) atTop Ω :=
    ((OAI.Analysis.PDE.Dirichlet.uniform_limit_zeroExtend hD').mono hΩK).tendstoLocallyUniformlyOn
  intro x hx
  have hh := hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hDlim
    (fun k y hy ↦ by
      rw [boundedZeroExtension_apply _ (hΩK hy)]
      exact hp k y hy)
    (fun y hy ↦ hflim.tendsto_at hy) hx
  rwa [boundedZeroExtension_apply _ (hΩK hx)] at hh
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderBanach ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
  toFun p := (p.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.value p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_snd.fst.prodMk (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp continuous_snd.snd)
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
  OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val.2.2
theorem hasFDerivAt_value (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f)) (C2Holder.firstDerivative f ⟨x, hΩK hx⟩) x :=
  f.property.1 x hx
theorem hasFDerivAt_firstDerivative (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.firstDerivative f))
      (C2Holder.secondDerivative f ⟨x, hΩK hx⟩) x := f.property.2 x hx
theorem norm_value_le (f : C2Holder (F := F) hΩK α) : ‖C2Holder.value f‖ ≤ ‖f‖ := le_max_left _ _
end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderRegularity ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
namespace C2Holder
variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
theorem hasFDerivAt_value_extension (f : C2Holder (F := F) hΩK α) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt (boundedZeroExtension (C2Holder.value f))
      (boundedZeroExtension (C2Holder.firstDerivative f) x) x := by
  rw [boundedZeroExtension_apply _ (hΩK hx)]
  exact C2Holder.hasFDerivAt_value f hx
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
end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderConstruct ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
  let J := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα B (fun x y ↦ hh x x.property y y.property)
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
end Evaluation
end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderNorm ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
namespace C2Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
local instance normFirstDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance normFirstDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance normSecondDerivativeNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance normSecondDerivativeNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
theorem norm_le_of_bounds (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : C2Holder (F := F) hΩK α)
    (h₀ : ∀ x, ‖C2Holder.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖C2Holder.firstDerivative f x‖ ≤ C)
    (h₂ : ∀ x, ‖C2Holder.secondDerivative f x‖ ≤ C)
    (hh : ∀ x y, ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)
end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderDirichlet ===
section
open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
  cont := OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp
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
public abbrev DirichletSpace (hΩK : Ω ⊆ K) (α : ℝ) : Type _ :=
  ↥(C2Holder.zeroTrace (F := F) (hΩK := hΩK) (α := α))
public instance [Fact (IsOpen Ω)] [CompleteSpace F] :
    CompleteSpace (C2Holder.DirichletSpace (F := F) hΩK α) :=
  (C2Holder.isClosed_zeroTrace (F := F) (hΩK := hΩK) (α := α)).isComplete.completeSpace_coe
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderLattice ===
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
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
      simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
    rw [heq]
    exact continuous_const
public def latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) : Submodule ℝ (K →ᵇ ℝ) where
  carrier := {f | OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension f)}
  zero_mem' := by
    change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (0 : K →ᵇ ℝ))
    rw [boundedZeroExtension_zero]
    intro x l
    rfl
  add_mem' := by
    intro f g hf hg
    change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (f + g))
    rw [boundedZeroExtension_add]
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (c • f))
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
  (latticeBCF e b).comap OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.toLinearMap
omit [Fintype ι] in
theorem isClosed_latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeHolder (K := K) (α := α) e b : Set (HolderMap K ℝ α)) :=
  (isClosed_latticeBCF e b).preimage OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous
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
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderUniformConstruct ===
section
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.ScalarExtension ===
section
open Set
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {X : Type 0} [MetricSpace X] {K : Set X}
public def holderInfExtension (f : K → ℝ) (H α : ℝ) (x : X) : ℝ :=
  ⨅ y : K, f y + H * dist x y ^ α
public def boundedHolderExtension (f : K → ℝ) (B H α : ℝ) (x : X) : ℝ :=
  min B (holderInfExtension f H α x)
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.ScalarExtensionMap ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {X : Type 0} [MetricSpace X] {K : Set X} [Nonempty K]
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.ScalarExtensionSymmetry ===
section
open Set
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
variable {X : Type 0} [MetricSpace X] {K : Set X}
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.ScalarExtensionPeriodic ===
section
open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialIntegral ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def rieszBallMass (μ : Measure E) (α : ℝ) : ℝ :=
  ∫ y in ball (0 : E) 1, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.TailIntegral ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def rieszTailMass (μ : Measure E) (α : ℝ) : ℝ :=
  ∫ y in {y : E | 1 < ‖y‖}, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) ∂μ
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Kernel ===
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def radialPower (p : ℝ) (x : E) : ℝ := (‖x‖ ^ 2) ^ p
public def radialPowerGradient (p : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (2 * p * (‖x‖ ^ 2) ^ (p - 1)) • innerSL ℝ x
public def realInnerBilinear : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
public def radialPowerHessian (p : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 * p * (‖x‖ ^ 2) ^ (p - 1)) • realInnerBilinear +
    (4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)) •
      (innerSL ℝ x).smulRight (innerSL ℝ x)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Newtonian ===
section
noncomputable section
open scoped RealInnerProductSpace Topology
open InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def newtonianKernel (m : ℕ) (x : E) : ℝ := radialPower (1 - (m : ℝ) / 2) x
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Singular ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def newtonianSecond (m : ℕ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (newtonianKernel m)) y
public def compensatedNewtonianEntry (f : E → ℝ) (x v w y : E) : ℝ :=
  (f (x - y) - f x) * newtonianSecond (Module.finrank ℝ E) y v w
public def newtonianSizeConstant (m : ℕ) : ℝ := |2 - (m : ℝ)| + |(m : ℝ) * ((m : ℝ) - 2)|
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelScale ===
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def newtonianEntry (m : ℕ) (v w x : E) : ℝ := newtonianSecond m x v w
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelDerivative ===
section
noncomputable section
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.KernelVariation ===
section
noncomputable section
open Metric
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarField ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def newtonianFarEntry (f : E → ℝ) (x h v w y : E) : ℝ :=
  (newtonianEntry (Module.finrank ℝ E) v w (y - h) -
    newtonianEntry (Module.finrank ℝ E) v w y) * (f (x - y) - f x)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialMoments ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder
public def radialMoment {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin m), ρ ‖y‖ * y i * y j
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Annulus ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
public def normAnnulus {E : Type 0} [NormedAddCommGroup E] (r R : ℝ) : Set E :=
  {y | r < ‖y‖ ∧ ‖y‖ < R}
public def annularWeight (p r R : ℝ) (t : ℝ) : ℝ :=
  (Ioo r R).indicator (fun t => t ^ p) t
variable {m : ℕ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cancellation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearField ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PrincipalValue ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Potential ===
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder
public def newtonianPotential {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, newtonianKernel m y * f (x - y)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialDerivatives ===
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Regularized ===
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def shiftedRadialPower (p s : ℝ) (x : E) : ℝ := (s + ‖x‖ ^ 2) ^ p
public def shiftedRadialGradient (p s : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)) • innerSL ℝ x
public def shiftedRadialHessian (p s : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)) • realInnerBilinear +
    (4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)) •
      (innerSL ℝ x).smulRight (innerSL ℝ x)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedBounds ===
section
noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PolarBall ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.RadialFlux ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
public def radialFlux (m : ℕ) (p s t : ℝ) : ℝ :=
  2 * p * t ^ m * (s + t ^ 2) ^ (p - 1)
public def radialTrace (m : ℕ) (p s t : ℝ) : ℝ :=
  2 * p * (m : ℝ) * (s + t ^ 2) ^ (p - 1) +
    4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2) * t ^ 2
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.BallMoments ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
public def ballWeight (ρ : ℝ → ℝ) (R t : ℝ) : ℝ := (Iio R).indicator ρ t
variable {m : ℕ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedMass ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped RealInnerProductSpace BigOperators
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Green ===
section
noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Reflection ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Cutoff ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def radialCutoff (r : ℝ) (y : E) : ℝ :=
  Real.smoothTransition ((4 - ‖r⁻¹ • y‖ ^ 2) / 3)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Truncation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def truncatedNewtonianEntry (m : ℕ) (v w : E) (r : ℝ) (y : E) : ℝ :=
  (1 - radialCutoff r y) * newtonianEntry m v w y
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationBounds ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationIntegral ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Convolution ===
section
noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder
public def scalarConvolution {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := ∫ y, K y * f (x - y)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.NearCutoff ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
public def nearSingularPart {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) (r : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ y, radialCutoff r y * compensatedNewtonianEntry f x v w y
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.RegularizedLimit ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.DeltaMass ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Distribution ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.PotentialHessian ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Poisson ===
section
noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.TruncationCancellation ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Decomposition ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarConvolution ===
section
noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarDerivative ===
section
noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.FarLipschitz ===
section
noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Sharp ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Bilinear ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.Mollification ===
section
noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder
public def smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  scalarConvolution (φ.normed volume) f
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.MollificationDerivatives ===
section
noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology Convolution
namespace OAI.Analysis.PDE.Schauder
public def standardMollifier (m k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨(1 / 2 : ℝ) ^ k / 2, (1 / 2 : ℝ) ^ k,
    half_pos (pow_pos (by norm_num) k), half_lt_self (pow_pos (by norm_num) k)⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.HolderApprox ===
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Basic ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff Convolution
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def smoothField (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) : EuclideanSpace ℝ (Fin m) → F :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Global ===
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {m : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Derivative ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
variable {m : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Compact ===
section
open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Schauder
variable {m : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Bounds ===
section
open Set Filter _root_.MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Schauder
variable {m : ℕ} {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Potential ===
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Composition ===
section
open Set Metric
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F G : Type 0} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Composition ===
section
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
variable {X F G : Type 0} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LatticeHolder ===
section
open Set Module Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Elliptic ===
section
open Set Filter Metric Module InnerProductSpace
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
variable {E H : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
open OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.Calculus.Coefficients.Lattice ===
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients
open OAI.Analysis.PDE.Dirichlet
variable {E P V F ι : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
end OAI.Analysis.Calculus.Coefficients
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Data ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SmoothJetBounds ===
section
open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SmoothJet ===
section
open Set Module
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance jetFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance jetFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance jetSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance jetSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Dirichlet.Closed ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder
variable {m : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.VectorExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.ParameterExtension ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff
variable {Z E P V F ι : Type 0}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
public def parameterLatticeSplit (e : E ≃L[ℝ] P × V) : (Z × E) ≃L[ℝ] P × (Z × V) where
  toFun p := ((e p.2).1, p.1, (e p.2).2)
  invFun p := (p.2.1, e.symm (p.1,p.2.2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [Prod.mk_add_mk]
  map_smul' c p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PhysicalTrivialization ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff
public def physicalFiberTransport {d : ℕ} (a : ℝ) (τ₀ τ : ℂ) (q : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ := OAI.Analysis.Calculus.Current.physicalFiberInverse a τ (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PaddedTrivialization ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff
public def paddedPhysicalSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 ≃L[ℝ]
    ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) × (Option (Fin d) → ℂ) :=
  paddedLatticeSplit (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d)
public def paddedPhysicalDefining (d : ℕ) (a : ℝ) (τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) : ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (paddedPhysicalSplit d x).2
public def paddedPhysicalTransport (d : ℕ) (a : ℝ) (τ₀ τ : ℂ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  (paddedPhysicalSplit d).symm ((paddedPhysicalSplit d x).1,
    physicalFiberTransport a τ₀ τ (paddedPhysicalSplit d x).2)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.TransportJets ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
public def physicalTransportJ (d : ℕ) (a : ℝ) (τ₀ : ℂ)
    (p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  fderiv ℝ (paddedPhysicalTransport d a p.1 τ₀) (paddedPhysicalTransport d a τ₀ p.1 p.2)
public def physicalTransportK (d : ℕ) (a : ℝ) (τ₀ : ℂ)
    (p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
  fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a p.1 τ₀)) (paddedPhysicalTransport d a τ₀ p.1 p.2)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.TransportRegular ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
public def transportRegularDomain (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    Set (ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  {p | (paddedPhysicalSplit d p.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀ ∧
    (paddedPhysicalSplit d (paddedPhysicalTransport d a τ₀ p.1 p.2)).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain p.1}
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.TransportExtension ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
public def packetTransportJ (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  physicalTransportJ d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)
public def packetTransportK (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
  physicalTransportK d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PulledCoefficients ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
variable {F ι : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
public def pullPhysicalCoefficient (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) : F :=
  f (p.1, paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.Coefficients ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
local instance {ι : Type 0} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type 0} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
public def packetPaddedEmbedding (n : ℕ) (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 := OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 p.1 (dropFourth (n + 2) p.2)
public def packetPaddedBackground (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) : ℝ :=
  lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha (packetPaddedEmbedding n p)
public def packetPaddedSource {n : ℕ} {ι : Type 0} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) : ℝ :=
  lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (packetPaddedEmbedding n p) 0 0).re
public def packetPaddedBackgroundHessian (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun x => packetPaddedBackground n a ha lam (p.1,x))) p.2
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.CoefficientExtensions ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.HolderPeriodicity ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {α : ℝ} {r : E → ℝ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.PointwiseDerivative ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.HolderDerivative ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {X F : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}
local instance holderCurveGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance holderCurveSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
public def holderNormingEval (i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α →L[ℝ] F :=
  match i with
  | Sum.inl x => (OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM
  | Sum.inr q => (OAI.Analysis.Normed.Function.Holder.boundedEvaluation q).comp
      ((ContinuousLinearMap.snd ℝ (X →ᵇ F) (OAI.Analysis.Normed.Function.Holder.DistinctPairs X →ᵇ F)).comp
        (OAI.Analysis.Normed.Function.Holder.holderGraph X F α).subtypeL)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.NormingFDeriv ===
section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.HolderFDeriv ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {X Z F : Type 0} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance frechetHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance frechetHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Linear ===
section
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F G : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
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
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.HolderTranspose ===
section
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {X Z F : Type 0} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance transposeFunctionGroup : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
local instance transposeFunctionSpace : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
local instance transposeHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance transposeHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance transposeTargetGroup : NormedAddCommGroup (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
local instance transposeTargetSpace : NormedSpace ℝ (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) := inferInstance
public def holderTransposeLinear (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) : Z →ₗ[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α where
  toFun z := OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.apply ℝ F z) A
  map_add' z w := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).map_add z w
  map_smul' c z := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).map_smul c z
theorem norm_holderTransposeLinear_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) (z : Z) :
    ‖holderTransposeLinear A z‖ ≤ ‖A‖*‖z‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ A).trans
  rw [mul_comm ‖A‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg A)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z)
  intro L
  simpa only [ContinuousLinearMap.apply_apply,mul_comm] using L.le_opNorm z
public def holderTranspose (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  (holderTransposeLinear A).mkContinuous ‖A‖ (norm_holderTransposeLinear_le A)
public def holderTransposeOperatorLinear :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α →ₗ[ℝ] (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) where
  toFun := holderTranspose
  map_add' A B := by
    ext z : 1
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  map_smul' c A := by
    ext z : 1
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rfl
theorem norm_holderTranspose_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α) :
    ‖holderTranspose A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_holderTransposeLinear_le A)
public def holderTransposeCLM :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (Z →L[ℝ] F) α →L[ℝ] (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α) :=
  holderTransposeOperatorLinear.mkContinuous 1 (by
    intro A
    rw [one_mul]
    exact norm_holderTranspose_le A)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Normed.Operator.ClosedSubspace.Smooth ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Operator.ClosedSubspace
variable {E F G : Type 0}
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
end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderPeriodicity ===
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] [NormedSpace ℝ F] in
theorem latticePeriodic_boundary_field
    (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    {f : E → F} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (g : K →ᵇ F)
    (heq : EqOn (boundedZeroExtension g) f Ω) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension g) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have hKmap : MapsTo (fun y : E ↦ t + y) K K := by
    intro y hy
    have h := hKper y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
    exact h.mpr hy
  have hΩmap : MapsTo (fun y : E ↦ t + y) Ω Ω := by
    intro y hy
    have h := hΩper y l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
    exact h.mpr hy
  have hi : EqOn (fun y : E ↦ boundedZeroExtension g (t + y))
      (boundedZeroExtension g) Ω := by
    intro y hy
    calc
      boundedZeroExtension g (t + y) = f (t + y) := heq (hΩmap hy)
      _ = f y := by simpa only [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] using hf y l
      _ = boundedZeroExtension g y := (heq hy).symm
  have hc : ContinuousOn (fun y : E ↦ boundedZeroExtension g (t + y)) K :=
    (continuousOn_boundedZeroExtension g).comp
      (continuous_const.add continuous_id).continuousOn hKmap
  have hk := hi.of_subset_closure hc (continuousOn_boundedZeroExtension g) hΩK hKΩ
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq]
  by_cases hx : x ∈ K
  · exact hk hx
  · have htx : t + x ∉ K := by
      have h := hKper x l
      rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq] at h
      exact fun ht ↦ hx (h.mp ht)
    change boundedZeroExtension g (t + x) = boundedZeroExtension g x
    simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx, htx]
namespace C2Holder
local instance periodicFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance periodicFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance periodicSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
local instance periodicSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Operator ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F G : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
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
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Bilinear ===
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F G H : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}
local instance bilinearOperatorNormedGroup : NormedAddCommGroup (G →L[ℝ] H) := inferInstance
local instance bilinearOperatorNormedSpace : NormedSpace ℝ (G →L[ℝ] H) := inferInstance
public def bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H)
    (f : HolderMap X F α) (g : HolderMap X G α) : HolderMap X H α :=
  HolderMap.action hα (HolderMap.map L f) g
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
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Banach.Polynomial ===
section
open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X F : Type 0} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}
public def constant (c : F) : HolderMap X F α := by
  refine ⟨(BoundedContinuousFunction.const X c, 0), ?_⟩
  intro q
  change (dist q.val.1 q.val.2) ^ α • (0 : F) = c - c
  simp
@[simp] theorem value_sum {ι : Type 0} (s : Finset ι) (f : ι → HolderMap X F α) (x : X) :
    HolderMap.value (∑ i ∈ s, f i) x = ∑ i ∈ s, HolderMap.value (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, HolderMap.value_add, BoundedContinuousFunction.add_apply, ih,
      Finset.sum_insert hi]
section ComplexProducts
variable {ι Y : Type 0} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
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
public def finiteProduct (hα : 0 ≤ α) (s : Finset ι) (f : ι → HolderMap X ℂ α) : HolderMap X ℂ α :=
  HolderMap.listProduct hα s.toList f
@[simp] theorem value_finiteProduct (hα : 0 ≤ α) (s : Finset ι)
    (f : ι → HolderMap X ℂ α) (x : X) :
    HolderMap.value (HolderMap.finiteProduct hα s f) x = ∏ i ∈ s, HolderMap.value (f i) x := by
  rw [HolderMap.finiteProduct, HolderMap.value_listProduct, Finset.prod_map_toList]
end ComplexProducts
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Moore ===
section
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open OAI.LinearAlgebra.Moore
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
  (OAI.LinearAlgebra.Moore.skewQuaternionEntryCLM i.2 j.2).comp (quaternionEntryCLM n i.1 j.1)
variable {X : Type 0} [MetricSpace X] {α : ℝ}
public def pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℂ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))
    (∑ σ : Equiv.Perm (Fin n × Fin 2),
      OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.finiteProduct hα Finset.univ (fun i : Fin n ↦
          OAI.Analysis.Normed.Function.Holder.HolderMap.map (skewEntryCLM n (σ (i, 0)) (σ (i, 1))) A)))
@[simp] theorem value_pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (pfaffianField hα n A) x = OAI.LinearAlgebra.Moore.pfaffian n (OAI.LinearAlgebra.Moore.skewComplexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) := by
  simp only [pfaffianField, OAI.Analysis.Normed.Function.Holder.HolderMap.value_map, OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum,
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct, ContinuousLinearMap.mul_apply', OAI.LinearAlgebra.Moore.pfaffian]
  rfl
public def mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map Complex.reCLM (pfaffianField hα n A)
@[simp] theorem value_mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDetField hα n A) x = OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) := by
  rw [mooreDetField, OAI.Analysis.Normed.Function.Holder.HolderMap.value_map, value_pfaffianField]
  rfl
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.MooreDerivative ===
section
open scoped Matrix.Norms.Elementwise ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
open OAI.LinearAlgebra.Moore
variable {X : Type 0} [MetricSpace X] {α : ℝ}
public def fieldEvaluation {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : X) :
    HolderMap X F α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderOperator ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F G : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
  (OAI.Analysis.Normed.Function.Holder.HolderMap.actionCLM hα a).comp C2Holder.hessianCLM
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderQuaternion ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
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
    OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap K (Matrix (Fin m) (Fin m) Q) α :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (secondJetToQuaternionCLM e)).comp OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM
theorem quaternionHessianField_eq {m s : ℕ} {Ω K : Set (CoordinateSpace m s)}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (α : ℝ) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f) ⟨x, hΩK hx⟩ =
      quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap e (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f ⟨x, hΩK hx⟩
    (coordinateVector i) (coordinateVector j)) = _
  rw [← (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ f hx).2]
  rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderNonlinear ===
section
open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
local instance nonlinearC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance nonlinearC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance nonlinearC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance nonlinearC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance nonlinearC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
public def mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α :=
  OAI.Analysis.Normed.Function.Holder.mooreDetField hα m (quaternionHessianField hΩK α e f)
theorem mooreDirichletOperator_eq (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) {x : CoordinateSpace m s} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα e f) ⟨x, hΩK hx⟩ =
      OAI.LinearAlgebra.Moore.mooreDet m (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) := by
  rw [mooreDirichletOperator, OAI.Analysis.Normed.Function.Holder.value_mooreDetField, quaternionHessianField_eq hΩ hΩK α e f hx]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderPeriodicOperator ===
section
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m s : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem mooreDirichletOperator_latticePeriodic
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    LatticePeriodic e b
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα slots f))) := by
  apply OAI.Analysis.Normed.Function.Holder.latticePeriodic_boundary_field hΩK hKΩ hΩper hKper
    ((hf.quaternionHessian slots).comp (OAI.LinearAlgebra.Moore.mooreDet m))
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
  exact mooreDirichletOperator_eq hΩ hα slots f hx
public def periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b := by
  refine ⟨mooreDirichletOperator hα slots (v + u.val), ?_⟩
  apply mooreDirichletOperator_latticePeriodic hΩ hKΩ hΩper hKper hα slots
  change LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v + OAI.Analysis.Normed.Function.Holder.C2Holder.value u.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hv.add u.property.2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderPeriodicSmooth ===
section
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m s : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
local instance periodicC2NormedGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance periodicC2NormedSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  inferInstance
local instance periodicC2Module : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance periodicC2BoundedSMul : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance periodicC2ContinuousSMul : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderImplicit ===
section
open Set Module Filter
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m s : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Boundary.Implicit ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
section ParameterTrick
variable {P X Y : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
end ParameterTrick
section Invertibility
variable {X Y : Type 0}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
end Invertibility
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Boundary.ParametricInverse ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {P E : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Rough.Boundary.InverseJets ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def inverseFamily (Φ : ℝ × E → E) (t : ℝ) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x
public def inverseJacobian (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E :=
  fderiv ℝ (inverseFamily Φ p.1) (Φ p)
public def inverseHessian (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (inverseFamily Φ p.1)) (Φ p)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.Derivative ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def parameterDerivative (f : ℝ × E → F) (p : ℝ × E) : F :=
  deriv (fun t => f (t,p.2)) p.1
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.FDerivative ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
variable {Z E F : Type 0}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def parameterFDerivative (f : Z × E → F) (p : Z × E) : Z →L[ℝ] F :=
  fderiv ℝ (fun t => f (t,p.2)) p.1
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.HigherJet ===
section
open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance periodicThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance periodicThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Periodic.HolderBound ===
section
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Periodic.HolderContinuity ===
section
open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E P V F I A : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
  [TopologicalSpace A]
public def compactParameterCurry {S : Set E} (f : A → E → F)
    (hf : Continuous (fun z : A × E => f z.1 z.2)) (a : A) : C(S,F) :=
  ⟨fun x => f a x, hf.comp (continuous_const.prodMk continuous_subtype_val)⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Periodic.ParameterFamily ===
section
open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {Z E P V F ι : Type 0}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Periodic.ParameterSmooth ===
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {Z : Type} {E P V : Type 0} {F : Type 0} {ι : Type 0}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
local instance smoothParameterFunctionGroup : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
local instance smoothParameterFunctionSpace : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
local instance smoothParameterHolderGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
local instance smoothParameterHolderSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
local instance smoothParameterTargetGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
local instance smoothParameterTargetSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Parameter.JetFields ===
section
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {Z : Type} {E P V ι : Type 0}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public structure ParameterJetFields (r : E → ℝ) (α : ℝ) (U : Set Z)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  jacobian : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (jacobian z)))
  curvature_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (curvature z)))
  background_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (background z)))
  source_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (source z)))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.ParameterFields ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped Topology ContDiff
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.BaseData ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped Topology ContDiff
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Packet.Fields ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff
public structure PacketParameterFields {n : ℕ} {ι : Type 0} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ)
    (α : ℝ) (U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) where
  analytic : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
  jacobian_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.jacobian z) x =
    packetTransportJ (n + 1) a z₀ (z,x)
  curvature_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.curvature z) x =
    packetTransportK (n + 1) a z₀ (z,x)
  background_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.background z) x =
    pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedBackgroundHessian n a ha lam) (z,x)
  source_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.source z) x =
    pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedSource R h a ha κ cR cI v lam) (z,x)
variable {n : ℕ} {ι : Type 0} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Periodic.HolderFamily ===
section
open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E P V F I : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Periodic.HolderSmooth ===
section
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E P V F I : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Deformation.Fields ===
section
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E P V I : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]
public structure DeformationFields (r : E → ℝ) (α : ℝ) (U : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) where
  jacobian : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (jacobian t) x = OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t,x)
  curvature_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (curvature t) x = OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t,x)
  background_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (background t) x =
    fderiv ℝ (fderiv ℝ B₀) (Φ (t,x))
  source_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (source t) x = f (Φ (t,x))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.PhysicalPushback ===
section
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : E → ℝ} {α : ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
public def physicalPushback (B₀ : E → ℝ) (Ψ : E → E)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : E) : ℝ :=
  B₀ x + OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val) (Ψ x)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.CalculusPacketPushbackGeometry ===
section
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Current
variable {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
public def packetPushback (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) → ℝ :=
  OAI.Analysis.PDE.Schauder.physicalPushback (fun y => packetPaddedBackground n a ha lam (z,y))
    (paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)) v
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.PeriodicDirichletAssembly ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff ComplexOrder
variable {m : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
public def PeriodicQuaternionicData.solutionOfPotential
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ)
    (hb : ∀ x, D.defining x = 0 → ψ x = D.background x)
    (hpos : ∀ x, D.defining x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, D.defining x ≤ 0 →
      OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = D.density x) :
    PeriodicQuaternionicSolution D where
  u := ψ - D.background
  smooth := hψ.sub D.background_smooth
  periodic := by
    intro x l
    change ψ _ - D.background _ = ψ x - D.background x
    rw [hp x l, D.background_periodic x l]
  boundary := by
    intro x hx
    exact sub_eq_zero.mpr (hb x hx)
  admissible := by
    have h : (fun y => D.background y + (ψ - D.background) y) = ψ := by
      funext y
      simp
    intro x hx
    rw [h]
    exact hpos x hx.le
  equation := by
    have h : (fun y => D.background y + (ψ - D.background) y) = ψ := by
      funext y
      simp
    intro x hx
    rw [h]
    exact heq x hx.le
public def PeriodicQuaternionicData.solutionOfEmpty
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (hD : ¬ {x | D.defining x ≤ 0}.Nonempty) :
    PeriodicQuaternionicSolution D where
  u := 0
  smooth := contDiff_const
  periodic := by intro x l; rfl
  boundary := by intro x hx; rfl
  admissible := by
    intro x hx
    exact (hD ⟨x, hx.le⟩).elim
  equation := by
    intro x hx
    exact (hD ⟨x, hx.le⟩).elim
end OAI.Analysis.Fourier.WavePackets
end
end


end

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA]
noncomputable local instance (priority := high) _restr_uac_ms_b : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance _restr_t1_g_b {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t1_s_b {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t2_g_b {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t2_s_b {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t3_g_b {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance _restr_t3_s_b {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance (priority := high) _restr_cs_fin_b {n s : ℕ} : Module.Finite ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := by dsimp [OAI.Analysis.PDE.Dirichlet.CoordinateSpace]; infer_instance
public abbrev _RestrCutB_t0 : Prop := ∀ {m : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (Prod P V)) (b : Module.Basis ι Real P) (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (3 : WithTop ENat) f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (u : Nat → EuclideanSpace Real (Fin m) → Real) => And (∀ (j : Nat), ContDiff Real (WithTop.some Top.top) (u j)) (And (∀ (j : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) (∀ (K : Set (EuclideanSpace Real (Fin m))), IsCompact K → And (TendstoUniformlyOn u f Filter.atTop K) (And (TendstoUniformlyOn (fun (j : Nat) => fderiv Real (u j)) (fderiv Real f) Filter.atTop K) (And (TendstoUniformlyOn (fun (j : Nat) => fderiv Real (fderiv Real (u j))) (fderiv Real (fderiv Real f)) Filter.atTop K) (Exists fun (B : Real) => And (LT.lt (0 : Real) B) (And (∀ (j : Nat) (x : EuclideanSpace Real (Fin m)), Membership.mem K x → LE.le (Norm.norm (u j x)) B) (And (∀ (j : Nat) (x : EuclideanSpace Real (Fin m)), Membership.mem K x → LE.le (Norm.norm (fderiv Real (u j) x)) B) (And (∀ (j : Nat) (x : EuclideanSpace Real (Fin m)), Membership.mem K x → LE.le (Norm.norm (fderiv Real (fderiv Real (u j)) x)) B) (∀ (j : Nat) (x : EuclideanSpace Real (Fin m)), Membership.mem K x → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (u j)) x) (fderiv Real (fderiv Real (u j)) y))) (HMul.hMul B (HPow.hPow (Dist.dist x y) α)))))))))))
public abbrev _RestrCutB_t1 : Prop := ∀ {E : Type 0} {H : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace Real H] {P : Type 0} {V : Type 0} {ι : Type 0} [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] [inst_8 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) (A : E → ContinuousLinearMap (RingHom.id Real) H H), Continuous A → ∀ (a : Nat → E → ContinuousLinearMap (RingHom.id Real) H H), (∀ (j : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (a j)) → ∀ {K D : Set E}, IsCompact K → (∀ (x : E), Membership.mem D x → Membership.mem K (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b x)) → TendstoUniformlyOn a A Filter.atTop (Metric.cthickening (1 : Real) K) → ∀ {lam : Real}, LT.lt (0 : Real) lam → (∀ (x : E), Membership.mem K x → ∀ (v : H), LE.le (HMul.hMul lam (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (A x) v))) → Exists fun (O : Set E) => And (IsOpen O) (And (LE.le D O) (Exists fun (N : Nat) => ∀ (j : Nat), LE.le N j → ∀ (x : E), Membership.mem O x → ∀ (v : H), LE.le (HMul.hMul (HDiv.hDiv lam (2 : Real)) (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (a j x) v))))
public abbrev _RestrCutB_t2 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace Real V] [inst_7 : NormedAddCommGroup F] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V} {r : E → Real}, IsCompact K → Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ (u : Nat → E → F), (∀ (j : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) → ∀ {α : Real}, LE.le (0 : Real) α → (∀ (S : Set E), IsCompact S → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (∀ (j : Nat) (x : E), Membership.mem S x → LE.le (Norm.norm (u j x)) C) (∀ (j : Nat) (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (u j x) (u j y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))))) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (∀ (j : Nat) (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (u j x)) C) (∀ (j : Nat) (x : E), LE.le (r x) (0 : Real) → ∀ (y : E), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (u j x) (u j y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))))
public abbrev _RestrCutB_t3 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V} {r : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ (u : Nat → E → F) (f : E → F), (∀ (j : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → TendstoUniformlyOn u f Filter.atTop (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) → TendstoUniformlyOn u f Filter.atTop (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))
public abbrev _RestrCutB_t4 : Prop := ∀ {X : Type 0} {F : Type 0} {G : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] [ProperSpace F] [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace Real G] (Φ : F → G), ContDiff Real (1 : WithTop ENat) Φ → ∀ (u : Nat → X → F) (f : X → F) {K : Set X}, TendstoUniformlyOn u f Filter.atTop K → ∀ {R H α : Real}, LE.le (0 : Real) R → LE.le (0 : Real) H → (∀ (j : Nat) (x : X), Membership.mem K x → LE.le (Norm.norm (u j x)) R) → (∀ (x : X), Membership.mem K x → LE.le (Norm.norm (f x)) R) → (∀ (j : Nat) (x : X), Membership.mem K x → ∀ (y : X), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (u j x) (u j y))) (HMul.hMul H (HPow.hPow (Dist.dist x y) α))) → And (TendstoUniformlyOn (fun (j : Nat) (x : X) => Φ (u j x)) (fun (x : X) => Φ (f x)) Filter.atTop K) (Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (∀ (j : Nat) (x : X), Membership.mem K x → LE.le (Norm.norm (Φ (u j x))) C) (∀ (j : Nat) (x : X), Membership.mem K x → ∀ (y : X), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (Φ (u j x)) (Φ (u j y)))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α)))))
public abbrev _RestrCutB_t5 : Prop := ∀ {X : Type 0} {Y : Type 0} [inst : PseudoMetricSpace Y] {u : Nat → X → Y} {f : X → Y} {S : Set X}, TendstoUniformlyOn u f Filter.atTop S → ∀ (N : Nat), TendstoUniformlyOn (fun (j : Nat) => u (HAdd.hAdd N j)) f Filter.atTop S
public abbrev _RestrCutB_t6 : Prop := ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] {R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))} {h a : Real} {ha : LT.lt (0 : Real) a} {κ cR cI : ι → Real} {v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real} {lam : Real} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat) → Real} {α : Real} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))} (self : OAI.Analysis.Fourier.WavePackets.PacketParameterFields R h a ha κ cR cI v lam z₀ r α U) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem U z → ∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.background (OAI.Analysis.Fourier.WavePackets.PacketParameterFields.analytic self) z)) x) (OAI.Analysis.Fourier.WavePackets.pullPhysicalCoefficient (HAdd.hAdd n (1 : Nat)) a z₀ (OAI.Analysis.Fourier.WavePackets.packetPaddedBackgroundHessian n a ha lam) (z, Subtype.val x))
public abbrev _RestrCutB_t7 : Prop := ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] {R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))} {h a : Real} {ha : LT.lt (0 : Real) a} {κ cR cI : ι → Real} {v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real} {lam : Real} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat) → Real} {α : Real} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))} (self : OAI.Analysis.Fourier.WavePackets.PacketParameterFields R h a ha κ cR cI v lam z₀ r α U) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem U z → ∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.curvature (OAI.Analysis.Fourier.WavePackets.PacketParameterFields.analytic self) z)) x) (OAI.Analysis.Fourier.WavePackets.packetTransportK (HAdd.hAdd n (1 : Nat)) a z₀ (z, Subtype.val x))
public abbrev _RestrCutB_t8 : Prop := ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] {R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))} {h a : Real} {ha : LT.lt (0 : Real) a} {κ cR cI : ι → Real} {v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real} {lam : Real} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat) → Real} {α : Real} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))} (self : OAI.Analysis.Fourier.WavePackets.PacketParameterFields R h a ha κ cR cI v lam z₀ r α U) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem U z → ∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.jacobian (OAI.Analysis.Fourier.WavePackets.PacketParameterFields.analytic self) z)) x) (OAI.Analysis.Fourier.WavePackets.packetTransportJ (HAdd.hAdd n (1 : Nat)) a z₀ (z, Subtype.val x))
public abbrev _RestrCutB_t9 : Prop := ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] {R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))} {h a : Real} {ha : LT.lt (0 : Real) a} {κ cR cI : ι → Real} {v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real} {lam : Real} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat) → Real} {α : Real} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))} (self : OAI.Analysis.Fourier.WavePackets.PacketParameterFields R h a ha κ cR cI v lam z₀ r α U) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem U z → ∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.source (OAI.Analysis.Fourier.WavePackets.PacketParameterFields.analytic self) z)) x) (OAI.Analysis.Fourier.WavePackets.pullPhysicalCoefficient (HAdd.hAdd n (1 : Nat)) a z₀ (OAI.Analysis.Fourier.WavePackets.packetPaddedSource R h a ha κ cR cI v lam) (z, Subtype.val x))
public abbrev _RestrCutB_t10 : Prop := ∀ {m : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) (Prod P V)} {b : Module.Basis ι Real P} {D : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b} (S : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution D) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)), LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => HAdd.hAdd (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.background D y) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S y)) x)) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.density D x)
public abbrev _RestrCutB_t11 : Prop := ∀ {m : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) (Prod P V)} {b : Module.Basis ι Real P} {D : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b} (S : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution D) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)), LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => HAdd.hAdd (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.background D y) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S y)) x))
public abbrev _RestrCutB_t12 : Prop := ∀ {m : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) (Prod P V)} {b : Module.Basis ι Real P} {D : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b} (S : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution D) {hΩD : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => LT.lt (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real))} {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (U : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b) => Exists fun (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩD α) => And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Subtype.val U)) x) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Subtype.val U)) x) (fderiv Real (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S) (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Subtype.val U)) x) (fderiv Real (fderiv Real (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S)) (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g) x) (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => HAdd.hAdd (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.background D y) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S y)) (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) => LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value g) x) (HAdd.hAdd (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.background D (Subtype.val x)) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S (Subtype.val x)))) (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))))))
public abbrev _RestrCutB_t13 : Prop := ∀ {m : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) (Prod P V)} {b : Module.Basis ι Real P} {D : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b} (S : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution D) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)), LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D x) (0 : Real) → LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.u S x) (0 : Real)
public abbrev _RestrCutB_t14 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ₀) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x) (0 : Real) → ContDiffAt Real (WithTop.some Top.top) (fun (p : Prod Complex (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat))) => OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ (Prod.fst p) (Prod.snd p)) (τ, x)
public abbrev _RestrCutB_t15 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ x) (0 : Real) → ContDiffAt Real (WithTop.some Top.top) (fun (p : Prod Complex (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat))) => OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a (Prod.fst p) τ₀ (Prod.snd p)) (τ, x)
public abbrev _RestrCutB_t16 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, Membership.mem (OAI.Analysis.Calculus.Current.physicalRegularDomain τ) (Prod.snd (DFunLike.coe (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) x)) → ContDiffAt Real (WithTop.some Top.top) (fun (p : Prod Complex (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat))) => OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a (Prod.fst p) τ₀ (Prod.snd p)) (τ, x)
public abbrev _RestrCutB_t17 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ₀) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x) (0 : Real) → ContDiffAt Real (WithTop.some Top.top) (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ τ) x
public abbrev _RestrCutB_t18 : Prop := ∀ {d : Nat} (a : Real) (τ : Complex) (q : Option (Fin d) → Complex), Ne (OAI.Analysis.Calculus.Current.physicalEmbedding τ q Option.none) (0 : Complex) → ContDiffAt Real (WithTop.some Top.top) (fun (p : Prod Complex (Option (Fin d) → Complex)) => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a (Prod.fst p) (Prod.snd p)) (τ, q)
public abbrev _RestrCutB_t19 : Prop := ∀ {Z : Type 0} {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace Real F] {f : Prod Z E → F} {p : Prod Z E}, ContDiffAt Real (WithTop.some Top.top) f p → ContDiffAt Real (WithTop.some Top.top) (fun (q : Prod Z E) => fderiv Real (fun (y : E) => f (Prod.fst q, y)) (Prod.snd q)) p
public abbrev _RestrCutB_t20 : Prop := ∀ (n : Nat) (a : Real) (ha : LT.lt (0 : Real) a) (lam : Real), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.Fourier.WavePackets.packetPaddedBackground n a ha lam)
public abbrev _RestrCutB_t21 : Prop := ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))) (h a : Real), LT.lt (0 : Real) h → ∀ (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real) (lam : Real), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.Fourier.WavePackets.packetPaddedSource R h a ha κ cR cI v lam)
public abbrev _RestrCutB_t22 : Prop := ∀ (d : Nat) (a : Real) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LT.lt (0 : Real) a → LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z₀)) → ∀ {ι : Type 0} [Fintype ι] (b : Module.Basis ι Real (Prod (Fin (HAdd.hAdd d (1 : Nat)) → Real) (Fin (HAdd.hAdd d (1 : Nat)) → Real))) {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))}, IsCompact T → (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem T z → LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z))) → Exists fun (J : Prod (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat))) => Exists fun (K : Prod (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) (ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)))) => And (ContDiff Real (WithTop.some Top.top) J) (And (ContDiff Real (WithTop.some Top.top) K) (And (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) => J (z, x)) (And (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) => K (z, x)) (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem T z → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)), LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x) (0 : Real) → And (Filter.EventuallyEq (nhds (z, x)) J (OAI.Analysis.Fourier.WavePackets.packetTransportJ d a z₀)) (Filter.EventuallyEq (nhds (z, x)) K (OAI.Analysis.Fourier.WavePackets.packetTransportK d a z₀))))))
public abbrev _RestrCutB_t23 : Prop := ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))) (h a : Real), LT.lt (0 : Real) h → ∀ (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real), (∀ (i : ι) (j : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat))), Exists fun (l : Int) => Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i)) (DFunLike.coe R (EuclideanSpace.single (DFunLike.coe (finSuccEquiv (HAdd.hAdd n (1 : Nat))) j) (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast l) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → ∀ (lam : Real) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z₀)) → ∀ {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat))}, IsCompact T → Exists fun (B : Prod (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) (ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) Real)) => Exists fun (F : Prod (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (4 : Nat)) → Real) => And (ContDiff Real (WithTop.some Top.top) B) (And (ContDiff Real (WithTop.some Top.top) F) (And (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Fourier.WavePackets.paddedLatticeBasis (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (4 : Nat)) => B (z, x)) (And (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Fourier.WavePackets.paddedLatticeBasis (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (4 : Nat)) => F (z, x)) (∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), Membership.mem T z → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (4 : Nat)), LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining (HAdd.hAdd n (1 : Nat)) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x) (0 : Real) → And (Filter.EventuallyEq (nhds (z, x)) B (OAI.Analysis.Fourier.WavePackets.pullPhysicalCoefficient (HAdd.hAdd n (1 : Nat)) a z₀ (OAI.Analysis.Fourier.WavePackets.packetPaddedBackgroundHessian n a ha lam))) (Filter.EventuallyEq (nhds (z, x)) F (OAI.Analysis.Fourier.WavePackets.pullPhysicalCoefficient (HAdd.hAdd n (1 : Nat)) a z₀ (OAI.Analysis.Fourier.WavePackets.packetPaddedSource R h a ha κ cR cI v lam)))))))
public abbrev _RestrCutB_t24 : Prop := ∀ {n : Nat} {ι : Type 0} [inst : Fintype ι] (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))) (h a : Real), LT.lt (0 : Real) h → ∀ (ha : LT.lt (0 : Real) a) (κ cR cI : ι → Real) (v : ι → Fin (HAdd.hAdd n (1 : Nat)) → Real), (∀ (i : ι) (j : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat))), Exists fun (l : Int) => Eq (Inner.inner Real (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i)) (DFunLike.coe R (EuclideanSpace.single (DFunLike.coe (finSuccEquiv (HAdd.hAdd n (1 : Nat))) j) (1 : Real)))) (HDiv.hDiv (HMul.hMul (Int.cast l) (HMul.hMul (2 : Real) Real.pi)) (100 : Real))) → ∀ (lam : Real), LT.lt (0 : Real) lam → ∀ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) → LE.le (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z)) (4 : Real) → Exists fun (D : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) => And (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)), Iff (LT.lt (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D y) (0 : Real)) (LT.lt (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) a (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real))) (And (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)), Iff (LE.le (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D y) (0 : Real)) (LE.le (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) a (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real))) (And (∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)), LE.le (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) a (OAI.Analysis.PDE.Green.energyComplexTime z) y) (0 : Real) → And (Filter.EventuallyEq (nhds y) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.defining D) (OAI.Analysis.PDE.Concentration.spatialDefiningFunction (HAdd.hAdd n (1 : Nat)) a (OAI.Analysis.PDE.Green.energyComplexTime z))) (And (Filter.EventuallyEq (nhds y) (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.background D) fun (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Green.energyComplexTime z) w)) (Eq (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.density D y) (HMul.hMul lam (QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat))) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat))))))))) (And (Eq (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.background D) fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (3 : Nat)) => HMul.hMul lam (OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (HAdd.hAdd n (1 : Nat)) a ha (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y))) (Eq (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.density D) fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (2 : Nat)) (3 : Nat)) => HMul.hMul lam (QuaternionAlgebra.re (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (HAdd.hAdd n (2 : Nat)) (3 : Nat) z y) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat))) (0 : Fin (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (2 : Nat)))))))))
public abbrev _RestrCutB_t25 : Prop := ∀ {m : Nat} {P : Type 0} {V : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (4 : Nat)) (Prod P V)), FiniteDimensional Real V
public abbrev _RestrCutB_t26 : Prop := ∀ (d : Nat), IsOpen (Set.ofPred fun (p : Prod Complex (Option (Fin d) → Complex)) => Membership.mem (OAI.Analysis.Calculus.Current.physicalRegularDomain (Prod.fst p)) (Prod.snd p))
public abbrev _RestrCutB_t27 : Prop := ∀ {F : Type 0} {ι : Type 0} [Fintype ι] (d : Nat) (a : Real) (τ₀ τ : Complex) (b : Module.Basis ι Real (Prod (Fin (HAdd.hAdd d (1 : Nat)) → Real) (Fin (HAdd.hAdd d (1 : Nat)) → Real))) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat) → F}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) => f (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ τ x)
public abbrev _RestrCutB_t28 : Prop := (∀ (n : Nat), OAI.Analysis.Fourier.WavePackets.PositivePacketSolvability n) → OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement
public abbrev _RestrCutB_t29 : Prop := ∀ {n : Nat} (R : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Calculus.Current.SpatialSpace (HAdd.hAdd n (1 : Nat)))) (a : Real) (ha : LT.lt (0 : Real) a) (lam : Real) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit (HAdd.hAdd n (1 : Nat))) (OAI.Analysis.Fourier.WavePackets.paddedLatticeBasis (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd (HAdd.hAdd n (1 : Nat)) (1 : Nat)) (4 : Nat)) => OAI.Analysis.Fourier.WavePackets.packetPaddedBackground n a ha lam (z, x)
public abbrev _RestrCutB_t30 : Prop := ∀ (d : Nat) (a : Real) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LT.lt (0 : Real) a → LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z₀)) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x) (0 : Real) → Eq (OAI.Analysis.Fourier.WavePackets.packetTransportJ d a z₀ (z₀, x)) (ContinuousLinearMap.id Real (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)))
public abbrev _RestrCutB_t31 : Prop := ∀ (d : Nat) (a : Real) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LT.lt (0 : Real) a → LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z₀)) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x) (0 : Real) → Eq (OAI.Analysis.Fourier.WavePackets.packetTransportK d a z₀ (z₀, x)) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) (ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat))))
public abbrev _RestrCutB_t32 : Prop := ∀ (d : Nat) (a : Real) (τ : Complex) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)), Eq (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ x) (OAI.Analysis.PDE.Concentration.spatialDefiningFunction d a τ (DFunLike.coe (OAI.Analysis.Fourier.WavePackets.dropFourth (HAdd.hAdd d (1 : Nat))) x))
public abbrev _RestrCutB_t33 : Prop := ∀ (d : Nat) (a : Real) (τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) => LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ x) (0 : Real))
public abbrev _RestrCutB_t34 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) (p : Prod (Fin (HAdd.hAdd d (1 : Nat)) → Real) (Fin (HAdd.hAdd d (1 : Nat)) → Real)), Eq (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ τ (HAdd.hAdd x (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d)) (p, (0 : Option (Fin d) → Complex))))) (HAdd.hAdd (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ τ x) (DFunLike.coe (ContinuousLinearEquiv.symm (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d)) (p, (0 : Option (Fin d) → Complex))))
public abbrev _RestrCutB_t35 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x) (0 : Real) → Eq (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ τ x)) (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x)
public abbrev _RestrCutB_t36 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ₀) → ∀ {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat) → Real}, (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)), Iff (LT.lt (r x) (0 : Real)) (LT.lt (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x) (0 : Real))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)), Iff (LE.le (r x) (0 : Real)) (LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x) (0 : Real))) → ∀ {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, Eq (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ y) (0 : Real) → Eq (r (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ τ₀ y)) (0 : Real)
public abbrev _RestrCutB_t37 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ₀) → ∀ {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat) → Real}, (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)), Iff (LT.lt (r x) (0 : Real)) (LT.lt (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x) (0 : Real))) → ∀ {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LT.lt (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ y) (0 : Real) → LT.lt (r (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ τ₀ y)) (0 : Real)
public abbrev _RestrCutB_t38 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ₀) → LE.le a (Norm.norm τ) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ₀ x) (0 : Real) → Eq (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ τ₀ (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ τ x)) x
public abbrev _RestrCutB_t39 : Prop := ∀ (d : Nat) (a : Real) (τ : Complex), LT.lt (0 : Real) a → LE.le a (Norm.norm τ) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a τ x) (0 : Real) → Eq (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ τ x) x
public abbrev _RestrCutB_t40 : Prop := ∀ (d : Nat) (a : Real) (τ₀ τ : Complex) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)), Eq (DFunLike.coe (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) (OAI.Analysis.Fourier.WavePackets.paddedPhysicalTransport d a τ₀ τ x)) (Prod.fst (DFunLike.coe (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) x), OAI.Analysis.Fourier.WavePackets.physicalFiberTransport a τ₀ τ (Prod.snd (DFunLike.coe (OAI.Analysis.Fourier.WavePackets.paddedPhysicalSplit d) x)))
public abbrev _RestrCutB_t41 : Prop := ∀ {Z : Type 0} {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) (f : Prod Z E → F), Iff (OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.Fourier.WavePackets.parameterLatticeSplit (Z := Z) e) b f) (∀ (z : Z), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => f (z, x))
public abbrev _RestrCutB_t42 : Prop := ∀ {d : Nat} (a : Real) (τ : Complex) {q : Option (Fin d) → Complex}, LE.le (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10 : Real) a τ q) (0 : Real) → Membership.mem (OAI.Analysis.Calculus.Current.fiberParameterBall d) (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q)
public abbrev _RestrCutB_t43 : Prop := ∀ {F : Type 0} [inst : NormedAddCommGroup F] [NormedSpace Real F] (d : Nat) (a : Real) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)), LT.lt (0 : Real) a → LE.le a (Norm.norm (OAI.Analysis.PDE.Green.energyComplexTime z₀)) → ∀ (f : Prod (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (1 : Nat) (3 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)) → F) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd d (1 : Nat)) (4 : Nat)}, LE.le (OAI.Analysis.Fourier.WavePackets.paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x) (0 : Real) → Eq (OAI.Analysis.Fourier.WavePackets.pullPhysicalCoefficient d a z₀ f (z₀, x)) (f (z₀, x))
public abbrev _RestrCutB_t44 : Prop := ∀ {m : Nat} {P V ι : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m (3 : Nat)) (Prod P V)} {b : Module.Basis ι Real P} [Nontrivial V], OAI.Analysis.Fourier.WavePackets.FourSlotDirichletExistence → ∀ (D : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b), Nonempty (OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution D)
public abbrev _RestrCutB_t45 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real}, IsOpen Ω → ∀ (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), ContDiffOn Real (2 : WithTop ENat) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) Ω
public abbrev _RestrCutB_t46 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) {x : E}, Membership.mem Ω x → HasFDerivAt (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (E := E) (F := E →L[ℝ] F) (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative f)) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (E := E) (F := E →L[ℝ] E →L[ℝ] F) (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f) x) x
public abbrev _RestrCutB_t47 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} [Fact (IsOpen Ω)] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P), CompleteSpace (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
public abbrev _RestrCutB_t48 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P), IsClosed (SetLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b))
public abbrev _RestrCutB_t49 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P}, IsOpen Ω → LE.le K (closure Ω) → (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => Membership.mem Ω x) → (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => Membership.mem K x) → ∀ (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (E := E) (F := E →L[ℝ] E →L[ℝ] F) (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u))
public abbrev _RestrCutB_t50 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), LE.le (Norm.norm (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative f)) (Norm.norm f)
public abbrev _RestrCutB_t51 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), LE.le (Norm.norm (DFunLike.coe OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM f)) (Norm.norm f)
public abbrev _RestrCutB_t52 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real}, LE.le (0 : Real) α → ∀ {C : Real}, LE.le (0 : Real) C → ∀ (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), (∀ (x : Set.Elem K), LE.le (Norm.norm (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value f) x)) C) → (∀ (x : Set.Elem K), LE.le (Norm.norm (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative f) x)) C) → (∀ (x : Set.Elem K), LE.le (Norm.norm (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f) x)) C) → (∀ (x y : Set.Elem K), LE.le (Norm.norm (HSub.hSub (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f) x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f) y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))) → LE.le (Norm.norm f) C
public abbrev _RestrCutB_t53 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), LE.le (Norm.norm (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) (Norm.norm f)
public abbrev _RestrCutB_t54 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (x y : Set.Elem K), LE.le (Norm.norm (HSub.hSub (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f) x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative f) y))) (HMul.hMul (Norm.norm f) (HPow.hPow (Dist.dist x y) α))
public abbrev _RestrCutB_t55 : Prop := ∀ {X : Type 0} {F : Type 0} {G : Type 0} {H : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] [inst_3 : NormedAddCommGroup G] [inst_4 : NormedSpace Real G] [inst_5 : NormedAddCommGroup H] [inst_6 : NormedSpace Real H] {α : Real} (hα : LE.le (0 : Real) α) (L : ContinuousLinearMap (RingHom.id Real) F (ContinuousLinearMap (RingHom.id Real) G H)) (n : WithTop ENat), ContDiff Real n fun (p : Prod (OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (OAI.Analysis.Normed.Function.Holder.HolderMap X G α)) => OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα L (Prod.fst p) (Prod.snd p)
public abbrev _RestrCutB_t56 : Prop := ∀ {X : Type 0} {F : Type 0} {G : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] [ProperSpace F] [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace Real G] {α : Real} {f : F → G}, ContDiff Real (1 : WithTop ENat) f → LE.le (0 : Real) α → ∀ {R : Real}, LE.le (0 : Real) R → Exists fun (C : Real) => And (LE.le (0 : Real) C) (∀ (a : OAI.Analysis.Normed.Function.Holder.HolderMap X F α), LE.le (Norm.norm a) R → Exists fun (b : OAI.Analysis.Normed.Function.Holder.HolderMap X G α) => And (∀ (x : X), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value b) x) (f (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value a) x))) (LE.le (Norm.norm b) (HMul.hMul C (HAdd.hAdd (1 : Real) (Norm.norm a)))))
public abbrev _RestrCutB_t57 : Prop := ∀ {X : Type 0} {F : Type 0} {G : Type 0} {H : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] [inst_3 : NormedAddCommGroup G] [inst_4 : NormedSpace Real G] [inst_5 : NormedAddCommGroup H] [inst_6 : NormedSpace Real H] {α : Real} (hα : LE.le (0 : Real) α) (L : ContinuousLinearMap (RingHom.id Real) F (ContinuousLinearMap (RingHom.id Real) G H)) (f : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (g : OAI.Analysis.Normed.Function.Holder.HolderMap X G α) (x : X), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα L f g)) x) (DFunLike.coe (DFunLike.coe L (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) x))
public abbrev _RestrCutB_t58 : Prop := ∀ {X : Type 0} {F : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] {α : Real} (c : F) (x : X), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.HolderMap.constant (X := X) (α := α) c)) x) c
public abbrev _RestrCutB_t59 : Prop := ∀ {X : Type 0} [inst : MetricSpace X] {α : Real} (hα : LE.le (0 : Real) α) (n : Nat) (k : WithTop ENat), ContDiff Real k (OAI.Analysis.Normed.Function.Holder.mooreDetField (X := X) hα n)
public abbrev _RestrCutB_t60 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set E} [Nonempty (Set.Elem K)], (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => Membership.mem K x) → ∀ {α : Real}, LT.lt (0 : Real) α → LE.le α (1 : Real) → ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem K) Real α), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f)) → Exists fun (g : OAI.Analysis.Normed.Function.Holder.HolderMap E Real α) => And (LE.le (Norm.norm g) (Norm.norm f)) (And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value g))) (∀ (y : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) (Subtype.val y)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) y)))
public abbrev _RestrCutB_t61 : Prop := ∀ {E : Type 0} {F : Type 0} {J : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E}, IsOpen Ω → ∀ (hΩK : LE.le Ω K) {α N : Real}, LE.le (0 : Real) α → LE.le (0 : Real) N → ∀ (f : J → E → F), (∀ (i : J), ContDiff Real (2 : WithTop ENat) (f i)) → (∀ (i : J) (x : E), Membership.mem K x → LE.le (Norm.norm (f i x)) N) → (∀ (i : J) (x : E), Membership.mem K x → LE.le (Norm.norm (fderiv Real (f i) x)) N) → (∀ (i : J) (x : E), Membership.mem K x → LE.le (Norm.norm (fderiv Real (fderiv Real (f i)) x)) N) → (∀ (i : J) (x : E), Membership.mem K x → ∀ (y : E), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (f i)) x) (fderiv Real (fderiv Real (f i)) y))) (HMul.hMul N (HPow.hPow (Dist.dist x y) α))) → Exists fun (Φ : J → OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) => ∀ (i : J), And (LE.le (Norm.norm (Φ i)) N) (And (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ i)) x) (f i (Subtype.val x))) (And (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ i)) x) (fderiv Real (f i) (Subtype.val x))) (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ i)) x) (fderiv Real (fderiv Real (f i)) (Subtype.val x)))))
public abbrev _RestrCutB_t62 : Prop := ∀ {X : Type 0} [inst : MetricSpace X] {α : Real} (hα : LE.le (0 : Real) α) (n : Nat) (A D : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion Real)) α) (x : X), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (fderiv Real (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n) A) D)) x) (OAI.LinearAlgebra.Moore.mooreDifferential n (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value D) x))
public abbrev _RestrCutB_t63 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E} [Fact (IsOpen Ω)] (hΩK : LE.le Ω K) (α : Real) [CompleteSpace F], CompleteSpace (OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α)
public abbrev _RestrCutB_t64 : Prop := ∀ {X : Type 0} {F : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] {α : Real} [CompleteSpace F], CompleteSpace (OAI.Analysis.Normed.Function.Holder.HolderMap X F α)
public abbrev _RestrCutB_t65 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {K : Set E} {α : Real} (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P), CompleteSpace (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)
public abbrev _RestrCutB_t66 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {K : Set E} (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P), IsClosed (SetLike.coe (OAI.Analysis.Normed.Function.Holder.latticeBCF (K := K) e b))
public abbrev _RestrCutB_t67 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {Ω K : Set E}, IsOpen Ω → ∀ (hΩK : LE.le Ω K) (α : Real), IsClosed (SetLike.coe (OAI.Analysis.Normed.Function.Holder.secondJetGraph (F := F) hΩK α))
public abbrev _RestrCutB_t68 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] [Fintype ι] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P}, (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => Membership.mem K x) → ∀ (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α) (f : E → F), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) x) (f (Subtype.val x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u))
public abbrev _RestrCutB_t69 : Prop := ∀ {E F G : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace Real G] [CompleteSpace F] (e : LinearIsometry (RingHom.id Real) F G) {f : E → F} {D : ContinuousLinearMap (RingHom.id Real) E G} {x : E}, HasFDerivAt (fun (y : E) => DFunLike.coe e (f y)) D x → Exists fun (L : ContinuousLinearMap (RingHom.id Real) E F) => And (HasFDerivAt f L x) (Eq (ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap e) L) D)
public abbrev _RestrCutB_t70 : Prop := ∀ {n : Nat} {A : Nat → Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q} {B : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q}, Filter.Tendsto A Filter.atTop (nhds B) → (∀ (k : Nat), Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (A k))) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify B)
public abbrev _RestrCutB_t71 : Prop := ∀ {n : Nat} (D : Matrix (Fin n) (Fin n) (Quaternion Real)), Matrix.IsHermitian D → ∀ {K : Real}, LE.le (@norm _ Matrix.instL2OpNormedRing.toNorm (OAI.LinearAlgebra.Moore.complexify D)) K → And (Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HAdd.hAdd D (HSMul.hSMul K (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))))) (Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HAdd.hAdd (Neg.neg D) (HSMul.hSMul K (1 : Matrix (Fin n) (Fin n) (Quaternion Real))))))
public abbrev _RestrCutB_t72 : Prop := ∀ {P : Type 0} {E : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [CompleteSpace P] [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace Real E] [CompleteSpace E] (F : Prod P E → E) {a : P} {y : E} {q : WithTop ENat}, Ne q (0 : WithTop ENat) → Filter.Eventually (fun (t : P) => Function.Bijective fun (x : E) => F (t, x)) (nhds a) → ContDiffAt Real q F (a, Function.invFun (fun (x : E) => F (a, x)) y) → ContinuousLinearMap.IsInvertible (fderiv Real (fun (x : E) => F (a, x)) (Function.invFun (fun (x : E) => F (a, x)) y)) → ContDiffAt Real q (fun (ty : Prod P E) => Function.invFun (fun (x : E) => F (Prod.fst ty, x)) (Prod.snd ty)) (a, y)
public abbrev _RestrCutB_t73 : Prop := ∀ {E : Type 0} {Y : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace Real Y] {Ω : Set E}, IsOpen Ω → ∀ {u : Nat → E → Y} {v : E → Y} {G : E → ContinuousLinearMap (RingHom.id Real) E Y} {H : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Y)}, (∀ (k : Nat), ContDiff Real (2 : WithTop ENat) (u k)) → (∀ (x : E), Membership.mem Ω x → Filter.Tendsto (fun (k : Nat) => u k x) Filter.atTop (nhds (v x))) → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (u k)) G Filter.atTop Ω → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (fderiv Real (u k))) H Filter.atTop Ω → ContDiffOn Real (2 : WithTop ENat) v Ω
public abbrev _RestrCutB_t74 : Prop := ∀ {m s : Nat} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s)} {hΩK : LE.le Ω K} {α : Real} (hα : LE.le (0 : Real) α) (e : Fin s → OAI.Analysis.PDE.Dirichlet.Q) (k : WithTop ENat), ContDiff Real k (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator (hΩK := hΩK) hα e)
public abbrev _RestrCutB_t75 : Prop := ∀ {m s : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s)} {hΩK : LE.le Ω K} {α : Real} {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) (Prod P V)} {b : Module.Basis ι Real P} (hΩ : IsOpen Ω) (hKΩ : LE.le K (closure Ω)) (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) => Membership.mem Ω x) (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) => Membership.mem K x) (hα : LE.le (0 : Real) α) (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α) (hv : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v))), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv)
public abbrev _RestrCutB_t76 : Prop := ∀ {X : Type 0} [inst : TopologicalSpace X] {n : Nat} {A : X → Matrix (Fin n) (Fin n) (Quaternion Real)}, Continuous A → Continuous fun (x : X) => OAI.LinearAlgebra.Moore.complexify (A x)
public abbrev _RestrCutB_t77 : Prop := ∀ {X : Type 0} [inst : TopologicalSpace X] {n : Nat} {A : X → Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q} {z : X → Fin n → OAI.Analysis.PDE.Dirichlet.Q}, Continuous A → Continuous z → Continuous fun (x : X) => QuaternionAlgebra.re (OAI.Analysis.PDE.Dirichlet.quaternionForm (A x) (z x))
public abbrev _RestrCutB_t78 : Prop := ∀ {X : Type 0} [inst : TopologicalSpace X] {n : Nat} {u v : X → Fin n → OAI.Analysis.PDE.Dirichlet.Q}, Continuous u → Continuous v → Continuous fun (x : X) => OAI.Analysis.PDE.Dirichlet.quaternionPairing (u x) (v x)
public abbrev _RestrCutB_t79 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r f g : E → Real}, ContDiff Real (1 : WithTop ENat) r → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → Continuous f → Continuous g → (∀ (x : E), Membership.mem (interior (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) x → Eq (f x) (g x)) → ∀ (x : E), LE.le (r x) (0 : Real) → Eq (f x) (g x)
public abbrev _RestrCutB_t80 : Prop := ∀ {E : Type 0} {Y : Type 0} {ι : Type 0} [inst : PseudoMetricSpace E] [inst_1 : NormedAddCommGroup Y] {u : ι → E → Y} {α C : Real}, LT.lt (0 : Real) α → (∀ (i : ι) (x y : E), LE.le (Norm.norm (HSub.hSub (u i x) (u i y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))) → Equicontinuous u
public abbrev _RestrCutB_t81 : Prop := ∀ {E : Type 0} {Y : Type 0} {Z : Type 0} {ι : Type 0} [inst : PseudoMetricSpace E] [inst_1 : PseudoMetricSpace Y] [inst_2 : PseudoMetricSpace Z] {f : ι → E → Y} {g : ι → E → Z}, Equicontinuous f → Equicontinuous g → Equicontinuous fun (i : ι) (x : E) => (f i x, g i x)
public abbrev _RestrCutB_t82 : Prop := ∀ {X : Type 0} {V : Type 0} [inst : TopologicalSpace X] [inst_1 : SeminormedAddCommGroup V] {f : X → V}, Continuous f → ∀ {K : Set X}, IsCompact K → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (x : X), Membership.mem K x → LE.le (Norm.norm (f x)) C)
public abbrev _RestrCutB_t83 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] {K : Set E}, IsCompact K → Convex Real K → ∀ (u : Nat → E → Real), (∀ (k : Nat), ContDiff Real (2 : WithTop ENat) (u k)) → ∀ {α C M₀ M₁ M₂ : Real}, LT.lt (0 : Real) α → (∀ (k : Nat) (x : E), Membership.mem K x → LE.le (Norm.norm (u k x)) M₀) → (∀ (k : Nat) (x : E), Membership.mem K x → LE.le (Norm.norm (fderiv Real (u k) x)) M₁) → (∀ (k : Nat) (x : E), Membership.mem K x → LE.le (Norm.norm (fderiv Real (fderiv Real (u k)) x)) M₂) → (∀ (k : Nat) (x : E), Membership.mem K x → ∀ (y : E), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (u k)) x) (fderiv Real (fderiv Real (u k)) y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))) → Exists fun (v : Set.Elem K → Real) => Exists fun (G : Set.Elem K → ContinuousLinearMap (RingHom.id Real) E Real) => Exists fun (H : Set.Elem K → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)) => And (Continuous v) (And (Continuous G) (And (Continuous H) (Exists fun (φ : Nat → Nat) => And (StrictMono φ) (And (TendstoUniformly (fun (k : Nat) (x : Set.Elem K) => u (φ k) (Subtype.val x)) v Filter.atTop) (And (TendstoUniformly (fun (k : Nat) (x : Set.Elem K) => fderiv Real (u (φ k)) (Subtype.val x)) G Filter.atTop) (TendstoUniformly (fun (k : Nat) (x : Set.Elem K) => fderiv Real (fderiv Real (u (φ k))) (Subtype.val x)) H Filter.atTop))))))
public abbrev _RestrCutB_t84 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [Fintype ι] {W : Type 0} [inst_7 : SeminormedAddCommGroup W] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → ∀ {f : E → W}, ContinuousOn f (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat f → Exists fun (M : Real) => And (LT.lt (0 : Real) M) (∀ (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (f x)) M)
public abbrev _RestrCutB_t85 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → Set.Nonempty (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ∀ {f : E → Real}, ContinuousOn f (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat f → (∀ (x : E), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (f x)) → Exists fun (m : Real) => And (LT.lt (0 : Real) m) (∀ (x : E), LE.le (r x) (0 : Real) → LE.le m (f x))
public abbrev _RestrCutB_t86 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {C : Set V}, IsCompact C → ∀ {r f : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem C (Prod.snd (DFunLike.coe e x))) → ContDiff Real (2 : WithTop ENat) f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat f → Exists fun (M : Real) => And (LT.lt (0 : Real) M) (∀ (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real f) x)) M)
public abbrev _RestrCutB_t87 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ {hΩD : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} (u : E → Real), ContDiff Real (3 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩD α) => Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (LE.le (Norm.norm v) C) (And (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value v) x) (u (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v) x) (fderiv Real u (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v) x) (fderiv Real (fderiv Real u) (Subtype.val x))) (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))))))
public abbrev _RestrCutB_t88 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ {hΩD : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} (u : E → Real), ContDiff Real (3 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u → (∀ (x : E), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩD α) => Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (LE.le (Norm.norm v) C) (And (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value v) x) (u (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v) x) (fderiv Real u (Subtype.val x))) (And (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v) x) (fderiv Real (fderiv Real u) (Subtype.val x))) (Membership.mem (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩD) (α := α) e b) v)))))
public abbrev _RestrCutB_t89 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace Real V] [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace Real F] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ (f : E → F), ContDiff Real (1 : WithTop ENat) f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) F α) => ∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x) (f (Subtype.val x))
public abbrev _RestrCutB_t90 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ (u : E → Real), ContDiff Real (4 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real))) α) => ∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x) (fderiv Real (fderiv Real (fderiv Real u)) (Subtype.val x))
public abbrev _RestrCutB_t91 : Prop := ∀ {n : Nat} (ν v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (Norm.norm ν) (1 : Real) → Eq (Inner.inner Real ν v) (0 : Real) → Exists fun (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) => And (Eq (Matrix.conjTranspose A) (Neg.neg A)) (Eq (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.realMatrixAction (OAI.Analysis.PDE.Dirichlet.realRepresentation A)) ν) v)
public abbrev _RestrCutB_t92 : Prop := ∀ {E : Type 0} {Y : Type 0} {Z : Type 0} {W : Type 0} [inst : MetricSpace E] [CompactSpace E] [inst_2 : NormedAddCommGroup Y] [ProperSpace Y] [inst_4 : NormedAddCommGroup Z] [ProperSpace Z] [inst_6 : NormedAddCommGroup W] [ProperSpace W] (f : Nat → E → Y) (g : Nat → E → Z) (h : Nat → E → W), (∀ (k : Nat), Continuous (f k)) → (∀ (k : Nat), Continuous (g k)) → (∀ (k : Nat), Continuous (h k)) → ∀ {A B C : Real}, (∀ (k : Nat) (x : E), LE.le (Norm.norm (f k x)) A) → (∀ (k : Nat) (x : E), LE.le (Norm.norm (g k x)) B) → (∀ (k : Nat) (x : E), LE.le (Norm.norm (h k x)) C) → Equicontinuous f → Equicontinuous g → Equicontinuous h → Exists fun (v : E → Y) => Exists fun (G : E → Z) => Exists fun (H : E → W) => And (Continuous v) (And (Continuous G) (And (Continuous H) (Exists fun (φ : Nat → Nat) => And (StrictMono φ) (And (TendstoUniformly (fun (k : Nat) => f (φ k)) v Filter.atTop) (And (TendstoUniformly (fun (k : Nat) => g (φ k)) G Filter.atTop) (TendstoUniformly (fun (k : Nat) => h (φ k)) H Filter.atTop))))))
public abbrev _RestrCutB_t93 : Prop := ∀ {m s : Nat} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s)} {hΩK : LE.le Ω K} {α : Real}, IsOpen Ω → ∀ (hα : LE.le (0 : Real) α) (e : Fin s → OAI.Analysis.PDE.Dirichlet.Q) (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s} (hx : Membership.mem Ω x), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (fderiv Real (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator (hΩK := hΩK) hα e) f) w)) ⟨x, hΩK hx⟩) (OAI.LinearAlgebra.Moore.mooreDifferential m (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w)) x))
public abbrev _RestrCutB_t94 : Prop := ∀ {n s : Nat} (e : Fin s → OAI.Analysis.PDE.Dirichlet.Q) (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), LE.le (Norm.norm (OAI.Analysis.Calculus.Quaternion.gradientMap e (WithLp.ofLp v))) (HMul.hMul (Norm.norm (OAI.Analysis.PDE.Dirichlet.gradientCoordinateCLM (n := n) e)) (Norm.norm v))
public abbrev _RestrCutB_t95 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (WithLp.ofLp (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.realMatrixAction (OAI.Analysis.PDE.Dirichlet.realRepresentation A)) x))) (Matrix.mulVec A (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (WithLp.ofLp x)))
public abbrev _RestrCutB_t96 : Prop := ∀ {n s : Nat} (e : Fin s → OAI.Analysis.PDE.Dirichlet.Q), LE.le (0 : Real) (OAI.Analysis.PDE.Dirichlet.hessianMapBound (n := n) e)
public abbrev _RestrCutB_t97 : Prop := ∀ {n s : Nat} (e : Fin s → OAI.Analysis.PDE.Dirichlet.Q) (H : Matrix (Prod (Fin n) (Fin s)) (Prod (Fin n) (Fin s)) Real), LE.le (Norm.norm (OAI.Analysis.Calculus.Quaternion.hessianMap e H)) (HMul.hMul (OAI.Analysis.PDE.Dirichlet.hessianMapBound (n := n) e) (Norm.norm H))
public abbrev _RestrCutB_t98 : Prop := ∀ {m s : Nat} (ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s → Real) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) {C : Real}, LE.le (0 : Real) C → (∀ (i j : Prod (Fin m) (Fin s)), LE.le (abs (OAI.Analysis.PDE.Dirichlet.realHessian ψ x i j)) C) → LE.le (Norm.norm (fderiv Real (fderiv Real ψ) x)) (HMul.hMul (HPow.hPow (Nat.cast (Fintype.card (Prod (Fin m) (Fin s)))) (2 : Nat)) C)
public abbrev _RestrCutB_t99 : Prop := ∀ {n : Nat} {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, ContDiffAt Real (2 : WithTop ENat) ψ x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) → ∀ {C : Real}, LE.le (0 : Real) C → (∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real ψ) x) v) v) (HMul.hMul C (HPow.hPow (Norm.norm v) (2 : Nat)))) → LE.le (Norm.norm (fderiv Real (fderiv Real ψ) x)) (HMul.hMul (HPow.hPow (Nat.cast (Fintype.card (Prod (Fin n) (Fin (4 : Nat))))) (2 : Nat)) (HMul.hMul (HAdd.hAdd (Nat.cast (Fintype.card (Prod (Fin n) (Fin (4 : Nat))))) (2 : Real)) C))
public abbrev _RestrCutB_t100 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] {Φ : Prod Real E → E} (t : Real), (Function.Bijective fun (x : E) => Φ (t, x)) → ∀ (v : E), (∀ (x : E), Eq (Φ (t, HAdd.hAdd x v)) (HAdd.hAdd (Φ (t, x)) v)) → ∀ (x : E), Eq (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t (HAdd.hAdd x v)) (HAdd.hAdd (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t x) v)
public abbrev _RestrCutB_t101 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] {Φ : Prod Real E → E} (t : Real), (Function.Bijective fun (x : E) => Φ (t, x)) → ∀ (r : E → Real), (∀ (x : E), Eq (r (Φ (t, x))) (r x)) → ∀ (x : E), Eq (r (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t x)) (r x)
public abbrev _RestrCutB_t102 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {Φ : Prod Real E → E} (t : Real), (Function.Bijective fun (x : E) => Φ (t, x)) → ∀ (v : E), (∀ (x : E), Eq (Φ (t, HAdd.hAdd x v)) (HAdd.hAdd (Φ (t, x)) v)) → ∀ (x : E), Eq (OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t, HAdd.hAdd x v)) (OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t, x))
public abbrev _RestrCutB_t103 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {Φ : Prod Real E → E}, (∀ (x : E), Eq (Φ ((0 : Real), x)) x) → ∀ (x : E), Eq (OAI.Analysis.PDE.Dirichlet.inverseHessian Φ ((0 : Real), x)) (0 : ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E E))
public abbrev _RestrCutB_t104 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {Φ : Prod Real E → E} (t : Real), (Function.Bijective fun (x : E) => Φ (t, x)) → ∀ (v : E), (∀ (x : E), Eq (Φ (t, HAdd.hAdd x v)) (HAdd.hAdd (Φ (t, x)) v)) → ∀ (x : E), Eq (OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t, HAdd.hAdd x v)) (OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t, x))
public abbrev _RestrCutB_t105 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {Φ : Prod Real E → E}, (∀ (x : E), Eq (Φ ((0 : Real), x)) x) → ∀ (x : E), Eq (OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ ((0 : Real), x)) (ContinuousLinearMap.id Real E)
public abbrev _RestrCutB_t106 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {J : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V} {r : E → Real}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ (g : J → E → F), (∀ (p : J), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g p)) → ∀ {α C M : Real}, LE.le (0 : Real) α → LE.le (0 : Real) C → LE.le (0 : Real) M → (∀ (p : J) (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (g p x)) M) → (∀ (p : J) (x : E), Membership.mem (Inter.inter (Metric.cthickening (1 : Real) (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) (Set.ofPred fun (z : E) => LE.le (r z) (0 : Real))) x → ∀ (y : E), Membership.mem (Inter.inter (Metric.cthickening (1 : Real) (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r)) (Set.ofPred fun (z : E) => LE.le (r z) (0 : Real))) y → LE.le (Norm.norm (HSub.hSub (g p x) (g p y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))) → ∀ (p : J) (x : E), LE.le (r x) (0 : Real) → ∀ (y : E), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (g p x) (g p y))) (HMul.hMul (HAdd.hAdd C (HMul.hMul (2 : Real) M)) (HPow.hPow (Dist.dist x y) α))
public abbrev _RestrCutB_t107 : Prop := ∀ {n : Nat} {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))}, IsOpen Ω → ∀ {u : Nat → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real} {H : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)} {F : Nat → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, (∀ (k : Nat), ContDiff Real (2 : WithTop ENat) (u k)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → Filter.Tendsto (fun (k : Nat) => u k x) Filter.atTop (nhds (v x))) → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (u k)) G Filter.atTop Ω → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (fderiv Real (u k))) H Filter.atTop Ω → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → Filter.Tendsto (fun (k : Nat) => F k x) Filter.atTop (nhds (g x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → LT.lt (0 : Real) (g x)) → (∀ (k : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x)) (F k x)) → (∀ (k : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x))) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → And (Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)) (g x)) (Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)))
public abbrev _RestrCutB_t108 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) (H : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))), Eq (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.logOperatorFunctional A) H) (HDiv.hDiv (OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (DFunLike.coe OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix H))) (OAI.LinearAlgebra.Moore.mooreDet n A))
public abbrev _RestrCutB_t109 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Ne v (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) → LT.lt (0 : Real) (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v)
public abbrev _RestrCutB_t110 : Prop := ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ (R m : Real), LT.lt (0 : Real) m → Exists fun (c : Real) => Exists fun (C : Real) => And (LT.lt (0 : Real) c) (And (LT.lt (0 : Real) C) (∀ (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), Membership.mem (OAI.Analysis.PDE.Dirichlet.boundedPositiveData n R m) A → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), And (LE.le (HMul.hMul c (HPow.hPow (Norm.norm v) (2 : Nat))) (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v)) (LE.le (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v) (HMul.hMul C (HPow.hPow (Norm.norm v) (2 : Nat))))))
public abbrev _RestrCutB_t111 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Dirichlet.logRealOperator A))
public abbrev _RestrCutB_t112 : Prop := ∀ {n : Nat} (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (OAI.Analysis.PDE.Elliptic.ellipticTrace (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => OAI.Analysis.PDE.Dirichlet.logRealOperator (A y)) f x) (HDiv.hDiv (OAI.Analysis.PDE.Dirichlet.mooreLinearization A f x) (OAI.LinearAlgebra.Moore.mooreDet n (A x)))
public abbrev _RestrCutB_t113 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) {c C : Real}, LE.le (0 : Real) c → LE.le (0 : Real) C → (∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), And (LE.le (HMul.hMul c (HPow.hPow (Norm.norm v) (2 : Nat))) (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v)) (LE.le (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v) (HMul.hMul C (HPow.hPow (Norm.norm v) (2 : Nat))))) → LE.le (Norm.norm (OAI.Analysis.PDE.Dirichlet.logRealOperator A)) C
public abbrev _RestrCutB_t114 : Prop := ∀ {n : Nat} (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.logRealOperator A) v)) (OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol A v)
public abbrev _RestrCutB_t115 : Prop := ∀ {n : Nat} {B₀ u F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) B₀ → ContDiff Real (3 : WithTop ENat) u → ∀ (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (R : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q), Eq (Matrix.conjTranspose R) (Neg.neg R) → ∀ {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, DifferentiableAt Real F x → Filter.EventuallyEq (nhds x) (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (u z)) y)) F → ∀ {κ L K : Real}, LT.lt (0 : Real) κ → LE.le (0 : Real) L → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (u z)) x)) → LE.le κ (OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (u z)) x) (1 : Matrix (Fin n) (Fin n) (Quaternion Real))) → LE.le (abs (OAI.Analysis.PDE.Dirichlet.affineDerivative F e (OAI.Analysis.PDE.Dirichlet.realMatrixAction (OAI.Analysis.PDE.Dirichlet.realRepresentation R)) x)) L → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HAdd.hAdd (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Dirichlet.affineDerivative B₀ e (OAI.Analysis.PDE.Dirichlet.realMatrixAction (OAI.Analysis.PDE.Dirichlet.realRepresentation R))) x) (HSMul.hSMul K (1 : Matrix (Fin n) (Fin n) (Quaternion Real))))) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HAdd.hAdd (HSMul.hSMul (-1 : Real) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Dirichlet.affineDerivative B₀ e (OAI.Analysis.PDE.Dirichlet.realMatrixAction (OAI.Analysis.PDE.Dirichlet.realRepresentation R))) x)) (HSMul.hSMul K (1 : Matrix (Fin n) (Fin n) (Quaternion Real))))) → LE.le (abs (OAI.Analysis.PDE.Dirichlet.mooreLinearization (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (u z)) (OAI.Analysis.PDE.Dirichlet.affineDerivative u e (OAI.Analysis.PDE.Dirichlet.realMatrixAction (OAI.Analysis.PDE.Dirichlet.realRepresentation R))) x)) (HMul.hMul (HAdd.hAdd (HDiv.hDiv L κ) K) (OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (u z)) x) (1 : Matrix (Fin n) (Fin n) (Quaternion Real))))
public abbrev _RestrCutB_t116 : Prop := ∀ {n : Nat} {ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (4 : WithTop ENat) ψ → ∀ {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))}, IsOpen Ω → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem Ω x → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) (F x)) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)}, Membership.mem Ω x → LE.le (HMul.hMul (F x) (deriv (deriv fun (t : Real) => Real.log (F (HAdd.hAdd x (HSMul.hSMul t v)))) (0 : Real))) (OAI.Analysis.PDE.Dirichlet.mooreLinearization (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative ψ v) v) x)
public abbrev _RestrCutB_t117 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real}, (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → ∀ {x : E}, Membership.mem (interior (Set.ofPred fun (y : E) => LE.le (r y) (0 : Real))) x → LT.lt (r x) (0 : Real)
public abbrev _RestrCutB_t118 : Prop := ∀ {m s : Nat} (i : Prod (Fin m) (Fin s)), Eq (Norm.norm (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (1 : Real)
public abbrev _RestrCutB_t119 : Prop := ∀ (n : Nat) (K L c F : Real), LT.lt (0 : Real) c → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (A : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) OAI.Analysis.PDE.Dirichlet.Q) (ν : Fin (HAdd.hAdd n (1 : Nat)) → OAI.Analysis.PDE.Dirichlet.Q) (a : Real), LE.le (Norm.norm A) K → LE.le (Norm.norm ν) L → Matrix.IsHermitian A → Eq (OAI.Analysis.PDE.Dirichlet.quaternionPairing ν ν) (1 : OAI.Analysis.PDE.Dirichlet.Q) → (∀ (z : Fin (HAdd.hAdd n (1 : Nat)) → OAI.Analysis.PDE.Dirichlet.Q), Eq (OAI.Analysis.PDE.Dirichlet.quaternionPairing ν z) (0 : OAI.Analysis.PDE.Dirichlet.Q) → LE.le (HMul.hMul c (QuaternionAlgebra.re (OAI.Analysis.PDE.Dirichlet.quaternionForm (1 : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)) z))) (QuaternionAlgebra.re (OAI.Analysis.PDE.Dirichlet.quaternionForm A z))) → LE.le (abs (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (HAdd.hAdd A (HSMul.hSMul a (OAI.Analysis.Calculus.Quaternion.outer ν))))) F → LE.le (abs a) C)
public abbrev _RestrCutB_t120 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (H : ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)) {ν v w : E}, Eq (Norm.norm ν) (1 : Real) → LE.le (Norm.norm v) (1 : Real) → LE.le (Norm.norm w) (1 : Real) → (∀ (x y : E), Eq (DFunLike.coe (DFunLike.coe H x) y) (DFunLike.coe (DFunLike.coe H y) x)) → ∀ {T M : Real}, LE.le (0 : Real) T → LE.le (0 : Real) M → (∀ (x y : E), Eq (Inner.inner Real ν x) (0 : Real) → Eq (Inner.inner Real ν y) (0 : Real) → LE.le (abs (DFunLike.coe (DFunLike.coe H x) y)) (HMul.hMul (HMul.hMul T (Norm.norm x)) (Norm.norm y))) → (∀ (x : E), Eq (Inner.inner Real ν x) (0 : Real) → LE.le (abs (DFunLike.coe (DFunLike.coe H ν) x)) (HMul.hMul M (Norm.norm x))) → LE.le (abs (HSub.hSub (DFunLike.coe (DFunLike.coe H v) w) (HMul.hMul (HMul.hMul (DFunLike.coe (DFunLike.coe H ν) ν) (Inner.inner Real ν v)) (Inner.inner Real ν w)))) (HAdd.hAdd (HMul.hMul (4 : Real) T) (HMul.hMul (4 : Real) M))
public abbrev _RestrCutB_t121 : Prop := ∀ {n s : Nat} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Real}, ContDiff Real (2 : WithTop ENat) f → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (DFunLike.coe OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix (fderiv Real (gradient f) x)) (OAI.Analysis.PDE.Dirichlet.realHessian f x)
public abbrev _RestrCutB_t122 : Prop := ∀ {n s : Nat} (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s), Eq (DFunLike.coe OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) v) v)) fun (i j : Prod (Fin n) (Fin s)) => HMul.hMul (WithLp.ofLp v i) (WithLp.ofLp v j)
public abbrev _RestrCutB_t123 : Prop := ∀ {m s : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s)} {hΩK : LE.le Ω K} {α : Real} {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) (Prod P V)} {b : Module.Basis ι Real P} (hΩ : IsOpen Ω) (hKΩ : LE.le K (closure Ω)) (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) => Membership.mem Ω x) (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m s) => Membership.mem K x) (hα : LE.le (0 : Real) α) (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α) (hv : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v))) (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (L : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)), Eq (fderiv Real (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u) (ContinuousLinearEquiv.toContinuousLinearMap L) → ∀ {U : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)}, Membership.mem (nhds u) U → Membership.mem (nhds (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv u)) (Set.image (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) U)
public abbrev _RestrCutB_t124 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {P : Type 0} {V : Type 0} {ι : Type 0} [inst_5 : NormedAddCommGroup P] [inst_6 : NormedSpace Real P] [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ (f : E → F), ContDiff Real (1 : WithTop ENat) f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (∀ (x : E), LE.le (r x) (0 : Real) → LE.le (Norm.norm (f x)) C) (∀ (x : E), LE.le (r x) (0 : Real) → ∀ (y : E), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))))
public abbrev _RestrCutB_t125 : Prop := ∀ {n : Nat} {r ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (1 : WithTop ENat) r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ContDiff Real (2 : WithTop ENat) ψ → Continuous F → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LT.lt (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) (F x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))
public abbrev _RestrCutB_t126 : Prop := ∀ {n : Nat} {r ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (1 : WithTop ENat) r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ContDiff Real (2 : WithTop ENat) ψ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))
public abbrev _RestrCutB_t127 : Prop := ∀ {n : Nat} (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (QuaternionAlgebra.re (OAI.Analysis.PDE.Dirichlet.quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (WithLp.ofLp x)) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (WithLp.ofLp y)))) (Inner.inner Real x y)
public abbrev _RestrCutB_t128 : Prop := ∀ {n : Nat} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (OAI.Analysis.PDE.Dirichlet.quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (WithLp.ofLp x)) (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (WithLp.ofLp x))) (HSMul.hSMul (HPow.hPow (Norm.norm x) (2 : Nat)) (1 : OAI.Analysis.PDE.Dirichlet.Q))
public abbrev _RestrCutB_t129 : Prop := ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))}, IsCompact K → ∀ {ψ r F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (4 : WithTop ENat) ψ → ContDiff Real (2 : WithTop ENat) r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) (F x)) → ∀ {m M r₀ L B : Real}, LT.lt (0 : Real) m → LE.le (0 : Real) M → LT.lt (0 : Real) r₀ → LE.le (0 : Real) L → LE.le (0 : Real) B → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → And (LE.le m (F x)) (LE.le (F x) M)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) (Quaternion Real)))))) → (∀ (v x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → LE.le (HMul.hMul (Neg.neg L) (HPow.hPow (Norm.norm v) (2 : Nat))) (deriv (deriv fun (t : Real) => Real.log (F (HAdd.hAdd x (HSMul.hSMul t v)))) (0 : Real))) → (∀ (v x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Not (Membership.mem (interior K) x) → LE.le (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative ψ v) v x) (HMul.hMul B (HPow.hPow (Norm.norm v) (2 : Nat)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → Not (Membership.mem (interior K) x) → Eq (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem K x → LE.le (r x) (0 : Real)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior K) x → LE.le (Norm.norm (fderiv Real (fderiv Real ψ) x)) (HMul.hMul (HPow.hPow (Nat.cast (Fintype.card (Prod (Fin n) (Fin (4 : Nat))))) (2 : Nat)) (HMul.hMul (HAdd.hAdd (Nat.cast (Fintype.card (Prod (Fin n) (Fin (4 : Nat))))) (2 : Real)) (HSub.hSub B (HMul.hMul (HDiv.hDiv (HMul.hMul L M) (HMul.hMul r₀ (HDiv.hDiv m (HMul.hMul (2 : Real) (HAdd.hAdd (HPow.hPow M (2 : Nat)) (1 : Real)))))) (r x)))))
public abbrev _RestrCutB_t130 : Prop := ∀ {ι : Type 0} [inst : Fintype ι] [inst_1 : DecidableEq ι] {B : Matrix ι ι Real}, Eq (Matrix.transpose B) (Neg.neg B) → ∀ (x y : EuclideanSpace Real ι), Eq (Inner.inner Real x (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.realMatrixAction B) y)) (Neg.neg (Inner.inner Real (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.realMatrixAction B) x) y))
public abbrev _RestrCutB_t131 : Prop := ∀ {n : Nat} {A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q}, Eq (Matrix.conjTranspose A) (Neg.neg A) → Eq (Matrix.transpose (OAI.Analysis.PDE.Dirichlet.realRepresentation A)) (Neg.neg (OAI.Analysis.PDE.Dirichlet.realRepresentation A))
public abbrev _RestrCutB_t132 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {ν : E}, Eq (Norm.norm ν) (1 : Real) → ∀ (v : E), Eq (Inner.inner Real ν (OAI.Analysis.PDE.Dirichlet.realTangentProjection ν v)) (0 : Real)
public abbrev _RestrCutB_t133 : Prop := ∀ {E : Type 0} {Y : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace Real Y] {Ω : Set E}, IsOpen Ω → ∀ {u : Nat → E → Y} {v : E → Y} {G : E → ContinuousLinearMap (RingHom.id Real) E Y} {H : E → ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Y)}, (∀ (k : Nat), ContDiff Real (2 : WithTop ENat) (u k)) → (∀ (x : E), Membership.mem Ω x → Filter.Tendsto (fun (k : Nat) => u k x) Filter.atTop (nhds (v x))) → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (u k)) G Filter.atTop Ω → TendstoLocallyUniformlyOn (fun (k : Nat) => fderiv Real (fderiv Real (u k))) H Filter.atTop Ω → ∀ (x : E), Membership.mem Ω x → And (Eq (fderiv Real v x) (G x)) (Eq (fderiv Real (fderiv Real v) x) (H x))
public abbrev _RestrCutB_t134 : Prop := ∀ {m : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] (e : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (Prod P V)) (b : Module.Basis ι Real P) (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.PDE.Schauder.smoothData φ f)
public abbrev _RestrCutB_t135 : Prop := ∀ {m : Nat} (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ∀ {H α : Real}, LE.le (0 : Real) H → LT.lt (0 : Real) α → (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f x) (f y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → TendstoUniformly (fun (j : Nat) => OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m j) f) f Filter.atTop
public abbrev _RestrCutB_t136 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real) {B : Real}, (∀ (x : EuclideanSpace Real (Fin m)), LE.le (abs (f x)) B) → ∀ (x : EuclideanSpace Real (Fin m)), LE.le (abs (OAI.Analysis.PDE.Schauder.smoothData φ f x)) B
public abbrev _RestrCutB_t137 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] (f : E → F), ContDiff Real (1 : WithTop ENat) f → ∀ {K : Set E}, IsCompact K → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (And (∀ (x : E), Membership.mem K x → LE.le (Norm.norm (f x)) C) (∀ (x : E), Membership.mem K x → ∀ (y : E), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul C (HPow.hPow (Dist.dist x y) α))))
public abbrev _RestrCutB_t138 : Prop := ∀ {X : Type 0} [inst : TopologicalSpace X] {r : X → Real}, Continuous r → ∀ {x : X}, LE.le (r x) (0 : Real) → Not (Membership.mem (interior (Set.ofPred fun (y : X) => LE.le (r y) (0 : Real))) x) → Eq (r x) (0 : Real)
public abbrev _RestrCutB_t139 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real}, ContDiff Real (1 : WithTop ENat) r → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → LE.le (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) (closure (interior (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))))
public abbrev _RestrCutB_t140 : Prop := ∀ {n : Nat}, LE.le (1 : Nat) n → ∀ {r B₀ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (2 : WithTop ENat) r → ContDiff Real (3 : WithTop ENat) B₀ → ContDiff Real (1 : WithTop ENat) F → IsCompact (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F x)) → ∀ {b B r₀ : Real}, LE.le (0 : Real) b → LE.le b B → LT.lt (0 : Real) r₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q))))) → Exists fun (G : Real) => And (LT.lt (0 : Real) G) (∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Eq (u x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → And (LE.le (HMul.hMul B (r x)) (u x)) (LE.le (u x) (HMul.hMul b (r x)))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (interior (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) x → Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (u y)) x)) (F x)) → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real u x)) G)
public abbrev _RestrCutB_t141 : Prop := ∀ {E : Type 0} {Y : Type 0} [inst : UniformSpace Y] [inst_1 : Zero Y] {K : Set E} {u : Nat → E → Y} {v : Set.Elem K → Y}, TendstoUniformly (fun (k : Nat) (x : Set.Elem K) => u k (Subtype.val x)) v Filter.atTop → TendstoUniformlyOn u (OAI.Analysis.PDE.Dirichlet.zeroExtend v) Filter.atTop K
public abbrev _RestrCutB_t142 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {L eps : Real}, LE.le (0 : Real) L → LT.lt (0 : Real) eps → Exists fun (bs : Finset (OrthonormalBasis (Fin (Module.finrank Real E)) Real E)) => ∀ (A : ContinuousLinearMap (RingHom.id Real) E E), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap A) → (∀ (x : E), LE.le (0 : Real) (Inner.inner Real x (DFunLike.coe A x))) → (∀ (x : E), LE.le (Inner.inner Real x (DFunLike.coe A x)) (HMul.hMul L (HPow.hPow (Norm.norm x) (2 : Nat)))) → Exists fun (b : OrthonormalBasis (Fin (Module.finrank Real E)) Real E) => And (Membership.mem bs b) (Membership.mem (OAI.Analysis.PDE.Elliptic.frameNeighborhood b eps) A)
public abbrev _RestrCutB_t143 : Prop := ∀ {I : Type 0} [inst : Fintype I] [inst_1 : DecidableEq I] {a : I → I → Real} {lam eps : Real}, (∀ (i : I), LE.le lam (a i i)) → (∀ (i j : I), LE.le (abs (OAI.Analysis.PDE.Elliptic.offDiagonal a i j)) (HDiv.hDiv eps (2 : Real))) → LE.le (HMul.hMul eps (Nat.cast (Fintype.card I))) (HDiv.hDiv lam (2 : Real)) → And (∀ (i : I), LE.le (HDiv.hDiv lam (2 : Real)) (HSub.hSub (a i i) (HMul.hMul eps (Nat.cast (Fintype.card I))))) (∀ (i j : I), And (LE.le (HDiv.hDiv eps (8 : Real)) (HDiv.hDiv (HAdd.hAdd eps (OAI.Analysis.PDE.Elliptic.offDiagonal a i j)) (4 : Real))) (LE.le (HDiv.hDiv eps (8 : Real)) (HDiv.hDiv (HSub.hSub eps (OAI.Analysis.PDE.Elliptic.offDiagonal a i j)) (4 : Real))))
public abbrev _RestrCutB_t144 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {I : Type 0} [inst_2 : Fintype I] [inst_3 : DecidableEq I] (b : OrthonormalBasis I Real E) (a : I → I → Real), (∀ (i j : I), Eq (a i j) (a j i)) → ∀ (eps : Real), Eq (HAdd.hAdd (Finset.sum Finset.univ fun (j : I) => HSMul.hSMul (HSub.hSub (a j j) (HMul.hMul eps (Nat.cast (Fintype.card I)))) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (DFunLike.coe b j)) (DFunLike.coe b j))) (Finset.sum Finset.univ fun (j : I) => Finset.sum Finset.univ fun (i : I) => HAdd.hAdd (HSMul.hSMul (HDiv.hDiv (HAdd.hAdd eps (OAI.Analysis.PDE.Elliptic.offDiagonal a i j)) (4 : Real)) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (HAdd.hAdd (DFunLike.coe b i) (DFunLike.coe b j))) (HAdd.hAdd (DFunLike.coe b i) (DFunLike.coe b j)))) (HSMul.hSMul (HDiv.hDiv (HSub.hSub eps (OAI.Analysis.PDE.Elliptic.offDiagonal a i j)) (4 : Real)) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (HSub.hSub (DFunLike.coe b i) (DFunLike.coe b j))) (HSub.hSub (DFunLike.coe b i) (DFunLike.coe b j)))))) (Finset.sum Finset.univ fun (j : I) => Finset.sum Finset.univ fun (i : I) => HSMul.hSMul (a i j) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) (DFunLike.coe b i)) (DFunLike.coe b j)))
public abbrev _RestrCutB_t145 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {I : Type 0} [inst_2 : Fintype I] (b : OrthonormalBasis I Real E) (L : LinearMap (RingHom.id Real) (ContinuousLinearMap (RingHom.id Real) E E) Real), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap (OAI.Analysis.PDE.Elliptic.symmetricTraceDual b L))
public abbrev _RestrCutB_t146 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {I : Type 0} [inst_3 : Fintype I] (b : OrthonormalBasis I Real E) (L : LinearMap (RingHom.id Real) (ContinuousLinearMap (RingHom.id Real) E E) Real) (H : ContinuousLinearMap (RingHom.id Real) E E), LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap H) → Eq (DFunLike.coe (OAI.Analysis.PDE.Elliptic.traceRight H) (OAI.Analysis.PDE.Elliptic.symmetricTraceDual b L)) (DFunLike.coe L H)
public abbrev _RestrCutB_t147 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {I : Type 0} [inst_3 : Fintype I] (b : OrthonormalBasis I Real E) (L : LinearMap (RingHom.id Real) (ContinuousLinearMap (RingHom.id Real) E E) Real) (v : E), Eq (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Elliptic.symmetricTraceDual b L) v)) (DFunLike.coe L (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) v) v))
public abbrev _RestrCutB_t148 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (H : ContinuousLinearMap (RingHom.id Real) E E) (u v : E), Eq (DFunLike.coe (OAI.Analysis.PDE.Elliptic.traceRight H) (DFunLike.coe (DFunLike.coe (InnerProductSpace.rankOne Real) u) v)) (Inner.inner Real v (DFunLike.coe H u))
public abbrev _RestrCutB_t149 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.DeformationFields.background self) U
public abbrev _RestrCutB_t150 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f) (t : Real), Membership.mem U t → ∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.DeformationFields.background self t)) x) (fderiv Real (fderiv Real B₀) (Φ (t, Subtype.val x)))
public abbrev _RestrCutB_t151 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.DeformationFields.curvature self) U
public abbrev _RestrCutB_t152 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f) (t : Real), Membership.mem U t → ∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.DeformationFields.curvature self t)) x) (OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t, Subtype.val x))
public abbrev _RestrCutB_t153 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.DeformationFields.jacobian self) U
public abbrev _RestrCutB_t154 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f) (t : Real), Membership.mem U t → ∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.DeformationFields.jacobian self t)) x) (OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t, Subtype.val x))
public abbrev _RestrCutB_t155 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.DeformationFields.source self) U
public abbrev _RestrCutB_t156 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {r : E → Real} {α : Real} {U : Set Real} {Φ : Prod Real E → E} {B₀ f : E → Real} (self : OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f) (t : Real), Membership.mem U t → ∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.DeformationFields.source self t)) x) (f (Φ (t, Subtype.val x)))
public abbrev _RestrCutB_t157 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (z : Z), Membership.mem U z → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.background self z)))
public abbrev _RestrCutB_t158 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.ParameterJetFields.background self) U
public abbrev _RestrCutB_t159 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (z : Z), Membership.mem U z → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.curvature self z)))
public abbrev _RestrCutB_t160 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.ParameterJetFields.curvature self) U
public abbrev _RestrCutB_t161 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (z : Z), Membership.mem U z → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.jacobian self z)))
public abbrev _RestrCutB_t162 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.ParameterJetFields.jacobian self) U
public abbrev _RestrCutB_t163 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (z : Z), Membership.mem U z → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.ParameterJetFields.source self z)))
public abbrev _RestrCutB_t164 : Prop := ∀ {Z : Type} {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace Real Z] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace Real E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] {r : E → Real} {α : Real} {U : Set Z} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} (self : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b), ContDiffOn Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.ParameterJetFields.source self) U
public abbrev _RestrCutB_t165 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Ψ : E → E}, Continuous r → ContDiff Real (2 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) Ψ → (∀ (x : E), Eq (r (Ψ x)) (r x)) → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffOn Real (2 : WithTop ENat) (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v) (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real))
public abbrev _RestrCutB_t166 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Ψ : E → E}, Continuous r → ContDiff Real (2 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) Ψ → Set.MapsTo Ψ (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffOn Real (2 : WithTop ENat) (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v) (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real))
public abbrev _RestrCutB_t167 : Prop := ∀ {m : Nat}, LE.le (1 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real) {k : ENat}, ContDiff Real (WithTop.some k) f → HasCompactSupport f → ContDiff Real (WithTop.some k) (OAI.Analysis.PDE.Schauder.newtonianPotential f)
public abbrev _RestrCutB_t168 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {f : Prod Real E → F} {U : Set Real}, ContDiffOn Real (WithTop.some Top.top) f (Set.ofPred fun (p : Prod Real E) => Membership.mem U (Prod.fst p)) → ∀ {t : Real}, Membership.mem U t → ContDiff Real (WithTop.some Top.top) fun (x : E) => f (t, x)
public abbrev _RestrCutB_t169 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real), ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r)
public abbrev _RestrCutB_t170 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ContDiff Real (WithTop.some Top.top) (OAI.Analysis.PDE.Schauder.smoothData φ f)
public abbrev _RestrCutB_t171 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Ψ : E → E}, Continuous B₀ → Continuous Ψ → (∀ (x : E), Eq (r (Ψ x)) (r x)) → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContinuousOn (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))
public abbrev _RestrCutB_t172 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Ψ : E → E}, Continuous B₀ → Continuous Ψ → Set.MapsTo Ψ (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real)) → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContinuousOn (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))
public abbrev _RestrCutB_t173 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real)) (i j : Fin m), LE.le (abs (DFunLike.coe (DFunLike.coe A (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real)))) (Norm.norm A)
public abbrev _RestrCutB_t174 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real)) (v w : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (DFunLike.coe A v) w) (Finset.sum Finset.univ fun (i : Fin m) => Finset.sum Finset.univ fun (j : Fin m) => HMul.hMul (HMul.hMul (WithLp.ofLp v i) (WithLp.ofLp w j)) (DFunLike.coe (DFunLike.coe A (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real))))
public abbrev _RestrCutB_t175 : Prop := ∀ {m : Nat} (A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) Real)), LE.le (Norm.norm A) (Finset.sum Finset.univ fun (i : Fin m) => Finset.sum Finset.univ fun (j : Fin m) => abs (DFunLike.coe (DFunLike.coe A (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real))))
public abbrev _RestrCutB_t176 : Prop := ∀ {Z E P V ι : Type 0} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] (e : E ≃L[ℝ] P × V) (b : Module.Basis ι ℝ P) {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U) (J : Z × E → E →L[ℝ] E) (T : Z × E → E →L[ℝ] E →L[ℝ] E) (B : Z × E → E →L[ℝ] E →L[ℝ] ℝ) (f : Z × E → ℝ) (hJ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J {p | p.1 ∈ U}) (hT : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T {p | p.1 ∈ U}) (hB : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B {p | p.1 ∈ U}) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f {p | p.1 ∈ U}) (hpJ : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x))) (hpT : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => T (z,x))) (hpB : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => B (z,x))) (hpf : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))), ∃ C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b, (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = J (z,x)) ∧ (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = T (z,x)) ∧ (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = B (z,x)) ∧ (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = f (z,x))
public abbrev _RestrCutB_t177 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] (g : E → ContinuousLinearMap (RingHom.id Real) E F) (x v w : E), DifferentiableAt Real g x → Eq (DFunLike.coe (fderiv Real (fun (y : E) => DFunLike.coe (g y) v) x) w) (DFunLike.coe (DFunLike.coe (fderiv Real g x) w) v)
public abbrev _RestrCutB_t178 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] {r : Real}, LT.lt (0 : Real) r → HasCompactSupport (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r)
public abbrev _RestrCutB_t179 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), HasCompactSupport f → HasCompactSupport (OAI.Analysis.PDE.Schauder.smoothData φ f)
public abbrev _RestrCutB_t180 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] {α : Real} {r : E → Real} (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → ∀ (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) F α) (f : E → F), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → (∀ (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x) (f (Subtype.val x))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T))
public abbrev _RestrCutB_t181 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] {α : Real} {r : E → Real} (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → ∀ (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) F α), (∀ (x y : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) (l : Subtype fun (x : P) => Membership.mem (Submodule.span Int (Set.range (DFunLike.coe b))) x), Eq (Subtype.val y) (DFunLike.coe (ContinuousLinearEquiv.symm e) (HAdd.hAdd (Prod.fst (DFunLike.coe e (Subtype.val x))) (Subtype.val l), Prod.snd (DFunLike.coe e (Subtype.val x)))) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) y) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T))
public abbrev _RestrCutB_t182 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] {α : Real} {r : E → Real} (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) F α), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)) → ∀ (x y : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))) (l : Subtype fun (x : P) => Membership.mem (Submodule.span Int (Set.range (DFunLike.coe b))) x), Eq (Subtype.val y) (DFunLike.coe (ContinuousLinearEquiv.symm e) (HAdd.hAdd (Prod.fst (DFunLike.coe e (Subtype.val x))) (Subtype.val l), Prod.snd (DFunLike.coe e (Subtype.val x)))) → Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) y) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x)
public abbrev _RestrCutB_t183 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ], LE.le (1 : Nat) (Module.finrank Real E) → ∀ {α : Real}, LT.lt (0 : Real) α → ∀ (R : Real), MeasureTheory.IntegrableOn (fun (y : E) => HPow.hPow (Norm.norm y) (HSub.hSub α (Nat.cast (Module.finrank Real E)))) (Metric.ball (0 : E) R) μ
public abbrev _RestrCutB_t184 : Prop := ∀ {m : Nat} (K f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) K → ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (v w : EuclideanSpace Real (Fin m)), Eq (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (K y) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) y) v) w)) (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real K) y) w) v) (f y))
public abbrev _RestrCutB_t185 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [FiniteDimensional Real E] [inst_3 : MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ] (α : Real) {R : Real}, LT.lt (0 : Real) R → Eq (MeasureTheory.integral (MeasureTheory.Measure.restrict μ (Metric.ball (0 : E) R)) fun (y : E) => HPow.hPow (Norm.norm y) (HSub.hSub α (Nat.cast (Module.finrank Real E)))) (HMul.hMul (HPow.hPow R α) (OAI.Analysis.PDE.Schauder.rieszBallMass μ α))
public abbrev _RestrCutB_t186 : Prop := ∀ {m : Nat} (f : EuclideanSpace Real (Fin m) → Real) (x : EuclideanSpace Real (Fin m)), Eq (Laplacian.laplacian f x) (Finset.sum Finset.univ fun (i : Fin m) => DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) x) (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single i (1 : Real)))
public abbrev _RestrCutB_t187 : Prop := ∀ {m : Nat}, LE.le (2 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (x : EuclideanSpace Real (Fin m)), Eq (Laplacian.laplacian (OAI.Analysis.PDE.Schauder.newtonianPotential f) x) (HMul.hMul (HMul.hMul (HMul.hMul (Nat.cast m) (MeasureTheory.Measure.real MeasureTheory.MeasureSpace.volume (Metric.ball (0 : EuclideanSpace Real (Fin m)) (1 : Real)))) (HSub.hSub (2 : Real) (Nat.cast m))) (f x))
public abbrev _RestrCutB_t188 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {F : Type 0} (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis I Real P) {g : E → F}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g → ∀ (φ : E → E), (∀ (l : Subtype fun (x : P) => Membership.mem (Submodule.span Int (Set.range (DFunLike.coe b))) x) (x : E), Eq (φ (HAdd.hAdd x (DFunLike.coe (ContinuousLinearEquiv.symm e) (Subtype.val l, (0 : V))))) (HAdd.hAdd (φ x) (DFunLike.coe (ContinuousLinearEquiv.symm e) (Subtype.val l, (0 : V))))) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (Function.comp g φ)
public abbrev _RestrCutB_t189 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Ψ : E → E}, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B₀ → (∀ (l : Subtype fun (x : P) => Membership.mem (Submodule.span Int (Set.range (DFunLike.coe b))) x) (x : E), Eq (Ψ (HAdd.hAdd x (DFunLike.coe (ContinuousLinearEquiv.symm e) (Subtype.val l, (0 : V))))) (HAdd.hAdd (Ψ x) (DFunLike.coe (ContinuousLinearEquiv.symm e) (Subtype.val l, (0 : V))))) → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v)
public abbrev _RestrCutB_t190 : Prop := ∀ {m : Nat}, LE.le (1 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real) (x v w : EuclideanSpace Real (Fin m)) {r H α : Real}, LT.lt (0 : Real) r → LE.le (0 : Real) H → LT.lt (0 : Real) α → (∀ (y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f (HSub.hSub x y)) (f x))) (HMul.hMul H (HPow.hPow (Norm.norm y) α))) → LE.le (abs (OAI.Analysis.PDE.Schauder.nearSingularPart f v w r x)) (HMul.hMul (HMul.hMul (HMul.hMul (HMul.hMul (HMul.hMul H (OAI.Analysis.PDE.Schauder.newtonianSizeConstant m)) (OAI.Analysis.PDE.Schauder.rieszBallMass (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))) α)) (HPow.hPow (HMul.hMul (3 : Real) r) α)) (Norm.norm v)) (Norm.norm w))
public abbrev _RestrCutB_t191 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (m : Nat) {y : E}, Ne y (0 : E) → ∀ (v w : E), LE.le (abs (DFunLike.coe (DFunLike.coe (OAI.Analysis.PDE.Schauder.newtonianSecond m y) v) w)) (HMul.hMul (HMul.hMul (HMul.hMul (OAI.Analysis.PDE.Schauder.newtonianSizeConstant m) (HPow.hPow (Norm.norm y) (Neg.neg ((m : Real))))) (Norm.norm v)) (Norm.norm w))
public abbrev _RestrCutB_t192 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] (m : Nat) (x : E), Eq (OAI.Analysis.PDE.Schauder.newtonianKernel m x) (HPow.hPow (Norm.norm x) (HSub.hSub (2 : Real) (Nat.cast m)))
public abbrev _RestrCutB_t193 : Prop := ∀ {m : Nat}, LE.le (2 : Nat) m → ∀ {α : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (H : Real), LE.le (0 : Real) H → (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f x) (f y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x z : EuclideanSpace Real (Fin m)), LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.newtonianPotential f)) z) (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.newtonianPotential f)) x))) (HMul.hMul (HMul.hMul C H) (HPow.hPow (Norm.norm (HSub.hSub z x)) α)))
public abbrev _RestrCutB_t194 : Prop := ∀ {m : Nat}, LE.le (2 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (x : EuclideanSpace Real (Fin m)) (i j : Fin m) {r : Real}, LT.lt (0 : Real) r → Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.newtonianPotential f)) x) (EuclideanSpace.single i (1 : Real))) (EuclideanSpace.single j (1 : Real))) (HAdd.hAdd (HAdd.hAdd (OAI.Analysis.PDE.Schauder.nearSingularPart f (EuclideanSpace.single i (1 : Real)) (EuclideanSpace.single j (1 : Real)) r x) (OAI.Analysis.PDE.Schauder.scalarConvolution (OAI.Analysis.PDE.Schauder.truncatedNewtonianEntry m (EuclideanSpace.single i (1 : Real)) (EuclideanSpace.single j (1 : Real)) r) f x)) (HMul.hMul (f x) (ite (Eq i j) (HMul.hMul (MeasureTheory.Measure.real MeasureTheory.MeasureSpace.volume (Metric.ball (0 : EuclideanSpace Real (Fin m)) (1 : Real))) (HSub.hSub (2 : Real) (Nat.cast m))) (0 : Real))))
public abbrev _RestrCutB_t195 : Prop := ∀ {m : Nat}, LE.le (1 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real), Continuous f → HasCompactSupport f → ∀ (x : EuclideanSpace Real (Fin m)), MeasureTheory.Integrable (fun (y : EuclideanSpace Real (Fin m)) => HMul.hMul (OAI.Analysis.PDE.Schauder.newtonianKernel m y) (f (HSub.hSub x y))) MeasureTheory.MeasureSpace.volume
public abbrev _RestrCutB_t196 : Prop := ∀ (m : Nat), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.newtonianSizeConstant m)
public abbrev _RestrCutB_t197 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [ProperSpace E] [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace Real P] [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace Real V] [Fintype I] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis I Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, Continuous r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → ∀ {U : Set Real}, IsOpen U → ∀ (Φ : Prod Real E → E), ContDiff Real (WithTop.some Top.top) Φ → ContDiffOn Real (WithTop.some Top.top) (fun (p : Prod Real E) => OAI.Analysis.PDE.Dirichlet.inverseFamily Φ (Prod.fst p) (Prod.snd p)) (Set.ofPred fun (p : Prod Real E) => Membership.mem U (Prod.fst p)) → (∀ (t : Real), Membership.mem U t → Function.Bijective fun (x : E) => Φ (t, x)) → (∀ (t : Real), Membership.mem U t → ∀ (l : Subtype fun (x : P) => Membership.mem (Submodule.span Int (Set.range (DFunLike.coe b))) x) (x : E), Eq (Φ (t, HAdd.hAdd x (DFunLike.coe (ContinuousLinearEquiv.symm e) (Subtype.val l, (0 : V))))) (HAdd.hAdd (Φ (t, x)) (DFunLike.coe (ContinuousLinearEquiv.symm e) (Subtype.val l, (0 : V))))) → ∀ (B₀ f : E → Real), ContDiff Real (WithTop.some Top.top) B₀ → ContDiff Real (WithTop.some Top.top) f → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fderiv Real (fderiv Real B₀)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f → Nonempty (OAI.Analysis.PDE.Schauder.DeformationFields r α U Φ B₀ f)
public abbrev _RestrCutB_t198 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Ψ : E → E}, (∀ (x : E), Eq (r (Ψ x)) (r x)) → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) {x : E}, Eq (r x) (0 : Real) → Eq (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v x) (B₀ x)
public abbrev _RestrCutB_t199 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Ψ : E → E}, Set.MapsTo Ψ (Set.ofPred fun (x : E) => Eq (r x) (0 : Real)) (Set.ofPred fun (x : E) => Eq (r x) (0 : Real)) → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) {x : E}, Eq (r x) (0 : Real) → Eq (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v x) (B₀ x)
public abbrev _RestrCutB_t200 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {r : E → Real} {α : Real} {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P} {B₀ : E → Real} {Φ Ψ : E → E}, Function.LeftInverse Ψ Φ → ∀ (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (HSub.hSub (OAI.Analysis.PDE.Schauder.physicalPushback B₀ Ψ v (Φ (Subtype.val x))) (B₀ (Φ (Subtype.val x)))) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Subtype.val v)) x)
public abbrev _RestrCutB_t201 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real) (y : E), LE.le (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) (1 : Real)
public abbrev _RestrCutB_t202 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (r : Real) (y : E), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y)
public abbrev _RestrCutB_t203 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {r : Real}, LT.lt (0 : Real) r → ∀ {y : E}, LE.le (Norm.norm y) r → Eq (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) (1 : Real)
public abbrev _RestrCutB_t204 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {r : Real}, LT.lt (0 : Real) r → ∀ {y : E}, LE.le (HMul.hMul (2 : Real) r) (Norm.norm y) → Eq (OAI.Analysis.PDE.Schauder.radialCutoff (E := E) r y) (0 : Real)
public abbrev _RestrCutB_t205 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : MeasurableSpace E] (μ : MeasureTheory.Measure E) (α : Real), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.rieszBallMass μ α)
public abbrev _RestrCutB_t206 : Prop := ∀ {m : Nat}, LE.le (1 : Nat) m → ∀ (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (x v w : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.newtonianPotential f)) x) v) w) (OAI.Analysis.PDE.Schauder.newtonianPotential (fun (y : EuclideanSpace Real (Fin m)) => DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) y) v) w) x)
public abbrev _RestrCutB_t207 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (f : E → Real), ContDiff Real (2 : WithTop ENat) f → ∀ (x y v w : E), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real fun (z : E) => f (HSub.hSub x z)) y) v) w) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) (HSub.hSub x y)) v) w)
public abbrev _RestrCutB_t208 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (x v w : EuclideanSpace Real (Fin m)), Eq (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.smoothData φ f)) x) v) w) (OAI.Analysis.PDE.Schauder.smoothData φ (fun (y : EuclideanSpace Real (Fin m)) => DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) y) v) w) x)
public abbrev _RestrCutB_t209 : Prop := ∀ {m : Nat} (f : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) f → HasCompactSupport f → ∀ (x v w : EuclideanSpace Real (Fin m)), Filter.Tendsto (fun (k : Nat) => DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m k) f)) x) v) w) Filter.atTop (nhds (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) x) v) w))
public abbrev _RestrCutB_t210 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ∀ {H α : Real}, LE.le (0 : Real) H → LE.le (0 : Real) α → (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f x) (f y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (OAI.Analysis.PDE.Schauder.smoothData φ f x) (f x))) (HMul.hMul H (HPow.hPow (ContDiffBump.rOut φ) α))
public abbrev _RestrCutB_t211 : Prop := ∀ {m : Nat} (φ : ContDiffBump (0 : EuclideanSpace Real (Fin m))) (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ∀ {H α : Real}, (∀ (x y : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (f x) (f y))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → ∀ (x z : EuclideanSpace Real (Fin m)), LE.le (abs (HSub.hSub (OAI.Analysis.PDE.Schauder.smoothData φ f x) (OAI.Analysis.PDE.Schauder.smoothData φ f z))) (HMul.hMul H (HPow.hPow (Norm.norm (HSub.hSub x z)) α))
public abbrev _RestrCutB_t212 : Prop := ∀ {m : Nat} (f : EuclideanSpace Real (Fin m) → Real), Continuous f → ∀ (x : EuclideanSpace Real (Fin m)), Filter.Tendsto (fun (k : Nat) => OAI.Analysis.PDE.Schauder.smoothData (OAI.Analysis.PDE.Schauder.standardMollifier m k) f x) Filter.atTop (nhds (f x))
public abbrev _RestrCutB_t213 : Prop := ∀ (m : Nat), Filter.Tendsto (fun (k : Nat) => ContDiffBump.rOut (OAI.Analysis.PDE.Schauder.standardMollifier m k)) Filter.atTop (nhds (0 : Real))
public abbrev _RestrCutB_t214 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (m : Nat) (v w : E) {r : Real}, LT.lt (0 : Real) r → ∀ {y : E}, LE.le (Norm.norm y) r → Eq (OAI.Analysis.PDE.Schauder.truncatedNewtonianEntry m v w r y) (0 : Real)
public abbrev _RestrCutB_t215 : Prop := ∀ {n : Nat} (A D : Matrix (Fin n) (Fin n) (Quaternion Real)) (a b : Real), Matrix.IsHermitian D → (∀ (t : Real), Membership.mem (Set.Icc a b) t → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (HAdd.hAdd A (HSMul.hSMul t D)))) → ConcaveOn Real (Set.Icc a b) fun (t : Real) => Real.log (OAI.LinearAlgebra.Moore.mooreDet n (HAdd.hAdd A (HSMul.hSMul t D)))
public abbrev _RestrCutB_t216 : Prop := ∀ (n : Nat), Convex Real (Set.ofPred fun (A : Matrix (Fin n) (Fin n) (Quaternion Real)) => Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify A))
public class RestrCutB : Prop where
  t0 : _RestrCutB_t0
  t1 : _RestrCutB_t1
  t2 : _RestrCutB_t2
  t3 : _RestrCutB_t3
  t4 : _RestrCutB_t4
  t5 : _RestrCutB_t5
  t6 : _RestrCutB_t6
  t7 : _RestrCutB_t7
  t8 : _RestrCutB_t8
  t9 : _RestrCutB_t9
  t10 : _RestrCutB_t10
  t11 : _RestrCutB_t11
  t12 : _RestrCutB_t12
  t13 : _RestrCutB_t13
  t14 : _RestrCutB_t14
  t15 : _RestrCutB_t15
  t16 : _RestrCutB_t16
  t17 : _RestrCutB_t17
  t18 : _RestrCutB_t18
  t19 : _RestrCutB_t19
  t20 : _RestrCutB_t20
  t21 : _RestrCutB_t21
  t22 : _RestrCutB_t22
  t23 : _RestrCutB_t23
  t24 : _RestrCutB_t24
  t25 : _RestrCutB_t25
  t26 : _RestrCutB_t26
  t27 : _RestrCutB_t27
  t28 : _RestrCutB_t28
  t29 : _RestrCutB_t29
  t30 : _RestrCutB_t30
  t31 : _RestrCutB_t31
  t32 : _RestrCutB_t32
  t33 : _RestrCutB_t33
  t34 : _RestrCutB_t34
  t35 : _RestrCutB_t35
  t36 : _RestrCutB_t36
  t37 : _RestrCutB_t37
  t38 : _RestrCutB_t38
  t39 : _RestrCutB_t39
  t40 : _RestrCutB_t40
  t41 : _RestrCutB_t41
  t42 : _RestrCutB_t42
  t43 : _RestrCutB_t43
  t44 : _RestrCutB_t44
  t45 : _RestrCutB_t45
  t46 : _RestrCutB_t46
  t47 : _RestrCutB_t47
  t48 : _RestrCutB_t48
  t49 : _RestrCutB_t49
  t50 : _RestrCutB_t50
  t51 : _RestrCutB_t51
  t52 : _RestrCutB_t52
  t53 : _RestrCutB_t53
  t54 : _RestrCutB_t54
  t55 : _RestrCutB_t55
  t56 : _RestrCutB_t56
  t57 : _RestrCutB_t57
  t58 : _RestrCutB_t58
  t59 : _RestrCutB_t59
  t60 : _RestrCutB_t60
  t61 : _RestrCutB_t61
  t62 : _RestrCutB_t62
  t63 : _RestrCutB_t63
  t64 : _RestrCutB_t64
  t65 : _RestrCutB_t65
  t66 : _RestrCutB_t66
  t67 : _RestrCutB_t67
  t68 : _RestrCutB_t68
  t69 : _RestrCutB_t69
  t70 : _RestrCutB_t70
  t71 : _RestrCutB_t71
  t72 : _RestrCutB_t72
  t73 : _RestrCutB_t73
  t74 : _RestrCutB_t74
  t75 : _RestrCutB_t75
  t76 : _RestrCutB_t76
  t77 : _RestrCutB_t77
  t78 : _RestrCutB_t78
  t79 : _RestrCutB_t79
  t80 : _RestrCutB_t80
  t81 : _RestrCutB_t81
  t82 : _RestrCutB_t82
  t83 : _RestrCutB_t83
  t84 : _RestrCutB_t84
  t85 : _RestrCutB_t85
  t86 : _RestrCutB_t86
  t87 : _RestrCutB_t87
  t88 : _RestrCutB_t88
  t89 : _RestrCutB_t89
  t90 : _RestrCutB_t90
  t91 : _RestrCutB_t91
  t92 : _RestrCutB_t92
  t93 : _RestrCutB_t93
  t94 : _RestrCutB_t94
  t95 : _RestrCutB_t95
  t96 : _RestrCutB_t96
  t97 : _RestrCutB_t97
  t98 : _RestrCutB_t98
  t99 : _RestrCutB_t99
  t100 : _RestrCutB_t100
  t101 : _RestrCutB_t101
  t102 : _RestrCutB_t102
  t103 : _RestrCutB_t103
  t104 : _RestrCutB_t104
  t105 : _RestrCutB_t105
  t106 : _RestrCutB_t106
  t107 : _RestrCutB_t107
  t108 : _RestrCutB_t108
  t109 : _RestrCutB_t109
  t110 : _RestrCutB_t110
  t111 : _RestrCutB_t111
  t112 : _RestrCutB_t112
  t113 : _RestrCutB_t113
  t114 : _RestrCutB_t114
  t115 : _RestrCutB_t115
  t116 : _RestrCutB_t116
  t117 : _RestrCutB_t117
  t118 : _RestrCutB_t118
  t119 : _RestrCutB_t119
  t120 : _RestrCutB_t120
  t121 : _RestrCutB_t121
  t122 : _RestrCutB_t122
  t123 : _RestrCutB_t123
  t124 : _RestrCutB_t124
  t125 : _RestrCutB_t125
  t126 : _RestrCutB_t126
  t127 : _RestrCutB_t127
  t128 : _RestrCutB_t128
  t129 : _RestrCutB_t129
  t130 : _RestrCutB_t130
  t131 : _RestrCutB_t131
  t132 : _RestrCutB_t132
  t133 : _RestrCutB_t133
  t134 : _RestrCutB_t134
  t135 : _RestrCutB_t135
  t136 : _RestrCutB_t136
  t137 : _RestrCutB_t137
  t138 : _RestrCutB_t138
  t139 : _RestrCutB_t139
  t140 : _RestrCutB_t140
  t141 : _RestrCutB_t141
  t142 : _RestrCutB_t142
  t143 : _RestrCutB_t143
  t144 : _RestrCutB_t144
  t145 : _RestrCutB_t145
  t146 : _RestrCutB_t146
  t147 : _RestrCutB_t147
  t148 : _RestrCutB_t148
  t149 : _RestrCutB_t149
  t150 : _RestrCutB_t150
  t151 : _RestrCutB_t151
  t152 : _RestrCutB_t152
  t153 : _RestrCutB_t153
  t154 : _RestrCutB_t154
  t155 : _RestrCutB_t155
  t156 : _RestrCutB_t156
  t157 : _RestrCutB_t157
  t158 : _RestrCutB_t158
  t159 : _RestrCutB_t159
  t160 : _RestrCutB_t160
  t161 : _RestrCutB_t161
  t162 : _RestrCutB_t162
  t163 : _RestrCutB_t163
  t164 : _RestrCutB_t164
  t165 : _RestrCutB_t165
  t166 : _RestrCutB_t166
  t167 : _RestrCutB_t167
  t168 : _RestrCutB_t168
  t169 : _RestrCutB_t169
  t170 : _RestrCutB_t170
  t171 : _RestrCutB_t171
  t172 : _RestrCutB_t172
  t173 : _RestrCutB_t173
  t174 : _RestrCutB_t174
  t175 : _RestrCutB_t175
  t176 : _RestrCutB_t176
  t177 : _RestrCutB_t177
  t178 : _RestrCutB_t178
  t179 : _RestrCutB_t179
  t180 : _RestrCutB_t180
  t181 : _RestrCutB_t181
  t182 : _RestrCutB_t182
  t183 : _RestrCutB_t183
  t184 : _RestrCutB_t184
  t185 : _RestrCutB_t185
  t186 : _RestrCutB_t186
  t187 : _RestrCutB_t187
  t188 : _RestrCutB_t188
  t189 : _RestrCutB_t189
  t190 : _RestrCutB_t190
  t191 : _RestrCutB_t191
  t192 : _RestrCutB_t192
  t193 : _RestrCutB_t193
  t194 : _RestrCutB_t194
  t195 : _RestrCutB_t195
  t196 : _RestrCutB_t196
  t197 : _RestrCutB_t197
  t198 : _RestrCutB_t198
  t199 : _RestrCutB_t199
  t200 : _RestrCutB_t200
  t201 : _RestrCutB_t201
  t202 : _RestrCutB_t202
  t203 : _RestrCutB_t203
  t204 : _RestrCutB_t204
  t205 : _RestrCutB_t205
  t206 : _RestrCutB_t206
  t207 : _RestrCutB_t207
  t208 : _RestrCutB_t208
  t209 : _RestrCutB_t209
  t210 : _RestrCutB_t210
  t211 : _RestrCutB_t211
  t212 : _RestrCutB_t212
  t213 : _RestrCutB_t213
  t214 : _RestrCutB_t214
  t215 : _RestrCutB_t215
  t216 : _RestrCutB_t216
end

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_ca : RestrCutA], RestrCutB
def H2 : Prop := ∀ [_ca : RestrCutA], RestrCutB → OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hcA => @h2 hcA (@h1 hcA)
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
