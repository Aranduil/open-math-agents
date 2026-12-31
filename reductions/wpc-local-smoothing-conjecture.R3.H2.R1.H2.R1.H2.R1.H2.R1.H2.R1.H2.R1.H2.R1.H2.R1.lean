import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean 4.33.1 skeleton block R_E R: 15..16)
-/

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC] [_cd : RestrCutD]
noncomputable local instance _restr_top_t1_g {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_top_t1_s {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_top_t2_g {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_top_t2_s {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_top_t3_g {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_top_t3_s {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_top_t4_g {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_top_t4_s {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
namespace OAI.Analysis.PDE.Dirichlet
private theorem contDiff_densityPath : _RestrCutC_t38 := _cc.t38
end OAI.Analysis.PDE.Dirichlet

-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Nonlinear.ThirdHolder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.HolderComponents ===
section
noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.ThirdTensor ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear
variable {E I : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.ThirdJet ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.ThirdPointwise ===
section
open Set Metric InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.MooreThird ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m n : ℕ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.ThirdIsometry ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.ThirdHolderTransport ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.MoorePhysical ===
section
noncomputable section
open Set Metric
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m n : ℕ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.JetRestriction ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.MooreGlobalJet ===
section
noncomputable section
open Set Metric
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {m n : ℕ}
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DensityPathLogLipschitz ===
section
open Set Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.C1 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.BoundaryC2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.C2 ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.BoundaryC2 ===
section
open Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.DataC2 ===
section
open Set
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SolutionEllipticity ===
section
open Set
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Ellipticity ===
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.Ellipticity ===
section
open Set Module
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InteriorBall ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.SignedFrame ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E I : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]
public abbrev SignedFrameIndex (I : Type 0) := I ⊕ ((I × I) ⊕ (I × I))
public def signedFrame (b : OrthonormalBasis I ℝ E) : SignedFrameIndex I → E
  | .inl i => b i
  | .inr (.inl p) => b p.2 + b p.1
  | .inr (.inr p) => b p.2 - b p.1
public def signedCoefficient (a : I → I → ℝ) (eps : ℝ) : SignedFrameIndex I → ℝ
  | .inl i => a i i - eps * Fintype.card I
  | .inr (.inl p) => (eps + offDiagonal a p.2 p.1) / 4
  | .inr (.inr p) => (eps - offDiagonal a p.2 p.1) / 4
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.UniformFrame ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.EllipticEquations ===
section
open Set InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.BallOscillation ===
section
open Set Metric BoxIntegral
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι J : Type 0} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Evans.SystemHolder ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {ι J : Type 0} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.FrameRecovery ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E I : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.InteriorHolder ===
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RescalePotential ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def rescalePotential (f : E → ℝ) (z : E) (R : ℝ) (x : E) : ℝ :=
  (R ^ 2)⁻¹ • f (OAI.Analysis.PDE.Elliptic.rescalePoint z R x)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Uniform.Interior ===
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InteriorScale ===
section
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InteriorDepth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.PullbackOscillation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.RemainderOscillation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.PhysicalInterior ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HolderGluing ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ProjectionGluing ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FlatGluing ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric InnerProductSpace
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.TangentRows ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
open OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FlatApproach ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet
open scoped Topology
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Approach ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Interior ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LocalExpansion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Expansion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LogExpansion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.TangentExpansion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.NonNormalPDE ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FullApproach ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ClosedChart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ClosedFixed ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ClosedPhysical ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.CompactHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InteriorNeighborhood ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ClosedCompact ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.ClosedHolder ===
section
open Set Module Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.GlobalHolder ===
section
open Set Module Metric
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.BanachBound ===
section
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.DensityGradientHolder ===
section
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.PathData ===
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public structure InteriorThirdPathData (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) where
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
  jets : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK exponent
  jet_norm : ∀ s, ‖jets s‖ ≤ normBound
  jet_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (jets s) x = B₀ x+s.u x
  jet_first : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (jets s) x =
    fderiv ℝ (fun y => B₀ y+s.u y) x
  jet_second : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (jets s) x =
    fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x
  coefficient_bounds : ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)), r x < 0 → ∀ v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4),
    lower*‖v‖^2 ≤ inner ℝ v
      (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
  density_norm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 →
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x‖ ≤ densityBound
  density_holder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 →
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x-fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) y‖ ≤
      densityBound*dist x y^exponent
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.PathThird ===
section
noncomputable section
open Set Metric Module
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PathThirdGlobal ===
section
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def BoundaryThirdPathEstimate
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), r x₀ = 0 → ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
    ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
    ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent,
    (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x) →
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x‖ ≤ ε*‖T‖+D) ∧
    (∀ x ∈ closedBall x₀ δ, r x ≤ 0 → ∀ y ∈ closedBall x₀ δ, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+s.u z))) y‖ ≤
          (ε*‖T‖+D)*dist x y^d.exponent)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.ThirdRegularity ===
section
open Set Module Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HalfPatch ===
section
noncomputable section
open Set Metric InnerProductSpace
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {m : ℕ}
public def closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := closedBall x₀ ρ ∩ {x | 0 ≤ x k}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HalfPatchClosure ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic
variable {m : ℕ}
public def positiveCoordinateHalfPatch (k : Fin m) : Set (EuclideanSpace ℝ (Fin m)) :=
  ball 0 (1/2) ∩ {x | 0 < x k}
section Isometry
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def positiveIsometryHalfPatch (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) (k : Fin m) : Set E :=
  e.symm ⁻¹' positiveCoordinateHalfPatch k
end Isometry
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.PhysicalSmoothChart ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic
variable {m : ℕ} {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ContinuousJet ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Elliptic
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.ChartJets ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.FixedHolder ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.HolderPullback ===
section
noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder
variable {X Y F : Type 0} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.VectorField ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet InnerProductSpace Filter
open scoped Topology
section Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def fieldCommutator (A : E → E →L[ℝ] E) (f : E → ℝ) (T : E → E) (x : E) : ℝ :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    fderiv ℝ (fderiv ℝ f) x (A x b) (fderiv ℝ T x b) +
    fderiv ℝ (fderiv ℝ f) x b (fderiv ℝ T x (A x b)) +
    fderiv ℝ f x (fderiv ℝ (fderiv ℝ T) x (A x b) b)
end Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.CommutatorHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder InnerProductSpace
variable {X E F : Type 0} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
public def holderEvaluate (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) (v : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.apply ℝ F v) A
section Commutator
public def holderFieldCommutator (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate A b)) (holderEvaluate J b) +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderEvaluate H b) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J (holderEvaluate A b)) +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K (holderEvaluate A b)) b)
end Commutator
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.ChainRule ===
section
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.CompositionHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {X E : Type 0} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
public def holderThirdComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T
    (holderEvaluate J q)) (holderEvaluate J v)) (holderEvaluate J w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate (holderEvaluate K q) v))
    (holderEvaluate J w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J v))
    (holderEvaluate (holderEvaluate K q) w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J q))
    (holderEvaluate (holderEvaluate K v) w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate L q) v) w)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.LogCoefficient ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction MatrixOrder ComplexOrder
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X : Type 0} [MetricSpace X] {α : ℝ}
end OAI.Analysis.Normed.Function.Holder.HolderMap
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.NormalRecovery ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet
variable {I : Type 0} [Fintype I] [DecidableEq I]
public def tangentThirdEntry (u : EuclideanSpace ℝ I → ℝ) (k i j : I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  if i = k then
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single j 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  else
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Holder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {X : Type 0} [MetricSpace X] {α : ℝ}
public def scalarHolderMul (hα : 0 ≤ α) (f g : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.lsmul ℝ ℝ) f g
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Tensor ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.ComposeTensor ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {I : Type 0} [Fintype I] [DecidableEq I]
public def thirdBasisComponent {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (i j k : I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
  holderThirdComposeComponent (X := S) (E := EuclideanSpace ℝ I) hα D H T J K L
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.ChartHolder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.LowerJetHolder ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Subtract ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.SubtractedChartHolder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InverseThirdHolder ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InverseSubtractedHolder ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Coverage ===
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.DifferentiatedOperator ===
section
noncomputable section
open Filter Set
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.LowerJets ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.RemainderJets ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniformCutoff ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder
variable {m : ℕ}
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.LocalizationUniform ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
end OAI.Analysis.PDE.Dirichlet
end
end


-- === SRC: wpc-restriction-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Schauder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Jet ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type 0} [Fintype I] [DecidableEq I]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.LocalRecovery ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.NestedCutoffSchauder ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance nestedCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance nestedCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.DriftCutoffSchauder ===
section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local instance driftCutoffMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance driftCutoffMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.RadialDriftSchauder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.BoundaryDriftSchauder ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.DriftJet ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.LocalSchauder ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.NormSchauder ===
section
noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.SchauderReturnAnalytic ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Chart.SchauderReturnBounds ===
section
open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public structure SchauderJetBoundsOn (u : E → ℝ) (S : Set E) (α M : ℝ) : Prop where
  value : ∀ x ∈ S, |u x| ≤ M
  first : ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M
  second : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M
  second_holder : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ M*‖x-y‖^α
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DirichletChartEllipticity ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.ChartData ===
section
open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {m : ℕ}
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CalculusBoundaryIsometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic InnerProductSpace
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ChartFields ===
section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.GlobalMatrix ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.GlobalElliptic ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Source ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.DriftSource ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {X E : Type 0} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
public def holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (e : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J V)) (holderEvaluate J e) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K V) e)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.VectorFieldLocal ===
section
noncomputable section
open Filter Set
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.TangentSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.TraceHolder ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {X E : Type 0} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
public def holderEllipticTrace (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i, holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H
    (holderEvaluate A (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ActualSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.UniformSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
variable {n : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.CoordinateSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {n m : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.Solution ===
section
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {n m : ℕ}
public structure BoundaryLogSolution (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩK : Ω ⊆ K) (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ)
    (α R N Z ell Λ : ℝ) where
  u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ
  f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ
  U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
  A : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α
  W : OAI.Analysis.Normed.Function.Holder.HolderMap K ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α
  smooth : ContDiff ℝ 4 u
  norm_U : ‖U‖ ≤ R
  norm_A : ‖A‖ ≤ N
  norm_W : ‖W‖ ≤ Z
  value_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x
  first_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x
  second_U : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x
  value_A : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)
  value_W : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x
  source_differentiable : ∀ x ∈ S, DifferentiableAt ℝ f (G x)
  equation : ∀ x ∈ S,
    (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f
  lower : ∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v)
  upper : ∀ x ∈ K, ∀ v, inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) v) ≤ Λ*‖v‖^2
  trace : ∀ x ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin m))) (1/2), x k = 0 → u (G (e x)) = B₀ (G (e x))
namespace BoundaryLogSolution
variable {e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {k : Fin m}
  {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K}
  {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {α R N Z ell Λ : ℝ}
public def flatFunction (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  ((fun y => p.u y-B₀ y) ∘ G) ∘ e
end BoundaryLogSolution
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ThirdData ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {m n : ℕ}
public structure FlatThirdEquation (k : Fin m) (K : Set (EuclideanSpace ℝ (Fin m))) (α ell Λ N B V : ℝ) (u : (EuclideanSpace ℝ (Fin m)) → ℝ) where
  coefficient : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α
  source : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α
  norm_coefficient : ‖coefficient‖ ≤ N
  norm_source : ∀ i, ‖source i‖ ≤ B
  positive : (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0).PosDef
  lower : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v)
  upper : ∀ v, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient 0) v) ≤ Λ*‖v‖^2
  diagonal : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ell ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient x k k
  trace : ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 → OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0
  first : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V
  second : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V
  equation : ∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
    OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value coefficient) (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (source i) x
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ThirdEstimate ===
section
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
variable {m n : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.ThirdReturn ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Third.Absorption ===
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder
public def ThirdDerivativeBound {F : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (S : Set F) (α M : ℝ) : Prop :=
  (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ M) ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ M*‖x-y‖^α)
variable {m n : ℕ}
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Calculus.Boundary.LogCoefficient ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.PathBounds ===
section
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.DensityLogGradient ===
section
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.PathData ===
section
noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public structure BoundaryThirdPathData
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) where
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  gradientBound : ℝ
  gradientBound_pos : 0 < gradientBound
  lower : ℝ
  lower_pos : 0 < lower
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  coefficients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) d.exponent
  gradients : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁ →
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent
  coefficient_norm : ∀ s, ‖coefficients s‖ ≤ coefficientBound
  gradient_norm : ∀ s, ‖gradients s‖ ≤ gradientBound
  coefficient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficients s) x =
    OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)
  gradient_value : ∀ s (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.HolderMap.value (gradients s) x =
    (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t x)⁻¹ • fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t) x
  ellipticity : ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)), r x ≤ 0 → ∀ v : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4),
    lower*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ upper*‖v‖^2
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Boundary.PathSolution ===
section
noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def BoundaryThirdPathData.toBoundaryLogSolution
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    {m : ℕ} (e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (k : Fin m)
    (S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (G : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hGΩ : MapsTo G S {x | r x < 0})
    (hboundary : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (1/2),
      x k = 0 → r (G (e₀ x)) = 0)
    (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :
    OAI.Analysis.PDE.Elliptic.BoundaryLogSolution e₀ k hΩK S G B₀ d.exponent d.normBound
      b.coefficientBound b.gradientBound b.lower b.upper where
  u := fun y => B₀ y+s.u y
  f := OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t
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
  source_differentiable := fun x _ => (OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).differentiable (by norm_num) (G x)
  equation := by
    intro x hx
    filter_upwards [(isOpen_lt hr continuous_const).mem_nhds (hGΩ hx)] with y hy
    exact s.equation y hy
  lower := fun x hx v => (b.ellipticity s x hx v).1
  upper := fun x hx v => (b.ellipticity s x hx v).2
  trace := by
    intro x hx hxk
    rw [s.zero _ (hboundary x hx hxk),add_zero]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.PathThird ===
section
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.UniformThirdRegularity ===
section
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseLimitExtension ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LatticeCauchy ===
section
open Set Module Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LatticeUniformLimit ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.BanachCompactness ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.BanachSubsequence ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.BanachCompactness ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type 0}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α N : ℝ} (hα : 0 < α) (hN : 0 ≤ N)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hslim : Tendsto (fun k ↦ (s k).t) atTop (𝓝 t))
    (Φ : SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ s, ‖Φ s‖ ≤ N ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s) x = B₀ x + s.u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ s) x =
        fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ s) x =
        fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s))))
include hK hr hB₀ hF₀ hF₁ hrper hBper hbounded hreg hpos₀ hpos₁ hα hN ht hslim hΦ
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.InverseCompactness ===
section
noncomputable section
open Set Module Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Continuity.Closed ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def HasC4PathLimits
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : (CoordinateSpace (n+1) 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) : Prop :=
  ∀ {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁} {t : ℝ}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩK (d.exponent/2) s t),
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x ≤ 0}
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Local ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Boundary ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Elliptic
variable {I : Type 0} [Fintype I] [DecidableEq I] {m : ℕ}
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Periodicity ===
section
noncomputable section
open Set Module
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.LocalHolder ===
section
open Set Metric Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Global ===
section
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Interior ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.IndexedHolderApprox ===
section
open Set Filter _root_.MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Lift ===
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Periodic ===
section
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type 0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.Boundary.Gradient.Field ===
section
noncomputable section
open Set Metric Module
open scoped ContDiff
namespace OAI.Analysis.Normed.Function.Holder.C2Holder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.LowerJets ===
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction ContDiff
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.FourthRegularity ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.DerivativeLimit ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E Y : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.JetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.FourthLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.FourthLimit ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
public abbrev fourthPathHolderNorm (X Y : Type 0) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathFourthHolderNorm {r : (CoordinateSpace n 4) → ℝ} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α) :=
  fourthPathHolderNorm _ _ α
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.FourthRegularity ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type 0}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Tensor ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder
variable {E I : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
public def HasFourthHolderBound (S : Set E) (α : ℝ) (u : E → ℝ) (M : ℝ) : Prop :=
  ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) x) ∧
    ‖Q‖ ≤ M
end OAI.Analysis.PDE.Elliptic
end
end


end

section
open scoped BigOperators BoundedContinuousFunction Classical ComplexOrder Convolution ENNReal FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Pointwise RealInnerProductSpace Topology
variable [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC] [_cd : RestrCutD]
noncomputable local instance (priority := high) _restr_uac_ms_e : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance _restr_t1_g_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t1_s_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t2_g_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t2_s_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t3_g_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t3_s_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t4_g_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance _restr_t4_s_e {E F : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance (priority := high) _restr_cs_fin_e {n s : ℕ} : Module.Finite ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) := by dsimp [OAI.Analysis.PDE.Dirichlet.CoordinateSpace]; infer_instance
noncomputable local instance _restr_mat_g_e {m : ℕ} : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) := inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
noncomputable local instance _restr_mat_s_e {m : ℕ} : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) := inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
public abbrev _RestrCutE_t0 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [Fintype ι], LT.lt (0 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (WithTop.some Top.top) r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ∀ (hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) {α : Real}, LT.lt (0 : Real) α → LE.le α (1 : Real) → Exists fun (L : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))) (ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real) α)) => ∀ (U : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), Eq (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe L U)) (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Subtype.val U))
public abbrev _RestrCutE_t1 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {F : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace Real F] {Ω K : Set E} {hΩK : LE.le Ω K} {α : Real} {e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)} {b : Module.Basis ι Real P}, IsOpen Ω → LE.le K (closure Ω) → (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => Membership.mem Ω x) → (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => Membership.mem K x) → ∀ (u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (E := E) (F := F) (OAI.Analysis.Normed.Function.Holder.C2Holder.value u)) → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (E := E) (F := E →L[ℝ] F) (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u))
public abbrev _RestrCutE_t2 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] [ProperSpace E] {S : Set E}, IsCompact S → ∀ (f : E → F), ContDiff Real (1 : WithTop ENat) f → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (P : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) F α) => ∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value P) x) (f (Subtype.val x))
public abbrev _RestrCutE_t3 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] {S : Set E} {α M : Real}, LE.le (0 : Real) α → LE.le (0 : Real) M → ∀ (f : E → F), ContinuousOn f S → (∀ (x : E), Membership.mem S x → LE.le (Norm.norm (f x)) M) → (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul M (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → Exists fun (P : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) F α) => And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value P) x) (f (Subtype.val x))) (LE.le (Norm.norm P) M)
public abbrev _RestrCutE_t4 : Prop := ∀ {X : Type 0} {Y : Type 0} {F : Type 0} [inst : MetricSpace X] [inst_1 : MetricSpace Y] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] {α : Real}, LE.le (0 : Real) α → ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) (g : X → Y), Continuous g → ∀ {L : Real}, LE.le (0 : Real) L → (∀ (x y : X), LE.le (Dist.dist (g x) (g y)) (HMul.hMul L (Dist.dist x y))) → Exists fun (P : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) => And (∀ (x : X), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value P) x) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) (g x))) (LE.le (Norm.norm P) (HMul.hMul (Max.max (1 : Real) (HPow.hPow L α)) (Norm.norm f)))
public abbrev _RestrCutE_t5 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {S : Set E} {α M : Real}, LE.le (0 : Real) α → LE.le (0 : Real) M → ∀ (u : E → Real), ContDiff Real (2 : WithTop ENat) u → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α M → Exists fun (D : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) E Real) α) => Exists fun (H : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)) α) => And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value D) x) (fderiv Real u (Subtype.val x))) (And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value H) x) (fderiv Real (fderiv Real u) (Subtype.val x))) (And (LE.le (Norm.norm D) M) (LE.le (Norm.norm H) M)))
public abbrev _RestrCutE_t6 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι], LE.le (1 : Nat) n → ∀ {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩD : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β t : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} (L : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t), ContDiff Real (3 : WithTop ENat) r → ContDiff Real (4 : WithTop ENat) B₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ∀ {α C₃ C₄ M₀ M₁ M₂ M₃ M₄ : Real}, LT.lt (0 : Real) α → LE.le (0 : Real) M₁ → LE.le (0 : Real) M₂ → LE.le (0 : Real) M₃ → LE.le (0 : Real) M₄ → (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (HAdd.hAdd (B₀ x) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) x))) M₀) → (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) y)) x)) M₁) → (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) y)) x)) M₂) → (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) y))) x)) M₃) → (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) y)))) x)) M₄) → (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (fderiv Real fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) z))) x) (fderiv Real (fderiv Real (fderiv Real fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) z))) y))) (HMul.hMul C₃ (HPow.hPow (Dist.dist x y) α))) → (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (fderiv Real (fderiv Real fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) z)))) x) (fderiv Real (fderiv Real (fderiv Real (fderiv Real fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u (s j) z)))) y))) (HMul.hMul C₄ (HPow.hPow (Dist.dist x y) α))) → ContDiffOn Real (4 : WithTop ENat) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value L))) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))
public abbrev _RestrCutE_t7 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι], LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), ContDiff Real (3 : WithTop ENat) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → OAI.Analysis.PDE.Schauder.BoundaryThirdPathEstimate d → ∀ {β t : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} (L : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩK β s t), ContDiffOn Real (3 : WithTop ENat) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value L))) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))
public abbrev _RestrCutE_t8 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι], LE.le (1 : Nat) n → ∀ (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real}, ContDiff Real (WithTop.some Top.top) r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ∀ {hΩD : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} {β t : Real} {s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁} (L : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t), ContDiffOn Real (3 : WithTop ENat) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value L))) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → Exists fun (ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real) => And (ContDiff Real (3 : WithTop ENat) ψ) (And (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat ψ) (And (∀ (x : Set.Elem (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots) (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value L))) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (Subtype.val x))) (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)))))
public abbrev _RestrCutE_t9 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real))} (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), ContDiff Real (3 : WithTop ENat) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → ∀ (s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) {t : Real}, Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → Filter.Tendsto (fun (k : Nat) => OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t (s k)) Filter.atTop (nhds t) → Exists fun (L : OAI.Analysis.PDE.Dirichlet.BanachPathLimit e lat r B₀ F₀ F₁ hΩK (HDiv.hDiv (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.exponent d) (2 : Real)) s t) => Filter.Tendsto (fun (k : Nat) => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf (LT.lt.le (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.exponent_pos d)) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.jets d (s (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.subsequence L k)))) Filter.atTop (nhds (OAI.Analysis.PDE.Dirichlet.BanachPathLimit.value L))
public abbrev _RestrCutE_t10 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real))} (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), ContDiff Real (WithTop.some Top.top) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → OAI.Analysis.PDE.Dirichlet.HasC4PathLimits e lat d → ∀ (s : Nat → OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → Filter.Tendsto (fun (k : Nat) => OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.t (s k)) Filter.atTop (nhds t) → OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable e lat r B₀ F₀ F₁ t
public abbrev _RestrCutE_t11 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {f g : E → Real} {S : Set E} {α M : Real}, OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn f S α M → (∀ (x : E), Membership.mem S x → Filter.EventuallyEq (nhds x) f g) → OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn g S α M
public abbrev _RestrCutE_t12 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {u : E → Real} {S : Set E} {α M : Real}, OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn u S α M → ∀ (x : E), Membership.mem S x → LE.le (Norm.norm (fderiv Real u x)) M
public abbrev _RestrCutE_t13 : Prop := ∀ {m : Nat} {u : EuclideanSpace Real (Fin m) → Real} {S : Set (EuclideanSpace Real (Fin m))} {α M N : Real}, OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn u S α M → LE.le M N → OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn u S α N
public abbrev _RestrCutE_t14 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {u : E → Real} {S : Set E} {α M : Real}, OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn u S α M → ∀ (x : E), Membership.mem S x → LE.le (Norm.norm (fderiv Real (fderiv Real u) x)) M
public abbrev _RestrCutE_t15 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {u : E → Real} {S : Set E} {α M : Real}, OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn u S α M → ∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real u) x) (fderiv Real (fderiv Real u) y))) (HMul.hMul M (HPow.hPow (Norm.norm (HSub.hSub x y)) α))
public abbrev _RestrCutE_t16 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {u : E → Real} {S : Set E} {α M : Real}, OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn u S α M → ∀ (x : E), Membership.mem S x → LE.le (abs (u x)) M
public abbrev _RestrCutE_t17 : Prop := ∀ {m : Nat} (J D A : ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), Eq (ContinuousLinearMap.comp J D) (ContinuousLinearMap.id Real (EuclideanSpace Real (Fin m))) → LinearMap.IsSymmetric (ContinuousLinearMap.toLinearMap A) → ∀ {C ell Λ : Real}, LT.lt (0 : Real) C → LE.le (Norm.norm J) C → LE.le (Norm.norm D) C → LT.lt (0 : Real) ell → LE.le (0 : Real) Λ → (∀ (v : EuclideanSpace Real (Fin m)), LE.le (HMul.hMul ell (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe A v))) → (∀ (v : EuclideanSpace Real (Fin m)), LE.le (Inner.inner Real v (DFunLike.coe A v)) (HMul.hMul Λ (HPow.hPow (Norm.norm v) (2 : Nat)))) → And (Matrix.PosDef (DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A))) (And (∀ (v : EuclideanSpace Real (Fin m)), LE.le (HMul.hMul (HDiv.hDiv ell (HPow.hPow C (2 : Nat))) (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) (DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A))) v))) (∀ (v : EuclideanSpace Real (Fin m)), LE.le (Inner.inner Real v (DFunLike.coe (Matrix.toEuclideanCLM (𝕜 := ℝ) (DFunLike.coe OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A))) v)) (HMul.hMul (HMul.hMul Λ (HPow.hPow C (2 : Nat))) (HPow.hPow (Norm.norm v) (2 : Nat)))))
public abbrev _RestrCutE_t18 : Prop := ∀ {m : Nat} (k : Fin m) (x : EuclideanSpace Real (Fin m)), Membership.mem (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : EuclideanSpace Real (Fin m)) (1 / 2 : Real)) x → ∀ (y : EuclideanSpace Real (Fin m)), Membership.mem (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : EuclideanSpace Real (Fin m)) (1 / 2 : Real)) y → LE.le (Norm.norm (HSub.hSub x y)) (1 : Real)
public abbrev _RestrCutE_t19 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] [Nontrivial E] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace Real P] [inst_6 : NormedAddCommGroup V] [inst_7 : NormedSpace Real V] [Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r : E → Real}, ContDiff Real (3 : WithTop ENat) r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → (∀ (x : E), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → (∀ (x : E), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) E Real)) → ∀ {hΩK : LE.le (Set.ofPred fun (x : E) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))} {α M : Real} (hα : LT.lt (0 : Real) α), LE.le (0 : Real) M → ∀ (u : Nat → E → Real), (∀ (k : Nat), ContDiff Real (2 : WithTop ENat) (u k)) → (∀ (k : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (u k)) → ∀ (Φ : Nat → OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α), (∀ (k : Nat), LE.le (Norm.norm (Φ k)) M) → (∀ (k : Nat) (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ k)) x) (u k (Subtype.val x))) → (∀ (k : Nat) (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ k)) x) (fderiv Real (u k) (Subtype.val x))) → (∀ (k : Nat) (x : Set.Elem (Set.ofPred fun (x : E) => LE.le (r x) (0 : Real))), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ k)) x) (fderiv Real (fderiv Real (u k)) (Subtype.val x))) → Exists fun (g : OAI.Analysis.Normed.Function.Holder.C2Holder hΩK (HDiv.hDiv α (2 : Real))) => Exists fun (φ : Nat → Nat) => And (StrictMono φ) (Filter.Tendsto (fun (k : Nat) => OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf (LT.lt.le hα) (Φ (φ k))) Filter.atTop (nhds g))
public abbrev _RestrCutE_t20 : Prop := ∀ {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] {n : Nat} (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (b : Module.Basis ι Real P) {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat))} [Nonempty (Set.Elem K)], (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => Membership.mem K x) → ∀ {α : Real}, LT.lt (0 : Real) α → LE.le α (1 : Real) → ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem K) Real α), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f)) → Exists fun (F : Nat → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real) => And (∀ (j : Nat), ContDiff Real (WithTop.some Top.top) (F j)) (And (∀ (j : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (F j)) (And (∀ (j : Nat) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (abs (F j x)) (Norm.norm f)) (And (∀ (j : Nat) (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (abs (HSub.hSub (F j x) (F j y))) (HMul.hMul (Norm.norm f) (HPow.hPow (Dist.dist x y) α))) (TendstoUniformly (fun (j : Nat) (y : Set.Elem K) => F j (Subtype.val y)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value f)) Filter.atTop))))
public abbrev _RestrCutE_t21 : Prop := ∀ {X : Type 0} {F : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace Real F] {α M : Real}, LE.le (0 : Real) α → LE.le (0 : Real) M → ∀ (f : X → F), Continuous f → (∀ (x : X), LE.le (Norm.norm (f x)) M) → (∀ (x y : X), LE.le (Norm.norm (HSub.hSub (f x) (f y))) (HMul.hMul M (HPow.hPow (Dist.dist x y) α))) → Exists fun (U : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) => And (∀ (x : X), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value U) x) (f x)) (LE.le (Norm.norm U) M)
public abbrev _RestrCutE_t22 : Prop := ∀ {E : Type 0} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup P] [inst_3 : NormedSpace Real P] [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace Real V] {m : Nat} (L : LinearIsometryEquiv (RingHom.id Real) E (EuclideanSpace Real (Fin m))) (e : ContinuousLinearEquiv (RingHom.id Real) E (Prod P V)) (b : Module.Basis ι Real P) {K : Set E} [Nonempty (Set.Elem K)], (OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b fun (x : E) => Membership.mem K x) → ∀ {α : Real}, LT.lt (0 : Real) α → LE.le α (1 : Real) → ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem K) Real α), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value f)) → Exists fun (F : Nat → E → Real) => And (∀ (j : Nat), ContDiff Real (WithTop.some Top.top) (F j)) (And (∀ (j : Nat), OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (F j)) (And (∀ (j : Nat) (x : E), LE.le (abs (F j x)) (Norm.norm f)) (And (∀ (j : Nat) (x y : E), LE.le (abs (HSub.hSub (F j x) (F j y))) (HMul.hMul (Norm.norm f) (HPow.hPow (Dist.dist x y) α))) (TendstoUniformly (fun (j : Nat) (y : Set.Elem K) => F j (Subtype.val y)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value f)) Filter.atTop))))
public abbrev _RestrCutE_t23 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (P : E → E), ContDiff Real (3 : WithTop ENat) P → ∀ {D S T : Set E}, IsCompact D → Convex Real D → Convex Real S → LE.le T D → Set.MapsTo P T S → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (w : E → Real), ContDiff Real (2 : WithTop ENat) w → ∀ (M : Real), LE.le (0 : Real) M → OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn w S α M → OAI.Analysis.PDE.Dirichlet.SchauderJetBoundsOn (fun (z : E) => w (P z)) T α (HMul.hMul C M))
public abbrev _RestrCutE_t24 : Prop := ∀ {m : Nat} (k : Fin m) (G : EuclideanSpace Real (Fin m) → EuclideanSpace Real (Fin m)), ContDiff Real (3 : WithTop ENat) G → ∀ {R r K : Real}, LT.lt (0 : Real) R → LT.lt (0 : Real) r → LE.le (0 : Real) K → LT.lt (HMul.hMul r K) (HDiv.hDiv R (2 : Real)) → ∀ {Ω Kset : Set (EuclideanSpace Real (Fin m))}, Set.MapsTo G (Inter.inter (Set.ofPred fun (x : EuclideanSpace Real (Fin m)) => LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k)) (Metric.closedBall (0 : EuclideanSpace Real (Fin m)) R)) Kset → ∀ {hΩK : LE.le Ω Kset} {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (LT.lt (0 : Real) C) (∀ (L : ContinuousLinearEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) (EuclideanSpace Real (Fin m))), LE.le (Norm.norm (ContinuousLinearEquiv.toContinuousLinearMap L)) K → (Exists fun (c : Real) => And (LT.lt (0 : Real) c) (∀ (z : EuclideanSpace Real (Fin m)), Eq (WithLp.ofLp (DFunLike.coe L z) k) (HMul.hMul c (WithLp.ofLp z k)))) → ∀ (u : EuclideanSpace Real (Fin m) → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α), (∀ (x : Set.Elem Kset), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) x) (u (Subtype.val x))) → (∀ (x : Set.Elem Kset), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x) (fderiv Real u (Subtype.val x))) → (∀ (x : Set.Elem Kset), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) (fderiv Real (fderiv Real u) (Subtype.val x))) → And (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → LE.le (Norm.norm (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 / 2 : Real) z) (u (G (DFunLike.coe L (HSMul.hSMul r z))))) x)) (HMul.hMul C (Norm.norm U))) (∀ (x : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp x k) → ∀ (y : EuclideanSpace Real (Fin m)), LE.le (0 : (fun (x : Fin m) => Real) k) (WithLp.ofLp y k) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 / 2 : Real) z) (u (G (DFunLike.coe L (HSMul.hSMul r z))))) x) (fderiv Real (fderiv Real fun (z : EuclideanSpace Real (Fin m)) => HMul.hMul (OAI.Analysis.PDE.Schauder.radialCutoff (1 / 2 : Real) z) (u (G (DFunLike.coe L (HSMul.hSMul r z))))) y))) (HMul.hMul (HMul.hMul C (Norm.norm U)) (HPow.hPow (Norm.norm (HSub.hSub x y)) α))))
public abbrev _RestrCutE_t25 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {S : Set E} {α : Real} {u : E → Real} {M N : Real}, OAI.Analysis.PDE.Elliptic.HasFourthHolderBound S α u M → LE.le M N → OAI.Analysis.PDE.Elliptic.HasFourthHolderBound S α u N
public abbrev _RestrCutE_t26 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] {f : E → Real} {S : Set E} {α A B : Real}, OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α A → LE.le A B → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α B
public abbrev _RestrCutE_t27 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (e : LinearIsometryEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) E) (k : Fin m), Eq (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k)) (Set.preimage (DFunLike.coe (LinearIsometryEquiv.symm e)) (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k (0 : EuclideanSpace Real (Fin m)) (1 / 2 : Real)))
public abbrev _RestrCutE_t28 : Prop := ∀ {m : Nat} (k : Fin m) (x₀ : EuclideanSpace Real (Fin m)) (ρ : Real), Convex Real (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k x₀ ρ)
public abbrev _RestrCutE_t29 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (e : LinearIsometryEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) E) (k : Fin m), Convex Real (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k)
public abbrev _RestrCutE_t30 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (e : LinearIsometryEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) E) (k : Fin m) (x : E), Membership.mem (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k)) x → ∀ (y : E), Membership.mem (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k)) y → LE.le (Norm.norm (HSub.hSub x y)) (1 : Real)
public abbrev _RestrCutE_t31 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (G P : E → E), ContDiff Real (3 : WithTop ENat) G → ContDiff Real (2 : WithTop ENat) P → ∀ {S K : Set E}, IsCompact S → Convex Real S → Set.MapsTo G S K → (∀ (x : E), Membership.mem S x → ∀ (y : E), Membership.mem S y → LE.le (Norm.norm (HSub.hSub x y)) (1 : Real)) → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (A : E → ContinuousLinearMap (RingHom.id Real) E E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem K) (ContinuousLinearMap (RingHom.id Real) E E) α), (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value a) x) (A (Subtype.val x))) → Exists fun (B : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) E E) α) => Exists fun (V : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) E α) => And (LE.le (Norm.norm B) (HMul.hMul C (Norm.norm a))) (And (LE.le (Norm.norm V) (HMul.hMul C (Norm.norm a))) (And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value B) x) (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv Real P (G (Subtype.val x))) (A (G (Subtype.val x))))) (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value V) x) (OAI.Analysis.PDE.Elliptic.inverseChartDrift A G P (Subtype.val x))))))
public abbrev _RestrCutE_t32 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [FiniteDimensional Real E] (G : E → E), ContDiff Real (3 : WithTop ENat) G → ∀ (B₀ : E → Real), ContDiff Real (3 : WithTop ENat) B₀ → ∀ {S Ω K : Set E}, IsCompact S → Convex Real S → Set.MapsTo G S K → ∀ {hΩK : LE.le Ω K} {α R : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → LE.le (0 : Real) R → Exists fun (V : Real) => And (GT.gt V (0 : Real)) (∀ (u : E → Real), ContDiff Real (2 : WithTop ENat) u → ∀ (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α), LE.le (Norm.norm U) R → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) x) (u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x) (fderiv Real u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) (fderiv Real (fderiv Real u) (Subtype.val x))) → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (Function.comp (fun (x : E) => HSub.hSub (u x) (B₀ x)) G) S α V)
public abbrev _RestrCutE_t33 : Prop := ∀ {E : Type 0} {I : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : Fintype I] [DecidableEq I] (b : OrthonormalBasis I Real E) (k : I) {S : Set E} {α : Real}, LE.le (0 : Real) α → ∀ (u : E → Real), ContDiff Real (4 : WithTop ENat) u → ∀ (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real))) α) (Tk : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real))) α), (∀ (i : I), Ne i k → ∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i)) x) (fderiv Real (fderiv Real (fderiv Real (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (DFunLike.coe b i)))) (Subtype.val x))) → (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value Tk) x) (fderiv Real (fderiv Real (fderiv Real (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (DFunLike.coe b k)))) (Subtype.val x))) → ∀ {M N : Real}, LE.le (0 : Real) M → LE.le (0 : Real) N → (∀ (i : I), Ne i k → LE.le (Norm.norm (T i)) M) → LE.le (Norm.norm Tk) N → Exists fun (Q : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real)))) α) => And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value Q) x) (fderiv Real (fderiv Real (fderiv Real (fderiv Real u))) (Subtype.val x))) (LE.le (Norm.norm Q) (HMul.hMul (Nat.cast (Fintype.card I)) (HAdd.hAdd M N)))
public abbrev _RestrCutE_t34 : Prop := ∀ {I : Type 0} [inst : Fintype I] {P G : EuclideanSpace Real I → EuclideanSpace Real I} {a : EuclideanSpace Real I} {r ℓ : EuclideanSpace Real I → Real} {c : Real}, LT.lt (0 : Real) c → ContDiff Real (3 : WithTop ENat) P → ContDiff Real (3 : WithTop ENat) G → Eq (G (0 : EuclideanSpace Real I)) a → Filter.EventuallyEq (nhds (0 : EuclideanSpace Real I)) (fun (z : EuclideanSpace Real I) => P (G z)) id → (∀ (z : EuclideanSpace Real I), Membership.mem (Metric.closedBall (0 : EuclideanSpace Real I) (2 : Real)) z → Eq (HSub.hSub (r (G z)) (r a)) (HMul.hMul (Neg.neg c) (ℓ z))) → Eq (r a) (0 : Real) → ∀ {δ : Real}, LT.lt (0 : Real) δ → Exists fun (R : Real) => And (GT.gt R (0 : Real)) (Exists fun (V : Set (EuclideanSpace Real I)) => And (IsOpen V) (And (Membership.mem V a) (And (LE.le (Metric.closedBall a R) V) (And (∀ (x : EuclideanSpace Real I), Membership.mem V x → Eq (G (P x)) x) (Set.MapsTo P (Inter.inter (Metric.closedBall a R) (Set.ofPred fun (x : EuclideanSpace Real I) => LE.le (r x) (0 : Real))) (Inter.inter (Metric.ball (0 : EuclideanSpace Real I) δ) (Set.ofPred fun (z : EuclideanSpace Real I) => LE.le (0 : Real) (ℓ z))))))))
public abbrev _RestrCutE_t35 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (e : LinearIsometryEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) E) (k : Fin m) {r : E → Real}, ContDiff Real (WithTop.some Top.top) r → ∀ (a : E), Ne (fderiv Real r a) (0 : ContinuousLinearMap (RingHom.id Real) E Real) → Exists fun (c : Real) => Exists fun (G : E → E) => Exists fun (P : E → E) => And (LT.lt (0 : Real) c) (And (ContDiff Real (WithTop.some Top.top) G) (And (ContDiff Real (WithTop.some Top.top) P) (And (Eq (G (0 : E)) a) (∀ (z : E), Membership.mem (Metric.closedBall (0 : E) (2 : Real)) z → And (Filter.EventuallyEq (nhds z) (fun (y : E) => P (G y)) id) (Eq (HSub.hSub (r (G z)) (r a)) (HMul.hMul (Neg.neg c) (WithLp.ofLp (DFunLike.coe (LinearIsometryEquiv.symm e) z) k)))))))
public abbrev _RestrCutE_t36 : Prop := ∀ {I : Type 0} [inst : Fintype I] {S K : Set (EuclideanSpace Real I)} {α L N M : Real}, LE.le (0 : Real) α → LE.le (0 : Real) L → LE.le (0 : Real) N → LE.le (0 : Real) M → ∀ (p : Set.Elem S → Set.Elem K), Continuous p → (∀ (x y : Set.Elem S), LE.le (Dist.dist (p x) (p y)) (HMul.hMul L (Dist.dist x y))) → ∀ (v : EuclideanSpace Real I → Real), ContDiff Real (3 : WithTop ENat) v → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N → (∀ (x : EuclideanSpace Real I), Membership.mem K x → LE.le (Norm.norm (fderiv Real (fderiv Real (fderiv Real v)) x)) M) → (∀ (x : EuclideanSpace Real I), Membership.mem K x → ∀ (y : EuclideanSpace Real I), Membership.mem K y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (fderiv Real v)) x) (fderiv Real (fderiv Real (fderiv Real v)) y))) (HMul.hMul M (HPow.hPow (Norm.norm (HSub.hSub x y)) α))) → Exists fun (D : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) Real) α) => Exists fun (H : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) Real)) α) => Exists fun (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) Real))) α) => And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value D) x) (fderiv Real v (Subtype.val (p x)))) (And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value H) x) (fderiv Real (fderiv Real v) (Subtype.val (p x)))) (And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x) (fderiv Real (fderiv Real (fderiv Real v)) (Subtype.val (p x)))) (And (LE.le (Norm.norm D) (HMul.hMul (Max.max (1 : Real) (HPow.hPow L α)) N)) (And (LE.le (Norm.norm H) (HMul.hMul (Max.max (1 : Real) (HPow.hPow L α)) N)) (LE.le (Norm.norm T) (HMul.hMul (Max.max (1 : Real) (HPow.hPow L α)) M))))))
public abbrev _RestrCutE_t37 : Prop := ∀ {I : Type 0} [inst : Fintype I] [DecidableEq I] {Ω K S : Set (EuclideanSpace Real I)} (hΩK : LE.le Ω K), IsOpen S → Convex Real S → IsCompact (closure S) → (∀ (x : EuclideanSpace Real I), Membership.mem (closure S) x → ∀ (y : EuclideanSpace Real I), Membership.mem (closure S) y → LE.le (Norm.norm (HSub.hSub x y)) (1 : Real)) → ∀ {G : EuclideanSpace Real I → EuclideanSpace Real I}, ContDiff Real (4 : WithTop ENat) G → Set.MapsTo G (closure S) K → Set.MapsTo G S Ω → ∀ (B₀ : EuclideanSpace Real I → Real), ContDiff Real (4 : WithTop ENat) B₀ → ∀ {α : Real}, LE.le (0 : Real) α → LE.le α (1 : Real) → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := Real) hΩK α) (u : EuclideanSpace Real I → Real), ContDiff Real (3 : WithTop ENat) u → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) x) (fderiv Real u (Subtype.val x))) → (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) x) (fderiv Real (fderiv Real u) (Subtype.val x))) → ∀ (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem K) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) Real))) α), (∀ (x : Set.Elem K), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x) (fderiv Real (fderiv Real (fderiv Real u)) (Subtype.val x))) → Exists fun (P : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem (closure S)) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) Real))) α) => And (∀ (x : Set.Elem (closure S)), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value P) x) (fderiv Real (fderiv Real (fderiv Real fun (y : EuclideanSpace Real I) => HSub.hSub (u (G y)) (B₀ (G y)))) (Subtype.val x))) (LE.le (Norm.norm P) (HMul.hMul C (HAdd.hAdd (HAdd.hAdd (1 : Real) (Norm.norm U)) (Norm.norm T)))))
public abbrev _RestrCutE_t38 : Prop := ∀ {I : Type 0} [inst : Fintype I] [inst_1 : DecidableEq I] {α : Real}, LE.le (0 : Real) α → ∀ {μ N : Real}, LT.lt (0 : Real) μ → LE.le (0 : Real) N → Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (S : Set (EuclideanSpace Real I)) (u : EuclideanSpace Real I → Real), ContDiff Real (3 : WithTop ENat) u → ∀ (k : I) (a : EuclideanSpace Real I → Matrix I I Real) (A : Prod I I → OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) Real α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) Real α) (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) Real)) α), (∀ (p : Prod I I) (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p)) x) (a (Subtype.val x) (Prod.fst p) (Prod.snd p))) → (∀ (p : Prod I I), LE.le (Norm.norm (A p)) N) → (∀ (i : I), Ne i k → ∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i)) x) (fderiv Real (fderiv Real (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i (1 : Real)))) (Subtype.val x))) → ∀ (M Q : Real), LE.le (0 : Real) M → LE.le (0 : Real) Q → (∀ (i : I), Ne i k → LE.le (Norm.norm (B i)) M) → LE.le (Norm.norm R) Q → (∀ (x : Set.Elem S), LE.le μ (a (Subtype.val x) k k)) → (∀ (x : Set.Elem S), Eq (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k (1 : Real))) (Subtype.val x)) (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value R) x)) → Exists fun (T : OAI.Analysis.Normed.Function.Holder.HolderMap (Set.Elem S) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) (ContinuousLinearMap (RingHom.id Real) (EuclideanSpace Real I) Real))) α) => And (∀ (x : Set.Elem S), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x) (fderiv Real (fderiv Real (fderiv Real u)) (Subtype.val x))) (LE.le (Norm.norm T) (HMul.hMul C (HAdd.hAdd M Q))))
public abbrev _RestrCutE_t39 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (u : E → Real), ContDiff Real (4 : WithTop ENat) u → ∀ (x v : E), Eq (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real (fderiv Real u))) x) v) (fderiv Real (fderiv Real (fderiv Real (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v))) x)
public abbrev _RestrCutE_t40 : Prop := ∀ {X : Type 0} {E : Type 0} {F : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup E] [inst_2 : InnerProductSpace Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {α : Real} (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (ContinuousLinearMap (RingHom.id Real) E F) α) {v : E}, LE.le (Norm.norm v) (1 : Real) → LE.le (Norm.norm (OAI.Analysis.PDE.Elliptic.holderEvaluate A v)) (Norm.norm A)
public abbrev _RestrCutE_t41 : Prop := ∀ {m : Nat} (k : Fin m) (x₀ : EuclideanSpace Real (Fin m)) (ρ : Real), IsCompact (OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k x₀ ρ)
public abbrev _RestrCutE_t42 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (e : LinearIsometryEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) E) (k : Fin m), IsCompact (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k))
public abbrev _RestrCutE_t43 : Prop := ∀ {m : Nat} {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (e : LinearIsometryEquiv (RingHom.id Real) (EuclideanSpace Real (Fin m)) E) (k : Fin m), IsOpen (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e k)
public abbrev _RestrCutE_t44 : Prop := ∀ {X : Type 0} [inst : MetricSpace X] {m : Nat} {α : Real}, LE.le (0 : Real) α → ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin m) (Fin m) Real) α) (i j : Fin m), LE.le (Norm.norm (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM i j)) A)) (Norm.norm A)
public abbrev _RestrCutE_t45 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : FiniteDimensional Real E] (J D A : ContinuousLinearMap (RingHom.id Real) E E), Eq (ContinuousLinearMap.comp J D) (ContinuousLinearMap.id Real E) → ∀ {C ell Λ : Real}, LT.lt (0 : Real) C → LE.le (Norm.norm J) C → LE.le (Norm.norm D) C → LE.le (0 : Real) ell → LE.le (0 : Real) Λ → (∀ (v : E), LE.le (HMul.hMul ell (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe A v))) → (∀ (v : E), LE.le (Inner.inner Real v (DFunLike.coe A v)) (HMul.hMul Λ (HPow.hPow (Norm.norm v) (2 : Nat)))) → ∀ (v : E), And (LE.le (HMul.hMul (HDiv.hDiv ell (HPow.hPow C (2 : Nat))) (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A) v))) (LE.le (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A) v)) (HMul.hMul (HMul.hMul Λ (HPow.hPow C (2 : Nat))) (HPow.hPow (Norm.norm v) (2 : Nat))))
public abbrev _RestrCutE_t46 : Prop := ∀ {C q R S p : Real}, LE.le (0 : Real) C → LE.le (0 : Real) q → LE.le (0 : Real) R → LE.le (0 : Real) S → LE.le p (HMul.hMul C (HAdd.hAdd R S)) → LE.le (HAdd.hAdd p q) (HMul.hMul (HAdd.hAdd (HAdd.hAdd C q) (1 : Real)) (HAdd.hAdd (HAdd.hAdd (1 : Real) R) S))
public abbrev _RestrCutE_t47 : Prop := ∀ {E : Type 0} {F : Type 0} {G : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace Real F] [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace Real G] {g : E → F} {f : F → G} {x : E}, ContDiffAt Real (3 : WithTop ENat) f (g x) → ContDiffAt Real (3 : WithTop ENat) g x → ∀ (q v w : E), Eq (DFunLike.coe (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real fun (y : E) => f (g y))) x) q) v) w) (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (DFunLike.coe (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real f)) (g x)) (DFunLike.coe (fderiv Real g x) q)) (DFunLike.coe (fderiv Real g x) v)) (DFunLike.coe (fderiv Real g x) w)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) (g x)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real g) x) q) v)) (DFunLike.coe (fderiv Real g x) w))) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) (g x)) (DFunLike.coe (fderiv Real g x) v)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real g) x) q) w))) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real f) (g x)) (DFunLike.coe (fderiv Real g x) q)) (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real g) x) v) w))) (DFunLike.coe (fderiv Real f (g x)) (DFunLike.coe (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real g)) x) q) v) w)))
public abbrev _RestrCutE_t48 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {u v : E → Real}, ContDiff Real (3 : WithTop ENat) u → ContDiff Real (3 : WithTop ENat) v → ∀ (x : E), Eq (fderiv Real (fderiv Real (fderiv Real fun (y : E) => HSub.hSub (u y) (v y))) x) (HSub.hSub (fderiv Real (fderiv Real (fderiv Real u)) x) (fderiv Real (fderiv Real (fderiv Real v)) x))
public abbrev _RestrCutE_t49 : Prop := ∀ {X : Type 0} {E : Type 0} {F : Type 0} [inst : MetricSpace X] [inst_1 : NormedAddCommGroup E] [inst_2 : InnerProductSpace Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] {α : Real} (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (ContinuousLinearMap (RingHom.id Real) E F) α) (v : E) (x : X), Eq (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Elliptic.holderEvaluate A v)) x) (DFunLike.coe (DFunLike.coe (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x) v)
public abbrev _RestrCutE_t50 : Prop := ∀ {I : Type 0} {E : Type 0} {F : Type 0} [inst : Fintype I] [inst_1 : NormedAddCommGroup E] [inst_2 : InnerProductSpace Real E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace Real F] (b : OrthonormalBasis I Real E) (L : ContinuousLinearMap (RingHom.id Real) E F), LE.le (Norm.norm L) (Finset.sum Finset.univ fun (i : I) => Norm.norm (DFunLike.coe L (DFunLike.coe b i)))
public abbrev _RestrCutE_t51 : Prop := ∀ {n : Nat}, LE.le (3 : Nat) (HMul.hMul n (4 : Nat)) → ∀ {α : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) f → ∀ (v x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Filter.Eventually (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) (f x)) (nhds x₀) → Filter.Eventually (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x))) (nhds x₀) → Exists fun (r : Real) => And (GT.gt r (0 : Real)) (Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (Metric.ball x₀ r) x → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (Metric.ball x₀ r) y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x) (fderiv Real (fderiv Real (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) y))) (HMul.hMul C (HPow.hPow (Norm.norm (HSub.hSub x y)) α))))
public abbrev _RestrCutE_t52 : Prop := ∀ {n : Nat}, LE.le (3 : Nat) (HMul.hMul n (4 : Nat)) → ∀ {α : Real}, LT.lt (0 : Real) α → LT.lt α (1 : Real) → ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real), ContDiff Real (3 : WithTop ENat) u → ContDiff Real (2 : WithTop ENat) f → ∀ (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Filter.Eventually (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => Eq (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) (f x)) (nhds x₀) → Filter.Eventually (fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => Matrix.PosDef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x))) (nhds x₀) → Exists fun (r : Real) => And (GT.gt r (0 : Real)) (Exists fun (C : Real) => And (GT.gt C (0 : Real)) (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (Metric.ball x₀ r) x → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Membership.mem (Metric.ball x₀ r) y → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (fderiv Real u)) x) (fderiv Real (fderiv Real (fderiv Real u)) y))) (HMul.hMul C (HPow.hPow (Norm.norm (HSub.hSub x y)) α))))
public abbrev _RestrCutE_t53 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (u : E → Real), ContDiff Real (3 : WithTop ENat) u → ∀ (x v : E), Eq (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real u)) x) v) (fderiv Real (fderiv Real (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x)
public abbrev _RestrCutE_t54 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LE.le (3 : Nat) (HMul.hMul n (4 : Nat)) → ContDiff Real (WithTop.some Top.top) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → OAI.Analysis.PDE.Schauder.BoundaryThirdPathEstimate d
public abbrev _RestrCutE_t55 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), ContDiff Real (1 : WithTop ENat) r → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → ContDiff Real (4 : WithTop ENat) B₀ → ∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), And (LE.le (HMul.hMul (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.lower d) (HPow.hPow (Norm.norm v) (2 : Nat))) (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u s y)) x)) v))) (LE.le (Inner.inner Real v (DFunLike.coe (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u s y)) x)) v)) (HMul.hMul (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.upper d) (HPow.hPow (Norm.norm v) (2 : Nat))))
public abbrev _RestrCutE_t56 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.densityBound self)
public abbrev _RestrCutE_t57 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (fderiv Real (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x) (fderiv Real (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) y))) (HMul.hMul (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.densityBound self) (HPow.hPow (Dist.dist x y) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.exponent self)))
public abbrev _RestrCutE_t58 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (t : Real), Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → ∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ t) x)) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.densityBound self)
public abbrev _RestrCutE_t59 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LT.lt (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.exponent self) (1 : Real)
public abbrev _RestrCutE_t60 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LT.lt (0 : Real) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.exponent self)
public abbrev _RestrCutE_t61 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LT.lt (0 : Real) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.lower self)
public abbrev _RestrCutE_t62 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LT.lt (0 : Real) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.normBound self)
public abbrev _RestrCutE_t63 : Prop := ∀ {n : ℕ} {P V ι : Type 0} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] (hn : 1 ≤ n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Module.Basis ι ℝ P) {K : Set V} (hK : IsCompact K) {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r) (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀) (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x), ∃ R > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁, ∃ (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent) (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) d.exponent), ‖U1‖ ≤ R ∧ ‖U2‖ ≤ R ∧ ‖U3‖ ≤ R ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U1 x = fderiv ℝ (fun y => B₀ y+s.u y) x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y)) x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+s.u y))) x)
public abbrev _RestrCutE_t64 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (d : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LE.le (3 : Nat) (HMul.hMul n (4 : Nat)) → ContDiff Real (WithTop.some Top.top) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → Exists fun (M : Real) => And (GT.gt M (0 : Real)) (∀ (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁), And (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → LE.le (Norm.norm (fderiv Real (fderiv Real (fderiv Real fun (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ y) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u s y))) x)) M) (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r x) (0 : Real) → ∀ (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)), LE.le (r y) (0 : Real) → LE.le (Norm.norm (HSub.hSub (fderiv Real (fderiv Real (fderiv Real fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u s z))) x) (fderiv Real (fderiv Real (fderiv Real fun (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => HAdd.hAdd (B₀ z) (OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.u s z))) y))) (HMul.hMul M (HPow.hPow (Dist.dist x y) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.exponent d)))))
public abbrev _RestrCutE_t65 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] {e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) (Prod P V)} {lat : Module.Basis ι Real P} {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat) → Real} {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n (4 : Nat)) => LE.le (r x) (0 : Real))} (self : OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK), LE.le (0 : Real) (OAI.Analysis.PDE.Schauder.InteriorThirdPathData.upper self)
public abbrev _RestrCutE_t66 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] (f g : E → Real), Differentiable Real f → Differentiable Real g → ∀ (t : Real) (x : E), Eq (fderiv Real (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x) (HAdd.hAdd (HSMul.hSMul (HSub.hSub (1 : Real) t) (fderiv Real f x)) (HSMul.hSMul t (fderiv Real g x)))
public abbrev _RestrCutE_t67 : Prop := ∀ {n : Nat} {P : Type 0} {V : Type 0} {ι : Type 0} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace Real V] [inst_4 : Fintype ι] (e : ContinuousLinearEquiv (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) (Prod P V)) (lat : Module.Basis ι Real P) {K : Set V}, IsCompact K → ∀ {r B₀ F₀ F₁ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat) → Real}, ContDiff Real (3 : WithTop ENat) r → ContDiff Real (4 : WithTop ENat) B₀ → ContDiff Real (2 : WithTop ENat) F₀ → ContDiff Real (2 : WithTop ENat) F₁ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat B₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀ → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Membership.mem K (Prod.snd (DFunLike.coe e x))) → Set.Nonempty (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), Eq (r x) (0 : Real) → Ne (fderiv Real r x) (0 : ContinuousLinearMap (RingHom.id Real) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) Real)) → ∀ {r₀ : Real}, LT.lt (0 : Real) r₀ → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₀ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → LT.lt (0 : Real) (F₁ x)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x))) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Eq (OAI.LinearAlgebra.Moore.mooreDet (HAdd.hAdd n (1 : Nat)) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)) (0 : Real)) → (∀ (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)), LE.le (r x) (0 : Real) → Matrix.PosSemidef (OAI.LinearAlgebra.Moore.complexify (HSub.hSub (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x) (HSMul.hSMul r₀ (1 : Matrix (Fin (HAdd.hAdd n (1 : Nat))) (Fin (HAdd.hAdd n (1 : Nat))) (Quaternion Real)))))) → ∀ {hΩK : LE.le (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LT.lt (r x) (0 : Real)) (Set.ofPred fun (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (HAdd.hAdd n (1 : Nat)) (4 : Nat)) => LE.le (r x) (0 : Real))}, Nonempty (OAI.Analysis.PDE.Schauder.InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
public abbrev _RestrCutE_t68 : Prop := ∀ {F : Type 0} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace Real F] {x y : F} {C D t : Real}, Membership.mem (Set.Icc (0 : Real) (1 : Real)) t → LE.le (0 : Real) C → LE.le (0 : Real) D → LE.le (Norm.norm x) C → LE.le (Norm.norm y) D → LE.le (Norm.norm (HAdd.hAdd (HSMul.hSMul (HSub.hSub (1 : Real) t) x) (HSMul.hSMul t y))) (HAdd.hAdd C D)
public abbrev _RestrCutE_t69 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (u : F → Real), ContDiff Real (3 : WithTop ENat) u → ∀ (x v w z : E), Eq (DFunLike.coe (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real (Function.comp u (DFunLike.coe e)))) x) v) w) z) (DFunLike.coe (DFunLike.coe (DFunLike.coe (fderiv Real (fderiv Real (fderiv Real u)) (DFunLike.coe e x)) (DFunLike.coe e v)) (DFunLike.coe e w)) (DFunLike.coe e z))
public abbrev _RestrCutE_t70 : Prop := ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] [inst_2 : NormedAddCommGroup F] [inst_3 : InnerProductSpace Real F] (e : LinearIsometryEquiv (RingHom.id Real) E F) (T : ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real))) (U : ContinuousLinearMap (RingHom.id Real) F (ContinuousLinearMap (RingHom.id Real) F (ContinuousLinearMap (RingHom.id Real) F Real))), (∀ (v w z : E), Eq (DFunLike.coe (DFunLike.coe (DFunLike.coe T v) w) z) (DFunLike.coe (DFunLike.coe (DFunLike.coe U (DFunLike.coe e v)) (DFunLike.coe e w)) (DFunLike.coe e z))) → LE.le (Norm.norm T) (Norm.norm U)
public abbrev _RestrCutE_t71 : Prop := ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace Real E] (T : ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E (ContinuousLinearMap (RingHom.id Real) E Real))) {C : Real}, LE.le (0 : Real) C → (∀ (v w z : E), LE.le (Norm.norm (DFunLike.coe (DFunLike.coe (DFunLike.coe T v) w) z)) (HMul.hMul (HMul.hMul (HMul.hMul C (Norm.norm v)) (Norm.norm w)) (Norm.norm z))) → LE.le (Norm.norm T) C
public abbrev _RestrCutE_t72 : Prop := ∀ {m : ℕ} (hm : 3 ≤ m) (k : Fin m) {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ), ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0, ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α, ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 → (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef → (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤ inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) → (∀ x : EuclideanSpace ℝ (Fin m), inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) → ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m), (∃ c > 0, ∀ z, L z k = c * z k) ∧ ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧ ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧ ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α, ‖b‖ ≤ Nb → ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u → (∀ x ∈ Metric.ball x₀ ρ, x k = 0 → u x = 0) → ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M → (∀ x ∈ Metric.ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) → (∀ x ∈ Metric.ball x₀ ρ, 0 ≤ x k → OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) → (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z * u (x₀ + L (r • z)))) x - fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) → (∀ x ∈ Metric.ball x₀ δ, 0 ≤ x k → |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧ ∀ x ∈ Metric.ball x₀ δ, 0 ≤ x k → ∀ y ∈ Metric.ball x₀ δ, 0 ≤ y k → ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α
public class RestrCutE : Prop where
  t0 : _RestrCutE_t0
  t1 : _RestrCutE_t1
  t2 : _RestrCutE_t2
  t3 : _RestrCutE_t3
  t4 : _RestrCutE_t4
  t5 : _RestrCutE_t5
  t6 : _RestrCutE_t6
  t7 : _RestrCutE_t7
  t8 : _RestrCutE_t8
  t9 : _RestrCutE_t9
  t10 : _RestrCutE_t10
  t11 : _RestrCutE_t11
  t12 : _RestrCutE_t12
  t13 : _RestrCutE_t13
  t14 : _RestrCutE_t14
  t15 : _RestrCutE_t15
  t16 : _RestrCutE_t16
  t17 : _RestrCutE_t17
  t18 : _RestrCutE_t18
  t19 : _RestrCutE_t19
  t20 : _RestrCutE_t20
  t21 : _RestrCutE_t21
  t22 : _RestrCutE_t22
  t23 : _RestrCutE_t23
  t24 : _RestrCutE_t24
  t25 : _RestrCutE_t25
  t26 : _RestrCutE_t26
  t27 : _RestrCutE_t27
  t28 : _RestrCutE_t28
  t29 : _RestrCutE_t29
  t30 : _RestrCutE_t30
  t31 : _RestrCutE_t31
  t32 : _RestrCutE_t32
  t33 : _RestrCutE_t33
  t34 : _RestrCutE_t34
  t35 : _RestrCutE_t35
  t36 : _RestrCutE_t36
  t37 : _RestrCutE_t37
  t38 : _RestrCutE_t38
  t39 : _RestrCutE_t39
  t40 : _RestrCutE_t40
  t41 : _RestrCutE_t41
  t42 : _RestrCutE_t42
  t43 : _RestrCutE_t43
  t44 : _RestrCutE_t44
  t45 : _RestrCutE_t45
  t46 : _RestrCutE_t46
  t47 : _RestrCutE_t47
  t48 : _RestrCutE_t48
  t49 : _RestrCutE_t49
  t50 : _RestrCutE_t50
  t51 : _RestrCutE_t51
  t52 : _RestrCutE_t52
  t53 : _RestrCutE_t53
  t54 : _RestrCutE_t54
  t55 : _RestrCutE_t55
  t56 : _RestrCutE_t56
  t57 : _RestrCutE_t57
  t58 : _RestrCutE_t58
  t59 : _RestrCutE_t59
  t60 : _RestrCutE_t60
  t61 : _RestrCutE_t61
  t62 : _RestrCutE_t62
  t63 : _RestrCutE_t63
  t64 : _RestrCutE_t64
  t65 : _RestrCutE_t65
  t66 : _RestrCutE_t66
  t67 : _RestrCutE_t67
  t68 : _RestrCutE_t68
  t69 : _RestrCutE_t69
  t70 : _RestrCutE_t70
  t71 : _RestrCutE_t71
  t72 : _RestrCutE_t72
end

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC] [_cd : RestrCutD], RestrCutE
def H2 : Prop := ∀ [_ca : RestrCutA] [_cb : RestrCutB] [_cc : RestrCutC] [_cd : RestrCutD], RestrCutE → OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hcA hcB hcC hcD => @h2 hcA hcB hcC hcD (@h1 hcA hcB hcC hcD)
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
