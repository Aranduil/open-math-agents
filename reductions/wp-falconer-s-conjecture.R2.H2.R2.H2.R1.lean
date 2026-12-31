import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B01 R: F02)
-/
section
open scoped Classical BigOperators
section
namespace OAI
namespace Falconer
public noncomputable def quarterPencils (V : Space 2 → Finset (Space 2)) (z : Space 2) :
    Finset (Space 2) := (V ((4:ℝ) • z)).image (localCellLine 4 0 0)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def planarSquash (p : Space 2) : Space 2 := rowPoint (p 0/4) (p 1/16)
public noncomputable def planarUnsquash (p : Space 2) : Space 2 := rowPoint (4*p 0) (16*p 1)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def squashedPencils (V : Space 2 → Finset (Space 2)) (z : Space 2) :
    Finset (Space 2) := (V (planarUnsquash z)).image planarSquash
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
public def QuarterPencilData (δ s W m : ℝ) (P : Finset (Space 2))
    (V : Space 2 → Finset (Space 2)) : Prop :=
  ∀ x ∈ P, m ≤ ((V x).card:ℝ) ∧ ((V x).card:ℝ) ≤ W*m ∧
    InBoundedLineChart (V x) ∧ FiniteSeparatedAt δ (V x) ∧
    NormalizedFiniteBallBound δ s W (V x) ∧
    ∀ l ∈ V x, |l 0| ≤ 1/2 ∧ TubeIncident δ x l
public def ProfileEndpointBound (N B K : ℕ) (L : Finset (CellPath 2))
    (f : CellPath 2 → List ℕ) (p : CellPath 2) (Q : DyadicCube 2)
    (i j : ℕ) (s W A : ℝ) : Prop :=
  ∀ (L' : Finset (CellPath 2)) (g : CellPath 2 → List ℕ) (q : CellPath 2)
    (a₀ : ℕ) (r₀ : CellPath 2), L' ⊆ cubePaths 2 N →
    let C := classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    S ⊆ prefixFiber C a₀ r₀ → ((prefixFiber C a₀ r₀).card:ℝ) ≤ W*(S.card:ℝ) →
    a₀ ≤ blockDepth N B i → ∀ p₀ ∈ S.image (List.take (blockDepth N B i)),
    ∀ m : ℝ, 0 < m → ∀ V : Space 2 → Finset (Space 2),
    let Z := quarterEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    QuarterPencilData (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i+2)) s W m Z V →
    A ≤ ((Z.biUnion V).card:ℝ)/m
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def profileStepBudget (H G W : ℝ) : ℝ := 1024*W^2*H^3*G
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
public noncomputable def profileBudgetSequence (H G W : ℝ) : ℕ → ℝ
  | 0 => W
  | n+1 => profileStepBudget H G (profileBudgetSequence H G W n)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
public def OrderedBlockIntervals (i j : ℕ) : List (ℕ × ℕ) → Prop
  | [] => j ≤ i
  | (a,b)::R => a ≤ i ∧ b ≤ a ∧ OrderedBlockIntervals b j R
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def profileGridLeft (n : ℕ) (a : ℝ) : ℝ := (⌈(n : ℝ)*a⌉ : ℝ)/(n : ℝ)
public noncomputable def profileGridRight (n : ℕ) (b : ℝ) : ℝ := (⌊(n : ℝ)*b⌋ : ℝ)/(n : ℝ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def innerProfileCell (n : ℕ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (profileGridLeft n c.1,profileGridRight n (c.1+c.2)-profileGridLeft n c.1)
@[simp] theorem innerProfileCell_end (n : ℕ) (c : ℝ × ℝ) :
    (innerProfileCell n c).1+(innerProfileCell n c).2 = profileGridRight n (c.1+c.2) := by
  simp [innerProfileCell]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def clipProfilePrefix (u r : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | c::S => if c.1+c.2 ≤ u then c::clipProfilePrefix u r S
      else if r ≤ u-c.1 then [(c.1,u-c.1)] else []
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public structure ProfileCellFamily (f : ℝ → ℝ) (H r η m b : ℝ) (S : List (ℝ × ℝ)) : Prop where
  ordered : S.Pairwise (fun c d => c.1+H ≤ d.1)
  bounds : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+H ≤ m ∧ r ≤ c.2 ∧ c.2 ≤ H ∧ c.1+c.2 ≤ b
  linear : ∀ c ∈ S, ∀ x ∈ Icc c.1 (c.1+H), |intervalSecantError f c.1 H x| ≤ η^2*H
public structure StructuredProfilePieces (f : ℝ → ℝ) (r θ s b : ℝ) (S : List (ℝ × ℝ)) : Prop where
  ordered : S.Pairwise (fun c d => c.1+c.2 ≤ d.1)
  bounds : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+c.2 ≤ b ∧ r ≤ c.2
  alternatives : ∀ c ∈ S,
    (s ≤ intervalSecantSlope f c.1 c.2 ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ θ*c.2) ∨
    (intervalSecantSlope f c.1 c.2 = s ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), -θ*c.2 ≤ intervalSecantError f c.1 c.2 x)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
public noncomputable def profileHighLength (f : ℝ → ℝ) (u : ℝ) (S : List (ℝ × ℝ)) : ℝ :=
  ((S.filter fun c => u ≤ intervalSecantSlope f c.1 c.2).map Prod.snd).sum
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def profileGainExponent (f : ℝ → ℝ) (u s η a loss N : ℝ)
    (c : ℝ × ℝ) : ℝ :=
  N*((s-a)*c.2+η*(if u ≤ intervalSecantSlope f c.1 c.2 then c.2 else 0)-loss)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
public noncomputable def blockProfileCell (N B : ℕ) (r : ℕ × ℕ) : ℝ × ℝ :=
  ((blockDepth N B r.1:ℝ)/N,
    ((blockDepth N B r.2:ℝ)-(blockDepth N B r.1:ℝ))/N)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Regularization
public noncomputable def profileGeometryConstant (K B : ℕ) (W A : ℝ) : ℝ :=
  100000*W*(2:ℝ)^(6*K)*(2:ℝ)^A*(2:ℝ)^(2*B)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d : ℕ}
public noncomputable def sphereNormalizeVector (w₀ : Sphere d) (v : Space d) : Space d :=
  if v = 0 then w₀ else normalize v
theorem sphereNormalizeVector_norm (w₀ : Sphere d) (v : Space d) :
    ‖sphereNormalizeVector w₀ v‖ = 1 := by
  by_cases hv : v = 0
  · simp only [sphereNormalizeVector,if_pos hv,sphere_norm]
  · simp only [sphereNormalizeVector,if_neg hv,norm_normalize hv]
public noncomputable def normalizeToSphere (w₀ : Sphere d) (v : Space d) : Sphere d :=
  ⟨sphereNormalizeVector w₀ v,by
    rw [Metric.mem_sphere,dist_zero_right,sphereNormalizeVector_norm]⟩
@[simp] theorem normalizeToSphere_coe_of_ne (w₀ : Sphere d) {v : Space d} (hv : v ≠ 0) :
    (normalizeToSphere w₀ v : Space d) = normalize v := by
  simp only [normalizeToSphere,sphereNormalizeVector,if_neg hv]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Pointwise
public noncomputable def sphereMap {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) (w : Sphere d) : Sphere d :=
  ⟨e w, by simpa only [Metric.mem_sphere,dist_zero_right,e.norm_map] using w.property⟩
theorem continuous_sphereMap {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) :
    Continuous (sphereMap e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _
public noncomputable def sphereHomeomorph {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) : Sphere d ≃ₜ Sphere d where
  toFun := sphereMap e
  invFun := sphereMap e.symm
  left_inv := by intro w; apply Subtype.ext; simp [sphereMap]
  right_inv := by intro w; apply Subtype.ext; simp [sphereMap]
  continuous_toFun := continuous_sphereMap e
  continuous_invFun := continuous_sphereMap e.symm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public noncomputable def normalizedLine (a t : E) (u : ℝ) : E :=
  ‖a + u • t‖⁻¹ • (a + u • t)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def partialSecond (F : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => F
  | n+1 => fun p => fderiv ℝ (partialSecond F n) p (0,1)
public noncomputable def chartLineKernel (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1+p.1^2+p.2^2))⁻¹
public noncomputable def chartDensityKernel (d : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1+p.1^2+p.2^2)^(-(d : ℝ)/2)
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end InnerProduct
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def northLift {n : ℕ} (x : Space n) : Space (n+1) :=
  WithLp.toLp 2 (Fin.cons 1 (WithLp.ofLp x))
@[simp] theorem northLift_zero {n : ℕ} (x : Space n) : northLift x 0 = 1 := rfl
@[simp] theorem northLift_succ {n : ℕ} (x : Space n) (i : Fin n) :
    northLift x i.succ = x i := by simp [northLift]
theorem northLift_ne_zero {n : ℕ} (x : Space n) : northLift x ≠ 0 := by
  intro h
  have hh := congrArg (fun z : Space (n+1) => z 0) h
  simp at hh
theorem northLift_norm_sq {n : ℕ} (x : Space n) : ‖northLift x‖^2 = 1+‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp
public noncomputable def gnomonicChart {n : ℕ} (x : Space n) : Sphere (n+1) :=
  ⟨‖northLift x‖⁻¹ • northLift x, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (northLift_ne_zero x))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (northLift_ne_zero x))]⟩
@[simp] theorem gnomonicChart_zero {n : ℕ} (x : Space n) :
    (gnomonicChart x : Space (n+1)) 0 = ‖northLift x‖⁻¹ := by
  simp [gnomonicChart]
@[simp] theorem gnomonicChart_succ {n : ℕ} (x : Space n) (i : Fin n) :
    (gnomonicChart x : Space (n+1)) i.succ = ‖northLift x‖⁻¹ * x i := by
  simp [gnomonicChart]
public def northHemisphere (n : ℕ) : Set (Sphere (n+1)) :=
  {w | 0 < (w : Space (n+1)) 0}
public noncomputable def gnomonicDensity {n : ℕ} (x : Space n) : ℝ :=
  (1+‖x‖^2)^(-((n+1 : ℕ) : ℝ)/2)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
variable {n : ℕ}
public noncomputable def tripleGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : ℝ := (Matrix.gram ℝ ![a,b,c]).det
public def gramPolynomial (aa bb cc ab ac bc : ℝ) : ℝ :=
  aa*bb*cc+2*ab*ac*bc-aa*bc^2-bb*ac^2-cc*ab^2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def gaussianBandConstant : ℝ := 2*(Real.sqrt (2*Real.pi))⁻¹
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d : ℕ}
public noncomputable def directionSliceBand (V : Submodule ℝ (Space d)) (δ : ℝ) :
    Set (Sphere d) := {w | ‖Vᗮ.starProjection (w:Space d)‖ ≤ δ}
end Falconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Finset
public noncomputable def finiteMin {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if h : s.Nonempty then s.inf' h f else 0
public def depthPairs (a t Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc a t) ×ˢ (Finset.Icc a t)).filter fun z => z.1 < z.2 ∧ Q ≤ z.2 - z.1
@[simp] theorem mem_depthPairs {a t Q i j : ℕ} :
    (i,j) ∈ depthPairs a t Q ↔ a ≤ i ∧ i < j ∧ j ≤ t ∧ i + Q ≤ j := by
  simp only [depthPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega
public noncomputable def potential (A : ℕ → ℝ) (a t Q : ℕ) : ℝ :=
  finiteMin (depthPairs a t Q) fun z => A z.1 + A z.2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Finset
public noncomputable def intervalMin (A : ℕ → ℝ) (a t : ℕ) : ℝ :=
  finiteMin (Finset.Icc a t) A
public noncomputable def height (A : ℕ → ℝ) (a p : ℕ) : ℝ :=
  A p - intervalMin A a p
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def profileDrop (m : ℝ → ℝ) (N : ℕ) (s : ℝ) (p t : ℕ) : ℝ :=
  (m p-s*(p:ℝ)/N)-PlanarFalconer.intervalMin (fun n : ℕ => m n-s*(n:ℝ)/N) p t
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
public def BallBound (μ : Measure Plane) (s C : ℝ) : Prop :=
  ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)
public noncomputable def rieszPotential (μ : Measure Plane) (u : ℝ) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, (edist x y)^(-u) ∂μ
public noncomputable def rieszEnergy (μ : Measure Plane) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, rieszPotential μ u x ∂μ
public noncomputable def energyScale (n : ℕ) : ℝ := (1/2 : ℝ)^n
public noncomputable def energyMajorantTerm (x : Plane) (u : ℝ) (n : ℕ) : Plane → ℝ≥0∞ :=
  (ball x (2*energyScale n)).indicator
    (fun _ => ENNReal.ofReal ((energyScale n/2)^(-u)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory ComplexConjugate
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
public noncomputable def sourceFourier (μ : Measure V) (ξ : V) : ℂ :=
  charFun μ ((-(2 * Real.pi)) • ξ)
theorem gaussian_lebesgue_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖^2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b : ℂ)) hb 0 (0 : V)
  simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h.norm
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable def gaussianBallConstant (k : ℕ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(n:ℝ))*((n:ℝ)+1)^k
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
public noncomputable def gaussianMassTerm (x : X) (B : ℝ) (n : ℕ) : X → ℝ≥0∞ :=
  (ball x (((n:ℝ)+1)/B)).indicator (fun _ => ENNReal.ofReal (Real.exp (-(n:ℝ))))
end Falconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
public noncomputable def rieszEnergyOn (μ : Measure V) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : V × V, (edist z.1 z.2)^(-u) ∂μ.prod μ
public noncomputable def gaussianQuadraticOn (μ : Measure V) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : V × V, ENNReal.ofReal (Real.exp (-(Real.pi*a*‖z.1-z.2‖^2))) ∂μ.prod μ
public noncomputable def sourceEnergyConstant (n u : ℝ) : ℝ :=
  (Real.pi^(u/2)/Real.Gamma (u/2)) *
    ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def sineKernel (v θ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (|Real.sin θ|))^(-v)
public noncomputable def angularEnergyConstant (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), sineKernel v θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceProjection (θ : ℝ) (z : Plane) : ℝ :=
  -Real.sin θ * z 0 + Real.cos θ * z 1
public noncomputable def planePhase (z : Plane) : ℝ :=
  Complex.arg (Complex.orthonormalBasisOneI.repr.symm z)
public noncomputable def projectedMeasure (μ : Measure Plane) (θ : ℝ) : Measure ℝ :=
  μ.map (sourceProjection θ)
public instance projectedMeasure_finite (μ : Measure Plane) [IsFiniteMeasure μ] (θ : ℝ) :
    IsFiniteMeasure (projectedMeasure μ θ) := by unfold projectedMeasure; infer_instance
public noncomputable def differenceEnergyMeasure (μ : Measure Plane) (t : ℝ) : Measure (Plane × Plane) :=
  (μ.prod μ).withDensity (fun z => (edist z.1 z.2)^(-t))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
public noncomputable def sourceNormal (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
public noncomputable def sourceDirection (θ : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr (Real.cos θ + Real.sin θ * Complex.I)
theorem norm_sourceDirection (θ : ℝ) : ‖sourceDirection θ‖ = 1 := by
  have h := Complex.norm_polarCoord_symm (1,θ)
  rw [sourceDirection,LinearIsometryEquiv.norm_map]
  simpa only [Complex.polarCoord_symm_apply,Prod.fst,Prod.snd,Complex.ofReal_one,one_mul,abs_one] using h
public noncomputable def sourceSliceEnergy (μ : Measure Plane) (s θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r : ℝ, ENNReal.ofReal (‖sourceFourier μ (r • sourceNormal θ)‖^2) *
    ENNReal.ofReal (|r|^(s-1))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceFrame (θ : ℝ) (p : ℝ × ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr
    (rotation (Circle.exp θ) (Complex.measurableEquivRealProd.symm p.swap))
theorem sourceFrame_eq (θ z r : ℝ) :
    sourceFrame θ (z,r) = z • sourceNormal θ + r • sourceDirection θ := by
  ext i
  fin_cases i <;>
    simp [sourceFrame,sourceNormal,sourceDirection,rotation_apply,Circle.coe_exp,
      Complex.exp_mul_I,Complex.measurableEquivRealProd_symm_apply,
      Complex.orthonormalBasisOneI_repr_apply, -Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re] <;> ring
theorem sourceProjection_frame (θ z r : ℝ) : sourceProjection θ (sourceFrame θ (z,r)) = z := by
  rw [sourceFrame_eq]
  simp only [sourceProjection,sourceNormal,sourceDirection,PiLp.add_apply,PiLp.smul_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Complex.orthonormalBasisOneI_repr_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,add_zero,zero_add,sub_zero,smul_eq_mul]
  nlinarith [congrArg (fun x : ℝ => z*x) (Real.sin_sq_add_cos_sq θ)]
public noncomputable def projectedDensity (a : Plane → ℝ≥0∞) (θ z : ℝ) : ℝ≥0∞ :=
  ∫⁻ r : ℝ, a (sourceFrame θ (z,r))
public noncomputable def sourceAlong (θ : ℝ) (x : Plane) : ℝ :=
  Real.cos θ * x 0 + Real.sin θ * x 1
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap
public noncomputable def complexSchwartz (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM f
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform Convolution
theorem contDiff_sourceFrame (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sourceFrame θ) := by
  have h : sourceFrame θ = fun p : ℝ × ℝ =>
      p.1 • sourceNormal θ + p.2 • sourceDirection θ := by
    funext p
    exact sourceFrame_eq θ p.1 p.2
  rw [h]
  fun_prop
theorem continuous_sourceAlong (θ : ℝ) : Continuous (sourceAlong θ) := by
  unfold sourceAlong
  fun_prop
theorem sourceAlong_frame (θ z r : ℝ) : sourceAlong θ (sourceFrame θ (z,r)) = r := by
  rw [sourceFrame_eq]
  simp [sourceAlong,sourceNormal,sourceDirection,
    Complex.orthonormalBasisOneI_repr_apply,-Complex.ofReal_cos,-Complex.ofReal_sin]
  nlinarith [congrArg (fun a : ℝ => r*a) (Real.sin_sq_add_cos_sq θ)]
public noncomputable def sourceRealFiber (a : Plane → ℝ) (θ z : ℝ) : ℝ :=
  ∫ r : ℝ, a (sourceFrame θ (z,r))
theorem sourceRealFiber_compact (a : Plane → ℝ) (hc : HasCompactSupport a) (θ : ℝ) :
    HasCompactSupport (sourceRealFiber a θ) := by
  have hP : Continuous (sourceProjection θ) := by unfold sourceProjection; fun_prop
  apply HasCompactSupport.intro (hc.image hP)
  intro z hz
  apply integral_eq_zero_of_ae
  filter_upwards with r
  by_contra hn
  exact hz ⟨sourceFrame θ (z,r), subset_tsupport a hn, sourceProjection_frame θ z r⟩
theorem sourceRealFiber_smooth (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sourceRealFiber a θ) := by
  let g : ℝ → ℝ → ℝ := fun z r => a (sourceFrame θ (z,r))
  have hgs : ∀ z r, z ∈ (univ : Set ℝ) → r ∉ sourceAlong θ '' tsupport a → g z r = 0 := by
    intro z r _ hr
    by_contra hn
    exact hr ⟨sourceFrame θ (z,r), subset_tsupport a hn, sourceAlong_frame θ z r⟩
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ univ) :=
    (ha.comp (contDiff_sourceFrame θ)).contDiffOn
  have h := contDiffOn_convolution_right_with_param_comp (μ := (volume : Measure ℝ))
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ : ℝ => (0 : ℝ)) contDiffOn_const
    isOpen_univ (hc.image (continuous_sourceAlong θ)) hgs
    (f := fun _ : ℝ => (1 : ℝ)) (continuous_const.locallyIntegrable) hg
  rw [contDiffOn_univ] at h
  convert h using 1
  funext z
  simp only [convolution,ContinuousLinearMap.mul_apply',one_mul,zero_sub,g,sourceRealFiber]
  exact (integral_neg_eq_self (fun r : ℝ => a (sourceFrame θ (z,r))) volume).symm
public noncomputable def sourceSchwartzFiber (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (θ : ℝ) : 𝓢(ℝ, ℝ) :=
  (sourceRealFiber_compact a hc θ).toSchwartzMap (sourceRealFiber_smooth a hc ha θ)
@[simp] theorem sourceSchwartzFiber_apply (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (θ z : ℝ) :
    sourceSchwartzFiber a hc ha θ z = ∫ r : ℝ, a (sourceFrame θ (z,r)) := rfl
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace
public noncomputable def sourceDensityMeasure (a : Plane → ℝ) : Measure Plane :=
  volume.withDensity (fun x => ENNReal.ofReal (a x))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Convolution
public noncomputable def sourceBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Plane) where
  rIn := ε/2
  rOut := ε
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
public noncomputable def sourceMollifier (ε : ℝ) (hε : 0 < ε) : Plane → ℝ :=
  (sourceBump ε hε).normed volume
theorem sourceMollifier_nonneg (ε : ℝ) (hε : 0 < ε) (x : Plane) :
    0 ≤ sourceMollifier ε hε x := (sourceBump ε hε).nonneg_normed x
theorem sourceMollifier_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ x, sourceMollifier ε hε x) = 1 := (sourceBump ε hε).integral_normed
public instance sourceMollifier_probability (ε : ℝ) (hε : 0 < ε) :
    IsProbabilityMeasure (sourceDensityMeasure (sourceMollifier ε hε)) := by
  constructor
  rw [sourceDensityMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (f := sourceMollifier ε hε)
      ((sourceBump ε hε).integrable_normed (μ := volume))
      (Eventually.of_forall (sourceMollifier_nonneg ε hε)),sourceMollifier_integral]
  exact ENNReal.ofReal_one
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal Topology
public abbrev UnitCircle := {z : Plane // ‖z‖ = 1}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceUnitDirection (θ : ℝ) : UnitCircle :=
  ⟨sourceDirection θ,norm_sourceDirection θ⟩
public noncomputable def sourceRadialVector (x y : Plane) : Plane :=
  if y=x then sourceDirection 0 else ‖y-x‖⁻¹ • (y-x)
theorem norm_sourceRadialVector (x y : Plane) : ‖sourceRadialVector x y‖ = 1 := by
  unfold sourceRadialVector
  split_ifs with h
  · exact norm_sourceDirection _
  · exact norm_smul_inv_norm (sub_ne_zero.mpr h)
public noncomputable def sourceRadialUnit (x y : Plane) : UnitCircle :=
  ⟨sourceRadialVector x y,norm_sourceRadialVector x y⟩
public noncomputable def sourceRadialDensity (a : Plane → ℝ≥0∞) (x : Plane) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * a (x+r • sourceDirection θ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def sourceArcLength : Measure UnitCircle :=
  (volume.restrict (Ioc 0 (2*Real.pi))).map sourceUnitDirection
public instance sourceArcLength_finite : IsFiniteMeasure sourceArcLength := by
  unfold sourceArcLength
  infer_instance
public noncomputable def sourceTestNorm (q : ℝ) (γ : Measure UnitCircle) : ℝ≥0∞ :=
  ⨆ (F : BoundedContinuousFunction UnitCircle ℝ)
    (_ : eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤ 1),
      ENNReal.ofReal ‖∫ ω, F ω ∂γ‖
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def sourceDensityNorm (p : ℝ) (γ : Measure UnitCircle) : ℝ≥0∞ := by
  classical
  exact if γ ≪ sourceArcLength then
    eLpNorm (fun x => (γ.rnDeriv sourceArcLength x).toReal) (ENNReal.ofReal p) sourceArcLength
  else ∞
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
public instance unitCircle_compactSpace : CompactSpace UnitCircle := by
  apply isCompact_iff_compactSpace.mp
  have he : (fun z : Plane => ‖z‖ = 1) = (sphere (0 : Plane) 1 : Set Plane) := by
    funext z
    simp [Metric.sphere, dist_zero_right, Set.ofPred]
  rw [he]
  exact isCompact_sphere (0 : Plane) 1
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceAngularTransform (ρ : Measure Plane) (X : Set Plane) (M : ℝ)
    (b : Plane → UnitCircle → ℂ) (r : ℝ) (ω : UnitCircle) : ℂ :=
  M⁻¹ • ∫ x in X, Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ)) * b x ω ∂ρ
public noncomputable def sourceAngularMoment (U : ℝ × UnitCircle → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ‖U (r, ω)‖ₑ^2 ∂sourceArcLength
public noncomputable def sourceAngularH (a v : ℝ) (Ψ : ℝ → ℝ) (U V : ℝ × UnitCircle → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(2*(v-a))) * ∫⁻ r,
    sourceAngularMoment U r * sourceAngularMoment V r ∂sourceAngularShellMeasure v Ψ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def prefixFiber (C : Finset CellPath) (a : ℕ) (P : CellPath) : Finset CellPath := by
  classical
  exact C.filter fun q => q.take a = P
public noncomputable def prefixChildren (C : Finset CellPath) (a b : ℕ) (P : CellPath) :
    Finset CellPath := (prefixFiber C a P).image (List.take b)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def blockBin (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℕ :=
  2 ^ Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card
public noncomputable def blockProduct (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℕ := ∏ j ∈ Finset.range i, blockBin L F N B j p
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def intervalRamp (a b u : ℝ) : ℝ := min u b - min u a
public noncomputable def finiteRampProfile (d c : ℕ → ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, c i * intervalRamp (d (i+1)) (d i) u
public noncomputable def blockSlope (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℝ :=
  (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card : ℝ) /
    (N:ℝ) / ((blockDepth N B i : ℝ)-(blockDepth N B (i+1) : ℝ))
public noncomputable def regularizedProfile (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B K : ℕ) (p : CellPath) : ℝ → ℝ :=
  finiteRampProfile (fun i => (blockDepth N B i : ℝ)) (fun i => blockSlope L F N B i p) K
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def blockLogProduct (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℕ :=
  ∑ j ∈ Finset.range i,
    Nat.log 2 (labeledChildren L F (blockDepth N B (j+1)) (blockDepth N B j) p).card
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
public noncomputable def sourceProfile (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (p : CellPath) : ℝ → ℝ :=
  regularizedProfile (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B (N/B+1) p
public noncomputable def sourceClass (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (p : CellPath) : Measure Plane :=
  normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
    (regularizationLabel Q μ N B p)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def DyadicSquare.center (Q : DyadicSquare) : Plane :=
  WithLp.toLp 2 ![Q.x+Q.side/2,Q.y+Q.side/2]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def occupiedCenterCells (Q : DyadicSquare) (ν : Measure Plane)
    (p : ℕ) (x : Plane) (r : ℝ) : Finset CellPath := by
  classical
  exact (dyadicPaths p).filter fun q => 0 < ν (Q.descendant q).carrier ∧
    (Q.descendant q).center ∈ ball x r
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public def quarterTurn (v : Plane) : Plane := WithLp.toLp 2 ![-v 1,v 0]
public def planeDot (v w : Plane) : ℝ := v 0*w 0 + v 1*w 1
public noncomputable def graphA (z : ℝ) (v : Plane) : Plane := (1/2 : ℝ) • (v-z • quarterTurn v)
public noncomputable def graphB (z : ℝ) (v : Plane) : Plane := (1/2 : ℝ) • (v+z • quarterTurn v)
public noncomputable def graphDerivative (s : ℝ) (v w : Plane) : Plane :=
  (1/2 : ℝ) • (-quarterTurn v + s • quarterTurn w)
public noncomputable def graphDirection (z : ℝ) (ξ : Plane) : Plane :=
  (Real.sqrt (1+z^2))⁻¹ • (ξ+z • quarterTurn ξ)
theorem norm_quarterTurn_add (z : ℝ) (v : Plane) :
    ‖quarterTurn v + z • v‖ = Real.sqrt (1+z^2) * ‖v‖ := by
  have hs : 0 ≤ 1+z^2 := by positivity
  have hsq := Real.sq_sqrt hs
  have hv := EuclideanSpace.real_norm_sq_eq v
  have hw := EuclideanSpace.real_norm_sq_eq (quarterTurn v + z • v)
  simp [Fin.sum_univ_two,quarterTurn] at hv hw
  have he : ‖quarterTurn v + z • v‖^2 = (Real.sqrt (1+z^2)*‖v‖)^2 := by
    calc
      _ = (-v 1+z*v 0)^2+(v 0+z*v 1)^2 := hw
      _ = _ := by rw [mul_pow,hsq,hv]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp he
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def stripCount {ι : Type*} (S : Finset ι) (v : ι → Plane)
    (W : ℝ) (ω : Plane) : ℕ := by
  classical
  exact (S.filter fun i => |planeDot (v i) ω| ≤ W).card
public noncomputable def parallelTestCells (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) : Finset CellPath := by
  classical
  exact (dyadicPaths p).filter fun c => 0 < ρ (Q.descendant c).carrier ∧
    (Q.descendant c).center ∈ ball (Q.descendant P).center (10/(2:ℝ)^g)
public noncomputable def projectionTestCells (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) : Finset CellPath := by
  classical
  exact (dyadicPaths u).filter fun c => 0 < ρ (Q.descendant c).carrier ∧ c.take p = P
public noncomputable def parallelTestCount (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) : ℕ :=
  stripCount (parallelTestCells Q ρ g p P)
    (fun c => (Q.descendant c).center-(Q.descendant P).center) W (quarterTurn ω)
public noncomputable def projectionTestCount (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) : ℕ :=
  let S := projectionTestCells Q ρ p u P
  stripCount (S.product S) (fun cc => (Q.descendant cc.1).center-(Q.descendant cc.2).center) W ω
public noncomputable def parallelGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W threshold : ℝ) : Set UnitCircle :=
  {ω | (parallelTestCount Q ρ g p P W (ω:Plane):ℝ) ≤ threshold}
public noncomputable def projectionGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W threshold : ℝ) : Set UnitCircle :=
  {ω | (projectionTestCount Q ρ p u P W (ω:Plane):ℝ) ≤ threshold}
theorem quarterTurn_sub (v w : Plane) : quarterTurn (v-w) = quarterTurn v-quarterTurn w := by
  ext i
  fin_cases i <;> simp [quarterTurn]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def stripHitBound (W : ℝ) (z : Plane) : ℝ≥0∞ :=
  if z=0 then ENNReal.ofReal (2*Real.pi)
  else ENNReal.ofReal (4*Real.pi*min 1 (W/‖z‖))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def retainedClassLabels (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : Finset (List ℕ) := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  exact (L.image F).filter fun T => t ≤ classMeasure Q μ L F T univ
public noncomputable def retainedClassUnion (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : Set Plane :=
  ⋃ T ∈ retainedClassLabels Q μ N B t,
    leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Filter
open scoped Topology ENNReal
theorem fixed_polynomial_subpower (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ((4*(N:ℝ)+1)^k) ≤ ((2:ℝ)^N)^e := by
  have hb : 1 < (2:ℝ)^e := Real.one_lt_rpow (by norm_num) he
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hb).const_mul ((5:ℝ)^k)
  have hevent : ∀ᶠ N : ℕ in atTop, (5:ℝ)^k*((N:ℝ)^k/((2:ℝ)^e)^N) < 1 := by
    exact ht.eventually (gt_mem_nhds (by simp : (5:ℝ)^k*0 < (1:ℝ)))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hevent
  refine ⟨max 1 N₀,?_⟩
  intro N hN
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast ((le_max_left 1 N₀).trans hN)
  have hh := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [← mul_div_assoc] at hh
  have hp : 0 < ((2:ℝ)^e)^N := by positivity
  have hpol : (4*(N:ℝ)+1)^k ≤ (5:ℝ)^k*(N:ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hbound := hpol.trans ((div_lt_one hp).mp hh).le
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm e (N:ℝ),
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hbound
  exact hbound
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public structure RegularizedProfileData (Q : DyadicSquare) (ν : Measure Plane)
    (N B : ℕ) (δ lam : ℝ) (m : ℝ → ℝ) : Prop where
  probability : IsProbabilityMeasure ν
  continuous : Continuous m
  zero : m 0 = 0
  slope : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → 0 ≤ m v-m u ∧ m v-m u ≤ 2*(v-u)/(N:ℝ)
  affine : ∀ i < N/B+1, ∃ a b : ℝ, ∀ u : ℝ,
    (blockDepth N B (i+1):ℝ) ≤ u → u ≤ (blockDepth N B i:ℝ) → m u = a*u+b
  cells : ∀ n ≤ N, ∀ P : CellPath, P.length = n → 0 < ν (Q.descendant P).carrier →
    ((2:ℝ)^N)^(-3*lam)*((2:ℝ)^N)^(-m n) ≤ (ν (Q.descendant P).carrier).toReal ∧
    (ν (Q.descendant P).carrier).toReal ≤ ((2:ℝ)^N)^(3*lam)*((2:ℝ)^N)^(-m n)
  envelope : ∀ n ≤ N, δ*(n:ℝ)/(N:ℝ)-5*lam ≤ m n-(n:ℝ)/(N:ℝ) ∧
    m n-(n:ℝ)/(N:ℝ) ≤ (n:ℝ)/(N:ℝ)
  adjusted : ∀ u v : ℝ, 0 ≤ u → u ≤ N → 0 ≤ v → v ≤ N →
    |(m v-v/(N:ℝ))-(m u-u/(N:ℝ))| ≤ |v-u|/(N:ℝ)
  packing : ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ x : Plane, ∀ C₀ : ℝ, 0 ≤ C₀ →
    ((occupiedCenterCells Q ν p x (C₀/(2:ℝ)^g)).card:ℝ) ≤
      (4*(C₀/Q.side+1)^2)*((2:ℝ)^N)^(m p-m g+6*lam)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public structure SourceAngularBounds (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) : Prop where
  parallel : ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ P : CellPath, P.length = p →
    sourceArcLength (parallelGoodSet Q ρ g p P
      (2/(2:ℝ)^p*((2:ℝ)^N)^(1000*sig))
      (((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+2000*(lam+sig))))ᶜ ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
  projection : ∀ p u : ℕ, p ≤ u → u ≤ N → ∀ P : CellPath, P.length = p →
    sourceArcLength (projectionGoodSet Q ρ p u P
      (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
      (((2:ℝ)^N)^(m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+2000*(lam+sig))))ᶜ ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def sourceAngularWidth (N : ℕ) (sig : ℝ) (J i n : ℕ) : ℝ :=
  (2-(i:ℝ)/(J:ℝ))/(2:ℝ)^n*((2:ℝ)^N)^(1000*sig)
public noncomputable def sourceAngularRadius (N : ℕ) (sig : ℝ) (l : ℕ) : ℝ :=
  min 1 (1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig))
theorem sourceAngularRadius_pos (N : ℕ) (sig : ℝ) (l : ℕ) :
    0 < sourceAngularRadius N sig l := by unfold sourceAngularRadius; positivity
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
public noncomputable def angleBump (η : ℝ) (hη : 0 < η) : ContDiffBump (0:ℝ) :=
  ⟨η/2,η,half_pos hη,half_lt_self hη⟩
public noncomputable def thickenedIndicator (G : Set ℝ) (η : ℝ) : ℝ → ℝ :=
  (thickening (2*η) G).indicator (fun _ => 1)
public noncomputable def smoothAngleMask (G : Set ℝ) (η : ℝ) (hη : 0 < η) : ℝ → ℝ :=
  (angleBump η hη).normed volume ⋆[lsmul ℝ ℝ,volume] thickenedIndicator G η
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem sourceDirection_add_pi (θ : ℝ) :
    sourceDirection (θ+Real.pi) = -sourceDirection θ := by
  simp only [sourceDirection,Real.cos_add_pi,Real.sin_add_pi]
  rw [show ((-(Real.cos θ):ℝ):ℂ)+((-(Real.sin θ):ℝ):ℂ)*Complex.I =
      -((Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I) by push_cast; ring]
  exact map_neg _ _
theorem sourceDirection_dist_le (θ φ : ℝ) :
    dist (sourceDirection θ) (sourceDirection φ) ≤ 2*dist θ φ := by
  unfold sourceDirection
  rw [LinearIsometryEquiv.dist_map]
  have hc := Real.lipschitzWith_cos.dist_le_mul θ φ
  have hs := Real.lipschitzWith_sin.dist_le_mul θ φ
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hc hs
  rw [dist_eq_norm]
  have hh := Complex.norm_le_abs_re_add_abs_im
    ((Real.cos θ+Real.sin θ*Complex.I)-(Real.cos φ+Real.sin φ*Complex.I))
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,add_zero,Complex.sub_im,Complex.add_im,
    Complex.mul_I_im,zero_add] at hh
  exact hh.trans (by rw [Real.dist_eq]; linarith)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
public noncomputable def angleDerivativeConstant (j : ℕ) : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv j ((angleBump 1 zero_lt_one).normed volume) x‖
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def sourceTestMask (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) : ℝ → ℝ :=
  smoothAngleMask (sourceUnitDirection ⁻¹' G) (d/100) (by positivity)
public noncomputable def sourceParallelMask (N : ℕ) (sig : ℝ) (J i : ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (g p : ℕ) (P : CellPath) (T : ℝ) : ℝ → ℝ :=
  sourceTestMask (parallelGoodSet Q ρ g p P (sourceAngularWidth N sig J i p) T)
    (sourceAngularRadius N sig (p-g)) (sourceAngularRadius_pos _ _ _)
public noncomputable def sourceProjectionMask (N : ℕ) (sig : ℝ) (J i : ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (p u : ℕ) (P : CellPath) (T : ℝ) : ℝ → ℝ :=
  sourceTestMask (projectionGoodSet Q ρ p u P (sourceAngularWidth N sig J i u) T)
    (sourceAngularRadius N sig (u-p)) (sourceAngularRadius_pos _ _ _)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def sourceAngle (dir : UnitCircle) : ℝ :=
  Complex.arg (Complex.orthonormalBasisOneI.repr.symm (dir:Plane))
theorem sourceUnitDirection_sourceAngle (dir : UnitCircle) :
    sourceUnitDirection (sourceAngle dir) = dir := by
  apply Subtype.ext
  let z := Complex.orthonormalBasisOneI.repr.symm (dir:Plane)
  have hn : ‖z‖ = 1 := (Complex.orthonormalBasisOneI.repr.symm.norm_map _).trans dir.property
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hn,one_mul] at hc hs
  change Complex.orthonormalBasisOneI.repr
    ((Real.cos (Complex.arg z):ℂ)+(Real.sin (Complex.arg z):ℂ)*Complex.I) = _
  rw [hc,hs,Complex.re_add_im]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _
theorem sourceAngle_sourceUnitDirection (θ : ℝ) :
    sourceAngle (sourceUnitDirection θ) =
      Complex.arg ((Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I) := by
  simp only [sourceAngle,sourceUnitDirection,sourceDirection,LinearIsometryEquiv.symm_apply_apply]
public noncomputable def circleTestMask (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) : UnitCircle → ℝ :=
  fun dir => sourceTestMask G d hd (sourceAngle dir)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def circleAntipode (dir : UnitCircle) : UnitCircle :=
  ⟨-(dir:Plane),by simpa using dir.property⟩
theorem sourceUnitDirection_add_pi (θ : ℝ) :
    sourceUnitDirection (θ+Real.pi) = circleAntipode (sourceUnitDirection θ) := by
  apply Subtype.ext
  exact sourceDirection_add_pi θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def occupiedAnchorPaths (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ) : Finset CellPath := by
  classical
  exact (dyadicPaths n).filter fun P => 0 < ρ (Q.descendant P).carrier
public noncomputable def spatialAnchorMask (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (dir : UnitCircle) : ℝ := by
  classical
  exact ∑ P ∈ occupiedAnchorPaths Q ρ n,
    if x ∈ (Q.descendant P).carrier then circleTestMask (G P) d hd dir else 0
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def finiteArgmin (S : Finset ℕ) (f : ℕ → ℝ) : ℕ :=
  if h : S.Nonempty then Classical.choose (Finset.exists_mem_eq_inf' h f) else 0
theorem finiteArgmin_spec {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) :
    finiteArgmin S f ∈ S ∧ ∀ j ∈ S, f (finiteArgmin S f) ≤ f j := by
  rw [finiteArgmin,dif_pos hS]
  have hs := Classical.choose_spec (Finset.exists_mem_eq_inf' hS f)
  refine ⟨hs.1,?_⟩
  intro j hj
  rw [← hs.2]
  exact Finset.inf'_le f hj
public def policyBlock (N q k : ℕ) : Finset ℕ := Finset.Ico (k*q) (min ((k+1)*q) (N+1))
public noncomputable def policyRepresentative (A : ℕ → ℝ) (N q k : ℕ) : ℕ :=
  finiteArgmin (policyBlock N q k) A
public def policyBlocks (N q a t : ℕ) : Finset ℕ :=
  (Finset.range (N/q+1)).filter fun k => a+q ≤ k*q ∧ (k+1)*q ≤ t-q+1
public noncomputable def policyKey (A : ℕ → ℝ) (N q a t : ℕ) : ℕ :=
  finiteArgmin (policyBlocks N q a t) (fun k => A (policyRepresentative A N q k))
public noncomputable def policyDepth (A : ℕ → ℝ) (N q a t : ℕ) : ℕ :=
  policyRepresentative A N q (policyKey A N q a t)
theorem policyBlock_nonempty {N q k : ℕ} (hq : 0 < q) (hk : k*q ≤ N) :
    (policyBlock N q k).Nonempty := by
  apply Finset.nonempty_Ico.mpr
  have he : (k+1)*q = k*q+q := by ring
  omega
theorem policyRepresentative_spec (A : ℕ → ℝ) {N q k : ℕ} (hq : 0 < q) (hk : k*q ≤ N) :
    k*q ≤ policyRepresentative A N q k ∧ policyRepresentative A N q k < (k+1)*q ∧
      policyRepresentative A N q k ≤ N ∧
      ∀ n ∈ policyBlock N q k, A (policyRepresentative A N q k) ≤ A n := by
  have hh := finiteArgmin_spec (policyBlock_nonempty hq hk) A
  have hm := Finset.mem_Ico.mp hh.1
  refine ⟨hm.1,lt_of_lt_of_le hm.2 (min_le_left _ _),?_,hh.2⟩
  exact Nat.le_of_lt_succ (lt_of_lt_of_le hm.2 (min_le_right _ _))
theorem policyBlocks_mem {N q a t k : ℕ} (h : k ∈ policyBlocks N q a t) :
    k ≤ N/q ∧ a+q ≤ k*q ∧ (k+1)*q ≤ t-q+1 := by
  obtain ⟨hk,hl,hr⟩ := Finset.mem_filter.mp h
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hk),hl,hr⟩
theorem policy_left_block {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N) (hwide : a+100*q < t) :
    ∃ k ∈ policyBlocks N q a t, k*q ≤ a+2*q := by
  let k := (a+2*q-1)/q
  have hlo := Nat.div_mul_le_self (a+2*q-1) q
  have hhi := Nat.lt_mul_div_succ (a+2*q-1) hq
  have hprod : (k+1)*q = k*q+q := by ring
  change k*q ≤ a+2*q-1 at hlo
  have hceil : a+q ≤ k*q := by
    rw [Nat.mul_comm q] at hhi
    change a+2*q-1 < (k+1)*q at hhi
    omega
  have hend : (k+1)*q ≤ t-q+1 := by omega
  have hkn : k*q ≤ N := by omega
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hceil,hend⟩,by omega⟩
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr hkn)
theorem policyBlocks_nonempty {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N) (hwide : a+100*q < t) :
    (policyBlocks N q a t).Nonempty := by
  obtain ⟨k,hk,_⟩ := policy_left_block hq ht hwide
  exact ⟨k,hk⟩
theorem policyDepth_interior (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    (hne : (policyBlocks N q a t).Nonempty) :
    a+q ≤ policyDepth A N q a t ∧ policyDepth A N q a t ≤ t-q := by
  have hkey := (finiteArgmin_spec hne (fun k => A (policyRepresentative A N q k))).1
  have hb := policyBlocks_mem hkey
  have hrep := policyRepresentative_spec A hq ((Nat.le_div_iff_mul_le hq).mp hb.1)
  exact ⟨hb.2.1.trans hrep.1,Nat.le_of_lt_succ (hrep.2.1.trans_le hb.2.2)⟩
theorem policy_move_length (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    (hne : (policyBlocks N q a t).Nonempty) :
    let p := policyDepth A N q a t
    let l := min (p-a) (t-p)
    q ≤ l ∧ a ≤ p-l ∧ p+l ≤ t := by
  have hh := policyDepth_interior A hq hne
  dsimp only
  omega
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def policyRepresentatives (A : ℕ → ℝ) (N q : ℕ) : Finset ℕ :=
  (Finset.range (N/q+1)).image (policyRepresentative A N q)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public inductive PolicyDescriptor where
  | parallel (g p : ℕ)
  | projection (p u : ℕ)
  deriving DecidableEq
public def descriptorAnchor : PolicyDescriptor → ℕ
  | .parallel _ p => p
  | .projection p _ => p
public def descriptorLength : PolicyDescriptor → ℕ
  | .parallel g p => p-g
  | .projection p u => u-p
public noncomputable def originDescriptors (A : ℕ → ℝ) (N q b u : ℕ) : Finset PolicyDescriptor :=
  let p := policyDepth A N q b u
  let l := min (p-b) (u-p)
  (Finset.Ico (p-l) p).image (fun g => PolicyDescriptor.parallel g p) ∪
    if b+u < 2*p then {PolicyDescriptor.projection p u} else ∅
public def policyOrigins (N q a t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N+1)).product (Finset.range (N+1))).filter fun z =>
    a ≤ z.1 ∧ z.2 ≤ t ∧ z.1+100*q < z.2
public noncomputable def policyDescriptorList (A : ℕ → ℝ) (N q a t : ℕ) : Finset PolicyDescriptor :=
  (policyOrigins N q a t).biUnion (fun z => originDescriptors A N q z.1 z.2)
theorem policyOrigins_mono {N q a a' t t' : ℕ} (ha : a ≤ a') (ht : t' ≤ t) :
    policyOrigins N q a' t' ⊆ policyOrigins N q a t := by
  intro z hz
  obtain ⟨hz,ha',ht',hwide⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,ha.trans ha',ht'.trans ht,hwide⟩
theorem policyDescriptorList_mono (A : ℕ → ℝ) {N q a a' t t' : ℕ}
    (ha : a ≤ a') (ht : t' ≤ t) :
    policyDescriptorList A N q a' t' ⊆ policyDescriptorList A N q a t := by
  intro d hd
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  exact Finset.mem_biUnion.mpr ⟨z,policyOrigins_mono ha ht hz,hd⟩
theorem originDescriptor_anchor (A : ℕ → ℝ) {N q b u : ℕ} {d : PolicyDescriptor}
    (hd : d ∈ originDescriptors A N q b u) : descriptorAnchor d = policyDepth A N q b u := by
  obtain hd | hd := Finset.mem_union.mp hd
  · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hd
    rfl
  · split_ifs at hd with h
    · have he := Finset.mem_singleton.mp hd
      subst d; rfl
    · simp at hd
theorem originDescriptor_length (A : ℕ → ℝ) {N q b u : ℕ} (hq : 0 < q)
    (huN : u ≤ N) (hwide : b+100*q < u) {d : PolicyDescriptor}
    (hd : d ∈ originDescriptors A N q b u) :
    0 < descriptorLength d ∧ b ≤ descriptorAnchor d-descriptorLength d ∧
      descriptorAnchor d+descriptorLength d ≤ u := by
  have hne := policyBlocks_nonempty hq huN hwide
  have hp := policyDepth_interior A hq hne
  have hl := policy_move_length A hq hne
  obtain hd | hd := Finset.mem_union.mp hd
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hd
    have hg := Finset.mem_Ico.mp hg
    dsimp only [descriptorLength,descriptorAnchor] at *
    omega
  · split_ifs at hd with h
    · have he := Finset.mem_singleton.mp hd
      subst d
      dsimp only [descriptorLength,descriptorAnchor]
      omega
    · simp at hd
theorem originDescriptors_card (A : ℕ → ℝ) {N q b u : ℕ} (hq : 0 < q)
    (huN : u ≤ N) (hwide : b+100*q < u) : (originDescriptors A N q b u).card ≤ N+1 := by
  classical
  have hp := policyDepth_interior A hq (policyBlocks_nonempty hq huN hwide)
  unfold originDescriptors
  apply (Finset.card_union_le _ _).trans
  have hfirst : ((Finset.Ico (policyDepth A N q b u-min (policyDepth A N q b u-b)
      (u-policyDepth A N q b u)) (policyDepth A N q b u)).image
      (fun g => PolicyDescriptor.parallel g (policyDepth A N q b u))).card ≤ N := by
    apply Finset.card_image_le.trans
    rw [Nat.card_Ico]
    omega
  split_ifs <;> simp only [Finset.card_singleton,Finset.card_empty] <;> omega
theorem policyDescriptorList_card (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q) :
    (policyDescriptorList A N q a t).card ≤ (N+1)^3 := by
  classical
  calc
    _ ≤ ∑ z ∈ policyOrigins N q a t, (originDescriptors A N q z.1 z.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ policyOrigins N q a t, (N+1) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hz,_,_,hwide⟩ := Finset.mem_filter.mp hz
      have huN := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
      exact originDescriptors_card A hq huN hwide
    _ = (policyOrigins N q a t).card*(N+1) := by simp
    _ ≤ ((N+1)*(N+1))*(N+1) := by
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le _ _).trans (by simp)
    _ = (N+1)^3 := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public def ValidDescriptor (N : ℕ) : PolicyDescriptor → Prop
  | .parallel g p => g ≤ p ∧ p ≤ N
  | .projection p u => p ≤ u ∧ u ≤ N
public noncomputable def descriptorGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) : PolicyDescriptor → Set UnitCircle
  | .parallel g p => parallelGoodSet Q ρ g p P (sourceAngularWidth N sig J i p)
      (((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+2000*(lam+sig)))
  | .projection p u => projectionGoodSet Q ρ p u P (sourceAngularWidth N sig J i u)
      (((2:ℝ)^N)^(m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+2000*(lam+sig)))
public noncomputable def descriptorSpatialMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) : Plane → UnitCircle → ℝ :=
  spatialAnchorMask Q ρ (descriptorAnchor b) (fun P => descriptorGoodSet Q ρ m N lam sig J i P b)
    (sourceAngularRadius N sig (descriptorLength b)) (sourceAngularRadius_pos _ _ _)
public noncomputable def descriptorListMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor)
    (x : Plane) (dir : UnitCircle) : ℝ :=
  ∏ b ∈ S, descriptorSpatialMask Q ρ m N lam sig J i b x dir
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def symbolDerivativeConstant (B : ℕ) : ℝ :=
  1 + ∑ n ∈ Finset.range (B+1), (100:ℝ)^n * angleDerivativeConstant n
public noncomputable def normalizedMaskFactor (w : ℝ → ℝ) (d : ℝ) (k : ℕ) : ℝ → ℝ :=
  fun θ => d^k * iteratedDeriv k w θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def descriptorAngleMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) : ℝ → ℝ :=
  fun θ => descriptorSpatialMask Q ρ m N lam sig J i b x (sourceUnitDirection θ)
public noncomputable def inheritedMaskProduct {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) : ℝ → ℝ :=
  fun θ => ∏ a ∈ S, normalizedMaskFactor
    (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a))
    (sourceAngularRadius N sig (descriptorLength (b a))) (k a) θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def inheritedCircleSymbol {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) (ω : UnitCircle) : ℂ :=
  h x * (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) (sourceAngle ω):ℂ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def sourceSymbolScale (N : ℕ) (sig : ℝ) (L : ℕ) : ℝ :=
  ((2:ℝ)^N)^sig * max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*sig))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def imaginaryExponential (t : ℝ) : ℂ := Complex.exp (Complex.I*(t:ℂ))
public noncomputable def imaginaryTaylor (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹*t^k) • (Complex.I^k)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace
public noncomputable def quadraticFourierKernel (a : ℂ) (ξ : ℝ) : ℂ :=
  ((Real.pi:ℂ)/a)^(1/2:ℂ) * Complex.exp (-((2*Real.pi*ξ:ℝ):ℂ)^2/(4*a))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
public noncomputable def quadraticExpansion (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (b : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1),
    ((((k.factorial:ℝ)⁻¹*(Real.pi^2/b)^k):ℝ):ℂ)*Complex.I^k *
      (((-2*(Real.pi:ℂ)*Complex.I)^(2*k))⁻¹ * iteratedDeriv (2*k) (φ : ℝ → ℂ) 0)
public noncomputable def fresnelCoefficient (b : ℝ) : ℂ :=
  (((Real.pi/b)^(1/2:ℝ):ℝ):ℂ)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace
public noncomputable def fourierDerivativeL1 (φ : 𝓢(ℝ,ℂ)) (n : ℕ) : ℝ :=
  (∫ x : ℝ, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖)/(2*Real.pi)^n
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap
public noncomputable def spatialInnerBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Plane) :=
  ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
public noncomputable def spatialOuterBump (L : ℝ) (hL : 0 < L) : ContDiffBump (0 : Plane) :=
  ⟨L, L+1, hL, by linarith⟩
public noncomputable def spatialAnnulusKernel (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (z : Plane) : ℂ :=
  ↑(spatialOuterBump L hL z * (1-spatialInnerBump δ hδ z) * (‖z‖^j)⁻¹)
theorem spatialAnnulusKernel_smooth (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ContDiff ℝ ∞ (spatialAnnulusKernel δ L hδ hL j) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : spatialAnnulusKernel δ L hδ hL j =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [(spatialInnerBump δ hδ).eventuallyEq_one] with z hz
      simp [spatialAnnulusKernel, hz]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun z : Plane => (‖z‖^j)⁻¹) z :=
      ((contDiffAt_norm ℝ hz).pow j).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((spatialOuterBump L hL).contDiffAt.mul
        (contDiffAt_const.sub (spatialInnerBump δ hδ).contDiffAt)).mul hn)
theorem spatialAnnulusKernel_compact (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : HasCompactSupport (spatialAnnulusKernel δ L hδ hL j) := by
  exact (((spatialOuterBump L hL).hasCompactSupport.mul_right).mul_right).comp_left
    (map_zero Complex.ofRealCLM)
public noncomputable def spatialAnnulusSchwartz (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Plane, ℂ) :=
  (spatialAnnulusKernel_compact δ L hδ hL j).toSchwartzMap
    (spatialAnnulusKernel_smooth δ L hδ hL j)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
public noncomputable def spatialFourierCoeff (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Plane, ℂ) := 𝓕 (spatialAnnulusSchwartz δ L hδ hL j)
public noncomputable def spatialFourierCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ℝ := ∫ ξ, ‖spatialFourierCoeff δ L hδ hL j ξ‖
public noncomputable def spatialFourierPhase (s : ℝ) (ξ x : Plane) : ℂ :=
  Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • x))*Complex.I)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace
variable {d : ℕ}
public noncomputable def euclideanFourierPhase (v x : Space d) : ℂ :=
  Complex.exp (((-(2*Real.pi)*inner ℝ x v:ℝ):ℂ)*Complex.I)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform
variable {d : ℕ}
public noncomputable def gaussianLebesgue (d : ℕ) : Measure (Space d) :=
  (volume : Measure (Space d)).withDensity (fun x => ENNReal.ofReal (Real.exp (-(1/2:ℝ)*‖x‖^2)))
public instance gaussianLebesgue_finite : IsFiniteMeasure (gaussianLebesgue d) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (PlanarFalconer.gaussian_lebesgue_integrable (by norm_num : (0:ℝ) < 1/2))
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_ne_top
public noncomputable def gaussianVolumeNormalization (d : ℕ) : ℝ := ((2*Real.pi)^((d:ℝ)/2))⁻¹
public noncomputable def normalizedGaussianLebesgue (d : ℕ) : Measure (Space d) :=
  ENNReal.ofReal (gaussianVolumeNormalization d) • gaussianLebesgue d
public instance normalizedGaussianLebesgue_finite : IsFiniteMeasure (normalizedGaussianLebesgue d) := by
  refine ⟨?_⟩
  change ENNReal.ofReal (gaussianVolumeNormalization d)*gaussianLebesgue d univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {j : ℕ}
public noncomputable def coordinateBox (j : ℕ) (r : ℝ) : Set (Space j) :=
  {x | ∀ i, |x i| ≤ r}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def gaussianPairBandConstant : ℝ :=
  2*gaussianBandConstant+4*gaussianBandConstant^2
end Falconer
end OAI
end

open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators ContDiff FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate
open OAI.Falconer OAI.PlanarFalconer OAI.Falconer.Regularization
public class FalcCut1 : Prop where
  t0 : ∀ (m : ℝ → ℝ) (N : ℕ) (s : ℝ) {p t : ℕ}, p ≤ t → (0 : ℝ) ≤ OAI.Falconer.Regularization.profileDrop m N s p t
  t1 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N B : ℕ}, (0 : ℕ) < N → (0 : ℕ) < B → ∀ {lam s : ℝ}, (0 : ℝ) ≤ s → (↑B : ℝ) ≤ lam * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ lam → ∀ {p₀ : OAI.Falconer.Regularization.CellPath d}, p₀ ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N → ∀ {p t : ℕ}, p ≤ t → t ≤ N → ∀ {P : OAI.Falconer.Regularization.CellPath d}, List.length P = p → (0 : ENNReal) < (OAI.Falconer.Regularization.sourceClass Q μ N B p₀ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant P).carrier → ∀ (x : OAI.Falconer.Space d) (r : ℝ), (1 : ℝ) / (2 : ℝ) ^ (t - p) ≤ r → r ≤ (1 : ℝ) → (MeasureTheory.Measure.map (OAI.Falconer.Regularization.cellScaleMap p (Q.descendant P).center) (OAI.Falconer.Regularization.sourceClass Q μ N B p₀)[|(Q.descendant P).carrier] : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal ((↑(((2 : ℕ) * ⌈(2 : ℝ) + (4 : ℝ) * √(↑d : ℝ)⌉₊ + (1 : ℕ)) ^ d) : ℝ) * (2 : ℝ) ^ s * ((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.profileDrop (OAI.Falconer.Regularization.sourceProfile Q μ N B p₀) N s p t + (2 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam) * r ^ s)
  t2 : ∀ (m : ℝ → ℝ) {N : ℕ}, (0 : ℕ) < N → ∀ (s E : ℝ) {g p : ℕ}, g ≤ p → (((2 : ℝ) ^ N) ^ (m (↑p : ℝ) - m (↑g : ℝ) + E) * ((2 : ℝ) ^ g) ^ s + ∑ j ∈ Finset.range (p - g), ((2 : ℝ) ^ N) ^ (m (↑p : ℝ) - m ((↑g : ℝ) + (↑j : ℝ)) + E) * ((2 : ℝ) ^ (g + j + (1 : ℕ))) ^ s) / ((2 : ℝ) ^ p) ^ s ≤ ((1 : ℝ) + (2 : ℝ) ^ s * (↑(p - g) : ℝ)) * ((2 : ℝ) ^ N) ^ (OAI.PlanarFalconer.height (fun (n : ℕ) => m (↑n : ℝ) - s * (↑n : ℝ) / (↑N : ℝ)) g p + E)
  t3 : ∀ (d n : ℕ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ s ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), |iteratedDeriv n (fun (x : ℝ) => OAI.Falconer.chartDensityKernel d (s, x)) u| ≤ C
  t4 : ∀ (d : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.Falconer.chartDensityKernel d)
  t5 : ∀ (n : ℕ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ s ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), |iteratedDeriv n (fun (x : ℝ) => OAI.Falconer.chartLineKernel (s, x)) u| ≤ C
  t6 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OAI.Falconer.chartLineKernel
  t7 : ∀ (n : ℕ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ s ∈ Set.Icc (-1 : ℝ) (1 : ℝ), ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), |iteratedDeriv n (fun (x : ℝ) => x * OAI.Falconer.chartLineKernel (s, x)) u| ≤ C
  t8 : ∀ {j : ℕ} (r : ℝ), MeasurableSet (OAI.Falconer.coordinateBox j r)
  t9 : ∀ {j : ℕ} {r : ℝ}, (0 : ℝ) ≤ r → (MeasureTheory.MeasureSpace.volume : Set (OAI.Falconer.Space j) → ENNReal) (OAI.Falconer.coordinateBox j r) = ENNReal.ofReal (((2 : ℝ) * r) ^ j)
  t10 : ∀ {d : ℕ} (V : Submodule ℝ (OAI.Falconer.Space d)) {w : (↑(OAI.Falconer.Sphere d) : Type)} {δ : ℝ}, δ < (1 : ℝ) → w ∈ OAI.Falconer.directionSliceBand V δ → ‖NormedSpace.normalize ((V.starProjection : OAI.Falconer.Space d → OAI.Falconer.Space d) (↑w : OAI.Falconer.Space d)) - (↑w : OAI.Falconer.Space d)‖ ≤ (2 : ℝ) * δ
  t11 : ∀ {d : ℕ} (V : Submodule ℝ (OAI.Falconer.Space d)) {w : (↑(OAI.Falconer.Sphere d) : Type)} {δ : ℝ}, w ∈ OAI.Falconer.directionSliceBand V δ → (1 : ℝ) - δ ≤ ‖(V.starProjection : OAI.Falconer.Space d → OAI.Falconer.Space d) (↑w : OAI.Falconer.Space d)‖
  t12 : ∀ {η C : ℝ}, (0 : ℝ) < η → (0 : ℝ) ≤ C → ∀ (p : ℕ), ∃ (N0 : ℕ), (0 : ℕ) < N0 ∧ ∀ (N : ℕ), N0 ≤ N → C * ((↑N : ℝ) + (1 : ℝ)) ^ p ≤ Real.exp (η * (↑N : ℝ) * Real.log (2 : ℝ))
  t13 : ∀ {N : ℕ}, (0 : ℕ) < N → ∀ (x : ℝ), ((2 : ℝ) ^ N) ^ (x / (↑N : ℝ)) = (2 : ℝ) ^ x
  t14 : ∀ (A : Fin (2 : ℕ) → ℕ → ℝ) (N Q : ℕ) {d χ β ε : ℝ}, (0 : ℝ) < d → (0 : ℝ) < χ → (0 : ℝ) < β → (0 : ℝ) ≤ ε → β + ε < χ / (4 : ℝ) → (0 : ℕ) < N → (2 : ℝ) * d ≤ β * (↑N : ℝ) → (0 : ℕ) < Q → (4 : ℕ) * Q ≤ N → (∀ (i : Fin (2 : ℕ)), A i (0 : ℕ) = (0 : ℝ)) → (∀ (i : Fin (2 : ℕ)), ∀ n ≤ N, χ * (↑n : ℝ) / (↑N : ℝ) - ε ≤ A i n) → (∀ (i : Fin (2 : ℕ)) (m n : ℕ), m ≤ N → n ≤ N → |A i n - A i m| ≤ d * |(↑n : ℝ) - (↑m : ℝ)| / (↑N : ℝ)) → ∃ c < N, β * (↑N : ℝ) / ((2 : ℝ) * d) ≤ (↑c : ℝ) ∧ (↑c : ℝ) < (↑N : ℝ) / (4 : ℝ) ∧ c + Q ≤ N ∧ (∀ (i : Fin (2 : ℕ)) (n : ℕ), c ≤ n → n ≤ N → β - d / (↑N : ℝ) ≤ A i n) ∧ Min.min (OAI.PlanarFalconer.height (A (0 : Fin (2 : ℕ))) (0 : ℕ) c) (OAI.PlanarFalconer.height (A (1 : Fin (2 : ℕ))) (0 : ℕ) c) ≤ β + ε ∧ (∀ (i : Fin (2 : ℕ)), (2 : ℝ) * β - (2 : ℝ) * d / (↑N : ℝ) ≤ OAI.PlanarFalconer.potential (A i) c N Q) ∧ -A (0 : Fin (2 : ℕ)) c - A (1 : Fin (2 : ℕ)) c + Min.min (OAI.PlanarFalconer.height (A (0 : Fin (2 : ℕ))) (0 : ℕ) c) (OAI.PlanarFalconer.height (A (1 : Fin (2 : ℕ))) (0 : ℕ) c) + ((2 : ℝ) * A (0 : Fin (2 : ℕ)) c - OAI.PlanarFalconer.potential (A (0 : Fin (2 : ℕ))) c N Q + ((2 : ℝ) * A (1 : Fin (2 : ℕ)) c - OAI.PlanarFalconer.potential (A (1 : Fin (2 : ℕ))) c N Q)) / (2 : ℝ) ≤ -β + ε + (2 : ℝ) * d / (↑N : ℝ)
  t15 : ∀ (k : ℕ), (0 : ℝ) ≤ OAI.Falconer.gaussianBallConstant k
  t16 : (0 : ℝ) < OAI.Falconer.gaussianBandConstant
  t17 : (0 : ℝ) < OAI.Falconer.gaussianPairBandConstant
  t18 : ∀ {d : ℕ} (β : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure β] (v : OAI.Falconer.Space d), ∫ (u : OAI.Falconer.Space d), (↑(Real.exp ((-2 : ℝ) * ‖u - v‖ ^ (2 : ℕ))) : ℂ) * OAI.PlanarFalconer.sourceFourier β u = (↑((Real.pi / (2 : ℝ)) ^ ((↑d : ℝ) / (2 : ℝ))) : ℂ) * ∫ (x : OAI.Falconer.Space d), (↑(Real.exp (-(Real.pi ^ (2 : ℕ) / (2 : ℝ)) * ‖x‖ ^ (2 : ℕ))) : ℂ) * OAI.Falconer.euclideanFourierPhase v x ∂β
  t19 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {B K s : ℝ} {k : ℕ}, (0 : ℝ) < B → (0 : ℝ) ≤ K → s ≤ (↑k : ℝ) → (∀ (x : OAI.Falconer.Space d) (r : ℝ), (1 : ℝ) / B ≤ r → (μ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (K * r ^ s)) → ∫ (x : OAI.Falconer.Space d), ∫ (y : OAI.Falconer.Space d), Real.exp (-(B * Dist.dist x y) ^ (2 : ℕ)) ∂μ ∂μ ≤ μ.real Set.univ * (K * ((1 : ℝ) / B) ^ s * OAI.Falconer.gaussianBallConstant k)
  t20 : ∀ {j : ℕ} (L : OAI.Falconer.Space j →L[ℝ] OAI.Falconer.Space j), (LinearMap.det : (OAI.Falconer.Space j →ₗ[ℝ] OAI.Falconer.Space j) → ℝ) (↑L : OAI.Falconer.Space j →ₗ[ℝ] OAI.Falconer.Space j) ≠ (0 : ℝ) → ∀ {r : ℝ}, (0 : ℝ) ≤ r → (ProbabilityTheory.stdGaussian (OAI.Falconer.Space j) : Set (OAI.Falconer.Space j) → ENNReal) {x : OAI.Falconer.Space j | ∀ (i : Fin j), |((L : OAI.Falconer.Space j → OAI.Falconer.Space j) x).ofLp i| ≤ r} ≤ ENNReal.ofReal (OAI.Falconer.gaussianVolumeNormalization j * |((LinearMap.det : (OAI.Falconer.Space j →ₗ[ℝ] OAI.Falconer.Space j) → ℝ) (↑L : OAI.Falconer.Space j →ₗ[ℝ] OAI.Falconer.Space j))⁻¹| * ((2 : ℝ) * r) ^ j)
  t21 : ∀ {d : ℕ} (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] {B A q : ℝ} {k : ℕ}, (1 : ℝ) ≤ B → (0 : ℝ) ≤ A → q ≤ (↑k : ℝ) → (∀ᵐ (v : OAI.Falconer.Space d) ∂ρ, ‖v‖ ≤ (2 : ℝ) * B) → (∀ (x : OAI.Falconer.Space d) (r : ℝ), (1 : ℝ) ≤ r → (ρ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ q)) → ∀ (u : OAI.Falconer.Space d), ∫ (v : OAI.Falconer.Space d), Real.exp ((-2 : ℝ) * Dist.dist u v ^ (2 : ℕ)) ∂ρ ≤ Real.exp (1 : ℝ) * A * OAI.Falconer.gaussianBallConstant k * Real.exp (-‖u‖ ^ (2 : ℕ) / ((16 : ℝ) * B ^ (2 : ℕ)))
  t22 : ∀ {d : ℕ} (V : Submodule ℝ (OAI.Falconer.Space d)), MeasureTheory.Measure.map (⇑V.orthogonalProjectionOnto : OAI.Falconer.Space d → ↥V) (ProbabilityTheory.stdGaussian (OAI.Falconer.Space d)) = ProbabilityTheory.stdGaussian ↥V
  t23 : ∀ {d : ℕ} {u v : OAI.Falconer.Space d}, ‖u‖ = (1 : ℝ) → ‖v‖ = (1 : ℝ) → ∀ {r : ℝ}, (0 : ℝ) < r → (ProbabilityTheory.stdGaussian (OAI.Falconer.Space d) : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | |Inner.inner ℝ u x| ≤ r ∧ |Inner.inner ℝ v x| ≤ r} ≤ ENNReal.ofReal (OAI.Falconer.gaussianPairBandConstant * r ^ (2 : ℕ) / (‖OAI.Falconer.perpendicularPart u v‖ + r))
  t24 : ∀ {d : ℕ} {u v : OAI.Falconer.Space d}, ‖u‖ = (1 : ℝ) → ‖v‖ = (1 : ℝ) → ∀ {r : ℝ}, (0 : ℝ) ≤ r → OAI.Falconer.perpendicularPart u v ≠ (0 : OAI.Falconer.Space d) → (ProbabilityTheory.stdGaussian (OAI.Falconer.Space d) : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | |Inner.inner ℝ u x| ≤ r ∧ |Inner.inner ℝ v x| ≤ r} ≤ ENNReal.ofReal ((2 : ℝ) * OAI.Falconer.gaussianBandConstant ^ (2 : ℕ) * r ^ (2 : ℕ) / ‖OAI.Falconer.perpendicularPart u v‖)
  t25 : ∀ {d : ℕ} {u v : OAI.Falconer.Space d}, ‖u‖ = (1 : ℝ) → ‖v‖ = (1 : ℝ) → (0 : ℝ) ≤ Inner.inner ℝ u v → ∀ {r : ℝ}, (0 : ℝ) < r → (ProbabilityTheory.stdGaussian (OAI.Falconer.Space d) : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | |Inner.inner ℝ u x| ≤ r ∧ |Inner.inner ℝ v x| ≤ r} ≤ ENNReal.ofReal ((2 : ℝ) * OAI.Falconer.gaussianPairBandConstant * r ^ (2 : ℕ) / (Dist.dist u v + r))
  t26 : ∀ {d : ℕ} {w : OAI.Falconer.Space d}, ‖w‖ = (1 : ℝ) → ∀ {r : ℝ}, (0 : ℝ) ≤ r → (ProbabilityTheory.stdGaussian (OAI.Falconer.Space d) : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | |Inner.inner ℝ w x| ≤ r} ≤ ENNReal.ofReal (OAI.Falconer.gaussianBandConstant * r)
  t27 : ∀ (n : ℕ), Continuous (@OAI.Falconer.gnomonicChart n)
  t28 : ∀ {n : ℕ} (x : OAI.Falconer.Space n) (i : Fin n), (↑(OAI.Falconer.gnomonicChart x) : OAI.Falconer.Space (n + (1 : ℕ))).ofLp i.succ / (↑(OAI.Falconer.gnomonicChart x) : OAI.Falconer.Space (n + (1 : ℕ))).ofLp (0 : Fin (n + (1 : ℕ))) = x.ofLp i
  t29 : ∀ (n : ℕ), Function.Injective (@OAI.Falconer.gnomonicChart n)
  t30 : ∀ {n : ℕ} (x : OAI.Falconer.Space n), OAI.Falconer.gnomonicChart x ∈ OAI.Falconer.northHemisphere n
  t31 : ∀ {n : ℕ} (x : OAI.Falconer.Space n) (i : Fin n), (↑(OAI.Falconer.gnomonicChart x) : OAI.Falconer.Space (n + (1 : ℕ))).ofLp i.succ = ‖OAI.Falconer.northLift x‖⁻¹ * x.ofLp i
  t32 : ∀ {n : ℕ} (x : OAI.Falconer.Space n), (↑(OAI.Falconer.gnomonicChart x) : OAI.Falconer.Space (n + (1 : ℕ))).ofLp (0 : Fin (n + (1 : ℕ))) = ‖OAI.Falconer.northLift x‖⁻¹
  t33 : ∀ (n : ℕ), Continuous (@OAI.Falconer.gnomonicDensity n)
  t34 : ∀ {n : ℕ} (x : OAI.Falconer.Space n), (0 : ℝ) < OAI.Falconer.gnomonicDensity x
  t35 : ∀ {n : ℕ} (p q r : OAI.Falconer.Space n), OAI.Falconer.tripleGram (↑(OAI.Falconer.gnomonicChart p) : OAI.Falconer.Space (n + (1 : ℕ))) (↑(OAI.Falconer.gnomonicChart q) : OAI.Falconer.Space (n + (1 : ℕ))) (↑(OAI.Falconer.gnomonicChart r) : OAI.Falconer.Space (n + (1 : ℕ))) = (‖OAI.Falconer.northLift p‖⁻¹ * ‖OAI.Falconer.northLift q‖⁻¹ * ‖OAI.Falconer.northLift r‖⁻¹) ^ (2 : ℕ) * OAI.Falconer.tripleGram (OAI.Falconer.northLift p) (OAI.Falconer.northLift q) (OAI.Falconer.northLift r)
  t36 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w₁ w₂ z₁ z₂ : E}, ‖w₁‖ = (1 : ℝ) → ‖w₂‖ = (1 : ℝ) → ∀ (v₁ v₂ d₁ d₂ : E) {τ : ℝ}, τ < |Inner.inner ℝ z₁ d₁ + Inner.inner ℝ z₂ d₂| → ‖v₁ - d₁‖ + ‖w₁ - z₁‖ * ‖d₁‖ + (‖v₂ - d₂‖ + ‖w₂ - z₂‖ * ‖d₂‖) ≤ τ / (2 : ℝ) → τ / (2 : ℝ) ≤ |Inner.inner ℝ w₁ v₁ + Inner.inner ℝ w₂ v₂|
  t37 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w : E}, ‖w‖ = (1 : ℝ) → ∀ (v : E), ‖OAI.Falconer.perpendicularPart w v‖ ^ (2 : ℕ) = ‖v‖ ^ (2 : ℕ) - Inner.inner ℝ w v ^ (2 : ℕ)
  t38 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) {v : OAI.Falconer.Space d}, v ≠ (0 : OAI.Falconer.Space d) → (↑(OAI.Falconer.normalizeToSphere w₀ v) : OAI.Falconer.Space d) = NormedSpace.normalize v
  t39 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)), Measurable (OAI.Falconer.normalizeToSphere w₀)
  t40 : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] (P : E →L[ℝ] F) {x y : E}, y ≠ x → NormedSpace.normalize ((P : E → F) (NormedSpace.normalize (y - x))) = NormedSpace.normalize ((P : E → F) y - (P : E → F) x)
  t41 : ∀ {d : ℕ}, OAI.Falconer.normalizedGaussianLebesgue d = ProbabilityTheory.stdGaussian (OAI.Falconer.Space d)
  t42 : ∀ {E : Type 0} {F : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] (P : E →L[ℝ] F) {c : ℝ}, (0 : ℝ) < c → ‖P‖ ≤ (1 : ℝ) → ∀ {v w : E}, c ≤ ‖(P : E → F) v‖ → c ≤ ‖(P : E → F) w‖ → Dist.dist (NormedSpace.normalize ((P : E → F) v)) (NormedSpace.normalize ((P : E → F) w)) ≤ (2 : ℝ) / c * Dist.dist v w
  t43 : ∀ (n : ℕ), Continuous (@OAI.Falconer.northLift n)
  t44 : ∀ {n : ℕ} (x y : OAI.Falconer.Space n), Inner.inner ℝ (OAI.Falconer.northLift x) (OAI.Falconer.northLift y) = (1 : ℝ) + Inner.inner ℝ x y
  t45 : ∀ {n : ℕ} (p q r : OAI.Falconer.Space n), ‖q - p‖ ^ (2 : ℕ) * ‖r - p‖ ^ (2 : ℕ) - Inner.inner ℝ (q - p) (r - p) ^ (2 : ℕ) ≤ OAI.Falconer.tripleGram (OAI.Falconer.northLift p) (OAI.Falconer.northLift q) (OAI.Falconer.northLift r)
  t46 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (w v : E) (a : ℝ), OAI.Falconer.perpendicularPart w (a • v) = a • OAI.Falconer.perpendicularPart w v
  t47 : ∀ {d : ℕ} (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)) {v : OAI.Falconer.Space d}, v ≠ (0 : OAI.Falconer.Space d) → ∀ {W L s : ℝ}, (0 : ℝ) < W → (∀ (x : OAI.Falconer.Space d), (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) {w : (↑(OAI.Falconer.Sphere d) : Type) | Dist.dist (↑w : OAI.Falconer.Space d) x < (3 : ℝ) * W / ‖v‖} ≤ ENNReal.ofReal (L * ((3 : ℝ) * W / ‖v‖) ^ s)) → (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) {w : (↑(OAI.Falconer.Sphere d) : Type) | ‖OAI.Falconer.perpendicularPart (↑w : OAI.Falconer.Space d) v‖ ≤ W} ≤ (2 : ENNReal) * ENNReal.ofReal (L * ((3 : ℝ) * W / ‖v‖) ^ s)
  t48 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w v : E}, ‖w‖ = (1 : ℝ) → v ≠ (0 : E) → ∀ {W : ℝ}, ‖OAI.Falconer.perpendicularPart w v‖ ≤ W → ‖w - ‖v‖⁻¹ • v‖ ≤ (2 : ℝ) * W / ‖v‖ ∨ ‖w - -‖v‖⁻¹ • v‖ ≤ (2 : ℝ) * W / ‖v‖
  t49 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w₀ d : E}, ‖w₀‖ = (1 : ℝ) → ∀ {τ : ℝ}, (0 : ℝ) < τ → τ < ‖OAI.Falconer.perpendicularPart w₀ d‖ → ∃ (t : E), ‖t‖ = (1 : ℝ) ∧ Inner.inner ℝ w₀ t = (0 : ℝ) ∧ ∀ (y v : E) (u : ℝ), Inner.inner ℝ w₀ y = (0 : ℝ) → ‖y + u • t‖ ≤ (1 : ℝ) → ‖v - d‖ + (4 : ℝ) * ‖y + u • t‖ * ‖d‖ ≤ τ / (2 : ℝ) → τ / (4 : ℝ) ≤ |deriv (fun (x : ℝ) => Inner.inner ℝ (OAI.Falconer.normalizedLine (w₀ + y) t x) v) u|
  t50 : ∀ {δ ρ : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ ρ → ∀ (S : Finset (OAI.Falconer.Space (2 : ℕ))), S.Nonempty → OAI.Falconer.FiniteSeparatedAt δ S → ∃ P ⊆ S, P.Nonempty ∧ OAI.Falconer.FiniteSeparatedAt ρ P ∧ (↑S.card : ℝ) ≤ ((2 : ℝ) * ρ / δ + (1 : ℝ)) ^ (2 : ℕ) * (↑P.card : ℝ)
  t51 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (v : OAI.Falconer.Space d), OAI.PlanarFalconer.sourceFourier μ v = ∫ (x : OAI.Falconer.Space d), OAI.Falconer.euclideanFourierPhase v x ∂μ
  t52 : ∀ {d : ℕ} (e : OAI.Falconer.Space d ≃ₗᵢ[ℝ] OAI.Falconer.Space d), MeasureTheory.MeasurePreserving (OAI.Falconer.sphereMap e) (OAI.Falconer.sphereMeasure d) (OAI.Falconer.sphereMeasure d)
  t53 : ∀ {d : ℕ} (e : OAI.Falconer.Space d ≃ₗᵢ[ℝ] OAI.Falconer.Space d) (f : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), f (OAI.Falconer.sphereMap e w) ∂OAI.Falconer.sphereMeasure d = ∫ (w : (↑(OAI.Falconer.Sphere d) : Type)), f w ∂OAI.Falconer.sphereMeasure d
  t54 :     ∀ {δ s t K m M : ℝ},
      (0 : ℝ) < δ →
        (0 : ℝ) ≤ s →
          s ≤ (2 : ℝ) →
            (0 : ℝ) ≤ t →
              t ≤ (2 : ℝ) →
                (1 : ℝ) ≤ K →
                  (0 : ℝ) < m →
                    ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))),
                      P.Nonempty →
                        OAI.Falconer.InBoundedLineChart P →
                          OAI.Falconer.FiniteSeparatedAt δ P →
                            OAI.Falconer.NormalizedFiniteBallBound δ t K P →
                              (∀ p ∈ P, m ≤ (↑(V p).card : ℝ) ∧ (↑(V p).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (V p) ∧ OAI.Falconer.FiniteSeparatedAt δ (V p) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (V p) ∧ ∀ l ∈ V p, OAI.Falconer.TubeIncident δ p l) →
                                ∃ R ⊆ P,
                                  R.Nonempty ∧
                                    (↑P.card : ℝ) ≤ (81 : ℝ) * (↑R.card : ℝ) ∧
                                      have Q := Finset.image OAI.Falconer.planarSquash R;
                                      OAI.Falconer.InBoundedLineChart Q ∧ OAI.Falconer.FiniteSeparatedAt (δ / (4 : ℝ)) Q ∧ OAI.Falconer.NormalizedFiniteBallBound (δ / (4 : ℝ)) t ((20736 : ℝ) * K) Q ∧ ∃ (W : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ p ∈ R, W p ⊆ V p) ∧ (∀ q ∈ Q, m / (81 : ℝ) ≤ (↑(OAI.Falconer.squashedPencils W q).card : ℝ) ∧ (↑(OAI.Falconer.squashedPencils W q).card : ℝ) ≤ M ∧ OAI.Falconer.InBoundedLineChart (OAI.Falconer.squashedPencils W q) ∧ OAI.Falconer.FiniteSeparatedAt (δ / (4 : ℝ)) (OAI.Falconer.squashedPencils W q) ∧ OAI.Falconer.NormalizedFiniteBallBound (δ / (4 : ℝ)) s ((20736 : ℝ) * K) (OAI.Falconer.squashedPencils W q) ∧ ∀ l ∈ OAI.Falconer.squashedPencils W q, |l.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident (δ / (4 : ℝ)) q l) ∧ (↑(Q.biUnion (OAI.Falconer.squashedPencils W)).card : ℝ) ≤ (↑(P.biUnion V).card : ℝ)
  t55 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w h : E}, ‖w‖ = (1 : ℝ) → Inner.inner ℝ w h = (0 : ℝ) → w + h ≠ (0 : E)
  t56 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w y t : E}, ‖w‖ = (1 : ℝ) → ‖t‖ = (1 : ℝ) → Inner.inner ℝ w y = (0 : ℝ) → Inner.inner ℝ w t = (0 : ℝ) → Inner.inner ℝ y t = (0 : ℝ) → ∀ (u : ℝ), ‖w + y + u • t‖ ^ (2 : ℕ) = (1 : ℝ) + ‖y‖ ^ (2 : ℕ) + u ^ (2 : ℕ)
  t57 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (n : ℕ), ∃ (B : ℝ), (0 : ℝ) ≤ B ∧ ∀ (w y t v : E), ‖w‖ = (1 : ℝ) → ‖t‖ = (1 : ℝ) → Inner.inner ℝ w y = (0 : ℝ) → Inner.inner ℝ w t = (0 : ℝ) → Inner.inner ℝ y t = (0 : ℝ) → ‖y‖ ≤ (1 : ℝ) → ∀ u ∈ Set.Icc (-1 : ℝ) (1 : ℝ), |iteratedDeriv n (fun (x : ℝ) => Inner.inner ℝ (OAI.Falconer.normalizedLine (w + y) t x) v) u| ≤ B * ‖v‖
  t58 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w y t : E}, ‖w‖ = (1 : ℝ) → ‖t‖ = (1 : ℝ) → Inner.inner ℝ w y = (0 : ℝ) → Inner.inner ℝ w t = (0 : ℝ) → Inner.inner ℝ y t = (0 : ℝ) → ∀ (v : E), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun (u : ℝ) => Inner.inner ℝ (OAI.Falconer.normalizedLine (w + y) t u) v
  t59 : ∀ {δ ρ s K a b : ℝ}, (0 : ℝ) < δ → (0 : ℝ) ≤ ρ → (1 : ℝ) ≤ K → (0 : ℝ) < a → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))) (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ x ∈ P, a ≤ (↑(V x).card : ℝ) ∧ (↑(V x).card : ℝ) ≤ b ∧ OAI.Falconer.FiniteSeparatedAt δ (V x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (V x)) → ∃ (U : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), ∀ x ∈ P, U x ⊆ V x ∧ a / ((2 : ℝ) * ρ / δ + (1 : ℝ)) ^ (2 : ℕ) ≤ (↑(U x).card : ℝ) ∧ (↑(U x).card : ℝ) ≤ b ∧ OAI.Falconer.FiniteSeparatedAt ρ (U x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s (K * ((2 : ℝ) * ρ / δ + (1 : ℝ)) ^ (2 : ℕ)) (U x)
  t60 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] (a b c : E), (0 : ℝ) ≤ OAI.Falconer.tripleGram a b c
  t61 : ∀ {κ s t : ℝ}, (0 : ℝ) < κ → κ ≤ (1 / 100 : ℝ) → κ ≤ s → s ≤ (1 : ℝ) - (8 : ℝ) * κ → s + (8 : ℝ) * κ ≤ t → ∃ (B : ℕ), (0 : ℕ) < B ∧ Even B ∧ ∃ (lam : ℝ) (ζ : ℝ), (0 : ℝ) < lam ∧ (0 : ℝ) < ζ ∧ ∃ (M : ℕ), (0 : ℕ) < M ∧ ∀ (m : ℕ), M ≤ m → ∀ (Q : OAI.Falconer.DyadicCube (2 : ℕ)), Q.side = (1 : ℝ) → Q.center = (0 : OAI.Falconer.Space (2 : ℕ)) → ∀ (δ K a b : ℝ), (0 : ℝ) < δ → (1 : ℝ) ≤ K → (0 : ℝ) < a → (16 : ℝ) * δ ≤ (1 : ℝ) / (2 : ℝ) ^ (m * B) → K * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (lam / (4 : ℝ) * (↑(m * B) : ℝ)) → K * (4 : ℝ) ^ s ≤ (2 : ℝ) ^ (lam * (↑(m * B) : ℝ)) → b ≤ (2 : ℝ) ^ (lam * (↑(m * B) : ℝ)) * a → ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → (∀ x ∈ P, x ∈ Q.carrier) → OAI.Falconer.FiniteSeparatedAt ((2 : ℝ) / (2 : ℝ) ^ (m * B)) P → OAI.Falconer.NormalizedFiniteBallBound δ t K P → ∀ (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ x ∈ P, a ≤ (↑(V x).card : ℝ) ∧ (↑(V x).card : ℝ) ≤ b ∧ OAI.Falconer.InBoundedLineChart (V x) ∧ OAI.Falconer.FiniteSeparatedAt ((1 : ℝ) / (2 : ℝ) ^ (m * B)) (V x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (V x) ∧ ∀ u ∈ V x, |u.ofLp (0 : Fin (2 : ℕ))| ≤ (1 / 2 : (fun (x : Fin (2 : ℕ)) => ℝ) (0 : Fin (2 : ℕ))) ∧ OAI.Falconer.TubeIncident δ x u) → (2 : ℝ) ^ ((s + ζ) * (↑(m * B) : ℝ)) ≤ (↑(P.biUnion V).card : ℝ) / a
  t62 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] {w u : E}, ‖w‖ = (1 : ℝ) → ‖u‖ = (1 : ℝ) → (0 : ℝ) ≤ Inner.inner ℝ w u → ‖w - u‖ ≤ (2 : ℝ) * ‖OAI.Falconer.perpendicularPart w u‖
  t63 : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ), (∀ (i j : Fin d), |M i j| ≤ (1 : ℝ)) → ∀ (i j : Fin d), |M⁻¹ i j| ≤ (↑d.factorial : ℝ) / |M.det|
  t64 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → Q.center ∈ Q.carrier
  t65 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (p q : OAI.PlanarFalconer.CellPath), Q.descendant (p ++ q) = (Q.descendant p).descendant q
  t66 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (p : OAI.PlanarFalconer.CellPath) (a : ℕ), (Q.descendant p).carrier ⊆ (Q.descendant (List.take a p)).carrier
  t67 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → ∀ (u v : ℝ), (0 : ℝ) ≤ u → u ≤ (↑N : ℝ) → (0 : ℝ) ≤ v → v ≤ (↑N : ℝ) → |m v - v / (↑N : ℝ) - (m u - u / (↑N : ℝ))| ≤ |v - u| / (↑N : ℝ)
  t68 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → ∀ i < N / B + (1 : ℕ), ∃ (a : ℝ) (b : ℝ), ∀ (u : ℝ), (↑(OAI.PlanarFalconer.blockDepth N B (i + (1 : ℕ))) : ℝ) ≤ u → u ≤ (↑(OAI.PlanarFalconer.blockDepth N B i) : ℝ) → m u = a * u + b
  t69 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → ∀ n ≤ N, ∀ (P : OAI.PlanarFalconer.CellPath), List.length P = n → (0 : ENNReal) < (ν : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant P).carrier → ((2 : ℝ) ^ N) ^ ((-3 : ℝ) * lam) * ((2 : ℝ) ^ N) ^ (-m (↑n : ℝ)) ≤ ((ν : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant P).carrier).toReal ∧ ((ν : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant P).carrier).toReal ≤ ((2 : ℝ) ^ N) ^ ((3 : ℝ) * lam) * ((2 : ℝ) ^ N) ^ (-m (↑n : ℝ))
  t70 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → Continuous m
  t71 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → ∀ n ≤ N, δ * (↑n : ℝ) / (↑N : ℝ) - (5 : ℝ) * lam ≤ m (↑n : ℝ) - (↑n : ℝ) / (↑N : ℝ) ∧ m (↑n : ℝ) - (↑n : ℝ) / (↑N : ℝ) ≤ (↑n : ℝ) / (↑N : ℝ)
  t72 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → ∀ (g p : ℕ), g ≤ p → p ≤ N → ∀ (x : OAI.PlanarFalconer.Plane) (C₀ : ℝ), (0 : ℝ) ≤ C₀ → (↑(OAI.PlanarFalconer.occupiedCenterCells Q ν p x (C₀ / (2 : ℝ) ^ g)).card : ℝ) ≤ (4 : ℝ) * (C₀ / Q.side + (1 : ℝ)) ^ (2 : ℕ) * ((2 : ℝ) ^ N) ^ (m (↑p : ℝ) - m (↑g : ℝ) + (6 : ℝ) * lam)
  t73 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → MeasureTheory.IsProbabilityMeasure ν
  t74 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → ∀ (u v : ℝ), (0 : ℝ) ≤ u → u ≤ v → v ≤ (↑N : ℝ) → (0 : ℝ) ≤ m v - m u ∧ m v - m u ≤ (2 : ℝ) * (v - u) / (↑N : ℝ)
  t75 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}, OAI.PlanarFalconer.RegularizedProfileData Q ν N B δ lam m → m (0 : ℝ) = (0 : ℝ)
  t76 : ∀ (θ : ℝ) {z : OAI.PlanarFalconer.Plane}, z ≠ (0 : OAI.PlanarFalconer.Plane) → |OAI.PlanarFalconer.sourceProjection θ z| = ‖z‖ * |Real.sin (θ - OAI.PlanarFalconer.planePhase z)|
  t77 :     ∀ (Q : OAI.PlanarFalconer.DyadicSquare),
      Q.side = (1 : ℝ) →
        ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ],
          (μ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal) →
            ∀ {δ C lam sig : ℝ},
              (0 : ℝ) ≤ C →
                (0 : ℝ) < lam →
                  (0 : ℝ) < sig →
                    (∀ (x : OAI.PlanarFalconer.Plane), ∀ r > (0 : ℝ), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ ((1 : ℝ) + δ))) →
                      ∃ (H : ℕ) (N₀ : ℕ),
                        (0 : ℕ) < H ∧
                          (↑H : ℝ) ≤ (1 : ℝ) / lam + (2 : ℝ) ∧
                            ∀ N ≥ N₀,
                              have B := N / H;
                              have t := ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-lam));
                              have L := OAI.PlanarFalconer.regularizationLeaves Q μ N;
                              have F := OAI.PlanarFalconer.regularizationLabel Q μ N B;
                              (OAI.PlanarFalconer.retainedClassLabels Q μ N B t).card ≤ ((4 : ℕ) * N + (1 : ℕ)) ^ ((2 : ℕ) * H + (1 : ℕ)) ∧ (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.retainedClassUnion Q μ N B t)ᶜ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-2 : ℝ)) + (↑(((4 : ℕ) * N + (1 : ℕ)) ^ ((2 : ℕ) * H + (1 : ℕ))) : ENNReal) * t ∧ ∀ T ∈ OAI.PlanarFalconer.retainedClassLabels Q μ N B t, t ≤ (OAI.PlanarFalconer.classMeasure Q μ L F T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ ∧ ∃ (m : ℝ → ℝ), OAI.PlanarFalconer.RegularizedProfileData Q (OAI.PlanarFalconer.normalizedClass Q μ L F T) N B δ lam m ∧ OAI.PlanarFalconer.SourceAngularBounds Q (OAI.PlanarFalconer.normalizedClass Q μ L F T) m N lam sig
  t78 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane), (ρ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal) → ∀ (n : ℕ), ∀ᵐ (x : OAI.PlanarFalconer.Plane) ∂ρ, ∃ P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier
  t79 : ∀ {v : ℝ}, (0 : ℝ) < v → v < (1 : ℝ) → OAI.PlanarFalconer.angularEnergyConstant v < ⊤
  t80 : ∀ (V C : ℕ → ℝ) (n : ℕ), (∀ k < n, V k + C k ≤ V (k + (1 : ℕ))) → ∑ k ∈ Finset.range n, C k ≤ V n - V (0 : ℕ)
  t81 : ∀ (G : Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d) (θ : ℝ), OAI.PlanarFalconer.circleTestMask G d hd (OAI.PlanarFalconer.sourceUnitDirection θ) = OAI.PlanarFalconer.sourceTestMask G d hd θ
  t82 : ∀ (G : Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d) {dir : OAI.PlanarFalconer.UnitCircle}, dir ∈ G → OAI.PlanarFalconer.circleTestMask G d hd dir = (1 : ℝ)
  t83 : ∀ (G : Set OAI.PlanarFalconer.UnitCircle), MeasurableSet G → ∀ (d : ℝ) (hd : (0 : ℝ) < d), (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) {dir : OAI.PlanarFalconer.UnitCircle | OAI.PlanarFalconer.circleTestMask G d hd dir ≠ (1 : ℝ)} ≤ (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) Gᶜ
  t84 : ∀ (φ : SchwartzMap ℝ ℂ) {a b C : ℝ}, a ≤ b → tsupport (⇑φ : ℝ → ℂ) ⊆ Set.Icc a b → ∀ (n : ℕ), (∀ (x : ℝ), ‖iteratedDeriv n (⇑φ : ℝ → ℂ) x‖ ≤ C) → ∫ (x : ℝ), ‖iteratedDeriv n (⇑φ : ℝ → ℂ) x‖ ≤ C * (b - a)
  t85 : ∀ (φ : SchwartzMap ℝ ℂ) {a b C D : ℝ}, a ≤ b → tsupport (⇑φ : ℝ → ℂ) ⊆ Set.Icc a b → ∀ (n : ℕ), (∀ (x : ℝ), ‖iteratedDeriv n (⇑φ : ℝ → ℂ) x‖ ≤ C * D ^ n) → OAI.PlanarFalconer.fourierDerivativeL1 φ n ≤ C * (b - a) * D ^ n / ((2 : ℝ) * Real.pi) ^ n
  t86 : ∀ {f : ℝ → ℂ} {a z C D ξ : ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Set.Icc a z → a ≤ z → ξ ≠ (0 : ℝ) → ∀ (n : ℕ), (∀ (x : ℝ), ‖iteratedDeriv n f x‖ ≤ C * D ^ n) → ‖∫ (x : ℝ), Complex.exp ((-2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x : ℂ) * (↑ξ : ℂ)) * f x‖ ≤ C * (z - a) * D ^ n / (((2 : ℝ) * Real.pi) ^ n * ‖ξ‖ ^ n)
  t87 : ∀ {f : ℝ → ℂ} {a b : ℝ}, tsupport f ⊆ Set.Icc a b → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∃ (φ : SchwartzMap ℝ ℂ), (⇑φ : ℝ → ℂ) = f
  t88 : ∀ (f : ℝ → ℂ) (n : ℕ), tsupport (iteratedDeriv n f) ⊆ tsupport f
  t89 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ ν : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ], μ ≤ ν → ∀ {q : ENNReal}, (1 : ENNReal) ≤ q → ∀ [inst_2 : Fact ((1 : ENNReal) ≤ q)], Continuous fun (f : ↥(MeasureTheory.Lp ℝ q ν)) => ∫ (x : X), (↑(↑f : X →ₘ[ν] ℝ) : X → ℝ) x ∂μ
  t90 : Continuous OAI.PlanarFalconer.sourceDirection
  t91 : Continuous OAI.PlanarFalconer.sourceUnitDirection
  t92 : ∀ {V : Type 0} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [BorelSpace V] (μ : MeasureTheory.Measure V) [MeasureTheory.SFinite μ] (h : V → ENNReal), Measurable h → ∀ {D p q u t : ℝ}, p.HolderConjugate q → (0 : ℝ) < u → (0 : ℝ) < D → u * p < t → ∫⁻ (x : V), h x ^ q ∂μ = (1 : ENNReal) → (∀ᵐ (z : V × V) ∂μ.prod μ, Dist.dist z.1 z.2 ≤ D) → OAI.PlanarFalconer.rieszEnergyOn (μ.withDensity h) u ≤ (ENNReal.ofReal (D ^ (t - u * p)) * OAI.PlanarFalconer.rieszEnergyOn μ t) ^ ((1 : ℝ) / p)
  t93 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor) (x : OAI.PlanarFalconer.Plane), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.descriptorAngleMask Q ρ m N lam sig J i b x)
  t94 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : OAI.PlanarFalconer.CellPath) (b : OAI.PlanarFalconer.PolicyDescriptor) (dir : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.circleAntipode dir ∈ OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J i P b ↔ dir ∈ OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J i P b
  t95 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ), OAI.PlanarFalconer.SourceAngularBounds Q ρ m N lam sig → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, OAI.PlanarFalconer.ValidDescriptor N b → ∀ {P : OAI.PlanarFalconer.CellPath}, List.length P = OAI.PlanarFalconer.descriptorAnchor b → (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) (OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J (0 : ℕ) P b)ᶜ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(lam + sig)))
  t96 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset OAI.PlanarFalconer.PolicyDescriptor) (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x (OAI.PlanarFalconer.circleAntipode dir) = OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x dir
  t97 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset OAI.PlanarFalconer.PolicyDescriptor) (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), (0 : ℝ) ≤ OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x dir ∧ OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S x dir ≤ (1 : ℝ)
  t98 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (t : ℝ), (OAI.PlanarFalconer.differenceEnergyMeasure μ t : Set (OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) → ENNReal) Set.univ = OAI.PlanarFalconer.rieszEnergyOn μ t
  t99 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (n : ℕ) (x : OAI.PlanarFalconer.Plane) {r C₀ : ℝ}, (0 : ℝ) ≤ C₀ → r ≤ C₀ * (Q.side / (2 : ℝ) ^ n) → (↑(OAI.PlanarFalconer.cellsMeeting Q n x r).card : ℝ) ≤ (4 : ℝ) * (C₀ + (1 : ℝ)) ^ (2 : ℕ)
  t100 : ∀ (n : ℕ), (0 : ℝ) < OAI.PlanarFalconer.energyScale n
  t101 : ∀ (n : ℕ) (u s C : ℝ), (OAI.PlanarFalconer.energyScale n / (2 : ℝ)) ^ (-u) * (C * ((2 : ℝ) * OAI.PlanarFalconer.energyScale n) ^ s) = (1 / 2 : ℝ) ^ (-u) * C * (2 : ℝ) ^ s * ((1 / 2 : ℝ) ^ (s - u)) ^ n
  t102 : ∀ (B : ℕ → ℝ) {c N : ℕ} {β δ lam : ℝ}, (0 : ℝ) < (↑N : ℝ) → (0 : ℝ) < δ → β = δ / (10 : ℝ) → lam < δ / (1000 : ℝ) → (2 : ℝ) ≤ β * (↑N : ℝ) → c < N → B c ≤ β → β < B (c + (1 : ℕ)) → δ * ((↑c : ℝ) / (↑N : ℝ)) - (5 : ℝ) * lam ≤ B c → B (c + (1 : ℕ)) ≤ (↑(c + (1 : ℕ)) : ℝ) / (↑N : ℝ) → β * (↑N : ℝ) / (2 : ℝ) ≤ (↑c : ℝ) ∧ (↑c : ℝ) < (↑N : ℝ) / (4 : ℝ)
  t103 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (F : X → ENNReal), Measurable F → ∀ {p q : ℝ}, p.HolderConjugate q → ∀ {B : ENNReal}, B ≠ ⊤ → (∀ (x : X), F x ≤ B) → ∫⁻ (x : X), F x ^ p ∂μ ≠ (0 : ENNReal) → ∫⁻ (x : X), F x ^ p ∂μ ≠ ⊤ → ∃ (h : X → ENNReal), Measurable h ∧ (∃ (C : ENNReal), C ≠ ⊤ ∧ ∀ (x : X), h x ≤ C) ∧ ∫⁻ (x : X), h x ^ q ∂μ = (1 : ENNReal) ∧ ∫⁻ (x : X), F x * h x ∂μ = (∫⁻ (x : X), F x ^ p ∂μ) ^ ((1 : ℝ) / p)
  t104 : ∀ (μ : MeasureTheory.ProbabilityMeasure OAI.PlanarFalconer.Plane) [MeasureTheory.NullSingletonClass (↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane)], ∃ x ∈ (↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane).support, ∃ y ∈ (↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane).support, x ≠ y
  t105 : ∀ {L r : ℝ}, (0 : ℝ) < L → (0 : ℝ) < r → r ≤ L → ∃ (n : ℕ), r ≤ L / (2 : ℝ) ^ n ∧ L / (2 : ℝ) ^ n < (2 : ℝ) * r
  t106 : ∀ (E : Set OAI.PlanarFalconer.Plane), IsCompact E → (1 : ENNReal) < dimH E → ∃ (δ : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ ∃ (ζ : MeasureTheory.ProbabilityMeasure OAI.PlanarFalconer.Plane), ((↑ζ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) Eᶜ = (0 : ENNReal) ∧ MeasureTheory.NullSingletonClass (↑ζ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) ∧ ∃ (C : ℝ), (0 : ℝ) < C ∧ OAI.PlanarFalconer.BallBound (↑ζ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) ((1 : ℝ) + δ) C ∧ ∀ (u : ℝ), (0 : ℝ) < u → u < (1 : ℝ) + δ → OAI.PlanarFalconer.rieszEnergy (↑ζ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) u < ⊤
  t107 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) (F : X → ENNReal), Measurable F → ∀ {p q : ℝ}, p.HolderConjugate q → ∫⁻ (x : X), F x ^ p ∂μ ≠ (0 : ENNReal) → ∫⁻ (x : X), F x ^ p ∂μ ≠ ⊤ → ∃ (h : X → ENNReal), Measurable h ∧ ∫⁻ (x : X), h x ^ q ∂μ = (1 : ENNReal) ∧ ∫⁻ (x : X), F x * h x ∂μ = (∫⁻ (x : X), F x ^ p ∂μ) ^ ((1 : ℝ) / p)
  t108 : ∀ {V : Type 0} [inst : MeasurableSpace V] (μ : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ] (h : V → ENNReal), Measurable h → ∀ {p q : ℝ}, p.HolderConjugate q → ∫⁻ (x : V), h x ^ q ∂μ = (1 : ENNReal) → MeasureTheory.IsFiniteMeasure (μ.withDensity h)
  t109 : ∀ {lam : ℝ}, (0 : ℝ) < lam → ∀ (C : ℝ), ∃ (N₀ : ℕ), ∀ N ≥ N₀, C ≤ ((2 : ℝ) ^ N) ^ lam
  t110 : ∀ (C : ℝ), (0 : ℝ) ≤ C → ∀ {e : ℝ}, (0 : ℝ) < e → ∃ (N₀ : ℕ), ∀ N ≥ N₀, C * ((1 : ℝ) + (2 : ℝ) * (↑N : ℝ)) ≤ ((2 : ℝ) ^ N) ^ e
  t111 : ∀ {V : Type 0} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] {b : ℝ}, (0 : ℝ) < b → MeasureTheory.Integrable (fun (ξ : V) => Real.exp (-b * ‖ξ‖ ^ (2 : ℕ))) MeasureTheory.MeasureSpace.volume
  t112 : ∀ {V : Type 0} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] (μ : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ] {b : ℝ}, (0 : ℝ) < b → ∫ (ξ : V), Real.exp (-b * ‖ξ‖ ^ (2 : ℕ)) * ‖OAI.PlanarFalconer.sourceFourier μ ξ‖ ^ (2 : ℕ) = (Real.pi / b) ^ ((↑(Module.finrank ℝ V) : ℝ) / (2 : ℝ)) * ∫ (x : V), ∫ (y : V), Real.exp (-(Real.pi ^ (2 : ℕ) / b) * ‖x - y‖ ^ (2 : ℕ)) ∂μ ∂μ
  t113 : ∀ {V : Type 0} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] (μ : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ] {b : ℝ}, (0 : ℝ) < b → MeasureTheory.Integrable (fun (ξ : V) => Real.exp (-b * ‖ξ‖ ^ (2 : ℕ)) * ‖OAI.PlanarFalconer.sourceFourier μ ξ‖ ^ (2 : ℕ)) MeasureTheory.MeasureSpace.volume
  t114 : ∀ (z s S : ℝ) (ξ v w : OAI.PlanarFalconer.Plane), ‖ξ‖ = (1 : ℝ) → (0 : ℝ) ≤ S → √((1 : ℝ) + z ^ (2 : ℕ)) ≤ (4 : ℝ) → ‖OAI.PlanarFalconer.graphA z v + s • OAI.PlanarFalconer.graphB z w‖ ≤ S → |OAI.PlanarFalconer.planeDot ξ (OAI.PlanarFalconer.graphDerivative s v w)| ≤ S → |OAI.PlanarFalconer.planeDot (OAI.PlanarFalconer.quarterTurn (OAI.PlanarFalconer.graphDirection z ξ)) v| ≤ (5 : ℝ) * S
  t115 : ∀ (A : ℕ → ℝ) {a p : ℕ}, a ≤ p → (0 : ℝ) ≤ OAI.PlanarFalconer.height A a p
  t116 : ∀ (n : ℕ) (t : ℝ), ‖iteratedDeriv n OAI.PlanarFalconer.imaginaryExponential t‖ = (1 : ℝ)
  t117 : ∀ (n : ℕ) {t : ℝ}, (0 : ℝ) ≤ t → ‖OAI.PlanarFalconer.imaginaryExponential t - OAI.PlanarFalconer.imaginaryTaylor n t‖ ≤ t ^ (n + (1 : ℕ)) / (↑n.factorial : ℝ)
  t118 : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane) (θ : ℝ), OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection θ) = h x * (↑(OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i (fun (x_1 : ι) => x) θ) : ℂ)
  t119 : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun (θ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection θ)
  t120 : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane) (j : ℕ) (θ : ℝ), ‖iteratedDeriv j (fun (φ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection φ)) θ‖ = ‖h x‖ * ‖iteratedDeriv j (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i fun (x_1 : ι) => x) θ‖
  t121 : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane), Function.Periodic (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x) Real.pi
  t122 : ∀ {ι : Type 0} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane) {a : ι}, a ∈ S → ∀ (j : ℕ), tsupport (iteratedDeriv j (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x)) ⊆ tsupport (OAI.PlanarFalconer.descriptorAngleMask Q ρ m N lam sig J i (b a) (x a))
  t123 : ∀ {ι : Type 0} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane) (K : ℕ), ∑ a ∈ S, k a ≤ K → ∀ (θ : ℝ), ‖OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x θ‖ ≤ OAI.PlanarFalconer.symbolDerivativeConstant K ^ K
  t124 : ∀ {ι : Type 0} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : OAI.PlanarFalconer.CellPath) (h : OAI.PlanarFalconer.Plane → ℂ) (K : ℕ), ∑ a ∈ S, k a ≤ K → ∀ {z : OAI.PlanarFalconer.Plane}, z ∈ (Q.descendant P).carrier → ∀ (M r : ℝ) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.sourceAngularTransform ρ (Q.descendant P).carrier M (OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h) r ω_‖ₑ ≤ ENNReal.ofReal (OAI.PlanarFalconer.symbolDerivativeConstant K ^ K) * ‖OAI.PlanarFalconer.sourceAngularTransform ρ (Q.descendant P).carrier M (OAI.PlanarFalconer.inheritedCircleSymbol ({a ∈ S | List.length P < OAI.PlanarFalconer.descriptorAnchor (b a)}) b k Q ρ m N lam sig J i h) r ω_‖ₑ
  t125 : ∀ (A : ℕ → ℝ) {a t : ℕ}, a ≤ t → ∃ (i : ℕ), a ≤ i ∧ i ≤ t ∧ OAI.PlanarFalconer.intervalMin A a t = A i
  t126 : ∀ (A : ℕ → ℝ) {a t i : ℕ}, a ≤ i → i ≤ t → OAI.PlanarFalconer.intervalMin A a t ≤ A i
  t127 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (j : ℕ), (iteratedDeriv j fun (θ : ℝ) => (↑(f θ) : ℂ)) = fun (θ : ℝ) => (↑(iteratedDeriv j f θ) : ℂ)
  t128 : ∀ {f : ℝ → ℝ} (j : ℕ), tsupport (iteratedDeriv j f) ⊆ tsupport f
  t129 : ∀ (B : ℕ → ℝ) {N c : ℕ} {β e : ℝ}, c ≤ N → B c ≤ β → β < B N → (0 : ℝ) ≤ e → (∀ (n : ℕ), c < n → n ≤ N → β < B n) → (∀ n < N, B (n + (1 : ℕ)) ≤ B n + e) → c < N ∧ ∀ (n : ℕ), c ≤ n → n ≤ N → β - e ≤ B n
  t130 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : OAI.PlanarFalconer.CellPath) (b : OAI.PlanarFalconer.PolicyDescriptor), MeasurableSet (OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J i P b)
  t131 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset OAI.PlanarFalconer.PolicyDescriptor), Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.descriptorListMask Q ρ m N lam sig J i S z.1 z.2
  t132 : ∀ (a : OAI.PlanarFalconer.Plane → ENNReal), Measurable a → ∀ (θ : ℝ), Measurable (OAI.PlanarFalconer.projectedDensity a θ)
  t133 : Measurable OAI.PlanarFalconer.sourceAngle
  t134 : ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] (X : Set OAI.PlanarFalconer.Plane) (M : ℝ) (b : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b z.1 z.2) → Measurable fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ρ X M b z.1 z.2
  t135 : ∀ (a : OAI.PlanarFalconer.Plane → ENNReal), Measurable a → ∀ (x : OAI.PlanarFalconer.Plane), Measurable (OAI.PlanarFalconer.sourceRadialDensity a x)
  t136 : ∀ (x : OAI.PlanarFalconer.Plane), Measurable (OAI.PlanarFalconer.sourceRadialUnit x)
  t137 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] (s : ℝ), Measurable (OAI.PlanarFalconer.sourceSliceEnergy μ s)
  t138 : ∀ (A B : ℕ → ℝ) {n : ℕ} {e : ℝ}, A (n + (1 : ℕ)) ≤ A n + e → B (n + (1 : ℕ)) ≤ B n + e → Min.min (A (n + (1 : ℕ))) (B (n + (1 : ℕ))) ≤ Min.min (A n) (B n) + e
  t139 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) {s C : ℝ}, (0 : ℝ) < s → OAI.PlanarFalconer.BallBound μ s C → MeasureTheory.NullSingletonClass μ
  t140 : ∀ {α : Type 0} [inst : MeasurableSpace α] (μ : MeasureTheory.Measure α) (c F : α → ℂ), MeasureTheory.Integrable c μ → MeasureTheory.Integrable (fun (x : α) => ‖c x‖ * ‖F x‖) μ → MeasureTheory.Integrable (fun (x : α) => ‖c x‖ * ‖F x‖ ^ (2 : ℕ)) μ → ‖∫ (x : α), c x * F x ∂μ‖ ^ (2 : ℕ) ≤ (∫ (x : α), ‖c x‖ ∂μ) * ∫ (x : α), ‖c x‖ * ‖F x‖ ^ (2 : ℕ) ∂μ
  t141 : ∀ (μ : MeasureTheory.ProbabilityMeasure OAI.PlanarFalconer.Plane) {s C : ℝ}, OAI.PlanarFalconer.BallBound (↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) s C → (0 : ℝ) < C → ∀ (A : Set OAI.PlanarFalconer.Plane), MeasurableSet A → (0 : ENNReal) < ((↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) A → ∃ (ν : MeasureTheory.ProbabilityMeasure OAI.PlanarFalconer.Plane), ((↑ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) Aᶜ = (0 : ENNReal) ∧ ∃ (D : ℝ), (0 : ℝ) < D ∧ OAI.PlanarFalconer.BallBound (↑ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) s D ∧ (↑ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) = (ENNReal.ofReal (((↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set OAI.PlanarFalconer.Plane → ENNReal) A).toReal)⁻¹ • (↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane).restrict A
  t142 : ∀ (a₁ a₂ k V₁ V₂ : ℝ), -a₁ - a₂ + k + ((2 : ℝ) * a₁ - V₁ + ((2 : ℝ) * a₂ - V₂)) / (2 : ℝ) = k - (V₁ + V₂) / (2 : ℝ)
  t143 : ∀ (A B : ℕ → ℝ) {c N Q : ℕ} {β d e : ℝ}, (0 : ℕ) < Q → c + Q ≤ N → Min.min (A c) (B c) ≤ β → (∀ n ≤ c, -d ≤ A n) → (∀ n ≤ c, -d ≤ B n) → (∀ (n : ℕ), c ≤ n → n ≤ N → β - e ≤ Min.min (A n) (B n)) → -A c - B c + Min.min (OAI.PlanarFalconer.height A (0 : ℕ) c) (OAI.PlanarFalconer.height B (0 : ℕ) c) + ((2 : ℝ) * A c - OAI.PlanarFalconer.potential A c N Q + ((2 : ℝ) * B c - OAI.PlanarFalconer.potential B c N Q)) / (2 : ℝ) ≤ -β + d + (2 : ℝ) * e
  t144 : ∀ {β κ lam sig : ℝ}, (0 : ℝ) < β → (0 : ℝ) < κ → κ < (1 : ℝ) → (0 : ℝ) ≤ lam → (0 : ℝ) ≤ sig → (1000000 : ℝ) * κ < β → (10000000 : ℝ) * (lam + sig) / κ < β / (100 : ℝ) → (500 : ℝ) * κ + (1000000 : ℝ) * (lam + sig) / κ + (4000 : ℝ) * (lam + sig) + (5 : ℝ) * lam < β / (2 : ℝ)
  t145 : ∀ {f : ℝ → ℝ}, Function.Periodic f ((2 : ℝ) * Real.pi) → ∀ (θ : ℝ), f (OAI.PlanarFalconer.sourceAngle (OAI.PlanarFalconer.sourceUnitDirection θ)) = f θ
  t146 : ∀ (v w : OAI.PlanarFalconer.Plane), |OAI.PlanarFalconer.planeDot v w| ≤ ‖v‖ * ‖w‖
  t147 : ∀ {f : OAI.PlanarFalconer.Plane → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Metric.closedBall (0 : OAI.PlanarFalconer.Plane) (8 : ℝ) → ∀ (n : ℕ) {C D : ℝ}, (∀ (x : OAI.PlanarFalconer.Plane), ‖iteratedFDeriv ℝ n f x‖ ≤ C * D ^ n) → ∀ (ξ : OAI.PlanarFalconer.Plane), ξ ≠ (0 : OAI.PlanarFalconer.Plane) → ‖FourierTransform.fourier f ξ‖ ≤ C * D ^ n * MeasureTheory.MeasureSpace.volume.real (Metric.closedBall (0 : OAI.PlanarFalconer.Plane) (8 : ℝ)) / (((2 : ℝ) * Real.pi) ^ n * ‖ξ‖ ^ n)
  t148 : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (OAI.PlanarFalconer.policyBlocks N q a t).Nonempty → OAI.PlanarFalconer.policyDepth A N q a t ∈ OAI.PlanarFalconer.policyRepresentatives A N q
  t149 : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → ∀ {d : OAI.PlanarFalconer.PolicyDescriptor}, d ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → OAI.PlanarFalconer.descriptorAnchor d ∈ OAI.PlanarFalconer.policyRepresentatives A N q
  t150 : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → ∀ {d : OAI.PlanarFalconer.PolicyDescriptor}, d ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → ∃ (b : ℕ) (u : ℕ), a ≤ b ∧ u ≤ t ∧ b + (100 : ℕ) * q < u ∧ OAI.PlanarFalconer.descriptorAnchor d = OAI.PlanarFalconer.policyDepth A N q b u ∧ (0 : ℕ) < OAI.PlanarFalconer.descriptorLength d ∧ b ≤ OAI.PlanarFalconer.descriptorAnchor d - OAI.PlanarFalconer.descriptorLength d ∧ OAI.PlanarFalconer.descriptorAnchor d + OAI.PlanarFalconer.descriptorLength d ≤ u
  t151 : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → t ≤ N → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t → OAI.PlanarFalconer.ValidDescriptor N b
  t152 : ∀ (A : ℕ → ℝ) {a p v b u l r L q : ℕ}, (0 : ℕ) < q → p + (10 : ℕ) * q ≤ v → a ≤ p → l ≤ p → p ≤ r → l ≤ b + (2 : ℕ) * q → u ≤ r + (2 : ℕ) * q → b + (2 : ℕ) * L ≤ u → v ≤ a + (2 : ℕ) * L → (∀ (n : ℕ), l ≤ n → n ≤ r → A p ≤ A n) → OAI.PlanarFalconer.potential A a v ((10 : ℕ) * q) + OAI.PlanarFalconer.height A a p ≤ OAI.PlanarFalconer.potential A p v ((10 : ℕ) * q)
  t153 : ∀ (A : ℕ → ℝ) {N q a t : ℕ}, (0 : ℕ) < q → t ≤ N → a + (100 : ℕ) * q < t → ∃ (l : ℕ) (u : ℕ), l ≤ a + (2 : ℕ) * q ∧ t ≤ u + (2 : ℕ) * q ∧ l ≤ OAI.PlanarFalconer.policyDepth A N q a t ∧ OAI.PlanarFalconer.policyDepth A N q a t ≤ u ∧ ∀ (n : ℕ), l ≤ n → n ≤ u → A (OAI.PlanarFalconer.policyDepth A N q a t) ≤ A n
  t154 : ∀ (A : ℕ → ℝ) {a p v t l r q : ℕ}, (0 : ℕ) < q → p + (10 : ℕ) * q ≤ v → a ≤ p → v ≤ t → l ≤ p → t ≤ r + (2 : ℕ) * q → (∀ (n : ℕ), l ≤ n → n ≤ r → A p ≤ A n) → OAI.PlanarFalconer.potential A a t ((10 : ℕ) * q) + OAI.PlanarFalconer.height A a p ≤ OAI.PlanarFalconer.potential A p v ((10 : ℕ) * q)
  t155 : ∀ (A : ℕ → ℝ) (N q : ℕ), (OAI.PlanarFalconer.policyRepresentatives A N q).card ≤ N / q + (1 : ℕ)
  t156 : ∀ (A : ℕ → ℝ) {a p t l r q : ℕ}, (0 : ℕ) < q → a + (10 : ℕ) * q ≤ p → p ≤ t → l ≤ a + (2 : ℕ) * q → p ≤ r → (∀ (n : ℕ), l ≤ n → n ≤ r → A p ≤ A n) → OAI.PlanarFalconer.potential A a t ((10 : ℕ) * q) + (A p - OAI.PlanarFalconer.intervalMin A p t) ≤ OAI.PlanarFalconer.potential A a p ((10 : ℕ) * q)
  t157 : ∀ (A : ℕ → ℝ) {a t Q i j : ℕ}, a ≤ i → i < j → j ≤ t → i + Q ≤ j → OAI.PlanarFalconer.potential A a t Q ≤ A i + A j
  t158 : ∀ (A : ℕ → ℝ) {a b u t Q : ℕ}, (0 : ℕ) < Q → b + Q ≤ u → a ≤ b → u ≤ t → OAI.PlanarFalconer.potential A a t Q ≤ OAI.PlanarFalconer.potential A b u Q
  t159 : ∀ (A : ℕ → ℝ) {a t f Q : ℕ} {e : ℝ}, (0 : ℕ) < Q → a + Q ≤ t → a ≤ f → f ≤ t → (∀ (i : ℕ), a ≤ i → i ≤ t → i ≤ f + Q → f ≤ i + Q → A i ≤ A f + e) → OAI.PlanarFalconer.potential A a t Q ≤ (2 : ℝ) * A f + (2 : ℝ) * e
  t160 : ∀ (A : ℕ → ℝ) (start : ℕ → ℕ) (n : ℕ), ∑ k ∈ Finset.range n, (-2 : ℝ) * (A (start (k + (1 : ℕ))) - A (start k)) = (2 : ℝ) * A (start (0 : ℕ)) - (2 : ℝ) * A (start n)
  t161 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] (θ : ℝ), MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.projectedMeasure μ θ)
  t162 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] (t θ : ℝ), OAI.PlanarFalconer.rieszEnergyOn (OAI.PlanarFalconer.projectedMeasure μ θ) t = ∫⁻ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane), ENNReal.ofReal |OAI.PlanarFalconer.sourceProjection θ (z.1 - z.2)| ^ (-t) ∂μ.prod μ
  t163 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] {t : ℝ}, (0 : ℝ) < t → ∀ (θ : ℝ), OAI.PlanarFalconer.rieszEnergyOn (OAI.PlanarFalconer.projectedMeasure μ θ) t = ∫⁻ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.sineKernel t (θ - OAI.PlanarFalconer.planePhase (z.1 - z.2)) ∂OAI.PlanarFalconer.differenceEnergyMeasure μ t
  t164 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (p u : ℕ) {P : OAI.PlanarFalconer.CellPath}, List.length P = p → ∀ {W W' d : ℝ} {ω_ ω_' : OAI.PlanarFalconer.Plane}, Dist.dist ω_ ω_' ≤ d → W' + (2 : ℝ) * Q.side / (2 : ℝ) ^ p * d ≤ W → OAI.PlanarFalconer.projectionTestCount Q ρ p u P W' ω_' ≤ OAI.PlanarFalconer.projectionTestCount Q ρ p u P W ω_
  t165 : ∀ {b : ℝ}, (0 : ℝ) < b → ∀ (φ : SchwartzMap ℝ ℂ) (n : ℕ), ‖(∫ (x : ℝ), Complex.exp (-((↑b : ℂ) * Complex.I) * (↑x : ℂ) ^ (2 : ℕ)) * (φ : ℝ → ℂ) x) - OAI.PlanarFalconer.fresnelCoefficient b * OAI.PlanarFalconer.quadraticExpansion φ n b‖ ≤ (Real.pi / b) ^ (1 / 2 : ℝ) * ((Real.pi ^ (2 : ℕ) / b) ^ (n + (1 : ℕ)) / (↑n.factorial : ℝ)) * ((OAI.PlanarFalconer.fourierDerivativeL1 φ ((2 : ℕ) * (n + (1 : ℕ))) + OAI.PlanarFalconer.fourierDerivativeL1 φ ((2 : ℕ) * (n + (1 : ℕ)) + (2 : ℕ))) * ∫ (ξ : ℝ), ((1 : ℝ) + ξ ^ (2 : ℕ))⁻¹)
  t166 : ∀ {δ : ℝ}, (0 : ℝ) < δ → δ < (1 : ℝ) → (1 : ℝ) < (1 : ℝ) + δ / (2 : ℝ) ∧ (1 : ℝ) + δ / (2 : ℝ) < (2 : ℝ) ∧ (1 : ℝ) < (1 : ℝ) + δ / (8 : ℝ) ∧ (1 : ℝ) + δ / (8 : ℝ) < (2 : ℝ) ∧ (0 : ℝ) < (1 : ℝ) - δ / (4 : ℝ) ∧ ((1 : ℝ) + δ / (8 : ℝ)) * ((2 : ℝ) - ((1 : ℝ) + δ / (2 : ℝ))) < (1 : ℝ) - δ / (4 : ℝ) ∧ (1 : ℝ) - δ / (4 : ℝ) < (2 : ℝ) - ((1 : ℝ) + δ / (8 : ℝ)) ∧ (1 : ℝ) + δ / (2 : ℝ) < (1 : ℝ) + δ ∧ (1 : ℝ) - δ / (4 : ℝ) < (1 : ℝ) + δ
  t167 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] (N B : ℕ) (t : ENNReal), ∑ T ∈ OAI.PlanarFalconer.retainedClassLabels Q μ N B t, (OAI.PlanarFalconer.classMeasure Q μ (OAI.PlanarFalconer.regularizationLeaves Q μ N) (OAI.PlanarFalconer.regularizationLabel Q μ N B) T : Set OAI.PlanarFalconer.Plane → ENNReal) Set.univ ≤ (1 : ENNReal)
  t168 : ∀ {V : Type 0} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [BorelSpace V] (μ ν : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {u : ℝ}, (0 : ℝ) < u → u < (↑(Module.finrank ℝ V) : ℝ) → OAI.PlanarFalconer.rieszEnergyOn (μ.conv ν) u ≤ OAI.PlanarFalconer.rieszEnergyOn μ u
  t169 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] (u : ℝ), OAI.PlanarFalconer.rieszEnergyOn μ u = OAI.PlanarFalconer.rieszEnergy μ u
  t170 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] {s C u : ℝ}, (0 : ℝ) < u → u < s → OAI.PlanarFalconer.BallBound μ s C → OAI.PlanarFalconer.rieszEnergy μ u < ⊤
  t171 : ∀ {v : ℝ}, (0 : ℝ) < v → v < (1 : ℝ) → ∀ (c : ℝ), ∫⁻ (θ : ℝ) in Set.Ioc (0 : ℝ) ((2 : ℝ) * Real.pi), OAI.PlanarFalconer.sineKernel v (θ - c) = OAI.PlanarFalconer.angularEnergyConstant v
  t172 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (k : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv k f)
  t173 : ∀ (a v : ℝ) (Ψ : ℝ → ℝ) (U₁ U₂ V₁ V₂ : ℝ × OAI.PlanarFalconer.UnitCircle → ℂ) (C₁ C₂ : ENNReal), C₁ ≠ ⊤ → C₂ ≠ ⊤ → (∀ (z : ℝ × OAI.PlanarFalconer.UnitCircle), ‖U₁ z‖ₑ ≤ C₁ * ‖V₁ z‖ₑ) → (∀ (z : ℝ × OAI.PlanarFalconer.UnitCircle), ‖U₂ z‖ₑ ≤ C₂ * ‖V₂ z‖ₑ) → OAI.PlanarFalconer.sourceAngularH a v Ψ U₁ U₂ ≤ C₁ ^ (2 : ℕ) * C₂ ^ (2 : ℕ) * OAI.PlanarFalconer.sourceAngularH a v Ψ V₁ V₂
  t174 : ∀ (a v : ℝ) (Ψ : ℝ → ℝ) (U V : ℝ × OAI.PlanarFalconer.UnitCircle → ℂ), Measurable U → Measurable V → OAI.PlanarFalconer.sourceAngularH a v Ψ U V ≤ OAI.PlanarFalconer.sourceAngularH a v Ψ U U ^ (1 / 2 : ℝ) * OAI.PlanarFalconer.sourceAngularH a v Ψ V V ^ (1 / 2 : ℝ)
  t175 : ∀ (N : ℕ) (sig : ℝ) (l : ℕ), (OAI.PlanarFalconer.sourceAngularRadius N sig l)⁻¹ = Max.max (1 : ℝ) ((2 : ℝ) ^ l * ((2 : ℝ) ^ N) ^ ((-50 : ℝ) * sig))
  t176 : MeasureTheory.IsFiniteMeasure OAI.PlanarFalconer.sourceArcLength
  t177 : ∀ (a : OAI.PlanarFalconer.Plane → ℝ), HasCompactSupport a → Continuous a → (∀ (x : OAI.PlanarFalconer.Plane), (0 : ℝ) ≤ a x) → MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceDensityMeasure a)
  t178 : ∀ {n u : ℝ}, (0 : ℝ) < u → u < n → (0 : ℝ) < OAI.PlanarFalconer.sourceEnergyConstant n u
  t179 : ∀ {V : Type 0} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] (μ : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ] (f : V → ℂ), MeasureTheory.Integrable f MeasureTheory.MeasureSpace.volume → ∫ (ξ : V), f ξ * OAI.PlanarFalconer.sourceFourier μ ξ = ∫ (x : V), FourierTransform.fourier f x ∂μ
  t180 : ∀ (α : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure α] {ε : ℕ → ℝ} (hε : ∀ (n : ℕ), (0 : ℝ) < ε n), Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) → ∀ (x : OAI.PlanarFalconer.Plane), (∀ᵐ (y : OAI.PlanarFalconer.Plane) ∂α, y ≠ x) → ∀ (F : BoundedContinuousFunction OAI.PlanarFalconer.UnitCircle ℝ), Filter.Tendsto (fun (n : ℕ) => ∫ (ω_ : OAI.PlanarFalconer.UnitCircle), (F : OAI.PlanarFalconer.UnitCircle → ℝ) ω_ ∂MeasureTheory.Measure.map (OAI.PlanarFalconer.sourceRadialUnit x) (α.conv (OAI.PlanarFalconer.sourceDensityMeasure (OAI.PlanarFalconer.sourceMollifier (ε n) (hε n))))) Filter.atTop (nhds (∫ (ω_ : OAI.PlanarFalconer.UnitCircle), (F : OAI.PlanarFalconer.UnitCircle → ℝ) ω_ ∂MeasureTheory.Measure.map (OAI.PlanarFalconer.sourceRadialUnit x) α))
  t181 : ∀ (ε : ℝ) (hε : (0 : ℝ) < ε), HasCompactSupport (OAI.PlanarFalconer.sourceMollifier ε hε)
  t182 : ∀ (α : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure α] (ε : ℝ) (hε : (0 : ℝ) < ε) {s : ℝ}, (0 : ℝ) < s → s < (2 : ℝ) → OAI.PlanarFalconer.rieszEnergy (α.conv (OAI.PlanarFalconer.sourceDensityMeasure (OAI.PlanarFalconer.sourceMollifier ε hε))) s ≤ OAI.PlanarFalconer.rieszEnergy α s
  t183 : ∀ (ε : ℝ) (hε : (0 : ℝ) < ε) (x : OAI.PlanarFalconer.Plane), (0 : ℝ) ≤ OAI.PlanarFalconer.sourceMollifier ε hε x
  t184 : ∀ (ε : ℝ) (hε : (0 : ℝ) < ε), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.sourceMollifier ε hε)
  t185 : ∀ (ε : ℝ) (hε : (0 : ℝ) < ε), Function.support (OAI.PlanarFalconer.sourceMollifier ε hε) = Metric.ball (0 : OAI.PlanarFalconer.Plane) ε
  t186 : ∀ (θ : ℝ) (x y : OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.sourceProjection θ (x - y) = OAI.PlanarFalconer.sourceProjection θ x - OAI.PlanarFalconer.sourceProjection θ y
  t187 : ∀ (a : OAI.PlanarFalconer.Plane → ENNReal) (x : OAI.PlanarFalconer.Plane) {D : ℝ}, (∀ (y : OAI.PlanarFalconer.Plane), a y ≠ (0 : ENNReal) → Dist.dist y x ≤ D) → ∀ (θ : ℝ), OAI.PlanarFalconer.sourceRadialDensity a x θ ≤ ENNReal.ofReal D * OAI.PlanarFalconer.projectedDensity a θ (OAI.PlanarFalconer.sourceProjection θ x)
  t188 : ∀ (a : OAI.PlanarFalconer.Plane → ENNReal), Measurable a → ∀ (x : OAI.PlanarFalconer.Plane), MeasureTheory.Measure.map (OAI.PlanarFalconer.sourceRadialUnit x) (MeasureTheory.MeasureSpace.volume.withDensity a) = MeasureTheory.Measure.map OAI.PlanarFalconer.sourceUnitDirection ((MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) ((2 : ℝ) * Real.pi))).withDensity (OAI.PlanarFalconer.sourceRadialDensity a x))
  t189 : ∀ (a : OAI.PlanarFalconer.Plane → ℝ) (hc : HasCompactSupport a) (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a), (∀ (x : OAI.PlanarFalconer.Plane), (0 : ℝ) ≤ a x) → ∀ (θ z : ℝ), ENNReal.ofReal ((OAI.PlanarFalconer.sourceSchwartzFiber a hc ha θ : ℝ → ℝ) z) = OAI.PlanarFalconer.projectedDensity (fun (x : OAI.PlanarFalconer.Plane) => ENNReal.ofReal (a x)) θ z
  t190 : ∀ (a : OAI.PlanarFalconer.Plane → ℝ) (hc : HasCompactSupport a) (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a), (∀ (x : OAI.PlanarFalconer.Plane), (0 : ℝ) ≤ a x) → ∀ (θ z : ℝ), (0 : ℝ) ≤ (OAI.PlanarFalconer.sourceSchwartzFiber a hc ha θ : ℝ → ℝ) z
  t191 : ∀ (a : OAI.PlanarFalconer.Plane → ℝ) (hc : HasCompactSupport a) (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a), (∀ (x : OAI.PlanarFalconer.Plane), (0 : ℝ) ≤ a x) → ∀ (θ s : ℝ), ∫⁻ (ξ : ℝ), ENNReal.ofReal (‖(FourierTransform.fourier (OAI.PlanarFalconer.complexSchwartz (OAI.PlanarFalconer.sourceSchwartzFiber a hc ha θ)) : ℝ → ℂ) ξ‖ ^ (2 : ℕ) * |ξ| ^ (s - (1 : ℝ))) = OAI.PlanarFalconer.sourceSliceEnergy (OAI.PlanarFalconer.sourceDensityMeasure a) s θ
  t192 : ∀ (N : ℕ) (sig : ℝ) (L : ℕ), (0 : ℝ) < OAI.PlanarFalconer.sourceSymbolScale N sig L
  t193 : ∀ (G : Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.sourceTestMask G d hd)
  t194 : ∀ (γ : MeasureTheory.Measure OAI.PlanarFalconer.UnitCircle) [MeasureTheory.IsFiniteMeasure γ] {p q : ℝ}, p.HolderConjugate q → OAI.PlanarFalconer.sourceTestNorm q γ = OAI.PlanarFalconer.sourceDensityNorm p γ
  t195 : ∀ {X : Type 0} [inst : TopologicalSpace X] (γ : X → MeasureTheory.Measure OAI.PlanarFalconer.UnitCircle) (q : ℝ), (∀ (F : BoundedContinuousFunction OAI.PlanarFalconer.UnitCircle ℝ), Continuous fun (x : X) => ∫ (ω_ : OAI.PlanarFalconer.UnitCircle), (F : OAI.PlanarFalconer.UnitCircle → ℝ) ω_ ∂γ x) → LowerSemicontinuous fun (x : X) => OAI.PlanarFalconer.sourceTestNorm q (γ x)
  t196 : ∀ (γ : MeasureTheory.Measure OAI.PlanarFalconer.UnitCircle) [MeasureTheory.IsFiniteMeasure γ] {q : ℝ}, (1 : ℝ) ≤ q → OAI.PlanarFalconer.sourceTestNorm q γ ≠ ⊤ → ∀ (f : OAI.PlanarFalconer.UnitCircle → ℝ), MeasureTheory.MemLp f (ENNReal.ofReal q) (γ + OAI.PlanarFalconer.sourceArcLength) → ‖∫ (ω_ : OAI.PlanarFalconer.UnitCircle), f ω_ ∂γ‖ ≤ (OAI.PlanarFalconer.sourceTestNorm q γ).toReal * (MeasureTheory.eLpNorm f (ENNReal.ofReal q) OAI.PlanarFalconer.sourceArcLength).toReal
  t197 : ∀ (γ δ : MeasureTheory.Measure OAI.PlanarFalconer.UnitCircle) [MeasureTheory.IsFiniteMeasure δ], γ ≤ δ → ∀ (q : ℝ), OAI.PlanarFalconer.sourceTestNorm q γ ≤ OAI.PlanarFalconer.sourceTestNorm q δ
  t198 : ∀ (γ : MeasureTheory.Measure OAI.PlanarFalconer.UnitCircle) (c : ENNReal), c ≠ ⊤ → ∀ (q : ℝ), OAI.PlanarFalconer.sourceTestNorm q (c • γ) ≤ c * OAI.PlanarFalconer.sourceTestNorm q γ
  t199 : ∀ (η : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure η] (f : SchwartzMap ℝ ℝ), (∀ (x : ℝ), (0 : ℝ) ≤ (f : ℝ → ℝ) x) → ∀ {D p q u t : ℝ}, p.HolderConjugate q → (0 : ℝ) < u → u < (1 : ℝ) → (0 : ℝ) < D → u * p < t → (∀ᵐ (z : ℝ × ℝ) ∂η.prod η, Dist.dist z.1 z.2 ≤ D) → ENNReal.ofReal (OAI.PlanarFalconer.sourceEnergyConstant (1 : ℝ) u) ^ (1 / 2 : ℝ) * MeasureTheory.eLpNorm (fun (x : ℝ) => (f : ℝ → ℝ) x) (ENNReal.ofReal p) η ≤ (ENNReal.ofReal (D ^ (t - u * p)) * OAI.PlanarFalconer.rieszEnergyOn η t) ^ ((1 : ℝ) / ((2 : ℝ) * p)) * (∫⁻ (ξ : ℝ), ENNReal.ofReal (‖(FourierTransform.fourier (OAI.PlanarFalconer.complexSchwartz f) : ℝ → ℂ) ξ‖ ^ (2 : ℕ) * |ξ| ^ ((1 : ℝ) - u))) ^ (1 / 2 : ℝ)
  t200 : ∀ {V : Type 0} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] (μ : MeasureTheory.Measure V) [MeasureTheory.IsFiniteMeasure μ] {u : ℝ}, (0 : ℝ) < u → u < (↑(Module.finrank ℝ V) : ℝ) → OAI.PlanarFalconer.rieszEnergyOn μ u = ENNReal.ofReal (OAI.PlanarFalconer.sourceEnergyConstant (↑(Module.finrank ℝ V) : ℝ) u) * ∫⁻ (ξ : V), ENNReal.ofReal (‖OAI.PlanarFalconer.sourceFourier μ ξ‖ ^ (2 : ℕ)) * ENNReal.ofReal (‖ξ‖ ^ (u - (↑(Module.finrank ℝ V) : ℝ)))
  t201 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] {s : ℝ}, (0 : ℝ) < s → s < (2 : ℝ) → ENNReal.ofReal (OAI.PlanarFalconer.sourceEnergyConstant (2 : ℝ) s) * ∫⁻ (θ : ℝ) in Set.Ioc (0 : ℝ) ((2 : ℝ) * Real.pi), OAI.PlanarFalconer.sourceSliceEnergy μ s θ = (2 : ENNReal) * OAI.PlanarFalconer.rieszEnergy μ s
  t202 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (n : ℕ) (G : OAI.PlanarFalconer.CellPath → Set OAI.PlanarFalconer.UnitCircle) (d : ℝ) (hd : (0 : ℝ) < d) {P : OAI.PlanarFalconer.CellPath}, P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ n → ∀ {x : OAI.PlanarFalconer.Plane}, x ∈ (Q.descendant P).carrier → ∀ (dir : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.spatialAnchorMask Q ρ n G d hd x dir = OAI.PlanarFalconer.circleTestMask (G P) d hd dir
  t203 : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ), MeasureTheory.Integrable (⇑(OAI.PlanarFalconer.spatialFourierCoeff δ L hδ hL j) : OAI.PlanarFalconer.Plane → ℂ) MeasureTheory.MeasureSpace.volume
  t204 : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ), (0 : ℝ) ≤ OAI.PlanarFalconer.spatialFourierCost δ L hδ hL j
  t205 : ∀ (s : ℝ), Continuous fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) => OAI.PlanarFalconer.spatialFourierPhase s z.1 z.2
  t206 : ∀ (s : ℝ) (ξ x : OAI.PlanarFalconer.Plane), ‖OAI.PlanarFalconer.spatialFourierPhase s ξ x‖ = (1 : ℝ)
  t207 : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) (s : ℝ) (x y : OAI.PlanarFalconer.Plane), ∫ (ξ : OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.spatialFourierCoeff δ L hδ hL j : OAI.PlanarFalconer.Plane → ℂ) ξ * (OAI.PlanarFalconer.spatialFourierPhase s ξ x * (starRingEnd ℂ : ℂ → ℂ) (OAI.PlanarFalconer.spatialFourierPhase s ξ y)) = OAI.PlanarFalconer.spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (x - y))
  t208 : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) {s : ℝ}, (0 : ℝ) < s → ∀ {x y : OAI.PlanarFalconer.Plane}, δ ≤ Dist.dist x y / s → Dist.dist x y / s ≤ L → (↑((Dist.dist x y / s) ^ j)⁻¹ : ℂ) = ∫ (ξ : OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.spatialFourierCoeff δ L hδ hL j : OAI.PlanarFalconer.Plane → ℂ) ξ * (OAI.PlanarFalconer.spatialFourierPhase s ξ x * (starRingEnd ℂ : ℂ → ℂ) (OAI.PlanarFalconer.spatialFourierPhase s ξ y))
  t209 : ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) {E : Set OAI.PlanarFalconer.Plane}, IsClosed E → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) Eᶜ = (0 : ENNReal) → μ.support ⊆ E
  t210 : ∀ (B : ℕ), (1 : ℝ) ≤ OAI.PlanarFalconer.symbolDerivativeConstant B
  t211 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ (K j : ℕ), ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ), S.card ≤ (N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ) → ∑ a ∈ S, k a ≤ K → ∀ (L : ℕ), (∀ a ∈ S, OAI.PlanarFalconer.descriptorLength (b a) ≤ L) → ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (J i : ℕ) (x : ι → OAI.PlanarFalconer.Plane) (θ : ℝ), ‖iteratedDeriv j (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤ OAI.PlanarFalconer.symbolDerivativeConstant (K + j) ^ (K + j) * OAI.PlanarFalconer.sourceSymbolScale N sig L ^ j
  t212 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (g p : ℕ), g ≤ p → ∀ (P : OAI.PlanarFalconer.CellPath) (i : ℕ) (T : ℝ), tsupport (OAI.PlanarFalconer.sourceParallelMask N sig J i Q ρ g p P T) ⊆ OAI.PlanarFalconer.sourceUnitDirection ⁻¹' OAI.PlanarFalconer.parallelGoodSet Q ρ g p P (OAI.PlanarFalconer.sourceAngularWidth N sig J (i + (1 : ℕ)) p) T
  t213 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∀ {C₀ : ℝ}, (0 : ℝ) ≤ C₀ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (g p : ℕ), g ≤ p → ∀ (P : OAI.PlanarFalconer.CellPath) (i : ℕ) (ω_ ω_' : OAI.PlanarFalconer.Plane), Dist.dist ω_ ω_' ≤ C₀ * OAI.PlanarFalconer.sourceAngularRadius N sig (p - g) → OAI.PlanarFalconer.parallelTestCount Q ρ g p P (OAI.PlanarFalconer.sourceAngularWidth N sig J (i + (1 : ℕ)) p) ω_' ≤ OAI.PlanarFalconer.parallelTestCount Q ρ g p P (OAI.PlanarFalconer.sourceAngularWidth N sig J i p) ω_
  t214 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.PlanarFalconer.DyadicSquare), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (p u : ℕ), p ≤ u → ∀ (P : OAI.PlanarFalconer.CellPath), List.length P = p → ∀ (i : ℕ) (T : ℝ), tsupport (OAI.PlanarFalconer.sourceProjectionMask N sig J i Q ρ p u P T) ⊆ OAI.PlanarFalconer.sourceUnitDirection ⁻¹' OAI.PlanarFalconer.projectionGoodSet Q ρ p u P (OAI.PlanarFalconer.sourceAngularWidth N sig J (i + (1 : ℕ)) u) T
  t215 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∀ {C₀ : ℝ}, (0 : ℝ) ≤ C₀ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.PlanarFalconer.DyadicSquare), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (p u : ℕ), p ≤ u → ∀ (P : OAI.PlanarFalconer.CellPath), List.length P = p → ∀ (i : ℕ) (ω_ ω_' : OAI.PlanarFalconer.Plane), Dist.dist ω_ ω_' ≤ C₀ * OAI.PlanarFalconer.sourceAngularRadius N sig (u - p) → OAI.PlanarFalconer.projectionTestCount Q ρ p u P (OAI.PlanarFalconer.sourceAngularWidth N sig J (i + (1 : ℕ)) u) ω_' ≤ OAI.PlanarFalconer.projectionTestCount Q ρ p u P (OAI.PlanarFalconer.sourceAngularWidth N sig J i u) ω_
  t216 : CompactSpace OAI.PlanarFalconer.UnitCircle
  t217 : ∀ {x : ℝ}, (0 : ℝ) < x → ∀ (A B a : ℝ), A * x ^ a * (B * x ^ (-a)) = A * B
  t218 : ∀ {x : ℝ}, (0 : ℝ) ≤ x → ∀ (A a : ℝ), (A * x ^ (a / (2 : ℝ))) ^ (2 : ℕ) = A ^ (2 : ℕ) * x ^ a
end

section
namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1
def H1 : Prop := ∀ [_c0 : FalcCut0], FalcCut1
def H2 : Prop := ∀ [_c0 : FalcCut0], FalcCut1 → ∀ d : ℕ, 2 ≤ d → ∀ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)), MeasureTheory.IsProbabilityMeasure μ → IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C → (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t → μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) → 0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}
theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2_H2_R2.H2 :=
  fun h1 h2 _c0 => @h2 _c0 (@h1 _c0)
end OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1
end
