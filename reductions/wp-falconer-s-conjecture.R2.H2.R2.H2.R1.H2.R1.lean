import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B02 R: F03)
-/
section
open scoped Classical BigOperators
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianRows (d h : ℕ) : Measure (Fin h → Space d) :=
  Measure.pi (fun _ => stdGaussian (Space d))
public instance gaussianRows_probability : IsProbabilityMeasure (gaussianRows d h) := by
  unfold gaussianRows
  infer_instance
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianVectorBandConstant : ℝ := 2*(1+gaussianBandConstant)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianDirectionBand (A : Fin h → Space d) (r : ℝ) : Set (Sphere d) :=
  {w | ∀ i, |inner ℝ (w:Space d) (A i)| ≤ r}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianDirectionMass (ν : Measure (Sphere d))
    (r : ℝ) (A : Fin h → Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (r^(-(h:ℝ)))*ν (gaussianDirectionBand A r)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianRowCoordinates (A : Fin h → Space d) (x : Space d) : Space h :=
  WithLp.toLp 2 (fun i => inner ℝ x (A i))
public noncomputable def gaussianPointBand (A : Fin h → Space d) (z : Space h) (r : ℝ) : Set (Space d) :=
  {x | ∀ i, |inner ℝ x (A i)-z i| ≤ r}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianDirectionSliceMeasure (ν : Measure (Sphere d))
    (A : Fin h → Space d) (r : ℝ) : Measure (Sphere d) :=
  ENNReal.ofReal (r^(-(h:ℝ))) • ν.restrict (gaussianDirectionBand A r)
public instance gaussianDirectionSliceMeasure_finite (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    (A : Fin h → Space d) (r : ℝ) : IsFiniteMeasure (gaussianDirectionSliceMeasure ν A r) := by
  refine ⟨?_⟩
  change ENNReal.ofReal (r^(-(h:ℝ)))*(ν.restrict (gaussianDirectionBand A r)) univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
public noncomputable def gaussianDirectionCloseMass (ν : Measure (Sphere d))
    (A : Fin h → Space d) (r ρ : ℝ) : ℝ≥0∞ :=
  (ν.prod ν) ({z | dist z.1 z.2 < ρ} ∩
    ((gaussianDirectionBand A r) ×ˢ (gaussianDirectionBand A r)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianRowMap (A : Fin h → Space d) : Space d →L[ℝ] Space h :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin h => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => innerSL ℝ (A i)))
@[simp] theorem gaussianRowMap_apply (A : Fin h → Space d) (x : Space d) (i : Fin h) :
    gaussianRowMap A x i = inner ℝ x (A i) := by
  change inner ℝ (A i) x = inner ℝ x (A i)
  exact real_inner_comm _ _
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped BigOperators Matrix
variable {d : ℕ}
public noncomputable def euclideanColumnMatrix (v : Fin d → Space d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => (v j) i)
public noncomputable def euclideanColumnLinear (v : Fin d → Space d) : Space d →ₗ[ℝ] Space d where
  toFun x := ∑ i : Fin d, x i • v i
  map_add' x y := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]
theorem euclideanColumnLinear_apply (v : Fin d → Space d) (x : Space d) (i : Fin d) :
    euclideanColumnLinear v x i = (euclideanColumnMatrix v *ᵥ WithLp.ofLp x) i := by
  simp only [euclideanColumnLinear,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,euclideanColumnMatrix,Matrix.of_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
public noncomputable def euclideanDualCoordinates (v : Fin d → Space d) (x : Space d) : Space d :=
  WithLp.toLp 2 ((euclideanColumnMatrix v)⁻¹ *ᵥ WithLp.ofLp x)
theorem euclideanDualCoordinates_column (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) (x : Space d) :
    euclideanDualCoordinates v (euclideanColumnLinear v x) = x := by
  have he : WithLp.ofLp (euclideanColumnLinear v x) = euclideanColumnMatrix v *ᵥ WithLp.ofLp x :=
    funext (euclideanColumnLinear_apply v x)
  apply PiLp.ext
  intro i
  change ((euclideanColumnMatrix v)⁻¹ *ᵥ WithLp.ofLp (euclideanColumnLinear v x)) i = x i
  rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv),Matrix.one_mulVec]
public noncomputable def euclideanColumnEquiv (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) : Space d ≃L[ℝ] Space d :=
  (LinearEquiv.ofBijective (euclideanColumnLinear v)
    (let hinj := Function.LeftInverse.injective (euclideanDualCoordinates_column v hv)
     ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩)).toContinuousLinearEquiv
@[simp] theorem euclideanColumnEquiv_apply (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) (x : Space d) :
    euclideanColumnEquiv v hv x = euclideanColumnLinear v x := rfl
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory InnerProductSpace NormedSpace
open scoped ENNReal BigOperators
variable {n : ℕ}
public noncomputable def radialPinTuple (c : Space (n+1)) (w : Fin (n+1) → Space (n+1)) :=
  fun i => normalize (c-w i)
public def radialResidualBad (c : Space (n+1)) (r : ℝ) (i : Fin (n+1)) :
    Set (Fin (n+1) → Space (n+1)) :=
  {w | ‖gramSchmidt ℝ (radialPinTuple c w) i‖ < r}
public def radialTupleBad (c : Space (n+1)) (r : ℝ) : Set (Fin (n+1) → Space (n+1)) :=
  ⋃ i : Fin (n+1), radialResidualBad c r i
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialTubeMass (μ : Measure (Space d)) (W : ℝ)
    (p : Space d × Space d) : ℝ≥0∞ :=
  μ {y | ‖perpendicularPart (normalize (p.1-p.2)) (y-p.2)‖ ≤ W}
public noncomputable def troublesomePair (μ : Measure (Space d)) (c : Space d)
    (r D B W : ℝ) (F : ℝ≥0∞) : Set (Space d × Space d) :=
  {p | r ≤ ‖c-p.2‖ ∧ p.1 ≠ p.2 ∧ ‖p.1-c‖ ≤ D ∧ ‖p.1‖ ≤ B ∧ F < radialTubeMass μ W p}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
public noncomputable def originalRadialSphereLaw (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) : Measure (Sphere d) :=
  Measure.map (fun x => normalizeToSphere w₀ (x-z)) (ν.restrict {x | (z,x) ∈ G})
public instance originalRadialSphereLaw_finite (w₀ : Sphere d) (ν : Measure (Space d))
    [IsFiniteMeasure ν] (G : Set (Space d × Space d)) (z : Space d) :
    IsFiniteMeasure (originalRadialSphereLaw w₀ ν G z) := by
  unfold originalRadialSphereLaw
  infer_instance
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialCollisionMass (μ : Measure (Space d)) (δ : ℝ)
    (p : Space d × Space d) : ℝ≥0∞ :=
  μ {y | dist (normalize (y-p.2)) (normalize (p.1-p.2)) ≤ δ}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialZoom (a : ℝ) (ha : a ≠ 0) (c : Space d) : Space d ≃ₜ Space d where
  toFun x := a • (x-c)
  invFun y := c+a⁻¹ • y
  left_inv x := by simp only [smul_smul,inv_mul_cancel₀ ha,one_smul]; abel
  right_inv y := by simp only [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ha,one_smul]
  continuous_toFun := (continuous_id.sub continuous_const).const_smul a
  continuous_invFun := continuous_const.add (continuous_id.const_smul a⁻¹)
@[simp] theorem radialZoom_apply (a : ℝ) (ha : a ≠ 0) (c x : Space d) :
    radialZoom a ha c x = a • (x-c) := rfl
@[simp] theorem radialZoom_sub (a : ℝ) (ha : a ≠ 0) (c x y : Space d) :
    radialZoom a ha c x-radialZoom a ha c y = a • (x-y) := by
  simp only [radialZoom_apply,← smul_sub,sub_sub_sub_cancel_right]
public noncomputable def zoomPairSet (e : Space d ≃ₜ Space d)
    (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  {p | (e.symm p.1,e.symm p.2) ∈ G}
@[simp] theorem mem_zoomPairSet (e : Space d ≃ₜ Space d) (G : Set (Space d × Space d))
    (z x : Space d) : (e z,e x) ∈ zoomPairSet e G ↔ (z,x) ∈ G := by
  simp only [zoomPairSet,mem_ofPred_eq,e.symm_apply_apply]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
public noncomputable def radialDirection {d : ℕ} (x y : Space d) : Space d :=
  ‖y - x‖⁻¹ • (y - x)
public def RadialCapBound {d : ℕ} (μ ν : ProbabilityMeasure (Space d))
    (G : Set (Space d × Space d)) (N : ℕ) (e q : ℝ) : Prop :=
  (∀ x ∈ (μ : Measure (Space d)).support, ∀ w : Space d, ‖w‖ = 1 →
    ∀ u : ℝ, ((2 : ℝ) ^ N)⁻¹ ≤ u → u ≤ 1 →
    (ν : Measure (Space d)) {y | (x, y) ∈ G ∧ dist (radialDirection x y) w < u} ≤
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ e * u ^ q)) ∧
  (∀ y ∈ (ν : Measure (Space d)).support, ∀ w : Space d, ‖w‖ = 1 →
    ∀ u : ℝ, ((2 : ℝ) ^ N)⁻¹ ≤ u → u ≤ 1 →
    (μ : Measure (Space d)) {x | (x, y) ∈ G ∧ dist (radialDirection y x) w < u} ≤
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ e * u ^ q))
public def CapAvailable {d : ℕ} (μ ν : ProbabilityMeasure (Space d))
    (Γ : ℕ → Set (Space d × Space d)) (q : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ,
    ∀ N ≥ K, ∃ B : Set (Space d × Space d),
      MeasurableSet B ∧ B ⊆ Γ N ∧
      ((μ : Measure (Space d)).prod (ν : Measure (Space d))) B ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ N) ^ (-c)) ∧
      RadialCapBound μ ν (Γ N \ B) N e q
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
public def FrostmanBallBound {d : ℕ} (μ : Measure (Space d)) (s C : ℝ) : Prop :=
  ∀ x : Space d, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C * r^s)
public def PublishedFrostmanAboveHalf : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ E : Set (Space d), IsCompact E →
    (d : ℝ≥0∞) / 2 < dimH E →
    ∃ s : ℝ, (d : ℝ) / 2 < s ∧ s < (d : ℝ) / 2 + 1 ∧
      ∃ μ : ProbabilityMeasure (Space d), (μ : Measure (Space d)) Eᶜ = 0 ∧
        ∃ C : ℝ, 0 < C ∧ FrostmanBallBound (μ : Measure (Space d)) s C
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter PlanarFalconer
open scoped ENNReal Topology
variable {d : ℕ}
public noncomputable def euclideanRieszPotential (μ : Measure (Space d)) (u : ℝ)
    (x : Space d) : ℝ≥0∞ := ∫⁻ y, (edist x y)^(-u) ∂μ
public noncomputable def euclideanEnergyMajorant (x : Space d) (u : ℝ) (n : ℕ) : Space d → ℝ≥0∞ :=
  (ball x (2*energyScale n)).indicator
    (fun _ => ENNReal.ofReal ((energyScale n/2)^(-u)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter PlanarFalconer
open scoped ENNReal Topology
variable {d : ℕ}
public noncomputable def rieszSmallBallBound (s C u : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal ((1/2:ℝ)^(-u)*C*2^s) *
    ∑' n : ℕ, (ENNReal.ofReal ((1/2:ℝ)^(s-u)))^n
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
public noncomputable def normalizedSliceLaw (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) : ProbabilityMeasure X :=
  ⟨(μ univ)⁻¹ • μ, ⟨by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hμ (measure_ne_top μ univ)]⟩⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
public noncomputable def centeredUnitCube (d : ℕ) : DyadicCube d :=
  ⟨WithLp.toLp 2 (fun _ => -(1/2:ℝ)),1⟩
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def originalIncidenceCost (B : ℕ) : ℝ :=
  max (165888*(4*(2:ℝ)^B)*(2*(B:ℝ)+13)*(64*(2:ℝ)^B+1)^2)
    (162*(64*(2:ℝ)^B+1)^2*(4*(2:ℝ)^B)^2)
end Falconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def sourceSmoothingLevels (sig kap : ℝ) : ℕ :=
  Nat.ceil (100*(1/sig+1/kap)+100)
public noncomputable def sourcePolicyBlock (N : ℕ) (kap : ℝ) : ℕ := Nat.ceil (kap*(N:ℝ))
public noncomputable def outerEntry (m₁ m₂ : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℕ := by
  classical
  exact ((Finset.range (N+1)).filter fun (n : ℕ) =>
    min (m₁ n-(n:ℝ)/(N:ℝ)) (m₂ n-(n:ℝ)/(N:ℝ)) ≤ β).sup id
public noncomputable def outerDescriptorList (m : ℝ → ℝ) (N q c : ℕ) : Finset PolicyDescriptor :=
  insert (.parallel 0 c) (policyDescriptorList (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) N q c N)
public noncomputable def outerEndpointMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) : Plane → UnitCircle → ℝ :=
  descriptorListMask Q ρ m N lam sig (sourceSmoothingLevels sig kap) 0
    (outerDescriptorList m N (sourcePolicyBlock N kap) c)
theorem sourcePolicyBlock_pos {N : ℕ} (hN : 0 < N) {kap : ℝ} (hkap : 0 < kap) :
    0 < sourcePolicyBlock N kap := by
  unfold sourcePolicyBlock
  exact Nat.ceil_pos.mpr (by positivity)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def distanceWeight (z : Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist z.1 z.2) ^ (-1/2 : ℝ))
public noncomputable def weightedDistance (π : Measure (Plane × Plane)) : Measure ℝ :=
  Measure.map (fun z => dist z.1 z.2) (π.withDensity distanceWeight)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal
public noncomputable def radialFailure (S : Plane → Set UnitCircle) : Set (Plane × Plane) :=
  {z | sourceRadialUnit z.1 z.2 ∈ S z.1}
public instance weightedDistance_finite (π : Measure (Plane × Plane))
    [IsFiniteMeasure (π.withDensity distanceWeight)] : IsFiniteMeasure (weightedDistance π) := by
  unfold weightedDistance
  infer_instance
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def actualClassDomain (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) : Set Plane :=
  leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T)
public noncomputable def actualClassMeasure (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) : Measure Plane :=
  normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def outerAllEntryFailure (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (x : Plane) : Set UnitCircle :=
  ⋃ c ∈ Finset.range (N+1), {dir | outerEndpointMask Q ρ m N lam sig kap c x dir ≠ 1}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public structure ActualClassFamily (Q : DyadicSquare) (μ : Measure Plane) (N H : ℕ)
    (δ lam sig : ℝ) (m : List ℕ → ℝ → ℝ) : Prop where
  count : (retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))).card ≤ (4*N+1)^(2*H+1)
  discarded : μ (retainedClassUnion Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))))ᶜ ≤
    ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
      (((4*N+1)^(2*H+1):ℕ):ENNReal)*ENNReal.ofReal (((2:ℝ)^N)^(-lam))
  mass : ∀ T ∈ retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
    ENNReal.ofReal (((2:ℝ)^N)^(-lam)) ≤
      classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N (N/H)) T univ
  profiles : ∀ T ∈ retainedClassLabels Q μ N (N/H) (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
    RegularizedProfileData Q
      (normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N (N/H)) T)
        N (N/H) δ lam (m T) ∧
    SourceAngularBounds Q
      (normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N (N/H)) T)
        (m T) N lam sig
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def retainedAngularFailure (Q : DyadicSquare) (μ : Measure Plane)
    (m : List ℕ → ℝ → ℝ) (N B : ℕ) (lam sig kap : ℝ) (x : Plane) : Set UnitCircle :=
  ⋃ T ∈ retainedClassLabels Q μ N B (ENNReal.ofReal (((2:ℝ)^N)^(-lam))),
    {dir | x ∈ actualClassDomain Q μ N B T ∧
      dir ∈ outerAllEntryFailure Q (actualClassMeasure Q μ N B T) (m T) N lam sig kap x}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def twoRootPairMask (Q₀ Q₁ : DyadicSquare) (ρ ν : Measure Plane)
    (m₀ m₁ : ℝ → ℝ) (N : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) : ENNReal :=
  let c := outerEntry m₀ m₁ N β
  ENNReal.ofReal (outerEndpointMask Q₀ ρ m₀ N lam sig kap c z.1 (sourceRadialUnit z.1 z.2) *
    outerEndpointMask Q₁ ν m₁ N lam sig kap c z.2 (sourceRadialUnit z.1 z.2))
public noncomputable def retainedRootPairs (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (N B₀ B₁ : ℕ) (lam : ℝ) : Finset (List ℕ × List ℕ) :=
  (retainedClassLabels Q₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))).product
    (retainedClassLabels Q₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))))
public noncomputable def twoRootRetainedMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    (a : List ℕ × List ℕ) (z : Plane × Plane) : ENNReal :=
  (actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2).indicator
    (twoRootPairMask Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
      (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2) N lam sig kap β) z
public noncomputable def restoredTwoRootMask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (z : Plane × Plane) : ENNReal :=
  ∑ a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam,
    twoRootRetainedMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a z
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def restoredTwoRootCandidate (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => distanceWeight z*restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β z)).map
    (fun z => dist z.1 z.2)
public noncomputable def restoredTwoRootRemoved (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => distanceWeight z*(1-restoredTwoRootMask Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β z))).map
    (fun z => dist z.1 z.2)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def actualClassMass (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) : ℝ≥0 :=
  (μ (actualClassDomain Q μ N B T)).toNNReal
public instance actualClassMeasure_instFinite (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) : IsFiniteMeasure (actualClassMeasure Q μ N B T) := by
  constructor
  change (normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T) univ < ∞
  unfold normalizedClass; rw [Measure.smul_apply, smul_eq_mul]; simp only [classMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  change (μ (actualClassDomain Q μ N B T))⁻¹ * μ (actualClassDomain Q μ N B T) < ∞
  by_cases h : μ (actualClassDomain Q μ N B T) = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top μ _)]
    exact ENNReal.one_lt_top
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def endpointDescriptorGood (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (d : PolicyDescriptor) : Set (Plane × UnitCircle) :=
  {z | ∀ P ∈ dyadicPaths (descriptorAnchor d),
    z.1 ∈ (Q.descendant P).carrier →
    z.2 ∈ descriptorGoodSet Q ρ m N lam sig J i P d}
public noncomputable def positiveDistanceGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N q a t : ℕ) (lam sig : ℝ) (J i : ℕ) : Set (Plane × Plane) :=
  {z | ∀ d ∈ policyDescriptorList (fun n => m n-(n:ℝ)/(N:ℝ)) N q a t,
    (z.1, sourceRadialUnit z.2 z.1) ∈ endpointDescriptorGood Q ρ m N lam sig J i d ∧
    (z.2, sourceRadialUnit z.2 z.1) ∈ endpointDescriptorGood Q ρ m N lam sig J i d}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public structure PositiveDistanceData where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  N : ℕ
  q : ℕ
  a : ℕ
  t : ℕ
  lam : ℝ
  sig : ℝ
  J : ℕ
  i : ℕ
  X : CellPath
  Y : CellPath
namespace PositiveDistanceData
public noncomputable def good (d : PositiveDistanceData) : Set (Plane × Plane) :=
  positiveDistanceGoodSet d.Q d.ρ d.mass d.N d.q d.a d.t d.lam d.sig d.J d.i
public noncomputable def cellPair (d : PositiveDistanceData) : Measure (Plane × Plane) :=
  (d.ρ.restrict (d.Q.descendant d.X).carrier).prod
    (d.ρ.restrict (d.Q.descendant d.Y).carrier)
public noncomputable def pair (d : PositiveDistanceData) : Measure (Plane × Plane) :=
  d.cellPair.restrict d.good
public noncomputable def distance (d : PositiveDistanceData) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) d.pair
public instance cellPair_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    IsFiniteMeasure d.cellPair := by unfold cellPair; infer_instance
public instance pair_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    IsFiniteMeasure d.pair := by unfold pair; infer_instance
public instance distance_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    IsFiniteMeasure d.distance := by unfold distance; infer_instance
public noncomputable def width (d : PositiveDistanceData) : ℝ := (2:ℝ)^(-(d.t:ℝ))
public noncomputable def levelMass (d : PositiveDistanceData) : ℝ :=
  ((2:ℝ)^d.N)^(-d.mass d.a)
public noncomputable def normalization (d : PositiveDistanceData) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a) / d.levelMass^4)
public noncomputable def coincidence (d : PositiveDistanceData) : ℝ≥0∞ :=
  d.normalization * (d.pair.prod d.pair)
    {z | |dist z.1.1 z.1.2 - dist z.2.1 z.2.2| ≤ 100*d.width}
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def minimalMask (d : PositiveDistanceData) (z : Plane × Plane) : ℝ :=
  descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.1 (sourceRadialUnit z.2 z.1) *
  descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.2 (sourceRadialUnit z.2 z.1)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
 theorem normalized_vector_dist_le (u v : Plane) (hu : u ≠ 0) (hv : v ≠ 0) :
    dist (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ≤ 2*dist u v/‖u‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hid : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖u‖⁻¹ • (u-v) + (‖u‖⁻¹-‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have hcoeff : |‖u‖⁻¹-‖v‖⁻¹| * ‖v‖ = |‖v‖-‖u‖|/‖u‖ := by
    rw [show ‖u‖⁻¹-‖v‖⁻¹ = (‖v‖-‖u‖)/(‖u‖*‖v‖) by
      field_simp [ne_of_gt hu0, ne_of_gt hv0],
      abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hv0]
    field_simp [ne_of_gt hu0, ne_of_gt hv0]
  rw [dist_eq_norm, hid]
  calc
    _ ≤ ‖‖u‖⁻¹ • (u-v)‖ + ‖(‖u‖⁻¹-‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u-v‖/‖u‖ + |‖v‖-‖u‖|/‖u‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hu0), hcoeff]
      ring
    _ ≤ ‖u-v‖/‖u‖ + ‖u-v‖/‖u‖ := by
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ hu0.le
      simpa only [norm_sub_rev] using abs_norm_sub_norm_le v u
    _ = _ := by rw [dist_eq_norm]; ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def graphUncappedAngularScale (N : ℕ) (sig t : ℝ) : ℝ :=
  (2 : ℝ)^(-t) * ((2 : ℝ)^N)^(10*sig)
public noncomputable def graphAngularScale (N : ℕ) (sig t c₀ : ℝ) : ℝ :=
  min c₀ (graphUncappedAngularScale N sig t)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def spatialWeight (d : PositiveDistanceData) (z : Plane × Plane) : ℝ :=
  (dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ)) * d.minimalMask z
public def StronglySeparated (d : PositiveDistanceData) : Prop :=
  (d.Q.descendant d.X).side ≤ (2:ℝ)^(-(d.a:ℝ)) ∧
  (d.Q.descendant d.Y).side ≤ (2:ℝ)^(-(d.a:ℝ)) ∧
  100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ∧
  dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ))
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public noncomputable def weightedPair (d : PositiveDistanceData) : Measure (Plane × Plane) :=
  d.cellPair.withDensity (fun z => ENNReal.ofReal (d.levelMass^(-2:ℤ) * d.spatialWeight z))
public noncomputable def weightedDistance (d : PositiveDistanceData) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) d.weightedPair
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def stationarySineChart (θ : ℝ) : ℝ := 2 * Real.sin (θ / 2)
public noncomputable def stationarySineInverse (u : ℝ) : ℝ := 2 * Real.arcsin (u / 2)
public noncomputable def stationarySineJacobian (u : ℝ) : ℝ := (Real.sqrt (1 - u^2/4))⁻¹
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryCutoff : ContDiffBump (0:ℝ) :=
  ⟨1/2,1,by norm_num,by norm_num⟩
public noncomputable def stationaryChartCutoff : ContDiffBump (0:ℝ) :=
  ⟨1,3/2,by norm_num,by norm_num⟩
public noncomputable def extendedStationaryInverse (u : ℝ) : ℝ :=
  stationaryChartCutoff u * stationarySineInverse u
public noncomputable def stationaryWeight (u : ℝ) : ℝ :=
  stationaryCutoff u * stationarySineJacobian u
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryCosineChart (θ : ℝ) : ℝ := 2*Real.cos (θ/2)
public noncomputable def circleStationaryResidual (θ : ℝ) : ℝ :=
  1-stationaryCutoff (stationarySineChart θ)-stationaryCutoff (stationaryCosineChart θ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def compositionDerivativeCost (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ c : OrderedFinpartition n, ∏ j, ‖iteratedDeriv (c.partSize j) g x‖
public noncomputable def weightedCompositionCost (w : ℝ → ℂ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k:ℝ) * ‖iteratedDeriv k w x‖ * compositionDerivativeCost g (n-k) x
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff SchwartzMap
public noncomputable def stationaryAmplitude (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (stationaryWeight u : ℂ) * f (extendedStationaryInverse u)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def localizedCircleIntegral (Λ : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ θ in stationarySineInverse (-1)..stationarySineInverse 1,
    Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos θ:ℂ)) *
      (stationaryCutoff (stationarySineChart θ) : ℂ) * f θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
public noncomputable def stationaryDerivativeExpansion (f : ℝ → ℂ) (n : ℕ) (Λ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1),
    ((((k.factorial:ℝ)⁻¹*(Real.pi^2/(Λ/2))^k):ℝ):ℂ)*Complex.I^k *
      (((-2*(Real.pi:ℂ)*Complex.I)^(2*k))⁻¹ * iteratedDeriv (2*k) (stationaryAmplitude f) 0)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def cosineOscillator (Λ x : ℝ) : ℂ :=
  Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos x:ℂ))
public noncomputable def angularTransport (q f : ℝ → ℂ) : ℝ → ℂ :=
  deriv (fun x => q x * f x)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def circlePositivePiece (Λ : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ *
    (stationaryCutoff (stationarySineChart θ):ℂ)*f θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
public noncomputable def compactCircleResidual : ℝ → ℝ :=
  (Ioo (-Real.pi) Real.pi).indicator circleStationaryResidual
public noncomputable def circleResidualAmplitude (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (compactCircleResidual θ : ℂ)*f θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def angularTransportIterate (q : ℝ → ℂ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | n+1, f => deriv (fun x => q x * angularTransportIterate q n f x)
public noncomputable def angularTransportCost (q : ℝ → ℂ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, m, x => ∑ k ∈ Finset.range (m+2),
      ((m+1).choose k:ℝ) * ‖iteratedDeriv k q x‖ * angularTransportCost q n (m+1-k) x
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def sineZeroCutoff (η : ℝ) (hη : 0 < η) : ContDiffBump (0:ℝ) :=
  ⟨η/2,η,half_pos hη,half_lt_self hη⟩
public noncomputable def smoothInverseSine (η : ℝ) (hη : 0 < η) (θ : ℝ) : ℝ :=
  (1-sineZeroCutoff η hη (Real.sin θ))*(Real.sin θ)⁻¹
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def stationaryJet (n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ) *
    iteratedDeriv k (fun u => (stationaryWeight u : ℂ)) 0 *
      ∑ c : OrderedFinpartition (n-k),
        ((∏ j, iteratedDeriv (c.partSize j) extendedStationaryInverse 0 : ℝ):ℂ) *
          iteratedDeriv c.length f 0
public noncomputable def directStationaryOperator (j : ℕ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (2*Real.pi):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) *
    (((j.factorial:ℝ)⁻¹:ℝ):ℂ) * (-Complex.I/2)^j *
      stationaryJet (2*j) (fun u => f (u+θ))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def fullCircleStationaryExpansion (Λ : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I*(Λ:ℂ))*(fresnelCoefficient (Λ/2)*stationaryDerivativeExpansion f n Λ) +
    conj (Complex.exp (Complex.I*(Λ:ℂ))*(fresnelCoefficient (Λ/2)*
      stationaryDerivativeExpansion (fun θ => conj (f (θ+Real.pi))) n Λ))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
public noncomputable def angularBinKernel (t : ℝ) : ℝ :=
  Real.smoothTransition (t+1) - Real.smoothTransition t
theorem angularBinKernel_zero_left {t : ℝ} (ht : t ≤ -1) : angularBinKernel t = 0 := by
  unfold angularBinKernel
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
theorem angularBinKernel_zero_right {t : ℝ} (ht : 1 ≤ t) : angularBinKernel t = 0 := by
  unfold angularBinKernel
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le ht, sub_self]
theorem angularBinKernel_tsupport : tsupport angularBinKernel ⊆ Icc (-1 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra h
    exact ht (angularBinKernel_zero_left (le_of_not_ge h))
  · by_contra h
    exact ht (angularBinKernel_zero_right (le_of_not_ge h))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
public noncomputable def angularBinSelection (p : ℤ → Prop) (t : ℝ) : ℝ := by
  classical
  exact ∑' k : ℤ, if p k then angularBinKernel (t-k) else 0
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
public noncomputable def periodicAngularBin (n j : ℕ) (θ : ℝ) : ℝ :=
  angularBinSelection (fun k => (k % (n : ℤ)).toNat = j) ((n : ℝ)/(2*Real.pi)*θ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
public noncomputable def angularBinCount (δ : ℝ) : ℕ := ⌈2*Real.pi/δ⌉₊
theorem angularBinCount_pos {δ : ℝ} (hδ : 0 < δ) : 0 < angularBinCount δ := by
  exact Nat.ceil_pos.mpr (by positivity)
theorem angularBinCount_bounds {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi) :
    2*Real.pi/(angularBinCount δ : ℝ) ≤ δ ∧
      (angularBinCount δ : ℝ)/(2*Real.pi) ≤ 2/δ := by
  have hn : (0 : ℝ) < angularBinCount δ := by exact_mod_cast angularBinCount_pos hδ
  have hlo := Nat.le_ceil (2*Real.pi/δ)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.pi/δ by positivity)
  change 2*Real.pi/δ ≤ (angularBinCount δ : ℝ) at hlo
  change (angularBinCount δ : ℝ) < 2*Real.pi/δ+1 at hhi
  constructor
  · apply (div_le_iff₀ hn).mpr
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hlo
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    have hbase : 1 ≤ 2*Real.pi/δ := (le_div_iff₀ hδ).mpr (by simpa using hcap)
    calc
      _ ≤ 2*(2*Real.pi/δ) := by linarith
      _ = _ := by ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def scaledAngularTransportCost (Q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, m => ∑ k ∈ Finset.range (m+2),
      ((m+1).choose k : ℝ) * Q k * scaledAngularTransportCost Q n (m+1-k)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def selectedBinAmplitude (δ : ℝ) (S : Finset ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun θ => ((∑ k ∈ S, periodicAngularBin (angularBinCount δ) k θ : ℝ) : ℂ)*f θ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
namespace PositiveDistanceData
public noncomputable def pairMaskSymbol (d : PositiveDistanceData) (z : Plane × Plane)
    (dir : UnitCircle) : ℂ :=
  (descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t) z.1 dir : ℂ) *
  (descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t) z.2 dir : ℂ)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem originDescriptor_length_le_anchor (A : ℕ → ℝ) {N q b u : ℕ}
    {d : PolicyDescriptor} (hd : d ∈ originDescriptors A N q b u) :
    descriptorLength d ≤ descriptorAnchor d := by
  obtain hd | hd := Finset.mem_union.mp hd
  · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hd
    exact Nat.sub_le _ _
  · split_ifs at hd with h
    · obtain rfl := Finset.mem_singleton.mp hd
      dsimp [descriptorLength,descriptorAnchor]
      omega
    · simp at hd
theorem policyDescriptor_twice_length (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) {d : PolicyDescriptor}
    (hd : d ∈ policyDescriptorList A N q a t) :
    a + 2*descriptorLength d ≤ t := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,ha,ht,hw⟩ := Finset.mem_filter.mp hz
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  have hl := originDescriptor_length A hq hu hw hd
  have hp := originDescriptor_length_le_anchor A hd
  omega
theorem policyDescriptor_length_le_half (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) {d : PolicyDescriptor}
    (hd : d ∈ policyDescriptorList A N q a t) :
    descriptorLength d ≤ (t-a)/2 := by
  have := policyDescriptor_twice_length A hq hd
  omega
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public structure RootEndpointData where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  lam : ℝ
  J : ℕ
  i : ℕ
  S : Finset PolicyDescriptor
namespace RootEndpointData
public noncomputable def mask (d : RootEndpointData) (N : ℕ) (sig : ℝ) : Plane → UnitCircle → ℝ :=
  descriptorListMask d.Q d.ρ d.mass N d.lam sig d.J d.i d.S
public noncomputable def symbol (d : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : PolicyDescriptor → ℕ) (h : Plane → ℂ) : Plane → UnitCircle → ℂ :=
  inheritedCircleSymbol d.S id k d.Q d.ρ d.mass N d.lam sig d.J d.i h
public noncomputable def ofOuter (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig kap : ℝ) (c : ℕ) : RootEndpointData :=
  ⟨Q,ρ,m,lam,sourceSmoothingLevels sig kap,0,
    outerDescriptorList m N (sourcePolicyBlock N kap) c⟩
end RootEndpointData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def rootPairSymbol (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (dir : UnitCircle) : ℂ :=
  (d.mask N sig z.1 dir : ℂ)*(e.mask N sig z.2 dir : ℂ)
public noncomputable def rootPairMask (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) : ℝ :=
  d.mask N sig z.1 (sourceRadialUnit z.2 z.1) *
    e.mask N sig z.2 (sourceRadialUnit z.2 z.1)
public noncomputable def rootSpatialWeight (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) : ℝ :=
  (dist z.1 z.2)^(-(1/2:ℝ)) * rootPairMask d e N sig z
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
 theorem sourceUnitDirection_periodic : Function.Periodic sourceUnitDirection (2*Real.pi) := by
  intro θ
  rw [show θ+2*Real.pi = (θ+Real.pi)+Real.pi by ring,
    sourceUnitDirection_add_pi,sourceUnitDirection_add_pi]
  apply Subtype.ext
  simp [circleAntipode]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def circleAngularBin (n j : ℕ) (dir : UnitCircle) : ℝ :=
  periodicAngularBin n j (sourceAngle dir)
 theorem angularBinSelection_witness (p : ℤ → Prop) (t : ℝ)
    (h : angularBinSelection p t ≠ 0) : ∃ k : ℤ, p k ∧ |t-k| ≤ 1 := by
  classical
  have he : ∃ k : ℤ, (if p k then angularBinKernel (t-k) else 0) ≠ 0 := by
    by_contra hh
    push Not at hh
    exact h (by unfold angularBinSelection; simp only [hh, tsum_zero])
  obtain ⟨k,hk⟩ := he
  by_cases hp : p k
  · simp only [hp, ↓reduceIte] at hk
    have hs := angularBinKernel_tsupport (subset_closure hk)
    exact ⟨k,hp,abs_le.mpr hs⟩
  · simp [hp] at hk
 theorem angularBin_center_residue {n : ℕ} (hn : 0 < n) (j : ℕ) (k : ℤ)
    (hk : (k % (n : ℤ)).toNat = j) :
    sourceUnitDirection (2*Real.pi/(n : ℝ)*(k : ℝ)) =
      sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ)) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hr : k % (n : ℤ) = (j : ℤ) := by
    rw [← hk, Int.toNat_of_nonneg (Int.emod_nonneg k hn'.ne')]
  have he : (k : ℝ) = (j : ℝ)+(n : ℝ)*(k/(n : ℤ) : ℤ) := by
    exact_mod_cast (show k = (j : ℤ)+(n : ℤ)*(k/(n : ℤ)) by
      rw [← hr]; exact (Int.emod_add_mul_ediv k (n : ℤ)).symm)
  rw [he, show 2*Real.pi/(n : ℝ)*((j : ℝ)+(n : ℝ)*(k/(n : ℤ) : ℤ)) =
      2*Real.pi/(n : ℝ)*(j : ℝ)+(k/(n : ℤ) : ℤ)*(2*Real.pi) by field_simp]
  exact sourceUnitDirection_periodic.int_mul (k/(n : ℤ)) _
 theorem circleAngularBin_support_radius {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Function.support (circleAngularBin n j) ⊆
      closedBall (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) (4*Real.pi/(n : ℝ)) := by
  intro dir hdir
  let θ := sourceAngle dir
  let t := (n : ℝ)/(2*Real.pi)*θ
  obtain ⟨k,hk,hnear⟩ := angularBinSelection_witness _ t hdir
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ : (0 : ℝ) < 2*Real.pi := by positivity
  have hid : θ-2*Real.pi/(n : ℝ)*(k : ℝ) = (2*Real.pi/(n : ℝ))*(t-k) := by
    dsimp [t]
    field_simp
  have hdist : dist θ (2*Real.pi/(n : ℝ)*(k : ℝ)) ≤ 2*Real.pi/(n : ℝ) := by
    rw [Real.dist_eq, hid, abs_mul, abs_of_pos (by positivity)]
    simpa using mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 2*Real.pi/(n : ℝ))
  change dist dir _ ≤ _
  rw [← angularBin_center_residue hn j k hk, ← sourceUnitDirection_sourceAngle dir]
  change dist (sourceDirection θ) (sourceDirection _) ≤ _
  apply (sourceDirection_dist_le θ _).trans
  calc
    _ ≤ 2*(2*Real.pi/(n : ℝ)) := mul_le_mul_of_nonneg_left hdist (by norm_num)
    _ = _ := by ring
 theorem circleAngularBin_tsupport_radius {n : ℕ} (hn : 0 < n) (j : ℕ) :
    tsupport (circleAngularBin n j) ⊆
      closedBall (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) (4*Real.pi/(n : ℝ)) :=
  closure_minimal (circleAngularBin_support_radius hn j) isClosed_closedBall
 theorem circleAngularBin_diameter {n : ℕ} (hn : 0 < n) (j : ℕ)
    {dir φ : UnitCircle} (hdir : dir ∈ tsupport (circleAngularBin n j))
    (hφ : φ ∈ tsupport (circleAngularBin n j)) : dist dir φ ≤ 8*Real.pi/(n : ℝ) := by
  have h1 := circleAngularBin_tsupport_radius hn j hdir
  have h2 := circleAngularBin_tsupport_radius hn j hφ
  have hd := dist_triangle dir (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) φ
  rw [dist_comm (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) φ] at hd
  exact hd.trans ((add_le_add h1 h2).trans_eq (by ring))
 theorem circleAngularBin_scale_diameter {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (j : ℕ) {dir φ : UnitCircle}
    (hdir : dir ∈ tsupport (circleAngularBin (angularBinCount δ) j))
    (hφ : φ ∈ tsupport (circleAngularBin (angularBinCount δ) j)) : dist dir φ ≤ 4*δ := by
  have hb := (angularBinCount_bounds hδ hcap).1
  apply (circleAngularBin_diameter (angularBinCount_pos hδ) j hdir hφ).trans
  calc
    _ = 4*(2*Real.pi/(angularBinCount δ : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
public inductive AngularDifferentialExpr where
  | term (coefficient : ℂ) (order : ℕ)
  | add (p q : AngularDifferentialExpr)
  | comp (p q : AngularDifferentialExpr)
namespace AngularDifferentialExpr
public def order : AngularDifferentialExpr → ℕ
  | .term _ k => k
  | .add p q => max p.order q.order
  | .comp p q => p.order + q.order
public noncomputable def apply : AngularDifferentialExpr → (ℝ → ℂ) → (ℝ → ℂ)
  | .term c k, f => fun x => c * iteratedDeriv k f x
  | .add p q, f => fun x => p.apply f x + q.apply f x
  | .comp p q, f => p.apply (q.apply f)
public noncomputable def cost : AngularDifferentialExpr → ℝ
  | .term c _ => ‖c‖
  | .add p q => p.cost + q.cost
  | .comp p q => p.cost * q.cost
public def sum : List AngularDifferentialExpr → AngularDifferentialExpr
  | [] => .term 0 0
  | p :: ps => .add p (sum ps)
end AngularDifferentialExpr
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def angularFiniteSum {α : Type*} (s : Finset α)
    (p : α → AngularDifferentialExpr) : AngularDifferentialExpr :=
  AngularDifferentialExpr.sum (s.toList.map p)
public noncomputable def stationaryLeadingConstant : ℂ :=
  (Real.sqrt (2*Real.pi):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I)
public noncomputable def stationaryJetExpr (n : ℕ) : AngularDifferentialExpr :=
  angularFiniteSum (Finset.range (n+1)) (fun k =>
    angularFiniteSum Finset.univ (fun c : OrderedFinpartition (n-k) =>
      .term ((n.choose k:ℂ) * iteratedDeriv k (fun u => (stationaryWeight u:ℂ)) 0 *
        ((∏ j, iteratedDeriv (c.partSize j) extendedStationaryInverse 0:ℝ):ℂ)) c.length))
public noncomputable def directStationaryExpr (j : ℕ) : AngularDifferentialExpr :=
  .comp (.term (stationaryLeadingConstant * (((j.factorial:ℝ)⁻¹:ℝ):ℂ) *
    (-Complex.I/2)^j) 0) (stationaryJetExpr (2*j))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def inverseStationaryExpr : ℕ → AngularDifferentialExpr
  | 0 => .term stationaryLeadingConstant⁻¹ 0
  | n+1 => .comp (.term (-stationaryLeadingConstant⁻¹) 0)
      (angularFiniteSum (Finset.range (n+1)) (fun k =>
        .comp (directStationaryExpr (k+1)) (inverseStationaryExpr (n-k))))
termination_by n => n
decreasing_by omega
public noncomputable def inverseStationaryOperator (j : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (inverseStationaryExpr j).apply f
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def inverseDirectExpansion (q j : ℕ) (Λ : ℝ) (f : ℝ → ℂ) : ℂ :=
  Complex.exp (Complex.I*(Λ:ℂ)) * ((Λ^(-1/2:ℝ):ℝ):ℂ) *
    ∑ h ∈ Finset.range (q+1), ((Λ⁻¹:ℝ):ℂ)^h *
      directStationaryOperator h (inverseStationaryOperator j f) 0
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def inverseStationaryWeight (Λ : ℝ) (j : ℕ) : ℝ :=
  Λ^(1/2:ℝ)*(Λ⁻¹)^j
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def inverseCircleIntegral (n : ℕ) (Λ : ℝ) (ψ f : ℝ → ℂ) : ℂ :=
  ((Λ^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j *
    ∫ θ in (-Real.pi)..Real.pi,
      cosineOscillator Λ θ * (ψ θ * inverseStationaryOperator j f θ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def rotatedInverseCircleIntegral (n : ℕ) (Λ θ₀ : ℝ)
    (ψ f : ℝ → ℂ) : ℂ :=
  ((Λ^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1), ((Λ⁻¹:ℝ):ℂ)^j *
    ∫ θ in (-Real.pi)..Real.pi,
      cosineOscillator Λ (θ-θ₀) * (ψ θ * inverseStationaryOperator j f θ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff Topology
public noncomputable def inverseCircleOperator (j : ℕ) (b : UnitCircle → ℂ) : UnitCircle → ℂ :=
  fun dir => inverseStationaryOperator j (fun θ => b (sourceUnitDirection θ)) (sourceAngle dir)
theorem inner_sourceDirection (θ φ : ℝ) :
    inner ℝ (sourceDirection θ) (sourceDirection φ) = Real.cos (θ-φ) := by
  unfold sourceDirection
  rw [LinearIsometryEquiv.inner_map_map]
  simp [Complex.inner, Real.cos_sub, -Complex.ofReal_cos, -Complex.ofReal_sin, mul_comm]
public noncomputable def sourceInverseCircleIntegral (n : ℕ) (r : ℝ) (Δ : Plane)
    (ψ b : UnitCircle → ℂ) : ℂ :=
  (((r*‖Δ‖)^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1), (((r*‖Δ‖)⁻¹:ℝ):ℂ)^j *
    ∫ dir, Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (dir:Plane) Δ:ℂ)) *
      (ψ dir * inverseCircleOperator j b dir) ∂sourceArcLength
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public def AngularBinActive (n j : ℕ) (e : UnitCircle) (radius : ℝ) : Prop :=
  ∃ dir ∈ tsupport (circleAngularBin n j), dist e dir < radius
public noncomputable def inactiveAngularLabels (n : ℕ) (e : UnitCircle) (radius : ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun j => ¬ AngularBinActive n j e radius)
theorem sourceUnitDirection_dist_sq (θ φ : ℝ) :
    dist (sourceUnitDirection θ) (sourceUnitDirection φ)^2 = 2-2*Real.cos (θ-φ) := by
  change dist (sourceDirection θ) (sourceDirection φ)^2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_sourceDirection, norm_sourceDirection, inner_sourceDirection]
  ring
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem periodic_sourceAngle_value {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    f (sourceAngle (sourceUnitDirection θ)) = f θ := by
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := hf.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm, add_comm] using hp θ
public noncomputable def sourceCircleRotate (axis : ℝ) (dir : UnitCircle) : UnitCircle :=
  sourceUnitDirection (sourceAngle dir + axis)
theorem sourceCircleRotate_comp (axis θ : ℝ) :
    sourceCircleRotate axis (sourceUnitDirection θ) = sourceUnitDirection (θ+axis) := by
  exact periodic_sourceAngle_value (f := fun t => sourceUnitDirection (t+axis))
    (fun t => by simpa only [add_right_comm] using sourceUnitDirection_periodic (t+axis)) θ
theorem sourceCircleRotate_dist (axis : ℝ) (dir eta : UnitCircle) :
    dist (sourceCircleRotate axis dir) (sourceCircleRotate axis eta) = dist dir eta := by
  rw [← sourceUnitDirection_sourceAngle dir, ← sourceUnitDirection_sourceAngle eta,
    sourceCircleRotate_comp, sourceCircleRotate_comp]
  have h₁ := sourceUnitDirection_dist_sq (sourceAngle dir+axis) (sourceAngle eta+axis)
  have h₂ := sourceUnitDirection_dist_sq (sourceAngle dir) (sourceAngle eta)
  rw [show sourceAngle dir+axis-(sourceAngle eta+axis) = sourceAngle dir-sourceAngle eta by ring] at h₁
  nlinarith [dist_nonneg (x := sourceUnitDirection (sourceAngle dir+axis))
    (y := sourceUnitDirection (sourceAngle eta+axis)),
    dist_nonneg (x := sourceUnitDirection (sourceAngle dir)) (y := sourceUnitDirection (sourceAngle eta))]
theorem sourceCircleRotate_isometry (axis : ℝ) : Isometry (sourceCircleRotate axis) :=
  Isometry.of_dist_eq (sourceCircleRotate_dist axis)
theorem sourceCircleRotate_add (a b : ℝ) (dir : UnitCircle) :
    sourceCircleRotate a (sourceCircleRotate b dir) = sourceCircleRotate (b+a) dir := by
  change sourceCircleRotate a (sourceUnitDirection (sourceAngle dir+b)) = _
  rw [sourceCircleRotate_comp]
  simp only [sourceCircleRotate, add_assoc]
@[simp] theorem sourceCircleRotate_zero (dir : UnitCircle) : sourceCircleRotate 0 dir = dir := by
  simp only [sourceCircleRotate, add_zero, sourceUnitDirection_sourceAngle]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def sourceParentAxis (P Q : DyadicSquare) : ℝ :=
  sourceAngle (sourceRadialUnit Q.center P.center)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def sourceCenteredCellDirection (X Y P Q : DyadicSquare) : UnitCircle :=
  sourceCircleRotate (-sourceParentAxis X Y) (sourceRadialUnit Q.center P.center)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
public noncomputable def graphConeBump : ContDiffBump (0 : ℝ) :=
  ⟨1/10, 1/5, by norm_num, by norm_num⟩
public noncomputable def graphConeCutoff (θ : ℝ) : ℂ := (graphConeBump θ : ℝ)
theorem graphConeCutoff_support : tsupport graphConeCutoff ⊆ Icc (-1/5 : ℝ) (1/5) := by
  have hb : tsupport (graphConeBump : ℝ → ℝ) = Icc (-1/5 : ℝ) (1/5) := by
    rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
    norm_num [graphConeBump]
  exact (tsupport_comp_subset (g := Complex.ofReal) rfl (graphConeBump : ℝ → ℝ)).trans hb.subset
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate ENNReal
public noncomputable def sourcePlaneWave (r : ℝ) (ω : UnitCircle) (x : Plane) : ℂ :=
  Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ))
public noncomputable def sourceDistanceF (ψ : UnitCircle → ℂ)
    (U V : ℝ × UnitCircle → ℂ) (r : ℝ) : ℂ :=
  ∫ ω, ψ ω * U (r,ω) * conj (V (r,ω)) ∂sourceArcLength
public noncomputable def sourceDistanceHF (a v : ℝ) (Ψ : ℝ → ℝ)
    (ψ : UnitCircle → ℂ) (U V : ℝ × UnitCircle → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(2*(v-a))) *
    ∫⁻ r, ‖sourceDistanceF ψ U V r‖ₑ^2 ∂sourceAngularShellMeasure v Ψ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def sourceDistanceKernel (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) (x y : Plane) : ℂ :=
  ∫ ω, sourcePlaneWave r ω (x-y) * (ψ ω * b₁ x ω * conj (b₂ y ω)) ∂sourceArcLength
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate ContDiff
public noncomputable def sourceConeCircle (axis : ℝ) (dir : UnitCircle) : ℂ :=
  graphConeCutoff (sourceAngle (sourceCircleRotate (-axis) dir))
public noncomputable def rotatedBinSelection (n : ℕ) (S : Finset ℕ) (axis : ℝ)
    (dir : UnitCircle) : ℂ :=
  ((∑ j ∈ S, circleAngularBin n j (sourceCircleRotate (-axis) dir) : ℝ) : ℂ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceParentInactiveSelection (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) : UnitCircle → ℂ :=
  rotatedBinSelection (angularBinCount (graphUncappedAngularScale N sig t))
    (inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig t))
      (sourceCenteredCellDirection X Y (X.descendant A) (Y.descendant B))
      (3*graphUncappedAngularScale N sig t)) (sourceParentAxis X Y)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def orderedDerivAssignments {ι : Type*} [DecidableEq ι]
    (S : Finset ι) : ℕ → List (ι → ℕ)
  | 0 => [fun _ => 0]
  | n+1 => (orderedDerivAssignments S n).flatMap
      (fun k => S.toList.map (fun i => Function.update k i (k i+1)))
public noncomputable def assignedDerivProduct {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℂ) (k : ι → ℕ) : ℝ → ℂ :=
  fun x => ∏ i ∈ S, iteratedDeriv (k i) (f i) x
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
namespace AngularDifferentialExpr
public noncomputable def terms : AngularDifferentialExpr → List (ℂ × ℕ)
  | .term c k => [(c,k)]
  | .add p q => p.terms ++ q.terms
  | .comp p q => p.terms.flatMap (fun a => q.terms.map (fun b => (a.1*b.1,a.2+b.2)))
end AngularDifferentialExpr
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def inverseLeibnizTerms {ι : Type*} [DecidableEq ι] (j : ℕ) (S : Finset ι) :
    List (ℂ × (ι → ℕ)) :=
  (inverseStationaryExpr j).terms.flatMap (fun a =>
    (orderedDerivAssignments S a.2).map (fun k => (a.1,k)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public abbrev RootMaskIndex := PolicyDescriptor ⊕ PolicyDescriptor
public noncomputable def rootMaskIndices (d e : RootEndpointData) : Finset RootMaskIndex := d.S.disjSum e.S
public def rootMaskDescriptor : RootMaskIndex → PolicyDescriptor := Sum.elim id id
public noncomputable def rootAngleFactor (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) : RootMaskIndex → ℝ → ℝ :=
  Sum.elim
    (fun b => descriptorAngleMask d.Q d.ρ d.mass N d.lam sig d.J d.i b z.1)
    (fun b => descriptorAngleMask e.Q e.ρ e.mass N e.lam sig e.J e.i b z.2)
public noncomputable def rootAssignmentScale (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) : ℝ :=
  ∏ b ∈ rootMaskIndices d e, (sourceAngularRadius N sig (descriptorLength (rootMaskDescriptor b)))⁻¹^(k b)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
theorem graph_quarterTurn_norm (v : Plane) : ‖quarterTurn v‖ = ‖v‖ := by
  simpa using norm_quarterTurn_add 0 v
theorem orthogonal_vector_quarterTurn (d w : Plane) (hw : w ≠ 0)
    (hd : planeDot d w = 0) :
    d = (planeDot d (quarterTurn w)/‖w‖^2) • quarterTurn w := by
  have hn : ‖w‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hs := EuclideanSpace.real_norm_sq_eq w
  simp only [Fin.sum_univ_two] at hs
  have hm0 : (d 0*w 0+d 1*w 1)*w 0 = 0 := by rw [← planeDot,hd,zero_mul]
  have hm1 : (d 0*w 0+d 1*w 1)*w 1 = 0 := by rw [← planeDot,hd,zero_mul]
  ext i
  fin_cases i <;> simp [quarterTurn, planeDot] <;> field_simp <;> rw [hs] <;> nlinarith
public noncomputable def graphChartZ (u v : Plane) : ℝ :=
  planeDot (u-v) (quarterTurn (u+v))/‖u+v‖^2
theorem graph_chart_difference (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : u+v ≠ 0) : u-v = graphChartZ u v • quarterTurn (u+v) := by
  apply orthogonal_vector_quarterTurn _ _ hw
  have hs₁ := EuclideanSpace.real_norm_sq_eq u
  have hs₂ := EuclideanSpace.real_norm_sq_eq v
  rw [hu] at hs₁
  rw [hv] at hs₂
  simp only [Fin.sum_univ_two] at hs₁ hs₂
  simp [planeDot]
  nlinarith
theorem graph_chart_radius_identity (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : u+v ≠ 0) : ‖u+v‖*Real.sqrt (1+(graphChartZ u v)^2) = 2 := by
  have hpar : ‖u+v‖^2+‖u-v‖^2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hu, hv]
    ring
  have hd := congrArg (fun w : Plane => ‖w‖^2) (graph_chart_difference u v hu hv hw)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, graph_quarterTurn_norm] at hd
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+(graphChartZ u v)^2)
  have he : (‖u+v‖*Real.sqrt (1+(graphChartZ u v)^2))^2 = (2:ℝ)^2 := by
    rw [mul_pow,hs]
    nlinarith
  exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp he
theorem graph_chart_nondegenerate_bound (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hchart : 1/2 ≤ ‖u+v‖) :
    Real.sqrt (1+(graphChartZ u v)^2) ≤ 4 ∧ |graphChartZ u v| ≤ 4 := by
  have hw : u+v ≠ 0 := norm_pos_iff.mp (by linarith)
  have he := graph_chart_radius_identity u v hu hv hw
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1+(graphChartZ u v)^2)
  have hspos := Real.sqrt_nonneg (1+(graphChartZ u v)^2)
  have hb : Real.sqrt (1+(graphChartZ u v)^2) ≤ 4 := by nlinarith
  exact ⟨hb, by nlinarith [sq_abs (graphChartZ u v),abs_nonneg (graphChartZ u v)]⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem circle_sign_norm (s : ℝ) (hs : s = 1 ∨ s = -1) (ω : UnitCircle) :
    ‖s • (ω:Plane)‖ = 1 := by
  rcases hs with rfl | rfl <;> simp [ω.property]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def graphSignPlus (p : Plane × Plane) : ℝ :=
  Real.smoothTransition ((‖p.1+p.2‖^2-1)/2)
public noncomputable def graphSignMinus (p : Plane × Plane) : ℝ := 1-graphSignPlus p
public noncomputable def circleGraphSignPlus (p : UnitCircle × UnitCircle) : ℝ :=
  graphSignPlus (p.1, p.2)
public noncomputable def circleGraphSignMinus (p : UnitCircle × UnitCircle) : ℝ :=
  graphSignMinus (p.1, p.2)
theorem circleGraphSignPlus_tsupport :
    tsupport circleGraphSignPlus ⊆ {p | 1 ≤ ‖(p.1:Plane)+(p.2:Plane)‖} := by
  apply closure_minimal
  · intro p hp
    have h : 0 < (‖(p.1:Plane)+(p.2:Plane)‖^2-1)/2 :=
      not_le.mp (fun hn => hp (Real.smoothTransition.zero_of_nonpos hn))
    change 1 ≤ ‖(p.1:Plane)+(p.2:Plane)‖
    nlinarith [norm_nonneg ((p.1:Plane)+(p.2:Plane))]
  · exact isClosed_le continuous_const (by fun_prop)
theorem circleGraphSignMinus_tsupport :
    tsupport circleGraphSignMinus ⊆ {p | 1 ≤ ‖(p.1:Plane)-(p.2:Plane)‖} := by
  apply closure_minimal
  · intro p hp
    have h : (‖(p.1:Plane)+(p.2:Plane)‖^2-1)/2 < 1 := by
      apply not_le.mp
      intro hn
      apply hp
      change 1-Real.smoothTransition _ = 0
      rw [Real.smoothTransition.one_of_one_le hn, sub_self]
    have he : ‖(p.1:Plane)+(p.2:Plane)‖^2+‖(p.1:Plane)-(p.2:Plane)‖^2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, p.1.property, p.2.property]
      ring
    change 1 ≤ ‖(p.1:Plane)-(p.2:Plane)‖
    nlinarith [norm_nonneg ((p.1:Plane)-(p.2:Plane))]
  · exact isClosed_le continuous_const (by fun_prop)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def graphBinWeight (n j k : ℕ) (p : UnitCircle × UnitCircle) : ℝ :=
  circleAngularBin n j p.1 * circleAngularBin n k p.2
public noncomputable def graphDistanceWeight (axis : ℝ) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ℂ :=
  (graphBinWeight n j k p : ℂ) * sourceConeCircle axis p.1 * conj (sourceConeCircle axis p.2)
public noncomputable def graphProductWeight (plus : Bool) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ℂ :=
  ((graphBinWeight n j k p *
    (if plus then circleGraphSignPlus p else circleGraphSignMinus p)) : ℝ)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
public abbrev GraphLiftSpace := Fin 3 → ℝ
public noncomputable def graphLiftMap (p : GraphLiftSpace) : GraphLiftSpace :=
  ![p 0*Real.sqrt (1+(p 2)^2)/2, p 1+Real.arctan (p 2), p 1-Real.arctan (p 2)]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def graphPolarMap (p : GraphLiftSpace) : GraphLiftSpace :=
  ![p 0*Real.cos (p 1), p 0*Real.sin (p 1), p 2]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def graphCartesianFrequency (x : GraphLiftSpace) : Plane := WithLp.toLp 2 ![x 0,x 1]
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def graphPolarRectangle (a b : ℝ) : Set (ℝ × ℝ) :=
  (Ioo a b) ×ˢ (Ioo (-Real.pi) Real.pi)
public noncomputable def graphPlaneEquiv : (ℝ × ℝ) ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphPlaneAngle (η : Plane) : ℝ :=
  (polarCoord (graphPlaneEquiv.symm η)).2
public def graphGlobalSlice (a b z : ℝ) : Set Plane :=
  graphPlaneEquiv '' (polarCoord.symm ''
    graphPolarRectangle (2*a/Real.sqrt (1+z^2)) (2*b/Real.sqrt (1+z^2)))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def graphPlaneSlit : Set Plane := graphPlaneEquiv.symm ⁻¹' polarCoord.source
public def graphGlobalAnnulus (a b z : ℝ) : Set Plane :=
  {η | ‖η‖*Real.sqrt (1+z^2)/2 ∈ Ioo a b}
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def graphFourAmplitude (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (u v : UnitCircle) : ℂ :=
  W (u,v) * (b 0 (x 0) u * conj (b 1 (x 1) u)) *
    (b 2 (x 2) v * conj (b 3 (x 3) v))
public noncomputable def graphFourKernel (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (x : Fin 4 → Plane)
    (r : ℝ) (u v : UnitCircle) : ℂ :=
  (sourcePlaneWave r u (x 0-x 1) * sourcePlaneWave r v (x 2-x 3)) *
    graphFourAmplitude b W x u v
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def rootLeftSymbol (d : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) : Plane → UnitCircle → ℂ :=
  d.symbol N sig (fun b => k (.inl b)) (fun _ => 1)
public noncomputable def rootRightSymbol (e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) : Plane → UnitCircle → ℂ :=
  e.symbol N sig (fun b => k (.inr b)) (fun _ => 1)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public abbrev PairMaskIndex := PolicyDescriptor × Fin 2
public noncomputable def pairMaskIndices (S : Finset PolicyDescriptor) : Finset PairMaskIndex :=
  S.product Finset.univ
public noncomputable def assignmentScale (S : Finset PolicyDescriptor) (N : ℕ) (sig : ℝ)
    (k : PairMaskIndex → ℕ) : ℝ :=
  ∏ a ∈ pairMaskIndices S, (sourceAngularRadius N sig (descriptorLength a.1))⁻¹^(k a)
namespace PositiveDistanceData
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ComplexConjugate
namespace PositiveDistanceData
public noncomputable def inverseDescriptorList (d : PositiveDistanceData) : Finset PolicyDescriptor :=
  policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
public noncomputable def inverseEndpointSymbol (d : PositiveDistanceData) (k : PairMaskIndex → ℕ)
    (l : Fin 2) : Plane → UnitCircle → ℂ :=
  inheritedCircleSymbol d.inverseDescriptorList id (fun b => k (b,l)) d.Q d.ρ d.mass
    d.N d.lam d.sig d.J d.i (fun _ => 1)
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
public noncomputable def rootAbsorbedCoefficient (d e : RootEndpointData) (N : ℕ) (sig : ℝ) (j : ℕ) (b : ℂ × (RootMaskIndex → ℕ)) : ℂ :=
  b.1 * ((2:ℝ)^(-(j:ℝ)*((N:ℝ)-0))*rootAssignmentScale d e N sig b.2 : ℝ)
public noncomputable def rootNormalizedKernel (d e : RootEndpointData) (N : ℕ) (sig : ℝ) (n : ℕ)
    (r : ℝ) (ψ : UnitCircle → ℂ) (z : Plane × Plane) : ℂ :=
  (((r*(2:ℝ)^(-(0:ℝ)))^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
    ((((r/(2:ℝ)^(N:ℝ))⁻¹)^j:ℝ):ℂ) *
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
        rootAbsorbedCoefficient d e N sig j b *
          (((((dist z.1 z.2/(2:ℝ)^(-(0:ℝ)))⁻¹)^j:ℝ):ℂ) *
            sourceDistanceKernel ψ (rootLeftSymbol d N sig b.2)
              (rootRightSymbol e N sig b.2) r z.1 z.2))).sum
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace PositiveDistanceData
public noncomputable def absorbedInverseCoefficient (d : PositiveDistanceData) (j : ℕ)
    (v : ℝ) (b : ℂ × (PairMaskIndex → ℕ)) : ℂ :=
  b.1 * ((2:ℝ)^(-(j:ℝ)*(v-d.a))*assignmentScale d.inverseDescriptorList d.N d.sig b.2 : ℝ)
public noncomputable def normalizedHighShellKernel (d : PositiveDistanceData) (n : ℕ)
    (v r : ℝ) (ψ : UnitCircle → ℂ) (z : Plane × Plane) : ℂ :=
  (((r*(2:ℝ)^(-(d.a:ℝ)))^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
    ((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ) *
      ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
        d.absorbedInverseCoefficient j v b *
          (((((dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))⁻¹)^j:ℝ):ℂ) *
            sourceDistanceKernel ψ (d.inverseEndpointSymbol b.2 0)
              (d.inverseEndpointSymbol b.2 1) r z.1 z.2))).sum
end PositiveDistanceData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal
public noncomputable def rootWeightedPair (d e : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measure (Plane × Plane) :=
  (d.ρ.prod e.ρ).withDensity (fun z => ENNReal.ofReal (rootSpatialWeight d e N sig z))
public noncomputable def rootWeightedDistance (d e : RootEndpointData) (N : ℕ) (sig : ℝ) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) (rootWeightedPair d e N sig)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
public noncomputable def rootNormalizedF (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (n : ℕ) (U V : DyadicSquare) (r : ℝ) : ℂ :=
  ∫ z, rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) z ∂d.ρ.prod e.ρ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
open scoped ComplexConjugate
public noncomputable def spatialPairPhase (s : ℝ) (ξ : Plane) (z : Plane × Plane) : ℂ :=
  spatialFourierPhase s ξ z.1 * conj (spatialFourierPhase s ξ z.2)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ComplexConjugate
public noncomputable def spatialPhasedSymbol (s : ℝ) (ξ : Plane)
    (b : Plane → UnitCircle → ℂ) (x : Plane) (ω : UnitCircle) : ℂ :=
  spatialFourierPhase s ξ x * b x ω
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceCellwiseDistanceF (P Q : DyadicSquare)
    (ρ ν : Measure Plane) (n m : ℕ) (M₁ M₂ : ℝ)
    (ψ : CellPath → CellPath → UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) : ℂ :=
  ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
    sourceDistanceF (ψ A B)
      (fun z => sourceAngularTransform ρ (P.descendant A).carrier M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν (Q.descendant B).carrier M₂ b₂ z.1 z.2) r
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def sourceRadialSquareEnergy (a v : ℝ) (Ψ : ℝ → ℝ) (F : ℝ → ℂ) : ℝ :=
  (2:ℝ)^(2*(v-a)) * ∫ r, ‖F r‖^2 ∂sourceAngularShellMeasure v Ψ
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceParentDistanceF (X Y : DyadicSquare) (ρ ν : Measure Plane)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ → ℂ :=
  sourceDistanceF (sourceConeCircle (sourceParentAxis X Y))
    (fun z => sourceAngularTransform ρ X.carrier M₁ b₁ z.1 z.2)
    (fun z => sourceAngularTransform ν Y.carrier M₂ b₂ z.1 z.2)
public noncomputable def sourceParentDiscardedF (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (ρ ν : Measure Plane) (n : ℕ)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ → ℂ :=
  sourceCellwiseDistanceF X Y ρ ν n n M₁ M₂
    (fun A B dir => sourceConeCircle (sourceParentAxis X Y) dir *
      sourceParentInactiveSelection N sig t X Y A B dir) b₁ b₂
public noncomputable def sourceParentRetainedF (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (ρ ν : Measure Plane) (n : ℕ)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ → ℂ :=
  sourceCellwiseDistanceF X Y ρ ν n n M₁ M₂
    (fun A B dir => sourceConeCircle (sourceParentAxis X Y) dir *
      (1-sourceParentInactiveSelection N sig t X Y A B dir)) b₁ b₂
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
public noncomputable def rootDistanceEndpointKernel (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (U V : DyadicSquare) (j : ℕ) (k : RootMaskIndex → ℕ) (r : ℝ) (z : Plane × Plane) : ℂ :=
  (((dist z.1 z.2)⁻¹)^j:ℝ) * sourceDistanceKernel (sourceConeCircle (sourceParentAxis U V))
    (rootLeftSymbol d N sig k) (rootRightSymbol e N sig k) r z.1 z.2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
public noncomputable def rootSpatialLeibnizCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (d e : RootEndpointData) (j : ℕ) : ℝ :=
  spatialFourierCost δ L hδ hL j *
    (((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b => ‖b.1‖)).sum * (2:ℝ)^j)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public structure RootShellData where
  left : RootEndpointData
  right : RootEndpointData
  N : ℕ
  sig : ℝ
  U : DyadicSquare
  V : DyadicSquare
namespace RootShellData
public noncomputable def indices (d : RootShellData) := rootMaskIndices d.left d.right
public noncomputable def endpointLeft (d : RootShellData) (k : RootMaskIndex → ℕ) := rootLeftSymbol d.left d.N d.sig k
public noncomputable def endpointRight (d : RootShellData) (k : RootMaskIndex → ℕ) := rootRightSymbol d.right d.N d.sig k
public noncomputable def coefficient (d : RootShellData) (j : ℕ) (b : ℂ × (RootMaskIndex → ℕ)) :=
  rootAbsorbedCoefficient d.left d.right d.N d.sig j b
public noncomputable def mainF (d : RootShellData) (n : ℕ) := rootNormalizedF d.left d.right d.N d.sig n d.U d.V
public noncomputable def measure (d : RootShellData) := rootWeightedDistance d.left d.right d.N d.sig
public noncomputable def cost (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) :=
  rootSpatialLeibnizCost δ L hδ hL d.left d.right j
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace RootShellData
public noncomputable def inversePhasedForm (d : RootShellData)
    (k : RootMaskIndex → ℕ) (ξ : Plane) : ℝ → ℂ :=
  sourceParentDistanceF d.U d.V
    d.left.ρ d.right.ρ 1 1
    (spatialPhasedSymbol 1 ξ (d.endpointLeft k))
    (spatialPhasedSymbol 1 ξ (d.endpointRight k))
public noncomputable def inverseSpatialMixture (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ)
    (k : RootMaskIndex → ℕ) (r : ℝ) : ℂ :=
  ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ * d.inversePhasedForm k ξ r
public noncomputable def inversePhasedBound (d : RootShellData) (j : ℕ) : ℝ :=
  (1*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))*
    sourceArcLength.real univ) * ((d.left.ρ d.U.carrier).toReal/1)*
    ((d.right.ρ d.V.carrier).toReal/1)
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
public noncomputable def inverseOrderForm (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) (r : ℝ) : ℂ :=
  ((inverseLeibnizTerms j (d.indices)).map (fun b =>
    d.coefficient j b*d.inverseSpatialMixture δ L hδ hL j b.2 r)).sum
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem graphChartZ_dist_le (u v u' v' : Plane)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
    (hw : 1/2 ≤ ‖u+v‖) (hw' : 1/2 ≤ ‖u'+v'‖) :
    |graphChartZ u v-graphChartZ u' v'| ≤ 10*(dist u u'+dist v v') := by
  have hd := graph_chart_difference u v hu hv (norm_pos_iff.mp (by linarith))
  have hd' := graph_chart_difference u' v' hu' hv' (norm_pos_iff.mp (by linarith))
  have hz := (graph_chart_nondegenerate_bound u' v' hu' hv' hw').2
  have hsum : ‖(u+v)-(u'+v')‖ ≤ dist u u'+dist v v' := by
    simpa only [dist_eq_norm] using dist_add_add_le u v u' v'
  have hdiff : ‖(u-v)-(u'-v')‖ ≤ dist u u'+dist v v' := by
    simpa only [dist_eq_norm] using dist_sub_sub_le u v u' v'
  have he : (graphChartZ u v-graphChartZ u' v') • quarterTurn (u+v) =
      ((u-v)-(u'-v'))-graphChartZ u' v' • quarterTurn ((u+v)-(u'+v')) := by
    rw [quarterTurn_sub, smul_sub, hd, hd', sub_smul]
    abel
  have hn : |graphChartZ u v-graphChartZ u' v'| *‖u+v‖ ≤
      5*(dist u u'+dist v v') := by
    calc
      _ = ‖(graphChartZ u v-graphChartZ u' v') • quarterTurn (u+v)‖ := by
        rw [norm_smul, Real.norm_eq_abs, graph_quarterTurn_norm]
      _ ≤ ‖(u-v)-(u'-v')‖+‖graphChartZ u' v' • quarterTurn ((u+v)-(u'+v'))‖ :=
        he ▸ norm_sub_le _ _
      _ = ‖(u-v)-(u'-v')‖+|graphChartZ u' v'| *‖(u+v)-(u'+v')‖ := by
        rw [norm_smul, Real.norm_eq_abs, graph_quarterTurn_norm]
      _ ≤ (dist u u'+dist v v')+4*(dist u u'+dist v v') :=
        add_le_add hdiff (mul_le_mul hz hsum (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  nlinarith [abs_nonneg (graphChartZ u v-graphChartZ u' v')]
public noncomputable def graphChartAxis (u v : Plane) : Plane := ‖u+v‖⁻¹ • (u+v)
theorem graphChartAxis_dist_le (u v u' v' : Plane)
    (hw : 1/2 ≤ ‖u+v‖) (hw' : 1/2 ≤ ‖u'+v'‖) :
    dist (graphChartAxis u v) (graphChartAxis u' v') ≤ 4*(dist u u'+dist v v') := by
  have hw0 : 0 < ‖u+v‖ := by linarith
  have hh := normalized_vector_dist_le (u+v) (u'+v') (norm_pos_iff.mp hw0)
    (norm_pos_iff.mp (by linarith))
  have hb : dist (u+v) (u'+v') ≤ dist u u'+dist v v' := dist_add_add_le _ _ _ _
  apply hh.trans
  apply (div_le_iff₀ hw0).mpr
  have ht : 0 ≤ dist u u'+dist v v' := by positivity
  nlinarith
theorem graph_sign_bin_pair_variation (s : ℝ) (hs : s = 1 ∨ s = -1)
    (p q : UnitCircle × UnitCircle)
    (hp : 1/2 ≤ ‖(p.1:Plane)+s • (p.2:Plane)‖)
    (hq : 1/2 ≤ ‖(q.1:Plane)+s • (q.2:Plane)‖) :
    |graphChartZ (p.1:Plane) (s • (p.2:Plane))-graphChartZ (q.1:Plane) (s • (q.2:Plane))|+
      dist (graphChartAxis (p.1:Plane) (s • (p.2:Plane)))
        (graphChartAxis (q.1:Plane) (s • (q.2:Plane))) ≤
      14*(dist p.1 q.1+dist p.2 q.2) := by
  have hz := graphChartZ_dist_le _ _ _ _ p.1.property (circle_sign_norm s hs p.2)
    q.1.property (circle_sign_norm s hs q.2) hp hq
  have ha := graphChartAxis_dist_le (p.1:Plane) (s • (p.2:Plane))
    (q.1:Plane) (s • (q.2:Plane)) hp hq
  have hd : dist (s • (p.2:Plane)) (s • (q.2:Plane)) = dist p.2 q.2 := by
    change dist (s • (p.2:Plane)) (s • (q.2:Plane)) = dist (p.2:Plane) (q.2:Plane)
    rcases hs with rfl | rfl <;> simp
  rw [hd] at hz ha
  change _ ≤ 10*(dist p.1 q.1+dist p.2 q.2) at hz
  change _ ≤ 4*(dist p.1 q.1+dist p.2 q.2) at ha
  linarith
theorem graph_complete_support_representative (s δ : ℝ) (hs : s = 1 ∨ s = -1)
    (S : Set (UnitCircle × UnitCircle)) (hS : S.Nonempty)
    (hchart : ∀ p ∈ S, 1/2 ≤ ‖(p.1:Plane)+s • (p.2:Plane)‖)
    (hbin : ∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 ≤ δ ∧ dist p.2 q.2 ≤ δ) :
    ∃ q ∈ S, ∀ p ∈ S,
      |graphChartZ (p.1:Plane) (s • (p.2:Plane))-graphChartZ (q.1:Plane) (s • (q.2:Plane))|+
      dist (graphChartAxis (p.1:Plane) (s • (p.2:Plane)))
        (graphChartAxis (q.1:Plane) (s • (q.2:Plane))) ≤ 28*δ := by
  obtain ⟨q,hq⟩ := hS
  refine ⟨q,hq,?_⟩
  intro p hp
  have hv := graph_sign_bin_pair_variation s hs p q (hchart p hp) (hchart q hq)
  have hb := hbin p hp q hq
  linarith
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
theorem sourceConeCircle_tsupport_dist (axis : ℝ) :
    tsupport (sourceConeCircle axis) ⊆ {dir | dist dir (sourceUnitDirection axis) ≤ 2/5} := by
  apply closure_minimal
  · intro dir hdir
    have ht := graphConeCutoff_support (subset_closure hdir)
    change sourceAngle (sourceCircleRotate (-axis) dir) ∈ Icc (-1/5:ℝ) (1/5) at ht
    have hd := sourceDirection_dist_le (sourceAngle (sourceCircleRotate (-axis) dir)) 0
    have hb : dist (sourceCircleRotate (-axis) dir) (sourceUnitDirection 0) ≤ 2/5 := by
      rw [← sourceUnitDirection_sourceAngle (sourceCircleRotate (-axis) dir)]
      change dist (sourceDirection _) (sourceDirection 0) ≤ _
      rw [Real.dist_eq, sub_zero] at hd
      have ha : |sourceAngle (sourceCircleRotate (-axis) dir)| ≤ 1/5 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      linarith
    have he := sourceCircleRotate_dist axis (sourceCircleRotate (-axis) dir) (sourceUnitDirection 0)
    simp only [sourceCircleRotate_add, neg_add_cancel, sourceCircleRotate_zero,
      sourceCircleRotate_comp, zero_add] at he
    change dist dir (sourceUnitDirection axis) ≤ 2/5
    rwa [he]
  · exact isClosed_le (by fun_prop) continuous_const
theorem sourceConeCircle_plus_nondegenerate (axis : ℝ) (u v : UnitCircle)
    (hu : u ∈ tsupport (sourceConeCircle axis)) (hv : v ∈ tsupport (sourceConeCircle axis)) :
    6/5 ≤ ‖(u:Plane)+(v:Plane)‖ := by
  have hu' := sourceConeCircle_tsupport_dist axis hu
  have hv' := sourceConeCircle_tsupport_dist axis hv
  let a : Plane := sourceDirection axis
  have ha : ‖a+a‖ = 2 := by
    rw [← two_smul ℝ a, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
    simp [a, norm_sourceDirection]
  have hd := dist_add_add_le a a (u:Plane) (v:Plane)
  have hn := norm_sub_norm_le (a+a) ((u:Plane)+(v:Plane))
  rw [ha] at hn
  rw [dist_eq_norm] at hd
  change dist (u:Plane) a ≤ 2/5 at hu'
  change dist (v:Plane) a ≤ 2/5 at hv'
  rw [dist_comm (u:Plane) a] at hu'
  rw [dist_comm (v:Plane) a] at hv'
  linarith
public noncomputable def circleGraphSignWeight (s : ℝ) : UnitCircle × UnitCircle → ℝ :=
  if s = 1 then circleGraphSignPlus else circleGraphSignMinus
theorem circleGraphSignWeight_nondegenerate (s : ℝ) (hs : s = 1 ∨ s = -1)
    {p : UnitCircle × UnitCircle} (hp : p ∈ tsupport (circleGraphSignWeight s)) :
    1/2 ≤ ‖(p.1:Plane)+s • (p.2:Plane)‖ := by
  rcases hs with rfl | rfl
  · simp only [circleGraphSignWeight] at hp
    simpa only [one_smul] using (show (1/2:ℝ) ≤ 1 by norm_num).trans
      (circleGraphSignPlus_tsupport hp)
  · norm_num [circleGraphSignWeight] at hp
    have hh := circleGraphSignMinus_tsupport hp
    simpa only [neg_one_smul, ← sub_eq_add_neg] using
      (show (1/2:ℝ) ≤ 1 by norm_num).trans hh
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphTransport (F : ℝ → UnitCircle → UnitCircle → ℂ)
    (Ψ : ℝ → ℝ) (R axis : ℝ) (p : ℝ × Plane) : ℂ :=
  (‖p.2‖*Real.sqrt (1+p.1^2))⁻¹ •
    (Ψ (‖p.2‖*Real.sqrt (1+p.1^2)/2) •
      F (R*(‖p.2‖*Real.sqrt (1+p.1^2)/2))
        (sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1))
        (sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+axis)))
public def graphTransportBox : Set (ℝ × Plane) := Icc (-4) 4 ×ˢ Metric.closedBall 0 8
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def graphOriginalKernel (b : Fin 4 → Plane → UnitCircle → ℂ)
    (W : UnitCircle × UnitCircle → ℂ) (Ψ : ℝ → ℝ) (R : ℝ)
    (p : ℝ × (UnitCircle × UnitCircle)) (x : Fin 4 → Plane) : ℂ :=
  Ψ (p.1/R) • graphFourKernel b W x p.1 p.2.1 p.2.2
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def sourceParentHF (a v : ℝ) (Ψ : ℝ → ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ≥0∞ :=
  sourceDistanceHF a v Ψ (sourceConeCircle (sourceParentAxis X Y))
    (fun z => sourceAngularTransform ρ X.carrier M₁ b₁ z.1 z.2)
    (fun z => sourceAngularTransform ν Y.carrier M₂ b₂ z.1 z.2)
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace RootShellData
public noncomputable def inversePhasedHF (d : RootShellData) (v : ℝ) (Ψ : ℝ → ℝ)
    (k : RootMaskIndex → ℕ) (ξ : Plane) : ℝ≥0∞ :=
  sourceParentHF (0:ℝ) v Ψ d.U d.V
    d.left.ρ d.right.ρ 1 1
    (spatialPhasedSymbol 1 ξ (d.endpointLeft k))
    (spatialPhasedSymbol 1 ξ (d.endpointRight k))
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace RootShellData
public noncomputable def inverseShellEnergies (d : RootShellData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {h | ∃ j ∈ Finset.range (n+1),
    ∃ b ∈ inverseLeibnizTerms j (d.indices),
    ∃ ξ, h = (d.inversePhasedHF v Ψ b.2 ξ).toReal}
public noncomputable def inverseShellSupremum (d : RootShellData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : ℝ := sSup (d.inverseShellEnergies n v Ψ)
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
public noncomputable def ofOuter (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam₁ lam₂ sig kap : ℝ) (c : ℕ) (U V : DyadicSquare) : RootShellData :=
  ⟨RootEndpointData.ofOuter Q₁ ρ m₁ N lam₁ sig kap c,
    RootEndpointData.ofOuter Q₂ ν m₂ N lam₂ sig kap c,N,sig,U,V⟩
end RootShellData
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def twoRootClassCoefficient (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (N B₀ B₁ : ℕ) (a : List ℕ × List ℕ) : ℝ≥0 :=
  actualClassMass Q₀ μ N B₀ a.1 * actualClassMass Q₁ ν N B₁ a.2
public noncomputable def twoRootClassMeasure (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    (a : List ℕ × List ℕ) : Measure ℝ :=
  (RootShellData.ofOuter Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
    (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2)
    N lam lam sig kap (outerEntry (m₀ a.1) (m₁ a.2) N β) Q₀ Q₁).measure
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set ComplexConjugate
open scoped ENNReal
public noncomputable def dyadicShell (N : ℕ) : Set ℝ :=
  {r | (2 : ℝ)^((N : ℝ)-1) ≤ |r| ∧ |r| ≤ (2 : ℝ)^((N : ℝ)+1)}
theorem dyadicShell_compact (N : ℕ) : IsCompact (dyadicShell N) := by
  have hc : IsClosed (dyadicShell N) :=
    (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro r hr
  exact abs_le.mp hr.2
theorem shell_energy_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (N : ℕ) :
    IntegrableOn (fun r => ‖charFun μ r‖^2) (dyadicShell N) volume := by
  exact ((continuous_charFun.norm.pow 2).continuousOn).integrableOn_compact
    (dyadicShell_compact N)
public noncomputable def shellEnergy (μ : Measure ℝ) (N : ℕ) : ℝ :=
  ∫ r in dyadicShell N, ‖charFun μ r‖^2
public noncomputable def variationDistance (τ σ : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ((τ : Measure ℝ).toSignedMeasure-(σ : Measure ℝ).toSignedMeasure).totalVariation univ
public def HasShellApproximations (τ : FiniteMeasure ℝ) : Prop :=
  ∃ τN : ℕ → FiniteMeasure ℝ, ∃ η γ Ctv Cshell : ℝ,
    0 < η ∧ 0 < γ ∧ 0 < Ctv ∧ 0 < Cshell ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      variationDistance τ (τN N) ≤ ENNReal.ofReal (Ctv*(2 : ℝ)^(-η*(N : ℝ))) ∧
      shellEnergy (τN N) N ≤ Cshell*(2 : ℝ)^(-γ*(N : ℝ))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def graphRotatedDistanceWeight (axis : ℝ) (n j k : ℕ)
    (p : UnitCircle × UnitCircle) : ℂ :=
  graphDistanceWeight 0 n j k (sourceCircleRotate (-axis) p.1, sourceCircleRotate (-axis) p.2)
theorem graphRotatedDistanceWeight_eq (axis : ℝ) (n j k : ℕ) (u v : UnitCircle) :
    graphRotatedDistanceWeight axis n j k (u,v) =
      (sourceConeCircle axis u * rotatedBinSelection n {j} axis u) *
        conj (sourceConeCircle axis v * rotatedBinSelection n {k} axis v) := by
  simp only [graphRotatedDistanceWeight, graphDistanceWeight, graphBinWeight,
    rotatedBinSelection, Finset.sum_singleton, sourceConeCircle,
    neg_zero, sourceCircleRotate_zero, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring
public noncomputable def graphSourceWeight (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    UnitCircle × UnitCircle → ℂ :=
  if distance then graphRotatedDistanceWeight axis n j k else graphProductWeight plus n j k
public noncomputable def graphSourceChartAxis (distance plus : Bool) : ℝ :=
  if distance then 0 else if plus then 0 else Real.pi
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ComplexConjugate
public def graphSourceSign (distance plus : Bool) : ℝ :=
  if distance then 1 else if plus then 1 else -1
theorem graphSourceSign_cases (distance plus : Bool) :
    graphSourceSign distance plus = 1 ∨ graphSourceSign distance plus = -1 := by
  cases distance <;> cases plus <;> norm_num [graphSourceSign]
public noncomputable def graphSourceBinDirection (distance : Bool) (axis : ℝ)
    (u : UnitCircle) : UnitCircle := if distance then sourceCircleRotate (-axis) u else u
theorem graphSourceBinDirection_continuous (distance : Bool) (axis : ℝ) :
    Continuous (graphSourceBinDirection distance axis) := by
  cases distance
  · exact continuous_id
  · exact (sourceCircleRotate_isometry (-axis)).continuous
theorem graphSourceBinDirection_dist (distance : Bool) (axis : ℝ) (u v : UnitCircle) :
    dist (graphSourceBinDirection distance axis u) (graphSourceBinDirection distance axis v) = dist u v := by
  cases distance
  · rfl
  · exact sourceCircleRotate_dist (-axis) u v
theorem graphSourceWeight_support_bins (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    tsupport (graphSourceWeight distance plus axis n j k) ⊆
      {p | graphSourceBinDirection distance axis p.1 ∈ tsupport (circleAngularBin n j) ∧
        graphSourceBinDirection distance axis p.2 ∈ tsupport (circleAngularBin n k)} := by
  apply closure_minimal
  · intro p hp
    constructor
    · apply subset_closure
      intro hz
      apply hp
      cases distance <;> simp_all [graphSourceWeight, graphSourceBinDirection,
        graphRotatedDistanceWeight, graphDistanceWeight, graphProductWeight, graphBinWeight]
    · apply subset_closure
      intro hz
      apply hp
      cases distance <;> simp_all [graphSourceWeight, graphSourceBinDirection,
        graphRotatedDistanceWeight, graphDistanceWeight, graphProductWeight, graphBinWeight]
  · exact (isClosed_closure.preimage ((graphSourceBinDirection_continuous distance axis).comp continuous_fst)).inter
      (isClosed_closure.preimage ((graphSourceBinDirection_continuous distance axis).comp continuous_snd))
theorem graphSourceWeight_support_nondegenerate (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    tsupport (graphSourceWeight distance plus axis n j k) ⊆
      {p | 1/2 ≤ ‖(p.1:Plane)+graphSourceSign distance plus • (p.2:Plane)‖} := by
  apply closure_minimal
  · intro p hp
    cases distance
    · have hs : p ∈ tsupport (circleGraphSignWeight (graphSourceSign false plus)) := by
        apply subset_closure
        intro hz
        apply hp
        cases plus <;> simp_all [graphSourceWeight, graphSourceSign, circleGraphSignWeight, graphProductWeight]
        norm_num at hz
        exact hp.2 hz
      exact circleGraphSignWeight_nondegenerate _ (graphSourceSign_cases false plus) hs
    · have he : graphRotatedDistanceWeight axis n j k p ≠ 0 := hp
      rw [graphRotatedDistanceWeight_eq] at he
      have hu : sourceConeCircle axis p.1 ≠ 0 := by intro hz; exact he (by simp [hz])
      have hv : sourceConeCircle axis p.2 ≠ 0 := by intro hz; exact he (by simp [hz])
      have hb := sourceConeCircle_plus_nondegenerate axis p.1 p.2 (subset_closure hu) (subset_closure hv)
      change 1/2 ≤ ‖(p.1:Plane)+(1:ℝ) • (p.2:Plane)‖
      simpa only [one_smul] using (by norm_num : (1/2:ℝ) ≤ 6/5).trans hb
  · exact isClosed_le continuous_const (by fun_prop)
theorem graphSourceWeight_complete_representative {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (distance plus : Bool) (axis : ℝ) (j k : ℕ)
    (hS : (tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty) :
    ∃ q ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k),
      ∀ p ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k),
      |graphChartZ (p.1:Plane) (graphSourceSign distance plus • (p.2:Plane))-
        graphChartZ (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))|+
      dist (graphChartAxis (p.1:Plane) (graphSourceSign distance plus • (p.2:Plane)))
        (graphChartAxis (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))) ≤ 112*δ := by
  have hb := graphSourceWeight_support_bins distance plus axis (angularBinCount δ) j k
  have hv := graph_complete_support_representative _ (4*δ) (graphSourceSign_cases distance plus) _ hS
    (graphSourceWeight_support_nondegenerate distance plus axis (angularBinCount δ) j k) ?_
  · convert hv using 1
    ring_nf
  · intro p hp q hq
    have h₁ := circleAngularBin_scale_diameter hδ hcap j (hb hp).1 (hb hq).1
    have h₂ := circleAngularBin_scale_diameter hδ hcap k (hb hp).2 (hb hq).2
    rw [graphSourceBinDirection_dist] at h₁ h₂
    exact ⟨h₁,h₂⟩
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff
public noncomputable def graphNormalizedAxis (η : Plane) : Plane := ‖η‖⁻¹ • η
public noncomputable def graphAlgebraicDirection (plus : Bool) (p : Plane × ℝ) : Plane :=
  (Real.sqrt (1+p.2^2))⁻¹ •
    (graphNormalizedAxis p.1 + (if plus then p.2 else -p.2) • quarterTurn (graphNormalizedAxis p.1))
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public noncomputable def frechetCompositionCost (g : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ∑ c : OrderedFinpartition n, ∏ j, ‖iteratedFDeriv ℝ (c.partSize j) g x‖
end PlanarFalconer
end OAI
end
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter
open scoped ContDiff Topology
public noncomputable def graphComplexCoordinate (η : Plane) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm η
public noncomputable def graphAngleCoordinate (positive plus : Bool) (p : Plane × ℝ) : ℝ :=
  Complex.arg (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1) +
    (if plus then Real.arctan p.2 else -Real.arctan p.2)
public noncomputable def graphAngularPullback (f : ℝ → ℂ) (plus : Bool) (c : ℝ)
    (p : Plane × ℝ) : ℂ := f (graphPlaneAngle p.1 +
      (if plus then Real.arctan p.2 else -Real.arctan p.2)+c)
public def graphAngleCompact (positive : Bool) : Set (Plane × ℝ) :=
  (closedBall 0 8 ∩ {p | 1/8 ≤ ‖p.1‖}) ∩
    {p | 0 ≤ (if positive then graphComplexCoordinate p.1 else -graphComplexCoordinate p.1).re}
end PlanarFalconer
end OAI
end

open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators ContDiff FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate
open OAI.Falconer OAI.PlanarFalconer OAI.Falconer.Regularization
public class FalcCut2 : Prop where
  t0 : ∀ {d : ℕ} {μ ν : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)} {Γ : ℕ → Set (OAI.Falconer.Space d × OAI.Falconer.Space d)} {q q' : ℝ}, OAI.Falconer.CapAvailable μ ν Γ q → q' ≤ q → OAI.Falconer.CapAvailable μ ν Γ q'
  t1 : ∀ {d k : ℕ} (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space k) (μ ν : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)) {Γ : ℕ → Set (OAI.Falconer.Space d × OAI.Falconer.Space d)} {Γ' : ℕ → Set (OAI.Falconer.Space k × OAI.Falconer.Space k)} {c q : ℝ}, (0 : ℝ) < c → ‖P‖ ≤ (1 : ℝ) → (0 : ℝ) ≤ q → (∀ (N : ℕ), MeasurableSet (Γ N)) → (∀ (N : ℕ), Γ N ⊆ Prod.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space k) (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space k) ⁻¹' Γ' N) → (∀ (N : ℕ), ∀ z ∈ Γ N, c ≤ ‖(P : OAI.Falconer.Space d → OAI.Falconer.Space k) (OAI.Falconer.radialDirection z.1 z.2)‖ ∧ c ≤ ‖(P : OAI.Falconer.Space d → OAI.Falconer.Space k) (OAI.Falconer.radialDirection z.2 z.1)‖) → OAI.Falconer.CapAvailable (μ.map (Measurable.aemeasurable (Continuous.measurable (ContinuousLinearMap.continuous P)))) (ν.map (Measurable.aemeasurable (Continuous.measurable (ContinuousLinearMap.continuous P)))) Γ' q → OAI.Falconer.CapAvailable μ ν Γ q
  t2 : ∀ {d : ℕ} {μ ν : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)} {Γ Γ' : ℕ → Set (OAI.Falconer.Space d × OAI.Falconer.Space d)} {q : ℝ}, OAI.Falconer.CapAvailable μ ν Γ q → (∀ (N : ℕ), MeasurableSet (Γ' N)) → (∀ (N : ℕ), Γ' N ⊆ Γ N) → OAI.Falconer.CapAvailable μ ν Γ' q
  t3 : ∀ {d : ℕ} (k : ℕ) (μ ν : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)) (Γ : ℕ → Set (OAI.Falconer.Space d × OAI.Falconer.Space d)), OAI.Falconer.CapAvailable μ ν Γ ((↑k : ℝ) - (1 : ℝ)) → (∀ (q : ℝ), (↑k : ℝ) - (1 : ℝ) ≤ q → q < (↑k : ℝ) - (1 / 2 : ℝ) → OAI.Falconer.CapAvailable μ ν Γ q → ∃ (q' : ℝ), q < q' ∧ q' ≤ (↑k : ℝ) - (1 / 2 : ℝ) ∧ OAI.Falconer.CapAvailable μ ν Γ q') → OAI.Falconer.CapAvailable μ ν Γ ((↑k : ℝ) - (1 / 2 : ℝ))
  t4 : ∀ {d : ℕ} {x : OAI.Falconer.Space d}, x ∈ (OAI.Falconer.centeredUnitCube d).carrier → ‖x‖ ≤ √(↑d : ℝ)
  t5 : ∀ {d m : ℕ} (μ : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)) {s C u : ℝ}, (0 : ℝ) < u → u < s → u < (↑m : ℝ) → OAI.Falconer.FrostmanBallBound (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)) s C → ∃ (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m) (ν : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)), IsCompact (↑ν : MeasureTheory.Measure (OAI.Falconer.Space d)).support ∧ (↑ν : MeasureTheory.Measure (OAI.Falconer.Space d)).AbsolutelyContinuous (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)) ∧ ∃ (D : ℝ), (0 : ℝ) < D ∧ OAI.Falconer.FrostmanBallBound (↑ν : MeasureTheory.Measure (OAI.Falconer.Space d)) u D ∧ OAI.Falconer.FrostmanBallBound (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) (↑ν : MeasureTheory.Measure (OAI.Falconer.Space d))) u D
  t6 : ∀ {d m : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)), IsCompact μ.support → ∀ (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m), (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) μ).support ⊆ (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) '' μ.support ∧ IsCompact (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) μ).support
  t7 : ∀ {d m : ℕ} (E : Set (OAI.Falconer.Space d)), IsCompact E → ∀ (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m), ∃ (a : ℝ), (0 : ℝ) < a ∧ ‖a • P‖ ≤ (1 : ℝ) ∧ ∀ x ∈ E, (a • P : OAI.Falconer.Space d → OAI.Falconer.Space m) x ∈ (OAI.Falconer.centeredUnitCube m).carrier
  t8 : ∀ {h : ℕ} (x : OAI.Falconer.Space h) {r : ℝ}, (∀ (i : Fin h), |x.ofLp i| ≤ r) → ‖x‖ ≤ (↑h : ℝ) * r
  t9 : ∀ {d m : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m) {a s C : ℝ}, (0 : ℝ) < a → OAI.Falconer.FrostmanBallBound (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) μ) s C → OAI.Falconer.FrostmanBallBound (MeasureTheory.Measure.map (⇑(a • P) : OAI.Falconer.Space d → OAI.Falconer.Space m) μ) s (C * a ^ (-s))
  t10 : ∀ {d : ℕ} (v : Fin d → OAI.Falconer.Space d) (hv : (OAI.Falconer.euclideanColumnMatrix v).det ≠ (0 : ℝ)) (x : OAI.Falconer.Space d), ((OAI.Falconer.euclideanColumnEquiv v hv).symm : OAI.Falconer.Space d → OAI.Falconer.Space d) x = OAI.Falconer.euclideanDualCoordinates v x
  t11 : ∀ {d : ℕ} (v : Fin d → OAI.Falconer.Space d), Matrix.gram ℝ v = (OAI.Falconer.euclideanColumnMatrix v).transpose * OAI.Falconer.euclideanColumnMatrix v
  t12 : ∀ {d : ℕ} (v : Fin d → OAI.Falconer.Space d), √(Matrix.gram ℝ v).det = |(OAI.Falconer.euclideanColumnMatrix v).det|
  t13 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {s C u : ℝ}, (0 : ℝ) < u → u < s → OAI.Falconer.FrostmanBallBound μ s C → ∃ B < ⊤, ∀ (x : OAI.Falconer.Space d), OAI.Falconer.euclideanRieszPotential μ u x ≤ B
  t14 : ∀ {K q a : ℝ}, (0 : ℝ) < a → ∀ᶠ (N : ℕ) in Filter.atTop, K ^ q ≤ ((2 : ℝ) ^ N) ^ a
  t15 : ∀ {d m : ℕ} (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m), ∃ (a : ℝ), (0 : ℝ) < a ∧ ‖a • P‖ ≤ (1 : ℝ)
  t16 : ∀ {lam ζ : ℝ}, (0 : ℝ) < lam → (0 : ℝ) < ζ → ∀ (C : ℝ), (0 : ℝ) ≤ C → ∃ (ε : ℝ), (0 : ℝ) < ε ∧ ε ≤ (1 / 8 : ℝ) ∧ ε ≤ lam / (16 : ℝ) ∧ ε ≤ ζ / (8 : ℝ) ∧ ∃ (N0 : ℕ), (0 : ℕ) < N0 ∧ ∀ (N : ℕ), N0 ≤ N → C * ((↑N : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (ε * (↑N : ℝ)) ≤ (2 : ℝ) ^ (lam / (4 : ℝ) * (↑N : ℝ)) ∧ C * (2 : ℝ) ^ ((2 : ℝ) * ε * (↑N : ℝ)) ≤ (2 : ℝ) ^ (ζ * (↑N : ℝ))
  t17 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (r : ℝ), MeasurableSet (OAI.Falconer.gaussianDirectionBand A r)
  t18 : ∀ {d h : ℕ} (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)) [MeasureTheory.SFinite ν] (r : ℝ), Measurable (@OAI.Falconer.gaussianDirectionMass d h ν r)
  t19 : ∀ {d h : ℕ} (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)) [MeasureTheory.IsFiniteMeasure ν] (A : Fin h → OAI.Falconer.Space d) (r : ℝ), MeasureTheory.IsFiniteMeasure (OAI.Falconer.gaussianDirectionSliceMeasure ν A r)
  t20 : ∀ {d h : ℕ} (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)) [MeasureTheory.SFinite ν] (A : Fin h → OAI.Falconer.Space d) (r ρ : ℝ), ((OAI.Falconer.gaussianDirectionSliceMeasure ν A r).prod (OAI.Falconer.gaussianDirectionSliceMeasure ν A r) : Set ((↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)) → ENNReal) {z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type) | Dist.dist z.1 z.2 < ρ} = ENNReal.ofReal (r ^ (-(↑h : ℝ))) ^ (2 : ℕ) * OAI.Falconer.gaussianDirectionCloseMass ν A r ρ
  t21 : ∀ {d h : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] (A : Fin h → OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) ≤ r → ∫⁻ (z : OAI.Falconer.Space h), (μ : Set (OAI.Falconer.Space d) → ENNReal) (OAI.Falconer.gaussianPointBand A z r) = ENNReal.ofReal (((2 : ℝ) * r) ^ h) * (μ : Set (OAI.Falconer.Space d) → ENNReal) Set.univ
  t22 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (z : OAI.Falconer.Space h) (r : ℝ), MeasurableSet (OAI.Falconer.gaussianPointBand A z r)
  t23 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (z : OAI.Falconer.Space h) {r : ℝ} {x y : OAI.Falconer.Space d}, x ∈ OAI.Falconer.gaussianPointBand A z r → y ∈ OAI.Falconer.gaussianPointBand A z r → ∀ (i : Fin h), |Inner.inner ℝ (x - y) (A i)| ≤ (2 : ℝ) * r
  t24 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) ≤ r → (MeasureTheory.MeasureSpace.volume : Set (OAI.Falconer.Space h) → ENNReal) {z : OAI.Falconer.Space h | x ∈ OAI.Falconer.gaussianPointBand A z r} = ENNReal.ofReal (((2 : ℝ) * r) ^ h)
  t25 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (i : Fin h), ((ContinuousLinearMap.adjoint : (OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space h) → OAI.Falconer.Space h →L[ℝ] OAI.Falconer.Space d) (OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space h → OAI.Falconer.Space d) ((EuclideanSpace.basisFun (Fin h) ℝ : Fin h → EuclideanSpace ℝ (Fin h)) i) = A i
  t26 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) (i : Fin h), ((OAI.Falconer.gaussianRowMap A : OAI.Falconer.Space d → OAI.Falconer.Space h) x).ofLp i = Inner.inner ℝ x (A i)
  t27 : ∀ {d h : ℕ} (A : Fin h → OAI.Falconer.Space d) (x : OAI.Falconer.Space d) {r : ℝ}, (∀ (i : Fin h), |Inner.inner ℝ x (A i)| ≤ r) → ‖(OAI.Falconer.gaussianRowMap A : OAI.Falconer.Space d → OAI.Falconer.Space h) x‖ ≤ (↑h : ℝ) * r
  t28 : ∀ {d h : ℕ} {u v : OAI.Falconer.Space d}, ‖u‖ = (1 : ℝ) → ‖v‖ = (1 : ℝ) → (0 : ℝ) ≤ Inner.inner ℝ u v → ∀ {r : ℝ}, (0 : ℝ) < r → (OAI.Falconer.gaussianRows d h : Set (Fin h → OAI.Falconer.Space d) → ENNReal) {A : Fin h → OAI.Falconer.Space d | ∀ (i : Fin h), |Inner.inner ℝ u (A i)| ≤ r ∧ |Inner.inner ℝ v (A i)| ≤ r} ≤ ENNReal.ofReal (((2 : ℝ) * OAI.Falconer.gaussianPairBandConstant * r ^ (2 : ℕ) / (Dist.dist u v + r)) ^ h)
  t29 : ∀ {d h : ℕ}, MeasureTheory.IsProbabilityMeasure (OAI.Falconer.gaussianRows d h)
  t30 : ∀ {d h : ℕ} (z : OAI.Falconer.Space d) {r : ℝ}, (0 : ℝ) < r → (OAI.Falconer.gaussianRows d h : Set (Fin h → OAI.Falconer.Space d) → ENNReal) {A : Fin h → OAI.Falconer.Space d | ∀ (i : Fin h), |Inner.inner ℝ z (A i)| ≤ r} ≤ ENNReal.ofReal ((OAI.Falconer.gaussianVectorBandConstant * r / (‖z‖ + r)) ^ h)
  t31 : (0 : ℝ) < OAI.Falconer.gaussianVectorBandConstant
  t32 : ∀ {h : ℕ} {r C : ℝ}, (0 : ℝ) < r → (0 : ℝ) ≤ C → ENNReal.ofReal (r ^ (-(↑h : ℝ))) * ENNReal.ofReal ((C * r) ^ h) = ENNReal.ofReal (C ^ h)
  t33 : ∀ {d h : ℕ} (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)) [MeasureTheory.SFinite ν] (r ρ : ℝ), ∫⁻ (A : Fin h → OAI.Falconer.Space d), OAI.Falconer.gaussianDirectionCloseMass ν A r ρ ∂OAI.Falconer.gaussianRows d h = ∫⁻ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)) in {z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type) | Dist.dist z.1 z.2 < ρ}, (OAI.Falconer.gaussianRows d h : Set (Fin h → OAI.Falconer.Space d) → ENNReal) {A : Fin h → OAI.Falconer.Space d | ∀ (i : Fin h), |Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) (A i)| ≤ r ∧ |Inner.inner ℝ (↑z.2 : OAI.Falconer.Space d) (A i)| ≤ r} ∂ν.prod ν
  t34 : ∀ {d h : ℕ} (ν : MeasureTheory.Measure (↑(OAI.Falconer.Sphere d) : Type)) [MeasureTheory.IsFiniteMeasure ν] {K q : ℝ}, (0 : ℝ) ≤ K → (↑h : ℝ) < q → ∀ (k : ℕ), (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) Set.univ ≤ (1 : ENNReal) → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∀ n ≤ k, (ν : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) (Metric.ball w ((1 : ℝ) / (2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ n) ^ q)) → (∀ᵐ (z : (↑(OAI.Falconer.Sphere d) : Type) × (↑(OAI.Falconer.Sphere d) : Type)) ∂ν.prod ν, (0 : ℝ) ≤ Inner.inner ℝ (↑z.1 : OAI.Falconer.Space d) (↑z.2 : OAI.Falconer.Space d)) → ∫⁻ (A : Fin h → OAI.Falconer.Space d), OAI.Falconer.gaussianDirectionMass ν ((1 : ℝ) / (2 : ℝ) ^ k) A ^ (2 : ℕ) ∂OAI.Falconer.gaussianRows d h ≤ ENNReal.ofReal (((2 : ℝ) * OAI.Falconer.gaussianPairBandConstant) ^ h) * (ENNReal.ofReal (K * ((1 : ℝ) + (2 : ℝ) ^ (↑h : ℝ) / ((1 : ℝ) - (2 : ℝ) ^ ((↑h : ℝ) - q)))) + (1 : ENNReal))
  t35 : ∀ (h : ℕ) (r a : ℝ), ((2 : ℝ) * OAI.Falconer.gaussianPairBandConstant * r ^ (2 : ℕ) / (a + r)) ^ h = ((2 : ℝ) * OAI.Falconer.gaussianPairBandConstant * r ^ (2 : ℕ)) ^ h * ((1 : ℝ) / (a + r)) ^ (↑h : ℝ)
  t36 : ∀ {d m : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {u : ℝ}, (0 : ℝ) < u → u < (↑m : ℝ) → OAI.PlanarFalconer.rieszEnergyOn μ u < ⊤ → ∀ᵐ (A : Fin m → OAI.Falconer.Space d) ∂OAI.Falconer.gaussianRows d m, OAI.PlanarFalconer.rieszEnergyOn (MeasureTheory.Measure.map (⇑(OAI.Falconer.gaussianRowMap A) : OAI.Falconer.Space d → OAI.Falconer.Space m) μ) u < ⊤
  t37 : ∀ {h : ℕ} {r C : ℝ}, (0 : ℝ) < r → (0 : ℝ) ≤ C → ENNReal.ofReal (r ^ (-(↑h : ℝ))) ^ (2 : ℕ) * ENNReal.ofReal ((C * r ^ (2 : ℕ)) ^ h) = ENNReal.ofReal (C ^ h)
  t38 : ∀ {d : ℕ} (i : Fin d), Measurable fun (v : Fin d → OAI.Falconer.Space d) => InnerProductSpace.gramSchmidt ℝ v i
  t39 : ∀ {d : ℕ} (v : Fin d → OAI.Falconer.Space d), √(Matrix.gram ℝ v).det = ∏ i : Fin d, ‖InnerProductSpace.gramSchmidt ℝ v i‖
  t40 : ∀ {B M : ℕ}, (0 : ℕ) < B → ∀ {δ : ℝ}, (0 : ℝ) < δ → δ ≤ (1 : ℝ) / ((4 : ℝ) * (2 : ℝ) ^ (B * M)) → ∃ (m : ℕ), M ≤ m ∧ (4 : ℝ) * δ ≤ (1 : ℝ) / (2 : ℝ) ^ (m * B) ∧ (1 : ℝ) / (2 : ℝ) ^ (m * B) ≤ (4 : ℝ) * (2 : ℝ) ^ B * δ
  t41 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] (E : Set (X × Y)) {P M I : ENNReal}, (μ : Set X → ENNReal) Set.univ ≤ P → (ν : Set Y → ENNReal) Set.univ ≤ M → P ≠ (0 : ENNReal) → P ≠ ⊤ → M ≠ (0 : ENNReal) → M ≠ ⊤ → I ≤ (μ.prod ν : Set (X × Y) → ENNReal) E → I / M ≤ (μ : Set X → ENNReal) Set.univ ∧ I / P ≤ (ν : Set Y → ENNReal) Set.univ
  t42 : ∀ {d m : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m) {a : ℝ} (ha : (0 : ℝ) < a), MeasureTheory.Measure.map (⇑(a • P) : OAI.Falconer.Space d → OAI.Falconer.Space m) μ = MeasureTheory.Measure.map (⇑(OAI.Falconer.radialZoom a (LT.lt.ne' ha) (0 : OAI.Falconer.Space m)) : OAI.Falconer.Space m → OAI.Falconer.Space m) (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) μ)
  t43 : ∀ {d : ℕ} {X : Type 0} [inst : MeasurableSpace X] {f : X → OAI.Falconer.Space d}, Measurable f → Measurable fun (x : X) => NormedSpace.normalize (f x)
  t44 : ∀ {d : ℕ} (e : OAI.Falconer.Space d ≃ₜ OAI.Falconer.Space d) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (z x : OAI.Falconer.Space d), ((e : OAI.Falconer.Space d → OAI.Falconer.Space d) z, (e : OAI.Falconer.Space d → OAI.Falconer.Space d) x) ∈ OAI.Falconer.zoomPairSet e G ↔ (z, x) ∈ G
  t45 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {s C : ℝ}, (0 : ℝ) < s → OAI.Falconer.FrostmanBallBound μ s C → MeasureTheory.NullSingletonClass μ
  t46 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [inst_1 : MeasureTheory.IsFiniteMeasure μ] (hμ : (μ : Set X → ENNReal) Set.univ ≠ (0 : ENNReal)) {P : X → Prop}, (∀ᵐ (x : X) ∂μ, P x) → ∀ᵐ (x : X) ∂(↑(OAI.Falconer.normalizedSliceLaw μ hμ) : MeasureTheory.Measure X), P x
  t47 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [inst_1 : MeasureTheory.IsFiniteMeasure μ] (hμ : (μ : Set X → ENNReal) Set.univ ≠ (0 : ENNReal)) (S : Set X), ((↑(OAI.Falconer.normalizedSliceLaw μ hμ) : MeasureTheory.Measure X) : Set X → ENNReal) S = ((μ : Set X → ENNReal) Set.univ)⁻¹ * (μ : Set X → ENNReal) S
  t48 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) [inst_1 : MeasureTheory.IsFiniteMeasure μ] (hμ : (μ : Set X → ENNReal) Set.univ ≠ (0 : ENNReal)) (S : Set X) {L B : ENNReal}, L ≤ (μ : Set X → ENNReal) Set.univ → (μ : Set X → ENNReal) S ≤ B → ((↑(OAI.Falconer.normalizedSliceLaw μ hμ) : MeasureTheory.Measure X) : Set X → ENNReal) S ≤ L⁻¹ * B
  t49 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [inst_2 : MeasureTheory.IsFiniteMeasure μ] [inst_3 : MeasureTheory.IsFiniteMeasure ν] (hμ : (μ : Set X → ENNReal) Set.univ ≠ (0 : ENNReal)) (hν : (ν : Set Y → ENNReal) Set.univ ≠ (0 : ENNReal)) (E : Set (X × Y)) {P M I : ENNReal}, (μ : Set X → ENNReal) Set.univ ≤ P → (ν : Set Y → ENNReal) Set.univ ≤ M → I ≤ (μ.prod ν : Set (X × Y) → ENNReal) E → (P * M)⁻¹ * I ≤ ((↑(OAI.Falconer.normalizedSliceLaw μ hμ) : MeasureTheory.Measure X).prod (↑(OAI.Falconer.normalizedSliceLaw ν hν) : MeasureTheory.Measure Y) : Set (X × Y) → ENNReal) E
  t50 : ∀ {d : ℕ} (u c x : OAI.Falconer.Space d) {R r : ℝ}, ‖c - x‖ ≤ R → (0 : ℝ) ≤ r → |Inner.inner ℝ u (NormedSpace.normalize (c - x))| ≤ r → |Inner.inner ℝ u x - Inner.inner ℝ u c| ≤ R * r
  t51 : ∀ {d : ℕ} {ι : Type 0} [Fintype ι] (μ : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)) (n : ι → ℕ) (P : (i : ι) → OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space (n i)) {u : ℝ}, (0 : ℝ) < u → (∀ (i : ι), OAI.PlanarFalconer.rieszEnergyOn (MeasureTheory.Measure.map (⇑(P i) : OAI.Falconer.Space d → OAI.Falconer.Space (n i)) (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d))) u < ⊤) → ∃ (ν : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)), IsCompact (↑ν : MeasureTheory.Measure (OAI.Falconer.Space d)).support ∧ (↑ν : MeasureTheory.Measure (OAI.Falconer.Space d)).AbsolutelyContinuous (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)) ∧ ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (i : ι), OAI.Falconer.FrostmanBallBound (MeasureTheory.Measure.map (⇑(P i) : OAI.Falconer.Space d → OAI.Falconer.Space (n i)) (↑ν : MeasureTheory.Measure (OAI.Falconer.Space d))) u C
  t52 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (ν : MeasureTheory.Measure (OAI.Falconer.Space d)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (z : OAI.Falconer.Space d) (B : Set (↑(OAI.Falconer.Sphere d) : Type)), MeasurableSet B → (OAI.Falconer.originalRadialSphereLaw w₀ ν G z : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) B = (ν : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | (z, x) ∈ G ∧ OAI.Falconer.normalizeToSphere w₀ (x - z) ∈ B}
  t53 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ν] (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (z : OAI.Falconer.Space d), MeasureTheory.IsFiniteMeasure (OAI.Falconer.originalRadialSphereLaw w₀ ν G z)
  t54 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (ν : MeasureTheory.Measure (OAI.Falconer.Space d)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (z : OAI.Falconer.Space d), (OAI.Falconer.originalRadialSphereLaw w₀ ν G z : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) Set.univ ≤ (ν : Set (OAI.Falconer.Space d) → ENNReal) Set.univ
  t55 :     ∀ {κ s t : ℝ},
      (0 : ℝ) < κ →
        κ ≤ (1 / 100 : ℝ) →
          κ ≤ s →
            s ≤ (1 : ℝ) - (8 : ℝ) * κ →
              s + (8 : ℝ) * κ ≤ t →
                t ≤ (2 : ℝ) →
                  ∃ (B : ℕ),
                    (0 : ℕ) < B ∧
                      Even B ∧
                        ∃ (lam : ℝ) (ζ : ℝ),
                          (0 : ℝ) < lam ∧
                            (0 : ℝ) < ζ ∧
                              ∃ (M : ℕ),
                                (0 : ℕ) < M ∧
                                  ∀ (m : ℕ),
                                    M ≤ m →
                                      ∀ (δ K : ℝ),
                                        (0 : ℝ) < δ →
                                          δ ≤ (1 : ℝ) →
                                            (1 : ℝ) ≤ K →
                                              (4 : ℝ) * δ ≤ (1 : ℝ) / (2 : ℝ) ^ (m * B) →
                                                (have J := (↑(Nat.log (2 : ℕ) ⌈((4 : ℝ) / δ + (1 : ℝ)) ^ (2 : ℕ)⌉₊ + (1 : ℕ)) : ℝ);
                                                  have F := ((16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (m * B)) / δ + (1 : ℝ)) ^ (2 : ℕ);
                                                  (41472 : ℝ) * K * J * F * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (lam / (4 : ℝ) * (↑(m * B) : ℝ)) ∧ (41472 : ℝ) * K * J * F * (4 : ℝ) ^ s ≤ (2 : ℝ) ^ (lam * (↑(m * B) : ℝ)) ∧ (81 : ℝ) * F ≤ (2 : ℝ) ^ (lam * (↑(m * B) : ℝ))) →
                                                  ∀ (P : Finset (OAI.Falconer.Space (2 : ℕ))), P.Nonempty → OAI.Falconer.InBoundedLineChart P → OAI.Falconer.FiniteSeparatedAt δ P → OAI.Falconer.NormalizedFiniteBallBound δ t K P → ∀ (V : OAI.Falconer.Space (2 : ℕ) → Finset (OAI.Falconer.Space (2 : ℕ))), (∀ x ∈ P, (V x).Nonempty ∧ OAI.Falconer.InBoundedLineChart (V x) ∧ OAI.Falconer.FiniteSeparatedAt δ (V x) ∧ OAI.Falconer.NormalizedFiniteBallBound δ s K (V x) ∧ ∀ l ∈ V x, OAI.Falconer.TubeIncident δ x l) → (2 : ℝ) ^ ((s + ζ) * (↑(m * B) : ℝ)) ≤ (162 : ℝ) * K * δ ^ s * ((16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (m * B)) / δ + (1 : ℝ)) ^ (2 : ℕ) * (↑(P.biUnion V).card : ℝ)
  t56 :     ∀ {N B : ℕ} {δ ε lam ζ s t : ℝ},
      (0 : ℝ) < δ →
        δ ≤ (1 : ℝ) →
          (0 : ℝ) ≤ ε →
            ε ≤ (1 / 8 : ℝ) →
              (0 : ℝ) ≤ lam →
                (0 : ℝ) ≤ s →
                  s ≤ (1 : ℝ) →
                    (0 : ℝ) ≤ t →
                      t ≤ (2 : ℝ) →
                        (1 : ℝ) / (2 : ℝ) ^ N ≤ (4 : ℝ) * (2 : ℝ) ^ B * δ →
                          OAI.Falconer.originalIncidenceCost B * ((↑N : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (ε * (↑N : ℝ)) ≤ (2 : ℝ) ^ (lam / (4 : ℝ) * (↑N : ℝ)) →
                            OAI.Falconer.originalIncidenceCost B * (2 : ℝ) ^ ((2 : ℝ) * ε * (↑N : ℝ)) ≤ (2 : ℝ) ^ (ζ * (↑N : ℝ)) →
                              have K := δ ^ (-ε);
                              have J := (↑(Nat.log (2 : ℕ) ⌈((4 : ℝ) / δ + (1 : ℝ)) ^ (2 : ℕ)⌉₊ + (1 : ℕ)) : ℝ);
                              have F := ((16 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ N) / δ + (1 : ℝ)) ^ (2 : ℕ);
                              ((41472 : ℝ) * K * J * F * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (lam / (4 : ℝ) * (↑N : ℝ)) ∧ (41472 : ℝ) * K * J * F * (4 : ℝ) ^ s ≤ (2 : ℝ) ^ (lam * (↑N : ℝ)) ∧ (81 : ℝ) * F ≤ (2 : ℝ) ^ (lam * (↑N : ℝ))) ∧ (162 : ℝ) * K * δ ^ s * F * δ ^ ((-2 : ℝ) * s - ε) ≤ (2 : ℝ) ^ ((s + ζ) * (↑N : ℝ))
  t57 : ∀ {X : Type 0} [inst : MeasurableSpace X] {n : ℕ} (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (i : Fin (n + (1 : ℕ))) (E : Set (Fin (n + (1 : ℕ)) → X)), MeasurableSet E → ∀ (C : ENNReal), (∀ (y : Fin n → X), (μ : Set X → ENNReal) {x : X | i.insertNth x y ∈ E} ≤ C) → (MeasureTheory.Measure.pi fun (x : Fin (n + (1 : ℕ))) => μ : Set (Fin (n + (1 : ℕ)) → X) → ENNReal) E ≤ C * (μ : Set X → ENNReal) Set.univ ^ n
  t58 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (μ : MeasureTheory.Measure X) (ν : MeasureTheory.Measure Y) [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] (E : Set (X × Y)), (0 : ENNReal) < (μ.prod ν : Set (X × Y) → ENNReal) E → (μ : Set X → ENNReal) Set.univ ≠ (0 : ENNReal) ∧ (ν : Set Y → ENNReal) Set.univ ≠ (0 : ENNReal)
  t59 : ∀ {d m : ℕ} (μ : MeasureTheory.ProbabilityMeasure (OAI.Falconer.Space d)), IsCompact (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)).support → ∀ (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m) [MeasureTheory.NullSingletonClass (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)))] {ε : ℝ}, (0 : ℝ) < ε → ∃ (A : Set (OAI.Falconer.Space d)) (B : Set (OAI.Falconer.Space d)), IsCompact A ∧ IsCompact B ∧ A ⊆ (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)).support ∧ B ⊆ (↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)).support ∧ (0 : ENNReal) < ((↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)) : Set (OAI.Falconer.Space d) → ENNReal) A ∧ (0 : ENNReal) < ((↑μ : MeasureTheory.Measure (OAI.Falconer.Space d)) : Set (OAI.Falconer.Space d) → ENNReal) B ∧ ∃ (r : ℝ) (c : ℝ), (0 : ℝ) < r ∧ (0 : ℝ) < c ∧ ∃ (w : OAI.Falconer.Space d), ‖w‖ = (1 : ℝ) ∧ ∀ a ∈ A, ∀ b ∈ B, r / (2 : ℝ) ≤ Dist.dist a b ∧ Dist.dist a b ≤ (2 : ℝ) * r ∧ c ≤ ‖(P : OAI.Falconer.Space d → OAI.Falconer.Space m) (OAI.Falconer.radialDirection a b)‖ ∧ c ≤ ‖(P : OAI.Falconer.Space d → OAI.Falconer.Space m) (OAI.Falconer.radialDirection b a)‖ ∧ Dist.dist (OAI.Falconer.radialDirection a b) w < ε
  t60 : ∀ {d m : ℕ} (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m) (x y : OAI.Falconer.Space d) {a b : ℝ}, (0 : ℝ) < a → a ≤ Dist.dist ((P : OAI.Falconer.Space d → OAI.Falconer.Space m) x) ((P : OAI.Falconer.Space d → OAI.Falconer.Space m) y) → Dist.dist x y ≤ b → a / b ≤ ‖(P : OAI.Falconer.Space d → OAI.Falconer.Space m) (OAI.Falconer.radialDirection x y)‖
  t61 : ∀ {d m : ℕ} (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)), IsCompact μ.support → IsCompact ν.support → ∀ (P : OAI.Falconer.Space d →L[ℝ] OAI.Falconer.Space m), (∀ x ∈ μ.support, ∀ y ∈ ν.support, (P : OAI.Falconer.Space d → OAI.Falconer.Space m) x ≠ (P : OAI.Falconer.Space d → OAI.Falconer.Space m) y) → Disjoint (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) μ).support (MeasureTheory.Measure.map (⇑P : OAI.Falconer.Space d → OAI.Falconer.Space m) ν).support
  t62 : ∀ {d : ℕ} {a R t : ℝ}, (0 : ℝ) < a → ∀ (w x : OAI.Falconer.Space d), |Inner.inner ℝ w (a • x) - t| ≤ R → |Inner.inner ℝ w x - t / a| ≤ R / a
  t63 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] (δ : ℝ), Measurable (OAI.Falconer.radialCollisionMass μ δ)
  t64 : ∀ {n : ℕ} (c : OAI.Falconer.Space (n + (1 : ℕ))) (r : ℝ), MeasurableSet (OAI.Falconer.radialTupleBad c r)
  t65 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {a : ℝ} (ha : (0 : ℝ) < a) (c x : OAI.Falconer.Space d) (r : ℝ), (MeasureTheory.Measure.map (⇑(OAI.Falconer.radialZoom a (LT.lt.ne' ha) c) : OAI.Falconer.Space d → OAI.Falconer.Space d) μ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) = (μ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball (c + a⁻¹ • x) (r / a))
  t66 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {a δ K s : ℝ} (ha : (0 : ℝ) < a), a ≤ (1 : ℝ) → (1 : ℝ) ≤ K → (0 : ℝ) ≤ s → (μ : Set (OAI.Falconer.Space d) → ENNReal) Set.univ ≤ (1 : ENNReal) → ∀ (c : OAI.Falconer.Space d), (∀ (x : OAI.Falconer.Space d) (r : ℝ), δ ≤ r → r ≤ (1 : ℝ) → (μ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (K * r ^ s)) → ∀ (x : OAI.Falconer.Space d) (r : ℝ), (0 : ℝ) < r → δ ≤ r → (MeasureTheory.Measure.map (⇑(OAI.Falconer.radialZoom a (LT.lt.ne' ha) c) : OAI.Falconer.Space d → OAI.Falconer.Space d) μ : Set (OAI.Falconer.Space d) → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (K * a ^ (-s) * r ^ s)
  t67 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {a s C : ℝ} (ha : (0 : ℝ) < a) (c : OAI.Falconer.Space d), OAI.Falconer.FrostmanBallBound μ s C → OAI.Falconer.FrostmanBallBound (MeasureTheory.Measure.map (⇑(OAI.Falconer.radialZoom a (LT.lt.ne' ha) c) : OAI.Falconer.Space d → OAI.Falconer.Space d) μ) s (C * a ^ (-s))
  t68 : ∀ {d : ℕ} {a : ℝ} (ha : (0 : ℝ) < a) (c x : OAI.Falconer.Space d), ‖(OAI.Falconer.radialZoom a (LT.lt.ne' ha) c : OAI.Falconer.Space d → OAI.Falconer.Space d) x‖ = a * ‖x - c‖
  t69 : ∀ {d : ℕ} (a : ℝ) (ha : a ≠ (0 : ℝ)) (c x y : OAI.Falconer.Space d), (OAI.Falconer.radialZoom a ha c : OAI.Falconer.Space d → OAI.Falconer.Space d) x - (OAI.Falconer.radialZoom a ha c : OAI.Falconer.Space d → OAI.Falconer.Space d) y = a • (x - y)
  t70 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {a : ℝ} (ha : (0 : ℝ) < a) (w : OAI.Falconer.Space d) (t r : ℝ), (MeasureTheory.Measure.map (⇑(OAI.Falconer.radialZoom a (LT.lt.ne' ha) (0 : OAI.Falconer.Space d)) : OAI.Falconer.Space d → OAI.Falconer.Space d) μ : Set (OAI.Falconer.Space d) → ENNReal) {y : OAI.Falconer.Space d | |Inner.inner ℝ w y - a * t| ≤ a * r} = (μ : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | |Inner.inner ℝ w x - t| ≤ r}
  t71 : ∀ {n : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space (n + (1 : ℕ)))) [MeasureTheory.IsFiniteMeasure μ] (c : OAI.Falconer.Space (n + (1 : ℕ))) {r R : ℝ}, (0 : ℝ) ≤ r → (∀ᵐ (x : OAI.Falconer.Space (n + (1 : ℕ))) ∂μ, ‖c - x‖ ≤ R) → ∀ (K : ENNReal), (∀ (u : OAI.Falconer.Space (n + (1 : ℕ))), ‖u‖ = (1 : ℝ) → (μ : Set (OAI.Falconer.Space (n + (1 : ℕ))) → ENNReal) {x : OAI.Falconer.Space (n + (1 : ℕ)) | |Inner.inner ℝ u x - Inner.inner ℝ u c| ≤ R * r} ≤ K) → (MeasureTheory.Measure.pi fun (x : Fin (n + (1 : ℕ))) => μ : Set (Fin (n + (1 : ℕ)) → OAI.Falconer.Space (n + (1 : ℕ))) → ENNReal) (OAI.Falconer.radialTupleBad c r) ≤ ((↑n : ENNReal) + (1 : ENNReal)) * K * (μ : Set (OAI.Falconer.Space (n + (1 : ℕ))) → ENNReal) Set.univ ^ n
  t72 : ∀ {d : ℕ} (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν] (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)), MeasurableSet G → ∀ (z : OAI.Falconer.Space d) (δ : ℝ), ∫⁻ (x : OAI.Falconer.Space d) in {x : OAI.Falconer.Space d | (z, x) ∈ G}, OAI.Falconer.radialCollisionMass μ δ (z, x) ∂ν = ∫⁻ (y : OAI.Falconer.Space d), (ν : Set (OAI.Falconer.Space d) → ENNReal) {x : OAI.Falconer.Space d | (z, x) ∈ G ∧ Dist.dist (NormedSpace.normalize (y - x)) (NormedSpace.normalize (z - x)) ≤ δ} ∂μ
  t73 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) {a : ℝ} (ha : (0 : ℝ) < a) (c z x : OAI.Falconer.Space d) (θ : ℝ), OAI.Falconer.radialCollisionMass (MeasureTheory.Measure.map (⇑(OAI.Falconer.radialZoom a (LT.lt.ne' ha) c) : OAI.Falconer.Space d → OAI.Falconer.Space d) μ) θ ((OAI.Falconer.radialZoom a (LT.lt.ne' ha) c : OAI.Falconer.Space d → OAI.Falconer.Space d) z, (OAI.Falconer.radialZoom a (LT.lt.ne' ha) c : OAI.Falconer.Space d → OAI.Falconer.Space d) x) = OAI.Falconer.radialCollisionMass μ θ (z, x)
  t74 : ∀ {n : ℕ} (c : OAI.Falconer.Space (n + (1 : ℕ))) {r : ℝ}, (0 : ℝ) < r → ∀ w ∉ OAI.Falconer.radialTupleBad c r, (∀ (i : Fin (n + (1 : ℕ))), ‖OAI.Falconer.radialPinTuple c w i‖ = (1 : ℝ)) ∧ r ^ (n + (1 : ℕ)) ≤ √(Matrix.gram ℝ (OAI.Falconer.radialPinTuple c w)).det
  t75 : ∀ {X : Type 0} [inst : PseudoMetricSpace X] [SecondCountableTopology X] [inst_2 : MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ] {K s q : ℝ}, (0 : ℝ) ≤ K → (0 : ℝ) ≤ s → s < q → ∀ (g N : ℕ), g ≤ N → (μ : Set X → ENNReal) Set.univ ≤ (1 : ENNReal) → (∀ (x : X), ∀ n ≤ N, (μ : Set X → ENNReal) (Metric.ball x ((1 : ℝ) / (2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 : ℝ) / (2 : ℝ) ^ n) ^ q)) → ∫⁻ (z : X × X) in {z : X × X | Dist.dist z.1 z.2 < (1 : ℝ) / (2 : ℝ) ^ g}, ENNReal.ofReal (((1 : ℝ) / (Dist.dist z.1 z.2 + (1 : ℝ) / (2 : ℝ) ^ N)) ^ s) ∂μ.prod μ ≤ ENNReal.ofReal (K * ((2 : ℝ) ^ g) ^ (s - q) * ((1 : ℝ) + (2 : ℝ) ^ s / ((1 : ℝ) - (2 : ℝ) ^ (s - q))))
  t76 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {s C u : ℝ}, (0 : ℝ) < u → u < s → OAI.Falconer.FrostmanBallBound μ s C → OAI.PlanarFalconer.rieszEnergyOn μ u < ⊤
  t77 : ∀ {d : ℕ} (v : Fin d → OAI.Falconer.Space d) (i : Fin d), ∃ (u : OAI.Falconer.Space d), ‖u‖ = (1 : ℝ) ∧ ∀ (w : Fin d → OAI.Falconer.Space d), (∀ j < i, w j = v j) → |Inner.inner ℝ u (w i)| ≤ ‖InnerProductSpace.gramSchmidt ℝ w i‖
  t78 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.SFinite μ] (c : OAI.Falconer.Space d) (r D B W : ℝ) (F : ENNReal), MeasurableSet (OAI.Falconer.troublesomePair μ c r D B W F)
  t79 : ∀ {d : ℕ} (e : OAI.Falconer.Space d ≃ₜ OAI.Falconer.Space d) {G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)}, MeasurableSet G → MeasurableSet (OAI.Falconer.zoomPairSet e G)
  t80 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N H : ℕ} {δ lam sig : ℝ} {m : List ℕ → ℝ → ℝ}, OAI.PlanarFalconer.ActualClassFamily Q μ N H δ lam sig m → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (OAI.PlanarFalconer.retainedClassUnion Q μ N (N / H) (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-lam))))ᶜ ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-2 : ℝ)) + (↑(((4 : ℕ) * N + (1 : ℕ)) ^ ((2 : ℕ) * H + (1 : ℕ))) : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-lam))
  t81 : ∀ {Q : OAI.PlanarFalconer.DyadicSquare} {μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane} {N H : ℕ} {δ lam sig : ℝ} {m : List ℕ → ℝ → ℝ}, OAI.PlanarFalconer.ActualClassFamily Q μ N H δ lam sig m → ∀ T ∈ OAI.PlanarFalconer.retainedClassLabels Q μ N (N / H) (ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-lam))), OAI.PlanarFalconer.RegularizedProfileData Q (OAI.PlanarFalconer.normalizedClass Q μ (OAI.PlanarFalconer.regularizationLeaves Q μ N) (OAI.PlanarFalconer.regularizationLabel Q μ N (N / H)) T) N (N / H) δ lam (m T) ∧ OAI.PlanarFalconer.SourceAngularBounds Q (OAI.PlanarFalconer.normalizedClass Q μ (OAI.PlanarFalconer.regularizationLeaves Q μ N) (OAI.PlanarFalconer.regularizationLabel Q μ N (N / H)) T) (m T) N lam sig
  t82 : ∀ (p : OAI.PlanarFalconer.AngularDifferentialExpr) (f : ℝ → ℂ), tsupport (p.apply f) ⊆ tsupport f
  t83 : ∀ (p : OAI.PlanarFalconer.AngularDifferentialExpr), (0 : ℝ) ≤ p.cost
  t84 : ∀ (p : OAI.PlanarFalconer.AngularDifferentialExpr) {n : ℕ}, p.order ≤ n → ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → ∀ (m : ℕ) (x : ℝ), (∀ k ≤ m + n, ‖iteratedDeriv k f x‖ ≤ C * D ^ k) → ‖iteratedDeriv m (p.apply f) x‖ ≤ p.cost * (C * D ^ (m + n))
  t85 : ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (k : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv k f)
  t86 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (n : ℕ), ⋃ P ∈ OAI.PlanarFalconer.dyadicPaths n, (Q.descendant P).carrier = Q.carrier
  t87 : ∀ (X : OAI.PlanarFalconer.DyadicSquare) {a : ℝ}, X.side ≤ (2 : ℝ) ^ (-a) → ∀ {A : OAI.PlanarFalconer.CellPath} {n : ℕ}, List.length A = n → (X.descendant A).side ≤ (2 : ℝ) ^ (-(a + (↑n : ℝ)))
  t88 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) ≤ Q.side → ∀ {x : OAI.PlanarFalconer.Plane}, x ∈ Q.carrier → Dist.dist x Q.center ≤ (3 / 4 : ℝ) * Q.side
  t89 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] (n : ℕ) (M : ℝ), ∑ P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ n, ((ρ : Set OAI.PlanarFalconer.Plane → ENNReal) (Q.descendant P).carrier).toReal / M = ((ρ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrier).toReal / M
  t90 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), (0 : ℝ) ≤ d.sig → (0 : ℕ) < d.q → d.sig * (↑d.N : ℝ) ≤ (↑d.q : ℝ) → d.a + (100 : ℕ) * d.q < d.t → ∀ {v : ℝ}, (↑d.t : ℝ) - d.sig * (↑d.N : ℝ) ≤ v → ∀ (j : ℕ) {b : ℂ × (OAI.PlanarFalconer.PairMaskIndex → ℕ)}, b ∈ OAI.PlanarFalconer.inverseLeibnizTerms j (OAI.PlanarFalconer.pairMaskIndices d.inverseDescriptorList) → ‖d.absorbedInverseCoefficient j v b‖ ≤ ‖b.1‖
  t91 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.SFinite d.ρ], ∀ᵐ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) ∂d.cellPair, z.1 ∈ (d.Q.descendant d.X).carrier ∧ z.2 ∈ (d.Q.descendant d.Y).carrier
  t92 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.IsFiniteMeasure d.ρ], MeasureTheory.IsFiniteMeasure d.cellPair
  t93 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.IsFiniteMeasure d.ρ], d.coincidence = d.normalization * (d.cellPair.prod d.cellPair : Set ((OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) → ENNReal) {z : (OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane | |Dist.dist z.1.1 z.1.2 - Dist.dist z.2.1 z.2.2| ≤ (100 : ℝ) * d.width ∧ z.1 ∈ d.good ∧ z.2 ∈ d.good}
  t94 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) {s : Set ℝ}, MeasurableSet s → (d.distance : Set ℝ → ENNReal) s = (d.cellPair : Set (OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) → ENNReal) {z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane | Dist.dist z.1 z.2 ∈ s ∧ z ∈ d.good}
  t95 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.IsFiniteMeasure d.ρ] (w : ℝ), (d.distance.prod d.distance : Set (ℝ × ℝ) → ENNReal) {z : ℝ × ℝ | |z.1 - z.2| ≤ w} = (d.pair.prod d.pair : Set ((OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) → ENNReal) {z : (OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane | |Dist.dist z.1.1 z.1.2 - Dist.dist z.2.1 z.2.2| ≤ w}
  t96 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.IsFiniteMeasure d.ρ], MeasureTheory.IsFiniteMeasure d.distance
  t97 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) (k : OAI.PlanarFalconer.PairMaskIndex → ℕ) (l : Fin (2 : ℕ)), Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => d.inverseEndpointSymbol k l z.1 z.2
  t98 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), (0 : ℝ) < d.Q.side → ∀ (j : ℕ) {b : ℂ × (OAI.PlanarFalconer.PairMaskIndex → ℕ)}, b ∈ OAI.PlanarFalconer.inverseLeibnizTerms j (OAI.PlanarFalconer.pairMaskIndices d.inverseDescriptorList) → ∀ (l : Fin (2 : ℕ)) (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖d.inverseEndpointSymbol b.2 l x dir‖ ≤ OAI.PlanarFalconer.symbolDerivativeConstant ((2 : ℕ) * j) ^ ((2 : ℕ) * j)
  t99 : ∀ (d e : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.IsFiniteMeasure d.ρ] [MeasureTheory.IsFiniteMeasure e.ρ] (F : ℝ × ℝ → ENNReal), Measurable F → ∀ (S : Set ((OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane)), ∫⁻ (z : (OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) in S, F (Dist.dist z.1.1 z.1.2, Dist.dist z.2.1 z.2.2) ∂d.pair.prod e.pair ≤ ∫⁻ (z : ℝ × ℝ), F z ∂d.distance.prod e.distance
  t100 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), MeasurableSet d.good
  t101 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), Measurable d.spatialWeight
  t102 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) (n : ℕ) (v : ℝ) (ψ : OAI.PlanarFalconer.UnitCircle → ℂ), Measurable ψ → Measurable fun (p : ℝ × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) => d.normalizedHighShellKernel n v p.1 ψ p.2
  t103 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.IsFiniteMeasure d.ρ], MeasureTheory.IsFiniteMeasure d.pair
  t104 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), (0 : ℝ) < d.Q.side → d.StronglySeparated → ∀ {z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane}, z.1 ∈ (d.Q.descendant d.X).carrier → z.2 ∈ (d.Q.descendant d.Y).carrier → (96 : ℝ) ≤ Dist.dist z.1 z.2 / (2 : ℝ) ^ (-(↑d.a : ℝ)) ∧ Dist.dist z.1 z.2 / (2 : ℝ) ^ (-(↑d.a : ℝ)) ≤ (2004 : ℝ)
  t105 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), (0 : ℝ) < d.Q.side → d.StronglySeparated → ∀ {z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane}, z.1 ∈ (d.Q.descendant d.X).carrier → z.2 ∈ (d.Q.descendant d.Y).carrier → d.spatialWeight z ≤ (1 : ℝ)
  t106 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), (0 : ℝ) < d.Q.side → ∀ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane), (0 : ℝ) ≤ d.spatialWeight z
  t107 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), d.Q.side = (1 : ℝ) → List.length d.X = d.a → List.length d.Y = d.a → (100 : ℝ) * (2 : ℝ) ^ (-(↑d.a : ℝ)) ≤ Dist.dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center → Dist.dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ (2000 : ℝ) * (2 : ℝ) ^ (-(↑d.a : ℝ)) → d.StronglySeparated
  t108 : ∀ {sig T : ℝ}, (0 : ℝ) < sig → ∃ (n : ℕ) (N₀ : ℕ), ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), N₀ ≤ d.N → d.sig = sig → (0 : ℝ) < d.Q.side → d.StronglySeparated → (0 : ℕ) < d.q → d.sig * (↑d.N : ℝ) ≤ (↑d.q : ℝ) → d.a + (100 : ℕ) * d.q < d.t → d.t ≤ d.N → ∀ (v r : ℝ), (↑d.t : ℝ) - d.sig * (↑d.N : ℝ) ≤ v → (2 : ℝ) ^ (v - (1 : ℝ)) ≤ r → ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier, ‖(↑(d.spatialWeight (x, y)) : ℂ) * Complex.exp (Complex.I * (↑(r * Dist.dist x y) : ℂ)) - d.normalizedHighShellKernel n v r (OAI.PlanarFalconer.sourceConeCircle (OAI.PlanarFalconer.sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))) (x, y)‖ ≤ ((2 : ℝ) ^ d.N) ^ (-T)
  t109 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData), (0 : ℝ) < d.Q.side → ∀ (r : ℝ), MeasureTheory.charFun d.weightedDistance r = d.levelMass ^ (-2 : ℤ) • ∫ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane), (↑(d.spatialWeight z) : ℂ) * Complex.exp ((↑(r * Dist.dist z.1 z.2) : ℂ) * Complex.I) ∂d.cellPair
  t110 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.IsFiniteMeasure d.ρ], (0 : ℝ) < d.Q.side → d.StronglySeparated → MeasureTheory.IsFiniteMeasure d.weightedDistance
  t111 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.SFinite d.ρ], (0 : ℝ) < d.Q.side → d.StronglySeparated → (d.ρ : Set OAI.PlanarFalconer.Plane → ENNReal) d.Q.carrierᶜ = (0 : ENNReal) → ENNReal.ofReal (d.levelMass ^ (-2 : ℤ) * (2004 : ℝ) ^ (-(1 / 2 : ℝ))) • d.distance ≤ d.weightedDistance
  t112 : ∀ (d : OAI.PlanarFalconer.PositiveDistanceData) [MeasureTheory.SFinite d.ρ], (0 : ℝ) < d.Q.side → d.StronglySeparated → d.weightedPair ≤ ENNReal.ofReal (d.levelMass ^ (-2 : ℤ)) • d.cellPair
  t113 :     ∀ {sig kap δ L eps T : ℝ},
      (0 : ℝ) < sig →
        sig ≤ (1 / 4 : ℝ) →
          (0 : ℝ) < kap →
            (0 : ℝ) < δ →
              (0 : ℝ) < L →
                (0 : ℝ) < eps →
                  ∃ (n : ℕ) (N₀ : ℕ),
                    ∀ N ≥ N₀,
                      ∀ (Q₁ Q₂ : OAI.PlanarFalconer.DyadicSquare),
                        (0 : ℝ) < Q₁.side →
                          (0 : ℝ) < Q₂.side →
                            ∀ (ρ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure ρ] [MeasureTheory.IsProbabilityMeasure ν] (m₁ m₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) (c : ℕ),
                              (2 : ℕ) * c ≤ N →
                                ∀ (U V : OAI.PlanarFalconer.DyadicSquare),
                                  (0 : ℝ) < U.side →
                                    (0 : ℝ) < V.side →
                                      (∀ᵐ (x : OAI.PlanarFalconer.Plane) ∂ρ, x ∈ U.carrier) →
                                        (∀ᵐ (y : OAI.PlanarFalconer.Plane) ∂ν, y ∈ V.carrier) →
                                          (∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ Dist.dist x y ∧ Dist.dist x y ≤ L) →
                                            ∀ (s : ℝ),
                                              U.side ≤ s →
                                                V.side ≤ s →
                                                  (100 : ℝ) * s ≤ Dist.dist U.center V.center →
                                                    ∀ (Ψ : ℝ → ℝ),
                                                      Measurable Ψ →
                                                        (∀ (x : ℝ), (0 : ℝ) ≤ Ψ x) →
                                                          (∀ (x : ℝ), Ψ x ≠ (0 : ℝ) → x ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) →
                                                            ∀ (W : ℝ),
                                                              (0 : ℝ) ≤ W →
                                                                (∀ (x : ℝ), Ψ x ≤ W) →
                                                                  (∀ x ∈ Set.Icc (1 / 2 : ℝ) (2 : ℝ), (1 : ℝ) ≤ Ψ x) →
                                                                    have d := OAI.PlanarFalconer.RootShellData.ofOuter Q₁ Q₂ ρ ν m₁ m₂ N lam₁ lam₂ sig kap c U V;
                                                                    ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑N : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ ((↑N : ℝ) + (1 : ℝ))), ‖MeasureTheory.charFun d.measure r‖ ^ (2 : ℕ) ≤ ((2 : ℝ) ^ N) ^ eps * d.inverseShellSupremum n (↑N : ℝ) Ψ + ((2 : ℝ) ^ N) ^ (-T)
  t114 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (N B : ℕ) (T : List ℕ), (OAI.PlanarFalconer.actualClassMeasure Q μ N B T : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal)
  t115 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), Q.side = (1 : ℝ) → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ], (μ : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrierᶜ = (0 : ENNReal) → ∀ {δ C lam sig : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) < lam → (0 : ℝ) < sig → (∀ (x : OAI.PlanarFalconer.Plane), ∀ r > (0 : ℝ), (μ : Set OAI.PlanarFalconer.Plane → ENNReal) (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ ((1 : ℝ) + δ))) → ∃ (H : ℕ) (N₀ : ℕ), (0 : ℕ) < H ∧ (↑H : ℝ) ≤ (1 : ℝ) / lam + (2 : ℝ) ∧ ∀ N ≥ N₀, ∃ (m : List ℕ → ℝ → ℝ), OAI.PlanarFalconer.ActualClassFamily Q μ N H δ lam sig m
  t116 : ∀ {sig L₀ Λ : ℝ}, (0 : ℝ) ≤ sig → ∀ (N L : ℕ), (↑L : ℝ) ≤ L₀ → (10 : ℝ) * sig * (↑N : ℝ) ≤ L₀ → (2 : ℝ) ^ ((2 : ℝ) * L₀) ≤ Λ → ((2 : ℝ) ^ N) ^ ((18 : ℝ) * sig) ≤ Λ ∧ OAI.PlanarFalconer.sourceSymbolScale N sig L ^ (2 : ℕ) / Λ ≤ ((2 : ℝ) ^ N) ^ ((-18 : ℝ) * sig)
  t117 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] (m : List ℕ → ℝ → ℝ) {N H : ℕ}, (0 : ℕ) < N → ∀ (δ lam sig : ℝ) {kap : ℝ}, (0 : ℝ) < kap → OAI.PlanarFalconer.ActualClassFamily Q μ N H δ lam sig m → ∀ᵐ (x : OAI.PlanarFalconer.Plane) ∂μ, (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) (OAI.PlanarFalconer.retainedAngularFailure Q μ m N (N / H) lam sig kap x) ≤ (↑(((4 : ℕ) * N + (1 : ℕ)) ^ ((2 : ℕ) * H + (1 : ℕ))) : ENNReal) * (↑(N + (1 : ℕ)) : ENNReal) * (↑((N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ)) : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-(lam + sig)))
  t118 : ∀ {q f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (n : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.angularTransportIterate q n f)
  t119 : ∀ {q f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ {Q : ℕ → ℝ}, (∀ (k : ℕ), (0 : ℝ) ≤ Q k) → ∀ {C U D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ U → (0 : ℝ) ≤ D → ∀ (n m : ℕ) (x : ℝ), (∀ k ≤ n + m, ‖iteratedDeriv k q x‖ ≤ Q k * U * D ^ k) → (∀ k ≤ n + m, ‖iteratedDeriv k f x‖ ≤ C * D ^ k) → ‖iteratedDeriv m (OAI.PlanarFalconer.angularTransportIterate q n f) x‖ ≤ OAI.PlanarFalconer.scaledAngularTransportCost Q n m * C * U ^ n * D ^ (n + m)
  t120 : ∀ (q f : ℝ → ℂ) (n : ℕ), tsupport (OAI.PlanarFalconer.angularTransportIterate q n f) ⊆ tsupport f
  t121 : ∀ {a b : ℝ}, a ≤ b → ∀ (n : ℕ), ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ (η : ℝ), (0 : ℝ) < η → η ≤ (1 : ℝ) → ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Set.Icc a b → (∀ x ∈ tsupport f, η ≤ |Real.sin x|) → ∀ {C D Λ : ℝ}, (0 : ℝ) ≤ C → η⁻¹ ≤ D → (0 : ℝ) < Λ → (∀ k ≤ n, ∀ x ∈ tsupport f, ‖iteratedDeriv k f x‖ ≤ C * D ^ k) → ‖∫ (x : ℝ), OAI.PlanarFalconer.cosineOscillator Λ x * f x‖ ≤ A * C * (D / (Λ * η)) ^ n
  t122 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), |Ψ t| ≤ W) → ∀ {R : ℝ}, (0 : ℝ) < R → ∀ (f : ℝ → E), MeasureTheory.AEStronglyMeasurable f MeasureTheory.MeasureSpace.volume → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ (r : ℝ), ‖f r‖ ≤ C) → MeasureTheory.Integrable (fun (r : ℝ) => Ψ (r / R) • f r) MeasureTheory.MeasureSpace.volume
  t123 : ∀ {ι : Type 0} (s : Finset ι) (c : ι → NNReal) (τ : ι → MeasureTheory.Measure ℝ) [∀ (i : ι), MeasureTheory.IsFiniteMeasure (τ i)] (r : ℝ), MeasureTheory.charFun (∑ i ∈ s, c i • τ i) r = ∑ i ∈ s, (↑(c i) : ℝ) • MeasureTheory.charFun (τ i) r
  t124 : ∀ (n j : ℕ) (dir : OAI.PlanarFalconer.UnitCircle), (0 : ℝ) ≤ OAI.PlanarFalconer.circleAngularBin n j dir ∧ OAI.PlanarFalconer.circleAngularBin n j dir ≤ (1 : ℝ)
  t125 : ∀ (n j : ℕ) (θ : ℝ), OAI.PlanarFalconer.circleAngularBin n j (OAI.PlanarFalconer.sourceUnitDirection θ) = OAI.PlanarFalconer.periodicAngularBin n j θ
  t126 : ∀ {n : ℕ}, (0 : ℕ) < n → ∀ (dir : OAI.PlanarFalconer.UnitCircle), ∑ j ∈ Finset.range n, OAI.PlanarFalconer.circleAngularBin n j dir = (1 : ℝ)
  t127 : ∀ (F : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ), Measurable F → ∀ {C : ℝ}, (∀ (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), ‖F p‖ ≤ C) → ∫ (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), F p ∂OAI.PlanarFalconer.sourceArcLength.prod OAI.PlanarFalconer.sourceArcLength = ∫ (u : OAI.PlanarFalconer.UnitCircle), ∫ (v : OAI.PlanarFalconer.UnitCircle), F (u, v) ∂OAI.PlanarFalconer.sourceArcLength ∂OAI.PlanarFalconer.sourceArcLength
  t128 : ∀ {α : Type 0} {β : Type 0} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] (ν : MeasureTheory.Measure α) (μ : MeasureTheory.Measure β) [MeasureTheory.IsFiniteMeasure μ] {K : Set α}, MeasurableSet K → (ν : Set α → ENNReal) K < ⊤ → ∀ {f : α × β → ℂ}, Measurable f → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ (p : α × β), ‖f p‖ ≤ C) → (∀ (p : α × β), f p ≠ (0 : ℂ) → p.1 ∈ K) → MeasureTheory.Integrable f (ν.prod μ)
  t129 : ∀ {w : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w → ∀ {K : Set ℝ}, IsCompact K → tsupport w ⊆ K → ∀ (n : ℕ), ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (∀ k ≤ n, ∀ (x : ℝ), ‖iteratedDeriv k f x‖ ≤ C * D ^ k) → ∀ k ≤ n, ∀ (x : ℝ), ‖iteratedDeriv k (fun (y : ℝ) => w y * f y) x‖ ≤ A * C * D ^ k
  t130 : ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (n : ℕ), (iteratedDeriv n fun (x : ℝ) => (starRingEnd ℂ : ℂ → ℂ) (f x)) = fun (x : ℝ) => (starRingEnd ℂ : ℂ → ℂ) (iteratedDeriv n f x)
  t131 : ∀ {f g : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ∀ {C B D E : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ B → (0 : ℝ) ≤ D → (0 : ℝ) ≤ E → ∀ (j : ℕ) (x : ℝ), (∀ k ≤ j, ‖iteratedDeriv k f x‖ ≤ C * D ^ k) → (∀ k ≤ j, ‖iteratedDeriv k g x‖ ≤ B * E ^ k) → ‖iteratedDeriv j (fun (y : ℝ) => f y * g y) x‖ ≤ C * B * (D + E) ^ j
  t132 : ∀ {f g : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ∀ {A B D : ℝ}, (0 : ℝ) ≤ A → (0 : ℝ) ≤ B → (0 : ℝ) ≤ D → ∀ (m : ℕ) (x : ℝ), (∀ k ≤ m, ‖iteratedDeriv k f x‖ ≤ A * D ^ k) → (∀ k ≤ m, ‖iteratedDeriv k g x‖ ≤ B * D ^ k) → ‖iteratedDeriv m (fun (y : ℝ) => f y * g y) x‖ ≤ (2 : ℝ) ^ m * A * B * D ^ m
  t133 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (c : OAI.PlanarFalconer.Plane → ℂ), Measurable c → MeasureTheory.Integrable c MeasureTheory.MeasureSpace.volume → ∀ (F : OAI.PlanarFalconer.Plane × ℝ → ℂ), Measurable F → ∀ {C B : ℝ}, (0 : ℝ) ≤ C → (∀ (p : OAI.PlanarFalconer.Plane × ℝ), ‖F p‖ ≤ C) → (∀ (ξ : OAI.PlanarFalconer.Plane), ∫ (r : ℝ), ‖F (ξ, r)‖ ^ (2 : ℕ) ∂μ ≤ B) → ∫ (r : ℝ), ‖∫ (ξ : OAI.PlanarFalconer.Plane), c ξ * F (ξ, r)‖ ^ (2 : ℕ) ∂μ ≤ (∫ (ξ : OAI.PlanarFalconer.Plane), ‖c ξ‖) ^ (2 : ℕ) * B
  t134 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (c : OAI.PlanarFalconer.Plane → ℂ), Measurable c → MeasureTheory.Integrable c MeasureTheory.MeasureSpace.volume → ∀ (F : OAI.PlanarFalconer.Plane × ℝ → ℂ), Measurable F → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ (p : OAI.PlanarFalconer.Plane × ℝ), ‖F p‖ ≤ C) → (Measurable fun (r : ℝ) => ∫ (ξ : OAI.PlanarFalconer.Plane), c ξ * F (ξ, r)) ∧ (∀ (r : ℝ), ‖∫ (ξ : OAI.PlanarFalconer.Plane), c ξ * F (ξ, r)‖ ≤ (∫ (ξ : OAI.PlanarFalconer.Plane), ‖c ξ‖) * C) ∧ MeasureTheory.Integrable (fun (r : ℝ) => ‖∫ (ξ : OAI.PlanarFalconer.Plane), c ξ * F (ξ, r)‖ ^ (2 : ℕ)) μ
  t135 : ∀ (j : ℕ) (f : ℝ → ℂ) (x : ℝ), (OAI.PlanarFalconer.directStationaryExpr j).apply f x = OAI.PlanarFalconer.directStationaryOperator j f x
  t136 : ∀ (j : ℕ), (OAI.PlanarFalconer.directStationaryExpr j).order ≤ (2 : ℕ) * j
  t137 : ∀ (N : ℕ) (s : ℝ), ((2 : ℝ) ^ N) ^ s = (2 : ℝ) ^ ((↑N : ℝ) * s)
  t138 : ∀ (a v : ℝ) (Ψ : ℝ → ℝ), Measurable Ψ → (∀ (x : ℝ), (0 : ℝ) ≤ Ψ x) → (∀ (x : ℝ), Ψ x ≠ (0 : ℝ) → x ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (x : ℝ), Ψ x ≤ W) → (∀ x ∈ Set.Icc (1 / 2 : ℝ) (2 : ℝ), (1 : ℝ) ≤ Ψ x) → ∀ (F : ℝ → ℂ), Measurable F → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ (r : ℝ), ‖F r‖ ≤ C) → ∀ {H : ℝ}, OAI.PlanarFalconer.sourceRadialSquareEnergy a v Ψ F ≤ H → ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ (v - (1 : ℝ))) ((2 : ℝ) ^ (v + (1 : ℝ))), ‖F r‖ ^ (2 : ℕ) ≤ (2 : ℝ) ^ v / (2 : ℝ) ^ ((2 : ℝ) * (v - a)) * H
  t139 : ∀ {x y c d : OAI.PlanarFalconer.Plane}, y ≠ x → d ≠ c → Dist.dist (OAI.PlanarFalconer.sourceRadialUnit x y) (OAI.PlanarFalconer.sourceRadialUnit c d) ≤ (2 : ℝ) * (Dist.dist x c + Dist.dist y d) / Dist.dist x y
  t140 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OAI.PlanarFalconer.extendedStationaryInverse
  t141 : ∀ {v h L₀ d s : ℝ}, v - h = (2 : ℝ) * L₀ → (4 : ℝ) * (2 : ℝ) ^ (-h) ≤ d → (1 / 4 : ℝ) ≤ s → (2 : ℝ) ^ ((2 : ℝ) * L₀) ≤ (2 : ℝ) ^ v * s * d
  t142 : ∀ {ι : Type 0} (S : Finset ι) (f : ι → ℝ × OAI.PlanarFalconer.UnitCircle → ℂ), (∀ i ∈ S, Measurable (f i)) → ∀ (C : ι → ℝ), (∀ i ∈ S, (0 : ℝ) ≤ C i) → (∀ i ∈ S, ∀ (p : ℝ × OAI.PlanarFalconer.UnitCircle), ‖f i p‖ ≤ C i) → ∀ {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), |Ψ t| ≤ W) → ∀ {R : ℝ}, (0 : ℝ) < R → ∫ (r : ℝ), Ψ (r / R) • (↑(‖∑ i ∈ S, ∫ (u : OAI.PlanarFalconer.UnitCircle), f i (r, u) ∂OAI.PlanarFalconer.sourceArcLength‖ ^ (2 : ℕ)) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, ∫ (r : ℝ), ∫ (u : OAI.PlanarFalconer.UnitCircle), ∫ (w : OAI.PlanarFalconer.UnitCircle), Ψ (r / R) • (f i (r, u) * (starRingEnd ℂ : ℂ → ℂ) (f j (r, w))) ∂OAI.PlanarFalconer.sourceArcLength ∂OAI.PlanarFalconer.sourceArcLength
  t143 : ∀ {ι : Type 0} (s : Finset ι) (μ : MeasureTheory.Measure ℝ) (F : ι → ℝ → ℂ), (∀ i ∈ s, Measurable (F i)) → (∀ i ∈ s, MeasureTheory.Integrable (fun (r : ℝ) => ‖F i r‖ ^ (2 : ℕ)) μ) → MeasureTheory.Integrable (fun (r : ℝ) => ‖∑ i ∈ s, F i r‖ ^ (2 : ℕ)) μ
  t144 : ∀ {ι : Type 0} (s : Finset ι) (μ : MeasureTheory.Measure ℝ) (F : ι → ℝ → ℂ) (w : ι → ℝ) {B : ℝ}, (∀ i ∈ s, (0 : ℝ) ≤ w i) → (∀ i ∈ s, MeasureTheory.Integrable (fun (r : ℝ) => ‖F i r‖ ^ (2 : ℕ)) μ) → (∀ i ∈ s, MeasureTheory.AEStronglyMeasurable (F i) μ) → (∀ i ∈ s, ∫ (r : ℝ), ‖F i r‖ ^ (2 : ℕ) ∂μ ≤ w i ^ (2 : ℕ) * B) → ∫ (r : ℝ), ‖∑ i ∈ s, F i r‖ ^ (2 : ℕ) ∂μ ≤ (∑ i ∈ s, w i) ^ (2 : ℕ) * B
  t145 : ∀ (μ : MeasureTheory.Measure ℝ) (r : ℝ), ‖MeasureTheory.charFun μ (-r)‖ ^ (2 : ℕ) = ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ)
  t146 : ∀ {Λ : ℝ}, (0 : ℝ) < Λ → ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (n : ℕ), OAI.PlanarFalconer.fullCircleStationaryExpansion Λ f n = Complex.exp (Complex.I * (↑Λ : ℂ)) * (↑(Λ ^ (-1 / 2 : ℝ)) : ℂ) * ∑ j ∈ Finset.range (n + (1 : ℕ)), (↑Λ⁻¹ : ℂ) ^ j * OAI.PlanarFalconer.directStationaryOperator j f (0 : ℝ) + (starRingEnd ℂ : ℂ → ℂ) (Complex.exp (Complex.I * (↑Λ : ℂ)) * (↑(Λ ^ (-1 / 2 : ℝ)) : ℂ) * ∑ j ∈ Finset.range (n + (1 : ℕ)), (↑Λ⁻¹ : ℂ) ^ j * OAI.PlanarFalconer.directStationaryOperator j (fun (θ : ℝ) => (starRingEnd ℂ : ℂ → ℂ) (f (θ + Real.pi))) (0 : ℝ))
  t147 : ∀ (plus : Bool) (p : OAI.PlanarFalconer.Plane × ℝ), p.1 ≠ (0 : OAI.PlanarFalconer.Plane) → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.graphAlgebraicDirection plus) p
  t148 : ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → Function.Periodic f ((2 : ℝ) * Real.pi) → ∀ (plus : Bool) (c : ℝ) {p : OAI.PlanarFalconer.Plane × ℝ}, p.1 ≠ (0 : OAI.PlanarFalconer.Plane) → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.graphAngularPullback f plus c) p
  t149 : ∀ {sig κ c₀ : ℝ}, (10 : ℝ) * sig < κ → (0 : ℝ) < c₀ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (t : ℝ), κ * (↑N : ℝ) ≤ t → OAI.PlanarFalconer.graphAngularScale N sig t c₀ = OAI.PlanarFalconer.graphUncappedAngularScale N sig t
  t150 : ∀ (N : ℕ) (sig t : ℝ) {c₀ : ℝ}, (0 : ℝ) < c₀ → (0 : ℝ) < OAI.PlanarFalconer.graphAngularScale N sig t c₀
  t151 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OAI.PlanarFalconer.graphConeCutoff
  t152 : ∀ {φ : ℝ}, |φ| ≤ (1 / 20 : ℝ) → ∀ θ ∈ tsupport OAI.PlanarFalconer.graphConeCutoff, (0 : ℝ) ≤ Real.cos (θ - φ)
  t153 : ∀ (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ), (∀ (i : Fin (4 : ℕ)), Measurable fun (p : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b i p.1 p.2) → Measurable W → Measurable fun (p : (ℝ × OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle) × (Fin (4 : ℕ) → OAI.PlanarFalconer.Plane)) => OAI.PlanarFalconer.graphFourKernel b W p.2 p.1.1 p.1.2.1 p.1.2.2
  t154 : ∀ (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ) (x : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane) {η : OAI.PlanarFalconer.Plane}, η ∈ OAI.PlanarFalconer.graphPlaneSlit → ∀ (z R : ℝ), OAI.PlanarFalconer.graphFourKernel b W x (R * (‖η‖ * √((1 : ℝ) + z ^ (2 : ℕ)) / (2 : ℝ))) (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η + Real.arctan z)) (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η - Real.arctan z + Real.pi)) = Complex.exp (Complex.I * (↑R : ℂ) * (↑(Inner.inner ℝ η (OAI.PlanarFalconer.graphA z (x (0 : Fin (4 : ℕ)) - x (1 : Fin (4 : ℕ))) - OAI.PlanarFalconer.graphB z (x (2 : Fin (4 : ℕ)) - x (3 : Fin (4 : ℕ))))) : ℂ)) * OAI.PlanarFalconer.graphFourAmplitude b W x (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η + Real.arctan z)) (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η - Real.arctan z + Real.pi))
  t155 : ∀ (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ) (x : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane) {η : OAI.PlanarFalconer.Plane}, η ∈ OAI.PlanarFalconer.graphPlaneSlit → ∀ (z R : ℝ), OAI.PlanarFalconer.graphFourKernel b W x (R * (‖η‖ * √((1 : ℝ) + z ^ (2 : ℕ)) / (2 : ℝ))) (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η + Real.arctan z)) (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η - Real.arctan z)) = Complex.exp (Complex.I * (↑R : ℂ) * (↑(Inner.inner ℝ η (OAI.PlanarFalconer.graphA z (x (0 : Fin (4 : ℕ)) - x (1 : Fin (4 : ℕ))) + OAI.PlanarFalconer.graphB z (x (2 : Fin (4 : ℕ)) - x (3 : Fin (4 : ℕ))))) : ℂ)) * OAI.PlanarFalconer.graphFourAmplitude b W x (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η + Real.arctan z)) (OAI.PlanarFalconer.sourceUnitDirection (OAI.PlanarFalconer.graphPlaneAngle η - Real.arctan z))
  t156 : ∀ (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hbcont : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω_, ‖b i x ω_‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) (axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4),
    R⁻¹ • (∫ x, ∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
      ∂sourceArcLength ∂sourceArcLength ∂volume ∂μ) =
      ∫ p : ℝ × Plane, ∫ x, graphTransport (graphFourKernel b W x) Ψ R axis p ∂μ
  t157 : ∀ (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω_, ‖b i x ω_‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (R axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4),
    Integrable (fun p : (ℝ × Plane) × (Fin 4 → Plane) =>
      graphTransport (graphFourKernel b W p.2) Ψ R axis p.1) (volume.prod μ)
  t158 : ∀ (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ), (∀ (i : Fin (4 : ℕ)) (x : OAI.PlanarFalconer.Plane), Continuous (b i x)) → Continuous W → ∀ (B : Fin (4 : ℕ) → ℝ), (∀ (i : Fin (4 : ℕ)), (0 : ℝ) ≤ B i) → (∀ (i : Fin (4 : ℕ)) (x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b i x ω_‖ ≤ B i) → (∀ (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), ‖W p‖ ≤ (1 : ℝ)) → ∀ {Ψ : ℝ → ℝ}, Continuous Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ (t : ℝ), |Ψ t| ≤ C) → ∀ (R axis : ℝ), (∀ (φ z : ℝ), W (OAI.PlanarFalconer.sourceUnitDirection (φ + Real.arctan z), OAI.PlanarFalconer.sourceUnitDirection (φ - Real.arctan z + axis)) ≠ (0 : ℂ) → |z| ≤ (4 : ℝ)) → ∀ (x : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane), MeasureTheory.Integrable (OAI.PlanarFalconer.graphTransport (OAI.PlanarFalconer.graphFourKernel b W x) Ψ R axis) MeasureTheory.MeasureSpace.volume
  t159 : ∀ (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ) (x : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane) (r : ℝ) (u v : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.graphFourKernel b W x r u v ≠ (0 : ℂ) → W (u, v) ≠ (0 : ℂ)
  t160 : ∀ (μ : MeasureTheory.Measure (Fin (4 : ℕ) → OAI.PlanarFalconer.Plane)) [MeasureTheory.IsFiniteMeasure μ] (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ), (∀ (i : Fin (4 : ℕ)), Measurable fun (p : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b i p.1 p.2) → Measurable W → ∀ (B : Fin (4 : ℕ) → ℝ), (∀ (i : Fin (4 : ℕ)), (0 : ℝ) ≤ B i) → (∀ (i : Fin (4 : ℕ)) (x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b i x ω_‖ ≤ B i) → (∀ (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), ‖W p‖ ≤ (1 : ℝ)) → ∀ {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ (t : ℝ), |Ψ t| ≤ C) → ∀ {R : ℝ}, (0 : ℝ) < R → MeasureTheory.Integrable (fun (p : (ℝ × OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle) × (Fin (4 : ℕ) → OAI.PlanarFalconer.Plane)) => OAI.PlanarFalconer.graphOriginalKernel b W Ψ R p.1 p.2) ((MeasureTheory.MeasureSpace.volume.prod (OAI.PlanarFalconer.sourceArcLength.prod OAI.PlanarFalconer.sourceArcLength)).prod μ)
  t161 : ∀ (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ), (∀ (i : Fin (4 : ℕ)), Measurable fun (p : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b i p.1 p.2) → Measurable W → ∀ {Ψ : ℝ → ℝ}, Measurable Ψ → ∀ (R : ℝ), Measurable fun (p : (ℝ × OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle) × (Fin (4 : ℕ) → OAI.PlanarFalconer.Plane)) => OAI.PlanarFalconer.graphOriginalKernel b W Ψ R p.1 p.2
  t162 : ∀ (b : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (W : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle → ℂ) (B : Fin (4 : ℕ) → ℝ), (∀ (i : Fin (4 : ℕ)), (0 : ℝ) ≤ B i) → (∀ (i : Fin (4 : ℕ)) (x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b i x ω_‖ ≤ B i) → (∀ (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), ‖W p‖ ≤ (1 : ℝ)) → ∀ {Ψ : ℝ → ℝ} {C : ℝ}, (0 : ℝ) ≤ C → (∀ (t : ℝ), |Ψ t| ≤ C) → ∀ (R : ℝ) (p : ℝ × OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle) (x : Fin (4 : ℕ) → OAI.PlanarFalconer.Plane), ‖OAI.PlanarFalconer.graphOriginalKernel b W Ψ R p x‖ ≤ C * (B (0 : Fin (4 : ℕ)) * B (1 : Fin (4 : ℕ)) * (B (2 : Fin (4 : ℕ)) * B (3 : Fin (4 : ℕ))))
  t163 : ∀ (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2)) (hW : Measurable W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω_, ‖b i x ω_‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R),
    (∫ r : ℝ, ∫ u, ∫ v, ∫ x, graphOriginalKernel b W Ψ R (r,(u,v)) x ∂μ
      ∂sourceArcLength ∂sourceArcLength) =
      ∫ x, ∫ r : ℝ, ∫ u, ∫ v, graphOriginalKernel b W Ψ R (r,(u,v)) x
        ∂sourceArcLength ∂sourceArcLength ∂volume ∂μ
  t164 : ∀ (η : OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.graphPlaneAngle η = (OAI.PlanarFalconer.graphComplexCoordinate η).arg
  t165 : OAI.PlanarFalconer.graphPlaneSlit =ᵐ[MeasureTheory.MeasureSpace.volume] Set.univ
  t166 : ∀ (plus : Bool) (n j k : ℕ), Continuous (OAI.PlanarFalconer.graphProductWeight plus n j k)
  t167 : ∀ (plus : Bool) (n j k : ℕ) (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.graphProductWeight plus n j k p‖ ≤ (1 : ℝ)
  t168 : ∀ (n j k : ℕ) (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.graphProductWeight Bool.true n j k p + OAI.PlanarFalconer.graphProductWeight Bool.false n j k p = (↑(OAI.PlanarFalconer.graphBinWeight n j k p) : ℂ)
  t169 : ∀ (axis : ℝ) (n j k : ℕ), Continuous (OAI.PlanarFalconer.graphRotatedDistanceWeight axis n j k)
  t170 : ∀ (axis : ℝ) (n j k : ℕ) (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.graphRotatedDistanceWeight axis n j k p‖ ≤ (1 : ℝ)
  t171 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OAI.PlanarFalconer.graphSignMinus
  t172 : ∀ (p : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane), (0 : ℝ) ≤ OAI.PlanarFalconer.graphSignPlus p ∧ OAI.PlanarFalconer.graphSignPlus p ≤ (1 : ℝ) ∧ (0 : ℝ) ≤ OAI.PlanarFalconer.graphSignMinus p ∧ OAI.PlanarFalconer.graphSignMinus p ≤ (1 : ℝ) ∧ OAI.PlanarFalconer.graphSignPlus p + OAI.PlanarFalconer.graphSignMinus p = (1 : ℝ)
  t173 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OAI.PlanarFalconer.graphSignPlus
  t174 : ∀ (distance plus : Bool) (axis : ℝ) (n j k : ℕ), Continuous (OAI.PlanarFalconer.graphSourceWeight distance plus axis n j k)
  t175 : ∀ (distance plus : Bool) (axis : ℝ) (n j k : ℕ) (p : OAI.PlanarFalconer.UnitCircle × OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.graphSourceWeight distance plus axis n j k p‖ ≤ (1 : ℝ)
  t176 : ∀ (distance plus : Bool) (axis : ℝ) (n j k : ℕ) (φ z : ℝ), OAI.PlanarFalconer.graphSourceWeight distance plus axis n j k (OAI.PlanarFalconer.sourceUnitDirection (φ + Real.arctan z), OAI.PlanarFalconer.sourceUnitDirection (φ - Real.arctan z + OAI.PlanarFalconer.graphSourceChartAxis distance plus)) ≠ (0 : ℂ) → |z| ≤ (4 : ℝ)
  t177 : ∀ (N : ℕ) (sig t : ℝ), (0 : ℝ) < OAI.PlanarFalconer.graphUncappedAngularScale N sig t
  t178 : ∀ (u v : OAI.PlanarFalconer.Plane), ‖u‖ = (1 : ℝ) → ‖v‖ = (1 : ℝ) → u + v ≠ (0 : OAI.PlanarFalconer.Plane) → u = OAI.PlanarFalconer.graphB (OAI.PlanarFalconer.graphChartZ u v) (u + v) ∧ v = OAI.PlanarFalconer.graphA (OAI.PlanarFalconer.graphChartZ u v) (u + v)
  t179 : ∀ (φ z : ℝ), OAI.PlanarFalconer.sourceDirection (φ + Real.arctan z) + OAI.PlanarFalconer.sourceDirection (φ - Real.arctan z) = ((2 : ℝ) / √((1 : ℝ) + z ^ (2 : ℕ))) • OAI.PlanarFalconer.sourceDirection φ
  t180 : ∀ (φ z : ℝ), ‖OAI.PlanarFalconer.sourceDirection (φ + Real.arctan z) + OAI.PlanarFalconer.sourceDirection (φ - Real.arctan z)‖ = (2 : ℝ) / √((1 : ℝ) + z ^ (2 : ℕ))
  t181 : ∀ (n : ℕ), ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → Function.Periodic f ((2 : ℝ) * Real.pi) → ∀ (C D : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (∀ k ≤ n, ∀ (θ : ℝ), ‖iteratedDeriv k f θ‖ ≤ C * D ^ k) → ∀ (plus : Bool) (c : ℝ) (η : OAI.PlanarFalconer.Plane) (z : ℝ), ‖η‖ ≤ (8 : ℝ) → |z| ≤ (4 : ℝ) → (1 / 8 : ℝ) ≤ ‖η‖ → ‖iteratedFDeriv ℝ n (OAI.PlanarFalconer.graphAngularPullback f plus c) (η, z)‖ ≤ A * C * D ^ n
  t182 : ∀ (φ z : ℝ), (1 / 2 : ℝ) ≤ ‖OAI.PlanarFalconer.sourceDirection (φ + Real.arctan z) + OAI.PlanarFalconer.sourceDirection (φ - Real.arctan z)‖ → √((1 : ℝ) + z ^ (2 : ℕ)) ≤ (4 : ℝ) ∧ |z| ≤ (4 : ℝ)
  t183 : ∀ (z s : ℝ) (x y : OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.graphA z x + s • OAI.PlanarFalconer.graphB z y = (1 / 2 : ℝ) • (x + s • y) + z • OAI.PlanarFalconer.graphDerivative s x y
  t184 : ∀ (a v : ℝ), (2 : ℝ) ^ (-a) * (2 : ℝ) ^ v * (2 : ℝ) ^ (v - a) = (2 : ℝ) ^ ((2 : ℝ) * (v - a))
  t185 : ∀ (N a : ℕ), (1 : ℕ) ≤ N → ∀ {v : ℝ}, v ≤ (↑N : ℝ) → ∀ (T : ℝ), (2 : ℝ) ^ (-(↑a : ℝ)) * ((2 : ℝ) * (((2 : ℝ) ^ N) ^ (-((T + (3 : ℝ)) / (2 : ℝ)))) ^ (2 : ℕ) * (MeasureTheory.MeasureSpace.volume.restrict (Set.Icc ((2 : ℝ) ^ (v - (1 : ℝ))) ((2 : ℝ) ^ (v + (1 : ℝ))))).real Set.univ) ≤ ((2 : ℝ) ^ N) ^ (-T)
  t186 : ∀ {v r : ℝ}, (2 : ℝ) ^ (v - (1 : ℝ)) ≤ r → ∀ (j : ℕ), ‖(↑((r / (2 : ℝ) ^ v)⁻¹ ^ j) : ℂ)‖ ≤ (2 : ℝ) ^ j
  t187 : ∀ {a v r : ℝ}, r ∈ Set.Icc ((2 : ℝ) ^ (v - (1 : ℝ))) ((2 : ℝ) ^ (v + (1 : ℝ))) → ‖(↑((r * (2 : ℝ) ^ (-a)) ^ (1 / 2 : ℝ)) : ℂ)‖ ≤ √((2 : ℝ) * (2 : ℝ) ^ (v - a))
  t188 : ∀ (N L : ℕ) {sig t u c Λ : ℝ}, (0 : ℝ) ≤ sig → (0 : ℝ) < c → t ≤ u + (2 : ℝ) * sig * (↑N : ℝ) → (10 : ℝ) * sig * (↑N : ℝ) ≤ u → (↑L : ℝ) ≤ u + (2 : ℝ) * sig * (↑N : ℝ) → c * (2 : ℝ) ^ (t + u) ≤ Λ → c * ((2 : ℝ) ^ N) ^ ((18 : ℝ) * sig) ≤ Λ * OAI.PlanarFalconer.graphUncappedAngularScale N sig t ^ (2 : ℕ) ∧ OAI.PlanarFalconer.sourceSymbolScale N sig L / (Λ * OAI.PlanarFalconer.graphUncappedAngularScale N sig t) ≤ c⁻¹ * ((2 : ℝ) ^ N) ^ ((-19 : ℝ) * sig)
  t189 : ∀ {δ φ : ℝ}, (0 : ℝ) < δ → ∀ (e : OAI.PlanarFalconer.UnitCircle), Dist.dist (OAI.PlanarFalconer.sourceUnitDirection φ) e ≤ δ → ∀ {w f : ℝ → ℂ}, (∀ θ ∈ tsupport w, (0 : ℝ) ≤ Real.cos (θ - φ)) → ∀ {θ : ℝ}, (θ ∈ tsupport fun (y : ℝ) => w y * OAI.PlanarFalconer.selectedBinAmplitude δ (OAI.PlanarFalconer.inactiveAngularLabels (OAI.PlanarFalconer.angularBinCount δ) e ((3 : ℝ) * δ)) f y) → δ ≤ |Real.sin (θ - φ)|
  t190 : ∀ (n : ℕ), (0 : ℕ) < n → ∀ (e : OAI.PlanarFalconer.UnitCircle) (radius axis : ℝ) (dir : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.rotatedBinSelection n (Finset.range n \ OAI.PlanarFalconer.inactiveAngularLabels n e radius) axis dir = (1 : ℂ) - OAI.PlanarFalconer.rotatedBinSelection n (OAI.PlanarFalconer.inactiveAngularLabels n e radius) axis dir
  t191 : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane), Continuous (OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x)
  t192 : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (K : ℕ), ∑ a ∈ S, k a ≤ K → ∀ (x : OAI.PlanarFalconer.Plane), ‖h x‖ ≤ (1 : ℝ) → ∀ (ω_ : OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x ω_‖ ≤ OAI.PlanarFalconer.symbolDerivativeConstant K ^ K
  t193 : ∀ {α : Type 0} {ι : Type 0} [inst : MeasurableSpace α] (μ : MeasureTheory.Measure α) (L : List ι) (f : ι → α → ℂ), (∀ i ∈ L, MeasureTheory.Integrable (f i) μ) → MeasureTheory.Integrable (fun (x : α) => (List.map (fun (i : ι) => f i x) L).sum) μ
  t194 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (F : ℝ → ℂ), Measurable F → ∀ {B : ℝ}, (0 : ℝ) ≤ B → (∀ᵐ (r : ℝ) ∂μ, ‖F r‖ ≤ B) → MeasureTheory.Integrable (fun (r : ℝ) => ‖F r‖ ^ (2 : ℕ)) μ
  t195 : ∀ {α : Type 0} {ι : Type 0} [inst : MeasurableSpace α] (μ : MeasureTheory.Measure α) (L : List ι) (f : ι → α → ℂ), (∀ i ∈ L, MeasureTheory.Integrable (f i) μ) → ∫ (x : α), (List.map (fun (i : ι) => f i x) L).sum ∂μ = (List.map (fun (i : ι) => ∫ (x : α), f i x ∂μ) L).sum
  t196 : ∀ {ι : Type 0} [inst : DecidableEq ι] (j : ℕ) (S : Finset ι) {a : ℂ × (ι → ℕ)}, a ∈ OAI.PlanarFalconer.inverseLeibnizTerms j S → ∑ i ∈ S, a.2 i ≤ (2 : ℕ) * j
  t197 : ∀ {ι : Type 0} (L : List ι) (F : ι → ℝ → ℂ), (∀ i ∈ L, Measurable (F i) ∧ ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ (r : ℝ), ‖F i r‖ ≤ C) → (Measurable fun (r : ℝ) => (List.map (fun (i : ι) => F i r) L).sum) ∧ ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ (r : ℝ), ‖(List.map (fun (i : ι) => F i r) L).sum‖ ≤ C
  t198 : ∀ {ι : Type 0} (L : List ι) (μ : MeasureTheory.Measure ℝ) (F : ι → ℝ → ℂ) (w : ι → ℝ) {B : ℝ}, (∀ i ∈ L, (0 : ℝ) ≤ w i) → (∀ i ∈ L, MeasureTheory.Integrable (fun (r : ℝ) => ‖F i r‖ ^ (2 : ℕ)) μ) → (∀ i ∈ L, MeasureTheory.AEStronglyMeasurable (F i) μ) → (∀ i ∈ L, ∫ (r : ℝ), ‖F i r‖ ^ (2 : ℕ) ∂μ ≤ w i ^ (2 : ℕ) * B) → ∫ (r : ℝ), ‖(List.map (fun (i : ι) => F i r) L).sum‖ ^ (2 : ℕ) ∂μ ≤ (List.map w L).sum ^ (2 : ℕ) * B
  t199 : ∀ {α : Type 0} {β : Type 0} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] (μ : MeasureTheory.Measure α) (f : α → β), Measurable f → ∀ (w m : α → ENNReal), Measurable w → Measurable m → (∀ (x : α), m x ≤ (1 : ENNReal)) → ∀ [inst_2 : MeasureTheory.IsFiniteMeasure (μ.withDensity w)] (bad : Set α) (C : ENNReal), (∀ᵐ (x : α) ∂μ, w x ≤ C) → (∀ᵐ (x : α) ∂μ, x ∉ bad → m x = (1 : ENNReal)) → ∃ (σ : MeasureTheory.Measure β) (ρ : MeasureTheory.Measure β) (_hσ : MeasureTheory.IsFiniteMeasure σ) (_ : MeasureTheory.IsFiniteMeasure ρ), σ = MeasureTheory.Measure.map f (μ.withDensity fun (x : α) => w x * m x) ∧ ρ = MeasureTheory.Measure.map f (μ.withDensity fun (x : α) => w x * ((1 : ENNReal) - m x)) ∧ (((MeasureTheory.Measure.map f (μ.withDensity w)).toSignedMeasure - σ.toSignedMeasure).totalVariation : Set β → ENNReal) Set.univ ≤ C * (μ : Set α → ENNReal) bad
  t200 : ∀ (S : OAI.PlanarFalconer.Plane → Set OAI.PlanarFalconer.UnitCircle), MeasurableSet {z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle | z.2 ∈ S z.1} → MeasurableSet (OAI.PlanarFalconer.radialFailure S)
  t201 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : List ℕ → ℝ → ℝ) (N B : ℕ) (lam sig kap : ℝ), MeasurableSet {z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle | z.2 ∈ OAI.PlanarFalconer.retainedAngularFailure Q μ m N B lam sig kap z.1}
  t202 : ∀ {ι : Type 0} (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ), Measurable h → Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h z.1 z.2
  t203 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N q a t : ℕ) (lam sig : ℝ) (J i : ℕ), MeasurableSet (OAI.PlanarFalconer.positiveDistanceGoodSet Q ρ m N q a t lam sig J i)
  t204 : ∀ (n : ℕ) (S : Finset ℕ) (axis : ℝ), Measurable (OAI.PlanarFalconer.rotatedBinSelection n S axis)
  t205 : ∀ (axis : ℝ), Measurable (OAI.PlanarFalconer.sourceConeCircle axis)
  t206 : ∀ (ψ : OAI.PlanarFalconer.UnitCircle → ℂ) (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), Measurable ψ → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₁ z.1 z.2) → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₂ z.1 z.2) → Measurable fun (z : ℝ × OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) => OAI.PlanarFalconer.sourceDistanceKernel ψ b₁ b₂ z.1 z.2.1 z.2.2
  t207 : Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) => OAI.PlanarFalconer.sourceRadialUnit z.1 z.2
  t208 : ∀ (m : ℝ → ℝ) {N q c : ℕ}, (0 : ℕ) < q → (OAI.PlanarFalconer.outerDescriptorList m N q c).card ≤ (N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ)
  t209 : ∀ (m : ℝ → ℝ) {N q c : ℕ}, (0 : ℕ) < q → (2 : ℕ) * c ≤ N → ∀ {b : OAI.PlanarFalconer.PolicyDescriptor}, b ∈ OAI.PlanarFalconer.outerDescriptorList m N q c → OAI.PlanarFalconer.descriptorLength b ≤ N / (2 : ℕ)
  t210 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig kap : ℝ) (c : ℕ) (z x y : OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.outerEndpointMask Q ρ m N lam sig kap c z (OAI.PlanarFalconer.sourceRadialUnit y x) = OAI.PlanarFalconer.outerEndpointMask Q ρ m N lam sig kap c z (OAI.PlanarFalconer.sourceRadialUnit x y)
  t211 : ∀ (m₁ m₂ : ℝ → ℝ) (N : ℕ) (β : ℝ), OAI.PlanarFalconer.outerEntry m₁ m₂ N β ≤ N
  t212 : ∀ (m₁ m₂ : ℝ → ℝ) (N : ℕ) {β : ℝ}, m₁ (0 : ℝ) = (0 : ℝ) → m₂ (0 : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ β → OAI.PlanarFalconer.outerEntry m₁ m₂ N β ≤ N ∧ Min.min (m₁ (↑(OAI.PlanarFalconer.outerEntry m₁ m₂ N β) : ℝ) - (↑(OAI.PlanarFalconer.outerEntry m₁ m₂ N β) : ℝ) / (↑N : ℝ)) (m₂ (↑(OAI.PlanarFalconer.outerEntry m₁ m₂ N β) : ℝ) - (↑(OAI.PlanarFalconer.outerEntry m₁ m₂ N β) : ℝ) / (↑N : ℝ)) ≤ β ∧ ∀ (n : ℕ), OAI.PlanarFalconer.outerEntry m₁ m₂ N β < n → n ≤ N → β < Min.min (m₁ (↑n : ℝ) - (↑n : ℝ) / (↑N : ℝ)) (m₂ (↑n : ℝ) - (↑n : ℝ) / (↑N : ℝ))
  t213 : ∀ (S : Finset OAI.PlanarFalconer.PolicyDescriptor) (k : OAI.PlanarFalconer.PairMaskIndex → ℕ) (K : ℕ), ∑ a ∈ OAI.PlanarFalconer.pairMaskIndices S, k a ≤ K → ∀ (l : Fin (2 : ℕ)), ∑ b ∈ S, k (b, l) ≤ K
  t214 : ∀ (N : ℕ) (sig t a v : ℝ) (X Y : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < X.side → (0 : ℝ) < Y.side → ∀ (ρ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] [MeasureTheory.IsFiniteMeasure ν] (n : ℕ) {M₁ M₂ : ℝ}, (0 : ℝ) < M₁ → (0 : ℝ) < M₂ → ∀ (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₁ z.1 z.2) → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₂ z.1 z.2) → ∀ {B₁ B₂ : ℝ}, (0 : ℝ) ≤ B₁ → (0 : ℝ) ≤ B₂ → (∀ (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₁ x dir‖ ≤ B₁) → (∀ (y : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₂ y dir‖ ≤ B₂) → ∀ (Ψ : ℝ → ℝ), Measurable Ψ → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), Ψ t ≤ W) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → ∀ {C ε : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ ε → (∀ (r : ℝ), ‖OAI.PlanarFalconer.sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂ r‖ ≤ C) → (∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ‖OAI.PlanarFalconer.sourceParentDiscardedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r‖ ≤ ε) → |OAI.PlanarFalconer.sourceRadialSquareEnergy a v Ψ (OAI.PlanarFalconer.sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂) - OAI.PlanarFalconer.sourceRadialSquareEnergy a v Ψ (OAI.PlanarFalconer.sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂)| ≤ (2 : ℝ) ^ ((2 : ℝ) * (v - a)) * ((2 : ℝ) * C * ε + ε ^ (2 : ℕ)) * ((4 : ℝ) * W)
  t215 : ∀ (n j : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.periodicAngularBin n j)
  t216 : ∀ (n j : ℕ), Function.Periodic (OAI.PlanarFalconer.periodicAngularBin n j) ((2 : ℝ) * Real.pi)
  t217 : ∀ (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {E : Set OAI.PlanarFalconer.Plane}, IsCompact E → (μ : Set OAI.PlanarFalconer.Plane → ENNReal) Eᶜ = (0 : ENNReal) → (ν : Set OAI.PlanarFalconer.Plane → ENNReal) Eᶜ = (0 : ENNReal) → ∀ {dmin dmax : ℝ}, (0 : ℝ) < dmin → (0 : ℝ) < dmax → (∀ᵐ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) ∂μ.prod ν, dmin ≤ Dist.dist z.1 z.2 ∧ Dist.dist z.1 z.2 ≤ dmax) → (OAI.PlanarFalconer.weightedDistance (μ.prod ν)).AbsolutelyContinuous MeasureTheory.MeasureSpace.volume → (0 : ENNReal) < (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (OAI.PlanarFalconer.distanceSet E)
  t218 : ∀ (r : ℝ) (v : OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.quarterTurn (r • v) = r • OAI.PlanarFalconer.quarterTurn v
  t219 : ∀ (μ ν : MeasureTheory.ProbabilityMeasure OAI.PlanarFalconer.Plane) {p q : ℝ}, p.HolderConjugate q → ∀ {K w : ENNReal}, K ≠ ⊤ → (∀ᵐ (x : OAI.PlanarFalconer.Plane) ∂(↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.sourceDensityNorm p (MeasureTheory.Measure.map (OAI.PlanarFalconer.sourceRadialUnit x) (↑ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane)) ≤ K) → ∀ (S : OAI.PlanarFalconer.Plane → Set OAI.PlanarFalconer.UnitCircle), MeasurableSet {z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle | z.2 ∈ S z.1} → (∀ᵐ (x : OAI.PlanarFalconer.Plane) ∂(↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.sourceArcLength : Set OAI.PlanarFalconer.UnitCircle → ENNReal) (S x) ≤ w) → ((↑μ : MeasureTheory.Measure OAI.PlanarFalconer.Plane).prod (↑ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) : Set (OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) → ENNReal) (OAI.PlanarFalconer.radialFailure S) ≤ K * w ^ ((1 : ℝ) - (1 : ℝ) / p)
  t220 : ∀ {α : Type 0} {β : Type 0} [inst : MeasurableSpace α] [inst_1 : MeasurableSpace β] (μ : MeasureTheory.Measure α) (f : α → β), Measurable f → ∀ (w m : α → ENNReal) (bad : Set α) (C : ENNReal), (∀ᵐ (x : α) ∂μ, w x ≤ C) → (∀ᵐ (x : α) ∂μ, x ∉ bad → m x = (1 : ENNReal)) → (MeasureTheory.Measure.map f (μ.withDensity fun (x : α) => w x * ((1 : ENNReal) - m x)) : Set β → ENNReal) Set.univ ≤ C * (μ : Set α → ENNReal) bad
  t221 : ∀ (Q₀ Q₁ : OAI.PlanarFalconer.DyadicSquare) (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ), OAI.PlanarFalconer.restoredTwoRootCandidate Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β = ∑ a ∈ OAI.PlanarFalconer.retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam, OAI.PlanarFalconer.twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a • OAI.PlanarFalconer.twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a
  t222 : ∀ (Q₀ Q₁ : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q₀.side → (0 : ℝ) < Q₁.side → ∀ (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ((μ.prod ν).withDensity OAI.PlanarFalconer.distanceWeight)] (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ), MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β) ∧ MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β)
  t223 : ∀ (Q₀ Q₁ : OAI.PlanarFalconer.DyadicSquare) (hQ₀ : (0 : ℝ) < Q₀.side) (hQ₁ : (0 : ℝ) < Q₁.side) (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ((μ.prod ν).withDensity OAI.PlanarFalconer.distanceWeight)] (m₁ m₂ : List ℕ → ℝ → ℝ) (N B₁ B₂ : ℕ) (lam sig kap β : ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β)] [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β)], ((OAI.PlanarFalconer.weightedDistance (μ.prod ν)).toSignedMeasure - (OAI.PlanarFalconer.restoredTwoRootCandidate Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β).toSignedMeasure).totalVariation = OAI.PlanarFalconer.restoredTwoRootRemoved Q₀ Q₁ μ ν m₁ m₂ N B₁ B₂ lam sig kap β
  t224 : ∀ (Q₀ Q₁ : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q₀.side → (0 : ℝ) < Q₁.side → ∀ (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) {a : List ℕ × List ℕ}, a ∈ OAI.PlanarFalconer.retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam → ∀ {z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane}, z ∈ OAI.PlanarFalconer.actualClassDomain Q₀ μ N B₀ a.1 ×ˢ OAI.PlanarFalconer.actualClassDomain Q₁ ν N B₁ a.2 → OAI.PlanarFalconer.restoredTwoRootMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β z = OAI.PlanarFalconer.twoRootPairMask Q₀ Q₁ (OAI.PlanarFalconer.actualClassMeasure Q₀ μ N B₀ a.1) (OAI.PlanarFalconer.actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2) N lam sig kap β z
  t225 : ∀ (d e : OAI.PlanarFalconer.RootEndpointData) (k : OAI.PlanarFalconer.RootMaskIndex → ℕ) (K : ℕ), ∑ b ∈ OAI.PlanarFalconer.rootMaskIndices d e, k b ≤ K → ∑ b ∈ d.S, k (Sum.inl b) ≤ K ∧ ∑ b ∈ e.S, k (Sum.inr b) ≤ K
  t226 : ∀ (n : ℕ) (S : Finset ℕ) (axis : ℝ) (dir : OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.rotatedBinSelection n S axis dir‖ ≤ (1 : ℝ)
  t227 : ∀ {Q : ℕ → ℝ}, (∀ (k : ℕ), (0 : ℝ) ≤ Q k) → ∀ (n m : ℕ), (0 : ℝ) ≤ OAI.PlanarFalconer.scaledAngularTransportCost Q n m
  t228 : ∀ (j : ℕ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∀ (δ : ℝ), (0 : ℝ) < δ → δ ≤ (2 : ℝ) * Real.pi → ∀ (S : Finset ℕ) (θ : ℝ), ‖iteratedDeriv j (fun (φ : ℝ) => ∑ k ∈ S, OAI.PlanarFalconer.periodicAngularBin (OAI.PlanarFalconer.angularBinCount δ) k φ) θ‖ ≤ C * δ⁻¹ ^ j
  t229 : ∀ (δ : ℝ) (S : Finset ℕ) {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.selectedBinAmplitude δ S f)
  t230 : ∀ (n : ℕ), ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ (δ : ℝ), (0 : ℝ) < δ → δ ≤ (2 : ℝ) * Real.pi → ∀ (S : Finset ℕ) {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ k ≤ n, ∀ (x : ℝ), ‖iteratedDeriv k f x‖ ≤ C * D ^ k) → ∀ j ≤ n, ∀ (x : ℝ), ‖iteratedDeriv j (OAI.PlanarFalconer.selectedBinAmplitude δ S f) x‖ ≤ A * C * Max.max D δ⁻¹ ^ j
  t231 : ∀ (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) {s : ℝ}, (0 : ℝ) < s → ∀ (ρ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] [MeasureTheory.IsFiniteMeasure ν] (X Y : Set OAI.PlanarFalconer.Plane), MeasurableSet X → MeasurableSet Y → (∀ x ∈ X, ∀ y ∈ Y, δ ≤ Dist.dist x y / s ∧ Dist.dist x y / s ≤ L) → ∀ (M₁ M₂ : ℝ) (ψ : OAI.PlanarFalconer.UnitCircle → ℂ) (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), Measurable ψ → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₁ z.1 z.2) → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₂ z.1 z.2) → ∀ {P B₁ B₂ : ℝ}, (0 : ℝ) ≤ P → (0 : ℝ) ≤ B₁ → (0 : ℝ) ≤ B₂ → (∀ (ω_ : OAI.PlanarFalconer.UnitCircle), ‖ψ ω_‖ ≤ P) → (∀ (x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b₁ x ω_‖ ≤ B₁) → (∀ (y : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b₂ y ω_‖ ≤ B₂) → ∀ (r : ℝ), (M₁ * M₂)⁻¹ • ∫ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane), (↑((Dist.dist z.1 z.2 / s) ^ j)⁻¹ : ℂ) * OAI.PlanarFalconer.sourceDistanceKernel ψ b₁ b₂ r z.1 z.2 ∂(ρ.restrict X).prod (ν.restrict Y) = ∫ (ξ : OAI.PlanarFalconer.Plane), (OAI.PlanarFalconer.spatialFourierCoeff δ L hδ hL j : OAI.PlanarFalconer.Plane → ℂ) ξ * OAI.PlanarFalconer.sourceDistanceF ψ (fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ρ X M₁ (OAI.PlanarFalconer.spatialPhasedSymbol s ξ b₁) z.1 z.2) (fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ν Y M₂ (OAI.PlanarFalconer.spatialPhasedSymbol s ξ b₂) z.1 z.2) r
  t232 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (N : ℕ), OAI.PlanarFalconer.shellEnergy μ N = (2 : ℝ) * ∫ (r : ℝ) in Set.Icc ((2 : ℝ) ^ ((↑N : ℝ) - (1 : ℝ))) ((2 : ℝ) ^ ((↑N : ℝ) + (1 : ℝ))), ‖MeasureTheory.charFun μ r‖ ^ (2 : ℕ)
  t233 : ∀ {ι : Type 0} (s : Finset ι) (c : ι → NNReal) (τ : ι → MeasureTheory.Measure ℝ) [∀ (i : ι), MeasureTheory.IsFiniteMeasure (τ i)] (N : ℕ), ∑ i ∈ s, (↑(c i) : ℝ) ≤ (1 : ℝ) → ∀ {C : ℝ}, (0 : ℝ) ≤ C → (∀ i ∈ s, OAI.PlanarFalconer.shellEnergy (τ i) N ≤ C) → OAI.PlanarFalconer.shellEnergy (∑ i ∈ s, c i • τ i) N ≤ C
  t234 : ∀ (μ : MeasureTheory.Measure ℝ) (u F : ℝ → ℂ), Measurable u → Measurable F → MeasureTheory.Integrable (fun (r : ℝ) => ‖F r‖ ^ (2 : ℕ)) μ → ∀ {A : ℝ}, (0 : ℝ) ≤ A → (∀ᵐ (r : ℝ) ∂μ, ‖u r‖ ≤ A) → MeasureTheory.Integrable (fun (r : ℝ) => ‖u r * F r‖ ^ (2 : ℕ)) μ ∧ ∫ (r : ℝ), ‖u r * F r‖ ^ (2 : ℕ) ∂μ ≤ A ^ (2 : ℕ) * ∫ (r : ℝ), ‖F r‖ ^ (2 : ℕ) ∂μ
  t235 : ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure μ] (F G : ℝ → ℂ), Measurable G → MeasureTheory.Integrable (fun (r : ℝ) => ‖F r‖ ^ (2 : ℕ)) μ → ∀ {e : ℝ}, (0 : ℝ) ≤ e → (∀ᵐ (r : ℝ) ∂μ, ‖F r - G r‖ ≤ e) → MeasureTheory.Integrable (fun (r : ℝ) => ‖G r‖ ^ (2 : ℕ)) μ ∧ ∫ (r : ℝ), ‖F r‖ ^ (2 : ℕ) ∂μ ≤ (2 : ℝ) * ∫ (r : ℝ), ‖G r‖ ^ (2 : ℕ) ∂μ + (2 : ℝ) * e ^ (2 : ℕ) * μ.real Set.univ
  t236 : ∀ (v : ℝ) (Ψ : ℝ → ℝ), Measurable Ψ → ∀ᵐ (r : ℝ) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ, Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ)
  t237 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (v : ℝ) {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), (0 : ℝ) ≤ Ψ t) → (∀ t ≤ (0 : ℝ), Ψ t = (0 : ℝ)) → ∀ (f : ℝ → E), ∫ (r : ℝ), f r ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ = ((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • f r
  t238 : ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] (X : Set OAI.PlanarFalconer.Plane) (M : ℝ), (0 : ℝ) < M → ∀ (b : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (C : ℝ), (∀ x ∈ X, ∀ (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b x ω_‖ ≤ C) → ∀ (r : ℝ) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.sourceAngularTransform ρ X M b r ω_‖ ≤ C * ((ρ : Set OAI.PlanarFalconer.Plane → ENNReal) X).toReal / M
  t239 : ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] (n : ℕ) (Ma Mp : ℝ), Mp ≠ (0 : ℝ) → ∀ (b : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b z.1 z.2) → ∀ (C : ℝ), (∀ (x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b x ω_‖ ≤ C) → ∀ (r : ℝ) (ω_ : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.sourceAngularTransform ρ Q.carrier Ma b r ω_ = (Mp / Ma) • ∑ P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ n, OAI.PlanarFalconer.sourceAngularTransform ρ (Q.descendant P).carrier Mp b r ω_
  t240 : ∀ {F : OAI.PlanarFalconer.UnitCircle → ℂ}, MeasureTheory.AEStronglyMeasurable F OAI.PlanarFalconer.sourceArcLength → ∫ (ω_ : OAI.PlanarFalconer.UnitCircle), F ω_ ∂OAI.PlanarFalconer.sourceArcLength = ∫ (θ : ℝ) in -Real.pi..Real.pi, F (OAI.PlanarFalconer.sourceUnitDirection θ)
  t241 : ∀ (P Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < P.side → (0 : ℝ) < Q.side → ∀ (ρ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] [MeasureTheory.IsFiniteMeasure ν] (n m : ℕ) {M₁ M₂ : ℝ}, (0 : ℝ) < M₁ → (0 : ℝ) < M₂ → ∀ (ψ : OAI.PlanarFalconer.CellPath → OAI.PlanarFalconer.CellPath → OAI.PlanarFalconer.UnitCircle → ℂ) (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), (∀ (A B : OAI.PlanarFalconer.CellPath), Measurable (ψ A B)) → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₁ z.1 z.2) → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₂ z.1 z.2) → ∀ {W B₁ B₂ ε : ℝ}, (0 : ℝ) ≤ W → (0 : ℝ) ≤ B₁ → (0 : ℝ) ≤ B₂ → (∀ (A B : OAI.PlanarFalconer.CellPath) (dir : OAI.PlanarFalconer.UnitCircle), ‖ψ A B dir‖ ≤ W) → (∀ (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₁ x dir‖ ≤ B₁) → (∀ (y : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₂ y dir‖ ≤ B₂) → ∀ (r : ℝ), (∀ A ∈ OAI.PlanarFalconer.occupiedAnchorPaths P ρ n, ∀ B ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ν m, ∀ x ∈ (P.descendant A).carrier, ∀ y ∈ (Q.descendant B).carrier, ‖OAI.PlanarFalconer.sourceDistanceKernel (ψ A B) b₁ b₂ r x y‖ ≤ ε) → ‖OAI.PlanarFalconer.sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ ψ b₁ b₂ r‖ ≤ ε * (((ρ : Set OAI.PlanarFalconer.Plane → ENNReal) P.carrier).toReal / M₁) * (((ν : Set OAI.PlanarFalconer.Plane → ENNReal) Q.carrier).toReal / M₂)
  t242 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun (θ : ℝ) => OAI.PlanarFalconer.sourceConeCircle (0 : ℝ) (OAI.PlanarFalconer.sourceUnitDirection θ)
  t243 : ∀ (axis : ℝ) (dir : OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.sourceConeCircle axis dir‖ ≤ (1 : ℝ)
  t244 : ∀ (φ z : ℝ), OAI.PlanarFalconer.sourceDirection (φ + Real.arctan z) = (√((1 : ℝ) + z ^ (2 : ℕ)))⁻¹ • (OAI.PlanarFalconer.sourceDirection φ + z • OAI.PlanarFalconer.quarterTurn (OAI.PlanarFalconer.sourceDirection φ))
  t245 : ∀ (φ z : ℝ), OAI.PlanarFalconer.sourceDirection (φ - Real.arctan z) = (√((1 : ℝ) + z ^ (2 : ℕ)))⁻¹ • (OAI.PlanarFalconer.sourceDirection φ - z • OAI.PlanarFalconer.quarterTurn (OAI.PlanarFalconer.sourceDirection φ))
  t246 : ∀ (ρ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] [MeasureTheory.IsFiniteMeasure ν] (X Y : Set OAI.PlanarFalconer.Plane) {M₁ M₂ : ℝ}, (0 : ℝ) < M₁ → (0 : ℝ) < M₂ → ∀ (ψ : OAI.PlanarFalconer.UnitCircle → ℂ) (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) {P B₁ B₂ : ℝ}, (0 : ℝ) ≤ P → (0 : ℝ) ≤ B₁ → (0 : ℝ) ≤ B₂ → (∀ (ω_ : OAI.PlanarFalconer.UnitCircle), ‖ψ ω_‖ ≤ P) → (∀ x ∈ X, ∀ (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b₁ x ω_‖ ≤ B₁) → (∀ y ∈ Y, ∀ (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b₂ y ω_‖ ≤ B₂) → ∀ (r : ℝ), ‖OAI.PlanarFalconer.sourceDistanceF ψ (fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ρ X M₁ b₁ z.1 z.2) (fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ν Y M₂ b₂ z.1 z.2) r‖ ≤ P * B₁ * B₂ * OAI.PlanarFalconer.sourceArcLength.real Set.univ * (((ρ : Set OAI.PlanarFalconer.Plane → ENNReal) X).toReal / M₁) * (((ν : Set OAI.PlanarFalconer.Plane → ENNReal) Y).toReal / M₂)
  t247 : ∀ (ψ : OAI.PlanarFalconer.UnitCircle → ℂ) (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) {P B₁ B₂ : ℝ}, (0 : ℝ) ≤ P → (0 : ℝ) ≤ B₁ → (0 : ℝ) ≤ B₂ → (∀ (dir : OAI.PlanarFalconer.UnitCircle), ‖ψ dir‖ ≤ P) → (∀ (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₁ x dir‖ ≤ B₁) → (∀ (y : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₂ y dir‖ ≤ B₂) → ∀ (r : ℝ) (x y : OAI.PlanarFalconer.Plane), ‖OAI.PlanarFalconer.sourceDistanceKernel ψ b₁ b₂ r x y‖ ≤ P * B₁ * B₂ * OAI.PlanarFalconer.sourceArcLength.real Set.univ
  t248 : ∀ (axis r φ δ : ℝ) (S : Finset ℕ) (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (x y : OAI.PlanarFalconer.Plane), Measurable (b₁ x) → Measurable (b₂ y) → x - y = ‖x - y‖ • OAI.PlanarFalconer.sourceDirection (φ + axis) → OAI.PlanarFalconer.sourceDistanceKernel (fun (dir : OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceConeCircle axis dir * OAI.PlanarFalconer.rotatedBinSelection (OAI.PlanarFalconer.angularBinCount δ) S axis dir) b₁ b₂ r x y = ∫ (θ : ℝ), OAI.PlanarFalconer.cosineOscillator (r * ‖x - y‖) (θ - φ) * (OAI.PlanarFalconer.graphConeCutoff θ * OAI.PlanarFalconer.selectedBinAmplitude δ S (fun (t : ℝ) => b₁ x (OAI.PlanarFalconer.sourceUnitDirection (t + axis)) * (starRingEnd ℂ : ℂ → ℂ) (b₂ y (OAI.PlanarFalconer.sourceUnitDirection (t + axis)))) θ)
  t249 : ∀ (a v : ℝ) (Ψ : ℝ → ℝ) (X Y : OAI.PlanarFalconer.DyadicSquare) (ρ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] [MeasureTheory.IsFiniteMeasure ν] {M₁ M₂ : ℝ}, (0 : ℝ) < M₁ → (0 : ℝ) < M₂ → ∀ (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₁ z.1 z.2) → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₂ z.1 z.2) → ∀ {B₁ B₂ W : ℝ}, (0 : ℝ) ≤ B₁ → (0 : ℝ) ≤ B₂ → (0 : ℝ) ≤ W → (∀ (x : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₁ x dir‖ ≤ B₁) → (∀ (y : OAI.PlanarFalconer.Plane) (dir : OAI.PlanarFalconer.UnitCircle), ‖b₂ y dir‖ ≤ B₂) → (∀ (t : ℝ), Ψ t ≤ W) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → OAI.PlanarFalconer.sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂ ≠ ⊤ ∧ (OAI.PlanarFalconer.sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂).toReal = OAI.PlanarFalconer.sourceRadialSquareEnergy a v Ψ (OAI.PlanarFalconer.sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂)
  t250 : ∀ (N : ℕ) (sig t : ℝ) (X Y : OAI.PlanarFalconer.DyadicSquare) (A B : OAI.PlanarFalconer.CellPath), Measurable (OAI.PlanarFalconer.sourceParentInactiveSelection N sig t X Y A B)
  t251 : ∀ (N : ℕ) (sig t : ℝ) (X Y : OAI.PlanarFalconer.DyadicSquare) (A B : OAI.PlanarFalconer.CellPath) (dir : OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.sourceParentInactiveSelection N sig t X Y A B dir‖ ≤ (1 : ℝ)
  t252 : ∀ (x : OAI.PlanarFalconer.Plane), Continuous fun (p : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourcePlaneWave p.1 p.2 x
  t253 : ∀ (r : ℝ) (ω_ : OAI.PlanarFalconer.UnitCircle) (x : OAI.PlanarFalconer.Plane), ‖OAI.PlanarFalconer.sourcePlaneWave r ω_ x‖ = (1 : ℝ)
  t254 : ∀ (r : ℝ) (ω_ : OAI.PlanarFalconer.UnitCircle) (x y : OAI.PlanarFalconer.Plane), OAI.PlanarFalconer.sourcePlaneWave r ω_ x * (starRingEnd ℂ : ℂ → ℂ) (OAI.PlanarFalconer.sourcePlaneWave r ω_ y) = OAI.PlanarFalconer.sourcePlaneWave r ω_ (x - y)
  t255 : ∀ (a v : ℝ) {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (t : ℝ), (0 : ℝ) ≤ Ψ t) → (∀ t ≤ (0 : ℝ), Ψ t = (0 : ℝ)) → ∀ (F : ℝ → ℂ), (↑(OAI.PlanarFalconer.sourceRadialSquareEnergy a v Ψ F) : ℂ) = (2 : ℝ) ^ ((2 : ℝ) * (v - a)) • ((2 : ℝ) ^ v)⁻¹ • ∫ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) • (↑(‖F r‖ ^ (2 : ℕ)) : ℂ)
  t256 : ∀ {sig kap : ℝ}, (0 : ℝ) < sig → (0 : ℝ) < kap → (0 : ℕ) < OAI.PlanarFalconer.sourceSmoothingLevels sig kap
  t257 : ∀ (N : ℕ) {sig : ℝ}, (0 : ℝ) ≤ sig → ∀ (L : ℕ), (1 : ℝ) ≤ OAI.PlanarFalconer.sourceSymbolScale N sig L
  t258 : ∀ {δ β kap sig : ℝ}, δ < (1 : ℝ) → β = δ / (10 : ℝ) → (1000000 : ℝ) * kap < β → sig < kap / (1000 : ℝ) → sig ≤ (1 / 4 : ℝ)
  t259 : ∀ (s : ℝ) (ρ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure ρ] [MeasureTheory.IsFiniteMeasure ν] (X Y : Set OAI.PlanarFalconer.Plane) (M₁ M₂ : ℝ) (ψ : OAI.PlanarFalconer.UnitCircle → ℂ) (b₁ b₂ : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), Measurable ψ → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₁ z.1 z.2) → (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b₂ z.1 z.2) → ∀ {P B₁ B₂ : ℝ}, (0 : ℝ) ≤ P → (0 : ℝ) ≤ B₁ → (0 : ℝ) ≤ B₂ → (∀ (ω_ : OAI.PlanarFalconer.UnitCircle), ‖ψ ω_‖ ≤ P) → (∀ (x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b₁ x ω_‖ ≤ B₁) → (∀ (y : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖b₂ y ω_‖ ≤ B₂) → Measurable fun (p : OAI.PlanarFalconer.Plane × ℝ) => OAI.PlanarFalconer.sourceDistanceF ψ (fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ρ X M₁ (OAI.PlanarFalconer.spatialPhasedSymbol s p.1 b₁) z.1 z.2) (fun (z : ℝ × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.sourceAngularTransform ν Y M₂ (OAI.PlanarFalconer.spatialPhasedSymbol s p.1 b₂) z.1 z.2) p.2
  t260 : ∀ (s : ℝ) (ξ : OAI.PlanarFalconer.Plane) (b : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ), (Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => b z.1 z.2) → Measurable fun (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.UnitCircle) => OAI.PlanarFalconer.spatialPhasedSymbol s ξ b z.1 z.2
  t261 : ∀ (s : ℝ) (ξ : OAI.PlanarFalconer.Plane) (b : OAI.PlanarFalconer.Plane → OAI.PlanarFalconer.UnitCircle → ℂ) (x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), ‖OAI.PlanarFalconer.spatialPhasedSymbol s ξ b x ω_‖ = ‖b x ω_‖
  t262 : ∀ {ι : Type 0} (S : Finset ι) (d : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare) (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (s : ℝ) (ξ x : OAI.PlanarFalconer.Plane) (ω_ : OAI.PlanarFalconer.UnitCircle), OAI.PlanarFalconer.spatialPhasedSymbol s ξ (OAI.PlanarFalconer.inheritedCircleSymbol S d k Q ρ m N lam sig J i h) x ω_ = OAI.PlanarFalconer.inheritedCircleSymbol S d k Q ρ m N lam sig J i (fun (x : OAI.PlanarFalconer.Plane) => OAI.PlanarFalconer.spatialFourierPhase s ξ x * h x) x ω_
  t263 : ∀ {f : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (OAI.PlanarFalconer.stationaryAmplitude f)
  t264 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OAI.PlanarFalconer.stationaryWeight
  t265 : ∀ (Q₀ Q₁ : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q₀.side → (0 : ℝ) < Q₁.side → ∀ (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] (N B₀ B₁ : ℕ) (lam : ℝ), ∑ a ∈ OAI.PlanarFalconer.retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam, (↑(OAI.PlanarFalconer.twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a) : ℝ) ≤ (1 : ℝ)
  t266 : ∀ (Q₀ Q₁ : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q₀.side → (0 : ℝ) < Q₁.side → ∀ (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) {r : ℝ}, (0 : ℝ) < r → (∀ x ∈ Q₀.carrier, ∀ y ∈ Q₁.carrier, r ≤ Dist.dist x y) → ∀ (a : List ℕ × List ℕ), MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a)
  t267 :     ∀ {sig : ℝ},
      (0 : ℝ) < sig →
        ∀ (K n : ℕ),
          ∃ (C : ℝ),
            (0 : ℝ) ≤ C ∧
              ∃ (N₀ : ℕ),
                ∀ N ≥ N₀,
                  ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ),
                    S.card ≤ (N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ) →
                      ∑ a ∈ S, k a ≤ K →
                        ∀ (L : ℕ),
                          (∀ a ∈ S, OAI.PlanarFalconer.descriptorLength (b a) ≤ L) →
                            ∀ (Q : OAI.PlanarFalconer.DyadicSquare),
                              (0 : ℝ) < Q.side →
                                ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x y : OAI.PlanarFalconer.Plane),
                                  ‖h x‖ ≤ (1 : ℝ) →
                                    ‖h y‖ ≤ (1 : ℝ) →
                                      have f := fun (φ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection φ) * (starRingEnd ℂ : ℂ → ℂ) (OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (OAI.PlanarFalconer.sourceUnitDirection φ));
                                      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ ∀ j ≤ n, ∀ (θ : ℝ), ‖iteratedDeriv j f θ‖ ≤ C * OAI.PlanarFalconer.sourceSymbolScale N sig L ^ j
  t268 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ (K j : ℕ), ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ), S.card ≤ (N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ) → ∑ a ∈ S, k a ≤ K → ∀ (L : ℕ), (∀ a ∈ S, OAI.PlanarFalconer.descriptorLength (b a) ≤ L) → ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane), ‖h x‖ ≤ (1 : ℝ) → ∀ (θ : ℝ), ‖iteratedDeriv j (fun (φ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection φ)) θ‖ ≤ OAI.PlanarFalconer.symbolDerivativeConstant (K + j) ^ (K + j) * OAI.PlanarFalconer.sourceSymbolScale N sig L ^ j
  t269 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ (K n : ℕ), ∃ (C : ℝ), (0 : ℝ) ≤ C ∧ ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ), S.card ≤ (N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ) → ∑ a ∈ S, k a ≤ K → ∀ (L : ℕ), (∀ a ∈ S, OAI.PlanarFalconer.descriptorLength (b a) ≤ L) → ∀ (Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x : OAI.PlanarFalconer.Plane), ‖h x‖ ≤ (1 : ℝ) → ∀ j ≤ n, ∀ (θ : ℝ), ‖iteratedDeriv j (fun (φ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection φ)) θ‖ ≤ C * OAI.PlanarFalconer.sourceSymbolScale N sig L ^ j
  t270 :     ∀ {c sig T : ℝ},
      (0 : ℝ) < c →
        (0 : ℝ) < sig →
          ∀ (K : ℕ),
            ∃ (n : ℕ) (N₀ : ℕ),
              ∀ N ≥ N₀,
                ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ),
                  S.card ≤ (N + (1 : ℕ)) ^ (3 : ℕ) + (1 : ℕ) →
                    ∑ a ∈ S, k a ≤ K →
                      ∀ L ≤ N,
                        (∀ a ∈ S, OAI.PlanarFalconer.descriptorLength (b a) ≤ L) →
                          ∀ (Q : OAI.PlanarFalconer.DyadicSquare),
                            (0 : ℝ) < Q.side →
                              ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (J i : ℕ) (h : OAI.PlanarFalconer.Plane → ℂ) (x y : OAI.PlanarFalconer.Plane),
                                ‖h x‖ ≤ (1 : ℝ) →
                                  ‖h y‖ ≤ (1 : ℝ) →
                                    ∀ (θ₀ Λ : ℝ),
                                      ((2 : ℝ) ^ N) ^ (c * sig) ≤ Λ →
                                        OAI.PlanarFalconer.sourceSymbolScale N sig L ^ (2 : ℕ) / Λ ≤ ((2 : ℝ) ^ N) ^ (-c * sig) →
                                          have f := fun (φ : ℝ) => OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (OAI.PlanarFalconer.sourceUnitDirection φ) * (starRingEnd ℂ : ℂ → ℂ) (OAI.PlanarFalconer.inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (OAI.PlanarFalconer.sourceUnitDirection φ));
                                          ‖(∫ (θ : ℝ) in -Real.pi..Real.pi, OAI.PlanarFalconer.cosineOscillator Λ (θ - θ₀) * f θ) - OAI.PlanarFalconer.fullCircleStationaryExpansion Λ (fun (θ : ℝ) => f (θ + θ₀)) n‖ ≤ Λ ^ (-1 / 2 : ℝ) * ((2 : ℝ) ^ N) ^ (-T)
  t271 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.PlanarFalconer.DyadicSquare), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (i : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor), OAI.PlanarFalconer.ValidDescriptor N b → ∀ P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ (OAI.PlanarFalconer.descriptorAnchor b), ∀ x ∈ (Q.descendant P).carrier, tsupport (OAI.PlanarFalconer.descriptorAngleMask Q ρ m N lam sig J i b x) ⊆ OAI.PlanarFalconer.sourceUnitDirection ⁻¹' OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J (i + (1 : ℕ)) P b
  t272 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (k : ι → ℕ) (Q : OAI.PlanarFalconer.DyadicSquare), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure OAI.PlanarFalconer.Plane) (m : ℝ → ℝ) (lam : ℝ) (i : ℕ) (x : ι → OAI.PlanarFalconer.Plane) (j : ℕ), ∀ a ∈ S, OAI.PlanarFalconer.ValidDescriptor N (b a) → ∀ P ∈ OAI.PlanarFalconer.occupiedAnchorPaths Q ρ (OAI.PlanarFalconer.descriptorAnchor (b a)), x a ∈ (Q.descendant P).carrier → tsupport (iteratedDeriv j (OAI.PlanarFalconer.inheritedMaskProduct S b k Q ρ m N lam sig J i x)) ⊆ OAI.PlanarFalconer.sourceUnitDirection ⁻¹' OAI.PlanarFalconer.descriptorGoodSet Q ρ m N lam sig J (i + (1 : ℕ)) P (b a)
  t273 : ∀ {eps : ℝ}, (0 : ℝ) < eps → ∀ (j : ℕ), ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (q a t : ℕ), (0 : ℕ) < q → (List.map (fun (b : ℂ × (OAI.PlanarFalconer.PairMaskIndex → ℕ)) => ‖b.1‖) (OAI.PlanarFalconer.inverseLeibnizTerms j (OAI.PlanarFalconer.pairMaskIndices (OAI.PlanarFalconer.policyDescriptorList A N q a t)))).sum * (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ N) ^ eps
  t274 : ∀ {sig : ℝ}, (0 : ℝ) < sig → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (a p v : ℝ) (X Y P Q : OAI.PlanarFalconer.DyadicSquare), (0 : ℝ) < X.side → (0 : ℝ) < Y.side → (0 : ℝ) < P.side → (0 : ℝ) < Q.side → X.side ≤ (2 : ℝ) ^ (-a) → Y.side ≤ (2 : ℝ) ^ (-a) → P.side ≤ (2 : ℝ) ^ (-p) → Q.side ≤ (2 : ℝ) ^ (-p) → P.carrier ⊆ X.carrier → Q.carrier ⊆ Y.carrier → (100 : ℝ) * (2 : ℝ) ^ (-a) ≤ Dist.dist X.center Y.center → Dist.dist X.center Y.center ≤ (2000 : ℝ) * (2 : ℝ) ^ (-a) → ∀ (Ψ : ℝ → ℝ), (∀ (t : ℝ), Ψ t ≠ (0 : ℝ) → t ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, ∃ (φ : ℝ), |φ| ≤ (1 / 20 : ℝ) ∧ Dist.dist (OAI.PlanarFalconer.sourceUnitDirection φ) (OAI.PlanarFalconer.sourceCenteredCellDirection X Y P Q) ≤ OAI.PlanarFalconer.graphUncappedAngularScale N sig (p - a) ∧ x - y = ‖x - y‖ • OAI.PlanarFalconer.sourceDirection (φ + OAI.PlanarFalconer.sourceParentAxis X Y) ∧ (24 : ℝ) * (2 : ℝ) ^ (p - a + (v - p)) ≤ r * ‖x - y‖ ∧ r * ‖x - y‖ ≤ (8016 : ℝ) * (2 : ℝ) ^ (v - a)
  t275 : ∀ (π_ : MeasureTheory.Measure (OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane)) [MeasureTheory.IsFiniteMeasure (π_.withDensity OAI.PlanarFalconer.distanceWeight)], MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.weightedDistance π_)
  t276 : ∀ (μ ν : MeasureTheory.Measure OAI.PlanarFalconer.Plane) [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r : ℝ}, (0 : ℝ) < r → (∀ᵐ (z : OAI.PlanarFalconer.Plane × OAI.PlanarFalconer.Plane) ∂μ.prod ν, r ≤ Dist.dist z.1 z.2) → MeasureTheory.IsFiniteMeasure ((μ.prod ν).withDensity OAI.PlanarFalconer.distanceWeight)
end

section
namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1
def H1 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1], FalcCut2
def H2 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1], FalcCut2 → ∀ d : ℕ, 2 ≤ d → ∀ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)), MeasureTheory.IsProbabilityMeasure μ → IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C → (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t → μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) → 0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}
theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1.H2 :=
  fun h1 h2 _c0 _c1 => @h2 _c0 _c1 (@h1 _c0 _c1)
end OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1
end
