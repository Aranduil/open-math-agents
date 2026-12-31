import OMAReductions.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/MeasureTheory/Falconer (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B04 R: F06)
-/
section
open scoped Classical BigOperators
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def cellSymbol {d : ℕ} (Q : DyadicCube d)
    (b : Space d → Sphere d → ℂ) (x : Space d) (w : Sphere d) : ℂ :=
  if x ∈ Q.carrier then b x w else 0
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public structure ChartSymbolControl {n : ℕ} (m : ℕ)
    (b : Space (n+2) → Sphere (n+2) → ℂ) (B D : ℝ) : Prop where
  measurable : Measurable (Function.uncurry b)
  bound : ∀ x w, ‖b x w‖ ≤ B
  smooth : ∀ x (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n),
    ContDiff ℝ ∞ (rotatedChartAmplitude e (b x) y)
  derivative : ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)), ∀ k ≤ m,
    ∀ x (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
    ‖iteratedDeriv k (rotatedChartAmplitude e (b x) y) u‖ ≤ B*D^k
public structure ChartCapControl {n : ℕ} (m : ℕ) (η : Sphere (n+2) → ℝ)
    (w : Space (n+2)) (δ H : ℝ) : Prop where
  measurable : Measurable η
  bound : ∀ z, |η z| ≤ 1
  support : ∀ z, η z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ
  smooth : ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (y : Space n),
    ContDiff ℝ ∞ (rotatedChartAmplitude e (fun z => (η z : ℂ)) y)
  derivative : ∀ (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)), ∀ k ≤ m,
    ∀ (y : Space n), ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
    ‖iteratedDeriv k (rotatedChartAmplitude e (fun z => (η z : ℂ)) y) u‖ ≤ H*(δ⁻¹)^k
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap
variable {d : ℕ}
public noncomputable def spatialInnerBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Space d) :=
  ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
public noncomputable def spatialOuterBump (L : ℝ) (hL : 0 < L) : ContDiffBump (0 : Space d) :=
  ⟨L, L+1, hL, by linarith⟩
public noncomputable def spatialAnnulusKernel (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (z : Space d) : ℂ :=
  ↑(spatialOuterBump (d := d) L hL z * (1-spatialInnerBump (d := d) δ hδ z) * (‖z‖^j)⁻¹)
theorem spatialAnnulusKernel_smooth (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ContDiff ℝ ∞ (spatialAnnulusKernel (d := d) δ L hδ hL j) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : spatialAnnulusKernel (d := d) δ L hδ hL j =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [(spatialInnerBump (d := d) δ hδ).eventuallyEq_one] with z hz
      simp [spatialAnnulusKernel, hz]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun z : Space d => (‖z‖^j)⁻¹) z :=
      ((contDiffAt_norm ℝ hz).pow j).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((spatialOuterBump (d := d) L hL).contDiffAt.mul
        (contDiffAt_const.sub (spatialInnerBump (d := d) δ hδ).contDiffAt)).mul hn)
theorem spatialAnnulusKernel_compact (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : HasCompactSupport (spatialAnnulusKernel (d := d) δ L hδ hL j) := by
  exact (((spatialOuterBump (d := d) L hL).hasCompactSupport.mul_right).mul_right).comp_left
    (map_zero Complex.ofRealCLM)
public noncomputable def spatialAnnulusSchwartz (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Space d, ℂ) :=
  (spatialAnnulusKernel_compact δ L hδ hL j).toSchwartzMap
    (spatialAnnulusKernel_smooth δ L hδ hL j)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
variable {d : ℕ}
public noncomputable def spatialFourierCoeff (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Space d, ℂ) := 𝓕 (spatialAnnulusSchwartz (d := d) δ L hδ hL j)
public noncomputable def spatialFourierCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ℝ := ∫ ξ : Space d, ‖spatialFourierCoeff (d := d) δ L hδ hL j ξ‖
public noncomputable def spatialFourierPhase (s : ℝ) (ξ x : Space d) : ℂ :=
  Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • x))*Complex.I)
theorem spatialFourierPhase_continuous (s : ℝ) :
    Continuous (fun z : Space d × Space d => spatialFourierPhase s z.1 z.2) := by
  unfold spatialFourierPhase
  fun_prop
theorem spatialFourierPhase_norm (s : ℝ) (ξ x : Space d) :
    ‖spatialFourierPhase s ξ x‖ = 1 := by
  simp [spatialFourierPhase, Complex.norm_exp, Complex.mul_re]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Filter
open scoped ComplexConjugate
variable {d : ℕ}
public noncomputable def spatialPairPhase (s : ℝ) (ξ : Space d) (z : Space d × Space d) : ℂ :=
  spatialFourierPhase s ξ z.1 * conj (spatialFourierPhase s ξ z.2)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def quadraticSpherePoint {n : ℕ} (u : Space n) : Space (n+1) :=
  coordinateJoin (Real.sqrt (1-‖u‖^2/4) • u) (1-‖u‖^2/2)
@[simp] theorem quadraticSpherePoint_zero_coord {n : ℕ} (u : Space n) :
    quadraticSpherePoint u 0 = 1-‖u‖^2/2 := by
  simp [quadraticSpherePoint, coordinateJoin_eq]
@[simp] theorem quadraticSpherePoint_succ_coord {n : ℕ} (u : Space n) (i : Fin n) :
    quadraticSpherePoint u i.succ = Real.sqrt (1-‖u‖^2/4) * u i := by
  simp [quadraticSpherePoint, coordinateJoin_eq]
theorem quadraticSpherePoint_contDiffAt {n : ℕ} {u : Space n} (hu : ‖u‖ < 2) :
    ContDiffAt ℝ ∞ (@quadraticSpherePoint n) u := by
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0:ℝ) ≤ 2)).mpr hu
  have harg : 0 < 1-‖u‖^2/4 := by nlinarith
  have hs : ContDiffAt ℝ ∞ (fun v : Space n => Real.sqrt (1-‖v‖^2/4)) u :=
    (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt harg.ne'
  apply (contDiffAt_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [quadraticSpherePoint_zero_coord] using
      (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 2))
  · simpa only [quadraticSpherePoint_succ_coord] using
      hs.mul (contDiffAt_piLp_apply (p := 2) (i := j))
public noncomputable def quadraticToGnomonic {n : ℕ} (u : Space n) : Space n :=
  (Real.sqrt (1-‖u‖^2/4) / (1-‖u‖^2/2)) • u
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public noncomputable def quadraticChartDensity (m : ℕ) {n : ℕ} (u : Space n) : ℂ :=
  ((Real.sqrt (1-‖u‖^2/4))^m : ℂ)
theorem quadraticChartDensity_contDiffAt (m : ℕ) {n : ℕ} {u : Space n}
    (hu : ‖u‖ < 2) : ContDiffAt ℝ ∞ (quadraticChartDensity m) u := by
  have hu2 := (sq_lt_sq₀ (norm_nonneg u) (by norm_num : (0 : ℝ) ≤ 2)).mpr hu
  apply ContDiffAt.pow
  exact Complex.ofRealCLM.contDiff.comp_contDiffAt u
    ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).sqrt
      (by nlinarith : 1-‖u‖^2/4 ≠ 0))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
public def oppositePole {d : ℕ} (e : Sphere d) : Sphere d :=
  ⟨-(e : Space d), by simpa only [mem_sphere,dist_zero_right,norm_neg] using e.property⟩
@[simp] theorem oppositePole_coe {d : ℕ} (e : Sphere d) :
    (oppositePole e : Space d) = -(e : Space d) := rfl
@[simp] theorem oppositePole_opposite {d : ℕ} (e : Sphere d) :
    oppositePole (oppositePole e) = e := by ext; simp
public noncomputable def poleCutoff {d : ℕ} (e : Sphere d) : Space d → ℝ :=
  capBump (1/4) (by norm_num) e
public noncomputable def offPoleCutoff {d : ℕ} (e : Sphere d) (x : Space d) : ℝ :=
  1-poleCutoff e x-poleCutoff (oppositePole e) x
theorem poleCutoff_contDiff {d : ℕ} (e : Sphere d) : ContDiff ℝ ∞ (poleCutoff e) :=
  (capBump (1/4) (by norm_num) e).contDiff
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def quadraticRadialFactor (s : ℝ) : ℝ :=
  Real.sqrt (1-s/4) / (1-s/2)
public noncomputable def quadraticRadialDerivative (s : ℝ) : ℝ :=
  (6-s) / (16 * Real.sqrt (1-s/4) * (1-s/2)^2)
public noncomputable def quadraticCoordinateDifferential {n : ℕ} (u : Space n) :
    Space n →L[ℝ] Space n :=
  quadraticRadialFactor (‖u‖^2) • ContinuousLinearMap.id ℝ (Space n) +
    (2 * quadraticRadialDerivative (‖u‖^2)) • (innerSL ℝ u).smulRight u
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped BigOperators ContDiff
public noncomputable def quadraticAmplitude (m : ℕ) (b : Sphere (m+3) → ℂ) :
    Space (m+2) → ℂ :=
  (Metric.ball (0 : Space (m+2)) 1).indicator (fun u =>
    ((Real.sqrt (1-‖u‖^2/4))^m : ℂ) * b (gnomonicChart (quadraticToGnomonic u)))
public noncomputable def quadraticSphereOscillation (m : ℕ) (Λ : ℝ)
    (b : Sphere (m+3) → ℂ) : ℂ :=
  ∫ w : Sphere (m+3),
    Complex.exp (Complex.I*(Λ : ℂ)*
      (inner ℝ (w : Space (m+3)) (coordinateJoin (0 : Space (m+2)) 1) : ℂ)) * b w
    ∂sphereMeasure (m+3)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped RealInnerProductSpace ContDiff
public noncomputable def stationaryPoleRotation {n : ℕ} (e : Sphere (n+1)) :
    Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) :=
  (ℝ ∙ ((gnomonicChart (0 : Space n) : Space (n+1)) + (e : Space (n+1)))).reflection
public noncomputable def poleRotationFormula {n : ℕ} (p e x : Space n) : Space n :=
  (2 * inner ℝ (p+e) x / ‖p+e‖^2) • (p+e) - x
theorem poleRotationFormula_contDiffAt {n : ℕ} (p e x : Space n) (he : p+e ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Space n × Space n => poleRotationFormula p z.1 z.2) (e,x) := by
  have hv : ContDiffAt ℝ ∞ (fun z : Space n × Space n => p+z.1) (e,x) :=
    contDiffAt_const.add contDiffAt_fst
  have hx : ContDiffAt ℝ ∞ (fun z : Space n × Space n => z.2) (e,x) := contDiffAt_snd
  have hi := hv.inner ℝ hx
  have hn : ContDiffAt ℝ ∞ (fun z : Space n × Space n => ‖p+z.1‖^2) (e,x) :=
    (contDiff_norm_sq ℝ).contDiffAt.comp (e,x) hv
  exact ((contDiffAt_const.mul hi).div hn
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))).smul hv |>.sub hx
public noncomputable def sphereOscillation {d : ℕ} (Λ : ℝ) (e : Sphere d)
    (b : Sphere d → ℂ) : ℂ :=
  ∫ w : Sphere d, Complex.exp (Complex.I*(Λ : ℂ)*
    (inner ℝ (w : Space d) (e : Space d) : ℂ)) * b w ∂sphereMeasure d
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Polynomial
@[simp] theorem quadraticAmplitude_zero (m : ℕ) (b : Sphere (m+3) → ℂ) :
    quadraticAmplitude m b 0 = b (gnomonicChart 0) := by
  simp [quadraticAmplitude, quadraticToGnomonic]
@[simp] theorem quadraticJetCoefficient_amplitude_zero
    (m : ℕ) (b : Sphere (m+3) → ℂ) :
    quadraticJetCoefficient 0 (quadraticAmplitude m b) =
      sphereStationaryConstant (m+2) * b (gnomonicChart 0) := by
  rw [quadraticJetCoefficient_zero, quadraticAmplitude_zero]
section Operators
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end Operators
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def unmaskedStationaryAmplitude (m : ℕ) (B : Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+2)) : ℂ :=
  ((Real.sqrt (1-‖z.2‖^2/4))^m : ℂ) *
    B (poleRotationFormula (gnomonicChart (0 : Space (m+2))) z.1 (quadraticSpherePoint z.2))
public noncomputable def actualStationaryCoefficient (m j : ℕ) (B : Space (m+3) → ℂ)
    (e : Space (m+3)) : ℂ :=
  quadraticJetCoefficient j (fun u => unmaskedStationaryAmplitude m B (e,u))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def poleLocalizedAmbient {d : ℕ} (e : Sphere d)
    (B : Space d → ℂ) (x : Space d) : ℂ := (poleCutoff e x : ℂ)*B x
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {X Y E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public structure SmoothSeparation (X Y E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  index : Type
  finite : Fintype index
  left : index → X → E → ℂ
  right : index → Y → E → ℂ
  left_smooth : ∀ i x, ContDiff ℝ ∞ (left i x)
  right_smooth : ∀ i y, ContDiff ℝ ∞ (right i y)
public instance instFintypeSmoothSeparationIndex (S : SmoothSeparation X Y E) : Fintype S.index := S.finite
namespace SmoothSeparation
public noncomputable def value (S : SmoothSeparation X Y E) (x : X) (y : Y) (z : E) : ℂ :=
  letI := S.finite; ∑ i : S.index, S.left i x z*S.right i y z
end SmoothSeparation
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℂ) := inferInstance
section Parameters
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
end Parameters
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryPatchMask (m : ℕ) : Space (m+3) → ℝ :=
  poleCutoff (gnomonicChart (0 : Space (m+2)))
theorem stationaryPatchMask_contDiff (m : ℕ) : ContDiff ℝ ∞ (stationaryPatchMask m) :=
  poleCutoff_contDiff _
public noncomputable def maskedStationaryCoefficient (m j : ℕ) (B : Space (m+3) → ℂ)
    (x : Space (m+3)) : ℂ :=
  (stationaryPatchMask m x : ℂ)*actualStationaryCoefficient m j B x
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff RealInnerProductSpace
public noncomputable def jointStationaryChart (m : ℕ)
    (z : Space (m+3) × Space (m+2)) : Space (m+3) :=
  poleRotationFormula (gnomonicChart (0 : Space (m+2))) z.1 (quadraticSpherePoint z.2)
public def jointStationaryRegion (m : ℕ) : Set (Space (m+3) × Space (m+2)) :=
  {z | (gnomonicChart (0 : Space (m+2)) : Space (m+3))+z.1 ≠ 0 ∧ ‖z.2‖ < 2}
public def jointStationaryCompact (m : ℕ) : Set (Space (m+3) × Space (m+2)) :=
  closedBall (gnomonicChart (0 : Space (m+2)) : Space (m+3)) (1/4) ×ˢ
    closedBall (0 : Space (m+2)) 1
theorem jointStationaryChart_contDiffAt (m : ℕ)
    {z : Space (m+3) × Space (m+2)} (hz : z ∈ jointStationaryRegion m) :
    ContDiffAt ℝ ∞ (jointStationaryChart m) z := by
  have hq := (quadraticSpherePoint_contDiffAt hz.2).comp z contDiffAt_snd
  have hr := (poleRotationFormula_contDiffAt (gnomonicChart (0 : Space (m+2)))
    z.1 (quadraticSpherePoint z.2) hz.1).comp z (contDiffAt_fst.prodMk hq)
  exact hr
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryExtensionBump {n : ℕ} (c : Space n) : ContDiffBump c where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
public noncomputable def stationarySafePoint {n : ℕ} (c x : Space n) : Space n :=
  c+(stationaryExtensionBump c x) • (x-c)
theorem stationarySafePoint_contDiff {n : ℕ} (c : Space n) :
    ContDiff ℝ ∞ (stationarySafePoint c) :=
  contDiff_const.add ((stationaryExtensionBump c).contDiff.smul
    (contDiff_id.sub contDiff_const))
theorem stationarySafePoint_bound {n : ℕ} (c x : Space n) :
    ‖stationarySafePoint c x-c‖ ≤ 1 := by
  by_cases hb : stationaryExtensionBump c x = 0
  · simp only [stationarySafePoint,hb,zero_smul,add_zero,sub_self,norm_zero]
    norm_num
  · have hx : ‖x-c‖ < 1 := by
      have hs : x ∈ Function.support (stationaryExtensionBump c) := hb
      rw [(stationaryExtensionBump c).support_eq] at hs
      simpa only [stationaryExtensionBump,mem_ball,dist_eq_norm] using hs
    simp only [stationarySafePoint,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (stationaryExtensionBump c).nonneg]
    calc
      _ ≤ 1*‖x-c‖ := mul_le_mul_of_nonneg_right (stationaryExtensionBump c).le_one (norm_nonneg _)
      _ ≤ 1 := by simpa using hx.le
theorem stationarySafePoint_nonantipodal (m : ℕ) (e : Space (m+3)) :
    (gnomonicChart (0 : Space (m+2)) : Space (m+3))+
      stationarySafePoint (gnomonicChart (0 : Space (m+2))) e ≠ 0 := by
  intro he
  have hbound := stationarySafePoint_bound
    (gnomonicChart (0 : Space (m+2)) : Space (m+3)) e
  have hv : stationarySafePoint (gnomonicChart (0 : Space (m+2))) e =
      -(gnomonicChart (0 : Space (m+2)) : Space (m+3)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using he
  rw [hv,norm_sub_rev,sub_neg_eq_add,← two_smul ℝ,norm_smul,sphere_norm] at hbound
  norm_num at hbound
public noncomputable def safeStationaryChart (m : ℕ)
    (z : Space (m+3) × Space (m+2)) : Space (m+3) :=
  jointStationaryChart m
    (stationarySafePoint (gnomonicChart (0 : Space (m+2))) z.1,
      stationarySafePoint 0 z.2)
theorem safeStationaryChart_contDiff (m : ℕ) : ContDiff ℝ ∞ (safeStationaryChart m) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let g : Space (m+3) × Space (m+2) → Space (m+3) × Space (m+2) := fun q =>
    (stationarySafePoint (gnomonicChart (0 : Space (m+2))) q.1,stationarySafePoint 0 q.2)
  have hg : ContDiff ℝ ∞ g :=
    ((stationarySafePoint_contDiff _).comp contDiff_fst).prodMk
      ((stationarySafePoint_contDiff _).comp contDiff_snd)
  have hu : ‖stationarySafePoint (0 : Space (m+2)) z.2‖ < 2 := by
    have h := stationarySafePoint_bound (0 : Space (m+2)) z.2
    rw [sub_zero] at h
    linarith
  have hz : g z ∈ jointStationaryRegion m :=
    ⟨stationarySafePoint_nonantipodal m z.1,hu⟩
  change ContDiffAt ℝ ∞ (jointStationaryChart m ∘ g) z
  exact (jointStationaryChart_contDiffAt m hz).comp z hg.contDiffAt
public noncomputable def safeStationaryDensity (m : ℕ) (u : Space (m+2)) : ℂ :=
  quadraticChartDensity m (stationarySafePoint 0 u)
theorem safeStationaryDensity_contDiff (m : ℕ) :
    ContDiff ℝ ∞ (safeStationaryDensity m) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hu : ‖stationarySafePoint (0 : Space (m+2)) u‖ < 2 := by
    have h := stationarySafePoint_bound (0 : Space (m+2)) u
    rw [sub_zero] at h
    linarith
  exact (quadraticChartDensity_contDiffAt m hu).comp u
    (stationarySafePoint_contDiff _).contDiffAt
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def localInverseAmplitude (m : ℕ) (B : Space (m+3) → ℂ) :
    ℕ → Space (m+3) → ℂ
  | 0 => fun x => (sphereStationaryConstant (m+2))⁻¹ * (stationaryPatchMask m x : ℂ) * B x
  | j+1 => fun x => -(sphereStationaryConstant (m+2))⁻¹ *
      ∑ h ∈ Finset.range (j+1),
        maskedStationaryCoefficient m (h+1) (localInverseAmplitude m B (j-h)) x
termination_by j => j
decreasing_by omega
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {X Y : Type*}
namespace SmoothSeparation
public noncomputable def stationaryJetMultiplier (m j : ℕ) (e : Space (m+3)) : ℂ :=
  (stationaryPatchMask m e : ℂ)*
    (sphereStationaryConstant (m+2)/((2*Complex.I)^j*(j.factorial : ℂ)))
theorem stationaryJetMultiplier_contDiff (m j : ℕ) :
    ContDiff ℝ ∞ (stationaryJetMultiplier m j) := by
  exact (Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)).mul contDiff_const
public noncomputable def stationaryJointDensity (m : ℕ) (z : Space (m+3) × Space (m+2)) : ℂ :=
  safeStationaryDensity m z.2
theorem stationaryJointDensity_contDiff (m : ℕ) :
    ContDiff ℝ ∞ (stationaryJointDensity m) :=
  (safeStationaryDensity_contDiff m).comp contDiff_snd
end SmoothSeparation
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def normalizedEndpoint {d : ℕ} (a : ℝ)
    (b : Space d → Sphere d → ℂ) (x : Space d) (w : Sphere d) : ℂ :=
  (a⁻¹ : ℝ)*b x w
theorem ChartSymbolControl.conj {n K : ℕ}
    {b : Space (n+2) → Sphere (n+2) → ℂ} {B D : ℝ}
    (h : ChartSymbolControl K b B D) :
    ChartSymbolControl K (fun x w => star (b x w)) B D := by
  refine ⟨continuous_star.measurable.comp h.measurable,?_,?_,?_⟩
  · intro x w
    simpa only [norm_star] using h.bound x w
  · intro x e y
    exact Complex.conjCLE.contDiff.comp (h.smooth x e y)
  · intro e k hk x y hy u hu
    have hn := Complex.conjLIE.norm_iteratedFDeriv_comp_left
      (rotatedChartAmplitude e (b x) y) u k
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hn
    exact hn.le.trans (h.derivative e k hk x y hy u hu)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def spatialSharedAmplitude {d : ℕ} (c : Space d → ℂ)
    (U V : Space d × (ℝ × Sphere d) → ℂ) (r : ℝ) : ℂ :=
  ∫ w : Sphere d, (∫ ξ : Space d, c ξ*(U (ξ,(r,w))*star (V (ξ,(r,w)))))
    ∂sphereMeasure d
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
public noncomputable def spatialEndpointFamily (μ : Measure (Space d)) (M s : ℝ)
    (b : Space d → Sphere d → ℂ) (p : Space d × (ℝ × Sphere d)) : ℂ :=
  endpointTransform μ M (fun x w => spatialFourierPhase s p.1 x*b x w) p.2.1 p.2.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def AngularAdmissible {n : ℕ} (k : ℕ) (D : ℝ)
    (Good : Set (Space (n+2) × Sphere (n+2)))
    (b : Space (n+2) → Sphere (n+2) → ℂ) : Prop :=
  ChartSymbolControl k b 1 D ∧ ∀ x w, b x w ≠ 0 → (x,w) ∈ Good
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def descriptorJetBound (d K : ℕ) : ℝ :=
  (normalizedDescriptorJet_order_bound d K).choose
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public structure MaskJetIndex (d : ℕ) where
  order : ℕ
  vectors : Fin order → Space d
  norm_vectors : ∀ i, ‖vectors i‖ ≤ 1
namespace MaskJetIndex
public noncomputable def zero (d : ℕ) : MaskJetIndex d :=
  ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩
public noncomputable def prepend {d : ℕ} (j : MaskJetIndex d) (v : Space d) (hv : ‖v‖ ≤ 1) :
    MaskJetIndex d :=
  ⟨j.order+1,Fin.cons v j.vectors,by intro i; refine Fin.cases hv (fun i => ?_) i; exact j.norm_vectors i⟩
public noncomputable def value {d : ℕ} (j : MaskJetIndex d) (B : Space d → ℂ) (z : Space d) : ℂ :=
  iteratedFDeriv ℝ j.order B z j.vectors
@[simp] theorem zero_value (d : ℕ) (B : Space d → ℂ) (z : Space d) :
    (zero d).value B z = B z := rfl
theorem value_contDiff {d : ℕ} (j : MaskJetIndex d) {B : Space d → ℂ}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (j.value B) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j.order => Space d) ℂ j.vectors).contDiff.comp
    (hB.iteratedFDeriv_right (by first | simp | exact WithTop.coe_le_coe.mpr le_top | exact le_top))
end MaskJetIndex
public structure MaskJetTerm (ι : Type*) (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  coefficient : E → ℂ
  point : E → Space d
  jet : ι → MaskJetIndex d
  coefficient_smooth : ContDiff ℝ ∞ coefficient
  point_smooth : ContDiff ℝ ∞ point
namespace MaskJetTerm
variable {ι X E H : Type*} {d : ℕ}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public noncomputable def value (T : MaskJetTerm ι d E) (B : ι → X → Space d → ℂ)
    (x : X) (z : E) : ℂ :=
  T.coefficient z * ∏ i, (T.jet i).value (B i x) (T.point z)
public def order (T : MaskJetTerm ι d E) : ℕ := ∑ i, (T.jet i).order
public noncomputable def mulFixed (T : MaskJetTerm ι d E) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    MaskJetTerm ι d E :=
  ⟨fun z => c z*T.coefficient z,T.point,T.jet,hc.mul T.coefficient_smooth,T.point_smooth⟩
@[simp] theorem mulFixed_value (T : MaskJetTerm ι d E) (c : E → ℂ) (hc : ContDiff ℝ ∞ c)
    (B : ι → X → Space d → ℂ) (x : X) (z : E) :
    (T.mulFixed c hc).value B x z = c z*T.value B x z := by
  simp only [value,mulFixed,mul_assoc]
public noncomputable def pullback (T : MaskJetTerm ι d E) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    MaskJetTerm ι d H :=
  ⟨T.coefficient ∘ g,T.point ∘ g,T.jet,T.coefficient_smooth.comp hg,T.point_smooth.comp hg⟩
@[simp] theorem pullback_value (T : MaskJetTerm ι d E) (g : H → E) (hg : ContDiff ℝ ∞ g)
    (B : ι → X → Space d → ℂ) (x : X) (z : H) :
    (T.pullback g hg).value B x z = T.value B x (g z) := rfl
public noncomputable def derivativeTerm [DecidableEq ι] (T : MaskJetTerm ι d E)
    (v : E) : Unit ⊕ (ι × Fin d) → MaskJetTerm ι d E
  | .inl _ =>
    ⟨fun z => fderiv ℝ T.coefficient z v,T.point,T.jet,
      (T.coefficient_smooth.fderiv_right (by simp)).clm_apply contDiff_const,T.point_smooth⟩
  | .inr (i,j) =>
    ⟨fun z => T.coefficient z*((fderiv ℝ T.point z v) j : ℂ),T.point,
      Function.update T.jet i ((T.jet i).prepend ((EuclideanSpace.basisFun (Fin d) ℝ) j)
        (by simp)),
      T.coefficient_smooth.mul (Complex.ofRealCLM.contDiff.comp
        ((PiLp.proj 2 (fun _ : Fin d => ℝ) j).contDiff.comp
          ((T.point_smooth.fderiv_right (by simp)).clm_apply contDiff_const))),T.point_smooth⟩
end MaskJetTerm
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public structure DescriptorJetSymbol (n K L : ℕ) (F : Finset PolicyDescriptor) (D : ℝ) where
  jet : PolicyDescriptor → MaskJetIndex (n+2)
  order_le : (∑ b ∈ F, (jet b).order) ≤ K
  angular : Space (n+2) → ℂ
  angular_smooth : ContDiff ℝ ∞ angular
  angular_derivative : ∀ t ≤ L, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ t angular w‖ ≤ D^t
  angular_control : ChartSymbolControl L
    (fun (_ : Space (n+2)) (w : Sphere (n+2)) => angular w) 1 D
  spatial : Space (n+2) → ℂ
  spatial_measurable : Measurable spatial
  spatial_bound : ∀ x, ‖spatial x‖ ≤ 1
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def restrict (f : DescriptorJetSymbol n K L F D)
    (G : Finset PolicyDescriptor) (hG : G ⊆ F) : DescriptorJetSymbol n K L G D where
  jet := f.jet
  order_le := (Finset.sum_le_sum_of_subset hG).trans f.order_le
  angular := f.angular
  angular_smooth := f.angular_smooth
  angular_derivative := f.angular_derivative
  angular_control := f.angular_control
  spatial := f.spatial
  spatial_measurable := f.spatial_measurable
  spatial_bound := f.spatial_bound
public noncomputable def multiplier (f : DescriptorJetSymbol n K L F D) (A : ℝ)
    (x : Space (n+2)) (w : Sphere (n+2)) : ℂ :=
  f.spatial x*(A⁻¹ : ℝ)*f.angular w
public noncomputable def value (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (n+2))) (A : ℝ)
    (x : Space (n+2)) (w : Sphere (n+2)) : ℂ :=
  descriptorJetProduct Q ρ m N σ J i F id S
    (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) x w *
      f.multiplier A x w
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
open scoped ContDiff
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def spatialMultiplier (f : DescriptorJetSymbol n K L F D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    DescriptorJetSymbol n K L F D where
  jet := f.jet
  order_le := f.order_le
  angular := f.angular
  angular_smooth := f.angular_smooth
  angular_derivative := f.angular_derivative
  angular_control := f.angular_control
  spatial := fun x => c x*f.spatial x
  spatial_measurable := hc.mul f.spatial_measurable
  spatial_bound := by
    intro x
    rw [norm_mul]
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul (hcb x) (f.spatial_bound x) (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
public noncomputable def base (F : Finset PolicyDescriptor) (K L : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (c : Space (n+2) → ℂ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    DescriptorJetSymbol n K L F D where
  jet := fun _ => MaskJetIndex.zero (n+2)
  order_le := by simp [MaskJetIndex.zero]
  angular := fun _ => 1
  angular_smooth := contDiff_const
  angular_derivative := by
    intro t _ w
    cases t with
    | zero => simp
    | succ t => simpa only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero] using pow_nonneg hD (t+1)
  angular_control := by
    refine ⟨measurable_const,?_,?_,?_⟩
    · intro x w; simp
    · intro x e y; exact contDiff_const
    · intro e t _ x y _ u _
      cases t with
      | zero => simp [rotatedChartAmplitude,chartAmplitude]
      | succ t =>
        change ‖iteratedDeriv (t+1) (fun _ : ℝ => (1:ℂ)) u‖ ≤ 1*D^(t+1)
        simpa [iteratedDeriv_const] using pow_nonneg hD (t+1)
  spatial := c
  spatial_measurable := hc
  spatial_bound := hcb
public noncomputable def conj (f : DescriptorJetSymbol n K L F D) : DescriptorJetSymbol n K L F D where
  jet := f.jet
  order_le := f.order_le
  angular := fun z => star (f.angular z)
  angular_smooth := Complex.conjCLE.contDiff.comp f.angular_smooth
  angular_derivative := by
    intro t ht w
    have he := Complex.conjLIE.norm_iteratedFDeriv_comp_left f.angular (w : Space (n+2)) t
    exact he.le.trans (f.angular_derivative t ht w)
  angular_control := f.angular_control.conj
  spatial := fun x => star (f.spatial x)
  spatial_measurable := continuous_star.measurable.comp f.spatial_measurable
  spatial_bound := fun x => (norm_star _).le.trans (f.spatial_bound x)
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def offPoleLocalizedAmbient {d : ℕ} (e : Sphere d) (B : Space d → ℂ)
    (x : Space d) : ℂ := (offPoleCutoff e x : ℂ)*B x
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def antipodalConjugate {d : ℕ} (B : Space d → ℂ) (x : Space d) : ℂ :=
  star (B (-x))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def directStationarySum (m J : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) : ℂ :=
  ∑ j ∈ Finset.range J, ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*actualStationaryCoefficient m j B e
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def stationarySphereApprox (m J : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) : ℂ :=
  ((Λ^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
    (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ B e+
      star (Complex.exp (Complex.I*(Λ : ℂ))*directStationarySum m J Λ (antipodalConjugate B) e))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
public noncomputable def ambient (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x z : Space (n+2)) : ℂ :=
  f.spatial x*(A⁻¹:ℝ)*
    ((∏ b ∈ F, normalizedAmbientDescriptorJet Q ρ m N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z : ℝ)*f.angular z)
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def inverseSphereSum (m J : ℕ) (Λ : ℝ) (B : Space (m+3) → ℂ)
    (e : Sphere (m+3)) : ℂ :=
  ∑ j ∈ Finset.range (J+1), ((Λ^(-(j : ℝ)) : ℝ) : ℂ)*
    sphereOscillation Λ e (fun w => localInverseAmplitude m B j w)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ContDiff
public noncomputable def displacementDirection {d : ℕ} (z : Space d) (hz : z ≠ 0) : Sphere d :=
  ⟨normalize z,by rw [mem_sphere,dist_zero_right,norm_normalize hz]⟩
public noncomputable def inverseDisplacementSum (m J : ℕ) (r : ℝ) (z : Space (m+3))
    (B : Space (m+3) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J+1), (((r*‖z‖)^(-(j : ℝ)) : ℝ) : ℂ)*
    ∫ w : Sphere (m+3), Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space (m+3)) z : ℂ))*
      localInverseAmplitude m B j w ∂sphereMeasure (m+3)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff Topology
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {Dq : ℝ}
public noncomputable def pairAmbient (f : DescriptorJetSymbol n K L F Dq)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x y z : Space (n+2)) : ℂ :=
  f.ambient Q ρ m N σ J i S A x z * star (f.ambient Q ρ m N σ J i S A y z)
end DescriptorJetSymbol
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open PlanarFalconer (PolicyDescriptor)
public noncomputable def validDescriptors (N : ℕ) : Finset PolicyDescriptor :=
  (((Finset.range (N+1) ×ˢ Finset.range (N+1)).image (fun p => PolicyDescriptor.parallel p.1 p.2)) ∪
    ((Finset.range (N+1) ×ˢ Finset.range (N+1)).image (fun p => PolicyDescriptor.projection p.1 p.2))).filter
      (descriptorValid N)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
variable {d : ℕ}
public noncomputable def descriptorTestBad (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (b : PolicyDescriptor) (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  G ∩ {z | (z.1,normalizeToSphere w₀ (z.2-z.1)) ∉ descriptorEndpointGood Q ρ profile N σ J 0 b}
namespace Regularization
end Regularization
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
variable {d : ℕ}
public noncomputable def allDescriptorTestBad (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J : ℕ)
    (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  ⋃ b ∈ validDescriptors N, descriptorTestBad w₀ Q ρ profile N σ J b G
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def HasBorelProductPartition {d : ℕ} (S : Set (Space d × Space d)) (K : ℝ) : Prop :=
  ∃ n : ℕ, (n:ℝ) ≤ K ∧ ∃ A B : Fin n → Set (Space d),
    (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
    (Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) ∧
    S = ⋃ i, A i ×ˢ B i
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def regularizationTestBad (w₀ : Sphere d) (Q : DyadicCube d)
    (μ : Measure (Space d)) (N B : ℕ) (t : ℝ≥0∞) (σ : ℝ) (J : ℕ)
    (p : List ℕ → CellPath d) (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  ⋃ T ∈ regularizationIndex Q μ N B t,
    (regularizationSet Q μ N B T ×ˢ univ) ∩
      allDescriptorTestBad w₀ Q (sourceClass Q μ N B (p T))
        (fun u => sourceUnitProfile Q μ N B (p T) (u/N)) N σ J G
end Falconer.Regularization
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def cellDistance (μ ν : Measure (Space d)) (P Q : DyadicCube d) : Measure ℝ :=
  Measure.map (fun z : Space d × Space d => dist z.1 z.2)
    ((μ.restrict P.carrier).prod (ν.restrict Q.carrier))
public instance cellDistance_finite (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P Q : DyadicCube d) : IsFiniteMeasure (cellDistance μ ν P Q) := by
  unfold cellDistance
  infer_instance
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
public noncomputable def testedCellPair (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) : Measure (Space d × Space d) :=
  ((μ.restrict P.carrier).prod (ν.restrict Q.carrier)).restrict G
public noncomputable def testedCellDistance (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (G : Set (Space d × Space d)) : Measure ℝ :=
  (testedCellPair μ ν P Q G).map (fun z => dist z.1 z.2)
public instance testedCellPair_finite (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (G : Set (Space d × Space d)) : IsFiniteMeasure (testedCellPair μ ν P Q G) := by
  unfold testedCellPair
  infer_instance
public instance testedCellDistance_finite (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (P Q : DyadicCube d)
    (G : Set (Space d × Space d)) : IsFiniteMeasure (testedCellDistance μ ν P Q G) := by
  unfold testedCellDistance
  infer_instance
public noncomputable def retainedCellPairs (μ ν : Measure (Space d))
    (P Q : DyadicCube d) (n : ℕ) (G : Set (Space d × Space d)) :
    Finset (List (Fin d → Bool) × List (Fin d → Bool)) :=
  (P.occupiedPaths μ n ×ˢ Q.occupiedPaths ν n).filter fun c =>
    ∃ x ∈ (P.descendant c.1).carrier, ∃ y ∈ (Q.descendant c.2).carrier, (x,y) ∈ G
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem dyadic_side_mono {a p : ℕ} (h : a ≤ p) :
    1/(2:ℝ)^p ≤ 1/(2:ℝ)^a :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
variable {d : ℕ}
public noncomputable def policyTestPairs (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) : Set (Space d × Space d) :=
  descriptorPairTests w₀ Q ρ m N σ J i (PlanarFalconer.policyDescriptorList A N q a t)
public noncomputable def positiveCollisionCount (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (A : ℕ → ℝ)
    (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool)) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(t-a)*((2:ℝ)^N)^(4*m a)) *
    ((testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
        (policyTestPairs w₀ Q ρ m A N σ J i q a t)).prod
      (testedCellDistance ρ ρ (Q.descendant X) (Q.descendant Y)
        (policyTestPairs w₀ Q ρ m A N σ J i q a t)))
      {z : ℝ × ℝ | |z.1-z.2| ≤ (100*((d:ℝ)+1))/(2:ℝ)^t}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory Set Filter
open scoped Topology ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
public noncomputable def filteredPushforward (f : X → Y) (ρ : Measure X) (G : Set X) : Measure Y :=
  Measure.map f (ρ.restrict G)
public instance filteredPushforward_finite (f : X → Y) (ρ : Measure X) [IsFiniteMeasure ρ]
    (G : Set X) : IsFiniteMeasure (filteredPushforward f ρ G) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map f (ρ.restrict G)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable abbrev angularProductMeasure (d : ℕ) (v : ℝ) (Ψ : ℝ → ℝ) :=
  (PlanarFalconer.sourceAngularShellMeasure v Ψ).prod
    ((sphereMeasure d).prod (sphereMeasure d))
public noncomputable def dyadicPairTransform {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (M₁ M₂ : ℝ)
    (b c : Space d → Sphere d → ℂ)
    (p : List (Fin d → Bool) × List (Fin d → Bool))
    (z : ℝ × (Sphere d × Sphere d)) : ℂ :=
  endpointTransform (μ.restrict (Q₁.descendant p.1).carrier) M₁ b z.1 z.2.1 *
    endpointTransform (ν.restrict (Q₂.descendant p.2).carrier) M₂ c z.1 z.2.2
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
public def nearDyadicEdge {d : ℕ} (Q₁ Q₂ : DyadicCube d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) : Prop :=
  ‖(Q₁.descendant col.1).center-(Q₁.descendant row.1).center‖ ≤ τ ∧
  ‖(Q₂.descendant col.2).center-(Q₂.descendant row.2).center‖ ≤ τ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
public noncomputable def profileModelMass (m : ℝ → ℝ) (N a : ℕ) : ℝ :=
  ((2:ℝ)^N)^(-m ((a:ℝ)/N))
public noncomputable def profileNearEnergy (Q₁ Q₂ : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N a p : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    (b c : Space d → Sphere d → ℂ) : ℝ :=
  (profileModelMass m N p/profileModelMass m N a)^4 *
    (2:ℝ)^((d:ℝ)*(v-a)) *
    ‖∫ z, ∑ row ∈ Q₁.occupiedPaths ρ (p-a) ×ˢ Q₂.occupiedPaths ρ (p-a),
      ∑ col ∈ Q₁.occupiedPaths ρ (p-a) ×ˢ Q₂.occupiedPaths ρ (p-a),
        if nearDyadicEdge Q₁ Q₂ (10*((d:ℝ)+1)/(2:ℝ)^p) row col then
          dyadicPairTransform Q₁ Q₂ ρ ρ (profileModelMass m N p)
            (profileModelMass m N p) b c row z *
          star (dyadicPairTransform Q₁ Q₂ ρ ρ (profileModelMass m N p)
            (profileModelMass m N p) b c col z) else 0
      ∂angularProductMeasure d v Ψ‖
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def descriptorPairWeight (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (z : Space d × Space d) : ℝ :=
  (dist z.1 z.2*(2:ℝ)^a)^(-(((d:ℝ)-1)/2)) *
    descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.1 (normalizeToSphere w₀ (z.1-z.2)) *
    descriptorProduct Q ρ (fun u => m (u/N)) N σ J i B S z.2 (normalizeToSphere w₀ (z.1-z.2))
public noncomputable def maskedCellDistance (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (X Y : DyadicCube d) : Measure ℝ :=
  (((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).withDensity
    (fun z => ENNReal.ofReal ((profileModelMass m N a)⁻¹^2 *
      descriptorPairWeight w₀ Q ρ m N σ J i a B S z))).map
    (fun z => dist z.1 z.2)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def policyMaskedDistance {d : ℕ} (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ)
    (σ : ℝ) (J i q a t : ℕ)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (X Y : DyadicCube d) : Measure ℝ :=
  maskedCellDistance w₀ Q ρ m N σ J i a
    (PlanarFalconer.policyDescriptorList A N q a t) S X Y
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public def comparableLengthBand (d b : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  {z | (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < dist z.1.1 z.1.2 ∧
          dist z.1.1 z.1.2 ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ))) ∧
        (256*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)) < dist z.2.1 z.2.2 ∧
          dist z.2.1 z.2.2 ≤ 1024*((d:ℝ)+1)*(2:ℝ)^(-(b:ℝ)))}
public def comparableFarRegion (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  {z | max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤
          2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) ∧
        8*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) < max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ∧
        max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤ 2*dist z.1.1 z.1.2 ∧
        max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤ 2*dist z.2.1 z.2.2}
theorem descendant_common_band_scale {d a b : ℕ} (Q : DyadicCube d)
    (hQ : Q.side = 1) (X : List (Fin d → Bool)) (hX : X.length = a) (hab : a ≤ b) :
    (Q.descendant X).side/(2:ℝ)^(b-a) = (2:ℝ)^(-(b:ℝ)) := by
  rw [Q.descendant_side,hQ,hX,div_div,← pow_add,Nat.add_sub_of_le hab]
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def originalFourPointMeasure {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d)) : Measure ((Space d × Space d) × (Space d × Space d)) :=
  ((μ.restrict P.carrier).prod (μ.restrict P.carrier)).prod
    ((ν.restrict Q.carrier).prod (ν.restrict Q.carrier))
public noncomputable def fourPointChildMeasure {d : ℕ} (P Q : DyadicCube d)
    (μ ν : Measure (Space d))
    (u v : List (Fin d → Bool) × List (Fin d → Bool)) :
    Measure ((Space d × Space d) × (Space d × Space d)) :=
  ((μ.restrict (P.descendant u.1).carrier).prod (μ.restrict (P.descendant u.2).carrier)).prod
    ((ν.restrict (Q.descendant v.1).carrier).prod (ν.restrict (Q.descendant v.2).carrier))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public def farDisplacementRegion (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  {z | max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) ≤
      2*((d:ℝ)+1)*(2:ℝ)^(-(a:ℝ)) ∧
    8*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ)) < max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2)}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def normalizedStationaryCoefficient (m j : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) : ℂ :=
  ((Λ^j)⁻¹:ℝ)*actualStationaryCoefficient m j B e
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public noncomputable def stationaryPhase (t : ℝ) : ℂ := Complex.exp (Complex.I*(t : ℂ))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def signedStationaryCoefficient (m j : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (outgoing : Bool) : ℂ :=
  if outgoing then normalizedStationaryCoefficient m j Λ B e
  else star (normalizedStationaryCoefficient m j Λ (antipodalConjugate B) e)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public def stationarySign (outgoing : Bool) : ℝ := if outgoing then 1 else -1
public noncomputable def signedRadialCoefficient (m j k : ℕ) (Ψ : ℝ → ℝ)
    (B G : Space (m+3) → ℂ) (e f : Sphere (m+3))
    (R d₁ d₂ : ℝ) (ε η : Bool) (s : ℝ) : ℂ :=
  (((R*d₁)^(-((m+2:ℕ):ℝ)/2)*(R*d₂)^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*
    (signedStationaryCoefficient m j (R*d₁) B e ε*
      signedStationaryCoefficient m k (R*d₂) G f η)*
    PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)-(j:ℝ)-(k:ℝ)) s
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def singleSignedRadialCoefficient (m j : ℕ) (Ψ : ℝ → ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (Λ : ℝ) (ε : Bool) (s : ℝ) : ℂ :=
  ((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*signedStationaryCoefficient m j Λ B e ε *
    PlanarFalconer.radialStationaryProfile Ψ (-((m+2:ℕ):ℝ)/2-(j:ℝ)) s
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def stationaryPoleTerm (m j : ℕ) (Λ : ℝ)
    (B : Space (m+3) → ℂ) (e : Sphere (m+3)) (ε : Bool) : ℂ :=
  ((Λ^(-((m+2:ℕ):ℝ)/2):ℝ):ℂ)*stationaryPhase (stationarySign ε*Λ)*
    signedStationaryCoefficient m j Λ B e ε
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public noncomputable def jetStateOriginalKernel {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {Dq : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F Dq)
    (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (T : PolicyDescriptor → Finset (Sphere (m+3))) (Af Ag v : ℝ) (Ψ : ℝ → ℝ)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) : ℂ :=
  ∫ r : ℝ,
    sphereOscillation (r*dist z.1.1 z.1.2) (normalizeToSphere w₀ (z.1.1-z.1.2))
      (fun w => f.value Q ρ profile N σ J i T Af z.1.1 w *
        star (f.value Q ρ profile N σ J i T Af z.1.2 w)) *
    sphereOscillation (r*dist z.2.1 z.2.2) (normalizeToSphere w₀ (z.2.1-z.2.2))
      (fun w => g.value Q ρ profile N σ J i T Ag z.2.1 w *
        star (g.value Q ρ profile N σ J i T Ag z.2.2 w))
    ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
public def leftNoncomparableFar (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  farDisplacementRegion d a h ∩ {z | 2*dist z.2.1 z.2.2 < dist z.1.1 z.1.2}
public def rightNoncomparableFar (d a h : ℕ) :
    Set ((Space d × Space d) × (Space d × Space d)) :=
  farDisplacementRegion d a h ∩ {z | 2*dist z.1.1 z.1.2 < dist z.2.1 z.2.2}
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
end DescriptorJetSymbol
public noncomputable def jetStateStationaryKernel {m K L : ℕ}
    {F : Finset PolicyDescriptor} {Dq : ℝ}
    (f g : DescriptorJetSymbol (m+1) K L F Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3))) (A : ℝ)
    (M : ℕ) (R : ℝ) (Ψ : ℝ → ℝ)
    (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))) : ℂ :=
  R⁻¹ • ∫ r : ℝ, (Ψ (r/R):ℂ)*
    stationarySphereApprox m M (r*dist z.1.1 z.1.2)
      (f.pairAmbient Q ρ profile N σ J i S A z.1.1 z.1.2)
      (normalizeToSphere w₀ (z.1.1-z.1.2))*
    stationarySphereApprox m M (r*dist z.2.1 z.2.2)
      (g.pairAmbient Q ρ profile N σ J i S A z.2.1 z.2.2)
      (normalizeToSphere w₀ (z.2.1-z.2.2))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def farCellPartners {d : ℕ} (P : DyadicCube d) (ρ : Measure (Space d))
    (n : ℕ) : Finset (List (Fin d → Bool) × List (Fin d → Bool)) :=
  (P.occupiedPaths ρ n ×ˢ P.occupiedPaths ρ n).filter (fun z =>
    125*((d:ℝ)+1)*P.side/(2:ℝ)^n ≤ ‖(P.descendant z.2).center-(P.descendant z.1).center‖ ∧
    ‖(P.descendant z.2).center-(P.descendant z.1).center‖ ≤
      1100*((d:ℝ)+1)*P.side/(2:ℝ)^n)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def farCollisionMaximum {d : ℕ}
    (w₀ : Sphere d) (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q b t : ℕ)
    (X Y : List (Fin d → Bool)) (n : ℕ) : ℝ≥0∞ :=
  ((farCellPartners (Q.descendant X) ρ n) ×ˢ
    (farCellPartners (Q.descendant Y) ρ n)).sup fun z =>
      max (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (X++z.1.1) (X++z.1.2))
        (positiveCollisionCount w₀ Q ρ m A N σ J i q b t (Y++z.2.1) (Y++z.2.2))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def jetStateEnergy {n K L : ℕ} {D : ℝ}
    {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ)
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D) : ℝ :=
  independentAngularEnergy a v Ψ
    (fun z => endpointTransform μ M (f.value Q ρ m N σ J i S A) z.1 z.2)
    (fun z => endpointTransform ν P (g.value Q ρ m N σ J i S A) z.1 z.2)
public noncomputable def jetStateValues (n K L : ℕ) (D : ℝ) (F G : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {h | ∃ (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D),
    h = jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g}
public noncomputable def jetStateEnvelope (n K L : ℕ) (D : ℝ) (F G : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  sSup (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ)
public noncomputable def jetStateBound {n : ℕ} (K : ℕ) (A : ℝ)
    (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  (2:ℝ)^(((n+2:ℕ):ℝ)*(v-a))*
    (((descriptorJetBound (n+2) K)^K*A⁻¹*μ.real univ/M)^2*
      ((descriptorJetBound (n+2) K)^K*A⁻¹*ν.real univ/P)^2*
      (sphereMeasure (n+2)).real univ^2)*
    (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def dyadicCapIntegrand {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (M₁ M₂ : ℝ)
    (b c : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (z : ℝ × (Sphere d × Sphere d)) : ℂ :=
  (η z.2.1*θ z.2.2) • (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c row z *
    star (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c col z))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def capIncidence {d : ℕ} (ρ : Measure (Space d))
    (η : Sphere d → ℝ) (b : Space d → Sphere d → ℂ) : ℝ :=
  ∫ w, η w * (∫ x, ‖b x w‖^2 ∂ρ) ∂sphereMeasure d
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def retainedDyadicEdge {d : ℕ} (Q₁ Q₂ : DyadicCube d) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) : Prop :=
  ‖perpendicularPart w₁ ((Q₁.descendant col.1).center - (Q₁.descendant row.1).center)‖ ≤ τ ∧
  ‖perpendicularPart w₂ ((Q₂.descendant col.2).center - (Q₂.descendant row.2).center)‖ ≤ τ ∧
  |inner ℝ w₁ ((Q₁.descendant col.1).center - (Q₁.descendant row.1).center) +
    inner ℝ w₂ ((Q₂.descendant col.2).center - (Q₂.descendant row.2).center)| ≤ τ
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
public def DyadicParallelTest {d : ℕ} (Q : DyadicCube d)
    (A : Finset (List (Fin d → Bool))) (g : ℕ) (a : List (Fin d → Bool))
    (w : Space d) (W : ℝ) (C : ℕ) : Prop :=
  (A.filter (fun z => z.take g = a.take g ∧
    ‖(Q.descendant z).center - (Q.descendant a).center‖ ≤
      Real.sqrt d * (Q.side/(2 : ℝ)^g) ∧
    ‖perpendicularPart w ((Q.descendant z).center - (Q.descendant a).center)‖ ≤ W)).card ≤ C
public def DyadicCapWitnesses {d : ℕ} (Q : DyadicCube d)
    (A : Finset (List (Fin d → Bool))) (g : ℕ)
    (w₀ : Space d) (δ W : ℝ) (C : ℕ) : Prop :=
  ∀ a ∈ A, ∃ w : Space d, ‖w‖ = 1 ∧ ‖w-w₀‖ ≤ δ ∧ DyadicParallelTest Q A g a w W C
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open MeasureTheory
public noncomputable def DyadicCube.eligiblePaths {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) (η : Sphere d → ℝ)
    (b : Space d → Sphere d → ℂ) : Finset (List (Fin d → Bool)) :=
  (Q.occupiedPaths μ n).filter fun p =>
    0 < capIncidence (μ.restrict (Q.descendant p).carrier) η b
public def eligibleDyadicEdge {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (A B : Finset (List (Fin d → Bool))) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) : Prop :=
  row ∈ A ×ˢ B ∧ col ∈ A ×ˢ B ∧ retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
theorem uniform_graph_parallel_width (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a g p i : ℕ, a ≤ g → i ≤ J →
      ∀ δ : ℝ, 0 ≤ δ →
      δ ≤ ((2:ℝ)^a/(2:ℝ)^p)*((2:ℝ)^N)^(10*σ) →
      2*((1/(2:ℝ)^p)*((2:ℝ)^N)^(30*σ)) +
        2*δ*(Real.sqrt d*(1/(2:ℝ)^g)) ≤ angularTestWidth N σ J i p := by
  obtain ⟨N₀,h₀⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 470*σ) (2+2*Real.sqrt d)
  refine ⟨N₀,?_⟩
  intro N hN a g p i hag hi δ _hδ hδbound
  let R := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hscale : δ*(1/(2:ℝ)^g) ≤ (1/(2:ℝ)^p)*R^(10*σ) := by
    calc
      _ ≤ (((2:ℝ)^a/(2:ℝ)^p)*R^(10*σ))*(1/(2:ℝ)^g) :=
        mul_le_mul_of_nonneg_right hδbound (by positivity)
      _ ≤ (((2:ℝ)^a/(2:ℝ)^p)*R^(10*σ))*(1/(2:ℝ)^a) :=
        mul_le_mul_of_nonneg_left (dyadic_side_mono hag) (by positivity)
      _ = _ := by field_simp
  have hpowers : R^(10*σ) ≤ R^(30*σ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hcoefficient : (2+2*Real.sqrt d)*R^(30*σ) ≤ R^(500*σ) := by
    calc
      _ ≤ R^(470*σ)*R^(30*σ) :=
        mul_le_mul_of_nonneg_right (h₀ N hN) (by positivity)
      _ = _ := by rw [← Real.rpow_add hRpos]; congr 1; ring
  calc
    _ = 2*((1/(2:ℝ)^p)*R^(30*σ)) +
        (2*Real.sqrt d)*(δ*(1/(2:ℝ)^g)) := by ring
    _ ≤ 2*((1/(2:ℝ)^p)*R^(30*σ)) +
        (2*Real.sqrt d)*((1/(2:ℝ)^p)*R^(10*σ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale
        (by positivity : 0 ≤ 2*Real.sqrt d))
    _ ≤ 2*((1/(2:ℝ)^p)*R^(30*σ)) +
        (2*Real.sqrt d)*((1/(2:ℝ)^p)*R^(30*σ)) := by gcongr
    _ = ((2+2*Real.sqrt d)*R^(30*σ))/(2:ℝ)^p := by ring
    _ ≤ R^(500*σ)/(2:ℝ)^p :=
      div_le_div_of_nonneg_right hcoefficient (by positivity)
    _ ≤ _ := angularTestWidth_lower N σ hJ hi p
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
public noncomputable def twoProfileGraphContribution (Q₁ Q₂ : DyadicCube d)
    (ρ₁ ρ₂ : Measure (Space d)) (m₁ m₂ : ℝ → ℝ) (N a p : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    (b c : Space d → Sphere d → ℂ) (degree : ℕ) : ℝ :=
  ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
    ((2:ℝ)^((d:ℝ)*((p:ℝ)-a)) * degree *
      ∑ row ∈ Q₁.occupiedPaths ρ₁ (p-a) ×ˢ Q₂.occupiedPaths ρ₂ (p-a),
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform (ρ₁.restrict (Q₁.descendant row.1).carrier)
            (profileModelMass m₁ N p) b z.1 z.2)
          (fun z => endpointTransform (ρ₂.restrict (Q₂.descendant row.2).carrier)
            (profileModelMass m₂ N p) c z.1 z.2))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
public noncomputable def capGraphError (d m : ℕ) (A C W R T M₁ M₂ H B D v τ : ℝ) (K S : ℕ) : ℝ :=
  (K : ℝ)^2*(S : ℝ)^2 *
    (|(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
      (A*(4^m*H*B*B)*(B*B)*(sphereMeasure d).real univ) *
        (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
    |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
      ((B*B)*(B*B)*C*((sphereMeasure d).real univ)^2*R^(-T)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
public noncomputable def finiteEnvelopeMaximum {ι : Type*} (S : Finset ι) (F : ι → ℝ) : ℝ :=
  sSup (insert 0 (F '' (S : Set ι)))
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def childJetStateMaximum (n K L : ℕ) (D : ℝ) (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (X Y : List (Fin (n+2) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  finiteEnvelopeMaximum
    ((Q.descendant X).occupiedPaths ρ j ×ˢ (Q.descendant Y).occupiedPaths ρ j)
    (fun row => jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M a v Ψ)
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set
variable {d : ℕ}
public noncomputable def profileExcess (m : ℝ → ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  m ((j:ℝ)/N)-((d:ℝ)/2)*(j:ℝ)/N
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
public noncomputable def farMinimumLength (d h : ℕ) : ℝ :=
  4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ))
public structure JetStateFarData (m : ℕ) (B : ℝ) where
  Q : DyadicCube (m+3)
  unit : Q.side = 1
  ρ : Measure (Space (m+3))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  regular : Regularization.RegularizedProfileData Q ρ N s lam profile
  N_pos : 0 < N
  a : ℕ
  h : ℕ
  t : ℕ
  ah : a ≤ h
  ht : h+6 ≤ t
  tN : t ≤ N
  σ : ℝ
  J : ℕ
  i : ℕ
  q : ℕ
  policy : ℕ → ℝ
  X : List (Fin (m+3) → Bool)
  Y : List (Fin (m+3) → Bool)
  X_length : X.length = a
  Y_length : Y.length = a
  F : Finset PolicyDescriptor
  masks : PolicyDescriptor → Finset (Sphere (m+3))
  separated : ∀ b ∈ F, ∀ w ∈ masks b, ∀ z ∈ masks b, w ≠ z →
    descriptorMaskRadius N σ b/2 ≤ dist w z
  child_list : ∀ b ∈ Finset.Icc (a+9) (h+6),
    PlanarFalconer.policyDescriptorList policy N q b t ⊆ F
  Dq : ℝ
  Dmask : ℝ
  E : ℝ
  Z : ℝ
  Dq_nonneg : 0 ≤ Dq
  Dmask_one : 1 ≤ Dmask
  Z_pos : 0 < Z
  scale_one : 1 ≤ 2*(E+Dq)
  mask_scale : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask
  list_scale : (F.card:ℝ)*B*Dmask ≤ E
  κ : ℝ
  loss : ℝ
  loss_nonneg : 0 ≤ loss
  scale_upper : 2*(E+Dq) ≤ ((2:ℝ)^N)^2
  band_scale : (2*(E+Dq))^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ))
  large_scale : (2*(E+Dq))^2 ≤ (2:ℝ)^t*farMinimumLength (m+3) h
  large_frequency : ((2:ℝ)^N)^κ ≤ (2:ℝ)^t*farMinimumLength (m+3) h
  shell_one : 1 ≤ ((2:ℝ)^t/4)*farMinimumLength (m+3) h
  shell_scale : (2*(E+Dq))^2/(((2:ℝ)^t/4)*farMinimumLength (m+3) h) ≤ ((2:ℝ)^N)^(-κ)
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
public noncomputable def originalMeasure (D : JetStateFarData m B) :=
  originalFourPointMeasure (D.Q.descendant D.X) (D.Q.descendant D.Y) D.ρ D.ρ
public noncomputable def prefactor (D : JetStateFarData m B) : ℝ :=
  (2:ℝ)^(((m+3:ℕ):ℝ)*((D.t:ℝ)-D.a))*(profileModelMass D.profile D.N D.a)⁻¹^4
public noncomputable def kernel (D : JetStateFarData m B) {K L : ℕ}
    (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3)) (Ψ : ℝ → ℝ) :=
  jetStateOriginalKernel f g w₀ D.Q D.ρ (fun t => D.profile (t/D.N))
    D.N D.σ D.J D.i D.masks D.Z D.Z D.t Ψ
public noncomputable def stationaryKernel (D : JetStateFarData m B) {K L : ℕ}
    (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3))
    (J : ℕ) (Ψ : ℝ → ℝ) :=
  jetStateStationaryKernel f g w₀ D.Q D.ρ (fun t => D.profile (t/D.N))
    D.N D.σ D.J D.i D.masks D.Z J ((2:ℝ)^D.t) Ψ
public noncomputable def collisionTerm (D : JetStateFarData m B) (w₀ : Sphere (m+3))
    (C : ℝ) (b : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    ((2:ℝ)^D.N)^(-2*((D.profile ((b:ℝ)/D.N)-((m+3:ℕ):ℝ)/2*(b:ℝ)/D.N)-
      (D.profile ((D.a:ℝ)/D.N)-((m+3:ℕ):ℝ)/2*(D.a:ℝ)/D.N))+4*(((m+3:ℕ):ℝ)+1)*D.lam)) *
    (PlanarFalconer.binKernelConstant * farCollisionMaximum w₀ D.Q D.ρ
      (fun t => D.profile (t/D.N)) D.policy D.N D.σ D.J (D.i+1) D.q b D.t D.X D.Y (b-D.a))
end JetStateFarData
end Falconer
end OAI
end
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def descriptorDerivativeScale (N : ℕ) (σ : ℝ) (L : ℕ) : ℝ :=
  ((2:ℝ)^N)^σ * max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ))
theorem descriptorMaskRadius_inv_eq (N : ℕ) (σ : ℝ) (b : PlanarFalconer.PolicyDescriptor) :
    (descriptorMaskRadius N σ b)⁻¹ =
      8*max 1 ((2:ℝ)^(PlanarFalconer.descriptorLength b)*((2:ℝ)^N)^(-50*σ)) := by
  let t : ℝ := 1/(2:ℝ)^(PlanarFalconer.descriptorLength b)*((2:ℝ)^N)^(50*σ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hi : t⁻¹ = (2:ℝ)^(PlanarFalconer.descriptorLength b)*((2:ℝ)^N)^(-50*σ) := by
    rw [show -50*σ = -(50*σ) by ring,Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^N)]
    simp only [t,mul_inv_rev,one_div,inv_inv]
    ring
  change (min 1 t/8)⁻¹ = _
  rw [inv_div]
  by_cases h : t ≤ 1
  · rw [min_eq_right h,← hi,max_eq_right ((one_le_inv₀ ht).mpr h),div_eq_mul_inv]
  · rw [min_eq_left (le_of_not_ge h),← hi,max_eq_left ((inv_le_one₀ ht).mpr (le_of_not_ge h))]
    norm_num
theorem descriptorMaskRadius_inv_le (N : ℕ) (σ : ℝ)
    (b : PlanarFalconer.PolicyDescriptor) {L : ℕ} (hL : PlanarFalconer.descriptorLength b ≤ L) :
    (descriptorMaskRadius N σ b)⁻¹ ≤
      8*max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ)) := by
  rw [descriptorMaskRadius_inv_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hL) (by positivity))
end Falconer
end OAI
end

open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators ContDiff FourierTransform SchwartzMap ProbabilityTheory Pointwise ComplexConjugate
open OAI.Falconer OAI.PlanarFalconer OAI.Falconer.Regularization
public class FalcCut4 : Prop where
  t0 : ∀ {n k : ℕ} {D E : ℝ} {Good Good' : Set (OAI.Falconer.Space (n + (2 : ℕ)) × (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type))} {b : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ}, OAI.Falconer.AngularAdmissible k D Good b → (0 : ℝ) ≤ D → D ≤ E → Good ⊆ Good' → OAI.Falconer.AngularAdmissible k E Good' b
  t1 : ∀ {n K : ℕ} {b : OAI.Falconer.Space (n + (2 : ℕ)) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℂ} {B D a : ℝ}, OAI.Falconer.ChartSymbolControl K b B D → (0 : ℝ) < a → B ≤ a → (0 : ℝ) ≤ D → OAI.Falconer.ChartSymbolControl K (OAI.Falconer.normalizedEndpoint a b) (1 : ℝ) D
  t2 : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ) (x : OAI.Falconer.Space (n + (2 : ℕ))) (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), f.conj.value Q ρ m N σ J i S A x w = Star.star (f.value Q ρ m N σ J i S A x w)
  t3 : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (c : OAI.Falconer.Space (n + (2 : ℕ)) → ℂ) (hc : Measurable c) (hcb : ∀ (x : OAI.Falconer.Space (n + (2 : ℕ))), ‖c x‖ ≤ (1 : ℝ)) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ) (x : OAI.Falconer.Space (n + (2 : ℕ))) (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (f.spatialMultiplier c hc hcb).value Q ρ m N σ J i S A x w = c x * f.value Q ρ m N σ J i S A x w
  t4 : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) {A E : ℝ}, (0 : ℝ) < A → (0 : ℝ) ≤ D → (0 : ℝ) ≤ E → OAI.Falconer.ChartSymbolControl L (OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F id S (fun (b : OAI.PlanarFalconer.PolicyDescriptor) => (f.jet b).order) fun (b : OAI.PlanarFalconer.PolicyDescriptor) (x : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => (f.jet b).vectors) A E → OAI.Falconer.AngularAdmissible L (D + E) {z : OAI.Falconer.Space (n + (2 : ℕ)) × (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) | ∀ b ∈ F, z ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J (i + (1 : ℕ)) b} (f.value Q ρ m N σ J i S A)
  t5 : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ), Measurable (Function.uncurry (f.value Q ρ m N σ J i S A))
  t6 : ∀ {n K L : ℕ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} {D : ℝ} (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ (x : OAI.Falconer.Space (n + (2 : ℕ))) (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ‖f.value Q ρ m N σ J i S A x w‖ ≤ OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K * A⁻¹
  t7 : ∀ {d : ℕ} (P Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < P.side → Q.side = P.side → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * P.side ≤ ‖P.center - Q.center‖ → ∀ {x y : OAI.Falconer.Space d}, x ∈ P.carrier → y ∈ Q.carrier → (100 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * P.side ≤ ‖x - y‖
  t8 : ∀ {d : ℕ} {S : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)} {K L : ℝ}, OAI.Falconer.HasBorelProductPartition S K → K ≤ L → OAI.Falconer.HasBorelProductPartition S L
  t9 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (1 : ℝ) ≤ self.Dmask
  t10 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (0 : ℝ) ≤ self.Dq
  t11 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (0 : ℕ) < self.N
  t12 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), self.X.length = self.a
  t13 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), self.Y.length = self.a
  t14 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (0 : ℝ) < self.Z
  t15 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), self.a ≤ self.h
  t16 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), ((2 : ℝ) * (self.E + self.Dq)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ ((↑self.t : ℝ) - (↑(self.h + (6 : ℕ)) : ℝ))
  t17 : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B), (1 : ℝ) ≤ (2 : ℝ) ^ D.N
  t18 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), ∀ b ∈ Finset.Icc (self.a + (9 : ℕ)) (self.h + (6 : ℕ)), OAI.PlanarFalconer.policyDescriptorList self.policy self.N self.q b self.t ⊆ self.F
  t19 : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) {C C' : ℝ}, C ≤ C' → ∀ (b : ℕ), D.collisionTerm w₀ C b ≤ D.collisionTerm w₀ C' b
  t20 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), self.h + (6 : ℕ) ≤ self.t
  t21 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), ((2 : ℝ) ^ self.N) ^ self.κ ≤ (2 : ℝ) ^ self.t * OAI.Falconer.farMinimumLength (m + (3 : ℕ)) self.h
  t22 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), ((2 : ℝ) * (self.E + self.Dq)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ self.t * OAI.Falconer.farMinimumLength (m + (3 : ℕ)) self.h
  t23 : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B) {C : ℝ}, C ≤ B → (↑D.F.card : ℝ) * C * D.Dmask ≤ D.E
  t24 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (0 : ℝ) ≤ self.loss
  t25 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), ∀ b ∈ self.F, (OAI.Falconer.descriptorMaskRadius self.N self.σ b)⁻¹ ≤ self.Dmask
  t26 : ∀ {m : ℕ} {B : ℝ} (D : OAI.Falconer.JetStateFarData m B), (0 : ℝ) < OAI.Falconer.farMinimumLength (m + (3 : ℕ)) D.h
  t27 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), OAI.Falconer.Regularization.RegularizedProfileData self.Q self.ρ self.N self.s self.lam self.profile
  t28 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (1 : ℝ) ≤ (2 : ℝ) * (self.E + self.Dq)
  t29 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (2 : ℝ) * (self.E + self.Dq) ≤ ((2 : ℝ) ^ self.N) ^ (2 : ℕ)
  t30 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), ∀ b ∈ self.F, ∀ w ∈ self.masks b, ∀ z ∈ self.masks b, w ≠ z → OAI.Falconer.descriptorMaskRadius self.N self.σ b / (2 : ℝ) ≤ Dist.dist w z
  t31 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), (1 : ℝ) ≤ (2 : ℝ) ^ self.t / (4 : ℝ) * OAI.Falconer.farMinimumLength (m + (3 : ℕ)) self.h
  t32 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), ((2 : ℝ) * (self.E + self.Dq)) ^ (2 : ℕ) / ((2 : ℝ) ^ self.t / (4 : ℝ) * OAI.Falconer.farMinimumLength (m + (3 : ℕ)) self.h) ≤ ((2 : ℝ) ^ self.N) ^ (-self.κ)
  t33 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), self.t ≤ self.N
  t34 : ∀ {m : ℕ} {B : ℝ} (self : OAI.Falconer.JetStateFarData m B), self.Q.side = (1 : ℝ)
  t35 : ∀ (d : ℕ) (B : OAI.Falconer.Space d → ℂ) (z : OAI.Falconer.Space d), (OAI.Falconer.MaskJetIndex.zero d).value B z = B z
  t36 : ∀ {ι : Type 0} {E : Type 0} {d : ℕ} [inst : Fintype ι] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] [inst_3 : DecidableEq ι] (T : OAI.Falconer.MaskJetTerm ι d E) (v : E) (a : Unit ⊕ ι × Fin d), (T.derivativeTerm v a).order ≤ T.order + (1 : ℕ)
  t37 : ∀ {ι : Type 0} {X : Type 0} {E : Type 0} {d : ℕ} [inst : Fintype ι] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] [inst_3 : DecidableEq ι] (T : OAI.Falconer.MaskJetTerm ι d E) (B : ι → X → OAI.Falconer.Space d → ℂ), (∀ (i : ι) (x : X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B i x)) → ∀ (v : E) (x : X) (z : E), ∑ a : Unit ⊕ ι × Fin d, (T.derivativeTerm v a).value B x z = (fderiv ℝ (T.value B x) z : E → ℂ) v
  t38 : ∀ {ι : Type 0} {X : Type 0} {E : Type 0} {d : ℕ} [inst : Fintype ι] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] (T : OAI.Falconer.MaskJetTerm ι d E) (c : E → ℂ) (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c) (B : ι → X → OAI.Falconer.Space d → ℂ) (x : X) (z : E), (T.mulFixed c hc).value B x z = c z * T.value B x z
  t39 : ∀ {ι : Type 0} {X : Type 0} {E : Type 0} {d : ℕ} [inst : Fintype ι] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] (T : OAI.Falconer.MaskJetTerm ι d E) (B : ι → X → OAI.Falconer.Space d → ℂ), (∀ (i : ι) (x : X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (B i x)) → ∀ (x : X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (T.value B x)
  t40 : ∀ {d : ℕ} {Q : OAI.Falconer.DyadicCube d} {ρ : MeasureTheory.Measure (OAI.Falconer.Space d)} {N : ℕ} {s lam : ℝ} {m : ℝ → ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → ∀ {a : ℕ}, a ≤ N → ∀ (X : OAI.Falconer.Regularization.CellPath d), List.length X = a → ((ρ : Set (OAI.Falconer.Space d) → ENNReal) (Q.descendant X).carrier).toReal ≤ ((2 : ℝ) ^ N) ^ (((↑d : ℝ) + (1 : ℝ)) * lam - m ((↑a : ℝ) / (↑N : ℝ)))
  t41 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] (L : Finset (OAI.Falconer.Regularization.CellPath d)) (f : OAI.Falconer.Regularization.CellPath d → List ℕ) (T : List ℕ), (OAI.Falconer.Regularization.classMeasure Q μ L f T : Set (OAI.Falconer.Space d) → ENNReal) Set.univ ≠ (0 : ENNReal) → OAI.Falconer.Regularization.classMeasure Q μ L f T = (OAI.Falconer.Regularization.classMeasure Q μ L f T : Set (OAI.Falconer.Space d) → ENNReal) Set.univ • OAI.Falconer.Regularization.normalizedClass Q μ L f T
  t42 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] (N B : ℕ) (t : ENNReal) (σ : ℝ) (J : ℕ) (p : List ℕ → OAI.Falconer.Regularization.CellPath d), (∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, p T ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N) → (0 : ℝ) < Q.side → ∀ {G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)}, MeasurableSet G → MeasurableSet (OAI.Falconer.Regularization.regularizationTestBad w₀ Q μ N B t σ J p G)
  t43 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), (0 : ℝ) < Q.side → ∀ (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] {N : ℕ} {L : Finset (OAI.Falconer.Regularization.CellPath d)}, L ⊆ OAI.Falconer.cubePaths d N → ∀ (f : OAI.Falconer.Regularization.CellPath d → List ℕ), ∀ F ⊆ Finset.image f L, ∑ T ∈ F, (OAI.Falconer.Regularization.classMeasure Q μ L f T : Set (OAI.Falconer.Space d) → ENNReal) Set.univ ≤ (1 : ENNReal)
  t44 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) (N B : ℕ) (p : OAI.Falconer.Regularization.CellPath d) (T : List ℕ), OAI.Falconer.Regularization.regularizationLabel Q μ N B p = T → OAI.Falconer.Regularization.sourceClass Q μ N B p = OAI.Falconer.Regularization.normalizedClass Q μ (OAI.Falconer.Regularization.regularizationLeaves Q μ N) (OAI.Falconer.Regularization.regularizationLabel Q μ N B) T
  t45 : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] (B : ℕ), (0 : ℕ) < B → (↑B : ℝ) ≤ σ * (↑N : ℝ) → (2 : ℝ) ^ (N / B + (2 : ℕ)) ≤ ((2 : ℝ) ^ N) ^ σ → ∀ (t : ENNReal), (0 : ENNReal) < t → ∀ (p : List ℕ → OAI.Falconer.Regularization.CellPath d), (∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, p T ∈ OAI.Falconer.Regularization.regularizationLeaves Q μ N) → (∀ T ∈ OAI.Falconer.Regularization.regularizationIndex Q μ N B t, OAI.Falconer.Regularization.regularizationLabel Q μ N B (p T) = T) → ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)), MeasurableSet G → (∀ᵐ (x : OAI.Falconer.Space d) ∂μ, ∀ (u : OAI.Falconer.Space d) (r : ℝ), ((2 : ℝ) ^ N) ^ (-1 : ℝ) ≤ r → r ≤ (1 : ℝ) → (OAI.Falconer.originalRadialSphereLaw w₀ ν G x : Set (↑(OAI.Falconer.Sphere d) : Type) → ENNReal) {w : (↑(OAI.Falconer.Sphere d) : Type) | Dist.dist (↑w : OAI.Falconer.Space d) u < r} ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ σ * r ^ ((↑d : ℝ) / (2 : ℝ)))) → ∀ (J : ℕ), (μ.prod ν : Set (OAI.Falconer.Space d × OAI.Falconer.Space d) → ENNReal) (OAI.Falconer.Regularization.regularizationTestBad w₀ Q μ N B t σ J p G) ≤ (↑((2 : ℕ) * (N + (1 : ℕ)) ^ (2 : ℕ)) : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-σ))
  t46 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (f : X → Y), Measurable f → ∀ (ρ : MeasureTheory.Measure X) {G : ℕ → Set X}, Antitone G → Antitone fun (n : ℕ) => OAI.Falconer.filteredPushforward f ρ (G n)
  t47 : ∀ {d : ℕ} {ι : Type 0} (T : Finset ι) (A B : ι → Set (OAI.Falconer.Space d)), (∀ i ∈ T, MeasurableSet (A i) ∧ MeasurableSet (B i)) → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) → OAI.Falconer.HasBorelProductPartition (⋃ i ∈ T, A i ×ˢ B i) (↑T.card : ℝ)
  t48 : ∀ {d : ℕ} {A B : Set (OAI.Falconer.Space d)}, MeasurableSet A → MeasurableSet B → OAI.Falconer.HasBorelProductPartition (A ×ˢ B) (1 : ℝ)
  t49 : ∀ {n K L : ℕ} {D : ℝ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))), (0 : ℝ) < Q.side → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ {a p : ℕ}, a ≤ p → ∀ (X Y : List (Fin (n + (2 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ row ∈ (Q.descendant X).occupiedPaths ρ (p - a) ×ˢ (Q.descendant Y).occupiedPaths ρ (p - a), ∀ {M : ℝ}, (0 : ℝ) < M → ∀ (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (f g : OAI.Falconer.DescriptorJetSymbol n K L F D), OAI.Falconer.jetStateEnergy Q ρ m N σ J i S A (ρ.restrict ((Q.descendant X).descendant row.1).carrier) (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M (↑p : ℝ) v Ψ f g ≤ (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * OAI.Falconer.childJetStateMaximum n K L D ({b ∈ F | p < OAI.PlanarFalconer.descriptorAnchor b}) Q ρ m N σ J i S A X Y (p - a) M (↑p : ℝ) v Ψ
  t50 : ∀ (n K L : ℕ) (D : ℝ) (F : Finset OAI.PlanarFalconer.PolicyDescriptor) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (A : ℝ) (X Y : List (Fin (n + (2 : ℕ)) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ), (0 : ℝ) ≤ OAI.Falconer.childJetStateMaximum n K L D F Q ρ m N σ J i S A X Y j M a v Ψ
  t51 : ∀ {d a h : ℕ} {z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d}, z ∈ OAI.Falconer.comparableFarRegion d a h → (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.1.1 z.1.2 ∧ (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.2.1 z.2.2
  t52 : ∀ (d a h : ℕ), MeasurableSet (OAI.Falconer.comparableFarRegion d a h)
  t53 : ∀ (d b : ℕ), MeasurableSet (OAI.Falconer.comparableLengthBand d b)
  t54 : ∀ (N : ℕ) {σ : ℝ}, (0 : ℝ) ≤ σ → ∀ (L : ℕ), (1 : ℝ) ≤ OAI.Falconer.descriptorDerivativeScale N σ L
  t55 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) {a g p : ℕ}, a ≤ g → g ≤ p → ∀ (X P : List (Fin d → Bool)), X.length = a → P.length = p - a → ∀ {x : OAI.Falconer.Space d}, x ∈ ((Q.descendant X).descendant P).carrier → ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), (x, w) ∈ OAI.Falconer.descriptorEndpointGood Q ρ m N σ J i (OAI.PlanarFalconer.PolicyDescriptor.parallel g p) → OAI.Falconer.DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p - a)) (g - a) P (↑w : OAI.Falconer.Space d) (OAI.Falconer.angularTestWidth N σ J i p) ⌈((2 : ℝ) ^ N) ^ (OAI.PlanarFalconer.height (fun (n : ℕ) => m (↑n : ℝ) - (↑d : ℝ) / (2 : ℝ) * (↑n : ℝ) / (↑N : ℝ)) g p + (1000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * σ)⌉₊
  t56 : ∀ (d K : ℕ), (1 : ℝ) ≤ OAI.Falconer.descriptorJetBound d K
  t57 : ∀ (n K L : ℕ), ∃ (A : ℝ) (C : ℝ), (1 : ℝ) ≤ A ∧ (1 : ℝ) ≤ C ∧ ∀ {ι : Type 0} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset ι) (b : ι → OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (k : ι → ℕ) (v : (j : ι) → Fin (k j) → OAI.Falconer.Space (n + (2 : ℕ))), (∀ j ∈ F, ∀ w ∈ S (b j), ∀ z ∈ S (b j), w ≠ z → OAI.Falconer.descriptorMaskRadius N σ (b j) / (2 : ℝ) ≤ Dist.dist w z) → ∑ j ∈ F, k j ≤ K → (∀ j ∈ F, ∀ (t : Fin (k j)), ‖v j t‖ ≤ (1 : ℝ)) → ∀ (D E : ℝ), (1 : ℝ) ≤ D → (1 : ℝ) ≤ E → (∀ j ∈ F, (OAI.Falconer.descriptorMaskRadius N σ (b j))⁻¹ ≤ D) → (↑F.card : ℝ) * A * D ≤ E → OAI.Falconer.ChartSymbolControl L (OAI.Falconer.descriptorJetProduct Q ρ m N σ J i F b S k fun (j : ι) (x : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) => v j) (C * A ^ K) E
  t58 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), Measurable (OAI.Falconer.descriptorPairWeight w₀ Q ρ m N σ J i a B S)
  t59 : OAI.Falconer.PublishedGnomonicSurface → OAI.Falconer.PublishedQuadraticStationary → ∀ (m J : ℕ), ∃ (A : ℝ), (0 : ℝ) ≤ A ∧ ∀ (z : OAI.Falconer.Space (m + (3 : ℕ))), z ≠ (0 : OAI.Falconer.Space (m + (3 : ℕ))) → ‖NormedSpace.normalize z - (↑(OAI.Falconer.gnomonicChart (0 : OAI.Falconer.Space (m + (2 : ℕ)))) : OAI.Falconer.Space (m + (2 : ℕ) + (1 : ℕ)))‖ ≤ (1 / 8 : ℝ) → ∀ (B : OAI.Falconer.Space (m + (3 : ℕ)) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B → ∀ (C D : ℝ), (0 : ℝ) ≤ C → (1 : ℝ) ≤ D → (∀ j ≤ (2 : ℕ) * (J + (1 : ℕ)) + (m + (2 : ℕ)) + (1 : ℕ), ∀ (w : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), ‖iteratedFDeriv ℝ j B (↑w : OAI.Falconer.Space (m + (3 : ℕ)))‖ ≤ C * D ^ j) → ∀ (r : ℝ), (1 : ℝ) ≤ r * ‖z‖ → ‖(↑((r * ‖z‖) ^ ((↑(m + (2 : ℕ)) : ℝ) / (2 : ℝ))) : ℂ) * OAI.Falconer.inverseDisplacementSum m J r z B - Complex.exp (Complex.I * (↑(r * ‖z‖) : ℂ)) * B (NormedSpace.normalize z)‖ ≤ A * (r * ‖z‖) ^ (-(↑(J + (1 : ℕ)) : ℝ)) * C * D ^ ((2 : ℕ) * (J + (1 : ℕ)) + (m + (2 : ℕ)) + (1 : ℕ))
  t60 : ∀ (hpublished : PublishedGnomonicSurface) (n k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ),
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (ρ₁ ρ₂ : Measure (Space (n+2))) (N : ℕ) (s₁ s₂ lam : ℝ)
        (m₁ m₂ : ℝ → ℝ),
      Regularization.RegularizedProfileData Q₁ ρ₁ N s₁ lam m₁ →
      Regularization.RegularizedProfileData Q₂ ρ₂ N s₂ lam m₂ → 0 < N →
      ∀ (a p g₁ g₂ : ℕ) (σ : ℝ), a ≤ p → p ≤ N → 0 ≤ σ →
      a ≤ g₁ → g₁ ≤ p → (g₁:ℝ)-a ≤ 2*σ*N →
      a ≤ g₂ → g₂ ≤ p → (g₂:ℝ)-a ≤ 2*σ*N →
      ∀ (X Y : List (Fin (n+2) → Bool)), X.length = a → Y.length = a →
      ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*(Q₁.descendant X).side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*((Q₁.descendant X).side/(2:ℝ)^(p-a))+
        8*δ*(Real.sqrt (n+2 : ℕ)*(Q₁.descendant X).side) ≤ τ/4 →
      4*Real.pi*((2:ℝ)^N)^α ≤ (2:ℝ)^v*τ →
      4*τ*((2:ℝ)^(p-a)/(Q₁.descendant X).side) ≤
        (⌈4*((2:ℝ)^N)^(30*σ)⌉₊:ℝ) →
      ∀ {ι : Type 0} (K : Finset ι) (w : ι → Sphere (n+2))
        (η : ι → Sphere (n+2) → ℝ),
      (∀ j ∈ K, ChartCapControl k (η j) (w j : Space (n+2)) δ H) →
      (∀ j ∈ K, ∀ z, 0 ≤ η j z) → (∀ z, ∑ j ∈ K, η j z = 1) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl k b B D → ChartSymbolControl k c B D →
      ∀ (W₁ W₂ : ℝ),
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q₁.descendant X).side/(2:ℝ)^(g₁-a))) ≤ W₁ →
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q₂.descendant Y).side/(2:ℝ)^(g₂-a))) ≤ W₂ →
      (∀ q ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a),
        ∀ᵐ x ∂ρ₁.restrict ((Q₁.descendant X).descendant q).carrier,
        ∀ z : Sphere (n+2), b x z ≠ 0 →
          DyadicParallelTest (Q₁.descendant X) ((Q₁.descendant X).occupiedPaths ρ₁ (p-a))
            (g₁-a) q z W₁
            ⌈((2:ℝ)^N)^(OAI.PlanarFalconer.height
              (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₁ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      (∀ q ∈ (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        ∀ᵐ x ∂ρ₂.restrict ((Q₂.descendant Y).descendant q).carrier,
        ∀ z : Sphere (n+2), c x z ≠ 0 →
          DyadicParallelTest (Q₂.descendant Y) ((Q₂.descendant Y).occupiedPaths ρ₂ (p-a))
            (g₂-a) q z W₂
            ⌈((2:ℝ)^N)^(OAI.PlanarFalconer.height
              (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₂ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      ∀ [IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      ∀ E : ℝ, 0 ≤ E →
      (∀ row ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
          (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform
            (ρ₁.restrict ((Q₁.descendant X).descendant row.1).carrier)
            (profileModelMass m₁ N p) b z.1 z.2)
          (fun z => endpointTransform
            (ρ₂.restrict ((Q₂.descendant Y).descendant row.2).carrier)
            (profileModelMass m₂ N p) c z.1 z.2) ≤ E) →
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform (ρ₁.restrict (Q₁.descendant X).carrier)
          (profileModelMass m₁ N a) b z.1 z.2)
        (fun z => endpointTransform (ρ₂.restrict (Q₂.descendant Y).carrier)
          (profileModelMass m₂ N a) c z.1 z.2) ≤
      2*11^(n+2)*((2:ℝ)^N)^(
        -((m₁ ((p:ℝ)/N)-((n+2:ℕ):ℝ)/2*p/N)-
          (m₁ ((a:ℝ)/N)-((n+2:ℕ):ℝ)/2*a/N))-
        ((m₂ ((p:ℝ)/N)-((n+2:ℕ):ℝ)/2*p/N)-
          (m₂ ((a:ℝ)/N)-((n+2:ℕ):ℝ)/2*a/N))+
        (min (OAI.PlanarFalconer.height (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)
          (OAI.PlanarFalconer.height (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)+
        (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*σ)+4*(((n+2:ℕ):ℝ)+1)*lam)*E +
      (2:ℝ)^(((n+2:ℕ):ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        capGraphError (n+2) k A C W ((2:ℝ)^N) T
          (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K.card
          ((Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
            (Q₂.descendant Y).occupiedPaths ρ₂ (p-a)).card
  t61 : ∀ (n m : ℕ), ∃ (H : ℝ), (0 : ℝ) ≤ H ∧ ∀ (δ : ℝ), (0 : ℝ) < δ → δ ≤ (1 : ℝ) → ∃ (S : Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)) (η : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type) → ℝ), (↑S.card : ℝ) ≤ ((4 : ℝ) / δ + (1 : ℝ)) ^ (n + (2 : ℕ)) ∧ (∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), ∑ c ∈ S, η c w = (1 : ℝ)) ∧ (∀ c ∈ S, ∀ (w : (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (0 : ℝ) ≤ η c w) ∧ ∀ c ∈ S, OAI.Falconer.ChartCapControl m (η c) (↑c : OAI.Falconer.Space (n + (2 : ℕ))) δ H
  t62 : ∀ (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4),
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (F : Finset PolicyDescriptor) (w₀ : Sphere (m+3))
        (Q : DyadicCube (m+3)), Q.side = 1 →
      ∀ (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ) (N : ℕ) (s lam : ℝ),
      Regularization.RegularizedProfileData Q ρ N s lam profile → 0 < N →
      ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q a b t : ℕ), a ≤ b → b ≤ N → b ≤ t →
      ∀ (S : PolicyDescriptor → Finset (Sphere (m+3))),
      OAI.PlanarFalconer.policyDescriptorList A N q b t ⊆ F →
      (∀ c ∈ F, ∀ w ∈ S c, ∀ z ∈ S c, w ≠ z → descriptorMaskRadius N σ c/2 ≤ dist w z) →
      ∀ Dq Dmask E Z : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Z →
      1 ≤ 2*(E+Dq) → (∀ c ∈ F, (descriptorMaskRadius N σ c)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E → (2*(E+Dq))^2 ≤ (2:ℝ)^((t:ℝ)-b) →
      ∀ (f g : DescriptorJetSymbol (m+1) K L F Dq)
        (X Y : List (Fin (m+3) → Bool)), X.length = a → Y.length = a →
      ∀ U : Set ((Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))),
      MeasurableSet U → U ⊆ comparableLengthBand (m+3) b →
      ENNReal.ofReal ((2:ℝ)^(((m+3:ℕ):ℝ)*((t:ℝ)-a))*(profileModelMass profile N a)⁻¹^4)*
        (∫⁻ z in U, ENNReal.ofReal ‖jetStateStationaryKernel f g w₀ Q ρ
          (fun s => profile (s/N)) N σ J i S Z M ((2:ℝ)^t) Ψ z‖
          ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ) ≤
      ENNReal.ofReal (C*(B^K*Z⁻¹)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
        ((2:ℝ)^N)^(-2*((profile ((b:ℝ)/N)-((m+3:ℕ):ℝ)/2*(b:ℝ)/N)-
          (profile ((a:ℝ)/N)-((m+3:ℕ):ℝ)/2*(a:ℝ)/N))+4*(((m+3:ℕ):ℝ)+1)*lam)) *
        (OAI.PlanarFalconer.binKernelConstant *
          farCollisionMaximum w₀ Q ρ (fun s => profile (s/N)) A N σ J (i+1) q b t X Y (b-a))
  t63 : ∀ (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L J q : ℕ) (hJ : 1 ≤ J) (hJL : 2*J+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W),
    ∃ B H S : ℝ, 1 ≤ B ∧ 0 ≤ H ∧ 0 ≤ S ∧
      ∀ (F G : Finset PolicyDescriptor) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
        (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ)
        (T : PolicyDescriptor → Finset (Sphere (m+3))),
      (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ Dq Dmask E Af Ag : ℝ, 0 ≤ Dq → 1 ≤ Dmask → 0 < Af → 0 < Ag →
      1 ≤ 2*(E+Dq) → (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) →
      (F.card:ℝ)*B*Dmask ≤ E →
      ∀ (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
        (w₀ : Sphere (m+3)) (v base κ loss : ℝ),
      1 ≤ base → 0 ≤ loss → loss ≤ κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -κ*(J:ℝ)+2*(m+3) ≤ -loss → 2*(E+Dq) ≤ base^2 →
      ∀ z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)),
      0 < dist z.1.1 z.1.2 → 2*dist z.2.1 z.2.2 ≤ dist z.1.1 z.1.2 →
      (2*(E+Dq))^2 ≤ (2:ℝ)^v*dist z.1.1 z.1.2 →
      base^κ ≤ (2:ℝ)^v*dist z.1.1 z.1.2 →
      (∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
        1 ≤ r*dist z.1.1 z.1.2 ∧ (2*(E+Dq))^2/(r*dist z.1.1 z.1.2) ≤ base^(-κ)) →
      let C₁ := (B^K*Af⁻¹)^2
      let C₂ := ((descriptorJetBound (m+3) K)^K*Ag⁻¹)^2
      let M := (sphereMeasure (m+3)).real univ
      ‖jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T Af Ag v Ψ z‖ ≤
        (H*C₁*C₂*M*(2:ℝ)^q + 4*W*S*C₁*(2*(max C₁ C₂*M)+S*C₁))*base^(-loss)
  t64 : OAI.Falconer.PublishedGnomonicSurface → OAI.Falconer.PublishedQuadraticStationary → ∀ (m K L J : ℕ), (1 : ℕ) ≤ J → (2 : ℕ) * J + (m + (2 : ℕ)) + (1 : ℕ) ≤ L → ∀ {Ψ : ℝ → ℝ}, Measurable Ψ → (∀ (s : ℝ), (0 : ℝ) ≤ Ψ s) → (∀ (s : ℝ), Ψ s ≠ (0 : ℝ) → s ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ {W : ℝ}, (0 : ℝ) ≤ W → (∀ (s : ℝ), Ψ s ≤ W) → ∃ (B : ℝ) (C : ℝ), (1 : ℝ) ≤ B ∧ (0 : ℝ) ≤ C ∧ ∀ (F : Finset OAI.PlanarFalconer.PolicyDescriptor) (Q : OAI.Falconer.DyadicCube (m + (3 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (m + (3 : ℕ)))) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J₀ i : ℕ) (T : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ T b, ∀ z ∈ T b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ (Dq Dmask E A : ℝ), (0 : ℝ) ≤ Dq → (1 : ℝ) ≤ Dmask → (0 : ℝ) < A → (1 : ℝ) ≤ (2 : ℝ) * (E + Dq) → (∀ b ∈ F, (OAI.Falconer.descriptorMaskRadius N σ b)⁻¹ ≤ Dmask) → (↑F.card : ℝ) * B * Dmask ≤ E → ∀ (f g : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L F Dq) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (v base κ loss : ℝ), (1 : ℝ) ≤ base → (0 : ℝ) ≤ loss → -κ * (↑J : ℝ) + (2 : ℝ) * ((↑m : ℝ) + (3 : ℝ)) ≤ -loss → (2 : ℝ) * (E + Dq) ≤ base ^ (2 : ℕ) → ∀ (z : (OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) × OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))), (∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → ((1 : ℝ) ≤ r * Dist.dist z.1.1 z.1.2 ∧ ((2 : ℝ) * (E + Dq)) ^ (2 : ℕ) / (r * Dist.dist z.1.1 z.1.2) ≤ base ^ (-κ)) ∧ (1 : ℝ) ≤ r * Dist.dist z.2.1 z.2.2 ∧ ((2 : ℝ) * (E + Dq)) ^ (2 : ℕ) / (r * Dist.dist z.2.1 z.2.2) ≤ base ^ (-κ)) → ‖OAI.Falconer.jetStateOriginalKernel f g w₀ Q ρ profile N σ J₀ i T A A v Ψ z - OAI.Falconer.jetStateStationaryKernel f g w₀ Q ρ profile N σ J₀ i T A J ((2 : ℝ) ^ v) Ψ z‖ ≤ C * (B ^ K * A⁻¹) ^ (4 : ℕ) * base ^ (-loss)
  t65 : ∀ (d : ℕ) {κ T : ℝ}, (0 : ℝ) < κ → ∃ (J : ℕ), (1 : ℕ) ≤ J ∧ ∀ (R A Λ : ℝ), (1 : ℝ) ≤ R → (0 : ℝ) ≤ A → (0 : ℝ) < Λ → A ≤ R ^ (2 : ℕ) → A ^ (2 : ℕ) / Λ ≤ R ^ (-κ) → Λ⁻¹ ^ J * A ^ ((2 : ℕ) * J + d + (2 : ℕ)) ≤ R ^ (-T)
  t66 : ∀ {b h t : ℕ}, b ≤ h + (6 : ℕ) → ∀ {D : ℝ}, D ^ (2 : ℕ) ≤ (2 : ℝ) ^ ((↑t : ℝ) - (↑(h + (6 : ℕ)) : ℝ)) → D ^ (2 : ℕ) ≤ (2 : ℝ) ^ ((↑t : ℝ) - (↑b : ℝ))
  t67 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (f : X → Y), Measurable f → ∀ (ρ : MeasureTheory.Measure X) (G : Set X) {D : Set Y}, MeasurableSet D → (ρ : Set X → ENNReal) (f ⁻¹' Dᶜ) = (0 : ENNReal) → (OAI.Falconer.filteredPushforward f ρ G : Set Y → ENNReal) Dᶜ = (0 : ENNReal)
  t68 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (f : X → Y) (ρ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure ρ] (G : Set X), MeasureTheory.IsFiniteMeasure (OAI.Falconer.filteredPushforward f ρ G)
  t69 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (f : X → Y), Measurable f → ∀ (ρ : MeasureTheory.Measure X) {G H : Set X}, G ⊆ H → OAI.Falconer.filteredPushforward f ρ G ≤ OAI.Falconer.filteredPushforward f ρ H
  t70 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (f : X → Y), Measurable f → ∀ (ρ : MeasureTheory.Measure X) {G : Set X}, (0 : ENNReal) < (ρ : Set X → ENNReal) G → (0 : ENNReal) < (OAI.Falconer.filteredPushforward f ρ G : Set Y → ENNReal) Set.univ
  t71 : ∀ {X : Type 0} {Y : Type 0} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y] (f : X → Y), Measurable f → ∀ (ρ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure ρ] (G : ℕ → Set X), (∀ (n : ℕ), MeasurableSet (G n)) → Antitone G → Filter.Tendsto (fun (n : ℕ) => (OAI.Falconer.filteredPushforward f ρ (G n) - OAI.Falconer.filteredPushforward f ρ (⋂ (j : ℕ), G j)).real Set.univ) Filter.atTop (nhds (0 : ℝ))
  t72 : ∀ {ι : Type 0} (S : Finset ι) (F : ι → ℝ) {H : ℝ}, (0 : ℝ) ≤ H → (∀ i ∈ S, F i ≤ H) → OAI.Falconer.finiteEnvelopeMaximum S F ≤ H
  t73 : ∀ {ι : Type 0} (S : Finset ι) (F : ι → ℝ), (0 : ℝ) ≤ OAI.Falconer.finiteEnvelopeMaximum S F
  t74 : ∀ {d : ℕ} {ι : Type 0} [inst : Fintype ι] (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] (A B : ι → Set (OAI.Falconer.Space d)), (∀ (i : ι), MeasurableSet (A i) ∧ MeasurableSet (B i)) → (Pairwise fun (i j : ι) => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) → (μ.prod ν).restrict (⋃ (i : ι), A i ×ˢ B i) = ∑ i : ι, (μ.restrict (A i)).prod (ν.restrict (B i))
  t75 : ∀ {X : Type 0} [inst : MeasurableSpace X] (π_ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure π_] (w : X → ENNReal) {C : ENNReal}, C < ⊤ → (∀ᵐ (x : X) ∂π_, w x ≤ C) → MeasureTheory.IsFiniteMeasure (π_.withDensity w)
  t76 : ∀ {d : ℕ} (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {M P : ℝ}, (0 : ℝ) < M → (0 : ℝ) < P → ∀ (f g : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry f) → Measurable (Function.uncurry g) → ∀ {C D : ℝ}, (0 : ℝ) ≤ C → (0 : ℝ) ≤ D → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖f x w‖ ≤ C) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖g x w‖ ≤ D) → ∀ (p q : (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable p → Measurable q → ∀ {A B : ℝ}, (0 : ℝ) ≤ A → (0 : ℝ) ≤ B → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖p w‖ ≤ A) → (∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖q w‖ ≤ B) → ∀ (a t : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure t Ψ)], (OAI.Falconer.independentAngularEnergy a t Ψ (fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => p z.2 * OAI.Falconer.endpointTransform μ M f z.1 z.2) fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => q z.2 * OAI.Falconer.endpointTransform ν P g z.1 z.2) ≤ A ^ (2 : ℕ) * B ^ (2 : ℕ) * OAI.Falconer.independentAngularEnergy a t Ψ (fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.endpointTransform μ M f z.1 z.2) fun (z : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.endpointTransform ν P g z.1 z.2
  t77 : ∀ {n K L : ℕ} {D : ℝ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {M P : ℝ}, (0 : ℝ) < M → (0 : ℝ) < P → ∀ (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (f : OAI.Falconer.DescriptorJetSymbol n K L F D) (g : OAI.Falconer.DescriptorJetSymbol n K L G D), OAI.Falconer.jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤ OAI.Falconer.jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ
  t78 : ∀ {m K L : ℕ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} {Dq : ℝ} (f : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L F Dq) (g : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L G Dq) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (Q : OAI.Falconer.DyadicCube (m + (3 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (m + (3 : ℕ)))) (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (T : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (Af Ag v : ℝ) (Ψ : ℝ → ℝ) (z : (OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) × OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))), OAI.Falconer.jetStateOriginalKernel g f w₀ Q ρ profile N σ J i T Ag Af v Ψ (z.2, z.1) = OAI.Falconer.jetStateOriginalKernel f g w₀ Q ρ profile N σ J i T Af Ag v Ψ z
  t79 : ∀ {n K L : ℕ} {D : ℝ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν] {M P : ℝ}, (0 : ℝ) < M → (0 : ℝ) < P → ∀ (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)], BddAbove (OAI.Falconer.jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ)
  t80 : ∀ {m K L a h : ℕ} {Dq : ℝ} {F G : Finset OAI.PlanarFalconer.PolicyDescriptor} (f : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L F Dq) (g : OAI.Falconer.DescriptorJetSymbol (m + (1 : ℕ)) K L G Dq) (w₀ : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)) (Q : OAI.Falconer.DyadicCube (m + (3 : ℕ))), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space (m + (3 : ℕ)))) [MeasureTheory.IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → (∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → a ≤ h → ∀ (X Y : List (Fin (m + (3 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)], ENNReal.ofReal (OAI.Falconer.jetStateEnergy Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier) (OAI.Falconer.profileModelMass profile N a) (OAI.Falconer.profileModelMass profile N a) (↑a : ℝ) v Ψ f g) ≤ ENNReal.ofReal (OAI.Falconer.profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ profile N a h v Ψ (f.value Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A) (g.value Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A)) + ENNReal.ofReal ((2 : ℝ) ^ ((↑(m + (3 : ℕ)) : ℝ) * (v - (↑a : ℝ))) * (OAI.Falconer.profileModelMass profile N a)⁻¹ ^ (4 : ℕ)) * ∫⁻ (z : (OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) × OAI.Falconer.Space (m + (3 : ℕ)) × OAI.Falconer.Space (m + (3 : ℕ))) in OAI.Falconer.farDisplacementRegion (m + (3 : ℕ)) a h, ENNReal.ofReal ‖OAI.Falconer.jetStateOriginalKernel f g w₀ Q ρ (fun (s : ℝ) => profile (s / (↑N : ℝ))) N σ J i S A A v Ψ z‖ ∂OAI.Falconer.originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
  t81 : ∀ {d a h : ℕ} {z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d}, z ∈ OAI.Falconer.leftNoncomparableFar d a h → (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.1.1 z.1.2
  t82 : ∀ (d a h : ℕ), MeasurableSet (OAI.Falconer.leftNoncomparableFar d a h)
  t83 : ∀ (d a h : ℕ) (μ : MeasureTheory.Measure ((OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d)) (F : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d → ENNReal), ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.farDisplacementRegion d a h, F z ∂μ ≤ ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.leftNoncomparableFar d a h, F z ∂μ + ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.rightNoncomparableFar d a h, F z ∂μ + ∑ b ∈ Finset.Icc (a + (9 : ℕ)) (h + (6 : ℕ)), ∫⁻ (z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d) in OAI.Falconer.comparableFarRegion d a h ∩ OAI.Falconer.comparableLengthBand d b, F z ∂μ
  t84 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) {U : Set X}, MeasurableSet U → ∀ (f g : X → ℂ) {ε : ℝ}, (0 : ℝ) ≤ ε → (∀ x ∈ U, ‖f x - g x‖ ≤ ε) → ∫⁻ (x : X) in U, ENNReal.ofReal ‖f x‖ ∂μ ≤ ∫⁻ (x : X) in U, ENNReal.ofReal ‖g x‖ ∂μ + ENNReal.ofReal ε * (μ : Set X → ENNReal) U
  t85 : ∀ {X : Type 0} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X) {U : Set X}, MeasurableSet U → ∀ (f : X → ℂ) {C : ℝ}, (∀ x ∈ U, ‖f x‖ ≤ C) → ∫⁻ (x : X) in U, ENNReal.ofReal ‖f x‖ ∂μ ≤ ENNReal.ofReal C * (μ : Set X → ENNReal) U
  t86 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ B, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → (1 : ℕ) ≤ d → ∀ {L : ℝ}, (0 : ℝ) < L → ∀ (X Y : OAI.Falconer.DyadicCube d), (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), L ≤ Dist.dist z.1 z.2 * (2 : ℝ) ^ a) → MeasureTheory.IsFiniteMeasure (OAI.Falconer.maskedCellDistance w₀ Q ρ m N σ J i a B S X Y)
  t87 : ∀ (m j : ℕ) (B : OAI.Falconer.Space (m + (3 : ℕ)) → ℂ) (e : OAI.Falconer.Space (m + (3 : ℕ))), OAI.Falconer.maskedStationaryCoefficient m j B e = (↑(OAI.Falconer.stationaryPatchMask m e) : ℂ) * OAI.Falconer.quadraticJetCoefficient j fun (u : OAI.Falconer.Space (m + (2 : ℕ))) => OAI.Falconer.safeStationaryDensity m u * B (OAI.Falconer.safeStationaryChart m (e, u))
  t88 : ∀ (N : ℕ) (b : OAI.PlanarFalconer.PolicyDescriptor), b ∈ OAI.Falconer.validDescriptors N ↔ OAI.Falconer.descriptorValid N b
  t89 : ∀ {E : Type 0} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {f g : E → ℂ} {x : E}, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g x → ∀ {A B : ℝ}, (0 : ℝ) ≤ A → (0 : ℝ) ≤ B → ∀ (k : ℕ), (∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ A) → (∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) → ‖iteratedFDeriv ℝ k (fun (y : E) => f y * g y) x‖ ≤ (2 : ℝ) ^ k * A * B
  t90 : ∀ {H W S M c₁ c₂ u v : ℝ}, (0 : ℝ) ≤ H → (0 : ℝ) ≤ W → (0 : ℝ) ≤ S → (0 : ℝ) ≤ M → (0 : ℝ) ≤ c₁ → (0 : ℝ) ≤ c₂ → (0 : ℝ) ≤ u → (0 : ℝ) ≤ v → c₁ ≤ u → c₂ ≤ u → H * c₁ * c₂ * M * v + (4 : ℝ) * W * S * c₁ * ((2 : ℝ) * (Max.max c₁ c₂ * M) + S * c₁) ≤ (H * M * v + (4 : ℝ) * W * S * ((2 : ℝ) * M + S)) * u ^ (2 : ℕ)
  t91 : ∀ {B C A : ℝ}, (0 : ℝ) ≤ B → B ≤ C → (0 : ℝ) < A → ∀ (K p : ℕ), (B ^ K * A⁻¹) ^ p ≤ (C ^ K * A⁻¹) ^ p
  t92 : ∀ {d : ℕ} (e : (↑(OAI.Falconer.Sphere d) : Type)) (x : OAI.Falconer.Space d), OAI.Falconer.poleCutoff e x ≠ (0 : ℝ) → ‖x - (↑e : OAI.Falconer.Space d)‖ < (1 / 4 : ℝ)
  t93 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t v : ℕ), a ≤ v → v ≤ t → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → (1 : ℕ) ≤ d → ∀ (X Y : List (Fin d → Bool)), (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier), (1 : ℝ) ≤ Dist.dist z.1 z.2 * (2 : ℝ) ^ a) → ∀ [MeasureTheory.IsFiniteMeasure (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y))], (1 : ℝ) / (2 : ℝ) ^ a * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ v) ((2 : ℝ) ^ v), ‖MeasureTheory.charFun (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y)) r‖ ^ (2 : ℕ) ≤ (32 : ℝ) * OAI.PlanarFalconer.binKernelConstant.toReal * (OAI.Falconer.positiveCollisionCount w₀ Q ρ (fun (u : ℝ) => m (u / (↑N : ℝ))) A N σ J (i + (1 : ℕ)) q a v X Y).toReal
  t94 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q a t : ℕ), a ≤ N → a ≤ t → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → (1 : ℕ) ≤ d → ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂(ρ.restrict (Q.descendant X).carrier).prod (ρ.restrict (Q.descendant Y).carrier), (1 : ℝ) ≤ Dist.dist z.1 z.2 * (2 : ℝ) ^ a) → ∀ [MeasureTheory.IsFiniteMeasure (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y))], (1 : ℝ) / (2 : ℝ) ^ a * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ a) ((2 : ℝ) ^ a), ‖MeasureTheory.charFun (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y)) r‖ ^ (2 : ℕ) ≤ (32 : ℝ) * OAI.PlanarFalconer.binKernelConstant.toReal * ((2 : ℝ) ^ N) ^ ((4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam)
  t95 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (N : ℕ) (σ : ℝ) (J i q a t : ℕ) (X Y : List (Fin d → Bool)), OAI.Falconer.positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≠ ⊤
  t96 : ∀ {d : ℕ} (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (A : ℕ → ℝ) (σ : ℝ) (J i q : ℕ) {a t : ℕ}, a ≤ N → a ≤ t → t ≤ a + (100 : ℕ) * q → ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → OAI.Falconer.positiveCollisionCount w₀ Q ρ (fun (u : ℝ) => m (u / (↑N : ℝ))) A N σ J i q a t X Y ≤ ENNReal.ofReal (((2 : ℝ) ^ N) ^ ((100 : ℝ) * (↑q : ℝ) / (↑N : ℝ) + (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * lam))
  t97 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ {j : ℕ}, j ≤ N → (s - (↑d : ℝ) / (2 : ℝ)) * (↑j : ℝ) / (↑N : ℝ) - ((↑d : ℝ) + (4 : ℝ)) * lam ≤ OAI.Falconer.profileExcess (d := d) m N j
  t98 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (i j : ℕ), i ≤ N → j ≤ N → |OAI.Falconer.profileExcess (d := d) m N i - OAI.Falconer.profileExcess (d := d) m N j| ≤ (↑d : ℝ) * |(↑i : ℝ) - (↑j : ℝ)| / (↑N : ℝ)
  t99 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → OAI.Falconer.profileExcess (d := d) m N (0 : ℕ) = (0 : ℝ)
  t100 : ∀ {n K L : ℕ} {D : ℝ} (F : Finset OAI.PlanarFalconer.PolicyDescriptor) (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))) (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ {a q : ℕ}, a ≤ N → ∀ (X Y : List (Fin (n + (2 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ v ≤ (↑a : ℝ) + (100 : ℝ) * (↑q : ℝ), ∀ (Ψ : ℝ → ℝ) {W : ℝ}, (0 : ℝ) ≤ W → (∀ (t : ℝ), Ψ t ≤ W) → (∀ (t : ℝ), (4 : ℝ) < t → Ψ t = (0 : ℝ)) → OAI.Falconer.jetStateEnvelope n K L D F F Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier) (OAI.Falconer.profileModelMass m N a) (OAI.Falconer.profileModelMass m N a) (↑a : ℝ) v Ψ ≤ (4 : ℝ) * W * (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K * A⁻¹) ^ (4 : ℕ) * (OAI.Falconer.sphereMeasure (n + (2 : ℕ))).real Set.univ ^ (2 : ℕ) * ((2 : ℝ) ^ N) ^ ((100 : ℝ) * (↑(n + (2 : ℕ)) : ℝ) * (↑q : ℝ) / (↑N : ℝ) + (4 : ℝ) * ((↑(n + (2 : ℕ)) : ℝ) + (1 : ℝ)) * lam)
  t101 : ∀ {n K L : ℕ} {D : ℝ} {F : Finset OAI.PlanarFalconer.PolicyDescriptor} (Q : OAI.Falconer.DyadicCube (n + (2 : ℕ))), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space (n + (2 : ℕ)))) {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}, OAI.Falconer.Regularization.RegularizedProfileData Q ρ N s lam m → (0 : ℕ) < N → ∀ (σ : ℝ) (J i : ℕ) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere (n + (2 : ℕ))) : Type)), (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ {A : ℝ}, (0 : ℝ) < A → ∀ {a p : ℕ}, a ≤ p → p ≤ N → ∀ (X Y : List (Fin (n + (2 : ℕ)) → Bool)), X.length = a → Y.length = a → ∀ (v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (f g : OAI.Falconer.DescriptorJetSymbol n K L F D), OAI.Falconer.profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ m N a p v Ψ (f.value Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A) (g.value Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A) ≤ (↑(((2 : ℕ) * ((10 : ℕ) * (n + (2 : ℕ) + (1 : ℕ))) + (1 : ℕ)) ^ ((2 : ℕ) * (n + (2 : ℕ)))) : ℝ) * ((2 : ℝ) ^ N) ^ ((-2 : ℝ) * (OAI.Falconer.profileExcess (d := n + 2) m N p - OAI.Falconer.profileExcess (d := n + 2) m N a) + (4 : ℝ) * ((↑(n + (2 : ℕ)) : ℝ) + (1 : ℝ)) * lam) * ((OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * (OAI.Falconer.descriptorJetBound (n + (2 : ℕ)) K ^ K) ^ (2 : ℕ) * OAI.Falconer.childJetStateMaximum n K L D ({b ∈ F | p < OAI.PlanarFalconer.descriptorAnchor b}) Q ρ (fun (t : ℝ) => m (t / (↑N : ℝ))) N σ J i S A X Y (p - a) (OAI.Falconer.profileModelMass m N p) (↑p : ℝ) v Ψ)
  t102 : ∀ {d a h : ℕ} {z : (OAI.Falconer.Space d × OAI.Falconer.Space d) × OAI.Falconer.Space d × OAI.Falconer.Space d}, z ∈ OAI.Falconer.rightNoncomparableFar d a h → (4 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (2 : ℝ) ^ (-(↑h : ℝ)) ≤ Dist.dist z.2.1 z.2.2
  t103 : ∀ (d a h : ℕ), MeasurableSet (OAI.Falconer.rightNoncomparableFar d a h)
  t104 : ∀ (m : ℕ) (e : (↑(OAI.Falconer.Sphere (m + (3 : ℕ))) : Type)), ‖(↑e : OAI.Falconer.Space (m + (3 : ℕ))) - (↑(OAI.Falconer.gnomonicChart (0 : OAI.Falconer.Space (m + (2 : ℕ)))) : OAI.Falconer.Space (m + (2 : ℕ) + (1 : ℕ)))‖ ≤ (1 / 2 : ℝ) → OAI.Falconer.safeStationaryChart m ((↑e : OAI.Falconer.Space (m + (3 : ℕ))), (0 : OAI.Falconer.Space (m + (2 : ℕ)))) = (↑e : OAI.Falconer.Space (m + (3 : ℕ)))
  t105 : ∀ {d : ℕ} (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (a : ℕ) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side ≤ ‖(Q.descendant X).center - (Q.descendant Y).center‖ → ‖(Q.descendant X).center - (Q.descendant Y).center‖ ≤ (2000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side → ∀ {x y : OAI.Falconer.Space d}, x ∈ (Q.descendant X).carrier → y ∈ (Q.descendant Y).carrier → (100 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) ≤ Dist.dist x y * (2 : ℝ) ^ a ∧ Dist.dist x y * (2 : ℝ) ^ a ≤ (2002 : ℝ) * ((↑d : ℝ) + (1 : ℝ))
  t106 : ∀ {Ψ : ℝ → ℝ}, (∀ (s : ℝ), Ψ s ≠ (0 : ℝ) → s ∈ Set.Ioo (1 / 4 : ℝ) (4 : ℝ)) → ∀ (v D base κ ℓ d : ℝ), (0 : ℝ) < ℓ → ℓ ≤ d → (1 : ℝ) ≤ (2 : ℝ) ^ v / (4 : ℝ) * ℓ → D ^ (2 : ℕ) / ((2 : ℝ) ^ v / (4 : ℝ) * ℓ) ≤ base ^ (-κ) → ∀ (r : ℝ), Ψ (r / (2 : ℝ) ^ v) ≠ (0 : ℝ) → (1 : ℝ) ≤ r * d ∧ D ^ (2 : ℕ) / (r * d) ≤ base ^ (-κ)
  t107 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] (M s : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable (OAI.Falconer.spatialEndpointFamily μ M s b)
  t108 : ∀ {d : ℕ} (μ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] {M : ℝ}, (0 : ℝ) < M → ∀ (s : ℝ) (b : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ) {B : ℝ}, (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ B) → ∀ (p : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖OAI.Falconer.spatialEndpointFamily μ M s b p‖ ≤ B * μ.real Set.univ / M
  t109 : ∀ {d : ℕ} (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ), MeasureTheory.Integrable (⇑(OAI.Falconer.spatialFourierCoeff δ L hδ hL j) : OAI.Falconer.Space d → ℂ) MeasureTheory.MeasureSpace.volume
  t110 : ∀ {d : ℕ} (c : OAI.Falconer.Space d → ℂ), Measurable c → ∀ (U V : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → Measurable (OAI.Falconer.spatialSharedAmplitude c U V)
  t111 : ∀ {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ) [MeasureTheory.IsFiniteMeasure (OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ)] (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) (U V : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable U → Measurable V → ∀ {B C : ℝ}, (0 : ℝ) ≤ B → (0 : ℝ) ≤ C → (∀ (z : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖U z‖ ≤ B) → (∀ (z : OAI.Falconer.Space d × ℝ × (↑(OAI.Falconer.Sphere d) : Type)), ‖V z‖ ≤ C) → ∀ (E : ℝ), (∀ (ξ : OAI.Falconer.Space d), (OAI.Falconer.independentAngularEnergy a v Ψ (fun (p : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => U (ξ, p)) fun (p : ℝ × (↑(OAI.Falconer.Sphere d) : Type)) => V (ξ, p)) ≤ E) → (2 : ℝ) ^ ((↑d : ℝ) * (v - a)) * ∫ (r : ℝ), ‖OAI.Falconer.spatialSharedAmplitude (⇑(OAI.Falconer.spatialFourierCoeff δ L hδ hL j) : OAI.Falconer.Space d → ℂ) U V r‖ ^ (2 : ℕ) ∂OAI.PlanarFalconer.sourceAngularShellMeasure v Ψ ≤ OAI.Falconer.spatialFourierCost (d := d) δ L hδ hL j ^ (2 : ℕ) * E
  t112 : ∀ {d : ℕ} (δ L : ℝ) (hδ : (0 : ℝ) < δ) (hL : (0 : ℝ) < L) (j : ℕ) {s : ℝ}, (0 : ℝ) < s → ∀ (μ ν : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν], (∀ᵐ (z : OAI.Falconer.Space d × OAI.Falconer.Space d) ∂μ.prod ν, δ ≤ Dist.dist z.1 z.2 / s ∧ Dist.dist z.1 z.2 / s ≤ L) → ∀ (M P : ℝ) (b c : OAI.Falconer.Space d → (↑(OAI.Falconer.Sphere d) : Type) → ℂ), Measurable (Function.uncurry b) → Measurable (Function.uncurry c) → ∀ {B C : ℝ}, (0 : ℝ) ≤ B → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖b x w‖ ≤ B) → (∀ (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)), ‖c x w‖ ≤ C) → ∀ (r : ℝ) (w : (↑(OAI.Falconer.Sphere d) : Type)), (M⁻¹ * P⁻¹) • ∫ (z : OAI.Falconer.Space d × OAI.Falconer.Space d), (↑((Dist.dist z.1 z.2 / s) ^ j)⁻¹ : ℂ) * (Complex.exp (Complex.I * (↑(r * Inner.inner ℝ (↑w : OAI.Falconer.Space d) (z.1 - z.2)) : ℂ)) * (b z.1 w * Star.star (c z.2 w))) ∂μ.prod ν = ∫ (ξ : OAI.Falconer.Space d), (OAI.Falconer.spatialFourierCoeff δ L hδ hL j : OAI.Falconer.Space d → ℂ) ξ * (OAI.Falconer.endpointTransform μ M (fun (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.spatialFourierPhase s ξ x * b x w) r w * Star.star (OAI.Falconer.endpointTransform ν P (fun (x : OAI.Falconer.Space d) (w : (↑(OAI.Falconer.Sphere d) : Type)) => OAI.Falconer.spatialFourierPhase s ξ x * c x w) r w))
  t113 : ∀ (d : ℕ), √(↑d : ℝ) ≤ (↑d : ℝ) + (1 : ℝ)
  t114 : ∀ {p q j : ℕ}, p + q ≤ (2 : ℕ) * j → ∀ {Λ D : ℝ}, (0 : ℝ) < Λ → (1 : ℝ) ≤ D → ∀ (h : ℝ), Λ ^ h * (Λ ^ j)⁻¹ * D ^ (p + q) ≤ Λ ^ h * (D ^ (2 : ℕ) / Λ) ^ j
  t115 : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (profile : ℝ → ℝ), ∀ F ⊆ OAI.Falconer.validDescriptors N, ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ F, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (G : Set (OAI.Falconer.Space d × OAI.Falconer.Space d)) (x y : OAI.Falconer.Space d), x ∈ Q.carrier → x ≠ y → (x, y) ∈ G → (x, y) ∉ OAI.Falconer.allDescriptorTestBad w₀ Q ρ profile N σ J G → OAI.Falconer.descriptorAmbientProduct Q ρ profile N σ J (0 : ℕ) F S x (NormedSpace.normalize (x - y)) = (1 : ℝ)
  t116 : ∀ (d K P : ℕ) {σ : ℝ}, (0 : ℝ) < σ → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d) (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) (f : ℝ → ℝ) (J i L : ℕ) (B : Finset OAI.PlanarFalconer.PolicyDescriptor) (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), B.card ≤ (N + (1 : ℕ)) ^ P → (∀ b ∈ B, OAI.PlanarFalconer.descriptorLength b ≤ L) → (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ) ≤ Dist.dist w z) → ∀ (x z : OAI.Falconer.Space d), ∀ k ≤ K, ‖iteratedFDeriv ℝ k (fun (w : OAI.Falconer.Space d) => (↑(OAI.Falconer.descriptorAmbientProduct Q ρ f N σ J i B S x w) : ℂ)) z‖ ≤ OAI.Falconer.descriptorDerivativeScale N σ L ^ k
  t117 : ∀ (d : ℕ), (1 : ℕ) ≤ d → ∀ {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (q i a t : ℕ), (0 : ℕ) < q → t ≤ N → a ≤ t → ∀ (S : OAI.PlanarFalconer.PolicyDescriptor → Finset (↑(OAI.Falconer.Sphere d) : Type)), (∀ b ∈ OAI.PlanarFalconer.policyDescriptorList A N q a t, ∀ (w : (↑(OAI.Falconer.Sphere d) : Type)), ∃ c ∈ S b, Dist.dist w c ≤ OAI.Falconer.descriptorMaskRadius N σ b / (2 : ℝ)) → ∀ (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side ≤ ‖(Q.descendant X).center - (Q.descendant Y).center‖ → ‖(Q.descendant X).center - (Q.descendant Y).center‖ ≤ (2000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side → (OAI.Falconer.positiveCollisionCount w₀ Q ρ (fun (u : ℝ) => m (u / (↑N : ℝ))) A N σ J i q a t X Y).toReal ≤ C / (2 : ℝ) ^ a * ∫ (r : ℝ) in Set.Icc (-(2 : ℝ) ^ t) ((2 : ℝ) ^ t), ‖MeasureTheory.charFun (OAI.Falconer.policyMaskedDistance w₀ Q ρ m A N σ J i q a t S (Q.descendant X) (Q.descendant Y)) r‖ ^ (2 : ℕ)
  t118 : ∀ {d : ℕ} {σ : ℝ}, (0 : ℝ) < σ → ∀ {J : ℕ}, (0 : ℕ) < J → ∃ (N₀ : ℕ), ∀ N ≥ N₀, ∀ (Q : OAI.Falconer.DyadicCube d), Q.side = (1 : ℝ) → ∀ (ρ : MeasureTheory.Measure (OAI.Falconer.Space d)) [MeasureTheory.IsFiniteMeasure ρ] (m : ℝ → ℝ) (A : ℕ → ℝ) (q a p t i : ℕ), (0 : ℕ) < q → t ≤ N → a + (100 : ℕ) * q < t → p = OAI.PlanarFalconer.policyDepth A N q a t → a + t < (2 : ℕ) * p → i ≤ J → ∀ (w₀ : (↑(OAI.Falconer.Sphere d) : Type)) (X Y : List (Fin d → Bool)), X.length = a → Y.length = a → (125 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * (Q.descendant X).side ≤ ‖(Q.descendant X).center - (Q.descendant Y).center‖ → OAI.Falconer.positiveCollisionCount w₀ Q ρ m A N σ J i q a t X Y ≤ (↑(OAI.PlanarFalconer.bandOffsets ((100 : ℝ) * ((↑d : ℝ) + (1 : ℝ)))).card : ENNReal) * (↑(OAI.PlanarFalconer.bandOffsets (3 : ℝ)).card : ENNReal) * ENNReal.ofReal (((2 : ℝ) ^ N) ^ (OAI.Falconer.Regularization.profileDrop m N ((↑d : ℝ) / (2 : ℝ)) p t + (1000 : ℝ) * ((↑d : ℝ) + (1 : ℝ)) * σ)) * OAI.Falconer.positiveCollisionCount w₀ Q ρ m A N σ J (i + (1 : ℕ)) q a p X Y
  t119 : ∀ {X : Type 0} [inst : MeasurableSpace X] (π_ : MeasureTheory.Measure X) (w : X → ENNReal) {c : ENNReal}, (0 : ENNReal) < c → (∀ᵐ (x : X) ∂π_, c ≤ w x) → ∀ (S : Set X), MeasurableSet S → (0 : ENNReal) < (π_ : Set X → ENNReal) S → (0 : ENNReal) < (π_.withDensity w : Set X → ENNReal) S
end

section
namespace OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2] [_c3 : FalcCut3], FalcCut4
def H2 : Prop := ∀ [_c0 : FalcCut0] [_c1 : FalcCut1] [_c2 : FalcCut2] [_c3 : FalcCut3], FalcCut4 → ∀ d : ℕ, 2 ≤ d → ∀ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)), MeasureTheory.IsProbabilityMeasure μ → IsCompact μ.support → ∀ s C : ℝ, (d : ℝ) / 2 < s → 0 < C → (∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t → μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) → 0 < MeasureTheory.volume {r : ℝ | ∃ x ∈ μ.support, ∃ y ∈ μ.support, dist x y = r}
theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 _c0 _c1 _c2 _c3 => @h2 _c0 _c1 _c2 _c3 (@h1 _c0 _c1 _c2 _c3)
end OMA.R_wp_falconer_s_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
end
