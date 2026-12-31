import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H1_R1
import Mathlib

/-!
Port and adaptation by @mjkang-estrella (Codex, gpt-6.3-astra)
from constantterm/gln (anonymous, Apache-2.0),
GaussianModel/Foundations/SlidingFunctions/EllipticCurves/SatoTateMeasures.lean,
revision 9924a353b78b2920c20fdf585ae0e302d6206451.
-/
noncomputable section
open Real MeasureTheory Filter Topology Set
namespace STCutoff

def uniform : Measure ℝ := ENNReal.ofReal π⁻¹ • volume.restrict (Icc 0 π)
def semicircle : Measure ℝ := uniform.withDensity fun θ => .ofReal (2 * sin θ ^ 2)

def character (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ .range (n + 1), cos ((n - 2 * j) * θ)



@[local simp] theorem character_zero (θ) : character 0 θ = 1 := by simp [character]

@[local simp] theorem character_one (θ) : character 1 θ = 2 * cos θ := by norm_num [character, Finset.sum_range_succ]; ring

theorem character_add_two (n : ℕ) (θ) : character (n + 2) θ = character n θ + 2 * cos ((n + 2) * θ) := by
  rw [character, Finset.sum_range_succ, Finset.sum_range_succ', add_assoc, two_mul (cos _)]
  refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => congrArg _ (by push_cast; ring)) (congrArg₂ _ (by simp) ?_)
  rw [← cos_neg]; push_cast; ring_nf

theorem sin_mul_character (n : ℕ) (θ) : sin θ * character n θ = sin ((n + 1) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [sin_two_mul]; ring
  | more n h _ =>
    rw [character_add_two, mul_add, h, show (n + 1) * θ = (n + 2) * θ - θ by ring, add_one_mul, sin_add, sin_sub]; push_cast; ring

theorem integral_uniform (f : ℝ → ℝ) : ∫ θ, f θ ∂uniform = π⁻¹ * ∫ θ in 0..π, f θ := by
  rw [uniform, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le pi_nonneg]; rfl

theorem integral_semicircle (f : ℝ → ℝ) : ∫ θ, f θ ∂semicircle = ∫ θ, 2 * sin θ ^ 2 * f θ ∂uniform := by
  rw [semicircle, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [sq_nonneg]

theorem integral_cos_uniform (n : ℕ) : ∫ θ, cos (n * θ) ∂uniform = if n = 0 then 1 else 0 := by
  rw [integral_uniform]; split_ifs with h <;> simp [h]

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem integrable [IsFiniteMeasure μ] (h : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π) (c : Continuous f) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem h]; exact c.integrableOn_Icc

theorem isProbability (h : ∫ _, (1 : ℝ) ∂μ = 1) : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by simpa using h)

theorem probUniform : IsProbabilityMeasure uniform := isProbability (by simpa using integral_cos_uniform 0)

theorem ae_uniform : ∀ᵐ θ ∂uniform, θ ∈ Icc 0 π := Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _


theorem sc_ae : ∀ᵐ t ∂semicircle, t ∈ Icc 0 π :=
  (withDensity_absolutelyContinuous ..).ae_le ae_uniform

theorem values (n : ℕ) : ∫ θ, character n θ ∂semicircle = if n = 0 then 1 else 0 := by
  have : IsProbabilityMeasure uniform := probUniform
  have e (θ) : 2 * sin θ ^ 2 * character n θ = cos (n * θ) - cos ((n + 2 : ℕ) * θ) := by
    rw [show n * θ = (n + 1) * θ - θ by ring, show (n + 2 : ℕ) * θ = (n + 1) * θ + θ by push_cast; ring, cos_add, cos_sub, ← sin_mul_character]; ring
  simp only [integral_semicircle, e]
  rw [integral_sub (integrable ae_uniform (by fun_prop)) (integrable ae_uniform (by fun_prop)), integral_cos_uniform, integral_cos_uniform]
  simp

theorem semicircle_value (f : ℝ → ℝ) :
    (∫ θ, f θ ∂semicircle) = ∫ t in (0:ℝ)..1, f (π * t) * (2 * sin (π * t) ^ 2) := by
  rw [integral_semicircle, integral_uniform]
  have h := intervalIntegral.integral_comp_mul_left
    (fun θ => 2 * sin θ ^ 2 * f θ) (a := 0) (b := 1) Real.pi_ne_zero
  rw [mul_zero, mul_one, smul_eq_mul] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun _ _ => mul_comm _ _


end STCutoff
open STCutoff

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H1_R1.H2 := by
  have prob : IsProbabilityMeasure semicircle :=
    STCutoff.isProbability (by simpa [character] using values 0)
  exact ⟨semicircle,prob,sc_ae,values,semicircle_value⟩
