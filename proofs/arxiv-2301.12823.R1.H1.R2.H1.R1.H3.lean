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
def character (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ .range (n + 1), cos ((n - 2 * j) * θ)

theorem continuous_character (n) : Continuous (character n) := by unfold character; fun_prop

@[local simp] theorem character_zero (θ) : character 0 θ = 1 := by simp [character]

@[local simp] theorem character_one (θ) : character 1 θ = 2 * cos θ := by norm_num [character, Finset.sum_range_succ]; ring

theorem character_add_two (n : ℕ) (θ) : character (n + 2) θ = character n θ + 2 * cos ((n + 2) * θ) := by
  rw [character, Finset.sum_range_succ, Finset.sum_range_succ', add_assoc, two_mul (cos _)]
  refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => congrArg _ (by push_cast; ring)) (congrArg₂ _ (by simp) ?_)
  rw [← cos_neg]; push_cast; ring_nf

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem integrable [IsFiniteMeasure μ] (h : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π) (c : Continuous f) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem h]; exact c.integrableOn_Icc

variable {ι : Type*} {T : ℕ → Finset ι} {θ : ι → ℝ} [IsProbabilityMeasure μ]

theorem weyl (ae : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π) (mem : ∀ i, θ i ∈ Icc 0 π)
    (h : ∀ n, Tendsto (fun x => (∑ i ∈ T x, character n (θ i)) / (T x).card) atTop (𝓝 (∫ θ, character n θ ∂μ))) (c : Continuous f) :
    Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ)) := by
  let V : Submodule ℝ (ℝ → ℝ) := ⟨⟨⟨{f | Continuous f ∧ Tendsto (fun x => (∑ i ∈ T x, f (θ i)) / (T x).card) atTop (𝓝 (∫ θ, f θ ∂μ))},
    fun a b => ⟨a.1.add b.1, by simpa [integral_add (integrable ae a.1) (integrable ae b.1), Finset.sum_add_distrib, add_div] using a.2.add b.2⟩⟩,
    continuous_const, by simp⟩, fun c f a => ⟨a.1.const_smul c, by simpa [integral_const_mul, ← Finset.mul_sum, mul_div_assoc] using a.2.const_mul c⟩⟩
  have comb {f g : ℝ → ℝ} (a b : ℝ) (hf : f ∈ V) (hg : g ∈ V) {u : ℝ → ℝ} (e : ∀ t, u t = a * f t + b * g t) : u ∈ V :=
    funext e ▸ V.add_mem (V.smul_mem a hf) (V.smul_mem b hg)
  have char (n) : character n ∈ V := ⟨continuous_character n, h n⟩
  have wave : ∀ n : ℕ, (fun t => cos (n * t)) ∈ V
    | 0 => comb 1 0 (char 0) (char 0) (by simp)
    | 1 => comb 2⁻¹ 0 (char 1) (char 1) (by simp)
    | n + 2 => comb 2⁻¹ (-2⁻¹) (char (n + 2)) (char n) fun t => by rw [character_add_two]; push_cast; ring
  have pow (j : ℕ) (n : ℤ) : (fun t => cos t ^ j * cos (n * t)) ∈ V := by
    induction j generalizing n with
    | zero => obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using wave n
    | succ j ih => exact comb 2⁻¹ 2⁻¹ (ih (n + 1)) (ih (n - 1)) fun t => by simp [add_mul, sub_mul, cos_add, cos_sub]; ring
  have poly (p : Polynomial ℝ) : (fun t => p.eval (cos t)) ∈ V := by
    induction p using Polynomial.induction_on' with
    | add p q a b => exact comb 1 1 a b (by simp)
    | monomial j a => exact comb a 0 (pow j 0) (pow j 0) (by simp)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ (c.comp continuous_arccos).continuousOn (ε / 3) (by positivity)
  have near (t) (m : t ∈ Icc 0 π) : ‖p.eval (cos t) - f t‖ ≤ ε / 3 := by simpa [arccos_cos m.1 m.2] using (hp _ (cos_mem_Icc t)).le
  filter_upwards [Metric.tendsto_nhds.1 (poly p).2 (ε / 3) (by positivity)] with x a
  have b := norm_integral_le_of_norm_le_const (ae.mono near)
  rw [integral_sub (integrable ae (poly p).1) (integrable ae c), probReal_univ] at b
  have c : ‖(∑ i ∈ T x, (p.eval (cos (θ i)) - f (θ i))) / (T x).card‖ ≤ ε / 3 := by
    rw [norm_div]
    exact div_le_of_le_mul₀ (by simp) (by positivity) ((norm_sum_le_of_le _ fun i _ => near _ (mem i)).trans (by simp [mul_comm]))
  rw [Finset.sum_sub_distrib, sub_div] at c
  simp only [dist_eq, norm_eq_abs, abs_le, abs_lt] at a b c ⊢
  constructor <;> linarith


end STCutoff

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H1_R1.H3 := by
  intro μ prob ae T θ mem h f hf
  exact STCutoff.weyl (θ := θ) (T := T) ae mem h hf
