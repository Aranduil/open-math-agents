import OMAStatements.S_wpc_restriction_conjecture

/- 从欧氏波的局部光滑估计出发，先在球内建立临界限制估计，消去半径损失，
再通过对偶和缩放回到题面。归一化部分改自 @mucoucah 的 R1。
解析步骤采用 OpenAI, openai/math, Lean formalization of Local smoothing
for the Euclidean wave equation (Apache-2.0). -/
open MeasureTheory
open scoped ENNReal

namespace OMA.R_wpc_restriction_conjecture_R3

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
    let E := EuclideanSpace ℝ (Fin n)
    let F := fun (f : E → ℂ) (ξ : E) =>
      ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x
    let G := fun (g : E → ℂ) (x : E) => (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ
    let s := max 0 (((n : ℝ) - 1) / 2 - n / p) + ε
    let μ : Measure (E × ℝ) := volume.prod (volume.restrict (Set.Icc 1 2))
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap E ℂ,
      let J := G (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • F f ξ)
      let U := fun z : E × ℝ => G (fun ξ =>
        Complex.exp (-Complex.I * (z.2 * ‖ξ‖ : ℝ)) * F f ξ) z.1
      MemLp J (.ofReal p) volume ∧ MemLp U (.ofReal p) μ ∧
        eLpNorm U (.ofReal p) μ ≤ ENNReal.ofReal C * eLpNorm J (.ofReal p) volume

def H2 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ p ε : ℝ, 2 ≤ p → (0 < ε ∨ (p = 2 ∧ ε = 0)) →
    let E := EuclideanSpace ℝ (Fin n)
    let F := fun (f : E → ℂ) (ξ : E) =>
      ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x
    let G := fun (g : E → ℂ) (x : E) => (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
      ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ
    let s := max 0 (((n : ℝ) - 1) / 2 - n / p) + ε
    let μ : Measure (E × ℝ) := volume.prod (volume.restrict (Set.Icc 1 2))
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap E ℂ,
      let J := G (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • F f ξ)
      let U := fun z : E × ℝ => G (fun ξ =>
        Complex.exp (-Complex.I * (z.2 * ‖ξ‖ : ℝ)) * F f ξ) z.1
      MemLp J (.ofReal p) volume ∧ MemLp U (.ofReal p) μ ∧
        eLpNorm U (.ofReal p) μ ≤ ENNReal.ofReal C * eLpNorm J (.ofReal p) volume) →
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume

def H3 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    let q := ENNReal.ofReal (2 * (n : ℝ) / (n + 1))
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : E → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) q σ ≤
        C * ENNReal.ofReal (R ^ ε) * eLpNorm f q volume) →
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℝ, 1 ≤ q → q < 2 * (n : ℝ) / (n + 1) →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → ℂ, Integrable f →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x)
        (ENNReal.ofReal q) σ ≤ C * eLpNorm f (ENNReal.ofReal q) volume

def H4 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ q : ℝ, 1 ≤ q → q < 2 * (n : ℝ) / (n + 1) →
    let E := EuclideanSpace ℝ (Fin n)
    let σ := (volume : Measure E).toSphere.map Subtype.val
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : E → ℂ, Integrable f →
      eLpNorm (fun ξ : E => ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x)
        (ENNReal.ofReal q) σ ≤ C * eLpNorm f (ENNReal.ofReal q) volume) →
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → ∃ C : ℝ, 0 < C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
    MemLp g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C *
      eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_restriction_conjecture.main := by
  intro h1 h2 h3 h4
  have key : ∀ n : ℕ, ∀ p : ℝ, (∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) =>
          ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C *
        eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ) (M : NNReal), Measurable f →
        (∀ ω, ‖f ω‖ ≤ M) →
          eLpNorm (OMA.S_wpc_restriction_conjecture.extension n f) (ENNReal.ofReal p) volume
            ≤ C * M := by
    intro n p ⟨C, _hC, hcore⟩
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun f M hf hM => ?_⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Measure (EuclideanSpace ℝ (Fin n)),
        σ = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val := ⟨_, rfl⟩
    rw [← hσ] at hcore
    obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin n) → ℂ,
        g = Function.extend Subtype.val f (fun _ => 0) := ⟨_, rfl⟩
    have hemb : MeasurableEmbedding
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :=
      MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
    have hgmeas : Measurable g := hg ▸ hemb.measurable_extend hf measurable_const
    have hext_le : ∀ y, ‖g y‖ ≤ M := by
      intro y
      by_cases h : ∃ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (a : EuclideanSpace ℝ (Fin n)) = y
      · obtain ⟨a, rfl⟩ := h
        rw [hg, Subtype.val_injective.extend_apply]
        exact hM a
      · rw [hg, Function.extend_apply' _ _ _ h]
        simp
    have hgnorm : eLpNorm g ⊤ σ ≤ M := by
      rw [eLpNorm_exponent_top]
      refine (eLpNormEssSup_le_of_ae_bound (C := (M : ℝ))
        (Filter.Eventually.of_forall fun y => hext_le y)).trans ?_
      exact le_of_eq ENNReal.ofReal_coe_nnreal
    have hgmem : MemLp g ⊤ σ :=
      ⟨hgmeas.aestronglyMeasurable, lt_of_le_of_lt hgnorm ENNReal.coe_lt_top⟩
    obtain ⟨E, hE⟩ : ∃ E : EuclideanSpace ℝ (Fin n) → ℂ, E = fun x =>
      ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂σ := ⟨_, rfl⟩
    have hfun : OMA.S_wpc_restriction_conjecture.extension n f =
        fun x => E ((2 * Real.pi) • x) := by
      funext x
      unfold OMA.S_wpc_restriction_conjecture.extension
      rw [hE, hσ]
      simp only []
      rw [hemb.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hg, Subtype.val_injective.extend_apply, real_inner_smul_left]
      push_cast
      ring_nf
    have hdil : eLpNorm (fun x => E ((2 * Real.pi) • x)) (ENNReal.ofReal p) volume ≤
        eLpNorm E (ENNReal.ofReal p) volume := by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by
        have := Real.pi_gt_three
        linarith
      have hne : (2 * Real.pi) ≠ 0 := by positivity
      have hemb2 : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) => (2 * Real.pi) • x) :=
        measurableEmbedding_const_smul₀ hne
      have h1 : eLpNorm (fun x => E ((2 * Real.pi) • x)) (ENNReal.ofReal p) volume =
          eLpNorm E (ENNReal.ofReal p)
            (Measure.map (fun x : EuclideanSpace ℝ (Fin n) => (2 * Real.pi) • x) volume) :=
        (hemb2.eLpNorm_map_measure).symm
      rw [h1, Measure.map_addHaar_smul _ hne]
      refine eLpNorm_mono_measure E ?_
      refine Measure.le_iff.2 fun s _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      refine mul_le_of_le_one_left' ?_
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_one.le
      rw [abs_inv, abs_pow]
      refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      rw [abs_of_pos (by positivity)]
      exact h2pi
    rw [hfun]
    calc eLpNorm (fun x => E ((2 * Real.pi) • x)) (ENNReal.ofReal p) volume
        ≤ eLpNorm E (ENNReal.ofReal p) volume := hdil
      _ ≤ ENNReal.ofReal C * eLpNorm g ⊤ σ := hE ▸ hcore g hgmem
      _ ≤ ENNReal.ofReal C * M := by gcongr
  intro n hn p hp
  exact key n p (h4 (h3 (h2 h1)) n hn p hp)

end OMA.R_wpc_restriction_conjecture_R3
