import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H1_R1
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-
Reduction of NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H2.R1.H1.R1.H2:
1. Unconditionally proves the zero-energy case M = 0 for all ν > 0, T > 0, and m : ℕ
   (energy bound forces v ≡ 0 on ℝ³ × [0, N], UniqueDiffOn forces all spacetime jets
   iteratedFDeriv ℝ m (↿v) to vanish on ℝ³ × [0, T], and the normalized Lebesgue measure
   on ball x r satisfies the mass and r^3 density bounds with A = 1 via an inscribed cube).
2. Eliminates the duplicate 0 < ν premise and decouples the A-independent qualitative
   L^∞ jet finiteness (H1) from the A-coupled initial-jet and parabolic transport bounds.
3. Simplifies the velocity-level m = 0 case (H2) by eliminating iteratedFDeriv, Fin 0,
   and ∏ j, and isolates higher-order spacetime jets 1 ≤ m in H3.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H1_R1_H2_R1

open NavierStokes
open Set Filter Topology MeasureTheory Metric InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace ENNReal

private lemma eq_zero_of_lintegral_sq_eq_zero {f : ℝ³ → ℝ³} (hcont : Continuous f)
    (hint : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) ≤ 0) : ∀ x, f x = 0 := by
  intro x
  by_contra hx
  have hpos : 0 < ‖f x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hopen : IsOpen {y : ℝ³ | ‖f x‖ ^ 2 / 2 < ‖f y‖ ^ 2} :=
    isOpen_lt continuous_const (hcont.norm.pow 2)
  have hmem : x ∈ {y : ℝ³ | ‖f x‖ ^ 2 / 2 < ‖f y‖ ^ 2} := by
    change ‖f x‖ ^ 2 / 2 < ‖f x‖ ^ 2
    linarith
  rcases Metric.isOpen_iff.mp hopen x hmem with ⟨δ, hδ, hsub⟩
  have hball_pos : 0 < volume (ball x δ) := Metric.measure_ball_pos volume x hδ
  have hhalf_pos : 0 < ENNReal.ofReal (‖f x‖ ^ 2 / 2) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  have hle : ENNReal.ofReal (‖f x‖ ^ 2 / 2) * volume (ball x δ) ≤
      ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) := by
    calc ENNReal.ofReal (‖f x‖ ^ 2 / 2) * volume (ball x δ)
        = ∫⁻ _ in ball x δ, ENNReal.ofReal (‖f x‖ ^ 2 / 2) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in ball x δ, ENNReal.ofReal (‖f y‖ ^ 2) := by
            refine setLIntegral_mono' measurableSet_ball (fun y hy => ?_)
            exact ENNReal.ofReal_le_ofReal (le_of_lt (hsub hy))
      _ ≤ ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) := setLIntegral_le_lintegral _ _
  have hlt : 0 < ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) :=
    lt_of_lt_of_le (ENNReal.mul_pos hhalf_pos.ne' hball_pos.ne') hle
  exact not_lt_of_ge hint hlt

private lemma volume_ball_ge_cube (x : ℝ³) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ 3) ≤ volume (ball x r) := by
  let a : Fin 3 → ℝ := fun i => x.ofLp i - r / 2
  let b : Fin 3 → ℝ := fun i => x.ofLp i + r / 2
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi (fun i => Set.Ioo (a i) (b i))
  have hsub : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Q ⊆ ball x r := by
    intro y hy
    rw [Metric.mem_ball, EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin 3, dist (y.ofLp i) (x.ofLp i) ^ 2 < r ^ 2 := by
      have hterm : ∀ i : Fin 3, dist (y.ofLp i) (x.ofLp i) ^ 2 < (r / 2) ^ 2 := by
        intro i
        have hyi : y.ofLp i ∈ Set.Ioo (a i) (b i) := hy i (mem_univ i)
        have hai : x.ofLp i - r / 2 < y.ofLp i := hyi.1
        have hbi : y.ofLp i < x.ofLp i + r / 2 := hyi.2
        have habs : |y.ofLp i - x.ofLp i| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        rw [Real.dist_eq]
        nlinarith [abs_nonneg (y.ofLp i - x.ofLp i), sq_abs (y.ofLp i - x.ofLp i)]
      have hsum : ∑ i : Fin 3, dist (y.ofLp i) (x.ofLp i) ^ 2 <
          ∑ _ : Fin 3, (r / 2) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      nlinarith
    calc Real.sqrt (∑ i : Fin 3, dist (y.ofLp i) (x.ofLp i) ^ 2)
        < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsq
      _ = r := Real.sqrt_sq hr.le
  have hvolQ : volume Q = ENNReal.ofReal (r ^ 3) := by
    change volume (Set.univ.pi (fun i => Set.Ioo (a i) (b i))) = ENNReal.ofReal (r ^ 3)
    rw [Real.volume_pi_Ioo]
    have hsub_ab : ∀ i : Fin 3, b i - a i = r := fun i => by
      dsimp [a, b]
      ring
    simp only [hsub_ab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hr.le]
  have hpre : volume ((@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Q) = volume Q :=
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.nullMeasurableSet (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)))
  calc ENNReal.ofReal (r ^ 3)
      = volume Q := hvolQ.symm
    _ = volume ((@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Q) := hpre.symm
    _ ≤ volume (ball x r) := measure_mono hsub

private lemma zero_energy_case {T : ℝ} (hT : 0 < T) (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, T ≤ (N : ℝ) →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ 0)) →
    (∀ x, ‖iteratedFDeriv ℝ m (↿v) (x, 0)‖ ≤ A) ∧
    (∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ m (↿v) (x, t)‖ ≤ B) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t - s ≤ 2 * r ^ 2 →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ j ≤ m / 2, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y, u)‖ ≤ b) →
      (∀ j ≤ m, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y, u)‖ ≤ B) →
      ∀ x, ∃ μ : Measure ℝ³, IsProbabilityMeasure μ ∧
        (r ^ 2 ≤ t - s → 3 / 4 ≤ μ.real (ball x (A * r)) ∧
          ∀ S ⊆ ball x (A * r), MeasurableSet S → r ^ 3 * μ.real S ≤ A * volume.real S) ∧
        ∀ e : Fin m → ℝ³ × ℝ,
          Integrable (fun y => iteratedFDeriv ℝ m (↿v) (y, s) e) μ ∧
          ‖iteratedFDeriv ℝ m (↿v) (x, t) e - ∫ y, iteratedFDeriv ℝ m (↿v) (y, s) e ∂μ‖ ≤
            A * r * b * B * ∏ j, ‖e j‖ := by
  refine ⟨1, le_refl 1, ?_⟩
  intro N hTN v p ⟨hv, _, hE⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hT hTN
  have hv0 : ∀ x : ℝ³, ∀ t ∈ Icc 0 (N : ℝ), v x t = 0 := by
    intro x t ht
    have hcont : Continuous (fun y : ℝ³ => v y t) :=
      hv.continuous.comp (continuous_id.prodMk continuous_const)
    exact eq_zero_of_lintegral_sq_eq_zero hcont (hE t ht) x
  have hS_ud : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ Icc (0 : ℝ) (N : ℝ)) :=
    UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc hNpos)
  have hEqOn : EqOn (↿v) (fun _ : ℝ³ × ℝ => (0 : ℝ³)) ((univ : Set ℝ³) ×ˢ Icc (0 : ℝ) (N : ℝ)) := by
    intro z hz
    exact hv0 z.1 z.2 hz.2
  have hjet0 : ∀ x : ℝ³, ∀ t ∈ Icc 0 (N : ℝ), iteratedFDeriv ℝ m (↿v) (x, t) = 0 := by
    intro x t ht
    have hmem : (x, t) ∈ (univ : Set ℝ³) ×ˢ Icc (0 : ℝ) (N : ℝ) := ⟨mem_univ x, ht⟩
    have hm_le : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    have h1 := iteratedFDerivWithin_eq_iteratedFDeriv hS_ud (hv.contDiffAt.of_le hm_le) hmem
    rw [← h1, iteratedFDerivWithin_congr hEqOn hmem m]
    have h2 := iteratedFDerivWithin_eq_iteratedFDeriv hS_ud
      ((contDiff_const (c := (0 : ℝ³))).contDiffAt.of_le hm_le) hmem
    rw [h2]
    cases m with
    | zero =>
      ext e
      simp
    | succ k =>
      exact congrFun
        (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ³ × ℝ) (F := ℝ³) (Nat.succ_ne_zero k) 0) (x, t)
  have hIccSub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) (N : ℝ) := Icc_subset_Icc_right hTN
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hjet0 x 0 ⟨le_refl 0, hNpos.le⟩, norm_zero]
    linarith
  · refine ⟨0, fun t ht x => ?_⟩
    rw [hjet0 x t (hIccSub ht), norm_zero]
  · intro s hs t ht _ r hr _ b B hb hB _ _ x
    let μ : Measure ℝ³ := (volume (ball x r))⁻¹ • volume.restrict (ball x r)
    have hvol_pos : 0 < volume (ball x r) := Metric.measure_ball_pos volume x hr
    have hvol_ne_zero : volume (ball x r) ≠ 0 := hvol_pos.ne'
    have hvol_ne_top : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hprob : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top
    refine ⟨μ, hprob, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · have hμ1 : μ.real (ball x (1 * r)) = 1 := by
          rw [one_mul, measureReal_def]
          simp only [μ, Measure.smul_apply, Measure.restrict_apply measurableSet_ball, inter_self,
            smul_eq_mul, ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top, ENNReal.toReal_one]
        linarith
      · intro S hSsub hSmeas
        rw [one_mul] at hSsub ⊢
        have hvol_ge : r ^ 3 ≤ volume.real (ball x r) := by
          rw [measureReal_def]
          have h := ENNReal.toReal_mono hvol_ne_top (volume_ball_ge_cube x hr)
          rwa [ENNReal.toReal_ofReal (by positivity)] at h
        have hvol_real_pos : 0 < volume.real (ball x r) :=
          lt_of_lt_of_le (by positivity) hvol_ge
        have hμS : μ.real S = volume.real S / volume.real (ball x r) := by
          rw [measureReal_def, measureReal_def, measureReal_def]
          simp only [μ, Measure.smul_apply, Measure.restrict_apply hSmeas,
            inter_eq_self_of_subset_left hSsub, smul_eq_mul, ENNReal.toReal_mul,
            ENNReal.toReal_inv, div_eq_inv_mul]
        rw [hμS]
        have hSnonneg : 0 ≤ volume.real S := measureReal_nonneg
        rw [mul_div_assoc', div_le_iff₀ hvol_real_pos]
        nlinarith
    · intro e
      have hfun : (fun y => iteratedFDeriv ℝ m (↿v) (y, s) e) = (fun _ => (0 : ℝ³)) := by
        funext y
        simp [hjet0 y s (hIccSub hs)]
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact integrable_zero _ _ _
      · rw [hfun, integral_zero, hjet0 x t (hIccSub ht)]
        change ‖(0 : ℝ³) - 0‖ ≤ 1 * r * b * B * ∏ j, ‖e j‖
        rw [sub_zero, norm_zero]
        have hprod : 0 ≤ ∏ j : Fin m, ‖e j‖ :=
          Finset.prod_nonneg (fun j _ => norm_nonneg (e j))
        positivity

def H1 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, 0 < M → M < ⊤ →
    ∀ T : ℝ, 0 < T → ∀ m : ℕ, ∀ N : ℕ, T ≤ (N : ℝ) →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ) + 1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ m (↿v) (x, t)‖ ≤ B

def H2 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, 0 < M → M < ⊤ →
    ∀ T : ℝ, 0 < T → ∃ A : ℝ, 1 ≤ A ∧ (∀ x, ‖u₀ x‖ ≤ A) ∧ ∀ N : ℕ, T ≤ (N : ℝ) →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ) + 1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t - s ≤ 2 * r ^ 2 →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ u ∈ Icc s t, ∀ y, ‖v y u‖ ≤ b) →
      (∀ u ∈ Icc s t, ∀ y, ‖v y u‖ ≤ B) →
      ∀ x, ∃ μ : Measure ℝ³, IsProbabilityMeasure μ ∧
        (r ^ 2 ≤ t - s → 3 / 4 ≤ μ.real (ball x (A * r)) ∧
          ∀ S ⊆ ball x (A * r), MeasurableSet S → r ^ 3 * μ.real S ≤ A * volume.real S) ∧
        Integrable (fun y => v y s) μ ∧
        ‖v x t - ∫ y, v y s ∂μ‖ ≤ A * r * b * B

def H3 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, 0 < M → M < ⊤ →
    ∀ T : ℝ, 0 < T → ∀ m : ℕ, 1 ≤ m → ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, T ≤ (N : ℝ) →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ) + 1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    (∀ x, ‖iteratedFDeriv ℝ m (↿v) (x, 0)‖ ≤ A) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s < t → ∀ r : ℝ, 0 < r → t - s ≤ 2 * r ^ 2 →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ j ≤ m / 2, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y, u)‖ ≤ b) →
      (∀ j ≤ m, ∀ u ∈ Icc s t, ∀ y, ‖iteratedFDeriv ℝ j (↿v) (y, u)‖ ≤ B) →
      ∀ x, ∃ μ : Measure ℝ³, IsProbabilityMeasure μ ∧
        (r ^ 2 ≤ t - s → 3 / 4 ≤ μ.real (ball x (A * r)) ∧
          ∀ S ⊆ ball x (A * r), MeasurableSet S → r ^ 3 * μ.real S ≤ A * volume.real S) ∧
        ∀ e : Fin m → ℝ³ × ℝ,
          Integrable (fun y => iteratedFDeriv ℝ m (↿v) (y, s) e) μ ∧
          ‖iteratedFDeriv ℝ m (↿v) (x, t) e - ∫ y, iteratedFDeriv ℝ m (↿v) (y, s) e ∂μ‖ ≤
            A * r * b * B * ∏ j, ‖e j‖

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 ν hν _ u₀ hu₀ M hM T hT m
  rcases eq_or_ne M 0 with rfl | hM0
  · obtain ⟨A, hA, hrest⟩ := zero_energy_case hT m
    exact ⟨A, hA, fun N hTN v p hpde => hrest N hTN v p ⟨hpde.1, hpde.2.1, hpde.2.2.2.2.1⟩⟩
  · have hMpos : 0 < M := pos_iff_ne_zero.mpr hM0
    cases m with
    | zero =>
      obtain ⟨A, hA, huA, htrans⟩ := h2 ν hν u₀ hu₀ M hMpos hM T hT
      refine ⟨A, hA, fun N hTN v p hpde => ?_⟩
      refine ⟨?_, h1 ν hν u₀ hu₀ M hMpos hM T hT 0 N hTN v p hpde, ?_⟩
      · intro x
        rw [norm_iteratedFDeriv_zero]
        change ‖v x 0‖ ≤ A
        rw [hpde.2.2.1 x]
        exact huA x
      · intro s hs t ht hst r hr hts b B hb hB hbd1 hbd2 x
        have hvb : ∀ u ∈ Icc s t, ∀ y, ‖v y u‖ ≤ b := by
          intro u hu y
          have h := hbd1 0 (le_refl 0) u hu y
          rwa [norm_iteratedFDeriv_zero] at h
        have hvB : ∀ u ∈ Icc s t, ∀ y, ‖v y u‖ ≤ B := by
          intro u hu y
          have h := hbd2 0 (le_refl 0) u hu y
          rwa [norm_iteratedFDeriv_zero] at h
        obtain ⟨μ, hprob, hdens, hint, hdiff⟩ :=
          htrans N hTN v p hpde s hs t ht hst r hr hts b B hb hB hvb hvB x
        refine ⟨μ, hprob, hdens, fun e => ?_⟩
        have hfeq : (fun y => iteratedFDeriv ℝ 0 (↿v) (y, s) e) = (fun y => v y s) := by
          funext y
          exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := ↿v) (x := (y, s)) e
        refine ⟨by rwa [hfeq], ?_⟩
        rw [hfeq, iteratedFDeriv_zero_apply]
        change ‖v x t - ∫ y, v y s ∂μ‖ ≤ A * r * b * B * ∏ j, ‖e j‖
        simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hdiff
    | succ k =>
      obtain ⟨A, hA, hrest⟩ := h3 ν hν u₀ hu₀ M hMpos hM T hT (k + 1) (Nat.succ_pos k)
      refine ⟨A, hA, fun N hTN v p hpde => ?_⟩
      obtain ⟨hinit, htrans⟩ := hrest N hTN v p hpde
      exact ⟨hinit, h1 ν hν u₀ hu₀ M hMpos hM T hT (k + 1) N hTN v p hpde, htrans⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H1_R1_H2_R1
