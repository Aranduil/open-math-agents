import OMAStatements.S_mo_453275
open OMA.S_mo_453275 Finset

/-!
Proof of mo-453275 (average mean squared error of the pooling estimator
`(1 - w) * own sample mean + w * pooled mean`, and its optimal weight). Classical computation.

Route.
* `second_moment`: for independent square integrable real variables `Y t` with means `ν t` and
  common variance `σ²`, and real coefficients `a t`, `b`:
  `E[(∑ a t * Y t - b)²] = σ² ∑ (a t)² + (∑ a t * ν t - b)²` (variance plus squared bias).
  Variance of a sum of independent variables is the sum of the variances
  (`IndepFun.variance_sum`), `variance_const_mul`, and `variance_eq_sub`.
* `sum_coef`, `sum_coef_sq`: the pooling estimator of group `m`, coordinate `j`, is the linear
  combination of the `M N` variables `X k i j` with coefficient `(1 - w)/N + w/(M N)` when
  `k = m` and `w/(M N)` otherwise; these two lemmas evaluate the sums of the coefficients
  against a family and of their squares.
* `term`: the mean squared error of one coordinate of one group,
  `σ²/N (1 - 2 c w + c w²) + w² (μ m j - μ̄ j)²`.
* `amse_formula`: linearity of the integral over `m` and `j`.
* `quad_min`: the quadratic `V (1 - 2 c w + c w²) + w² z` exceeds its value at
  `w* = c V / (c V + z)` by `(c V + z) (w - w*)²`; the case `c V + z = 0` is treated apart.
-/

namespace OMA.P_mo_453275

open MeasureTheory ProbabilityTheory

lemma second_moment {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ι → Ω → ℝ) (hind : iIndepFun Y P)
    (hL2 : ∀ t, MemLp (Y t) 2 P) (ν : ι → ℝ) (hmean : ∀ t, ∫ ω, Y t ω ∂P = ν t)
    (σ : ℝ) (hvar : ∀ t, variance (Y t) P = σ ^ 2) (a : ι → ℝ) (b : ℝ) :
    Integrable (λ ω ↦ (∑ t, a t * Y t ω - b) ^ 2) P ∧
    ∫ ω, (∑ t, a t * Y t ω - b) ^ 2 ∂P
      = σ ^ 2 * ∑ t, a t ^ 2 + (∑ t, a t * ν t - b) ^ 2 := by
  have hZL2 : ∀ t, MemLp (λ ω ↦ a t * Y t ω) 2 P := λ t ↦ (hL2 t).const_mul (a t)
  have hWL2 : MemLp (λ ω ↦ ∑ t, a t * Y t ω) 2 P :=
    memLp_finsetSum _ (λ t _ ↦ hZL2 t)
  have hUL2 : MemLp (λ ω ↦ ∑ t, a t * Y t ω - b) 2 P := hWL2.sub (memLp_const b)
  refine ⟨hUL2.integrable_sq, ?_⟩
  have hvarW : variance (λ ω ↦ ∑ t, a t * Y t ω) P = σ ^ 2 * ∑ t, a t ^ 2 := by
    have h1 : (λ ω ↦ ∑ t, a t * Y t ω) = ∑ t, (λ ω ↦ a t * Y t ω) := by
      funext ω
      rw [Finset.sum_apply]
    rw [h1, IndepFun.variance_sum (λ t _ ↦ hZL2 t)]
    · rw [mul_sum]
      refine sum_congr rfl (λ t _ ↦ ?_)
      rw [variance_const_mul, hvar]
      ring
    · intro s _ t _ hst
      exact (hind.indepFun hst).comp (measurable_const_mul (a s)) (measurable_const_mul (a t))
  have hmeanW : ∫ ω, (∑ t, a t * Y t ω) ∂P = ∑ t, a t * ν t := by
    rw [integral_finsetSum _ (λ t _ ↦ ((hL2 t).integrable one_le_two).const_mul (a t))]
    refine sum_congr rfl (λ t _ ↦ ?_)
    rw [integral_const_mul, hmean]
  have hmeanU : ∫ ω, (∑ t, a t * Y t ω - b) ∂P = ∑ t, a t * ν t - b := by
    rw [integral_sub (hWL2.integrable one_le_two) (integrable_const b), hmeanW]
    simp
  have hvarU : variance (λ ω ↦ ∑ t, a t * Y t ω - b) P = σ ^ 2 * ∑ t, a t ^ 2 := by
    rw [variance_sub_const hWL2.aestronglyMeasurable, hvarW]
  have h2 := variance_eq_sub hUL2
  rw [hvarU, hmeanU] at h2
  have h3 : (∫ ω, ((λ ω ↦ ∑ t, a t * Y t ω - b) ^ 2) ω ∂P)
      = ∫ ω, (∑ t, a t * Y t ω - b) ^ 2 ∂P := rfl
  linarith

lemma sum_coef {M N : ℕ} (m : Fin M) (A B : ℝ) (f : Fin M → Fin N → ℝ) :
    ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * f t.1 t.2
      = A * ∑ i, f m i + B * ∑ k, ∑ i, f k i := by
  simp [Fintype.sum_prod_type, add_mul, sum_add_distrib, ← mul_sum, ite_mul]

lemma sum_coef_sq {M N : ℕ} (m : Fin M) (A B : ℝ) :
    ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) ^ 2
      = N * (A ^ 2 + 2 * A * B + M * B ^ 2) := by
  have h (k : Fin M) : ((if k=m then A else 0)+B)^2 =
      (if k=m then A^2+2*A*B else 0) + B^2 := by split <;> ring
  rw [Fintype.sum_prod_type, sum_comm]
  simp [h,sum_add_distrib,sum_const]
  ring

section
variable {M N d : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (σ : ℝ) (μ : Fin M → Fin d → ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin M → Fin N → Fin d → Ω → ℝ)
    (hind : ∀ j : Fin d, iIndepFun (λ t : Fin M × Fin N => X t.1 t.2 j) P)
    (hL2 : ∀ m i j, MemLp (X m i j) 2 P)
    (hmean : ∀ m i j, ∫ ω, X m i j ω ∂P = μ m j)
    (hvar : ∀ m i j, variance (X m i j) P = σ ^ 2) (w : ℝ)
include hM hN hind hL2 hmean hvar

lemma term (m : Fin M) (j : Fin d) :
    Integrable (λ ω ↦ (poolEst w X m j ω - μ m j) ^ 2) P ∧
    ∫ ω, (poolEst w X m j ω - μ m j) ^ 2 ∂P =
      σ ^ 2 / N * (1 - 2 * (1 - 1 / (M : ℝ)) * w + (1 - 1 / (M : ℝ)) * w ^ 2)
        + w ^ 2 * (μ m j - (∑ k, μ k j) / M) ^ 2 := by
  have hM' : (M : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.2 (by omega)
  have hN' : (N : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.2 (by omega)
  let A := (1-w)/(N : ℝ)
  let B := w/((M : ℝ)*N)
  have hpt : ∀ ω, poolEst w X m j ω
      = ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * X t.1 t.2 j ω := by
    intro ω
    rw [sum_coef m A B (λ k i ↦ X k i j ω)]
    unfold poolEst grandMean sampleMean
    rw [← sum_div]
    unfold A B
    field_simp
  have hsm := second_moment (λ t : Fin M × Fin N => X t.1 t.2 j) (hind j)
    (λ t ↦ hL2 t.1 t.2 j) (λ t ↦ μ t.1 j) (λ t ↦ hmean t.1 t.2 j) σ
    (λ t ↦ hvar t.1 t.2 j) (λ t ↦ (if t.1 = m then A else 0) + B) (μ m j)
  have hs := sum_coef (N := N) m A B (λ k _ ↦ μ k j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hs
  simp_rw [hpt]
  refine ⟨hsm.1, ?_⟩
  rw [hsm.2, sum_coef_sq, hs]
  unfold A B
  field_simp
  ring

lemma amse_formula :
    amse P μ X w =
      noiseVar d N σ *
          (1 - 2 * poolFrac M * w + poolFrac M * w ^ 2)
        + w ^ 2 * zetaSq μ := by
  have hM' : (M : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.2 (by omega)
  have hN' : (N : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.2 (by omega)
  have hterm := λ m j ↦ term hM hN σ μ X hind hL2 hmean hvar w m j
  unfold amse
  rw [integral_div, integral_finsetSum _
    (λ m _ ↦ integrable_finsetSum _ (λ j _ ↦ (hterm m j).1))]
  have u m := integral_finsetSum (univ : Finset (Fin d)) (λ j _ ↦ (hterm m j).1)
  have v m j := (hterm m j).2
  simp_rw [u,v]
  unfold zetaSq noiseVar poolFrac
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  field_simp

end

lemma quad_min (V c z w : ℝ) (hcV : 0 ≤ c * V) (hz : 0 ≤ z) :
    V * (1 - 2 * c * (c * V / (c * V + z)) + c * (c * V / (c * V + z)) ^ 2)
        + (c * V / (c * V + z)) ^ 2 * z = V - (c * V) ^ 2 / (c * V + z) ∧
    V - (c * V) ^ 2 / (c * V + z) ≤ V * (1 - 2 * c * w + c * w ^ 2) + w ^ 2 * z := by
  rcases eq_or_lt_of_le (add_nonneg hcV hz) with h | h
  · have h1 : c * V = 0 := by linarith
    have h2 : z = 0 := by linarith
    rcases mul_eq_zero.mp h1 with rfl | rfl <;> simp [h2]
  · set D := c * V + z with hd
    constructor <;> field_simp <;> rw [hd]
    · ring
    · nlinarith only [sq_nonneg ((c * V + z) * w - c * V)]

end OMA.P_mo_453275

theorem OMA.solution : type_of% @OMA.S_mo_453275.main := by
  intro M N d hM hN σ μ Ω _ P _ X hind hL2 hmean hvar
  have hf := λ w ↦ OMA.P_mo_453275.amse_formula hM hN σ μ X hind hL2 hmean hvar w
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hc : 0 ≤ poolFrac M :=
    sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < M)).mpr hM1)
  have hV : 0 ≤ noiseVar d N σ := by
    unfold noiseVar
    positivity
  have hz : 0 ≤ zetaSq μ := by
    unfold zetaSq
    positivity
  have hq := λ w ↦ OMA.P_mo_453275.quad_min (noiseVar d N σ)
    (poolFrac M) (zetaSq μ) w (mul_nonneg hc hV) hz
  refine ⟨hf, λ w ↦ ?_, ?_⟩
  · rw [hf, hf]
    unfold optWeight
    linarith [(hq w).1, (hq w).2]
  · rw [hf]
    unfold optWeight
    exact (hq 0).1
