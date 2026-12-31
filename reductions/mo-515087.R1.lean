import OMAStatements.S_mo_515087
import Mathlib

-- Reduction mo-515087.R1 of Algebraicity of limits of solutions of $\prod_{k = 1}^n \bigl(x+f(\zeta^k)\bigr)=1$
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_515087_R1

open Filter Topology
open OMA.S_mo_515087 (IsSolution)

private theorem log_norm_sub_le {u v : ℂ} {d : ℝ} (hd : 0 < d)
    (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) :
    Real.log ‖u‖ - Real.log ‖v‖ ≤ ‖u - v‖ / d := by
  have hup := hd.trans_le hu
  have hvp := hd.trans_le hv
  calc
    Real.log ‖u‖ - Real.log ‖v‖ = Real.log (‖u‖ / ‖v‖) :=
      (Real.log_div hup.ne' hvp.ne').symm
    _ ≤ ‖u‖ / ‖v‖ - 1 := Real.log_le_sub_one_of_pos (div_pos hup hvp)
    _ = (‖u‖ - ‖v‖) / ‖v‖ := by rw [sub_div, div_self hvp.ne']
    _ ≤ ‖u - v‖ / ‖v‖ := by
      exact div_le_div_of_nonneg_right (norm_sub_norm_le u v) hvp.le
    _ ≤ ‖u - v‖ / d := div_le_div_of_nonneg_left (norm_nonneg _) hd hv

private theorem abs_log_norm_sub_le {u v : ℂ} {d : ℝ} (hd : 0 < d)
    (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) :
    |Real.log ‖u‖ - Real.log ‖v‖| ≤ ‖u - v‖ / d := by
  refine abs_le.mpr ⟨?_, log_norm_sub_le hd hu hv⟩
  have h := log_norm_sub_le hd hv hu
  rw [norm_sub_rev] at h
  linarith

private theorem sum_log_eq_zero (p q : Polynomial ℂ) (n : ℕ) (ζ : ℂ) (x : ℝ)
    (hx : IsSolution p q n ζ x) :
    (∑ k : Fin (n + 1), Real.log ‖(x : ℂ) + p.eval (ζ ^ k.val) / q.eval (ζ ^ k.val)‖) = 0 := by
  unfold IsSolution at hx
  have hne (k : Fin (n + 1)) : (x : ℂ) + p.eval (ζ ^ k.val) / q.eval (ζ ^ k.val) ≠ 0 := by
    intro hk
    have hz : (∏ j : Fin (n + 1), ((x : ℂ) + p.eval (ζ ^ j.val) / q.eval (ζ ^ j.val))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk
    rw [hx] at hz
    exact one_ne_zero hz
  rw [← Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (hne k)), ← norm_prod, hx,
    norm_one, Real.log_one]

private theorem continuousOn_factorNorm (p q : Polynomial ℂ) (a : ℝ)
    (hq : ∀ z, Complex.normSq z = 1 → q.eval z ≠ 0) :
    ContinuousOn (fun z : ℂ => ‖(a : ℂ) + p.eval z / q.eval z‖) (Metric.sphere 0 1) := by
  have hden : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q.eval z ≠ 0 := by
    intro z hz
    exact hq z (by simp [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hz])
  exact (continuousOn_const.add (p.continuous.continuousOn.div q.continuous.continuousOn hden)).norm

private theorem log_average_tendsto_zero (p q : Polynomial ℂ) (ζ : ℕ → ℂ)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (n + 1))
    (hq : ∀ z, Complex.normSq z = 1 → q.eval z ≠ 0)
    (x : ℕ → ℝ) (hx : ∀ n, IsSolution p q n (ζ n) (x n))
    (a : ℝ) (ha : Tendsto x atTop (𝓝 a))
    (hno : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (a : ℂ) + p.eval z / q.eval z ≠ 0) :
    Tendsto (fun n => (∑ k : Fin (n + 1),
      Real.log ‖(a : ℂ) + p.eval (ζ n ^ k.val) / q.eval (ζ n ^ k.val)‖) /
      ((n : ℝ) + 1)) atTop (𝓝 0) := by
  let logFactor (b : ℝ) (z : ℂ) := Real.log ‖(b : ℂ) + p.eval z / q.eval z‖
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (show (Metric.sphere (0 : ℂ) 1).Nonempty from ⟨1, by simp⟩)
    (continuousOn_factorNorm p q a hq)
  let d := ‖(a : ℂ) + p.eval z₀ / q.eval z₀‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr (hno z₀ hz₀))
  have hlarge (z : ℂ) (hz : z ∈ Metric.sphere 0 1) :
      2 * d ≤ ‖(a : ℂ) + p.eval z / q.eval z‖ := by
    have h : ‖(a : ℂ) + p.eval z₀ / q.eval z₀‖ ≤ ‖(a : ℂ) + p.eval z / q.eval z‖ := hmin hz
    dsimp [d]
    linarith
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (min d (ε * d))
    (lt_min hd (mul_pos hε hd))
  refine ⟨N, fun n hn => ?_⟩
  have hdist : |x n - a| < min d (ε * d) := by simpa [Real.dist_eq] using hN n hn
  have hpoint (k : Fin (n + 1)) :
      |logFactor a (ζ n ^ k.val) - logFactor (x n) (ζ n ^ k.val)| ≤
        |x n - a| / d := by
    let z := ζ n ^ k.val
    have hz : z ∈ Metric.sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm]
      simp [z, norm_pow, (hζ n).norm'_eq_one (Nat.succ_ne_zero n)]
    let u : ℂ := (a : ℂ) + p.eval z / q.eval z
    let v : ℂ := (x n : ℂ) + p.eval z / q.eval z
    have huv : ‖u - v‖ = |x n - a| := by
      change ‖((a : ℂ) + p.eval z / q.eval z) - ((x n : ℂ) + p.eval z / q.eval z)‖ = _
      rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
    have hu : 2 * d ≤ ‖u‖ := hlarge z hz
    have hv : d ≤ ‖v‖ := by
      have h := norm_sub_norm_le u v
      rw [huv] at h
      linarith [lt_of_lt_of_le hdist (min_le_left d (ε * d))]
    have hlog := abs_log_norm_sub_le (u := u) (v := v) hd (by linarith) hv
    rw [huv] at hlog
    exact hlog
  have hs := sum_log_eq_zero p q n (ζ n) (x n) (hx n)
  have hsum :
      (∑ k : Fin (n + 1), logFactor a (ζ n ^ k.val)) =
        ∑ k : Fin (n + 1), (logFactor a (ζ n ^ k.val) - logFactor (x n) (ζ n ^ k.val)) := by
    change (∑ k : Fin (n + 1), logFactor (x n) (ζ n ^ k.val)) = 0 at hs
    rw [Finset.sum_sub_distrib, hs, sub_zero]
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change dist ((∑ k : Fin (n + 1), logFactor a (ζ n ^ k.val)) / ((n : ℝ) + 1)) 0 < ε
  rw [Real.dist_eq, sub_zero, hsum, abs_div, abs_of_pos hnpos]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ => hpoint k)) hnpos.le).trans_lt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_div_cancel_left₀ _ hnpos.ne']
  exact (div_lt_iff₀ hd).2 (lt_of_lt_of_le hdist (min_le_right d (ε * d)))

/-- The root samples have the normalized angular integral as their limiting mean. -/
def H1 : Prop :=
  ∀ f : ℂ → ℝ, ContinuousOn f (Metric.sphere 0 1) → ∀ ζ : ℕ → ℂ,
    (∀ n, IsPrimitiveRoot (ζ n) (n + 1)) →
    Tendsto (fun n => (∑ k : Fin (n + 1), f (ζ n ^ k.val)) / ((n : ℝ) + 1))
      atTop (𝓝 ((∫ t in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (t * Complex.I))) /
        (2 * Real.pi)))

/-- An isolated zero of the logarithmic mean off the circle image is algebraic. -/
def H2 : Prop :=
  ∀ p q : Polynomial ℂ, (∀ k, IsAlgebraic ℚ (p.coeff k)) →
    (∀ k, IsAlgebraic ℚ (q.coeff k)) →
    (∀ z, Complex.normSq z = 1 → q.eval z ≠ 0) →
    let mean (b : ℝ) := (∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(b : ℂ) + p.eval (Complex.exp (t * Complex.I)) /
        q.eval (Complex.exp (t * Complex.I))‖) / (2 * Real.pi)
    ∀ a : ℝ, (∀ z ∈ Metric.sphere (0 : ℂ) 1, (a : ℂ) + p.eval z / q.eval z ≠ 0) →
      mean a = 0 → (∀ᶠ b in 𝓝[≠] a, mean b ≠ 0) → IsAlgebraic ℚ a

/-- For a singular limit, the bounded real solution counts force algebraicity. -/
def H3 : Prop :=
  ∀ p q : Polynomial ℂ, (∀ k, IsAlgebraic ℚ (p.coeff k)) →
    (∀ k, IsAlgebraic ℚ (q.coeff k)) → (∀ c : ℂ, p ≠ Polynomial.C c * q) →
    (∀ z, Complex.normSq z = 1 → q.eval z ≠ 0) →
    ∀ ζ : ℕ → ℂ, (∀ n, IsPrimitiveRoot (ζ n) (n + 1)) →
    (∃ B : ℕ, ∀ n, ∃ s : Finset ℝ,
      s.card ≤ B ∧ ∀ x, x ∈ s ↔ IsSolution p q n (ζ n) x) →
    ∀ x : ℕ → ℝ, (∀ n, IsSolution p q n (ζ n) (x n)) →
    ∀ a : ℝ, Tendsto x atTop (𝓝 a) →
      (∃ z ∈ Metric.sphere (0 : ℂ) 1, (a : ℂ) + p.eval z / q.eval z = 0) → IsAlgebraic ℚ a

/-- In the regular, non-isolated case the exact products impose more than the mean. -/
def H4 : Prop :=
  ∀ p q : Polynomial ℂ, (∀ k, IsAlgebraic ℚ (p.coeff k)) →
    (∀ k, IsAlgebraic ℚ (q.coeff k)) → (∀ c : ℂ, p ≠ Polynomial.C c * q) →
    (∀ z, Complex.normSq z = 1 → q.eval z ≠ 0) →
    ∀ ζ : ℕ → ℂ, (∀ n, IsPrimitiveRoot (ζ n) (n + 1)) →
    (∃ B : ℕ, ∀ n, ∃ s : Finset ℝ,
      s.card ≤ B ∧ ∀ x, x ∈ s ↔ IsSolution p q n (ζ n) x) →
    ∀ x : ℕ → ℝ, (∀ n, IsSolution p q n (ζ n) (x n)) →
    let mean (b : ℝ) := (∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(b : ℂ) + p.eval (Complex.exp (t * Complex.I)) /
        q.eval (Complex.exp (t * Complex.I))‖) / (2 * Real.pi)
    ∀ a : ℝ, Tendsto x atTop (𝓝 a) →
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, (a : ℂ) + p.eval z / q.eval z ≠ 0) →
      mean a = 0 → ¬ (∀ᶠ b in 𝓝[≠] a, mean b ≠ 0) → IsAlgebraic ℚ a

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_515087.main := by
  intro heq halg hsing hflat p q hp hq hnon hden ζ hζ hbound x hx a ha
  let logFactor (b : ℝ) (z : ℂ) := Real.log ‖(b : ℂ) + p.eval z / q.eval z‖
  let mean (b : ℝ) := (∫ t in (0 : ℝ)..(2 * Real.pi),
    logFactor b (Complex.exp (t * Complex.I))) / (2 * Real.pi)
  by_cases hno : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (a : ℂ) + p.eval z / q.eval z ≠ 0
  · have hlog : ContinuousOn (logFactor a) (Metric.sphere 0 1) :=
      (continuousOn_factorNorm p q a hden).log fun z hz => norm_ne_zero_iff.mpr (hno z hz)
    have hm : mean a = 0 :=
      tendsto_nhds_unique (heq _ hlog ζ hζ) (log_average_tendsto_zero p q ζ hζ hden x hx a ha hno)
    by_cases hiso : ∀ᶠ b in 𝓝[≠] a, mean b ≠ 0
    · exact halg p q hp hq hden a hno hm hiso
    · exact hflat p q hp hq hnon hden ζ hζ hbound x hx a ha hno hm hiso
  · push Not at hno
    exact hsing p q hp hq hnon hden ζ hζ hbound x hx a ha hno

end OMA.R_mo_515087_R1
