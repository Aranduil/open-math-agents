import OMAStatements.S_arxiv_1807_11828
import Mathlib

/-! With `w = λ v`, the sum of the two identities has the integrand `Re q ‖f + w‖² + ‖w‖²`. Lemma `Q` bounds it from below by the triangle inequality
alone, on and off `R` in one statement, with no real and imaginary parts and no use of the bound of `q`. `F` is the Fredholm alternative for
`A = B + compact`, taken at the eigenvalue -1. -/

open MeasureTheory Filter

theorem F {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {A B : X →L[ℂ] X} (b : Function.Bijective B) (k : IsCompactOperator (A - B)) (a : ∀ x, A x = 0 → x = 0) : ∃ e : X ≃L[ℂ] X, ∀ x, e x = A x := by
  let b := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.2 b.1) (LinearMap.range_eq_top.2 b.2)
  obtain h | ⟨u, h⟩ := IsCompactOperator.hasEigenvalue_or_mem_resolventSet (T := (b.symm : X →L[ℂ] X) ∘L (A - B)) (μ := (-1 : ℂ)) (k.clm_comp (b.symm : X →L[ℂ] X)) (by simp)
  · have ⟨x, h⟩ := h.exists_hasEigenvector
    have := h.apply_eq_smul
    simp [b] at this
    exact (h.2 (a x this)).elim
  · refine ⟨(ContinuousLinearEquiv.unitsEquiv ℂ X (-u)).trans b, fun x ↦ ?_⟩
    simp [h, b]

theorem N {D : Type*} [MeasurableSpace D] {μ : Measure D} (f : Lp ℂ 2 μ) : ∫ t, ‖f t‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have := L2.inner_def (𝕜 := ℂ) f f
  simp [inner_self_eq_norm_sq_to_K] at this
  exact_mod_cast this.symm

theorem V {p : ℝ} (C : ℝ) (h : p < 0) {e : ℝ} (l : 0 < e) : ∀ᶠ l in atTop, C * Real.exp (p * √l) < e :=
  (((Real.tendsto_exp_atBot.comp (Real.tendsto_sqrt_atTop.const_mul_atTop_of_neg h)).const_mul C).eventually (gt_mem_nhds (by simpa)))

theorem Q {m s : ℝ} (h : -1 < m) (l : 0 < s) : ∃ k > 0, ∃ K ≥ 0, ∀ (q f v : ℂ) (r e : ℝ), m ≤ q.re → e = ‖f‖ ^ 2 ∨ s ≤ q.re ∧ e = 0 → k * ‖f‖ ^ 2 + k * r ^ 2 * ‖v‖ ^ 2 ≤ (q * ((‖f‖ ^ 2 : ℝ) : ℂ)).re + r * (q * v * starRingEnd ℂ f).re + r * (q * f * starRingEnd ℂ v).re + r ^ 2 * ((1 + q.re) * ‖v‖ ^ 2) + K * e := by
  have ⟨n, p, w, u⟩ : ∃ n, -1 < n ∧ n ≤ 0 ∧ n ≤ m := ⟨min m 0, by simp [h], by simp, by simp⟩
  have o : 0 < 1 + n := by linarith
  have ⟨k, t, i, j⟩ : ∃ k > 0, k ≤ s / 2 ∧ k ≤ (1 + n) / 3 := ⟨min (s / 2) ((1 + n) / 3), by positivity, by simp, by simp⟩
  have ⟨J, N, E⟩ : ∃ J > 0, J * (1 + n) = 2 := ⟨2 / (1 + n), by positivity, by field_simp⟩
  refine ⟨k, t, 2 + J, by positivity, fun q f v r e A B ↦ ?_⟩
  trans q.re * ‖f + r * v‖ ^ 2 + ‖r * v‖ ^ 2 + (2 + J) * e
  on_goal 2 =>
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    linarith
  rw [show k * r ^ 2 * ‖v‖ ^ 2 = k * ‖r * v‖ ^ 2 by simp [mul_pow, mul_assoc]]
  have X := norm_nonneg (f + r * v)
  have b := norm_add_le f (r * v)
  have c := norm_sub_le (f + r * v) (r * v)
  rw [add_sub_cancel_right] at c
  have Z := norm_nonneg f
  generalize ‖f + r * v‖ = x, ‖r * v‖ = y, ‖f‖ = z, q.re = a at *
  obtain B | ⟨d, B⟩ := B <;> subst B
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X b 2) (neg_nonneg.2 w)
    linear_combination this + x ^ 2 * (u.trans A) + J / 4 * sq_nonneg ((1 + n) * y + 2 * n * z) + (z ^ 2 + y ^ 2) * j + y ^ 2 * o / 6 + 11 / 3 * sq_nonneg z + 4 / 3 * z ^ 2 * w + ((1 + n) / 4 * y ^ 2 + n * y * z - (1 - n) * z ^ 2) * E
  · have : z ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    linear_combination k * this + 2 * x ^ 2 * i + x ^ 2 * d + 3 * y ^ 2 * j + y ^ 2 * w

theorem Y {k x y g b : ℝ} (o : 0 < k) (X : 0 ≤ x) (Z : 0 ≤ y) (h : k * x ^ 2 + k * y ^ 2 ≤ g * x + g * y + b) (p : g ≤ k / 4 * x) (q : b ≤ k / 4 * x ^ 2) : x = 0 ∧ y = 0 := by
  have : k * (x ^ 2 + y ^ 2) ≤ 0 := by linear_combination 8 / 3 * (h + x * p + y * p + q + k / 8 * sq_nonneg (x - y)) + 4 / 3 * k * sq_nonneg y
  have := nonpos_of_mul_nonpos_right this o
  constructor <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11828.main := by
  rintro D _ μ R q M m s i X _ _ _ J A B p hR hq hM h1 hm hi his hs - inj ⟨l₁, h₁, hB⟩ hK ⟨C, -, θ, hθ, hp⟩ ⟨c, hc, d, hd, hr⟩ e₁ e₂
  have ⟨k, k0, K, K0, Z⟩ := Q h1 (hi.trans_lt his)
  have u : 0 < k / 4 := by positivity
  have ⟨l₂, h₂⟩ := eventually_atTop.1 ((V C (neg_lt_zero.2 hθ) u).and (V (K * c * |M|) (by linarith : -2 * d < 0) u))
  refine ⟨max l₁ l₂, lt_max_of_lt_left h₁, fun l g ↦ ?_⟩
  have L := (le_max_left ..).trans g
  have l0 := h₁.trans_le L
  refine F (hB l L) (hK l l0) fun x hx ↦ inj ?_
  have ⟨u1, u2⟩ := h₂ l ((le_max_right ..).trans g)
  have P := hp l l0 (J x).2
  have r := hr l l0 x hx
  have e₁ := e₁ l l0 x hx
  have e₂ := e₂ l l0 x hx
  rw [map_zero]
  generalize J x = y at *
  obtain ⟨v, f⟩ := y
  simp only at *
  generalize p l f = g at *
  have n (f : Lp ℂ 2 μ) : Integrable (fun t ↦ ‖f t‖ ^ 2) μ := (Lp.memLp f).integrable_norm_pow two_ne_zero
  have G {h : D → ℂ} (H : Integrable h μ) : Integrable (fun t ↦ q t * h t) μ := H.bdd_mul hq.aestronglyMeasurable (ae_of_all _ hM)
  have I (f g : Lp ℂ 2 μ) : Integrable (fun t ↦ q t * f t * starRingEnd ℂ (g t)) μ := by
    simpa [mul_assoc] using G (L2.integrable_inner (𝕜 := ℂ) g f)
  have a : Integrable (fun t ↦ q t * ((‖f t‖ ^ 2 : ℝ) : ℂ)) μ := G (n f).ofReal
  have b := G (n v).ofReal
  have o {F : D → ℂ} (h : Integrable F μ) : Integrable (fun t ↦ (F t).re) μ ∧ ∫ t, (F t).re ∂μ = (∫ t, F t ∂μ).re := ⟨h.re, integral_re h⟩
  have ⟨_, a⟩ := o a
  have ⟨_, A⟩ := o (I v f)
  have ⟨_, c⟩ := o (I f v)
  have c3 : Integrable (fun t ↦ (1 + (q t).re) * ‖v t‖ ^ 2) μ := ((n v).add b.re).congr (.of_forall fun t ↦ by simp [← Complex.ofReal_pow]; ring)
  have c4 := (n f).indicator hR.compl
  have := integral_mono (μ := μ) (by fun_prop) (by fun_prop) fun t ↦ Z (q t) (f t) (v t) l (Rᶜ.indicator (fun t ↦ ‖f t‖ ^ 2) t) (hm t) (by by_cases h : t ∈ R <;> simp [h, hs])
  rw [integral_add, integral_add, integral_add, integral_add, integral_add] at this <;> try fun_prop
  simp only [integral_const_mul, integral_indicator hR.compl, N, a, A, c, e₁] at this
  have S (h : Lp ℂ 2 μ) : -(∫ t, g t * starRingEnd ℂ (h t) ∂μ).re ≤ ‖g‖ * ‖h‖ := by
    have := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm h g))
    simpa [L2.inner_def, mul_comm] using this
  have w : ∫ t in R, |(q t).re| * ‖f t‖ ^ 2 ∂μ ≤ |M| * ‖f‖ ^ 2 := by
    rw [← N, ← integral_const_mul]
    exact (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) ((n f).const_mul _).integrableOn (.of_forall fun t ↦ mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans ((hM t).trans (le_abs_self M))) (sq_nonneg _))).trans (setIntegral_le_integral ((n f).const_mul _) (.of_forall fun _ ↦ by positivity))
  simp at this e₂
  have B : K * ∫ t in Rᶜ, ‖f t‖ ^ 2 ∂μ ≤ k / 4 * ‖f‖ ^ 2 := by
    grw [r, w, ← u2]
    exact (by ring : _ = _).le
  have ⟨x, y⟩ := Y (g := ‖g‖) k0 (norm_nonneg f) (mul_nonneg l0.le (norm_nonneg v)) (by linear_combination this + S f + l * S v + l * e₂) (by grw [P, u1]) B
  simp_all [l0.ne']
