import OMAStatements.S_arxiv_2407_11739_c2
import Mathlib

/-!
Proof outline. Write q = 1/(α - 1) > 1, so α = (1 + q)/q and q^(2N) = 2Nα + 1.
The upper bound uses the certificate of J. Kim (arXiv 2412.04427) at strong convexity 0 and
this step: function-value multipliers of rank one, kept as a running weighted aggregate of
the plus-form interpolation inequalities f(y) - |∇f(y)|²/2 versus the points x_i, plus the
inequality with the minimizer. The quadratic remainder is handled step by step: a potential
in x_k - x* and the running aggregate point decreases at each step up to one square with a
nonnegative weight. The scalar coefficients have closed forms in q, N and q^(2m); their
step identities are checked by field_simp and ring, and their signs come from discrete
concavity (chord lemma) of 2m - κ(q^(2m) - 1) and of log(q^(2m)(N + κ - m)/(N + κ + m)),
κ = q/(1 + q). The lower bounds use the quadratic and Huber examples of Lemma 1 of
arXiv 2407.11739 (adapted from faddat's parent proof, pull request 208802).
-/

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

noncomputable def e0 (d : ℕ) : Vec d := EuclideanSpace.single 0 1

lemma e0_apply (d : ℕ) : (e0 d) 0 = 1 := by simp [e0]

lemma norm_e0 (d : ℕ) : ‖e0 d‖ = 1 := by simp [e0]

noncomputable def c0L (d : ℕ) : Vec d →ₗ[ℝ] ℝ where
  toFun y := y 0
  map_add' a b := by simp
  map_smul' c a := by simp

noncomputable def c0 (d : ℕ) : Vec d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (c0L d)

lemma c0_apply (d : ℕ) (y : Vec d) : c0 d y = y 0 := rfl

lemma hasGrad {d : ℕ} {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (y : Vec d) :
    HasGradientAt (fun y : Vec d => g (y 0)) (g' (y 0) • e0 d) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : HasFDerivAt (fun y : Vec d => y 0) (c0 d) y := (c0 d).hasFDerivAt
  have := (hg (y 0)).comp_hasFDerivAt y hp
  have e : InnerProductSpace.toDual ℝ (Vec d) (g' (y 0) • e0 d) = g' (y 0) • c0 d := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, e0, inner_smul_left, EuclideanSpace.inner_single_left]
    simp [c0_apply]
  rw [e]
  exact this

lemma lift {d : ℕ} (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hmono : Monotone g')
    (hlip : ∀ a b, |g' a - g' b| ≤ |a - b|) (hmin : ∀ t, g 0 ≤ g t) (h : ℝ) (n : ℕ) :
    Admissible (fun y : Vec d => g (y 0)) 0 ∧ ‖e0 d - 0‖ = 1 ∧
      g ((iterate (fun y : Vec d => g (y 0)) h (e0 d) n) 0) =
        g ((fun t => t - h * g' t)^[n] 1) := by
  have hG := hasGrad (d := d) hg
  have hgrad : gradient (fun y : Vec d => g (y 0)) = fun y => g' (y 0) • e0 d := by
    funext y; exact (hG y).gradient
  refine ⟨⟨fun y => (hG y).differentiableAt, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hderiv : deriv g = g' := funext fun t => (hg t).deriv
    have hc : ConvexOn ℝ Set.univ g :=
      Monotone.convexOn_univ_of_deriv (fun t => (hg t).differentiableAt) (by rw [hderiv]; exact hmono)
    have := hc.comp_linearMap (c0L d)
    rw [Set.preimage_univ] at this
    exact this
  · rw [hgrad]
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    calc |g' (a 0) - g' (b 0)| ≤ |a 0 - b 0| := hlip _ _
      _ = ‖(a - b) 0‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖a - b‖ := PiLp.norm_apply_le _ _
      _ = _ := by simp
  · intro y; simpa using hmin (y 0)
  · simp [norm_e0]
  · congr 1
    have key : ∀ k, (fun y : Vec d => y - h • gradient (fun y : Vec d => g (y 0)) y)^[k] (e0 d) =
        ((fun t => t - h * g' t)^[k] 1) • e0 d := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hgrad]
        simp only [PiLp.smul_apply, e0_apply, smul_eq_mul, mul_one]
        rw [smul_smul, ← sub_smul]
    unfold iterate
    rw [key]
    simp [e0_apply]

lemma quad_hasDeriv (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
  exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)

lemma quad_iter (h : ℝ) (n : ℕ) : (fun t : ℝ => t - h * t)^[n] 1 = (1 - h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; ring

noncomputable def hub (δ : ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, min s δ

lemma hub_cont (δ : ℝ) : Continuous fun s : ℝ => min s δ := continuous_id.min continuous_const

lemma hub_hasDeriv (δ t : ℝ) : HasDerivAt (hub δ) (min t δ) t :=
  ((hub_cont δ).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma hub_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ hub δ t := by
  unfold hub
  rcases le_total 0 t with ht | ht
  · apply intervalIntegral.integral_nonneg ht
    intro u hu; exact le_min hu.1 hδ.le
  · rw [intervalIntegral.integral_symm]
    have : ∫ s in t..0, min s δ ≤ ∫ s in t..0, (0:ℝ) := by
      apply intervalIntegral.integral_mono_on ht
      · exact (hub_cont δ).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro u hu; exact (min_le_left _ _).trans hu.2
    simp at this
    linarith

lemma hub_val {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ t) : hub δ t = δ * t - δ ^ 2 / 2 := by
  unfold hub
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hub_cont δ).intervalIntegrable 0 δ)
    ((hub_cont δ).intervalIntegrable δ t)]
  have h1 : ∫ s in (0:ℝ)..δ, min s δ = ∫ s in (0:ℝ)..δ, s := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hδ.le] at hu
    exact min_eq_left hu.2
  have h2 : ∫ s in δ..t, min s δ = ∫ s in δ..t, δ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    exact min_eq_right hu.1
  rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma hub_lip (δ a b : ℝ) : |min a δ - min b δ| ≤ |a - b| := by
  have := abs_min_sub_min_le_max a δ b δ
  simpa using this

lemma hub_iter {δ h : ℝ} (n : ℕ) (hgood : ∀ k < n, δ ≤ 1 - k * h * δ) :
    ∀ k ≤ n, (fun t : ℝ => t - h * min t δ)^[k] 1 = 1 - k * h * δ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), min_eq_right (hgood k (by omega))]
    push_cast; ring

/-- The root: existence and uniqueness. -/
lemma root_unique (n : ℕ) (hn : 1 ≤ n) :
    ∃! α : ℝ, 1 ≤ α ∧ (α - 1) ^ (2 * n) * (2 * (n : ℝ) * α + 1) = 1 := by
  set G : ℝ → ℝ := fun α => (α - 1) ^ (2 * n) * (2 * (n : ℝ) * α + 1)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have mono : ∀ a b : ℝ, 1 ≤ a → a < b → G a < G b := by
    intro a b ha hab
    have h1 : (a - 1) ^ (2 * n) < (b - 1) ^ (2 * n) :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    have h2 : 2 * (n : ℝ) * a + 1 < 2 * (n : ℝ) * b + 1 := by nlinarith
    have h3 : 0 ≤ (a - 1) ^ (2 * n) := pow_nonneg (by linarith) _
    have h4 : 0 < 2 * (n : ℝ) * a + 1 := by nlinarith
    show (a - 1) ^ (2 * n) * (2 * (n : ℝ) * a + 1) < (b - 1) ^ (2 * n) * (2 * (n : ℝ) * b + 1)
    calc (a - 1) ^ (2 * n) * (2 * (n : ℝ) * a + 1)
        ≤ (a - 1) ^ (2 * n) * (2 * (n : ℝ) * b + 1) := by
          exact mul_le_mul_of_nonneg_left h2.le h3
      _ < (b - 1) ^ (2 * n) * (2 * (n : ℝ) * b + 1) := by
          exact mul_lt_mul_of_pos_right h1 (by linarith)
  have hc : ContinuousOn G (Set.Icc 1 2) := by
    apply Continuous.continuousOn; fun_prop
  have h1 : G 1 = 0 := by simp [G]; omega
  have h2 : 1 ≤ G 2 := by
    simp only [G]; norm_num
  obtain ⟨α, hα, hαv⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc
    (show (1:ℝ) ∈ Set.Icc (G 1) (G 2) by rw [h1]; exact ⟨by norm_num, h2⟩)
  refine ⟨α, ⟨hα.1, hαv⟩, ?_⟩
  rintro β ⟨hβ, hβv⟩
  rcases lt_trichotomy β α with h | h | h
  · have := mono β α hβ h; simp only [G] at this hαv; linarith
  · exact h
  · have := mono α β hα.1 h; simp only [G] at this hαv; linarith

end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

lemma root_pow (n : ℕ) (α : ℝ) : (1 - α) ^ (2 * n) = (α - 1) ^ (2 * n) := by
  rw [pow_mul, pow_mul, show (1 - α) ^ 2 = (α - 1) ^ 2 by ring]

lemma attained (d n : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (hR : (α - 1) ^ (2 * n) * (2 * (n : ℝ) * α + 1) = 1) :
    ∃ (f : Vec d → ℝ) (x xs : Vec d), Admissible f xs ∧ ‖x - xs‖ = 1 ∧
      f (iterate f α x n) - f xs = 1 / (2 * (2 * (n : ℝ) * α + 1)) := by
  obtain ⟨h1, h2, h3⟩ := lift (d := d) (fun t => t ^ 2 / 2) (fun t => t) quad_hasDeriv
    monotone_id (fun a b => le_rfl) (fun t => by nlinarith [sq_nonneg t]) α n
  refine ⟨fun y : Vec d => (y 0) ^ 2 / 2, e0 d, 0, h1, h2, ?_⟩
  beta_reduce at h3 ⊢
  rw [h3, quad_iter]
  simp only [PiLp.zero_apply]
  have hD : (0:ℝ) < 2 * (n:ℝ) * α + 1 := by positivity
  rw [← pow_mul, mul_comm n 2, root_pow]
  field_simp
  linarith

lemma strict (d n : ℕ) (hn : 1 ≤ n) (α h : ℝ) (hα : 1 ≤ α)
    (hR : (α - 1) ^ (2 * n) * (2 * (n : ℝ) * α + 1) = 1) (hne : h ≠ α) :
    ∃ (f : Vec d → ℝ) (x xs : Vec d), Admissible f xs ∧ ‖x - xs‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * α + 1)) < f (iterate f h x n) - f xs := by
  have hD : (0:ℝ) < 2 * (n:ℝ) * α + 1 := by positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hne with hh | hh
  · -- Huber
    set δ : ℝ := 1 / (2 * (n:ℝ) * α + 1) with hδdef
    have hδ : 0 < δ := by positivity
    have hδmul : δ * (2 * (n:ℝ) * α + 1) = 1 := by rw [hδdef]; field_simp
    have hkh : ∀ k : ℕ, k ≤ n → (k:ℝ) * h ≤ n * α := by
      intro k hk
      have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
      rcases le_total h 0 with h0 | h0
      · have : (k:ℝ) * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
        have : (0:ℝ) ≤ n * α := by positivity
        linarith
      · exact mul_le_mul hk' hh.le h0 (by positivity)
    have hgood : ∀ k : ℕ, k ≤ n → δ ≤ 1 - k * h * δ := by
      intro k hk
      have := mul_le_mul_of_nonneg_right (hkh k hk) hδ.le
      nlinarith
    obtain ⟨h1, h2, h3⟩ := lift (d := d) (hub δ) (fun t => min t δ) (hub_hasDeriv δ)
      (fun a b hab => min_le_min_right δ hab) (hub_lip δ)
      (fun t => by rw [show hub δ 0 = 0 by simp [hub]]; exact hub_nonneg hδ t) h n
    refine ⟨fun y : Vec d => hub δ (y 0), e0 d, 0, h1, h2.le, ?_⟩
    beta_reduce at h3 ⊢
    rw [h3, hub_iter n (fun k hk => hgood k hk.le) n le_rfl, hub_val hδ (hgood n le_rfl)]
    simp only [PiLp.zero_apply]
    rw [show hub δ 0 = 0 by simp [hub]]
    have hR' : 1 / (2 * (2 * (n:ℝ) * α + 1)) = δ / 2 := by rw [hδdef]; field_simp
    rw [hR']
    have hpos : 0 < (n:ℝ) * δ ^ 2 * (α - h) := by
      have : 0 < α - h := by linarith
      positivity
    nlinarith
  · -- quadratic
    obtain ⟨h1, h2, h3⟩ := lift (d := d) (fun t => t ^ 2 / 2) (fun t => t) quad_hasDeriv
      monotone_id (fun a b => le_rfl) (fun t => by nlinarith [sq_nonneg t]) h n
    refine ⟨fun y : Vec d => (y 0) ^ 2 / 2, e0 d, 0, h1, h2.le, ?_⟩
    beta_reduce at h3 ⊢
    rw [h3, quad_iter]
    simp only [PiLp.zero_apply]
    have hsq : (α - 1) ^ 2 < (1 - h) ^ 2 := by nlinarith
    have := pow_lt_pow_left₀ hsq (sq_nonneg _) (show n ≠ 0 by omega)
    rw [← pow_mul, ← pow_mul] at this
    have e : ((1 - h) ^ n) ^ 2 = (1 - h) ^ (2 * n) := by rw [← pow_mul, mul_comm]
    rw [e]
    have hr : 1 / (2 * (2 * (n:ℝ) * α + 1)) = (α - 1) ^ (2 * n) / 2 := by
      field_simp; linarith
    rw [hr]
    have e2 : (1 - h) ^ (2 * n) = (1 - h) ^ (2 * n) := rfl
    rw [mul_comm 2 n] at this ⊢
    simp only [zero_pow (show 2 ≠ 0 by norm_num), zero_div, sub_zero]
    linarith

end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2
section interp
variable {d : ℕ}

lemma inner_grad (f : Vec d → ℝ) (x v : Vec d) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma line_hasDeriv {f : Vec d → ℝ} (hd : Differentiable ℝ f) (y v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (y + s • v)) (inner ℝ (gradient f (y + t • v)) v) t := by
  have hF := (hd (y + t • v)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have := hF.comp_hasDerivAt t hl
  rw [inner_grad]
  exact this

lemma descent {f : Vec d → ℝ} (hd : Differentiable ℝ f)
    (hL : LipschitzWith 1 (gradient f)) (y z : Vec d) :
    f z ≤ f y + inner ℝ (gradient f y) (z - y) + ‖z - y‖ ^ 2 / 2 := by
  set v := z - y with hv
  let ψ : ℝ → ℝ := fun s => f (y + s • v) - s * inner ℝ (gradient f y) v - s ^ 2 / 2 * ‖v‖ ^ 2
  have hψ : ∀ t, HasDerivAt ψ (inner ℝ (gradient f (y + t • v)) v - inner ℝ (gradient f y) v
      - t * ‖v‖ ^ 2) t := by
    intro t
    have h1 := line_hasDeriv hd y v t
    have h2 := (hasDerivAt_id t).mul_const (inner ℝ (gradient f y) v)
    have h3 := ((hasDerivAt_pow 2 t).div_const 2).mul_const (‖v‖ ^ 2)
    have h := (h1.sub h2).sub h3
    have e : inner ℝ (gradient f (y + t • v)) v - 1 * inner ℝ (gradient f y) v
        - (2:ℕ) * t ^ (2 - 1) / 2 * ‖v‖ ^ 2 =
        inner ℝ (gradient f (y + t • v)) v - inner ℝ (gradient f y) v - t * ‖v‖ ^ 2 := by
      norm_num
    rw [e] at h
    exact h
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope ψ _ (zero_lt_one)
    (fun t _ => (hψ t).continuousAt.continuousWithinAt) (fun t _ => hψ t)
  have hc0 : 0 < c := hc.1
  have key : inner ℝ (gradient f (y + c • v)) v - inner ℝ (gradient f y) v - c * ‖v‖ ^ 2 ≤ 0 := by
    have hlip : ‖gradient f (y + c • v) - gradient f y‖ ≤ c * ‖v‖ := by
      have := hL.norm_sub_le (y + c • v) y
      simpa [norm_smul, abs_of_pos hc0] using this
    have hin : inner ℝ (gradient f (y + c • v) - gradient f y) v ≤
        ‖gradient f (y + c • v) - gradient f y‖ * ‖v‖ := real_inner_le_norm _ _
    rw [inner_sub_left] at hin
    nlinarith [norm_nonneg v]
  rw [hcd] at key
  have e1 : ψ 1 = f z - inner ℝ (gradient f y) v - ‖v‖ ^ 2 / 2 := by
    simp [ψ, hv]; ring
  have e0 : ψ 0 = f y := by simp [ψ]
  rw [e1, e0] at key
  have : f z - inner ℝ (gradient f y) v - ‖v‖ ^ 2 / 2 - f y ≤ 0 := by simpa using key
  linarith

lemma first_order {f : Vec d → ℝ} (hd : Differentiable ℝ f)
    (hc : ConvexOn ℝ Set.univ f) (y z : Vec d) :
    f y + inner ℝ (gradient f y) (z - y) ≤ f z := by
  set v := z - y with hv
  have hφ : ConvexOn ℝ Set.univ (fun s : ℝ => f (y + s • v)) := by
    have h := hc.comp_affineMap (AffineMap.lineMap y z)
    rw [Set.preimage_univ] at h
    refine h.congr ?_
    intro s _
    simp only [Function.comp, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hv]
    rw [add_comm]
  have := hφ.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (by simpa using line_hasDeriv hd y v 0)
  rw [slope_def_field] at this
  have e : y + (1:ℝ) • v = z := by simp [hv]
  simp only [e, zero_smul, add_zero, sub_zero, div_one] at this
  rw [inner_grad]
  linarith

/-- Interpolation inequality for a convex function with 1-Lipschitz gradient. -/
lemma interp {f : Vec d → ℝ} (hd : Differentiable ℝ f) (hc : ConvexOn ℝ Set.univ f)
    (hL : LipschitzWith 1 (gradient f)) (x y : Vec d) :
    f x + inner ℝ (gradient f x) (y - x) + ‖gradient f y - gradient f x‖ ^ 2 / 2 ≤ f y := by
  set u := gradient f y - gradient f x with hu
  set z := y - u with hz
  have h1 := first_order hd hc x z
  have h2 := descent hd hL y z
  have e1 : z - x = (y - x) - u := by simp [hz]; abel
  have e2 : z - y = -u := by simp [hz]
  rw [e1, inner_sub_right] at h1
  rw [e2, inner_neg_right, norm_neg] at h2
  have e3 : inner ℝ (gradient f y) u - inner ℝ (gradient f x) u = ‖u‖ ^ 2 := by
    rw [← inner_sub_left, ← hu, real_inner_self_eq_norm_sq]
  linarith
end interp
end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

section coeffs
variable (N : ℕ) (q : ℝ)

noncomputable def kap : ℝ := q / (1 + q)
noncomputable def Ef (m : ℕ) : ℝ := (((N:ℝ) - m + kap q) * (q ^ (2*m) - 1) - 2 * m) / (1 + q)
noncomputable def Kf (m : ℕ) : ℝ := ((N:ℝ) + m + Ef N q m) / ((N:ℝ) - m + 1)
noncomputable def Bf (m : ℕ) : ℝ := Ef N q m / ((N:ℝ) - m)
noncomputable def Af (m : ℕ) : ℝ := Kf N q m - Bf N q m
noncomputable def cf (m : ℕ) : ℝ :=
  ((N:ℝ) - m) * (Kf N q m - q * Bf N q m) / (2 * ((N:ℝ) - m + 1))
noncomputable def alf (m : ℕ) : ℝ := 1 / (2 * q ^ (2*m))
noncomputable def bef (m : ℕ) : ℝ := -q/2 + q*(1+q)*Kf N q (m+1) / (2 * q^(2*(m+1)))
noncomputable def gaf (m : ℕ) : ℝ :=
  -q * Kf N q (m+1) - cf N q (m+1) + (1+q)^2 * Kf N q (m+1)^2 / (2*q^(2*(m+1)))

variable {N q}

lemma E1 (hq : 1 < q) (m : ℕ) : alf q m * (-1/q)^2 = alf q (m+1) := by
  have : q ≠ 0 := by linarith
  simp only [alf]; rw [show 2*(m+1) = 2*m+2 by ring, pow_add]; field_simp

lemma E2 (hq : 1 < q) (m : ℕ) :
    -2 * alf q m * (-1/q) * ((1+q)/q) * Kf N q (m+1) + 2 * bef N q m * (-1/q) = 1 := by
  have : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  simp only [alf, bef]; rw [show 2*(m+1) = 2*m+2 by ring, pow_add]; field_simp; ring

lemma E4 (hq : 1 < q) (m : ℕ) :
    alf q m * ((1+q)/q)^2 * Kf N q (m+1)^2 - 2 * bef N q m * ((1+q)/q) * Kf N q (m+1)
      + gaf N q m = Kf N q (m+1) - cf N q (m+1) := by
  have : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  simp only [alf, bef, gaf]; rw [show 2*(m+1) = 2*m+2 by ring, pow_add]; field_simp; ring

lemma E3 (hq : 1 < q) (m : ℕ) (hm : m + 2 ≤ N) :
    -2 * alf q m * (-1/q) * ((1+q)/q) * Af N q (m+1) + 2 * bef N q m * (-1/q)
      = 2 * bef N q (m+1) := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hN : (N:ℝ) - m - 1 ≠ 0 := by
    have : ((m:ℝ) + 2) ≤ N := by exact_mod_cast hm
    linarith
  have hN2 : (N:ℝ) - m ≠ 0 := by
    have : ((m:ℝ) + 2) ≤ N := by exact_mod_cast hm
    linarith
  have hx : q ^ (2*m) ≠ 0 := pow_ne_zero _ hq0
  simp only [alf, bef, Af, Kf, Bf, Ef, kap]
  rw [show 2*(m+1+1) = 2*m+2+2 by ring, show 2*(m+1) = 2*m+2 by ring, pow_add, pow_add]
  push_cast
  have e1 : (N:ℝ) - (m+1) + 1 = N - m := by ring
  have e2 : (N:ℝ) - (m+1) = N - m - 1 := by ring
  have e3 : (N:ℝ) - (m+1+1) + 1 = N - m - 1 := by ring
  rw [e1, e2, e3]
  field_simp
  ring

lemma E5 (hq : 1 < q) (m : ℕ) (hm : m + 2 ≤ N) :
    2 * alf q m * ((1+q)/q)^2 * Kf N q (m+1) * Af N q (m+1)
      - 2 * bef N q m * ((1+q)/q) * (Kf N q (m+1) + Af N q (m+1)) + 2 * gaf N q m
      = Af N q (m+1) + 2 * cf N q (m+1) * (1 / ((N:ℝ) - (m+1:ℕ))) := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hm' : ((m:ℝ) + 2) ≤ N := by exact_mod_cast hm
  have hN : (N:ℝ) - m - 1 ≠ 0 := by linarith
  have hN2 : (N:ℝ) - m ≠ 0 := by linarith
  have hx : q ^ (2*m) ≠ 0 := pow_ne_zero _ hq0
  simp only [alf, bef, gaf, cf, Af, Kf, Bf, Ef, kap]
  rw [show 2*(m+1) = 2*m+2 by ring, pow_add]
  push_cast
  have e1 : (N:ℝ) - (m+1) + 1 = N - m := by ring
  have e2 : (N:ℝ) - (m+1) = N - m - 1 := by ring
  rw [e1, e2]
  field_simp
  ring

lemma E6 (hq : 1 < q) (m : ℕ) (hm : m + 3 ≤ N) :
    alf q m * ((1+q)/q)^2 * Af N q (m+1)^2 - 2 * bef N q m * ((1+q)/q) * Af N q (m+1)
      + gaf N q m = gaf N q (m+1) - cf N q (m+1) * (1 / ((N:ℝ) - (m+1:ℕ)))^2 := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hm' : ((m:ℝ) + 3) ≤ N := by exact_mod_cast hm
  have hN : (N:ℝ) - m - 1 ≠ 0 := by linarith
  have hN2 : (N:ℝ) - m ≠ 0 := by linarith
  have hN3 : (N:ℝ) - m - 2 ≠ 0 := by linarith
  have hx : q ^ (2*m) ≠ 0 := pow_ne_zero _ hq0
  simp only [alf, bef, gaf, cf, Af, Kf, Bf, Ef, kap]
  rw [show 2*(m+1+1) = 2*m+2+2 by ring, show 2*(m+1) = 2*m+2 by ring, pow_add, pow_add]
  push_cast
  have e1 : (N:ℝ) - (m+1) + 1 = N - m := by ring
  have e2 : (N:ℝ) - (m+1) = N - m - 1 := by ring
  have e3 : (N:ℝ) - (m+1+1) + 1 = N - m - 1 := by ring
  have e4 : (N:ℝ) - (m+1+1) = N - m - 2 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

lemma E6' (hq : 1 < q) (m : ℕ) (hm : m + 2 = N)
    (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    alf q m * ((1+q)/q)^2 * Af N q (m+1)^2 - 2 * bef N q m * ((1+q)/q) * Af N q (m+1)
      + gaf N q m = gaf N q (m+1) - cf N q (m+1) * (1 / ((N:ℝ) - (m+1:ℕ)))^2 := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  subst hm
  have hx : q ^ (2*m) ≠ 0 := pow_ne_zero _ hq0
  simp only [alf, bef, gaf, cf, Af, Kf, Bf, Ef, kap] at hroot ⊢
  rw [show 2*(m+1+1) = 2*m+2+2 by ring, show 2*(m+1) = 2*m+2 by ring, pow_add, pow_add]
  rw [show 2*(m+2) = 2*m+2+2 by ring, pow_add, pow_add] at hroot
  push_cast at hroot ⊢
  have e1 : ((m:ℝ) + 2) - (m+1) + 1 = 2 := by ring
  have e2 : ((m:ℝ) + 2) - (m+1) = 1 := by ring
  have e3 : ((m:ℝ) + 2) - (m+1+1) + 1 = 1 := by ring
  have e4 : ((m:ℝ) + 2) - (m+1+1) = 0 := by ring
  rw [e1, e2, e3, e4]
  simp only [div_zero, mul_zero, zero_mul, sub_zero, zero_div]
  field_simp at hroot ⊢
  linear_combination (4 * q ^ 5 * (q ^ (2*m)) ^ 2) * hroot
end coeffs
end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

lemma chord {u : ℕ → ℝ} {L : ℕ} (hd : ∀ i, i + 2 ≤ L → u (i+2) - u (i+1) ≤ u (i+1) - u i)
    (m : ℕ) (hm : m ≤ L) : ((L:ℝ) - m) * u 0 + m * u L ≤ L * u m := by
  set d : ℕ → ℝ := fun i => u (i+1) - u i with hdd
  have anti : ∀ i j, i ≤ j → j + 1 ≤ L → d j ≤ d i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have := hd j (by omega)
      have h2 := ih (by omega)
      simp only [hdd] at this h2 ⊢
      linarith
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set D := d k
  have h1 : ((k:ℝ) + 1) * D ≤ u (k+1) - u 0 := by
    have e : u (k+1) - u 0 = ∑ i ∈ Finset.range (k+1), d i := by
      rw [Finset.sum_range_sub (fun i => u i)]
    rw [e]
    have := Finset.card_nsmul_le_sum (Finset.range (k+1)) d D
      (fun i hi => anti i k (by simp at hi; omega) (by omega))
    simpa using this
  have h2 : u L - u (k+1) ≤ ((L:ℝ) - (k+1)) * D := by
    have e : u L - u (k+1) = ∑ i ∈ Finset.range (L - (k+1)), d (k + 1 + i) := by
      have := Finset.sum_range_sub (fun i => u (k + 1 + i)) (L - (k+1))
      rw [show k + 1 + (L - (k+1)) = L by omega] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hdd]
      rw [show k + 1 + (i+1) = k + 1 + i + 1 by ring]
    rw [e]
    have := Finset.sum_le_card_nsmul (Finset.range (L - (k+1))) (fun i => d (k+1+i)) D
      (fun i hi => anti k (k+1+i) (by omega) (by simp at hi; omega))
    have hc : ((L - (k+1) : ℕ) : ℝ) = (L:ℝ) - (k+1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simpa [hc] using this
  have hLk : (0:ℝ) ≤ (L:ℝ) - (k+1) := by
    have : ((k:ℝ) + 1) ≤ L := by exact_mod_cast hm
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hLk
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)
  push_cast
  nlinarith

section pos
variable {N : ℕ} {q : ℝ}

noncomputable def Tf (q : ℝ) (m : ℕ) : ℝ := 2 * m - kap q * (q ^ (2*m) - 1)

lemma kap_pos (hq : 1 < q) : 0 < kap q := by unfold kap; apply div_pos <;> linarith

lemma T_conc (hq : 1 < q) (s : ℕ) : ∀ i, i + 2 ≤ N →
    Tf q (s + (i+2)) - Tf q (s + (i+1)) ≤ Tf q (s + (i+1)) - Tf q (s + i) := by
  intro i _
  have hk := kap_pos hq
  simp only [Tf]
  rw [show 2 * (s + (i+2)) = 2*(s+i) + 4 by ring, show 2 * (s + (i+1)) = 2*(s+i) + 2 by ring,
    pow_add, pow_add]
  push_cast
  have hx : 1 ≤ q ^ (2*(s+i)) := one_le_pow₀ (by linarith)
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ (by linarith)
  have : q ^ 4 = q^2 * q^2 := by ring
  rw [this]
  nlinarith [mul_pos hk (by linarith : (0:ℝ) < q^(2*(s+i))), mul_nonneg (sub_nonneg.2 hq2) (sub_nonneg.2 hq2)]

lemma T_zero : Tf q 0 = 0 := by simp [Tf]

lemma T_N (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) : Tf q N = 0 := by
  simp only [Tf]; linarith

lemma T_nonneg (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (m : ℕ) (hm : m ≤ N) : 0 ≤ Tf q m := by
  have := chord (u := fun i => Tf q (0 + i)) (L := N) (T_conc hq 0) m hm
  simp only [zero_add] at this
  rw [T_zero, T_N hroot] at this
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  nlinarith

lemma T_step (hq : 1 < q) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (m : ℕ) (hm : m + 1 ≤ N) : ((N:ℝ) - (m+1)) * Tf q m ≤ ((N:ℝ) - m) * Tf q (m+1) := by
  have hc := T_conc (N := N - m) hq m
  have := chord (u := fun i => Tf q (m + i)) (L := N - m) hc 1 (by omega)
  simp only [add_zero, show m + (N - m) = N by omega] at this
  rw [T_N hroot] at this
  have e : ((N - m : ℕ) : ℝ) = (N:ℝ) - m := by rw [Nat.cast_sub (by omega)]
  rw [e] at this
  push_cast at this
  linarith

noncomputable def rf (N : ℕ) (q : ℝ) (m : ℕ) : ℝ :=
  q ^ (2*m) * ((N:ℝ) + kap q - m) / ((N:ℝ) + kap q + m)

lemma rf_pos (hq : 1 < q) (m : ℕ) (hm : m ≤ N) : 0 < rf N q m := by
  have hk := kap_pos hq
  have : (m:ℝ) ≤ N := by exact_mod_cast hm
  unfold rf
  apply div_pos
  · apply mul_pos (pow_pos (by linarith) _); linarith
  · positivity

lemma rf_conc (hq : 1 < q) : ∀ i, i + 2 ≤ N →
    Real.log (rf N q (i+2)) - Real.log (rf N q (i+1)) ≤
      Real.log (rf N q (i+1)) - Real.log (rf N q i) := by
  intro i hi
  have hk := kap_pos hq
  have h0 := rf_pos (N := N) hq i (by omega)
  have h1 := rf_pos (N := N) hq (i+1) (by omega)
  have h2 := rf_pos (N := N) hq (i+2) (by omega)
  suffices h : Real.log (rf N q (i+2) * rf N q i) ≤ Real.log (rf N q (i+1) ^ 2) by
    rw [Real.log_mul h2.ne' h0.ne', Real.log_pow] at h
    push_cast at h
    linarith
  apply Real.log_le_log (mul_pos h2 h0)
  have hi' : (i:ℝ) + 2 ≤ N := by exact_mod_cast hi
  set a : ℝ := (N:ℝ) + kap q - i - 1 with ha
  set b : ℝ := (N:ℝ) + kap q + i + 1 with hb
  have ha1 : 1 < a := by rw [ha]; linarith
  have hba : a ≤ b := by rw [ha, hb]; have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have e2 : rf N q (i+2) = q ^ (2*i) * q^4 * (a - 1) / (b + 1) := by
    simp only [rf]; rw [show 2*(i+2) = 2*i + 4 by ring, pow_add]; push_cast
    rw [ha, hb]; ring_nf
  have e1 : rf N q (i+1) = q ^ (2*i) * q^2 * a / b := by
    simp only [rf]; rw [show 2*(i+1) = 2*i + 2 by ring, pow_add]; push_cast
    rw [ha, hb]; ring_nf
  have e0 : rf N q i = q ^ (2*i) * (a + 1) / (b - 1) := by
    simp only [rf]; rw [ha, hb]; ring_nf
  rw [e2, e1, e0]
  have hb1 : 0 < b - 1 := by linarith
  have hx : 0 < q ^ (2*i) := pow_pos (by linarith) _
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (a - 1) * (a + 1) * b ^ 2 ≤ a ^ 2 * ((b + 1) * (b - 1)) := by nlinarith
  have hp : 0 < (q ^ (2*i)) ^ 2 * q ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left key hp.le
  nlinarith [this]

lemma B_nonneg (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (m : ℕ) (hm : m ≤ N) : 0 ≤ Bf N q m := by
  have hk := kap_pos hq
  have hc := chord (u := fun i => Real.log (rf N q i)) (L := N) (rf_conc hq) m hm
  have r0 : rf N q 0 = 1 := by
    simp only [rf]; field_simp; simp
  have rN : rf N q N = 1 := by
    simp only [rf]
    rw [div_eq_one_iff_eq (by positivity)]
    linear_combination hroot
  simp only [r0, rN, Real.log_one, mul_zero, add_zero] at hc
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log (rf N q m) := by nlinarith
  have hr : 1 ≤ rf N q m := (Real.log_nonneg_iff (rf_pos hq m hm)).1 hl
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast hm
  have hE : 0 ≤ Ef N q m := by
    unfold rf at hr
    rw [le_div_iff₀ (by positivity)] at hr
    unfold Ef
    apply div_nonneg _ (by linarith)
    nlinarith
  unfold Bf
  exact div_nonneg hE (by linarith)

noncomputable def Uf (N : ℕ) (q : ℝ) (m : ℕ) : ℝ := Tf q m / ((N:ℝ) - m)

lemma A_U (hq : 1 < q) (j : ℕ) (hj : j + 2 ≤ N) :
    Af N q (j+1) = 1 + kap q * (Uf N q j + Uf N q (j+1) / q) := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hj' : ((j:ℝ) + 2) ≤ N := by exact_mod_cast hj
  have h1 : (N:ℝ) - j ≠ 0 := by linarith
  have h2 : (N:ℝ) - j - 1 ≠ 0 := by linarith
  simp only [Af, Kf, Bf, Ef, Uf, Tf, kap]
  rw [show 2*(j+1) = 2*j+2 by ring, pow_add]
  push_cast
  have e1 : (N:ℝ) - (j+1) + 1 = N - j := by ring
  have e2 : (N:ℝ) - (j+1) = N - j - 1 := by ring
  rw [e1, e2]
  field_simp
  ring

lemma U_mono (hq : 1 < q) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) (j : ℕ) (hj : j + 2 ≤ N) :
    Uf N q j ≤ Uf N q (j+1) := by
  have := T_step hq hroot j (by omega)
  have hj' : ((j:ℝ) + 2) ≤ N := by exact_mod_cast hj
  unfold Uf
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma KA (hq : 1 < q) (j : ℕ) (hj : j + 2 ≤ N) :
    Kf N q (j+1) + ((N:ℝ) - (j+1)) * Af N q (j+1) = N + (j+1) := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hj' : ((j:ℝ) + 2) ≤ N := by exact_mod_cast hj
  have h1 : (N:ℝ) - j ≠ 0 := by linarith
  have h2 : (N:ℝ) - j - 1 ≠ 0 := by linarith
  simp only [Af, Kf, Bf, Ef, kap]
  push_cast
  have e1 : (N:ℝ) - (j+1) + 1 = N - j := by ring
  have e2 : (N:ℝ) - (j+1) = N - j - 1 := by ring
  rw [e1, e2]
  field_simp
  ring

lemma E_N (hq : 1 < q) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) : Ef N q N = 0 := by
  unfold Ef; simp only [sub_self, zero_add]; rw [hroot]; ring

lemma K_N (hq : 1 < q) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) : Kf N q N = 2 * N := by
  unfold Kf; rw [E_N hq hroot]; ring

lemma A_N (hq : 1 < q) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) : Af N q N = 2 * N := by
  unfold Af Bf; rw [K_N hq hroot]; simp

lemma A_step (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m + 1 ≤ N) : Af N q m ≤ Af N q (m+1) := by
  have hk := kap_pos hq
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rcases Nat.lt_or_ge (j + 3) (N + 1) with h | h
  · rw [A_U hq j (by omega), A_U hq (j+1) (by omega)]
    have u1 := U_mono hq hroot j (by omega)
    have u2 := U_mono hq hroot (j+1) (by omega)
    have : Uf N q (j+1) / q ≤ Uf N q (j+1+1) / q := div_le_div_of_nonneg_right u2 (by linarith)
    nlinarith
  · have hNj : N = j + 2 := by omega
    have hka := KA hq j (by omega)
    have hb := B_nonneg hq hN hroot (j+1) (by omega)
    rw [show j + 1 + 1 = N by omega, A_N hq hroot]
    have : ((N:ℝ) - (j+1)) = 1 := by rw [hNj]; push_cast; ring
    rw [this] at hka
    have hKA : Kf N q (j+1) = Af N q (j+1) + Bf N q (j+1) := by unfold Af; ring
    have : ((j:ℝ) + 1) + 1 = N := by rw [hNj]; push_cast; ring
    nlinarith

lemma A_ge (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ N) : 1 ≤ Af N q m := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    rcases Nat.lt_or_ge 1 N with h | h
    · rw [A_U hq 0 (by omega)]
      have hk := kap_pos hq
      have t1 := T_nonneg hq hN hroot 1 (by omega)
      have hU0 : Uf N q 0 = 0 := by simp [Uf, T_zero]
      have hU1 : 0 ≤ Uf N q (0+1) := by
        unfold Uf; apply div_nonneg t1
        have : (2:ℝ) ≤ N := by exact_mod_cast h
        push_cast; linarith
      rw [hU0]
      have : 0 ≤ Uf N q (0+1) / q := div_nonneg hU1 (by linarith)
      nlinarith
    · have : N = 1 := by omega
      rw [show (1:ℕ) = N by omega, A_N hq hroot]
      have : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
  | succ m hm1 ih =>
    exact le_trans (ih (by omega)) (A_step hq hN hroot m hm1 hm)

lemma K_pos (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ N) : 0 < Kf N q m := by
  have h1 := A_ge hq hN hroot m hm1 hm
  have h2 := B_nonneg hq hN hroot m hm
  have : Kf N q m = Af N q m + Bf N q m := by unfold Af; ring
  linarith

lemma c_T (hq : 1 < q) (j : ℕ) (hj : j + 2 ≤ N) :
    cf N q (j+1) = kap q / 2 * (Tf q (j+1) - (((N:ℝ) - (j+1)) / ((N:ℝ) - j)) ^ 2 * Tf q j) := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hj' : ((j:ℝ) + 2) ≤ N := by exact_mod_cast hj
  have h1 : (N:ℝ) - j ≠ 0 := by linarith
  have h2 : (N:ℝ) - j - 1 ≠ 0 := by linarith
  simp only [cf, Kf, Bf, Ef, Tf, kap]
  rw [show 2*(j+1) = 2*j+2 by ring, pow_add]
  push_cast
  have e1 : (N:ℝ) - (j+1) + 1 = N - j := by ring
  have e2 : (N:ℝ) - (j+1) = N - j - 1 := by ring
  rw [e1, e2]
  field_simp
  ring

lemma c_nonneg (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ N) : 0 ≤ cf N q m := by
  rcases Nat.lt_or_ge m N with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [c_T hq j (by omega)]
    have hk := kap_pos hq
    have ts := T_step hq hroot j (by omega)
    have t0 := T_nonneg hq hN hroot j (by omega)
    have hj' : ((j:ℝ) + 2) ≤ N := by exact_mod_cast h
    set r := ((N:ℝ) - (j+1)) / ((N:ℝ) - j) with hr
    have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have hr1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
    have hrT : r * Tf q j ≤ Tf q (j+1) := by
      rw [hr, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      push_cast at ts ⊢; linarith
    have : r ^ 2 * Tf q j ≤ r * Tf q j := by
      have := mul_le_mul_of_nonneg_right hr1 (mul_nonneg hr0 t0)
      nlinarith
    apply mul_nonneg (by linarith)
    linarith
  · have : m = N := by omega
    subst this
    simp [cf]
end pos
end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

section vec
variable {d : ℕ}

lemma quad (x Y V : Vec d) {ρ h K A a' b' g' a b g c t : ℝ}
    (E1 : a' * ρ^2 = a) (E2 : -2 * a' * ρ * h * K + 2 * b' * ρ = 1)
    (E3 : -2 * a' * ρ * h * A + 2 * b' * ρ = 2 * b)
    (E4 : a' * h^2 * K^2 - 2 * b' * h * K + g' = K - c)
    (E5 : 2 * a' * h^2 * K * A - 2 * b' * h * (K + A) + 2 * g' = A + 2 * c * t)
    (E6 : a' * h^2 * A^2 - 2 * b' * h * A + g' = g - c * t^2) :
    a' * ‖ρ • x + h • (-K • V - A • Y)‖^2 + 2 * b' * inner ℝ (ρ • x + h • (-K • V - A • Y)) (Y + V)
      + g' * ‖Y + V‖^2 + c * ‖V - t • Y‖^2
      = a * ‖x‖^2 + 2 * b * inner ℝ x Y + g * ‖Y‖^2 + inner ℝ (x - (-K • V - A • Y)) V := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
    RCLike.conj_to_real, real_inner_comm x Y, real_inner_comm x V, real_inner_comm Y V]
  linear_combination (inner ℝ x x) * E1 + (inner ℝ x Y) * E3 + (inner ℝ x V) * E2
    + (inner ℝ V V) * E4 + (inner ℝ Y V) * E5 + (inner ℝ Y Y) * E6

lemma quad0 (x V : Vec d) {ρ h K a' b' g' a : ℝ}
    (E1 : a' * ρ^2 = a) (E2 : -2 * a' * ρ * h * K + 2 * b' * ρ = 1)
    (E4 : a' * h^2 * K^2 - 2 * b' * h * K + g' = K) :
    a' * ‖ρ • x + h • (-K • V)‖^2 + 2 * b' * inner ℝ (ρ • x + h • (-K • V)) V
      + g' * ‖V‖^2 = a * ‖x‖^2 + inner ℝ (x - (-K • V)) V := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
    RCLike.conj_to_real, real_inner_comm x V]
  linear_combination (inner ℝ x x) * E1 + (inner ℝ x V) * E2 + (inner ℝ V V) * E4

variable {f : Vec d → ℝ} {xs : Vec d}

noncomputable def phi (f : Vec d → ℝ) (y : Vec d) : ℝ := f y - ‖gradient f y‖^2 / 2
noncomputable def pp (f : Vec d → ℝ) (xs y : Vec d) : Vec d := y - xs - gradient f y

lemma plus_interp (hf : Admissible f xs) (x y : Vec d) :
    phi f x + inner ℝ (gradient f x) (pp f xs y - pp f xs x) ≤ phi f y := by
  obtain ⟨hd, hc, hL, _⟩ := hf
  have h := interp hd hc hL x y
  have e : pp f xs y - pp f xs x = (y - x) - (gradient f y - gradient f x) := by
    simp only [pp]; abel
  rw [e, inner_sub_right]
  simp only [phi]
  have e2 : ‖gradient f y - gradient f x‖^2 = ‖gradient f y‖^2
      - 2 * inner ℝ (gradient f x) (gradient f y) + ‖gradient f x‖^2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [inner_sub_right (gradient f x) (gradient f y) (gradient f x), real_inner_self_eq_norm_sq]
  linarith

lemma grad_xs (hf : Admissible f xs) : gradient f xs = 0 := by
  obtain ⟨hd, _, hL, hmin⟩ := hf
  have h := descent hd hL xs (xs - gradient f xs)
  have := hmin (xs - gradient f xs)
  simp only [sub_sub_cancel_left, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq] at h
  have : ‖gradient f xs‖^2 ≤ 0 := by linarith
  have : ‖gradient f xs‖ = 0 := by nlinarith [norm_nonneg (gradient f xs)]
  exact norm_eq_zero.1 this

def Agg (f : Vec d → ℝ) (xs : Vec d) (P : Vec d) (F w : ℝ) : Prop :=
  ∀ y, w * phi f y + inner ℝ (gradient f y) (P - w • pp f xs y) ≤ F

lemma agg_zero : Agg f xs 0 0 0 := by intro y; simp

lemma agg_step (hf : Admissible f xs) {P : Vec d} {F w θ c : ℝ} (h : Agg f xs P F w)
    (hθ : 0 ≤ θ) (hc : 0 ≤ c) (z : Vec d) :
    Agg f xs (θ • P + c • pp f xs z) (θ * F + c * phi f z) (θ * w + c) := by
  intro y
  have h1 := h y
  have h2 := plus_interp hf y z
  have e : inner ℝ (gradient f y) (θ • P + c • pp f xs z - (θ * w + c) • pp f xs y)
      = θ * inner ℝ (gradient f y) (P - w • pp f xs y)
        + c * inner ℝ (gradient f y) (pp f xs z - pp f xs y) := by
    simp only [inner_add_right, inner_sub_right, inner_smul_right, add_smul, mul_smul]
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hθ, mul_le_mul_of_nonneg_left h2 hc]
end vec
end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

section chain
variable {d : ℕ} (N : ℕ) (q : ℝ) (f : Vec d → ℝ) (xs x0 : Vec d)

noncomputable def th (k : ℕ) : ℝ := Bf N q (N - k) / Kf N q (N - k)
noncomputable def ik (k : ℕ) : ℝ := 1 / Kf N q (N - k)
noncomputable def xk (k : ℕ) : Vec d := iterate f ((1+q)/q) x0 k

noncomputable def Ys : ℕ → Vec d
  | 0 => 0
  | k+1 => th N q k • Ys k - ik N q k • pp f xs (xk q f x0 k)

noncomputable def Fs : ℕ → ℝ
  | 0 => 0
  | k+1 => th N q k * Fs k + ik N q k * phi f (xk q f x0 k)

noncomputable def Ws : ℕ → ℝ
  | 0 => 0
  | k+1 => th N q k * Ws k + ik N q k

variable {N q f xs x0}

lemma xk_succ (k : ℕ) :
    xk q f x0 (k+1) = xk q f x0 k - ((1+q)/q) • gradient f (xk q f x0 k) := by
  simp only [xk, iterate]
  rw [Function.iterate_succ_apply']

lemma th_nonneg (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (k : ℕ) (hk : k < N) : 0 ≤ th N q k :=
  div_nonneg (B_nonneg hq hN hroot _ (by omega)) (K_pos hq hN hroot _ (by omega) (by omega)).le

lemma ik_nonneg (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (k : ℕ) (hk : k < N) : 0 ≤ ik N q k :=
  div_nonneg zero_le_one (K_pos hq hN hroot _ (by omega) (by omega)).le

lemma agg_chain (hf : Admissible f xs) (hq : 1 < q) (hN : 1 ≤ N)
    (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    ∀ k, k ≤ N → Agg f xs (-Ys N q f xs x0 k) (Fs N q f x0 k) (Ws N q k) := by
  intro k
  induction k with
  | zero => intro _; simpa [Ys, Fs, Ws] using (agg_zero (f := f) (xs := xs))
  | succ k ih =>
    intro hk
    have h := agg_step hf (ih (by omega)) (th_nonneg hq hN hroot k (by omega))
      (ik_nonneg hq hN hroot k (by omega)) (xk q f x0 k)
    have e : -Ys N q f xs x0 (k+1) = th N q k • (-Ys N q f xs x0 k) + ik N q k • pp f xs (xk q f x0 k) := by
      simp only [Ys, smul_neg]; abel
    rw [e]; exact h

lemma W_nonneg (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    ∀ k, k ≤ N → 0 ≤ Ws N q k := by
  intro k
  induction k with
  | zero => intro _; simp [Ws]
  | succ k ih =>
    intro hk
    simp only [Ws]
    have := ih (by omega)
    have := th_nonneg hq hN hroot k (by omega)
    have := ik_nonneg hq hN hroot k (by omega)
    positivity

lemma W_step (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (k : ℕ) (hk : k < N) (h : Af N q (N - k) * Ws N q k ≤ 1) :
    Af N q (N - k) * Ws N q (k+1) ≤ 1 := by
  have hK := K_pos hq hN hroot (N - k) (by omega) (by omega)
  have hB := B_nonneg hq hN hroot (N - k) (by omega)
  have hA := A_ge hq hN hroot (N - k) (by omega) (by omega)
  have hW := W_nonneg hq hN hroot k (by omega)
  simp only [Ws, th, ik]
  have hKAB : Kf N q (N - k) = Af N q (N - k) + Bf N q (N - k) := by unfold Af; ring
  rw [div_mul_eq_mul_div, ← add_div, mul_div_assoc', div_le_one hK]
  nlinarith [mul_le_mul_of_nonneg_left h hB]

lemma W_bound (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    ∀ k, k < N → Af N q (N - k) * Ws N q k ≤ 1 := by
  intro k
  induction k with
  | zero => intro _; simp [Ws]
  | succ k ih =>
    intro hk
    have h1 := W_step hq hN hroot k (by omega) (ih (by omega))
    have h2 := A_step hq hN hroot (N - (k+1)) (by omega) (by omega)
    rw [show N - (k+1) + 1 = N - k by omega] at h2
    have hW := W_nonneg hq hN hroot (k+1) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h2 hW]

lemma W_last (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    Ws N q N ≤ 1 := by
  obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h1 := W_step hq hN hroot k (by omega) (W_bound hq hN hroot k (by omega))
  rw [← hk] at h1
  have hA := A_ge hq hN hroot (N - k) (by omega) (by omega)
  have hW := W_nonneg hq hN hroot N le_rfl
  nlinarith
end chain
end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

section chain2
variable {d : ℕ} {N : ℕ} {q : ℝ} {f : Vec d → ℝ} {xs x0 : Vec d}

noncomputable def Zf (N : ℕ) (q : ℝ) (f : Vec d → ℝ) (xs x0 : Vec d) (k : ℕ) : ℝ :=
  Fs N q f x0 k - Ws N q k * f xs

noncomputable def Vf (N : ℕ) (q : ℝ) (f : Vec d → ℝ) (xs x0 : Vec d) (k : ℕ) : Vec d :=
  Ys N q f xs x0 (k+1) - Ys N q f xs x0 k

noncomputable def Phf (N : ℕ) (q : ℝ) (f : Vec d → ℝ) (xs x0 : Vec d) (k : ℕ) : ℝ :=
  alf q (N - k) * ‖xk q f x0 k - xs‖^2
    + 2 * bef N q (N - k) * inner ℝ (xk q f x0 k - xs) (Ys N q f xs x0 k)
    + gaf N q (N - k) * ‖Ys N q f xs x0 k‖^2

lemma star (hf : Admissible f xs) (y : Vec d) :
    phi f y - inner ℝ (gradient f y) (pp f xs y) ≤ f xs := by
  have h := plus_interp hf y xs
  have e1 : pp f xs xs = 0 := by simp [pp, grad_xs hf]
  have e2 : phi f xs = f xs := by simp [phi, grad_xs hf]
  rw [e1, e2, zero_sub, inner_neg_right] at h
  linarith

lemma Z_step (hf : Admissible f xs) (hq : 1 < q) (hN : 1 ≤ N)
    (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) (k : ℕ) (hk : k < N) :
    Zf N q f xs x0 (k+1) ≤ Zf N q f xs x0 k
      - inner ℝ (gradient f (xk q f x0 k)) (Vf N q f xs x0 k) := by
  have hK := K_pos hq hN hroot (N - k) (by omega) (by omega)
  have hAW := W_bound hq hN hroot k hk
  have hA := A_ge hq hN hroot (N - k) (by omega) (by omega)
  have h1 := agg_chain (x0 := x0) hf hq hN hroot k hk.le (xk q f x0 k)
  have h2 := star hf (xk q f x0 k)
  have hV : inner ℝ (gradient f (xk q f x0 k)) (Vf N q f xs x0 k) =
      (Bf N q (N - k) / Kf N q (N - k) - 1) * inner ℝ (gradient f (xk q f x0 k)) (Ys N q f xs x0 k)
      - (1 / Kf N q (N - k)) * inner ℝ (gradient f (xk q f x0 k)) (pp f xs (xk q f x0 k)) := by
    simp only [Vf, Ys, th, ik]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
    ring
  have hZ1 : Zf N q f xs x0 (k+1) = Bf N q (N - k) / Kf N q (N - k) * Fs N q f x0 k
      + 1 / Kf N q (N - k) * phi f (xk q f x0 k)
      - (Bf N q (N - k) / Kf N q (N - k) * Ws N q k + 1 / Kf N q (N - k)) * f xs := by
    simp only [Zf, Fs, Ws, th, ik]
  set K := Kf N q (N - k)
  set A := Af N q (N - k)
  set B := Bf N q (N - k)
  set W := Ws N q k
  set F := Fs N q f x0 k
  set Y := Ys N q f xs x0 k
  set g := gradient f (xk q f x0 k)
  set P := pp f xs (xk q f x0 k)
  set φ := phi f (xk q f x0 k)
  have hKAB : K = A + B := by simp only [K, A, B, Af]; ring
  have hZ0 : Zf N q f xs x0 k = F - W * f xs := rfl
  rw [hZ1, hZ0, hV]
  rw [inner_sub_right, inner_neg_right, inner_smul_right] at h1
  have hs : 0 ≤ (1 - A * W) / K := div_nonneg (by linarith) hK.le
  have ht : 0 ≤ A / K := div_nonneg (by linarith) hK.le
  have i1 := mul_le_mul_of_nonneg_left h1 ht
  have i2 := mul_le_mul_of_nonneg_left h2 hs
  have hK0 : K ≠ 0 := hK.ne'
  have e : B / K = 1 - A / K := by
    have : A / K + B / K = 1 := by rw [← add_div, ← hKAB, div_self hK0]
    linarith
  rw [e]
  have e2 : (1 - A * W) / K = 1 / K - A / K * W := by field_simp
  rw [e2] at i2
  nlinarith

lemma pp_eq (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N)
    (k : ℕ) (hk : k < N) :
    pp f xs (xk q f x0 k) = -Kf N q (N - k) • Vf N q f xs x0 k - Af N q (N - k) • Ys N q f xs x0 k := by
  have hK := (K_pos hq hN hroot (N - k) (by omega) (by omega)).ne'
  simp only [Vf, Ys, th, ik, Af]
  match_scalars <;> field_simp <;> ring

lemma x_eq (k : ℕ) (hq : 1 < q) :
    xk q f x0 (k+1) - xs = (-1/q) • (xk q f x0 k - xs) + ((1+q)/q) • pp f xs (xk q f x0 k) := by
  have hq0 : q ≠ 0 := by linarith
  rw [xk_succ]
  simp only [pp]
  match_scalars <;> field_simp <;> ring

lemma g_eq (k : ℕ) :
    gradient f (xk q f x0 k) = (xk q f x0 k - xs) - pp f xs (xk q f x0 k) := by
  simp only [pp]; abel

end chain2
end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

section chain3
variable {d : ℕ} {N : ℕ} {q : ℝ} {f : Vec d → ℝ} {xs x0 : Vec d}

lemma Ph_step (hf : Admissible f xs) (hq : 1 < q) (hN : 1 ≤ N)
    (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) (k : ℕ) (hk : k < N) :
    Phf N q f xs x0 (k+1) ≤ Phf N q f xs x0 k
      + inner ℝ (gradient f (xk q f x0 k)) (Vf N q f xs x0 k) := by
  have hp := pp_eq (f := f) (xs := xs) (x0 := x0) hq hN hroot k hk
  have hx := x_eq (f := f) (xs := xs) (x0 := x0) k hq
  have hg := g_eq (f := f) (xs := xs) (x0 := x0) (q := q) k
  obtain ⟨m, hm⟩ : ∃ m, N - (k+1) = m := ⟨_, rfl⟩
  have hm1 : N - k = m + 1 := by omega
  have hY : Ys N q f xs x0 (k+1) = Ys N q f xs x0 k + Vf N q f xs x0 k := by
    simp only [Vf]; abel
  have hc := c_nonneg hq hN hroot (m+1) (by omega) (by omega)
  simp only [Phf]
  rw [hm, hm1, hY, hx, hg, hp, hm1]
  set X := xk q f x0 k - xs
  set Y := Ys N q f xs x0 k
  set V := Vf N q f xs x0 k
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have hY0 : Y = 0 := rfl
    have hmN : m + 1 = N := by omega
    have e4 := E4 (N := N) hq m
    have hcN : cf N q (m+1) = 0 := by rw [hmN]; simp [cf]
    rw [hcN, sub_zero] at e4
    have e := quad0 X V (E1 hq m) (E2 hq m) e4
    simp only [hY0, zero_add, smul_zero, sub_zero, inner_zero_right, mul_zero, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at e ⊢
    linarith
  · have hm2 : m + 2 ≤ N := by omega
    have e6 : alf q m * ((1+q)/q)^2 * Af N q (m+1)^2 - 2 * bef N q m * ((1+q)/q) * Af N q (m+1)
        + gaf N q m = gaf N q (m+1) - cf N q (m+1) * (1 / ((N:ℝ) - (m+1:ℕ)))^2 := by
      rcases Nat.lt_or_ge (m+2) N with h | h
      · exact E6 hq m (by omega)
      · exact E6' hq m (by omega) hroot
    have e := quad X Y V (E1 hq m) (E2 hq m) (E3 hq m hm2) (E4 hq m) (E5 hq m hm2) e6
    have : 0 ≤ cf N q (m+1) * ‖V - (1 / ((N:ℝ) - (m+1:ℕ))) • Y‖^2 :=
      mul_nonneg hc (sq_nonneg _)
    linarith

lemma bef_zero (hq : 1 < q) (hN : 1 ≤ N) : bef N q 0 = 1/2 := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hN0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [bef, Kf, Ef, kap]
  push_cast
  have e1 : (N:ℝ) - 1 + 1 = N := by ring
  rw [e1]
  field_simp
  ring

lemma gaf_zero (hq : 1 < q) (hN : 1 ≤ N) (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    gaf N q 0 = 1/2 := by
  have hq0 : q ≠ 0 := by linarith
  have : 1 + q ≠ 0 := by linarith
  have hN0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rcases Nat.lt_or_ge 1 N with h | h
  · have hN1 : (N:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ N := by exact_mod_cast h
      linarith
    simp only [gaf, cf, Kf, Bf, Ef, kap]
    push_cast
    have e1 : (N:ℝ) - 1 + 1 = N := by ring
    rw [e1]
    field_simp
    ring
  · have hN1 : N = 1 := by omega
    subst hN1
    simp only [kap] at hroot
    have hq2 : q = 2 := by
      field_simp at hroot
      norm_num at hroot
      have : (q - 2) * (q + 1)^2 = 0 := by linear_combination hroot
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · nlinarith
    subst hq2
    simp only [gaf, cf, Kf, Bf, Ef, kap]
    norm_num

lemma final_step (hf : Admissible f xs) (hq : 1 < q) (hN : 1 ≤ N)
    (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    f (xk q f x0 N) - f xs ≤ Zf N q f xs x0 N + Phf N q f xs x0 N := by
  have h1 := agg_chain (x0 := x0) hf hq hN hroot N le_rfl (xk q f x0 N)
  have h2 := star hf (xk q f x0 N)
  have hW := W_last hq hN hroot
  have hg := g_eq (f := f) (xs := xs) (x0 := x0) (q := q) N
  simp only [Phf, Zf, Nat.sub_self, bef_zero hq hN, gaf_zero hq hN hroot]
  have ha : alf q 0 = 1/2 := by simp [alf]
  rw [ha]
  set X := xk q f x0 N - xs
  set Y := Ys N q f xs x0 N
  set P := pp f xs (xk q f x0 N)
  set g := gradient f (xk q f x0 N)
  set W := Ws N q N
  set φ := phi f (xk q f x0 N)
  have hφ : f (xk q f x0 N) = φ + ‖g‖^2/2 := by simp only [φ, phi, g]; ring
  rw [inner_sub_right, inner_neg_right, inner_smul_right] at h1
  have i2 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - W)
  have hP : P = X - g := by rw [hg]; abel
  have key : 0 ≤ ‖(X + Y) - g‖^2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left] at key
  rw [hP, inner_sub_right, real_inner_self_eq_norm_sq] at h1 i2
  rw [hφ]
  have c1 : inner ℝ g X = inner ℝ X g := real_inner_comm _ _
  have c2 : inner ℝ g Y = inner ℝ Y g := real_inner_comm _ _
  nlinarith

lemma chain_all (hf : Admissible f xs) (hq : 1 < q) (hN : 1 ≤ N)
    (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    ∀ k, k ≤ N → Zf N q f xs x0 k + Phf N q f xs x0 k ≤ Zf N q f xs x0 0 + Phf N q f xs x0 0 := by
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    have h1 := Z_step (x0 := x0) hf hq hN hroot k (by omega)
    have h2 := Ph_step (x0 := x0) hf hq hN hroot k (by omega)
    have := ih (by omega)
    linarith

lemma upper (hf : Admissible f xs) (hq : 1 < q) (hN : 1 ≤ N)
    (hroot : kap q * (q ^ (2*N) - 1) = 2 * N) :
    f (xk q f x0 N) - f xs ≤ ‖x0 - xs‖^2 / (2 * q ^ (2*N)) := by
  have h1 := final_step (x0 := x0) hf hq hN hroot
  have h2 := chain_all (x0 := x0) hf hq hN hroot N le_rfl
  have hZ : Zf N q f xs x0 0 = 0 := by simp [Zf, Fs, Ws]
  have hP : Phf N q f xs x0 0 = ‖x0 - xs‖^2 / (2 * q ^ (2*N)) := by
    simp [Phf, Ys, xk, iterate, alf]
    ring
  linarith
end chain3
end OMA.QA

namespace OMA.QA
open OMA.S_arxiv_2407_11739_c2

lemma upper_alpha (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : 1 ≤ α)
    (hR : (α - 1) ^ (2 * n) * (2 * (n : ℝ) * α + 1) = 1) {d : ℕ} (f : Vec d → ℝ) (x xs : Vec d)
    (hf : Admissible f xs) :
    f (iterate f α x n) - f xs ≤ ‖x - xs‖ ^ 2 / (2 * (2 * (n : ℝ) * α + 1)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : (1:ℝ) < 2 * (n:ℝ) * α + 1 := by nlinarith
  have hα1 : 1 < α := by
    rcases eq_or_lt_of_le hα with h | h
    · subst h; rw [sub_self, zero_pow (by omega), zero_mul] at hR; norm_num at hR
    · exact h
  have hpos : 0 < α - 1 := by linarith
  have hlt : α - 1 < 1 := by
    by_contra hc
    push_neg at hc
    have : 1 ≤ (α - 1) ^ (2 * n) := one_le_pow₀ hc
    nlinarith
  set q := 1 / (α - 1) with hqdef
  have hq : 1 < q := by rw [hqdef, lt_div_iff₀ hpos]; linarith
  have hαq : α = (1 + q) / q := by rw [hqdef]; field_simp; ring
  have hqp : q ^ (2 * n) = 2 * (n:ℝ) * α + 1 := by
    rw [hqdef, div_pow, one_pow]
    field_simp
    linarith
  have hroot : kap q * (q ^ (2 * n) - 1) = 2 * n := by
    rw [hqp, kap]
    have : (q / (1 + q)) * α = 1 := by rw [hαq]; field_simp
    nlinarith
  have h := upper (N := n) (x0 := x) hf hq hn hroot
  rw [hqp] at h
  have e : xk q f x n = iterate f α x n := by rw [xk, ← hαq]
  rw [e] at h
  exact h
end OMA.QA


theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739_c2.main :=
  by
  intro n hn
  refine ⟨OMA.QA.root_unique n hn, ?_⟩
  intro α hα hR
  exact ⟨fun d f x xs hf => OMA.QA.upper_alpha n hn α hα hR f x xs hf,
    fun d => OMA.QA.attained d n α hα hR, fun d h hne => OMA.QA.strict d n hn α h hα hR hne⟩
