import OMAStatements.S_arxiv_2502_04799_c2
import Mathlib

/-!
Proof outline. Taylor bounds from the Lipschitz Hessian (grad_err, val_err). When M ≥ L
both fallback candidates pass their test (nc_pass, reg_pass), so M stays below
max 1 (2L) (run_inv). The potential Qp, a multiple of f - f_low plus 2 log(e/ε) plus
|log M - log 2L|, drops by log 2 at every step before the first ε-stationary iterate
(q_drop), which gives the step bound (global_rate). Near a stationary z with positive
definite Hessian the trial step is always taken, halves the distance to z and squares
the gradient norm up to a constant (local_step, near_local); a convergent run reaches
such a ball at a step where e equals the gradient norm (fresh, conv_local). Runs exist
by choice (step_exists, run_exists).
-/

namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma line_pt (x d : Vec n) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add x

lemma line_f (hg : ∀ x, HasGradientAt f (g x) x) (x d : Vec n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) (inner ℝ (g (x + t • d)) d) t := by
  have h2 := (hg (x + t • d)).hasFDerivAt.comp_hasDerivAt t (line_pt x d t)
  rw [InnerProductSpace.toDual_apply_apply] at h2
  exact h2

lemma line_g (hH : ∀ x, HasFDerivAt g (H x) x) (x d : Vec n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x + s • d)) (H (x + t • d) d) t :=
  (hH (x + t • d)).comp_hasDerivAt t (line_pt x d t)

lemma grad_err (hH : ∀ x, HasFDerivAt g (H x) x) (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖)
    (x d : Vec n) : ‖g (x + d) - g x - H x d‖ ≤ L / 2 * ‖d‖ ^ 2 := by
  have hD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (x + t • d) - g x - t • H x d)
      (H (x + t • d) d - H x d) t := by
    intro t
    have := ((line_g hH x d t).sub_const (g x)).sub ((hasDerivAt_id t).smul_const (H x d))
    rw [one_smul] at this
    exact this
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => g (x + t • d) - g x - t • H x d) (a := 0) (b := 1)
    (f' := fun t => H (x + t • d) d - H x d)
    (B := fun t => L / 2 * t ^ 2 * ‖d‖ ^ 2) (B' := fun t => L * t * ‖d‖ ^ 2)
    (fun t _ => (hD t).continuousAt.continuousWithinAt)
    (fun t _ => (hD t).hasDerivWithinAt) (by simp)
    (fun t => by
      have h := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      exact h.congr_deriv (by push_cast; ring))
    (fun t ht => by
      have h1 : H (x + t • d) d - H x d = (H (x + t • d) - H x) d := by simp
      rw [h1]
      calc ‖(H (x + t • d) - H x) d‖ ≤ ‖H (x + t • d) - H x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * ‖x + t • d - x‖ * ‖d‖ := by gcongr; exact hL _ _
        _ = L * t * ‖d‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring)
    (x := 1) ⟨by norm_num, le_rfl⟩
  simpa using key

lemma val_err (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (x d : Vec n) :
    f (x + d) ≤ f x + inner ℝ (g x) d + inner ℝ (H x d) d / 2 + L / 6 * ‖d‖ ^ 3 := by
  have hD : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => f (x + t • d) - t * inner ℝ (g x) d - t ^ 2 / 2 * inner ℝ (H x d) d)
      (inner ℝ (g (x + t • d)) d - inner ℝ (g x) d - t * inner ℝ (H x d) d) t := by
    intro t
    have h := ((line_f hg x d t).sub ((hasDerivAt_id t).mul_const (inner ℝ (g x) d))).sub
      (((hasDerivAt_pow 2 t).div_const 2).mul_const (inner ℝ (H x d) d))
    exact h.congr_deriv (by simp)
  have key := image_le_of_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => f (x + t • d) - t * inner ℝ (g x) d - t ^ 2 / 2 * inner ℝ (H x d) d)
    (a := 0) (b := 1)
    (f' := fun t => inner ℝ (g (x + t • d)) d - inner ℝ (g x) d - t * inner ℝ (H x d) d)
    (B := fun t => f x + L / 6 * t ^ 3 * ‖d‖ ^ 3) (B' := fun t => L / 2 * t ^ 2 * ‖d‖ ^ 3)
    (fun t _ => (hD t).continuousAt.continuousWithinAt)
    (fun t _ => (hD t).hasDerivWithinAt) (by simp)
    (by fun_prop)
    (fun t _ => by
      have : HasDerivAt (fun t : ℝ => f x + L / 6 * t ^ 3 * ‖d‖ ^ 3) (L / 2 * t ^ 2 * ‖d‖ ^ 3) t := by
        have h := (((hasDerivAt_pow 3 t).const_mul (L / 6)).mul_const (‖d‖ ^ 3)).const_add (f x)
        exact h.congr_deriv (by push_cast; ring)
      exact this.hasDerivWithinAt)
    (fun t ht => by
      have e1 : inner ℝ (g (x + t • d)) d - inner ℝ (g x) d - t * inner ℝ (H x d) d
          = inner ℝ (g (x + t • d) - g x - H x (t • d)) d := by
        simp [inner_sub_left, inner_smul_left]
      rw [e1]
      calc inner ℝ (g (x + t • d) - g x - H x (t • d)) d
          ≤ ‖g (x + t • d) - g x - H x (t • d)‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ L / 2 * ‖t • d‖ ^ 2 * ‖d‖ := by gcongr; exact grad_err hH hL x _
        _ = L / 2 * t ^ 2 * ‖d‖ ^ 3 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]; ring)
    (x := 1) ⟨by norm_num, le_rfl⟩
  simp at key; linarith

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma sq_sqrt_mul {M e : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e) :
    Real.sqrt (M * e) = Real.sqrt M * Real.sqrt e := Real.sqrt_mul hM e

lemma nc_pass (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) {x v : Vec n} {M e : ℝ}
    (hLM : L ≤ M) (hM : 0 < M) (he : 0 ≤ e) (hv : ‖v‖ = 1)
    (hc : inner ℝ (H x v) v ≤ -Real.sqrt (M * e)) (hgv : inner ℝ (g x) v ≤ 0) :
    Passes f g x (x + (-inner ℝ (H x v) v / M) • v) M e := by
  set c := -inner ℝ (H x v) v with hcdef
  have hs0 : 0 ≤ Real.sqrt (M * e) := Real.sqrt_nonneg _
  have hcs : Real.sqrt (M * e) ≤ c := by linarith
  have hc0 : 0 ≤ c := le_trans hs0 hcs
  have ht0 : 0 ≤ c / M := div_nonneg hc0 hM.le
  have key := val_err hg hH hL x ((c / M) • v)
  rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right, norm_smul,
    Real.norm_of_nonneg ht0, hv] at key
  simp only [conj_trivial] at key
  have hL0 : L * (c / M) ^ 3 ≤ M * (c / M) ^ 3 := by
    exact mul_le_mul_of_nonneg_right hLM (pow_nonneg ht0 3)
  have hdec : f (x + (c / M) • v) ≤ f x - c ^ 3 / (3 * M ^ 2) := by
    have h1 : c / M * inner ℝ (g x) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hgv
    have h2 : c / M * (c / M * inner ℝ (H x v) v) / 2 = -(c ^ 3 / M ^ 2) / 2 := by
      have : inner ℝ (H x v) v = -c := by rw [hcdef]; ring
      rw [this]; field_simp
    have h3 : M * (c / M) ^ 3 = c ^ 3 / M ^ 2 := by field_simp
    have h4 : c ^ 3 / (3 * M ^ 2) = c ^ 3 / M ^ 2 / 3 := by field_simp
    rw [mul_one] at key
    rw [h4]; linarith
  unfold Passes
  refine le_trans (min_le_right _ _) ?_
  have hsM : Real.sqrt (M * e) = Real.sqrt M * Real.sqrt e := sq_sqrt_mul hM.le he
  have hm : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have he2 : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  have hmp : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hep : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
  have hc3 : (Real.sqrt M * Real.sqrt e) ^ 3 ≤ c ^ 3 := by
    rw [← hsM]; exact pow_le_pow_left₀ hs0 hcs 3
  have hid : e * Real.sqrt e * (3 * M ^ 2) = 3 * Real.sqrt M * (Real.sqrt M * Real.sqrt e) ^ 3 := by
    linear_combination (-3 * Real.sqrt e * M ^ 2) * he2 +
      (-3 * Real.sqrt e * Real.sqrt e ^ 2 * (Real.sqrt M ^ 2 + M)) * hm
  have : e * Real.sqrt e * (3 * M ^ 2) ≤ 8 * Real.sqrt M * c ^ 3 := by
    rw [hid]
    have := mul_le_mul_of_nonneg_left hc3 (by positivity : (0:ℝ) ≤ 3 * Real.sqrt M)
    nlinarith [pow_nonneg hc0 3]
  have hM2 : 0 < 3 * M ^ 2 := by positivity
  have : e * Real.sqrt e ≤ 8 * Real.sqrt M * (c ^ 3 / (3 * M ^ 2)) := by
    rw [mul_div_assoc', le_div_iff₀ hM2]; exact this
  have h5 : 8 * Real.sqrt M * (c ^ 3 / (3 * M ^ 2)) ≤
      8 * Real.sqrt M * (f x - f (x + (c / M) • v)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  linarith

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma curv_lb {A : Vec n →L[ℝ] Vec n} {s : ℝ} (h : ∀ v : Vec n, ‖v‖ = 1 → -s < inner ℝ (A v) v)
    (d : Vec n) : -s * ‖d‖ ^ 2 ≤ inner ℝ (A d) d := by
  by_cases hd : d = 0
  · simp [hd]
  have hr : 0 < ‖d‖ := norm_pos_iff.2 hd
  have h1 := h (‖d‖⁻¹ • d) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
  rw [map_smul, inner_smul_left, inner_smul_right] at h1
  simp only [conj_trivial] at h1
  have h2 : ‖d‖⁻¹ * (‖d‖⁻¹ * inner ℝ (A d) d) = inner ℝ (A d) d / ‖d‖ ^ 2 := by
    field_simp
  rw [h2, lt_div_iff₀ (by positivity)] at h1
  linarith

lemma reg_pass (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) {x d : Vec n} {M e : ℝ}
    (hLM : L ≤ M) (hM : 0 < M) (he : 0 ≤ e)
    (hpos : ∀ v : Vec n, ‖v‖ = 1 → -Real.sqrt (M * e) < inner ℝ (H x v) v)
    (hd : H x d + (2 * Real.sqrt (M * e)) • d = -g x) :
    Passes f g x (x + min 1 (Real.sqrt (M * e) / (M * ‖d‖)) • d) M e := by
  set s := Real.sqrt (M * e) with hs
  set a := Real.sqrt M with ha
  set b := Real.sqrt e with hb
  have hsab : s = a * b := sq_sqrt_mul hM.le he
  have ha2 : a ^ 2 = M := Real.sq_sqrt hM.le
  have hb2 : b ^ 2 = e := Real.sq_sqrt he
  have ha0 : 0 < a := Real.sqrt_pos.2 hM
  have hb0 : 0 ≤ b := Real.sqrt_nonneg e
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hcurv := curv_lb hpos d
  clear_value s a b
  have hgx : g x = -(H x d + (2 * s) • d) := by rw [hd]; simp
  have hgd : inner ℝ (g x) d = -inner ℝ (H x d) d - 2 * s * ‖d‖ ^ 2 := by
    rw [hgx, inner_neg_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp; ring
  unfold Passes
  rw [← ha, ← hb]
  by_cases hd0 : d = 0
  · have : g x = 0 := by rw [hgx, hd0]; simp
    simp [hd0, this]
  have hr : 0 < ‖d‖ := norm_pos_iff.2 hd0
  set r := ‖d‖ with hrdef
  by_cases hcase : M * r ≤ s
  · -- full step
    have hmin : min 1 (s / (M * r)) = 1 := by
      apply min_eq_left; rw [le_div_iff₀ (by positivity)]; linarith
    rw [hmin, one_smul]
    have hval := val_err hg hH hL x d
    have hLr : L * r ^ 3 ≤ s * r ^ 2 := by
      have : L * r ≤ s := le_trans (mul_le_mul_of_nonneg_right hLM hr.le) hcase
      nlinarith
    have hdec : f (x + d) ≤ f x - 4 / 3 * s * r ^ 2 := by
      rw [hgd] at hval; nlinarith
    have hgy : ‖g (x + d)‖ ≤ 5 / 2 * s * r := by
      have e1 : g (x + d) = (g (x + d) - g x - H x d) + (-(2 * s) • d) := by
        rw [hgx]; simp only [neg_smul, smul_neg]; abel
      rw [e1]
      calc ‖(g (x + d) - g x - H x d) + (-(2 * s) • d)‖
          ≤ ‖g (x + d) - g x - H x d‖ + ‖(-(2 * s)) • d‖ := norm_add_le _ _
        _ ≤ L / 2 * r ^ 2 + 2 * s * r := by
          gcongr
          · exact grad_err hH hL x d
          · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
        _ ≤ 5 / 2 * s * r := by
          have : L * r ≤ s := le_trans (mul_le_mul_of_nonneg_right hLM hr.le) hcase
          nlinarith
    have hbpos : 0 < b := by
      rcases hb0.lt_or_eq with h | h
      · exact h
      · exfalso; rw [hsab, ← h, mul_zero] at hcase; nlinarith
    refine le_trans (min_le_left _ _) ?_
    rw [div_le_iff₀ hbpos]
    have hgy2 : ‖g (x + d)‖ ^ 2 ≤ (5 / 2 * s * r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgy 2
    have : (5 / 2 * s * r) ^ 2 ≤ 8 * a * (4 / 3 * s * r ^ 2) * b := by
      rw [hsab]
      have h0 : 0 ≤ a ^ 2 * b ^ 2 * r ^ 2 := by positivity
      have e1 : (5 / 2 * (a * b) * r) ^ 2 = 25 / 4 * (a ^ 2 * b ^ 2 * r ^ 2) := by ring
      have e2 : 8 * a * (4 / 3 * (a * b) * r ^ 2) * b = 32 / 3 * (a ^ 2 * b ^ 2 * r ^ 2) := by ring
      rw [e1, e2]; linarith
    have h3 : 8 * a * (4 / 3 * s * r ^ 2) ≤ 8 * a * (f x - f (x + d)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [hdec]
    have h4 := mul_le_mul_of_nonneg_right h3 hb0
    linarith only [h4, hgy2, this]
  · -- shortened step
    push Not at hcase
    set t := s / (M * r) with ht
    have hMr : 0 < M * r := by positivity
    have ht0 : 0 ≤ t := div_nonneg hs0 hMr.le
    have ht1 : t < 1 := by rw [ht, div_lt_one hMr]; exact hcase
    have hmin : min 1 t = t := min_eq_right ht1.le
    rw [hmin]
    have htr : M * (t * r) = s := by rw [ht]; field_simp
    clear_value t
    have hval := val_err hg hH hL x (t • d)
    rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0] at hval
    simp only [conj_trivial] at hval
    rw [hgd] at hval
    have hq : s * r ^ 2 ≤ inner ℝ (H x d) d + 2 * s * r ^ 2 := by nlinarith
    have hdec : f (x + t • d) ≤ f x - 4 / 3 * s * (t * r) ^ 2 := by
      have hL3 : L * (t * r) ^ 3 ≤ s * (t * r) ^ 2 := by
        have : L * (t * r) ≤ s := by
          rw [← htr]; exact mul_le_mul_of_nonneg_right hLM (by positivity)
        have h0 : 0 ≤ (t * r) ^ 2 := sq_nonneg _
        have := mul_le_mul_of_nonneg_right this h0
        calc L * (t * r) ^ 3 = L * (t * r) * (t * r) ^ 2 := by ring
          _ ≤ s * (t * r) ^ 2 := this
      have hk : (t - t ^ 2 / 2) * (s * r ^ 2) ≤
          (t - t ^ 2 / 2) * (inner ℝ (H x d) d + 2 * s * r ^ 2) :=
        mul_le_mul_of_nonneg_left hq (by
          have h := mul_nonneg ht0 (show (0:ℝ) ≤ 1 - t / 2 by linarith)
          linarith [show t * (1 - t / 2) = t - t ^ 2 / 2 by ring])
      have htt : t ^ 2 / 2 * (s * r ^ 2) ≤ (t - t ^ 2 / 2) * (s * r ^ 2) :=
        mul_le_mul_of_nonneg_right (by
          have h := mul_nonneg ht0 (show (0:ℝ) ≤ 1 - t by linarith)
          linarith [show t * (1 - t) = t - t ^ 2 by ring]) (mul_nonneg hs0 (sq_nonneg r))
      have E1 : t * (-inner ℝ (H x d) d - 2 * s * r ^ 2) + t * (t * inner ℝ (H x d) d) / 2
          = -((t - t ^ 2 / 2) * (inner ℝ (H x d) d + 2 * s * r ^ 2)) - t ^ 2 * (s * r ^ 2) := by
        ring
      have E2 : (t * r) ^ 2 = t ^ 2 * r ^ 2 := by ring
      have E3 : L / 6 * (t * r) ^ 3 = (L * (t * r) ^ 3) / 6 := by ring
      rw [← hrdef] at hval
      linarith
    refine le_trans (min_le_right _ _) ?_
    have hs3 : s * (t * r) ^ 2 * M ^ 2 = s ^ 3 := by
      calc s * (t * r) ^ 2 * M ^ 2 = (M * (t * r)) * (t * r) ^ 2 * M ^ 2 := by rw [htr]
        _ = (M * (t * r)) ^ 3 := by ring
        _ = s ^ 3 := by rw [htr]
    have h3 : 8 * a * (4 / 3 * s * (t * r) ^ 2) ≤ 8 * a * (f x - f (x + t • d)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [hdec]
    have h4 : e * b ≤ 8 * a * (4 / 3 * s * (t * r) ^ 2) := by
      have hM2 : 0 < M ^ 2 := by positivity
      have : e * b * M ^ 2 ≤ 8 * a * (4 / 3 * s * (t * r) ^ 2) * M ^ 2 := by
        have e2 : 8 * a * (4 / 3 * s * (t * r) ^ 2) * M ^ 2 = 32 / 3 * a * s ^ 3 := by
          rw [← hs3]; ring
        rw [e2, hsab, ← hb2, ← ha2]
        have h0 : 0 ≤ a ^ 4 * b ^ 3 := by positivity
        have e3 : b ^ 2 * b * (a ^ 2) ^ 2 = a ^ 4 * b ^ 3 := by ring
        have e4 : 32 / 3 * a * (a * b) ^ 3 = 32 / 3 * (a ^ 4 * b ^ 3) := by ring
        rw [e3, e4]; linarith
      exact le_of_mul_le_mul_right this hM2
    linarith only [h3, h4]

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma fallback_pass (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) {x y : Vec n} {M e : ℝ}
    (hy : Fallback g H x M e y) (hLM : L ≤ M) (hM : 0 < M) (he : 0 ≤ e) :
    Passes f g x y M e := by
  rcases hy with ⟨v, hv, hc, hgv, rfl⟩ | ⟨hpos, d, hd, rfl⟩
  · exact nc_pass hg hH hL hLM hM he hv hc hgv
  · exact reg_pass hg hH hL hLM hM he hpos hd

lemma passes_le {x y : Vec n} {M e : ℝ} (h : Passes f g x y M e) (hM : 0 < M) (he : 0 ≤ e) :
    f y ≤ f x := by
  unfold Passes at h
  have h0 : 0 ≤ min (‖g y‖ ^ 2 / Real.sqrt e) (e * Real.sqrt e) :=
    le_min (by positivity) (by positivity)
  have hm : 0 < 8 * Real.sqrt M := by have := Real.sqrt_pos.2 hM; linarith
  have : 0 ≤ 8 * Real.sqrt M * (f x - f y) := le_trans h0 h
  have := (mul_nonneg_iff_of_pos_left hm).1 this
  linarith

/-- The facts carried along a run. -/
lemma run_inv (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) {x : ℕ → Vec n} {M e : ℕ → ℝ}
    (hr : Run f g H x M e) (k : ℕ) :
    0 < M k ∧ M k ≤ max 1 (2 * L) ∧ 0 ≤ e k ∧ e k ≤ ‖g (x k)‖ := by
  obtain ⟨hM0, he0, hstep⟩ := hr
  induction k with
  | zero => exact ⟨by rw [hM0]; norm_num, by rw [hM0]; exact le_max_left _ _,
      by rw [he0]; positivity, by rw [he0]⟩
  | succ k ih =>
    obtain ⟨hMp, hMb, hep, hel⟩ := ih
    obtain ⟨hek, hs⟩ := hstep k
    have he' : 0 ≤ e (k + 1) ∧ e (k + 1) ≤ ‖g (x (k + 1))‖ := by
      rw [hek]; exact ⟨le_min hep (norm_nonneg _), min_le_right _ _⟩
    rcases hs with ⟨_, _, hM'⟩ | ⟨_, d, _, _, hM'⟩ | ⟨_, _, y, hy, ⟨_, _, hM'⟩ | ⟨hnp, _, hM'⟩⟩
    · exact ⟨by rw [hM']; exact hMp, by rw [hM']; exact hMb, he'⟩
    · exact ⟨by rw [hM']; exact hMp, by rw [hM']; exact hMb, he'⟩
    · refine ⟨by rw [hM']; linarith, by rw [hM']; linarith, he'⟩
    · have hlt : M k < L := by
        by_contra hc; push Not at hc; exact hnp (fallback_pass hg hH hL hy hc hMp hep)
      refine ⟨by rw [hM']; linarith, ?_, he'⟩
      rw [hM']; exact le_trans (by linarith) (le_max_right _ _)

lemma run_mono (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) {x : ℕ → Vec n} {M e : ℕ → ℝ}
    (hr : Run f g H x M e) (k : ℕ) : f (x (k + 1)) ≤ f (x k) ∧ e (k + 1) ≤ e k := by
  obtain ⟨hMp, _, hep, _⟩ := run_inv hg hH hL hr k
  obtain ⟨_, _, hstep⟩ := hr
  obtain ⟨hek, hs⟩ := hstep k
  refine ⟨?_, by rw [hek]; exact min_le_left _ _⟩
  rcases hs with ⟨_, hx', _⟩ | ⟨_, d, ⟨_, _, hf, _⟩, hx', _⟩ | ⟨_, _, y, hy, ⟨hp, hx', _⟩ | ⟨_, hx', _⟩⟩
  · rw [hx']
  · rw [hx']; exact hf
  · rw [hx']; exact passes_le hp hMp hep
  · rw [hx']

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

/-- The potential, scaled by `log 2`. -/
noncomputable def Qp (f : Vec n → ℝ) (flow ε L : ℝ) (x : Vec n) (M e : ℝ) : ℝ :=
  128 * Real.log 2 * Real.sqrt L / (ε * Real.sqrt ε) * (f x - flow) + 2 * Real.log (e / ε) +
    |Real.log M - Real.log (2 * L)|

lemma log_half {e ε e' : ℝ} (hε : 0 < ε) (he' : ε < e') (h : e' ≤ e / 2) :
    Real.log (e' / ε) ≤ Real.log (e / ε) - Real.log 2 := by
  have h1 : Real.log (e' / ε) ≤ Real.log (e / 2 / ε) :=
    Real.log_le_log (div_pos (by linarith) hε) (div_le_div_of_nonneg_right h hε.le)
  have h2 : e / 2 / ε = (e / ε) / 2 := by ring
  have he : 0 < e / ε := div_pos (by linarith) hε
  rw [h2, Real.log_div he.ne' (by norm_num)] at h1
  exact h1

lemma good_drop {M e ε L dlt gy : ℝ} (hM : 0 < M) (hL : 0 < L) (hε : 0 < ε) (hεe : ε < e)
    (hM4 : M ≤ 4 * L) (hgy : e / 2 < gy) (hd : 0 ≤ dlt)
    (hp : min (gy ^ 2 / Real.sqrt e) (e * Real.sqrt e) ≤ 8 * Real.sqrt M * dlt) :
    2 * Real.log 2 ≤ 128 * Real.log 2 * Real.sqrt L / (ε * Real.sqrt ε) * dlt := by
  have he : 0 < e := by linarith
  have hw : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  have hu : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hl : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hw2 : Real.sqrt e ^ 2 = e := Real.sq_sqrt he.le
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmin : e * Real.sqrt e / 4 ≤ min (gy ^ 2 / Real.sqrt e) (e * Real.sqrt e) := by
    apply le_min
    · rw [le_div_iff₀ hw]
      have : (e / 2) ^ 2 ≤ gy ^ 2 := pow_le_pow_left₀ (by linarith) hgy.le 2
      have e1 : e * Real.sqrt e / 4 * Real.sqrt e = (e / 2) ^ 2 := by
        have : e * Real.sqrt e / 4 * Real.sqrt e = e * (Real.sqrt e ^ 2) / 4 := by ring
        rw [this, hw2]; ring
      linarith
    · linarith [mul_pos he hw]
  have hm : Real.sqrt M ≤ 2 * Real.sqrt L := by
    have : Real.sqrt M ≤ Real.sqrt (4 * L) := Real.sqrt_le_sqrt hM4
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    exact this
  have hew : ε * Real.sqrt ε ≤ e * Real.sqrt e :=
    mul_le_mul hεe.le (Real.sqrt_le_sqrt hεe.le) hu.le he.le
  have h1 : ε * Real.sqrt ε ≤ 64 * Real.sqrt L * dlt := by
    have : 8 * Real.sqrt M * dlt ≤ 16 * Real.sqrt L * dlt := by nlinarith
    linarith
  have hεu : 0 < ε * Real.sqrt ε := mul_pos hε hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hεu]
  nlinarith

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma q_drop (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) {flow : ℝ}
    {x : ℕ → Vec n} {M e : ℕ → ℝ} (hr : Run f g H x M e) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (h1 : ε < e k) (h2 : ε < e (k + 1)) :
    Qp f flow ε L (x (k + 1)) (M (k + 1)) (e (k + 1)) ≤
      Qp f flow ε L (x k) (M k) (e k) - Real.log 2 := by
  obtain ⟨hMp, hMb, hep, hel⟩ := run_inv hg hH hL hr k
  obtain ⟨hfm, hee⟩ := run_mono hg hH hL hr k
  obtain ⟨hek, hs⟩ := hr.2.2 k
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := 128 * Real.log 2 * Real.sqrt L / (ε * Real.sqrt ε) with hAdef
  have hA : 0 ≤ A := by positivity
  have hfA : A * (f (x (k + 1)) - flow) ≤ A * (f (x k) - flow) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have hlog : Real.log (e (k + 1) / ε) ≤ Real.log (e k / ε) :=
    Real.log_le_log (div_pos (by linarith) hε) (div_le_div_of_nonneg_right hee hε.le)
  have hc : Real.log (2 * L) = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hL0.ne'
  unfold Qp
  rw [← hAdef]
  rcases hs with ⟨hg0, _, _⟩ | ⟨_, d, ⟨_, _, _, hgd⟩, hx', hM'⟩ |
      ⟨_, _, y, hy, ⟨hp, hx', hM'⟩ | ⟨hnp, hx', hM'⟩⟩
  · rw [hg0, norm_zero] at hel; linarith
  · have hh : e (k + 1) ≤ e k / 2 := by
      rw [hek, hx']; exact le_trans (min_le_right _ _) hgd
    have := log_half hε h2 hh
    rw [hM']; linarith
  · have hβ : |Real.log (M (k + 1)) - Real.log (2 * L)| ≤
        |Real.log (M k) - Real.log (2 * L)| + Real.log 2 := by
      rw [hM', Real.log_div hMp.ne' (by norm_num)]
      have := abs_sub (Real.log (M k) - Real.log (2 * L)) (Real.log 2)
      have e1 : Real.log (M k) - Real.log 2 - Real.log (2 * L) =
          Real.log (M k) - Real.log (2 * L) - Real.log 2 := by ring
      rw [e1]; linarith [abs_of_pos hb]
    by_cases hh : e (k + 1) ≤ e k / 2
    · have := log_half hε h2 hh
      linarith
    by_cases hbig : 4 * L < M k
    · have hl4 : Real.log (4 * L) < Real.log (M k) := Real.log_lt_log (by positivity) hbig
      have h4 : Real.log (4 * L) = 2 * Real.log 2 + Real.log L := by
        rw [Real.log_mul (by norm_num) hL0.ne', show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      rw [hM', Real.log_div hMp.ne' (by norm_num)]
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    push Not at hbig hh
    have hgy : e k / 2 < ‖g (x (k + 1))‖ := by
      by_contra hc'; push Not at hc'
      exact absurd (le_trans (by rw [hek]; exact min_le_right _ _) hc') (not_le.2 hh)
    have hp' : Passes f g (x k) (x (k + 1)) (M k) (e k) := by rw [hx']; exact hp
    have hgood := good_drop hMp hL0 hε h1 hbig hgy (by linarith) hp'
    rw [← hAdef] at hgood
    have e1 : A * (f (x k) - f (x (k + 1))) = A * (f (x k) - flow) - A * (f (x (k + 1)) - flow) := by
      ring
    linarith
  · have hlt : M k < L := by
      by_contra hc'; push Not at hc'; exact hnp (fallback_pass hg hH hL hy hc' hMp hep)
    have hll : Real.log (M k) < Real.log L := Real.log_lt_log hMp hlt
    have he' : e (k + 1) = e k := by rw [hek, hx']; exact min_eq_left hel
    rw [hM', hx', he', Real.log_mul (by norm_num) hMp.ne', hc]
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma e_gt {x : ℕ → Vec n} {M e : ℕ → ℝ} (hr : Run f g H x M e) {ε : ℝ} (k : ℕ)
    (h : ∀ i ≤ k, ε < ‖g (x i)‖) : ε < e k := by
  induction k with
  | zero => rw [hr.2.1]; exact h 0 le_rfl
  | succ k ih =>
    rw [(hr.2.2 k).1]
    exact lt_min (ih fun i hi => h i (by omega)) (h (k + 1) le_rfl)

lemma steps_le (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) {flow : ℝ} (hlow : ∀ x, flow ≤ f x)
    {x : ℕ → Vec n} {M e : ℕ → ℝ} (hr : Run f g H x M e) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (h : ∀ i ≤ k, ε < ‖g (x i)‖) :
    (k : ℝ) * Real.log 2 ≤ Qp f flow ε L (x 0) (M 0) (e 0) := by
  have hq : ∀ i ≤ k, Qp f flow ε L (x i) (M i) (e i) ≤
      Qp f flow ε L (x 0) (M 0) (e 0) - i * Real.log 2 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have := q_drop (flow := flow) hg hH hL hL0 hr hε i
        (e_gt hr i fun j hj => h j (by omega)) (e_gt hr (i + 1) fun j hj => h j (by omega))
      have := ih (by omega)
      push_cast; linarith
  have hk := hq k le_rfl
  have hpos : 0 ≤ Qp f flow ε L (x k) (M k) (e k) := by
    unfold Qp
    have hek := e_gt hr k h
    have h1 : 0 ≤ Real.log (e k / ε) :=
      Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have h2 : 0 ≤ 128 * Real.log 2 * Real.sqrt L / (ε * Real.sqrt ε) * (f (x k) - flow) := by
      have := hlow (x k)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      apply mul_nonneg (by positivity) (by linarith)
    have := abs_nonneg (Real.log (M k) - Real.log (2 * L))
    linarith
  linarith

lemma global_rate (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) {flow : ℝ} (hlow : ∀ x, flow ≤ f x)
    {x : ℕ → Vec n} {M e : ℕ → ℝ} (hr : Run f g H x M e) (ε U : ℝ) (hε : 0 < ε)
    (hεU : ε ≤ U) (hU : ‖g (x 0)‖ ≤ U) :
    ∃ k : ℕ, ‖g (x k)‖ ≤ ε ∧ (∀ i < k, ε < ‖g (x i)‖) ∧
      (k : ℝ) ≤ 128 * ((f (x 0) - flow) * Real.sqrt L / (ε * Real.sqrt ε) +
        |Real.log L| + Real.log (U / ε) + 1) := by
  classical
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  set Q0 := Qp f flow ε L (x 0) (M 0) (e 0) with hQ0
  have hex : ∃ k, ‖g (x k)‖ ≤ ε := by
    by_contra hc
    push Not at hc
    have := steps_le hg hH hL hL0 hlow hr hε (⌊Q0 / Real.log 2⌋₊ + 1) (fun i _ => hc i)
    have h3 := Nat.lt_floor_add_one (Q0 / Real.log 2)
    rw [div_lt_iff₀ hb] at h3
    push_cast at this
    linarith
  set K := Nat.find hex with hK
  have hKs : ‖g (x K)‖ ≤ ε := Nat.find_spec hex
  have hKm : ∀ i < K, ε < ‖g (x i)‖ := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  refine ⟨K, hKs, hKm, ?_⟩
  have hD : 0 ≤ f (x 0) - flow := by linarith [hlow (x 0)]
  have hlogU : 0 ≤ Real.log (U / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hRHS : 0 ≤ (f (x 0) - flow) * Real.sqrt L / (ε * Real.sqrt ε) := by positivity
  rcases Nat.eq_zero_or_pos K with hK0 | hKp
  · rw [hK0]; push_cast
    have := abs_nonneg (Real.log L); linarith
  obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hsteps := steps_le hg hH hL hL0 hlow hr hε j (fun i hi => hKm i (by omega))
  have hg0 : ε < ‖g (x 0)‖ := hKm 0 (by omega)
  -- bound Q0
  have hQ : Q0 + Real.log 2 ≤ Real.log 2 * (128 * ((f (x 0) - flow) * Real.sqrt L /
      (ε * Real.sqrt ε) + |Real.log L| + Real.log (U / ε) + 1)) := by
    rw [hQ0]; unfold Qp
    rw [hr.1, hr.2.1, Real.log_one, Real.log_mul (by norm_num) hL0.ne']
    have h1 : Real.log (‖g (x 0)‖ / ε) ≤ Real.log (U / ε) :=
      Real.log_le_log (div_pos (by linarith) hε) (div_le_div_of_nonneg_right hU hε.le)
    have h2 : |0 - (Real.log 2 + Real.log L)| ≤ Real.log 2 + |Real.log L| := by
      rw [zero_sub, abs_neg]
      calc |Real.log 2 + Real.log L| ≤ |Real.log 2| + |Real.log L| := abs_add_le _ _
        _ = Real.log 2 + |Real.log L| := by rw [abs_of_pos hb]
    have h3 : 128 * Real.log 2 * Real.sqrt L / (ε * Real.sqrt ε) * (f (x 0) - flow) =
        Real.log 2 * 128 * ((f (x 0) - flow) * Real.sqrt L / (ε * Real.sqrt ε)) := by ring
    have h4 : 2 * Real.log (U / ε) ≤ Real.log 2 * 128 * Real.log (U / ε) := by nlinarith
    have h5 : |Real.log L| ≤ Real.log 2 * 128 * |Real.log L| := by
      nlinarith [abs_nonneg (Real.log L)]
    nlinarith
  rw [hj]
  push_cast
  have : ((j : ℝ) + 1) * Real.log 2 ≤ Real.log 2 * (128 * ((f (x 0) - flow) * Real.sqrt L /
      (ε * Real.sqrt ε) + |Real.log L| + Real.log (U / ε) + 1)) := by linarith
  rw [mul_comm] at this
  exact le_of_mul_le_mul_left this hb

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma solvable {A : Vec n →L[ℝ] Vec n} {ρ : ℝ} (h : PosShift A ρ) (b : Vec n) :
    ∃ d, A d + ρ • d = b := by
  let T : Vec n →ₗ[ℝ] Vec n := A.toLinearMap + ρ • LinearMap.id
  have hT : ∀ v, T v = A v + ρ • v := fun v => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h1 := h v hne
    have : inner ℝ (T v) v = inner ℝ (A v) v + ρ * ‖v‖ ^ 2 := by
      rw [hT, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
    rw [hv, inner_zero_left] at this
    linarith
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.mp hinj) b
  exact ⟨d, by rw [← hT]; exact hd⟩

lemma unit_of_ne {v : Vec n} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hv).ne']

lemma inner_unit (A : Vec n →L[ℝ] Vec n) {v : Vec n} (hv : v ≠ 0) :
    inner ℝ (A v) v = ‖v‖ ^ 2 * inner ℝ (A (‖v‖⁻¹ • v)) (‖v‖⁻¹ • v) := by
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have : ‖v‖ ≠ 0 := (norm_pos_iff.2 hv).ne'
  field_simp

lemma positive_sphere {A : Vec n →L[ℝ] Vec n} (h : ∀ v : Vec n, v ≠ 0 → 0 < inner ℝ (A v) v) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : Vec n, m * ‖v‖ ^ 2 ≤ inner ℝ (A v) v := by
  have hcont : Continuous fun v : Vec n => inner ℝ (A v) v := by fun_prop
  by_cases hS : (Metric.sphere (0 : Vec n) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec n) 1).exists_isMinOn hS hcont.continuousOn
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; norm_num at hu1
    refine ⟨inner ℝ (A u) u, h u hu0, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    rw [inner_unit A hv]
    have := hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec n) 1 by simpa using unit_of_ne hv)
    simp only [mem_setOf_eq] at this
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  · refine ⟨1, one_pos, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    exact absurd ⟨‖v‖⁻¹ • v, by simpa using unit_of_ne hv⟩ hS

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma coercive_norm {A : Vec n →L[ℝ] Vec n} {m : ℝ} (h : ∀ v, m * ‖v‖ ^ 2 ≤ inner ℝ (A v) v)
    (u : Vec n) : m * ‖u‖ ≤ ‖A u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  have hp : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 := le_trans (h u) (real_inner_le_norm _ _)
  have : m * ‖u‖ * ‖u‖ ≤ ‖A u‖ * ‖u‖ := by nlinarith
  exact le_of_mul_le_mul_right this hp

lemma newton_dir {A : Vec n →L[ℝ] Vec n} {m G : ℝ} {b d : Vec n} (hm : 0 < m) (hG : 0 ≤ G)
    (h : ∀ v, m * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) (hnb : ‖b‖ = G) (hd : A d + G • d = -b) :
    ‖d‖ ≤ G / m ∧ m * ‖d‖ ^ 2 ≤ inner ℝ (A d) d := by
  refine ⟨?_, h d⟩
  have h1 : inner ℝ (A d) d + G * ‖d‖ ^ 2 = -inner ℝ b d := by
    have := congrArg (fun w => inner ℝ w d) hd
    simp only [inner_add_left, inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq,
      conj_trivial] at this
    linarith
  have h2 : -inner ℝ b d ≤ G * ‖d‖ := by
    have := neg_le_abs (inner ℝ b d)
    have := abs_real_inner_le_norm b d
    rw [hnb] at this; linarith
  have h3 := h d
  rw [le_div_iff₀ hm]
  by_cases hd0 : d = 0
  · simp [hd0]; exact hG
  have hp : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have : ‖d‖ * m * ‖d‖ ≤ G * ‖d‖ := by nlinarith [mul_nonneg hG (sq_nonneg ‖d‖)]
  have := le_of_mul_le_mul_right (by linarith : ‖d‖ * m * ‖d‖ ≤ G * ‖d‖) hp
  linarith

lemma newton_grad (hH : ∀ x, HasFDerivAt g (H x) x) (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖)
    {x d : Vec n} (hd : H x d + ‖g x‖ • d = -g x) :
    ‖g (x + d)‖ ≤ L / 2 * ‖d‖ ^ 2 + ‖g x‖ * ‖d‖ := by
  have h2 : g x + H x d = -(‖g x‖ • d) := by
    have := hd; rw [← sub_eq_zero] at this ⊢; rw [← this]; abel
  have e1 : g (x + d) = (g (x + d) - g x - H x d) + (-‖g x‖ • d) := by
    rw [neg_smul, ← h2]; abel
  rw [e1]
  calc ‖(g (x + d) - g x - H x d) + (-‖g x‖ • d)‖
      ≤ ‖g (x + d) - g x - H x d‖ + ‖-‖g x‖ • d‖ := norm_add_le _ _
    _ ≤ L / 2 * ‖d‖ ^ 2 + ‖g x‖ * ‖d‖ := by
        gcongr
        · exact grad_err hH hL x d
        · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_norm]

lemma newton_val (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) {x d : Vec n} {m : ℝ} (hm : 0 < m)
    (hco : m * ‖d‖ ^ 2 ≤ inner ℝ (H x d) d) (hd : H x d + ‖g x‖ • d = -g x)
    (hsmall : L * ‖d‖ ≤ 3 * m) : f (x + d) ≤ f x := by
  have hval := val_err hg hH hL x d
  have h1 : inner ℝ (g x) d = -inner ℝ (H x d) d - ‖g x‖ * ‖d‖ ^ 2 := by
    have := congrArg (fun w => inner ℝ w d) hd
    simp only [inner_add_left, inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq,
      conj_trivial] at this
    linarith
  have h2 : L * ‖d‖ ^ 3 ≤ 3 * m * ‖d‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖d‖)
    nlinarith
  nlinarith [mul_nonneg (norm_nonneg (g x)) (sq_nonneg ‖d‖)]

lemma newton_dist (hH : ∀ x, HasFDerivAt g (H x) x) (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖)
    {x d z : Vec n} {m B : ℝ} (hm : 0 < m) (hL0 : 0 ≤ L)
    (hco : ∀ v, m * ‖v‖ ^ 2 ≤ inner ℝ (H x v) v) (hd : H x d + ‖g x‖ • d = -g x)
    (hz : g z = 0) (hB : ‖g x‖ ≤ B * ‖x - z‖) :
    ‖x + d - z‖ ≤ (3 * L / 2 + B ^ 2 / m) / m * ‖x - z‖ ^ 2 := by
  set w := x - z with hw
  have hG0 : 0 ≤ ‖g x‖ := norm_nonneg _
  obtain ⟨hdn, _⟩ := newton_dir hm hG0 hco rfl hd
  have herr : ‖g x - g z - H z w‖ ≤ L / 2 * ‖w‖ ^ 2 := by
    have := grad_err hH hL z w
    rwa [show z + w = x by rw [hw]; abel] at this
  have key : H x (x + d - z) = ((H x - H z) w - (g x - g z - H z w)) - ‖g x‖ • d := by
    have : H x d = -g x - ‖g x‖ • d := by rw [← hd]; abel
    rw [show x + d - z = w + d by rw [hw]; abel, map_add, this, hz]
    simp only [ContinuousLinearMap.sub_apply]; abel
  have hnorm : ‖H x (x + d - z)‖ ≤ (3 * L / 2 + B ^ 2 / m) * ‖w‖ ^ 2 := by
    rw [key]
    have t1 : ‖(H x - H z) w‖ ≤ L * ‖w‖ * ‖w‖ :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul_of_nonneg_right (by rw [hw]; exact hL x z) (norm_nonneg _))
    have t2 : ‖‖g x‖ • d‖ ≤ B ^ 2 / m * ‖w‖ ^ 2 := by
      rw [norm_smul, norm_norm]
      have hB0 : 0 ≤ B * ‖w‖ := le_trans hG0 hB
      calc ‖g x‖ * ‖d‖ ≤ ‖g x‖ * (‖g x‖ / m) := mul_le_mul_of_nonneg_left hdn hG0
        _ = ‖g x‖ ^ 2 / m := by ring
        _ ≤ (B * ‖w‖) ^ 2 / m := by
            apply div_le_div_of_nonneg_right _ hm.le
            exact pow_le_pow_left₀ hG0 hB 2
        _ = B ^ 2 / m * ‖w‖ ^ 2 := by ring
    calc ‖((H x - H z) w - (g x - g z - H z w)) - ‖g x‖ • d‖
        ≤ ‖(H x - H z) w‖ + ‖g x - g z - H z w‖ + ‖‖g x‖ • d‖ := by
          refine le_trans (norm_sub_le _ _) ?_
          gcongr; exact norm_sub_le _ _
      _ ≤ L * ‖w‖ * ‖w‖ + L / 2 * ‖w‖ ^ 2 + B ^ 2 / m * ‖w‖ ^ 2 := by gcongr
      _ = (3 * L / 2 + B ^ 2 / m) * ‖w‖ ^ 2 := by ring
  have hc := coercive_norm hco (x + d - z)
  rw [le_div_iff₀ hm] at *
  calc ‖x + d - z‖ = m * ‖x + d - z‖ / m := by field_simp
    _ ≤ ‖H x (x + d - z)‖ / m := div_le_div_of_nonneg_right hc hm.le
    _ ≤ (3 * L / 2 + B ^ 2 / m) * ‖w‖ ^ 2 / m := div_le_div_of_nonneg_right hnorm hm.le
    _ = (3 * L / 2 + B ^ 2 / m) / m * ‖w‖ ^ 2 := by ring

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma e_zero {x : ℕ → Vec n} {M e : ℕ → ℝ} (hr : Run f g H x M e)
    (hinv : ∀ k, 0 ≤ e k) (k : ℕ) (h : e k = 0) : g (x k) = 0 := by
  induction k with
  | zero => rw [hr.2.1] at h; exact norm_eq_zero.1 h
  | succ k ih =>
    obtain ⟨hek, hs⟩ := hr.2.2 k
    rw [hek] at h
    rcases min_choice (e k) ‖g (x (k + 1))‖ with hm | hm
    · rw [hm] at h
      have hg0 := ih h
      rcases hs with ⟨_, hx', _⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
      · rw [hx']; exact hg0
      · exact absurd hg0 hne
      · exact absurd hg0 hne
    · rw [hm] at h; exact norm_eq_zero.1 h

lemma fresh {x : ℕ → Vec n} {M e : ℕ → ℝ} (hr : Run f g H x M e)
    (hinv : ∀ k, 0 ≤ e k ∧ e k ≤ ‖g (x k)‖)
    (hlim : Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 0)) (K : ℕ) :
    ∃ k, K ≤ k ∧ e k = ‖g (x k)‖ := by
  by_contra hc
  push Not at hc
  have hlt : ∀ k, K ≤ k → e k < ‖g (x k)‖ := fun k hk =>
    lt_of_le_of_ne (hinv k).2 (hc k hk)
  have hconst : ∀ j, e (K + j) = e K := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hek := (hr.2.2 (K + j)).1
      have h1 := hlt (K + j + 1) (by omega)
      rw [show K + (j + 1) = K + j + 1 by ring, hek] at *
      rcases min_choice (e (K + j)) ‖g (x (K + j + 1))‖ with hm | hm
      · rw [hm, ih]
      · rw [hek, hm] at h1; exact absurd h1 (lt_irrefl _)
  rcases (hinv K).1.lt_or_eq with hpos | hzero
  · obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
    have := hk (K + k) (by omega)
    have := hlt (K + k) (by omega)
    rw [hconst k] at this
    linarith
  · have := e_zero hr (fun k => (hinv k).1) K hzero.symm
    exact hc K le_rfl (by rw [← hzero, this, norm_zero])

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

/-- One step inside the ball: the trial step is taken and contracts. -/
lemma local_step (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) {z : Vec n} (hz : g z = 0)
    {m B r : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hr0 : 0 < r)
    (hco : ∀ y, ‖y - z‖ < r → ∀ v, m * ‖v‖ ^ 2 ≤ inner ℝ (H y v) v)
    (hGB : ∀ y, ‖y - z‖ < r → ‖g y‖ ≤ B * ‖y - z‖)
    (hQ : (3 * L / 2 + B ^ 2 / m) / m * r ≤ 1 / 2)
    (hA : (L / (2 * m ^ 2) + 1 / m) * (B * r) ≤ 1 / 2)
    (hV : L * (B * r) ≤ 3 * m ^ 2)
    {x : ℕ → Vec n} {M e : ℕ → ℝ} (hrun : Run f g H x M e) (k : ℕ)
    (hk : ‖x k - z‖ < r) (hek : e k = ‖g (x k)‖) :
    ‖x (k + 1) - z‖ ≤ 1 / 2 * ‖x k - z‖ ∧ e (k + 1) = ‖g (x (k + 1))‖ ∧
      ‖g (x (k + 1))‖ ≤ (L / (2 * m ^ 2) + 1 / m) * ‖g (x k)‖ ^ 2 := by
  set y := x k with hy
  set G := ‖g y‖ with hGdef
  have hG0 : 0 ≤ G := norm_nonneg _
  have hcoy := hco y hk
  have hGr : G ≤ B * r := le_trans (hGB y hk) (mul_le_mul_of_nonneg_left hk.le hB)
  have hw0 : 0 ≤ ‖y - z‖ := norm_nonneg _
  -- facts for any solution d
  have hdist : ∀ d, H y d + G • d = -g y → ‖y + d - z‖ ≤ 1 / 2 * ‖y - z‖ := by
    intro d hd
    have h := newton_dist hH hL hm hL0.le hcoy hd hz (hGB y hk)
    have hQ0 : 0 ≤ (3 * L / 2 + B ^ 2 / m) / m := by positivity
    calc ‖y + d - z‖ ≤ (3 * L / 2 + B ^ 2 / m) / m * ‖y - z‖ ^ 2 := h
      _ = (3 * L / 2 + B ^ 2 / m) / m * ‖y - z‖ * ‖y - z‖ := by ring
      _ ≤ (3 * L / 2 + B ^ 2 / m) / m * r * ‖y - z‖ := by gcongr
      _ ≤ 1 / 2 * ‖y - z‖ := by gcongr
  have hgrad : ∀ d, H y d + G • d = -g y →
      ‖g (y + d)‖ ≤ (L / (2 * m ^ 2) + 1 / m) * G ^ 2 ∧ L * ‖d‖ ≤ 3 * m := by
    intro d hd
    obtain ⟨hdn, _⟩ := newton_dir hm hG0 hcoy rfl hd
    have h1 := newton_grad hH hL hd
    have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
    refine ⟨?_, ?_⟩
    · have : L / 2 * ‖d‖ ^ 2 + G * ‖d‖ ≤ L / 2 * (G / m) ^ 2 + G * (G / m) := by
        gcongr
      have e1 : L / 2 * (G / m) ^ 2 + G * (G / m) = (L / (2 * m ^ 2) + 1 / m) * G ^ 2 := by
        field_simp
      linarith
    · have : L * ‖d‖ ≤ L * (G / m) := mul_le_mul_of_nonneg_left hdn hL0.le
      have h2 : L * (G / m) ≤ 3 * m := by
        rw [mul_div_assoc', div_le_iff₀ hm]
        nlinarith [mul_le_mul_of_nonneg_left hGr hL0.le]
      linarith
  have hhalf : (L / (2 * m ^ 2) + 1 / m) * G ^ 2 ≤ G / 2 := by
    have hA0 : 0 ≤ L / (2 * m ^ 2) + 1 / m := by positivity
    have := mul_le_mul_of_nonneg_left hGr hA0
    nlinarith
  obtain ⟨hek1, hs⟩ := hrun.2.2 k
  rw [← hy] at hs
  rcases hs with ⟨hg0, hx', _⟩ | ⟨_, d, ⟨_, hd, _, _⟩, hx', _⟩ | ⟨hne, hno, _⟩
  · -- stopped, and d = 0 solves the equation
    have h0 : H y 0 + G • (0 : Vec n) = -g y := by rw [hg0]; simp
    have := hdist 0 h0
    rw [add_zero] at this
    have hg1 : g (x (k + 1)) = 0 := by rw [hx']; exact hg0
    refine ⟨by rw [hx']; exact this, ?_, by rw [hg1, norm_zero]; positivity⟩
    rw [hek1, hek, hg1, norm_zero]; exact min_eq_right hG0
  · obtain ⟨hgd, _⟩ := hgrad d hd
    refine ⟨by rw [hx']; exact hdist d hd, ?_, by rw [hx']; exact hgd⟩
    rw [hek1, hek, hx']
    exact min_eq_right (by linarith)
  · exfalso
    have hps : PosShift (H y) G := by
      intro v hv
      have := hcoy v
      have : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
      nlinarith
    obtain ⟨d, hd⟩ := solvable hps (-g y)
    obtain ⟨hgd, hsm⟩ := hgrad d hd
    apply hno d
    refine ⟨hps, hd, newton_val hg hH hL hm (hcoy d) hd hsm, ?_⟩
    rw [hek]; linarith

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma near_local (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (z : Vec n) (hz : g z = 0)
    (hpd : ∀ v : Vec n, v ≠ 0 → 0 < inner ℝ (H z v) v) :
    ∃ r : ℝ, 0 < r ∧ ∀ x M e, Run f g H x M e → ∀ k, ‖x k - z‖ < r →
      e k = ‖g (x k)‖ → Tendsto x atTop (𝓝 z) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ‖g (x (j + 1))‖ ≤ C * ‖g (x j)‖ ^ 2 := by
  obtain ⟨m0, hm0, hpd'⟩ := positive_sphere hpd
  set m := m0 / 2 with hmdef
  have hm : 0 < m := by positivity
  set B := ‖H z‖ + L with hBdef
  have hB : 0 ≤ B := by positivity
  set Ac := L / (2 * m ^ 2) + 1 / m with hAc
  have hAc0 : 0 < Ac := by positivity
  set Qc := (3 * L / 2 + B ^ 2 / m) / m with hQc
  have hQc0 : 0 ≤ Qc := by positivity
  set r := min (min 1 (m0 / (2 * L))) (min (1 / (2 * Qc + 1))
    (min (1 / (2 * Ac * B + 1)) (3 * m ^ 2 / (L * B + 1)))) with hrdef
  have hr0 : 0 < r := by
    simp only [hrdef, lt_min_iff]
    refine ⟨⟨one_pos, by positivity⟩, by positivity, by positivity, by positivity⟩
  have hr1 : r ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr2 : r ≤ m0 / (2 * L) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr3 : r ≤ 1 / (2 * Qc + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr4 : r ≤ 1 / (2 * Ac * B + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr5 : r ≤ 3 * m ^ 2 / (L * B + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hQ : Qc * r ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hr3 hQc0
    have h2 : Qc * (1 / (2 * Qc + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hA : Ac * (B * r) ≤ 1 / 2 := by
    have h0 : 0 ≤ Ac * B := by positivity
    have := mul_le_mul_of_nonneg_left hr4 h0
    have h2 : Ac * B * (1 / (2 * Ac * B + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    calc Ac * (B * r) = Ac * B * r := by ring
      _ ≤ 1 / 2 := by linarith
  have hV : L * (B * r) ≤ 3 * m ^ 2 := by
    have h0 : 0 ≤ L * B := by positivity
    have := mul_le_mul_of_nonneg_left hr5 h0
    have h2 : L * B * (3 * m ^ 2 / (L * B + 1)) ≤ 3 * m ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg m]
    calc L * (B * r) = L * B * r := by ring
      _ ≤ 3 * m ^ 2 := by linarith
  have hco : ∀ y, ‖y - z‖ < r → ∀ v, m * ‖v‖ ^ 2 ≤ inner ℝ (H y v) v := by
    intro y hy v
    have h1 := hpd' v
    have h2 : inner ℝ (H y v) v = inner ℝ (H z v) v + inner ℝ ((H y - H z) v) v := by
      simp [inner_sub_left]
    have h3 : |inner ℝ ((H y - H z) v) v| ≤ L * r * ‖v‖ ^ 2 := by
      calc |inner ℝ ((H y - H z) v) v| ≤ ‖(H y - H z) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖H y - H z‖ * ‖v‖ * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ L * r * ‖v‖ * ‖v‖ := by
            gcongr; exact le_trans (hL y z) (mul_le_mul_of_nonneg_left hy.le hL0.le)
        _ = L * r * ‖v‖ ^ 2 := by ring
    have h4 : L * r ≤ m0 / 2 := by
      have := mul_le_mul_of_nonneg_left hr2 hL0.le
      have e1 : L * (m0 / (2 * L)) = m0 / 2 := by field_simp
      linarith
    have h5 : L * r * ‖v‖ ^ 2 ≤ m0 / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have := neg_abs_le (inner ℝ ((H y - H z) v) v)
    rw [hmdef]; linarith
  have hGB : ∀ y, ‖y - z‖ < r → ‖g y‖ ≤ B * ‖y - z‖ := by
    intro y hy
    have herr := grad_err hH hL z (y - z)
    rw [show z + (y - z) = y by abel, hz, sub_zero] at herr
    have hw0 : 0 ≤ ‖y - z‖ := norm_nonneg _
    calc ‖g y‖ = ‖(g y - H z (y - z)) + H z (y - z)‖ := by rw [sub_add_cancel]
      _ ≤ ‖g y - H z (y - z)‖ + ‖H z (y - z)‖ := norm_add_le _ _
      _ ≤ L / 2 * ‖y - z‖ ^ 2 + ‖H z‖ * ‖y - z‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖y - z‖ := by
          have : ‖y - z‖ ≤ 1 := le_trans hy.le hr1
          have h2 : ‖y - z‖ ^ 2 ≤ ‖y - z‖ := by nlinarith
          have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ L / 2)
          rw [hBdef]; nlinarith
  refine ⟨r, hr0, fun x M e hrun k hk hek => ?_⟩
  have step := fun j hj hej => local_step hg hH hL hL0 hz hm hB hr0 hco hGB hQ hA hV hrun j hj hej
  have hP : ∀ i, ‖x (k + i) - z‖ ≤ (1 / 2) ^ i * ‖x k - z‖ ∧ e (k + i) = ‖g (x (k + i))‖ := by
    intro i
    induction i with
    | zero => simp [hek]
    | succ i ih =>
      have hb : ‖x (k + i) - z‖ < r := by
        refine lt_of_le_of_lt (le_trans ih.1 ?_) hk
        have : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [norm_nonneg (x k - z)]
      obtain ⟨h1, h2, _⟩ := step (k + i) hb ih.2
      refine ⟨?_, h2⟩
      calc ‖x (k + (i + 1)) - z‖ ≤ 1 / 2 * ‖x (k + i) - z‖ := h1
        _ ≤ 1 / 2 * ((1 / 2) ^ i * ‖x k - z‖) := by gcongr; exact ih.1
        _ = (1 / 2) ^ (i + 1) * ‖x k - z‖ := by ring
  refine ⟨?_, Ac, hAc0, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat k]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ i * ‖x k - z‖) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const ‖x k - z‖
      simpa using this
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hlim
    rw [add_comm]; exact (hP i).1
  · rw [eventually_atTop]
    refine ⟨k, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
    have hb : ‖x (k + i) - z‖ < r := by
      refine lt_of_le_of_lt (le_trans (hP i).1 ?_) hk
      have : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [norm_nonneg (x k - z)]
    exact (step (k + i) hb (hP i).2).2.2

end OMA.QA
namespace OMA.QA
open OMA.S_arxiv_2502_04799_c2 Filter Topology Set

variable {n : ℕ} {f : Vec n → ℝ} {g : Vec n → Vec n} {H : Vec n → Vec n →L[ℝ] Vec n} {L : ℝ}

lemma conv_local (hg : ∀ x, HasGradientAt f (g x) x) (hH : ∀ x, HasFDerivAt g (H x) x)
    (hL : ∀ x y, ‖H x - H y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) {flow : ℝ} (hlow : ∀ x, flow ≤ f x)
    {x : ℕ → Vec n} {M e : ℕ → ℝ} (hrun : Run f g H x M e) (z : Vec n)
    (hx : Tendsto x atTop (𝓝 z)) (hpd : ∀ v : Vec n, v ≠ 0 → 0 < inner ℝ (H z v) v) :
    g z = 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ‖g (x (k + 1))‖ ≤ C * ‖g (x k)‖ ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hH y).continuousAt
  have hn : Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 ‖g z‖) := ((hgc.tendsto z).comp hx).norm
  have hinv := run_inv hg hH hL hrun
  have hanti : Antitone e := antitone_nat_of_succ_le fun k => (run_mono hg hH hL hrun k).2
  have hz : g z = 0 := by
    by_contra hne
    have hc : 0 < ‖g z‖ := norm_pos_iff.2 hne
    obtain ⟨K1, hK1⟩ := (hn.eventually (lt_mem_nhds (half_lt_self hc))).exists_forall_of_atTop
    have heK : 0 < e K1 := by
      rcases (hinv K1).2.2.1.lt_or_eq with h | h
      · exact h
      · have := e_zero hrun (fun k => (hinv k).2.2.1) K1 h.symm
        have := hK1 K1 le_rfl
        rw [‹g (x K1) = 0›, norm_zero] at this; linarith
    set ε := min (‖g z‖ / 2) (e K1) / 2 with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨k, hk, _, _⟩ := global_rate hg hH hL hL0 hlow hrun ε (max ε ‖g (x 0)‖) hε0
      (le_max_left _ _) (le_max_right _ _)
    by_cases hkK : K1 ≤ k
    · have := hK1 k hkK
      have : ε ≤ ‖g z‖ / 4 := by
        have := min_le_left (‖g z‖ / 2) (e K1); rw [hε]; linarith
      linarith
    · push Not at hkK
      have h1 : e K1 ≤ e k := hanti hkK.le
      have h2 := (hinv k).2.2.2
      have : ε < e K1 := by
        have := min_le_right (‖g z‖ / 2) (e K1); rw [hε]; linarith
      linarith
  refine ⟨hz, ?_⟩
  obtain ⟨r, hr0, hloc⟩ := near_local hg hH hL hL0 z hz hpd
  obtain ⟨K2, hK2⟩ := (hx.eventually (Metric.ball_mem_nhds z hr0)).exists_forall_of_atTop
  rw [hz, norm_zero] at hn
  obtain ⟨k, hk, hek⟩ := fresh hrun (fun k => (hinv k).2.2) hn K2
  have hb : ‖x k - z‖ < r := by
    rw [← dist_eq_norm]; exact hK2 k hk
  exact (hloc x M e hrun k hb hek).2

lemma step_exists (x : Vec n) (M e : ℝ) : ∃ x' M', Step f g H x M e x' M' := by
  classical
  by_cases h0 : g x = 0
  · exact ⟨x, M, Or.inl ⟨h0, rfl, rfl⟩⟩
  by_cases ht : ∃ d, TrialOK f g H x e d
  · obtain ⟨d, hd⟩ := ht
    exact ⟨x + d, M, Or.inr (Or.inl ⟨h0, d, hd, rfl, rfl⟩)⟩
  push Not at ht
  have hy : ∃ y, Fallback g H x M e y := by
    by_cases hv : ∃ v : Vec n, ‖v‖ = 1 ∧ inner ℝ (H x v) v ≤ -Real.sqrt (M * e)
    · obtain ⟨v, hv1, hv2⟩ := hv
      by_cases hs : inner ℝ (g x) v ≤ 0
      · exact ⟨_, Or.inl ⟨v, hv1, hv2, hs, rfl⟩⟩
      · refine ⟨_, Or.inl ⟨-v, by rw [norm_neg, hv1], ?_, ?_, rfl⟩⟩
        · simpa using hv2
        · rw [inner_neg_right]; push Not at hs; linarith
    · push Not at hv
      have hps : PosShift (H x) (2 * Real.sqrt (M * e)) := by
        intro v hne
        have h1 := hv (‖v‖⁻¹ • v) (unit_of_ne hne)
        rw [inner_unit (H x) hne]
        have hp : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
        have hs0 := Real.sqrt_nonneg (M * e)
        nlinarith
      obtain ⟨d, hd⟩ := solvable hps (-g x)
      exact ⟨_, Or.inr ⟨hv, d, hd, rfl⟩⟩
  obtain ⟨y, hy⟩ := hy
  by_cases hp : Passes f g x y M e
  · exact ⟨y, M / 2, Or.inr (Or.inr ⟨h0, ht, y, hy, Or.inl ⟨hp, rfl, rfl⟩⟩)⟩
  · exact ⟨x, 2 * M, Or.inr (Or.inr ⟨h0, ht, y, hy, Or.inr ⟨hp, rfl, rfl⟩⟩)⟩

lemma run_exists (x₀ : Vec n) : ∃ x M e, x 0 = x₀ ∧ Run f g H x M e := by
  classical
  choose F G hF using fun p : Vec n × ℝ × ℝ => step_exists (f := f) (g := g) (H := H) p.1 p.2.1 p.2.2
  let seq : ℕ → Vec n × ℝ × ℝ := fun k => Nat.rec (x₀, 1, ‖g x₀‖)
    (fun _ p => (F p, G p, min p.2.2 ‖g (F p)‖)) k
  refine ⟨fun k => (seq k).1, fun k => (seq k).2.1, fun k => (seq k).2.2, rfl, rfl, rfl, ?_⟩
  intro k
  exact ⟨rfl, hF (seq k)⟩

end OMA.QA
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799_c2.main := by
  intro n f g H L flow hL0 hg hH hL hlow
  refine ⟨fun x₀ => OMA.QA.run_exists x₀, fun x M e hr => ⟨fun ε U hε hεU hU =>
    OMA.QA.global_rate hg hH hL hL0 hlow hr ε U hε hεU hU,
    fun z hx hpd => OMA.QA.conv_local hg hH hL hL0 hlow hr z hx hpd⟩,
    fun z hz hpd => OMA.QA.near_local hg hH hL hL0 z hz hpd⟩
