import OMAStatements.S_mo_225259_c2

-- Upstream: lefttosolve statements/mo-225259-c2.lean (declaration OMA.S_mo_225259_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof: Taylor's theorem with little-o remainder (`taylor_isLittleO_univ`) applied to `f` and `g`
-- at order `m + 1` (if the derivatives agree through `m`, then `f - g = O(t^(m+1)) = o(|t|^r)`), and
-- by strong induction at each order `j ≤ m` (a lone monomial `(t^j / j!) • (f^(j)(0) - g^(j)(0))`
-- that is `o(t^j)` has zero coefficient). Both analytic and C^∞ curves are C^n for every `n`.

open Filter Asymptotics
open scoped Topology

namespace OMA.P_mo_225259_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The degree-`n` Taylor polynomial of `f` at `0`. -/
noncomputable def T (f : ℝ → E) (n : ℕ) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (n + 1), (((k.factorial : ℝ))⁻¹ * t ^ k) • iteratedDeriv k f 0

lemma tay {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ n f) :
    (fun t => f t - T f n t) =o[𝓝 0] fun t : ℝ => t ^ n := by
  have h := taylor_isLittleO_univ (x₀ := 0) hf
  simpa [taylor_within_apply, iteratedDerivWithin_univ, T] using h

lemma tay2 {f g : ℝ → E} {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    (fun t => (f t - g t) - ∑ k ∈ Finset.range (n + 1),
        (((k.factorial : ℝ))⁻¹ * t ^ k) • (iteratedDeriv k f 0 - iteratedDeriv k g 0))
      =o[𝓝 0] fun t : ℝ => t ^ n := by
  have h := (tay hf).sub (tay hg)
  refine h.congr_left (fun t => ?_)
  simp only [T, smul_sub, Finset.sum_sub_distrib]
  abel

/-- A monomial `(c t^j) • v` with `c ≠ 0` that is `o(t^j)` has `v = 0`. -/
lemma mono_zero {j : ℕ} {c : ℝ} (hc : c ≠ 0) {v : E}
    (h : (fun t : ℝ => (c * t ^ j) • v) =o[𝓝 0] fun t : ℝ => t ^ j) : v = 0 := by
  by_contra hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hε : 0 < |c| * ‖v‖ / 2 := by positivity
  have h1 := (h.def hε).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have ht0' : (0 : ℝ) < |t| ^ j := pow_pos (abs_pos.2 ht0) j
  rw [norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs] at ht
  have hc' : 0 < |c| := abs_pos.2 hc
  nlinarith [mul_pos (mul_pos hc' hv') ht0']

lemma core {f g : ℝ → E} (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (m : ℕ) (r : ℝ) (hmr : (m : ℝ) ≤ r) (hr : r < (m : ℝ) + 1) :
    (((fun t => f t - g t) =o[𝓝 0] (fun t : ℝ => |t| ^ r)) ↔
      ∀ j ≤ m, iteratedDeriv j f 0 = iteratedDeriv j g 0) := by
  have hr0 : (0 : ℝ) ≤ r := le_trans (Nat.cast_nonneg m) hmr
  constructor
  · intro H
    -- `|t|^r = O(t^j)` for `j ≤ m`
    have hO : ∀ j ≤ m, (fun t : ℝ => |t| ^ r) =O[𝓝 0] fun t : ℝ => t ^ j := by
      intro j hj
      refine IsBigO.of_bound 1 ?_
      have : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 := by
        have := (continuous_abs.tendsto (0 : ℝ)).eventually
          (eventually_lt_nhds (show |(0 : ℝ)| < 1 by simp))
        exact this.mono fun t ht => ht.le
      filter_upwards [this] with t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r),
        abs_pow, one_mul, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) ht (Nat.cast_nonneg j)
        (le_trans (by exact_mod_cast hj) hmr)
    intro j hj
    induction j using Nat.strong_induction_on with
    | _ j IH =>
      have hlow : ∀ k < j, iteratedDeriv k f 0 - iteratedDeriv k g 0 = 0 := fun k hk =>
        sub_eq_zero.2 (IH k hk (le_trans hk.le hj))
      have hsum : ∀ t : ℝ, ∑ k ∈ Finset.range (j + 1),
          (((k.factorial : ℝ))⁻¹ * t ^ k) • (iteratedDeriv k f 0 - iteratedDeriv k g 0) =
          (((j.factorial : ℝ))⁻¹ * t ^ j) • (iteratedDeriv j f 0 - iteratedDeriv j g 0) := by
        intro t
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        intro k hk
        rw [hlow k (Finset.mem_range.1 hk), smul_zero]
      have h2 := tay2 (hf j) (hg j)
      simp only [hsum] at h2
      have h3 : (fun t : ℝ => (((j.factorial : ℝ))⁻¹ * t ^ j) •
          (iteratedDeriv j f 0 - iteratedDeriv j g 0)) =o[𝓝 0] fun t : ℝ => t ^ j := by
        have := (H.trans_isBigO (hO j hj)).sub h2
        refine this.congr_left (fun t => ?_)
        abel
      exact sub_eq_zero.1 (mono_zero (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos j).ne'))
        h3)
  · intro H
    have hsum : ∀ t : ℝ, ∑ k ∈ Finset.range (m + 1 + 1),
        (((k.factorial : ℝ))⁻¹ * t ^ k) • (iteratedDeriv k f 0 - iteratedDeriv k g 0) =
        (((m + 1).factorial : ℝ)⁻¹ * t ^ (m + 1)) •
          (iteratedDeriv (m + 1) f 0 - iteratedDeriv (m + 1) g 0) := by
      intro t
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro k hk
      rw [sub_eq_zero.2 (H k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))), smul_zero]
    have h2 := tay2 (hf (m + 1)) (hg (m + 1))
    simp only [hsum] at h2
    have hP : (fun t : ℝ => (((m + 1).factorial : ℝ)⁻¹ * t ^ (m + 1)) •
        (iteratedDeriv (m + 1) f 0 - iteratedDeriv (m + 1) g 0)) =O[𝓝 0]
        fun t : ℝ => t ^ (m + 1) := by
      refine IsBigO.of_bound (|((m + 1).factorial : ℝ)⁻¹| *
        ‖iteratedDeriv (m + 1) f 0 - iteratedDeriv (m + 1) g 0‖) (Eventually.of_forall ?_)
      intro t
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      apply le_of_eq
      ring
    have h4 : (fun t => f t - g t) =O[𝓝 0] fun t : ℝ => t ^ (m + 1) := by
      have := h2.isBigO.add hP
      refine this.congr_left (fun t => ?_)
      abel
    -- `t^(m+1) = o(|t|^r)`
    set s : ℝ := (m : ℝ) + 1 - r with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    have h5 : (fun t : ℝ => |t| ^ s) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have := ((Real.continuousAt_rpow_const 0 s (Or.inr hs0.le)).tendsto.comp
        (continuous_abs.tendsto' (0 : ℝ) 0 (by simp)))
      simpa [Real.zero_rpow hs0.ne', Function.comp_def] using this
    have h6 : (fun t : ℝ => |t| ^ r * |t| ^ s) =o[𝓝 0] fun t : ℝ => |t| ^ r * 1 :=
      (isBigO_refl (fun t : ℝ => |t| ^ r) _).mul_isLittleO h5
    have h7 : (fun t : ℝ => t ^ (m + 1)) =o[𝓝 0] fun t : ℝ => |t| ^ r := by
      simp only [mul_one] at h6
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)) h6
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        ← Real.rpow_add' (abs_nonneg t) (by rw [hs]; linarith),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), ← Real.rpow_natCast]
      apply le_of_eq
      congr 1
      rw [hs]; push_cast; ring
    exact h4.trans_isLittleO h7


end OMA.P_mo_225259_c2

open OMA.P_mo_225259_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_225259_c2.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ f g m r hf hg hmr hr
    exact core (fun n => hf.of_le le_top) (fun n => hg.of_le le_top) m r hmr hr
  · intro E _ _ f g m r hf hg hmr hr
    exact core (fun n => hf.of_le (WithTop.coe_le_coe.2 le_top))
      (fun n => hg.of_le (WithTop.coe_le_coe.2 le_top)) m r hmr hr
