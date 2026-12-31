import OMAReductions.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1

-- Reduction existence-of-a-strict-anomalous-transport-exponent-for-a-fix-p-0108.R1.H1.R1 of step existence-of-a-strict-anomalous-transport-exponent-for-a-fix-p-0108.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1
open Real Filter Finset Topology
open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108

-- The discounted sum is unnormalized and s is the natural logarithm
-- of its characteristic time. The sharp exponent will be (L - 1) / 2.
-- Related desk discussion on the parent by @Alex-Bouchet, smoothing
-- in Damanik, Fillman and Ong, arXiv:1505.07292, equation 2.2.

def H1 : Prop :=
  ∀ t : ℕ, (∑' x : ℤ, (x : ℝ)^2 * probAt t x) ≤ (t : ℝ)^2

def H2 : Prop :=
  ∃ L : ℝ, Tendsto (fun s : ℝ => Real.log
    (∑' t : ℕ, Real.exp (-(t : ℝ) / Real.exp s) *
      (∑' x : ℤ, (x : ℝ)^2 * probAt t x)) / s) atTop (𝓝 L)

lemma abel_sum (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ (t : ℝ)^2)
    (s : ℝ) : Summable (fun t : ℕ => exp (-(t : ℝ) / exp s) * a t) := by
  apply Summable.of_nonneg_of_le (fun t => mul_nonneg (exp_pos _).le (ha t))
    _ (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := (exp s)⁻¹) (by positivity))
  intro t
  calc
    _ ≤ exp (-(t : ℝ) / exp s) * (t : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (hb t) (exp_pos _).le
    _ = _ := by rw [mul_comm]; congr 2; ring

lemma early_window (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ (t : ℝ)^2)
    (T : ℕ) (hT : 0 < (T : ℝ)) :
    exp (-1) * (∑ t ∈ range (T + 1), a t) ≤
      ∑' t : ℕ, exp (-(t : ℝ) / exp (log T)) * a t := by
  rw [Finset.mul_sum]
  refine le_trans ?_ ((abel_sum a ha hb (log T)).sum_le_tsum (range (T + 1))
    (fun t _ => mul_nonneg (exp_pos _).le (ha t)))
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (ha t)
  rw [exp_log hT, le_div_iff₀ hT]
  have h : (t : ℝ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
  linarith

-- For t > T, shifting s to s - log(1+2s) saves a factor exp(-2s).
lemma late_window (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ (t : ℝ)^2)
    (T : ℕ) (s : ℝ) (hs : 0 < s) (he : exp s = T) :
    (∑' t : ℕ, exp (-(t : ℝ) / exp (s - log (1 + 2*s))) * a t) ≤
      (∑ t ∈ range (T+1), a t) + exp (-2*s) *
        (∑' t : ℕ, exp (-(t : ℝ) / exp s) * a t) := by
  let g := fun t : ℕ => exp (-(t : ℝ) / exp s) * a t
  let u := s - log (1 + 2*s)
  have hg : Summable g := abel_sum a ha hb s
  have htail := (summable_nat_add_iff (f := g) (T+1)).mpr hg
  rw [← (abel_sum a ha hb u).sum_add_tsum_nat_add (T+1)]
  apply add_le_add
  · refine sum_le_sum fun t _ => mul_le_of_le_one_left (ha t) ?_
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (exp_pos _).le)
  calc
    _ ≤ ∑' j : ℕ, exp (-2*s) * g (j+(T+1)) := by
      refine ((summable_nat_add_iff (T+1)).mpr (abel_sum a ha hb u)).tsum_le_tsum
        (fun j => ?_) (htail.mul_left _)
      let t := j+(T+1)
      change exp (-(t : ℝ) / exp u) * a t ≤ exp (-2*s) * (exp (-(t : ℝ) / exp s) * a t)
      rw [← mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_right _ (ha t)
      rw [exp_le_exp, show u = s - log (1 + 2*s) from rfl, exp_sub, exp_log (by positivity : 0 < 1 + 2*s)]
      have ht : exp s ≤ (t : ℝ) := by
        rw [he]
        exact_mod_cast (by dsimp [t]; omega : T ≤ t)
      field_simp
      nlinarith
    _ = exp (-2*s) * (∑' j : ℕ, g (j+(T+1))) := tsum_mul_left
    _ ≤ exp (-2*s) * (∑' j : ℕ, g j) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [← hg.sum_add_tsum_nat_add (T+1)]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (ha j))

lemma scale_ratio :
    Tendsto (fun s : ℝ => (s - log (1 + 2*s)) / s) atTop (𝓝 1) := by
  have hbig : Tendsto (fun s : ℝ => 1 + 2*s) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hsmall : Tendsto (fun s : ℝ => log (1 + 2*s) / (1 + 2*s)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hbig
  have hi : Tendsto (fun s : ℝ => 1 / s + 2) atTop (𝓝 (0 + 2)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add_const _
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hsmall.mul hi)
  rw [zero_mul, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  field_simp

lemma shifted_log (F : ℝ → ℝ) (L : ℝ)
    (hF : Tendsto (fun s => log (F s) / s) atTop (𝓝 L)) :
    Tendsto (fun s => log (F (s - log (1 + 2*s))) / s) atTop (𝓝 L) := by
  have hv : Tendsto (fun s : ℝ => s - log (1 + 2*s)) atTop atTop := by
    apply (scale_ratio.pos_mul_atTop zero_lt_one tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact div_mul_cancel₀ _ hs.ne'
  have h := (hF.comp hv).mul scale_ratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with s hs
  dsimp at hs ⊢
  exact div_mul_div_cancel₀ hs.ne'

lemma absorb_tail (F : ℝ → ℝ) (hp : ∀ s, 0 < F s) (L : ℝ)
    (hF : Tendsto (fun s => log (F s) / s) atTop (𝓝 L)) :
    ∀ᶠ s in atTop, exp (-2*s) * F s ≤ F (s - log (1 + 2*s)) / 2 := by
  have h := hF.sub (shifted_log F L hF)
  rw [sub_self] at h
  filter_upwards [h.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (1:ℝ)] with s hdiff hs
  have hpos : 0 < s := by linarith
  rw [← sub_div, div_lt_iff₀ hpos] at hdiff
  apply (log_le_log_iff (mul_pos (exp_pos _) (hp _))
    (div_pos (hp _) (by norm_num : (0:ℝ) < 2))).mp
  rw [log_mul (exp_pos _).ne' (hp _).ne', log_exp,
      log_div (hp _).ne' (by norm_num : (2:ℝ) ≠ 0)]
  linarith [Real.log_two_lt_d9]

lemma sharp_limit (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ (t : ℝ)^2)
    (i : ℕ) (hi : 0 < a i) (L : ℝ)
    (hF : Tendsto (fun s : ℝ => log (∑' t : ℕ, exp (-(t : ℝ) / exp s) * a t) / s)
      atTop (𝓝 L)) :
    Tendsto (fun T : ℕ => log ((1 / (T : ℝ)) * ∑ t ∈ range (T+1), a t) /
      (2 * log (T : ℝ))) atTop (𝓝 ((L - 1) / 2)) := by
  let F := fun s : ℝ => ∑' t : ℕ, exp (-(t : ℝ) / exp s) * a t
  let S := fun T : ℕ => ∑ t ∈ range (T+1), a t
  let u := fun s : ℝ => s - log (1 + 2*s)
  have hp (s : ℝ) : 0 < F s := (abel_sum a ha hb s).tsum_pos
    (fun t => mul_nonneg (exp_pos _).le (ha t)) i (mul_pos (exp_pos _) hi)
  have ht : Tendsto (fun T : ℕ => log (T : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : ∀ᶠ T : ℕ in atTop, F (u (log T)) / 2 ≤ S T := by
    filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0),
      ht.eventually (absorb_tail F hp L hF)] with T hT hs htail
    have h := late_window a ha hb T (log T) hs (exp_log (by positivity))
    change F (u (log T)) ≤ S T + exp (-2*log T) * F (log T) at h
    change exp (-2*log T) * F (log T) ≤ F (u (log T)) / 2 at htail
    linarith
  have hsp : ∀ᶠ T : ℕ in atTop, 0 < S T := by
    filter_upwards [hlow] with T h
    exact lt_of_lt_of_le (half_pos (hp _)) h
  have hlim : Tendsto (fun T : ℕ => log (S T) / log T) atTop (𝓝 L) := by
    have hlo := ((shifted_log F L hF).comp ht).sub
      ((tendsto_const_nhds (x := log 2)).div_atTop ht)
    have hhi := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).add (hF.comp ht)
    rw [sub_zero] at hlo
    rw [zero_add] at hhi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [hlow, ht.eventually (eventually_gt_atTop 0)] with T h hs
      change log (F (u (log T))) / log T - log 2 / log T ≤ _
      rw [← sub_div, ← log_div (hp _).ne' (by norm_num : (2:ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_right (log_le_log (half_pos (hp _)) h) hs.le
    · filter_upwards [hsp, eventually_gt_atTop 0,
        ht.eventually (eventually_gt_atTop 0)] with T h ht0 hs
      have hw : exp (-1) * S T ≤ F (log T) := early_window a ha hb T (by positivity)
      have hw' := log_le_log (mul_pos (exp_pos _) h) hw
      rw [log_mul (exp_pos _).ne' h.ne', log_exp] at hw'
      change _ ≤ 1 / log T + log (F (log T)) / log T
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
  apply ((hlim.sub_const 1).div_const 2).congr'
  filter_upwards [hsp, eventually_gt_atTop 0,
    ht.eventually (eventually_gt_atTop 0)] with T hpT ht0 hs
  change (log (S T) / log T - 1) / 2 = log (1 / (T : ℝ) * S T) / (2 * log T)
  rw [log_mul (by positivity) hpT.ne', one_div, log_inv]
  change 0 < log (T : ℝ) at hs
  field_simp
  ring

theorem main : H1 → H2 → OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1.H1 := by
  intro hb hf
  let a := fun t : ℕ => ∑' x : ℤ, (x : ℝ)^2 * probAt t x
  have ha (t : ℕ) : 0 ≤ a t := by
    apply tsum_nonneg
    intro x
    exact mul_nonneg (sq_nonneg _) (add_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _))
  change ∀ t : ℕ, a t ≤ (t : ℝ)^2 at hb
  have hz : a 0 = 0 := le_antisymm (by simpa using hb 0) (ha 0)
  have hm (T : ℕ) : moment2 T = 1 / (T : ℝ) * ∑ t ∈ range (T+1), a t := by
    unfold moment2
    congr 1
    change ∑ t ∈ Icc 1 T, a t = ∑ t ∈ range (T+1), a t
    induction T with
    | zero => simp [hz]
    | succ T ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ T + 1), sum_range_succ, ih]
  obtain ⟨L,hL⟩ := hf
  by_cases h : ∃ i, 0 < a i
  · obtain ⟨i,hi⟩ := h
    refine ⟨(L-1)/2, ?_⟩
    simp only [hm]
    exact sharp_limit a ha hb i hi L hL
  · push Not at h
    have hzero (t : ℕ) : a t = 0 := le_antisymm (h t) (ha t)
    refine ⟨0, ?_⟩
    simp [hm, hzero]

end OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1
