import OMAStatements.S_mo_313433

/-!
Take a smooth pulse supported in [-3,-2]. Reflect the free Gaussian kernel with weight
exp(s/D) to cancel it at the moving wall x=t. A Gaussian change of variables proves the
initial trace. The temperature at a fixed observation point −1≤x<t is positive and
continuous in D, and vanishes as D approaches both zero and infinity. Two applications
of the intermediate value argument, with reciprocation for the reversed scales, give
arbitrary prescribed positive ratios.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory

namespace OMA.S_mo_313433

/-- The one-dimensional heat kernel, with its constant normalization omitted. -/
def kernel (r z : ℝ) := exp (-(z^2)/(4*r)) / sqrt r

def kernelX (r z : ℝ) := (-(z/(2*r)))*kernel r z

def kernelXX (r z : ℝ) := (z^2/(4*r^2)-1/(2*r))*kernel r z

theorem kernel_dx (r z : ℝ) : HasDerivAt (kernel r) (kernelX r z) z :=
  (((hasDerivAt_pow 2 z).neg.div_const (4*r)).exp.div_const (sqrt r)).congr_deriv
    (by norm_num [kernelX,kernel]; ring)

/-- Image coefficient for an absorbing edge moving at unit speed. -/
theorem kernel_wall {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (s : ℝ) :
    kernel (D*t) (t-s) = exp (s/D)*kernel (D*t) (t+s) := by
  unfold kernel
  rw [← mul_div_assoc, ← exp_add]
  congr 2
  field_simp
  ring

def pulse : ContDiffBump (-(5/2) : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

def initial (x : ℝ) := pulse x * exp (-x^2)

theorem initial_smooth : ContDiff ℝ 2 initial := pulse.contDiff.mul (contDiff_id.pow 2).neg.exp

theorem initial_cont : Continuous initial := initial_smooth.continuous

theorem initial_compact : HasCompactSupport initial := pulse.hasCompactSupport.mul_right

theorem initial_bounds (x : ℝ) : 0 ≤ initial x ∧ initial x ≤ exp (-x^2) :=
  ⟨mul_nonneg pulse.nonneg (exp_pos _).le, mul_le_of_le_one_left (exp_pos _).le pulse.le_one⟩

theorem initial_support {x : ℝ} (hx : initial x ≠ 0) : -3 < x ∧ x < -2 := by
  have h : |x - -(5/2)| < 1/2 := pulse.support_eq.subset (left_ne_zero_of_mul hx)
  rw [abs_lt] at h
  constructor <;> linarith [h.1,h.2]

theorem initial_center : 0 < initial (-(5/2) : ℝ) :=
  mul_pos (pulse.pos_of_mem_ball (Metric.mem_ball_self pulse.rOut_pos)) (exp_pos _)

def extended (D x : ℝ) := initial x - exp (-x/D)*initial (-x)

theorem extended_cont (D : ℝ) : Continuous (extended D) := by
  have := initial_cont
  unfold extended
  fun_prop

theorem extended_compact (D : ℝ) : HasCompactSupport (extended D) :=
  initial_compact.sub (initial_compact.comp_homeomorph (Homeomorph.neg ℝ)).mul_left

def conv (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (r x : ℝ) := ∫ s, k r (x-s)*f s

def normHeat : ℝ := (2*sqrt π)⁻¹

theorem normHeat_pos : 0 < normHeat := by unfold normHeat; positivity

def temp (D t x : ℝ) := if t = 0 then initial x else normHeat * conv kernel (extended D) (D*t) x

/-- Differentiate a compactly weighted integral when the parameter derivative
is jointly continuous in a closed parameter interval surrounding the point. -/
theorem weighted_deriv {f : ℝ → ℝ} (hf : Continuous f) (hK : HasCompactSupport f)
    {a b x : ℝ} (ha : a < x) (hb : x < b) {u du : ℝ → ℝ → ℝ}
    (hc : ∀ v, Continuous (u v)) (hdc : Continuous (du x))
    (hc2 : ContinuousOn du.uncurry (Icc a b ×ˢ tsupport f))
    (hd : ∀ v ∈ Icc a b, ∀ s, HasDerivAt (fun y ↦ u y s) (du v s) v) :
    HasDerivAt (fun v ↦ ∫ s, u v s * f s) (∫ s, du x s * f s) x := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun s ↦ M*‖f s‖)
    (Icc_mem_nhds ha hb) (.of_forall fun v ↦ ((hc v).mul hf).aestronglyMeasurable)
    (((hc x).mul hf).integrable_of_hasCompactSupport hK.mul_left)
    (hdc.mul hf).aestronglyMeasurable (.of_forall fun s v hv ↦ ?_)
    ((hf.integrable_of_hasCompactSupport hK).norm.const_mul M)
    (.of_forall fun s v hv ↦ (hd v hv s).mul_const _)).2
  by_cases hs : s ∈ tsupport f
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (v,s) ⟨hv,hs⟩) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hs]

theorem conv_space_deriv {k k' : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hK : HasCompactSupport f) (r x : ℝ) (hc : Continuous (k r)) (hc' : Continuous (k' r))
    (hd : ∀ z, HasDerivAt (k r) (k' r z) z) :
    HasDerivAt (conv k f r) (conv k' f r x) x :=
  weighted_deriv hf hK (u := fun v s ↦ k r (v-s)) (du := fun v s ↦ k' r (v-s))
    (sub_one_lt x) (lt_add_one x) (fun v ↦ hc.comp (continuous_sub_left v))
    (hc'.comp (continuous_sub_left x)) (hc'.comp continuous_sub).continuousOn
    fun v _ s ↦ (hd (v-s)).comp_sub_const v s

def imageMode (D t x s : ℝ) := kernel (D*t) (x-s) - exp (s/D)*kernel (D*t) (x+s)

theorem imageMode_c (D t x : ℝ) : Continuous (imageMode D t x) := by
  unfold imageMode kernel
  fun_prop

theorem image_formula (D t x : ℝ) : conv kernel (extended D) (D*t) x =
    ∫ s, imageMode D t x s * initial s := by
  have I (g : ℝ → ℝ) (hg : Continuous g) : Integrable fun s ↦ g s * initial s :=
    (hg.mul initial_cont).integrable_of_hasCompactSupport initial_compact.mul_left
  have fi := I (fun s ↦ kernel (D*t) (x-s)) (by unfold kernel; fun_prop)
  have gi := I (fun s ↦ exp (s/D)*kernel (D*t) (x+s)) (by unfold kernel; fun_prop)
  simp only [imageMode,sub_mul]
  rw [integral_sub fi gi, ← integral_neg_eq_self (fun s ↦ exp (s/D)*kernel (D*t) (x+s)*initial s),
    ← integral_sub fi gi.comp_neg]
  unfold conv extended
  congr with s
  rw [← sub_eq_add_neg]
  ring

theorem temp_positive {D t x : ℝ} (hD : 0 < D) (ht : 0 < t) (hx : x < t) :
    0 < temp D t x := by
  have P (s : ℝ) (hs : s < 0) : 0 < imageMode D t x s := by
    unfold imageMode kernel
    rw [← mul_div_assoc, ← exp_add, sub_pos, show s/D = 4*s*t/(4*(D*t)) by field_simp, ← add_div]
    gcongr
    nlinarith [mul_neg_of_neg_of_pos hs (sub_pos.2 hx)]
  rw [temp,if_neg ht.ne',image_formula]
  apply mul_pos normHeat_pos
  apply ((imageMode_c D t x).mul initial_cont).integral_pos_of_hasCompactSupport_nonneg_nonzero
    initial_compact.mul_left (x := -(5/2:ℝ))
  · intro s
    by_cases hn : initial s = 0
    · simp [hn]
    · exact mul_nonneg (P s (by linarith [(initial_support hn).2])).le (initial_bounds s).1
  · exact (mul_pos (P (-(5/2)) (by norm_num)) initial_center).ne'

theorem conv_rescale (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    normHeat * conv kernel f r x = (sqrt π)⁻¹ * ∫ z, exp (-z^2) * f (x+2*sqrt r*z) := by
  have ha : 0 < 2*sqrt r := by positivity
  have hk (z : ℝ) : kernel r (x-(x+2*sqrt r*z))*f (x+2*sqrt r*z) =
      (sqrt r)⁻¹*(exp (-z^2)*f (x+2*sqrt r*z)) := by
    rw [kernel,sub_add_cancel_left,neg_sq,mul_pow,mul_pow,sq_sqrt hr.le,
      show -(2^2*r*z^2)/(4*r) = -z^2 by field_simp; ring]
    ring
  have key := Measure.integral_comp_mul_left (fun y ↦ kernel r (x-(x+y))*f (x+y)) (2*sqrt r)
  rw [integral_add_left_eq_self (fun s ↦ kernel r (x-s)*f s),abs_of_pos (inv_pos.2 ha),
    smul_eq_mul] at key
  have := (sqrt_pos.2 hr).ne'
  simp only [hk,integral_const_mul,inv_mul_eq_iff_eq_mul₀ this] at key
  unfold normHeat conv
  rw [key]
  field_simp

theorem kernel_le_small {D z : ℝ} (hD : 0 < D) (hz : 1 ≤ z) : kernel D z ≤ 4*sqrt D := by
  rw [kernel,div_le_iff₀ (sqrt_pos.2 hD),mul_assoc,mul_self_sqrt hD.le,neg_div,exp_neg]
  refine inv_le_of_inv_le₀ (by positivity) ?_
  have : 1/(4*D) ≤ z^2/(4*D) := by
    gcongr
    exact one_le_pow₀ hz
  rw [inv_eq_one_div]
  linarith [add_one_le_exp (z^2/(4*D))]

end OMA.S_mo_313433

open OMA.S_mo_313433 in
theorem OMA.solution : type_of% @OMA.S_mo_313433.main := by
  refine ⟨initial,temp,initial_smooth,initial_bounds,initial_center,fun D hD ↦ ?_,fun t ht x hx hw ↦ ?_⟩
  · refine ⟨?_,fun x _ ↦ by simp [temp],fun t ht ↦ ?_,fun t ht x hx ↦ ?_⟩
    · have hf := extended_cont D
      obtain ⟨C,hC⟩ := (extended_compact D).exists_bound_of_continuous hf
      have h : Continuous fun p : ℝ × ℝ ↦ (sqrt π)⁻¹ *
          ∫ z, exp (-z^2) * extended D (p.2+2*sqrt (D*p.1)*z) := by
        refine continuous_const.mul (continuous_of_dominated (bound := fun z ↦ exp (-z^2)*C)
          (fun p ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
          (fun p ↦ .of_forall fun z ↦ ?_) ?_ (.of_forall fun z ↦ by fun_prop))
        · rw [norm_mul,norm_of_nonneg (exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
        · simpa using (integrable_exp_neg_mul_sq one_pos).mul_const C
      refine h.continuousOn.congr ?_
      rintro ⟨t,x⟩ ⟨ht : 0 ≤ t,hx : x ≤ t⟩
      rcases ht.eq_or_lt with rfl|ht
      · have hg : ∫ z : ℝ, exp (-z^2) = sqrt π := by simpa using integral_gaussian 1
        have hz : initial (-x) = 0 := by_contra fun hn ↦ by linarith [(initial_support hn).2]
        simp [temp,extended,hz,integral_mul_const,hg,(sqrt_pos.2 pi_pos).ne']
      · exact (if_neg ht.ne').trans (conv_rescale _ (mul_pos hD ht) _)
    · rcases ht.eq_or_lt with rfl|ht
      · simp [temp]
        exact by_contra fun hn ↦ by linarith [(initial_support hn).2]
      · simp [temp,ht.ne',image_formula,imageMode,kernel_wall hD ht]
    · have h1 (z) : HasDerivAt (temp D t) (normHeat * conv kernelX (extended D) (D*t) z) z := by
        delta temp
        simp only [if_neg ht.ne']
        exact (conv_space_deriv (extended_cont D) (extended_compact D) (D*t) z
          (by unfold kernel; fun_prop) (by unfold kernelX kernel; fun_prop) (kernel_dx _)).const_mul _
      have h2 : HasDerivAt (deriv (temp D t)) (normHeat * conv kernelXX (extended D) (D*t) x) x := by
        rw [funext fun z ↦ (h1 z).deriv]
        exact (conv_space_deriv (extended_cont D) (extended_compact D) (D*t) x
          (by unfold kernelX kernel; fun_prop) (by unfold kernelXX kernel; fun_prop)
          fun z ↦ (((hasDerivAt_id z).div_const (2*(D*t))).neg.mul (kernel_dx _ z)).congr_deriv
            (by simp [kernelXX,kernelX]; ring)).const_mul _
      refine ⟨temp_positive hD ht hx,(h1 x).differentiableAt,h2.differentiableAt,?_⟩
      rw [h2.deriv]
      have h3 : HasDerivAt (fun r ↦ conv kernel (extended D) r x)
          (conv kernelXX (extended D) (D*t) x) (D*t) := by
        have hr := half_pos (mul_pos hD ht)
        apply weighted_deriv (extended_cont D) (extended_compact D)
          (u := fun v s ↦ kernel v (x-s)) (du := fun v s ↦ kernelXX v (x-s))
          (half_lt_self (mul_pos hD ht)) (lt_add_one _)
        · intro v
          unfold kernel
          fun_prop
        · unfold kernelXX kernel
          fun_prop
        · intro z hz
          have : 0 < z.1 := hr.trans_le hz.1.1
          unfold Function.uncurry kernelXX kernel
          exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
        · intro v hv s
          have hv : 0 < v := hr.trans_le hv.1
          have := (((hasDerivAt_const v (-((x-s)^2))).div ((hasDerivAt_id v).const_mul 4)
            (by simpa using hv.ne')).exp).div (hasDerivAt_sqrt hv.ne') (sqrt_pos.2 hv).ne'
          refine this.congr_deriv ?_
          simp [kernel,kernelXX]
          field_simp
          rw [sq_sqrt hv.le]
          ring
      exact (((h3.comp t ((hasDerivAt_id t).const_mul D)).const_mul normHeat).congr_deriv
        (by ring)).congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun v hv ↦ if_neg hv.ne')
  · have le (D C : ℝ) (h : ∀ s, initial s ≠ 0 → kernel (D*t) (x-s) ≤ C) :
        temp D t x ≤ normHeat*(C*∫ s, initial s) := by
      rw [temp,if_neg ht.ne',image_formula,← integral_const_mul C]
      refine mul_le_mul_of_nonneg_left (integral_mono (μ := volume)
        (((imageMode_c D t x).mul initial_cont).integrable_of_hasCompactSupport initial_compact.mul_left)
        ((initial_cont.integrable_of_hasCompactSupport initial_compact).const_mul C) fun s ↦ ?_)
        normHeat_pos.le
      by_cases hn : initial s = 0
      · simp [hn]
      · exact mul_le_mul_of_nonneg_right ((sub_le_self _ (by unfold kernel; positivity)).trans (h s hn))
          (initial_bounds s).1
    have h0 : temp 0 t x = 0 := by simp [temp,ht.ne',conv,kernel]
    have hc : ContinuousOn (temp · t x) (Ici 0) := by
      intro D hD
      rcases (show 0 ≤ D from hD).eq_or_lt with rfl|hD
      · have h (v) (hv : v ∈ Ici (0:ℝ)) : 0 ≤ temp v t x ∧
            temp v t x ≤ normHeat*(4*sqrt (v*t)*∫ s, initial s) := by
          rcases (show 0 ≤ v from hv).eq_or_lt with rfl|hv
          · simp [h0]
          · exact ⟨(temp_positive hv ht hw).le, le _ _ fun s hs ↦
              kernel_le_small (mul_pos hv ht) (by linarith [(initial_support hs).2])⟩
        show Tendsto _ _ (𝓝 (temp 0 t x))
        rw [h0]
        exact squeeze_zero' (eventually_mem_nhdsWithin.mono fun v hv ↦ (h v hv).1)
          (eventually_mem_nhdsWithin.mono fun v hv ↦ (h v hv).2)
          ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
      · have h : ContinuousOn (fun D ↦ ∫ s, imageMode D t x s * initial s) (Ioi 0) := by
          apply continuousOn_integral_of_compact_support (k := tsupport initial) initial_compact
          · intro z hz
            have : 0 < z.1 := hz.1
            have := initial_cont
            unfold Function.uncurry imageMode kernel
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
          · intro D s _ hs
            simp [image_eq_zero_of_notMem_tsupport hs]
        simp only [temp,if_neg ht.ne',image_formula]
        exact (continuousAt_const.mul (h.continuousAt (Ioi_mem_nhds hD))).continuousWithinAt
    have hv : Tendsto (temp · t x) atTop (𝓝 0) :=
      squeeze_zero' ((eventually_gt_atTop 0).mono fun D hD ↦ (temp_positive hD ht hw).le)
        ((eventually_gt_atTop 0).mono fun D hD ↦ le D (sqrt (D*t))⁻¹ fun s _ ↦ by
          rw [kernel,div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity)
            (exp_le_one_iff.2 (by rw [neg_div,neg_nonpos]; positivity)))
        (by simpa using ((tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const ht)).inv_tendsto_atTop.mul_const
          (∫ s, initial s)).const_mul normHeat)
    have h (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) : ∃ α β : ℕ → ℝ, (∀ n, 0 < α n ∧ 0 < β n) ∧
        Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop atTop ∧ Tendsto (fun n ↦ α n / β n) atTop (𝓝 0) ∧
        ∀ n, temp (α n) t x / temp (β n) t x = r n := by
      have pick (n : ℕ) : ∃ a b : ℝ, 0 < a ∧ a ≤ 1/((n:ℝ)+1) ∧ (n:ℝ)+1 ≤ b ∧
          temp a t x = r n * temp b t x := by
        have hh : (0:ℝ) < 1/(n+1) := Nat.one_div_pos_of_nat
        have hl : Tendsto (fun b ↦ r n * temp b t x) atTop (𝓝 0) := by simpa using hv.const_mul (r n)
        obtain ⟨b,hb,hbn⟩ := ((hl.eventually_lt_const (temp_positive hh ht hw)).and
          (eventually_ge_atTop ((n:ℝ)+1))).exists
        obtain ⟨a,ha,he⟩ : r n * temp b t x ∈ (temp · t x) '' Ioo 0 (1/((n:ℝ)+1)) :=
          intermediate_value_Ioo hh.le (hc.mono Icc_subset_Ici_self) ⟨h0.trans_lt
            (mul_pos (hr n) (temp_positive ((Nat.cast_add_one_pos n).trans_le hbn) ht hw)),hb⟩
        exact ⟨a,b,ha.1,ha.2.le,hbn,he⟩
      choose α β ha hu hb he using pick
      have hbp (n : ℕ) := (Nat.cast_add_one_pos n).trans_le (hb n)
      have ha0 : Tendsto α atTop (𝓝 0) := squeeze_zero (fun n ↦ (ha n).le) hu
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hbt : Tendsto β atTop atTop := tendsto_atTop_mono
        (fun n ↦ (lt_add_one _).le.trans (hb n)) tendsto_natCast_atTop_atTop
      exact ⟨α,β,fun n ↦ ⟨ha n,hbp n⟩,ha0,hbt,ha0.div_atTop hbt,
        fun n ↦ (div_eq_iff (temp_positive (hbp n) ht hw).ne').2 (he n)⟩
    intro r hr
    obtain ⟨a,b,hp,ha,hb,hab,he⟩ := h (fun n ↦ (r n)⁻¹) fun n ↦ inv_pos.2 (hr n)
    refine ⟨h r hr,b,a,fun n ↦ (hp n).symm,hb,ha,?_,fun n ↦ by simpa using congrArg Inv.inv (he n)⟩
    exact (tendsto_nhdsWithin_iff.2 ⟨hab,.of_forall fun n ↦ div_pos (hp n).1 (hp n).2⟩ :
      Tendsto _ _ (𝓝[>] (0:ℝ))).inv_tendsto_nhdsGT_zero.congr fun n ↦ inv_div _ _

end
