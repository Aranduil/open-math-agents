import OMAReductions.R_erdos_928_R1_H3_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman，
素数倒数估计取自 erdos-371.R1.H1 已移植的 PrimeNumberTheoremAnd
c39a751132c88b6e8080b74c74023fd95b3d8be0。按依赖裁剪并缩短局部引理名。
-/
namespace Erdos970
namespace Real
open _root_.Real _root_.Filter _root_.Asymptotics
theorem ZaE:(fun x ↦ 1/log x) =o[atTop] (fun _ ↦ (1:ℝ)):=by
    rw [isLittleO_one_iff]
    convert! tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end Real
section Issue1584
open _root_.MeasureTheory _root_.Set _root_.Filter _root_.Topology
private lemma ZaP :
    IntegrableOn (fun v:ℝ => Real.log v*Real.exp (-v)) (Ioi 0):=by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),integrableOn_union]
  constructor
  ·                                                             
    have hlog:IntegrableOn (fun v:ℝ => Real.log v) (Ioc 0 1) volume:=by
      have:=(intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v):=abs_of_pos (Real.exp_pos _)
      have h2:Real.exp (-v) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v),Real.exp_pos (-v)]
  ·                                                         
    have hexp:IntegrableOn (fun v:ℝ => (2:ℝ)*Real.exp ((-1/2)*v)) (Ioi 1) volume:=by
      exact (integrableOn_exp_mul_Ioi (by norm_num:(-1/2:ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1:(1:ℝ) ≤ v:=le_of_lt hv
      have hvpos:(0:ℝ) < v:=by linarith
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v:=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v):=abs_of_pos (Real.exp_pos _)
      rw [hlogabs,hexpabs]
      have hlogv:Real.log v ≤ v:=(Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp:v ≤ 2*Real.exp (v/2):=by
        have:=Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep:Real.log v*Real.exp (-v) ≤ 2*Real.exp (v/2)*Real.exp (-v):=by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq:2*Real.exp (v/2)*Real.exp (-v) = 2*Real.exp ((-1/2)*v):=by
        rw [mul_assoc,← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
private lemma Zby :
    ∫ t in Ioi (0:ℝ),Real.log t*Real.exp (-t) = deriv Real.Gamma 1:=by
  set I:ℝ:=∫ t in Ioi (0:ℝ),Real.log t*Real.exp (-t) with hI
  have h1:=Complex.hasDerivAt_GammaIntegral (s:=(1:ℂ)) (by norm_num)
  have hval:(∫ t:ℝ in Ioi 0,(↑t:ℂ)^((1:ℂ) - 1)*(↑(Real.log t) * ↑(Real.exp (-t))))
      = (I:ℂ):=by
    have key : ∀ t:ℝ,(↑t:ℂ)^((1:ℂ) - 1)*(↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t*Real.exp (-t):ℝ):ℂ):=by
      intro t
      rw [sub_self,Complex.cpow_zero,one_mul,Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal,hI]
  rw [hval] at h1
  have h2:HasDerivAt Complex.Gamma (I:ℂ) 1:=by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3:=h2.real_of_complex
  have h4:HasDerivAt Real.Gamma I 1:=by
    have hcongr:(fun x:ℝ => (Complex.Gamma ↑x).re) = Real.Gamma:=by
      funext x
      rw [Complex.Gamma_ofReal,Complex.ofReal_re]
    rw [hcongr,Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
private theorem Zbz (s:ℝ) (hs:1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ),Real.log (Real.log x)*x^(-s) =
      - Real.log (s - 1)+deriv Real.Gamma 1:=by
  have hs0:0 < s - 1:=by linarith
  set f:ℝ → ℝ:=fun x => (s - 1)*Real.log x with hf_def
  set f' : ℝ → ℝ:=fun x => (s - 1)/x with hf'_def
  set g:ℝ → ℝ:=fun u => (Real.log u - Real.log (s - 1))*Real.exp (-u) with hg_def
  have hf1:f 1 = 0:=by simp [hf_def]
  have hf_cont:ContinuousOn f (Ici 1):=by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    linarith
  have hft:Tendsto f atTop atTop:=by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  have hff' : ∀ x ∈ Ioi (1:ℝ),HasDerivWithinAt f (f' x) (Ioi x) x:=by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne:x ≠ 0:=by linarith
    have:=(Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2:HasDerivAt f ((s - 1)*x⁻¹) x:=this
    have:(s - 1)*x⁻¹ = f' x:=by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  have hmono:StrictMonoOn f (Ici 1):=by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi:f '' Ioi 1 = Ioi 0:=by
    ext y
    simp only [Set.mem_image,mem_Ioi]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have:0 < Real.log x:=Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y/(s - 1)),?_,?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici:f '' Ici 1 = Ici 0:=by
    ext y
    simp only [Set.mem_image,mem_Ici]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have:0 ≤ Real.log x:=Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y/(s - 1)),?_,?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have hg_cont:ContinuousOn g (f '' Ioi 1):=by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg1:IntegrableOn g (f '' Ici 1):=by
    rw [himg_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
    have e1:IntegrableOn (fun u => Real.log u*Real.exp (-u)) (Ioi 0):=
      ZaP
    have e2:IntegrableOn (fun u => Real.log (s - 1)*Real.exp (-u)) (Ioi 0):=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have:g = fun u => Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  have hg2:IntegrableOn (fun x => (g ∘ f) x*f' x) (Ici 1):=by
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ),HasDerivWithinAt f (f' x) (Ici 1) x:=by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne:x ≠ 0:=by linarith
      have hd:HasDerivAt f ((s - 1)*x⁻¹) x:=(Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq:(s - 1)*x⁻¹ = f' x:=by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj:InjOn f (Ici 1):=hmono.injOn
    have hiff:=integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s:=Ici (1:ℝ)) (f:=f) (f':=f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos:(0:ℝ) < x:=by linarith
    have hf'pos:0 < f' x:=by rw [hf'_def]; positivity
    simp only [smul_eq_mul,Function.comp,abs_of_pos hf'pos]
    ring
  have hcov:=integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  have hrhs : ∫ u in Ioi (0:ℝ),g u = deriv Real.Gamma 1 - Real.log (s - 1):=by
    have e1:IntegrableOn (fun u => Real.log u*Real.exp (-u)) (Ioi 0):=
      ZaP
    have e2:IntegrableOn (fun u => Real.log (s - 1)*Real.exp (-u)) (Ioi 0):=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit:(fun u => g u)
        = fun u => Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ),g u)
        = ∫ u in Ioi (0:ℝ),(Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2,Zby]
    rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  have hlhs : ∫ x in Ioi (1:ℝ),(g ∘ f) x*f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ),Real.log (Real.log x)*x^(-s):=by
    have hpt : ∀ x ∈ Ioi (1:ℝ),(g ∘ f) x*f' x
        = (s - 1)*(Real.log (Real.log x)*x^(-s)):=by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos:(0:ℝ) < x:=by linarith
      have hlogpos:0 < Real.log x:=Real.log_pos hx
      have hlogne:Real.log x ≠ 0:=ne_of_gt hlogpos
      have hs1ne:s - 1 ≠ 0:=ne_of_gt hs0
      simp only [Function.comp,hf_def,hg_def,hf'_def]
      rw [Real.log_mul hs1ne hlogne]
      have hexp:Real.exp (-((s - 1)*Real.log x)) = x^(-(s - 1)):=by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      have hx1:x^(-(s - 1))*((s - 1)/x) = (s - 1)*x^(-s):=by
        rw [div_eq_mul_inv,← Real.rpow_neg_one x]
        rw [show x^(-(s - 1))*((s - 1)*x^(-1:ℝ))
            = (s - 1)*(x^(-(s - 1))*x^(-1:ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1)+Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x)*hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,integral_const_mul]
  rw [hlhs,hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace Mertens
open _root_.Real Erdos970.Real _root_.Finset _root_.Filter _root_.Asymptotics _root_.Topology
open ArithmeticFunction hiding log
lemma Zap {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf:f 1 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Ioc 0 x,f n:=by
  rw [(by rfl:Ioc 0 x = Icc 1 x),← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x:ℝ} (hx:1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log n ≤ x*log x:=by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log x:=by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x:=by simp
  _ ≤ _:=by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma ZbA {a b:ℝ} (ha:1 ≤ a) (hab:a ≤ b) :
    ∫ t in a..b,log t ≤ log b*(b - a):=by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b,‖log t‖ ≤ log b:=by
    intro t ht
    rw [Set.uIoc_of_le hab,Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs,intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x:ℝ} (hx:1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊,log n ≥ x*log x - 2*x:=by
  have one_le_floor:1 ≤ ⌊x⌋₊:=by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊,log n:=by rfl
  _ = ∑ n ∈ Ico (1+1) (⌊ x ⌋₊ + 1),log n:=by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊,log ((n+1:ℕ)):=by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊,log t:=by
    convert! MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x,log t) - ∫ t in ⌊x⌋₊..x,log t:=by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add,intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x,log t) - log x:=by
    gcongr
    grw [ZbA (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x*log x - x - log x:=by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _ ≥ _:=by linarith [log_le_self (by linarith:0 ≤ x)]
theorem ZaQ {x:ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊,log n = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d * ⌊x/d⌋₊:=by
  have : ∀ n:ℕ,log n = (Λ*zeta) n:=by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum,← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x
theorem ZaR (x:ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d = log x+E₁Λ x:=by
    grind
theorem E₁Λ.ge {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x  ≥ -2:=by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d/d  ≥ x*(log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d * ⌊x/d⌋₊:=by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x*log x - 2*x:=
    ZaQ ▸ sum_log_ge hx
  _ = _:=by ring
theorem E₁Λ.le {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x ≤ log 4+4:=by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d/d ≤ x*(log x+log 4+4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d*(⌊x/d⌋₊ + 1):=by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊,log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d:=by
    simp_rw [mul_add,mul_one]
    rw [Finset.sum_add_distrib,ZaQ]
  _ ≤ x*log x+(log 4+4)*x:=by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _:=by ring
theorem ZbB {x:ℝ} (hx:1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x| ≤ log 4+4:=by
  grind [E₁Λ.le hx,E₁Λ.ge hx,log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0,∀ x ≥ 1,|E₁Λ x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun x hx ↦ ZbB hx⟩
noncomputable abbrev E₁p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x
theorem ZaF (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p = log x+E₁p x:=by
    grind
theorem E₁p.le_E₁Λ (x:ℝ) :
    E₁p x ≤ E₁Λ x:=by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have:0 ≤ Λ p:=vonMangoldt_nonneg
    positivity
theorem E₁p.le {x:ℝ} (hx:1 ≤ x) :
    E₁p x ≤ log 4+4:=by
    linarith [E₁Λ.le hx,E₁p.le_E₁Λ x]
noncomputable abbrev E₁:ℝ:=∑' p:ℕ,if p.Prime then (log p)/(p*(p-1)) else 0
lemma E₁.summand_nonneg (p:ℕ):0 ≤ if p.Prime then (log p)/(p*(p-1)) else 0:=by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p:ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable:Summable (fun p:ℕ ↦ if p.Prime then (log p)/(p*(p-1)) else 0):=by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3:ℝ)/2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num:0 < (1:ℝ)/2)]
    · have denom:(n:ℝ)*((n:ℝ) - 1) ≥ n^2/ 2:=by
        rw [sq,mul_div_assoc]
        gcongr
        suffices (n:ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc,← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n:ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma ZaS :
    AntitoneOn (fun t ↦ log (t+2)/(t+2)^2) (Set.Ici 0):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have:(t+2) ≠ 0:=by simp; linarith
    fun_prop (disch:=grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have:(t+2)^2 ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch:=grind)) (by fun_prop) (by simp; grind),deriv_comp_add_const,deriv_log]
    simp
    field_simp
    simp only [mul_zero,tsub_le_iff_right,zero_add]
    rw [← log_rpow (by linarith),← log_exp 1,rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma ZaA :
    ∀ t ∈ Set.Ioi 0,0 ≤ log (t+2)/(t+2)^2:=by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma ZaT :
    ∀ x ∈ Set.Ici 0,HasDerivAt (fun t ↦ (-log (t+2) - 1)/(t+2)) (log (x+2)/(x+2)^2) x:=by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f:=(fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c':=-1/(t+2)) (d':=(1:ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith:t+2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma ZaU :
    Tendsto (fun t ↦ (-log (t+2) - 1)/(t+2)) atTop (nhds 0):=by
  have:Tendsto (fun (t:ℝ) ↦ t+2) atTop atTop:=by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g:=(fun t ↦ (-log t - 1)/t)) _ this
  convert! Tendsto.sub (f:=(fun t ↦ -log t/t)) (a:=0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma ZaV :
    MeasureTheory.IntegrableOn (fun t ↦ log (t+2)/(t+2)^2) (Set.Ioi 0):=by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ZaT ZaA ZaU
private lemma ZbC :
    ∫ t in Set.Ioi 0,log (t+2)/(t+2)^2 = (log 2+1)/2:=by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' ZaT ZaA ZaU]
  ring_nf
private lemma ZbD :
    Summable (fun (n:ℕ)↦ log (n+3)/(n+3)^2):=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  suffices Summable (fun (n:ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact ZaS.summable_of_integrableOn_Ioi_zero ZaV ZaA
private lemma ZbE :
    ∑' (n:ℕ),log (n+3)/(n+3) ^2 ≤ (log 2+1)/2:=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  calc
  _ = ∑' (n:ℕ),g (n+1:ℕ):=by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0,g x:=by
    exact ZaS.tsum_add_one_le_integral ZaV ZaA
  _ = _:=by
    exact ZbC
theorem E₁.le:E₁ ≤ (5*log 2+3)/4:=by
  unfold E₁
  calc
  _ = log 2/2 + ∑' (n:ℕ),if (n+3).Prime then log (n+3)/((n+3)*(n+2)) else 0:=by
    rw [← E₁.summable.sum_add_tsum_nat_add 3,(by rfl:range 3 = {0,1,2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2/2 + ∑' (n:ℕ),(3/2)*(log (n+3)/(n+3)^2):=by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact ZbD.mul_left _
    · split_ifs with h
      · grw [(by linarith:(n+2:ℝ) ≥ 2*(n+3)/3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2/2+(3/2) * ∑' (n:ℕ),log (n+3)/(n+3)^2:=by
    rw [tsum_mul_left]
  _ ≤ _:=by
    grw [ZbE]
    ring_nf
    rfl
theorem E₁.nonneg:E₁ ≥ 0:=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x ≤ E₁p x+E₁:=by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d/d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/p+E₁ by linarith
  simp_rw [vonMangoldt_apply,ite_div,zero_div,← sum_filter,Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x/log 2⌋₊,∑ p ∈ Ioc 0 ⌊x^(1/(k:ℝ))⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x/log 2⌋₊,∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x/log 2⌋₊),∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,(log p/p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x/log 2⌋₊),∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p^k:ℕ):=by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _:=by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div,Nat.cast_pow,← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p*(p - 1)):=by
      gcongr with p hp
      simp only [mem_filter,mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl:Ioc 1 (max 1 ⌊log x/log 2⌋₊) = Ico 2 (max 1 ⌊log x/log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have:(p:ℝ) ≠ 0:=by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _:=by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x:ℝ} (hx:1 ≤ x) :
    E₁p x ≥ -2 - E₁:=by
    linarith [E₁Λ.le_E₁p_add_E₁ hx,E₁Λ.ge hx]
theorem ZbF {x:ℝ} (hx:1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x| ≤ log 4+4:=by
    rw [abs_le']
    refine ⟨ E₁p.le hx,?_ ⟩
    have:log 2 > 0:=by apply log_pos; norm_num
    have:log 4 = 2*log 2:=by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx,E₁.le]
theorem E₁p.bounded : ∃ c > 0,∀ x ≥ 1,|E₁p x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun _ hx ↦ ZbF  hx⟩
noncomputable abbrev γ:ℝ:=(∫ t in Set.Ioi 2,E₁Λ t/(t*log t^2))+1 - log (log 2)
noncomputable abbrev E₂Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ
lemma ZaG {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf1:f 1 = 0) (hf0:f 0 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Icc 0 x,f n:=by
  rw [Zap hx hf1,← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem ZaW {x:ℝ} (hx:2 ≤ x) (f:ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n/log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n)/log x + ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊ t ⌋₊,f n)/(t*log t^2):=by
  let g:ℕ → ℝ:=(fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊,(log n)⁻¹*g n
  · rw [← ZaG (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1):=by simp_all
    simp [g,this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:=(fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← ZaG (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← ZaG (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have:log t ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have:log t ^2 ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
private theorem Zaq {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have:log t ≠ 0:=by simp; grind
    have:DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t:=by
      fun_prop (disch:=grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem Zav {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (Zaq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem Zaw {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁p.bounded
  apply MeasureTheory.Integrable.mono (Zaq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x:ℝ} (hx:1 < x) :
    deriv (fun t ↦ log (log t)) x = 1/(x*log x):=by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind),deriv_log]
  field
lemma ZaX {x:ℝ} (hx:2 ≤ x) :
    ∫ t in 2..x,1/(t*log t) = log (log x) - log (log 2):=by
  rw [← intervalIntegral.integral_deriv_eq_sub (f:=fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    have:log t ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f:=(fun t ↦ 1/(t*log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      have:log t ≠ 0:=by simp; grind
      fun_prop (disch:=grind)
    · intro t ht
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma ZaY {x:ℝ} (hx:2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1/(t*log t)) MeasureTheory.volume 2 x:=by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t ≠ 0:=by simp; grind
  fun_prop (disch:=grind)
theorem E₂Λ.eq {x:ℝ} (hx:2 ≤ x) :
    E₂Λ x = E₁Λ x/log x - ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2):=by
  unfold E₂Λ
  rw [← Zap (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field:Λ n/(n*log n) = (Λ n/n)/log n)]
  rw [ZaW hx]
  rw [Zap (Nat.le_floor (by grind)) (by simp),ZaR]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,Λ n/n)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁Λ t/(t*log t^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [Zap (Nat.le_floor (by grind)) (by simp),ZaR]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [ZaX hx,add_div,div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x/log x+(∫ (x:ℝ) in 2..x,E₁Λ x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁Λ t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (Zav (by rfl)) (Zav hx)]
      ring
  · exact ZaY hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact Zav (x:=2) (by rfl)|>.mono (by grind) (by rfl)
private theorem ZaB {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    ∫ t in Set.Ioi x,c/(t*log t^2) = c/log x:=by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x ↦ - c/log x) ?_
      (Zaq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂Λ x| ≤ (log 4+6)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂Λ.eq hx,abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2) ≥ - 2/log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zaq (-2) hx)
            (Zav hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _:=ZaB (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zav hx)
            (Zaq (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _:=ZaB (log 4+4) hx
    grw [this]
    grind
theorem E₂Λ.bound:E₂Λ =O[atTop] (fun x ↦ 1/log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4+6,2
    intro x hx
    convert! E₂Λ.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)):=E₂Λ.bound.trans_isLittleO ZaE
theorem ZbG (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n,Λ n/(n^s*log n):=by
  have hsc:(1:ℝ) < ((s:ℂ)).re:=by simpa using hs
  have hep:=riemannZeta_eulerProduct_exp_log (s:=(s:ℂ)) hsc
  set S:ℂ:=∑' p:Nat.Primes,-Complex.log (1 - (p:ℂ)^(-(s:ℂ))) with hS
  have hcpow : ∀ p:Nat.Primes,(p:ℂ)^(-(s:ℂ)) = (((p:ℝ)^(-s):ℝ):ℂ):=by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  set z:Nat.Primes → ℝ:=fun p => (p:ℝ)^(-s) with hz
  have hz_pos : ∀ p:Nat.Primes,0 < z p:=fun p => by
    have:(0:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p:Nat.Primes,z p < 1:=by
    intro p
    have hp1:(1:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.one_lt
    change (p:ℝ)^(-s) < 1
    rw [Real.rpow_neg (by positivity),inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1,by linarith⟩)
  have hterm : ∀ p:Nat.Primes,
      -Complex.log (1 - (p:ℂ)^(-(s:ℂ))) = ((-Real.log (1 - z p):ℝ):ℂ):=by
    intro p
    rw [hcpow p]
    have h1z:(0:ℝ) < 1 - z p:=by have:=hz_lt_one p; linarith
    rw [show (1:ℂ) - ((z p:ℝ):ℂ) = (((1 - z p:ℝ)):ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  set Sr:ℝ:=∑' p:Nat.Primes,-Real.log (1 - z p) with hSr
  have hSeq:S = (Sr:ℂ):=by
    rw [hS,hSr,Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim:S.im = 0:=by rw [hSeq]; exact Complex.ofReal_im _
  have hSre:S.re = Sr:=by rw [hSeq]; exact Complex.ofReal_re _
  have hlog_zeta:Complex.log (riemannZeta (s:ℂ)) = S:=by
    rw [← hep,Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  have hkey:Real.log (riemannZeta (s:ℂ)).re = Sr:=by
    have hζim:(riemannZeta (s:ℂ)).im = 0:=riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq:riemannZeta (s:ℂ) = ((riemannZeta (s:ℂ)).re:ℂ):=by
      apply Complex.ext <;> simp [hζim]
    have:Real.log (riemannZeta (s:ℂ)).re
        = (Complex.log (riemannZeta (s:ℂ))).re:=by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this,hlog_zeta,hSre]
  rw [hkey]
  have habs : ∀ p:Nat.Primes,|z p| < 1:=by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p:Nat.Primes,
      HasSum (fun n:ℕ => (z p)^(n+1)/(n+1)) (-Real.log (1 - z p)):=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double:Sr = ∑' (p:Nat.Primes) (n:ℕ),(z p)^(n+1)/(n+1):=by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  have hsummable_z:Summable z:=Nat.Primes.summable_rpow.mpr (by linarith)
  have hsummable_prime:Summable (fun p:Nat.Primes => -Real.log (1 - z p)):=by
    have:=Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  have hg_nonneg : ∀ pk:Nat.Primes × ℕ,0 ≤ (z pk.1)^(pk.2+1)/(pk.2+1):=by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g:Summable (fun pk:Nat.Primes × ℕ => (z pk.1)^(pk.2+1)/(pk.2+1)):=by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable,?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  have hpoint : ∀ (p:Nat.Primes) (n:ℕ),
      Λ ((p:ℕ)^(n+1)) /
        ((((p:ℕ)^(n+1):ℕ):ℝ)^s*Real.log (((p:ℕ)^(n+1):ℕ):ℝ))
      = (z p)^(n+1)/(n+1):=by
    intro p n
    have hp1:(1:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.one_lt
    have hlogp:0 < Real.log (p:ℝ):=Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n),vonMangoldt_apply_prime p.prop]
    have hcast:(((p:ℕ)^(n+1):ℕ):ℝ) = (p:ℝ)^(n+1):=by push_cast; ring
    rw [hcast,Real.log_pow]
    rw [show (z p)^(n+1) = ((p:ℝ)^(n+1))^(-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p:ℝ)^(-s)) (n+1),
        ← Real.rpow_natCast ((p:ℝ)) (n+1),← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  set F:ℕ → ℝ:=fun n => Λ n/((n:ℝ)^s*Real.log n) with hF
  have hsupp:Function.support F ⊆ {n:ℕ | IsPrimePow n}:=by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF,vonMangoldt_eq_zero_iff.mpr hpp,zero_div]
  have hprod_eq:(∑' pk:Nat.Primes × ℕ,(z pk.1)^(pk.2+1)/(pk.2+1))
      = ∑' m : {n:ℕ // IsPrimePow n},F m.val:=by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n:ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply,hF]
    exact (hpoint pk.1 pk.2).symm
  rw [hSr_double,← hsummable_g.tsum_prod' (fun p => (htaylor p).summable),hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d:ℕ):ℝ:=Λ d/(d*Real.log d)
private noncomputable def f (s:ℝ) (d:ℕ) (x:ℝ):ℝ:=
    c d*(Set.Ici (d:ℝ)).indicator (fun x => x^(-s)) x
@[simp] private lemma c_zero:c 0 = 0:=by simp [c]
@[simp] private lemma c_one:c 1 = 0:=by simp [c,vonMangoldt_apply_one]
private lemma c_nonneg (d:ℕ):0 ≤ c d:=by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have:(0:ℝ) ≤ (d:ℝ):=Nat.cast_nonneg d
    have hlog:0 ≤ Real.log d:=Real.log_natCast_nonneg d
    positivity
private lemma ZbH (a:ℝ) {s:ℝ} (hs:1 < s) :
    Summable (fun n:ℕ => (Real.log n)^a/(n:ℝ)^s):=by
  have hε:(0:ℝ) < (s - 1)/2:=by linarith
  refine summable_of_isBigO_nat (g:=fun n:ℕ => (n:ℝ)^((s - 1)/2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho:(fun x:ℝ => (Real.log x)^a) =O[atTop] (fun x:ℝ => x^((s - 1)/2)):=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul:(fun x:ℝ => (Real.log x)^a/x^s)
        =O[atTop] (fun x:ℝ => x^((s - 1)/2)/x^s):=by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x:ℝ => (x^s)⁻¹) atTop)
    have heq:(fun x:ℝ => x^((s - 1)/2)/x^s)
        =ᶠ[atTop] (fun x:ℝ => x^((s - 1)/2 - s)):=by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
private lemma ZbI (s:ℝ) (hs:1 < s) :
    Summable (fun n:ℕ => (Λ n:ℝ)/(n:ℝ)^s):=by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (ZbH 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma ZbJ (s:ℝ) (hs:1 < s) :
    Summable (fun d:ℕ => c d*((d:ℝ)^(1 - s)/(s - 1))):=by
  have hs1:(0:ℝ) < s - 1:=by linarith
  have hlog2:(0:ℝ) < Real.log 2:=Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((ZbI s hs).mul_left (1/(Real.log 2*(s - 1))))
  ·                               
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd,Real.zero_rpow (by linarith:(1 - s) ≠ 0)]
    · positivity
  ·                                                         
    rcases lt_or_ge d 2 with hd | hd
    · have hc:c d = 0:=by interval_cases d <;> simp
      rw [hc,zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2:(2:ℝ) ≤ (d:ℝ):=by exact_mod_cast hd
      have hd0:(0:ℝ) < (d:ℝ):=by linarith
      have hlogge:Real.log 2 ≤ Real.log d:=Real.log_le_log (by norm_num) hd2
      have hds:(0:ℝ) < (d:ℝ)^s:=Real.rpow_pos_of_pos hd0 s
      have hkey:c d*((d:ℝ)^(1 - s)/(s - 1)) = Λ d/((d:ℝ)^s*Real.log d*(s - 1)):=by
        unfold c
        rw [show (1 - s:ℝ) = -s+1 by ring,Real.rpow_add hd0,Real.rpow_one,Real.rpow_neg hd0.le]
        field_simp
      have hcb:(d:ℝ)^s*Real.log 2*(s - 1) ≤ (d:ℝ)^s*Real.log d*(s - 1):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey,show (1/(Real.log 2*(s - 1)))*((Λ d:ℝ)/(d:ℝ)^s)
          = Λ d/((d:ℝ)^s*Real.log 2*(s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem ZbK (s:ℝ) (hs:1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1,(Real.log (Real.log x)+γ+E₂Λ x)*x^(-s):=by
  rw [Mertens.ZbG s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x)+γ+E₂Λ x)*x^(-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,c d)*x^(-s):=by
    intro x hx
    simp only [Mertens.E₂Λ,c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x)+γ+E₂Λ x)*x^(-s) = ∑' d:ℕ,f s d x:=by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0:(0:ℝ) ≤ x:=by have:=hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx:(d:ℝ) ≤ x:=by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc,not_and,not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d:=hd hd0
        have hdx:x < (d:ℝ):=by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d:ℕ,∫ x in Set.Ioi (1:ℝ),f s d x = c d*((d:ℝ)^(1 - s)/(s - 1)):=by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul,MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR:(1:ℝ) ≤ (d:ℝ):=by exact_mod_cast hd0
    have hdR0:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd0
    set A:Set ℝ:=Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae:A =ᵐ[volume] Set.Ioi (d:ℝ):=by
      have h1:A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ):Set ℝ):=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici,max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith:(-s:ℝ) < -1) hdR0,
      show (-s+1:ℝ) = 1 - s by ring]
    have hs1:(1 - s) ≠ 0:=by linarith
    have hs2:(s - 1) ≠ 0:=by linarith
    field_simp
    ring
  have hint : ∀ d:ℕ,MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)):=by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x^(-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x^(-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith:(-s:ℝ) < -1) (by norm_num:(0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d:ℕ,
      ∫ x in Set.Ioi (1:ℝ),‖f s d x‖ = c d*((d:ℝ)^(1 - s)/(s - 1)):=by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn:0 ≤ f s d x:=by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd:(d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs,abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ),∑' d:ℕ,f s d x
      = ∑' d:ℕ,∫ x in Set.Ioi (1:ℝ),f s d x:=by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (ZbJ s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd0
    have hsub:(d:ℝ)^(1 - s) = (d:ℝ)^(-s)*(d:ℝ):=by
      rw [show (1 - s:ℝ) = -s+1 by ring,Real.rpow_add hdR,Real.rpow_one]
    have hs1:s - 1 ≠ 0:=by linarith
    have hneg:(d:ℝ)^(-s) = ((d:ℝ)^s)⁻¹:=by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub,hneg]
    field_simp
end LogZetaInteg
end
private theorem ZbL (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1,(log (log x)+γ+E₂Λ x)*x^(-s):=
  LogZetaInteg.ZbK s hs
private theorem ZbM (s:ℝ) (hs:1 < s) :
    (s - 1) * ∫ x in .Ioi 1,log (log x)*x^(-s) = - log (s - 1)+deriv Gamma 1:=
  Zbz s hs
private theorem ZbN (s) (hs:1 < s):(s - 1) * ∫ x in .Ioi 1,γ*x^(-s) = γ:=by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)),@integral_Ioi_rpow_of_lt (-s),one_rpow] <;>
    grind
private theorem ZaZ
    {c B a s:ℝ} (hc:0 < c) (has:a+1 < s) {f:ℝ → ℝ} (hf:Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c,|f x| ≤ B*x^a) :
    MeasureTheory.IntegrableOn (fun x => f x*x^(-s)) (Set.Ioi c):=by
  have hg:MeasureTheory.IntegrableOn (fun x => B*x^(a - s)) (Set.Ioi c):=
    (integrableOn_Ioi_rpow_of_lt (by linarith:a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos:(0:ℝ) < x:=hc.trans hx
  have hxs:(0:ℝ) < x^(-s):=Real.rpow_pos_of_pos hxpos _
  rw [norm_mul,norm_eq_abs,norm_eq_abs,abs_of_pos hxs]
  calc |f x| * x^(-s) ≤ B*x^a*x^(-s):=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B*x^(a - s):=by rw [mul_assoc,← Real.rpow_add hxpos,sub_eq_add_neg]
private theorem ZaH (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x)*x^(-s)) (Set.Ioi 1):=by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num:(1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  ·                                                                                 
    have hll:MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2):=by
      have h:IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2:=by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num:(1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul:MeasureTheory.IntegrableOn (fun x => x^(-s)*log (log x)) (Set.Ioc 1 2):=by
      apply hll.bdd_mul (c:=1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x^(-s) ≤ (1:ℝ)^(-s):=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1:=Real.one_rpow _
    simpa [mul_comm] using hmul
  ·                                                                                                
    set ε:=(s - 1)/2 with hε
    have hεpos:0 < ε:=by rw [hε]; linarith
    refine ZaZ (a:=ε) (B:=1/ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1:(1:ℝ) ≤ x^ε:=Real.one_le_rpow (by linarith) hεpos.le
    have hlogx:0 < log x:=Real.log_pos (by linarith)
    have hlog2:0 < log 2:=Real.log_pos (by norm_num)
    have hmono:log 2 ≤ log x:=Real.log_le_log (by norm_num) (by linarith)
    have hub:log (log x) ≤ x^ε/ε:=
      calc log (log x) ≤ log x:=(Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x^ε/ε:=Real.log_le_rpow_div (by linarith) hεpos
    have hlb:log (log 2) ≤ log (log x):=Real.log_le_log hlog2 hmono
    have hxε:0 ≤ x^ε/ε:=by positivity
    calc |log (log x)| ≤ x^ε/ε + |log (log 2)|:=by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1/ε + |log (log 2)|)*x^ε:=by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x^ε:=le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1:x^ε/ε = 1/ε*x^ε:=by ring
          rw [add_mul]; linarith
private theorem ZaI (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ*x^(-s)) (Set.Ioi 1):=by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem Zba (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x*x^(-s)) (Set.Ioi 1):=by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num:(1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·                                                                        
    have hsub:Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1:=fun x hx => hx.1
    have h1:=(ZaI s hs).mono_set hsub
    have h2:=(ZaH s hs).mono_set hsub
    have hb:MeasureTheory.IntegrableOn
        (fun x => -(log (log x)*x^(-s)) - γ*x^(-s)) (Set.Ioo 1 2):=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1:=by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1],by push_cast; linarith [hx.2]⟩
    have hsum:(∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/((d:ℝ)*log d)) = 0:=by rw [hfloor]; norm_num
    change -(log (log x)*x^(-s)) - γ*x^(-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ)*x^(-s)
    rw [hsum]; ring
  ·                                                                                              
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine ZaZ (a:=0) (B:=(log 4+6)/log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2:0 < log 2:=Real.log_pos (by norm_num)
    have hc:0 ≤ log 4+6:=by positivity
    rw [Real.rpow_zero,mul_one]
    have hb2:(log 4+6)/log x ≤ (log 4+6)/log 2:=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
private theorem log_zeta_eq (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1)+deriv Gamma 1+γ+(s - 1) * ∫ x in Set.Ioi 1,E₂Λ x*x^(-s):=by
  rw [ZbL s hs]
  have key:(∫ x in Set.Ioi 1,(log (log x)+γ+E₂Λ x)*x^(-s))
      = (∫ x in Set.Ioi 1,log (log x)*x^(-s))
        + (∫ x in Set.Ioi 1,γ*x^(-s))
        + (∫ x in Set.Ioi 1,E₂Λ x*x^(-s)):=by
    rw [← MeasureTheory.integral_add (ZaH s hs)
      (ZaI s hs)]
    rw [← MeasureTheory.integral_add (f:=fun x => log (log x)*x^(-s)+γ*x^(-s))
      (g:=fun x => E₂Λ x*x^(-s))
      ((ZaH s hs).add (ZaI s hs))
      (Zba s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key,mul_add,mul_add,ZbM s hs,ZbN s hs]
private lemma ZbO :
    Filter.Tendsto (fun s:ℝ => (s - 1)*(riemannZeta (s:ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1):=by
  have hofReal :
      Filter.Tendsto (fun s:ℝ => (s:ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1:ℂ) ({1} : Set ℂ)ᶜ):=by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s:ℝ => ((s:ℂ) - 1)*riemannZeta (s:ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1):=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s:ℝ => (((s:ℂ) - 1)*riemannZeta (s:ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1:ℝ)):=
    (Complex.continuous_re.tendsto (1:ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub,Complex.ofReal_mul] using hreal
private theorem ZbP :
    Filter.Tendsto
      (fun s:ℝ => Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  have hlog :
      Filter.Tendsto
        (fun s:ℝ => Real.log ((s - 1)*(riemannZeta (s:ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)):=
    (Real.continuousAt_log (by norm_num:(1:ℝ) ≠ 0)).tendsto.comp
      ZbO
  have hEq :
      (fun s:ℝ => Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s:ℝ => Real.log ((s - 1)*(riemannZeta (s:ℂ)).re):=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos:0 < s - 1:=sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos:0 < (riemannZeta (s:ℂ)).re:=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)
section
open MeasureTheory Set
private lemma Zbb:Measurable E₂Λ:=by fun_prop
private lemma E₂Λ_eq_on_Ioo {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
    E₂Λ x = - log (log x) - γ:=by
  obtain ⟨h1,h2⟩:=hx
  have hf : ⌊x⌋₊ = 1:=by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le,by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma ZbQ {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ|:=by
  obtain ⟨hx1,hx2⟩:=hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2:=by
    have hxpos:(0:ℝ) < x:=by linarith
    have hlogx_pos:0 < log x:=Real.log_pos hx1
    have hxm1:0 < x - 1:=by linarith
    have hub:log x ≤ x - 1:=by have:=Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2:(x - 1)/2 ≤ log x:=by
      have h:=Real.log_le_sub_one_of_pos (x:=1/x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity),Real.log_one] at h
      simp only [zero_sub] at h
      have h12:(x - 1)/2 ≤ 1 - 1/x:=by
        rw [← sub_nonneg]
        have e:(1 - 1/x) - (x - 1)/2 = (3*x - 2 - x^2)/(2*x):=by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1,hx2]) (by positivity)
      linarith
    have hupper:log (log x) ≤ log (x - 1):=Real.log_le_log hlogx_pos hub
    have hlower:log (x - 1) - log 2 ≤ log (log x):=by
      have:=Real.log_le_log (show (0:ℝ) < (x - 1)/2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2:(0:ℝ) ≤ log 2:=Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have:=neg_abs_le (log (x - 1)); linarith,
          by have:=le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1,hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ|:=by
    have h:=abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
private lemma ZbR {x:ℝ} (hx:2 ≤ x) :
    |E₂Λ x| ≤ (log 4+6)/log 2:=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma ZbS :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume:=by
  have hlog:IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume:=by
    have h0:IntervalIntegrable (fun x => log x) volume 0 1:=
      intervalIntegral.intervalIntegrable_log'
    have h1:IntervalIntegrable (fun x => log (x - 1)) volume (0+1) (1+1):=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc:IntegrableOn (fun _:ℝ => log 2 + |γ|) (Set.Ioo (1:ℝ) 2) volume:=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum:IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume:=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo
private lemma ZbT {X:ℝ} (_hX:2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume:=by
  have hsub:Set.Ioo (1:ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X:=by
    intro x hx; simp only [Set.mem_Ioo,Set.mem_union,Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg:=ZbS
    refine Integrable.mono' hg Zbb.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact ZbQ hx
  · refine Integrable.mono' (g:=fun _ => (log 4+6)/log 2) ?_
      Zbb.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact ZbR hx.1
private lemma ZbU :
    Filter.Tendsto (fun s:ℝ => (s - 1) * ∫ x in Set.Ioi 1,E₂Λ x*x^(-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀,hX₀⟩ : ∃ X,∀ x ≥ X,|E₂Λ x| ≤ ε/2:=by
    have:=E₂Λ.bound'.def (by positivity:(0:ℝ) < ε/2)
    simp only [Real.norm_eq_abs,abs_one,mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X:=max X₀ 2 with hXdef
  have hX2:2 ≤ X:=le_max_right _ _
  have hXge : ∀ x ≥ X,|E₂Λ x| ≤ ε/2:=fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  set B:=∫ x in Set.Ioo 1 X,|E₂Λ x| with hBdef
  have hB0:0 ≤ B:=setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε/2/(B+1)),by positivity,?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1:s - 1 < min 1 (ε/2/(B+1)):=by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1:0 < s - 1:=by linarith
  have hintAbs:IntegrableOn (fun x => |E₂Λ x| * x^(-s)) (Set.Ioi 1) volume:=by
    have h2:IntegrableOn (fun x => |E₂Λ x*x^(-s)|) (Set.Ioi 1) volume:=
      (Zba s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x*x^(-s)| = |E₂Λ x| * x^(-s)
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc:IntegrableOn (fun x => |E₂Λ x| * x^(-s)) (Set.Ioc 1 X) volume:=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX:IntegrableOn (fun x => |E₂Λ x| * x^(-s)) (Set.Ioi X) volume:=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : ∫ x in Set.Ioi 1,|E₂Λ x| * x^(-s) =
      (∫ x in Set.Ioc 1 X,|E₂Λ x| * x^(-s)) + ∫ x in Set.Ioi X,|E₂Λ x| * x^(-s):=by
    have hu:Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X:=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu,setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  have hp1 : ∫ x in Set.Ioc 1 X,|E₂Λ x| * x^(-s) ≤ B:=by
    rw [hBdef]
    have ha:IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume:=(ZbT hX2).abs
    have habsIoc:IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume:=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1:(1:ℝ) ≤ x:=by have:=hx.1; linarith
    have hle1:x^(-s) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x^(-s) ≤ |E₂Λ x| * 1:=by gcongr
      _ = |E₂Λ x|:=mul_one _
  have hp2 : ∫ x in Set.Ioi X,|E₂Λ x| * x^(-s) ≤ (ε/2)*(X^(1 - s)/(s - 1)):=by
    have hrpow_int:IntegrableOn (fun x:ℝ => x^(-s)) (Set.Ioi X) volume:=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith:(0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X,x^(-s) = X^(1 - s)/(s - 1):=by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith:(0:ℝ) < X),
        show -s+1 = 1 - s by ring,show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg,neg_div,neg_neg]
    rw [← hval,← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε/2)) measurableSet_Ioi
    intro x hx
    have hxpos:(0:ℝ) < x:=by simp only [Set.mem_Ioi] at hx; linarith
    have hnn:0 ≤ x^(-s):=Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε/2:=hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow:X^(1 - s) ≤ 1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbound:(s - 1) * ∫ x in Set.Ioi 1,|E₂Λ x| * x^(-s) ≤ (s - 1)*B+ε/2:=by
    rw [hsplit,mul_add]
    have ht2:(s - 1) * ∫ x in Set.Ioi X,|E₂Λ x| * x^(-s) ≤ ε/2:=by
      calc (s - 1) * ∫ x in Set.Ioi X,|E₂Λ x| * x^(-s)
          ≤ (s - 1)*((ε/2)*(X^(1 - s)/(s - 1))):=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε/2)*X^(1 - s):=by
              have hne:s - 1 ≠ 0:=by linarith
              field_simp
        _ ≤ (ε/2)*1:=by gcongr
        _ = ε/2:=mul_one _
    have ht1:(s - 1) * ∫ x in Set.Ioc 1 X,|E₂Λ x| * x^(-s) ≤ (s - 1)*B:=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1,E₂Λ x*x^(-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1,|E₂Λ x| * x^(-s):=by
    rw [abs_mul,abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x*x^(-s)‖ = |E₂Λ x| * x^(-s)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq,sub_zero]
  have hfin:(s - 1)*B+ε/2 < ε:=by
    have hlt:s - 1 < ε/2/(B+1):=lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp:0 < B+1:=by linarith
    have h1:(s - 1)*B ≤ (s - 1)*(B+1):=by nlinarith
    have h2:(s - 1)*(B+1) < (ε/2/(B+1))*(B+1):=mul_lt_mul_of_pos_right hlt hBp
    have h3:(ε/2/(B+1))*(B+1) = ε/2:=by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1,E₂Λ x*x^(-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1,|E₂Λ x| * x^(-s):=habs_le
    _ ≤ (s - 1)*B+ε/2:=hbound
    _ < ε:=hfin
end
theorem ZbV:deriv Gamma 1+γ = 0:=by
  have key : ∀ s:ℝ,1 < s →
      (Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1,E₂Λ x*x^(-s) = deriv Gamma 1+γ:=by
    intro s hs
    have h:=log_zeta_eq s hs
    linarith
  have hconst:Filter.Tendsto
      (fun s:ℝ => (Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1,E₂Λ x*x^(-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1+γ)):=by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  have hlim:=ZbP.sub ZbU
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni:γ = eulerMascheroniConstant:=by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv,ZbV]
noncomputable def M:ℝ:=(∫ t in Set.Ioi 2,E₁p t/(t*log t^2))+1 - log (log 2)
noncomputable abbrev E₂p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p - log (log x) - M
theorem E₂p.eq {x:ℝ} (hx:2 ≤ x) :
    E₂p x = E₁p x/log x - ∫ t in Set.Ioi x,E₁p t/(t*log t^2):=by
  unfold E₂p
  rw [sum_filter,← Zap (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n:ℕ):(if Nat.Prime n then (1:ℝ)/n else 0) = (if Nat.Prime n then log n/n else 0)/log n:=by
    split_ifs with h
    · have:log n ≠ 0:=by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [ZaW hx,Zap (Nat.le_floor (by grind)) (by simp),← sum_filter]
  rw [ZaF]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,if Nat.Prime n then log ↑n / ↑n else 0)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁p t/(t*log t ^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [Zap (Nat.le_floor (by grind)) (by simp),← sum_filter,ZaF]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [ZaX hx,add_div,div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x/log x+(∫ (x:ℝ) in 2..x,E₁p x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁p t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (Zaw (by rfl)) (Zaw hx)]
      ring
  · exact ZaY hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact Zaw (x:=2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂p x| ≤ (log 4+6+E₁)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂p.eq hx,abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≥ (- 2 - E₁)/log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2 - E₁)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zaq (-2 - E₁) hx)
            (Zaw hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _:=ZaB (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zaw hx)
            (Zaq (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _:=ZaB (log 4+4) hx
    grw [this]
    grind
theorem ZbW (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p = log (log x)+M+E₂p x:=by
    ring

theorem ZbX : ∃ C,∀ x,2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1:ℝ)/p - log (log x)| ≤ C:=by
    use |M| + (log 4+6+E₁)/log 2
    intro x hx
    rw [ZbW]
    calc
      _ = |M+E₂p x|:=by ring_nf
      _ ≤ |M| + (log 4+6+E₁)/log x:=by grw [abs_add_le,E₂p.abs_le hx]
      _ ≤ _:=by
        gcongr
        have:0 < log 4:=by apply log_pos; norm_num
        linarith [E₁.nonneg]

theorem E₂p.bound:E₂p =O[atTop] (fun x ↦ 1/log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4+6+E₁,2
    intro x hx
    convert! E₂p.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)):=E₂p.bound.trans_isLittleO ZaE
lemma HasSum_log_one_sub_one_div_prime {p:ℕ} (hp:p.Prime) :
    HasSum (fun n:ℕ ↦ (-1:ℝ)/(( n+1)*p^(n+1))) (log (1 - 1/p)):=by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x:=1/p) _|>.neg using 1
  · ext
    rw [div_pow,one_pow,div_div]
    ring
  · ring
  · simp only [one_div,abs_inv,Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0):=by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'
noncomputable abbrev M_eq_f (n:ℕ):=
    if ¬n.Prime then Λ n /(n*log n) else 0
lemma E₂Λ_sub_E₂p_eq (x:ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊,M_eq_f n - (γ - M):=by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊,Λ n/(n*log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1:ℝ)/p - (γ - M):=by ring
  _ = _:=by
    rw [sum_filter,← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have:log n ≠ 0:=by simp; grind [hn.two_le]
      field
    · ring
lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x:ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊,M_eq_f n) atTop (nhds (γ - M)):=by
  apply tendsto_sub_nhds_zero_iff.mp
  convert! E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp
lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N:ℕ) ↦ ∑ n ∈ range N,M_eq_f n) atTop (nhds (γ - M)):=by
  have:Tendsto (fun (N:ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N:ℝ)⌋₊,M_eq_f n)) atTop (nhds (γ - M)):=M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one,← add_sum_Ioc_eq_sum_Icc] <;> grind
lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M):=by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
lemma M_eq_f.sum_primes :
    ∑' (p:Nat.Primes),M_eq_f p = 0:=by
  convert! tsum_zero with p
  grind
lemma ZbY (f:ℕ → ℝ) :
    ∑' (n:Nat.Primes),f n = ∑' (n:ℕ),if n.Prime then f n else 0:=by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma ZbZ :
    -∑' (n:ℕ),M_eq_f n = ∑' p:ℕ,if p.Prime then log (1 - 1/p)+1/p else 0:=by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])),M_eq_f.sum_primes,zero_add,
    ZbY (fun p ↦ ∑' (k:ℕ),M_eq_f (p^(k+2))),← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq,HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not,Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_ofNat,CharP.cast_eq_zero,
      zero_add,pow_one,one_mul,Nat.cast_one,one_div]
    trans -∑' (k:ℕ),(1:ℝ)/((k+2)*n^(k+2))
    · congr
      ext k
      have : ¬(Nat.Prime (n^(k+2))):=by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this,↓reduceIte,one_div,mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind),vonMangoldt_apply_prime hn]
      have:log n ≠ 0:=by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring
theorem M.eq:M = γ + ∑' p:ℕ,if p.Prime then log (1 - 1/p)+1/p else 0:=by
  rw [← ZbZ,M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,log (1 - (1:ℝ)/p)+log (log x)+eulerMascheroniConstant
theorem Zca {x:ℝ} (hx:1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1 - (1:ℝ)/p) =
      exp (-eulerMascheroniConstant)*exp (E₃ x)/log x:=by
  have hlog:0 < log x:=log_pos hx
  have hpos : ∀ {p:ℕ},p.Prime → (0:ℝ) < 1 - 1/p:=fun {p} hp ↦ by
    have:(2:ℝ) ≤ p:=mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃,exp_add,exp_add,exp_sum,exp_log hlog,exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp
noncomputable abbrev M_eq_summand (p:ℕ):=if p.Prime then log (1 - 1/p)+1/p else 0
lemma M_eq_summand_bound (n:ℕ) :
    |M_eq_summand n| ≤ 2/n^2:=by
  unfold M_eq_summand
  split_ifs with h
  · trans 1/n^2/(1 - 1/n)
    · convert! abs_log_sub_add_sum_range_le (x:=1/n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring:(2:ℝ)/n^2 = 1/n^2/(1/2))]
    gcongr
    suffices (1:ℝ)/n ≤ 1/2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
lemma M_eq_summable:Summable M_eq_summand:=by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)
lemma Zcb :
    ∑' (n:ℕ),M_eq_summand n = M - γ:=by
  rw [M.eq]
  grind
lemma Zcc {N:ℝ} (hN:1 ≤ N) :
    ∑' (n:ℕ),(1:ℝ)/(n+N)^2 ≤ 2/N:=by
  grw [AntitoneOn.tsum_le_integral (f:=(fun t ↦ 1/(t+N)^2))]
  · have hd : ∀ x ∈ Set.Ici 0,HasDerivAt (fun t ↦ -1/(t+N)) (1/(x+N)^2) x:=by
      intro t ht
      convert! HasDerivAt.fun_div (d':=(1:ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim:Tendsto (fun t ↦ -1/(t+N)) atTop (nhds 0):=by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num:(-2:ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)
lemma Zcd {N:ℕ} (hN:0 < N) :
    |∑ n ∈ range N,M_eq_summand n - (M - γ)| ≤ 4/N:=by
  rw [← Zcb,← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left,abs_neg]
  rw [← norm_eq_abs]
  have summable:=summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [Zcc (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x:ℝ} (hx:2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊,M_eq_summand n - (M - γ)| ≤ 4/x:=by
  have:=Zcd (by grind:0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind),← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp:M_eq_summand 0 = 0),zero_add] at this
  simp only [add_tsub_cancel_right,Nat.cast_add,Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le
theorem E₃.abs_le : ∃ C,∀ x,2 ≤ x → |E₃ x| ≤ C/log x:=by
  unfold E₃
  refine ⟨4+(log 4+6+E₁),fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊,M_eq_summand n - (M - γ)) - E₂p x|:=by
    unfold E₂p
    have (n:ℕ):M_eq_summand n = (if n.Prime then log (1 - 1/n) else 0)+(if n.Prime then (1:ℝ)/n else 0):=by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter,sum_filter,sum_add_distrib,γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _:=by
    grw [abs_sub,E₂p.abs_le hx,sum_M_eq_summand_le' hx]
    have:4/x ≤ 4/log x:=by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]
theorem E₃.bound:E₃ =O[atTop] (fun x ↦ 1/log x):=by
    simp only [isBigO_iff,norm_eq_abs,eventually_atTop]
    obtain ⟨ C,hC ⟩:=E₃.abs_le
    use C,2
    convert! hC using 3 with x hx
    have:0 < log x:=by apply log_pos; linarith
    have:0 < 1/log x:=by positivity
    grind [abs_of_pos this]

theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)):=E₃.bound.trans_isLittleO ZaE
end Mertens
end Erdos970
namespace OAI
noncomputable section
namespace JointDickman
theorem Zce {U Z B:ℝ} (hU:1 < U) (_hB:1/2 ≤ B)
    (hlower:U^(1/2:ℝ) ≤ |Z|) (hupper : |Z| ≤ U^B) :
    ∃ k:ℕ,1 ≤ k ∧ k ≤ Nat.ceil B+1 ∧
      U^(-(3:ℝ)/2) ≤ |Z| * U^(-((k:ℝ)+1)) ∧
      |Z| * U^(-((k:ℝ)+1)) ≤ U^(-(1:ℝ)/2):=by
  have hU0:0 < U:=by linarith
  have hlogU:0 < Real.log U:=Real.log_pos hU
  have hZ0:0 < |Z|:=(Real.rpow_pos_of_pos hU0 (1/2:ℝ)).trans_le hlower
  let a:ℝ:=Real.log |Z| / Real.log U
  have ha4:1/2 ≤ a:=by
    apply (le_div_iff₀ hlogU).2
    have h:=Real.log_le_log (Real.rpow_pos_of_pos hU0 (1/2:ℝ)) hlower
    simpa only [Real.log_rpow hU0] using h
  have haB:a ≤ B:=by
    apply (div_le_iff₀ hlogU).2
    have h:=Real.log_le_log hZ0 hupper
    rwa [Real.log_rpow hU0] at h
  let k:ℕ:=Nat.floor (a+1/2)
  have ha0:0 ≤ a+1/2:=by linarith
  have hklo:(k:ℝ) ≤ a+1/2:=Nat.floor_le ha0
  have hkhi:a+1/2 < (k:ℝ)+1:=Nat.lt_floor_add_one _
  have hk4:1 ≤ k:=(Nat.le_floor_iff ha0).2 (by norm_num; linarith)
  have hkB:k ≤ Nat.ceil B+1:=by
    have hceil:=Nat.le_ceil B
    have h:(k:ℝ) ≤ (Nat.ceil B:ℝ)+1:=by linarith
    exact_mod_cast h
  have hZa : |Z| = U^a:=by
    rw [Real.rpow_def_of_pos hU0]
    have heq:Real.log U*a = Real.log |Z|:=by
      dsimp [a]
      field_simp
    rw [heq,Real.exp_log hZ0]
  refine ⟨k,hk4,hkB,?_,?_⟩ <;>
    rw [hZa,← Real.rpow_add hU0]
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)
theorem Zcf {U:ℝ} (hU:1 < U) {k:ℕ} (hk:1 ≤ k)
    (hs:List ℝ) (hlen:hs.length ≤ k)
    (hhs : ∀ h ∈ hs,1 ≤ h ∧ h ≤ U^(1/(10*(k:ℝ)))) :
    1 ≤ hs.prod ∧ hs.prod ≤ U^((1:ℝ)/10):=by
  have hkR:(0:ℝ) < k:=by exact_mod_cast (show 0 < k by omega)
  have hU0:0 < U:=by linarith
  refine ⟨List.one_le_prod (fun h hh => (hhs h hh).1),?_⟩
  have hp:hs.prod ≤ (U^(1/(10*(k:ℝ))))^hs.length:=by
    have h:=List.prod_map_le_prod_map₀ (s:=hs) (fun x:ℝ => x)
      (fun _ => U^(1/(10*(k:ℝ))))
      (fun h hh => le_trans (by norm_num) (hhs h hh).1)
      (fun h hh => (hhs h hh).2)
    simpa [List.map_const,List.prod_replicate] using h
  rw [← Real.rpow_mul_natCast hU0.le] at hp
  apply hp.trans
  apply Real.rpow_le_rpow_of_exponent_le hU.le
  have hlenR:(hs.length:ℝ) ≤ k:=by exact_mod_cast hlen
  calc
    1/(10*(k:ℝ))*(hs.length:ℝ) = (hs.length:ℝ)/(10*(k:ℝ)):=by ring
    _ ≤ 1/10:=(div_le_iff₀ (by positivity)).2 (by nlinarith)
theorem Zcg {U Z:ℝ} (hU:1 < U) {k:ℕ} (hk:1 ≤ k)
    (hlower:U^(-(3:ℝ)/2) ≤ |Z| * U^(-((k:ℝ)+1)))
    (hupper : |Z| * U^(-((k:ℝ)+1)) ≤ U^(-(1:ℝ)/2))
    (hs:List ℝ) (hlen:hs.length ≤ k)
    (hhs : ∀ h ∈ hs,1 ≤ h ∧ h ≤ U^(1/(10*(k:ℝ)))) :
    U^(-(3:ℝ)/2) ≤ |Z| * U^(-((k:ℝ)+1))*hs.prod ∧
    |Z| * U^(-((k:ℝ)+1))*hs.prod ≤ U^(-(2:ℝ)/5):=by
  have hU0:0 < U:=by linarith
  obtain ⟨hplo,hphi⟩:=Zcf hU hk hs hlen hhs
  have hbase0:0 ≤ |Z| * U^(-((k:ℝ)+1)):=by positivity
  constructor
  · exact hlower.trans (le_mul_of_one_le_right hbase0 hplo)
  · calc
      |Z| * U^(-((k:ℝ)+1))*hs.prod ≤
          U^(-(1:ℝ)/2)*U^((1:ℝ)/10):=
        mul_le_mul hupper hphi (by linarith) (by positivity)
      _ = U^(-(2:ℝ)/5):=by rw [← Real.rpow_add hU0]; norm_num
end JointDickman
end
end OAI

namespace OAI
namespace JointDickman
theorem Zch {U a b Λ:ℝ} (hU:1 ≤ U)
    (ha:0 < a) (hb:0 ≤ b)
    (hlower:a*U^(-(3:ℝ)/2) ≤ Λ)
    (hupper:Λ ≤ b*U^(-(2:ℝ)/5)) :
    U*Λ^((1:ℝ)/2)+Λ^(-(1:ℝ)/2)+1 ≤
      (b^((1:ℝ)/2)+a^(-(1:ℝ)/2)+1)*U^((4:ℝ)/5):=by
  have hU0:0 < U:=by linarith
  have hΛ:0 < Λ:=(mul_pos ha (Real.rpow_pos_of_pos hU0 _)).trans_le hlower
  have hroot:=Real.rpow_le_rpow hΛ.le hupper (by norm_num:(0:ℝ) ≤ 1/2)
  rw [Real.mul_rpow hb (by positivity),← Real.rpow_mul hU0.le] at hroot
  norm_num at hroot
  have hfirst:U*Λ^((1:ℝ)/2) ≤ b^((1:ℝ)/2)*U^((4:ℝ)/5):=by
    calc
      U*Λ^((1:ℝ)/2) ≤ U*(b^((1:ℝ)/2)*U^(-(1:ℝ)/5)):=
        mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hroot) hU0.le
      _ = b^((1:ℝ)/2)*U^((4:ℝ)/5):=by
        rw [mul_left_comm]
        congr 1
        calc
          U*U^(-(1:ℝ)/5) = U^(1:ℝ)*U^(-(1:ℝ)/5):=by rw [Real.rpow_one]
          _ = U^((1:ℝ) + -(1:ℝ)/5):=(Real.rpow_add hU0 _ _).symm
          _ = U^((4:ℝ)/5):=by norm_num
  have hinv:=Real.rpow_le_rpow_of_nonpos
    (mul_pos ha (Real.rpow_pos_of_pos hU0 _)) hlower
    (by norm_num:(-(1:ℝ)/2) ≤ 0)
  rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul hU0.le] at hinv
  norm_num at hinv
  have hsecond:Λ^(-(1:ℝ)/2) ≤ a^(-(1:ℝ)/2)*U^((4:ℝ)/5):=by
    simpa only [neg_div] using hinv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by norm_num:(3:ℝ)/4 ≤ 4/5)) (by positivity))
  have hone:1 ≤ U^((4:ℝ)/5):=Real.one_le_rpow hU (by norm_num)
  nlinarith
theorem Zci {U a lam T:ℝ} (hU:1 ≤ U)
    (ha:0 < a) (hT:T ≤ 3*U)
    (hlower:a*U^(-(3:ℝ)/2) ≤ lam)
    (hupper:lam ≤ a*U^(-(2:ℝ)/5)) :
    T*Real.sqrt lam+1/Real.sqrt lam ≤
      3*(a^((1:ℝ)/2)+a^(-(1:ℝ)/2)+1)*U^((4:ℝ)/5):=by
  have hlam:0 < lam:=(mul_pos ha (Real.rpow_pos_of_pos (by linarith) _)).trans_le hlower
  have h:=Zch hU ha ha.le hlower hupper
  have hinv:lam^(-(1:ℝ)/2) = 1/Real.sqrt lam:=by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring,
      Real.rpow_neg hlam.le,← Real.sqrt_eq_rpow,one_div]
  rw [← Real.sqrt_eq_rpow,hinv] at h
  have hs:=mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg lam)
  have hi:0 ≤ 1/Real.sqrt lam:=by positivity
  nlinarith
end JointDickman
end OAI

namespace OAI
noncomputable section
namespace Problem337
theorem Zcj (k:ℕ) (Z x:ℝ) :
    iteratedDeriv k (fun y:ℝ => Z/y) x =
      (-1:ℝ)^k*(k.factorial:ℝ)*Z/x^(k+1):=by
  simp only [div_eq_mul_inv]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_eq_iterate,iter_deriv_inv]
  rw [show (-1 - (k:ℤ)) = -((k+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
  ring
end Problem337
end
end OAI

namespace OAI
noncomputable section
open Set
open scoped ContDiff Topology
namespace Problem337
def Zaa:List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [],f => f
  | h :: hs,f => fun x => Zaa hs f (x+h) - Zaa hs f x
theorem ZaJ (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 ≤ h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (Zaa hs f) (Ioi 0):=by
  induction hs with
  | nil => exact hf
  | cons h hs ih =>
      have hh:0 ≤ h:=hhs h (by simp)
      have ih':=ih (fun d hd => hhs d (by simp [hd]))
      change ContDiffOn ℝ ∞ (fun x => Zaa hs f (x+h) - Zaa hs f x) (Ioi 0)
      apply ContDiffOn.sub _ ih'
      apply ih'.comp (contDiffOn_id.add contDiffOn_const)
      intro x hx
      change 0 < x+h
      change 0 < x at hx
      linarith
theorem Zbc (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 ≤ h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    deriv (Zaa hs f) x = Zaa hs (deriv f) x:=by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
      have hh:0 ≤ h:=hhs h (by simp)
      have htail : ∀ d ∈ hs,0 ≤ d:=fun d hd => hhs d (by simp [hd])
      have hcont:=ZaJ hs htail hf
      have hx' : 0 < x+h:=by linarith
      have hdiff:DifferentiableAt ℝ (Zaa hs f) x:=
        (hcont.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
      have hdiff' : DifferentiableAt ℝ (fun y => Zaa hs f (y+h)) x:=by
        exact ((hcont.contDiffAt (isOpen_Ioi.mem_nhds hx')).differentiableAt (by simp)).comp x
          (differentiableAt_id.add_const h)
      change deriv (fun y => Zaa hs f (y+h) - Zaa hs f y) x = _
      rw [deriv_fun_sub hdiff' hdiff,deriv_comp_add_const]
      change deriv (Zaa hs f) (x+h) - deriv (Zaa hs f) x = _
      rw [ih htail,ih htail]
      rfl
      all_goals assumption
theorem Zck (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    ∃ ξ:ℝ,x ≤ ξ ∧ ξ ≤ x+hs.sum ∧
      Zaa hs f x = hs.prod*iteratedDeriv hs.length f ξ:=by
  induction hs generalizing f x with
  | nil => exact ⟨x,le_rfl,by simp,by simp [Zaa]⟩
  | cons h hs ih =>
      have hh:0 < h:=hhs h (by simp)
      have htail : ∀ d ∈ hs,0 < d:=fun d hd => hhs d (by simp [hd])
      have hnonneg : ∀ d ∈ hs,0 ≤ d:=fun d hd => (htail d hd).le
      have hcont:=ZaJ hs hnonneg hf
      have hcc:Icc x (x+h) ⊆ Ioi 0:=by intro y hy; exact hx.trans_le hy.1
      have hco:Ioo x (x+h) ⊆ Ioi 0:=Ioo_subset_Icc_self.trans hcc
      obtain ⟨c,hc,hderiv⟩:=exists_deriv_eq_slope (Zaa hs f)
        (by linarith:x < x+h) (hcont.continuousOn.mono hcc)
        ((hcont.differentiableOn (by simp)).mono hco)
      have hc0:0 < c:=hx.trans hc.1
      rw [Zbc hs hnonneg hf hc0] at hderiv
      have hden:x+h - x = h:=by ring
      rw [hden] at hderiv
      have hmul:Zaa (h :: hs) f x = h*Zaa hs (deriv f) c:=by
        have heq:=(eq_div_iff hh.ne').1 hderiv
        dsimp [Zaa]
        nlinarith
      have hf' : ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=
        hf.deriv_of_isOpen isOpen_Ioi (by simp)
      obtain ⟨ξ,hcξ,hξ,heq⟩:=ih htail hf' hc0
      refine ⟨ξ,hc.1.le.trans hcξ,?_,?_⟩
      · simp only [List.sum_cons]
        linarith [hc.2]
      · rw [hmul,heq]
        simp only [List.prod_cons,List.length_cons,iteratedDeriv_succ']
        ring
theorem Zcl (k:ℕ) (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 ≤ h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    iteratedDeriv k (Zaa hs f) x = Zaa hs (iteratedDeriv k f) x:=by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      have heq:deriv (Zaa hs f) =ᶠ[𝓝 x] Zaa hs (deriv f):=by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact Zbc hs hhs hf hy
      rw [iteratedDeriv_succ',heq.iteratedDeriv_eq k]
      rw [ih (hf.deriv_of_isOpen isOpen_Ioi (by simp))]
      rw [iteratedDeriv_succ']
private theorem Zcm (k:ℕ) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)):ContDiffOn ℝ ∞ (iteratedDeriv k f) (Ioi 0):=by
  induction k with
  | zero => exact hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
private theorem Zcn (r k:ℕ) (f:ℝ → ℝ) :
    iteratedDeriv r (iteratedDeriv k f) = iteratedDeriv (r+k) f:=by
  induction r with
  | zero => simp
  | succ r ih => simp only [iteratedDeriv_succ,ih,Nat.succ_add]
theorem Zco (k:ℕ) (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    ∃ ξ:ℝ,x ≤ ξ ∧ ξ ≤ x+hs.sum ∧
      iteratedDeriv k (Zaa hs f) x =
        hs.prod*iteratedDeriv (hs.length+k) f ξ:=by
  rw [Zcl k hs (fun h hh => (hhs h hh).le) hf hx]
  obtain ⟨ξ,hxξ,hξ,heq⟩:=Zck hs hhs
    (Zcm k hf) hx
  refine ⟨ξ,hxξ,hξ,?_⟩
  simpa only [Zcn] using heq
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Set Filter Problem337
open scoped Topology ContDiff
lemma Zbd (Z:ℝ) :
    ContDiffOn ℝ ∞ (fun y:ℝ => Z*Real.log y) (Ioi 0):=
  contDiffOn_const.mul (Real.contDiffOn_log.mono (fun _ hx => ne_of_gt hx))
lemma Zcp (k:ℕ) (Z:ℝ) {x:ℝ} (hx:0 < x) :
    iteratedDeriv (k+1) (fun y:ℝ => Z*Real.log y) x =
      (-1:ℝ)^k*(k.factorial:ℝ)*Z/x^(k+1):=by
  have he:deriv (fun y:ℝ => Z*Real.log y) =ᶠ[𝓝 x] (fun y => Z/y):=by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hd:=(Real.hasDerivAt_log (ne_of_gt hy)).const_mul Z
    simpa only [div_eq_mul_inv] using hd.deriv
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq k]
  exact Zcj k Z x
lemma Zbe (a Z:ℝ) :
    ContDiffOn ℝ ∞ (fun y:ℝ => a*y+Z*Real.log y) (Ioi 0):=
  (contDiffOn_const.mul contDiffOn_id).add (Zbd Z)
lemma Zcq (k:ℕ) (a Z:ℝ)
    {x:ℝ} (hx:0 < x) :
    iteratedDeriv (k+2) (fun y:ℝ => a*y+Z*Real.log y) x =
      (-1:ℝ)^(k+1)*((k+1).factorial:ℝ)*Z/x^(k+2):=by
  have hlin:ContDiffAt ℝ (k+2) (fun y:ℝ => a*y) x:=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hlog:ContDiffAt ℝ (k+2) (fun y:ℝ => Z*Real.log y) x:=
    ((Zbd Z).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (by
      change (↑((k:ℕ∞)+2):WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_fun_add hlin hlog,iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_fun_id,show k+2 ≠ 0 by omega,show k+2 ≠ 1 by omega,
    ite_false,mul_zero,zero_add]
  exact Zcp (k+1) Z hx
lemma Zcr (k:ℕ) (a Z:ℝ)
    {x:ℝ} (hx:0 < x) :
    |iteratedDeriv (k+2) (fun y:ℝ => a*y+Z*Real.log y) x| =
      ((k+1).factorial:ℝ)*|Z|/x^(k+2):=by
  rw [Zcq k a Z hx]
  simp [abs_div,abs_mul,abs_pow,abs_of_pos hx]
lemma Zcs (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) (a Z:ℝ) {U V x:ℝ}
    (hU:0 < U) (hx:U ≤ x) (hxV:x+hs.sum ≤ V) :
    hs.prod*((hs.length+1).factorial:ℝ)*|Z|/V^(hs.length+2) ≤
      |iteratedDeriv 2 (Zaa hs (fun y => a*y+Z*Real.log y)) x| ∧
    |iteratedDeriv 2 (Zaa hs (fun y => a*y+Z*Real.log y)) x| ≤
      hs.prod*((hs.length+1).factorial:ℝ)*|Z|/U^(hs.length+2):=by
  obtain ⟨ξ,hxξ,hξ,he⟩:=Zco 2 hs hhs
    (Zbe a Z) (hU.trans_le hx)
  have hξ0:0 < ξ:=hU.trans_le (hx.trans hxξ)
  have hp:0 ≤ hs.prod:=List.prod_nonneg (fun h hh => (hhs h hh).le)
  rw [he,abs_mul,abs_of_nonneg hp,
    Zcr hs.length a Z hξ0]
  constructor
  · have hpow:=pow_le_pow_left₀ hξ0.le (hξ.trans hxV) (hs.length+2)
    have hd:=div_le_div_of_nonneg_left (by positivity:0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hξ0 _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp
  · have hpow:=pow_le_pow_left₀ hU.le (hx.trans hxξ) (hs.length+2)
    have hd:=div_le_div_of_nonneg_left (by positivity:0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hU _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp
end JointDickman
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337.ExponentialSum
noncomputable def phase (x:ℝ):ℂ:=Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
noncomputable def phaseWeight (x:ℝ):ℂ:=
  -(1:ℂ)/2 - (Real.cot (Real.pi*x):ℂ)*Complex.I/2
lemma phase_norm (x:ℝ) : ‖phase x‖ = 1:=
  Complex.norm_exp_ofReal_mul_I _
lemma phase_add (x y:ℝ):phase (x+y) = phase x*phase y:=by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma Zct {x y:ℝ} (hx:0 < x) (hxy:x ≤ y) (hy:y < 1) :
    Real.cot (Real.pi*y) ≤ Real.cot (Real.pi*x):=by
  have hpi:=Real.pi_pos
  have hxpi:0 < Real.pi*x:=mul_pos hpi hx
  have hypi:0 < Real.pi*y:=by nlinarith
  have hxpi' : Real.pi*x < Real.pi:=by nlinarith
  have hypi' : Real.pi*y < Real.pi:=by nlinarith
  have hsx:=Real.sin_pos_of_pos_of_lt_pi hxpi hxpi'
  have hsy:=Real.sin_pos_of_pos_of_lt_pi hypi hypi'
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin]
  apply (div_le_div_iff₀ hsy hsx).2
  have hs:0 ≤ Real.sin (Real.pi*y - Real.pi*x):=by
    apply Real.sin_nonneg_of_mem_Icc
    constructor <;> nlinarith
  rw [Real.sin_sub] at hs
  nlinarith
lemma sin_pi_lower {β x:ℝ} (hβ:0 < β) (hlo:β ≤ x) (hhi:x ≤ 1 - β) :
    2*β ≤ Real.sin (Real.pi*x):=by
  have hp:=Real.pi_pos
  by_cases hx:x ≤ 1/2
  · have h:=Real.mul_le_sin (x:=Real.pi*x) (by nlinarith) (by nlinarith)
    have heq:2/Real.pi*(Real.pi*x) = 2*x:=by field_simp
    rw [heq] at h
    linarith
  · have h:=Real.mul_le_sin (x:=Real.pi*(1 - x)) (by nlinarith) (by nlinarith)
    have heq:2/Real.pi*(Real.pi*(1 - x)) = 2*(1 - x):=by field_simp
    rw [heq] at h
    have harg:Real.pi*(1 - x) = Real.pi - Real.pi*x:=by ring
    rw [harg,Real.sin_pi_sub] at h
    linarith
lemma abs_cot_pi_le {β x:ℝ} (hβ:0 < β) (hlo:β ≤ x) (hhi:x ≤ 1 - β) :
    |Real.cot (Real.pi*x)| ≤ 1/(2*β):=by
  have hs:=sin_pi_lower hβ hlo hhi
  have hsp:0 < Real.sin (Real.pi*x):=by linarith
  rw [Real.cot_eq_cos_div_sin,abs_div,abs_of_pos hsp]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsp.le).trans
    (one_div_le_one_div_of_le (by positivity) hs)
lemma Zcu {x:ℝ} (hx:0 < x) (hx' : x < 1) :
    (phase x - 1)*phaseWeight x = 1:=by
  have hs:Real.sin (Real.pi*x) ≠ 0:=ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  unfold phase phaseWeight
  rw [Complex.exp_ofReal_mul_I]
  rw [show 2*Real.pi*x = 2*(Real.pi*x) by ring]
  rw [Real.sin_two_mul,Real.cos_two_mul,Real.cot_eq_cos_div_sin]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_div]
  have hsc:(Real.sin (Real.pi*x):ℂ)^2+(Real.cos (Real.pi*x):ℂ)^2 = 1:=by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi*x)
  have hsC:(Real.sin (Real.pi*x):ℂ) ≠ 0:=by exact_mod_cast hs
  field_simp
  ring_nf
  norm_num only [Complex.ofReal_one,Complex.I_sq]
  linear_combination -2*(Real.cos (Real.pi*x):ℂ)*Complex.I*hsc
lemma Zbf {β x:ℝ} (hβ:0 < β) (hlo:β ≤ x) (hhi:x ≤ 1 - β) :
    ‖phaseWeight x‖ ≤ 1/2+1/(4*β):=by
  have hc:=abs_cot_pi_le hβ hlo hhi
  have hn2 : ‖(2:ℂ)‖ = (2:ℝ):=by norm_num
  calc
    ‖phaseWeight x‖ ≤ ‖-(1:ℂ)/2‖ + ‖(Real.cot (Real.pi*x):ℂ)*Complex.I/2‖:=
      norm_sub_le _ _
    _ = 1/2 + |Real.cot (Real.pi*x)| / 2:=by
      simp only [norm_div,norm_neg,norm_one,norm_mul,Complex.norm_I,
        Complex.norm_real,Real.norm_eq_abs,hn2,mul_one]
    _ ≤ 1/2+(1/(2*β))/2:=by gcongr
    _ = 1/2+1/(4*β):=by ring
lemma Zcv {x y:ℝ} (hx:0 < x) (hxy:x ≤ y) (hy:y < 1) :
    ‖phaseWeight x - phaseWeight y‖ =
      (Real.cot (Real.pi*x) - Real.cot (Real.pi*y))/2:=by
  have hc:=Zct hx hxy hy
  have heq:phaseWeight x - phaseWeight y =
      (((Real.cot (Real.pi*x) - Real.cot (Real.pi*y))/2:ℝ):ℂ)*(-Complex.I):=by
    unfold phaseWeight
    push_cast
    ring
  rw [heq,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
lemma Zcw (f:ℕ → ℝ) (i:ℕ)
    (hlo:0 < f (i+1) - f i) (hhi:f (i+1) - f i < 1) :
    (phase (f (i+1)) - phase (f i))*phaseWeight (f (i+1) - f i) = phase (f i):=by
  have heq:phase (f (i+1)) = phase (f i)*phase (f (i+1) - f i):=by
    rw [← phase_add]
    congr 1
    ring
  rw [heq]
  calc
    (phase (f i)*phase (f (i+1) - f i) - phase (f i)) *
        phaseWeight (f (i+1) - f i) =
      phase (f i)*((phase (f (i+1) - f i) - 1)*phaseWeight (f (i+1) - f i)):=by ring
    _ = phase (f i):=by rw [Zcu hlo hhi,mul_one]
lemma Zcx (z w:ℕ → ℂ) (N:ℕ)
    (hstep : ∀ i < N,(z (i+1) - z i)*w i = z i) :
    (∑ i ∈ Finset.range N,z i) = z N*w N - z 0*w 0 +
      ∑ i ∈ Finset.range N,z (i+1)*(w i - w (i+1)):=by
  calc
    (∑ i ∈ Finset.range N,z i) =
        ∑ i ∈ Finset.range N,
          ((z (i+1)*w (i+1) - z i*w i)+z (i+1)*(w i - w (i+1))):=by
      apply Finset.sum_congr rfl
      intro i hi
      have h:=hstep i (Finset.mem_range.mp hi)
      linear_combination -h
    _ = _:=by rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => z i*w i)]
theorem Zcy (f:ℕ → ℝ) (N:ℕ) (β:ℝ) (hβ:0 < β)
    (hlo : ∀ i ≤ N,β ≤ f (i+1) - f i)
    (hhi : ∀ i ≤ N,f (i+1) - f i ≤ 1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range N,phase (f i)‖ ≤ 2/β:=by
  let d:ℕ → ℝ:=fun i => f (i+1) - f i
  let w:ℕ → ℂ:=fun i => phaseWeight (d i)
  have hdlo : ∀ i ≤ N,0 < d i:=fun i hi => lt_of_lt_of_le hβ (hlo i hi)
  have hdhi : ∀ i ≤ N,d i < 1:=by intro i hi; have:=hhi i hi; dsimp [d]; linarith
  have htel:=Zcx (fun i => phase (f i)) w N (by
    intro i hi
    exact Zcw f i (hdlo i hi.le) (hdhi i hi.le))
  have hvariation:(∑ i ∈ Finset.range N,‖w i - w (i+1)‖) =
      (Real.cot (Real.pi*d 0) - Real.cot (Real.pi*d N))/2:=by
    calc
      (∑ i ∈ Finset.range N,‖w i - w (i+1)‖) =
          ∑ i ∈ Finset.range N,
            (Real.cot (Real.pi*d i) - Real.cot (Real.pi*d (i+1)))/2:=by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN:i < N:=Finset.mem_range.mp hi
        exact Zcv (hdlo i hiN.le)
          (hmono (show i ≤ N from hiN.le) (show i+1 ≤ N by omega) (by omega)) (hdhi (i+1) (by omega))
      _ = _:=by rw [← Finset.sum_div,Finset.sum_range_sub']
  have hc0:=abs_cot_pi_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hcN:=abs_cot_pi_le hβ (hlo N le_rfl) (hhi N le_rfl)
  have hvbound:(∑ i ∈ Finset.range N,‖w i - w (i+1)‖) ≤ 1/(2*β):=by
    rw [hvariation]
    have h0:=(abs_le.mp hc0).2
    have hN:=(abs_le.mp hcN).1
    change Real.cot (Real.pi*d 0) ≤ _ at h0
    change _ ≤ Real.cot (Real.pi*d N) at hN
    linarith
  have hw0:=Zbf hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hwN:=Zbf hβ (hlo N le_rfl) (hhi N le_rfl)
  have hsum : ‖∑ i ∈ Finset.range N,phase (f (i+1))*(w i - w (i+1))‖ ≤
      ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=by
    calc
      _ ≤ ∑ i ∈ Finset.range N,‖phase (f (i+1))*(w i - w (i+1))‖:=norm_sum_le _ _
      _ = _:=by simp only [norm_mul,phase_norm,one_mul]
  have hβle:β ≤ 1:=by have:=hlo 0 (Nat.zero_le N); have:=hhi 0 (Nat.zero_le N); linarith
  have hinv:1 ≤ 1/β:=(le_div_iff₀ hβ).2 (by simpa using hβle)
  rw [htel]
  calc
    _ ≤ ‖phase (f N)*w N - phase (f 0)*w 0‖ +
        ‖∑ i ∈ Finset.range N,phase (f (i+1))*(w i - w (i+1))‖:=norm_add_le _ _
    _ ≤ (‖phase (f N)*w N‖ + ‖phase (f 0)*w 0‖) +
        ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=add_le_add (norm_sub_le _ _) hsum
    _ = (‖w N‖ + ‖w 0‖) + ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=by
      simp only [norm_mul,phase_norm,one_mul]
    _ ≤ (1/2+1/(4*β))+(1/2+1/(4*β))+1/(2*β):=by
      exact add_le_add (add_le_add hwN hw0) hvbound
    _ = 1+1/β:=by ring
    _ ≤ 1/β+1/β:=by simpa [add_comm] using add_le_add_right hinv (1/β)
    _ = 2/β:=by ring
lemma phase_int (q:ℤ):phase (q:ℝ) = 1:=by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I q using 2
  push_cast
  ring
lemma phase_neg (x:ℝ):phase (-x) = (starRingEnd ℂ) (phase x):=by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring
lemma Zcz (x:ℝ) (q:ℤ) (n:ℕ) :
    phase (x - (q:ℝ)*n) = phase x:=by
  have heq:x - (q:ℝ)*n = x+((-(q*(n:ℤ)):ℤ):ℝ):=by
    push_cast
    ring
  rw [heq,phase_add,phase_int,mul_one]
theorem ZcA (f:ℕ → ℝ) (N:ℕ) (β:ℝ) (q:ℤ)
    (hβ:0 < β)
    (hlo : ∀ i ≤ N,(q:ℝ)+β ≤ f (i+1) - f i)
    (hhi : ∀ i ≤ N,f (i+1) - f i ≤ (q:ℝ)+1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range N,phase (f i)‖ ≤ 2/β:=by
  let g:ℕ → ℝ:=fun i => f i - (q:ℝ)*i
  have hg : ∀ i,g (i+1) - g i = (f (i+1) - f i) - q:=by
    intro i
    dsimp [g]
    push_cast
    ring
  have H:=Zcy g N β hβ
    (by intro i hi; rw [hg]; have:=hlo i hi; linarith)
    (by intro i hi; rw [hg]; have:=hhi i hi; linarith)
    (by
      intro i hi j hj hij
      dsimp only
      rw [hg,hg]
      exact sub_le_sub_right (hmono hi hj hij) _)
  simpa only [g,Zcz] using H
end Problem337.ExponentialSum
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open Classical
namespace Problem337
theorem Zbg (s:Finset ℤ) (f:ℤ → ℝ)
    (lam u v:ℝ) (hlam:0 < lam) (huv:u ≤ v)
    (hsep : ∀ i ∈ s,∀ j ∈ s,i ≤ j → lam*((j:ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s,u ≤ f i ∧ f i ≤ v) :
    (s.card:ℝ) ≤ (v - u)/lam+1:=by
  classical
  by_cases hs:s.Nonempty
  · let a:=s.min' hs
    let b:=s.max' hs
    have ha:a ∈ s:=s.min'_mem hs
    have hb:b ∈ s:=s.max'_mem hs
    have hab:a ≤ b:=s.min'_le b hb
    have hsub:s ⊆ Finset.Icc a b:=by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
    have hcard:(s.card:ℝ) ≤ (b:ℝ) - a+1:=by
      calc
        (s.card:ℝ) ≤ ((Finset.Icc a b).card:ℝ):=by
          exact_mod_cast Finset.card_le_card hsub
        _ = (b:ℝ) - a+1:=by
          have h:=Int.card_Icc_of_le a b (by omega)
          exact_mod_cast (show ((Finset.Icc a b).card:ℤ) = b - a+1 by omega)
    have hg:=hsep a ha b hb hab
    have ha':=(hrange a ha).1
    have hb':=(hrange b hb).2
    have hdiff:(b:ℝ) - a ≤ (v - u)/lam:=by
      apply (le_div_iff₀ hlam).mpr
      nlinarith
    linarith
  · have hempty:s = ∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hempty,Finset.card_empty,Nat.cast_zero]
    positivity
theorem ZcB (s:Finset ℤ) (f:ℤ → ℝ)
    (lam β L U:ℝ) (hlam:0 < lam) (hβ:0 ≤ β) (hLU:L ≤ U)
    (hsep : ∀ i ∈ s,∀ j ∈ s,i ≤ j → lam*((j:ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s,L ≤ f i ∧ f i ≤ U) :
    ((s.filter fun i => ∃ q:ℤ,|f i - q| ≤ β).card:ℝ) ≤
      (U - L+2*β+1)*(2*β/lam+1):=by
  classical
  let centers:Finset ℤ:=Finset.Icc ⌈L - β⌉ ⌊U+β⌋
  let fiber (q:ℤ):Finset ℤ:=s.filter fun i => |f i - q| ≤ β
  have hcover:(s.filter fun i => ∃ q:ℤ,|f i - q| ≤ β) ⊆ centers.biUnion fiber:=by
    intro i hi
    obtain ⟨his,q,hq⟩:=Finset.mem_filter.mp hi
    have hq':=abs_le.mp hq
    have hi':=hrange i his
    apply Finset.mem_biUnion.mpr
    refine ⟨q,?_,Finset.mem_filter.mpr ⟨his,hq⟩⟩
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      linarith
    · apply Int.le_floor.mpr
      linarith
  have hfiber (q:ℤ):((fiber q).card:ℝ) ≤ 2*β/lam+1:=by
    have h:=Zbg (fiber q) f lam ((q:ℝ) - β) ((q:ℝ)+β)
      hlam (by linarith)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (fun i hi => by
        have h:=abs_le.mp (Finset.mem_filter.mp hi).2
        constructor <;> linarith)
    convert h using 1; ring
  have hcenters:(centers.card:ℝ) ≤ U - L+2*β+1:=by
    have h:=Zbg centers (fun q => (q:ℝ)) 1 (L - β) (U+β)
      (by norm_num) (by linarith) (fun i _ j _ _ => by ring_nf; exact le_rfl)
      (fun q hq => by
        have hq':=Finset.mem_Icc.mp hq
        exact ⟨Int.ceil_le.mp hq'.1,Int.le_floor.mp hq'.2⟩)
    convert h using 1; ring
  calc
    ((s.filter fun i => ∃ q:ℤ,|f i - q| ≤ β).card:ℝ) ≤
        ((centers.biUnion fiber).card:ℝ):=by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ q ∈ centers,((fiber q).card:ℝ):=by
      exact_mod_cast (Finset.card_biUnion_le (s:=centers) (t:=fiber))
    _ ≤ ∑ _q ∈ centers,(2*β/lam+1):=
      Finset.sum_le_sum (fun q _ => hfiber q)
    _ = (centers.card:ℝ)*(2*β/lam+1):=by
      simp
      ring
    _ ≤ (U - L+2*β+1)*(2*β/lam+1):=
      mul_le_mul_of_nonneg_right hcenters (by positivity)
end Problem337
end
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337
theorem ZcC {α:Type*} [LinearOrder α]
    (d:ℕ → α) (hd:Monotone d) (N:ℕ) (L R:α) :
    ∃ a b:ℕ,a ≤ b ∧ b ≤ N ∧
      (Finset.range N).filter (fun j => L ≤ d j ∧ d j ≤ R) = Finset.Ico a b:=by
  classical
  let s:=(Finset.range N).filter (fun j => L ≤ d j ∧ d j ≤ R)
  by_cases hs:s.Nonempty
  · let a:=s.min' hs
    let b:=s.max' hs
    have ha:a ∈ s:=Finset.min'_mem _ hs
    have hb:b ∈ s:=Finset.max'_mem _ hs
    have hab:a ≤ b:=Finset.min'_le _ _ hb
    have hbN:b < N:=Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    refine ⟨a,b+1,by omega,by omega,?_⟩
    change s = Finset.Ico a (b+1)
    ext j
    constructor
    · intro hj
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hj,Nat.lt_succ_iff.mpr (Finset.le_max' _ _ hj)⟩
    · intro hj
      rcases Finset.mem_Ico.mp hj with ⟨haj,hjb⟩
      have hjb' : j ≤ b:=Nat.lt_succ_iff.mp hjb
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (lt_of_le_of_lt hjb' hbN),?_⟩
      exact ⟨(Finset.mem_filter.mp ha).2.1.trans (hd haj),
        (hd hjb').trans (Finset.mem_filter.mp hb).2.2⟩
  · refine ⟨0,0,le_rfl,Nat.zero_le _,?_⟩
    simpa only [Finset.Ico_self] using Finset.not_nonempty_iff_eq_empty.mp hs
theorem ZcD {α:Type*} [LinearOrder α]
    (d:ℕ → α) (hd:Monotone d) (N:ℕ) (L R:α)
    (z:ℕ → ℂ) (C:ℝ)
    (hcancel : ∀ a b:ℕ,a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b,L ≤ d j ∧ d j ≤ R) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ (Finset.range N).filter (fun j => L ≤ d j ∧ d j ≤ R),z j‖ ≤ C:=by
  classical
  obtain ⟨a,b,hab,hbN,heq⟩:=ZcC d hd N L R
  rw [heq]
  apply hcancel a b hab hbN
  intro j hj
  rw [← heq] at hj
  exact (Finset.mem_filter.mp hj).2
noncomputable def Zaj (d:ℕ → ℝ) (N:ℕ) (β:ℝ) (k:ℤ):Finset ℕ:=by
  classical
  exact (Finset.range N).filter (fun j => (k:ℝ)+β ≤ d j ∧ d j ≤ (k:ℝ)+1 - β)
lemma ZcE (d:ℕ → ℝ) (N:ℕ)
    (β:ℝ) (hβ:0 < β):Pairwise (fun k l:ℤ =>
      Disjoint (Zaj d N β k) (Zaj d N β l)):=by
  classical
  intro k l hkl
  apply Finset.disjoint_left.mpr
  intro j hjk hjl
  have hk:=(Finset.mem_filter.mp hjk).2
  have hl:=(Finset.mem_filter.mp hjl).2
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hgap:(k:ℝ)+1 ≤ (l:ℝ):=by
      exact_mod_cast (show k+1 ≤ l by omega)
    linarith
  · have hgap:(l:ℝ)+1 ≤ (k:ℝ):=by
      exact_mod_cast (show l+1 ≤ k by omega)
    linarith
theorem ZcF
    (d:ℕ → ℝ) (hd:Monotone d) (N:ℕ) (β:ℝ) (hβ:0 < β)
    (K:Finset ℤ) (z:ℕ → ℂ) (C:ℝ)
    (hz : ∀ j < N,‖z j‖ ≤ 1)
    (hcancel : ∀ k ∈ K,∀ a b:ℕ,a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b,(k:ℝ)+β ≤ d j ∧ d j ≤ (k:ℝ)+1 - β) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N,z j‖ ≤
      ((Finset.range N \ K.biUnion (Zaj d N β)).card:ℝ) +
        (K.card:ℝ)*C:=by
  classical
  let G:=K.biUnion (Zaj d N β)
  have hsub:G ⊆ Finset.range N:=by
    intro j hj
    obtain ⟨k,hk,hjk⟩:=Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hjk).1
  have hdisj:(K:Set ℤ).PairwiseDisjoint (Zaj d N β):=by
    intro k hk l hl hkl
    exact ZcE d N β hβ hkl
  have hgood : ‖∑ j ∈ G,z j‖ ≤ (K.card:ℝ)*C:=by
    change ‖∑ j ∈ K.biUnion (Zaj d N β),z j‖ ≤ _
    rw [Finset.sum_biUnion hdisj]
    calc
      _ ≤ ∑ k ∈ K,‖∑ j ∈ Zaj d N β k,z j‖:=norm_sum_le _ _
      _ ≤ ∑ _k ∈ K,C:=by
        apply Finset.sum_le_sum
        intro k hk
        exact ZcD d hd N ((k:ℝ)+β) ((k:ℝ)+1 - β)
          z C (hcancel k hk)
      _ = _:=by simp
  have hbad : ‖∑ j ∈ Finset.range N \ G,z j‖ ≤ ((Finset.range N \ G).card:ℝ):=by
    calc
      _ ≤ ∑ j ∈ Finset.range N \ G,‖z j‖:=norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N \ G,(1:ℝ):=by
        apply Finset.sum_le_sum
        intro j hj
        exact hz j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
      _ = _:=by simp
  rw [← Finset.sum_sdiff hsub]
  exact (norm_add_le _ _).trans (add_le_add hbad hgood)
theorem ZcG (L U:ℝ) (hLU:L ≤ U) :
    ((Finset.Icc ⌊L⌋ ⌊U⌋).card:ℝ) ≤ U - L+2:=by
  have hfloor : ⌊L⌋ ≤ ⌊U⌋:=Int.floor_le_floor hLU
  have hcardZ:=Int.card_Icc_of_le ⌊L⌋ ⌊U⌋ (show ⌊L⌋ ≤ ⌊U⌋ + 1 by omega)
  have hcard:((Finset.Icc ⌊L⌋ ⌊U⌋).card:ℝ) = (⌊U⌋ : ℝ)+1 - (⌊L⌋ : ℝ):=by
    exact_mod_cast hcardZ
  rw [hcard]
  have hU:=Int.floor_le U
  have hL:=Int.lt_floor_add_one L
  linarith
theorem ZcH (d:ℕ → ℝ) (N:ℕ) (β L U:ℝ)
    (hrange : ∀ j < N,L ≤ d j ∧ d j ≤ U) (j:ℕ)
    (hj:j ∈ Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (Zaj d N β)) :
    ∃ k:ℤ,|d j - (k:ℝ)| < β:=by
  classical
  have hjN:j < N:=Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
  have hnotmem:=(Finset.mem_sdiff.mp hj).2
  let k:ℤ:=⌊d j⌋
  have hk:k ∈ Finset.Icc ⌊L⌋ ⌊U⌋:=
    Finset.mem_Icc.mpr ⟨Int.floor_le_floor (hrange j hjN).1,
      Int.floor_le_floor (hrange j hjN).2⟩
  have hnot : ¬((k:ℝ)+β ≤ d j ∧ d j ≤ (k:ℝ)+1 - β):=by
    intro hgood
    apply hnotmem
    exact Finset.mem_biUnion.mpr ⟨k,hk,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN,hgood⟩⟩
  have hklo:(k:ℝ) ≤ d j:=Int.floor_le _
  have hkhi:d j < (k:ℝ)+1:=Int.lt_floor_add_one _
  by_cases hleft:d j - (k:ℝ) < β
  · refine ⟨k,?_⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hklo)]
  · have hleft' : β ≤ d j - (k:ℝ):=le_of_not_gt hleft
    have hright:(k:ℝ)+1 - β < d j:=by
      apply lt_of_not_ge
      intro hupper
      exact hnot ⟨by linarith,hupper⟩
    refine ⟨k+1,?_⟩
    simp only [Int.cast_add,Int.cast_one]
    rw [abs_of_nonpos (by linarith:d j - ((k:ℝ)+1) ≤ 0)]
    linarith
noncomputable def Zak (d:ℕ → ℝ) (N:ℕ) (β:ℝ):Finset ℕ:=by
  classical
  exact (Finset.range N).filter (fun j => ∃ k:ℤ,|d j - (k:ℝ)| < β)
theorem ZcI
    (d:ℕ → ℝ) (hd:Monotone d) (N:ℕ) (β L U:ℝ) (hβ:0 < β)
    (hLU:L ≤ U) (hrange : ∀ j < N,L ≤ d j ∧ d j ≤ U)
    (z:ℕ → ℂ) (B C:ℝ) (hC:0 ≤ C)
    (hz : ∀ j < N,‖z j‖ ≤ 1)
    (hbad:((Zak d N β).card:ℝ) ≤ B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋,∀ a b:ℕ,a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b,(k:ℝ)+β ≤ d j ∧ d j ≤ (k:ℝ)+1 - β) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N,z j‖ ≤ B+(U - L+2)*C:=by
  classical
  have hsub:Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (Zaj d N β) ⊆
      (Finset.range N).filter (fun j => ∃ k:ℤ,|d j - (k:ℝ)| < β):=by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,
      ZcH d N β L U hrange j hj⟩
  have hcard:((Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (Zaj d N β)).card:ℝ) ≤
      ((Zak d N β).card:ℝ):=by
    exact_mod_cast Finset.card_le_card hsub
  have hbad':=hcard.trans hbad
  have hmain:=ZcF d hd N β hβ
    (Finset.Icc ⌊L⌋ ⌊U⌋) z C hz hcancel
  exact hmain.trans (add_le_add hbad' (mul_le_mul_of_nonneg_right (ZcG L U hLU) hC))
theorem ZcJ
    (d:ℕ → ℝ) (N:ℕ) (hd:MonotoneOn d (Set.Iio N))
    (β L U:ℝ) (hβ:0 < β) (hLU:L ≤ U)
    (hrange : ∀ j < N,L ≤ d j ∧ d j ≤ U)
    (z:ℕ → ℂ) (B C:ℝ) (hC:0 ≤ C)
    (hz : ∀ j < N,‖z j‖ ≤ 1)
    (hbad:((Zak d N β).card:ℝ) ≤ B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋,∀ a b:ℕ,a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b,(k:ℝ)+β ≤ d j ∧ d j ≤ (k:ℝ)+1 - β) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N,z j‖ ≤ B+(U - L+2)*C:=by
  classical
  let e:ℕ → ℝ:=fun j => d (min j (N - 1))
  have heq (j:ℕ) (hj:j < N):e j = d j:=by
    dsimp [e]
    rw [min_eq_left (by omega)]
  have hem:Monotone e:=by
    intro i j hij
    by_cases hN:N = 0
    · simp [e,hN]
    · apply hd
      · change min i (N - 1) < N
        have:=min_le_right i (N - 1)
        omega
      · change min j (N - 1) < N
        have:=min_le_right j (N - 1)
        omega
      · exact min_le_min_right _ hij
  have hindices:Zak e N β = Zak d N β:=by
    ext j
    by_cases hj:j < N
    · simp only [Zak,Finset.mem_filter,Finset.mem_range,hj,true_and,heq j hj]
    · simp only [Zak,Finset.mem_filter,Finset.mem_range,hj,false_and]
  apply ZcI e hem N β L U hβ hLU
    (fun j hj => by simpa only [heq j hj] using hrange j hj) z B C hC hz
  · simpa only [hindices] using hbad
  · intro k hk a b hab hbN hstrip
    apply hcancel k hk a b hab hbN
    intro j hj
    have hjN:j < N:=lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbN
    simpa only [heq j hjN] using hstrip j hj
end Problem337
end OAI

namespace OAI
namespace Problem337
theorem ZcK (A T lam:ℝ)
    (hA:0 ≤ A) (hT:0 ≤ T) (hlam:0 < lam) (hlamone:lam ≤ 1) :
    (A*lam*T+2*Real.sqrt lam+1)*(2*Real.sqrt lam/lam+1) +
      (A*lam*T+2)*(2/Real.sqrt lam+1) ≤
        6*A*T*Real.sqrt lam+6/Real.sqrt lam+9:=by
  have hs:0 < Real.sqrt lam:=Real.sqrt_pos.mpr hlam
  have hsq:(Real.sqrt lam)^2 = lam:=Real.sq_sqrt hlam.le
  have hsone:Real.sqrt lam ≤ 1:=by
    nlinarith
  have hlams:lam ≤ Real.sqrt lam:=by nlinarith
  have hat:0 ≤ A*T:=mul_nonneg hA hT
  have hprod:A*T*lam ≤ A*T*Real.sqrt lam:=mul_le_mul_of_nonneg_left hlams hat
  have hratio:Real.sqrt lam/lam = 1/Real.sqrt lam:=by
    apply (div_eq_div_iff hlam.ne' hs.ne').mpr
    nlinarith
  rw [mul_div_assoc,hratio]
  have heq :
      (A*lam*T+2*Real.sqrt lam+1)*(2*(1/Real.sqrt lam)+1) +
        (A*lam*T+2)*(2/Real.sqrt lam+1) =
      4*A*T*Real.sqrt lam+2*A*T*lam +
        2*Real.sqrt lam+6/Real.sqrt lam+7:=by
    field_simp
    nlinarith [mul_nonneg hat (sq_nonneg (Real.sqrt lam))]
  convert heq.le.trans (show 4*A*T*Real.sqrt lam+2*A*T*lam +
      2*Real.sqrt lam+6/Real.sqrt lam+7 ≤
      6*A*T*Real.sqrt lam+6/Real.sqrt lam+9 by nlinarith) using 1
end Problem337
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337
theorem ZcL (d:ℕ → ℝ) (N:ℕ)
    (lam β L U:ℝ) (hlam:0 < lam) (hβ:0 ≤ β) (hLU:L ≤ U)
    (hsep : ∀ i < N,∀ j < N,i ≤ j → lam*((j:ℝ) - i) ≤ d j - d i)
    (hrange : ∀ i < N,L ≤ d i ∧ d i ≤ U) :
    ((Zak d N β).card:ℝ) ≤
      (U - L+2*β+1)*(2*β/lam+1):=by
  classical
  have h:=ZcB ((Finset.range N).image Int.ofNat)
    (fun i:ℤ => d i.toNat) lam β L U hlam hβ hLU
    (by
      intro i hi j hj hij
      rcases Finset.mem_image.mp hi with ⟨ii,hii,rfl⟩
      rcases Finset.mem_image.mp hj with ⟨jj,hjj,rfl⟩
      simpa only [Int.ofNat_eq_natCast,Int.toNat_natCast,Int.cast_natCast] using
        hsep ii (Finset.mem_range.mp hii) jj (Finset.mem_range.mp hjj)
          (Int.ofNat_le.mp (by simpa only [Int.ofNat_eq_natCast] using hij)))
    (by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨ii,hii,rfl⟩
      exact hrange ii (Finset.mem_range.mp hii))
  simp only [Finset.filter_image,Int.ofNat_eq_natCast,Int.toNat_natCast] at h
  rw [Finset.card_image_of_injective _ Int.ofNat_injective] at h
  have hsub:Zak d N β ⊆
      (Finset.range N).filter (fun i => ∃ q:ℤ,|d i - (q:ℝ)| ≤ β):=by
    intro i hi
    obtain ⟨hiN,q,hq⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiN,q,hq.le⟩
  exact (show ((Zak d N β).card:ℝ) ≤
      (((Finset.range N).filter (fun i => ∃ q:ℤ,|d i - (q:ℝ)| ≤ β)).card:ℝ) by
    exact_mod_cast Finset.card_le_card hsub).trans h
namespace ExponentialSum
theorem ZcM (f:ℕ → ℝ) (a b:ℕ) (β:ℝ) (q:ℤ)
    (hab:a ≤ b) (hβ:0 < β)
    (hlo : ∀ j ∈ Finset.Ico a b,(q:ℝ)+β ≤ f (j+1) - f j)
    (hhi : ∀ j ∈ Finset.Ico a b,f (j+1) - f j ≤ (q:ℝ)+1 - β)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio b)) :
    ‖∑ j ∈ Finset.Ico a b,phase (f j)‖ ≤ 2/β+1:=by
  by_cases heq:a = b
  · subst b
    simp only [Finset.Ico_self,Finset.sum_empty,norm_zero]
    positivity
  have hab' : a < b:=lt_of_le_of_ne hab heq
  let n:=b - a - 1
  have hn:n+1 = b - a:=by dsimp [n]; omega
  let g:ℕ → ℝ:=fun i => f (a+i)
  have hinc (i:ℕ):g (i+1) - g i = f (a+i+1) - f (a+i):=by
    simp only [g,Nat.add_assoc]
  have hbound:=ZcA g n β q hβ
    (by
      intro i hi
      rw [hinc]
      apply hlo
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    (by
      intro i hi
      rw [hinc]
      apply hhi
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    (by
      intro i hi j hj hij
      change g (i+1) - g i ≤ g (j+1) - g j
      rw [hinc,hinc]
      have hi' : i ≤ n:=hi
      have hj' : j ≤ n:=hj
      exact hmono (by change a+i < b; omega) (by change a+j < b; omega) (Nat.add_le_add_left hij a))
  rw [Finset.sum_Ico_eq_sum_range,← hn,Finset.sum_range_succ]
  exact (norm_add_le _ _).trans (add_le_add hbound (le_of_eq (phase_norm _)))
theorem ZcN (f:ℕ → ℝ) (N:ℕ)
    (lam β L U:ℝ) (hlam:0 < lam) (hβ:0 < β) (hLU:L ≤ U)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N))
    (hsep : ∀ i < N,∀ j < N,i ≤ j →
      lam*((j:ℝ) - i) ≤ (f (j+1) - f j) - (f (i+1) - f i))
    (hrange : ∀ j < N,L ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ U) :
    ‖∑ j ∈ Finset.range N,phase (f j)‖ ≤
      (U - L+2*β+1)*(2*β/lam+1)+(U - L+2)*(2/β+1):=by
  apply ZcJ (fun j => f (j+1) - f j) N hmono β L U hβ hLU hrange
    (fun j => phase (f j)) _ (2/β+1) (by positivity)
  · intro j hj
    exact le_of_eq (phase_norm _)
  · exact ZcL _ N lam β L U hlam hβ.le hLU hsep hrange
  · intro q hq a b hab hbN hstrip
    exact ZcM f a b β q hab hβ
      (fun j hj => (hstrip j hj).1) (fun j hj => (hstrip j hj).2)
      (by
        intro i hi j hj hij
        exact hmono (lt_of_lt_of_le hi hbN) (lt_of_lt_of_le hj hbN) hij)
theorem ZcO (f:ℕ → ℝ) (N:ℕ)
    (lam A L:ℝ) (hlam:0 < lam) (hlam1:lam ≤ 1) (hA:0 ≤ A)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N))
    (hsep : ∀ i < N,∀ j < N,i ≤ j →
      lam*((j:ℝ) - i) ≤ (f (j+1) - f j) - (f (i+1) - f i))
    (hrange : ∀ j < N,L ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ L+A*lam*N) :
    ‖∑ j ∈ Finset.range N,phase (f j)‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  have h:=ZcN f N lam (Real.sqrt lam) L (L+A*lam*N)
    hlam (Real.sqrt_pos.mpr hlam) (le_add_of_nonneg_right (by positivity)) hmono hsep hrange
  have hb:=ZcK A (N:ℝ) lam hA (Nat.cast_nonneg _) hlam hlam1
  exact h.trans (by simpa only [add_sub_cancel_left] using hb)
end ExponentialSum
end Problem337
end OAI

namespace OAI
open Set
namespace Problem337
theorem ZcP (f f' f'' : ℝ → ℝ) (x h:ℝ) (hh:0 < h)
    (hf : ∀ y ∈ Icc x (x+2*h),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x+2*h),HasDerivAt f' (f'' y) y) :
    ∃ c ∈ Ioo x (x+2*h),
      f (x+2*h) - 2*f (x+h)+f x = h^2*f'' c:=by
  let g:ℝ → ℝ:=fun y => f (y+h) - f y
  let g' : ℝ → ℝ:=fun y => f' (y+h) - f' y
  have hg : ∀ y ∈ Icc x (x+h),HasDerivAt g (g' y) y:=by
    intro y hy
    have hy1:y ∈ Icc x (x+2*h):=⟨hy.1,by linarith [hy.2]⟩
    have hy2:y+h ∈ Icc x (x+2*h):=⟨by linarith [hy.1],by linarith [hy.2]⟩
    have htrans:=(hf (y+h) hy2).comp_add_const y h
    exact htrans.fun_sub (hf y hy1)
  obtain ⟨c,hc,heq⟩:=exists_hasDerivAt_eq_slope g g' (by linarith:x < x+h)
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => hg y ⟨hy.1.le,hy.2.le⟩)
  have hinterval:Icc c (c+h) ⊆ Icc x (x+2*h):=by
    intro y hy
    constructor <;> linarith [hc.1,hc.2,hy.1,hy.2]
  obtain ⟨d,hd,hdeq⟩:=exists_hasDerivAt_eq_slope f' f'' (by linarith:c < c+h)
    (fun y hy => (hf' y (hinterval hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf' y (hinterval ⟨hy.1.le,hy.2.le⟩))
  refine ⟨d,⟨by linarith [hc.1,hd.1],by linarith [hc.2,hd.2]⟩,?_⟩
  have heq' : g (x+h) - g x = h*g' c:=by
    have:x+h - x = h:=by ring
    rw [this] at heq
    exact (eq_div_iff (ne_of_gt hh)).mp heq |> (fun H => by nlinarith [H])
  have hdeq' : f' (c+h) - f' c = h*f'' d:=by
    have:c+h - c = h:=by ring
    rw [this] at hdeq
    have:=(eq_div_iff (ne_of_gt hh)).mp hdeq
    nlinarith
  dsimp [g,g'] at heq'
  have hx:x+h+h = x+2*h:=by ring
  rw [hx,hdeq'] at heq'
  nlinarith
theorem ZcQ (f f' f'' : ℝ → ℝ) (x h L U:ℝ) (hh:0 < h)
    (hf : ∀ y ∈ Icc x (x+2*h),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x+2*h),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc x (x+2*h),L ≤ f'' y ∧ f'' y ≤ U) :
    h^2*L ≤ f (x+2*h) - 2*f (x+h)+f x ∧
      f (x+2*h) - 2*f (x+h)+f x ≤ h^2*U:=by
  obtain ⟨c,hc,heq⟩:=ZcP f f' f'' x h hh hf hf'
  rw [heq]
  have hb:=hbound c ⟨hc.1.le,hc.2.le⟩
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (sq_nonneg h),
    mul_le_mul_of_nonneg_left hb.2 (sq_nonneg h)⟩
theorem ZcR (d:ℕ → ℝ) (a b:ℕ) (L U:ℝ)
    (hab:a ≤ b)
    (hstep : ∀ j ∈ Finset.Ico a b,L ≤ d (j+1) - d j ∧ d (j+1) - d j ≤ U) :
    L*((b:ℝ) - a) ≤ d b - d a ∧ d b - d a ≤ U*((b:ℝ) - a):=by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hprev : ∀ j ∈ Finset.Ico a b,L ≤ d (j+1) - d j ∧ d (j+1) - d j ≤ U:=by
      intro j hj
      exact hstep j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self b)⟩)
    have hlast:=hstep b (Finset.mem_Ico.mpr ⟨hab,by omega⟩)
    have hprior:=ih hprev
    push_cast
    constructor <;> nlinarith [hprior.1,hprior.2,hlast.1,hlast.2]
theorem ZcS (f f' f'' : ℝ → ℝ) (a b:ℕ) (L U:ℝ)
    (hab:a ≤ b)
    (hf : ∀ y ∈ Icc (a:ℝ) ((b:ℝ)+1),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a:ℝ) ((b:ℝ)+1),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a:ℝ) ((b:ℝ)+1),L ≤ f'' y ∧ f'' y ≤ U) :
    L*((b:ℝ) - a) ≤
        (f ((b:ℝ)+1) - f b) - (f ((a:ℝ)+1) - f a) ∧
      (f ((b:ℝ)+1) - f b) - (f ((a:ℝ)+1) - f a) ≤ U*((b:ℝ) - a):=by
  apply ZcR (fun n => f ((n:ℝ)+1) - f n) a b L U hab
  intro n hn
  have hna:(a:ℝ) ≤ n:=by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hnb:(n:ℝ)+1 ≤ b:=by exact_mod_cast (Finset.mem_Ico.mp hn).2
  have hsub:Icc (n:ℝ) ((n:ℝ)+2*1) ⊆ Icc (a:ℝ) ((b:ℝ)+1):=by
    intro y hy
    constructor <;> linarith [hy.1,hy.2]
  have hh:=ZcQ f f' f'' (n:ℝ) 1 L U (by norm_num)
    (fun y hy => hf y (hsub hy)) (fun y hy => hf' y (hsub hy))
    (fun y hy => hbound y (hsub hy))
  norm_num only [one_pow,one_mul,mul_one] at hh
  push_cast
  have heq:(n:ℝ)+1+1 = (n:ℝ)+2:=by ring
  rw [heq]
  constructor <;> linarith [hh.1,hh.2]
theorem ZcT (f' f'' : ℝ → ℝ) (s:Set ℝ)
    (hs:Convex ℝ s) (L U:ℝ) (hL:0 < L)
    (hf' : ∀ x ∈ s,HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ s,L ≤ |f'' x| ∧ |f'' x| ≤ U) :
    (∀ x ∈ s,L ≤ f'' x ∧ f'' x ≤ U) ∨
      (∀ x ∈ s,-U ≤ f'' x ∧ f'' x ≤ -L):=by
  have hn : ∀ x ∈ s,f'' x ≠ 0:=by
    intro x hx heq
    have:=(hbound x hx).1
    rw [heq,abs_zero] at this
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs
      (fun x hx => (hf' x hx).hasDerivWithinAt) hn with hneg | hpos
  · right
    intro x hx
    have hb:=hbound x hx
    rw [abs_of_neg (hneg x hx)] at hb
    constructor <;> linarith [hb.1,hb.2]
  · left
    intro x hx
    simpa only [abs_of_pos (hpos x hx)] using hbound x hx
end Problem337
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337
def Zal (f:ℕ → ℝ) (N n:ℕ):ℝ:=
  f 0 + ∑ j ∈ Finset.range n,
    (f (min j (N - 1)+1) - f (min j (N - 1)))
theorem ZaC (f:ℕ → ℝ) (N n:ℕ) :
    Zal f N (n+1) - Zal f N n =
      f (min n (N - 1)+1) - f (min n (N - 1)):=by
  simp only [Zal,Finset.sum_range_succ]
  ring
theorem ZcU (f:ℕ → ℝ) (N:ℕ) :
    ∀ n:ℕ,n ≤ N → Zal f N n = f n:=by
  intro n
  induction n with
  | zero => simp [Zal]
  | succ n ih =>
    intro hn
    have hprev:=ih (by omega)
    have hmin:min n (N - 1) = n:=Nat.min_eq_left (by omega)
    have hinc:=ZaC f N n
    rw [hmin] at hinc
    linarith
theorem ZcV (f:ℕ → ℝ) (N:ℕ) (hN:0 < N)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N)) :
    Monotone (fun j => Zal f N (j+1) - Zal f N j):=by
  intro i j hij
  dsimp only
  rw [ZaC,ZaC]
  apply hmono
  · change min i (N - 1) < N
    omega
  · change min j (N - 1) < N
    omega
  · omega
theorem ZcW (f:ℕ → ℝ) (N j:ℕ) (hj:j < N) :
    Zal f N (j+1) - Zal f N j = f (j+1) - f j:=by
  rw [ZaC,Nat.min_eq_left (by omega:j ≤ N - 1)]
theorem ZcX (f:ℕ → ℝ) (N:ℕ) (hN:0 < N)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N)) :
    ∃ g:ℕ → ℝ,(∀ j,j ≤ N → g j = f j) ∧
      Monotone (fun j => g (j+1) - g j) ∧
      (∀ j,j < N → g (j+1) - g j = f (j+1) - f j):=by
  exact ⟨Zal f N,ZcU f N,
    ZcV f N hN hmono,
    ZcW f N⟩
end Problem337
end
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337.ExponentialSum
theorem ZcY (f:ℕ → ℝ) (N:ℕ)
    (lam A L:ℝ) (hlam:0 < lam) (hlam1:lam ≤ 1) (hA:0 ≤ A)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N))
    (hsep : ∀ i < N,∀ j < N,i ≤ j →
      lam*((j:ℝ) - i) ≤ (f (j+1) - f j) - (f (i+1) - f i))
    (hrange : ∀ j < N,L ≤ f (j+1) - f j ∧
      f (j+1) - f j ≤ L+A*lam*N) :
    ‖∑ j ∈ Finset.range N,phase (f j)‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  by_cases hN:N = 0
  · subst N
    simp only [Finset.range_zero,Finset.sum_empty,norm_zero,Nat.cast_zero,mul_zero,
      zero_mul,zero_add]
    positivity
  obtain ⟨g,hgf,hgm,hgd⟩:=ZcX f N
    (Nat.pos_of_ne_zero hN) hmono
  have h:=ZcO g N lam A L hlam hlam1 hA (hgm.monotoneOn _)
    (by
      intro i hi j hj hij
      rw [hgd i hi,hgd j hj]
      exact hsep i hi j hj hij)
    (by
      intro j hj
      rw [hgd j hj]
      exact hrange j hj)
  have heq:(∑ j ∈ Finset.range N,phase (g j)) =
      ∑ j ∈ Finset.range N,phase (f j):=by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hgf j (Finset.mem_range.mp hj).le]
  rwa [heq] at h
theorem ZcZ (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N i j:ℕ) (L U:ℝ) (_hi:i < N) (hj:j < N) (hij:i ≤ j)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),L ≤ f'' y ∧ f'' y ≤ U) :
    L*((j:ℝ) - i) ≤
        (f (((j+1:ℕ):ℝ)+x) - f ((j:ℝ)+x)) -
        (f (((i+1:ℕ):ℝ)+x) - f ((i:ℝ)+x)) ∧
      (f (((j+1:ℕ):ℝ)+x) - f ((j:ℝ)+x)) -
        (f (((i+1:ℕ):ℝ)+x) - f ((i:ℝ)+x)) ≤ U*((j:ℝ) - i):=by
  have hsupport (y:ℝ) (hy:y ∈ Set.Icc (i:ℝ) ((j:ℝ)+1)) :
      y+x ∈ Set.Icc x (x+N):=by
    have hi0:(0:ℝ) ≤ i:=Nat.cast_nonneg i
    have hjN:(j:ℝ)+1 ≤ N:=by exact_mod_cast hj
    constructor <;> linarith [hy.1,hy.2]
  have h:=ZcS
    (fun y => f (y+x)) (fun y => f' (y+x)) (fun y => f'' (y+x))
    i j L U hij
    (fun y hy => (hf (y+x) (hsupport y hy)).comp_add_const y x)
    (fun y hy => (hf' (y+x) (hsupport y hy)).comp_add_const y x)
    (fun y hy => hbound (y+x) (hsupport y hy))
  simpa only [Nat.cast_add,Nat.cast_one] using h
theorem Zbh (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N:ℕ) (lam A:ℝ)
    (hlam:0 < lam) (hlam1:lam ≤ 1) (hA:0 ≤ A)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),lam ≤ f'' y ∧ f'' y ≤ A*lam) :
    ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  by_cases hN:N = 0
  · subst N
    simp only [Finset.range_zero,Finset.sum_empty,norm_zero,Nat.cast_zero,mul_zero,
      zero_mul,zero_add]
    positivity
  have hNpos:0 < N:=Nat.pos_of_ne_zero hN
  let g:ℕ → ℝ:=fun j => f ((j:ℝ)+x)
  have hb (i:ℕ) (hi:i < N) (j:ℕ) (hj:j < N) (hij:i ≤ j):=
    ZcZ f f' f'' x N i j lam (A*lam)
      hi hj hij hf hf' hbound
  apply ZcY g N lam A (g 1 - g 0)
    hlam hlam1 hA
  · intro i hi j hj hij
    have hh:=(hb i hi j hj hij).1
    have hd:(0:ℝ) ≤ (j:ℝ) - i:=sub_nonneg.mpr (by exact_mod_cast hij)
    have hp:0 ≤ lam*((j:ℝ) - i):=mul_nonneg hlam.le hd
    dsimp [g]
    linarith
  · intro i hi j hj hij
    exact (hb i hi j hj hij).1
  · intro j hj
    have hh:=hb 0 hNpos j hj (Nat.zero_le j)
    have hjN:(j:ℝ) ≤ N:=by exact_mod_cast hj.le
    have hp:0 ≤ A*lam:=mul_nonneg hA hlam.le
    have ht:=mul_le_mul_of_nonneg_left hjN hp
    have hj0:=Nat.cast_nonneg (α:=ℝ) j
    have hl:=mul_nonneg hlam.le hj0
    dsimp [g]
    norm_num only [Nat.cast_zero,Nat.cast_one,zero_add] at hh ⊢
    constructor <;> linarith [hh.1,hh.2]
theorem Zda (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N:ℕ) (lam A:ℝ)
    (hlam:0 < lam) (hlam1:lam ≤ 1) (hA:0 ≤ A)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),lam ≤ |f'' y| ∧ |f'' y| ≤ A*lam) :
    ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  rcases ZcT f' f'' _ (convex_Icc _ _) lam (A*lam)
      hlam hf' hbound with hpos | hneg
  · exact Zbh f f' f'' x N lam A
      hlam hlam1 hA hf hf' hpos
  · have h:=Zbh
      (fun y => -f y) (fun y => -f' y) (fun y => -f'' y) x N lam A
      hlam hlam1 hA
      (fun y hy => (hf y hy).neg) (fun y hy => (hf' y hy).neg)
      (by
        intro y hy
        have hh:=hneg y hy
        constructor <;> linarith [hh.1,hh.2])
    simpa only [phase_neg,← map_sum,Complex.norm_conj] using h
theorem Zdb (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N:ℕ) (lam A:ℝ) (hlam:0 < lam) (hA:0 ≤ A)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),lam ≤ |f'' y| ∧ |f'' y| ≤ A*lam) :
    ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤
      (6*A+15)*((N:ℝ)*Real.sqrt lam+1/Real.sqrt lam):=by
  have hs:0 < Real.sqrt lam:=Real.sqrt_pos.mpr hlam
  have hNs:0 ≤ (N:ℝ)*Real.sqrt lam:=mul_nonneg (Nat.cast_nonneg _) hs.le
  have hinv:0 ≤ 1/Real.sqrt lam:=by positivity
  by_cases hl1:lam ≤ 1
  · have h:=Zda f f' f'' x N lam A hlam hl1 hA hf hf' hbound
    have hs1:Real.sqrt lam ≤ 1:=by nlinarith [Real.sq_sqrt hlam.le]
    have hi1:1 ≤ 1/Real.sqrt lam:=(le_div_iff₀ hs).2 (by simpa using hs1)
    have ha:=mul_nonneg hA hinv
    apply h.trans
    have heq:6*A*N*Real.sqrt lam = 6*A*((N:ℝ)*Real.sqrt lam):=by ring
    rw [heq]
    simp only [div_eq_mul_inv,one_mul] at hi1 ha ⊢
    nlinarith
  · have hs1:1 ≤ Real.sqrt lam:=by nlinarith [Real.sq_sqrt hlam.le]
    have hnorm : ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤ (N:ℝ):=by
      calc
        _ ≤ ∑ j ∈ Finset.range N,‖phase (f ((j:ℝ)+x))‖:=norm_sum_le _ _
        _ = (N:ℝ):=by simp only [phase_norm,Finset.sum_const,Finset.card_range,
                            nsmul_eq_mul,mul_one]
    apply hnorm.trans
    have hN:=mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg N:(0:ℝ) ≤ N)
    have ha:=mul_nonneg hA (add_nonneg hNs hinv)
    nlinarith
end Problem337.ExponentialSum
end OAI

namespace OAI
namespace JointDickman
open Set Problem337
open scoped ContDiff
theorem Zdc (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) (a Z U x:ℝ) (N:ℕ)
    (hZ:Z ≠ 0) (hU:0 < U) (hx:U ≤ x)
    (hend:x+(N:ℝ)+hs.sum ≤ 4*U) :
    let lam:ℝ:=hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2)
    ‖∑ j ∈ Finset.range N,ExponentialSum.phase
      (Zaa hs (fun y => a*y+Z*Real.log y) ((j:ℝ)+x))‖ ≤
      (6*(4:ℝ)^(hs.length+2)+15)*((N:ℝ)*Real.sqrt lam+1/Real.sqrt lam):=by
  let g:ℝ → ℝ:=Zaa hs (fun y => a*y+Z*Real.log y)
  let lam:ℝ:=hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2)
  have hlam:0 < lam:=by
    dsimp [lam]
    exact div_pos (mul_pos (mul_pos (List.prod_pos hhs)
      (by exact_mod_cast Nat.factorial_pos _)) (abs_pos.mpr hZ)) (by positivity)
  have hg:ContDiffOn ℝ ∞ g (Ioi 0):=
    ZaJ hs (fun h hh => (hhs h hh).le)
      (Zbe a Z)
  have hg' : ContDiffOn ℝ ∞ (deriv g) (Ioi 0):=
    hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hy0 (y:ℝ) (hy:y ∈ Icc x (x+N)):0 < y:=hU.trans_le (hx.trans hy.1)
  have hf (y:ℝ) (hy:y ∈ Icc x (x+N)):HasDerivAt g (deriv g y) y:=
    ((hg.contDiffAt (isOpen_Ioi.mem_nhds (hy0 y hy))).differentiableAt (by simp)).hasDerivAt
  have hf' (y:ℝ) (hy:y ∈ Icc x (x+N)) :
      HasDerivAt (deriv g) (iteratedDeriv 2 g y) y:=by
    simpa only [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using
      ((hg'.contDiffAt (isOpen_Ioi.mem_nhds (hy0 y hy))).differentiableAt (by simp)).hasDerivAt
  have hb (y:ℝ) (hy:y ∈ Icc x (x+N)) :
      lam ≤ |iteratedDeriv 2 g y| ∧
      |iteratedDeriv 2 g y| ≤ (4:ℝ)^(hs.length+2)*lam:=by
    have hh:=Zcs hs hhs a Z (V:=4*U) hU
      (hx.trans hy.1) (by linarith [hy.2])
    refine ⟨hh.1,hh.2.trans_eq ?_⟩
    dsimp [lam]
    rw [mul_pow]
    field_simp
  exact ExponentialSum.Zdb g (deriv g) (iteratedDeriv 2 g)
    x N lam ((4:ℝ)^(hs.length+2)) hlam (by positivity) hf hf' hb
end JointDickman
end OAI

namespace OAI
open scoped BigOperators
open Complex ComplexConjugate
namespace Problem337
lemma re_finset_sum {α:Type*} (s:Finset α) (f:α → ℂ) :
    (∑ a ∈ s,f a).re = ∑ a ∈ s,(f a).re:=
  map_sum Complex.reAddGroupHom f s
theorem Zdd {α β:Type*}
    (U:Finset α) (T:Finset β) (z:α → β → ℂ) :
    (∑ u ∈ U,‖∑ t ∈ T,z u t‖ ^ 2) =
      ∑ t ∈ T,∑ s ∈ T,(∑ u ∈ U,z u t*conj (z u s)).re:=by
  have hpoint (u:α) : ‖∑ t ∈ T,z u t‖ ^ 2 =
      ∑ t ∈ T,∑ s ∈ T,(z u t*conj (z u s)).re:=by
    calc
      ‖∑ t ∈ T,z u t‖ ^ 2 =
          ((∑ t ∈ T,z u t)*conj (∑ t ∈ T,z u t)).re:=by
            rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
      _ = _:=by
        simp only [map_sum,Finset.sum_mul,Finset.mul_sum,re_finset_sum]
        rw [Finset.sum_comm]
  simp_rw [hpoint,re_finset_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_comm]
end Problem337
end OAI

namespace OAI
open scoped BigOperators
open ComplexConjugate
namespace Problem337
theorem Zde {α:Type*}
    (U:Finset α) (f:α → ℂ) :
    ‖∑ u ∈ U,f u‖ ^ 2 ≤ (U.card:ℝ) * ∑ u ∈ U,‖f u‖ ^ 2:=by
  have hn:=norm_sum_le U f
  have hs:=Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun u => ‖f u‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
theorem Zdf {α β:Type*}
    (U:Finset α) (T:Finset β) (z:α → β → ℂ)
    (S:ℂ) (D E:ℝ)
    (hcol : ∀ t ∈ T,∑ u ∈ U,z u t = S)
    (hdiag : ∀ t ∈ T,∑ u ∈ U,‖z u t‖ ^ 2 ≤ D)
    (hcorr : ∀ t ∈ T,∀ s ∈ T,t ≠ s →
      ‖∑ u ∈ U,z u t*conj (z u s)‖ ≤ E) :
    (T.card:ℝ)^2 * ‖S‖ ^ 2 ≤
      (U.card:ℝ)*((T.card:ℝ)*D +
        (T.card:ℝ)*(T.card - 1:ℝ)*E):=by
  classical
  have havg:(∑ u ∈ U,∑ t ∈ T,z u t) = (T.card:ℂ)*S:=by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_congr rfl hcol]
    simp
  have hcs:=Zde U (fun u => ∑ t ∈ T,z u t)
  rw [havg,norm_mul,Complex.norm_natCast,mul_pow] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Zdd]
  have hentry (t:β) (ht:t ∈ T) (s:β) (hs:s ∈ T) :
      (∑ u ∈ U,z u t*conj (z u s)).re ≤
        E+if t = s then D - E else 0:=by
    by_cases heq:t = s
    · subst s
      simp only [re_finset_sum,Complex.mul_conj,Complex.ofReal_re,
        Complex.normSq_eq_norm_sq,ite_true,add_sub_cancel]
      exact hdiag t ht
    · simpa [heq] using (Complex.re_le_norm _).trans (hcorr t ht s hs heq)
  calc
    (∑ t ∈ T,∑ s ∈ T,(∑ u ∈ U,z u t*conj (z u s)).re) ≤
        ∑ t ∈ T,∑ s ∈ T,(E+if t = s then D - E else 0):=by
      exact Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun s hs => hentry t ht s hs))
    _ = (T.card:ℝ)*D+(T.card:ℝ)*(T.card - 1:ℝ)*E:=by
      have hrow (t:β) (ht:t ∈ T) :
          (∑ s ∈ T,(E+if t = s then D - E else 0)) =
            (T.card:ℝ)*E+D - E:=by
        simp [Finset.sum_add_distrib,ht]
        ring
      simp_rw [Finset.sum_congr rfl hrow]
      simp only [Finset.sum_const,nsmul_eq_mul]
      ring
theorem ZaK {M:Type*} [AddCommMonoid M]
    (a:ℤ → M) (N H:ℕ) (t:ℤ) (ht0:0 ≤ t) (htH:t ≤ H)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0) :
    (∑ n ∈ Finset.Icc (1 - (H:ℤ)) N,a (n+t)) =
      ∑ n ∈ Finset.Icc (1:ℤ) N,a n:=by
  classical
  apply Finset.sum_bij_ne_zero (fun n _ _ => n+t)
  · intro n hn hne
    by_contra hout
    exact hne (hsupport (n+t) hout)
  · intro n hn hn0 m hm hm0 heq
    omega
  · intro n hn hn0
    refine ⟨n - t,?_,?_,by omega⟩
    · simp only [Finset.mem_Icc] at hn ⊢
      omega
    · simpa using hn0
  · intros
    rfl
theorem Zdg
    (a:ℤ → ℂ) (N H:ℕ) (hH:1 ≤ H) (E:ℝ) (hE:0 ≤ E)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0)
    (hnorm : ∀ n:ℤ,‖a n‖ ≤ 1)
    (hcorr : ∀ h:ℤ,-(H:ℤ) < h → h < H → h ≠ 0 →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,a (n+h)*conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ ^ 2 ≤
      ((N:ℝ)+H)*((N:ℝ)/H+E):=by
  classical
  let U:=Finset.Icc (1 - (H:ℤ)) (N:ℤ)
  let T:=Finset.range H
  let z:ℤ → ℕ → ℂ:=fun n t => a (n+t)
  have hcardU:(U.card:ℝ) = (N:ℝ)+H:=by
    dsimp [U]
    rw [Int.card_Icc]
    have heq:(N:ℤ)+1 - (1 - (H:ℤ)) = ((N+H:ℕ):ℤ):=by omega
    rw [heq]
    norm_cast
  have hcol (t:ℕ) (ht:t ∈ T) :
      (∑ n ∈ U,z n t) = ∑ n ∈ Finset.Icc (1:ℤ) N,a n:=by
    exact ZaK a N H t (by omega) (by have:=Finset.mem_range.mp ht; omega) hsupport
  have hdiag (t:ℕ) (ht:t ∈ T):(∑ n ∈ U,‖z n t‖ ^ 2) ≤ (N:ℝ):=by
    have hs : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → ‖a n‖ ^ 2 = 0:=by
      intro n hn
      simp [hsupport n hn]
    have heq:=ZaK (fun n => ‖a n‖ ^ 2) N H t
      (by omega) (by have:=Finset.mem_range.mp ht; omega) hs
    change (∑ n ∈ U,‖a (n+t)‖ ^ 2) ≤ (N:ℝ)
    rw [heq]
    calc
      (∑ n ∈ Finset.Icc (1:ℤ) N,‖a n‖ ^ 2) ≤
          ∑ _n ∈ Finset.Icc (1:ℤ) N,(1:ℝ):=by
        exact Finset.sum_le_sum (fun n _ => by have:=hnorm n; have:=norm_nonneg (a n); nlinarith)
      _ = (N:ℝ):=by simp [Int.card_Icc]
  have hcorr' (t:ℕ) (ht:t ∈ T) (s:ℕ) (hs:s ∈ T) (hne:t ≠ s) :
      ‖∑ n ∈ U,z n t*conj (z n s)‖ ≤ E:=by
    let b:ℤ → ℂ:=fun n => a (n+((t:ℤ) - s))*conj (a n)
    have hb : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → b n = 0:=by
      intro n hn
      simp [b,hsupport n hn]
    have heq:=ZaK b N H s (by omega)
      (by have:=Finset.mem_range.mp hs; omega) hb
    have hz:(∑ n ∈ U,z n t*conj (z n s)) = ∑ n ∈ U,b (n+s):=by
      apply Finset.sum_congr rfl
      intro n hn
      simp [z,b]
    rw [hz,heq]
    apply hcorr
    · have:=Finset.mem_range.mp ht
      have:=Finset.mem_range.mp hs
      omega
    · have:=Finset.mem_range.mp ht
      have:=Finset.mem_range.mp hs
      omega
    · omega
  have hraw:=Zdf U T z
    (∑ n ∈ Finset.Icc (1:ℤ) N,a n) N E hcol hdiag hcorr'
  have hHR:(0:ℝ) < H:=by exact_mod_cast (show 0 < H by omega)
  simp only [T,Finset.card_range,hcardU] at hraw
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hHR)).mp
  have hweak:(H:ℝ)^2 * ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖^2 ≤
      ((N:ℝ)+H)*((H:ℝ)*N+(H:ℝ)^2*E):=by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have heq:(((N:ℝ)+H)*((N:ℝ)/H+E))*(H:ℝ)^2 =
      ((N:ℝ)+H)*((H:ℝ)*N+(H:ℝ)^2*E):=by
    field_simp
  rw [heq]
  simpa [mul_comm] using hweak
theorem Zdh (a:ℤ → ℂ) (N:ℕ) (h:ℤ)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0) :
    (∑ n ∈ Finset.Icc (1:ℤ) N,a (n + -h)*conj (a n)) =
      conj (∑ n ∈ Finset.Icc (1:ℤ) N,a (n+h)*conj (a n)):=by
  classical
  rw [map_sum]
  apply Finset.sum_bij_ne_zero (fun n _ _ => n - h)
  · intro n hn hn0
    by_contra hout
    have hz:=hsupport (n - h) hout
    simp [sub_eq_add_neg] at hz
    simp [hz] at hn0
  · intro n hn hn0 m hm hm0 heq
    omega
  · intro n hn hn0
    have hmem:n+h ∈ Finset.Icc (1:ℤ) N:=by
      by_contra hout
      have hz:=hsupport (n+h) hout
      simp [hz] at hn0
    refine ⟨n+h,hmem,?_,by omega⟩
    simpa [map_mul,mul_comm] using hn0
  · intro n hn hn0
    simp [map_mul,sub_eq_add_neg,mul_comm]
theorem Zdi
    (a:ℤ → ℂ) (N H:ℕ) (hH:1 ≤ H) (hHN:H ≤ N)
    (E:ℝ) (hE:0 ≤ E)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0)
    (hnorm : ∀ n:ℤ,‖a n‖ ≤ 1)
    (hcorr : ∀ h:ℤ,0 < h → h < H →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,a (n+h)*conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ ^ 2 ≤
      2*(N:ℝ)^2/H+2*(N:ℝ)*E:=by
  have hsym : ∀ h:ℤ,-(H:ℤ) < h → h < H → h ≠ 0 →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,a (n+h)*conj (a n)‖ ≤ E:=by
    intro h hl hu hn
    by_cases hp:0 < h
    · exact hcorr h hp hu
    · have hneg:0 < -h:=by omega
      have hnegb : -h < (H:ℤ):=by omega
      have heq:=Zdh a N (-h) hsupport
      simp only [neg_neg] at heq
      rw [heq,Complex.norm_conj]
      exact hcorr (-h) hneg hnegb
  have hraw:=Zdg a N H hH E hE hsupport hnorm hsym
  have hHR:(0:ℝ) < H:=by exact_mod_cast (show 0 < H by omega)
  have hHNR:(H:ℝ) ≤ N:=by exact_mod_cast hHN
  calc
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ ^ 2 ≤
        ((N:ℝ)+H)*((N:ℝ)/H+E):=hraw
    _ ≤ (2*(N:ℝ))*((N:ℝ)/H+E):=by
      apply mul_le_mul_of_nonneg_right (by linarith)
      positivity
    _ = 2*(N:ℝ)^2/H+2*(N:ℝ)*E:=by ring
theorem Zdj
    (a:ℤ → ℂ) (N H:ℕ) (hH:1 ≤ H) (hHN:H ≤ N)
    (E:ℝ) (hE:0 ≤ E)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0)
    (hnorm : ∀ n:ℤ,‖a n‖ ≤ 1)
    (hcorr : ∀ h:ℤ,0 < h → h < H →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,a (n+h)*conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ ^ 2/(N:ℝ)^2 ≤
      2/(H:ℝ)+2*E/N:=by
  have hNR:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
  have hHR:(0:ℝ) < H:=by exact_mod_cast (show 0 < H by omega)
  apply (div_le_iff₀ (sq_pos_of_pos hNR)).mpr
  have hraw:=Zdi a N H hH hHN E hE hsupport hnorm hcorr
  have heq:(2/(H:ℝ)+2*E/N)*(N:ℝ)^2 =
      2*(N:ℝ)^2/H+2*(N:ℝ)*E:=by
    field_simp
  rw [heq]
  exact hraw
end Problem337
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate
namespace Problem337
def Zai (a:ℤ → ℂ) (h:ℤ):ℤ → ℂ:=
  fun n => a (n+h)*conj (a n)
def Zag (a:ℤ → ℂ):List ℤ → ℤ → ℂ
  | [] => a
  | h :: hs => Zag (Zai a h) hs
theorem Zdk (a:ℤ → ℂ) (N:ℕ) (h:ℤ)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0) :
    ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → Zai a h n = 0:=by
  intro n hn
  simp [Zai,hsupport n hn]
theorem Zdl (a:ℤ → ℂ) (h:ℤ)
    (hnorm : ∀ n:ℤ,‖a n‖ ≤ 1) :
    ∀ n:ℤ,‖Zai a h n‖ ≤ 1:=by
  intro n
  simp only [Zai,norm_mul,Complex.norm_conj]
  have h:=mul_le_mul (hnorm (n+h)) (hnorm n) (norm_nonneg (a n)) (by norm_num:(0:ℝ) ≤ 1)
  simpa using h
def Zah (H:ℕ):ℕ → ℝ → ℝ
  | 0,B => B
  | r+1,B => Real.sqrt (2/(H:ℝ)+2*Zah H r B)
theorem Zdm (H r:ℕ) {B:ℝ} (hB:0 ≤ B) :
    0 ≤ Zah H r B:=by
  cases r with
  | zero => exact hB
  | succ r => exact Real.sqrt_nonneg _
theorem Zdn (r:ℕ) (N H:ℕ)
    (hH:1 ≤ H) (hHN:H ≤ N) (B:ℝ) (hB:0 ≤ B)
    (a:ℤ → ℂ)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0)
    (hnorm : ∀ n:ℤ,‖a n‖ ≤ 1)
    (hterminal : ∀ hs:List ℤ,hs.length = r →
      (∀ h ∈ hs,0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,Zag a hs n‖ / (N:ℝ) ≤ B) :
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ / (N:ℝ) ≤ Zah H r B:=by
  induction r generalizing a with
  | zero =>
    simpa [Zah,Zag] using
      hterminal [] rfl (by simp)
  | succ r ih =>
    have hNR:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
    have hbudget:0 ≤ Zah H r B:=Zdm H r hB
    have hcorr (h:ℤ) (hh:0 < h) (hhH:h < H) :
        ‖∑ n ∈ Finset.Icc (1:ℤ) N,a (n+h)*conj (a n)‖ ≤
          (N:ℝ)*Zah H r B:=by
      have hchild:=ih (Zai a h)
        (Zdk a N h hsupport)
        (Zdl a h hnorm) (by
          intro hs hlen hgood
          simpa [Zag] using hterminal (h :: hs) (by simp [hlen])
            (by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro (And.intro hh hhH) hgood))
      have:=(div_le_iff₀ hNR).mp hchild
      simpa [Zai,mul_comm] using this
    have hvdc:=Zdj a N H hH hHN
      ((N:ℝ)*Zah H r B) (mul_nonneg (le_of_lt hNR) hbudget)
      hsupport hnorm hcorr
    have hcancel:2*((N:ℝ)*Zah H r B)/N =
        2*Zah H r B:=by field_simp
    rw [hcancel,← div_pow] at hvdc
    exact (Real.le_sqrt (div_nonneg (norm_nonneg _) (le_of_lt hNR)) (by positivity)).mpr hvdc
theorem Zdo (H r:ℕ) {ε B:ℝ}
    (hε:0 < ε) (hε1:ε ≤ 1) (hHB:2/(H:ℝ) ≤ ε)
    (hB:B ≤ ε) :
    Zah H r B ≤ 3*ε^(1/(2:ℝ)^r):=by
  induction r with
  | zero =>
    simp only [Zah,pow_zero,div_one,Real.rpow_one]
    linarith
  | succ r ih =>
    have hpow:(0:ℝ) < (2:ℝ)^r:=by positivity
    have hpow1:(1:ℝ) ≤ (2:ℝ)^r:=one_le_pow₀ (by norm_num)
    have halpha:1/(2:ℝ)^r ≤ 1:=(div_le_one hpow).mpr hpow1
    have heps:ε ≤ ε^(1/(2:ℝ)^r):=by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1 halpha
    have hpower:(ε^(1/(2:ℝ)^(r+1)))^2 = ε^(1/(2:ℝ)^r):=by
      rw [← Real.rpow_natCast,← Real.rpow_mul (le_of_lt hε)]
      congr 1
      rw [pow_succ]
      field_simp
      norm_num
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · change 2/(H:ℝ)+2*Zah H r B ≤
        (3*ε^(1/(2:ℝ)^(r+1)))^2
      rw [mul_pow,hpower]
      have heps0:0 ≤ ε^(1/(2:ℝ)^r):=Real.rpow_nonneg (le_of_lt hε) _
      nlinarith
theorem Zdp (r:ℕ) (N H:ℕ)
    (hH:1 ≤ H) (hHN:H ≤ N) (ε:ℝ) (hε:0 < ε) (hε1:ε ≤ 1)
    (hHε:2/(H:ℝ) ≤ ε) (a:ℤ → ℂ)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0)
    (hnorm : ∀ n:ℤ,‖a n‖ ≤ 1)
    (hterminal : ∀ hs:List ℤ,hs.length = r →
      (∀ h ∈ hs,0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,Zag a hs n‖ / (N:ℝ) ≤ ε) :
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ / (N:ℝ) ≤
      3*ε^(1/(2:ℝ)^r):=
  (Zdn r N H hH hHN ε (le_of_lt hε) a hsupport hnorm hterminal).trans
    (Zdo H r hε hε1 hHε le_rfl)
end Problem337
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate
namespace Problem337
def Zab (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
@[simp] theorem ZeO (x:ℝ) : ‖Zab x‖ = 1:=by
  simp [Zab,Complex.norm_exp]
theorem Zdq (x y:ℝ) :
    Zab (x - y) = Zab x*conj (Zab y):=by
  simp only [Zab,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  ring
def intervalPhase (f:ℝ → ℝ) (L U:ℤ):ℤ → ℂ:=
  fun n => if L ≤ n ∧ n ≤ U then Zab (f n) else 0
theorem Zdr (f:ℝ → ℝ) (L U h:ℤ) (hh:0 ≤ h) :
    Zai (intervalPhase f L U) h =
      intervalPhase (fun x => f (x+h) - f x) L (U - h):=by
  funext n
  by_cases hn:L ≤ n ∧ n ≤ U - h
  · have hn0:L ≤ n ∧ n ≤ U:=by omega
    have hn1:L ≤ n+h ∧ n+h ≤ U:=by omega
    simp [Zai,intervalPhase,hn,hn0,hn1,Zdq]
  · have hbad : ¬ (L ≤ n+h ∧ n+h ≤ U) ∨ ¬ (L ≤ n ∧ n ≤ U):=by omega
    rcases hbad with hbad | hbad
    · simp [Zai,intervalPhase,hn,hbad]
    · simp [Zai,intervalPhase,hn,hbad]
theorem Zds (hs:List ℝ) (f g:ℝ → ℝ) :
    Zaa hs (fun x => f x - g x) =
      fun x => Zaa hs f x - Zaa hs g x:=by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    funext x
    simp only [Zaa,ih]
    ring
theorem Zdt (hs:List ℝ) (f:ℝ → ℝ) (h:ℝ) :
    Zaa hs (fun x => f (x+h)) =
      fun x => Zaa hs f (x+h):=by
  induction hs with
  | nil => rfl
  | cons t hs ih =>
    funext x
    simp only [Zaa,ih]
    congr 1
    congr 1
    ring
theorem Zdu (hs:List ℝ) (f:ℝ → ℝ) (h:ℝ) :
    Zaa hs (fun x => f (x+h) - f x) =
      Zaa (h :: hs) f:=by
  rw [Zds,Zdt]
  rfl
theorem Zdv (hs:List ℤ) (f:ℝ → ℝ) (L U:ℤ)
    (hhs : ∀ h ∈ hs,0 ≤ h) :
    Zag (intervalPhase f L U) hs =
      intervalPhase (Zaa (hs.map (fun h:ℤ => (h:ℝ))) f) L (U - hs.sum):=by
  induction hs generalizing f L U with
  | nil => simp [Zag,Zaa]
  | cons h hs ih =>
    have hh:0 ≤ h:=hhs h (by simp)
    have htail : ∀ t ∈ hs,0 ≤ t:=fun t ht => hhs t (by simp [ht])
    rw [Zag,Zdr f L U h hh,
      ih _ _ _ htail,Zdu]
    simp only [List.map_cons,List.sum_cons]
    congr 1
    omega
theorem Zbi (f:ℝ → ℝ) (L U A B:ℤ)
    (hAL:A ≤ L) (hUB:U ≤ B) :
    (∑ n ∈ Finset.Icc A B,intervalPhase f L U n) =
      ∑ n ∈ Finset.Icc L U,Zab (f n):=by
  classical
  have hsub:Finset.Icc L U ⊆ Finset.Icc A B:=Finset.Icc_subset_Icc hAL hUB
  calc
    (∑ n ∈ Finset.Icc A B,intervalPhase f L U n) =
        ∑ n ∈ Finset.Icc L U,intervalPhase f L U n:=by
      apply (Finset.sum_subset hsub _).symm
      intro n hn hnot
      simp only [Finset.mem_Icc] at hnot
      simp [intervalPhase,hnot]
    _ = ∑ n ∈ Finset.Icc L U,Zab (f n):=by
      apply Finset.sum_congr rfl
      intro n hn
      simp [intervalPhase,Finset.mem_Icc.mp hn]
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Problem337
lemma Zdw (hs:List ℝ) {k:ℕ}
    (hlen:hs.length+1=k) {U:ℝ} (hU:0 < U) (Z:ℝ) :
    hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2) =
      ((k.factorial:ℝ)/(4:ℝ)^(k+1))*(|Z| *U^(-((k:ℝ)+1))*hs.prod):=by
  have hpow:U^(-((k:ℝ)+1)) = (U^(k+1))⁻¹:=by
    rw [Real.rpow_neg hU.le]
    congr 1
    norm_cast
  rw [hlen,show hs.length+2=k+1 by omega,mul_pow,hpow]
  ring
theorem Zdx (k:ℕ) (hk:1 ≤ k) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ (a U Z x:ℝ) (N:ℕ) (hs:List ℝ),
      2 ≤ U → hs.length+1=k →
      (∀ h ∈ hs,1 ≤ h ∧ h ≤ U^(1/(10*(k:ℝ)))) →
      U^(-(3:ℝ)/2) ≤ |Z| *U^(-((k:ℝ)+1)) →
      |Z| *U^(-((k:ℝ)+1)) ≤ U^(-(1:ℝ)/2) →
      U ≤ x → x+(N:ℝ)+hs.sum ≤ 4*U → (N:ℝ) ≤ 3*U →
      ‖∑ j ∈ Finset.range N,ExponentialSum.phase
        (Zaa hs (fun y => a*y+Z*Real.log y) ((j:ℝ)+x))‖ ≤
        C*U^((4:ℝ)/5):=by
  let c:ℝ:=(k.factorial:ℝ)/(4:ℝ)^(k+1)
  let A:ℝ:=(4:ℝ)^(k+1)
  have hc:0 < c:=by dsimp [c]; positivity
  refine ⟨(6*A+15)*(3*(c^((1:ℝ)/2)+c^(-(1:ℝ)/2)+1)),by positivity,?_⟩
  intro a U Z x N hs hU hlen hhs hlo hhi hx hend hN
  have hU0:0 < U:=by linarith
  have hpos : ∀ h ∈ hs,0 < h:=fun h hh => by linarith [(hhs h hh).1]
  have hZ:Z ≠ 0:=by
    intro h
    rw [h,abs_zero,zero_mul] at hlo
    exact (not_le_of_gt (Real.rpow_pos_of_pos hU0 _)) hlo
  have hraw:=Zdc hs hpos a Z U x N hZ hU0 hx hend
  dsimp only at hraw
  rw [Zdw hs hlen hU0 Z,
    show hs.length+2=k+1 by omega] at hraw
  obtain ⟨hlow,hhigh⟩:=Zcg (by linarith:1<U) hk
    hlo hhi hs (by omega) hhs
  have hb:=Zci (by linarith:1≤U) hc hN
    (mul_le_mul_of_nonneg_left hlow hc.le)
    (mul_le_mul_of_nonneg_left hhigh hc.le)
  apply hraw.trans
  change (6*A+15)*_ ≤ _
  calc
    _ ≤ (6*A+15)*(3*(c^((1:ℝ)/2)+c^(-(1:ℝ)/2)+1)*U^((4:ℝ)/5)):=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _:=by ring
theorem Zdy (k:ℕ) (hk:1 ≤ k) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ (a U Z:ℝ) (L R:ℤ) (hs:List ℤ),
      2 ≤ U → hs.length = k - 1 →
      (∀ h ∈ hs,0 < h ∧ h < (Nat.floor (U^(1/(10*(k:ℝ)))):ℤ)) →
      U^(-(3:ℝ)/2) ≤ |Z| * U^(-((k:ℝ)+1)) →
      |Z| * U^(-((k:ℝ)+1)) ≤ U^(-(1:ℝ)/2) →
      U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
      ‖∑ n ∈ Finset.Icc L (R - hs.sum),
        Zab (Zaa (hs.map (fun h:ℤ => (h:ℝ)))
          (fun y => a*y+Z*Real.log y) n)‖ ≤ C*U^((4:ℝ)/5):=by
  obtain ⟨C,hC,hbound⟩:=Zdx k hk
  refine ⟨C,hC,?_⟩
  intro a U Z L R hs hU hlen hhs hlo hhi hL hR
  have hU0:0 < U:=by linarith
  have hsum:0 ≤ hs.sum:=List.sum_nonneg (fun h hh => (hhs h hh).1.le)
  by_cases hempty:R - hs.sum < L
  · rw [Finset.Icc_eq_empty (not_le_of_gt hempty),Finset.sum_empty,norm_zero]
    positivity
  have hne:L ≤ R - hs.sum:=by omega
  let N:=(R - hs.sum+1 - L).toNat
  have hNi:(N:ℤ) = R - hs.sum+1 - L:=Int.toNat_of_nonneg (by omega)
  have hNr:=congrArg (fun n:ℤ => (n:ℝ)) hNi
  push_cast at hNr
  have hsumR:((hs.map (fun h:ℤ => (h:ℝ))).sum) = (hs.sum:ℝ):=by
    simp
  have hspos:(0:ℝ) ≤ (hs.sum:ℝ):=by exact_mod_cast hsum
  have hh:=hbound a U Z L N (hs.map (fun h:ℤ => (h:ℝ))) hU
    (by simp only [List.length_map,hlen]; omega)
    (by
      intro h hh
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hh
      constructor
      · exact_mod_cast (show (1:ℤ) ≤ j by have:=(hhs j hj).1; omega)
      · have hh:(j:ℝ) < (Nat.floor (U^(1/(10*(k:ℝ)))):ℝ):=by
          exact_mod_cast (hhs j hj).2
        exact hh.le.trans (Nat.floor_le (Real.rpow_nonneg hU0.le _)))
    hlo hhi hL
    (by rw [hsumR]; linarith)
    (by linarith)
  have heq:(∑ n ∈ Finset.Icc L (R - hs.sum),
        Zab (Zaa (hs.map (fun h:ℤ => (h:ℝ)))
          (fun y => a*y+Z*Real.log y) n)) =
      ∑ j ∈ Finset.range N,
        ExponentialSum.phase (Zaa (hs.map (fun h:ℤ => (h:ℝ)))
          (fun y => a*y+Z*Real.log y) ((j:ℝ)+L)):=by
    rw [Int.Icc_eq_finset_map,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Function.Embedding.trans_apply,Nat.castEmbedding_apply,
      addLeftEmbedding_apply,Int.cast_add,Int.cast_natCast]
    rw [add_comm]
    rfl
  rwa [heq]
end JointDickman
end OAI

namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace JointDickman
open Problem337
theorem Zdz (r N:ℕ) (U α C:ℝ)
    (hU:1 ≤ U) (_hα:0 < α) (hα1:α ≤ 1) (hC:0 ≤ C)
    (hcut:4 ≤ U^α)
    (herror:C*U^(-(1:ℝ)/5) ≤ 4*U^(-α))
    (hUN:U ≤ (N:ℝ)) (hNU:(N:ℝ) ≤ 3*U)
    (a:ℤ → ℂ)
    (hsupport : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0)
    (hnorm : ∀ n:ℤ,‖a n‖ ≤ 1)
    (hterminal : ∀ hs:List ℤ,hs.length = r →
      (∀ h ∈ hs,0 < h ∧ h < (Nat.floor (U^α):ℤ)) →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,Zag a hs n‖ ≤
        C*U^((4:ℝ)/5)) :
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ ≤
      36*U^(1 - α/(2:ℝ)^r):=by
  let H:ℕ:=Nat.floor (U^α)
  have hUpos:0 < U:=by linarith
  have hNpos:0 < (N:ℝ):=hUpos.trans_le hUN
  have hp:0 < U^α:=Real.rpow_pos_of_pos hUpos α
  have hH:1 ≤ H:=(Nat.le_floor_iff hp.le).2 (by norm_num; linarith)
  have hHR:0 < (H:ℝ):=by exact_mod_cast (show 0 < H by omega)
  have hHle:(H:ℝ) ≤ U^α:=Nat.floor_le hp.le
  have hHN:H ≤ N:=by
    have hpU:U^α ≤ U:=by
      simpa using Real.rpow_le_rpow_of_exponent_le hU hα1
    exact_mod_cast hHle.trans (hpU.trans hUN)
  have hhalf:U^α ≤ 2*(H:ℝ):=by
    have hfloor:U^α < (H:ℝ)+1:=Nat.lt_floor_add_one _
    have hone:(1:ℝ) ≤ H:=by exact_mod_cast hH
    linarith
  have hinv:U^(-α) = 1/U^α:=by rw [Real.rpow_neg hUpos.le,one_div]
  have hHerror:2/(H:ℝ) ≤ 4*U^(-α):=by
    rw [hinv,mul_one_div]
    apply (div_le_div_iff₀ hHR hp).2
    nlinarith
  have heps:0 < 4*U^(-α):=by positivity
  have heps1:4*U^(-α) ≤ 1:=by
    rw [hinv,mul_one_div]
    exact (div_le_one hp).2 hcut
  have hterminal' : ∀ hs:List ℤ,hs.length = r →
      (∀ h ∈ hs,0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,Zag a hs n‖ / (N:ℝ) ≤
        4*U^(-α):=by
    intro hs hlen hsteps
    calc
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,Zag a hs n‖ / (N:ℝ) ≤
          (C*U^((4:ℝ)/5))/(N:ℝ):=
        div_le_div_of_nonneg_right (hterminal hs hlen hsteps) hNpos.le
      _ ≤ (C*U^((4:ℝ)/5))/U:=
        div_le_div_of_nonneg_left (by positivity) hUpos hUN
      _ = C*U^(-(1:ℝ)/5):=by
        have heq:U^((4:ℝ)/5)/U = U^(-(1:ℝ)/5):=by
          calc
            U^((4:ℝ)/5)/U = U^((4:ℝ)/5)/U^(1:ℝ):=by rw [Real.rpow_one]
            _ = U^((4:ℝ)/5 - 1):=(Real.rpow_sub hUpos _ _).symm
            _ = U^(-(1:ℝ)/5):=by norm_num
        rw [mul_div_assoc,heq]
      _ ≤ 4*U^(-α):=herror
  have hnormsum:=Zdp r N H hH hHN
    (4*U^(-α)) heps heps1 hHerror a hsupport hnorm hterminal'
  have hexp:0 < 1/(2:ℝ)^r:=by positivity
  have hexp1:1/(2:ℝ)^r ≤ 1:=by
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hfour:(4:ℝ)^(1/(2:ℝ)^r) ≤ 4:=by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 4) hexp1
  have hpower:(4*U^(-α))^(1/(2:ℝ)^r) ≤
      4*U^(-α/(2:ℝ)^r):=by
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hUpos.le]
    have heq : -α*(1/(2:ℝ)^r) = -α/(2:ℝ)^r:=by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hfour (by positivity)
  have hraw:=(div_le_iff₀ hNpos).1 hnormsum
  calc
    ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ ≤
        (3*(4*U^(-α))^(1/(2:ℝ)^r))*(N:ℝ):=hraw
    _ ≤ (3*(4*U^(-α/(2:ℝ)^r)))*(3*U):=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpower (by norm_num))
        hNU hNpos.le (by positivity)
    _ = 36*U^(1 - α/(2:ℝ)^r):=by
      rw [sub_eq_add_neg,Real.rpow_add hUpos,Real.rpow_one]
      simp only [neg_div]
      ring
theorem ZdA (r:ℕ) (α C:ℝ)
    (hα:0 < α) (hαsmall:α < (1:ℝ)/5) (hC:0 ≤ C) :
    ∀ᶠ (U:ℝ) in atTop,∀ N:ℕ,
      U ≤ (N:ℝ) → (N:ℝ) ≤ 3*U → ∀ a:ℤ → ℂ,
      (∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → a n = 0) →
      (∀ n:ℤ,‖a n‖ ≤ 1) →
      (∀ hs:List ℤ,hs.length = r →
        (∀ h ∈ hs,0 < h ∧ h < (Nat.floor (U^α):ℤ)) →
        ‖∑ n ∈ Finset.Icc (1:ℤ) N,Zag a hs n‖ ≤
          C*U^((4:ℝ)/5)) →
      ‖∑ n ∈ Finset.Icc (1:ℤ) N,a n‖ ≤
        36*U^(1 - α/(2:ℝ)^r):=by
  have hcut:=(tendsto_rpow_atTop hα).eventually_ge_atTop (4:ℝ)
  have hconst:=(tendsto_rpow_atTop
    (show 0 < (1:ℝ)/5 - α by linarith)).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1:ℝ),hcut,hconst] with U hU hcut hconst
  have hUpos:0 < U:=by linarith
  have herror:C*U^(-(1:ℝ)/5) ≤ 4*U^(-α):=by
    calc
      C*U^(-(1:ℝ)/5) ≤
          U^((1:ℝ)/5 - α)*U^(-(1:ℝ)/5):=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = U^(-α):=by
        rw [← Real.rpow_add hUpos]
        congr 1
        ring
      _ ≤ 4*U^(-α):=by
        have:0 ≤ U^(-α):=Real.rpow_nonneg hUpos.le _
        linarith
  intro N hUN hNU a hsupport hnorm hterminal
  exact Zdz r N U α C hU hα (by linarith)
    hC hcut herror hUN hNU a hsupport hnorm hterminal
end JointDickman
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace JointDickman
open Problem337
theorem ZdB (r:ℕ) (α C:ℝ)
    (hα:0 < α) (hαsmall:α < (1:ℝ)/5) (hC:0 ≤ C) :
    ∀ᶠ (U:ℝ) in atTop,∀ (L R:ℤ),U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
      ∀ f:ℝ → ℝ,
      (∀ hs:List ℤ,hs.length = r →
        (∀ h ∈ hs,0 < h ∧ h < (Nat.floor (U^α):ℤ)) →
        ‖∑ n ∈ Finset.Icc L (R - hs.sum),
          Zab (Zaa (hs.map (fun h:ℤ => (h:ℝ))) f n)‖ ≤
          C*U^((4:ℝ)/5)) →
      ‖∑ n ∈ Finset.Icc L R,Zab (f n)‖ ≤
        36*U^(1 - α/(2:ℝ)^r):=by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ZdA r α C hα hαsmall hC] with U hU hbudget
  intro L R hUL hRU f hterminal
  let N:ℕ:=Nat.ceil (2*U)
  have hUN:U ≤ (N:ℝ):=by
    have hceil:2*U ≤ (N:ℝ):=Nat.le_ceil _
    linarith
  have hNU:(N:ℝ) ≤ 3*U:=by
    have hceil:(N:ℝ) < 2*U+1:=Nat.ceil_lt_add_one (by linarith)
    linarith
  have hL:(1:ℤ) ≤ L:=by exact_mod_cast hU.trans hUL
  have hR:R ≤ (N:ℤ):=by
    have hceil:2*U ≤ (N:ℝ):=Nat.le_ceil _
    exact_mod_cast hRU.trans hceil
  have hsupp : ∀ n:ℤ,n ∉ Finset.Icc (1:ℤ) N → intervalPhase f L R n = 0:=by
    intro n hn
    have hout : ¬ (L ≤ n ∧ n ≤ R):=by
      simp only [Finset.mem_Icc] at hn
      omega
    simp [intervalPhase,hout]
  have hnrm : ∀ n:ℤ,‖intervalPhase f L R n‖ ≤ 1:=by
    intro n
    unfold intervalPhase
    split_ifs <;> simp
  have hb:=hbudget N hUN hNU (intervalPhase f L R) hsupp hnrm (by
    intro hs hlen hsteps
    have hnonneg : ∀ h ∈ hs,0 ≤ h:=fun h hh => (hsteps h hh).1.le
    rw [Zdv hs f L R hnonneg]
    have hsum:0 ≤ hs.sum:=List.sum_nonneg hnonneg
    rw [Zbi _ L (R - hs.sum) 1 N hL (by omega)]
    exact hterminal hs hlen hsteps)
  rwa [Zbi f L R 1 N hL hR] at hb
end JointDickman
end
end OAI

namespace OAI
noncomputable section
namespace Problem337
theorem ZdC {ι α:Type*} (s:Finset ι)
    (f:ι → ℝ → α → ℝ) (P:ι → ℝ → α → Prop) (p:ℝ)
    (h : ∀ i ∈ s,∃ A δ:ℝ,0 < A ∧ 0 < δ ∧ ∃ T:ℝ,
      ∀ U:ℝ,T ≤ U → ∀ z:α,P i U z → f i U z ≤ A*U^(p - δ)) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧ ∃ T:ℝ,1 ≤ T ∧
      ∀ i ∈ s,∀ U:ℝ,T ≤ U → ∀ z:α,
        P i U z → f i U z ≤ A*U^(p - δ):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,1,by norm_num,by norm_num,1,le_rfl,?_⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨A,δ,hA,hδ,T,hbound⟩:=h a (Finset.mem_insert_self a s)
    obtain ⟨B,ε,hB,hε,V,hV,hrest⟩:=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max A B,min δ ε,lt_of_lt_of_le hA (le_max_left _ _),
      lt_min hδ hε,max T V,le_trans hV (le_max_right _ _),?_⟩
    intro i hi U hU z hz
    have hUT:T ≤ U:=le_trans (le_max_left _ _) hU
    have hUV:V ≤ U:=le_trans (le_max_right _ _) hU
    have hU1:1 ≤ U:=le_trans hV hUV
    have hpow:0 ≤ U^(p - min δ ε):=Real.rpow_nonneg (by linarith) _
    rcases Finset.mem_insert.mp hi with hia | hi
    · subst i
      calc
        f a U z ≤ A*U^(p - δ):=hbound U hUT z hz
        _ ≤ A*U^(p - min δ ε):=by
          apply mul_le_mul_of_nonneg_left _ hA.le
          apply Real.rpow_le_rpow_of_exponent_le hU1
          exact sub_le_sub_left (min_le_left δ ε) p
        _ ≤ max A B*U^(p - min δ ε):=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
    · calc
        f i U z ≤ B*U^(p - ε):=hrest i hi U hUV z hz
        _ ≤ B*U^(p - min δ ε):=by
          apply mul_le_mul_of_nonneg_left _ hB.le
          apply Real.rpow_le_rpow_of_exponent_le hU1
          exact sub_le_sub_left (min_le_right δ ε) p
        _ ≤ max A B*U^(p - min δ ε):=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpow
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Filter Problem337
open scoped Topology
theorem Zbj (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |Z| → |Z| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R,Zab (a*n+Z*Real.log n)‖ ≤
          A*U^(1-δ):=by
  let F:ℕ → ℝ → (ℝ × ℝ × ℤ × ℤ) → ℝ:=fun _ _ z =>
    ‖∑ n ∈ Finset.Icc z.2.2.1 z.2.2.2,
      Zab (z.1*n+z.2.1*Real.log n)‖
  let P:ℕ → ℝ → (ℝ × ℝ × ℤ × ℤ) → Prop:=fun k U z =>
    U^(-(3:ℝ)/2) ≤ |z.2.1| *U^(-((k:ℝ)+1)) ∧
    |z.2.1| *U^(-((k:ℝ)+1)) ≤ U^(-(1:ℝ)/2) ∧
    U ≤ (z.2.2.1:ℝ) ∧ (z.2.2.2:ℝ) ≤ 2*U
  have horders : ∀ k ∈ Finset.Icc 1 (Nat.ceil B+1),
      ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧ ∃ T:ℝ,
        ∀ U:ℝ,T ≤ U → ∀ z:ℝ × ℝ × ℤ × ℤ,
          P k U z → F k U z ≤ A*U^(1-δ):=by
    intro k hk
    have hk1:1 ≤ k:=(Finset.mem_Icc.mp hk).1
    have hkpos:(0:ℝ) < k:=by exact_mod_cast (show 0<k by omega)
    have hkR:(1:ℝ) ≤ k:=by exact_mod_cast hk1
    let α:ℝ:=1/(10*(k:ℝ))
    have hα:0 < α:=by dsimp [α]; positivity
    have hαsmall:α < (1:ℝ)/5:=by
      dsimp [α]
      apply (div_lt_iff₀ (by positivity:(0:ℝ)<10*k)).mpr
      nlinarith
    obtain ⟨C,hC,hterminal⟩:=Zdy k hk1
    have hb:=ZdB (k-1) α C hα hαsmall hC
    obtain ⟨T,hT⟩:=eventually_atTop.mp ((eventually_ge_atTop (2:ℝ)).and hb)
    refine ⟨36,α/(2:ℝ)^(k-1),by norm_num,by positivity,T,?_⟩
    intro U hU z hz
    obtain ⟨hU2,hbudget⟩:=hT U hU
    apply hbudget z.2.2.1 z.2.2.2 hz.2.2.1 hz.2.2.2
      (fun y => z.1*y+z.2.1*Real.log y)
    intro hs hlen hsteps
    exact hterminal z.1 U z.2.1 z.2.2.1 z.2.2.2 hs hU2 hlen hsteps
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  obtain ⟨A,δ,hA,hδ,T,_,hbound⟩:=
    ZdC (Finset.Icc 1 (Nat.ceil B+1)) F P 1 horders
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (1:ℝ)] with U hU hU1
  intro a Z L R hlo hhi hL hR
  obtain ⟨k,hk,hkB,hkl,hku⟩:=Zce hU1 hB hlo hhi
  exact hbound k (Finset.mem_Icc.mpr ⟨hk,hkB⟩) U hU (a,Z,L,R) ⟨hkl,hku,hL,hR⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
namespace PublishedInputs
def PrimeReciprocalMertensInput:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def PrimeProductMertensInput:Prop:=
  Tendsto (fun x:ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,(1 - 1/(p:ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def Zax (f:ArithmeticFunction ℂ) (X t:ℝ):ℝ:=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p*Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)).re) /
      (p:ℝ)
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
noncomputable def additivePhase (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem ZdD (s t:ℝ) :
    additivePhase (s+t) = additivePhase s*additivePhase t:=by
  unfold additivePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZaD (N:ℕ) :
    (Icc 2 N).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hN⟩,hprime⟩
    exact ⟨⟨by omega,hN⟩,hprime⟩
  · rintro ⟨⟨_,hN⟩,hprime⟩
    exact ⟨⟨hprime.two_le,hN⟩,hprime⟩
theorem ZdE:PublishedInputs.PrimeReciprocalMertensInput:=by
  refine ⟨Erdos970.Mertens.M,Real.log 4+6+Erdos970.Mertens.E₁,?_,?_⟩
  · have hE:=Erdos970.Mertens.E₁.nonneg
    positivity
  · intro x hx
    rw [ZaD]
    exact Erdos970.Mertens.E₂p.abs_le hx
theorem ZdF:PublishedInputs.PrimeProductMertensInput:=by
  have hE:Tendsto Erdos970.Mertens.E₃ atTop (𝓝 0):=
    (Asymptotics.isLittleO_one_iff ℝ).mp Erdos970.Mertens.E₃.bound'
  have hlim:Tendsto (fun x:ℝ => Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp (Erdos970.Mertens.E₃ x)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)*Real.exp 0)):=
    tendsto_const_nhds.mul (Real.continuous_exp.tendsto 0 |>.comp hE)
  simp only [Real.exp_zero,mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  rw [ZaD,
    Erdos970.Mertens.Zca (by linarith:1 < x)]
  have hlog:Real.log x ≠ 0:=(Real.log_pos (by linarith:1 < x)).ne'
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Classical
noncomputable def Zar {q:ℕ} (χ:DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ:=
  ⟨fun n => if n = 0 then 0 else χ (n:ZMod q),by simp⟩
theorem ZdG {q p:ℕ} (χ:DirichletCharacter ℂ q) (hp:p.Prime) :
    Zar χ p = χ (p:ZMod q):=by
  simp only [Zar,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
namespace PublishedInputs
end PublishedInputs
open Filter PublishedInputs
open scoped Topology
def CharacterDistanceDivergence:Prop:=
  ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
    ∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t| ≤ X →
      R ≤ Zax (Zar χ) X t
end JointDickman
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def Zae (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
  ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma Zbk {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
    (hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
  have hp:(-(s+1)).re < -1:=by simp only [neg_re,add_re,one_re]; linarith
  have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma Zbl {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
    (_hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    ‖Zae A u s‖ ≤ D*u^(-s.re)/s.re:=by
  have hi:=(integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u,D*t^(-s.re-1):=by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1:=by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _:=by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
lemma ZdH {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
    Zae A u s = mellin ((Ioi u).indicator A) (-s):=by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he:Ioi u ∩ Ioi 0 = Ioi u:=Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold Zae
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma ZdI {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
    (hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ (Zae A u) s:=by
  let B:=(Ioi u).indicator A
  have hm:Measurable B:=hA.indicator measurableSet_Ioi
  have hb : ∀ t,‖B t‖ ≤ D:=by
    intro t
    by_cases ht:u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc:LocallyIntegrableOn B (Ioi 0):=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):=by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):=by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd:=mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs:(-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he:Zae A u = fun z => mellin B (-z):=funext (ZdH hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma ZdJ {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
    (hp : ∀ n,f (q+n) = f n) (hz : ∑ n ∈ range q,f n = 0)
    (hb : ∀ n,‖f n‖ ≤ 1) (N:ℕ) : ‖∑ n ∈ range N,f n‖ ≤ q:=by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN:N < q
    · calc
        _ ≤ ∑ n ∈ range N,‖f n‖:=norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N,(1:ℝ):=sum_le_sum (fun n _ => hb n)
        _ = N:=by simp
        _ ≤ q:=by exact_mod_cast hN.le
    · have he:q+(N-q) = N:=Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma ZdK {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) : ∑ n ∈ range q,χ (n:ZMod q) = 0:=by
  rw [←Fin.sum_univ_eq_sum_range]
  have he:=(ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i:Fin (q+1),χ i) = 0 at hz
    calc
      _ = ∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0:=hz
lemma ZdL {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (N:ℕ) : ‖∑ n ∈ Icc 1 N,χ (n:ZMod q)‖ ≤ q+1:=by
  have hr:=ZdJ (NeZero.pos q)
    (f:=fun n => χ (n:ZMod q)) (by intro n; simp)
    (ZdK hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1),χ (n:ZMod q) =
      χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q):=by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q)) - χ 0‖:=by congr 1; ring
    _ ≤ ‖χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q)‖ + ‖χ 0‖:=norm_sub_le _ _
    _ ≤ q+1:=add_le_add hr (χ.norm_le_one _)
noncomputable def Zac (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
  (∑ n ∈ Icc 1 ⌊t⌋₊,f n) - c*t
lemma Zay (f:ℕ → ℂ) (c:ℂ) :
    Measurable (Zac f c):=by
  exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N,f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def regularSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
  c+s*Zae (Zac f c) 1 s
lemma ZdM {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
    (hb : ∀ t,1 < t → ‖Zac f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s:=by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (ZdI zero_lt_one hD (Zay f c) hb hs))
lemma ZdN {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
    (hf : ∀ n,‖f n‖ ≤ 1) (hD:0 ≤ D)
    (hb : ∀ t,1 < t → ‖Zac f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1):=by
  have hO:(fun n => ∑ k ∈ Icc 1 n,‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):=by
    refine isBigO_iff.mpr ⟨1,.of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one,one_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n,(1:ℝ):=sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)|:=by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA:=Zbk zero_lt_one hD (Zay f c) hb
    (zero_lt_one.trans hs)
  have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
  have he (t:ℝ) (ht:1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
      Zac f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
    have ht0:(t:ℂ) ≠ 0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):=by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [Zac]
    rw [sub_mul,mul_assoc c,ht1]
    ring
  have hs0:s-1 ≠ 0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ),(t:ℂ)^(-s) = 1/(s-1):=by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
    simp only [ofReal_one,one_cpow]
    have he : -s+1 = -(s-1):=by ring
    rw [he,neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c),integral_const_mul,hv]
  dsimp [regularSeries,Zae]
  field_simp [hs0]
  ring
lemma Zbm {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
    ∑ k ∈ Icc 0 N,f k = ∑ k ∈ Icc 1 N,f k:=by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]
lemma ZdO {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
    {s:ℂ} (hs:0 < s.re) :
    ∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N,f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N,(∑ n ∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hs0:s ≠ 0:=Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht:t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi:IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he:(insert 1 (Finset.Ioc 1 N):Finset ℕ) = Finset.Icc 1 N:=by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊,f k) =
      (-s)*∫ t in (1:ℝ)..N,(∑ k ∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
    rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Zbm hf]
    ring
  simp only [Nat.cast_one,Complex.ofReal_natCast,Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,Zbm hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma ZdP {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  by_cases hs:s = 1
  · subst s
    simp
  · have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s:=by ring
    rw [he]
    field_simp
lemma Zbn {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
    (hD:0 ≤ D) (hb : ∀ t,1 < t → ‖Zac f c t‖ ≤ D)
    {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) -
      Zac f c N*(N:ℂ)^(-s) +
      s*Zae (Zac f c) N s -
      c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hn0:(N:ℂ) ≠ 0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi:=Zbk zero_lt_one hD (Zay f c) hb hs
  have htail:=intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):=by
    intro t ht
    have ht0:(t:ℂ) ≠ 0:=by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip:IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N:=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA:IntervalIntegrable (fun t:ℝ => Zac f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint:(∫ t in (1:ℝ)..N,(∑ n ∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N,Zac f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [Zac]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab:=ZdO hf hN hs
  rw [hint,←htail] at hab
  have hpow:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):=by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc:=ZdP hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,Zae]
  rw [hab]
  simp only [Zac,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma ZdQ {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
    {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
    ‖∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
      (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
  have hsumm:Summable (fun n:ℕ => (n:ℝ)^(-1-ε)):=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
      apply sum_le_sum
      intro n hn
      have hn1:(1:ℝ) ≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
      have hnN:(n:ℝ) ≤ N:=by exact_mod_cast (mem_Icc.mp hn).2
      have hn0:=zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C:(n:ℂ) = ((n:ℝ):ℂ):=by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re):=by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε):=Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [sum_mul]
    _ ≤ _:=mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)
lemma ZdR {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
    {s:ℂ} (hs:1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ ≤ N^ε/ε:=by
  have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N,t^(-1+ε):=by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε:=by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε:=by ring
      simp [he]
    _ ≤ _:=div_le_div_of_nonneg_right (by linarith) hε.le
lemma ZdS {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
    (hf0:f 0 = 0) (hf : ∀ n,‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD:0 ≤ D)
    (hb : ∀ t,1 ≤ t → ‖Zac f c t‖ ≤ D)
    (hε:0 < ε) (hε1:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
    (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hNP:=zero_lt_one.trans_le hNR
  have hs0:0 < s.re:=by linarith
  have hhalf:1/2 ≤ s.re:=by linarith
  have htail:=Zbl hNP hD (Zay f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖Zac f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):=by
    rw [norm_mul,←Complex.ofReal_natCast N,Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖Zac f c N*(N:ℂ)^(-s)‖ +
      ‖s*Zae (Zac f c) N s‖ ≤ 2*(N:ℝ)^ε:=by
    have ht:D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re):=by
      apply (div_le_iff₀ hs0).mpr
      have hn:=Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he:(N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε:=by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re):=by
        have hcoeff:D+2*‖s‖*D ≤ 2*(N:ℝ):=by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _:=by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε:=by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using ZdR hε hNR hs)
  have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):=Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [Zbn hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ +
        (‖Zac f c N*(N:ℂ)^(-s)‖ +
        ‖s*Zae (Zac f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - Zac f c N*(N:ℂ)^(-s) +
             s*Zae (Zac f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - Zac f c N*(N:ℂ)^(-s)‖ +
             ‖s*Zae (Zac f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _:=by
          have htri:=norm_sub_le (∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) (Zac f c N*(N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (ZdQ hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _:=by ring
lemma ZdT {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
      f 0 = 0 → (∀ n,‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t,1 ≤ t → ‖Zac f c t‖ ≤ D) →
      ∀ s:ℂ,1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
  let K₀:=(∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
  have hK₀:0 < K₀:=by
    have ht:0 ≤ ∑' n:ℕ,(n:ℝ)^(-1-ε):=tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B:=(D+1)*(‖s‖+2)
  have hB:1 ≤ B:=by dsimp [B]; nlinarith [norm_nonneg s]
  let N:=⌈B⌉₊
  have hBN:B ≤ (N:ℝ):=Nat.le_ceil B
  have hN:1 ≤ N:=by exact_mod_cast (hB.trans hBN)
  have hN2:(N:ℝ) ≤ 2*B:=by
    have:=Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut:=ZdS hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε):=hcut
    _ ≤ K₀*(2*B)^(2*ε):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _:=by rw [Real.mul_rpow (by norm_num) (by linarith:0 ≤ B)]; ring
def Zaf (f:ℕ → ℂ) (n:ℕ):ℂ:=if n = 0 then 0 else f n
lemma Zbo (f:ℕ → ℂ):Zaf f 0 = 0:=by simp [Zaf]
lemma Zbp {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) (n:ℕ) :
    ‖Zaf f n‖ ≤ 1:=by
  by_cases hn:n=0 <;> simp [Zaf,hn,hf]
lemma ZdU (f:ℕ → ℂ) (N:ℕ) :
    ∑ n ∈ Icc 1 N,Zaf f n = ∑ n ∈ Icc 1 N,f n:=by
  apply sum_congr rfl
  intro n hn
  simp [Zaf,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f:ℕ → ℂ) (s:ℂ) :
    LSeries (Zaf f) s = LSeries f s:=by
  apply LSeries_congr
  intro n hn
  simp [Zaf,hn]
lemma Zas {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (t:ℝ) :
    ‖Zac (Zaf (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:=by
  simpa [Zac,ZdU] using ZdL hχ ⌊t⌋₊
lemma Zbq {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
    regularSeries (Zaf (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:=by
  let f:=Zaf (fun n => χ (n:ZMod q))
  have hfrac:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0 < s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (ZdM (by positivity:(0:ℝ) ≤ q+1)
      (fun t _ => Zas hχ t) hs).differentiableWithinAt
  have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re}:=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he:regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
    rw [ZdN (Zbp (fun n => χ.norm_le_one _))
      (by positivity:(0:ℝ) ≤ q+1) (fun t _ => Zas hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0< s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ s:ℂ,1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=ZdT hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he:=h _ 0 (q+1) (Zbo _) (Zbp (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => Zas hχ t) s hs
  rw [Zbq hχ (by linarith)] at he
  convert! he using 1
  congr 3
  ring
end LargePrimeGaps
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma ZdV (g:ℕ → ℂ) (w:ℕ → ℝ)
    {N:ℕ} {D:ℝ} (hD:0 ≤ D) (hw : ∀ i,0 ≤ w i)
    (hanti:Antitone w)
    (hpartial : ∀ k ≤ N,‖∑ i ∈ range k,g i‖ ≤ D) :
    ‖∑ i ∈ range N,w i • g i‖ ≤ D*w 0:=by
  have htel (M:ℕ):(∑ i ∈ range M,(w i-w (i+1))) = w 0-w M:=by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ,ih]; ring
  cases N with
  | zero => simpa using mul_nonneg hD (hw 0)
  | succ N =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hterm : ‖w N • (∑ i ∈ range (N+1),g i)‖ ≤ w N*D:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw N)]
      exact mul_le_mul_of_nonneg_left (hpartial _ le_rfl) (hw N)
    have hsum : ‖∑ i ∈ range N,(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖ ≤
        (∑ i ∈ range N,(w i-w (i+1)))*D:=by
      calc
        _ ≤ ∑ i ∈ range N,‖(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖:=norm_sum_le _ _
        _ ≤ ∑ i ∈ range N,(w i-w (i+1))*D:=by
          apply sum_le_sum
          intro i hi
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hanti (by omega)))]
          have hiN:i < N:=mem_range.mp hi
          nlinarith [hpartial (i+1) (by omega),hanti (show i ≤ i+1 by omega)]
        _ = _:=(sum_mul ..).symm
    calc
      _ ≤ ‖w N • (∑ i ∈ range (N+1),g i)‖ +
          ‖∑ i ∈ range N,(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖:=norm_sub_le _ _
      _ ≤ w N*D+(∑ i ∈ range N,(w i-w (i+1)))*D:=add_le_add hterm hsum
      _ = D*w 0:=by rw [htel]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zbr {E:Type*} [AddCommMonoid E] (g:ℤ → E)
    (L:ℤ) (N:ℕ) :
    ∑ n ∈ Icc L (L+(N:ℤ)-1),g n = ∑ i ∈ range N,g (L+i):=by
  rw [Int.Icc_eq_finset_map,sum_map]
  simp only [sub_add_cancel,add_sub_cancel_left,Int.toNat_natCast]
  rfl
lemma ZdW (g:ℤ → ℂ) (w:ℤ → ℝ)
    (L R:ℤ) {D:ℝ} (hD:0 ≤ D)
    (hw : ∀ n,L ≤ n → 0 ≤ w n)
    (hanti:AntitoneOn w (Set.Ici L))
    (hpartial : ∀ V,L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,w n • g n‖ ≤ D*w L:=by
  by_cases hLR:L ≤ R
  · let N:=(R+1-L).toNat
    have hN:(N:ℤ) = R+1-L:=Int.toNat_of_nonneg (by omega)
    have hR:R = L+(N:ℤ)-1:=by omega
    rw [hR,Zbr]
    have hh:=ZdV (fun i => g (L+i))
      (fun i => w (L+i)) hD (fun i => hw _ (by omega))
      (fun i j hij => hanti (by simp) (by simp) (by omega))
      (N:=N) (by
        intro k hk
        by_cases hk0:k = 0
        · simpa [hk0] using hD
        · rw [←Zbr]
          exact hpartial _ (by omega) (by omega))
    simpa only [Nat.cast_zero,add_zero] using hh
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR),sum_empty,norm_zero]
    exact mul_nonneg hD (hw L le_rfl)
lemma ZdX (g:ℤ → ℂ) (L R:ℤ)
    {D σ:ℝ} (hL:0 < L) (hD:0 ≤ D) (hσ:0 ≤ σ)
    (hpartial : ∀ V,L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,(((n:ℝ)^(-σ):ℝ):ℂ)*g n‖ ≤ D*(L:ℝ)^(-σ):=by
  have hh:=ZdW g (fun n => (n:ℝ)^(-σ)) L R hD
    (fun n hn => Real.rpow_nonneg (by exact_mod_cast (hL.le.trans hn)) _)
    (by
      intro i hi j hj hij
      apply Real.rpow_le_rpow_of_nonpos
      · exact_mod_cast hL.trans_le hi
      · exact_mod_cast hij
      · linarith) hpartial
  simpa only [Complex.real_smul] using hh
end JointDickman
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate
namespace Problem337
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Finset Complex Problem337
noncomputable def Zat {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (k:ZMod q):ℂ:=
  (q:ℂ)⁻¹*ZMod.dft (fun n => χ n) k
lemma ZdY {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (k:ZMod q) :
    ‖Zat χ k‖ ≤ 1:=by
  have hsum : ‖ZMod.dft (fun n => χ n) k‖ ≤ (q:ℝ):=by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ n:ZMod q,‖ZMod.stdAddChar (-(n*k)) • χ n‖:=norm_sum_le _ _
      _ ≤ ∑ _n:ZMod q,(1:ℝ):=by
        apply sum_le_sum
        intro n _
        simpa [smul_eq_mul,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe] using χ.norm_le_one n
      _ = q:=by simp
  rw [Zat,norm_mul,norm_inv,Complex.norm_natCast]
  have hq:0 < (q:ℝ):=by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)).trans_eq
    (inv_mul_cancel₀ hq.ne')
lemma ZdZ {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (n:ZMod q) :
    χ n = ∑ k:ZMod q,Zat χ k*ZMod.stdAddChar (k*n):=by
  have h:=congrFun ((ZMod.dft (N:=q) (E:=ℂ)).symm_apply_apply (fun n => χ n)) n
  rw [ZMod.invDFT_apply] at h
  rw [←h,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Zat,smul_eq_mul]
  ring
lemma Zea {q:ℕ} [NeZero q] (k:ZMod q) (n:ℤ) :
    ZMod.stdAddChar (k*(n:ZMod q)) =
      Zab ((k.val:ℝ)/q*(n:ℝ)):=by
  conv_lhs => rw [←ZMod.natCast_zmod_val k]
  have he:(k.val:ZMod q)*(n:ZMod q) = ((k.val:ℤ)*n:ℤ):=by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold Zab
  congr 1
  push_cast
  ring
lemma Zeb (x y:ℝ) :
    Zab (x+y) = Zab x*Zab y:=
  ZdD x y
lemma Zec {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (S:Finset ℤ) (Z:ℝ) :
    (∑ n ∈ S,χ (n:ZMod q)*Zab (Z*Real.log (n:ℝ))) =
      ∑ k:ZMod q,Zat χ k *
        ∑ n ∈ S,Zab ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ)):=by
  conv_lhs => arg 2; ext n; rw [ZdZ χ (n:ZMod q),sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [Zea,Zeb,mul_assoc]
lemma Zed {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (S:Finset ℤ) (Z K:ℝ) (_hK:0 ≤ K)
    (hbound : ∀ a:ℝ,‖∑ n ∈ S,
      Zab (a*(n:ℝ)+Z*Real.log (n:ℝ))‖ ≤ K) :
    ‖∑ n ∈ S,χ (n:ZMod q)*Zab (Z*Real.log (n:ℝ))‖ ≤ (q:ℝ)*K:=by
  rw [Zec]
  calc
    _ ≤ ∑ k:ZMod q,‖Zat χ k *
        ∑ n ∈ S,Zab ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ))‖:=norm_sum_le _ _
    _ ≤ ∑ _k:ZMod q,K:=by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact (mul_le_mul (ZdY χ k)
        (hbound _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = (q:ℝ)*K:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Problem337
open scoped Topology
lemma Zee (t:ℝ) {n:ℤ} (hn:0 < n) :
    (n:ℂ)^(-((t:ℂ)*I)) =
      Zab ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hnC:(n:ℂ) ≠ 0:=by exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←Complex.ofReal_log hn0.le]
  unfold Zab
  congr 1
  push_cast
  field_simp
theorem Zef (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (t:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(1-δ):=by
  obtain ⟨A,δ,hA,hδ,hbound⟩:=Zbj B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro q _ χ t L R hlo hhi hL hR
  have he:(∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*
        Zab ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
    apply Finset.sum_congr rfl
    intro n hn
    have hLn:(L:ℝ) ≤ (n:ℝ):=by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0:(0:ℝ) < n:=hU.trans_le (hL.trans hLn)
    rw [Zee t (by exact_mod_cast hn0)]
  rw [he]
  have hh:=Zed χ (Finset.Icc L R) (-t/(2*Real.pi))
    (A*U^(1-δ)) (by positivity) (fun a => hbound a (-t/(2*Real.pi)) L R
      (by simpa only [neg_div,abs_neg] using hlo)
      (by simpa only [neg_div,abs_neg] using hhi) hL hR)
  simpa only [mul_assoc] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
lemma Zeg {q:ℕ} (χ:DirichletCharacter ℂ q)
    (σ t:ℝ) {n:ℤ} (hn:0 < n) :
    χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) =
      (((n:ℝ)^(-σ):ℝ):ℂ)*(χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))):=by
  have hnR:(0:ℝ) < n:=by exact_mod_cast hn
  rw [show -((σ:ℂ)+(t:ℂ)*I) = ((-σ:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring]
  rw [cpow_add _ _ (by exact_mod_cast (ne_of_gt hn))]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←ofReal_cpow hnR.le]
  ring
lemma Zeh {U L σ δ D:ℝ}
    (hU:1 ≤ U) (hUL:U ≤ L) (hσ:1 ≤ σ) (hD:0 ≤ D) :
    D*U^(1-δ)*L^(-σ) ≤ D*U^(-δ):=by
  have hL:0 < L:=lt_of_lt_of_le zero_lt_one (hU.trans hUL)
  have hw:L^(-σ) ≤ U^(-1:ℝ):=by
    exact (Real.rpow_le_rpow_of_exponent_le (hU.trans hUL) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hU) hUL (by norm_num))
  calc
    _ ≤ D*U^(1-δ)*U^(-1:ℝ):=mul_le_mul_of_nonneg_left hw (by positivity)
    _ = D*U^(-δ):=by rw [mul_assoc,←Real.rpow_add (by linarith)]; congr 2; ring
theorem Zei (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (σ t:ℝ) (L R:ℤ),1 ≤ σ →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(-δ):=by
  obtain ⟨A,δ,hA,hδ,hh⟩:=Zef B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with U hh hU
  intro q _ χ σ t L R hσ hlo hhi hL hR
  have hL0:0 < L:=by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hU.trans hL))
  have he:(∑ n ∈ Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) =
      ∑ n ∈ Icc L R,(((n:ℝ)^(-σ):ℝ):ℂ)*
        (χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))):=by
    apply sum_congr rfl
    intro n hn
    exact Zeg χ σ t (hL0.trans_le (mem_Icc.mp hn).1)
  rw [he]
  have hb:=ZdX
    (fun n => χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) L R hL0
    (D:=(q:ℝ)*A*U^(1-δ)) (by positivity) (by linarith:0 ≤ σ)
    (fun V _ hV => hh q χ t L V hlo hhi hL ((by exact_mod_cast hV:(V:ℝ) ≤ R).trans hR))
  exact hb.trans (Zeh hU hL hσ (by positivity))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zbs (f:ℤ → ℂ) {a b c:ℤ} (hab:a ≤ b) (hbc:b ≤ c) :
    (∑ n ∈ Ioc a b,f n)+(∑ n ∈ Ioc b c,f n) = ∑ n ∈ Ioc a c,f n:=by
  rw [←Ioc_union_Ioc_eq_Ioc hab hbc,sum_union]
  apply disjoint_left.mpr
  intro n hn hn'
  have:=mem_Ioc.mp hn
  have:=mem_Ioc.mp hn'
  omega
lemma Zej (f:ℤ → ℂ) {N:ℤ} (hN:0 < N)
    {D δ:ℝ} (hD:0 ≤ D) (hδ:0 < δ) (K:ℕ)
    (hblock : ∀ j < K,
      ‖∑ n ∈ Ioc ((2:ℤ)^j*N) ((2:ℤ)^(j+1)*N),f n‖ ≤
        D*(((2:ℝ)^j*(N:ℝ))^(-δ))) :
    ‖∑ n ∈ Ioc N ((2:ℤ)^K*N),f n‖ ≤ D*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)):=by
  have hN' : (0:ℝ) < N:=by exact_mod_cast hN
  let r:ℝ:=(2:ℝ)^(-δ)
  have hr0:0 ≤ r:=Real.rpow_nonneg (by norm_num) _
  have hr1:r < 1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he (j:ℕ):((2:ℝ)^j*(N:ℝ))^(-δ) = (N:ℝ)^(-δ)*r^j:=by
    rw [Real.mul_rpow (by positivity) hN'.le,Real.rpow_pow_comm (by norm_num)]
    exact mul_comm _ _
  have hb (J:ℕ) (hJK:J ≤ K) :
      ‖∑ n ∈ Ioc N ((2:ℤ)^J*N),f n‖ ≤ D*(N:ℝ)^(-δ)*(∑ j ∈ range J,r^j):=by
    induction J with
    | zero => simp
    | succ J ih =>
      have hpow:N ≤ (2:ℤ)^J*N:=by nlinarith [one_le_pow₀ (by norm_num:(1:ℤ) ≤ 2) (n:=J)]
      have hnext:(2:ℤ)^J*N ≤ (2:ℤ)^(J+1)*N:=by rw [pow_succ]; nlinarith [pow_pos (by norm_num:(0:ℤ) < 2) J]
      rw [←Zbs f hpow hnext]
      calc
        _ ≤ ‖∑ n ∈ Ioc N ((2:ℤ)^J*N),f n‖ + ‖∑ n ∈ Ioc ((2:ℤ)^J*N) ((2:ℤ)^(J+1)*N),f n‖:=norm_add_le _ _
        _ ≤ D*(N:ℝ)^(-δ)*(∑ j ∈ range J,r^j)+D*(((2:ℝ)^J*(N:ℝ))^(-δ)):=
          add_le_add (ih (by omega)) (hblock J (by omega))
        _ = _:=by rw [he,sum_range_succ]; ring
  have hgeom:(∑ j ∈ range K,r^j) ≤ 1/(1-r):=by
    apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
    have hh:=geom_sum_mul r K
    nlinarith [pow_nonneg hr0 K]
  calc
    _ ≤ D*(N:ℝ)^(-δ)*(∑ j ∈ range K,r^j):=hb K le_rfl
    _ ≤ D*(N:ℝ)^(-δ)*(1/(1-r)):=mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _:=by dsimp [r]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset LargePrimeGaps
lemma Zbt {E:Type*} [AddCommMonoid E] (f:ℤ → E) (a b:ℕ) :
    (∑ n ∈ Icc a b,f (n:ℤ)) = ∑ n ∈ Icc (a:ℤ) (b:ℤ),f n:=by
  apply sum_bij (fun (n:ℕ) _ => (n:ℤ))
  · intro n hn
    exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hn).1,
      by exact_mod_cast (mem_Icc.mp hn).2⟩
  · intro n _ m _ h
    exact_mod_cast h
  · intro m hm
    have hm0:0 ≤ m:=(Nat.cast_nonneg a).trans (mem_Icc.mp hm).1
    refine ⟨m.toNat,mem_Icc.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hm0⟩
    · exact_mod_cast (show (a:ℤ) ≤ (m.toNat:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).1)
    · exact_mod_cast (show (m.toNat:ℤ) ≤ (b:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).2)
  · intro n hn
    rfl
lemma Zek {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) (s:ℂ) (hs:1 ≤ s.re)
    (hs2:s.re ≤ 2) (N:ℕ) (hN:1 ≤ N) (ht : |s.im| ≤ N) :
    ‖χ.LFunction s - ∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-s)‖ ≤ 4*((q:ℝ)+1):=by
  have hs0:0 < s.re:=by linarith
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hN0:(0:ℝ) < N:=by linarith
  let A:=Zac (Zaf (fun n => χ (n:ZMod q))) 0
  have he:=Zbn (Zbo (fun n => χ (n:ZMod q)))
    (D:=(q:ℝ)+1) (by positivity) (fun t _ => Zas hχ t) hN hs0
  rw [Zbq hχ hs0] at he
  simp only [zero_mul,sub_zero] at he
  have hp:(∑ n ∈ Icc 1 N,Zaf (fun n => χ (n:ZMod q)) n*(n:ℂ)^(-s)) =
      ∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-s):=by
    apply sum_congr rfl
    intro n hn
    have hn0:n ≠ 0:=by have:=(mem_Icc.mp hn).1; omega
    simp [Zaf,hn0]
  rw [hp] at he
  have htbound:=Zbl hN0 (by positivity:(0:ℝ) ≤ q+1)
    (Zay _ (0:ℂ))
    (fun t (_:(N:ℝ) < t) => Zas hχ t) hs0
  have hpow:(N:ℝ)^(-s.re) ≤ (N:ℝ)⁻¹:=by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hNR (show -s.re ≤ -1 by linarith)
  have hnorm : ‖s‖ ≤ 2+(N:ℝ):=by
    have hh:=Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at hh
    linarith
  have htail : ‖Zae A N s‖ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹:=by
    exact htbound.trans (by
      calc
        _ ≤ ((q:ℝ)+1)*(N:ℝ)^(-s.re):=div_le_self (by positivity) hs
        _ ≤ _:=mul_le_mul_of_nonneg_left hpow (by positivity))
  have hc : ‖A N*(N:ℂ)^(-s)‖ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹:=by
    rw [norm_mul,show (N:ℂ) = ((N:ℝ):ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0,neg_re]
    exact mul_le_mul (Zas hχ N) hpow (by positivity) (by positivity)
  have herr:χ.LFunction s - ∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-s) =
      -(A N*(N:ℂ)^(-s))+s*Zae A N s:=by
    dsimp [A]
    rw [he]
    abel
  rw [herr]
  calc
    _ ≤ ‖A N*(N:ℂ)^(-s)‖ + ‖s‖*‖Zae A N s‖:=by
      simpa only [norm_neg,norm_mul] using norm_add_le (-(A N*(N:ℂ)^(-s))) (s*Zae A N s)
    _ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹+(2+(N:ℝ))*(((q:ℝ)+1)*(N:ℝ)⁻¹):=
      add_le_add hc (mul_le_mul hnorm htail (norm_nonneg _) (by positivity))
    _ ≤ 4*((q:ℝ)+1):=by
      have hNi:(N:ℝ)*(N:ℝ)⁻¹ = 1:=mul_inv_cancel₀ hN0.ne'
      have hile:(N:ℝ)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hNR
      nlinarith [Nat.cast_nonneg (α:=ℝ) q]
lemma Zel {q:ℕ} (χ:DirichletCharacter ℂ q)
    (s:ℂ) (hs:1 ≤ s.re) (N:ℕ) :
    ‖∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-s)‖ ≤ 1+Real.log N:=by
  calc
    _ ≤ ∑ n ∈ Icc 1 N,‖χ (n:ZMod q)*(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N,(n:ℝ)⁻¹:=by
      apply sum_le_sum
      intro n hn
      have hn1:(1:ℝ) ≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
      rw [norm_mul,show (n:ℂ) = ((n:ℝ):ℂ) by simp,
        norm_cpow_eq_rpow_re_of_pos (by linarith),neg_re]
      exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
        (by simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show -s.re ≤ -1 by linarith))
    _ = (harmonic N:ℝ):=by simp [harmonic_eq_sum_Icc]
    _ ≤ _:=harmonic_le_one_add_log N
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
lemma ZaL (a b:ℤ):Ioc a b = Icc (a+1) b:=by
  ext n
  simp only [mem_Ioc,mem_Icc]
  omega
theorem Zem (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ U₀:ℝ,0 < A ∧ 0 < δ ∧ 1 ≤ U₀ ∧
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (σ t:ℝ) (N:ℤ) (K:ℕ),
        U₀ ≤ (N:ℝ) → 1 ≤ σ →
        ((2:ℝ)^K*(N:ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (N:ℝ)^B →
        ‖∑ n ∈ Ioc N ((2:ℤ)^K*N),χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          ((q:ℝ)*A)*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)):=by
  obtain ⟨A,δ,hA,hδ,hh⟩:=Zei B hB
  obtain ⟨U₀,hU₀⟩:=eventually_atTop.mp hh
  refine ⟨A,δ,max 1 U₀,hA,hδ,le_max_left _ _,?_⟩
  intro q _ χ σ t N K hN hσ hlo hhi
  have hN1:(1:ℝ) ≤ N:=(le_max_left _ _).trans hN
  have hN0:0 < N:=by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  apply Zej _ hN0 (by positivity) hδ
  intro j hj
  have hNj:(N:ℝ) ≤ (2:ℝ)^j*(N:ℝ):=by
    nlinarith [one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2) (n:=j)]
  have hUj:U₀ ≤ (2:ℝ)^j*(N:ℝ):=((le_max_right _ _).trans hN).trans hNj
  have hpow:(2:ℝ)^j*(N:ℝ) ≤ (2:ℝ)^K*(N:ℝ):=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj.le) (by linarith)
  rw [ZaL]
  have hc:=hU₀ _ hUj q χ σ t (((2:ℤ)^j*N)+1) ((2:ℤ)^(j+1)*N) hσ
    ((Real.rpow_le_rpow (by positivity) hpow (by norm_num)).trans hlo)
    (hhi.trans (Real.rpow_le_rpow (by linarith) hNj (by linarith)))
    (by push_cast; linarith)
    (by push_cast; rw [pow_succ]; ring_nf; exact le_rfl)
  simpa only [mul_assoc] using hc
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem Zen {B:ℝ} (hB:2 ≤ B) (U₀:ℝ) :
    ∀ᶠ T:ℝ in atTop,∃ N K:ℕ,
      1 ≤ N ∧ U₀ ≤ (N:ℝ) ∧ (N:ℝ) ≤ T ∧
      Real.log N ≤ Real.log 2+(1/B)*Real.log T ∧
      T ≤ (2:ℝ)^K*(N:ℝ) ∧ (2:ℝ)^K*(N:ℝ) ≤ 2*T ∧
      ((2:ℝ)^K*(N:ℝ))^(1/2:ℝ) ≤ T/(2*Real.pi) ∧
      T/(2*Real.pi) ≤ (N:ℝ)^B:=by
  have hB0:0 < B:=by linarith
  have hε:0 < 1/B:=one_div_pos.mpr hB0
  have hε1:1/B < 1:=(div_lt_one hB0).mpr (by linarith)
  have hpower:=(tendsto_rpow_atTop hε).eventually_ge_atTop U₀
  have hgap:=(tendsto_rpow_atTop (show 0 < 1-1/B by linarith)).eventually_ge_atTop 2
  filter_upwards [hpower,hgap,eventually_ge_atTop (max 1 (8*Real.pi^2))] with T hp hg hT
  have hT1:1 ≤ T:=(le_max_left _ _).trans hT
  have hT0:0 < T:=by linarith
  have hx:1 ≤ T^(1/B):=Real.one_le_rpow hT1 hε.le
  let N:ℕ:=⌈T^(1/B)⌉₊
  have hNl:T^(1/B) ≤ (N:ℝ):=Nat.le_ceil _
  have hNu:(N:ℝ) ≤ 2*T^(1/B):=by
    have hh:=Nat.ceil_lt_add_one (Real.rpow_nonneg hT0.le (1/B))
    dsimp [N]
    linarith
  have hpow:T^(1/B)*T^(1-1/B) = T:=by
    rw [←Real.rpow_add hT0]
    simp
  have hNT:(N:ℝ) ≤ T:=hNu.trans (by nlinarith [Real.rpow_pos_of_pos hT0 (1/B)])
  have hN0:(0:ℝ) < N:=lt_of_lt_of_le (by positivity:0 < T^(1/B)) hNl
  have hN1:1 ≤ N:=by exact_mod_cast hx.trans hNl
  obtain ⟨k,hk,hk'⟩:=exists_nat_pow_near ((one_le_div hN0).mpr hNT) (by norm_num:(1:ℝ) < 2)
  have hcap:(2:ℝ)^(k+1)*(N:ℝ) ≤ 2*T:=by
    rw [pow_succ]
    have hh:=(le_div_iff₀ hN0).mp hk
    linarith
  have hcover:T ≤ (2:ℝ)^(k+1)*(N:ℝ):=((div_lt_iff₀ hN0).mp hk').le
  refine ⟨N,k+1,hN1,hp.trans hNl,hNT,?_,hcover,hcap,?_,?_⟩
  · calc
      Real.log N ≤ Real.log (2*T^(1/B)):=Real.log_le_log hN0 hNu
      _ = _:=by rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hT0]
  · rw [←Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hlarge:8*Real.pi^2 ≤ T:=(le_max_right _ _).trans hT
    have hsq:2*T ≤ (T/(2*Real.pi))^2:=by
      have hpi:=Real.pi_pos
      rw [div_pow]
      apply (le_div_iff₀ (sq_pos_of_pos (show 0 < 2*Real.pi by positivity))).mpr
      nlinarith [mul_nonneg hT0.le (sub_nonneg.mpr hlarge)]
    exact hcap.trans hsq
  · calc
      T/(2*Real.pi) ≤ T:=div_le_self hT0.le (by nlinarith [Real.pi_gt_three])
      _ = (T^(1/B))^B:=by rw [←Real.rpow_mul hT0.le,one_div_mul_cancel hB0.ne',Real.rpow_one]
      _ ≤ (N:ℝ)^B:=Real.rpow_le_rpow (by positivity) hNl hB0.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem Zeo {v:ℂ} {r:ℝ} (hr:r < 1) (hv : ‖v‖ ≤ r) :
    ‖Complex.log (1+v)-v‖ ≤ ‖v‖^2/(1-r):=by
  have hv1 : ‖v‖ < 1:=hv.trans_lt hr
  have hinv:(1-‖v‖)⁻¹ ≤ (1-r)⁻¹:=inv_anti₀ (by linarith) (by linarith)
  calc
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹/2:=Complex.norm_log_one_add_sub_self_le hv1
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹:=div_le_self (by positivity) (by norm_num)
    _ ≤ ‖v‖^2*(1-r)⁻¹:=mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = _:=rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def Zad {q:ℕ} (χ:DirichletCharacter ℂ q)
    (s:ℂ) (p:Nat.Primes):ℂ:=χ (p.val:ZMod q)*(p.val:ℂ)^(-s)
theorem Zbu {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (p:Nat.Primes) :
    ‖Zad χ s p‖ ≤ ‖(p.val:ℂ)^(-s)‖:=by
  rw [Zad,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def Zaz {q:ℕ} (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  ∑' p:Nat.Primes,-Complex.log (1-Zad χ s p)
theorem Zep {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re) :
    Summable (fun p:Nat.Primes => -Complex.log (1-Zad χ s p)):=by
  convert! (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1
theorem Zeq {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re):Complex.exp (Zaz χ s) = χ.LFunction s:=by
  rw [χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_eulerProduct_exp_log hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
noncomputable def Zam {q:ℕ}
    (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  ∑' p:Nat.Primes,Zad χ s p
noncomputable def Zau:ℝ:=
  ∑' p:Nat.Primes,2*(p.val:ℝ)^(-2:ℝ)
theorem ZaM {q:ℕ}
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    Summable (fun p:Nat.Primes => Zad χ s p):=by
  apply Summable.of_norm
  convert! (summable_dirichletSummand χ hs).subtype Nat.Prime using 1
theorem Zer {q:ℕ}
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    ‖Zaz χ s - Zam χ s‖ ≤
      Zau:=by
  have hsum:Summable (fun p:Nat.Primes => 2*(p.val:ℝ)^(-2:ℝ)):=
    ((Real.summable_nat_rpow.mpr (by norm_num:(-2:ℝ) < -1)).subtype Nat.Prime).mul_left 2
  have hpoint (p:Nat.Primes) :
      ‖-Complex.log (1-Zad χ s p)-Zad χ s p‖ ≤
        2*(p.val:ℝ)^(-2:ℝ):=by
    have hhalf : ‖Zad χ s p‖ ≤ 1/2:=
      (Zbu χ p).trans (Complex.norm_prime_cpow_le_one_half p hs)
    have hnorm : ‖Zad χ s p‖ ≤ (p.val:ℝ)^(-1:ℝ):=by
      calc
        _ ≤ ‖(p.val:ℂ)^(-s)‖:=Zbu χ p
        _ = (p.val:ℝ)^(-s.re):=by
          rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
        _ ≤ _:=Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast p.property.one_le) (by linarith)
    have hlog:=Zeo (by norm_num:(1/2:ℝ) < 1)
      (show ‖-Zad χ s p‖ ≤ 1/2 by simpa using hhalf)
    have he : -Complex.log (1-Zad χ s p)-Zad χ s p =
        -(Complex.log (1+(-Zad χ s p))-(-Zad χ s p)):=by
      simp only [sub_eq_add_neg]; ring
    rw [he,norm_neg]
    calc
      _ ≤ ‖Zad χ s p‖^2/(1-(1/2:ℝ)):=by simpa using hlog
      _ ≤ ((p.val:ℝ)^(-1:ℝ))^2/(1-(1/2:ℝ)):=by gcongr
      _ = 2*(p.val:ℝ)^(-2:ℝ):=by
        rw [←Real.rpow_mul_natCast (by positivity)]
        norm_num
        ring
  rw [Zaz,Zam,
    ←Summable.tsum_sub (Zep χ hs)
      (ZaM χ hs)]
  have herror:=hsum.of_norm_bounded hpoint
  exact (norm_tsum_le_tsum_norm herror.norm).trans
    (herror.norm.tsum_le_tsum hpoint hsum)
theorem Zes {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    (Zaz χ s).re = Real.log ‖χ.LFunction s‖:=by
  rw [←Zeq χ hs,Complex.norm_exp,Real.log_exp]
theorem Zbv {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    |(Zam χ s).re - Real.log ‖χ.LFunction s‖| ≤
      Zau:=by
  rw [←Zes χ hs,abs_sub_comm]
  exact (Complex.abs_re_le_norm (Zaz χ s-Zam χ s)).trans
    (Zer χ hs)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset
open scoped BigOperators
theorem Zet {ι:Type*} (S:Finset ι) (a b v:ι → ℝ)
    (hb:Summable b) (hb0 : ∀ i,0 ≤ b i)
    (hv : ∀ i,|v i| ≤ 1) (hba : ∀ i ∈ S,b i ≤ a i) :
    2*(∑ i ∈ S,b i) - ∑' i,b i - ∑' i,v i*b i ≤
      ∑ i ∈ S,(1-v i)*a i:=by
  have hprod:Summable (fun i => v i*b i):=hb.of_norm_bounded
    (fun i => by rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hb0 i)]
                 exact mul_le_of_le_one_left (hb0 i) (hv i))
  have hp : ∀ i,0 ≤ b i+v i*b i:=by
    intro i
    have h:=(abs_le.mp (hv i)).1
    nlinarith [hb0 i]
  have hsum:=(hb.add hprod).sum_le_tsum S (fun i _ => hp i)
  rw [Summable.tsum_add hb hprod,sum_add_distrib] at hsum
  have hlocal:(∑ i ∈ S,b i) - (∑ i ∈ S,v i*b i) ≤
      ∑ i ∈ S,(1-v i)*a i:=by
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have h:=(abs_le.mp (hv i)).2
    nlinarith [hba i hi]
  linarith
noncomputable def Zao {q:ℕ} (χ:DirichletCharacter ℂ q)
    (t:ℝ) (p:Nat.Primes):ℂ:=
  χ (p.val:ZMod q)*Complex.exp (-((t*Real.log p.val:ℝ):ℂ)*Complex.I)
theorem Zeu {q:ℕ} (χ:DirichletCharacter ℂ q)
    (t:ℝ) (p:Nat.Primes) : ‖Zao χ t p‖ ≤ 1:=by
  rw [Zao,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_im,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_sub,neg_zero,Real.exp_zero,mul_one]
  exact χ.norm_le_one (p.val:ZMod q)
theorem Zbw {q:ℕ} (χ:DirichletCharacter ℂ q)
    (σ t:ℝ) (p:Nat.Primes) :
    Zad χ ((σ:ℂ)+(t:ℂ)*I) p =
      Zao χ t p*((p.val:ℝ)^(-σ):ℝ):=by
  have hp:(0:ℝ) < p.val:=by exact_mod_cast p.property.pos
  have hpC:(p.val:ℂ) ≠ 0:=by exact_mod_cast p.property.ne_zero
  rw [Zad,Complex.cpow_def_of_ne_zero hpC]
  rw [show (p.val:ℂ) = ((p.val:ℝ):ℂ) by simp,
    ←Complex.ofReal_log hp.le]
  have he:(Real.log (p.val:ℝ):ℂ)*(-((σ:ℂ)+(t:ℂ)*I)) =
      -((t*Real.log p.val:ℝ):ℂ)*I+((Real.log p.val*(-σ):ℝ):ℂ):=by
    push_cast; ring
  rw [he,Complex.exp_add,←Complex.ofReal_exp,←Real.rpow_def_of_pos hp]
  simp only [Zao]
  ring
noncomputable def primeCutoff (X:ℝ):Finset Nat.Primes:=
  (Icc 2 ⌊X⌋₊).subtype Nat.Prime
theorem ZaN (f:ℕ → ℝ) (X:ℝ) :
    (∑ p ∈ primeCutoff X,f p.val) = ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,f p:=by
  exact sum_subtype_eq_sum_filter f
theorem Zev {q:ℕ} (χ:DirichletCharacter ℂ q)
    (X t:ℝ) :
    PublishedInputs.Zax (Zar χ) X t =
      ∑ p ∈ primeCutoff X,(1-(Zao χ t p).re)/(p.val:ℝ):=by
  unfold PublishedInputs.Zax
  rw [←ZaN]
  apply sum_congr rfl
  intro p _
  rw [ZdG χ p.property]
  rfl
theorem Zew {q:ℕ} (χ:DirichletCharacter ℂ q)
    (X t:ℝ) {σ:ℝ} (hσ:1 < σ) :
    2*(∑ p ∈ primeCutoff X,(p.val:ℝ)^(-σ)) -
      (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) -
      (Zam χ ((σ:ℂ)+(t:ℂ)*I)).re ≤
      PublishedInputs.Zax (Zar χ) X t:=by
  have hs:1 < ((σ:ℂ)+(t:ℂ)*I).re:=by simpa using hσ
  have hb:Summable (fun p:Nat.Primes => (p.val:ℝ)^(-σ)):=
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime
  have hlin:(∑' p:Nat.Primes,(Zao χ t p).re*(p.val:ℝ)^(-σ)) =
      (Zam χ ((σ:ℂ)+(t:ℂ)*I)).re:=by
    rw [Zam,Complex.re_tsum (ZaM χ hs)]
    apply tsum_congr
    intro p
    rw [Zbw,Complex.mul_re]
    simp
  rw [Zev]
  simp_rw [div_eq_mul_inv]
  rw [←hlin]
  apply Zet (primeCutoff X)
    (fun p => (p.val:ℝ)⁻¹) (fun p => (p.val:ℝ)^(-σ))
    (fun p => (Zao χ t p).re) hb
    (fun _ => by positivity)
    (fun p => (Complex.abs_re_le_norm _).trans (Zeu χ t p))
  intro p _
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.property.one_le) (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zex {p δ:ℝ} (hp:1 ≤ p) (_hδ:0 ≤ δ) :
    p⁻¹ - p^(-(1+δ)) ≤ δ*(Real.log p/p):=by
  have hp0:0 < p:=by linarith
  have he:=Real.add_one_le_exp (-(δ*Real.log p))
  have hr:p^(-(1+δ)) = p⁻¹*Real.exp (-(δ*Real.log p)):=by
    rw [show -(1+δ) = -1 + -δ by ring,Real.rpow_add hp0,Real.rpow_neg_one,
      Real.rpow_def_of_pos hp0]
    congr 2
    ring
  rw [hr]
  have hm:=mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp0.le)
  change p⁻¹*(-(δ*Real.log p)+1) ≤ p⁻¹*Real.exp (-(δ*Real.log p)) at hm
  rw [div_eq_mul_inv]
  nlinarith
lemma Zey {X:ℝ} (hX:1 ≤ X) :
    (∑ p ∈ primeCutoff X,Real.log p.val/(p.val:ℝ)) ≤
      Real.log X+(Real.log 4+4):=by
  rw [ZaN (fun p:ℕ => Real.log (p:ℝ)/(p:ℝ)),ZaD,
    Erdos970.Mertens.ZaF]
  linarith [Erdos970.Mertens.E₁p.le hX]
lemma Zez {X δ:ℝ} (hX:1 ≤ X) (hδ:0 ≤ δ) :
    (∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X,(p.val:ℝ)^(-(1+δ))) ≤
      δ*(Real.log X+(Real.log 4+4)):=by
  calc
    _ = ∑ p ∈ primeCutoff X,((p.val:ℝ)⁻¹-(p.val:ℝ)^(-(1+δ))):=by
      rw [sum_sub_distrib]
    _ ≤ ∑ p ∈ primeCutoff X,δ*(Real.log p.val/(p.val:ℝ)):=by
      apply sum_le_sum
      intro p _
      exact Zex (by exact_mod_cast p.property.one_le) hδ
    _ = δ*∑ p ∈ primeCutoff X,Real.log p.val/(p.val:ℝ):=by rw [mul_sum]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Zey hX) hδ
lemma ZeA {X:ℝ} (hX:2 ≤ X) :
    (∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X,(p.val:ℝ)^(-(1+1/Real.log X))) ≤
      1+(Real.log 4+4)/Real.log 2:=by
  have hlog:0 < Real.log X:=Real.log_pos (by linarith)
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hC:0 ≤ Real.log 4+4:=by positivity
  calc
    _ ≤ (1/Real.log X)*(Real.log X+(Real.log 4+4)):=
      Zez (by linarith) (by positivity)
    _ = 1+(Real.log 4+4)/Real.log X:=by field_simp
    _ ≤ _:=add_le_add_right (div_le_div_of_nonneg_left hC hlog2
      (Real.log_le_log (by norm_num) hX)) _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def Zan (s:ℂ):ℂ:=
  if s = 1 then 1 else (s-1)*riemannZeta s
@[simp] theorem ZeB:Zan 1 = 1:=by simp [Zan]
theorem ZaO {s:ℂ} (hs:s ≠ 1):Zan s = (s-1)*riemannZeta s:=by
  simp only [Zan,hs,ite_false]
theorem ZeC:ContinuousAt Zan 1:=by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,ZeB]
  apply riemannZeta_residue_one.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (ZaO hs).symm
theorem Zbx {s:ℂ} (hs:s ≠ 1) :
    DifferentiableAt ℂ Zan s:=by
  have heq:Zan =ᶠ[𝓝 s] (fun t => (t-1)*riemannZeta t):=by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact ZaO ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq heq
theorem ZeD:AnalyticAt ℂ Zan 1:=by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ ZeC
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Zbx hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
theorem ZeE:Differentiable ℂ Zan:=by
  intro s
  by_cases hs:s = 1
  · subst s
    exact ZeD.differentiableAt
  · exact Zbx hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set Complex
theorem ZeF : ∃ C:ℝ,0 < C ∧
    ∀ s:ℂ,‖s‖ ≤ 6 → s ≠ 1 → ‖riemannZeta s‖ ≤ C/‖s-1‖:=by
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:ℂ) 6).exists_bound_of_continuousOn
    ZeE.continuous.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun s hs hs1 => ?_⟩
  have hbound:=hC s (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs)
  rw [ZaO hs1,norm_mul] at hbound
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr
  calc
    _ = ‖s-1‖*‖riemannZeta s‖:=mul_comm _ _
    _ ≤ C:=hbound
    _ ≤ max C 1:=le_max_left _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset
lemma ZeG {σ:ℝ} (hσ:1 < σ) :
    (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) ≤
      Real.log ‖riemannZeta (σ:ℂ)‖+Zau:=by
  let χ:DirichletCharacter ℂ 1:=1
  have hs:1 < (σ:ℂ).re:=hσ
  have hlin:(Zam χ (σ:ℂ)).re =
      ∑' p:Nat.Primes,(p.val:ℝ)^(-σ):=by
    rw [Zam,Complex.re_tsum (ZaM χ hs)]
    apply tsum_congr
    intro p
    have hp:=Zbw χ σ 0 p
    have hpone:(p.val:ZMod 1) = 1:=Subsingleton.elim _ _
    simpa [Zao,χ,hpone] using congrArg Complex.re hp
  have h:=(abs_le.mp (Zbv χ hs)).2
  rw [hlin] at h
  simpa using (show (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) ≤
    Real.log ‖χ.LFunction (σ:ℂ)‖+Zau by linarith)
lemma ZeH : ∃ C:ℝ,∀ X:ℝ,Real.exp 1 ≤ X →
    (∑' p:Nat.Primes,(p.val:ℝ)^(-(1+1/Real.log X))) ≤
      Real.log (Real.log X)+C:=by
  obtain ⟨K,hK,hbound⟩:=ZeF
  refine ⟨Real.log K+Zau,?_⟩
  intro X hX
  have hX0:0 < X:=(Real.exp_pos 1).trans_le hX
  have hlog1:1 ≤ Real.log X:=by
    simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog:0 < Real.log X:=by linarith
  let σ:ℝ:=1+1/Real.log X
  have hσ:1 < σ:=by dsimp [σ]; linarith [one_div_pos.mpr hlog]
  have hσ2:σ ≤ 2:=by
    dsimp [σ]
    have:=(div_le_one hlog).mpr hlog1
    linarith
  have hsne:(σ:ℂ) ≠ 1:=by
    intro h
    have:=congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.one_re] at this
    linarith
  have hζ:=hbound (σ:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith:0<σ)]; linarith) hsne
  have hnorm : ‖(σ:ℂ)-1‖ = 1/Real.log X:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by dsimp [σ]; positivity:0<σ-1)]
    dsimp [σ]
    ring
  rw [hnorm] at hζ
  have hζ' : ‖riemannZeta (σ:ℂ)‖ ≤ K*Real.log X:=by
    convert! hζ using 1; field_simp
  have hz0:0 < ‖riemannZeta (σ:ℂ)‖:=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ)
  have hlogbound:=Real.log_le_log hz0 hζ'
  rw [Real.log_mul hK.ne' hlog.ne'] at hlogbound
  have h:=ZeG hσ
  dsimp [σ] at h hlogbound
  linarith
lemma ZeI : ∃ C:ℝ,∀ X:ℝ,2 ≤ X →
    Real.log (Real.log X)-C ≤ ∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹:=by
  obtain ⟨C,hC⟩:=Erdos970.Mertens.ZbX
  refine ⟨C,?_⟩
  intro X hX
  have h:=(abs_le.mp (hC X hX)).1
  rw [ZaN (fun p:ℕ => (p:ℝ)⁻¹),ZaD]
  simp only [one_div] at h
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
theorem ZeJ : ∃ C:ℝ,
    ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
      (X:ℝ),max 2 (Real.exp 1) ≤ X → ∀ t:ℝ,
      Real.log (Real.log X) -
        Real.log ‖χ.LFunction ((1+1/Real.log X:ℝ)+(t:ℂ)*I)‖ - C ≤
        PublishedInputs.Zax (Zar χ) X t:=by
  obtain ⟨K,hK⟩:=ZeH
  obtain ⟨M,hM⟩:=ZeI
  let E:ℝ:=1+(Real.log 4+4)/Real.log 2
  refine ⟨2*M+2*E+K+Zau,?_⟩
  intro q _ χ X hX t
  have hX2:2 ≤ X:=(le_max_left _ _).trans hX
  have hXe:Real.exp 1 ≤ X:=(le_max_right _ _).trans hX
  have hlog:0 < Real.log X:=Real.log_pos (by linarith)
  have hs:1 < 1+1/Real.log X:=by linarith [one_div_pos.mpr hlog]
  have hdist:=Zew χ X t hs
  have hmass:=hM X hX2
  have hdamp:=ZeA hX2
  have htotal:=hK X hXe
  have hsC:1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re:=by simpa using hs
  have hlinear:=(abs_le.mp (Zbv χ hsC)).2
  dsimp [E]
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
theorem ZeK {B:ℝ} (hB:2 ≤ B)
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,∀ t σ:ℝ,
      |t| = T → 1 ≤ σ → σ ≤ 2 →
      ‖χ.LFunction ((σ:ℂ)+(t:ℂ)*I)‖ ≤ (1/B)*Real.log T+C:=by
  obtain ⟨A,δ,U₀,hA,hδ,hU₀,hmid⟩:=Zem B (by linarith)
  have hden:0 < 1-(2:ℝ)^(-δ):=sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let C:ℝ:=1+Real.log 2+4*((q:ℝ)+1)+((q:ℝ)*A)/(1-(2:ℝ)^(-δ))
  have hC:0 < C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [Zen hB U₀] with T hscale
  intro t σ ht hσ hσ2
  obtain ⟨N,K,hN,hNU,hNT,hlog,hcover,hcap,hlo,hhi⟩:=hscale
  let M:ℕ:=2^K*N
  have hNM:N ≤ M:=by
    dsimp [M]
    nlinarith [one_le_pow₀ (by norm_num:(1:ℕ) ≤ 2) (n:=K)]
  have hM:1 ≤ M:=hN.trans hNM
  have hMR:(M:ℝ) = (2:ℝ)^K*(N:ℝ):=by simp [M]
  have hMI:(M:ℤ) = (2:ℤ)^K*(N:ℤ):=by simp [M]
  have hN0:(0:ℝ) < N:=by exact_mod_cast (zero_lt_one.trans_le hN)
  have hfreq : |t/(2*Real.pi)| = T/(2*Real.pi):=by
    rw [abs_div,abs_of_pos (by positivity:0 < 2*Real.pi),ht]
  have hsre:((σ:ℂ)+(t:ℂ)*I).re = σ:=by simp
  have hsim:((σ:ℂ)+(t:ℂ)*I).im = t:=by simp
  have htail:=Zek χ hχ ((σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ) (by simpa only [hsre] using hσ2) M hM
    (by simpa only [hsim,ht,hMR] using hcover)
  have hmiddle:=hmid q χ σ t (N:ℤ) K (by exact_mod_cast hNU) hσ
    (by simpa only [Int.cast_natCast,hfreq] using hlo)
    (by simpa only [Int.cast_natCast,hfreq] using hhi)
  have hpow:(N:ℝ)^(-δ) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hN) (by linarith)
  have hmiddle' : ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ),
      χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ ((q:ℝ)*A)/(1-(2:ℝ)^(-δ)):=by
    rw [hMI]
    exact hmiddle.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow) hden.le)
  let f:ℤ → ℂ:=fun n => χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))
  have hsplit:(∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))+
      (∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n) =
      ∑ n ∈ Icc 1 M,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)):=by
    have hh:=Zbs f (a:=0) (b:=N) (c:=M)
      (by exact_mod_cast (Nat.zero_le N)) (by exact_mod_cast hNM)
    rw [ZaL 0,ZaL 0] at hh
    simp only [zero_add] at hh
    have heN:=Zbt f 1 N
    have heM:=Zbt f 1 M
    simp only [Nat.cast_one] at heN heM
    rw [←heN,←heM] at hh
    simpa [f] using hh
  have hhead:=Zel χ ((σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ) N
  have hfull:=norm_add_le
    (χ.LFunction ((σ:ℂ)+(t:ℂ)*I)-∑ n ∈ Icc 1 M,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Icc 1 M,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
  rw [sub_add_cancel] at hfull
  have htail' : ‖χ.LFunction ((σ:ℂ)+(t:ℂ)*I) -
      ((∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) +
      ∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n)‖ ≤ 4*((q:ℝ)+1):=by
    rw [hsplit]
    exact htail
  rw [←hsplit] at hfull
  have hsum:=norm_add_le
    (∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n)
  change ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n‖ ≤ _ at hmiddle'
  dsimp only [C]
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
lemma ZeL {A:ℝ} (hA:0 ≤ A)
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) :
    ∃ K:ℝ,0 < K ∧ ∀ X:ℝ,Real.exp 1 ≤ X → ∀ t:ℝ,
      |t| ≤ (Real.log X)^A →
      ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
        K*(Real.log X)^(1/4:ℝ):=by
  let ε:ℝ:=1/(8*(A+1))
  have hε:0 < ε:=by dsimp [ε]; positivity
  have hε1:ε ≤ 1/2:=by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity:0<8*(A+1))).mpr
    linarith
  have hAε:A*(2*ε) ≤ (1/4:ℝ):=by
    dsimp [ε]
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<4)).mpr
    have he:A*(2*(1/(8*(A+1))))*4 = A/(A+1):=by
      field_simp
      ring
    rw [he]
    exact (div_le_one (by positivity:0< A+1)).mpr (by linarith)
  obtain ⟨K,hK,hbound⟩:=LargePrimeGaps.LFunction_norm_small_power hε hε1
  refine ⟨K*(5*(q+2:ℝ))^(2*ε),by positivity,?_⟩
  intro X hX t ht
  have hlog1:1 ≤ Real.log X:=by
    simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog:0 < Real.log X:=by linarith
  have hp:1 ≤ (Real.log X)^A:=Real.one_le_rpow hlog1 hA
  have hσ:0 < 1+1/Real.log X:=by positivity
  have hσ2:1+1/Real.log X ≤ 2:=by
    have h:=(div_le_one hlog).mpr hlog1
    linarith
  have hs:1-ε ≤ (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re:=by
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hnorm : ‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2 ≤ 5*(Real.log X)^A:=by
    have h:=norm_add_le (((1+1/Real.log X:ℝ):ℂ)) ((t:ℂ)*I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hσ,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  calc
    _ ≤ K*((q+2)*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε):=
      hbound q χ hχ _ hs
    _ ≤ K*((5*(q+2:ℝ))*(Real.log X)^A)^(2*ε):=by
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      nlinarith
    _ = (K*(5*(q+2:ℝ))^(2*ε))*(Real.log X)^(A*(2*ε)):=by
      rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hlog.le]
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 hAε) (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter
open scoped Topology
theorem ZeM {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) {η:ℝ} (hη:0 < η) :
    ∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t| ≤ X →
      ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X:=by
  let B:ℝ:=2+2/η
  have hB:2 ≤ B:=by dsimp [B]; linarith [div_pos (show (0:ℝ) < 2 by norm_num) hη]
  have hB0:0 < B:=by linarith
  have hBcoef:1/B ≤ η/2:=by
    apply (div_le_iff₀ hB0).mpr
    have he:(η/2)*B = η+1:=by dsimp [B]; field_simp
    rw [he]
    linarith
  obtain ⟨C,hC,hlarge⟩:=ZeK hB χ hχ
  obtain ⟨T₀,hT₀⟩:=eventually_atTop.mp hlarge
  obtain ⟨K,hK,hsmall⟩:=ZeL (show (0:ℝ) ≤ 1 by norm_num) χ hχ
  have hlog:=Real.tendsto_log_atTop
  have hpower:=(tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp hlog
  filter_upwards [eventually_ge_atTop (Real.exp 1),hlog.eventually_ge_atTop T₀,
    hlog.eventually_ge_atTop (2*C/η),hpower.eventually_ge_atTop (K/η)]
    with X hX hXT hXC hXK
  intro t ht
  have hlog1:1 ≤ Real.log X:=by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog0:0 < Real.log X:=by linarith
  have hσ1:1 ≤ 1+1/Real.log X:=by linarith [one_div_pos.mpr hlog0]
  have hσ2:1+1/Real.log X ≤ 2:=by
    have hh:=(div_le_one hlog0).mpr hlog1
    linarith
  by_cases htlog : |t| ≤ Real.log X
  · have hb:=hsmall X hX t (by simpa using htlog)
    have hKbound:K ≤ η*(Real.log X)^(3/4:ℝ):=by
      simpa only [Function.comp_def,mul_comm] using (div_le_iff₀ hη).mp hXK
    have he:(Real.log X)^(3/4:ℝ)*(Real.log X)^(1/4:ℝ) = Real.log X:=by
      rw [←Real.rpow_add hlog0]
      norm_num
    exact hb.trans (by
      calc
        _ ≤ (η*(Real.log X)^(3/4:ℝ))*(Real.log X)^(1/4:ℝ):=
          mul_le_mul_of_nonneg_right hKbound (by positivity)
        _ = _:=by rw [mul_assoc,he])
  · have ht0:0 < |t|:=hlog0.trans (lt_of_not_ge htlog)
    have hb:=hT₀ |t| (hXT.trans (lt_of_not_ge htlog).le) t (1+1/Real.log X) rfl hσ1 hσ2
    have hCbound:C ≤ (η/2)*Real.log X:=by
      have hh:=(div_le_iff₀ hη).mp hXC
      nlinarith
    have hlt:=Real.log_le_log ht0 ht
    calc
      _ ≤ (1/B)*Real.log |t|+C:=hb
      _ ≤ (1/B)*Real.log X+C:=add_le_add (mul_le_mul_of_nonneg_left hlt (by positivity:0 ≤ 1/B)) le_rfl
      _ ≤ (η/2)*Real.log X+(η/2)*Real.log X:=
        add_le_add (mul_le_mul_of_nonneg_right hBcoef hlog0.le) hCbound
      _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter PublishedInputs
open scoped Topology
theorem ZeN:CharacterDistanceDivergence:=by
  intro q _ χ hχ R
  obtain ⟨C,hC⟩:=ZeJ
  let η:=Real.exp (-(R+C+1))
  have hη:0 < η:=Real.exp_pos _
  filter_upwards [ZeM χ hχ hη,
    eventually_ge_atTop (max 2 (Real.exp 1))] with X hbound hX
  intro t ht
  have hXe:Real.exp 1 ≤ X:=(le_max_right _ _).trans hX
  have hlog1:1 ≤ Real.log X:=by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog:0 < Real.log X:=by linarith
  have hs:1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re:=by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn:0 < ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖:=by
    apply norm_pos_iff.mpr
    rw [χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_ne_zero_of_one_lt_re hs
  have hl:=Real.log_le_log hn (hbound t ht)
  rw [Real.log_mul hη.ne' hlog.ne'] at hl
  dsimp only [η] at hl
  rw [Real.log_exp] at hl
  have hd:=hC q χ X hX t
  linarith
end JointDickman
end OAI

open OAI.JointDickman
set_option maxHeartbeats 800000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1.H3:=
  ⟨ZdF,ZdE,ZeN,Zbj⟩
