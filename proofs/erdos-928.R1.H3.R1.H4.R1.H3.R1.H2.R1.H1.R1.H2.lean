import OMAReductions.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman，
素数倒数估计取自 erdos-371.R1.H1 已移植的 PrimeNumberTheoremAnd
c39a751132c88b6e8080b74c74023fd95b3d8be0。按依赖裁剪并缩短局部引理名。
-/
section
open Filter Topology Real Finset OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
open scoped ComplexConjugate
def LocalBounds:Prop:=
  (∃ C b:ℝ,0<C∧∀ N:ℕ,b≤N→∀ f:ℕ→ℂ,f 1=1→(∀ m n:ℕ,0< m→0<n→m.Coprime n→f (m*n)=f m*f n)→(∀ n:ℕ,0<n→‖f n‖≤1)→∀ M:ℝ,0≤M→(∀ t∈Set.Icc (-(log N^8)) (log N^8),M≤∑ p∈(range (N+1)).filter Nat.Prime,(1-(f p*conj (Complex.exp (((t*log p:ℝ):ℂ)*Complex.I))).re)/(p:ℝ))→‖∑ n∈Icc 1 N,f n‖≤C*N*((M+1)*exp (-M)+log (log N)/log N)) ∧
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) ∧
  (∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))
end
namespace Erdos970
namespace Real
open _root_.Real _root_.Filter _root_.Asymptotics
theorem Zbl:(fun x ↦ 1/log x) =o[atTop] (fun _ ↦ (1:ℝ)):=by
    rw [isLittleO_one_iff]
    convert! tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end Real
section Issue1584
open _root_.MeasureTheory _root_.Set _root_.Filter _root_.Topology
private lemma ZbL :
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
private lemma ZcV :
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
private theorem ZcW (s:ℝ) (hs:1 < s) :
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
      ZbL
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
      ZbL
    have e2:IntegrableOn (fun u => Real.log (s - 1)*Real.exp (-u)) (Ioi 0):=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit:(fun u => g u)
        = fun u => Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ),g u)
        = ∫ u in Ioi (0:ℝ),(Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2,ZcV]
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
lemma ZaI {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf:f 1 = 0) :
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
lemma ZcX {a b:ℝ} (ha:1 ≤ a) (hab:a ≤ b) :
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
    grw [ZcX (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x*log x - x - log x:=by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _ ≥ _:=by linarith [log_le_self (by linarith:0 ≤ x)]
theorem ZbM {x:ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊,log n = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d * ⌊x/d⌋₊:=by
  have : ∀ n:ℕ,log n = (Λ*zeta) n:=by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum,← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x
theorem ZbN (x:ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d = log x+E₁Λ x:=by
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
    ZbM ▸ sum_log_ge hx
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
    rw [Finset.sum_add_distrib,ZbM]
  _ ≤ x*log x+(log 4+4)*x:=by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _:=by ring
theorem ZcY {x:ℝ} (hx:1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x| ≤ log 4+4:=by
  grind [E₁Λ.le hx,E₁Λ.ge hx,log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0,∀ x ≥ 1,|E₁Λ x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun x hx ↦ ZcY hx⟩
noncomputable abbrev E₁p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x
theorem Zbm (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p = log x+E₁p x:=by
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
private lemma ZbO :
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
private lemma ZaX :
    ∀ t ∈ Set.Ioi 0,0 ≤ log (t+2)/(t+2)^2:=by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma ZbP :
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
private lemma ZbQ :
    Tendsto (fun t ↦ (-log (t+2) - 1)/(t+2)) atTop (nhds 0):=by
  have:Tendsto (fun (t:ℝ) ↦ t+2) atTop atTop:=by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g:=(fun t ↦ (-log t - 1)/t)) _ this
  convert! Tendsto.sub (f:=(fun t ↦ -log t/t)) (a:=0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma ZbR :
    MeasureTheory.IntegrableOn (fun t ↦ log (t+2)/(t+2)^2) (Set.Ioi 0):=by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ZbP ZaX ZbQ
private lemma ZcZ :
    ∫ t in Set.Ioi 0,log (t+2)/(t+2)^2 = (log 2+1)/2:=by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' ZbP ZaX ZbQ]
  ring_nf
private lemma Zda :
    Summable (fun (n:ℕ)↦ log (n+3)/(n+3)^2):=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  suffices Summable (fun (n:ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact ZbO.summable_of_integrableOn_Ioi_zero ZbR ZaX
private lemma Zdb :
    ∑' (n:ℕ),log (n+3)/(n+3) ^2 ≤ (log 2+1)/2:=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  calc
  _ = ∑' (n:ℕ),g (n+1:ℕ):=by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0,g x:=by
    exact ZbO.tsum_add_one_le_integral ZbR ZaX
  _ = _:=by
    exact ZcZ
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
    · exact Zda.mul_left _
    · split_ifs with h
      · grw [(by linarith:(n+2:ℝ) ≥ 2*(n+3)/3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2/2+(3/2) * ∑' (n:ℕ),log (n+3)/(n+3)^2:=by
    rw [tsum_mul_left]
  _ ≤ _:=by
    grw [Zdb]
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
theorem Zdc {x:ℝ} (hx:1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x| ≤ log 4+4:=by
    rw [abs_le']
    refine ⟨ E₁p.le hx,?_ ⟩
    have:log 2 > 0:=by apply log_pos; norm_num
    have:log 4 = 2*log 2:=by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx,E₁.le]
theorem E₁p.bounded : ∃ c > 0,∀ x ≥ 1,|E₁p x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun _ hx ↦ Zdc  hx⟩
noncomputable abbrev γ:ℝ:=(∫ t in Set.Ioi 2,E₁Λ t/(t*log t^2))+1 - log (log 2)
noncomputable abbrev E₂Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ
lemma Zbn {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf1:f 1 = 0) (hf0:f 0 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Icc 0 x,f n:=by
  rw [ZaI hx hf1,← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem ZbS {x:ℝ} (hx:2 ≤ x) (f:ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n/log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n)/log x + ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊ t ⌋₊,f n)/(t*log t^2):=by
  let g:ℕ → ℝ:=(fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊,(log n)⁻¹*g n
  · rw [← Zbn (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1):=by simp_all
    simp [g,this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:=(fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← Zbn (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← Zbn (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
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
private theorem ZaJ {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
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
private theorem ZaN {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (ZaJ c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem ZaO {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁p.bounded
  apply MeasureTheory.Integrable.mono (ZaJ c hx)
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
lemma ZbT {x:ℝ} (hx:2 ≤ x) :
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
lemma ZbU {x:ℝ} (hx:2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1/(t*log t)) MeasureTheory.volume 2 x:=by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t ≠ 0:=by simp; grind
  fun_prop (disch:=grind)
theorem E₂Λ.eq {x:ℝ} (hx:2 ≤ x) :
    E₂Λ x = E₁Λ x/log x - ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2):=by
  unfold E₂Λ
  rw [← ZaI (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field:Λ n/(n*log n) = (Λ n/n)/log n)]
  rw [ZbS hx]
  rw [ZaI (Nat.le_floor (by grind)) (by simp),ZbN]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,Λ n/n)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁Λ t/(t*log t^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [ZaI (Nat.le_floor (by grind)) (by simp),ZbN]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [ZbT hx,add_div,div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x/log x+(∫ (x:ℝ) in 2..x,E₁Λ x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁Λ t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (ZaN (by rfl)) (ZaN hx)]
      ring
  · exact ZbU hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact ZaN (x:=2) (by rfl)|>.mono (by grind) (by rfl)
private theorem ZaY {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    ∫ t in Set.Ioi x,c/(t*log t^2) = c/log x:=by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x ↦ - c/log x) ?_
      (ZaJ c hx) ?_ using 1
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
          apply MeasureTheory.setIntegral_mono_on (ZaJ (-2) hx)
            (ZaN hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _:=ZaY (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (ZaN hx)
            (ZaJ (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _:=ZaY (log 4+4) hx
    grw [this]
    grind
theorem E₂Λ.bound:E₂Λ =O[atTop] (fun x ↦ 1/log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4+6,2
    intro x hx
    convert! E₂Λ.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)):=E₂Λ.bound.trans_isLittleO Zbl
theorem Zdd (s:ℝ) (hs:1 < s) :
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
private lemma Zde (a:ℝ) {s:ℝ} (hs:1 < s) :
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
private lemma Zdf (s:ℝ) (hs:1 < s) :
    Summable (fun n:ℕ => (Λ n:ℝ)/(n:ℝ)^s):=by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (Zde 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma Zdg (s:ℝ) (hs:1 < s) :
    Summable (fun d:ℕ => c d*((d:ℝ)^(1 - s)/(s - 1))):=by
  have hs1:(0:ℝ) < s - 1:=by linarith
  have hlog2:(0:ℝ) < Real.log 2:=Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((Zdf s hs).mul_left (1/(Real.log 2*(s - 1))))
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
theorem Zdh (s:ℝ) (hs:1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1,(Real.log (Real.log x)+γ+E₂Λ x)*x^(-s):=by
  rw [Mertens.Zdd s hs]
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
    apply (Zdg s hs).congr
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
private theorem Zdi (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1,(log (log x)+γ+E₂Λ x)*x^(-s):=
  LogZetaInteg.Zdh s hs
private theorem Zdj (s:ℝ) (hs:1 < s) :
    (s - 1) * ∫ x in .Ioi 1,log (log x)*x^(-s) = - log (s - 1)+deriv Gamma 1:=
  ZcW s hs
private theorem Zdk (s) (hs:1 < s):(s - 1) * ∫ x in .Ioi 1,γ*x^(-s) = γ:=by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)),@integral_Ioi_rpow_of_lt (-s),one_rpow] <;>
    grind
private theorem ZbV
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
private theorem Zbo (s:ℝ) (hs:1 < s) :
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
    refine ZbV (a:=ε) (B:=1/ε + |log (log 2)|)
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
private theorem Zbp (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ*x^(-s)) (Set.Ioi 1):=by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem ZbW (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x*x^(-s)) (Set.Ioi 1):=by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num:(1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·                                                                        
    have hsub:Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1:=fun x hx => hx.1
    have h1:=(Zbp s hs).mono_set hsub
    have h2:=(Zbo s hs).mono_set hsub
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
    refine ZbV (a:=0) (B:=(log 4+6)/log 2)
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
  rw [Zdi s hs]
  have key:(∫ x in Set.Ioi 1,(log (log x)+γ+E₂Λ x)*x^(-s))
      = (∫ x in Set.Ioi 1,log (log x)*x^(-s))
        + (∫ x in Set.Ioi 1,γ*x^(-s))
        + (∫ x in Set.Ioi 1,E₂Λ x*x^(-s)):=by
    rw [← MeasureTheory.integral_add (Zbo s hs)
      (Zbp s hs)]
    rw [← MeasureTheory.integral_add (f:=fun x => log (log x)*x^(-s)+γ*x^(-s))
      (g:=fun x => E₂Λ x*x^(-s))
      ((Zbo s hs).add (Zbp s hs))
      (ZbW s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key,mul_add,mul_add,Zdj s hs,Zdk s hs]
private lemma Zdl :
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
private theorem Zdm :
    Filter.Tendsto
      (fun s:ℝ => Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  have hlog :
      Filter.Tendsto
        (fun s:ℝ => Real.log ((s - 1)*(riemannZeta (s:ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)):=
    (Real.continuousAt_log (by norm_num:(1:ℝ) ≠ 0)).tendsto.comp
      Zdl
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
private lemma ZbX:Measurable E₂Λ:=by fun_prop
private lemma E₂Λ_eq_on_Ioo {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
    E₂Λ x = - log (log x) - γ:=by
  obtain ⟨h1,h2⟩:=hx
  have hf : ⌊x⌋₊ = 1:=by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le,by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma Zdn {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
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
private lemma Zdo {x:ℝ} (hx:2 ≤ x) :
    |E₂Λ x| ≤ (log 4+6)/log 2:=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma Zdp :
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
private lemma Zdq {X:ℝ} (_hX:2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume:=by
  have hsub:Set.Ioo (1:ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X:=by
    intro x hx; simp only [Set.mem_Ioo,Set.mem_union,Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg:=Zdp
    refine Integrable.mono' hg ZbX.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact Zdn hx
  · refine Integrable.mono' (g:=fun _ => (log 4+6)/log 2) ?_
      ZbX.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact Zdo hx.1
private lemma Zdr :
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
      (ZbW s hs).abs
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
    have ha:IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume:=(Zdq hX2).abs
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
theorem Zds:deriv Gamma 1+γ = 0:=by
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
  have hlim:=Zdm.sub Zdr
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni:γ = eulerMascheroniConstant:=by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv,Zds]
noncomputable def M:ℝ:=(∫ t in Set.Ioi 2,E₁p t/(t*log t^2))+1 - log (log 2)
noncomputable abbrev E₂p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p - log (log x) - M
theorem E₂p.eq {x:ℝ} (hx:2 ≤ x) :
    E₂p x = E₁p x/log x - ∫ t in Set.Ioi x,E₁p t/(t*log t^2):=by
  unfold E₂p
  rw [sum_filter,← ZaI (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n:ℕ):(if Nat.Prime n then (1:ℝ)/n else 0) = (if Nat.Prime n then log n/n else 0)/log n:=by
    split_ifs with h
    · have:log n ≠ 0:=by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [ZbS hx,ZaI (Nat.le_floor (by grind)) (by simp),← sum_filter]
  rw [Zbm]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,if Nat.Prime n then log ↑n / ↑n else 0)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁p t/(t*log t ^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [ZaI (Nat.le_floor (by grind)) (by simp),← sum_filter,Zbm]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [ZbT hx,add_div,div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x/log x+(∫ (x:ℝ) in 2..x,E₁p x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁p t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (ZaO (by rfl)) (ZaO hx)]
      ring
  · exact ZbU hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact ZaO (x:=2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂p x| ≤ (log 4+6+E₁)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂p.eq hx,abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≥ (- 2 - E₁)/log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2 - E₁)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (ZaJ (-2 - E₁) hx)
            (ZaO hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _:=ZaY (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (ZaO hx)
            (ZaJ (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _:=ZaY (log 4+4) hx
    grw [this]
    grind
theorem Zdt (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p = log (log x)+M+E₂p x:=by
    ring

theorem ZbY : ∃ C,∀ x,2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1:ℝ)/p - log (log x)| ≤ C:=by
    use |M| + (log 4+6+E₁)/log 2
    intro x hx
    rw [Zdt]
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

theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)):=E₂p.bound.trans_isLittleO Zbl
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
lemma Zdu (f:ℕ → ℝ) :
    ∑' (n:Nat.Primes),f n = ∑' (n:ℕ),if n.Prime then f n else 0:=by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma Zdv :
    -∑' (n:ℕ),M_eq_f n = ∑' p:ℕ,if p.Prime then log (1 - 1/p)+1/p else 0:=by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])),M_eq_f.sum_primes,zero_add,
    Zdu (fun p ↦ ∑' (k:ℕ),M_eq_f (p^(k+2))),← tsum_neg]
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
  rw [← Zdv,M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,log (1 - (1:ℝ)/p)+log (log x)+eulerMascheroniConstant
theorem ZhE {x:ℝ} (hx:1 < x) :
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
lemma Zdw :
    ∑' (n:ℕ),M_eq_summand n = M - γ:=by
  rw [M.eq]
  grind
lemma Zdx {N:ℝ} (hN:1 ≤ N) :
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
lemma Zdy {N:ℕ} (hN:0 < N) :
    |∑ n ∈ range N,M_eq_summand n - (M - γ)| ≤ 4/N:=by
  rw [← Zdw,← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left,abs_neg]
  rw [← norm_eq_abs]
  have summable:=summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [Zdx (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x:ℝ} (hx:2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊,M_eq_summand n - (M - γ)| ≤ 4/x:=by
  have:=Zdy (by grind:0 < ⌊x⌋₊ + 1)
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

theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)):=E₃.bound.trans_isLittleO Zbl
end Mertens
end Erdos970
namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
namespace PublishedInputs
def PrimeReciprocalMertensInput:Prop:=
  ∃ M C:ℝ,0 ≤ C ∧ ∀ x:ℝ,2 ≤ x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem ZaZ (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def largePrimeSet (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def ZaF (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem Zbq (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem Zdz
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ M:ℝ,Tendsto (fun x:ℝ => ZaF x - Real.log (Real.log x))
      atTop (𝓝 M):=by
  obtain ⟨M,C,_,hC⟩:=hM
  refine ⟨M,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim:Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa [Real.norm_eq_abs,ZaF,Zbq] using hC x hx
theorem ZdA {N y:ℝ} (hy:0 ≤ y) :
    largePrimeSet N y = Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [largePrimeSet,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem ZbZ {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ largePrimeSet N y,1/(p:ℝ)) = ZaF N - ZaF y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [ZdA hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
theorem Zbr
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {c:ℝ}
    (hc:0 < c) (hc1:c ≤ 1) :
    Tendsto (fun N:ℝ => ∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ))
      atTop (𝓝 (-Real.log c)):=by
  obtain ⟨M,hrem⟩:=Zdz hM
  have hpower:Tendsto (fun N:ℝ => N^c) atTop atTop:=tendsto_rpow_atTop hc
  have hlim:=(hrem.sub (hrem.comp hpower)).sub_const (Real.log c)
  have heq:(fun N:ℝ =>
      (ZaF N - Real.log (Real.log N)) -
      (ZaF (N^c) - Real.log (Real.log (N^c))) - Real.log c) =ᶠ[atTop]
      (fun N:ℝ => ∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ)):=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    have hN0:0 < N:=lt_trans zero_lt_one hN
    have hlog:0 < Real.log N:=Real.log_pos hN
    have hpN:N^c ≤ N:=by
      simpa using Real.rpow_le_rpow_of_exponent_le hN.le hc1
    rw [ZbZ (Real.rpow_nonneg hN0.le c) hpN,
      Real.log_rpow hN0,Real.log_mul hc.ne' hlog.ne']
    ring
  simpa using hlim.congr' heq
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZdB (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
    (hQ : ∀ q ∈ Q,N < q):(∑ q ∈ Q,1/(q:ℝ)^2) ≤ 1/(N:ℝ):=by
  let M:=max N (Q.sup id)
  have hsub:Q ⊆ Ioc N M:=by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq,(le_sup (f:=id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M,1/(q:ℝ)^2:=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1/(N:ℝ) - 1/(M:ℝ):=by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN (le_max_left _ _))
    _ ≤ _:=sub_le_self _ (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem primeProduct_dvd_iff (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n = 0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def Zan (f:ArithmeticFunction ℂ) (X t:ℝ):ℝ:=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p*Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)).re) /
      (p:ℝ)
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def primeBin (x:ℝ) (J k:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Ioc ⌊x^((k:ℝ)/J)⌋₊ ⌊x^(((k:ℝ)+1)/J)⌋₊).filter Nat.Prime
def binCount (E:Finset ℕ) (n:ℕ):ℕ:=∑ p ∈ E,n.factorization p
theorem binCount_mul (E:Finset ℕ) {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0) :
    binCount E (m*n) = binCount E m+binCount E n:=by
  simp [binCount,Nat.factorization_mul hm hn,Finset.sum_add_distrib]
theorem ZdC (E:Finset ℕ) (n:ℕ)
    (h : ∀ p ∈ E,¬p ∣ n):binCount E n = 0:=by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)
section Labels
variable {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
noncomputable def binLabel (E:ι → Finset ℕ) (z:ι → R):ArithmeticFunction R:=
  ⟨fun n => if n = 0 then 0 else ∏ i,z i^binCount (E i) n,by simp⟩
theorem ZaP {n:ℕ} (hn:n ≠ 0) (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z n = ∏ i,z i^binCount (E i) n:=by simp [binLabel,hn]
@[simp] theorem ZdD (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z 1 = 1:=by simp [binLabel,binCount]
theorem binLabel_mul (E:ι → Finset ℕ) (z:ι → R) (m n:ℕ) :
    binLabel E z (m*n) = binLabel E z m*binLabel E z n:=by
  by_cases hm:m = 0
  · simp [hm]
  by_cases hn:n = 0
  · simp [hn]
  simp only [ZaP (mul_ne_zero hm hn),ZaP hm,
    ZaP hn,binCount_mul _ hm hn,pow_add,Finset.prod_mul_distrib]
theorem ZdE (E:ι → Finset ℕ) (z:ι → R) :
    (binLabel E z).IsMultiplicative:=
  ⟨ZdD E z,fun {_ _} _ => binLabel_mul E z _ _⟩
theorem Zca (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) :
    binLabel E z u = 1:=by
  simp only [ZaP hu]
  apply Finset.prod_eq_one
  intro i _
  rw [ZdC _ _ (h i),pow_zero]
theorem ZdF (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) (n:ℕ) :
    binLabel E z (u*n) = binLabel E z n:=by
  rw [binLabel_mul,Zca E z hu h,one_mul]
end Labels
section Bounds
variable {ι:Type*} [Fintype ι] (E:ι → Finset ℕ)
end Bounds
section Interpolation
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end Interpolation
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def additivePhase (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem ZdG (s t:ℝ) :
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
theorem Zbs (N:ℕ) :
    (Icc 2 N).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hN⟩,hprime⟩
    exact ⟨⟨by omega,hN⟩,hprime⟩
  · rintro ⟨⟨_,hN⟩,hprime⟩
    exact ⟨⟨hprime.two_le,hN⟩,hprime⟩
theorem Zba:PublishedInputs.PrimeReciprocalMertensInput:=by
  refine ⟨Erdos970.Mertens.M,Real.log 4+6+Erdos970.Mertens.E₁,?_,?_⟩
  · have hE:=Erdos970.Mertens.E₁.nonneg
    positivity
  · intro x hx
    rw [Zbs]
    exact Erdos970.Mertens.E₂p.abs_le hx
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem ZdH {ι:Type*} (S:Finset ι) (b:ι → ℝ)
    (hb : ∀ i ∈ S,0 ≤ b i) :
    (∏ i ∈ S,(1+b i)) ≤ Real.exp (∑ i ∈ S,b i):=by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    linarith [hb i hi]
  · intro i _
    simpa only [add_comm] using Real.add_one_le_exp (b i)
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def distanceError (M:ℝ):ℝ:=(1+M)*Real.exp (-M)
theorem ZdI:Tendsto distanceError atTop (𝓝 0):=by
  change Tendsto (fun M:ℝ => (1+M)*Real.exp (-M)) atTop (𝓝 0)
  have hzero:Tendsto (fun M:ℝ => Real.exp (-M)) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hone:Tendsto (fun M:ℝ => M*Real.exp (-M)) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simpa [distanceError,add_mul] using hzero.add hone
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
open Classical
noncomputable def ZaA {q:ℕ} (χ:DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ:=
  ⟨fun n => if n = 0 then 0 else χ (n:ZMod q),by simp⟩
theorem Zbt {q p:ℕ} (χ:DirichletCharacter ℂ q) (hp:p.Prime) :
    ZaA χ p = χ (p:ZMod q):=by
  simp only [ZaA,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
theorem ZdJ {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (n:ℕ) : ‖ZaA χ n‖ ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  · simpa only [ZaA,ArithmeticFunction.coe_mk,hn,ite_false] using χ.norm_le_one (n:ZMod q)
namespace PublishedInputs
end PublishedInputs
open Filter PublishedInputs
open scoped Topology
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem ZdK (p:ℕ) (t:ℝ) :
    ‖Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)‖ = 1:=by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_self,neg_zero,Real.exp_zero]
theorem Zcb (f g:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) (hg : ∀ n,‖g n‖ ≤ 1) (p:ℕ) (t:ℝ) :
    (1-(g p*Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)).re)/(p:ℝ)-
      (1-(f p*Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)).re)/(p:ℝ) ≤
        2/(p:ℝ):=by
  let e:=Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)
  have he : ‖e‖ = 1:=ZdK p t
  have hfn : ‖f p*e‖ ≤ 1:=by simpa only [norm_mul,he,mul_one] using hf p
  have hgn : ‖g p*e‖ ≤ 1:=by simpa only [norm_mul,he,mul_one] using hg p
  have hl : -1 ≤ (g p*e).re:=by
    have hh:=(Complex.abs_re_le_norm (g p*e)).trans hgn
    exact (abs_le.mp hh).1
  have hu:(f p*e).re ≤ 1:=(Complex.re_le_norm _).trans hfn
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by dsimp [e] at hl hu; linarith) (Nat.cast_nonneg _)
theorem Zcc (f g:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) (hg : ∀ n,‖g n‖ ≤ 1)
    (P:Finset ℕ) (X Y t:ℝ)
    (heq : ∀ p:ℕ,p.Prime → p ∉ P → (p:ℝ) ≤ Y → f p = g p) :
    Zan g X t-2*((∑ p ∈ largePrimeSet X Y,1/(p:ℝ))+
      ∑ p ∈ P,1/(p:ℝ)) ≤ Zan f X t:=by
  let S:=(Icc 2 ⌊X⌋₊).filter Nat.Prime
  have hb:Zan g X t-Zan f X t ≤
      ∑ p ∈ S,((if Y < (p:ℝ) then 2/(p:ℝ) else 0)+
        (if p ∈ P then 2/(p:ℝ) else 0)):=by
    unfold Zan
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime:=(mem_filter.mp hp).2
    by_cases hP:p ∈ P
    · have hh:=Zcb f g hf hg p t
      rw [if_pos hP]
      split_ifs <;> linarith [show (0:ℝ) ≤ 2/(p:ℝ) by positivity]
    · rw [if_neg hP,add_zero]
      by_cases hY:Y < (p:ℝ)
      · rw [if_pos hY]
        exact Zcb f g hf hg p t
      · rw [if_neg hY,heq p hp' hP (le_of_not_gt hY),sub_self]
  have hl:(∑ p ∈ S,if Y < (p:ℝ) then 2/(p:ℝ) else 0) =
      2*∑ p ∈ largePrimeSet X Y,1/(p:ℝ):=by
    rw [← sum_filter]
    change (∑ p ∈ ((Icc 2 ⌊X⌋₊).filter Nat.Prime).filter (fun p:ℕ => Y < (p:ℝ)),2/(p:ℝ)) = _
    rw [← Zbq]
    change (∑ p ∈ largePrimeSet X Y,2/(p:ℝ)) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  have hp:(∑ p ∈ S,if p ∈ P then 2/(p:ℝ) else 0) ≤ 2*∑ p ∈ P,1/(p:ℝ):=by
    rw [← sum_filter,mul_sum]
    calc
      _ ≤ ∑ p ∈ P,2/(p:ℝ):=sum_le_sum_of_subset_of_nonneg
        (fun p hp => (mem_filter.mp hp).2) (fun p _ _ => by positivity)
      _ = _:=by apply sum_congr rfl; intro p _; ring
  rw [sum_add_distrib,hl] at hb
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ZdL {x:ℝ} (hx:0 ≤ x) (J k p:ℕ) :
    p ∈ primeBin x J k ↔ p.Prime ∧
      x^((k:ℝ)/J) < (p:ℝ) ∧ (p:ℝ) ≤ x^(((k:ℝ)+1)/J):=by
  classical
  simp only [primeBin,Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨hp,Nat.lt_of_floor_lt hl,
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).mp hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨(Nat.floor_lt (Real.rpow_nonneg hx _)).mpr hl,
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).mpr hu⟩,hp⟩
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def Zal (P:Finset ℕ) (t:ℕ → ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ P,if p ∣ n then t p else 1,by simp⟩
theorem ZdM {P:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (t:ℕ → ℝ) :
    (Zal P t).IsMultiplicative:=by
  refine ⟨?_,?_⟩
  · simp only [Zal,ArithmeticFunction.coe_mk,one_ne_zero,ite_false]
    exact prod_eq_one (fun p hp => by simp [(hP p hp).not_dvd_one])
  · intro m n hcop
    by_cases hm:m = 0
    · simp [hm]
    by_cases hn:n = 0
    · simp [hn]
    simp only [Zal,ArithmeticFunction.coe_mk,hm,hn,mul_ne_zero hm hn,ite_false,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hnot : ¬(p ∣ m ∧ p ∣ n):=by
      rintro ⟨hpm,hpn⟩
      exact (hP p hp).ne_one (Nat.eq_one_of_dvd_coprimes hcop hpm hpn)
    simp only [(hP p hp).dvd_mul]
    by_cases hpm:p ∣ m <;> by_cases hpn:p ∣ n <;> simp_all
theorem Zbu {P:Finset ℕ} {t:ℕ → ℝ}
    (ht : ∀ p ∈ P,0 ≤ t p ∧ t p ≤ 1) (n:ℕ) :
    0 ≤ Zal P t n ∧ Zal P t n ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  simp only [Zal,ArithmeticFunction.coe_mk,hn,ite_false]
  exact ⟨prod_nonneg (fun p hp => by split_ifs; exact (ht p hp).1; norm_num),
    prod_le_one (fun p hp => by split_ifs; exact (ht p hp).1; norm_num)
      (fun p hp => by split_ifs; exact (ht p hp).2; exact le_rfl)⟩
theorem ZdN {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (t:ℕ → ℝ) {n:ℕ} (hn:n ≠ 0) :
    Zal P t n = ∑ S ∈ P.powerset,
      (∏ p ∈ S,(t p-1))*(if (∏ p ∈ S,p) ∣ n then 1 else 0):=by
  have he (p:ℕ):(if p ∣ n then t p else (1:ℝ)) =
      (t p-1)*(if p ∣ n then 1 else 0)+1:=by split_ifs <;> ring
  simp only [Zal,ArithmeticFunction.coe_mk,hn,ite_false,he]
  rw [prod_add]
  apply sum_congr rfl
  intro S hS
  simp only [prod_const_one,mul_one,prod_mul_distrib]
  congr 1
  by_cases hd:(∏ p ∈ S,p) ∣ n
  · rw [if_pos hd]
    exact prod_eq_one (fun p hp => by
      rw [if_pos ((primeProduct_dvd_iff S
        (fun p hp => hP p (mem_powerset.mp hS hp)) n).mp hd p hp)])
  · rw [if_neg hd]
    have hh : ¬∀ p ∈ S,p ∣ n:=by
      intro hall
      exact hd ((primeProduct_dvd_iff S (fun p hp => hP p (mem_powerset.mp hS hp)) n).mpr hall)
    push Not at hh
    obtain ⟨p,hp,hpn⟩:=hh
    exact prod_eq_zero hp (by simp [hpn])
end JointDickman
end OAI

namespace OAI
open scoped BigOperators
namespace TwoPointCorrelations
def Multiplicative (f:ℕ → ℂ):Prop:=
  ∀ m n:ℕ,0 < m → 0 < n → m.Coprime n → f (m*n) = f m*f n
def OneBounded (f:ℕ → ℂ):Prop:=∀ n:ℕ,0 < n → ‖f n‖ ≤ 1
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open scoped ComplexConjugate
open Filter Finset
def primesUpTo (N:ℕ):Finset ℕ:=(Finset.range (N+1)).filter Nat.Prime
noncomputable def Zae (f g:ℕ → ℂ) (N:ℕ):ℝ:=
  ∑ p ∈ primesUpTo N,(1 - (f p*conj (g p)).re)/(p:ℝ)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def Zad (P:Finset ℕ) (n:ℕ):ℕ:=
  ∑ p ∈ P,if p ∣ n then 1 else 0
lemma ZdO (P:Finset ℕ)
    (hP : ∀ p ∈ P,Nat.Prime p) (m n:ℕ) (hcop:m.Coprime n) :
    Zad P (m*n) =
      Zad P m+Zad P n:=by
  unfold Zad
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hprime:=hP p hp
  have hboth : ¬(p ∣ m ∧ p ∣ n):=by
    rintro ⟨hm,hn⟩
    exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop hm hn)
  simp only [hprime.dvd_mul]
  by_cases hm:p ∣ m <;> by_cases hn:p ∣ n <;> simp_all
lemma ZdP (P:Finset ℕ)
    (hP : ∀ p ∈ P,Nat.Prime p) {p:ℕ} (hp:Nat.Prime p) (hout:p ∉ P) :
    Zad P p = 0:=by
  apply sum_eq_zero
  intro q hq
  have hnot : ¬q ∣ p:=by
    intro hdiv
    have heq:p = q:=(hp.dvd_iff_eq (hP q hq).ne_one).mp hdiv
    exact hout (heq.symm ▸ hq)
  exact if_neg hnot
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma primeProduct_dvd_iff (S:Finset ℕ) (hS : ∀ p ∈ S,Nat.Prime p) (n:ℕ) :
    (∏ p ∈ S,p) ∣ n ↔ ∀ p ∈ S,p ∣ n:=by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p:ℕ => p) hp).trans h
  · intro h
    by_cases hn:n = 0
    · simp [hn]
    · have hsub:S ⊆ n.primeFactors:=fun p hp => (hS p hp).mem_primeFactors (h p hp) hn
      exact (prod_dvd_prod_of_subset S n.primeFactors (fun p:ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd n)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZdQ {P:Finset ℕ} {p:ℕ} (hp:p ∉ P) (n:ℕ) :
    Zad (insert p P) n =
      (if p ∣ n then 1 else 0)+Zad P n:=by
  simp only [Zad,sum_insert hp]
theorem ZdR (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {p:ℕ} (hp:p ∈ P) (m:ℕ) :
    Zad P (p*m) =
      (if p ∣ m then 0 else 1)+Zad P m:=by
  have hc (n:ℕ):Zad P n =
      (if p ∣ n then 1 else 0)+Zad (P.erase p) n:=by
    conv_lhs => rw [← insert_erase hp]
    exact ZdQ (notMem_erase p P) n
  have he:Zad (P.erase p) (p*m) =
      Zad (P.erase p) m:=by
    unfold Zad
    apply sum_congr rfl
    intro q hq
    have hq':=mem_erase.mp hq
    have hqprime:=hP q hq'.2
    have hqp : ¬q ∣ p:=by
      intro hdiv
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hqprime (hP p hp)).mp hdiv)
    simp only [hqprime.dvd_mul,hqp,false_or]
  rw [hc (p*m),hc m,he]
  simp only [dvd_mul_right,ite_true]
  split_ifs <;> omega
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zbv (F:ℕ → ℂ) (n:ℕ) (t:ℝ):ℂ:=
  F n/(n:ℂ)*Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)
noncomputable def Zay (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) (a t:ℝ):ℂ:=
  ∑ m ∈ Icc 1 (4*N),
    if (N:ℝ) < a*m ∧ a*m ≤ 2*N then
      Zbv F m t/((Zad P m+1:ℕ):ℂ)
    else 0
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable def Zab (t:ℝ) (n:ℕ):ℂ:=
  Complex.exp (((t*Real.log (n:ℝ):ℝ):ℂ)*Complex.I)
lemma Zbb (t:ℝ) (n:ℕ) :
    ‖Zab t n‖ = 1:=by
  exact Complex.norm_exp_ofReal_mul_I _
theorem ZdS (b twist:ℕ → ℂ) (mask:ℕ → ℝ) (N:ℕ)
    (hb : ∀ p ∈ primesUpTo N,‖b p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N,‖twist p‖ ≤ 1)
    (hmask : ∀ p ∈ primesUpTo N,0 ≤ mask p ∧ mask p ≤ 1) :
    Zae b twist N ≤
      2*Zae (fun p => b p*(mask p:ℂ)) twist N:=by
  unfold Zae
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hp0:(0:ℝ) < p:=by exact_mod_cast (mem_filter.mp hp).2.pos
  have hz : ‖b p*conj (twist p)‖ ≤ 1:=by
    rw [norm_mul,norm_conj]
    exact (mul_le_mul (hb p hp) (htwist p hp) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hx1:(b p*conj (twist p)).re ≤ 1:=(Complex.re_le_norm _).trans hz
  have hx0 : -1 ≤ (b p*conj (twist p)).re:=by
    have:=(abs_le.mp (Complex.abs_re_le_norm (b p*conj (twist p)))).1
    linarith
  have he:(b p*(mask p:ℂ)*conj (twist p)).re =
      mask p*(b p*conj (twist p)).re:=by
    rw [show b p*(mask p:ℂ)*conj (twist p) =
      (mask p:ℂ)*(b p*conj (twist p)) by ring]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [he,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp0.le
  rcases hmask p hp with ⟨hg0,hg1⟩
  by_cases hx:0 ≤ (b p*conj (twist p)).re
  · have:=mul_le_mul_of_nonneg_right hg1 hx
    nlinarith
  · have:=mul_nonpos_of_nonneg_of_nonpos hg0 (le_of_lt (lt_of_not_ge hx))
    linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
def mrtPrimeAvoids (P:Finset ℕ) (n:ℕ):Prop:=∀ p ∈ P,¬ p ∣ n
noncomputable def mrtPrimeMask (P:Finset ℕ) (n:ℕ):ℝ:=
  if mrtPrimeAvoids P n then 1 else 0
lemma Zbc (P:Finset ℕ) (n:ℕ) :
    0 ≤ mrtPrimeMask P n ∧ mrtPrimeMask P n ≤ 1:=by
  unfold mrtPrimeMask
  split_ifs <;> norm_num
lemma ZdT (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (m n:ℕ) :
    mrtPrimeAvoids P (m*n) ↔ mrtPrimeAvoids P m ∧ mrtPrimeAvoids P n:=by
  simp only [mrtPrimeAvoids]
  constructor
  · intro h
    exact ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
      fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩
  · rintro ⟨hm,hn⟩ p hp hdiv
    exact ((hP p hp).dvd_mul.mp hdiv).elim (hm p hp) (hn p hp)
lemma ZdU (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (m n:ℕ) :
    mrtPrimeMask P (m*n) = mrtPrimeMask P m*mrtPrimeMask P n:=by
  simp only [mrtPrimeMask,ZdT P hP]
  by_cases hm:mrtPrimeAvoids P m <;> by_cases hn:mrtPrimeAvoids P n <;> simp [hm,hn]
lemma ZdV (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    mrtPrimeMask P 1 = 1:=by
  unfold mrtPrimeMask
  apply if_pos
  intro p hp hdiv
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
lemma Zcd (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    {p:ℕ} (hp:p.Prime):mrtPrimeMask P p = if p ∈ P then 0 else 1:=by
  have he:mrtPrimeAvoids P p ↔ p ∉ P:=by
    constructor
    · intro h hmem
      exact h p hmem (dvd_refl p)
    · intro h q hq hqp
      have heq:q = p:=(Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hqp
      exact h (heq ▸ hq)
  simp only [mrtPrimeMask,he]
  split_ifs <;> simp_all
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def mrtCountMask (P:Finset ℕ) (u:ℝ) (n:ℕ):ℝ:=
  u^Zad P n
lemma Zce (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    Zad P 1 = 0:=by
  unfold Zad
  apply sum_eq_zero
  intro p hp
  apply if_neg
  intro hd
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hd)
lemma Zbw (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (u:ℝ) :
    mrtCountMask P u 1 = 1:=by
  simp only [mrtCountMask,Zce P hP,pow_zero]
lemma ZdW (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (u:ℝ) (m n:ℕ) (hcop:m.Coprime n) :
    mrtCountMask P u (m*n) = mrtCountMask P u m*mrtCountMask P u n:=by
  simp only [mrtCountMask,ZdO P hP m n hcop,pow_add]
lemma Zbd (P:Finset ℕ) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) (n:ℕ) :
    0 ≤ mrtCountMask P u n ∧ mrtCountMask P u n ≤ 1:=
  ⟨pow_nonneg hu _,pow_le_one₀ hu hu1⟩
lemma ZdX (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (u:ℝ) {p:ℕ} (hp:p.Prime) :
    mrtCountMask P u p = if p ∈ P then u else 1:=by
  by_cases hpP:p ∈ P
  · have hnot : ¬p ∣ 1:=fun hd => hp.ne_one (Nat.eq_one_of_dvd_one hd)
    have hc:=ZdR P hP hpP 1
    simp only [mul_one,hnot,ite_false,Zce P hP,
      add_zero] at hc
    simp only [mrtCountMask,hc,pow_one,hpP,ite_true]
  · simp only [mrtCountMask,ZdP P hP hp hpP,
      pow_zero,hpP,ite_false]
noncomputable def Zag (F:ℕ → ℂ) (P:Finset ℕ)
    (u:ℝ) (n:ℕ):ℂ:=F n*(mrtCountMask P u n:ℂ)
lemma Multiplicative.Zag {F:ℕ → ℂ} (hF:Multiplicative F)
    (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (u:ℝ) :
    Multiplicative (Zag F P u):=by
  intro m n hm hn hcop
  simp only [TwoPointCorrelations.Zag,hF m n hm hn hcop,
    ZdW P hP u m n hcop,Complex.ofReal_mul]
  ring
lemma OneBounded.Zag {F:ℕ → ℂ} (hF:OneBounded F)
    (P:Finset ℕ) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) :
    OneBounded (Zag F P u):=by
  intro n hn
  rw [TwoPointCorrelations.Zag,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Zbd P hu hu1 n).1]
  exact (mul_le_mul (hF n hn) (Zbd P hu hu1 n).2
    (Zbd P hu hu1 n).1 zero_le_one).trans_eq (mul_one 1)
lemma ZdY (P:Finset ℕ) (n:ℕ) :
    (∫ u in (0:ℝ)..1,mrtCountMask P u n) =
      1/((Zad P n:ℝ)+1):=by
  simp [mrtCountMask,integral_pow]
lemma ZdZ (F:ℕ → ℂ) (P:Finset ℕ) (n:ℕ) :
    (∫ u in (0:ℝ)..1,Zag F P u n) =
      F n/((Zad P n:ℂ)+1):=by
  simp only [Zag,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,ZdY,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast]
  ring
theorem Zea (S P:Finset ℕ) (a:ℕ → ℂ) :
    (∑ n ∈ S,a n/((Zad P n:ℂ)+1)) =
      ∫ u in (0:ℝ)..1,∑ n ∈ S,Zag a P u n:=by
  have hc (n:ℕ):Continuous (fun u:ℝ => Zag a P u n):=by
    unfold Zag mrtCountMask
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hc n).intervalIntegrable _ _)]
  exact sum_congr rfl (fun n _ => (ZdZ a P n).symm)
theorem Zbx (S P:Finset ℕ) (a:ℕ → ℂ)
    (B:ℝ) (hB : ∀ u:ℝ,0 ≤ u → u ≤ 1 →
      ‖∑ n ∈ S,Zag a P u n‖ ≤ B) :
    ‖∑ n ∈ S,a n/((Zad P n:ℂ)+1)‖ ≤ B:=by
  rw [Zea]
  have hb:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=B)
    (f:=fun u => ∑ n ∈ S,Zag a P u n) (fun u hu => by
      rw [Set.uIoc_of_le (by norm_num:(0:ℝ) ≤ 1)] at hu
      exact hB u hu.1.le hu.2)
  simpa using hb
theorem Zeb (F twist:ℕ → ℂ) (Q P:Finset ℕ)
    {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) (N:ℕ)
    (hF : ∀ p ∈ primesUpTo N,‖F p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N,‖twist p‖ ≤ 1) :
    Zae F twist N ≤ 2*Zae
      (Zag (fun n => F n*(mrtPrimeMask Q n:ℂ)) P u) twist N:=by
  have hm (p:ℕ):0 ≤ mrtPrimeMask Q p*mrtCountMask P u p ∧
      mrtPrimeMask Q p*mrtCountMask P u p ≤ 1:=by
    have hq:=Zbc Q p
    have hp:=Zbd P hu hu1 p
    exact ⟨mul_nonneg hq.1 hp.1,
      (mul_le_mul hq.2 hp.2 hp.1 zero_le_one).trans_eq (mul_one 1)⟩
  have hb:=ZdS F twist
    (fun n => mrtPrimeMask Q n*mrtCountMask P u n) N hF htwist (fun p _ => hm p)
  convert! hb using 1
  congr 2
  funext n
  simp only [Zag,Complex.ofReal_mul,mul_assoc]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def Zaz (y:ℝ):Finset ℕ:=(Iic ⌊y⌋₊).filter Nat.Prime
def PrimeReciprocalInput:Prop:=
  ∃ C:ℝ,∀ y:ℝ,2 ≤ y →
    |(∑ p ∈ Zaz y,1/(p:ℝ)) - Real.log (Real.log y)| ≤ C
lemma Zec (y:ℝ) (p:ℕ) (hp:p ∈ Zaz y) :
    Nat.Prime p:=(mem_filter.mp hp).2
lemma Zed (y:ℝ) (hy:0 ≤ y) (p:ℕ)
    (hp:p ∈ Zaz y):(p:ℝ) ≤ y:=by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
lemma Zee (x:ℝ) :
    Zaz x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime:=by
  ext p
  simp only [Zaz,mem_filter,mem_Iic,mem_Ioc]
  constructor
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,hp⟩,hprime⟩
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨hp,hprime⟩
theorem Zcf:PrimeReciprocalInput:=by
  obtain ⟨C,hC⟩:=Erdos970.Mertens.ZbY
  refine ⟨C,fun x hx => ?_⟩
  rw [Zee]
  exact hC x hx
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q:ℝ):Finset ℕ:=
  Zaz Q \ Zaz P
lemma Zcg {P Q:ℝ} {p:ℕ} (hp:p ∈ mrtPrimeBand P Q):p.Prime:=
  Zec Q p (Finset.mem_sdiff.mp hp).1
lemma Zch {P Q:ℝ} (hP:0 ≤ P) (hQ:0 ≤ Q)
    {p:ℕ} (hp:p ∈ mrtPrimeBand P Q):P < p ∧ (p:ℝ) ≤ Q:=by
  have hpQ:=(Finset.mem_sdiff.mp hp).1
  have hpP:=(Finset.mem_sdiff.mp hp).2
  refine ⟨?_,Zed Q hQ p hpQ⟩
  by_contra hnot
  have hple:(p:ℝ) ≤ P:=le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    Zcg hp⟩)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def Zby (N:ℕ):Finset (ℕ × ℕ):=
  ((Icc 1 N).product (Icc 1 N)).filter (fun p => p.1*p.2 ≤ N)
theorem Zci (F:ℕ → ℕ → ℂ) (N:ℕ) :
    (∑ n ∈ Icc 1 N,∑ p ∈ n.divisorsAntidiagonal,F p.1 p.2) =
      ∑ p ∈ Zby N,F p.1 p.2:=by
  rw [sum_sigma' (Icc 1 N) (fun n => n.divisorsAntidiagonal) (fun _ p => F p.1 p.2)]
  apply sum_bij (fun x _ => x.2)
  · intro x hx
    obtain ⟨hn,hp⟩:=mem_sigma.mp hx
    obtain ⟨hmul,hn0⟩:=Nat.mem_divisorsAntidiagonal.mp hp
    have hpos:0 < x.2.1*x.2.2:=by rw [hmul]; exact (mem_Icc.mp hn).1
    have h₁:1 ≤ x.2.1:=Nat.pos_of_mul_pos_right hpos
    have h₂:1 ≤ x.2.2:=Nat.pos_of_mul_pos_left hpos
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h₁,?_⟩,mem_Icc.mpr ⟨h₂,?_⟩⟩,?_⟩
    · calc
        _ ≤ x.2.1*x.2.2:=Nat.le_mul_of_pos_right _ h₂
        _ = x.1:=hmul
        _ ≤ N:=(mem_Icc.mp hn).2
    · calc
        _ ≤ x.2.1*x.2.2:=Nat.le_mul_of_pos_left _ h₁
        _ = x.1:=hmul
        _ ≤ N:=(mem_Icc.mp hn).2
    · exact hmul ▸ (mem_Icc.mp hn).2
  · intro x hx y hy hxy
    obtain ⟨_,hpx⟩:=mem_sigma.mp hx
    obtain ⟨_,hpy⟩:=mem_sigma.mp hy
    have hxprod:=(Nat.mem_divisorsAntidiagonal.mp hpx).1
    have hyprod:=(Nat.mem_divisorsAntidiagonal.mp hpy).1
    have hn:x.1 = y.1:=by rw [← hxprod,← hyprod,hxy]
    cases x
    cases y
    simp_all
  · intro p hp
    obtain ⟨hp,hprod⟩:=mem_filter.mp hp
    obtain ⟨h₁,h₂⟩:=mem_product.mp hp
    have hpos:0 < p.1*p.2:=Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1
    refine ⟨⟨p.1*p.2,p⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hprod⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Nat.ne_of_gt hpos⟩⟩,rfl⟩
  · intro x _
    rfl
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
theorem Zcj (F:ℕ → ℕ → ℂ) (N:ℕ) :
    (∑ p ∈ Zby N,F p.1 p.2) =
      ∑ d ∈ Icc 1 N,∑ m ∈ Icc 1 (N/d),F d m:=by
  classical
  simp only [Zby,sum_filter,Finset.product_eq_sprod]
  rw [sum_product (Icc 1 N) (Icc 1 N)
    (fun p:ℕ × ℕ => if p.1*p.2 ≤ N then F p.1 p.2 else 0)]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  apply sum_congr ?_ (fun _ _ => rfl)
  ext m
  have hdpos:=(mem_Icc.mp hd).1
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hm,_⟩,hprod⟩
    refine ⟨hm,(Nat.le_div_iff_mul_le hdpos).mpr ?_⟩
    simpa only [Nat.mul_comm] using hprod
  · rintro ⟨hm,hquot⟩
    refine ⟨⟨hm,hquot.trans (Nat.div_le_self N d)⟩,?_⟩
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hdpos).mp hquot
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zck (N:ℕ):Zaz (N:ℝ) = primesUpTo N:=by
  ext p
  simp only [Zaz,primesUpTo,mem_filter,mem_Iic,Nat.floor_natCast,
    mem_range,Nat.lt_succ_iff]
lemma Zef (N:ℕ) :
    (∑ p ∈ primesUpTo N,(1:ℝ)/(p:ℝ)^2) ≤ 2:=by
  have hs:primesUpTo N ⊆ Ioo 0 (N+1):=by
    intro p hp
    exact mem_Ioo.mpr ⟨(mem_filter.mp hp).2.pos,mem_range.mp (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ n ∈ Ioo 0 (N+1),((n:ℝ)^2)⁻¹:=by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 2:=by simpa using (sum_Ioo_inv_sq_le (α:=ℝ) 0 (N+1))
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
noncomputable def ZaB (F:ℕ → ℕ → ℂ) (n:ℕ):ℂ:=
  n.factorization.prod F
@[simp] theorem Zcl (F:ℕ → ℕ → ℂ):ZaB F 1 = 1:=by
  simp [ZaB]
theorem Zbz (F:ℕ → ℕ → ℂ) :
    Multiplicative (ZaB F):=by
  intro m n hm hn hcop
  unfold ZaB
  rw [Nat.factorization_mul hm.ne' hn.ne']
  apply Finsupp.prod_add_index_of_disjoint
  simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors
theorem Zeg (f:ℕ → ℂ) (hf:Multiplicative f)
    (h1:f 1 = 1) {n:ℕ} (hn:0 < n) :
    ZaB (fun p k => f (p^k)) n = f n:=by
  symm
  apply Nat.multiplicative_factorization f _ h1 hn.ne'
  intro a b hab
  by_cases ha:a = 0
  · subst a
    have hb:b = 1:=by simpa using hab
    subst b
    simp [h1]
  by_cases hb:b = 0
  · subst b
    have ha:a = 1:=by simpa using hab
    subst a
    simp [h1]
  exact hf a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zeh (F:ℕ → ℕ → ℂ)
    (hF : ∀ p,F p 0 = 1) {p:ℕ} (hp:p.Prime) (k:ℕ) :
    ZaB F (p^k) = F p k:=by
  unfold ZaB
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (hF p)
noncomputable def mrtArithmetic (f:ℕ → ℂ):ArithmeticFunction ℂ:=
  ⟨fun n => if n = 0 then 0 else f n,by simp⟩
@[simp] lemma Zav (f:ℕ → ℂ) {n:ℕ} (hn:0 < n) :
    mrtArithmetic f n = f n:=if_neg hn.ne'
lemma Zbe (f:ℕ → ℂ) (hf:Multiplicative f)
    (h1:f 1 = 1):(mrtArithmetic f).IsMultiplicative:=by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [h1],?_⟩
  intro m n hm hn hcop
  simp only [Zav _ (Nat.pos_of_ne_zero hm),
    Zav _ (Nat.pos_of_ne_zero hn),
    Zav _ (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))]
  exact hf m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Complex
open scoped ComplexConjugate
lemma Zei {n N:ℕ} (hn:n ≤ N):primesUpTo n ⊆ primesUpTo N:=by
  intro p hp
  obtain ⟨hp,hprime⟩:=mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp hp; omega),hprime⟩
theorem Zej : ∃ K:ℝ,0 ≤ K ∧
    ∀ (f:ℕ → ℂ),OneBounded f → ∀ (n N:ℕ),2 ≤ n → n ≤ N → N ≤ n^3 →
    ∀ t:ℝ,Zae f (Zab t) N ≤
      Zae f (Zab t) n+K:=by
  obtain ⟨C,hC⟩:=Zcf
  let K:=2*(Real.log 3+2 * |C|)
  have hK:0 ≤ K:=by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro f hf n N hn hnN hNcube t
  have hn0:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
  have hN0:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hln:0 < Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < n))
  have hlN:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < N))
  have hlNn:Real.log (N:ℝ) ≤ 3*Real.log (n:ℝ):=by
    have h:=Real.log_le_log hN0 (show (N:ℝ) ≤ (n:ℝ)^3 by exact_mod_cast hNcube)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hll:Real.log (Real.log (N:ℝ)) - Real.log (Real.log (n:ℝ)) ≤ Real.log 3:=by
    have h:=Real.log_le_log hlN hlNn
    rw [Real.log_mul (by norm_num) hln.ne'] at h
    linarith
  have hmN:=hC (N:ℝ) (by exact_mod_cast (show 2 ≤ N by omega))
  have hmn:=hC (n:ℝ) (by exact_mod_cast hn)
  rw [Zck] at hmN hmn
  have hmass:(∑ p ∈ primesUpTo N,(1:ℝ)/p) -
      (∑ p ∈ primesUpTo n,(1:ℝ)/p) ≤ Real.log 3+2 * |C|:=by
    have ha:=(abs_le.mp hmN).2
    have hb:=(abs_le.mp hmn).1
    linarith [le_abs_self C]
  let P:=primesUpTo N \ primesUpTo n
  have hsub:=Zei hnN
  have hterm (p:ℕ) (hp:p ∈ P) :
      (1 - (f p*conj (Zab t p)).re)/(p:ℝ) ≤ 2*(1/(p:ℝ)):=by
    have hprime:p.Prime:=(mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hnrm : ‖f p*conj (Zab t p)‖ ≤ 1:=by
      simpa only [norm_mul,norm_conj,Zbb,mul_one] using hf p hprime.pos
    have hre:=(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnrm)
    have hnum:1 - (f p*conj (Zab t p)).re ≤ 2:=by linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)
  have hs:=sum_le_sum (fun p hp => hterm p hp)
  rw [← mul_sum] at hs
  have heDist:=sum_sdiff hsub (f:=fun p:ℕ =>
    (1 - (f p*conj (Zab t p)).re)/(p:ℝ))
  have heMass:=sum_sdiff hsub (f:=fun p:ℕ => (1:ℝ)/p)
  change (∑ p ∈ P,(1 - (f p*conj (Zab t p)).re)/(p:ℝ)) +
    Zae f (Zab t) n = Zae f (Zab t) N at heDist
  change (∑ p ∈ P,(1:ℝ)/p)+(∑ p ∈ primesUpTo n,(1:ℝ)/p) =
    (∑ p ∈ primesUpTo N,(1:ℝ)/p) at heMass
  dsimp [K]
  linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma Zek {n N:ℕ} (hn:2 ≤ n) (hnN:n ≤ N)
    (hNc:N ≤ n^3) (hllN:0 ≤ Real.log (Real.log (N:ℝ))) :
    Real.log (Real.log (n:ℝ))/Real.log n ≤
      3*(Real.log (Real.log (N:ℝ))/Real.log N):=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
  have hN0:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hln:0 < Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < n))
  have hlN:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < N))
  have hlnN:Real.log (n:ℝ) ≤ Real.log (N:ℝ):=
    Real.log_le_log hn0 (by exact_mod_cast hnN)
  have hln3:Real.log (N:ℝ) ≤ 3*Real.log (n:ℝ):=by
    have h:=Real.log_le_log hN0 (show (N:ℝ) ≤ (n:ℝ)^3 by exact_mod_cast hNc)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ Real.log (Real.log (N:ℝ))/Real.log n:=
      div_le_div_of_nonneg_right (Real.log_le_log hln hlnN) hln.le
    _ ≤ 3*(Real.log (Real.log (N:ℝ))/Real.log N):=by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hln hlN).mpr
      nlinarith [mul_le_mul_of_nonneg_left hln3 hllN]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
theorem Zel [hGiven:Fact LocalBounds] : ∃ C X₀:ℝ,0 < C ∧
    ∀ (N:ℕ),X₀ ≤ N →
    ∀ (f:ℕ → ℂ),f 1 = 1 → Multiplicative f → OneBounded f →
    ∀ (M:ℝ),0 ≤ M →
      (∀ t ∈ Set.Icc (-(Real.log (N:ℝ)^8)) (Real.log (N:ℝ)^8),
        M ≤ Zae f (Zab t) N) →
      ‖∑ n ∈ Icc 1 N,f n‖ ≤ C*N *
        ((M+1)*Real.exp (-M)+Real.log (Real.log N)/Real.log N):=by
  exact hGiven.out.1
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped ComplexConjugate
lemma Zem (t u:ℝ) (n:ℕ) :
    Zab (t+u) n = Zab t n*Zab u n:=by
  simp only [Zab,add_mul,Complex.ofReal_add,Complex.exp_add]
lemma Zen (t:ℝ) {a b:ℕ} (ha:0 < a) (hb:0 < b) :
    Zab t (a*b) = Zab t a*Zab t b:=by
  have har:(0:ℝ) < a:=by exact_mod_cast ha
  have hbr:(0:ℝ) < b:=by exact_mod_cast hb
  simp only [Zab,Nat.cast_mul,Real.log_mul har.ne' hbr.ne',
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
noncomputable def Zao (f:ℕ → ℂ) (t:ℝ) (n:ℕ):ℂ:=
  f n*conj (Zab t n)
lemma ZbA (f:ℕ → ℂ) (hf:f 1 = 1) (t:ℝ) :
    Zao f t 1 = 1:=by simp [Zao,Zab,hf]
lemma Zcm (f:ℕ → ℂ) (hf:OneBounded f) (t:ℝ) :
    OneBounded (Zao f t):=by
  intro n hn
  simpa only [Zao,norm_mul,norm_conj,Zbb,mul_one]
    using hf n hn
lemma Zeo (f:ℕ → ℂ) (t u:ℝ) (N:ℕ) :
    Zae (Zao f t) (Zab u) N =
      Zae f (Zab (t+u)) N:=by
  unfold Zae
  apply sum_congr rfl
  intro p _
  simp only [Zao,Zem,map_mul,mul_assoc]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped ComplexConjugate
lemma Zcn (f:ℕ → ℂ) (hf:Multiplicative f) (t:ℝ) :
    Multiplicative (Zao f t):=by
  intro a b ha hb hab
  simp only [Zao,hf a b ha hb hab,Zen t ha hb,map_mul]
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped ComplexConjugate Classical
noncomputable def Zaf (F:ℕ → ℂ) (Q:Finset ℕ)
    (n:ℕ):ℂ:=F n*(mrtPrimeMask Q n:ℂ)
lemma ZbB (F:ℕ → ℂ) (hF:F 1 = 1)
    (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime) :
    Zaf F Q 1 = 1:=by
  simp only [Zaf,hF,ZdV Q hQ,Complex.ofReal_one,mul_one]
lemma Zco (F:ℕ → ℂ) (hF:Multiplicative F)
    (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime) :
    Multiplicative (Zaf F Q):=by
  intro m n hm hn hcop
  simp only [Zaf,hF m n hm hn hcop,
    ZdU Q hQ,Complex.ofReal_mul]
  ring
lemma ZbC (F:ℕ → ℂ) (hF:OneBounded F)
    (Q:Finset ℕ):OneBounded (Zaf F Q):=by
  intro n hn
  rw [Zaf,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Zbc Q n).1]
  exact (mul_le_mul (hF n hn) (Zbc Q n).2
    (Zbc Q n).1 zero_le_one).trans_eq (mul_one 1)
lemma Zep (F:ℕ → ℂ) (hF:F 1 = 1)
    (Q P:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime) (hP : ∀ p ∈ P,p.Prime) (u:ℝ) :
    Zag (Zaf F Q) P u 1 = 1:=by
  simp only [Zag,ZbB F hF Q hQ,
    Zbw P hP,Complex.ofReal_one,mul_one]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zeq (F:ℕ → ℂ) (n:ℕ) :
    (∑ i ∈ range (n+1),if i = 0 then 0 else F i) = ∑ i ∈ Icc 1 n,F i:=by
  rw [Nat.range_succ_eq_Icc_zero,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true,zero_add]
  have he:Ioc 0 n = Icc 1 n:=by ext i; simp only [mem_Ioc,mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [if_neg (by have:=(mem_Icc.mp hi).1; omega)]
lemma Zer (F:ℕ → ℂ) {m n:ℕ} (hmn:m < n) :
    (∑ i ∈ Ioc m n,F i/(i:ℂ)) =
      ((1/(n:ℝ):ℝ):ℂ)*(∑ i ∈ Icc 1 n,F i) -
      ((1/(m+1:ℕ):ℝ):ℂ)*(∑ i ∈ Icc 1 m,F i) -
      ∑ i ∈ Ioc m (n - 1),
        (((1/(i+1:ℕ):ℝ):ℂ) - ((1/(i:ℝ):ℝ):ℂ)) *
          (∑ j ∈ Icc 1 i,F j):=by
  have he:=sum_Ioc_by_parts
    (fun i:ℕ => ((1/(i:ℝ):ℝ):ℂ))
    (fun i:ℕ => if i = 0 then (0:ℂ) else F i) hmn
  simp only [smul_eq_mul,Zeq] at he
  convert! he using 1
  apply sum_congr rfl
  intro i hi
  have hi0:i ≠ 0:=by have:=(mem_Ioc.mp hi).1; omega
  simp only [if_neg hi0,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast]
  ring
lemma Zes {i:ℕ} (hi:0 < i) :
    |1/((i+1:ℕ):ℝ) - 1/(i:ℝ)| * i =
      1/((i+1:ℕ):ℝ):=by
  have hiR:(0:ℝ) < i:=by exact_mod_cast hi
  have hle:1/((i+1:ℕ):ℝ) ≤ 1/(i:ℝ):=
    one_div_le_one_div_of_le hiR (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  push_cast
  field_simp
  ring
theorem Zet (F:ℕ → ℂ) {m n:ℕ}
    (hm:0 < m) (hmn:m ≤ n) (hn3:n ≤ 3*m)
    {A:ℝ} (hA:0 ≤ A)
    (hF : ∀ k ∈ Icc m n,‖∑ i ∈ Icc 1 k,F i‖ ≤ A*k) :
    ‖∑ i ∈ Ioc m n,F i/(i:ℂ)‖ ≤ 5*A:=by
  by_cases he:m = n
  · subst n
    simp only [Ioc_eq_empty_of_le le_rfl,sum_empty,norm_zero]
    positivity
  have hmn' : m < n:=lt_of_le_of_ne hmn he
  have hmR:(0:ℝ) < m:=by exact_mod_cast hm
  have hnR:(0:ℝ) < n:=by exact_mod_cast (hm.trans_le hmn)
  have htop : ‖((1/(n:ℝ):ℝ):ℂ)*(∑ i ∈ Icc 1 n,F i)‖ ≤ A:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    calc
      _ ≤ (1/(n:ℝ))*(A*n):=
        mul_le_mul_of_nonneg_left (hF n (mem_Icc.mpr ⟨hmn,le_rfl⟩)) (by positivity)
      _ = _:=by field_simp
  have hbot : ‖((1/(m+1:ℕ):ℝ):ℂ)*(∑ i ∈ Icc 1 m,F i)‖ ≤ A:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    calc
      _ ≤ (1/((m+1:ℕ):ℝ))*(A*m):=
        mul_le_mul_of_nonneg_left (hF m (mem_Icc.mpr ⟨le_rfl,hmn⟩)) (by positivity)
      _ ≤ A:=by
        rw [one_div,inv_mul_eq_div]
        apply (div_le_iff₀ (by positivity:(0:ℝ) < (m+1:ℕ))).mpr
        push_cast
        nlinarith
  have hterm (i:ℕ) (hi:i ∈ Ioc m (n - 1)) :
      ‖(((1/(i+1:ℕ):ℝ):ℂ) - ((1/(i:ℝ):ℝ):ℂ)) *
        (∑ j ∈ Icc 1 i,F j)‖ ≤ A/(m:ℝ):=by
    have hi0:0 < i:=hm.trans (mem_Ioc.mp hi).1
    have hin:i ≤ n:=(mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |1/((i+1:ℕ):ℝ) - 1/(i:ℝ)| * (A*i):=
        mul_le_mul_of_nonneg_left (hF i (mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,hin⟩))
          (abs_nonneg _)
      _ = A*(1/((i+1:ℕ):ℝ)):=by
        rw [mul_left_comm,Zes hi0]
      _ ≤ A*(1/(m:ℝ)):=by
        apply mul_le_mul_of_nonneg_left _ hA
        apply one_div_le_one_div_of_le hmR
        exact_mod_cast (show m ≤ i+1 by have:=(mem_Ioc.mp hi).1; omega)
      _ = _:=by ring
  have hsum : ‖∑ i ∈ Ioc m (n - 1),
      (((1/(i+1:ℕ):ℝ):ℂ) - ((1/(i:ℝ):ℝ):ℂ)) *
        (∑ j ∈ Icc 1 i,F j)‖ ≤ 3*A:=by
    calc
      _ ≤ ∑ i ∈ Ioc m (n - 1),A/(m:ℝ):=
        (norm_sum_le _ _).trans (sum_le_sum hterm)
      _ = ((Ioc m (n - 1)).card:ℝ)*(A/(m:ℝ)):=by simp
      _ ≤ (n:ℝ)*(A/(m:ℝ)):=by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hA hmR.le)
        exact_mod_cast (show (Ioc m (n - 1)).card ≤ n by rw [Nat.card_Ioc]; omega)
      _ ≤ (3*(m:ℝ))*(A/(m:ℝ)):=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn3) (div_nonneg hA hmR.le)
      _ = _:=by field_simp
  rw [Zer F hmn']
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ (A+A)+3*A:=
      add_le_add ((norm_sub_le _ _).trans (add_le_add htop hbot)) hsum
    _ = 5*A:=by ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical ComplexConjugate
lemma Zeu (N:ℕ) {a:ℝ} (ha:1 ≤ a) :
    ((Icc 1 (4*N)).filter (fun m:ℕ => (N:ℝ) < a*(m:ℝ) ∧ a*(m:ℝ) ≤ 2*N)) =
      Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊:=by
  have ha0:0 < a:=by linarith
  have hN0:(0:ℝ) ≤ N:=Nat.cast_nonneg N
  have hfloor : ⌊(2*N:ℝ)/a⌋₊ ≤ 4*N:=by
    apply Nat.floor_le_of_le
    have hdiv:(2*N:ℝ)/a ≤ 2*N:=div_le_self (by positivity) ha
    push_cast
    linarith
  ext m
  constructor
  · intro hm
    obtain ⟨hm,hlo,hhi⟩:=mem_filter.mp hm
    apply mem_Ioc.mpr
    constructor
    · apply (Nat.floor_lt (div_nonneg hN0 ha0.le)).mpr
      apply (div_lt_iff₀ ha0).mpr
      simpa only [mul_comm] using hlo
    · apply Nat.le_floor
      apply (le_div_iff₀ ha0).mpr
      simpa only [mul_comm] using hhi
  · intro hm
    obtain ⟨hlo,hhi⟩:=mem_Ioc.mp hm
    have hloR:=(Nat.floor_lt (div_nonneg hN0 ha0.le)).mp hlo
    have hhiR:(m:ℝ) ≤ (2*N:ℝ)/a:=
      (Nat.le_floor_iff (by positivity)).mp hhi
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,hhi.trans hfloor⟩,?_⟩
    constructor
    · simpa only [mul_comm] using (div_lt_iff₀ ha0).mp hloR
    · simpa only [mul_comm] using (le_div_iff₀ ha0).mp hhiR
lemma Zbf (N:ℕ) {a:ℝ} (ha:0 < a)
    (hx:2 ≤ (N:ℝ)/a) :
    0 < ⌊(N:ℝ)/a⌋₊ ∧
      ⌊(N:ℝ)/a⌋₊ ≤ ⌊(2*N:ℝ)/a⌋₊ ∧
      ⌊(2*N:ℝ)/a⌋₊ ≤ 3 * ⌊(N:ℝ)/a⌋₊:=by
  have hN0:(0:ℝ) ≤ N:=Nat.cast_nonneg N
  have hm2:2 ≤ ⌊(N:ℝ)/a⌋₊:=Nat.le_floor (by exact hx)
  have hlow:=Nat.lt_floor_add_one ((N:ℝ)/a)
  have hhigh:=Nat.floor_le (show 0 ≤ (2*N:ℝ)/a by positivity)
  have hdouble:(N:ℝ)/a ≤ (2*N:ℝ)/a:=by
    calc
      _ ≤ 2*((N:ℝ)/a):=by linarith
      _ = _:=by ring
  refine ⟨by omega,Nat.floor_le_floor hdouble,?_⟩
  have hid:(2*N:ℝ)/a = 2*((N:ℝ)/a):=by ring
  conv at hhigh => rhs; rw [hid]
  have hm2R:(2:ℝ) ≤ ⌊(N:ℝ)/a⌋₊:=by exact_mod_cast hm2
  have hu:(⌊(2*N:ℝ)/a⌋₊ : ℝ) ≤ 3*(⌊(N:ℝ)/a⌋₊ : ℝ):=by linarith
  exact_mod_cast hu
lemma Zev (F:ℕ → ℂ) (n:ℕ) (t:ℝ) :
    Zbv F n t = (F n*conj (Zab t n))/(n:ℂ):=by
  have he:conj (Zab t n) =
      Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
    rw [Zab,← Complex.exp_conj]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
      Complex.ofReal_mul]
    ring
  rw [Zbv,he]
  ring
lemma Zew (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) {a:ℝ} (ha:1 ≤ a) (t:ℝ) :
    Zay P F N a t =
      ∑ n ∈ Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊,
        ((F n*conj (Zab t n)) /
          ((Zad P n:ℂ)+1))/(n:ℂ):=by
  unfold Zay
  rw [← sum_filter,Zeu N ha]
  apply sum_congr rfl
  intro n _
  rw [Zev]
  push_cast
  ring
theorem Zcp (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) {a:ℝ} (ha:1 ≤ a) (hx:2 ≤ (N:ℝ)/a)
    (t:ℝ) {A:ℝ} (hA:0 ≤ A)
    (hprefix : ∀ k ∈ Icc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊,
      ‖∑ n ∈ Icc 1 k,(F n*conj (Zab t n)) /
        ((Zad P n:ℂ)+1)‖ ≤ A*k) :
    ‖Zay P F N a t‖ ≤ 5*A:=by
  rw [Zew P F N ha]
  obtain ⟨hm,hmn,hn3⟩:=Zbf N (by linarith:0 < a) hx
  exact Zet _ hm hmn hn3 hA hprefix
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zaw (H:ℝ) (k:ℕ):ℝ:=
  Real.exp ((k:ℝ)/H)
lemma Zex {H Q:ℝ} (hH:0 < H) (hQ:1 ≤ Q)
    {k:ℕ} (hk:k ≤ ⌊H*Real.log Q⌋₊):Zaw H k ≤ Q:=by
  have hQ0:0 < Q:=zero_lt_one.trans_le hQ
  have hf:(⌊H*Real.log Q⌋₊ : ℝ) ≤ H*Real.log Q:=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hQ))
  have hkR:(k:ℝ) ≤ ⌊H*Real.log Q⌋₊:=by exact_mod_cast hk
  calc
    _ ≤ Real.exp (Real.log Q):=Real.exp_le_exp.mpr
      ((div_le_iff₀ hH).mpr (by nlinarith))
    _ = _:=Real.exp_log hQ0
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
lemma Zey {H P:ℝ} (hH:1 ≤ H) (hP:0 < P)
    {k:ℕ} (hk : ⌊H*Real.log P⌋₊ ≤ k) :
    Real.exp (-1)*P ≤ Zaw H k:=by
  have hH0:0 < H:=by linarith
  have hkR:(⌊H*Real.log P⌋₊ : ℝ) ≤ k:=by exact_mod_cast hk
  have hf:H*Real.log P < (k:ℝ)+1:=
    (Nat.lt_floor_add_one (H*Real.log P)).trans_le (by linarith)
  have hi:(1:ℝ)/H ≤ 1:=(div_le_one hH0).mpr hH
  have hl:Real.log P - 1 ≤ (k:ℝ)/H:=by
    have hh:Real.log P < ((k:ℝ)+1)/H:=
      (lt_div_iff₀ hH0).mpr (by nlinarith)
    rw [add_div] at hh
    linarith
  calc
    _ = Real.exp (Real.log P - 1):=by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hP]
      ring
    _ ≤ _:=Real.exp_le_exp.mpr hl
lemma Zez {H P Q:ℝ} (hH:1 ≤ H) (hP:0 < P) (hQ:1 ≤ Q)
    {k:ℕ} (hk:k ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊) :
    Real.exp (-1)*P ≤ Zaw H k ∧ Zaw H k ≤ Q:=
  ⟨Zey hH hP (mem_Icc.mp hk).1,
    Zex (by linarith) hQ (mem_Icc.mp hk).2⟩
end TwoPointCorrelations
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
noncomputable def Zas (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
  ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma Zcq {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
    (hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
  have hp:(-(s+1)).re < -1:=by simp only [neg_re,add_re,one_re]; linarith
  have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma Zcr {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
    (_hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    ‖Zas A u s‖ ≤ D*u^(-s.re)/s.re:=by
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
open Finset
noncomputable def Zai (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
  (∑ n ∈ Icc 1 ⌊t⌋₊,f n) - c*t
lemma Zbg (f:ℕ → ℂ) (c:ℂ) :
    Measurable (Zai f c):=by
  exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N,f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def regularSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
  c+s*Zas (Zai f c) 1 s
lemma ZeA {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
    (hf : ∀ n,‖f n‖ ≤ 1) (hD:0 ≤ D)
    (hb : ∀ t,1 < t → ‖Zai f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1):=by
  have hO:(fun n => ∑ k ∈ Icc 1 n,‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):=by
    refine isBigO_iff.mpr ⟨1,.of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one,one_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n,(1:ℝ):=sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)|:=by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA:=Zcq zero_lt_one hD (Zbg f c) hb
    (zero_lt_one.trans hs)
  have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
  have he (t:ℝ) (ht:1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
      Zai f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
    have ht0:(t:ℂ) ≠ 0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):=by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [Zai]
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
  dsimp [regularSeries,Zas]
  field_simp [hs0]
  ring
lemma Zcs {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
    ∑ k ∈ Icc 0 N,f k = ∑ k ∈ Icc 1 N,f k:=by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]
lemma ZeB {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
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
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Zcs hf]
    ring
  simp only [Nat.cast_one,Complex.ofReal_natCast,Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,Zcs hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma Zct {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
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
lemma Zcu {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
    (hD:0 ≤ D) (hb : ∀ t,1 < t → ‖Zai f c t‖ ≤ D)
    {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) -
      Zai f c N*(N:ℂ)^(-s) +
      s*Zas (Zai f c) N s -
      c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hn0:(N:ℂ) ≠ 0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi:=Zcq zero_lt_one hD (Zbg f c) hb hs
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
  have hiA:IntervalIntegrable (fun t:ℝ => Zai f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint:(∫ t in (1:ℝ)..N,(∑ n ∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N,Zai f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [Zai]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab:=ZeB hf hN hs
  rw [hint,←htail] at hab
  have hpow:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):=by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc:=Zct hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,Zas]
  rw [hab]
  simp only [Zai,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma ZeC {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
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
lemma ZeD {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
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
lemma ZeE {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
    (hf0:f 0 = 0) (hf : ∀ n,‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD:0 ≤ D)
    (hb : ∀ t,1 ≤ t → ‖Zai f c t‖ ≤ D)
    (hε:0 < ε) (hε1:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
    (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hNP:=zero_lt_one.trans_le hNR
  have hs0:0 < s.re:=by linarith
  have hhalf:1/2 ≤ s.re:=by linarith
  have htail:=Zcr hNP hD (Zbg f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖Zai f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):=by
    rw [norm_mul,←Complex.ofReal_natCast N,Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖Zai f c N*(N:ℂ)^(-s)‖ +
      ‖s*Zas (Zai f c) N s‖ ≤ 2*(N:ℝ)^ε:=by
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
      simpa using ZeD hε hNR hs)
  have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):=Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [Zcu hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ +
        (‖Zai f c N*(N:ℂ)^(-s)‖ +
        ‖s*Zas (Zai f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - Zai f c N*(N:ℂ)^(-s) +
             s*Zas (Zai f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - Zai f c N*(N:ℂ)^(-s)‖ +
             ‖s*Zas (Zai f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _:=by
          have htri:=norm_sub_le (∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) (Zai f c N*(N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (ZeC hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _:=by ring
lemma ZeF {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
      f 0 = 0 → (∀ n,‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t,1 ≤ t → ‖Zai f c t‖ ≤ D) →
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
  have hcut:=ZeE hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε):=hcut
    _ ≤ K₀*(2*B)^(2*ε):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _:=by rw [Real.mul_rpow (by norm_num) (by linarith:0 ≤ B)]; ring
def Zaq (f:ℕ → ℂ) (n:ℕ):ℂ:=if n = 0 then 0 else f n
lemma Zcv (f:ℕ → ℂ):Zaq f 0 = 0:=by simp [Zaq]
lemma Zcw {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) (n:ℕ) :
    ‖Zaq f n‖ ≤ 1:=by
  by_cases hn:n=0 <;> simp [Zaq,hn,hf]
lemma ZeG (f:ℕ → ℂ) (N:ℕ) :
    ∑ n ∈ Icc 1 N,Zaq f n = ∑ n ∈ Icc 1 N,f n:=by
  apply sum_congr rfl
  intro n hn
  simp [Zaq,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f:ℕ → ℂ) (s:ℂ) :
    LSeries (Zaq f) s = LSeries f s:=by
  apply LSeries_congr
  intro n hn
  simp [Zaq,hn]
lemma ZaQ {t:ℝ} (ht:1 ≤ t) :
    ‖Zai (Zaq (fun _ => 1)) 1 t‖ ≤ 1:=by
  simp only [Zai,ZeG,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0:=(show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have:=Nat.lt_floor_add_one t
  linarith
end LargePrimeGaps
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaR (P:Finset ℕ) (N:ℕ):Finset (Finset ℕ):=by
  classical
  exact P.powerset.filter (fun D => (∏ p ∈ D,p) ≤ N)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def Zbh (P:Finset ℕ) (h:ℕ):Finset (Fin h → ℕ):=by
  classical
  exact (Fintype.piFinset (fun _:Fin h => P)).filter StrictMono
theorem ZaS {P:Finset ℕ} {h:ℕ} {v:Fin h → ℕ} :
    v ∈ Zbh P h ↔ (∀ i,v i ∈ P) ∧ StrictMono v:=by
  classical
  simp only [Zbh,mem_filter,Fintype.mem_piFinset]
theorem ZeH (P:Finset ℕ) (h:ℕ)
    (f:Finset ℕ → ℝ) :
    (∑ D ∈ P.powersetCard h,f D) =
      ∑ v ∈ Zbh P h,f (univ.image v):=by
  classical
  symm
  apply sum_bij (fun v _ => univ.image v)
  · intro v hv
    obtain ⟨hvP,hvmono⟩:=ZaS.mp hv
    apply mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩:=mem_image.mp hp
      exact hvP i
    · rw [card_image_of_injective _ hvmono.injective,card_univ,Fintype.card_fin]
  · intro v hv w hw he
    have hvmono:=(ZaS.mp hv).2
    have hwmono:=(ZaS.mp hw).2
    have hcard:(univ.image v).card = h:=by
      rw [card_image_of_injective _ hvmono.injective,card_univ,Fintype.card_fin]
    have hvord:=orderEmbOfFin_unique hcard (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩) hvmono
    have hword:=orderEmbOfFin_unique hcard
      (fun i => by rw [he]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩) hwmono
    exact hvord.trans hword.symm
  · intro D hD
    obtain ⟨hDP,hcard⟩:=mem_powersetCard.mp hD
    refine ⟨D.orderEmbOfFin hcard,?_,?_⟩
    · exact ZaS.mpr
        ⟨fun i => hDP (D.orderEmbOfFin_mem hcard i),(D.orderEmbOfFin hcard).strictMono⟩
    · exact D.image_orderEmbOfFin_univ hcard
  · intros; rfl
theorem ZeI {h:ℕ} {v:Fin h → ℕ} (hv:StrictMono v)
    (f:ℕ → ℝ):(∏ p ∈ univ.image v,f p) = ∏ i,f (v i):=
  prod_image hv.injective.injOn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def ZaG (Q:Finset ℕ) (N:ℕ):Finset ℕ:=by
  classical
  exact (Ioc 0 N).filter (fun n => ∃ p ∈ Q,p^2 ∣ n)
theorem ZeJ (Q:Finset ℕ) (N:ℕ) :
    (ZaG Q N).card ≤ ∑ p ∈ Q,N/p^2:=by
  classical
  have heq:ZaG Q N =
      Q.biUnion (fun p => (Ioc 0 N).filter (fun n => p^2 ∣ n)):=by
    ext n
    simp only [ZaG,mem_filter,mem_biUnion]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ p ∈ Q,((Ioc 0 N).filter (fun n => p^2 ∣ n)).card:=card_biUnion_le
    _ = _:=by simp only [Nat.Ioc_filter_dvd_card_eq_div]
theorem ZeK (Q:Finset ℕ) (N:ℕ)
    {K:ℕ} (hK:K ≠ 0) (hQ : ∀ p ∈ Q,K < p) :
    ((ZaG Q N).card:ℝ) ≤ (N:ℝ)/K:=by
  have hcard:((ZaG Q N).card:ℝ) ≤
      ∑ p ∈ Q,((N/p^2:ℕ):ℝ):=by
    exact_mod_cast ZeJ Q N
  calc
    _ ≤ ∑ p ∈ Q,((N/p^2:ℕ):ℝ):=hcard
    _ ≤ ∑ p ∈ Q,(N:ℝ)/(p:ℝ)^2:=by
      apply sum_le_sum
      intro p _
      exact_mod_cast (Nat.cast_div_le (m:=N) (n:=p^2) :
        ((N/p^2:ℕ):ℝ) ≤ (N:ℝ)/(p^2:ℕ))
    _ = (N:ℝ) * ∑ p ∈ Q,1/(p:ℝ)^2:=by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ (N:ℝ)*(1/K):=
      mul_le_mul_of_nonneg_left (ZdB Q hK hQ) (Nat.cast_nonneg N)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
lemma ZeL {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (z:ι → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) (n:ℕ) :
    ‖binLabel E z n‖ ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  · rw [ZaP hn,norm_prod]
    apply Finset.prod_le_one
    · intro i _
      exact norm_nonneg _
    · intro i _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz i)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma ZeM (g:ℕ → ℂ) (w:ℕ → ℝ)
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
lemma Zcx {E:Type*} [AddCommMonoid E] (g:ℤ → E)
    (L:ℤ) (N:ℕ) :
    ∑ n ∈ Icc L (L+(N:ℤ)-1),g n = ∑ i ∈ range N,g (L+i):=by
  rw [Int.Icc_eq_finset_map,sum_map]
  simp only [sub_add_cancel,add_sub_cancel_left,Int.toNat_natCast]
  rfl
lemma ZeN (g:ℤ → ℂ) (w:ℤ → ℝ)
    (L R:ℤ) {D:ℝ} (hD:0 ≤ D)
    (hw : ∀ n,L ≤ n → 0 ≤ w n)
    (hanti:AntitoneOn w (Set.Ici L))
    (hpartial : ∀ V,L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,w n • g n‖ ≤ D*w L:=by
  by_cases hLR:L ≤ R
  · let N:=(R+1-L).toNat
    have hN:(N:ℤ) = R+1-L:=Int.toNat_of_nonneg (by omega)
    have hR:R = L+(N:ℤ)-1:=by omega
    rw [hR,Zcx]
    have hh:=ZeM (fun i => g (L+i))
      (fun i => w (L+i)) hD (fun i => hw _ (by omega))
      (fun i j hij => hanti (by simp) (by simp) (by omega))
      (N:=N) (by
        intro k hk
        by_cases hk0:k = 0
        · simpa [hk0] using hD
        · rw [←Zcx]
          exact hpartial _ (by omega) (by omega))
    simpa only [Nat.cast_zero,add_zero] using hh
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR),sum_empty,norm_zero]
    exact mul_nonneg hD (hw L le_rfl)
lemma ZeO (g:ℤ → ℂ) (L R:ℤ)
    {D σ:ℝ} (hL:0 < L) (hD:0 ≤ D) (hσ:0 ≤ σ)
    (hpartial : ∀ V,L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,(((n:ℝ)^(-σ):ℝ):ℂ)*g n‖ ≤ D*(L:ℝ)^(-σ):=by
  have hh:=ZeN g (fun n => (n:ℝ)^(-σ)) L R hD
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
def Zar (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Filter Problem337
open scoped Topology
theorem ZeP [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |Z| → |Z| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R,Zar (a*n+Z*Real.log n)‖ ≤
          A*U^(1-δ):=by
  exact hGiven.out.2.2 B hB
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Complex Problem337
noncomputable def ZaK {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (k:ZMod q):ℂ:=
  (q:ℂ)⁻¹*ZMod.dft (fun n => χ n) k
lemma ZeQ {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (k:ZMod q) :
    ‖ZaK χ k‖ ≤ 1:=by
  have hsum : ‖ZMod.dft (fun n => χ n) k‖ ≤ (q:ℝ):=by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ n:ZMod q,‖ZMod.stdAddChar (-(n*k)) • χ n‖:=norm_sum_le _ _
      _ ≤ ∑ _n:ZMod q,(1:ℝ):=by
        apply sum_le_sum
        intro n _
        simpa [smul_eq_mul,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe] using χ.norm_le_one n
      _ = q:=by simp
  rw [ZaK,norm_mul,norm_inv,Complex.norm_natCast]
  have hq:0 < (q:ℝ):=by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)).trans_eq
    (inv_mul_cancel₀ hq.ne')
lemma ZeR {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (n:ZMod q) :
    χ n = ∑ k:ZMod q,ZaK χ k*ZMod.stdAddChar (k*n):=by
  have h:=congrFun ((ZMod.dft (N:=q) (E:=ℂ)).symm_apply_apply (fun n => χ n)) n
  rw [ZMod.invDFT_apply] at h
  rw [←h,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [ZaK,smul_eq_mul]
  ring
lemma ZeS {q:ℕ} [NeZero q] (k:ZMod q) (n:ℤ) :
    ZMod.stdAddChar (k*(n:ZMod q)) =
      Zar ((k.val:ℝ)/q*(n:ℝ)):=by
  conv_lhs => rw [←ZMod.natCast_zmod_val k]
  have he:(k.val:ZMod q)*(n:ZMod q) = ((k.val:ℤ)*n:ℤ):=by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold Zar
  congr 1
  push_cast
  ring
lemma ZeT (x y:ℝ) :
    Zar (x+y) = Zar x*Zar y:=
  ZdG x y
lemma ZeU {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (S:Finset ℤ) (Z:ℝ) :
    (∑ n ∈ S,χ (n:ZMod q)*Zar (Z*Real.log (n:ℝ))) =
      ∑ k:ZMod q,ZaK χ k *
        ∑ n ∈ S,Zar ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ)):=by
  conv_lhs => arg 2; ext n; rw [ZeR χ (n:ZMod q),sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [ZeS,ZeT,mul_assoc]
lemma ZeV {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (S:Finset ℤ) (Z K:ℝ) (_hK:0 ≤ K)
    (hbound : ∀ a:ℝ,‖∑ n ∈ S,
      Zar (a*(n:ℝ)+Z*Real.log (n:ℝ))‖ ≤ K) :
    ‖∑ n ∈ S,χ (n:ZMod q)*Zar (Z*Real.log (n:ℝ))‖ ≤ (q:ℝ)*K:=by
  rw [ZeU]
  calc
    _ ≤ ∑ k:ZMod q,‖ZaK χ k *
        ∑ n ∈ S,Zar ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ))‖:=norm_sum_le _ _
    _ ≤ ∑ _k:ZMod q,K:=by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact (mul_le_mul (ZeQ χ k)
        (hbound _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = (q:ℝ)*K:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Problem337
open scoped Topology
lemma ZeW (t:ℝ) {n:ℤ} (hn:0 < n) :
    (n:ℂ)^(-((t:ℂ)*I)) =
      Zar ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hnC:(n:ℂ) ≠ 0:=by exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←Complex.ofReal_log hn0.le]
  unfold Zar
  congr 1
  push_cast
  field_simp
theorem ZeX [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (t:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(1-δ):=by
  obtain ⟨A,δ,hA,hδ,hbound⟩:=ZeP B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro q _ χ t L R hlo hhi hL hR
  have he:(∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*
        Zar ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
    apply Finset.sum_congr rfl
    intro n hn
    have hLn:(L:ℝ) ≤ (n:ℝ):=by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0:(0:ℝ) < n:=hU.trans_le (hL.trans hLn)
    rw [ZeW t (by exact_mod_cast hn0)]
  rw [he]
  have hh:=ZeV χ (Finset.Icc L R) (-t/(2*Real.pi))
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
lemma ZeY {q:ℕ} (χ:DirichletCharacter ℂ q)
    (σ t:ℝ) {n:ℤ} (hn:0 < n) :
    χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) =
      (((n:ℝ)^(-σ):ℝ):ℂ)*(χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))):=by
  have hnR:(0:ℝ) < n:=by exact_mod_cast hn
  rw [show -((σ:ℂ)+(t:ℂ)*I) = ((-σ:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring]
  rw [cpow_add _ _ (by exact_mod_cast (ne_of_gt hn))]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←ofReal_cpow hnR.le]
  ring
lemma ZeZ {U L σ δ D:ℝ}
    (hU:1 ≤ U) (hUL:U ≤ L) (hσ:1 ≤ σ) (hD:0 ≤ D) :
    D*U^(1-δ)*L^(-σ) ≤ D*U^(-δ):=by
  have hL:0 < L:=lt_of_lt_of_le zero_lt_one (hU.trans hUL)
  have hw:L^(-σ) ≤ U^(-1:ℝ):=by
    exact (Real.rpow_le_rpow_of_exponent_le (hU.trans hUL) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hU) hUL (by norm_num))
  calc
    _ ≤ D*U^(1-δ)*U^(-1:ℝ):=mul_le_mul_of_nonneg_left hw (by positivity)
    _ = D*U^(-δ):=by rw [mul_assoc,←Real.rpow_add (by linarith)]; congr 2; ring
theorem Zfa [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (σ t:ℝ) (L R:ℤ),1 ≤ σ →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(-δ):=by
  obtain ⟨A,δ,hA,hδ,hh⟩:=ZeX B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with U hh hU
  intro q _ χ σ t L R hσ hlo hhi hL hR
  have hL0:0 < L:=by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hU.trans hL))
  have he:(∑ n ∈ Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) =
      ∑ n ∈ Icc L R,(((n:ℝ)^(-σ):ℝ):ℂ)*
        (χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))):=by
    apply sum_congr rfl
    intro n hn
    exact ZeY χ σ t (hL0.trans_le (mem_Icc.mp hn).1)
  rw [he]
  have hb:=ZeO
    (fun n => χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) L R hL0
    (D:=(q:ℝ)*A*U^(1-δ)) (by positivity) (by linarith:0 ≤ σ)
    (fun V _ hV => hh q χ t L V hlo hhi hL ((by exact_mod_cast hV:(V:ℝ) ≤ R).trans hR))
  exact hb.trans (ZeZ hU hL hσ (by positivity))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zcy (f:ℤ → ℂ) {a b c:ℤ} (hab:a ≤ b) (hbc:b ≤ c) :
    (∑ n ∈ Ioc a b,f n)+(∑ n ∈ Ioc b c,f n) = ∑ n ∈ Ioc a c,f n:=by
  rw [←Ioc_union_Ioc_eq_Ioc hab hbc,sum_union]
  apply disjoint_left.mpr
  intro n hn hn'
  have:=mem_Ioc.mp hn
  have:=mem_Ioc.mp hn'
  omega
lemma Zfb (f:ℤ → ℂ) {N:ℤ} (hN:0 < N)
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
      rw [←Zcy f hpow hnext]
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
lemma Zcz {E:Type*} [AddCommMonoid E] (f:ℤ → E) (a b:ℕ) :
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
lemma Zfc {q:ℕ} (χ:DirichletCharacter ℂ q)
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
open Filter
open scoped Topology
lemma Zfd {α:ℝ} (hα:0 < α) :
    ∀ᶠ X:ℝ in atTop,∀ a:ℝ,Real.exp (-1)*X^α ≤ a →
      1 ≤ Real.log a ∧ (α/2)*Real.log X ≤ Real.log a:=by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4/α)),
    eventually_gt_atTop (0:ℝ)] with X hlog hX a ha
  have hprod:0 < Real.exp (-1)*X^α:=by positivity
  have hh:=Real.log_le_log hprod ha
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hX _).ne',
    Real.log_exp,Real.log_rpow hX] at hh
  have hlarge:=(div_le_iff₀ hα).mp hlog
  constructor <;> nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
noncomputable def ZcA (H α β X:ℝ):Finset ℕ:=
  Icc ⌊H*Real.log (X^α)⌋₊ ⌊H*Real.log (X^β)⌋₊
lemma Zfe {H α β X:ℝ} (hH:1 ≤ H)
    (hβ:0 ≤ β) (hX:1 ≤ X) {k:ℕ} (hk:k ∈ ZcA H α β X) :
    Real.exp (-1)*X^α ≤ Zaw H k ∧ Zaw H k ≤ X^β:=by
  exact Zez hH (Real.rpow_pos_of_pos (by linarith) _)
    (Real.one_le_rpow hX hβ) hk
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem Zff (A:ℝ) {α β:ℝ} (hα:0 < α) (hβ:β < 1) :
    ∀ᶠ N:ℕ in atTop,∀ a:ℝ,
      Real.exp (-1)*(N:ℝ)^α ≤ a → a ≤ (N:ℝ)^β →
      A ≤ a ∧ 1 ≤ a ∧ 2 ≤ (N:ℝ)/a ∧ 2*(N:ℝ) ≤ a^(4/α):=by
  have hgrow:=((tendsto_rpow_atTop hα).const_mul_atTop (Real.exp_pos (-1))).comp
    tendsto_natCast_atTop_atTop
  have hratio:=(tendsto_rpow_atTop (show 0<1-β by linarith)).comp
    tendsto_natCast_atTop_atTop
  have hlog:=(Zfd hα).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hgrow.eventually (eventually_ge_atTop (max A 1)),
    hratio.eventually (eventually_ge_atTop 2),hlog,eventually_ge_atTop (2:ℕ)] with
    N hA hr hlog hN a ha haβ
  have hn:(0:ℝ)< N:=by exact_mod_cast lt_of_lt_of_le (by norm_num:0<2) hN
  have ha1:1 ≤ a:=(le_max_right A 1).trans (hA.trans ha)
  have ha0:0 < a:=by linarith
  have htwo:2*(N:ℝ)^β ≤ N:=by
    calc
      _ ≤ (N:ℝ)^(1-β)*(N:ℝ)^β:=mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _:=by rw [← Real.rpow_add hn]; norm_num
  have hlogA:=(hlog a ha).2
  have hpow:(N:ℝ)^2 ≤ a^(4/α):=by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos ha0]
    apply Real.exp_le_exp.mpr
    calc
      _ = (4/α)*((α/2)*Real.log (N:ℝ)):=by field_simp; ring
      _ ≤ (4/α)*Real.log a:=mul_le_mul_of_nonneg_left hlogA (by positivity)
      _ = _:=mul_comm _ _
  refine ⟨(le_max_left A 1).trans (hA.trans ha),ha1,?_,?_⟩
  · apply (le_div_iff₀ ha0).mpr
    linarith
  · apply le_trans _ hpow
    have hn2:(2:ℝ)≤ N:=by exact_mod_cast hN
    nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem Zfg :
    ∀ᶠ N:ℕ in atTop,∀ a:ℝ,1 ≤ a → a ≤ (N:ℝ)^(1/4:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ) ∧
      (N:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 ∧
      (⌊(2*N:ℝ)/a⌋₊:ℝ) ≤ 2*(N:ℝ):=by
  have hg:=((tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/4)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with N hquarter hN a ha haN
  have hn:(0:ℝ)< N:=by exact_mod_cast lt_of_lt_of_le (by norm_num:0<1) hN
  have hn1:(1:ℝ)≤ N:=by exact_mod_cast hN
  have ha0:0< a:=by linarith
  have hs:1 ≤ (N:ℝ)^(1/2:ℝ):=Real.one_le_rpow hn1 (by norm_num)
  have hidentity:(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/4:ℝ)=N:=by
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    norm_num
  have hx:2*(N:ℝ)^(1/2:ℝ) ≤ (N:ℝ)/a:=by
    apply (le_div_iff₀ ha0).mpr
    calc
      _ ≤ 2*(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ):=by gcongr
      _ ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/4:ℝ):=by
        change 2 ≤ (N:ℝ)^(1/4:ℝ) at hquarter
        nlinarith only [hquarter,show 0 ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ) by positivity]
      _ = _:=hidentity
  have hfloor:=Nat.lt_floor_add_one ((N:ℝ)/a)
  have hm:(N:ℝ)^(1/2:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ):=by nlinarith
  have hmn : ⌊(N:ℝ)/a⌋₊ ≤ ⌊(2*N:ℝ)/a⌋₊:=by
    apply Nat.floor_mono
    gcongr
    linarith
  have hns:(N:ℝ)^(1/2:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ):=
    hm.trans (by exact_mod_cast hmn)
  refine ⟨hm,?_,?_⟩
  · have hh:=pow_le_pow_left₀ (by positivity:0 ≤ (N:ℝ)^(1/2:ℝ)) hns 2
    have he:((N:ℝ)^(1/2:ℝ))^2=N:=by rw [← Real.rpow_mul_natCast hn.le]; norm_num
    rwa [he] at hh
  · have hf:=Nat.floor_le (by positivity:0 ≤ (2*N:ℝ)/a)
    apply hf.trans
    apply (div_le_iff₀ ha0).mpr
    nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
lemma ZcB {c d A B:ℝ} (hcd:c < d)
    (hA:0 < A) (hB:0 < B) :
    ∀ᶠ X:ℝ in atTop,(A*X)^c < (X/B)^d:=by
  have hh:=(tendsto_rpow_neg_atTop (sub_pos.mpr hcd)).const_mul (A^c*B^d)
  simp only [mul_zero] at hh
  filter_upwards [hh.eventually (eventually_lt_nhds (by norm_num:(0:ℝ)<1)),
    eventually_gt_atTop (0:ℝ)] with X hsmall hX
  have he:(A*X)^c/(X/B)^d=(A^c*B^d)*X^(-(d-c)):=by
    rw [Real.mul_rpow hA.le hX.le,Real.div_rpow hX.le hB.le,
      show -(d-c)=c-d by ring,Real.rpow_sub hX]
    field_simp
  rw [← he] at hsmall
  exact (div_lt_one (Real.rpow_pos_of_pos (div_pos hX hB) d)).mp hsmall
end JointDickman
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical ComplexConjugate
theorem Zfh [hGiven:Fact LocalBounds] : ∃ C X₀:ℝ,0 < C ∧
    ∀ N:ℕ,X₀ ≤ N →
    ∀ F:ℕ → ℂ,F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ Q P:Finset ℕ,(∀ p ∈ Q,p.Prime) → (∀ p ∈ P,p.Prime) →
    ∀ t M:ℝ,0 ≤ M →
      (∀ v:ℝ,|v-t| ≤ Real.log (N:ℝ)^8 →
        2*M ≤ Zae F (Zab v) N) →
      ‖∑ n ∈ Icc 1 N,(Zaf F Q n*conj (Zab t n)) /
        ((Zad P n:ℂ)+1)‖ ≤
      C*N*((M+1)*Real.exp (-M)+Real.log (Real.log N)/Real.log N):=by
  obtain ⟨C,X₀,hC,hmean⟩:=Zel
  refine ⟨C,X₀,hC,?_⟩
  intro N hN F hF1 hFm hFb Q P hQ hP t M hM hd
  apply Zbx (Icc 1 N) P
    (fun n => Zaf F Q n*conj (Zab t n))
  intro u hu hu1
  let G:=Zag (Zaf F Q) P u
  have hG1:G 1 = 1:=Zep F hF1 Q P hQ hP u
  have hGm:Multiplicative G:=
    (Zco F hFm Q hQ).Zag P hP u
  have hGb:OneBounded G:=
    (ZbC F hFb Q).Zag P hu hu1
  have hh:=hmean N hN (Zao G t)
    (ZbA G hG1 t) (Zcn G hGm t)
    (Zcm G hGb t) M hM (by
      intro v hv
      rw [Zeo]
      have hv' : |(t+v)-t| ≤ Real.log (N:ℝ)^8:=by
        simpa only [add_sub_cancel_left] using abs_le.mpr hv
      have hl:=hd (t+v) hv'
      have hm:=Zeb F (Zab (t+v)) Q P hu hu1 N
        (fun p hp => hFb p ((mem_filter.mp hp).2.pos))
        (fun p _ => by rw [Zbb])
      change Zae F (Zab (t+v)) N ≤
        2*Zae G (Zab (t+v)) N at hm
      linarith)
  convert! hh using 1
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [Zao,G,Zag]
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical ComplexConjugate
theorem Zfi [hGiven:Fact LocalBounds] :
    ∃ C K X₀:ℝ,0 < C ∧ 0 ≤ K ∧
    ∀ (N:ℕ) (a:ℝ),1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊ : ℝ) →
    ∀ (F:ℕ → ℂ),F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ (Q P:Finset ℕ),(∀ p ∈ Q,p.Prime) → (∀ p ∈ P,p.Prime) →
    ∀ (t M:ℝ),0 ≤ M →
      (∀ v:ℝ,|v-t| ≤ Real.log (⌊(2*N:ℝ)/a⌋₊ : ℝ)^8 →
        2*M+K ≤ Zae F (Zab v) ⌊(2*N:ℝ)/a⌋₊) →
      ‖Zay P (Zaf F Q) N a t‖ ≤ C *
        ((M+1)*Real.exp (-M) +
          Real.log (Real.log (⌊(2*N:ℝ)/a⌋₊ : ℝ)) /
            Real.log (⌊(2*N:ℝ)/a⌋₊ : ℝ)):=by
  obtain ⟨C,X₁,hC,hmean⟩:=Zfh
  obtain ⟨K,hK,hcut⟩:=Zej
  refine ⟨15*C,K,max X₁ (Real.exp 2),by positivity,hK,?_⟩
  intro N a ha hX F hF1 hFm hFb Q P hQ hP t M hM hd
  let m:=⌊(N:ℝ)/a⌋₊
  let n:=⌊(2*N:ℝ)/a⌋₊
  have hmX:X₁ ≤ (m:ℝ):=(le_max_left _ _).trans hX
  have hme:Real.exp 2 ≤ (m:ℝ):=(le_max_right _ _).trans hX
  have he2:(2:ℝ) ≤ Real.exp 2:=by linarith [Real.add_one_le_exp (2:ℝ)]
  have hm2:2 ≤ m:=by exact_mod_cast (he2.trans hme)
  have ha0:0 < a:=by linarith
  have hx:2 ≤ (N:ℝ)/a:=
    (he2.trans hme).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg N) ha0.le))
  obtain ⟨hm0,hmn,hn3⟩:=Zbf N ha0 hx
  change 0 < m at hm0
  change m ≤ n at hmn
  change n ≤ 3*m at hn3
  have hn0:(0:ℝ) < n:=by exact_mod_cast hm0.trans_le hmn
  have hln:2 ≤ Real.log (n:ℝ):=by
    apply (Real.le_log_iff_exp_le hn0).mpr
    exact hme.trans (by exact_mod_cast hmn)
  have hlln:0 ≤ Real.log (Real.log (n:ℝ)):=Real.log_nonneg (by linarith)
  let D:=(M+1)*Real.exp (-M)
  let E:=Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)
  have hD:0 ≤ D:=by dsimp [D]; positivity
  have hE:0 ≤ E:=div_nonneg hlln (by linarith)
  have hbound:=Zcp P (Zaf F Q) N ha hx t
    (A:=3*C*(D+E)) (by positivity) ?_
  · change ‖Zay P (Zaf F Q) N a t‖ ≤
      (15*C)*(D+E)
    exact hbound.trans_eq (by ring)
  · intro k hk
    change k ∈ Icc m n at hk
    obtain ⟨hmk,hkn⟩:=mem_Icc.mp hk
    have hk2:2 ≤ k:=hm2.trans hmk
    have hk0:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
    have hkn3:n ≤ k^3:=by
      have hkSq:3 ≤ k^2:=by nlinarith
      calc
        n ≤ 3*m:=hn3
        _ ≤ 3*k:=Nat.mul_le_mul_left 3 hmk
        _ ≤ k*k^2:=by nlinarith
        _ = k^3:=by ring
    have hlog:Real.log (k:ℝ) ≤ Real.log (n:ℝ):=
      Real.log_le_log hk0 (by exact_mod_cast hkn)
    have hlog0:0 ≤ Real.log (k:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1 ≤ k))
    have hdk : ∀ v:ℝ,|v-t| ≤ Real.log (k:ℝ)^8 →
        2*M ≤ Zae F (Zab v) k:=by
      intro v hv
      have hdist:=hcut F hFb k n hk2 hkn hkn3 v
      have hlow:=hd v (hv.trans (pow_le_pow_left₀ hlog0 hlog 8))
      change 2*M+K ≤ Zae F (Zab v) n at hlow
      linarith
    have hpref:=hmean k (hmX.trans (by exact_mod_cast hmk)) F hF1 hFm hFb Q P hQ hP
      t M hM hdk
    have herror:=Zek hk2 hkn hkn3 hlln
    change Real.log (Real.log (k:ℝ))/Real.log (k:ℝ) ≤ 3*E at herror
    calc
      _ ≤ C*k*(D+Real.log (Real.log (k:ℝ))/Real.log (k:ℝ)):=hpref
      _ ≤ C*k*(D+3*E):=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) (by positivity)
      _ ≤ C*k*(3*(D+E)):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = (3*C*(D+E))*k:=by ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zfj (x:ℝ) (hx:1 ≤ x):Real.log x^2 ≤ 2*x:=by
  have hh:=Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open scoped ComplexConjugate
lemma Zfk (u:ℝ) (hu : |u| ≤ 1/2) :
    |Real.log (1+u) - u| ≤ u^2 ∧ |Real.log (1+u)| ≤ 3/2 * |u|:=by
  have hp:0 ≤ 1+u:=by linarith [(abs_le.mp hu).1]
  have hn : ‖(u:ℂ)‖ ≤ 1/2:=by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
  have he:Complex.log (1+(u:ℂ)) = (Real.log (1+u):ℂ):=by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_log hp]
  have hfirst:=Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hn (by norm_num))
  have hsecond:=Complex.norm_log_one_add_half_le_self hn
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs] at hfirst
  rw [he,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at hsecond
  refine ⟨hfirst.trans ?_,hsecond⟩
  have hi:(1 - |u|)⁻¹ ≤ 2:=by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith:0 < 1 - |u|)).mpr
    linarith
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg u)]
lemma Zfl (t u:ℝ) (hu : |u| ≤ 1/2)
    (htu : |t*u| ≤ 1/2) :
    ‖Complex.exp (((-t*Real.log (1+u):ℝ):ℂ)*Complex.I) - 1 -
        (((-t*u:ℝ):ℂ)*Complex.I)‖ ≤ 4*(t^2 + |t|)*u^2:=by
  obtain ⟨hlog,hsize⟩:=Zfk u hu
  let a:ℝ:=-t*Real.log (1+u)
  let b:ℝ:=-t*u
  have ha : |a| ≤ 1:=by
    have hh:=mul_le_mul_of_nonneg_left hsize (abs_nonneg t)
    rw [abs_mul] at htu
    dsimp [a]
    rw [abs_mul,abs_neg]
    nlinarith
  have hcn : ‖(a:ℂ)*Complex.I‖ ≤ 1:=by
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using ha
  have hexp:=Complex.norm_exp_sub_one_sub_id_le hcn
  have hab : |a - b| ≤ |t| * u^2:=by
    have he:a - b = -t*(Real.log (1+u) - u):=by dsimp [a,b]; ring
    rw [he,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left hlog (abs_nonneg t)
  have ha2:a^2 ≤ 9/4*t^2*u^2:=by
    have hh:=pow_le_pow_left₀ (abs_nonneg (Real.log (1+u))) hsize 2
    rw [sq_abs,mul_pow,sq_abs] at hh
    have hm:=mul_le_mul_of_nonneg_left hh (sq_nonneg t)
    dsimp [a]
    nlinarith
  have hsplit:Complex.exp ((a:ℂ)*Complex.I) - 1 - (b:ℂ)*Complex.I =
      (Complex.exp ((a:ℂ)*Complex.I) - 1 - (a:ℂ)*Complex.I) +
        ((a - b:ℝ):ℂ)*Complex.I:=by push_cast; ring
  change ‖Complex.exp ((a:ℂ)*Complex.I) - 1 - (b:ℂ)*Complex.I‖ ≤ _
  rw [hsplit]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    sq_abs] at hexp ⊢
  have hn:0 ≤ |t| * u^2:=by positivity
  have hn2:0 ≤ t^2*u^2:=by positivity
  nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset
noncomputable def Zaa (t x:ℝ):ℂ:=
  Complex.exp (((-t*Real.log x:ℝ):ℂ)*Complex.I)
@[simp] lemma ZaC (t x:ℝ) : ‖Zaa t x‖ = 1:=by
  simp [Zaa,Complex.norm_exp,Complex.mul_re]
lemma Zfm (t x y:ℝ) (hx:0 < x) (hxy:0 < x+y) :
    Zaa t (x+y) = Zaa t x *
      Complex.exp (((-t*Real.log (1+y/x):ℝ):ℂ)*Complex.I):=by
  have he:x+y = x*(1+y/x):=by field_simp
  have hp:0 < 1+y/x:=by rw [← mul_pos_iff_of_pos_left hx,← he]; exact hxy
  rw [Zaa,he,Real.log_mul hx.ne' hp.ne',mul_add,
    Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl
lemma Zfn (t x y:ℝ) (hx:1 ≤ x)
    (ht : |t| ≤ x) (hy : |y| ≤ 1/2) :
    ‖Zaa t (x+y) -
      Zaa t x*(1+(((-t*(y/x):ℝ):ℂ)*Complex.I))‖ ≤
      (t^2 + |t|)/x^2:=by
  have hx0:0 < x:=by linarith
  have hxy:0 < x+y:=by linarith [(abs_le.mp hy).1]
  have hratio : |y/x| ≤ 1/2:=by
    rw [abs_div,abs_of_pos hx0]
    apply (div_le_iff₀ hx0).mpr
    linarith
  have htratio : |t*(y/x)| ≤ 1/2:=by
    rw [abs_mul,abs_div,abs_of_pos hx0]
    calc
      _ ≤ x*((1/2)/x):=mul_le_mul ht
        (div_le_div_of_nonneg_right hy hx0.le) (by positivity) hx0.le
      _ = 1/2:=by field_simp
  have hh:=Zfl t (y/x) hratio htratio
  have he:Zaa t (x+y) -
      Zaa t x*(1+(((-t*(y/x):ℝ):ℂ)*Complex.I)) =
      Zaa t x *
        (Complex.exp (((-t*Real.log (1+y/x):ℝ):ℂ)*Complex.I) - 1 -
          (((-t*(y/x):ℝ):ℂ)*Complex.I)):=by
    rw [Zfm t x y hx0 hxy]
    ring
  rw [he,norm_mul,ZaC,one_mul]
  apply hh.trans
  have hy2:y^2 ≤ 1/4:=by
    have hh:=pow_le_pow_left₀ (abs_nonneg y) hy 2
    norm_num [sq_abs] at hh
    exact hh
  rw [div_pow]
  calc
    _ ≤ 4*(t^2 + |t|)*((1/4)/x^2):=by gcongr
    _ = _:=by ring
lemma Zfo (t x:ℝ) (hx:1 ≤ x) (ht : |t| ≤ x) :
    ‖(∫ y in (-1/2:ℝ)..(1/2:ℝ),Zaa t (x+y)) -
      Zaa t x‖ ≤ (t^2 + |t|)/x^2:=by
  let lin:ℝ → ℂ:=fun y =>
    Zaa t x*(1+(((-t*(y/x):ℝ):ℂ)*Complex.I))
  have hlin:Continuous lin:=by dsimp [lin]; fun_prop
  have hf:ContinuousOn (fun y => Zaa t (x+y))
      (Set.uIcc (-1/2:ℝ) (1/2:ℝ)):=by
    have hne : ∀ y ∈ Set.uIcc (-1/2:ℝ) (1/2:ℝ),x+y ≠ 0:=by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num)] at hy
      have hp:0 < x+y:=by linarith [hy.1]
      exact hp.ne'
    unfold Zaa
    fun_prop (disch:=assumption)
  have hli:(∫ y in (-1/2:ℝ)..(1/2:ℝ),lin y) = Zaa t x:=by
    dsimp [lin]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const,intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div,integral_id]
      norm_num
    · exact continuous_const.intervalIntegrable _ _
    · exact (by fun_prop:Continuous (fun y:ℝ =>
        (((-t*(y/x):ℝ):ℂ)*Complex.I))).intervalIntegrable _ _
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(-1/2:ℝ)) (b:=(1/2:ℝ))
    (f:=fun y => Zaa t (x+y) - lin y)
    (C:=(t^2 + |t|)/x^2) (fun y hy => by
      apply Zfn t x y hx ht
      rw [Set.uIoc_of_le (by norm_num)] at hy
      exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩)
  rw [intervalIntegral.integral_sub hf.intervalIntegrable (hlin.intervalIntegrable _ _),hli] at hh
  norm_num at hh ⊢
  exact hh
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open MeasureTheory
lemma ZbD (t x:ℝ) (hx:0 < x) :
    Zaa t x = (x:ℂ)^((-t:ℂ)*Complex.I):=by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le]
  unfold Zaa
  congr 1
  push_cast
  ring
lemma ZcC (t x:ℝ) (hx:0 ≤ x) :
    (x:ℂ)^((-t:ℂ)*Complex.I+1) = (x:ℂ)*Zaa t x:=by
  by_cases hx0:x = 0
  · subst x
    simp only [Complex.ofReal_zero,zero_mul]
    apply Complex.zero_cpow
    intro h
    have hr:=congrArg Complex.re h
    norm_num [Complex.mul_re] at hr
  · have hxp:0 < x:=lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Complex.cpow_add _ _ (by exact_mod_cast hx0),Complex.cpow_one,
      ZbD t x hxp,mul_comm]
lemma Zfp (t a b:ℝ) (ha:0 ≤ a) (hb:0 ≤ b) :
    (∫ x in a..b,Zaa t x) =
      ((b:ℂ)*Zaa t b - (a:ℂ)*Zaa t a) /
        (1+(-t:ℂ)*Complex.I):=by
  have he:(∫ x in a..b,Zaa t x) =
      ∫ x:ℝ in a..b,(x:ℂ)^((-t:ℂ)*Complex.I):=by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    exact ZbD t x
      (lt_of_le_of_lt (le_min ha hb) hx.1)
  rw [he,integral_cpow (Or.inl (by norm_num [Complex.mul_re])),
    ZcC t b hb,
    ZcC t a ha,add_comm ((-t:ℂ)*Complex.I) 1]
lemma ZaT (t a b:ℝ) (ha:0 ≤ a) (hb:0 ≤ b) :
    IntervalIntegrable (Zaa t) volume a b:=by
  apply (intervalIntegral.intervalIntegrable_cpow' (r:=(-t:ℂ)*Complex.I)
    (by norm_num [Complex.mul_re])).congr_uIoo
  intro x hx
  exact (ZbD t x
    (lt_of_le_of_lt (le_min ha hb) hx.1)).symm
lemma Zbi (t a b:ℝ) :
    ‖∫ x in a..b,Zaa t x‖ ≤ |b - a|:=by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (C:=1) (f:=Zaa t)
    (fun x _ => (ZaC t x).le)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset
lemma Zfq (t:ℝ) (A N:ℕ) (hA:1 ≤ A) (hAN:A ≤ N) :
    (∑ n ∈ Ioc A N,∫ x in ((n:ℝ) - 1/2)..((n:ℝ)+1/2),
      Zaa t x) =
      ∫ x in ((A:ℝ)+1/2)..((N:ℝ)+1/2),Zaa t x:=by
  induction N,hAN using Nat.le_induction with
  | base => simp
  | succ N hAN ih =>
    rw [sum_Ioc_succ_top hAN,ih]
    have he:((N+1:ℕ):ℝ) - 1/2 = (N:ℝ)+1/2:=by push_cast; ring
    rw [he]
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact ZaT t ((A:ℝ)+1/2)
        ((N:ℝ)+1/2) (by positivity) (by positivity)
    · exact ZaT t ((N:ℝ)+1/2)
        (((N+1:ℕ):ℝ)+1/2) (by positivity) (by positivity)
lemma Zfr (t:ℝ) (A N:ℕ) (hA:1 ≤ A)
    (hAN:A ≤ N) (ht : |t| ≤ (A:ℝ)) :
    ‖(∑ n ∈ Ioc A N,Zaa t n) -
      ∫ x in ((A:ℝ)+1/2)..((N:ℝ)+1/2),Zaa t x‖ ≤
      (t^2 + |t|)/A:=by
  rw [← Zfq t A N hA hAN,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ioc A N,
        ‖Zaa t n -
          ∫ x in ((n:ℝ) - 1/2)..((n:ℝ)+1/2),Zaa t x‖:=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc A N,(t^2 + |t|)/(n:ℝ)^2:=by
      apply sum_le_sum
      intro n hn
      have hnA:=(mem_Ioc.mp hn).1
      have hn1:(1:ℝ) ≤ n:=by exact_mod_cast hA.trans hnA.le
      have htn : |t| ≤ (n:ℝ):=ht.trans (by exact_mod_cast hnA.le)
      have hh:=Zfo t n hn1 htn
      rw [intervalIntegral.integral_comp_add_left] at hh
      have he:(n:ℝ)+(-1/2) = (n:ℝ) - 1/2:=by ring
      rw [he] at hh
      simpa only [norm_sub_rev] using hh
    _ = (t^2 + |t|) * ∑ n ∈ Ioc A N,((n:ℝ)^2)⁻¹:=by
      simp_rw [div_eq_mul_inv,mul_sum]
    _ ≤ (t^2 + |t|)*((A:ℝ)⁻¹ - (N:ℝ)⁻¹):=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega:A ≠ 0) hAN) (by positivity)
    _ ≤ (t^2 + |t|)/A:=by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
lemma ZcD (t:ℝ) (N:ℕ) :
    ‖∑ n ∈ Ioc 0 N,Zaa t n‖ ≤ N:=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,‖Zaa t n‖:=norm_sum_le _ _
    _ = _:=by simp
theorem Zfs (t:ℝ) (N:ℕ) :
    ‖(∑ n ∈ Ioc 0 N,Zaa t n) -
      ∫ x in (0:ℝ)..(N:ℝ),Zaa t x‖ ≤ 8*(1 + |t|):=by
  let A:ℕ:=⌈1 + |t|⌉₊
  have hAlo:1 + |t| ≤ (A:ℝ):=Nat.le_ceil _
  have hAhi:(A:ℝ) < 2 + |t|:=by
    have hh:(A:ℝ) < 1 + |t| + 1:=Nat.ceil_lt_add_one (by positivity)
    linarith
  have hA1:1 ≤ A:=by exact_mod_cast (show (1:ℝ) ≤ A by linarith [abs_nonneg t])
  have hi (a b:ℝ) (ha:0 ≤ a) (hb:0 ≤ b):=
    ZaT t a b ha hb
  have hb : ∀ M:ℕ,
      ‖(∑ n ∈ Ioc 0 M,Zaa t n) -
        ∫ x in (0:ℝ)..(M:ℝ),Zaa t x‖ ≤ 2*M:=by
    intro M
    calc
      _ ≤ ‖∑ n ∈ Ioc 0 M,Zaa t n‖ +
          ‖∫ x in (0:ℝ)..(M:ℝ),Zaa t x‖:=norm_sub_le _ _
      _ ≤ (M:ℝ)+M:=add_le_add (ZcD t M)
        (by simpa using Zbi t 0 M)
      _ = _:=by ring
  by_cases hNA:N ≤ A
  · have hNr:(N:ℝ) ≤ A:=by exact_mod_cast hNA
    exact (hb N).trans (by linarith [abs_nonneg t])
  · have hAN:A ≤ N:=by omega
    have hs:=sum_Ioc_consecutive (fun n:ℕ => Zaa t n)
      (Nat.zero_le A) hAN
    have hj:=intervalIntegral.integral_add_adjacent_intervals
      (hi 0 ((A:ℝ)+1/2) (by norm_num) (by positivity))
      (hi ((A:ℝ)+1/2) ((N:ℝ)+1/2) (by positivity) (by positivity))
    have hk:=intervalIntegral.integral_add_adjacent_intervals
      (hi 0 N (by norm_num) (by positivity))
      (hi N ((N:ℝ)+1/2) (by positivity) (by positivity))
    have he:(∑ n ∈ Ioc 0 N,Zaa t n) -
        ∫ x in (0:ℝ)..(N:ℝ),Zaa t x =
        ((∑ n ∈ Ioc 0 A,Zaa t n) -
          ∫ x in (0:ℝ)..((A:ℝ)+1/2),Zaa t x) +
        ((∑ n ∈ Ioc A N,Zaa t n) -
          ∫ x in ((A:ℝ)+1/2)..((N:ℝ)+1/2),Zaa t x) +
        ∫ x in (N:ℝ)..((N:ℝ)+1/2),Zaa t x:=by
      rw [← hs]
      linear_combination hj - hk
    have hhead : ‖(∑ n ∈ Ioc 0 A,Zaa t n) -
        ∫ x in (0:ℝ)..((A:ℝ)+1/2),Zaa t x‖ ≤ 2*A+1/2:=by
      calc
        _ ≤ ‖∑ n ∈ Ioc 0 A,Zaa t n‖ +
            ‖∫ x in (0:ℝ)..((A:ℝ)+1/2),Zaa t x‖:=norm_sub_le _ _
        _ ≤ (A:ℝ)+((A:ℝ)+1/2):=add_le_add (ZcD t A)
          (by
            have hh:=Zbi t 0 ((A:ℝ)+1/2)
            rw [sub_zero,abs_of_nonneg (by positivity)] at hh
            exact hh)
        _ = _:=by ring
    have htail:=Zfr t A N hA1 hAN (by linarith)
    have hend : ‖∫ x in (N:ℝ)..((N:ℝ)+1/2),Zaa t x‖ ≤ 1/2:=by
      simpa using Zbi t N ((N:ℝ)+1/2)
    have hratio:(t^2 + |t|)/(A:ℝ) ≤ |t|:=by
      apply (div_le_iff₀ (by exact_mod_cast (show 0 < A by omega))).mpr
      have hm:=mul_le_mul_of_nonneg_left hAlo (abs_nonneg t)
      nlinarith [sq_abs t]
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hhead htail)) hend)).trans
        (by linarith [abs_nonneg t])
theorem ZcE (t x:ℝ) (hx:0 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊,Zaa t n) -
      (x:ℂ)*Zaa t x/(1+(-t:ℂ)*Complex.I)‖ ≤
        9*(1 + |t|):=by
  have hN:(⌊x⌋₊ : ℝ) ≤ x:=Nat.floor_le hx
  have hN' : x - (⌊x⌋₊ : ℝ) < 1:=by linarith [Nat.lt_floor_add_one x]
  have hj:=intervalIntegral.integral_add_adjacent_intervals
    (ZaT t 0 ⌊x⌋₊ (by norm_num) (by positivity))
    (ZaT t ⌊x⌋₊ x (by positivity) hx)
  have he:(∑ n ∈ Icc 1 ⌊x⌋₊,Zaa t n) -
      ∫ y in (0:ℝ)..x,Zaa t y =
      ((∑ n ∈ Icc 1 ⌊x⌋₊,Zaa t n) -
        ∫ y in (0:ℝ)..(⌊x⌋₊ : ℝ),Zaa t y) -
      ∫ y in (⌊x⌋₊ : ℝ)..x,Zaa t y:=by
    rw [← hj]
    ring
  have hset:Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊:=by ext n; simp; omega
  have hh:=Zfs t ⌊x⌋₊
  rw [← hset] at hh
  have ht : ‖∫ y in (⌊x⌋₊ : ℝ)..x,Zaa t y‖ ≤ 1:=by
    apply (Zbi t ⌊x⌋₊ x).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hN)]
    exact hN'.le
  have h:=((norm_sub_le _ _).trans (add_le_add hh ht)).trans
    (show 8*(1 + |t|)+1 ≤ 9*(1 + |t|) by linarith [abs_nonneg t])
  rw [← he,Zfp t 0 x (by norm_num) hx] at h
  simpa using h
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zat (F:ℕ → ℂ) (p k:ℕ):ℂ:=
  if k = 0 then 1 else F (p^k) - F (p^(k - 1))
noncomputable def Zac (F:ℕ → ℂ):ℕ → ℂ:=
  ZaB (Zat F)
@[simp] lemma Zft (F:ℕ → ℂ) (p:ℕ) :
    Zat F p 0 = 1:=by simp [Zat]
lemma Zfu (F:ℕ → ℂ) (p k:ℕ) :
    Zat F p (k+1) = F (p^(k+1)) - F (p^k):=by
  simp [Zat]
lemma ZbE (F:ℕ → ℂ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
    Zac F (p^k) = Zat F p k:=
  Zeh _ (Zft F) hp k
lemma Zfv (F:ℕ → ℂ) (hF:F 1 = 1) (p k:ℕ) :
    (∑ i ∈ range (k+1),Zat F p i) = F (p^k):=by
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    rw [sum_range_succ,ih,Zfu]
    ring
lemma Zfw (F:ℕ → ℂ) (hF:Multiplicative F)
    (hF1:F 1 = 1) :
    mrtArithmetic (Zac F)*mrtArithmetic (fun _ => 1) = mrtArithmetic F:=by
  have hh:(mrtArithmetic (Zac F)).IsMultiplicative:=
    Zbe _ (Zbz _) (Zcl _)
  have hu:(mrtArithmetic (fun _ => (1:ℂ))).IsMultiplicative:=
    Zbe _ (fun _ _ _ _ _ => (one_mul (1:ℂ)).symm) rfl
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hh.mul hu)
    _ (Zbe F hF hF1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (Zac F) a*mrtArithmetic (fun _ => 1) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k+1),Zat F p i:=by
      apply sum_congr rfl
      intro i hi
      have hik:i ≤ k:=by have:=mem_range.mp hi; omega
      rw [Zav _ (pow_pos hp.pos i),Nat.pow_div hik hp.pos,
        Zav _ (pow_pos hp.pos (k - i)),mul_one,
        ZbE F hp]
    _ = _:=by rw [Zfv F hF1,
      Zav _ (pow_pos hp.pos k)]
lemma Zfx (F:ℕ → ℂ) (hF:Multiplicative F)
    (hF1:F 1 = 1) {n:ℕ} (hn:0 < n) :
    F n = ∑ d ∈ n.divisors,Zac F d:=by
  have he:=congrArg (fun a:ArithmeticFunction ℂ => a n)
    (Zfw F hF hF1)
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (Zac F) a*mrtArithmetic (fun _ => 1) b),
    Zav _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  have hdn:=(Nat.mem_divisors.mp hd).1
  have hd0:=Nat.pos_of_dvd_of_pos hdn hn
  have hquot:0 < n/d:=Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [Zav _ hd0,Zav _ hquot,mul_one]
lemma ZbF (F:ℕ → ℂ) (hF:OneBounded F)
    {p k:ℕ} (hp:p.Prime) (hk:0 < k) :
    ‖Zat F p k‖ ≤ 2:=by
  rw [Zat,if_neg hk.ne']
  exact (norm_sub_le _ _).trans (by
    linarith [hF (p^k) (pow_pos hp.pos k),hF (p^(k - 1)) (pow_pos hp.pos _)])
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zam (n:ℕ):ℝ:=
  if IsPrimePow n then 2*Real.log n else 0
lemma Zfy (n:ℕ):0 ≤ Zam n:=by
  unfold Zam
  split_ifs with h
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast h.one_lt.le))
  · exact le_rfl
lemma Zfz (n:ℕ) (hn:n ≠ 0) :
    Real.log n = ∑ p ∈ n.factorization.support,Real.log ((p^n.factorization p:ℕ):ℝ):=by
  have he:=Nat.prod_factorization_pow_eq_self hn
  calc
    _ = Real.log ((n.factorization.prod (fun p k => p^k):ℕ):ℝ):=by rw [he]
    _ = Real.log (∏ p ∈ n.factorization.support,((p^n.factorization p:ℕ):ℝ)):=by
      simp only [Finsupp.prod,Nat.cast_prod]
    _ = _:=Real.log_prod (fun p hp => by
      exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using hp)).ne_zero)
lemma ZfA (F:ℕ → ℂ) (hF:OneBounded F) (n:ℕ) :
    ‖Zac F n‖ * Real.log n ≤
      ∑ d ∈ n.divisors,Zam d * ‖Zac F (n/d)‖:=by
  by_cases hn:n = 0
  · subst n
    simp
  let S:=n.factorization.support
  let v:=fun p => p^n.factorization p
  have hp (p:ℕ) (h:p ∈ S):p.Prime:=
    Nat.prime_of_mem_primeFactors (by simpa only [S,Nat.support_factorization] using h)
  have hk (p:ℕ) (h:p ∈ S):0 < n.factorization p:=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hpower (p:ℕ) (h:p ∈ S):IsPrimePow (v p):=
    ⟨p,n.factorization p,(hp p h).prime,hk p h,rfl⟩
  have hvpos (p:ℕ) (h:p ∈ S):0 < v p:=pow_pos (hp p h).pos _
  have hnorm (p:ℕ) (h:p ∈ S) :
      ‖Zac F n‖ ≤ 2 * ‖Zac F (n/v p)‖:=by
    have hquot:0 < n/v p:=Nat.ordCompl_pos p hn
    have hcop:=(Nat.coprime_ordCompl (hp p h) hn).pow_left (n.factorization p)
    have he:=Zbz (Zat F)
      (v p) (n/v p) (hvpos p h) hquot hcop
    change Zac F (v p*(n/v p)) =
      Zac F (v p)*Zac F (n/v p) at he
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at he
    rw [he,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [ZbE F (hp p h)];
          exact ZbF F hF (hp p h) (hk p h)) (norm_nonneg _)
  have hinj:Set.InjOn v (S:Set ℕ):=by
    intro p hpS q hqS he
    exact ((hp p hpS).pow_inj' (hp q hqS) (hk p hpS).ne' (hk q hqS).ne' he).1
  have hsub:S.image v ⊆ n.divisors.filter IsPrimePow:=by
    intro d hd
    obtain ⟨p,hpS,rfl⟩:=mem_image.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p,hn⟩,hpower p hpS⟩
  calc
    _ = ∑ p ∈ S,‖Zac F n‖ * Real.log (v p):=by
      rw [Zfz n hn,mul_sum]
    _ ≤ ∑ p ∈ S,Zam (v p) * ‖Zac F (n/v p)‖:=by
      apply sum_le_sum
      intro p hpS
      rw [Zam,if_pos (hpower p hpS)]
      have hl:0 ≤ Real.log (v p:ℝ):=
        Real.log_nonneg (by exact_mod_cast (hpower p hpS).one_lt.le)
      nlinarith [mul_le_mul_of_nonneg_right (hnorm p hpS) hl]
    _ = ∑ d ∈ S.image v,Zam d * ‖Zac F (n/d)‖:=
      (sum_image (f:=fun d:ℕ => Zam d * ‖Zac F (n/d)‖) hinj).symm
    _ ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
        Zam d * ‖Zac F (n/d)‖:=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg
        (Zfy d) (norm_nonneg _))
    _ = _:=by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd:IsPrimePow d <;> simp [Zam,hd]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zaj:ℝ:=
  2*Real.log 4+32/Real.log 2
lemma ZfB (x:ℝ) (hx:1 ≤ x) :
    Real.sqrt x*Real.log x^2 ≤ 8*x:=by
  have hs1:1 ≤ Real.sqrt x:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hx)
  have hh:=Zfj (Real.sqrt x) hs1
  rw [Real.log_sqrt (by linarith:0 ≤ x)] at hh
  have hm:=mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg x)
  nlinarith [Real.sq_sqrt (by linarith:0 ≤ x)]
lemma ZfC (N n:ℕ) (hN:1 ≤ N)
    (hn:n ∈ Icc 1 N) :
    Zam n ≤ (2*Real.log N/Real.log 2)*ArithmeticFunction.vonMangoldt n:=by
  have hlogN:0 ≤ Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
  by_cases hnpp:IsPrimePow n
  · have hn1:n ≠ 1:=(ne_of_gt hnpp.one_lt)
    have hmin:2 ≤ n.minFac:=(Nat.minFac_prime hn1).two_le
    have hΛ:Real.log 2 ≤ ArithmeticFunction.vonMangoldt n:=by
      rw [ArithmeticFunction.vonMangoldt_apply,if_pos hnpp]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hmin)
    have hln:Real.log (n:ℝ) ≤ Real.log N:=
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)
    rw [Zam,if_pos hnpp]
    have hh:=mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 2*Real.log N/Real.log 2 by positivity)
    have he:(2*Real.log N/Real.log 2)*Real.log 2 = 2*Real.log N:=by field_simp
    rw [he] at hh
    linarith
  · rw [Zam,if_neg hnpp]
    exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
lemma ZfD (N:ℕ) (hN:1 ≤ N) :
    (∑ n ∈ Icc 1 N,Zam n) ≤ Zaj*N:=by
  have hNr:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlogN:0 ≤ Real.log (N:ℝ):=Real.log_nonneg hNr
  have hset:Ioc 0 N = Icc 1 N:=by ext n; simp only [mem_Ioc,mem_Icc]; omega
  have hsplit:(∑ n ∈ Icc 1 N,Zam n) ≤
      2*Chebyshev.theta N+(2*Real.log N/Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N):=by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Chebyshev.theta,
      Nat.floor_natCast,hset,mul_sum,mul_sum,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases hp:n.Prime
    · simp [hp,Zam,hp.prime.isPrimePow]
    · simpa only [hp,not_false_eq_true,ite_false,ite_true,zero_add] using
        ZfC N n hN hn
  have htheta:=Chebyshev.theta_le_log4_mul_x (x:=(N:ℝ)) (by positivity)
  have htail:=Chebyshev.psi_sub_theta_le hNr
  have hsq:=ZfB N hNr
  calc
    _ ≤ 2*Chebyshev.theta N+(2*Real.log N/Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N):=hsplit
    _ ≤ 2*(Real.log 4*N)+(2*Real.log N/Real.log 2) *
        (2*Real.sqrt N*Real.log N):=by gcongr
    _ = 2*(Real.log 4*N)+(4/Real.log 2)*(Real.sqrt N*Real.log N^2):=by ring
    _ ≤ 2*(Real.log 4*N)+(4/Real.log 2)*(8*N):=by gcongr
    _ = _:=by unfold Zaj; ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped ComplexConjugate Classical
noncomputable def Zax (F:ℕ → ℂ) (t:ℝ) (N:ℕ):ℝ:=
  ∑ p ∈ primesUpTo N,‖1 - F p*conj (Zab t p)‖ / p
lemma ZfE {z:ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - z‖ ^ 2 ≤ 2*(1 - z.re):=by
  have hs : ‖z‖ ^ 2 ≤ 1:=by nlinarith [norm_nonneg z]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im] at hs ⊢
  nlinarith
lemma ZcF (F:ℕ → ℂ) (hF:OneBounded F)
    (t:ℝ) {N p:ℕ} (hp:p ∈ primesUpTo N) :
    ‖F p*conj (Zab t p)‖ ≤ 1:=by
  rw [norm_mul,Complex.norm_conj,Zbb,mul_one]
  exact hF p (mem_filter.mp hp).2.pos
lemma ZfF (F:ℕ → ℂ) (Q:Finset ℕ)
    (hQ : ∀ p ∈ Q,p.Prime) (t:ℝ) (N:ℕ) :
    Zax (Zaf F Q) t N =
      (∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q),(1:ℝ)/p) +
      ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
        ‖1 - F p*conj (Zab t p)‖ / p:=by
  unfold Zax
  rw [← sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)]
  congr 1 <;> apply sum_congr rfl
  · intro p hp
    obtain ⟨hpN,hpQ⟩:=mem_filter.mp hp
    rw [Zaf,Zcd Q hQ (mem_filter.mp hpN).2,
      if_pos hpQ]
    simp
  · intro p hp
    obtain ⟨hpN,hpQ⟩:=mem_filter.mp hp
    rw [Zaf,Zcd Q hQ (mem_filter.mp hpN).2,
      if_neg hpQ]
    simp
lemma ZfG (F:ℕ → ℂ) (hF:OneBounded F)
    (Q:Finset ℕ) (t:ℝ) (N:ℕ) :
    (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
      ‖1 - F p*conj (Zab t p)‖ / p)^2 ≤
      2*(∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),(1:ℝ)/p) *
        Zae F (Zab t) N:=by
  let S:=(primesUpTo N).filter (fun p => p ∉ Q)
  have hdef (p:ℕ) (hp:p ∈ primesUpTo N) :
      0 ≤ 1 - (F p*conj (Zab t p)).re:=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (ZcF F hF t hp))
  have hh:=sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r:=fun p => ‖1 - F p*conj (Zab t p)‖ / (p:ℝ))
    (f:=fun p => (1:ℝ)/p)
    (g:=fun p => 2*(1 - (F p*conj (Zab t p)).re)/p)
    (fun _ _ => by positivity)
    (fun p hp => div_nonneg (mul_nonneg (by norm_num) (hdef p (mem_filter.mp hp).1))
      (Nat.cast_nonneg p)) (fun p hp => ?_)
  · have hd:(∑ p ∈ S,(1 - (F p*conj (Zab t p)).re)/p) ≤
        Zae F (Zab t) N:=by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      exact div_nonneg (hdef p hp) (Nat.cast_nonneg p)
    have he:(∑ p ∈ S,2*(1 - (F p*conj (Zab t p)).re)/p) =
        2 * ∑ p ∈ S,(1 - (F p*conj (Zab t p)).re)/p:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [he] at hh
    exact hh.trans (by
      have h:=mul_le_mul_of_nonneg_left hd
        (show 0 ≤ 2 * ∑ p ∈ S,(1:ℝ)/p by positivity)
      convert! h using 1
      ring)
  · have hsq:=ZfE (ZcF F hF t (mem_filter.mp hp).1)
    rw [div_pow]
    apply (div_le_div_of_nonneg_right hsq (sq_nonneg (p:ℝ))).trans_eq
    ring
lemma ZfH (L A B Z D:ℝ) (hL:0 ≤ L)
    (hAB:A ≤ B)
    (hAhi:A ≤ 51/100*L) (hBhi:B ≤ 101/100*L)
    (hD:D ≤ L/8) (hZsq:Z^2 ≤ 2*(B - A)*D) :
    A+Z ≤ 7/8*L:=by
  have hm:=mul_le_mul_of_nonneg_left hD (by linarith:0 ≤ 2*(B - A))
  have hprod:0 ≤ (A - 51/100*L)*(A - 99/100*L):=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  by_contra hh
  have hz:7/8*L - A < Z:=by linarith
  have hz0:0 ≤ 7/8*L - A:=by linarith
  have hs:=mul_self_lt_mul_self hz0 hz
  nlinarith
theorem ZfI :
    ∀ᶠ N:ℕ in atTop,∀ (F:ℕ → ℂ),OneBounded F →
      ∀ (Q:Finset ℕ),(∀ p ∈ Q,p.Prime) →
      (∀ p ∈ Q,(p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t:ℝ,Zae F (Zab t) N ≤
        Real.log (Real.log N)/8 →
      Zax (Zaf F Q) t N ≤
        7/8*Real.log (Real.log N):=by
  obtain ⟨C,hC⟩:=Zcf
  have hlog:Tendsto (fun N:ℕ => Real.log N) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll:=(Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (100 * |C|))
  filter_upwards [hlog.eventually (eventually_ge_atTop (4:ℝ)),hll] with N hl hllN
  dsimp only [Function.comp_def] at hllN
  intro F hF Q hQ hcut t hD
  let L:=Real.log (Real.log N)
  let A:=∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q),(1:ℝ)/p
  let B:=∑ p ∈ primesUpTo N,(1:ℝ)/p
  let Z:=∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
    ‖1 - F p*conj (Zab t p)‖ / p
  have hL:0 ≤ L:=by dsimp [L]; linarith [abs_nonneg C]
  have hCsmall:C ≤ L/100:=by dsimp [L]; linarith [le_abs_self C]
  have hN1:1 < (N:ℝ):=(Real.log_pos_iff (Nat.cast_nonneg N)).mp (by linarith)
  have hN2:(2:ℝ) ≤ N:=by
    have:2 ≤ N:=by exact_mod_cast hN1
    exact_mod_cast this
  have hB:B ≤ 101/100*L:=by
    have hh:=(abs_le.mp (hC N hN2)).2
    rw [Zck] at hh
    dsimp [B,L]
    linarith
  have hsqrt:2 ≤ Real.sqrt (Real.log N):=by
    have hs:=Real.sq_sqrt (by linarith:0 ≤ Real.log N)
    have hn:=Real.sqrt_nonneg (Real.log N)
    nlinarith
  have hY2:2 ≤ Real.exp (Real.sqrt (Real.log N)):=by
    linarith [Real.add_one_le_exp (Real.sqrt (Real.log N))]
  have hA:A ≤ 51/100*L:=by
    have hsub:(primesUpTo N).filter (fun p => p ∈ Q) ⊆
        Zaz (Real.exp (Real.sqrt (Real.log N))):=by
      intro p hp
      obtain ⟨hpN,hpQ⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by positivity)).mpr
        (hcut p hpQ)),(mem_filter.mp hpN).2⟩
    have ha:=sum_le_sum_of_subset_of_nonneg hsub
      (f:=fun p:ℕ => (1:ℝ)/p) (by intros; positivity)
    have hb:=(abs_le.mp (hC _ hY2)).2
    rw [Real.log_exp,Real.log_sqrt (by linarith:0 ≤ Real.log N)] at hb
    dsimp [A,L] at *
    linarith
  have hmass:(∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),(1:ℝ)/p) = B - A:=by
    have hh:=sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)
      (fun p:ℕ => (1:ℝ)/p)
    dsimp [A,B]
    linarith
  have hAB:A ≤ B:=by
    have hh:0 ≤ ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),(1:ℝ)/p:=by positivity
    rw [hmass] at hh
    linarith
  have hZ:=ZfG F hF Q t N
  rw [hmass] at hZ
  have hh:=ZfH L A B Z
    (Zae F (Zab t) N) hL hAB hA hB hD hZ
  simpa only [ZfF F Q hQ t N,A,Z] using hh
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zak (F:ℕ → ℂ) (n:ℕ):ℝ:=
  ‖mrtArithmetic (Zac F) n‖ / (n:ℝ)
lemma Zbj (F:ℕ → ℂ) (n:ℕ) :
    0 ≤ Zak F n:=by unfold Zak; positivity
lemma ZfJ (F:ℕ → ℂ):Zak F 1 = 1:=by
  simp [Zak,Zac,mrtArithmetic]
lemma ZfK (F:ℕ → ℂ) {m n:ℕ} (hcop:m.Coprime n) :
    Zak F (m*n) = Zak F m*Zak F n:=by
  have hh:=Zbe (Zac F)
    (Zbz _) (Zcl _)
  unfold Zak
  rw [hh.map_mul_of_coprime hcop,norm_mul,Nat.cast_mul,mul_div_mul_comm]
lemma ZbG (F:ℕ → ℂ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
    Zak F (p^k) =
      ‖Zat F p k‖ * ((p:ℝ)⁻¹)^k:=by
  unfold Zak
  rw [Zav _ (pow_pos hp.pos k),ZbE F hp,
    Nat.cast_pow,div_eq_mul_inv,inv_pow]
lemma ZcG (F:ℕ → ℂ) (hF:OneBounded F)
    {p:ℕ} (hp:p.Prime):Summable (fun k:ℕ => Zak F (p^k)):=by
  have hp1:1 < (p:ℝ):=by exact_mod_cast hp.one_lt
  have hr:(p:ℝ)⁻¹ < 1:=(inv_lt_one₀ (by positivity)).mpr hp1
  apply Summable.of_nonneg_of_le (fun k => Zbj F (p^k))
    (f:=fun k => 2*((p:ℝ)⁻¹)^k)
  · intro k
    rw [ZbG F hp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases k with _ | k
    · simp
    · exact ZbF F hF hp (Nat.succ_pos k)
  · exact (summable_geometric_of_lt_one (by positivity) hr).mul_left 2
lemma ZfL (F:ℕ → ℂ) (hF:OneBounded F)
    (hF1:F 1 = 1) {p:ℕ} (hp:p.Prime) :
    (∑' k:ℕ,Zak F (p^k)) ≤
      Real.exp (‖1 - F p‖ / p+4/(p:ℝ)^2):=by
  let r:ℝ:=(p:ℝ)⁻¹
  have hp2:2 ≤ (p:ℝ):=by exact_mod_cast hp.two_le
  have hr0:0 ≤ r:=by dsimp [r]; positivity
  have hrhalf:r ≤ 1/2:=by simpa only [one_div] using inv_anti₀ (by norm_num) hp2
  have hr1:r < 1:=by linarith
  have hs:=ZcG F hF hp
  have ht:(∑' k:ℕ,Zak F (p^(k+2))) ≤
      2*r^2*(1 - r)⁻¹:=by
    have hgeom:=(summable_geometric_of_lt_one hr0 hr1).mul_left (2*r^2)
    rw [← tsum_geometric_of_lt_one hr0 hr1,← tsum_mul_left]
    apply (hs.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum _ hgeom
    intro k
    change Zak F (p^(k+2)) ≤ _
    rw [ZbG F hp]
    have hh:=ZbF F hF hp (by omega:0 < k+2)
    calc
      _ ≤ 2*r^(k+2):=mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _:=by rw [pow_add]; ring
  have he:(∑' k:ℕ,Zak F (p^k)) =
      1 + ‖1 - F p‖ / p + ∑' k:ℕ,Zak F (p^(k+2)):=by
    have hh:=(hs.sum_add_tsum_nat_add 2).symm
    simpa [sum_range_succ,ZbG F hp,
      Zat,hF1,norm_sub_rev,div_eq_mul_inv] using hh
  have hinv:(1 - r)⁻¹ ≤ 2:=by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith:0 < 1 - r)).mpr
    linarith
  have htail:2*r^2*(1 - r)⁻¹ ≤ 4/(p:ℝ)^2:=by
    calc
      _ ≤ 2*r^2*2:=mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _:=by dsimp [r]; simp only [inv_pow,div_eq_mul_inv]; ring
  calc
    _ ≤ 1 + ‖1 - F p‖ / p+4/(p:ℝ)^2:=by rw [he]; linarith
    _ ≤ _:=by
      have hh:=Real.add_one_le_exp (‖1 - F p‖ / p+4/(p:ℝ)^2)
      linarith
lemma ZfM (F:ℕ → ℂ) (hF:OneBounded F) (N:ℕ) :
    (∑ n ∈ Icc 1 N,‖Zac F n‖ / (n:ℝ)) ≤
      ∏ p ∈ (N+1).primesBelow,∑' k:ℕ,Zak F (p^k):=by
  have hlocal : ∀ {p:ℕ},p.Prime →
      Summable (fun k:ℕ => ‖Zak F (p^k)‖):=by
    intro p hp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Zbj F _)] using
      ZcG F hF hp
  obtain ⟨_,he⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=Zak F) (ZfJ F) (fun {_ _} h => ZfK F h)
    hlocal (N+1)
  have hi:HasSum ((Nat.smoothNumbers (N+1)).indicator (Zak F))
      (∏ p ∈ (N+1).primesBelow,∑' k:ℕ,Zak F (p^k)):=
    (hasSum_subtype_iff_indicator (f:=Zak F)
      (s:=Nat.smoothNumbers (N+1))).mp he
  have hsum:(∑ n ∈ Icc 1 N,‖Zac F n‖ / (n:ℝ)) =
      ∑ n ∈ Icc 1 N,(Nat.smoothNumbers (N+1)).indicator (Zak F) n:=by
    apply sum_congr rfl
    intro n hn
    have hn':=mem_Icc.mp hn
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn'.1 (by omega))]
    unfold Zak
    rw [Zav _ hn'.1]
  rw [hsum]
  have hfirst:=hi.summable.sum_le_tsum (Icc 1 N)
    (fun n _ => Set.indicator_nonneg (fun n _ => Zbj F n) n)
  rw [hi.tsum_eq] at hfirst
  exact hfirst
lemma ZfN (F:ℕ → ℂ) (hF:OneBounded F)
    (hF1:F 1 = 1) (N:ℕ) :
    (∏ p ∈ primesUpTo N,∑' k:ℕ,Zak F (p^k)) ≤
      Real.exp (Zax F 0 N+8):=by
  calc
    _ ≤ ∏ p ∈ primesUpTo N,Real.exp (‖1 - F p‖ / p+4/(p:ℝ)^2):=by
      apply Finset.prod_le_prod
      · intro p _
        exact tsum_nonneg (fun _ => Zbj F _)
      · intro p hp
        exact ZfL F hF hF1 (mem_filter.mp hp).2
    _ = Real.exp ((∑ p ∈ primesUpTo N,‖1 - F p‖ / p) +
        4 * ∑ p ∈ primesUpTo N,1/(p:ℝ)^2):=by
      rw [← Real.exp_sum,sum_add_distrib,mul_sum]
      congr 2
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N,‖1 - F p‖ / p)+8):=by
      apply Real.exp_le_exp.mpr
      linarith [Zef N]
    _ = _:=by simp [Zax,Zab]
theorem ZfO (F:ℕ → ℂ) (hF:OneBounded F)
    (hF1:F 1 = 1) (N:ℕ) :
    (∑ n ∈ Icc 1 N,‖Zac F n‖ / (n:ℝ)) ≤
      Real.exp (Zax F 0 N+8):=
  (ZfM F hF N).trans
    (ZfN F hF hF1 N)
lemma ZfP (F:ℕ → ℂ) (t:ℝ) (N:ℕ) :
    Zax (Zao F t) 0 N =
      Zax F t N:=by
  simp [Zax,Zao,Zab]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZfQ (G:ℕ → ℕ → ℝ) (N:ℕ) :
    (∑ n ∈ Icc 1 N,∑ p ∈ n.divisorsAntidiagonal,G p.1 p.2) =
      ∑ d ∈ Icc 1 N,∑ m ∈ Icc 1 (N/d),G d m:=by
  have hh:=(Zci (fun d m => (G d m:ℂ)) N).trans
    (Zcj (fun d m => (G d m:ℂ)) N)
  exact_mod_cast hh
lemma ZfR (F:ℕ → ℂ) (hF:OneBounded F) (N:ℕ) :
    (∑ n ∈ Icc 1 N,‖Zac F n‖ * Real.log n) ≤
      Zaj*N *
        ∑ n ∈ Icc 1 N,‖Zac F n‖ / (n:ℝ):=by
  have hC:0 ≤ Zaj:=by
    unfold Zaj
    positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 N,∑ d ∈ n.divisors,
        Zam d * ‖Zac F (n/d)‖:=
      sum_le_sum (fun n _ => ZfA F hF n)
    _ = ∑ d ∈ Icc 1 N,∑ m ∈ Icc 1 (N/d),
        Zam m * ‖Zac F d‖:=by
      calc
        _ = ∑ n ∈ Icc 1 N,∑ p ∈ n.divisorsAntidiagonal,
            Zam p.2 * ‖Zac F p.1‖:=by
          apply sum_congr rfl
          intro n _
          exact (Nat.sum_divisorsAntidiagonal' (fun d m =>
            Zam m * ‖Zac F d‖)).symm
        _ = _:=ZfQ (fun d m => Zam m * ‖Zac F d‖) N
    _ ≤ ∑ d ∈ Icc 1 N,(Zaj*N) *
        (‖Zac F d‖ / (d:ℝ)):=by
      apply sum_le_sum
      intro d hd
      have hd0:0 < d:=(mem_Icc.mp hd).1
      have hq:1 ≤ N/d:=(Nat.le_div_iff_mul_le hd0).mpr (by simpa using (mem_Icc.mp hd).2)
      rw [← sum_mul]
      calc
        _ ≤ (Zaj*(N/d:ℕ)) * ‖Zac F d‖:=
          mul_le_mul_of_nonneg_right (ZfD (N/d) hq) (norm_nonneg _)
        _ ≤ (Zaj*((N:ℝ)/d)) * ‖Zac F d‖:=by
          gcongr
          exact Nat.cast_div_le
        _ = _:=by ring
    _ = _:=(mul_sum _ _ _).symm
lemma ZfS (g:ℕ → ℝ) (hg : ∀ n,0 ≤ g n)
    (N:ℕ) (hN:1 ≤ N) :
    Real.log N*(∑ n ∈ Icc 1 N,g n) ≤
      (∑ n ∈ Icc 1 N,g n*Real.log n) +
        (N:ℝ) * ∑ n ∈ Icc 1 N,g n/n:=by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hn0:0 < (n:ℝ):=by exact_mod_cast (mem_Icc.mp hn).1
  have hN0:0 < (N:ℝ):=by exact_mod_cast hN
  have hh:=Real.log_le_sub_one_of_pos (div_pos hN0 hn0)
  rw [Real.log_div hN0.ne' hn0.ne'] at hh
  have hm:=mul_le_mul_of_nonneg_left hh (hg n)
  have he:(N:ℝ)*(g n/n) = g n*((N:ℝ)/n):=by ring
  rw [he]
  nlinarith [hg n]
theorem ZfT (F:ℕ → ℂ) (hF:OneBounded F)
    (hF1:F 1 = 1) (N:ℕ) (hN:2 ≤ N) :
    (∑ n ∈ Icc 1 N,‖Zac F n‖) ≤
      (Zaj+1)*N/Real.log N *
        Real.exp (Zax F 0 N+8):=by
  have hl:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC:0 ≤ Zaj+1:=by
    unfold Zaj
    positivity
  have hh:=ZfS (fun n => ‖Zac F n‖)
    (fun _ => norm_nonneg _) N (by omega)
  have hw:=ZfR F hF N
  have he:=ZfO F hF hF1 N
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  have hmul:=mul_le_mul_of_nonneg_left he
    (show 0 ≤ (Zaj+1)*(N:ℝ) by positivity)
  calc
    _ ≤ (Zaj+1)*N *
        ∑ n ∈ Icc 1 N,‖Zac F n‖ / (n:ℝ):=by nlinarith
    _ ≤ (Zaj+1)*N *
        Real.exp (Zax F 0 N+8):=hmul
    _ = _:=by ring
theorem ZfU :
    ∀ᶠ N:ℕ in Filter.atTop,∀ (F:ℕ → ℂ),F 1 = 1 → OneBounded F →
      ∀ (Q:Finset ℕ),(∀ p ∈ Q,p.Prime) →
      (∀ p ∈ Q,(p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t:ℝ,Zae F (Zab t) N ≤
        Real.log (Real.log N)/8 →
      (∑ n ∈ Icc 1 N,
        ‖Zac (Zao (Zaf F Q) t) n‖) ≤
          ((Zaj+1)*Real.exp 8)*N *
            (Real.log N)^(-1/(8:ℝ)):=by
  filter_upwards [ZfI,Filter.eventually_ge_atTop 2]
    with N hN hN2
  intro F hF1 hF Q hQ hcut t hD
  have hl:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC:0 ≤ Zaj+1:=by
    unfold Zaj
    positivity
  have hmean:=ZfT (Zao (Zaf F Q) t)
    (Zcm _ (ZbC F hF Q) t)
    (ZbA _ (ZbB F hF1 Q hQ) t) N hN2
  rw [ZfP] at hmean
  apply hmean.trans
  have hdis:=hN F hF Q hQ hcut t hD
  have he:Real.exp (7/8*Real.log (Real.log N)+8) =
      Real.exp 8*(Real.log N)^(7/(8:ℝ)):=by
    rw [Real.rpow_def_of_pos hl,← Real.exp_add]
    congr 1
    ring
  have hp:(Real.log N)^(7/(8:ℝ))/Real.log N =
      (Real.log N)^(-1/(8:ℝ)):=by
    calc
      _ = (Real.log N)^(7/(8:ℝ))/(Real.log N)^(1:ℝ):=by
        rw [Real.rpow_one]
      _ = (Real.log N)^(7/(8:ℝ) - 1):=(Real.rpow_sub hl _ _).symm
      _ = _:=by norm_num
  calc
    _ ≤ (Zaj+1)*N/Real.log N *
        Real.exp (7/8*Real.log (Real.log N)+8):=by gcongr
    _ = ((Zaj+1)*Real.exp 8)*N *
        ((Real.log N)^(7/(8:ℝ))/Real.log N):=by rw [he]; ring
    _ = _:=by rw [hp]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def Zah (F:ℕ → ℂ) (t:ℝ) (N:ℕ):ℂ:=
  ∑ n ∈ Icc 1 N,F n*Zaa t n
noncomputable def ZaL (F:ℕ → ℂ) (N:ℕ):ℂ:=
  (N:ℂ) * ∑ d ∈ Icc 1 N,Zac F d/(d:ℂ)
lemma Zbk (t x y:ℝ) (hx:0 < x) (hy:0 < y) :
    Zaa t (x*y) = Zaa t x*Zaa t y:=by
  simp only [Zaa,Real.log_mul hx.ne' hy.ne',mul_add,
    Complex.ofReal_add,add_mul,Complex.exp_add]
lemma ZfV (t x:ℝ) :
    ‖Zaa t x/(1+(-t:ℂ)*Complex.I)‖ ≤ 1:=by
  have hd:1 ≤ ‖(1:ℂ)+(-t:ℂ)*Complex.I‖:=by
    simpa [Complex.mul_re] using Complex.re_le_norm ((1:ℂ)+(-t:ℂ)*Complex.I)
  rw [norm_div,ZaC]
  exact (div_le_one (by linarith)).mpr hd
lemma ZfW (F:ℕ → ℂ) (hF:Multiplicative F)
    (hF1:F 1 = 1) (t:ℝ) (N:ℕ) :
    Zah F t N = ∑ d ∈ Icc 1 N,
      Zac F d*Zaa t d *
        ∑ m ∈ Icc 1 (N/d),Zaa t m:=by
  unfold Zah
  calc
    _ = ∑ n ∈ Icc 1 N,∑ p ∈ n.divisorsAntidiagonal,
        Zac F p.1*Zaa t (p.1*p.2):=by
      apply sum_congr rfl
      intro n hn
      rw [Zfx F hF hF1 (mem_Icc.mp hn).1,sum_mul,
        Nat.sum_divisorsAntidiagonal (fun a b =>
          Zac F a*Zaa t (a*b))]
      apply sum_congr rfl
      intro d hd
      rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = ∑ d ∈ Icc 1 N,∑ m ∈ Icc 1 (N/d),
        Zac F d*Zaa t (d*m):=
      (Zci (fun d m =>
        Zac F d*Zaa t (d*m)) N).trans
          (Zcj (fun d m =>
            Zac F d*Zaa t (d*m)) N)
    _ = _:=by
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [Zbk t d m
        (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hm).1)]
      ring
lemma ZfX (t:ℝ) (N d:ℕ) (hd:0 < d) :
    Zaa t d *
      (((N:ℝ)/d:ℝ)*Zaa t ((N:ℝ)/d) /
        (1+(-t:ℂ)*Complex.I)) =
      (Zaa t N/(1+(-t:ℂ)*Complex.I))*(N:ℂ)/d:=by
  by_cases hN:N = 0
  · subst N; simp
  have hdp:0 < (d:ℝ):=by exact_mod_cast hd
  have hNp:0 < (N:ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have he:=Zbk t d ((N:ℝ)/d) hdp (div_pos hNp hdp)
  rw [mul_div_cancel₀ _ hdp.ne'] at he
  push_cast
  rw [he]
  ring
theorem ZcH (F:ℕ → ℂ) (hF:Multiplicative F)
    (hF1:F 1 = 1) (t:ℝ) (N:ℕ) :
    ‖Zah F t N -
      (Zaa t N/(1+(-t:ℂ)*Complex.I))*ZaL F N‖ ≤
      9*(1 + |t|) * ∑ d ∈ Icc 1 N,‖Zac F d‖:=by
  have he:Zah F t N -
      (Zaa t N/(1+(-t:ℂ)*Complex.I))*ZaL F N =
      ∑ d ∈ Icc 1 N,Zac F d*Zaa t d *
        ((∑ m ∈ Icc 1 (N/d),Zaa t m) -
          (((N:ℝ)/d:ℝ)*Zaa t ((N:ℝ)/d) /
            (1+(-t:ℂ)*Complex.I))):=by
    rw [ZfW F hF hF1,ZaL,← mul_assoc,mul_sum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hh:=ZfX t N d (mem_Icc.mp hd).1
    calc
      _ = Zac F d*Zaa t d *
          (∑ m ∈ Icc 1 (N/d),Zaa t m) -
          Zac F d *
            ((Zaa t N/(1+(-t:ℂ)*Complex.I))*(N:ℂ)/d):=by ring
      _ = _:=by rw [← hh]; ring
  rw [he]
  calc
    _ ≤ ∑ d ∈ Icc 1 N,‖Zac F d*Zaa t d *
        ((∑ m ∈ Icc 1 (N/d),Zaa t m) -
          (((N:ℝ)/d:ℝ)*Zaa t ((N:ℝ)/d) /
            (1+(-t:ℂ)*Complex.I)))‖:=norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 N,‖Zac F d‖ * (9*(1 + |t|)):=by
      apply sum_le_sum
      intro d hd
      have hh:=ZcE t ((N:ℝ)/d) (by positivity)
      rw [Nat.floor_div_natCast,Nat.floor_natCast] at hh
      simpa only [norm_mul,ZaC,mul_one] using
        mul_le_mul_of_nonneg_left hh (norm_nonneg (Zac F d))
    _ = _:=by rw [← sum_mul]; ring
theorem ZfY (F:ℕ → ℂ) (hF:Multiplicative F)
    (hF1:F 1 = 1) (t:ℝ) (N:ℕ) :
    ‖Zah F t N -
      (Zaa t N/(1+(-t:ℂ)*Complex.I))*Zah F 0 N‖ ≤
      18*(1 + |t|) * ∑ d ∈ Icc 1 N,‖Zac F d‖:=by
  have hzero:Zaa 0 N/(1+(-(0:ℝ):ℂ)*Complex.I) = 1:=by
    simp [Zaa]
  have h0:=ZcH F hF hF1 0 N
  rw [hzero,one_mul] at h0
  norm_num at h0
  have ht:=ZcH F hF hF1 t N
  have he:Zah F t N -
      (Zaa t N/(1+(-t:ℂ)*Complex.I))*Zah F 0 N =
      (Zah F t N -
        (Zaa t N/(1+(-t:ℂ)*Complex.I))*ZaL F N) +
      (Zaa t N/(1+(-t:ℂ)*Complex.I)) *
        (ZaL F N - Zah F 0 N):=by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hh : ‖(Zaa t N/(1+(-t:ℂ)*Complex.I)) *
        (ZaL F N - Zah F 0 N)‖ ≤
      9 * ∑ d ∈ Icc 1 N,‖Zac F d‖:=by
    rw [norm_mul,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (ZfV t N) (norm_nonneg _)).trans
      (by simpa using h0)
  have hmass:0 ≤ ∑ d ∈ Icc 1 N,‖Zac F d‖:=sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [abs_nonneg t]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
theorem ZfZ :
    ∀ᶠ N:ℕ in atTop,∀ (F:ℕ → ℂ),F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (Q:Finset ℕ),(∀ p ∈ Q,p.Prime) →
      (∀ p ∈ Q,(p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t:ℝ,Zae F (Zab t) N ≤
        Real.log (Real.log N)/8 →
      ∀ u:ℝ,|u| ≤ (Real.log N)^(1/(16:ℝ)) →
      let G:=Zao (Zaf F Q) t
      ‖Zah G u N -
        (Zaa u N/(1+(-u:ℂ)*Complex.I))*Zah G 0 N‖ ≤
      (36*(Zaj+1)*Real.exp 8)*N *
        (Real.log N)^(-1/(16:ℝ)):=by
  have hlog : ∀ᶠ N:ℕ in atTop,1 ≤ Real.log (N:ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [ZfU,hlog] with N hmean hlogN
  intro F hF1 hFm hFb Q hQ hcut t hD u hu
  dsimp only
  let G:=Zao (Zaf F Q) t
  have hGm:Multiplicative G:=Zcn _
    (Zco F hFm Q hQ) t
  have hG1:G 1 = 1:=ZbA _ (ZbB F hF1 Q hQ) t
  have hh:=ZfY G hGm hG1 u N
  have hm:=hmean F hF1 hFb Q hQ hcut t hD
  have hl:0 < Real.log (N:ℝ):=by linarith
  have hp:1 ≤ (Real.log N)^(1/(16:ℝ)):=Real.one_le_rpow hlogN (by norm_num)
  have hb:18*(1 + |u|) ≤ 36*(Real.log N)^(1/(16:ℝ)):=by linarith
  have hc:0 ≤ (Zaj+1)*Real.exp 8:=by
    unfold Zaj
    positivity
  have he:(Real.log N)^(1/(16:ℝ))*(Real.log N)^(-1/(8:ℝ)) =
      (Real.log N)^(-1/(16:ℝ)):=by
    rw [← Real.rpow_add hl]
    norm_num
  apply hh.trans
  calc
    _ ≤ (36*(Real.log N)^(1/(16:ℝ))) *
        (((Zaj+1)*Real.exp 8)*N *
          (Real.log N)^(-1/(8:ℝ))):=by
      exact mul_le_mul hb hm (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = (36*(Zaj+1)*Real.exp 8)*N *
        ((Real.log N)^(1/(16:ℝ))*(Real.log N)^(-1/(8:ℝ))):=by ring
    _ = _:=by rw [he]
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical ComplexConjugate
theorem Zga (F:ℕ → ℂ) (hF:OneBounded F)
    (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) {u:ℝ}
    (hu:0 ≤ u) (hu1:u ≤ 1) (N:ℕ) :
    Zae (Zag F P u) (Zab 0) N ≤
      Zae F (Zab 0) N + ∑ p ∈ P,1/(p:ℝ):=by
  have hpoint (p:ℕ) (hp:p ∈ primesUpTo N) :
      (1-(Zag F P u p*conj (Zab 0 p)).re)/(p:ℝ) ≤
      (1-(F p*conj (Zab 0 p)).re)/(p:ℝ) +
        (if p ∈ P then 1/(p:ℝ) else 0):=by
    have hprime:=(mem_filter.mp hp).2
    simp only [Zab,zero_mul,Complex.ofReal_zero,Complex.exp_zero,
      map_one,mul_one,Zag,ZdX P hP u hprime]
    by_cases hpP:p ∈ P
    · simp only [hpP,ite_true,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      have hr:=(Complex.re_le_norm (F p)).trans (hF p hprime.pos)
      have hm:=mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hr)
      nlinarith
    · simp only [hpP,ite_false,Complex.ofReal_one,mul_one,add_zero,le_refl]
  have hs:=sum_le_sum hpoint
  simp only [sum_add_distrib] at hs
  change Zae (Zag F P u) (Zab 0) N ≤
    Zae F (Zab 0) N+_ at hs
  apply hs.trans
  apply add_le_add le_rfl
  calc
    (∑ p ∈ primesUpTo N,if p ∈ P then 1/(p:ℝ) else 0) =
        ∑ p ∈ (primesUpTo N) ∩ P,1/(p:ℝ):=by
      rw [sum_ite_mem]
    _ ≤ ∑ p ∈ P,1/(p:ℝ):=sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p _ _ => by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology ComplexConjugate
lemma ZcI (t x:ℝ) :
    ‖Zaa t x/(1+(-t:ℂ)*Complex.I)‖ ≤ 2/(1+|t|):=by
  have h1:1 ≤ ‖(1:ℂ)+(-t:ℂ)*Complex.I‖:=by
    simpa [Complex.mul_re] using Complex.re_le_norm ((1:ℂ)+(-t:ℂ)*Complex.I)
  have ht : |t| ≤ ‖(1:ℂ)+(-t:ℂ)*Complex.I‖:=by
    simpa [Complex.mul_im] using Complex.abs_im_le_norm ((1:ℂ)+(-t:ℂ)*Complex.I)
  rw [norm_div,ZaC]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  linarith
lemma Zgb (F:ℕ → ℂ) (hF:OneBounded F) (t:ℝ) (N:ℕ) :
    ‖Zah F t N‖ ≤ N:=by
  unfold Zah
  calc
    _ ≤ ∑ n ∈ Icc 1 N,‖F n*Zaa t n‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N,(1:ℝ):=by
      apply sum_le_sum
      intro n hn
      simpa only [norm_mul,ZaC,mul_one] using hF n (mem_Icc.mp hn).1
    _ = _:=by simp
theorem Zgc : ∃ C:ℝ,0 < C ∧
    ∀ᶠ N:ℕ in atTop,∀ F:ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q:Finset ℕ,(∀ p ∈ Q,p.Prime) →
      (∀ p ∈ Q,(p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      Zae F (Zab 0) N ≤ Real.log (Real.log N)/8 →
      ∀ t:ℝ,|t| ≤ (Real.log N)^((1:ℝ)/16) →
      ‖Zah (Zaf F Q) t N‖ ≤
        (2/(1+|t|)+C*(Real.log N)^(-(1:ℝ)/16))*N:=by
  let C:=36*(Zaj+1)*Real.exp 8
  have hC:0 < C:=by dsimp [C,Zaj]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [ZfZ] with N hN
  intro F hF1 hFm hFb Q hQ hcut hdist t ht
  have hh:=hN F hF1 hFm hFb Q hQ hcut 0 hdist t ht
  have hzero:Zao (Zaf F Q) 0 =
      Zaf F Q:=by
    funext n
    simp only [Zao,Zab,zero_mul,
      Complex.ofReal_zero,Complex.exp_zero,map_one,mul_one]
  dsimp only at hh
  rw [hzero] at hh
  have hm:=Zgb (Zaf F Q)
    (ZbC F hFb Q) 0 N
  have hmain : ‖(Zaa t N/(1+(-t:ℂ)*Complex.I))*
      Zah (Zaf F Q) 0 N‖ ≤ 2/(1+|t|)*N:=by
    rw [norm_mul]
    exact mul_le_mul (ZcI t N) hm (norm_nonneg _) (by positivity)
  have hnorm:=norm_sub_le_norm_sub_add_norm_sub
    (Zah (Zaf F Q) t N)
    ((Zaa t N/(1+(-t:ℂ)*Complex.I))*
      Zah (Zaf F Q) 0 N) 0
  simp only [sub_zero] at hnorm
  change ‖Zah (Zaf F Q) t N - _‖ ≤
    C*N*(Real.log N)^(-(1:ℝ)/16) at hh
  nlinarith
theorem Zgd : ∃ C:ℝ,0 < C ∧
    ∀ᶠ N:ℕ in atTop,∀ F:ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q P:Finset ℕ,(∀ p ∈ Q,p.Prime) → (∀ p ∈ P,p.Prime) →
      (∀ p ∈ Q,(p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      Zae F (Zab 0) N +
        (∑ p ∈ P,1/(p:ℝ)) ≤ Real.log (Real.log N)/8 →
      ∀ t:ℝ,|t| ≤ (Real.log N)^((1:ℝ)/16) →
      ‖∑ n ∈ Icc 1 N,
        (Zaf F Q n*conj (Zab t n))/
          ((Zad P n:ℂ)+1)‖ ≤
        (2/(1+|t|)+C*(Real.log N)^(-(1:ℝ)/16))*N:=by
  obtain ⟨C,hC,hmean⟩:=Zgc
  refine ⟨C,hC,?_⟩
  filter_upwards [hmean] with N hN
  intro F hF1 hFm hFb Q P hQ hP hcut hdist t ht
  apply Zbx (Icc 1 N) P
    (fun n => Zaf F Q n*conj (Zab t n))
  intro u hu hu1
  let G:=Zag F P u
  have hG1:G 1 = 1:=by
    simp only [G,Zag,hF1,Zbw P hP,Complex.ofReal_one,mul_one]
  have hGm:Multiplicative G:=hFm.Zag P hP u
  have hGb:OneBounded G:=hFb.Zag P hu hu1
  have hd:Zae G (Zab 0) N ≤ Real.log (Real.log N)/8:=
    (Zga F hFb P hP hu hu1 N).trans hdist
  have hh:=hN G hG1 hGm hGb Q hQ hcut hd t ht
  convert! hh using 1
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [G,Zag,Zaf,
    Zaa,Zab,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
noncomputable def primePresence (P:Finset ℕ) (z:ℕ → ℂ) (n:ℕ):ℂ:=by
  classical
  exact ∏ p ∈ P,if p ∣ n then z p else 1
theorem Zge (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (z:ℕ → ℂ) (n:ℕ) :
    primePresence P z n = ∑ D ∈ P.powerset,
      if (∏ p ∈ D,p) ∣ n then ∏ p ∈ D,(z p-1) else 0:=by
  classical
  have he (p:ℕ):(if p ∣ n then z p else 1) =
      1+(if p ∣ n then z p-1 else 0):=by split_ifs <;> simp
  simp_rw [primePresence,he]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [primeProduct_dvd_iff D (fun p hp => hP p (mem_powerset.mp hD hp))]
theorem ZcJ {M:Type*} [AddCommMonoid M]
    {d:ℕ} (hd:0 < d) (N:ℕ) (F:ℕ → M) :
    (∑ n ∈ Icc 1 N,if d ∣ n then F n else 0) =
      ∑ m ∈ Icc 1 (N/d),F (d*m):=by
  classical
  rw [← sum_filter]
  apply sum_bij (fun n _ => n/d)
  · intro n hn
    obtain ⟨hn,hdn⟩:=mem_filter.mp hn
    have hp:0 < n:=(mem_Icc.mp hn).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdn) hd,
      Nat.div_le_div_right (mem_Icc.mp hn).2⟩
  · intro n hn m hm he
    have hdn:=(mem_filter.mp hn).2
    have hdm:=(mem_filter.mp hm).2
    simpa only [Nat.mul_div_cancel' hdn,Nat.mul_div_cancel' hdm] using congrArg (d*·) he
  · intro m hm
    obtain ⟨hm1,hmN⟩:=mem_Icc.mp hm
    refine ⟨d*m,mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hmN⟩,
      dvd_mul_right d m⟩,Nat.mul_div_cancel_left m hd⟩
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
theorem Zgf (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (z:ℕ → ℂ) (t:ℝ) (N:ℕ) :
    Zah (primePresence P z) t N =
      ∑ D ∈ ZaR P N,
        (∏ p ∈ D,(z p-1))*Zaa t (∏ p ∈ D,(p:ℝ))*
          ∑ m ∈ Icc 1 (N/(∏ p ∈ D,p)),Zaa t m:=by
  classical
  have he:Zah (primePresence P z) t N =
      ∑ D ∈ P.powerset,
        (∏ p ∈ D,(z p-1))*Zaa t (∏ p ∈ D,(p:ℝ))*
          ∑ m ∈ Icc 1 (N/(∏ p ∈ D,p)),Zaa t m:=by
    simp only [Zah,Zge P hP z,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro D hD
    have hd:0 < ∏ p ∈ D,p:=prod_pos (fun p hp => (hP p (mem_powerset.mp hD hp)).pos)
    have hi:(∑ n ∈ Icc 1 N,
        (if (∏ p ∈ D,p) ∣ n then ∏ p ∈ D,(z p-1) else 0)*Zaa t n) =
        ∑ n ∈ Icc 1 N,if (∏ p ∈ D,p) ∣ n then
          (∏ p ∈ D,(z p-1))*Zaa t n else 0:=by
      apply sum_congr rfl
      intro n _
      split_ifs <;> simp
    rw [hi,ZcJ hd,mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [Nat.cast_mul,Zbk t _ _ (by exact_mod_cast hd)
      (by exact_mod_cast (mem_Icc.mp hm).1),Nat.cast_prod,mul_assoc]
  rw [he]
  symm
  apply sum_subset (filter_subset _ _)
  intro D hDP hD
  have hd:N < ∏ p ∈ D,p:=by
    exact lt_of_not_ge (fun h => hD (mem_filter.mpr ⟨hDP,h⟩))
  simp only [Nat.div_eq_of_lt hd,show Icc 1 (0:ℕ) = ∅ by decide,sum_empty,mul_zero]
lemma Zgg (t:ℝ) (x:ℝ) (hx:0 ≤ x) :
    ‖∑ m ∈ Icc 1 ⌊x⌋₊,Zaa t m‖ ≤
      2*x/(1+|t|)+9*(1+|t|):=by
  have he:=ZcE t x hx
  have hm : ‖(x:ℂ)*Zaa t x/(1+(-t:ℂ)*Complex.I)‖ ≤ 2*x/(1+|t|):=by
    rw [mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    calc
      _ ≤ x*(2/(1+|t|)):=mul_le_mul_of_nonneg_left (ZcI t x) hx
      _ = _:=by ring
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add he hm).trans_eq (_root_.add_comm _ _))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zgh : ∃ C:ℝ,0 ≤ C ∧
    ∀ L U R:ℝ,2 ≤ L → L ≤ U → 1 ≤ R → U ≤ R*L →
      (∑ p ∈ largePrimeSet U L,1/(p:ℝ)) ≤ (Real.log R+C)/Real.log L:=by
  obtain ⟨M,C,hC,hM⟩:=Zba
  refine ⟨2*C,by positivity,?_⟩
  intro L U R hL hLU hR hU
  have hL0:0 < L:=by linarith
  have hU0:0 < U:=hL0.trans_le hLU
  have hR0:0 < R:=by linarith
  have hl:0 < Real.log L:=Real.log_pos (by linarith)
  have hu:0 < Real.log U:=Real.log_pos (by linarith)
  have hlu:Real.log L ≤ Real.log U:=Real.log_le_log hL0 hLU
  have hmL:=hM L hL
  have hmU:=hM U (hL.trans hLU)
  simp only [← Zbq] at hmL hmU
  change |ZaF L-Real.log (Real.log L)-M| ≤ C/Real.log L at hmL
  change |ZaF U-Real.log (Real.log U)-M| ≤ C/Real.log U at hmU
  have herror:C/Real.log U ≤ C/Real.log L:=div_le_div_of_nonneg_left hC hl hlu
  have hlog:Real.log (Real.log U)-Real.log (Real.log L) ≤ Real.log R/Real.log L:=by
    have h1:=Real.log_le_sub_one_of_pos (div_pos hu hl)
    rw [Real.log_div hu.ne' hl.ne'] at h1
    have h2:=Real.log_le_log hU0 hU
    rw [Real.log_mul hR0.ne' hL0.ne'] at h2
    have h3:Real.log U/Real.log L-1 ≤ Real.log R/Real.log L:=by
      calc
        _ = (Real.log U-Real.log L)/Real.log L:=by field_simp
        _ ≤ Real.log R/Real.log L:=div_le_div_of_nonneg_right (by linarith) hl.le
    exact h1.trans h3
  rw [ZbZ hL0.le hLU]
  have hLo:=(abs_le.mp hmL).1
  have hHi:=(abs_le.mp hmU).2
  calc
    _ ≤ (Real.log (Real.log U)-Real.log (Real.log L))+2*C/Real.log L:=by
      have he:2*C/Real.log L = C/Real.log L+C/Real.log L:=by ring
      rw [he]
      linarith
    _ ≤ Real.log R/Real.log L+2*C/Real.log L:=add_le_add hlog le_rfl
    _ = _:=by ring
theorem Zgi : ∃ C:ℝ,0 ≤ C ∧
    ∀ (P:Finset ℕ) (L U R:ℝ),2 ≤ L → 1 ≤ R → U ≤ R*L →
      (∀ p ∈ P,p.Prime ∧ L < (p:ℝ) ∧ (p:ℝ) ≤ U) →
      (∑ p ∈ P,1/(p:ℝ)) ≤ (Real.log R+C)/Real.log L:=by
  obtain ⟨C,hC,hbound⟩:=Zgh
  refine ⟨C,hC,?_⟩
  intro P L U R hL hR hU hP
  by_cases hLU:L ≤ U
  · apply le_trans (b:=∑ p ∈ largePrimeSet U L,1/(p:ℝ))
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨Nat.le_floor (hP p hp).2.2,(hP p hp).1⟩,(hP p hp).2.1⟩
    · exact hbound L U R hL hLU hR hU
  · have he:P = ∅:=eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      exact hLU (le_trans (hP p hp).2.1.le (hP p hp).2.2))
    rw [he,sum_empty]
    exact div_nonneg (add_nonneg (Real.log_nonneg hR) hC) (Real.log_nonneg (by linarith))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem Zgj : ∃ C:ℝ,0 ≤ C ∧
    ∀ (P:Finset ℕ) (y Y N r:ℝ),2 ≤ y → 0 < Y → Y ≤ N → 0 < r →
      (∀ p ∈ P,p.Prime ∧ y < (p:ℝ)) →
      (∑ p ∈ P.filter (fun p:ℕ => Y < r*(p:ℝ) ∧ r*(p:ℝ) ≤ N),1/(p:ℝ)) ≤
        (Real.log (N/Y)+C)/Real.log y:=by
  classical
  obtain ⟨C,hC,hbound⟩:=Zgi
  refine ⟨C,hC,?_⟩
  intro P y Y N r hy hY hYN hr hP
  have hN:0 < N:=hY.trans_le hYN
  have hR:1 ≤ N/Y:=(le_div_iff₀ hY).mpr (by simpa using hYN)
  have hL:2 ≤ max y (Y/r):=hy.trans (le_max_left _ _)
  have hU:N/r ≤ (N/Y)*max y (Y/r):=by
    calc
      N/r = (N/Y)*(Y/r):=by field_simp
      _ ≤ _:=mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hN.le hY.le)
  have hb:=hbound (P.filter (fun p:ℕ => Y < r*(p:ℝ) ∧ r*(p:ℝ) ≤ N))
    (max y (Y/r)) (N/r) (N/Y) hL hR hU (by
      intro p hp
      obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hp
      refine ⟨(hP p hp).1,max_lt (hP p hp).2 ?_,?_⟩
      · exact (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hlo)
      · exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hhi))
  apply hb.trans
  exact div_le_div_of_nonneg_left (add_nonneg (Real.log_nonneg hR) hC)
    (Real.log_pos (by linarith))
    (Real.log_le_log (by linarith) (le_max_left _ _))
noncomputable def ZaU (P:Finset ℕ) (h:ℕ) (Y N:ℝ):ℝ:=by
  classical
  exact ∑ v ∈ (Fintype.piFinset (fun _:Fin h => P)).filter
    (fun v => Y < ∏ i,(v i:ℝ) ∧ (∏ i,(v i:ℝ)) ≤ N),1/(∏ i,(v i:ℝ))
theorem Zgk (P:Finset ℕ) (h:ℕ) (Y N:ℝ) :
    ZaU P (h+1) Y N =
      ∑ v ∈ Fintype.piFinset (fun _:Fin h => P),
        (1/(∏ i,(v i:ℝ))) *
          ∑ p ∈ P.filter (fun p:ℕ => Y < (∏ i,(v i:ℝ))*(p:ℝ) ∧
            (∏ i,(v i:ℝ))*(p:ℝ) ≤ N),1/(p:ℝ):=by
  classical
  have he:=filter_piFinset_eq_map_consEquiv
    (fun _:Fin (h+1) => P) (fun _ => True)
  simp only [filter_true] at he
  rw [ZaU,sum_filter,he,sum_map,sum_product,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [Function.Embedding.coeFn_mk,Fin.consEquiv_apply,
    Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [mul_comm (p:ℝ)]
  split_ifs <;> simp [div_mul_eq_div_mul_one_div,mul_comm]
theorem Zgl : ∃ C:ℝ,0 ≤ C ∧
    ∀ (P:Finset ℕ) (h:ℕ) (y Y N:ℝ),2 ≤ y → 0 < Y → Y ≤ N →
      (∀ p ∈ P,p.Prime ∧ y < (p:ℝ)) →
      ZaU P (h+1) Y N ≤
        ((Real.log (N/Y)+C)/Real.log y)*(∑ p ∈ P,1/(p:ℝ))^h:=by
  classical
  obtain ⟨C,hC,hbound⟩:=Zgj
  refine ⟨C,hC,?_⟩
  intro P h y Y N hy hY hYN hP
  rw [Zgk]
  calc
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _:Fin h => P),
        (1/(∏ i,(v i:ℝ)))*((Real.log (N/Y)+C)/Real.log y):=by
      apply sum_le_sum
      intro v hv
      have hprod:0 < ∏ i,(v i:ℝ):=prod_pos (fun i _ => by
        have:=(hP (v i) (Fintype.mem_piFinset.mp hv i)).2
        linarith)
      exact mul_le_mul_of_nonneg_left (hbound P y Y N _ hy hY hYN hprod hP)
        (by positivity)
    _ = _:=by
      rw [← sum_mul,sum_pow']
      have he:(∑ v ∈ Fintype.piFinset (fun _:Fin h => P),1/(∏ i,(v i:ℝ))) =
          ∑ v ∈ Fintype.piFinset (fun _:Fin h => P),∏ i,1/(v i:ℝ):=by
        apply sum_congr rfl
        intro v _
        simp only [one_div,prod_inv_distrib]
      rw [he,mul_comm]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def ZaV (P:Finset ℕ) (Y N:ℝ):ℝ:=by
  classical
  exact ∑ D ∈ P.powerset.filter
    (fun D:Finset ℕ => Y < (∏ p ∈ D,(p:ℝ)) ∧ (∏ p ∈ D,(p:ℝ)) ≤ N),
      1/(∏ p ∈ D,(p:ℝ))
theorem Zgm (P:Finset ℕ) (h:ℕ) (Y N:ℝ) :
    (∑ D ∈ P.powersetCard h,
      if Y < (∏ p ∈ D,(p:ℝ)) ∧ (∏ p ∈ D,(p:ℝ)) ≤ N
      then 1/(∏ p ∈ D,(p:ℝ)) else 0) ≤ ZaU P h Y N:=by
  classical
  rw [ZeH,ZaU,sum_filter]
  calc
    _ = ∑ v ∈ Zbh P h,
        if Y < (∏ i,(v i:ℝ)) ∧ (∏ i,(v i:ℝ)) ≤ N
        then 1/(∏ i,(v i:ℝ)) else 0:=by
      apply sum_congr rfl
      intro v hv
      rw [ZeI (ZaS.mp hv).2]
    _ ≤ _:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro v _ _
      split_ifs <;> positivity)
theorem Zgn (P:Finset ℕ) (J:ℕ) (Y N:ℝ)
    (hcard : ∀ D ∈ P.powerset,(∏ p ∈ D,(p:ℝ)) ≤ N → D.card ≤ J) :
    ZaV P Y N = ∑ h ∈ range (J+1),∑ D ∈ P.powersetCard h,
      if Y < (∏ p ∈ D,(p:ℝ)) ∧ (∏ p ∈ D,(p:ℝ)) ≤ N
      then 1/(∏ p ∈ D,(p:ℝ)) else 0:=by
  classical
  let T:=P.powerset.filter
    (fun D:Finset ℕ => Y < (∏ p ∈ D,(p:ℝ)) ∧ (∏ p ∈ D,(p:ℝ)) ≤ N)
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card) (s:=T)
    (t:=range (J+1)) (fun D hD => mem_range.mpr (Nat.lt_succ_of_le
      (hcard D (mem_filter.mp hD).1 (mem_filter.mp hD).2.2)))
    (fun D:Finset ℕ => 1/(∏ p ∈ D,(p:ℝ)))
  change (∑ D ∈ T,1/(∏ p ∈ D,(p:ℝ))) = _
  rw [← hf]
  apply sum_congr rfl
  intro h _
  have he:T.filter (fun D:Finset ℕ => D.card = h) = (P.powersetCard h).filter
      (fun D:Finset ℕ => Y < (∏ p ∈ D,(p:ℝ)) ∧ (∏ p ∈ D,(p:ℝ)) ≤ N):=by
    ext D
    simp only [T,mem_filter,mem_powersetCard,mem_powerset]
    tauto
  rw [he,sum_filter]
theorem Zgo : ∃ C:ℝ,0 ≤ C ∧
    ∀ (P:Finset ℕ) (J:ℕ) (y Y N:ℝ),2 ≤ y → 1 ≤ Y → Y ≤ N →
      (∀ p ∈ P,p.Prime ∧ y < (p:ℝ)) →
      (∀ D ∈ P.powerset,(∏ p ∈ D,(p:ℝ)) ≤ N → D.card ≤ J) →
      ZaV P Y N ≤ ((Real.log (N/Y)+C)/Real.log y)*
        ∑ h ∈ range J,(∑ p ∈ P,1/(p:ℝ))^h:=by
  classical
  obtain ⟨C,hC,hbound⟩:=Zgl
  refine ⟨C,hC,?_⟩
  intro P J y Y N hy hY hYN hP hcard
  rw [Zgn P J Y N hcard,sum_range_succ']
  have hz:(∑ D ∈ P.powersetCard 0,
      if Y < (∏ p ∈ D,(p:ℝ)) ∧ (∏ p ∈ D,(p:ℝ)) ≤ N
      then 1/(∏ p ∈ D,(p:ℝ)) else 0) = 0:=by
    simp [not_lt_of_ge hY]
  rw [hz,add_zero,mul_sum]
  apply sum_le_sum
  intro h _
  exact (Zgm P (h+1) Y N).trans
    (hbound P h y Y N hy (by linarith) hYN hP)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
lemma Zgp (P:Finset ℕ) (z:ℕ → ℂ)
    (hz : ∀ p ∈ P,‖z p‖ ≤ 1) :
    (∑ D ∈ P.powerset,‖∏ p ∈ D,(z p-1)‖/(∏ p ∈ D,(p:ℝ))) ≤
      Real.exp (2*∑ p ∈ P,1/(p:ℝ)):=by
  have he:(∑ D ∈ P.powerset,‖∏ p ∈ D,(z p-1)‖/(∏ p ∈ D,(p:ℝ))) =
      ∏ p ∈ P,(1+‖z p-1‖/(p:ℝ)):=by
    simp_rw [norm_prod,← prod_div_distrib]
    exact (prod_one_add _).symm
  rw [he]
  apply (ZdH P (fun p => ‖z p-1‖/(p:ℝ))
    (fun p _ => by positivity)).trans
  apply Real.exp_le_exp.mpr
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hb : ‖z p-1‖ ≤ 2:=by
    have hh:=norm_sub_le (z p) 1
    norm_num only [norm_one] at hh
    linarith [hz p hp]
  simpa only [mul_one_div] using div_le_div_of_nonneg_right hb (Nat.cast_nonneg p)
lemma Zgq (P D:Finset ℕ) (hDP:D ⊆ P)
    (z:ℕ → ℂ) (hz : ∀ p ∈ P,‖z p‖ ≤ 1) {J:ℕ} (hD:D.card ≤ J) :
    ‖∏ p ∈ D,(z p-1)‖ ≤ (2:ℝ)^J:=by
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ D,(2:ℝ):=Finset.prod_le_prod (fun _ _ => norm_nonneg _) (by
      intro p hp
      have hh:=norm_sub_le (z p) 1
      norm_num only [norm_one] at hh
      linarith [hz p (hDP hp)])
    _ = (2:ℝ)^D.card:=by simp
    _ ≤ _:=pow_le_pow_right₀ (by norm_num) hD
lemma Zgr (t:ℝ) (N d:ℕ) (hd:0 < d)
    {Y:ℝ} (hY:0 ≤ Y) :
    ‖∑ m ∈ Icc 1 (N/d),Zaa t m‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)/(d:ℝ) +
        if Y < (d:ℝ) then (N:ℝ)/d else 0:=by
  have hd0:0 < (d:ℝ):=by exact_mod_cast hd
  have hp:0 < 1+|t|:=by positivity
  have hA:0 ≤ 2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y:=by positivity
  by_cases hs:(d:ℝ) ≤ Y
  · rw [if_neg (not_lt_of_ge hs),add_zero]
    have hb:=Zgg t ((N:ℝ)/d) (by positivity)
    rw [Nat.floor_div_eq_div] at hb
    apply hb.trans
    have hq:1 ≤ Y/(d:ℝ):=(le_div_iff₀ hd0).mpr (by simpa using hs)
    calc
      _ ≤ 2*((N:ℝ)/d)/(1+|t|)+9*(1+|t|)*(Y/d):=by
        nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ 9*(1+|t|) by positivity)]
      _ = _:=by ring
  · rw [if_pos (lt_of_not_ge hs)]
    have hb : ‖∑ m ∈ Icc 1 (N/d),Zaa t m‖ ≤ (N:ℝ)/d:=by
      calc
        _ ≤ ∑ m ∈ Icc 1 (N/d),‖Zaa t m‖:=norm_sum_le _ _
        _ = (N/d:ℕ):=by simp
        _ ≤ _:=Nat.cast_div_le
    exact hb.trans (le_add_of_nonneg_left (div_nonneg hA hd0.le))
theorem Zgs (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (z:ℕ → ℂ) (hz : ∀ p ∈ P,‖z p‖ ≤ 1) (t:ℝ) (N J:ℕ)
    {Y:ℝ} (hY:0 ≤ Y)
    (hcard : ∀ D ∈ ZaR P N,D.card ≤ J) :
    ‖Zah (primePresence P z) t N‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)*Real.exp (2*∑ p ∈ P,1/(p:ℝ)) +
        (N:ℝ)*2^J*ZaV P Y N:=by
  classical
  let A:=2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y
  have hA:0 ≤ A:=by dsimp [A]; positivity
  let B:=ZaR P N
  let w (D:Finset ℕ):=‖∏ p ∈ D,(z p-1)‖/(∏ p ∈ D,(p:ℝ))
  have hterm (D:Finset ℕ) (hD:D ∈ B) :
      ‖(∏ p ∈ D,(z p-1))*Zaa t (∏ p ∈ D,(p:ℝ))*
        ∑ m ∈ Icc 1 (N/(∏ p ∈ D,p)),Zaa t m‖ ≤
      A*w D+(if Y < ∏ p ∈ D,(p:ℝ) then (N:ℝ)*w D else 0):=by
    have hd:0 < ∏ p ∈ D,p:=prod_pos (fun p hp =>
      (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)).pos)
    have hb:=mul_le_mul_of_nonneg_left (Zgr t N _ hd hY)
      (norm_nonneg (∏ p ∈ D,(z p-1)))
    rw [norm_mul,norm_mul,ZaC,mul_one]
    apply hb.trans_eq
    rw [Nat.cast_prod]
    dsimp only [A,w]
    split_ifs <;> ring
  have hmass:(∑ D ∈ B,w D) ≤ Real.exp (2*∑ p ∈ P,1/(p:ℝ)):=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)).trans
      (Zgp P z hz)
  have htail:(∑ D ∈ B,if Y < ∏ p ∈ D,(p:ℝ) then (N:ℝ)*w D else 0) ≤
      (N:ℝ)*2^J*ZaV P Y N:=by
    rw [← sum_filter]
    have he:B.filter (fun D:Finset ℕ => Y < ∏ p ∈ D,(p:ℝ)) =
        P.powerset.filter (fun D:Finset ℕ =>
          Y < (∏ p ∈ D,(p:ℝ)) ∧ (∏ p ∈ D,(p:ℝ)) ≤ N):=by
      ext D
      simp only [B,ZaR,mem_filter,mem_powerset]
      rw [← Nat.cast_le (α:=ℝ)]
      simp only [Nat.cast_prod]
      tauto
    rw [he,ZaV,mul_sum]
    apply sum_le_sum
    intro D hD
    have hDP:=mem_powerset.mp (mem_filter.mp hD).1
    have hDB:D ∈ B:=mem_filter.mpr ⟨(mem_filter.mp hD).1,by
      have hh:((∏ p ∈ D,p:ℕ):ℝ) ≤ N:=by
        simpa only [Nat.cast_prod] using (mem_filter.mp hD).2.2
      exact_mod_cast hh⟩
    have hb:=Zgq P D hDP z hz (hcard D hDB)
    dsimp [w]
    calc
      _ ≤ (N:ℝ)*((2:ℝ)^J/(∏ p ∈ D,(p:ℝ))):=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (Nat.cast_nonneg N)
      _ = _:=by ring
  rw [Zgf P hP]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hmass hA) htail
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
lemma Zgt (P:Finset ℕ) (F:ℕ → ℂ)
    (hF : ∀ p ∈ P,‖F p‖ ≤ 1) (n:ℕ) : ‖primePresence P F n‖ ≤ 1:=by
  classical
  unfold primePresence
  rw [norm_prod]
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro p hp
  split_ifs <;> simp_all
theorem Zgu (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:ℕ → ℂ) (hF1:F 1 = 1) (hFm:Multiplicative F)
    {N n:ℕ} (hn:0 < n) (hnN:n ≤ N)
    (hlocal : ∀ p k:ℕ,p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1)
    (hsq : ∀ p ∈ P,¬p^2 ∣ n):F n = primePresence P F n:=by
  classical
  rw [← Zeg F hFm hF1 hn]
  unfold ZaB primePresence
  rw [Finsupp.prod,Nat.support_factorization]
  apply prod_congr_of_eq_on_inter
  · intro p hp hpP
    exact hlocal p (n.factorization p) (Nat.prime_of_mem_primeFactors hp) hpP
      ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans hnN)
  · intro p hp hpn
    have hnd : ¬p ∣ n:=fun hd => hpn ((hP p hp).mem_primeFactors hd hn.ne')
    simp only [hnd,ite_false]
  · intro p hpn hp
    have hprime:=hP p hp
    have hd:=Nat.dvd_of_mem_primeFactors hpn
    have hlo:=hprime.factorization_pos_of_dvd hn.ne' hd
    have hhi : ¬2 ≤ n.factorization p:=fun h => hsq p hp
      ((hprime.pow_dvd_iff_le_factorization hn.ne').mpr h)
    have he:n.factorization p = 1:=by omega
    simp only [he,pow_one,hd,ite_true]
theorem Zgv (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:ℕ → ℂ) (hF1:F 1 = 1) (hFm:Multiplicative F) (hFb:OneBounded F)
    (t:ℝ) (N:ℕ)
    (hlocal : ∀ p k:ℕ,p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) :
    ‖Zah F t N-Zah (primePresence P F) t N‖ ≤
      2*((ZaG P N).card:ℝ):=by
  classical
  have hpF : ∀ p ∈ P,‖F p‖ ≤ 1:=fun p hp => hFb p (hP p hp).pos
  rw [Zah,Zah,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Icc 1 N,
        ‖F n*Zaa t n-primePresence P F n*Zaa t n‖:=norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N,if ∃ p ∈ P,p^2 ∣ n then (2:ℝ) else 0:=by
      apply sum_le_sum
      intro n hn
      by_cases he : ∃ p ∈ P,p^2 ∣ n
      · rw [if_pos he,← sub_mul,norm_mul,ZaC,mul_one]
        have hbn:=hFb n (mem_Icc.mp hn).1
        have hbp:=Zgt P F hpF n
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [if_neg he,Zgu P hP F hF1 hFm
          (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hlocal
          (fun p hp hd => he ⟨p,hp,hd⟩),sub_self,norm_zero]
    _ = _:=by
      have he:(Icc 1 N).filter (fun n => ∃ p ∈ P,p^2 ∣ n) =
          ZaG P N:=by
        ext n
        simp only [ZaG,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
lemma Zgw {X c:ℝ} (hX:1 < X) (hc:0 < c)
    (D:Finset ℕ) (hD : ∀ p ∈ D,X^c ≤ (p:ℝ))
    (hprod:(∏ p ∈ D,(p:ℝ)) ≤ X):D.card ≤ ⌈1/c⌉₊:=by
  have hp:(X^c)^D.card ≤ ∏ p ∈ D,(p:ℝ):=by
    calc
      _ = ∏ _p ∈ D,X^c:=by simp
      _ ≤ _:=Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (by linarith) _) hD
  have he:X^(c*(D.card:ℝ)) ≤ X^(1:ℝ):=by
    rw [Real.rpow_one]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith:0 ≤ X)] at hp
    exact hp.trans hprod
  have hh:=(Real.rpow_le_rpow_left_iff hX).mp he
  have hh' : (D.card:ℝ) ≤ 1/c:=(le_div_iff₀ hc).mpr (by nlinarith)
  exact_mod_cast hh'.trans (Nat.le_ceil _)
theorem Zgx : ∃ C:ℝ,0 ≤ C ∧
    ∀ (P:Finset ℕ) (F:ℕ → ℂ) (t y Y:ℝ) (N J K:ℕ),
      0 < N → K ≠ 0 → 2 ≤ y → 1 ≤ Y → Y ≤ N →
      (∀ p ∈ P,p.Prime ∧ y < (p:ℝ) ∧ K < p) →
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k:ℕ,p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) →
      (∀ D ∈ P.powerset,(∏ p ∈ D,(p:ℝ)) ≤ N → D.card ≤ J) →
      ‖Zah F t N‖/(N:ℝ) ≤
        (2/(1+|t|)+9*(1+|t|)*Y/N)*Real.exp (2*∑ p ∈ P,1/(p:ℝ))+
        2^J*((Real.log ((N:ℝ)/Y)+C)/Real.log y)*
          (∑ h ∈ range J,(∑ p ∈ P,1/(p:ℝ))^h)+2/(K:ℝ):=by
  obtain ⟨C,hC,htail⟩:=Zgo
  refine ⟨C,hC,?_⟩
  intro P F t y Y N J K hN hK hy hY hYN hP hF1 hFm hFb hlocal hcard
  have hNp:0 < (N:ℝ):=by exact_mod_cast hN
  have hp : ∀ p ∈ P,p.Prime:=fun p hp => (hP p hp).1
  have hcoef : ∀ p ∈ P,‖F p‖ ≤ 1:=fun p h => hFb p (hp p h).pos
  have hbounded : ∀ D ∈ ZaR P N,D.card ≤ J:=by
    intro D hD
    apply hcard D (mem_filter.mp hD).1
    have hh:((∏ p ∈ D,p:ℕ):ℝ) ≤ N:=by exact_mod_cast (mem_filter.mp hD).2
    simpa only [Nat.cast_prod] using hh
  have hpres:=Zgs P hp F hcoef t N J (by linarith:0 ≤ Y) hbounded
  have he:=Zgv P hp F hF1 hFm hFb t N hlocal
  have hrep:=ZeK P N hK (fun p h => (hP p h).2.2)
  have htailP:=htail P J y Y N hy hY hYN (fun p h => ⟨hp p h,(hP p h).2.1⟩) hcard
  have hm:=norm_le_norm_sub_add (Zah F t N)
    (Zah (primePresence P F) t N)
  have hb : ‖Zah F t N‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)*Real.exp (2*∑ p ∈ P,1/(p:ℝ))+
      (N:ℝ)*2^J*(((Real.log ((N:ℝ)/Y)+C)/Real.log y)*
        ∑ h ∈ range J,(∑ p ∈ P,1/(p:ℝ))^h)+2*((N:ℝ)/K):=by
    have htail':=mul_le_mul_of_nonneg_left htailP
      (show 0 ≤ (N:ℝ)*2^J by positivity)
    linarith
  apply (div_le_div_of_nonneg_right hb hNp.le).trans_eq
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
lemma Zgy : ∀ᶠ x:ℝ in atTop,
    1 < x ∧ 1 ≤ Real.log x ∧
    1 ≤ x/(Real.log x)^10 ∧ x/(Real.log x)^10 ≤ x ∧
    Real.log (x/(x/(Real.log x)^10)) = 10*Real.log (Real.log x):=by
  have hsmall:=(ZaZ 10 (by norm_num:(0:ℝ)<1)).eventually
    (eventually_le_nhds (by norm_num:(0:ℝ)<1))
  filter_upwards [hsmall,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hx1 hl
  have hx0:0 < x:=by linarith
  have hl0:0 < Real.log x:=by linarith
  have hp:(Real.log x)^10 ≤ x:=by
    simp only [Real.rpow_one,Real.rpow_ofNat] at hx
    exact (div_le_one hx0).mp hx
  refine ⟨hx1,hl,(le_div_iff₀ (pow_pos hl0 10)).mpr (by simpa using hp),?_,?_⟩
  · exact div_le_self hx0.le (one_le_pow₀ hl)
  · have he:x/(x/(Real.log x)^10) = (Real.log x)^10:=by field_simp
    rw [he,Real.log_pow]
    norm_num
lemma Zgz {x t:ℝ} (hx:0 < x) (hl:1 ≤ Real.log x)
    (ht : |t| ≤ 4*(Real.log x)^8) :
    (1+|t|)*(x/(Real.log x)^10)/x ≤ 5/(Real.log x)^2:=by
  have hl0:0 < Real.log x:=by linarith
  have h8:1 ≤ (Real.log x)^8:=one_le_pow₀ hl
  have hnum:1+|t| ≤ 5*(Real.log x)^8:=by linarith
  calc
    _ = (1+|t|)/(Real.log x)^10:=by field_simp
    _ ≤ (5*(Real.log x)^8)/(Real.log x)^10:=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _:=by field_simp
lemma ZcK {c:ℝ} (hc:0 < c) (hc1:c ≤ 1) :
    ∀ᶠ x:ℝ in atTop,∀ P:Finset ℕ,
      (∀ p ∈ P,p.Prime ∧ x^c < (p:ℝ) ∧ (p:ℝ) ≤ x) →
      (∑ p ∈ P,1/(p:ℝ)) ≤ -Real.log c+1:=by
  have hh:=(Zbr Zba hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [hh] with x hx P hP
  apply le_trans (b:=∑ p ∈ largePrimeSet x (x^c),1/(p:ℝ))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (hP p hp).2.2,(hP p hp).1⟩,(hP p hp).2.1⟩
  · exact hx
lemma ZgA (c M C:ℝ) (hc:0 < c) (J:ℕ) :
    Tendsto (fun x:ℝ =>
      (2*(Real.log x)^(-(1:ℝ)/16)+45/(Real.log x)^2)*Real.exp (2*M)+
      2^J*((10*Real.log (Real.log x)+C)/(c*Real.log x))*(∑ h ∈ range J,M^h)+
      2/(⌊x^c⌋₊:ℝ)) atTop (𝓝 0):=by
  have hlog:=Real.tendsto_log_atTop
  have hn:Tendsto (fun x:ℝ => x^(-(1/16:ℝ))) atTop (𝓝 0):=
    tendsto_rpow_neg_atTop (by norm_num)
  have hnear:Tendsto (fun x:ℝ => (Real.log x)^(-(1:ℝ)/16)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,neg_div] using hn.comp hlog
  have hpow:Tendsto (fun x:ℝ => (Real.log x)^2) atTop atTop:=
    (tendsto_pow_atTop (by decide:2 ≠ 0)).comp hlog
  have hinv:Tendsto (fun x:ℝ => 45/(Real.log x)^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hpow
  have hloglog:Tendsto (fun x:ℝ => Real.log (Real.log x)/Real.log x) atTop (𝓝 0):=by
    have hh:=(ZaZ 1 (by norm_num:(0:ℝ)<1)).comp hlog
    simpa only [Function.comp_def,Real.rpow_one] using hh
  have hconst:Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hlog
  have hratio:Tendsto (fun x:ℝ => (10*Real.log (Real.log x)+C)/(c*Real.log x))
      atTop (𝓝 0):=by
    have hh:=((hloglog.const_mul 10).add hconst).div_const c
    simpa only [mul_zero,add_zero,zero_div] using hh.congr (fun x => by ring)
  have hfloor:Tendsto (fun x:ℝ => (⌊x^c⌋₊:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hc))
  have hlast:Tendsto (fun x:ℝ => 2/(⌊x^c⌋₊:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop hfloor
  simpa only [mul_zero,add_zero,zero_mul] using
    ((((hnear.const_mul 2).add hinv).mul_const (Real.exp (2*M))).add
      ((hratio.const_mul (2^J)).mul_const (∑ h ∈ range J,M^h))).add hlast
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem ZgB {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,∀ (P:Finset ℕ) (F:ℕ → ℂ),
      (∀ p ∈ P,p.Prime ∧ (N:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ N) →
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k:ℕ,p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) →
      ∀ t:ℝ,(Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖Zah F t N‖/(N:ℝ) ≤ ε:=by
  obtain ⟨C,hC,hbound⟩:=Zgx
  let M:ℝ:=-Real.log c+1
  let J:ℕ:=⌈1/c⌉₊
  have hM:0 ≤ M:=by
    have hh:=Real.log_nonpos hc.le hc1
    dsimp [M]
    linarith
  have hbudget:=((ZgA c M C hc J).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds hε)
  have hscales:=tendsto_natCast_atTop_atTop.eventually Zgy
  have hmass:=tendsto_natCast_atTop_atTop.eventually (ZcK hc hc1)
  have hpower:=(tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbudget,hscales,hmass,hpower.eventually (eventually_ge_atTop 2)]
    with N hbudgetN hs hm hpow
  intro P F hP hF1 hFm hFb hlocal t htlo hthi
  have hN:0 < N:=by exact_mod_cast (show (0:ℝ) < N by linarith [hs.1])
  have hNr:0 < (N:ℝ):=by exact_mod_cast hN
  have hl:0 < Real.log N:=by linarith [hs.2.1]
  let Y:ℝ:=(N:ℝ)/(Real.log N)^10
  let K:ℕ:=⌊(N:ℝ)^c⌋₊
  have hK:K ≠ 0:=by
    have hh:2 ≤ K:=Nat.le_floor hpow
    omega
  have hmass0:0 ≤ ∑ p ∈ P,1/(p:ℝ):=sum_nonneg (fun _ _ => by positivity)
  have hmassM:(∑ p ∈ P,1/(p:ℝ)) ≤ M:=hm P hP
  have hcard : ∀ D ∈ P.powerset,(∏ p ∈ D,(p:ℝ)) ≤ N → D.card ≤ J:=by
    intro D hD hDN
    exact Zgw hs.1 hc D
      (fun p hp => (hP p (mem_powerset.mp hD hp)).2.1.le) hDN
  have hb:=hbound P F t ((N:ℝ)^c) Y N J K hN hK hpow hs.2.2.1 hs.2.2.2.1
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,
      (Nat.floor_lt (Real.rpow_nonneg hNr.le c)).mpr (hP p hp).2.1⟩)
    hF1 hFm hFb hlocal hcard
  have hnear:2/(1+|t|) ≤ 2*(Real.log N)^(-(1:ℝ)/16):=by
    have hp:0 < (Real.log N)^((1:ℝ)/16):=Real.rpow_pos_of_pos hl _
    rw [show -(1:ℝ)/16 = -(1/16:ℝ) by ring,Real.rpow_neg hl.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith [abs_nonneg t])
  have hloss:=Zgz hNr hs.2.1 hthi
  have hfirst:(2/(1+|t|)+9*(1+|t|)*Y/N) ≤
      2*(Real.log N)^(-(1:ℝ)/16)+45/(Real.log N)^2:=by
    have h9:9*(1+|t|)*Y/N ≤ 45/(Real.log N)^2:=by
      calc
        _ = 9*((1+|t|)*((N:ℝ)/(Real.log N)^10)/N):=by dsimp [Y]; ring
        _ ≤ 9*(5/(Real.log N)^2):=mul_le_mul_of_nonneg_left hloss (by norm_num)
        _ = _:=by ring
    exact add_le_add hnear h9
  have hexp:Real.exp (2*∑ p ∈ P,1/(p:ℝ)) ≤ Real.exp (2*M):=
    Real.exp_le_exp.mpr (by linarith)
  have hsum:(∑ h ∈ range J,(∑ p ∈ P,1/(p:ℝ))^h) ≤ ∑ h ∈ range J,M^h:=
    sum_le_sum (fun h _ => pow_le_pow_left₀ hmass0 hmassM h)
  have hratio:(Real.log ((N:ℝ)/Y)+C)/Real.log ((N:ℝ)^c) =
      (10*Real.log (Real.log N)+C)/(c*Real.log N):=by
    rw [Real.log_rpow hNr]
    dsimp [Y]
    rw [hs.2.2.2.2]
  have hratio0:0 ≤ (10*Real.log (Real.log N)+C)/(c*Real.log N):=
    div_nonneg (by have:=Real.log_nonneg hs.2.1; positivity) (mul_pos hc hl).le
  rw [hratio] at hb
  apply hb.trans
  apply le_trans _ hbudgetN
  exact add_le_add
    (add_le_add (mul_le_mul hfirst hexp (Real.exp_pos _).le (by positivity))
      (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) hratio0))) le_rfl
theorem ZgC {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,∀ F:ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → F (p^k) = 1) →
      ∀ t:ℝ,(Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖Zah F t N‖/(N:ℝ) ≤ ε:=by
  classical
  filter_upwards [ZgB hc hc1 hε] with N hN
  intro F hF1 hFm hFb hlocal t htlo hthi
  apply hN (largePrimeSet N ((N:ℝ)^c)) F _ hF1 hFm hFb _ t htlo hthi
  · intro p hp
    obtain ⟨hp,hl⟩:=mem_filter.mp hp
    obtain ⟨hpN,hp⟩:=Nat.mem_primesLE.mp hp
    exact ⟨hp,hl,by exact_mod_cast hpN.trans_eq (Nat.floor_natCast N)⟩
  · intro p k hp hpP hpk
    by_cases hk:k = 0
    · simpa [hk] using hF1
    have hpN:p ≤ N:=(le_self_pow hp.one_le hk).trans hpk
    have hsmall:(p:ℝ) ≤ (N:ℝ)^c:=by
      by_contra h
      apply hpP
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by simpa using hpN,hp⟩,lt_of_not_ge h⟩
    exact hlocal p k hp hsmall hpk
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
lemma ZgD (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {p:ℕ} (hp:p.Prime) (hpP:p ∉ P) (k:ℕ) :
    Zad P (p^k) = 0:=by
  unfold Zad
  apply sum_eq_zero
  intro q hq
  apply if_neg
  intro hd
  have hqp:q ∣ p:=(hP q hq).dvd_of_dvd_pow hd
  have he:q = p:=((Nat.dvd_prime hp).mp hqp).resolve_left (hP q hq).ne_one
  exact hpP (he ▸ hq)
theorem ZgE {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,∀ (F:ℕ → ℂ) (P:Finset ℕ),
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → F (p^k) = 1) →
      (∀ p ∈ P,p.Prime ∧ (N:ℝ)^c < (p:ℝ)) →
      ∀ t:ℝ,(Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N,(F n*Zaa t n)/
        ((Zad P n:ℂ)+1)‖/(N:ℝ) ≤ ε:=by
  filter_upwards [ZgC hc hc1 hε,eventually_ge_atTop 1]
    with N hN hN1
  intro F P hF1 hFm hFb hsmall hP t htlo hthi
  have hNp:0 < (N:ℝ):=by exact_mod_cast (show 0 < N by omega)
  apply (div_le_iff₀ hNp).mpr
  apply Zbx
  intro u hu hu1
  let G:=Zag F P u
  have hG1:G 1 = 1:=by
    simp only [G,Zag,hF1,Zbw P (fun p hp => (hP p hp).1),
      Complex.ofReal_one,mul_one]
  have hGm:Multiplicative G:=hFm.Zag P (fun p hp => (hP p hp).1) u
  have hGb:OneBounded G:=hFb.Zag P hu hu1
  have hGl : ∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → G (p^k) = 1:=by
    intro p k hp hpc hpk
    have hpP:p ∉ P:=fun h => (not_lt_of_ge hpc) (hP p h).2
    simp only [G,Zag,mrtCountMask,
      ZgD P (fun p hp => (hP p hp).1) hp hpP k,
      pow_zero,Complex.ofReal_one,mul_one,hsmall p k hp hpc hpk]
  have hb:=(div_le_iff₀ hNp).mp (hN G hG1 hGm hGb hGl t htlo hthi)
  convert! hb using 1
  congr 1
  unfold Zah
  apply sum_congr rfl
  intro n _
  dsimp [G,Zag]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
lemma ZgF (X:ℝ) :
    Zan (ArithmeticFunction.zeta:ArithmeticFunction ℂ) X 0 = 0:=by
  unfold Zan
  apply sum_eq_zero
  intro p hp
  have hp0:=(mem_filter.mp hp).2.ne_zero
  simp [ArithmeticFunction.zeta_apply,hp0]
theorem ZgG {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (P:Finset ℕ) : ∃ C:ℝ,0 ≤ C ∧
    ∀ᶠ X:ℝ in atTop,∀ f:ArithmeticFunction ℂ,
      (∀ n,‖f n‖ ≤ 1) →
      (∀ p:ℕ,p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = 1) →
      Zan f X 0 ≤ C:=by
  let C:=2*(-Real.log c+1+∑ p ∈ P,1/(p:ℝ))
  have hcLog:Real.log c ≤ 0:=Real.log_nonpos hc.le hc1
  have hC:0 ≤ C:=by
    have hs:0 ≤ ∑ p ∈ P,1/(p:ℝ):=sum_nonneg (fun p _ => by positivity)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  have htail:=(Zbr Zba hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [htail] with X hX
  intro f hf heq
  have hz : ∀ n:ℕ,‖(ArithmeticFunction.zeta:ArithmeticFunction ℂ) n‖ ≤ 1:=by
    intro n
    by_cases hn:n=0 <;> simp [ArithmeticFunction.zeta_apply,hn]
  have hh:=Zcc
    (ArithmeticFunction.zeta:ArithmeticFunction ℂ) f hz hf P X (X^c) 0 (by
      intro p hp hpP hpX
      rw [heq p hp hpP hpX]
      simp [ArithmeticFunction.zeta_apply,hp.ne_zero])
  rw [ZgF] at hh
  dsimp [C]
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset PublishedInputs
open scoped ComplexConjugate
lemma ZcL (f:ArithmeticFunction ℂ) (N:ℕ) (t:ℝ) :
    TwoPointCorrelations.Zae f (TwoPointCorrelations.Zab t) N =
      Zan f N t:=by
  have hS:TwoPointCorrelations.primesUpTo N = (Icc 2 N).filter Nat.Prime:=by
    ext p
    simp only [TwoPointCorrelations.primesUpTo,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨hp,hprime⟩
      exact ⟨⟨hprime.two_le,by omega⟩,hprime⟩
    · rintro ⟨⟨_,hp⟩,hprime⟩
      exact ⟨by omega,hprime⟩
  unfold TwoPointCorrelations.Zae Zan
  rw [hS,Nat.floor_natCast]
  apply sum_congr rfl
  intro p _
  unfold TwoPointCorrelations.Zab
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  rw [neg_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology ComplexConjugate
lemma ZcM (t:ℝ) (n:ℕ) :
    Zaa t n = conj (Zab t n):=by
  simp only [Zaa,Zab,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]
theorem ZgH {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    {ε:ℝ} (hε:0 < ε) : ∃ T:ℝ,0 < T ∧
    ∀ᶠ N:ℕ in atTop,∀ (f:ArithmeticFunction ℂ) (P:Finset ℕ),
      f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ p ∈ P,p.Prime ∧ (N:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ N) →
      ∀ t:ℝ,T ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N,(f n*Zaa t n)/
        ((Zad P n:ℂ)+1)‖/(N:ℝ) ≤ ε:=by
  obtain ⟨C,hC,hnear⟩:=Zgd
  obtain ⟨D,hD,hzero⟩:=ZgG hc hc1 ∅
  let M:ℝ:=-Real.log c+1
  let T:ℝ:=max 1 (4/ε)
  have hT:0 < T:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1) (le_max_left _ _)
  refine ⟨T,hT,?_⟩
  have hn:Tendsto (fun N:ℕ => (Real.log N)^(-(1:ℝ)/16)) atTop (𝓝 0):=by
    have hh:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/16)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,neg_div] using hh
  have herror : ∀ᶠ N:ℕ in atTop,C*(Real.log N)^(-(1:ℝ)/16) ≤ ε/2:=
    (hn.const_mul C).eventually (eventually_le_nhds (by simpa using (show 0<ε/2 by positivity)))
  have hloglog:=(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hnear,ZgE hc hc1 hε,herror,
    tendsto_natCast_atTop_atTop.eventually hzero,
    tendsto_natCast_atTop_atTop.eventually (ZcK hc hc1),
    hloglog.eventually (eventually_ge_atTop (8*(D+M))),eventually_ge_atTop 1]
    with N hnearN hmiddleN herrorN hzeroN hmassN hlogN hN1
  intro f P hf hfb hsmall hP t htlo hthi
  have hNp:0 < (N:ℝ):=by exact_mod_cast (show 0< N by omega)
  have hFm:Multiplicative (f:ℕ → ℂ):=fun x y _ _ hxy => hf.2 hxy
  have hFb:OneBounded (f:ℕ → ℂ):=fun n _ => hfb n
  by_cases ht : |t| ≤ (Real.log N)^((1:ℝ)/16)
  · have hpow:(N:ℝ)^c ≤ N:=by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1:(1:ℝ)≤ N) hc1
    have hdist:Zae f (Zab 0) N ≤ D:=by
      rw [ZcL]
      apply hzeroN f hfb
      intro p hp _ hpc
      simpa only [pow_one] using hsmall p 1 hp hpc (by rw [pow_one]; exact_mod_cast hpc.trans hpow)
    have hmass:(∑ p ∈ P,1/(p:ℝ)) ≤ M:=hmassN P hP
    change 8*(D+M) ≤ Real.log (Real.log (N:ℝ)) at hlogN
    have hd:Zae f (Zab 0) N +
        (∑ p ∈ P,1/(p:ℝ)) ≤ Real.log (Real.log N)/8:=by linarith
    have hh:=hnearN f hf.1 hFm hFb ∅ P (by simp) (fun p hp => (hP p hp).1)
      (by simp) hd t ht
    have he:Zaf f ∅ = (f:ℕ → ℂ):=by
      funext n
      simp [Zaf,mrtPrimeMask,mrtPrimeAvoids]
    rw [he] at hh
    simp_rw [← ZcM] at hh
    apply (div_le_iff₀ hNp).mpr
    apply hh.trans
    have hmain:2/(1+|t|) ≤ ε/2:=by
      apply (div_le_iff₀ (by positivity:0<1+|t|)).mpr
      have hlow:4/ε ≤ |t|:=(le_max_right _ _).trans htlo
      have hm:=(div_le_iff₀ hε).mp hlow
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) hNp.le
  · exact hmiddleN f P hf.1 hFm hFb hsmall (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
      t (le_of_not_ge ht) hthi
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
lemma ZgI (P:Finset ℕ) (N n:ℕ)
    (hn:0 < n) (hnN:n ≤ N) :
    Zad (P.filter (fun p => p ≤ N)) n =
      Zad P n:=by
  unfold Zad
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hd:p ∣ n
  · simp [hd,Nat.le_of_dvd hn hd |>.trans hnN]
  · simp [hd]
theorem ZgJ {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    {ε:ℝ} (hε:0 < ε) : ∃ T:ℝ,0 < T ∧
    ∀ᶠ N:ℕ in atTop,∀ (f:ArithmeticFunction ℂ) (P:Finset ℕ),
      f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ p ∈ P,p.Prime ∧ (N:ℝ)^c < (p:ℝ)) →
      ∀ t:ℝ,T ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N,(f n*Zaa t n)/
        ((Zad P n:ℂ)+1)‖/(N:ℝ) ≤ ε:=by
  obtain ⟨T,hT,hprefix⟩:=ZgH hc hc1 hε
  refine ⟨T,hT,?_⟩
  filter_upwards [hprefix] with N hN
  intro f P hf hfb hlocal hP t htlo hthi
  have hh:=hN f (P.filter (fun p => p ≤ N)) hf hfb hlocal
    (fun p hp => ⟨(hP p (mem_filter.mp hp).1).1,
      (hP p (mem_filter.mp hp).1).2,by exact_mod_cast (mem_filter.mp hp).2⟩) t htlo hthi
  convert! hh using 1
  congr 2
  apply sum_congr rfl
  intro n hn
  rw [ZgI P N n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
lemma ZgK {d:ℕ} (hd:0 < d) :
    ∀ᶠ N:ℕ in atTop,1 ≤ N/d ∧
      3*(Real.log (N:ℝ))^8 ≤ 4*(Real.log (N/d:ℕ))^8:=by
  have hdiv:=Nat.tendsto_div_const_atTop hd.ne'
  have hlog:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hdiv)
  filter_upwards [hdiv.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (31*Real.log (2*d:ℝ)))] with N hk hlogk
  refine ⟨hk,?_⟩
  change 31*Real.log (2*d:ℝ) ≤ Real.log (N/d:ℕ) at hlogk
  have hN1:1 ≤ N:=hk.trans (Nat.div_le_self N d)
  have hkr:0 < (N/d:ℕ):=by omega
  have hNr:0 < (N:ℝ):=by exact_mod_cast (show 0< N by omega)
  have hdR:0 < (d:ℝ):=by exact_mod_cast hd
  have hbound:(N:ℝ) ≤ (2*d:ℝ)*(N/d:ℕ):=by
    have he:=Nat.div_add_mod N d
    have hm:=Nat.mod_lt N hd
    have hs:N ≤ 2*d*(N/d):=by nlinarith
    exact_mod_cast hs
  have hlogN:Real.log (N:ℝ) ≤ (32/31:ℝ)*Real.log (N/d:ℕ):=by
    have hh:=Real.log_le_log hNr hbound
    rw [Real.log_mul (by positivity:(2*d:ℝ)≠0) (by exact_mod_cast hkr.ne')] at hh
    linarith
  have hnlog:0 ≤ Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hklog:0 ≤ Real.log (N/d:ℕ):=Real.log_nonneg (by exact_mod_cast hk)
  have hp:=pow_le_pow_left₀ hnlog hlogN 8
  rw [mul_pow] at hp
  have hnum:3*(32/31:ℝ)^8 ≤ 4:=by norm_num
  have hm:=mul_le_mul_of_nonneg_right hnum (pow_nonneg hklog 8)
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
lemma ZgL (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {d:ℕ} (hd : ∀ p ∈ P,¬p ∣ d) (n:ℕ) :
    Zad P (d*n) = Zad P n:=by
  unfold Zad
  apply sum_congr rfl
  intro p hp
  simp only [(hP p hp).dvd_mul,hd p hp,false_or]
theorem ZgM (E P:Finset ℕ)
    (hE : ∀ p ∈ E,p.Prime) (hP : ∀ p ∈ P,p.Prime)
    (hdis:Disjoint E P) (w:ℕ → ℝ) (F:ℕ → ℂ)
    (hF : ∀ D ∈ E.powerset,∀ n:ℕ,0 < n →
      F ((∏ p ∈ D,p)*n) = F n) (t:ℝ) (N:ℕ) :
    (∑ n ∈ Icc 1 N,(F n*(Zal E w n:ℂ)*Zaa t n)/
      ((Zad P n:ℂ)+1)) =
    ∑ D ∈ E.powerset,((∏ p ∈ D,(w p-1):ℝ):ℂ)*
      Zaa t (∏ p ∈ D,(p:ℝ))*
      ∑ n ∈ Icc 1 (N/(∏ p ∈ D,p)),
        (F n*Zaa t n)/((Zad P n:ℂ)+1):=by
  have he n (hn:n ∈ Icc 1 N):(Zal E w n:ℂ) =
      ∑ D ∈ E.powerset,if (∏ p ∈ D,p) ∣ n then
        ((∏ p ∈ D,(w p-1):ℝ):ℂ) else 0:=by
    rw [ZdN hE w (by have:=(mem_Icc.mp hn).1; omega)]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul]
    apply sum_congr rfl
    intro D _
    split_ifs <;> simp
  trans ∑ n ∈ Icc 1 N,
    (F n*(∑ D ∈ E.powerset,if (∏ p ∈ D,p) ∣ n then
      ((∏ p ∈ D,(w p-1):ℝ):ℂ) else 0)*Zaa t n)/
        ((Zad P n:ℂ)+1)
  · apply sum_congr rfl
    intro n hn
    rw [he n hn]
  simp only [mul_sum,sum_mul,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  let d:=∏ p ∈ D,p
  have hd:0 < d:=prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)
  have hnot : ∀ p ∈ P,¬p ∣ d:=by
    intro p hp hpd
    obtain ⟨q,hq,hpq⟩:=((hP p hp).prime.dvd_finsetProd_iff id).mp hpd
    have heq:p=q:=((Nat.dvd_prime (hE q (mem_powerset.mp hD hq))).mp hpq).resolve_left
      (hP p hp).ne_one
    exact (disjoint_left.mp hdis (mem_powerset.mp hD hq) (heq ▸ hp))
  have hs:(∑ n ∈ Icc 1 N,
      F n*(if d ∣ n then ((∏ p ∈ D,(w p-1):ℝ):ℂ) else 0)*Zaa t n /
        ((Zad P n:ℂ)+1)) =
      ∑ n ∈ Icc 1 N,if d ∣ n then
        ((∏ p ∈ D,(w p-1):ℝ):ℂ)*
          (F n*Zaa t n/((Zad P n:ℂ)+1)) else 0:=by
    apply sum_congr rfl
    intro n _
    split_ifs <;> ring
  rw [hs,ZcJ hd]
  apply sum_congr rfl
  intro n hn
  have hn0:0 < n:=(mem_Icc.mp hn).1
  rw [hF D hD n hn0,ZgL P hP hnot,
    Nat.cast_mul,Zbk t _ _ (by exact_mod_cast hd)
      (by exact_mod_cast hn0),Nat.cast_prod]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
theorem ZgN {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) {ε:ℝ} (hε:0 < ε) :
    ∃ T:ℝ,0 < T ∧ ∀ᶠ N:ℕ in atTop,
      ∀ f:ArithmeticFunction ℂ,f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ D ∈ E.powerset,∀ n:ℕ,0 < n → f ((∏ p ∈ D,p)*n) = f n) →
      ∀ P:Finset ℕ,(∀ p ∈ P,p.Prime ∧ (N:ℝ)^c < (p:ℝ)) → Disjoint E P →
      ∀ w:ℕ → ℝ,(∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ t:ℝ,T ≤ |t| → |t| ≤ 3*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N,(f n*(Zal E w n:ℂ)*Zaa t n)/
        ((Zad P n:ℂ)+1)‖/(N:ℝ) ≤ ε:=by
  let C:ℝ:=E.powerset.card
  have hC:0 < C:=by dsimp [C]; exact_mod_cast (card_pos.mpr ⟨∅,empty_mem_powerset E⟩)
  let δ:=ε/C
  have hδ:0 < δ:=div_pos hε hC
  obtain ⟨T,hT,hprefix⟩:=ZgJ hc hc1 hδ
  refine ⟨T,hT,?_⟩
  have hlocals : ∀ D ∈ E.powerset,∀ᶠ N:ℕ in atTop,
      (1 ≤ N/(∏ p ∈ D,p) ∧ 3*(Real.log N)^8 ≤ 4*(Real.log (N/(∏ p ∈ D,p):ℕ))^8) ∧
      ∀ (f:ArithmeticFunction ℂ) (P:Finset ℕ),
      f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (N/(∏ p ∈ D,p):ℕ)^c →
        p^k ≤ N/(∏ p ∈ D,p) → f (p^k) = 1) →
      (∀ p ∈ P,p.Prime ∧ (N/(∏ p ∈ D,p):ℕ)^c < (p:ℝ)) →
      ∀ t:ℝ,T ≤ |t| → |t| ≤ 4*(Real.log (N/(∏ p ∈ D,p):ℕ))^8 →
        ‖∑ n ∈ Icc 1 (N/(∏ p ∈ D,p)),(f n*Zaa t n)/
          ((Zad P n:ℂ)+1)‖/(N/(∏ p ∈ D,p):ℕ) ≤ δ:=by
    intro D hD
    have hd:0 < ∏ p ∈ D,p:=prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)
    exact (ZgK hd).and
      ((Nat.tendsto_div_const_atTop hd.ne').eventually hprefix)
  filter_upwards [(eventually_all_finset E.powerset).mpr hlocals,eventually_ge_atTop 1]
    with N hN hN1
  intro f hf hfb hsmall hinv P hP hdis w hw t htlo hthi
  have hNr:0 < (N:ℝ):=by exact_mod_cast (show 0 < N by omega)
  rw [ZgM E P hE (fun p hp => (hP p hp).1)
    hdis w f hinv]
  apply (div_le_iff₀ hNr).mpr
  calc
    _ ≤ ∑ D ∈ E.powerset,‖((∏ p ∈ D,(w p-1):ℝ):ℂ)*
        Zaa t (∏ p ∈ D,(p:ℝ))*
        ∑ n ∈ Icc 1 (N/(∏ p ∈ D,p)),(f n*Zaa t n)/
          ((Zad P n:ℂ)+1)‖:=norm_sum_le _ _
    _ ≤ ∑ _D ∈ E.powerset,δ*(N:ℝ):=by
      apply sum_le_sum
      intro D hD
      let k:=N/(∏ p ∈ D,p)
      obtain ⟨⟨hk1,hkt⟩,hk⟩:=hN D hD
      have hkN:k ≤ N:=Nat.div_le_self _ _
      have hkr:0 < (k:ℝ):=by exact_mod_cast (show 0 < k by omega)
      have hkc:(k:ℝ)^c ≤ (N:ℝ)^c:=
        Real.rpow_le_rpow hkr.le (by exact_mod_cast hkN) hc.le
      have hb:=hk f P hf hfb
        (fun p j hp hpc hpj => hsmall p j hp (hpc.trans hkc) (hpj.trans hkN))
        (fun p hp => ⟨(hP p hp).1,hkc.trans_lt (hP p hp).2⟩) t htlo (hthi.trans hkt)
      have hb' : ‖∑ n ∈ Icc 1 k,(f n*Zaa t n)/
          ((Zad P n:ℂ)+1)‖ ≤ δ*(N:ℝ):=
        ((div_le_iff₀ hkr).mp hb).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) hδ.le)
      have hwD : ‖((∏ p ∈ D,(w p-1):ℝ):ℂ)‖ ≤ 1:=by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_prod]
        apply prod_le_one (fun _ _ => abs_nonneg _)
        intro p hp
        have hwP:=hw p (mem_powerset.mp hD hp)
        apply abs_le.mpr
        constructor <;> linarith
      rw [norm_mul,norm_mul,ZaC,mul_one]
      exact (mul_le_mul_of_nonneg_right hwD (norm_nonneg _)).trans (by simpa using hb')
    _ = ε*(N:ℝ):=by
      simp only [sum_const,nsmul_eq_mul]
      change C*(ε/C*N)=ε*N
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped Classical
noncomputable def Zau (f:ArithmeticFunction ℂ)
    (E:Finset ℕ) (w:ℕ → ℝ):ArithmeticFunction ℂ:=
  ⟨fun n => f n*(Zal E w n:ℂ),by simp⟩
lemma ZgO (f:ArithmeticFunction ℂ)
    (hf:f.IsMultiplicative) {E:Finset ℕ} (hE : ∀ p ∈ E,p.Prime) (w:ℕ → ℝ) :
    (Zau f E w).IsMultiplicative:=by
  have hw:=ZdM hE w
  refine ⟨?_,?_⟩
  · change f 1*(Zal E w 1:ℂ)=1
    rw [hf.1,hw.1]
    simp
  · intro m n hcop
    change f (m*n)*(Zal E w (m*n):ℂ)=
      (f m*(Zal E w m:ℂ))*(f n*(Zal E w n:ℂ))
    rw [hf.2 hcop,hw.2 hcop,Complex.ofReal_mul]
    ring
lemma ZgP (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {E:Finset ℕ} {w:ℕ → ℝ}
    (hw : ∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) (n:ℕ) :
    ‖Zau f E w n‖ ≤ 1:=by
  change ‖f n*(Zal E w n:ℂ)‖ ≤ 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Zbu hw n).1]
  exact (mul_le_mul (hf n) (Zbu hw n).2
    (Zbu hw n).1 zero_le_one).trans_eq (mul_one 1)
lemma ZgQ {E:Finset ℕ} (hE : ∀ p ∈ E,p.Prime)
    (w:ℕ → ℝ) {p:ℕ} (hp:p.Prime) (hpE:p ∉ E) :
    Zal E w p = 1:=by
  simp only [Zal,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
  apply prod_eq_one
  intro q hq
  apply if_neg
  intro hd
  have he:q=p:=((Nat.dvd_prime hp).mp hd).resolve_left (hE q hq).ne_one
  exact hpE (he ▸ hq)
lemma ZgR {f:ArithmeticFunction ℂ}
    {E:Finset ℕ} (hE : ∀ p ∈ E,p.Prime) (w:ℕ → ℝ)
    {p:ℕ} (hp:p.Prime) (hpE:p ∉ E) :
    Zau f E w p = f p:=by
  change f p*(Zal E w p:ℂ)=f p
  rw [ZgQ hE w hp hpE]
  simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
lemma ZbH (a b:ℤ):Ioc a b = Icc (a+1) b:=by
  ext n
  simp only [mem_Ioc,mem_Icc]
  omega
theorem ZgS [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ U₀:ℝ,0 < A ∧ 0 < δ ∧ 1 ≤ U₀ ∧
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (σ t:ℝ) (N:ℤ) (K:ℕ),
        U₀ ≤ (N:ℝ) → 1 ≤ σ →
        ((2:ℝ)^K*(N:ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (N:ℝ)^B →
        ‖∑ n ∈ Ioc N ((2:ℤ)^K*N),χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          ((q:ℝ)*A)*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)):=by
  obtain ⟨A,δ,hA,hδ,hh⟩:=Zfa B hB
  obtain ⟨U₀,hU₀⟩:=eventually_atTop.mp hh
  refine ⟨A,δ,max 1 U₀,hA,hδ,le_max_left _ _,?_⟩
  intro q _ χ σ t N K hN hσ hlo hhi
  have hN1:(1:ℝ) ≤ N:=(le_max_left _ _).trans hN
  have hN0:0 < N:=by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  apply Zfb _ hN0 (by positivity) hδ
  intro j hj
  have hNj:(N:ℝ) ≤ (2:ℝ)^j*(N:ℝ):=by
    nlinarith [one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2) (n:=j)]
  have hUj:U₀ ≤ (2:ℝ)^j*(N:ℝ):=((le_max_right _ _).trans hN).trans hNj
  have hpow:(2:ℝ)^j*(N:ℝ) ≤ (2:ℝ)^K*(N:ℝ):=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj.le) (by linarith)
  rw [ZbH]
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
open Complex Finset LargePrimeGaps
lemma ZcN {s:ℂ} (hs:1 < s.re) :
    regularSeries (Zaq (fun _ => 1)) 1 s =
      riemannZeta s - 1/(s - 1):=by
  rw [ZeA
    (Zcw (by intro n; simp)) (by norm_num:(0:ℝ) ≤ 1)
    (fun t ht => ZaQ ht.le) hs,
    LSeries_positiveCoefficients]
  change LSeries (1:ℕ → ℂ) s - 1/(s - 1) = _
  rw [LSeries_one_eq_riemannZeta hs]
lemma ZgT {s:ℂ} (hs:1 < s.re) (hs2:s.re ≤ 2)
    {N:ℕ} (hN:1 ≤ N) (htlo:1 ≤ |s.im|) (hthi : |s.im| ≤ N) :
    ‖riemannZeta s - ∑ n ∈ Icc 1 N,(n:ℂ)^(-s)‖ ≤ 5:=by
  have hs0:0 < s.re:=by linarith
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hN0:(0:ℝ) < N:=by linarith
  have hsne:s - 1 ≠ 0:=by
    intro he
    have hr:=congrArg Complex.re he
    simp only [sub_re,one_re,zero_re] at hr
    linarith
  let A:=Zai (Zaq (fun _ => 1)) 1
  have he:=Zcu (Zcv (fun _ => 1))
    (D:=1) (by norm_num) (fun t ht => ZaQ ht.le) hN hs0
  rw [ZcN hs] at he
  have hp:(∑ n ∈ Icc 1 N,Zaq (fun _ => 1) n*(n:ℂ)^(-s)) =
      ∑ n ∈ Icc 1 N,(n:ℂ)^(-s):=by
    apply sum_congr rfl
    intro n hn
    have hn0:n ≠ 0:=by have:=(mem_Icc.mp hn).1; omega
    simp [Zaq,hn0]
  rw [hp,one_mul] at he
  have hi:(1/(s - 1):ℂ) - (∫ t in (1:ℝ)..N,(t:ℂ)^(-s)) =
      (N:ℂ)^(1-s)/(s-1):=by
    have hc:=Zct hNR s
    simp only [Complex.ofReal_natCast] at hc
    apply (eq_div_iff hsne).mpr
    calc
      _ = 1+(1-s)*(∫ t in (1:ℝ)..N,(t:ℂ)^(-s)):=by field_simp; ring
      _ = _:=by rw [←hc]; ring
  have herr:riemannZeta s - ∑ n ∈ Icc 1 N,(n:ℂ)^(-s) =
      -(A N*(N:ℂ)^(-s))+s*Zas A N s+(N:ℂ)^(1-s)/(s-1):=by
    dsimp [A]
    rw [←hi]
    linear_combination he
  have hpow:(N:ℝ)^(-s.re) ≤ (N:ℝ)⁻¹:=by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hNR
      (show -s.re ≤ -1 by linarith)
  have htail : ‖Zas A N s‖ ≤ (N:ℝ)⁻¹:=by
    have hh:=Zcr hN0 (by norm_num:(0:ℝ) ≤ 1)
      (Zbg _ (1:ℂ))
      (fun t (ht:(N:ℝ) < t) => ZaQ (hNR.trans ht.le)) hs0
    apply hh.trans
    simp only [one_mul]
    exact (div_le_self (by positivity) hs.le).trans hpow
  have hc : ‖A N*(N:ℂ)^(-s)‖ ≤ (N:ℝ)⁻¹:=by
    rw [norm_mul,show (N:ℂ) = ((N:ℝ):ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0,neg_re]
    exact (mul_le_of_le_one_left (by positivity) (ZaQ hNR)).trans hpow
  have hnorm : ‖s‖ ≤ 2+(N:ℝ):=by
    have hh:=Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at hh
    linarith
  have hpole : ‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 1:=by
    rw [norm_div,show (N:ℂ) = ((N:ℝ):ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0]
    apply (div_le_one (norm_pos_iff.mpr hsne)).mpr
    have hnum:(N:ℝ)^((1-s).re) ≤ 1:=
      Real.rpow_le_one_of_one_le_of_nonpos hNR (by simp only [sub_re,one_re]; linarith)
    have him : |s.im| ≤ ‖s - 1‖:=by simpa using Complex.abs_im_le_norm (s-1)
    linarith
  rw [herr]
  calc
    _ ≤ (‖A N*(N:ℂ)^(-s)‖ + ‖s‖ * ‖Zas A N s‖) +
        ‖(N:ℂ)^(1-s)/(s-1)‖:=by
      simpa only [norm_neg,norm_mul] using
        (norm_add_le (-(A N*(N:ℂ)^(-s))+s*Zas A N s)
          ((N:ℂ)^(1-s)/(s-1))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (N:ℝ)⁻¹+(2+(N:ℝ))*(N:ℝ)⁻¹+1:=
      add_le_add (add_le_add hc (mul_le_mul hnorm htail (norm_nonneg _) (by positivity))) hpole
    _ ≤ 5:=by
      have hNi:(N:ℝ)*(N:ℝ)⁻¹ = 1:=mul_inv_cancel₀ hN0.ne'
      have hile:(N:ℝ)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hNR
      nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem ZgU {B:ℝ} (hB:2 ≤ B) (U₀:ℝ) :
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
open Complex Filter Finset
open scoped Topology
theorem ZcO [hGiven:Fact LocalBounds] {B:ℝ} (hB:2 ≤ B) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,∀ t σ:ℝ,
      |t| = T → 1 < σ → σ ≤ 2 →
      ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖ ≤ (1/B)*Real.log T+C:=by
  obtain ⟨A,δ,U₀,hA,hδ,hU₀,hmid⟩:=ZgS B (by linarith)
  have hden:0 < 1-(2:ℝ)^(-δ):=sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let C:ℝ:=1+Real.log 2+5+A/(1-(2:ℝ)^(-δ))
  have hC:0 < C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  let χ:DirichletCharacter ℂ 1:=1
  filter_upwards [ZgU hB U₀,eventually_ge_atTop (1:ℝ)] with T hscale hT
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
  have htail₀:=ZgT (s:=(σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ) (by simpa only [hsre] using hσ2) hM
    (by simpa only [hsim,ht] using hT)
    (by simpa only [hsim,ht,hMR] using hcover)
  have hχn (n:ZMod 1):χ n = 1:=by
    rw [show n = 1 from Subsingleton.elim _ _]; exact map_one χ
  have htail : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I) -
      ∑ n ∈ Icc 1 M,χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ 5:=by
    simpa only [hχn,one_mul] using htail₀
  have hmiddle:=hmid 1 χ σ t (N:ℤ) K (by exact_mod_cast hNU) hσ.le
    (by simpa only [Int.cast_natCast,hfreq] using hlo)
    (by simpa only [Int.cast_natCast,hfreq] using hhi)
  have hpow:(N:ℝ)^(-δ) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hN) (by linarith)
  have hmiddle' : ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ),
      χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ A/(1-(2:ℝ)^(-δ)):=by
    rw [hMI]
    have hm : ‖∑ n ∈ Ioc (N:ℤ) ((2:ℤ)^K*(N:ℤ)),
        χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ A*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)):=by
      simpa only [Nat.cast_one,Int.cast_natCast,one_mul] using hmiddle
    exact hm.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow) hden.le)
  let f:ℤ → ℂ:=fun n => χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))
  have hsplit:(∑ n ∈ Icc 1 N,χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))+
      (∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n) =
      ∑ n ∈ Icc 1 M,χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)):=by
    have hh:=Zcy f (a:=0) (b:=N) (c:=M)
      (by exact_mod_cast (Nat.zero_le N)) (by exact_mod_cast hNM)
    rw [ZbH 0,ZbH 0] at hh
    simp only [zero_add] at hh
    have heN:=Zcz f 1 N
    have heM:=Zcz f 1 M
    simp only [Nat.cast_one] at heN heM
    rw [←heN,←heM] at hh
    simpa [f] using hh
  have hhead:=Zfc χ ((σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ.le) N
  have hfull:=norm_add_le
    (riemannZeta ((σ:ℂ)+(t:ℂ)*I)-∑ n ∈ Icc 1 M,χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Icc 1 M,χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
  rw [sub_add_cancel] at hfull
  have htail' : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I) -
      ((∑ n ∈ Icc 1 N,χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) +
      ∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n)‖ ≤ 5:=by
    rw [hsplit]
    exact htail
  rw [←hsplit] at hfull
  have hsum:=norm_add_le
    (∑ n ∈ Icc 1 N,χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n)
  change ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ),f n‖ ≤ _ at hmiddle'
  dsimp only [C]
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
lemma ZgV {A:ℝ} (hA:0 ≤ A) :
    ∃ K:ℝ,0 < K ∧ ∀ X:ℝ,Real.exp 1 ≤ X → ∀ t:ℝ,
      1 ≤ |t| → |t| ≤ (Real.log X)^A →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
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
  obtain ⟨K,hK,hbound⟩:=LargePrimeGaps.ZeF hε hε1
  refine ⟨(K+1)*(10:ℝ)^(2*ε),by positivity,?_⟩
  intro X hX t htlo ht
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
  have hs1:1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re:=by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,
      mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hreg:=hbound (LargePrimeGaps.Zaq (fun _ => 1)) 1 1
    (LargePrimeGaps.Zcv _)
    (LargePrimeGaps.Zcw (by intro n; simp))
    (by simp) (by norm_num) (fun u hu => LargePrimeGaps.ZaQ hu)
    (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I) hs
  have hpole : ‖(1:ℂ)/((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1)‖ ≤ 1:=by
    rw [norm_div,norm_one]
    have hh:=Complex.abs_im_le_norm ((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1)
    have hn:1 ≤ ‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1‖:=
      htlo.trans (by simpa using hh)
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hn)).mpr hn
  have hpower:1 ≤ (2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε):=
    Real.one_le_rpow (by nlinarith [norm_nonneg (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)])
      (by positivity)
  have hzeta : ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
      (K+1)*(2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε):=by
    have he:=ZcN hs1
    have htri:=norm_add_le
      (LargePrimeGaps.regularSeries (LargePrimeGaps.Zaq (fun _ => 1)) 1
        (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I))
      (1/((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1))
    rw [he,sub_add_cancel] at htri
    norm_num only [one_add_one_eq_two] at hreg
    rw [he] at hreg
    nlinarith
  calc
    _ ≤ (K+1)*(2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε):=hzeta
    _ ≤ (K+1)*((10:ℝ)*(Real.log X)^A)^(2*ε):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      linarith
    _ = ((K+1)*(10:ℝ)^(2*ε))*(Real.log X)^(A*(2*ε)):=by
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
theorem ZgW [hGiven:Fact LocalBounds] {η:ℝ} (hη:0 < η) :
    ∀ᶠ X:ℝ in atTop,∀ t:ℝ,1 ≤ |t| → |t| ≤ 2*X →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X:=by
  let B:ℝ:=2+4/η
  have hB:2 ≤ B:=by dsimp [B]; linarith [div_pos (show (0:ℝ) < 4 by norm_num) hη]
  have hB0:0 < B:=by linarith
  have hBcoef:1/B ≤ η/4:=by
    apply (div_le_iff₀ hB0).mpr
    have he:(η/4)*B = η/2+1:=by dsimp [B]; field_simp; ring
    rw [he]
    linarith
  obtain ⟨C,hC,hlarge⟩:=ZcO hB
  obtain ⟨T₀,hT₀⟩:=eventually_atTop.mp hlarge
  obtain ⟨K,hK,hsmall⟩:=ZgV (show (0:ℝ) ≤ 1 by norm_num)
  have hlog:=Real.tendsto_log_atTop
  have hpower:=(tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp hlog
  filter_upwards [eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2:ℝ),hlog.eventually_ge_atTop T₀,
    hlog.eventually_ge_atTop (2*C/η),hpower.eventually_ge_atTop (K/η)]
    with X hX hX2 hXT hXC hXK
  intro t htlo ht
  have hlog1:1 ≤ Real.log X:=by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog0:0 < Real.log X:=by linarith
  have hσ1:1 < 1+1/Real.log X:=by linarith [one_div_pos.mpr hlog0]
  have hσ2:1+1/Real.log X ≤ 2:=by
    have hh:=(div_le_one hlog0).mpr hlog1
    linarith
  by_cases htlog : |t| ≤ Real.log X
  · have hb:=hsmall X hX t htlo (by simpa using htlog)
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
    have hlt₀:=Real.log_le_log ht0 ht
    have hlt:Real.log |t| ≤ 2*Real.log X:=by
      rw [Real.log_mul (by norm_num:(2:ℝ) ≠ 0) (by linarith:X ≠ 0)] at hlt₀
      have hlog2:=Real.log_le_log (by norm_num:(0:ℝ) < 2) hX2
      linarith
    calc
      _ ≤ (1/B)*Real.log |t|+C:=hb
      _ ≤ (1/B)*(2*Real.log X)+C:=add_le_add (mul_le_mul_of_nonneg_left hlt (by positivity:0 ≤ 1/B)) le_rfl
      _ ≤ (η/4)*(2*Real.log X)+(η/2)*Real.log X:=
        add_le_add (mul_le_mul_of_nonneg_right hBcoef (by positivity)) hCbound
      _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem ZgX {v:ℂ} {r:ℝ} (hr:r < 1) (hv : ‖v‖ ≤ r) :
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
noncomputable def Zap {q:ℕ} (χ:DirichletCharacter ℂ q)
    (s:ℂ) (p:Nat.Primes):ℂ:=χ (p.val:ZMod q)*(p.val:ℂ)^(-s)
theorem ZcP {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (p:Nat.Primes) :
    ‖Zap χ s p‖ ≤ ‖(p.val:ℂ)^(-s)‖:=by
  rw [Zap,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def ZaW {q:ℕ} (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  ∑' p:Nat.Primes,-Complex.log (1-Zap χ s p)
theorem ZgY {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re) :
    Summable (fun p:Nat.Primes => -Complex.log (1-Zap χ s p)):=by
  convert! (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1
theorem ZgZ {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re):Complex.exp (ZaW χ s) = χ.LFunction s:=by
  rw [χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_eulerProduct_exp_log hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
noncomputable def ZaD {q:ℕ}
    (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  ∑' p:Nat.Primes,Zap χ s p
noncomputable def ZaM:ℝ:=
  ∑' p:Nat.Primes,2*(p.val:ℝ)^(-2:ℝ)
theorem ZbI {q:ℕ}
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    Summable (fun p:Nat.Primes => Zap χ s p):=by
  apply Summable.of_norm
  convert! (summable_dirichletSummand χ hs).subtype Nat.Prime using 1
theorem Zha {q:ℕ}
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    ‖ZaW χ s - ZaD χ s‖ ≤
      ZaM:=by
  have hsum:Summable (fun p:Nat.Primes => 2*(p.val:ℝ)^(-2:ℝ)):=
    ((Real.summable_nat_rpow.mpr (by norm_num:(-2:ℝ) < -1)).subtype Nat.Prime).mul_left 2
  have hpoint (p:Nat.Primes) :
      ‖-Complex.log (1-Zap χ s p)-Zap χ s p‖ ≤
        2*(p.val:ℝ)^(-2:ℝ):=by
    have hhalf : ‖Zap χ s p‖ ≤ 1/2:=
      (ZcP χ p).trans (Complex.norm_prime_cpow_le_one_half p hs)
    have hnorm : ‖Zap χ s p‖ ≤ (p.val:ℝ)^(-1:ℝ):=by
      calc
        _ ≤ ‖(p.val:ℂ)^(-s)‖:=ZcP χ p
        _ = (p.val:ℝ)^(-s.re):=by
          rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
        _ ≤ _:=Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast p.property.one_le) (by linarith)
    have hlog:=ZgX (by norm_num:(1/2:ℝ) < 1)
      (show ‖-Zap χ s p‖ ≤ 1/2 by simpa using hhalf)
    have he : -Complex.log (1-Zap χ s p)-Zap χ s p =
        -(Complex.log (1+(-Zap χ s p))-(-Zap χ s p)):=by
      simp only [sub_eq_add_neg]; ring
    rw [he,norm_neg]
    calc
      _ ≤ ‖Zap χ s p‖^2/(1-(1/2:ℝ)):=by simpa using hlog
      _ ≤ ((p.val:ℝ)^(-1:ℝ))^2/(1-(1/2:ℝ)):=by gcongr
      _ = 2*(p.val:ℝ)^(-2:ℝ):=by
        rw [←Real.rpow_mul_natCast (by positivity)]
        norm_num
        ring
  rw [ZaW,ZaD,
    ←Summable.tsum_sub (ZgY χ hs)
      (ZbI χ hs)]
  have herror:=hsum.of_norm_bounded hpoint
  exact (norm_tsum_le_tsum_norm herror.norm).trans
    (herror.norm.tsum_le_tsum hpoint hsum)
theorem Zhb {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    (ZaW χ s).re = Real.log ‖χ.LFunction s‖:=by
  rw [←ZgZ χ hs,Complex.norm_exp,Real.log_exp]
theorem ZcQ {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    |(ZaD χ s).re - Real.log ‖χ.LFunction s‖| ≤
      ZaM:=by
  rw [←Zhb χ hs,abs_sub_comm]
  exact (Complex.abs_re_le_norm (ZaW χ s-ZaD χ s)).trans
    (Zha χ hs)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset
open scoped BigOperators
theorem Zhc {ι:Type*} (S:Finset ι) (a b v:ι → ℝ)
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
noncomputable def ZaH {q:ℕ} (χ:DirichletCharacter ℂ q)
    (t:ℝ) (p:Nat.Primes):ℂ:=
  χ (p.val:ZMod q)*Complex.exp (-((t*Real.log p.val:ℝ):ℂ)*Complex.I)
theorem Zhd {q:ℕ} (χ:DirichletCharacter ℂ q)
    (t:ℝ) (p:Nat.Primes) : ‖ZaH χ t p‖ ≤ 1:=by
  rw [ZaH,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_im,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_sub,neg_zero,Real.exp_zero,mul_one]
  exact χ.norm_le_one (p.val:ZMod q)
theorem ZcR {q:ℕ} (χ:DirichletCharacter ℂ q)
    (σ t:ℝ) (p:Nat.Primes) :
    Zap χ ((σ:ℂ)+(t:ℂ)*I) p =
      ZaH χ t p*((p.val:ℝ)^(-σ):ℝ):=by
  have hp:(0:ℝ) < p.val:=by exact_mod_cast p.property.pos
  have hpC:(p.val:ℂ) ≠ 0:=by exact_mod_cast p.property.ne_zero
  rw [Zap,Complex.cpow_def_of_ne_zero hpC]
  rw [show (p.val:ℂ) = ((p.val:ℝ):ℂ) by simp,
    ←Complex.ofReal_log hp.le]
  have he:(Real.log (p.val:ℝ):ℂ)*(-((σ:ℂ)+(t:ℂ)*I)) =
      -((t*Real.log p.val:ℝ):ℂ)*I+((Real.log p.val*(-σ):ℝ):ℂ):=by
    push_cast; ring
  rw [he,Complex.exp_add,←Complex.ofReal_exp,←Real.rpow_def_of_pos hp]
  simp only [ZaH]
  ring
noncomputable def primeCutoff (X:ℝ):Finset Nat.Primes:=
  (Icc 2 ⌊X⌋₊).subtype Nat.Prime
theorem ZbJ (f:ℕ → ℝ) (X:ℝ) :
    (∑ p ∈ primeCutoff X,f p.val) = ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,f p:=by
  exact sum_subtype_eq_sum_filter f
theorem Zhe {q:ℕ} (χ:DirichletCharacter ℂ q)
    (X t:ℝ) :
    PublishedInputs.Zan (ZaA χ) X t =
      ∑ p ∈ primeCutoff X,(1-(ZaH χ t p).re)/(p.val:ℝ):=by
  unfold PublishedInputs.Zan
  rw [←ZbJ]
  apply sum_congr rfl
  intro p _
  rw [Zbt χ p.property]
  rfl
theorem Zhf {q:ℕ} (χ:DirichletCharacter ℂ q)
    (X t:ℝ) {σ:ℝ} (hσ:1 < σ) :
    2*(∑ p ∈ primeCutoff X,(p.val:ℝ)^(-σ)) -
      (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) -
      (ZaD χ ((σ:ℂ)+(t:ℂ)*I)).re ≤
      PublishedInputs.Zan (ZaA χ) X t:=by
  have hs:1 < ((σ:ℂ)+(t:ℂ)*I).re:=by simpa using hσ
  have hb:Summable (fun p:Nat.Primes => (p.val:ℝ)^(-σ)):=
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime
  have hlin:(∑' p:Nat.Primes,(ZaH χ t p).re*(p.val:ℝ)^(-σ)) =
      (ZaD χ ((σ:ℂ)+(t:ℂ)*I)).re:=by
    rw [ZaD,Complex.re_tsum (ZbI χ hs)]
    apply tsum_congr
    intro p
    rw [ZcR,Complex.mul_re]
    simp
  rw [Zhe]
  simp_rw [div_eq_mul_inv]
  rw [←hlin]
  apply Zhc (primeCutoff X)
    (fun p => (p.val:ℝ)⁻¹) (fun p => (p.val:ℝ)^(-σ))
    (fun p => (ZaH χ t p).re) hb
    (fun _ => by positivity)
    (fun p => (Complex.abs_re_le_norm _).trans (Zhd χ t p))
  intro p _
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.property.one_le) (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zhg {p δ:ℝ} (hp:1 ≤ p) (_hδ:0 ≤ δ) :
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
lemma Zhh {X:ℝ} (hX:1 ≤ X) :
    (∑ p ∈ primeCutoff X,Real.log p.val/(p.val:ℝ)) ≤
      Real.log X+(Real.log 4+4):=by
  rw [ZbJ (fun p:ℕ => Real.log (p:ℝ)/(p:ℝ)),Zbs,
    Erdos970.Mertens.Zbm]
  linarith [Erdos970.Mertens.E₁p.le hX]
lemma Zhi {X δ:ℝ} (hX:1 ≤ X) (hδ:0 ≤ δ) :
    (∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X,(p.val:ℝ)^(-(1+δ))) ≤
      δ*(Real.log X+(Real.log 4+4)):=by
  calc
    _ = ∑ p ∈ primeCutoff X,((p.val:ℝ)⁻¹-(p.val:ℝ)^(-(1+δ))):=by
      rw [sum_sub_distrib]
    _ ≤ ∑ p ∈ primeCutoff X,δ*(Real.log p.val/(p.val:ℝ)):=by
      apply sum_le_sum
      intro p _
      exact Zhg (by exact_mod_cast p.property.one_le) hδ
    _ = δ*∑ p ∈ primeCutoff X,Real.log p.val/(p.val:ℝ):=by rw [mul_sum]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Zhh hX) hδ
lemma Zhj {X:ℝ} (hX:2 ≤ X) :
    (∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X,(p.val:ℝ)^(-(1+1/Real.log X))) ≤
      1+(Real.log 4+4)/Real.log 2:=by
  have hlog:0 < Real.log X:=Real.log_pos (by linarith)
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hC:0 ≤ Real.log 4+4:=by positivity
  calc
    _ ≤ (1/Real.log X)*(Real.log X+(Real.log 4+4)):=
      Zhi (by linarith) (by positivity)
    _ = 1+(Real.log 4+4)/Real.log X:=by field_simp
    _ ≤ _:=add_le_add_right (div_le_div_of_nonneg_left hC hlog2
      (Real.log_le_log (by norm_num) hX)) _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def ZaE (s:ℂ):ℂ:=
  if s = 1 then 1 else (s-1)*riemannZeta s
@[simp] theorem Zhk:ZaE 1 = 1:=by simp [ZaE]
theorem ZbK {s:ℂ} (hs:s ≠ 1):ZaE s = (s-1)*riemannZeta s:=by
  simp only [ZaE,hs,ite_false]
theorem Zhl:ContinuousAt ZaE 1:=by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,Zhk]
  apply riemannZeta_residue_one.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (ZbK hs).symm
theorem ZcS {s:ℂ} (hs:s ≠ 1) :
    DifferentiableAt ℂ ZaE s:=by
  have heq:ZaE =ᶠ[𝓝 s] (fun t => (t-1)*riemannZeta t):=by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact ZbK ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq heq
theorem Zhm:AnalyticAt ℂ ZaE 1:=by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ Zhl
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ZcS hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
theorem Zhn:Differentiable ℂ ZaE:=by
  intro s
  by_cases hs:s = 1
  · subst s
    exact Zhm.differentiableAt
  · exact ZcS hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set Complex
theorem Zho : ∃ C:ℝ,0 < C ∧
    ∀ s:ℂ,‖s‖ ≤ 6 → s ≠ 1 → ‖riemannZeta s‖ ≤ C/‖s-1‖:=by
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:ℂ) 6).exists_bound_of_continuousOn
    Zhn.continuous.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun s hs hs1 => ?_⟩
  have hbound:=hC s (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs)
  rw [ZbK hs1,norm_mul] at hbound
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
lemma Zhp {σ:ℝ} (hσ:1 < σ) :
    (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) ≤
      Real.log ‖riemannZeta (σ:ℂ)‖+ZaM:=by
  let χ:DirichletCharacter ℂ 1:=1
  have hs:1 < (σ:ℂ).re:=hσ
  have hlin:(ZaD χ (σ:ℂ)).re =
      ∑' p:Nat.Primes,(p.val:ℝ)^(-σ):=by
    rw [ZaD,Complex.re_tsum (ZbI χ hs)]
    apply tsum_congr
    intro p
    have hp:=ZcR χ σ 0 p
    have hpone:(p.val:ZMod 1) = 1:=Subsingleton.elim _ _
    simpa [ZaH,χ,hpone] using congrArg Complex.re hp
  have h:=(abs_le.mp (ZcQ χ hs)).2
  rw [hlin] at h
  simpa using (show (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) ≤
    Real.log ‖χ.LFunction (σ:ℂ)‖+ZaM by linarith)
lemma Zhq : ∃ C:ℝ,∀ X:ℝ,Real.exp 1 ≤ X →
    (∑' p:Nat.Primes,(p.val:ℝ)^(-(1+1/Real.log X))) ≤
      Real.log (Real.log X)+C:=by
  obtain ⟨K,hK,hbound⟩:=Zho
  refine ⟨Real.log K+ZaM,?_⟩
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
  have h:=Zhp hσ
  dsimp [σ] at h hlogbound
  linarith
lemma Zhr : ∃ C:ℝ,∀ X:ℝ,2 ≤ X →
    Real.log (Real.log X)-C ≤ ∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹:=by
  obtain ⟨C,hC⟩:=Erdos970.Mertens.ZbY
  refine ⟨C,?_⟩
  intro X hX
  have h:=(abs_le.mp (hC X hX)).1
  rw [ZbJ (fun p:ℕ => (p:ℝ)⁻¹),Zbs]
  simp only [one_div] at h
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
theorem Zhs : ∃ C:ℝ,
    ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
      (X:ℝ),max 2 (Real.exp 1) ≤ X → ∀ t:ℝ,
      Real.log (Real.log X) -
        Real.log ‖χ.LFunction ((1+1/Real.log X:ℝ)+(t:ℂ)*I)‖ - C ≤
        PublishedInputs.Zan (ZaA χ) X t:=by
  obtain ⟨K,hK⟩:=Zhq
  obtain ⟨M,hM⟩:=Zhr
  let E:ℝ:=1+(Real.log 4+4)/Real.log 2
  refine ⟨2*M+2*E+K+ZaM,?_⟩
  intro q _ χ X hX t
  have hX2:2 ≤ X:=(le_max_left _ _).trans hX
  have hXe:Real.exp 1 ≤ X:=(le_max_right _ _).trans hX
  have hlog:0 < Real.log X:=Real.log_pos (by linarith)
  have hs:1 < 1+1/Real.log X:=by linarith [one_div_pos.mpr hlog]
  have hdist:=Zhf χ X t hs
  have hmass:=hM X hX2
  have hdamp:=Zhj hX2
  have htotal:=hK X hXe
  have hsC:1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re:=by simpa using hs
  have hlinear:=(abs_le.mp (ZcQ χ hsC)).2
  dsimp [E]
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset PublishedInputs
open scoped Topology
lemma ZcT (X t:ℝ) :
    Zan (ZaA (1:DirichletCharacter ℂ 1)) X t =
      ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - Real.cos (t*Real.log (p:ℝ)))/(p:ℝ):=by
  unfold Zan
  apply sum_congr rfl
  intro p hp
  rw [Zbt _ (mem_filter.mp hp).2]
  have hc:(1:DirichletCharacter ℂ 1) (p:ZMod 1) = 1:=by
    rw [show (p:ZMod 1) = 1 from Subsingleton.elim _ _]; exact map_one _
  simp only [hc,one_mul,Complex.exp_re,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,
    neg_zero,add_zero,Real.exp_zero,Real.cos_neg]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
theorem Zht [hGiven:Fact LocalBounds] (A:ℝ) (hA:1 ≤ A) {η:ℝ} (hη:0 < η) :
    ∀ᶠ X:ℝ in atTop,∀ t:ℝ,1 ≤ |t| → |t| ≤ X^A →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X:=by
  let B:ℝ:=2+2*A/η
  have hA0:0 < A:=by linarith
  have hB:2 ≤ B:=by dsimp [B]; linarith [div_pos (mul_pos (by norm_num:(0:ℝ)<2) hA0) hη]
  have hB0:0 < B:=by linarith
  have hcoef:1/B ≤ η/(2*A):=by
    apply (div_le_iff₀ hB0).mpr
    have he:(η/(2*A))*B = η/A+1:=by dsimp [B]; field_simp
    rw [he]
    linarith [div_pos hη hA0]
  obtain ⟨C,hC,hlarge⟩:=ZcO hB
  obtain ⟨T₀,hT₀⟩:=eventually_atTop.mp hlarge
  filter_upwards [ZgW hη,eventually_ge_atTop (max T₀ (Real.exp 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C/η))]
    with X hbase hX hXC
  intro t htlo ht
  by_cases hsmall : |t| ≤ 2*X
  · exact hbase t htlo hsmall
  have hXe:Real.exp 1 ≤ X:=(le_max_right _ _).trans hX
  have hXT:T₀ ≤ X:=(le_max_left _ _).trans hX
  have hX0:0 < X:=(Real.exp_pos 1).trans_le hXe
  have hlog1:1 ≤ Real.log X:=by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog0:0 < Real.log X:=by linarith
  have ht0:0 < |t|:=by linarith
  have hσ1:1 < 1+1/Real.log X:=by linarith [one_div_pos.mpr hlog0]
  have hσ2:1+1/Real.log X ≤ 2:=by
    have:=(div_le_one hlog0).mpr hlog1
    linarith
  have hb:=hT₀ |t| (by linarith) t (1+1/Real.log X) rfl hσ1 hσ2
  have hCbound:C ≤ (η/2)*Real.log X:=by
    have hh:=(div_le_iff₀ hη).mp hXC
    nlinarith
  have hlt:Real.log |t| ≤ A*Real.log X:=by
    have hh:=Real.log_le_log ht0 ht
    rwa [Real.log_rpow hX0] at hh
  calc
    _ ≤ (1/B)*Real.log |t|+C:=hb
    _ ≤ (1/B)*(A*Real.log X)+C:=
      add_le_add (mul_le_mul_of_nonneg_left hlt (by positivity)) le_rfl
    _ ≤ (η/(2*A))*(A*Real.log X)+(η/2)*Real.log X:=
      add_le_add (mul_le_mul_of_nonneg_right hcoef (by positivity)) hCbound
    _ = _:=by field_simp; ring
theorem Zhu [hGiven:Fact LocalBounds] (A:ℝ) (hA:1 ≤ A) (R:ℝ) :
    ∀ᶠ X:ℝ in atTop,∀ t:ℝ,1 ≤ |t| → |t| ≤ X^A →
      R ≤ ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1-Real.cos (t*Real.log (p:ℝ)))/(p:ℝ):=by
  obtain ⟨C,hC⟩:=Zhs
  let η:=Real.exp (-(R+C+1))
  filter_upwards [Zht A hA (Real.exp_pos (-(R+C+1))),
    eventually_ge_atTop (max 2 (Real.exp 1))] with X hbound hX
  intro t htlo ht
  have hXe:Real.exp 1 ≤ X:=(le_max_right _ _).trans hX
  have hlog1:1 ≤ Real.log X:=by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog:0 < Real.log X:=by linarith
  have hs:1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re:=by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn:0 < ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖:=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
  have hl:=Real.log_le_log hn (hbound t htlo ht)
  rw [Real.log_mul (Real.exp_pos _).ne' hlog.ne',Real.log_exp] at hl
  have hd:=hC 1 (1:DirichletCharacter ℂ 1) X hX t
  rw [DirichletCharacter.LFunction_modOne_eq,ZcT] at hd
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem Zhv [hGiven:Fact LocalBounds] {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (P:Finset ℕ) (A:ℝ) (hA:1 ≤ A) (R:ℝ) :
    ∀ᶠ X:ℝ in atTop,∀ f:ArithmeticFunction ℂ,
      (∀ n,‖f n‖ ≤ 1) →
      (∀ p:ℕ,p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = 1) →
      ∀ t:ℝ,1 ≤ |t| → |t| ≤ X^A → R ≤ Zan f X t:=by
  let M:ℝ:=-Real.log c+1+∑ p ∈ P,1/(p:ℝ)
  have htail:=(Zbr Zba hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [Zhu A hA (R+2*M),htail]
    with X hX htailX
  intro f hf heq t htlo ht
  let g:=ZaA (1:DirichletCharacter ℂ 1)
  have hg : ∀ n,‖g n‖ ≤ 1:=ZdJ _
  have hgp (p:ℕ) (hp:p.Prime):g p = 1:=by
    dsimp [g]
    rw [Zbt _ hp,
      show (p:ZMod 1) = 1 from Subsingleton.elim _ _]
    exact map_one _
  have hh:=Zcc f g hf hg P X (X^c) t (by
    intro p hp hpP hpX
    rw [heq p hp hpP hpX,hgp p hp])
  have hd:=hX t htlo ht
  rw [← ZcT] at hd
  change R+2*M ≤ Zan g X t at hd
  dsimp only [M] at hd
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations PublishedInputs
open scoped Topology
theorem Zhw [hGiven:Fact LocalBounds] {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (E:Finset ℕ) {ε:ℝ} (hε:0 < ε) :
    ∃ K:ℕ,2 ≤ K ∧ ∀ (N:ℕ) (a:ℝ),1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f:ArithmeticFunction ℂ,f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p:ℕ,p.Prime → p ∉ E → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c → f p = 1) →
      ∀ Q P:Finset ℕ,(∀ p ∈ Q,p.Prime) → (∀ p ∈ P,p.Prime) →
      ∀ t:ℝ,2*(Real.log (⌊(2*N:ℝ)/a⌋₊:ℝ))^8 ≤ |t| →
        |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
        ‖Zay P (Zaf f Q) N a t‖ ≤ ε:=by
  obtain ⟨C,D,X₀,hC,_,hbound⟩:=Zfi
  have hMsmall : ∀ᶠ M:ℝ in atTop,C*distanceError M < ε/2:=(ZdI.const_mul C).eventually
    (eventually_lt_nhds (by simpa using (show 0 < ε/2 by positivity)))
  obtain ⟨M,hM,hMsmall⟩:=((eventually_ge_atTop (0:ℝ)).and hMsmall).exists
  have hlog:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr:Tendsto (fun n:ℕ => C*(Real.log (Real.log (n:ℝ))/Real.log n))
      atTop (𝓝 0):=by
    have hh:=(ZaZ 1 (by norm_num:(0:ℝ)<1)).comp hlog
    simpa only [Function.comp_def,Real.rpow_one,mul_zero] using hh.const_mul C
  have hheight : ∀ᶠ n:ℕ in atTop,(Real.log n)^8 ≤ (n:ℝ):=by
    have hh:=((ZaZ 8 (by norm_num:(0:ℝ)<1)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds (by norm_num:(0:ℝ)<1))
    filter_upwards [hh,eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_def,Real.rpow_one,Real.rpow_ofNat] at hn
    exact (div_le_one (by exact_mod_cast (show 0< n by omega))).mp hn
  have hevent:=(tendsto_natCast_atTop_atTop.eventually
    (Zhv hc hc1 E 3 (by norm_num) (2*M+D))).and
    ((herr.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))).and
    ((hlog.eventually (eventually_ge_atTop 1)).and hheight))
  obtain ⟨K₀,hK₀⟩:=eventually_atTop.mp hevent
  let K:=max K₀ (max ⌈X₀⌉₊ 3)
  refine ⟨K,by dsimp [K]; omega,?_⟩
  intro N a ha hm f hf hfb heq Q P hQ hP t htlo hthi
  let m:=⌊(N:ℝ)/a⌋₊
  let n:=⌊(2*N:ℝ)/a⌋₊
  have hm3:3 ≤ m:=(le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have ha0:0 < a:=by linarith
  have hm2:(2:ℝ) ≤ m:=by exact_mod_cast (show 2 ≤ m by omega)
  have hx:2 ≤ (N:ℝ)/a:=hm2.trans (Nat.floor_le (by positivity))
  obtain ⟨_,hmn,_⟩:=Zbf N ha0 hx
  change m ≤ n at hmn
  have hnK:K₀ ≤ n:=(le_max_left _ _).trans (hm.trans hmn)
  obtain ⟨hdis,herrn,hlogn,hheightn⟩:=hK₀ n hnK
  have hn3:(3:ℝ) ≤ n:=by exact_mod_cast hm3.trans hmn
  have hmX:X₀ ≤ (m:ℝ):=(Nat.le_ceil X₀).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hdist : ∀ v:ℝ,|v-t| ≤ (Real.log (n:ℝ))^8 →
      2*M+D ≤ Zae f (Zab v) n:=by
    intro v hv
    have hl8:1 ≤ (Real.log (n:ℝ))^8:=one_le_pow₀ hlogn
    have htri : |t| ≤ |v-t|+|v|:=by
      calc
        _ = |(t-v)+v|:=by congr 1; ring
        _ ≤ |t-v|+|v|:=abs_add_le _ _
        _ = _:=by rw [abs_sub_comm]
    have hvlo:1 ≤ |v|:=by dsimp [n] at hv hl8; linarith
    have hvhi : |v| ≤ (n:ℝ)^(3:ℝ):=by
      have htri' : |v| ≤ |v-t|+|t|:=by
        calc
          _ = |(v-t)+t|:=by congr 1; ring
          _ ≤ _:=abs_add_le _ _
      rw [Real.rpow_ofNat]
      change |t| ≤ (n:ℝ)^2 at hthi
      nlinarith
    rw [ZcL]
    exact hdis f hfb heq v hvlo hvhi
  have hb:=hbound N a ha hmX f hf.1
    (fun x y _ _ hxy => hf.2 hxy) (fun n _ => hfb n) Q P hQ hP t M hM hdist
  apply hb.trans
  dsimp only [distanceError] at hMsmall
  change C*(Real.log (Real.log (n:ℝ))/Real.log n) < ε/2 at herrn
  change _ ≤ C*((M+1)*Real.exp (-M)+Real.log (Real.log (n:ℝ))/Real.log n) at hb
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem Zhx {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) {ε:ℝ} (hε:0 < ε) : ∃ T:ℝ,∃ K:ℕ,0 < T ∧ 2 ≤ K ∧
    ∀ (N:ℕ) (a:ℝ),1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f:ArithmeticFunction ℂ,f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c →
        p^k ≤ ⌊(2*N:ℝ)/a⌋₊ → f (p^k) = 1) →
      (∀ D ∈ E.powerset,∀ n:ℕ,0 < n → f ((∏ p ∈ D,p)*n) = f n) →
      ∀ P:Finset ℕ,
      (∀ p ∈ P,p.Prime ∧ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧
        (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) → Disjoint E P →
      ∀ w:ℕ → ℝ,(∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ t:ℝ,T ≤ |t| → |t| ≤ 3*(Real.log (⌊(N:ℝ)/a⌋₊:ℝ))^8 →
        ‖Zay P (Zau f E w) N a t‖ ≤ ε:=by
  obtain ⟨T,hT,hprefix⟩:=ZgN hc hc1 E hE (show 0<ε/5 by positivity)
  obtain ⟨K,hK⟩:=eventually_atTop.mp hprefix
  refine ⟨T,max K 2,hT,le_max_right _ _,?_⟩
  intro N a ha hm f hf hfb hsmall hinv P hP hdis w hw t htlo hthi
  let m:=⌊(N:ℝ)/a⌋₊
  let n:=⌊(2*N:ℝ)/a⌋₊
  have hm2:2 ≤ m:=(le_max_right _ _).trans hm
  have hmr:0 < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hm2r:(2:ℝ) ≤ m:=by exact_mod_cast hm2
  have hx:2 ≤ (N:ℝ)/a:=hm2r.trans (Nat.floor_le (by positivity))
  have hb:=Zcp P (Zau f E w) N ha hx t (A:=ε/5) (by positivity) (by
    intro k hk
    change k ∈ Icc m n at hk
    obtain ⟨hmk,hkn⟩:=mem_Icc.mp hk
    have hkr:0 < (k:ℝ):=by exact_mod_cast (show 0 < k by omega)
    have hkN:K ≤ k:=(le_max_left _ _).trans (hm.trans hmk)
    have hknr:(k:ℝ) ≤ n:=by exact_mod_cast hkn
    have hsmallk : ∀ p j:ℕ,p.Prime → (p:ℝ) ≤ (k:ℝ)^c → p^j ≤ k → f (p^j) = 1:=by
      intro p j hp hpc hpj
      exact hsmall p j hp (hpc.trans (Real.rpow_le_rpow hkr.le hknr hc.le)) (hpj.trans hkn)
    have hPk : ∀ p ∈ P,p.Prime ∧ (k:ℝ)^c < (p:ℝ):=by
      intro p hp
      refine ⟨(hP p hp).1,?_⟩
      · exact (Real.rpow_le_rpow hkr.le hknr hc.le).trans_lt (hP p hp).2.1
    have hlogm:0 ≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hlogk:Real.log (m:ℝ) ≤ Real.log (k:ℝ):=
      Real.log_le_log hmr (by exact_mod_cast hmk)
    have htk : |t| ≤ 3*(Real.log (k:ℝ))^8:=hthi.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogm hlogk 8) (by norm_num))
    have hh:=(div_le_iff₀ hkr).mp (hK k hkN f hf hfb hsmallk hinv P hPk hdis w hw t htlo htk)
    simpa only [ZcM,Zau,ArithmeticFunction.coe_mk] using hh)
  exact hb.trans_eq (by ring)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
lemma Zhy : ∃ K:ℕ,2 ≤ K ∧
    ∀ m:ℕ,K ≤ m → ∀ n:ℕ,m ≤ n → n ≤ 3*m →
      2*(Real.log (n:ℝ))^8 ≤ 3*(Real.log (m:ℝ))^8:=by
  have hh:=(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (31*Real.log 3))
  obtain ⟨K,hK⟩:=eventually_atTop.mp hh
  refine ⟨max K 2,le_max_right _ _,?_⟩
  intro m hm n hmn hn
  have hm2:2 ≤ m:=(le_max_right _ _).trans hm
  have hmr:0 < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hnr:0 < (n:ℝ):=hmr.trans_le (by exact_mod_cast hmn)
  have hlogm:0 ≤ Real.log (m:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hlm:=hK m ((le_max_left _ _).trans hm)
  change 31*Real.log 3 ≤ Real.log (m:ℝ) at hlm
  have hln:Real.log (n:ℝ) ≤ (32/31:ℝ)*Real.log m:=by
    have hs:(n:ℝ) ≤ 3*(m:ℝ):=by exact_mod_cast hn
    have hb:=Real.log_le_log hnr hs
    rw [Real.log_mul (by norm_num:(3:ℝ)≠0) hmr.ne'] at hb
    linarith
  have hlogn:0 ≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hp:=pow_le_pow_left₀ hlogn hln 8
  rw [mul_pow] at hp
  have he:2*(32/31:ℝ)^8 ≤ 3:=by norm_num
  nlinarith [pow_nonneg hlogm 8]
theorem Zhz [hGiven:Fact LocalBounds] {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) {ε:ℝ} (hε:0 < ε) : ∃ T:ℝ,∃ K:ℕ,0 < T ∧ 2 ≤ K ∧
    ∀ (N:ℕ) (a:ℝ),1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f:ArithmeticFunction ℂ,f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p k:ℕ,p.Prime → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c →
        p^k ≤ ⌊(2*N:ℝ)/a⌋₊ → f (p^k) = 1) →
      (∀ D ∈ E.powerset,∀ n:ℕ,0 < n → f ((∏ p ∈ D,p)*n) = f n) →
      ∀ P:Finset ℕ,
      (∀ p ∈ P,p.Prime ∧ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧
        (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) → Disjoint E P →
      ∀ w:ℕ → ℝ,(∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ t:ℝ,T ≤ |t| → |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
        ‖Zay P (Zau f E w) N a t‖ ≤ ε:=by
  obtain ⟨T,K₁,hT,hK₁,hsmall⟩:=Zhx hc hc1 E hE hε
  obtain ⟨K₂,_,hlarge⟩:=Zhw hc hc1 E hε
  obtain ⟨K₃,_,hoverlap⟩:=Zhy
  refine ⟨T,max K₁ (max K₂ K₃),hT,hK₁.trans (le_max_left _ _),?_⟩
  intro N a ha hm f hf hfb hlocal hinv P hP hdis w hw t htlo hthi
  let m:=⌊(N:ℝ)/a⌋₊
  let n:=⌊(2*N:ℝ)/a⌋₊
  have hm₁:K₁ ≤ m:=(le_max_left _ _).trans hm
  have hm₂:K₂ ≤ m:=(le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm₃:K₃ ≤ m:=(le_max_right _ _).trans ((le_max_right _ _).trans hm)
  by_cases ht : |t| ≤ 3*(Real.log (m:ℝ))^8
  · exact hsmall N a ha hm₁ f hf hfb hlocal hinv P hP hdis w hw t htlo ht
  have hm2:2 ≤ m:=hK₁.trans hm₁
  have hm2r:(2:ℝ) ≤ m:=by exact_mod_cast hm2
  have hx:2 ≤ (N:ℝ)/a:=hm2r.trans (Nat.floor_le (by positivity))
  obtain ⟨_,hmn,hnm⟩:=Zbf N (by linarith:0 < a) hx
  change m ≤ n at hmn
  change n ≤ 3*m at hnm
  have ho:=hoverlap m hm₃ n hmn hnm
  have hlo:2*(Real.log (n:ℝ))^8 ≤ |t|:=ho.trans (le_of_not_ge ht)
  have heq : ∀ p:ℕ,p.Prime → p ∉ E → (p:ℝ) ≤ (n:ℝ)^c → Zau f E w p = 1:=by
    intro p hp hpE hpc
    rw [ZgR hE w hp hpE]
    have hn1:(1:ℝ) ≤ n:=by exact_mod_cast (show 1 ≤ n by omega)
    have hpn:(p:ℝ) ≤ n:=hpc.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hc1)
    have hpcast:p ≤ n:=by exact_mod_cast hpn
    have hpow:p^1 ≤ ⌊(2*N:ℝ)/a⌋₊:=by
      simpa only [pow_one] using hpcast
    have hh:=hlocal p 1 hp (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hpc)
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hpow)
    simpa only [pow_one] using hh
  have hb:=hlarge N a ha hm₂ (Zau f E w)
    (ZgO f hf hE w)
    (ZgP f hfb hw) heq ∅ P (by simp) (fun p hp => (hP p hp).1) t hlo hthi
  have he:Zaf (Zau f E w) ∅ =
      (Zau f E w:ℕ → ℂ):=by
    funext n
    simp [Zaf,mrtPrimeMask,mrtPrimeAvoids]
  rwa [he] at hb
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
lemma ZcU {J:ℕ} (hJ:0 < J) {x:ℝ} (hx:1 ≤ x)
    (i:Fin (J-1)) {p:ℕ} (hp:p ∈ primeBin x J (i.val+1)) :
    p.Prime ∧ x^((1:ℝ)/J) < (p:ℝ):=by
  have hh:=(ZdL (by linarith:0 ≤ x) J (i.val+1) p).mp hp
  refine ⟨hh.1,lt_of_le_of_lt ?_ hh.2.1⟩
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hJr:(0:ℝ) ≤ J:=by exact_mod_cast hJ.le
  apply div_le_div_of_nonneg_right _ hJr
  push_cast
  linarith [show (0:ℝ) ≤ i.val by positivity]
lemma ZhA {J:ℕ} (hJ:0 < J) {x:ℝ} (hx:1 ≤ x)
    (ζ:Fin (J-1) → ℂ) {p:ℕ} (hp:p.Prime)
    (hpx:(p:ℝ) ≤ x^((1:ℝ)/J)) (k:ℕ) :
    binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ (p^k) = 1:=by
  apply Zca _ _ (pow_ne_zero _ hp.ne_zero)
  intro i q hq hqp
  obtain ⟨hqprime,hqx⟩:=ZcU hJ hx i hq
  have heq:q=p:=((Nat.dvd_prime hp).mp (hqprime.dvd_of_dvd_pow hqp)).resolve_left hqprime.ne_one
  subst q
  linarith
lemma ZhB {J:ℕ} (hJ:0 < J) {x:ℝ} (hx:1 ≤ x)
    (ζ:Fin (J-1) → ℂ) (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime)
    (hEx : ∀ p ∈ E,(p:ℝ) ≤ x^((1:ℝ)/J)) :
    ∀ D ∈ E.powerset,∀ n:ℕ,0 < n →
      binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ ((∏ p ∈ D,p)*n) =
      binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n:=by
  intro D hD n _
  apply ZdF _ _
    (ne_of_gt (prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)))
  intro i q hq hqd
  obtain ⟨hqprime,hqx⟩:=ZcU hJ hx i hq
  obtain ⟨p,hp,hqp⟩:=(hqprime.prime.dvd_finsetProd_iff id).mp hqd
  have heq:q=p:=((Nat.dvd_prime (hE p (mem_powerset.mp hD hp))).mp hqp).resolve_left hqprime.ne_one
  have hpx:=hEx p (mem_powerset.mp hD hp)
  subst q
  linarith
theorem ZhC [hGiven:Fact LocalBounds] {J:ℕ} (hJ:0 < J) {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) {ε:ℝ} (hε:0 < ε) :
    ∃ T:ℝ,∃ K:ℕ,0 < T ∧ 2 ≤ K ∧
    ∀ (N:ℕ) (a x:ℝ),1 ≤ a → 1 ≤ x → K ≤ ⌊(N:ℝ)/a⌋₊ →
      (⌊(2*N:ℝ)/a⌋₊:ℝ)^c ≤ x^((1:ℝ)/J) →
      (∀ p ∈ E,(p:ℝ) ≤ x^((1:ℝ)/J)) →
      ∀ (ζ:Fin (J-1) → ℂ),(∀ i,‖ζ i‖ ≤ 1) →
      ∀ P:Finset ℕ,(∀ p ∈ P,p.Prime ∧
        (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) →
      Disjoint E P → ∀ w:ℕ → ℝ,(∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ t:ℝ,T ≤ |t| → |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
      ‖Zay P
        (Zau
          (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E w) N a t‖ ≤ ε:=by
  obtain ⟨T,K,hT,hK,hbound⟩:=Zhz hc hc1 E hE hε
  refine ⟨T,K,hT,hK,?_⟩
  intro N a x ha hx hm hcut hEx ζ hζ P hP hdis w hw t htlo hthi
  apply hbound N a ha hm _ (ZdE _ _)
    (ZeL _ ζ hζ) ?_
    (ZhB hJ hx ζ E hE hEx) P hP hdis w hw t htlo hthi
  intro p k hp hpc _
  exact ZhA hJ hx ζ hp (hpc.trans hcut) k
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem ZhD [hGiven:Fact LocalBounds] {J:ℕ} (hJ:0 < J)
    (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) {A H α β:ℝ}
    (hA:0 < A) (hH:2 ≤ H) (hα:0 < α) (hαβ:α ≤ β)
    (hαJ:α ≤ (1:ℝ)/J) (hβ:β < 1/12) {ε:ℝ} (hε:0 < ε) :
    ∃ T:ℝ,0 < T ∧ ∀ᶠ N:ℕ in atTop,
      ∀ x:ℝ,(N:ℝ)/A ≤ x →
      ∀ ζ:Fin (J-1) → ℂ,(∀ i,‖ζ i‖ ≤ 1) →
      ∀ w:ℕ → ℝ,(∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ k ∈ ZcA H α β N,∀ t:ℝ,T ≤ |t| → |t| ≤ N →
      ‖Zay (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β))
        (Zau
          (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E w)
        N (Zaw H k) t‖ ≤ ε:=by
  have hc:0 < α/4:=by positivity
  have hc1:α/4 ≤ 1:=by linarith
  have hroot:0 < (1:ℝ)/J:=by positivity
  obtain ⟨T,K,hT,_hK,hbound⟩:=ZhC hJ hc hc1 E hE hε
  refine ⟨T,hT,?_⟩
  have hdiv:Tendsto (fun N:ℕ => (N:ℝ)/A) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_div_const hA
  have hcut:=(ZcB (show α/4<α by linarith)
    (by norm_num:(0:ℝ)<2) (by norm_num:(0:ℝ)<1)).filter_mono tendsto_natCast_atTop_atTop
  have hscale:=(ZcB (show α/4<(1:ℝ)/J by linarith)
    (by norm_num:(0:ℝ)<2) hA).filter_mono tendsto_natCast_atTop_atTop
  have hfinite : ∀ᶠ N:ℕ in atTop,∀ p ∈ E,
      (p:ℝ) ≤ (N:ℝ)^α ∧ (p:ℝ) ≤ ((N:ℝ)/A)^((1:ℝ)/J):=by
    apply (eventually_all_finset E).mpr
    intro p _
    exact (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (p:ℝ))).and
      (((tendsto_rpow_atTop hroot).comp hdiv).eventually (eventually_ge_atTop (p:ℝ)))
  filter_upwards [hcut,hscale,hfinite,Zfg,
    Zff 1 hα (show β<1 by linarith),
    hdiv.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (K:ℝ)),eventually_ge_atTop (1:ℕ)] with
    N hcut hscale hfinite hfloor hrange hdiv1 hKroot hN
  intro x hx ζ hζ w hw k hk t htlo hthi
  have hn:(0:ℝ)< N:=by exact_mod_cast lt_of_lt_of_le (by norm_num:0<1) hN
  have hn1:(1:ℝ)≤ N:=by exact_mod_cast hN
  have hx1:1 ≤ x:=hdiv1.trans hx
  have hends:=Zfe (show 1≤ H by linarith)
    (show 0≤β by linarith) hn1 hk
  have ha:=(hrange _ hends.1 hends.2).2.1
  have haQuarter:Zaw H k ≤ (N:ℝ)^(1/4:ℝ):=hends.2.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  obtain ⟨hm,hnorm,hnupper⟩:=hfloor _ ha haQuarter
  have hmK:K ≤ ⌊(N:ℝ)/Zaw H k⌋₊:=by exact_mod_cast hKroot.trans hm
  have hcupper:(⌊(2*N:ℝ)/Zaw H k⌋₊:ℝ)^(α/4) ≤ (2*(N:ℝ))^(α/4):=
    Real.rpow_le_rpow (by positivity) hnupper hc.le
  have hrootx:((N:ℝ)/A)^((1:ℝ)/J) ≤ x^((1:ℝ)/J):=
    Real.rpow_le_rpow (by positivity) hx hroot.le
  apply hbound N (Zaw H k) x ha hx1 hmK
    (hcupper.trans ((show (2*(N:ℝ))^(α/4)<((N:ℝ)/A)^((1:ℝ)/J) from hscale).le.trans hrootx))
    (fun p hp => (hfinite p hp).2.trans hrootx) ζ hζ _ ?_ ?_ w hw t htlo (hthi.trans hnorm)
  · intro p hp
    have hb:=Zch (Real.rpow_nonneg hn.le α) (Real.rpow_nonneg hn.le β) hp
    refine ⟨Zcg hp,?_,?_⟩
    · exact lt_of_le_of_lt hcupper ((show (2*(N:ℝ))^(α/4)<(N:ℝ)^α by simpa using hcut).trans hb.1)
    · exact hb.2.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith:β≤1/2)).trans hm)
  · apply disjoint_left.mpr
    intro p hpE hpP
    have hb:=Zch (Real.rpow_nonneg hn.le α) (Real.rpow_nonneg hn.le β) hpP
    exact (not_lt_of_ge (hfinite p hpE).1) hb.1
end JointDickman
end OAI

open Filter Topology Finset OAI.JointDickman OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2:=by
  intro h m p
  letI:Fact LocalBounds:=⟨h,m,p⟩
  rw [wm.choose_spec,bins.choose_spec,cof.choose_spec,bin.choose_spec]
  intro j hj E hE A H a b hA hH ha hab hj' hb e he
  exact ZhD hj E hE hA hH ha hab hj' hb he
