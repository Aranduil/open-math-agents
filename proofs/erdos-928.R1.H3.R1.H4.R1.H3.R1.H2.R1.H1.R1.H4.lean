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
  (∃ C:ℝ,0<C∧∀ᶠ H:ℝ in atTop,∀ h:1≤log (lastP.choose H),∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ S:Set ℝ,∀ T:ℝ,MeasurableSet S→0<T→S⊆Set.Ioc (-T) T→loss.choose C H h N F S T≤0) ∧
  (∀ P Q H:ℝ,2*exp 1≤P→P≤Q→1≤log P→∀ h:1≤log Q,2≤res.choose P Q→2≤H→∀ a b:ℝ,0<a→a≤b→b<1/12→∃ D:ℝ,0<D∧∀ e:ℝ,0<e→∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ E:Set ℝ,∀ T c:ℝ,MeasurableSet E→0<T→T≤N→E⊆Set.Ioc (-T) T→E⊆band.choose P Q h N F→(∀ k∈bins.choose H a b N,∀ t∈E,‖cof.choose H a b N F k t‖≤c)→powerLoss.choose H a b N F E D c≤e) ∧
  (∀ J:ℕ,0<J→∀ E:Finset ℕ,(∀ p∈E,p.Prime)→∀ A H a b:ℝ,0<A→2≤H→0<a→a≤b→a≤1/J→b<1/12→∀ e:ℝ,0<e→∃ T:ℝ,0<T∧∀ᶠ N:ℕ in atTop,∀ x:ℝ,N/A≤x→∀ z:Fin (J-1)→ℂ,(∀ i,‖z i‖≤1)→∀ w:ℕ→ℝ,(∀ p∈E,0≤w p∧w p≤1)→∀ k∈bins.choose H a b N,∀ t:ℝ,T≤|t|→|t|≤N→‖wm.choose J E H a b N x z w k t‖≤e) ∧
  (∃ C b:ℝ,0<C∧∀ N:ℕ,b≤N→∀ f:ℕ→ℂ,f 1=1→(∀ m n:ℕ,0< m→0<n→m.Coprime n→f (m*n)=f m*f n)→(∀ n:ℕ,0<n→‖f n‖≤1)→∀ M:ℝ,0≤M→(∀ t∈Set.Icc (-(log N^8)) (log N^8),M≤∑ p∈(range (N+1)).filter Nat.Prime,(1-(f p*conj (Complex.exp (((t*log p:ℝ):ℂ)*Complex.I))).re)/(p:ℝ))→‖∑ n∈Icc 1 N,f n‖≤C*N*((M+1)*exp (-M)+log (log N)/log N)) ∧
  (∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))
end
open OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1
namespace Erdos970
namespace Real
open _root_.Real _root_.Filter _root_.Asymptotics
theorem ZbL:(fun x ↦ 1/log x) =o[atTop] (fun _ ↦ (1:ℝ)):=by
    rw [isLittleO_one_iff]
    convert! tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end Real
section Issue1584
open _root_.MeasureTheory _root_.Set _root_.Filter _root_.Topology
private lemma Zcp :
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
private lemma ZdI :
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
private theorem ZdJ (s:ℝ) (hs:1 < s) :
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
      Zcp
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
      Zcp
    have e2:IntegrableOn (fun u => Real.log (s - 1)*Real.exp (-u)) (Ioi 0):=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit:(fun u => g u)
        = fun u => Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ),g u)
        = ∫ u in Ioi (0:ℝ),(Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2,ZdI]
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
lemma Zbd {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf:f 1 = 0) :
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
lemma ZdK {a b:ℝ} (ha:1 ≤ a) (hab:a ≤ b) :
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
    grw [ZdK (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x*log x - x - log x:=by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _ ≥ _:=by linarith [log_le_self (by linarith:0 ≤ x)]
theorem Zcq {x:ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊,log n = ∑ d ∈ Ioc 0 ⌊x⌋₊,Λ d * ⌊x/d⌋₊:=by
  have : ∀ n:ℕ,log n = (Λ*zeta) n:=by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum,← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x
theorem Zcr (x:ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d = log x+E₁Λ x:=by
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
    Zcq ▸ sum_log_ge hx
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
    rw [Finset.sum_add_distrib,Zcq]
  _ ≤ x*log x+(log 4+4)*x:=by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _:=by ring
theorem ZdL {x:ℝ} (hx:1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x| ≤ log 4+4:=by
  grind [E₁Λ.le hx,E₁Λ.ge hx,log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0,∀ x ≥ 1,|E₁Λ x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun x hx ↦ ZdL hx⟩
noncomputable abbrev E₁p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x
theorem ZbM (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p = log x+E₁p x:=by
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
private lemma Zcs :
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
private lemma Zby :
    ∀ t ∈ Set.Ioi 0,0 ≤ log (t+2)/(t+2)^2:=by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma Zct :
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
private lemma Zcu :
    Tendsto (fun t ↦ (-log (t+2) - 1)/(t+2)) atTop (nhds 0):=by
  have:Tendsto (fun (t:ℝ) ↦ t+2) atTop atTop:=by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g:=(fun t ↦ (-log t - 1)/t)) _ this
  convert! Tendsto.sub (f:=(fun t ↦ -log t/t)) (a:=0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma Zcv :
    MeasureTheory.IntegrableOn (fun t ↦ log (t+2)/(t+2)^2) (Set.Ioi 0):=by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' Zct Zby Zcu
private lemma ZdM :
    ∫ t in Set.Ioi 0,log (t+2)/(t+2)^2 = (log 2+1)/2:=by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' Zct Zby Zcu]
  ring_nf
private lemma ZdN :
    Summable (fun (n:ℕ)↦ log (n+3)/(n+3)^2):=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  suffices Summable (fun (n:ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact Zcs.summable_of_integrableOn_Ioi_zero Zcv Zby
private lemma ZdO :
    ∑' (n:ℕ),log (n+3)/(n+3) ^2 ≤ (log 2+1)/2:=by
  let g:ℝ → ℝ:=(fun n ↦ log (n+2)/(n+2)^2)
  calc
  _ = ∑' (n:ℕ),g (n+1:ℕ):=by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0,g x:=by
    exact Zcs.tsum_add_one_le_integral Zcv Zby
  _ = _:=by
    exact ZdM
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
    · exact ZdN.mul_left _
    · split_ifs with h
      · grw [(by linarith:(n+2:ℝ) ≥ 2*(n+3)/3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2/2+(3/2) * ∑' (n:ℕ),log (n+3)/(n+3)^2:=by
    rw [tsum_mul_left]
  _ ≤ _:=by
    grw [ZdO]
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
theorem ZdP {x:ℝ} (hx:1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x| ≤ log 4+4:=by
    rw [abs_le']
    refine ⟨ E₁p.le hx,?_ ⟩
    have:log 2 > 0:=by apply log_pos; norm_num
    have:log 4 = 2*log 2:=by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx,E₁.le]
theorem E₁p.bounded : ∃ c > 0,∀ x ≥ 1,|E₁p x| ≤ c:=by
  exact ⟨log 4+4,(by positivity),fun _ hx ↦ ZdP  hx⟩
noncomputable abbrev γ:ℝ:=(∫ t in Set.Ioi 2,E₁Λ t/(t*log t^2))+1 - log (log 2)
noncomputable abbrev E₂Λ (x:ℝ):ℝ:=∑ d ∈ Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ
lemma ZbN {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf1:f 1 = 0) (hf0:f 0 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Icc 0 x,f n:=by
  rw [Zbd hx hf1,← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem Zcw {x:ℝ} (hx:2 ≤ x) (f:ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n/log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊,f n)/log x + ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊ t ⌋₊,f n)/(t*log t^2):=by
  let g:ℕ → ℝ:=(fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊,(log n)⁻¹*g n
  · rw [← ZbN (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1):=by simp_all
    simp [g,this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:=(fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← ZbN (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← ZbN (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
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
private theorem Zbe {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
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
private theorem Zbq {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (Zbe c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem Zbr {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x/(x*log x^2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁p.bounded
  apply MeasureTheory.Integrable.mono (Zbe c hx)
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
lemma Zcx {x:ℝ} (hx:2 ≤ x) :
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
lemma Zcy {x:ℝ} (hx:2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1/(t*log t)) MeasureTheory.volume 2 x:=by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t ≠ 0:=by simp; grind
  fun_prop (disch:=grind)
theorem E₂Λ.eq {x:ℝ} (hx:2 ≤ x) :
    E₂Λ x = E₁Λ x/log x - ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2):=by
  unfold E₂Λ
  rw [← Zbd (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field:Λ n/(n*log n) = (Λ n/n)/log n)]
  rw [Zcw hx]
  rw [Zbd (Nat.le_floor (by grind)) (by simp),Zcr]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,Λ n/n)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁Λ t/(t*log t^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [Zbd (Nat.le_floor (by grind)) (by simp),Zcr]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [Zcx hx,add_div,div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x/log x+(∫ (x:ℝ) in 2..x,E₁Λ x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁Λ t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (Zbq (by rfl)) (Zbq hx)]
      ring
  · exact Zcy hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact Zbq (x:=2) (by rfl)|>.mono (by grind) (by rfl)
private theorem Zbz {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    ∫ t in Set.Ioi x,c/(t*log t^2) = c/log x:=by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x ↦ - c/log x) ?_
      (Zbe c hx) ?_ using 1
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
          apply MeasureTheory.setIntegral_mono_on (Zbe (-2) hx)
            (Zbq hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _:=Zbz (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zbq hx)
            (Zbe (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _:=Zbz (log 4+4) hx
    grw [this]
    grind
theorem E₂Λ.bound:E₂Λ =O[atTop] (fun x ↦ 1/log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4+6,2
    intro x hx
    convert! E₂Λ.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)):=E₂Λ.bound.trans_isLittleO ZbL
theorem ZdQ (s:ℝ) (hs:1 < s) :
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
private lemma ZdR (a:ℝ) {s:ℝ} (hs:1 < s) :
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
private lemma ZdS (s:ℝ) (hs:1 < s) :
    Summable (fun n:ℕ => (Λ n:ℝ)/(n:ℝ)^s):=by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (ZdR 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma ZdT (s:ℝ) (hs:1 < s) :
    Summable (fun d:ℕ => c d*((d:ℝ)^(1 - s)/(s - 1))):=by
  have hs1:(0:ℝ) < s - 1:=by linarith
  have hlog2:(0:ℝ) < Real.log 2:=Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((ZdS s hs).mul_left (1/(Real.log 2*(s - 1))))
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
theorem ZdU (s:ℝ) (hs:1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1,(Real.log (Real.log x)+γ+E₂Λ x)*x^(-s):=by
  rw [Mertens.ZdQ s hs]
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
    apply (ZdT s hs).congr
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
private theorem ZdV (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1,(log (log x)+γ+E₂Λ x)*x^(-s):=
  LogZetaInteg.ZdU s hs
private theorem ZdW (s:ℝ) (hs:1 < s) :
    (s - 1) * ∫ x in .Ioi 1,log (log x)*x^(-s) = - log (s - 1)+deriv Gamma 1:=
  ZdJ s hs
private theorem ZdX (s) (hs:1 < s):(s - 1) * ∫ x in .Ioi 1,γ*x^(-s) = γ:=by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)),@integral_Ioi_rpow_of_lt (-s),one_rpow] <;>
    grind
private theorem Zcz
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
private theorem ZbO (s:ℝ) (hs:1 < s) :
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
    refine Zcz (a:=ε) (B:=1/ε + |log (log 2)|)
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
private theorem ZbP (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ*x^(-s)) (Set.Ioi 1):=by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem ZcA (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x*x^(-s)) (Set.Ioi 1):=by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num:(1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·                                                                        
    have hsub:Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1:=fun x hx => hx.1
    have h1:=(ZbP s hs).mono_set hsub
    have h2:=(ZbO s hs).mono_set hsub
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
    refine Zcz (a:=0) (B:=(log 4+6)/log 2)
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
  rw [ZdV s hs]
  have key:(∫ x in Set.Ioi 1,(log (log x)+γ+E₂Λ x)*x^(-s))
      = (∫ x in Set.Ioi 1,log (log x)*x^(-s))
        + (∫ x in Set.Ioi 1,γ*x^(-s))
        + (∫ x in Set.Ioi 1,E₂Λ x*x^(-s)):=by
    rw [← MeasureTheory.integral_add (ZbO s hs)
      (ZbP s hs)]
    rw [← MeasureTheory.integral_add (f:=fun x => log (log x)*x^(-s)+γ*x^(-s))
      (g:=fun x => E₂Λ x*x^(-s))
      ((ZbO s hs).add (ZbP s hs))
      (ZcA s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key,mul_add,mul_add,ZdW s hs,ZdX s hs]
private lemma ZdY :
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
private theorem ZdZ :
    Filter.Tendsto
      (fun s:ℝ => Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  have hlog :
      Filter.Tendsto
        (fun s:ℝ => Real.log ((s - 1)*(riemannZeta (s:ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)):=
    (Real.continuousAt_log (by norm_num:(1:ℝ) ≠ 0)).tendsto.comp
      ZdY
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
private lemma ZcB:Measurable E₂Λ:=by fun_prop
private lemma E₂Λ_eq_on_Ioo {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
    E₂Λ x = - log (log x) - γ:=by
  obtain ⟨h1,h2⟩:=hx
  have hf : ⌊x⌋₊ = 1:=by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le,by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma Zea {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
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
private lemma Zeb {x:ℝ} (hx:2 ≤ x) :
    |E₂Λ x| ≤ (log 4+6)/log 2:=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma Zec :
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
private lemma Zed {X:ℝ} (_hX:2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume:=by
  have hsub:Set.Ioo (1:ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X:=by
    intro x hx; simp only [Set.mem_Ioo,Set.mem_union,Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg:=Zec
    refine Integrable.mono' hg ZcB.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact Zea hx
  · refine Integrable.mono' (g:=fun _ => (log 4+6)/log 2) ?_
      ZcB.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact Zeb hx.1
private lemma Zee :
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
      (ZcA s hs).abs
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
    have ha:IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume:=(Zed hX2).abs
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
theorem Zef:deriv Gamma 1+γ = 0:=by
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
  have hlim:=ZdZ.sub Zee
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni:γ = eulerMascheroniConstant:=by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv,Zef]
noncomputable def M:ℝ:=(∫ t in Set.Ioi 2,E₁p t/(t*log t^2))+1 - log (log 2)
noncomputable abbrev E₂p (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p - log (log x) - M
theorem E₂p.eq {x:ℝ} (hx:2 ≤ x) :
    E₂p x = E₁p x/log x - ∫ t in Set.Ioi x,E₁p t/(t*log t^2):=by
  unfold E₂p
  rw [sum_filter,← Zbd (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n:ℕ):(if Nat.Prime n then (1:ℝ)/n else 0) = (if Nat.Prime n then log n/n else 0)/log n:=by
    split_ifs with h
    · have:log n ≠ 0:=by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [Zcw hx,Zbd (Nat.le_floor (by grind)) (by simp),← sum_filter]
  rw [ZbM]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊,if Nat.Prime n then log ↑n / ↑n else 0)/(t*log t^2) = ∫ t in 2..x,(1/(t*log t)+E₁p t/(t*log t ^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [Zbd (Nat.le_floor (by grind)) (by simp),← sum_filter,ZbM]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [Zcx hx,add_div,div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x/log x+(∫ (x:ℝ) in 2..x,E₁p x/(x*log x^2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁p t/(t*log t^2))):=by ring
    _ = _:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (Zbr (by rfl)) (Zbr hx)]
      ring
  · exact Zcy hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact Zbr (x:=2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂p x| ≤ (log 4+6+E₁)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂p.eq hx,abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≥ (- 2 - E₁)/log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2 - E₁)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zbe (-2 - E₁) hx)
            (Zbr hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _:=Zbz (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁p t/(t*log t^2) ≤ (log 4+4)/log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (Zbr hx)
            (Zbe (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _:=Zbz (log 4+4) hx
    grw [this]
    grind
theorem Zeg (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p = log (log x)+M+E₂p x:=by
    ring

theorem ZcC : ∃ C,∀ x,2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1:ℝ)/p - log (log x)| ≤ C:=by
    use |M| + (log 4+6+E₁)/log 2
    intro x hx
    rw [Zeg]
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

theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)):=E₂p.bound.trans_isLittleO ZbL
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
lemma Zeh (f:ℕ → ℝ) :
    ∑' (n:Nat.Primes),f n = ∑' (n:ℕ),if n.Prime then f n else 0:=by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma Zei :
    -∑' (n:ℕ),M_eq_f n = ∑' p:ℕ,if p.Prime then log (1 - 1/p)+1/p else 0:=by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])),M_eq_f.sum_primes,zero_add,
    Zeh (fun p ↦ ∑' (k:ℕ),M_eq_f (p^(k+2))),← tsum_neg]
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
  rw [← Zei,M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x:ℝ):ℝ:=∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,log (1 - (1:ℝ)/p)+log (log x)+eulerMascheroniConstant
theorem Zkn {x:ℝ} (hx:1 < x) :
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
lemma Zej :
    ∑' (n:ℕ),M_eq_summand n = M - γ:=by
  rw [M.eq]
  grind
lemma Zek {N:ℝ} (hN:1 ≤ N) :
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
lemma Zel {N:ℕ} (hN:0 < N) :
    |∑ n ∈ range N,M_eq_summand n - (M - γ)| ≤ 4/N:=by
  rw [← Zej,← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left,abs_neg]
  rw [← norm_eq_abs]
  have summable:=summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [Zek (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x:ℝ} (hx:2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊,M_eq_summand n - (M - γ)| ≤ 4/x:=by
  have:=Zel (by grind:0 < ⌊x⌋₊ + 1)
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

theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)):=E₃.bound.trans_isLittleO ZbL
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
theorem ZbA (r:ℝ) {s:ℝ} (hs:0 < s) :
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
noncomputable def Zbj (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem ZcD (N:ℕ) :
    Nat.primesLE N = (Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem Zem
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ M:ℝ,Tendsto (fun x:ℝ => Zbj x - Real.log (Real.log x))
      atTop (𝓝 M):=by
  obtain ⟨M,C,_,hC⟩:=hM
  refine ⟨M,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim:Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa [Real.norm_eq_abs,Zbj,ZcD] using hC x hx
theorem Zen {N y:ℝ} (hy:0 ≤ y) :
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
theorem Zeo {N y:ℝ} (hy:0 ≤ y) (hyN:y ≤ N) :
    (∑ p ∈ largePrimeSet N y,1/(p:ℝ)) = Zbj N - Zbj y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [Zen hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
theorem Zep
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {c:ℝ}
    (hc:0 < c) (hc1:c ≤ 1) :
    Tendsto (fun N:ℝ => ∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ))
      atTop (𝓝 (-Real.log c)):=by
  obtain ⟨M,hrem⟩:=Zem hM
  have hpower:Tendsto (fun N:ℝ => N^c) atTop atTop:=tendsto_rpow_atTop hc
  have hlim:=(hrem.sub (hrem.comp hpower)).sub_const (Real.log c)
  have heq:(fun N:ℝ =>
      (Zbj N - Real.log (Real.log N)) -
      (Zbj (N^c) - Real.log (Real.log (N^c))) - Real.log c) =ᶠ[atTop]
      (fun N:ℝ => ∑ p ∈ largePrimeSet N (N^c),1/(p:ℝ)):=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    have hN0:0 < N:=lt_trans zero_lt_one hN
    have hlog:0 < Real.log N:=Real.log_pos hN
    have hpN:N^c ≤ N:=by
      simpa using Real.rpow_le_rpow_of_exponent_le hN.le hc1
    rw [Zeo (Real.rpow_nonneg hN0.le c) hpN,
      Real.log_rpow hN0,Real.log_mul hc.ne' hlog.ne']
    ring
  simpa using hlim.congr' heq
namespace PublishedInputs
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def Zab (f:ArithmeticFunction ℂ) (H z:ℝ):ℂ:=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z+H⌋₊,f n)/(H:ℂ)
noncomputable def ZaA (f:ArithmeticFunction ℂ) (X t:ℝ):ℝ:=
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
theorem Zeq (E:Finset ℕ) (n:ℕ)
    (h : ∀ p ∈ E,¬p ∣ n):binCount E n = 0:=by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)
section Labels
variable {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
noncomputable def binLabel (E:ι → Finset ℕ) (z:ι → R):ArithmeticFunction R:=
  ⟨fun n => if n = 0 then 0 else ∏ i,z i^binCount (E i) n,by simp⟩
theorem ZaQ {n:ℕ} (hn:n ≠ 0) (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z n = ∏ i,z i^binCount (E i) n:=by simp [binLabel,hn]
@[simp] theorem Zer (E:ι → Finset ℕ) (z:ι → R) :
    binLabel E z 1 = 1:=by simp [binLabel,binCount]
theorem binLabel_mul (E:ι → Finset ℕ) (z:ι → R) (m n:ℕ) :
    binLabel E z (m*n) = binLabel E z m*binLabel E z n:=by
  by_cases hm:m = 0
  · simp [hm]
  by_cases hn:n = 0
  · simp [hn]
  simp only [ZaQ (mul_ne_zero hm hn),ZaQ hm,
    ZaQ hn,binCount_mul _ hm hn,pow_add,Finset.prod_mul_distrib]
theorem ZbQ (E:ι → Finset ℕ) (z:ι → R) :
    (binLabel E z).IsMultiplicative:=
  ⟨Zer E z,fun {_ _} _ => binLabel_mul E z _ _⟩
theorem ZcE (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) :
    binLabel E z u = 1:=by
  simp only [ZaQ hu]
  apply Finset.prod_eq_one
  intro i _
  rw [Zeq _ _ (h i),pow_zero]
theorem Zes (E:ι → Finset ℕ) (z:ι → R)
    {u:ℕ} (hu:u ≠ 0) (h : ∀ i p,p ∈ E i → ¬p ∣ u) (n:ℕ) :
    binLabel E z (u*n) = binLabel E z n:=by
  rw [binLabel_mul,ZcE E z hu h,one_mul]
end Labels
section Bounds
variable {ι:Type*} [Fintype ι] (E:ι → Finset ℕ)
theorem Zet (z:ι → ℝ) (hz : ∀ i,0 ≤ z i) (n:ℕ) :
    0 ≤ binLabel E z n:=by
  by_cases hn:n = 0
  · simp [hn]
  rw [ZaQ hn]
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hz i) _
theorem Zeu (z:ι → ℝ) (hz : ∀ i,z i ∈ Set.Icc (0:ℝ) 1) (n:ℕ) :
    binLabel E z n ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  rw [ZaQ hn]
  exact Finset.prod_le_one (fun i _ => pow_nonneg (hz i).1 _)
    (fun i _ => pow_le_one₀ (hz i).1 (hz i).2)
theorem Zev (z:ι → ℝ) (hz : ∀ i,z i ∈ Set.Icc (0:ℝ) 1)
    (n:ℕ) : |binLabel E z n| ≤ 1:=by
  rw [abs_of_nonneg (Zet E z (fun i => (hz i).1) n)]
  exact Zeu E z hz n
end Bounds
theorem Zew {ι:Type*} (J:ℕ) (hJ:0 < J)
    (k:ι → ℕ) (hk : ∀ i,1 ≤ k i) {u:ℕ} (hu:u ≠ 0) :
    ∀ᶠ x:ℝ in Filter.atTop,∀ i p,p ∈ primeBin x J (k i) → ¬p ∣ u:=by
  have hJreal:(0:ℝ) < J:=by exact_mod_cast hJ
  have hlarge:=(tendsto_rpow_atTop (div_pos zero_lt_one hJreal)).eventually
    (Filter.eventually_ge_atTop (u:ℝ))
  filter_upwards [hlarge,Filter.eventually_ge_atTop (1:ℝ)] with x hx hxone
  intro i p hp hpdiv
  have hplower:x^((k i:ℝ)/J) < (p:ℝ):=
    Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hexp:(1:ℝ)/J ≤ (k i:ℝ)/J:=
    div_le_div_of_nonneg_right (by exact_mod_cast hk i) hJreal.le
  have hpower:=Real.rpow_le_rpow_of_exponent_le hxone hexp
  have hpupper:(p:ℝ) ≤ u:=by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpdiv
  linarith
theorem Zex {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → R) {u:ℕ} (hu:u ≠ 0) :
    ∀ᶠ x:ℝ in Filter.atTop,∀ n:ℕ,
      binLabel (fun i => primeBin x J (k i)) z (u*n) =
        binLabel (fun i => primeBin x J (k i)) z n:=by
  filter_upwards [Zew J hJ k hk hu] with x hx n
  exact Zes _ z hu hx n
section Interpolation
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def ZaR {m:ℕ} (j:Fin m):ℝ:=((j:ℝ)+1)/((m:ℝ)+1)
theorem Zey {m:ℕ} (j:Fin m) :
    ZaR j ∈ Set.Icc (0:ℝ) 1:=by
  constructor
  · unfold ZaR
    positivity
  · unfold ZaR
    apply (div_le_one (by positivity:0 < (m:ℝ)+1)).mpr
    exact_mod_cast Nat.succ_le_succ j.isLt.le
theorem Zez (m:ℕ) :
    Function.Injective (@ZaR m):=by
  intro a b h
  apply Fin.ext
  have hden:(m:ℝ)+1 ≠ 0:=by positivity
  have heq:(a:ℝ)+1 = (b:ℝ)+1:=(div_left_inj' hden).mp h
  exact_mod_cast add_right_cancel heq
private theorem ZeA {m:ℕ} (v:Fin m → ℂ)
    (hv:Function.Injective v) (b t:ι → Fin m) :
    (∑ a:ι → Fin m,
      (∏ i,(Matrix.vandermonde v)⁻¹ (b i) (a i)) *
        ∏ i,v (a i)^((t i:Fin m):ℕ)) = if b = t then 1 else 0:=by
  classical
  have hinv:=Matrix.nonsing_inv_mul (Matrix.vandermonde v)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  calc
    _ = ∑ a:ι → Fin m,
        ∏ i,(Matrix.vandermonde v)⁻¹ (b i) (a i)*v (a i)^((t i:Fin m):ℕ):=by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib]
    _ = ∏ i,∑ a:Fin m,
        (Matrix.vandermonde v)⁻¹ (b i) a*v a^((t i:Fin m):ℕ):=
      (Fintype.prod_sum (fun (i:ι) (a:Fin m) =>
        (Matrix.vandermonde v)⁻¹ (b i) a*v a^((t i:Fin m):ℕ))).symm
    _ = ∏ i,if b i = t i then (1:ℂ) else 0:=by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply] using
        congrArg (fun A:Matrix (Fin m) (Fin m) ℂ => A (b i) (t i)) hinv
    _ = _:=by
      by_cases h:b = t
      · simp [h]
      · rw [if_neg h]
        obtain ⟨i,hi⟩:=Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem ZeB {m:ℕ} (v:Fin m → ℝ)
    (hv:Function.Injective v) (F:(ι → Fin m) → ℂ) :
    ∃ c:(ι → Fin m) → ℂ,∀ t:ι → Fin m,
      F t = ∑ a:ι → Fin m,c a * ∏ i,(v (a i):ℂ)^((t i:Fin m):ℕ):=by
  classical
  let V:=Matrix.vandermonde (fun j => (v j:ℂ))
  let c:(ι → Fin m) → ℂ:=fun a => ∑ b:ι → Fin m,
    F b * ∏ i,V⁻¹ (b i) (a i)
  refine ⟨c,fun t => ?_⟩
  symm
  calc
    _ = ∑ b:ι → Fin m,F b *
        ∑ a:ι → Fin m,(∏ i,V⁻¹ (b i) (a i)) *
          ∏ i,(v (a i):ℂ)^((t i:Fin m):ℕ):=by
      simp only [c,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ b:ι → Fin m,F b*(if b = t then 1 else 0):=by
      apply Finset.sum_congr rfl
      intro b _
      rw [show (∑ a:ι → Fin m,(∏ i,V⁻¹ (b i) (a i)) *
          ∏ i,(v (a i):ℂ)^((t i:Fin m):ℕ)) = if b = t then 1 else 0 from
        ZeA (fun j => (v j:ℂ)) (Complex.ofReal_injective.comp hv) b t]
    _ = F t:=by simp
theorem ZeC (ζ:ι → ℂ) (μ:ℂ) (J:ℕ) :
    ∃ c:(ι → Fin (J+1)) → ℂ,∀ E:ι → Finset ℕ,∀ n:ℕ,n ≠ 0 →
      (∀ i,binCount (E i) n ≤ J) →
      binLabel E ζ n - μ = ∑ a:ι → Fin (J+1),
        c a*(binLabel E (fun i => ZaR (a i)) n:ℂ):=by
  classical
  obtain ⟨c,hc⟩:=ZeB (@ZaR (J+1))
    (Zez _) (fun b:ι → Fin (J+1) =>
      (∏ i,ζ i^((b i:Fin (J+1)):ℕ)) - μ)
  refine ⟨c,fun E n hn hb => ?_⟩
  let t:ι → Fin (J+1):=fun i => ⟨binCount (E i) n,Nat.lt_succ_of_le (hb i)⟩
  simpa only [t,ZaQ hn,Complex.ofReal_prod,Complex.ofReal_pow] using hc t
end Interpolation
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def additivePhase (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
theorem ZeD (x:ℝ) : ‖additivePhase x‖ = 1:=
  Complex.norm_exp_ofReal_mul_I _
theorem ZeE (x:ℝ) :
    HasDerivAt additivePhase (additivePhase x*((2*Real.pi:ℝ)*Complex.I)) x:=by
  have h:=(((hasDerivAt_id x).const_mul (2*Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [mul_one,id_eq] using! h
theorem ZeF:Continuous additivePhase:=
  continuous_iff_continuousAt.mpr (fun x => (ZeE x).continuousAt)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem ZeG (s t:ℝ) :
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
open Finset MeasureTheory
theorem ZeH (c:ℕ → ℂ) (φ φ' : ℝ → ℂ)
    {a b D M N:ℝ} (ha:0 ≤ a) (hab:a ≤ b)
    (_hD:0 ≤ D) (hM:0 ≤ M) (hN:0 ≤ N)
    (hφ : ∀ t ∈ Set.Icc a b,HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Set.Icc a b))
    (hvalue : ∀ t ∈ Set.Icc a b,‖φ t‖ ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b,‖φ' t‖ ≤ N)
    (hpartial : ∀ t ∈ Set.Icc a b,‖∑ n ∈ Icc 0 ⌊t⌋₊,c n‖ ≤ D) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,φ n*c n‖ ≤ D*(2*M+N*(b-a)):=by
  have hd:ContinuousOn (deriv φ) (Set.Icc a b):=
    hφ'.congr (fun t ht => (hφ t ht).deriv)
  have he:=sum_mul_eq_sub_sub_integral_mul (c:=c) ha hab
    (fun t ht => (hφ t ht).differentiableAt) hd.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at he
  have hint : ‖∫ t in a..b,deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n)‖ ≤ N*D*(b-a):=by
    have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=fun t => deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n))
      (C:=N*D) (fun t ht => by
        have ht' : t ∈ Set.Icc a b:=Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc ht
        rw [(hφ t ht').deriv,norm_mul]
        exact mul_le_mul (hderiv t ht') (hpartial t ht') (norm_nonneg _) hN)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
  have hend (t:ℝ) (ht:t ∈ Set.Icc a b) :
      ‖φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n)‖ ≤ M*D:=by
    rw [norm_mul]
    exact mul_le_mul (hvalue t ht) (hpartial t ht) (norm_nonneg _) hM
  rw [he]
  calc
    _ ≤ ‖φ b*(∑ n ∈ Icc 0 ⌊b⌋₊,c n)‖ +
        ‖φ a*(∑ n ∈ Icc 0 ⌊a⌋₊,c n)‖ +
        ‖∫ t in a..b,deriv φ t*(∑ n ∈ Icc 0 ⌊t⌋₊,c n)‖:=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M*D+M*D+N*D*(b-a):=
      add_le_add (add_le_add (hend b ⟨hab,le_rfl⟩) (hend a ⟨le_rfl,hab⟩)) hint
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZbR (N:ℕ) :
    (Icc 2 N).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hN⟩,hprime⟩
    exact ⟨⟨by omega,hN⟩,hprime⟩
  · rintro ⟨⟨_,hN⟩,hprime⟩
    exact ⟨⟨hprime.two_le,hN⟩,hprime⟩
theorem ZeI:PublishedInputs.PrimeReciprocalMertensInput:=by
  refine ⟨Erdos970.Mertens.M,Real.log 4+6+Erdos970.Mertens.E₁,?_,?_⟩
  · have hE:=Erdos970.Mertens.E₁.nonneg
    positivity
  · intro x hx
    rw [ZbR]
    exact Erdos970.Mertens.E₂p.abs_le hx
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def distanceError (M:ℝ):ℝ:=(1+M)*Real.exp (-M)
theorem ZeJ:Tendsto distanceError atTop (𝓝 0):=by
  change Tendsto (fun M:ℝ => (1+M)*Real.exp (-M)) atTop (𝓝 0)
  have hzero:Tendsto (fun M:ℝ => Real.exp (-M)) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hone:Tendsto (fun M:ℝ => M*Real.exp (-M)) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simpa [distanceError,add_mul] using hzero.add hone
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory
open scoped Topology
theorem ZcF (f:ArithmeticFunction ℂ) (H:ℝ) :
    Measurable (Zab f H):=by
  have hm:Measurable (fun p:ℕ × ℕ => ∑ n ∈ Ioc p.1 p.2,f n):=measurable_of_countable _
  exact (hm.comp (Nat.measurable_floor.prodMk
    (measurable_id.add_const H).nat_floor)).div_const (H:ℂ)
theorem ZeK (f:ArithmeticFunction ℂ) (hf : ∀ n,‖f n‖ ≤ 1)
    {H z b:ℝ} (hH:0 < H) (hz:z ≤ b) :
    ‖Zab f H z‖ ≤ (⌊b+H⌋₊ : ℝ)/H:=by
  rw [Zab,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  calc
    _ ≤ ∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,‖f n‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,(1:ℝ):=sum_le_sum (fun n _ => hf n)
    _ = ((Ioc ⌊z⌋₊ ⌊z+H⌋₊).card:ℝ):=by simp
    _ ≤ (⌊b+H⌋₊ : ℝ):=by
      exact_mod_cast (show (Ioc ⌊z⌋₊ ⌊z+H⌋₊).card ≤ ⌊b+H⌋₊ from by
        simpa only [Nat.card_Ioc] using (Nat.sub_le ⌊z+H⌋₊ ⌊z⌋₊).trans
          (Nat.floor_mono (by linarith:z+H ≤ b+H)))
theorem ZbS (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {H:ℝ} (hH:0 < H) (a b:ℝ) :
    IntervalIntegrable (fun z => ‖Zab f H z‖^2) volume a b:=by
  let K:ℝ:=(⌊max a b+H⌋₊ : ℝ)/H
  refine (intervalIntegrable_const (c:=K^2)).mono_fun'
    (((ZcF f H).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hh:=ZeK f hf hH hz.2
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using
    pow_le_pow_left₀ (norm_nonneg _) hh 2
noncomputable def ZaS {ι:Type*} (S:Finset ι) (c:ι → ℂ)
    (f:ι → ArithmeticFunction ℂ) (H z:ℝ):ℂ:=
  ∑ i ∈ S,c i*Zab (f i) H z
theorem ZcG {ι:Type*} (S:Finset ι) (c:ι → ℂ)
    (f:ι → ArithmeticFunction ℂ) (H z:ℝ) :
    ‖ZaS S c f H z‖^2 ≤
      (∑ i ∈ S,‖c i‖^2)*(∑ i ∈ S,‖Zab (f i) H z‖^2):=by
  have hn : ‖ZaS S c f H z‖ ≤ ∑ i ∈ S,‖c i‖*‖Zab (f i) H z‖:=by
    simpa only [ZaS,norm_mul] using norm_sum_le S (fun i => c i*Zab (f i) H z)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun i => ‖c i‖) (fun i => ‖Zab (f i) H z‖))
theorem ZeL {ι:Type*} (S:Finset ι) (c:ι → ℂ)
    (f:ι → ArithmeticFunction ℂ) (hf : ∀ i ∈ S,∀ n,‖f i n‖ ≤ 1)
    {H X:ℝ} (hH:0 < H) (hX:0 < X) :
    (1/X)*(∫ z in X..2*X,‖ZaS S c f H z‖^2) ≤
      (∑ i ∈ S,‖c i‖^2)*∑ i ∈ S,(1/X)*(∫ z in X..2*X,‖Zab (f i) H z‖^2):=by
  have hK:0 ≤ ∑ i ∈ S,‖c i‖^2:=sum_nonneg (fun _ _ => sq_nonneg _)
  have hfi i hi:=ZbS (f i) (hf i hi) hH X (2*X)
  have hsum:IntervalIntegrable (fun z => (∑ i ∈ S,‖c i‖^2)*
      ∑ i ∈ S,‖Zab (f i) H z‖^2) volume X (2*X):=by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum S hfi).const_mul (∑ i ∈ S,‖c i‖^2)
  have hc:IntervalIntegrable (fun z => ‖ZaS S c f H z‖^2) volume X (2*X):=by
    apply hsum.mono_fun'
    · exact ((Finset.measurable_sum S (fun i _ =>
        (ZcF (f i) H).const_mul (c i))).norm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall (fun z => by
        simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using ZcG S c f H z)
  have hi:=intervalIntegral.integral_mono (by linarith:X ≤ 2*X) hc hsum
    (ZcG S c f H)
  have hh:=mul_le_mul_of_nonneg_left hi (by positivity:0 ≤ 1/X)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hfi] at hh
  simpa only [mul_sum,mul_assoc,mul_left_comm (1/X)] using hh
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
open Classical
noncomputable def Zat {q:ℕ} (χ:DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ:=
  ⟨fun n => if n = 0 then 0 else χ (n:ZMod q),by simp⟩
theorem ZbT {q p:ℕ} (χ:DirichletCharacter ℂ q) (hp:p.Prime) :
    Zat χ p = χ (p:ZMod q):=by
  simp only [Zat,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
theorem ZcH {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (n:ℕ) : ‖Zat χ n‖ ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  · simpa only [Zat,ArithmeticFunction.coe_mk,hn,ite_false] using χ.norm_le_one (n:ZMod q)
theorem ZeM {q:ℕ} (χ:DirichletCharacter ℂ q) :
    (Zat χ).IsMultiplicative:=by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_,?_⟩
  · simp [Zat]
  · intro m n hm hn _
    simp only [Zat,ArithmeticFunction.coe_mk,hm,hn,mul_ne_zero hm hn,
      ite_false,Nat.cast_mul,map_mul]
namespace PublishedInputs
end PublishedInputs
open Filter PublishedInputs
open scoped Topology
def CharacterDistanceDivergence:Prop:=
  ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
    ∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t| ≤ X →
      R ≤ ZaA (Zat χ) X t
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem ZeN (p:ℕ) (t:ℝ) :
    ‖Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)‖ = 1:=by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_self,neg_zero,Real.exp_zero]
theorem ZcI (f g:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) (hg : ∀ n,‖g n‖ ≤ 1) (p:ℕ) (t:ℝ) :
    (1-(g p*Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)).re)/(p:ℝ)-
      (1-(f p*Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)).re)/(p:ℝ) ≤
        2/(p:ℝ):=by
  let e:=Complex.exp (-((t*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)
  have he : ‖e‖ = 1:=ZeN p t
  have hfn : ‖f p*e‖ ≤ 1:=by simpa only [norm_mul,he,mul_one] using hf p
  have hgn : ‖g p*e‖ ≤ 1:=by simpa only [norm_mul,he,mul_one] using hg p
  have hl : -1 ≤ (g p*e).re:=by
    have hh:=(Complex.abs_re_le_norm (g p*e)).trans hgn
    exact (abs_le.mp hh).1
  have hu:(f p*e).re ≤ 1:=(Complex.re_le_norm _).trans hfn
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by dsimp [e] at hl hu; linarith) (Nat.cast_nonneg _)
theorem ZeO (f g:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) (hg : ∀ n,‖g n‖ ≤ 1)
    (P:Finset ℕ) (X Y t:ℝ)
    (heq : ∀ p:ℕ,p.Prime → p ∉ P → (p:ℝ) ≤ Y → f p = g p) :
    ZaA g X t-2*((∑ p ∈ largePrimeSet X Y,1/(p:ℝ))+
      ∑ p ∈ P,1/(p:ℝ)) ≤ ZaA f X t:=by
  let S:=(Icc 2 ⌊X⌋₊).filter Nat.Prime
  have hb:ZaA g X t-ZaA f X t ≤
      ∑ p ∈ S,((if Y < (p:ℝ) then 2/(p:ℝ) else 0)+
        (if p ∈ P then 2/(p:ℝ) else 0)):=by
    unfold ZaA
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime:=(mem_filter.mp hp).2
    by_cases hP:p ∈ P
    · have hh:=ZcI f g hf hg p t
      rw [if_pos hP]
      split_ifs <;> linarith [show (0:ℝ) ≤ 2/(p:ℝ) by positivity]
    · rw [if_neg hP,add_zero]
      by_cases hY:Y < (p:ℝ)
      · rw [if_pos hY]
        exact ZcI f g hf hg p t
      · rw [if_neg hY,heq p hp' hP (le_of_not_gt hY),sub_self]
  have hl:(∑ p ∈ S,if Y < (p:ℝ) then 2/(p:ℝ) else 0) =
      2*∑ p ∈ largePrimeSet X Y,1/(p:ℝ):=by
    rw [← sum_filter]
    change (∑ p ∈ ((Icc 2 ⌊X⌋₊).filter Nat.Prime).filter (fun p:ℕ => Y < (p:ℝ)),2/(p:ℝ)) = _
    rw [← ZcD]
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
theorem ZcJ (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) (n:ℕ) :
    (∏ p ∈ E,p) ∣ n ↔ ∀ p ∈ E,p ∣ n:=by
  constructor
  · intro h p hp
    exact (Finset.dvd_prod_of_mem (fun p:ℕ => p) hp).trans h
  · exact Finset.prod_primes_dvd n (fun p hp => (hE p hp).prime)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ZeP {x:ℝ} (hx:0 ≤ x) (J k p:ℕ) :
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
theorem ZeQ (E:Finset ℕ) (n:ℕ) :
    (∏ p ∈ E,p^n.factorization p) ∣ n:=by
  classical
  let f:ℕ →₀ ℕ:=n.factorization.filter (fun p => p ∈ E)
  have hf:f ≤ n.factorization:=by
    intro p
    simp only [f,Finsupp.filter_apply]
    split_ifs <;> simp
  have hsupp:f.support ⊆ E:=by
    intro p hp
    exact (Finset.mem_filter.mp (show p ∈ n.factorization.support.filter (fun p => p ∈ E) from hp)).2
  have heq:f.prod (fun p a => p^a) = ∏ p ∈ E,p^n.factorization p:=by
    rw [Finsupp.prod_of_support_subset f hsupp _ (by simp)]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [f,Finsupp.filter_apply,if_pos hp]
  rw [← heq]
  exact Nat.prod_pow_dvd_of_le_factorization hf
theorem ZeR (E:Finset ℕ) {n:ℕ} (hn:n ≠ 0)
    {q:ℝ} (hq:0 ≤ q) (hE : ∀ p ∈ E,q ≤ (p:ℝ)) :
    q^binCount E n ≤ (n:ℝ):=by
  calc
    q^binCount E n = ∏ p ∈ E,q^n.factorization p:=
      (Finset.prod_pow_eq_pow_sum E n.factorization q).symm
    _ ≤ ∏ p ∈ E,(p:ℝ)^n.factorization p:=
      Finset.prod_le_prod (fun p _ => pow_nonneg hq _)
        (fun p hp => pow_le_pow_left₀ hq (hE p hp) _)
    _ = ((∏ p ∈ E,p^n.factorization p:ℕ):ℝ):=by norm_cast
    _ ≤ n:=by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (ZeQ E n)
theorem ZeS (J:ℕ) (hJ:0 < J) (C:ℝ) :
    ∀ᶠ x:ℝ in atTop,∀ k:ℕ,1 ≤ k → ∀ n:ℕ,1 ≤ n →
      (n:ℝ) ≤ C*x → binCount (primeBin x J k) n ≤ J:=by
  have hJreal:(0:ℝ) < J:=by exact_mod_cast hJ
  have hroot:=(tendsto_rpow_atTop (div_pos zero_lt_one hJreal)).eventually
    (eventually_gt_atTop C)
  filter_upwards [hroot,eventually_ge_atTop (1:ℝ)] with x hxC hxone
  intro k hk n hn hnupper
  let q:ℝ:=x^((1:ℝ)/J)
  have hxpos:0 < x:=lt_of_lt_of_le zero_lt_one hxone
  have hq:1 ≤ q:=Real.one_le_rpow hxone (div_nonneg zero_le_one hJreal.le)
  have hprimes : ∀ p ∈ primeBin x J k,q ≤ (p:ℝ):=by
    intro p hp
    have hl:=((ZeP hxpos.le J k p).mp hp).2.1
    have hexp:(1:ℝ)/J ≤ (k:ℝ)/J:=
      div_le_div_of_nonneg_right (by exact_mod_cast hk) hJreal.le
    exact (Real.rpow_le_rpow_of_exponent_le hxone hexp).trans hl.le
  have hpow:=ZeR (primeBin x J k) (by omega:n ≠ 0) (le_trans zero_le_one hq) hprimes
  have hrootpow:q^J = x:=by
    simpa only [q,one_div] using Real.rpow_inv_natCast_pow hxpos.le (by omega:J ≠ 0)
  by_contra hcount
  have hjcount:J+1 ≤ binCount (primeBin x J k) n:=by omega
  have hmon:=pow_le_pow_right₀ hq hjcount
  have hbig:C*x < q^(J+1):=by
    rw [pow_succ,hrootpow]
    dsimp [q] at hxC ⊢
    nlinarith
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter MeasureTheory
open scoped Topology
open PublishedInputs
noncomputable def ZbB {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    (H z:ℝ):ℂ:=
  (∑ m ∈ Finset.Ioc ⌊z⌋₊ ⌊z+H⌋₊,
    (binLabel E ζ m - μ)*(w m:ℂ))/(H:ℂ)
noncomputable def Zbf {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (w:ArithmeticFunction ℝ) {m:ℕ} (a:ι → Fin m) :
    ArithmeticFunction ℝ:=
  (binLabel E (fun i => ZaR (a i))).pmul w
theorem ZeT {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (w:ArithmeticFunction ℝ) (hw:w.IsMultiplicative)
    {m:ℕ} (a:ι → Fin m):(Zbf E w a).IsMultiplicative:=
  (ZbQ E _).pmul hw
theorem ZeU {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (w:ArithmeticFunction ℝ) (hw : ∀ n,|w n| ≤ 1)
    {m:ℕ} (a:ι → Fin m) (n:ℕ) : |Zbf E w a n| ≤ 1:=by
  simp only [Zbf,ArithmeticFunction.pmul_apply,abs_mul]
  calc
    _ ≤ 1*1:=mul_le_mul (Zev E _ (fun i => Zey (a i)) n)
      (hw n) (abs_nonneg _) (by norm_num)
    _ = 1:=one_mul 1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
noncomputable def Zac (P:Finset ℕ) (t:ℕ → ℝ):ArithmeticFunction ℝ:=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ P,if p ∣ n then t p else 1,by simp⟩
theorem ZbC {P:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (t:ℕ → ℝ) :
    (Zac P t).IsMultiplicative:=by
  refine ⟨?_,?_⟩
  · simp only [Zac,ArithmeticFunction.coe_mk,one_ne_zero,ite_false]
    exact prod_eq_one (fun p hp => by simp [(hP p hp).not_dvd_one])
  · intro m n hcop
    by_cases hm:m = 0
    · simp [hm]
    by_cases hn:n = 0
    · simp [hn]
    simp only [Zac,ArithmeticFunction.coe_mk,hm,hn,mul_ne_zero hm hn,ite_false,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hnot : ¬(p ∣ m ∧ p ∣ n):=by
      rintro ⟨hpm,hpn⟩
      exact (hP p hp).ne_one (Nat.eq_one_of_dvd_coprimes hcop hpm hpn)
    simp only [(hP p hp).dvd_mul]
    by_cases hpm:p ∣ m <;> by_cases hpn:p ∣ n <;> simp_all
theorem Zax {P:Finset ℕ} {t:ℕ → ℝ}
    (ht : ∀ p ∈ P,0 ≤ t p ∧ t p ≤ 1) (n:ℕ) :
    0 ≤ Zac P t n ∧ Zac P t n ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  simp only [Zac,ArithmeticFunction.coe_mk,hn,ite_false]
  exact ⟨prod_nonneg (fun p hp => by split_ifs; exact (ht p hp).1; norm_num),
    prod_le_one (fun p hp => by split_ifs; exact (ht p hp).1; norm_num)
      (fun p hp => by split_ifs; exact (ht p hp).2; exact le_rfl)⟩
theorem ZeV {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (t:ℕ → ℝ) {n:ℕ} (hn:n ≠ 0) :
    Zac P t n = ∑ S ∈ P.powerset,
      (∏ p ∈ S,(t p-1))*(if (∏ p ∈ S,p) ∣ n then 1 else 0):=by
  have he (p:ℕ):(if p ∣ n then t p else (1:ℝ)) =
      (t p-1)*(if p ∣ n then 1 else 0)+1:=by split_ifs <;> ring
  simp only [Zac,ArithmeticFunction.coe_mk,hn,ite_false,he]
  rw [prod_add]
  apply sum_congr rfl
  intro S hS
  simp only [prod_const_one,mul_one,prod_mul_distrib]
  congr 1
  by_cases hd:(∏ p ∈ S,p) ∣ n
  · rw [if_pos hd]
    exact prod_eq_one (fun p hp => by
      rw [if_pos ((ZcJ S
        (fun p hp => hP p (mem_powerset.mp hS hp)) n).mp hd p hp)])
  · rw [if_neg hd]
    have hh : ¬∀ p ∈ S,p ∣ n:=by
      intro hall
      exact hd ((ZcJ S (fun p hp => hP p (mem_powerset.mp hS hp)) n).mpr hall)
    push Not at hh
    obtain ⟨p,hp,hpn⟩:=hh
    exact prod_eq_zero hp (by simp [hpn])
theorem ZbU {R:Type*} [AddCommMonoid R]
    (f:ℕ → R) (N d:ℕ) (hd:0 < d) :
    (∑ n ∈ Ioc 0 N,if d ∣ n then f n else 0) =
      ∑ k ∈ Ioc 0 (N/d),f (d*k):=by
  rw [← sum_filter]
  have hsets:(Ioc 0 (N/d)).image (fun k => d*k) = (Ioc 0 N).filter (fun n => d ∣ n):=by
    ext n
    simp only [mem_image,mem_Ioc,mem_filter]
    constructor
    · rintro ⟨k,⟨hk,hkN⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk,(Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)⟩,
        dvd_mul_right d k⟩
    · rintro ⟨⟨hn,hnN⟩,hdn⟩
      refine ⟨n/d,⟨Nat.div_pos (Nat.le_of_dvd hn hdn) hd,Nat.div_le_div_right hnN⟩,
        Nat.mul_div_cancel' hdn⟩
  rw [← hsets,sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hd hab
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def Zao {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (w:ArithmeticFunction ℝ) {m:ℕ} (a:ι → Fin m)
    {q:ℕ} (χ:DirichletCharacter ℂ q):ArithmeticFunction ℂ:=
  ⟨fun n => (Zbf E w a n:ℂ)*Zat χ n,by simp⟩
theorem ZbV {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (w:ArithmeticFunction ℝ) (hw:w.IsMultiplicative)
    {m:ℕ} (a:ι → Fin m) {q:ℕ} (χ:DirichletCharacter ℂ q) :
    (Zao E w a χ).IsMultiplicative:=by
  have hf:=ZeT E w hw a
  have hg:=ZeM χ
  refine ⟨?_,?_⟩
  · simp only [Zao,ArithmeticFunction.coe_mk,hf.1,hg.1,
      Complex.ofReal_one,mul_one]
  · intro n k hnk
    simp only [Zao,ArithmeticFunction.coe_mk,
      hf.2 hnk,hg.2 hnk,Complex.ofReal_mul]
    ring
theorem Zbs {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (w:ArithmeticFunction ℝ) (hw : ∀ n,|w n| ≤ 1)
    {m:ℕ} (a:ι → Fin m) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (n:ℕ) :
    ‖Zao E w a χ n‖ ≤ 1:=by
  change ‖(Zbf E w a n:ℂ)*Zat χ n‖ ≤ 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (ZeU E w hw a n)
    (ZcH χ n) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
theorem ZeW {ι R:Type*} [Fintype ι] [CommMonoidWithZero R]
    {J:ℕ} (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (z:ι → R) {x:ℝ} (hx:1 ≤ x) {p:ℕ} (hp:p.Prime)
    (hpx:(p:ℝ) ≤ x^(1/(J:ℝ))) :
    binLabel (fun i => primeBin x J (k i)) z p = 1:=by
  apply ZcE _ z hp.ne_zero
  intro i r hr hrdvd
  have hrprime:r.Prime:=(mem_filter.mp hr).2
  have hrp:r = p:=((Nat.dvd_prime hp).mp hrdvd).resolve_left hrprime.ne_one
  have hrlower:x^((k i:ℝ)/J) < (r:ℝ):=
    Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hmono:x^(1/(J:ℝ)) ≤ x^((k i:ℝ)/J):=
    Real.rpow_le_rpow_of_exponent_le hx
      (div_le_div_of_nonneg_right (by exact_mod_cast hk i)
        (by exact_mod_cast hJ.le:(0:ℝ) ≤ J))
  subst r
  linarith
theorem ZeX {P:Finset ℕ} (hP : ∀ r ∈ P,r.Prime)
    (t:ℕ → ℝ) {p:ℕ} (hp:p.Prime) (hpP:p ∉ P):Zac P t p = 1:=by
  simp only [Zac,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
  apply prod_eq_one
  intro r hr
  apply if_neg
  intro hd
  have hrp:r = p:=((Nat.dvd_prime hp).mp hd).resolve_left (hP r hr).ne_one
  exact hpP (hrp ▸ hr)
theorem ZeY {ι:Type*} [Fintype ι]
    {J:ℕ} (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    {P:Finset ℕ} (hP : ∀ r ∈ P,r.Prime) (t:ℕ → ℝ)
    {m:ℕ} (a:ι → Fin m) {q:ℕ} (χ:DirichletCharacter ℂ q)
    {x:ℝ} (hx:1 ≤ x) {p:ℕ} (hp:p.Prime) (hpP:p ∉ P)
    (hpx:(p:ℝ) ≤ x^(1/(J:ℝ))) :
    Zao (fun i => primeBin x J (k i)) (Zac P t) a χ p =
      χ (p:ZMod q):=by
  simp only [Zao,ArithmeticFunction.coe_mk,Zbf,
    ArithmeticFunction.pmul_apply,ZeW hJ k hk _ hx hp hpx,
    ZeX hP t hp hpP,one_mul,Complex.ofReal_one,
    ZbT χ hp]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
noncomputable def ZaT {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (χ:DirichletCharacter ℂ q) (H z:ℝ):ℂ:=
  (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,(binLabel E ζ n-μ)*(w n:ℂ)*χ (n:ZMod q))/(H:ℂ)
theorem ZeZ {ι:Type*} [Fintype ι] [DecidableEq ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (w:ArithmeticFunction ℝ)
    {q:ℕ} (χ:DirichletCharacter ℂ q) (J:ℕ) (c:(ι → Fin (J+1)) → ℂ)
    (Y H z:ℝ)
    (hcoeff : ∀ n:ℕ,1 ≤ n → (n:ℝ) ≤ Y →
      binLabel E ζ n-μ = ∑ a:ι → Fin (J+1),c a*(binLabel E (fun i => ZaR (a i)) n:ℂ))
    (hzH:z+H ≤ Y) :
    ZaT E ζ μ w χ H z =
      ZaS univ c (fun a => Zao E w a χ) H z:=by
  unfold ZaT ZaS Zab
  calc
    _ = (∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊,∑ a:ι → Fin (J+1),
        c a*Zao E w a χ n)/(H:ℂ):=by
      congr 1
      apply sum_congr rfl
      intro n hn
      have hn1:1 ≤ n:=by have:=(mem_Ioc.mp hn).1; omega
      have hnY:(n:ℝ) ≤ Y:=
        ((Nat.le_floor_iff' (by omega:n ≠ 0)).mp (mem_Ioc.mp hn).2).trans hzH
      rw [hcoeff n hn1 hnY,sum_mul,sum_mul]
      apply sum_congr rfl
      intro a _
      simp only [Zao,ArithmeticFunction.coe_mk,
        Zbf,ArithmeticFunction.pmul_apply,Complex.ofReal_mul,
        Zat,show n ≠ 0 by omega,ite_false]
      ring
    _ = _:=by
      rw [sum_comm]
      simp only [sum_div,mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro n _
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Classical
theorem Zfa {P:Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (t:ℕ → ℝ) (f:ℕ → ℂ) (N:ℕ) :
    (∑ n ∈ Ioc 0 N,f n*(Zac P t n:ℂ)) =
      ∑ S ∈ P.powerset,((∏ p ∈ S,(t p-1):ℝ):ℂ)*
        ∑ k ∈ Ioc 0 (N/(∏ p ∈ S,p)),f ((∏ p ∈ S,p)*k):=by
  calc
    _ = ∑ n ∈ Ioc 0 N,∑ S ∈ P.powerset,
        ((∏ p ∈ S,(t p-1):ℝ):ℂ)*(if (∏ p ∈ S,p) ∣ n then f n else 0):=by
      apply sum_congr rfl
      intro n hn
      rw [ZeV hP t (by have hh:=(mem_Ioc.mp hn).1; omega)]
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
      apply sum_congr rfl
      intro S _
      by_cases hd:(∏ p ∈ S,p) ∣ n <;> simp [hd,mul_comm]
    _ = ∑ S ∈ P.powerset,((∏ p ∈ S,(t p-1):ℝ):ℂ)*
        ∑ n ∈ Ioc 0 N,if (∏ p ∈ S,p) ∣ n then f n else 0:=by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _:=by
      apply sum_congr rfl
      intro S hS
      rw [ZbU f N _ (prod_pos (fun p hp => (hP p (mem_powerset.mp hS hp)).pos))]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
noncomputable def Zbg (J:ℕ) (ζ:Fin (J-1) → ℂ) (μ:ℂ)
    (A x:ℝ):ℂ:=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ))/(A*x:ℂ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical
open scoped Topology
noncomputable def ZbW (J:ℕ) (ζ:Fin (J-1) → ℂ) (μ:ℂ)
    (P:Finset ℕ) (t:ℕ → ℝ) (A x:ℝ):ℂ:=
  (∑ n ∈ Ioc 0 ⌊A*x⌋₊,
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ)*
      (Zac P t n:ℂ))/(A*x:ℂ)
theorem Zfb {J:ℕ} (hJ:0 < J)
    (ζ:Fin (J-1) → ℂ) (μ:ℂ)
    (hmean : ∀ A:ℝ,0 < A → Tendsto (Zbg J ζ μ A) atTop (𝓝 0))
    {A:ℝ} (hA:0 < A) {d:ℕ} (hd:0 < d) :
    Tendsto (fun x:ℝ =>
      (∑ n ∈ Ioc 0 ⌊A*x⌋₊,if d ∣ n then
        binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n-μ else 0)/(A*x:ℂ))
      atTop (𝓝 0):=by
  have hdr:(0:ℝ) < d:=by exact_mod_cast hd
  have ht:=(hmean (A/d) (div_pos hA hdr)).const_mul (1/(d:ℂ))
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [Zex J hJ
    (fun i:Fin (J-1) => i.val+1) (fun _ => by omega) ζ hd.ne',
    eventually_gt_atTop (0:ℝ)] with x hinv hx
  rw [ZbU _ _ d hd]
  simp_rw [hinv]
  have hf : ⌊A*x⌋₊/d = ⌊(A/(d:ℝ))*x⌋₊:=by
    rw [← Nat.floor_div_natCast]
    congr 1
    ring
  rw [hf]
  dsimp only [Zbg]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast]
  have hAc:(A:ℂ) ≠ 0:=by exact_mod_cast hA.ne'
  have hxc:(x:ℂ) ≠ 0:=by exact_mod_cast hx.ne'
  have hdc:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  field_simp
theorem Zfc {J:ℕ} (hJ:0 < J)
    (ζ:Fin (J-1) → ℂ) (μ:ℂ)
    (hmean : ∀ A:ℝ,0 < A → Tendsto (Zbg J ζ μ A) atTop (𝓝 0))
    {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime) (t:ℕ → ℝ) {A:ℝ} (hA:0 < A) :
    Tendsto (ZbW J ζ μ P t A) atTop (𝓝 0):=by
  have ht:=tendsto_finsetSum P.powerset (fun S hS =>
    (Zfb hJ ζ μ hmean hA
      (prod_pos (fun p hp => (hP p (mem_powerset.mp hS hp)).pos))).const_mul
        (((∏ p ∈ S,(t p-1):ℝ):ℂ)))
  simp only [mul_zero,sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [] with x
  dsimp only [ZbW]
  rw [Zfa hP]
  rw [sum_div]
  apply sum_congr rfl
  intro S hS
  rw [ZbU _ _ _ (prod_pos (fun p hp => (hP p (mem_powerset.mp hS hp)).pos))]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
noncomputable def Zbt (P:Finset ℕ) (t:ℕ → ℝ) (q:ℕ):ArithmeticFunction ℝ:=
  Zac (P ∪ q.primeFactors) (fun p => if p ∈ q.primeFactors then 0 else t p)
theorem Zfd (P:Finset ℕ) (t:ℕ → ℝ) {q:ℕ} (hq:q ≠ 0) (n:ℕ) :
    Zbt P t q n = if n.Coprime q then Zac P t n else 0:=by
  by_cases hn:n = 0
  · subst n
    simp [Zbt]
  unfold Zbt
  simp only [Zac,ArithmeticFunction.coe_mk,hn,ite_false]
  by_cases hc:n.Coprime q
  · rw [if_pos hc]
    have hd p (hp:p ∈ q.primeFactors) : ¬p ∣ n:=by
      intro hpn
      have hpp:=Nat.mem_primeFactors.mp hp
      exact hpp.1.ne_one (Nat.eq_one_of_dvd_coprimes hc hpn hpp.2.1)
    rw [prod_union_eq_left (fun p hp _ => by simp [hd p hp])]
    apply prod_congr rfl
    intro p _
    by_cases hp:p ∈ q.primeFactors
    · simp [hd p hp]
    · simp [hp]
  · rw [if_neg hc]
    obtain ⟨p,hp,hpn,hpq⟩:=Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpQ:p ∈ q.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpq,hq⟩
    exact prod_eq_zero (mem_union_right P hpQ) (by simp [hpn,hpQ])
theorem Zfe {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (ζ:ι → ℂ) (μ:ℂ) (P:Finset ℕ) (t:ℕ → ℝ)
    {q:ℕ} [NeZero q] (H z:ℝ) :
    ZaT E ζ μ (Zac P t) (1:DirichletCharacter ℂ q) H z =
      ZbB E ζ μ (Zbt P t q) H z:=by
  unfold ZaT ZbB
  congr 1
  apply sum_congr rfl
  intro n _
  rw [Zfd P t (NeZero.ne q)]
  by_cases hc:n.Coprime q
  · rw [if_pos hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc),mul_one]
  · rw [if_neg hc,MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h))]
    simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap FourierTransform
noncomputable def Zae (S:Finset ℕ) (a:ℕ → ℂ) (ξ:ℝ):ℂ:=
  ∑ n ∈ S,(a n/(n:ℂ))*additivePhase (-ξ*Real.log (n:ℝ))
noncomputable def mellinPacket (S:Finset ℕ) (a:ℕ → ℂ) (w:𝓢(ℝ,ℂ)) :
    𝓢(ℝ,ℂ):=
  ∑ n ∈ S,(a n/(n:ℂ)) • w.compSubConstCLM ℂ (Real.log (n:ℝ))
theorem Zff (S:Finset ℕ) (a:ℕ → ℂ) (w:𝓢(ℝ,ℂ)) (v:ℝ) :
    mellinPacket S a w v =
      ∑ n ∈ S,(a n/(n:ℂ))*w (v - Real.log (n:ℝ)):=by
  simp [mellinPacket,smul_eq_mul]
theorem Zfg (w:𝓢(ℝ,ℂ)) (u ξ:ℝ) :
    (𝓕 (w.compSubConstCLM ℂ u):𝓢(ℝ,ℂ)) ξ =
      additivePhase (-ξ*u)*(𝓕 w:𝓢(ℝ,ℂ)) ξ:=by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq]
  change (∫ v:ℝ,Real.fourierChar (-(v*ξ)) • w (v - u)) = _
  rw [← integral_add_right_eq_self (fun v:ℝ =>
    Real.fourierChar (-(v*ξ)) • w (v - u)) u]
  simp only [add_sub_cancel_right]
  have hphase (v:ℝ):Real.fourierChar (-((v+u)*ξ)) =
      Real.fourierChar (-(u*ξ))*Real.fourierChar (-(v*ξ)):=by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hphase,Circle.smul_def,Circle.coe_mul,smul_eq_mul,mul_assoc]
  rw [integral_const_mul]
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq]
  have he:(Real.fourierChar (-(u*ξ)):ℂ) = additivePhase (-ξ*u):=by
    simp only [Real.fourierChar_apply,additivePhase]
    congr 1
    push_cast
    ring
  simp only [Circle.smul_def,he,smul_eq_mul]
theorem ZcK (S:Finset ℕ) (a:ℕ → ℂ) (w:𝓢(ℝ,ℂ)) (ξ:ℝ) :
    (𝓕 (mellinPacket S a w):𝓢(ℝ,ℂ)) ξ =
      (𝓕 w:𝓢(ℝ,ℂ)) ξ*Zae S a ξ:=by
  change (SchwartzMap.fourierTransformCLM ℂ (mellinPacket S a w)) ξ = _
  simp only [mellinPacket,map_sum,map_smul,SchwartzMap.fourierTransformCLM_apply,
    _root_.sum_apply,_root_.smul_apply,smul_eq_mul,
    Zfg,Zae,mul_sum]
  apply sum_congr rfl
  intro n _
  ring
theorem Zfh (S:Finset ℕ) (a:ℕ → ℂ) (w:𝓢(ℝ,ℂ)) :
    (∫ v:ℝ,‖mellinPacket S a w v‖ ^ 2) =
      ∫ ξ:ℝ,‖(𝓕 w:𝓢(ℝ,ℂ)) ξ‖ ^ 2 * ‖Zae S a ξ‖ ^ 2:=by
  rw [← SchwartzMap.integral_norm_sq_fourier (mellinPacket S a w)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by
    dsimp only
    rw [ZcK,norm_mul,mul_pow])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory
open scoped SchwartzMap FourierTransform
noncomputable def ZaE (w:𝓢(ℝ,ℂ)) (δ:ℝ) (hδ:0 < δ) :
    𝓢(ℝ,ℂ):=
  ((δ:ℂ)⁻¹) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 δ hδ.ne')).symm w
theorem ZcL (w:𝓢(ℝ,ℂ)) {δ:ℝ} (hδ:0 < δ) (v:ℝ) :
    ZaE w δ hδ v = w (v/δ)/(δ:ℂ):=by
  simp only [ZaE,smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply_symm,Units.val_inv_eq_inv_val,
    Units.val_mk0,smul_eq_mul,div_eq_mul_inv]
  ring
theorem ZcM (w:𝓢(ℝ,ℂ)) {δ:ℝ} (hδ:0 < δ) (ξ:ℝ) :
    (𝓕 (ZaE w δ hδ):𝓢(ℝ,ℂ)) ξ =
      (𝓕 w:𝓢(ℝ,ℂ)) (δ*ξ):=by
  let F:ℝ → ℂ:=fun v =>
    Complex.exp (((-2*Real.pi*v*ξ:ℝ):ℂ)*Complex.I)*w (v/δ)
  have hchange:=Measure.integral_comp_mul_left F δ
  have hpoint (v:ℝ):F (δ*v) =
      Complex.exp (((-2*Real.pi*v*(δ*ξ):ℝ):ℂ)*Complex.I)*w v:=by
    dsimp [F]
    rw [mul_div_cancel_left₀ v hδ.ne']
    congr 2
    push_cast
    ring
  have hfactor:(|δ⁻¹| : ℝ) = δ⁻¹:=abs_of_pos (inv_pos.mpr hδ)
  simp_rw [hpoint] at hchange
  rw [hfactor] at hchange
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = (δ:ℂ)⁻¹ * ∫ v:ℝ,F v:=by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        dsimp only
        rw [ZcL]
        dsimp [F]
        ring)
    _ = _:=by
      simpa only [smul_eq_mul,Complex.real_smul,Complex.ofReal_inv] using hchange.symm
theorem Zfi (S:Finset ℕ) (a:ℕ → ℂ)
    (w:𝓢(ℝ,ℂ)) {δ:ℝ} (hδ:0 < δ) :
    (∫ v:ℝ,‖mellinPacket S a (ZaE w δ hδ) v‖ ^ 2) =
      ∫ ξ:ℝ,‖(𝓕 w:𝓢(ℝ,ℂ)) (δ*ξ)‖ ^ 2 *
        ‖Zae S a ξ‖ ^ 2:=by
  rw [Zfh]
  simp only [ZcM]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped SchwartzMap
theorem Zfj (w:𝓢(ℝ,ℂ)) :
    ∃ C:ℝ,0 < C ∧ ∀ (n:ℤ) (u:ℝ),(n:ℝ) ≤ u → u ≤ n+1 →
      ‖w u‖ ^ 2 ≤ C/(1 + |(n:ℝ)|)^4:=by
  let C:=2*(SchwartzMap.seminorm ℝ 0 0 w+SchwartzMap.seminorm ℝ 2 0 w)+1
  have hC:0 < C:=by
    dsimp [C]
    positivity
  refine ⟨16*C^2,by positivity,?_⟩
  intro n u hnu hun
  have h0:=SchwartzMap.norm_le_seminorm ℝ w u
  have h2:=SchwartzMap.norm_pow_mul_le_seminorm ℝ w 2 u
  rw [Real.norm_eq_abs] at h2
  have hw:(1 + |u|)^2 * ‖w u‖ ≤ C:=by
    have hh:=mul_nonneg (sq_nonneg (|u| - 1)) (norm_nonneg (w u))
    dsimp [C]
    nlinarith
  have hnu' : |(n:ℝ)| ≤ |u| + 1:=by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self u,neg_abs_le u]
  have hq:0 < 1 + |(n:ℝ)|:=by positivity
  have hrel:(1 + |(n:ℝ)|)^2 ≤ (2*(1 + |u|))^2:=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg u]) 2
  have hprod:(1 + |(n:ℝ)|)^2 * ‖w u‖ ≤ 4*C:=by
    have hh:=mul_le_mul_of_nonneg_right hrel (norm_nonneg (w u))
    nlinarith
  have hs:=pow_le_pow_left₀
    (mul_nonneg (sq_nonneg (1 + |(n:ℝ)|)) (norm_nonneg (w u))) hprod 2
  apply (le_div_iff₀ (pow_pos hq 4)).mpr
  convert! hs using 1 <;> ring
lemma Zfk :
    Summable (fun n:ℤ => 1/(1 + |(n:ℝ)|)^3):=by
  have hs:Summable (fun n:ℕ => 1/(n:ℝ)^3):=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have ht:=(summable_nat_add_iff 1).mpr hs
  apply Summable.of_nat_of_neg
  · apply ht.congr
    intro n
    simp only [Int.cast_natCast,Nat.cast_add,Nat.cast_one,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),add_comm]
  · apply ht.congr
    intro n
    simp only [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.cast_add,Nat.cast_one,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),add_comm]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory
open scoped SchwartzMap
theorem Zfl (w:𝓢(ℝ,ℂ)) :
    ∃ C:ℝ,0 < C ∧ ∀ (F:ℝ → ℂ),Continuous F → ∀ A B:ℝ,
      0 ≤ A → 0 ≤ B →
      Integrable (fun t:ℝ => ‖w t‖ ^ 2 * ‖F t‖ ^ 2) →
      (∀ T:ℝ,1 ≤ T → (∫ t in -T..T,‖F t‖ ^ 2) ≤ A+B*T) →
      (∫ t:ℝ,‖w t‖ ^ 2 * ‖F t‖ ^ 2) ≤ C*(A+B):=by
  obtain ⟨K,hK,hweight⟩:=Zfj w
  let W:ℝ:=∑' n:ℤ,1/(1 + |(n:ℝ)|)^3
  have hW:0 ≤ W:=tsum_nonneg (fun _ => by positivity)
  refine ⟨2*K*W+1,by positivity,?_⟩
  intro F hF A B hA hB hI henergy
  let G:ℝ → ℝ:=fun t => ‖w t‖ ^ 2 * ‖F t‖ ^ 2
  have hG:Continuous G:=(w.continuous.norm.pow 2).mul (hF.norm.pow 2)
  have hcell (n:ℤ) :
      (∫ t in (n:ℝ)..n+1,G t) ≤
        (2*K*(A+B))*(1/(1 + |(n:ℝ)|)^3):=by
    let q:ℝ:=1 + |(n:ℝ)|
    let T:ℝ:=|(n:ℝ)| + 2
    have hq:0 < q:=by dsimp [q]; linarith [abs_nonneg (n:ℝ)]
    have hT:1 ≤ T:=by dsimp [T]; linarith [abs_nonneg (n:ℝ)]
    have hnT : -T ≤ (n:ℝ):=by dsimp [T]; linarith [neg_abs_le (n:ℝ)]
    have hnT' : (n:ℝ)+1 ≤ T:=by dsimp [T]; linarith [le_abs_self (n:ℝ)]
    have hmean:(∫ t in (n:ℝ)..n+1,‖F t‖ ^ 2) ≤ A+B*T:=
      (intervalIntegral.integral_mono_interval hnT (by linarith) hnT'
        (Filter.Eventually.of_forall (fun t => sq_nonneg ‖F t‖))
        ((hF.norm.pow 2).intervalIntegrable (-T) T)).trans (henergy T hT)
    have hlinear:A+B*T ≤ 2*(A+B)*q:=by
      have hq1:1 ≤ q:=by dsimp [q]; linarith [abs_nonneg (n:ℝ)]
      have hAq:=mul_le_mul_of_nonneg_left hq1 hA
      have hBq:=mul_le_mul_of_nonneg_left hq1 hB
      dsimp [q,T] at *
      nlinarith
    calc
      _ ≤ ∫ t in (n:ℝ)..n+1,(K/q^4) * ‖F t‖ ^ 2:=by
        apply intervalIntegral.integral_mono_on (by linarith)
          (hG.intervalIntegrable _ _) ((continuous_const.mul (hF.norm.pow 2)).intervalIntegrable _ _)
        intro t ht
        exact mul_le_mul_of_nonneg_right (hweight n t ht.1 ht.2) (sq_nonneg _)
      _ = (K/q^4)*(∫ t in (n:ℝ)..n+1,‖F t‖ ^ 2):=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (K/q^4)*(A+B*T):=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ ≤ (K/q^4)*(2*(A+B)*q):=
        mul_le_mul_of_nonneg_left hlinear (by positivity)
      _ = _:=by dsimp [q]; field_simp
  have hsum:=hI.hasSum_intervalIntegral 0
  have hsum' : HasSum (fun n:ℤ => ∫ t in (n:ℝ)..n+1,G t) (∫ t,G t):=by
    simpa only [zero_add] using hsum
  have hmajor:=Zfk.mul_left (2*K*(A+B))
  calc
    _ = ∑' n:ℤ,∫ t in (n:ℝ)..n+1,G t:=hsum'.tsum_eq.symm
    _ ≤ ∑' n:ℤ,(2*K*(A+B))*(1/(1 + |(n:ℝ)|)^3):=
      hsum'.summable.tsum_le_tsum hcell hmajor
    _ = (2*K*(A+B))*W:=tsum_mul_left
    _ ≤ (2*K*W+1)*(A+B):=by nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap FourierTransform
theorem ZcN (S:Finset ℕ) (a:ℕ → ℂ) :
    Continuous (Zae S a):=by
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul
    (ZeF.comp (continuous_id.neg.mul_const _))
theorem Zfm (w:𝓢(ℝ,ℂ)) :
    ∃ C:ℝ,0 < C ∧ ∀ (S:Finset ℕ) (a:ℕ → ℂ)
      (δ:ℝ) (hδ:0 < δ),δ ≤ 1 → ∀ A B:ℝ,0 ≤ A → 0 ≤ B →
      (∀ T:ℝ,1 ≤ T →
        (∫ t in -T..T,‖Zae S a t‖ ^ 2) ≤ A+B*T) →
      (∫ v:ℝ,‖mellinPacket S a (ZaE w δ hδ) v‖ ^ 2) ≤
        C*(A+B/δ):=by
  obtain ⟨C,hC,hCbound⟩:=Zfl (𝓕 w:𝓢(ℝ,ℂ))
  refine ⟨C,hC,?_⟩
  intro S a δ hδ hδ1 A B hA hB henergy
  let D:=Zae S a
  let F:ℝ → ℂ:=fun u => D (u/δ)
  let G:ℝ → ℝ:=fun t => ‖(𝓕 w:𝓢(ℝ,ℂ)) (δ*t)‖ ^ 2 * ‖D t‖ ^ 2
  let p:=mellinPacket S a (ZaE w δ hδ)
  have hF:Continuous F:=(ZcN S a).comp (continuous_id.div_const δ)
  have hi:Integrable G:=by
    have hp:=((𝓕 p:𝓢(ℝ,ℂ)).memLp 2).integrable_norm_pow (by norm_num:(2:ℕ) ≠ 0)
    apply hp.congr
    filter_upwards [] with t
    dsimp only [G,p,D]
    rw [ZcK,ZcM,norm_mul,mul_pow]
  have hscaledI:Integrable (fun u:ℝ =>
      ‖(𝓕 w:𝓢(ℝ,ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2):=by
    apply (hi.comp_div hδ.ne').congr
    filter_upwards [] with u
    dsimp only [G,F]
    rw [mul_div_cancel₀ u hδ.ne']
  have hscaled : ∀ T:ℝ,1 ≤ T →
      (∫ u in -T..T,‖F u‖ ^ 2) ≤ δ*A+B*T:=by
    intro T hT
    have hTδ:1 ≤ T/δ:=(le_div_iff₀ hδ).mpr (by linarith)
    change (∫ u in -T..T,‖D (u/δ)‖ ^ 2) ≤ _
    rw [intervalIntegral.integral_comp_div (fun u => ‖D u‖ ^ 2) hδ.ne']
    simp only [smul_eq_mul,neg_div]
    calc
      _ ≤ δ*(A+B*(T/δ)):=mul_le_mul_of_nonneg_left (henergy _ hTδ) hδ.le
      _ = _:=by field_simp
  have hb:=hCbound F hF (δ*A) B (mul_nonneg hδ.le hA) hB hscaledI hscaled
  have hchange:(∫ u:ℝ,‖(𝓕 w:𝓢(ℝ,ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2) =
      δ * ∫ t:ℝ,G t:=by
    have hh:=Measure.integral_comp_div G δ
    simpa only [G,F,mul_div_cancel₀ _ hδ.ne',abs_of_pos hδ,smul_eq_mul] using hh
  rw [Zfi]
  change (∫ t:ℝ,G t) ≤ _
  calc
    _ = (∫ u:ℝ,‖(𝓕 w:𝓢(ℝ,ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2)/δ:=by
      rw [hchange,mul_div_cancel_left₀ _ hδ.ne']
    _ ≤ (C*(δ*A+B))/δ:=div_le_div_of_nonneg_right hb hδ.le
    _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
noncomputable def Zaa (S:Finset ℕ) (a:ℕ → ℂ) (t:ℝ):ℂ:=
  ∑ n ∈ S,(a n/(n:ℂ))*Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)
theorem ZcO (S:Finset ℕ) (a:ℕ → ℂ) (t:ℝ) :
    Zae S a t = Zaa S a (2*Real.pi*t):=by
  unfold Zae Zaa
  apply sum_congr rfl
  intro n _
  congr 1
  unfold additivePhase
  congr 1
  push_cast
  ring
theorem Zfn (S:Finset ℕ) (a:ℕ → ℂ)
    {A B:ℝ} (hA:0 ≤ A) (_hB:0 ≤ B)
    (hbound : ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zaa S a t‖ ^ 2) ≤ A+B*T) :
    ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zae S a t‖ ^ 2) ≤ A+B*T:=by
  intro T hT
  have hp:0 < 2*Real.pi:=by positivity
  have hp1:1 ≤ 2*Real.pi:=by linarith [Real.pi_gt_three]
  have hTp:1 ≤ 2*Real.pi*T:=by nlinarith
  simp_rw [ZcO]
  rw [intervalIntegral.integral_comp_mul_left (f:=fun t => ‖Zaa S a t‖ ^ 2) hp.ne']
  simp only [smul_eq_mul,mul_neg]
  calc
    _ ≤ (2*Real.pi)⁻¹*(A+B*(2*Real.pi*T)):=
      mul_le_mul_of_nonneg_left (hbound _ hTp) (inv_nonneg.mpr hp.le)
    _ = A/(2*Real.pi)+B*T:=by field_simp
    _ ≤ A+B*T:=add_le_add (div_le_self hA hp1) le_rfl
theorem ZcP (a:ℕ → ℂ) {K L N:ℕ}
    (hKL:K ≤ L) (hLN:L ≤ N) (t:ℝ) :
    Zaa (Ioc K N) a t =
      Zaa (Ioc K L) a t+Zaa (Ioc L N) a t:=by
  unfold Zaa
  rw [← Ioc_union_Ioc_eq_Ioc hKL hLN,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
theorem Zfo (a:ℕ → ℂ) (N:ℕ)
    {A B:ℝ} (hA:0 ≤ A) (hB:0 ≤ B)
    (hfirst : ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N)) a t‖ ^ 2) ≤ A+B*T)
    (hsecond : ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zaa (Ioc (2*N) (4*N)) a t‖ ^ 2) ≤ A+B*T) :
    ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zae (Ioc N (4*N)) a t‖ ^ 2) ≤ 4*A+(4*B)*T:=by
  apply Zfn _ _ (by positivity) (by positivity)
  intro T hT
  have hc (S:Finset ℕ):Continuous (Zaa S a):=by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul_const Complex.I))
  have hp (t:ℝ) : ‖Zaa (Ioc N (4*N)) a t‖ ^ 2 ≤
      2 * ‖Zaa (Ioc N (2*N)) a t‖ ^ 2 +
        2 * ‖Zaa (Ioc (2*N) (4*N)) a t‖ ^ 2:=by
    rw [ZcP a (by omega:N ≤ 2*N) (by omega:2*N ≤ 4*N)]
    have hh:=norm_add_le (Zaa (Ioc N (2*N)) a t)
      (Zaa (Ioc (2*N) (4*N)) a t)
    nlinarith [norm_nonneg (Zaa (Ioc N (2*N)) a t),
      norm_nonneg (Zaa (Ioc (2*N) (4*N)) a t),
      norm_nonneg (Zaa (Ioc N (2*N)) a t+Zaa (Ioc (2*N) (4*N)) a t),
      sq_nonneg (‖Zaa (Ioc N (2*N)) a t‖ -
        ‖Zaa (Ioc (2*N) (4*N)) a t‖)]
  have hI (S:Finset ℕ):IntervalIntegrable
      (fun t => ‖Zaa S a t‖ ^ 2) volume (-T) T:=
    ((hc S).norm.pow 2).intervalIntegrable _ _
  have hi:=intervalIntegral.integral_mono (by linarith : -T ≤ T)
    (hI _) (((hI _).const_mul 2).add ((hI _).const_mul 2)) hp
  rw [intervalIntegral.integral_add ((hI _).const_mul 2) ((hI _).const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  nlinarith [hfirst T hT,hsecond T hT]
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
noncomputable def Zaj (f g:ℕ → ℂ) (N:ℕ):ℝ:=
  ∑ p ∈ primesUpTo N,(1 - (f p*conj (g p)).re)/(p:ℝ)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def Zay (P:Finset ℕ) (n:ℕ):ℕ:=
  ∑ p ∈ P,if p ∣ n then 1 else 0
lemma Zfp (P:Finset ℕ)
    (hP : ∀ p ∈ P,Nat.Prime p) (m n:ℕ) (hcop:m.Coprime n) :
    Zay P (m*n) =
      Zay P m+Zay P n:=by
  unfold Zay
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hprime:=hP p hp
  have hboth : ¬(p ∣ m ∧ p ∣ n):=by
    rintro ⟨hm,hn⟩
    exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop hm hn)
  simp only [hprime.dvd_mul]
  by_cases hm:p ∣ m <;> by_cases hn:p ∣ n <;> simp_all
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Set
noncomputable def ZaB (T ω t:ℝ):ℂ:=
  (Real.exp (-|t| / T):ℂ)*Complex.exp ((ω*t:ℝ)*Complex.I)
lemma ZcQ {T:ℝ} (ω:ℝ) {t:ℝ} (ht:0 ≤ t) :
    ZaB T ω t =
      Complex.exp ((((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
  simp only [ZaB,abs_of_nonneg ht,
    Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_one]
  congr 1
  ring
lemma ZcR {T:ℝ} (ω:ℝ) {t:ℝ} (ht:t ≤ 0) :
    ZaB T ω t =
      Complex.exp ((((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
  simp only [ZaB,abs_of_nonpos ht,neg_neg,
    Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_one]
  congr 1
  ring
lemma ZbD {T:ℝ} (hT:0 < T) (ω:ℝ) :
    Integrable (ZaB T ω):=by
  have hr:IntegrableOn (ZaB T ω) (Ioi 0):=by
    apply (integrableOn_exp_mul_complex_Ioi
      (a:=((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (ZcQ ω ht.le).symm
  have hl:IntegrableOn (ZaB T ω) (Iic 0):=by
    apply (integrableOn_exp_mul_complex_Iic
      (a:=((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (ZcR ω ht).symm
  simpa only [Iic_union_Ioi,integrableOn_univ] using hl.union hr
theorem Zfq {T:ℝ} (hT:0 < T) (ω:ℝ) :
    (∫ t:ℝ,ZaB T ω t) =
      ((2*T/(1+T^2*ω^2):ℝ):ℂ):=by
  have hi:=ZbD hT ω
  have hr:(∫ t in Ioi (0:ℝ),ZaB T ω t) =
      -1/(((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I):=by
    calc
      _ = ∫ t in Ioi (0:ℝ),Complex.exp
          ((((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using ZcQ ω ht.le
      _ = _:=by
        simpa using integral_exp_mul_complex_Ioi
          (a:=((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl:(∫ t in Iic (0:ℝ),ZaB T ω t) =
      1/(((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I):=by
    calc
      _ = ∫ t in Iic (0:ℝ),Complex.exp
          ((((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact ZcR ω ht
      _ = _:=by
        simpa using integral_exp_mul_complex_Iic
          (a:=((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)
          (by simpa using one_div_pos.mpr hT) 0
  rw [← integral_add_compl measurableSet_Iic hi,compl_Iic,hl,hr]
  have hTp:(T:ℂ) ≠ 0:=by exact_mod_cast hT.ne'
  have hp:(((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    have he:(1/T:ℝ) = 0:=by simpa using this
    exact (one_div_pos.mpr hT).ne' he
  have hm:(((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    have he : -(1/T:ℝ) = 0:=by simpa using this
    exact (neg_lt_zero.mpr (one_div_pos.mpr hT)).ne he
  have hp1:(1+(T:ℂ)*(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    norm_num at this
  have hm1:(-1+(T:ℂ)*(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    norm_num at this
  have hd:(1+T^2*ω^2:ℝ) ≠ 0:=by positivity
  have hdc:(1+(T:ℂ)^2*(ω:ℂ)^2) ≠ 0:=by exact_mod_cast hd
  push_cast
  field_simp
  ring_nf
  field_simp [hp1,hm1,hdc]
  ring_nf
  simp only [Complex.I_sq]
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped BigOperators
lemma mrt_log_gap {x y N:ℝ} (hx:0 < x) (hxy:x ≤ y) (hyN:y ≤ N) :
    (y - x)/N ≤ Real.log y - Real.log x:=by
  have hy:0 < y:=hx.trans_le hxy
  have hN:0 < N:=hy.trans_le hyN
  have hlog:=Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',inv_div] at hlog
  calc
    (y - x)/N ≤ (y - x)/y:=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyN
    _ = 1 - x/y:=by field_simp
    _ ≤ _:=hlog
lemma Zfr {R:ℝ} (hR:0 < R) (N:ℕ) :
    (∑ k ∈ Ioc 0 N,(1+((k:ℝ)/R)^2)⁻¹) ≤ 2*R+1:=by
  let K:=Nat.ceil R
  let M:=max K N
  have hK:0 < K:=Nat.ceil_pos.mpr hR
  have hRK:R ≤ (K:ℝ):=Nat.le_ceil R
  have hKR:(K:ℝ) < R+1:=Nat.ceil_lt_add_one hR.le
  have hK0:(0:ℝ) < K:=by exact_mod_cast hK
  have hKM:K ≤ M:=le_max_left _ _
  have hsplit:Ioc 0 M = Ioc 0 K ∪ Ioc K M:=by
    ext k
    simp only [mem_Ioc,mem_union]
    omega
  have hd:Disjoint (Ioc 0 K) (Ioc K M):=by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hnear:(∑ k ∈ Ioc 0 K,(1+((k:ℝ)/R)^2)⁻¹) ≤ (K:ℝ):=by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 K,(1:ℝ):=by
        apply sum_le_sum
        intro k _
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((k:ℝ)/R)])
      _ = _:=by simp
  have hfar:(∑ k ∈ Ioc K M,(1+((k:ℝ)/R)^2)⁻¹) ≤ R:=by
    calc
      _ ≤ ∑ k ∈ Ioc K M,R^2*((k:ℝ)^2)⁻¹:=by
        apply sum_le_sum
        intro k hk
        have hk0:(0:ℝ) < k:=by exact_mod_cast (hK.trans (mem_Ioc.mp hk).1)
        calc
          _ ≤ (((k:ℝ)/R)^2)⁻¹:=by
            apply inv_anti₀ (sq_pos_of_pos (div_pos hk0 hR))
            linarith
          _ = _:=by field_simp
      _ = R^2 * ∑ k ∈ Ioc K M,((k:ℝ)^2)⁻¹:=(mul_sum _ _ _).symm
      _ ≤ R^2*((K:ℝ)⁻¹ - (M:ℝ)⁻¹):=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α:=ℝ) hK.ne' hKM)
          (sq_nonneg R)
      _ ≤ R^2*(K:ℝ)⁻¹:=by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ ≤ R:=by
        rw [← div_eq_mul_inv,div_le_iff₀ hK0]
        nlinarith
  calc
    _ ≤ ∑ k ∈ Ioc 0 M,(1+((k:ℝ)/R)^2)⁻¹:=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Ioc] at hk ⊢
        exact ⟨hk.1,hk.2.trans (le_max_right _ _)⟩
      · intro k _ _
        positivity
    _ = (∑ k ∈ Ioc 0 K,(1+((k:ℝ)/R)^2)⁻¹) +
        ∑ k ∈ Ioc K M,(1+((k:ℝ)/R)^2)⁻¹:=by rw [hsplit,sum_union hd]
    _ ≤ (K:ℝ)+R:=add_le_add hnear hfar
    _ ≤ 2*R+1:=by linarith
lemma Zfs (φ:ℕ → ℝ) (hφ : ∀ k,0 ≤ φ k)
    {m N:ℕ} (hm:m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,φ (Nat.dist n m)) ≤
      φ 0+2 * ∑ k ∈ Ioc 0 N,φ k:=by
  have hm':=mem_Ioc.mp hm
  have hsplit:Ioc 0 N = Ioc 0 m ∪ Ioc m N:=by
    ext n
    simp only [mem_Ioc,mem_union]
    omega
  have hd:Disjoint (Ioc 0 m) (Ioc m N):=by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hleft:(∑ n ∈ Ioc 0 m,φ (Nat.dist n m)) = ∑ k ∈ range m,φ k:=by
    apply sum_bij (fun n _ => m - n)
    · intro n hn
      have hn':=mem_Ioc.mp hn
      simp only [mem_range]
      omega
    · intro n hn n' hn' he
      have h1:=mem_Ioc.mp hn
      have h2:=mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk':=mem_range.mp hk
      refine ⟨m - k,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le (mem_Ioc.mp hn).2]
  have hright:(∑ n ∈ Ioc m N,φ (Nat.dist n m)) = ∑ k ∈ Ioc 0 (N - m),φ k:=by
    apply sum_bij (fun n _ => n - m)
    · intro n hn
      have hn':=mem_Ioc.mp hn
      simp only [mem_Ioc]
      omega
    · intro n hn n' hn' he
      have h1:=mem_Ioc.mp hn
      have h2:=mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk':=mem_Ioc.mp hk
      refine ⟨m+k,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le_right (mem_Ioc.mp hn).1.le]
  have hrange:range m = insert 0 (Ioc 0 (m - 1)):=by
    ext k
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  have hzero:0 ∉ Ioc 0 (m - 1):=by simp
  conv_lhs => rw [hsplit,sum_union hd,hleft,hright,hrange,sum_insert hzero]
  have hL:(∑ k ∈ Ioc 0 (m - 1),φ k) ≤ ∑ k ∈ Ioc 0 N,φ k:=by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk':=mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1,by omega⟩
    · intro k _ _
      exact hφ k
  have hR:(∑ k ∈ Ioc 0 (N - m),φ k) ≤ ∑ k ∈ Ioc 0 N,φ k:=by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk':=mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1,by omega⟩
    · intro k _ _
      exact hφ k
  linarith
lemma Zft {m n N:ℕ} (hm:m ∈ Ioc 0 N) (hn:n ∈ Ioc 0 N) :
    (Nat.dist m n:ℝ)/(N:ℝ) ≤ |Real.log (m:ℝ) - Real.log (n:ℝ)|:=by
  have hm':=mem_Ioc.mp hm
  have hn':=mem_Ioc.mp hn
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm'.1
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn'.1
  rcases le_total m n with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast h)))]
    exact mrt_log_gap hm0 (by exact_mod_cast h) (by exact_mod_cast hn'.2)
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast h)))]
    exact mrt_log_gap hn0 (by exact_mod_cast h) (by exact_mod_cast hm'.2)
theorem Zfu {T:ℝ} (hT:0 < T) {N m:ℕ}
    (hm:m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,
      2*T/(1+T^2*(Real.log (m:ℝ) - Real.log (n:ℝ))^2)) ≤
      8*(T+(N:ℝ)):=by
  have hN:(0:ℝ) < N:=by exact_mod_cast (mem_Ioc.mp hm).1.trans_le (mem_Ioc.mp hm).2
  let R:=(N:ℝ)/T
  have hR:0 < R:=div_pos hN hT
  have hterm (n:ℕ) (hn:n ∈ Ioc 0 N) :
      2*T/(1+T^2*(Real.log (m:ℝ) - Real.log (n:ℝ))^2) ≤
      2*T*(1+((Nat.dist n m:ℝ)/R)^2)⁻¹:=by
    have hgap:=Zft hn hm
    rw [abs_sub_comm] at hgap
    have hsq:((Nat.dist n m:ℝ)/(N:ℝ))^2 ≤
        (Real.log (m:ℝ) - Real.log (n:ℝ))^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hgap 2
    have he:((Nat.dist n m:ℝ)/R)^2 =
        T^2*((Nat.dist n m:ℝ)/(N:ℝ))^2:=by
      dsimp only [R]
      field_simp
    rw [he,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (sq_nonneg T))
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,2*T*(1+((Nat.dist n m:ℝ)/R)^2)⁻¹:=
      sum_le_sum hterm
    _ = 2*T * ∑ n ∈ Ioc 0 N,(1+((Nat.dist n m:ℝ)/R)^2)⁻¹:=
      (mul_sum _ _ _).symm
    _ ≤ 2*T*(1+2*(2*R+1)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd:=Zfs (fun k => (1+((k:ℝ)/R)^2)⁻¹)
        (fun _ => by positivity) hm
      have hd' : (∑ n ∈ Ioc 0 N,(1+((Nat.dist n m:ℝ)/R)^2)⁻¹) ≤
          1+2 * ∑ k ∈ Ioc 0 N,(1+((k:ℝ)/R)^2)⁻¹:=by
        simpa only [Nat.cast_zero,zero_div,zero_pow (by decide:2 ≠ 0),add_zero,
          inv_one] using hd
      exact hd'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Zfr hR N)
          (by norm_num:(0:ℝ) ≤ 2)))
    _ ≤ 8*(T+(N:ℝ)):=by
      dsimp only [R]
      have hc:T*((N:ℝ)/T) = N:=mul_div_cancel₀ _ hT.ne'
      nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate
noncomputable def Zak {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) (t:ℝ):ℂ:=
  ∑ i ∈ S,a i*Complex.exp ((freq i*t:ℝ)*Complex.I)
lemma Zfv (x y:ℝ) :
    Complex.exp ((x:ℂ)*Complex.I) *
        conj (Complex.exp ((y:ℂ)*Complex.I)) =
      Complex.exp (((x - y:ℝ):ℂ)*Complex.I):=by
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,conj_ofReal,conj_I,ofReal_sub]
  ring
lemma ZcS {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) (T t:ℝ) :
    ((Real.exp (-|t| / T) * ‖Zak S a freq t‖ ^ 2:ℝ):ℂ) =
      ∑ i ∈ S,∑ j ∈ S,
        (a i*conj (a j))*ZaB T (freq i - freq j) t:=by
  rw [ofReal_mul,ofReal_pow,← Complex.mul_conj']
  simp only [Zak,map_sum,sum_mul,mul_sum]
  rw [sum_comm (s:=S) (t:=S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp:=Zfv (freq i*t) (freq j*t)
  have he:(((freq i - freq j)*t:ℝ):ℂ)*Complex.I =
      ((freq i*t - freq j*t:ℝ):ℂ)*Complex.I:=by congr 1; push_cast; ring
  dsimp only [ZaB]
  rw [he,← hp]
  ring
lemma Zfw {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    Integrable (fun t:ℝ => Real.exp (-|t| / T) *
      ‖Zak S a freq t‖ ^ 2):=by
  have hi:Integrable (fun t:ℝ => ∑ i ∈ S,∑ j ∈ S,
      (a i*conj (a j))*ZaB T (freq i - freq j) t):=by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (ZbD hT (freq i - freq j)).const_mul _
  have he:(fun t:ℝ => ∑ i ∈ S,∑ j ∈ S,
      (a i*conj (a j))*ZaB T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖Zak S a freq t‖ ^ 2:ℝ):ℂ):=by
    funext t
    exact (ZcS S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex,ofReal_re] using hi.re
theorem Zfx {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖Zak S a freq t‖ ^ 2) =
      ∑ i ∈ S,∑ j ∈ S,(a i*conj (a j)).re *
        (2*T/(1+T^2*(freq i - freq j)^2)):=by
  have he:(∫ t:ℝ,((Real.exp (-|t| / T) *
      ‖Zak S a freq t‖ ^ 2:ℝ):ℂ)) =
      ∑ i ∈ S,∑ j ∈ S,(a i*conj (a j)) *
        ((2*T/(1+T^2*(freq i - freq j)^2):ℝ):ℂ):=by
    simp_rw [ZcS]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul,Zfq hT]
      · intro j _
        exact (ZbD hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (ZbD hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr:=congrArg Complex.re he
  simpa only [ofReal_re,Complex.re_sum,mul_re,ofReal_im,mul_zero,sub_zero] using hr
lemma Zfy {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖Zak S a freq t‖ ^ 2) ≤
      ∑ i ∈ S,∑ j ∈ S,‖a i‖ * ‖a j‖ *
        (2*T/(1+T^2*(freq i - freq j)^2)):=by
  rw [Zfx S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul,norm_conj] using Complex.re_le_norm (a i*conj (a j))
lemma Zfz {ι:Type*} (S:Finset ι) (K:ι → ι → ℝ)
    (v:ι → ℝ) (C:ℝ) (hK : ∀ i ∈ S,∀ j ∈ S,0 ≤ K i j)
    (hsymm : ∀ i ∈ S,∀ j ∈ S,K i j = K j i)
    (hrow : ∀ i ∈ S,∑ j ∈ S,K i j ≤ C) :
    (∑ i ∈ S,∑ j ∈ S,v i*v j*K i j) ≤ C * ∑ i ∈ S,(v i)^2:=by
  have he:(∑ i ∈ S,∑ j ∈ S,((v i)^2+(v j)^2)/2*K i j) =
      ∑ i ∈ S,(v i)^2 * ∑ j ∈ S,K i j:=by
    simp only [add_div,add_mul,sum_add_distrib]
    rw [sum_comm (s:=S) (t:=S) (f:=fun i j => (v j)^2/2*K i j)]
    simp only [← mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hk:(∑ j ∈ S,K j i) = ∑ j ∈ S,K i j:=
      sum_congr rfl fun j hj => hsymm j hj i hi
    rw [hk]
    ring
  calc
    _ ≤ ∑ i ∈ S,∑ j ∈ S,((v i)^2+(v j)^2)/2*K i j:=by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hK i hi j hj)
      nlinarith [sq_nonneg (v i - v j)]
    _ = _:=he
    _ ≤ ∑ i ∈ S,(v i)^2*C:=by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _:=by rw [← sum_mul,mul_comm]
theorem ZfA {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T C:ℝ} (hT:0 < T)
    (hrow : ∀ i ∈ S,(∑ j ∈ S,2*T/(1+T^2*(freq i - freq j)^2)) ≤ C) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖Zak S a freq t‖ ^ 2) ≤
      C * ∑ i ∈ S,‖a i‖ ^ 2:=by
  apply (Zfy S a freq hT).trans
  apply Zfz S _ (fun i => ‖a i‖) C
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j)^2 = (freq j - freq i)^2 by ring]
lemma ZcT {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ):Continuous (Zak S a freq):=by
  unfold Zak
  fun_prop
lemma ZfB {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zak S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t:ℝ,Real.exp (-|t| / T) *
        ‖Zak S a freq t‖ ^ 2:=by
  have hf:=(ZcT S a freq).norm.pow 2
  have hi:=Zfw S a freq hT
  have hc:Continuous (fun t:ℝ => Real.exp (-|t| / T) *
      ‖Zak S a freq t‖ ^ 2):=by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T ≤ T:=by linarith
  calc
    _ ≤ ∫ t in -T..T,Real.exp 1*(Real.exp (-|t| / T) *
        ‖Zak S a freq t‖ ^ 2):=by
      apply intervalIntegral.integral_mono_on hb (hf.intervalIntegrable (-T) T)
        ((continuous_const.mul hc).intervalIntegrable (-T) T)
      intro t ht
      have hat : |t| ≤ T:=abs_le.mpr ht
      have hh:0 ≤ 1 + -|t| / T:=by
        have:=(div_le_one hT).mpr hat
        rw [neg_div]
        linarith
      have he:1 ≤ Real.exp 1*Real.exp (-|t| / T):=by
        rw [← Real.exp_add]
        exact Real.one_le_exp hh
      change ‖Zak S a freq t‖ ^ 2 ≤
        Real.exp 1*(Real.exp (-|t| / T) * ‖Zak S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖Zak S a freq t‖]
    _ = Real.exp 1 * ∫ t in -T..T,Real.exp (-|t| / T) *
        ‖Zak S a freq t‖ ^ 2:=intervalIntegral.integral_const_mul _ _
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by positivity)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Finset
open scoped BigOperators
theorem ZfC (S:Finset ℕ) {N:ℕ}
    (hS:S ⊆ Ioc 0 N) (a:ℕ → ℂ) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,
      ‖Zak S a (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      8*Real.exp 1*(T+(N:ℝ)) * ∑ n ∈ S,‖a n‖ ^ 2:=by
  have hrow : ∀ m ∈ S,
      (∑ n ∈ S,2*T /
        (1+T^2*(-Real.log (m:ℝ) - -Real.log (n:ℝ))^2)) ≤
          8*(T+(N:ℝ)):=by
    intro m hm
    calc
      _ ≤ ∑ n ∈ Ioc 0 N,2*T /
          (1+T^2*(-Real.log (m:ℝ) - -Real.log (n:ℝ))^2):=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Ioc 0 N,2*T /
          (1+T^2*(Real.log (m:ℝ) - Real.log (n:ℝ))^2):=by
        apply sum_congr rfl
        intro n _
        have he (a b:ℝ):(-a - -b)^2 = (a - b)^2:=by ring
        simp only [he]
      _ ≤ _:=Zfu hT (hS hm)
  calc
    _ ≤ Real.exp 1 * ∫ t:ℝ,Real.exp (-|t| / T) *
        ‖Zak S a (fun n => -Real.log (n:ℝ)) t‖ ^ 2:=
      ZfB _ _ _ hT
    _ ≤ Real.exp 1*(8*(T+(N:ℝ)) * ∑ n ∈ S,‖a n‖ ^ 2):=
      mul_le_mul_of_nonneg_left (ZfA _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _:=by ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def ZbX (F:ℕ → ℂ) (n:ℕ) (t:ℝ):ℂ:=
  F n/(n:ℂ)*Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)
noncomputable def ZaU (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) (a t:ℝ):ℂ:=
  ∑ m ∈ Icc 1 (4*N),
    if (N:ℝ) < a*m ∧ a*m ≤ 2*N then
      ZbX F m t/((Zay P m+1:ℕ):ℂ)
    else 0
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable def Zad (t:ℝ) (n:ℕ):ℂ:=
  Complex.exp (((t*Real.log (n:ℝ):ℝ):ℂ)*Complex.I)
lemma ZbY (t:ℝ) (n:ℕ) :
    ‖Zad t n‖ = 1:=by
  exact Complex.norm_exp_ofReal_mul_I _
theorem ZfD (b twist:ℕ → ℂ) (mask:ℕ → ℝ) (N:ℕ)
    (hb : ∀ p ∈ primesUpTo N,‖b p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N,‖twist p‖ ≤ 1)
    (hmask : ∀ p ∈ primesUpTo N,0 ≤ mask p ∧ mask p ≤ 1) :
    Zaj b twist N ≤
      2*Zaj (fun p => b p*(mask p:ℂ)) twist N:=by
  unfold Zaj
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
lemma ZbE (P:Finset ℕ) (n:ℕ) :
    0 ≤ mrtPrimeMask P n ∧ mrtPrimeMask P n ≤ 1:=by
  unfold mrtPrimeMask
  split_ifs <;> norm_num
lemma ZfE (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (m n:ℕ) :
    mrtPrimeAvoids P (m*n) ↔ mrtPrimeAvoids P m ∧ mrtPrimeAvoids P n:=by
  simp only [mrtPrimeAvoids]
  constructor
  · intro h
    exact ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
      fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩
  · rintro ⟨hm,hn⟩ p hp hdiv
    exact ((hP p hp).dvd_mul.mp hdiv).elim (hm p hp) (hn p hp)
lemma ZfF (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (m n:ℕ) :
    mrtPrimeMask P (m*n) = mrtPrimeMask P m*mrtPrimeMask P n:=by
  simp only [mrtPrimeMask,ZfE P hP]
  by_cases hm:mrtPrimeAvoids P m <;> by_cases hn:mrtPrimeAvoids P n <;> simp [hm,hn]
lemma ZfG (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    mrtPrimeMask P 1 = 1:=by
  unfold mrtPrimeMask
  apply if_pos
  intro p hp hdiv
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma ZbZ {F:ℝ → ℂ} (hF:Continuous F)
    {T:ℝ} (hT:0 ≤ T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    IntegrableOn (fun t => ‖F t‖ ^ 2) E:=by
  have hi:IntegrableOn (fun t => ‖F t‖ ^ 2) (Set.Ioc (-T) T):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hF.norm.pow 2).intervalIntegrable _ _)
  exact hi.mono_set hE
lemma ZfH {F:ℝ → ℂ} (hF:Continuous F)
    {T:ℝ} (hT:0 ≤ T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖F t‖ ^ 2) ≤ ∫ t in -T..T,‖F t‖ ^ 2:=by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact setIntegral_mono_set
    (ZbZ hF hT (Set.Subset.refl _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def mrtCountMask (P:Finset ℕ) (u:ℝ) (n:ℕ):ℝ:=
  u^Zay P n
lemma ZfI (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) :
    Zay P 1 = 0:=by
  unfold Zay
  apply sum_eq_zero
  intro p hp
  apply if_neg
  intro hd
  exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one hd)
lemma ZfJ (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (u:ℝ) :
    mrtCountMask P u 1 = 1:=by
  simp only [mrtCountMask,ZfI P hP,pow_zero]
lemma ZfK (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (u:ℝ) (m n:ℕ) (hcop:m.Coprime n) :
    mrtCountMask P u (m*n) = mrtCountMask P u m*mrtCountMask P u n:=by
  simp only [mrtCountMask,Zfp P hP m n hcop,pow_add]
lemma ZbF (P:Finset ℕ) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) (n:ℕ) :
    0 ≤ mrtCountMask P u n ∧ mrtCountMask P u n ≤ 1:=
  ⟨pow_nonneg hu _,pow_le_one₀ hu hu1⟩
noncomputable def Zal (F:ℕ → ℂ) (P:Finset ℕ)
    (u:ℝ) (n:ℕ):ℂ:=F n*(mrtCountMask P u n:ℂ)
lemma Multiplicative.Zal {F:ℕ → ℂ} (hF:Multiplicative F)
    (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (u:ℝ) :
    Multiplicative (Zal F P u):=by
  intro m n hm hn hcop
  simp only [TwoPointCorrelations.Zal,hF m n hm hn hcop,
    ZfK P hP u m n hcop,Complex.ofReal_mul]
  ring
lemma OneBounded.Zal {F:ℕ → ℂ} (hF:OneBounded F)
    (P:Finset ℕ) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) :
    OneBounded (Zal F P u):=by
  intro n hn
  rw [TwoPointCorrelations.Zal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ZbF P hu hu1 n).1]
  exact (mul_le_mul (hF n hn) (ZbF P hu hu1 n).2
    (ZbF P hu hu1 n).1 zero_le_one).trans_eq (mul_one 1)
lemma ZfL (P:Finset ℕ) (n:ℕ) :
    (∫ u in (0:ℝ)..1,mrtCountMask P u n) =
      1/((Zay P n:ℝ)+1):=by
  simp [mrtCountMask,integral_pow]
lemma ZfM (F:ℕ → ℂ) (P:Finset ℕ) (n:ℕ) :
    (∫ u in (0:ℝ)..1,Zal F P u n) =
      F n/((Zay P n:ℂ)+1):=by
  simp only [Zal,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,ZfL,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast]
  ring
theorem ZfN (S P:Finset ℕ) (a:ℕ → ℂ) :
    (∑ n ∈ S,a n/((Zay P n:ℂ)+1)) =
      ∫ u in (0:ℝ)..1,∑ n ∈ S,Zal a P u n:=by
  have hc (n:ℕ):Continuous (fun u:ℝ => Zal a P u n):=by
    unfold Zal mrtCountMask
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hc n).intervalIntegrable _ _)]
  exact sum_congr rfl (fun n _ => (ZfM a P n).symm)
theorem ZfO (S P:Finset ℕ) (a:ℕ → ℂ)
    (B:ℝ) (hB : ∀ u:ℝ,0 ≤ u → u ≤ 1 →
      ‖∑ n ∈ S,Zal a P u n‖ ≤ B) :
    ‖∑ n ∈ S,a n/((Zay P n:ℂ)+1)‖ ≤ B:=by
  rw [ZfN]
  have hb:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=B)
    (f:=fun u => ∑ n ∈ S,Zal a P u n) (fun u hu => by
      rw [Set.uIoc_of_le (by norm_num:(0:ℝ) ≤ 1)] at hu
      exact hB u hu.1.le hu.2)
  simpa using hb
theorem ZfP (F twist:ℕ → ℂ) (Q P:Finset ℕ)
    {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) (N:ℕ)
    (hF : ∀ p ∈ primesUpTo N,‖F p‖ ≤ 1)
    (htwist : ∀ p ∈ primesUpTo N,‖twist p‖ ≤ 1) :
    Zaj F twist N ≤ 2*Zaj
      (Zal (fun n => F n*(mrtPrimeMask Q n:ℂ)) P u) twist N:=by
  have hm (p:ℕ):0 ≤ mrtPrimeMask Q p*mrtCountMask P u p ∧
      mrtPrimeMask Q p*mrtCountMask P u p ≤ 1:=by
    have hq:=ZbE Q p
    have hp:=ZbF P hu hu1 p
    exact ⟨mul_nonneg hq.1 hp.1,
      (mul_le_mul hq.2 hp.2 hp.1 zero_le_one).trans_eq (mul_one 1)⟩
  have hb:=ZfD F twist
    (fun n => mrtPrimeMask Q n*mrtCountMask P u n) N hF htwist (fun p _ => hm p)
  convert! hb using 1
  congr 2
  funext n
  simp only [Zal,Complex.ofReal_mul,mul_assoc]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
def residueCount {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ) (r:ZMod D):ℕ:=
  ∑ j ∈ Finset.range N,if A+(j:ZMod D) = r then 1 else 0
lemma ZcU {D:ℕ} [NeZero D] (A:ZMod D) (M N:ℕ) (r:ZMod D) :
    residueCount A (M+N) r = residueCount A M r+residueCount (A+(M:ZMod D)) N r:=by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add,add_assoc]
lemma ZfQ {D:ℕ} [NeZero D] (A r:ZMod D) :
    residueCount A D r = 1:=by
  unfold residueCount
  rw [← Fin.sum_univ_eq_sum_range]
  let e:Fin D ≃ ZMod D:=
    { toFun:=fun i => (i.val:ZMod D)
      invFun:=fun z => ⟨z.val,z.val_lt⟩
      left_inv:=fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv:=fun z => ZMod.natCast_zmod_val z }
  change (∑ i:Fin D,(fun z:ZMod D => if A+z = r then (1:ℕ) else 0) (e i)) = 1
  rw [e.sum_comp (fun z:ZMod D => if A+z = r then (1:ℕ) else 0)]
  have htest (j:ZMod D):A+j = r ↔ j = r - A:=by
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      simpa [add_comm] using h
    · intro h
      rw [h]
      ring
  simp_rw [htest]
  simp
lemma ZfR {D:ℕ} [NeZero D] (A r:ZMod D) (k:ℕ) :
    residueCount A (D*k) r = k:=by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ,ZcU,ih,ZfQ]
lemma ZfS {D:ℕ} [NeZero D] (A r:ZMod D) (N:ℕ)
    (hN:N ≤ D):residueCount A N r = if (r - A).val < N then 1 else 0:=by
  unfold residueCount
  have htest (j:ℕ) (hj:j ∈ Finset.range N) :
      A+(j:ZMod D) = r ↔ j = (r - A).val:=by
    have hjD:j < D:=(Finset.mem_range.mp hj).trans_le hN
    constructor
    · intro h
      have heq:(j:ZMod D) = r - A:=by
        apply eq_sub_iff_add_eq.mpr
        simpa [add_comm] using h
      have hv:=congrArg ZMod.val heq
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hjD] using hv
    · intro h
      rw [h,ZMod.natCast_zmod_val]
      ring
  calc
    (∑ j ∈ Finset.range N,if A+(j:ZMod D) = r then 1 else 0) =
        ∑ j ∈ Finset.range N,if j = (r - A).val then 1 else 0:=by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [htest j hj]
    _ = if (r - A).val < N then 1 else 0:=by simp
theorem ZfT {D:ℕ} [NeZero D] (A r:ZMod D) (N:ℕ) :
    residueCount A N r = N/D+if (r - A).val < N % D then 1 else 0:=by
  have hsplit:=ZcU A (D*(N/D)) (N % D) r
  have hN:D*(N/D)+N % D = N:=Nat.div_add_mod N D
  rw [hN,ZfR] at hsplit
  simpa only [Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
    ZfS A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem ZfU {D:ℕ} [NeZero D] (A r:ZMod D) (N:ℕ) :
    |(residueCount A N r:ℝ) - (N:ℝ)/D| ≤ 1:=by
  have hD:(0:ℝ) < D:=by exact_mod_cast NeZero.pos D
  have hrem₀:(0:ℝ) ≤ ((N % D:ℕ):ℝ):=by positivity
  have hrem₁:((N % D:ℕ):ℝ) < D:=by exact_mod_cast Nat.mod_lt N (NeZero.pos D)
  have hdiv₀:(0:ℝ) ≤ ((N % D:ℕ):ℝ)/D:=div_nonneg hrem₀ hD.le
  have hdiv₁:((N % D:ℕ):ℝ)/D < 1:=(div_lt_one hD).mpr hrem₁
  have hquot:(N:ℝ)/D = (N/D:ℕ)+((N % D:ℕ):ℝ)/D:=by
    have hN:(N:ℝ) = (D:ℝ)*(N/D:ℕ)+(N % D:ℕ):=by
      exact_mod_cast (Nat.div_add_mod N D).symm
    apply (div_eq_iff hD.ne').mpr
    field_simp
    nlinarith [hN]
  rw [ZfT,Nat.cast_add,hquot]
  split_ifs <;> simp only [Nat.cast_one,Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def ZaJ {D:ℕ} [NeZero D] (A:ZMod D)
    (N:ℕ) (r:ZMod D):ℝ:=(residueCount A N r:ℝ)/N
lemma ZfV {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ) :
    ∑ r:ZMod D,residueCount A N r = N:=by
  unfold residueCount
  rw [Finset.sum_comm]
  simp
lemma ZfW {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ) (hN:0 < N) :
    ∑ r:ZMod D,ZaJ A N r = 1:=by
  have hN' : (N:ℝ) ≠ 0:=by exact_mod_cast Nat.ne_of_gt hN
  simp only [ZaJ,← Finset.sum_div,← Nat.cast_sum,ZfV]
  exact div_self hN'
lemma ZfX {D:ℕ} [NeZero D] (A r:ZMod D)
    (N:ℕ) (hN:0 < N) : |ZaJ A N r - 1/(D:ℝ)| ≤ 1/(N:ℝ):=by
  have hN' : (0:ℝ) < N:=by exact_mod_cast hN
  have hD' : (D:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne D
  have heq:ZaJ A N r - 1/(D:ℝ) =
      ((residueCount A N r:ℝ) - (N:ℝ)/D)/N:=by
    unfold ZaJ
    field_simp
  rw [heq,abs_div,abs_of_pos hN']
  exact div_le_div_of_nonneg_right (ZfU A r N) hN'.le
noncomputable def ZcV {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ):ℝ:=
  (∑ r:ZMod D,|ZaJ A N r - 1/(D:ℝ)|)/2
theorem ZfY {D:ℕ} [NeZero D] (A:ZMod D)
    (N:ℕ) (hN:0 < N):ZcV A N ≤ (D:ℝ)/(2*N):=by
  unfold ZcV
  have hsum:(∑ r:ZMod D,|ZaJ A N r - 1/(D:ℝ)|) ≤
      (D:ℝ)/N:=by
    calc
      (∑ r:ZMod D,|ZaJ A N r - 1/(D:ℝ)|) ≤
          ∑ _r:ZMod D,1/(N:ℝ):=
        Finset.sum_le_sum (fun r _ => ZfX A r N hN)
      _ = (D:ℝ)/N:=by simp [ZMod.card,nsmul_eq_mul,div_eq_mul_inv]
  have:=div_le_div_of_nonneg_right hsum (by norm_num:(0:ℝ) ≤ 2)
  convert! this using 1
  ring
end TwoPointCorrelations
end OAI

namespace OAI
open Finset
namespace TwoPointCorrelations
noncomputable def Zbu {α:Type*} [Fintype α] (f g:α → ℝ):ℝ:=
  (∑ x,|f x - g x|)/2
lemma ZfZ {α:Type*} [Fintype α]
    (f g u:α → ℝ) (hu : ∀ x,|u x| ≤ 1) :
    |(∑ x,f x*u x) - ∑ x,g x*u x| ≤ 2*Zbu f g:=by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x,(f x*u x - g x*u x)| = |∑ x,(f x - g x)*u x|:=by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x,|(f x - g x)*u x|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x,|f x - g x|:=by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu x)
    _ = 2*Zbu f g:=by unfold Zbu; ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
structure FiniteLaw (α:Type*) [Fintype α] where
  weight:α → ℝ
  nonneg : ∀ x,0 ≤ weight x
  total : ∑ x,weight x = 1
namespace FiniteLaw
variable {α β ι:Type*} [Fintype α] [Fintype β] [Fintype ι]
noncomputable def average (μ:FiniteLaw α) (f:α → ℝ):ℝ:=
  ∑ x,μ.weight x*f x
noncomputable def probability (μ:FiniteLaw α) (E:α → Prop):ℝ:=by
  classical
  exact μ.average (fun x => if E x then 1 else 0)
lemma average_mono (μ:FiniteLaw α) {f g:α → ℝ} (h : ∀ x,f x ≤ g x) :
    μ.average f ≤ μ.average g:=sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
end FiniteLaw
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zam (D:ℕ) [NeZero D] : FiniteLaw (ZMod D) where
  weight _:=1/D
  nonneg _:=by positivity
  total:=by simp [ZMod.card,nsmul_eq_mul,NeZero.ne D]
noncomputable def ZaV {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N):FiniteLaw (ZMod D) where
  weight:=ZaJ A N
  nonneg _:=by unfold ZaJ; positivity
  total:=ZfW A N hN
lemma Zga {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) :
    Zbu (ZaV A N hN).weight (Zam D).weight ≤
      (D:ℝ)/(2*N):=
  ZfY A N hN
lemma Zgb {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) (f:ZMod D → ℝ) :
    (ZaV A N hN).average f =
      (∑ j ∈ range N,f (A+(j:ZMod D)))/N:=by
  unfold FiniteLaw.average ZaV ZaJ residueCount
  simp only [div_mul_eq_mul_div,← sum_div,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,one_mul,zero_mul]
  simp
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zgc (D:ℕ) [NeZero D] :
    (Zam D).probability (fun x => x = 0) = 1/(D:ℝ):=by
  simp [FiniteLaw.probability,FiniteLaw.average,Zam]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zgd {ι:Type*} [Fintype ι] (ν:ι → ℝ)
    (hν : ∀ i,ν i ≤ 1) :
    (∏ i,(1 - ν i)) ≤ Real.exp (-(∑ i,ν i)):=by
  calc
    _ ≤ ∏ i,Real.exp (-ν i):=by
      apply Finset.prod_le_prod
      · intro i _
        exact sub_nonneg.mpr (hν i)
      · intro i _
        have hh:=Real.add_one_le_exp (-ν i)
        linarith
    _ = Real.exp (∑ i,-ν i):=(Real.exp_sum univ _).symm
    _ = _:=by rw [sum_neg_distrib]
theorem Zge (P:Finset ℕ) (hP : ∀ p ∈ P,2 ≤ p) :
    (∏ p ∈ P,(1 - 1/(p:ℝ))) ≤ Real.exp (-(∑ p ∈ P,1/(p:ℝ))):=by
  have hp (p:P):1/(p:ℝ) ≤ 1:=by
    have hpr:(2:ℝ) ≤ (p:ℕ):=by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith:(0:ℝ) < (p:ℕ))).mpr (by linarith)
  have hh:=Zgd (fun p:P => 1/(p:ℝ)) hp
  rw [← prod_subtype (p:=fun p:ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1 - 1/(p:ℝ)),
    ← sum_subtype (p:=fun p:ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => 1/(p:ℝ))] at hh
  exact hh
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def Zai (y:ℝ):Finset ℕ:=(Iic ⌊y⌋₊).filter Nat.Prime
def PrimeReciprocalInput:Prop:=
  ∃ C:ℝ,∀ y:ℝ,2 ≤ y →
    |(∑ p ∈ Zai y,1/(p:ℝ)) - Real.log (Real.log y)| ≤ C
lemma ZcW (y:ℝ) (p:ℕ) (hp:p ∈ Zai y) :
    Nat.Prime p:=(mem_filter.mp hp).2
lemma Zgf (y:ℝ) (hy:0 ≤ y) (p:ℕ)
    (hp:p ∈ Zai y):(p:ℝ) ≤ y:=by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
lemma Zgg (y:ℝ) (hy:0 ≤ y) :
    ((Zai y).card:ℝ) ≤ y:=by
  have hs:Zai y ⊆ Icc 1 ⌊y⌋₊:=by
    intro p hp
    exact mem_Icc.mpr ⟨(ZcW y p hp).pos,
      mem_Iic.mp (mem_filter.mp hp).1⟩
  have hc:(Zai y).card ≤ ⌊y⌋₊:=by
    simpa using card_le_card hs
  exact (show ((Zai y).card:ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le hy)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
lemma Zgh (x:ℝ) :
    Zai x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime:=by
  ext p
  simp only [Zai,mem_filter,mem_Iic,mem_Ioc]
  constructor
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,hp⟩,hprime⟩
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨hp,hprime⟩
theorem ZcX:PrimeReciprocalInput:=by
  obtain ⟨C,hC⟩:=Erdos970.Mertens.ZcC
  refine ⟨C,fun x hx => ?_⟩
  rw [Zgh]
  exact hC x hx
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q:ℝ):Finset ℕ:=
  Zai Q \ Zai P
lemma Zgi {P Q:ℝ} (hPQ:P ≤ Q) :
    Zai P ⊆ Zai Q:=by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp,hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)),hprime⟩
lemma Zca {P Q:ℝ} {p:ℕ} (hp:p ∈ mrtPrimeBand P Q):p.Prime:=
  ZcW Q p (Finset.mem_sdiff.mp hp).1
lemma Zgj {P Q:ℝ} (hP:0 ≤ P) (hQ:0 ≤ Q)
    {p:ℕ} (hp:p ∈ mrtPrimeBand P Q):P < p ∧ (p:ℝ) ≤ Q:=by
  have hpQ:=(Finset.mem_sdiff.mp hp).1
  have hpP:=(Finset.mem_sdiff.mp hp).2
  refine ⟨?_,Zgf Q hQ p hpQ⟩
  by_contra hnot
  have hple:(p:ℝ) ≤ P:=le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    Zca hp⟩)
lemma Zgk {P Q:ℝ} (hPQ:P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) =
      (∑ p ∈ Zai Q,1/(p:ℝ)) -
        ∑ p ∈ Zai P,1/(p:ℝ):=by
  exact sum_sdiff_eq_sub (f:=fun p:ℕ => (1:ℝ)/p) (Zgi hPQ)
theorem ZcY : ∃ C:ℝ,0 ≤ C ∧
    ∀ P Q:ℝ,2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C:=by
  obtain ⟨C,hC⟩:=ZcX
  have hC0:0 ≤ C:=(abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2*C,by positivity,?_⟩
  intro P Q hP hPQ
  rw [Zgk hPQ]
  have hQ:=hP.trans hPQ
  have he:(∑ p ∈ Zai Q,1/(p:ℝ)) -
      (∑ p ∈ Zai P,1/(p:ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ Zai Q,1/(p:ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ Zai P,1/(p:ℝ)) - Real.log (Real.log P)):=by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ,hC P hP])
theorem Zgl : ∃ C:ℝ,0 < C ∧
    ∀ P Q:ℝ,2 ≤ P → P ≤ Q →
      Real.exp (-(∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ))) ≤
        C*Real.log P/Real.log Q:=by
  obtain ⟨C,hC0,hC⟩:=ZcY
  refine ⟨Real.exp C,Real.exp_pos C,?_⟩
  intro P Q hP hPQ
  have hP1:1 < P:=lt_of_lt_of_le (by norm_num) hP
  have hQ1:1 < Q:=hP1.trans_le hPQ
  have hm:=(abs_le.mp (hC P Q hP hPQ)).1
  calc
    _ ≤ Real.exp (C+Real.log (Real.log P) - Real.log (Real.log Q)):=by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _:=by
      rw [Real.exp_sub,Real.exp_add,Real.exp_log (Real.log_pos hP1),
        Real.exp_log (Real.log_pos hQ1)]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zgm (N:ℕ):Zai (N:ℝ) = primesUpTo N:=by
  ext p
  simp only [Zai,primesUpTo,mem_filter,mem_Iic,Nat.floor_natCast,
    mem_range,Nat.lt_succ_iff]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Complex
open scoped ComplexConjugate
lemma Zgn {n N:ℕ} (hn:n ≤ N):primesUpTo n ⊆ primesUpTo N:=by
  intro p hp
  obtain ⟨hp,hprime⟩:=mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp hp; omega),hprime⟩
theorem Zgo : ∃ K:ℝ,0 ≤ K ∧
    ∀ (f:ℕ → ℂ),OneBounded f → ∀ (n N:ℕ),2 ≤ n → n ≤ N → N ≤ n^3 →
    ∀ t:ℝ,Zaj f (Zad t) N ≤
      Zaj f (Zad t) n+K:=by
  obtain ⟨C,hC⟩:=ZcX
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
  rw [Zgm] at hmN hmn
  have hmass:(∑ p ∈ primesUpTo N,(1:ℝ)/p) -
      (∑ p ∈ primesUpTo n,(1:ℝ)/p) ≤ Real.log 3+2 * |C|:=by
    have ha:=(abs_le.mp hmN).2
    have hb:=(abs_le.mp hmn).1
    linarith [le_abs_self C]
  let P:=primesUpTo N \ primesUpTo n
  have hsub:=Zgn hnN
  have hterm (p:ℕ) (hp:p ∈ P) :
      (1 - (f p*conj (Zad t p)).re)/(p:ℝ) ≤ 2*(1/(p:ℝ)):=by
    have hprime:p.Prime:=(mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hnrm : ‖f p*conj (Zad t p)‖ ≤ 1:=by
      simpa only [norm_mul,norm_conj,ZbY,mul_one] using hf p hprime.pos
    have hre:=(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnrm)
    have hnum:1 - (f p*conj (Zad t p)).re ≤ 2:=by linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)
  have hs:=sum_le_sum (fun p hp => hterm p hp)
  rw [← mul_sum] at hs
  have heDist:=sum_sdiff hsub (f:=fun p:ℕ =>
    (1 - (f p*conj (Zad t p)).re)/(p:ℝ))
  have heMass:=sum_sdiff hsub (f:=fun p:ℕ => (1:ℝ)/p)
  change (∑ p ∈ P,(1 - (f p*conj (Zad t p)).re)/(p:ℝ)) +
    Zaj f (Zad t) n = Zaj f (Zad t) N at heDist
  change (∑ p ∈ P,(1:ℝ)/p)+(∑ p ∈ primesUpTo n,(1:ℝ)/p) =
    (∑ p ∈ primesUpTo N,(1:ℝ)/p) at heMass
  dsimp [K]
  linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma Zgp {n N:ℕ} (hn:2 ≤ n) (hnN:n ≤ N)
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
theorem Zgq [hGiven:Fact LocalBounds] : ∃ C X₀:ℝ,0 < C ∧
    ∀ (N:ℕ),X₀ ≤ N →
    ∀ (f:ℕ → ℂ),f 1 = 1 → Multiplicative f → OneBounded f →
    ∀ (M:ℝ),0 ≤ M →
      (∀ t ∈ Set.Icc (-(Real.log (N:ℝ)^8)) (Real.log (N:ℝ)^8),
        M ≤ Zaj f (Zad t) N) →
      ‖∑ n ∈ Icc 1 N,f n‖ ≤ C*N *
        ((M+1)*Real.exp (-M)+Real.log (Real.log N)/Real.log N):=by
  exact hGiven.out.2.2.2.1
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped ComplexConjugate
lemma Zgr (t u:ℝ) (n:ℕ) :
    Zad (t+u) n = Zad t n*Zad u n:=by
  simp only [Zad,add_mul,Complex.ofReal_add,Complex.exp_add]
lemma Zgs (t:ℝ) {a b:ℕ} (ha:0 < a) (hb:0 < b) :
    Zad t (a*b) = Zad t a*Zad t b:=by
  have har:(0:ℝ) < a:=by exact_mod_cast ha
  have hbr:(0:ℝ) < b:=by exact_mod_cast hb
  simp only [Zad,Nat.cast_mul,Real.log_mul har.ne' hbr.ne',
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
noncomputable def ZaN (f:ℕ → ℂ) (t:ℝ) (n:ℕ):ℂ:=
  f n*conj (Zad t n)
lemma Zgt (f:ℕ → ℂ) (hf:f 1 = 1) (t:ℝ) :
    ZaN f t 1 = 1:=by simp [ZaN,Zad,hf]
lemma Zgu (f:ℕ → ℂ) (hf:OneBounded f) (t:ℝ) :
    OneBounded (ZaN f t):=by
  intro n hn
  simpa only [ZaN,norm_mul,norm_conj,ZbY,mul_one]
    using hf n hn
lemma Zgv (f:ℕ → ℂ) (t u:ℝ) (N:ℕ) :
    Zaj (ZaN f t) (Zad u) N =
      Zaj f (Zad (t+u)) N:=by
  unfold Zaj
  apply sum_congr rfl
  intro p _
  simp only [ZaN,Zgr,map_mul,mul_assoc]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped ComplexConjugate
lemma Zgw (f:ℕ → ℂ) (hf:Multiplicative f) (t:ℝ) :
    Multiplicative (ZaN f t):=by
  intro a b ha hb hab
  simp only [ZaN,hf a b ha hb hab,Zgs t ha hb,map_mul]
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped ComplexConjugate Classical
noncomputable def Zau (F:ℕ → ℂ) (Q:Finset ℕ)
    (n:ℕ):ℂ:=F n*(mrtPrimeMask Q n:ℂ)
lemma Zgx (F:ℕ → ℂ) (hF:F 1 = 1)
    (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime) :
    Zau F Q 1 = 1:=by
  simp only [Zau,hF,ZfG Q hQ,Complex.ofReal_one,mul_one]
lemma Zgy (F:ℕ → ℂ) (hF:Multiplicative F)
    (Q:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime) :
    Multiplicative (Zau F Q):=by
  intro m n hm hn hcop
  simp only [Zau,hF m n hm hn hcop,
    ZfF Q hQ,Complex.ofReal_mul]
  ring
lemma Zgz (F:ℕ → ℂ) (hF:OneBounded F)
    (Q:Finset ℕ):OneBounded (Zau F Q):=by
  intro n hn
  rw [Zau,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ZbE Q n).1]
  exact (mul_le_mul (hF n hn) (ZbE Q n).2
    (ZbE Q n).1 zero_le_one).trans_eq (mul_one 1)
lemma ZgA (F:ℕ → ℂ) (hF:F 1 = 1)
    (Q P:Finset ℕ) (hQ : ∀ p ∈ Q,p.Prime) (hP : ∀ p ∈ P,p.Prime) (u:ℝ) :
    Zal (Zau F Q) P u 1 = 1:=by
  simp only [Zal,Zgx F hF Q hQ,
    ZfJ P hP,Complex.ofReal_one,mul_one]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZgB (F:ℕ → ℂ) (n:ℕ) :
    (∑ i ∈ range (n+1),if i = 0 then 0 else F i) = ∑ i ∈ Icc 1 n,F i:=by
  rw [Nat.range_succ_eq_Icc_zero,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true,zero_add]
  have he:Ioc 0 n = Icc 1 n:=by ext i; simp only [mem_Ioc,mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [if_neg (by have:=(mem_Icc.mp hi).1; omega)]
lemma ZgC (F:ℕ → ℂ) {m n:ℕ} (hmn:m < n) :
    (∑ i ∈ Ioc m n,F i/(i:ℂ)) =
      ((1/(n:ℝ):ℝ):ℂ)*(∑ i ∈ Icc 1 n,F i) -
      ((1/(m+1:ℕ):ℝ):ℂ)*(∑ i ∈ Icc 1 m,F i) -
      ∑ i ∈ Ioc m (n - 1),
        (((1/(i+1:ℕ):ℝ):ℂ) - ((1/(i:ℝ):ℝ):ℂ)) *
          (∑ j ∈ Icc 1 i,F j):=by
  have he:=sum_Ioc_by_parts
    (fun i:ℕ => ((1/(i:ℝ):ℝ):ℂ))
    (fun i:ℕ => if i = 0 then (0:ℂ) else F i) hmn
  simp only [smul_eq_mul,ZgB] at he
  convert! he using 1
  apply sum_congr rfl
  intro i hi
  have hi0:i ≠ 0:=by have:=(mem_Ioc.mp hi).1; omega
  simp only [if_neg hi0,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast]
  ring
lemma ZgD {i:ℕ} (hi:0 < i) :
    |1/((i+1:ℕ):ℝ) - 1/(i:ℝ)| * i =
      1/((i+1:ℕ):ℝ):=by
  have hiR:(0:ℝ) < i:=by exact_mod_cast hi
  have hle:1/((i+1:ℕ):ℝ) ≤ 1/(i:ℝ):=
    one_div_le_one_div_of_le hiR (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  push_cast
  field_simp
  ring
theorem ZgE (F:ℕ → ℂ) {m n:ℕ}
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
        rw [mul_left_comm,ZgD hi0]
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
  rw [ZgC F hmn']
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
lemma ZgF (N:ℕ) {a:ℝ} (ha:1 ≤ a) :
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
lemma Zcb (N:ℕ) {a:ℝ} (ha:0 < a)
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
lemma ZgG (F:ℕ → ℂ) (n:ℕ) (t:ℝ) :
    ZbX F n t = (F n*conj (Zad t n))/(n:ℂ):=by
  have he:conj (Zad t n) =
      Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
    rw [Zad,← Complex.exp_conj]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
      Complex.ofReal_mul]
    ring
  rw [ZbX,he]
  ring
lemma ZgH (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) {a:ℝ} (ha:1 ≤ a) (t:ℝ) :
    ZaU P F N a t =
      ∑ n ∈ Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊,
        ((F n*conj (Zad t n)) /
          ((Zay P n:ℂ)+1))/(n:ℂ):=by
  unfold ZaU
  rw [← sum_filter,ZgF N ha]
  apply sum_congr rfl
  intro n _
  rw [ZgG]
  push_cast
  ring
theorem ZgI (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) {a:ℝ} (ha:1 ≤ a) (hx:2 ≤ (N:ℝ)/a)
    (t:ℝ) {A:ℝ} (hA:0 ≤ A)
    (hprefix : ∀ k ∈ Icc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊,
      ‖∑ n ∈ Icc 1 k,(F n*conj (Zad t n)) /
        ((Zay P n:ℂ)+1)‖ ≤ A*k) :
    ‖ZaU P F N a t‖ ≤ 5*A:=by
  rw [ZgH P F N ha]
  obtain ⟨hm,hmn,hn3⟩:=Zcb N (by linarith:0 < a) hx
  exact ZgE _ hm hmn hn3 hA hprefix
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def ZbG {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (j:ℕ):Set ℝ:=
  {t | ∀ k ∈ K j,‖Q j k t‖ ≤ A j k}
noncomputable def Zbh {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (J:ℕ):Set ℝ:=
  (⋃ j ∈ range J,ZbG K Q A j)ᶜ
lemma ZgJ {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ)
    (hQ : ∀ j k,Continuous (Q j k)) (j:ℕ) :
    MeasurableSet (ZbG K Q A j):=by
  have he:ZbG K Q A j =
      ⋂ k ∈ K j,{t | ‖Q j k t‖ ≤ A j k}:=by
    ext t
    simp [ZbG]
  rw [he]
  exact (K j).measurableSet_biInter (fun k _ =>
    (isClosed_le (hQ j k).norm continuous_const).measurableSet)
lemma ZcZ {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ)
    (hQ : ∀ j k,Continuous (Q j k)) (J:ℕ) :
    MeasurableSet (Zbh K Q A J):=
  ((range J).measurableSet_biUnion (fun j _ =>
    ZgJ K Q A hQ j)).compl
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open TwoPointCorrelations
structure MellinPrimeBands where
  primes:ℕ → Finset ℕ
  bins:ℕ → Finset ℕ
  bin:ℕ → ℕ → ℕ
  lower:ℕ → ℕ → ℝ
  resolution:ℕ → ℝ
  threshold:ℕ → ℕ → ℝ
namespace MellinPrimeBands
noncomputable def polynomial (D:MellinPrimeBands) (f:ℕ → ℂ)
    (j k:ℕ) (t:ℝ):ℂ:=
  Zak ((D.primes j).filter (fun p => D.bin j p = k))
    (fun p => f p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t
lemma Zda (D:MellinPrimeBands) (f:ℕ → ℂ) (j k:ℕ) :
    Continuous (D.polynomial f j k):=ZcT _ _ _
end MellinPrimeBands
end JointDickman
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def avoidsEvents {ι α:Type*} (P:Finset ι) (E:ι → α → Prop) (x:α):Prop:=
  ∀ i ∈ P,¬E i x
def Zan {ι α:Type*} (E:ι → α → Prop) (S:Finset ι) (x:α):Prop:=
  ∀ i ∈ S,E i x
noncomputable def ZaZ {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (j:ℕ) (x:α):ℝ:=
  ∑ S ∈ P.powersetCard j,if Zan E S x then 1 else 0
noncomputable def ZaO {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α):ℝ:=
  ∑ j ∈ range (r+1),(-1:ℝ)^j*ZaZ P E j x
lemma ZgK {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (j:ℕ) (x:α) :
    ZaZ P E j x = ((P.filter (fun i => E i x)).card.choose j:ℝ):=by
  have hfilter:(P.powersetCard j).filter (fun S => Zan E S x) =
      (P.filter (fun i => E i x)).powersetCard j:=by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powersetCard]
    simp only [Zan]
    constructor
    · rintro ⟨⟨hS,hcard⟩,hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi,hE i hi⟩,hcard⟩
    · rintro ⟨hS,hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1,hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold ZaZ
  rw [← sum_filter,hfilter]
  simp
lemma Zdb {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaO P E r x =
      ∑ j ∈ range (r+1),(-1:ℝ)^j *
        ((P.filter (fun i => E i x)).card.choose j:ℝ):=by
  simp only [ZaO,ZgK]
lemma Zdc {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (x:α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0:=by
  simp only [avoidsEvents,card_eq_zero,filter_eq_empty_iff]
lemma Zdd (n r:ℕ) :
    (∑ j ∈ range (r+1),(-1:ℝ)^j*((n+1).choose j:ℝ)) =
      (-1:ℝ)^r*(n.choose r:ℝ):=by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=r))
lemma Zde (r:ℕ) :
    (∑ j ∈ range (r+1),(-1:ℝ)^j*(Nat.choose 0 j:ℝ)) = 1:=by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))
lemma ZgL (k r:ℕ) :
    (if k = 0 then (1:ℝ) else 0) ≤
      ∑ j ∈ range (2*r+1),(-1:ℝ)^j*(k.choose j:ℝ):=by
  cases k with
  | zero => simp only [ite_true]; rw [Zde]
  | succ k =>
      rw [Zdd k (2*r)]
      have he:(-1:ℝ)^(2*r) = 1:=by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero,ite_false,he,one_mul]
      positivity
lemma ZgM (k r:ℕ) :
    (∑ j ∈ range ((2*r+1)+1),(-1:ℝ)^j*(k.choose j:ℝ)) ≤
      if k = 0 then (1:ℝ) else 0:=by
  cases k with
  | zero => simp only [ite_true]; rw [Zde]
  | succ k =>
      rw [Zdd k (2*r+1)]
      have he:(-1:ℝ)^(2*r+1) = -1:=by
        rw [pow_succ,pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero,ite_false,he,neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
theorem ZgN {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    (if avoidsEvents P E x then (1:ℝ) else 0) ≤ ZaO P E (2*r) x:=by
  rw [Zdb,Zdc]
  simpa using ZgL (P.filter (fun i => E i x)).card r
theorem ZgO {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaO P E (2*r+1) x ≤
      if avoidsEvents P E x then (1:ℝ) else 0:=by
  rw [Zdb,Zdc]
  simpa using ZgM (P.filter (fun i => E i x)).card r
lemma ZgP {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaO P E (2*r+1) x =
      ZaO P E (2*r) x - ZaZ P E (2*r+1) x:=by
  unfold ZaO
  rw [sum_range_succ]
  have he:(-1:ℝ)^(2*r+1) = -1:=by
    rw [pow_succ,pow_mul]
    norm_num
  rw [he]
  ring
theorem ZgQ {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaO P E (2*r) x ≤
      (if avoidsEvents P E x then (1:ℝ) else 0) +
        ZaZ P E (2*r+1) x:=by
  have hh:=ZgO P E r x
  rw [ZgP] at hh
  linarith
noncomputable def Zba {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (j:ℕ):ℝ:=
  ∑ S ∈ P.powersetCard j,μ.probability (Zan E S)
noncomputable def ZaK {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ):ℝ:=
  ∑ j ∈ range (r+1),(-1:ℝ)^j*Zba μ P E j
lemma Zdf {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (j:ℕ) :
    μ.average (ZaZ P E j) = Zba μ P E j:=by
  unfold ZaZ Zba FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
lemma Zdg {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ) :
    μ.average (ZaO P E r) = ZaK μ P E r:=by
  unfold ZaO ZaK FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1:ℝ)^j*μ.average (ZaZ P E j):=by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _:=by rw [Zdf]
theorem ZgR {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ) :
    μ.probability (avoidsEvents P E) ≤ ZaK μ P E (2*r):=by
  rw [← Zdg]
  exact μ.average_mono (ZgN P E r)
theorem ZgS {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ) :
    ZaK μ P E (2*r) ≤ μ.probability (avoidsEvents P E) +
      Zba μ P E (2*r+1):=by
  rw [← Zdg,← Zdf]
  have hh:=μ.average_mono (ZgQ P E r)
  simpa only [FiniteLaw.probability,FiniteLaw.average,mul_add,sum_add_distrib] using hh
noncomputable def Zbi {ι:Type*}
    (P:Finset ι) (err:Finset ι → ℝ) (r:ℕ):ℝ:=
  ∑ j ∈ range (r+1),∑ S ∈ P.powersetCard j,err S
lemma ZgT {ι α β:Type*} [Fintype α] [Fintype β]
    (μ:FiniteLaw α) (ν:FiniteLaw β) (P:Finset ι)
    (E:ι → α → Prop) (F:ι → β → Prop) (r:ℕ) (err:Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset,S.card ≤ r →
      |μ.probability (Zan E S) -
        ν.probability (Zan F S)| ≤ err S) :
    ZaK μ P E r ≤ ZaK ν P F r +
      Zbi P err r:=by
  have heq:ZaK μ P E r - ZaK ν P F r =
      ∑ j ∈ range (r+1),∑ S ∈ P.powersetCard j,
        (-1:ℝ)^j*(μ.probability (Zan E S) -
          ν.probability (Zan F S)):=by
    simp only [ZaK,Zba,mul_sum,
      mul_sub,sum_sub_distrib]
  have hb:ZaK μ P E r - ZaK ν P F r ≤
      Zbi P err r:=by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP,hcard⟩:=mem_powersetCard.mp hS
    calc
      _ ≤ |(-1:ℝ)^j*(μ.probability (Zan E S) -
          ν.probability (Zan F S))|:=le_abs_self _
      _ = |μ.probability (Zan E S) -
          ν.probability (Zan F S)|:=by
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      _ ≤ err S:=herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith
theorem ZgU {ι α β:Type*} [Fintype α] [Fintype β]
    (μ:FiniteLaw α) (ν:FiniteLaw β) (P:Finset ι)
    (E:ι → α → Prop) (F:ι → β → Prop) (r:ℕ) (err:Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset,S.card ≤ 2*r →
      |μ.probability (Zan E S) -
        ν.probability (Zan F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      Zba ν P F (2*r+1)+Zbi P err (2*r):=by
  have h₁:=ZgR μ P E r
  have h₂:=ZgT μ ν P E F (2*r) err herr
  have h₃:=ZgS ν P F r
  linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
namespace FiniteLaw
noncomputable def ZaL {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i)) :
    FiniteLaw (∀ i,A i) where
  weight x:=∏ i,(μ i).weight (x i)
  nonneg x:=prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total:=by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total,prod_const_one]
lemma ZgV {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (f : ∀ i,A i → ℝ) :
    (ZaL μ).average (fun x => ∏ i,f i (x i)) =
      ∏ i,(μ i).average (f i):=by
  simp only [average,ZaL,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x*f i x)).symm
lemma Zcc {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) :
    (ZaL μ).probability (fun x => ∀ i,E i (x i)) =
      ∏ i,(μ i).probability (E i):=by
  unfold probability
  calc
    _ = (ZaL μ).average
        (fun x => ∏ i,if E i (x i) then (1:ℝ) else 0):=by
      congr 1
      funext x
      by_cases hx : ∀ i,E i (x i) <;> simp [Fintype.prod_boole,hx]
    _ = _:=ZgV μ
      (fun i x => if E i x then (1:ℝ) else 0)
lemma ZgW {α:Type*} [Fintype α] (μ:FiniteLaw α) (E:α → Prop) :
    μ.probability (fun x => ¬E x) = 1 - μ.probability E:=by
  have hsum:μ.probability E+μ.probability (fun x => ¬E x) = 1:=by
    unfold probability average
    rw [← sum_add_distrib]
    calc
      _ = ∑ x,μ.weight x:=by
        apply sum_congr rfl
        intro x _
        by_cases hx:E x <;> simp [hx]
      _ = 1:=μ.total
  linarith
lemma Zdh {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) (S:Finset ι) :
    (ZaL μ).probability (Zan (fun i x => E i (x i)) S) =
      ∏ i ∈ S,(μ i).probability (E i):=by
  have he:Zan (fun i (x : ∀ i,A i) => E i (x i)) S =
      (fun (x : ∀ i,A i) => ∀ i,i ∈ S → E i (x i)):=rfl
  rw [he,Zcc μ (fun i a => i ∈ S → E i a)]
  have hi (i:ι):(μ i).probability (fun x => i ∈ S → E i x) =
      if i ∈ S then (μ i).probability (E i) else 1:=by
    by_cases h:i ∈ S
    · simp [h]
    · simp [probability,h,average,FiniteLaw.total]
  simp only [hi]
  simp
lemma ZgX {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) :
    (ZaL μ).probability (avoidsEvents univ (fun i x => E i (x i))) =
      ∏ i,(1 - (μ i).probability (E i)):=by
  have he:avoidsEvents univ (fun i (x : ∀ i,A i) => E i (x i)) =
      (fun (x : ∀ i,A i) => ∀ i,¬E i (x i)):=by funext x; simp [avoidsEvents]
  rw [he,Zcc μ (fun i a => ¬E i a)]
  simp only [ZgW]
end FiniteLaw
noncomputable def ZaF {ι:Type*} (P:Finset ι) (a:ι → ℝ) (j:ℕ):ℝ:=
  ∑ S ∈ P.powersetCard j,∏ i ∈ S,a i
lemma ZgY {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) (P:Finset ι) (j:ℕ) :
    Zba (FiniteLaw.ZaL μ) P
      (fun i x => E i (x i)) j = ZaF P
        (fun i => (μ i).probability (E i)) j:=by
  simp only [Zba,ZaF,
    FiniteLaw.Zdh]
theorem ZgZ {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (ha : ∀ i ∈ P,0 ≤ a i) (j:ℕ) (t:ℝ) (ht:0 < t) :
    ZaF P a j ≤ Real.exp (t * ∑ i ∈ P,a i)/t^j:=by
  have hm:t^j*ZaF P a j =
      ∑ S ∈ P.powersetCard j,∏ i ∈ S,t*a i:=by
    unfold ZaF
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hS).2]
  have hsub:P.powersetCard j ⊆ P.powerset:=by
    intro S hS
    exact mem_powerset.mpr (mem_powersetCard.mp hS).1
  have hb:t^j*ZaF P a j ≤ Real.exp (t * ∑ i ∈ P,a i):=by
    rw [hm]
    calc
      _ ≤ ∑ S ∈ P.powerset,∏ i ∈ S,t*a i:=by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro S hS _
        exact prod_nonneg (fun i hi => mul_nonneg ht.le
          (ha i ((mem_powerset.mp hS) hi)))
      _ = ∏ i ∈ P,(1+t*a i):=(prod_one_add P).symm
      _ ≤ ∏ i ∈ P,Real.exp (t*a i):=by
        apply Finset.prod_le_prod
        · intro i hi
          exact add_nonneg zero_le_one (mul_nonneg ht.le (ha i hi))
        · intro i _
          linarith [Real.add_one_le_exp (t*a i)]
      _ = Real.exp (∑ i ∈ P,t*a i):=(Real.exp_sum P _).symm
      _ = _:=by rw [mul_sum]
  exact (le_div_iff₀ (pow_pos ht j)).mpr (by simpa [mul_comm] using hb)
theorem Zha {ι α:Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {A:ι → Type*} [∀ i,Fintype (A i)]
    (actual:FiniteLaw α) (E:ι → α → Prop)
    (laws : ∀ i,FiniteLaw (A i)) (bad : ∀ i,A i → Prop)
    (r:ℕ) (err:Finset ι → ℝ)
    (herr : ∀ S ∈ (univ:Finset ι).powerset,S.card ≤ 2*r →
      |actual.probability (Zan E S) -
        ∏ i ∈ S,(laws i).probability (bad i)| ≤ err S) :
    actual.probability (avoidsEvents univ E) ≤
      (∏ i,(1 - (laws i).probability (bad i))) +
      ZaF univ (fun i => (laws i).probability (bad i)) (2*r+1) +
      Zbi univ err (2*r):=by
  have hh:=ZgU actual (FiniteLaw.ZaL laws) univ
    E (fun i x => bad i (x i)) r err (fun S hS hcard => by
      rw [FiniteLaw.Zdh]
      exact herr S hS hcard)
  simpa only [FiniteLaw.ZgX,ZgY] using hh
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma FiniteLaw.probability_equiv {α β:Type*} [Fintype α] [Fintype β]
    (μ:FiniteLaw α) (ν:FiniteLaw β) (e:α ≃ β)
    (hweight : ∀ x,μ.weight x = ν.weight (e x)) (E:β → Prop) :
    μ.probability (fun x => E (e x)) = ν.probability E:=by
  unfold FiniteLaw.probability FiniteLaw.average
  simp_rw [hweight]
  exact e.sum_comp (fun y => ν.weight y*if E y then 1 else 0)
lemma Zhb {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)] [NeZero (∏ i,s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j))) (x:ZMod (∏ i,s i)) :
    (Zam (∏ i,s i)).weight x =
      (FiniteLaw.ZaL (fun i => Zam (s i))).weight
        (ZMod.prodEquivPi s hcop x):=by
  simp [Zam,FiniteLaw.ZaL,one_div,
    prod_inv_distrib,Nat.cast_prod]
theorem Zhc {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)] [NeZero (∏ i,s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i,ZMod (s i) → Prop) :
    (Zam (∏ i,s i)).probability
      (fun x => ∀ i,E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i,(Zam (s i)).probability (E i):=by
  calc
    _ = (FiniteLaw.ZaL (fun i => Zam (s i))).probability
        (fun x => ∀ i,E i (x i)):=
      FiniteLaw.probability_equiv _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (Zhb s hcop) (fun x => ∀ i,E i (x i))
    _ = _:=FiniteLaw.Zcc
      (fun i => Zam (s i)) E
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def ZbH {α:Type*} [Fintype α] (f:α → ℝ):ℝ:=
  (∑ x,f x)/Fintype.card α
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zaz (α:Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _:=1/Fintype.card α
  nonneg _:=by positivity
  total:=by simp [Fintype.card_ne_zero]
lemma Zhd {α:Type*} [Fintype α] [Nonempty α] (f:α → ℝ) :
    (Zaz α).average f = ZbH f:=by
  simp only [FiniteLaw.average,Zaz,← mul_sum,ZbH]
  ring
lemma Zhe {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) (f:ZMod D → ℝ) :
    (ZaV A N hN).average f =
      ZbH (fun j:Fin N => f (A+(j.val:ZMod D))):=by
  rw [Zgb]
  unfold ZbH
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j:ℕ => f (A+(j:ZMod D))) N).symm
lemma Zhf {D N:ℕ} [NeZero D] [NeZero N]
    (A:ZMod D) (E:ZMod D → Prop) :
    (Zaz (Fin N)).probability (fun j => E (A+(j.val:ZMod D))) =
      (ZaV A N (NeZero.pos N)).probability E:=by
  unfold FiniteLaw.probability
  rw [Zhd,Zhe]
lemma Zhg {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) (E:ZMod D → Prop) :
    |(ZaV A N hN).probability E - (Zam D).probability E| ≤
      (D:ℝ)/N:=by
  have hd:=ZfZ (ZaV A N hN).weight
    (Zam D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv:=Zga A N hN
  change |(ZaV A N hN).probability E -
    (Zam D).probability E| ≤ _ at hd
  calc
    _ ≤ 2*Zbu (ZaV A N hN).weight
        (Zam D).weight:=hd
    _ ≤ 2*((D:ℝ)/(2*N)):=mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _:=by ring
theorem Zhh {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)] [NeZero (∏ i,s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (A:ZMod (∏ i,s i)) (N:ℕ) [NeZero N] (E : ∀ i,ZMod (s i) → Prop) :
    |(Zaz (Fin N)).probability
        (fun j => ∀ i,E i (ZMod.prodEquivPi s hcop (A+(j.val:ZMod (∏ i,s i))) i)) -
      ∏ i,(Zam (s i)).probability (E i)| ≤ (∏ i,s i:ℕ)/(N:ℝ):=by
  rw [Zhf A
    (fun x => ∀ i,E i (ZMod.prodEquivPi s hcop x i)),← Zhc s hcop E]
  exact Zhg A N (NeZero.pos N) _
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zhi {ι:Type*} [DecidableEq ι]
    (s:ι → ℕ) (hcop:Pairwise (fun i j => (s i).Coprime (s j))) (S:Finset ι) :
    Pairwise (fun i j:S => (s i).Coprime (s j)):=by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))
theorem Zhj {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (A N:ℕ) [NeZero N] (E : ∀ i,ZMod (s i) → Prop) (S:Finset ι) :
    |(Zaz (Fin N)).probability
        (Zan (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i))) S) -
      ∏ i ∈ S,(Zam (s i)).probability (E i)| ≤
        (∏ i ∈ S,(s i:ℝ))/N:=by
  let q:S → ℕ:=fun i => s i
  have hc:=Zhi s hcop S
  have hmap (j:Fin N) (i:S) :
      ZMod.prodEquivPi q hc ((A:ZMod (∏ i,q i))+(j.val:ZMod (∏ i,q i))) i =
        ((A+j.val:ℕ):ZMod (s i)):=by
    rw [← Nat.cast_add]
    simp only [ZMod.prodEquivPi_apply,map_natCast]
  letI:NeZero (∏ i,q i):=⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
  have hh:=Zhh q hc (A:ZMod (∏ i,q i)) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he:(fun j:Fin N => ∀ i:S,E i ((A+j.val:ℕ):ZMod (s i))) =
      Zan (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i))) S:=by
    funext j
    simp only [Zan,Subtype.forall]
  rw [he,Nat.cast_prod] at hh
  rw [← prod_subtype (p:=fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (Zam (s i)).probability (E i)),
    ← prod_subtype (p:=fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i:ℝ))] at hh
  exact hh
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zhk {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (Y:ℝ) (hY:0 ≤ Y) (ha : ∀ i ∈ P,0 ≤ a i ∧ a i ≤ Y) (j:ℕ) :
    ZaF P a j ≤ ((P.card:ℝ)*Y)^j:=by
  calc
    _ ≤ ∑ _S ∈ P.powersetCard j,Y^j:=by
      apply sum_le_sum
      intro S hS
      obtain ⟨hSP,hcard⟩:=mem_powersetCard.mp hS
      have hh:(∏ i ∈ S,a i) ≤ ∏ _i ∈ S,Y:=by
        exact Finset.prod_le_prod (fun i hi => (ha i (hSP hi)).1)
          (fun i hi => (ha i (hSP hi)).2)
      simpa only [prod_const,hcard] using hh
    _ = (P.card.choose j:ℝ)*Y^j:=by
      simp only [sum_const,card_powersetCard,nsmul_eq_mul]
    _ ≤ (P.card:ℝ)^j*Y^j:=by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hY j)
      exact_mod_cast Nat.choose_le_pow P.card j
    _ = _:=(mul_pow _ _ _).symm
lemma Zhl {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (Y:ℝ) (hY:0 ≤ Y) (ha : ∀ i ∈ P,0 ≤ a i ∧ a i ≤ Y) (R:ℕ) :
    (∑ j ∈ range (R+1),ZaF P a j) ≤
      (R+1:ℕ)*((P.card:ℝ)*Y+1)^R:=by
  have hb:1 ≤ (P.card:ℝ)*Y+1:=by
    linarith [show 0 ≤ (P.card:ℝ)*Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R+1),((P.card:ℝ)*Y+1)^R:=by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card:ℝ)*Y)^j:=Zhk P a Y hY ha j
        _ ≤ ((P.card:ℝ)*Y+1)^j:=by gcongr; linarith
        _ ≤ ((P.card:ℝ)*Y+1)^R:=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _:=by simp only [sum_const,card_range,nsmul_eq_mul]
lemma Zhm {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (C:ℝ) (N R:ℕ) :
    Zbi P (fun S => C/N * ∏ i ∈ S,a i) R =
      C/N * ∑ j ∈ range (R+1),ZaF P a j:=by
  simp only [Zbi,ZaF,mul_sum]
theorem Zhn {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (Y C:ℝ) (hY:0 ≤ Y) (hC:0 ≤ C)
    (ha : ∀ i ∈ P,0 ≤ a i ∧ a i ≤ Y) (N R:ℕ) :
    Zbi P (fun S => C/N * ∏ i ∈ S,a i) R ≤
      C/N*(R+1:ℕ)*((P.card:ℝ)*Y+1)^R:=by
  rw [Zhm]
  exact (mul_le_mul_of_nonneg_left (Zhl P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem Zho {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (A N:ℕ) [NeZero N] (E : ∀ i,ZMod (s i) → Prop) (r:ℕ) (Y:ℝ)
    (hY:0 ≤ Y) (hs : ∀ i,(s i:ℝ) ≤ Y) :
    (Zaz (Fin N)).probability
      (avoidsEvents univ (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i)))) ≤
      (∏ i,(1 - (Zam (s i)).probability (E i))) +
        ZaF univ (fun i => (Zam (s i)).probability (E i))
          (2*r+1) +
        1/(N:ℝ)*(2*r+1:ℕ)*((Fintype.card ι:ℝ)*Y+1)^(2*r):=by
  have hh:=Zha (Zaz (Fin N))
    (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i)))
    (fun i => Zam (s i)) E r
    (fun S => 1/(N:ℝ) * ∏ i ∈ S,(s i:ℝ)) (fun S _ _ => by
      exact (Zhj s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using Zhn univ (fun i => (s i:ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _,hs i⟩) N (2*r)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zhp (P:Finset ℕ) (hP : ∀ p ∈ P,Nat.Prime p) :
    Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
  intro p q hpq
  exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
    (fun h => hpq (Subtype.ext h))
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
theorem Zhq (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (A N:ℕ) [NeZero N] (r:ℕ) (Y:ℝ)
    (hY:0 ≤ Y) (hmax : ∀ p ∈ P,(p:ℝ) ≤ Y) :
    (Zaz (Fin N)).probability (fun j => mrtPrimeAvoids P (A+j.val)) ≤
      Real.exp (-(∑ p ∈ P,1/(p:ℝ))) +
        Real.exp (2 * ∑ p ∈ P,1/(p:ℝ))/(2:ℝ)^(2*r+1) +
        1/(N:ℝ)*(2*r+1:ℕ)*((P.card:ℝ)*Y+1)^(2*r):=by
  let (p:P):NeZero (p:ℕ):=⟨(hP p p.property).ne_zero⟩
  have hh:=Zho (fun p:P => (p:ℕ)) (Zhp P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he:avoidsEvents univ (fun p:P => fun j:Fin N =>
      ((A+j.val:ℕ):ZMod (p:ℕ)) = 0) =
      (fun j => mrtPrimeAvoids P (A+j.val)):=by
    funext j
    simp only [avoidsEvents,mem_univ,forall_true_left,mrtPrimeAvoids,
      Subtype.forall,ZMod.natCast_eq_zero_iff]
  simp only [he,Zgc,Fintype.card_coe] at hh
  have ht:=ZgZ (univ:Finset P)
    (fun p => 1/(p:ℝ)) (fun p _ => by positivity) (2*r+1) 2 (by norm_num)
  have hp:=Zge P (fun p hp => (hP p hp).two_le)
  rw [prod_subtype (p:=fun p:ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  have hsum:(∑ p:P,1/(p:ℝ)) = ∑ p ∈ P,1/(p:ℝ):=
    (sum_subtype (p:=fun p:ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => (1:ℝ)/p)).symm
  rw [hsum] at ht
  exact hh.trans (add_le_add (add_le_add hp ht) le_rfl)
theorem Zhr : ∃ C:ℝ,0 < C ∧
    ∀ (P Q:ℝ),2 ≤ P → P ≤ Q → ∀ (A N:ℕ) [NeZero N] (r:ℕ),
    (Zaz (Fin N)).probability
      (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A+j.val)) ≤
      C*Real.log P/Real.log Q +
        Real.exp (2 * ∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ))/(2:ℝ)^(2*r+1) +
        1/(N:ℝ)*(2*r+1:ℕ) *
          (((mrtPrimeBand P Q).card:ℝ)*Q+1)^(2*r):=by
  obtain ⟨C,hC,hprod⟩:=Zgl
  refine ⟨C,hC,?_⟩
  intro P Q hP hPQ A N _ r
  have hQ:0 ≤ Q:=(by linarith:(0:ℝ) ≤ P).trans hPQ
  have hh:=Zhq (mrtPrimeBand P Q)
    (fun _ hp => Zca hp) A N r Q hQ
    (fun _ hp => (Zgj (by linarith) hQ hp).2)
  exact hh.trans (add_le_add (add_le_add (hprod P Q hP hPQ) le_rfl) le_rfl)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
lemma Zhs (P Q:ℝ) (hQ:0 ≤ Q) :
    ((mrtPrimeBand P Q).card:ℝ) ≤ Q:=by
  have hc:(mrtPrimeBand P Q).card ≤ (Zai Q).card:=
    card_le_card sdiff_subset
  exact (show ((mrtPrimeBand P Q).card:ℝ) ≤ (Zai Q).card by
    exact_mod_cast hc).trans (Zgg Q hQ)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def mrtBandLower (P Q:ℝ) (j:ℕ):ℝ:=
  Real.exp ((j:ℝ)^(4*j)*(Real.log Q)^(j - 1)*Real.log P)
noncomputable def mrtBandUpper (Q:ℝ) (j:ℕ):ℝ:=
  Real.exp ((j:ℝ)^(4*j+2)*(Real.log Q)^j)
lemma Zht (Q:ℝ) (j:ℕ) (hj:1 ≤ j)
    (hlogQ:1 ≤ Real.log Q):(j:ℝ) ≤ Real.log (mrtBandUpper Q j):=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  simp only [mrtBandUpper,Real.log_exp]
  calc
    (j:ℝ) ≤ (j:ℝ)^(4*j+2):=by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4*j+2 by omega)
    _ ≤ (j:ℝ)^(4*j+2)*Real.log Q^j:=by
      have hh:=one_le_pow₀ (n:=j) hlogQ
      nlinarith [pow_nonneg (by positivity:(0:ℝ) ≤ j) (4*j+2)]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
noncomputable def Zhu (η:ℝ) (j:ℕ):ℝ:=
  1/4 - η*(1+1/(2*((j:ℝ)+1)))
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zhv (H:ℝ) (p:ℕ):ℕ:=
  ⌊H*Real.log (p:ℝ)⌋₊
noncomputable def Zav (H:ℝ) (k:ℕ):ℝ:=
  Real.exp ((k:ℝ)/H)
lemma Zhw {H Q:ℝ} (hH:0 < H) (hQ:1 ≤ Q)
    {k:ℕ} (hk:k ≤ ⌊H*Real.log Q⌋₊):Zav H k ≤ Q:=by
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
lemma Zhx {H P:ℝ} (hH:1 ≤ H) (hP:0 < P)
    {k:ℕ} (hk : ⌊H*Real.log P⌋₊ ≤ k) :
    Real.exp (-1)*P ≤ Zav H k:=by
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
lemma Zhy {H P Q:ℝ} (hH:1 ≤ H) (hP:0 < P) (hQ:1 ≤ Q)
    {k:ℕ} (hk:k ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊) :
    Real.exp (-1)*P ≤ Zav H k ∧ Zav H k ≤ Q:=
  ⟨Zhx hH hP (mem_Icc.mp hk).1,
    Zhw (by linarith) hQ (mem_Icc.mp hk).2⟩
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtLogBins (H P Q:ℝ):Finset ℕ:=
  Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def Zbk (P Q η:ℝ):ℝ:=
  Real.exp ((1/6 - η)*Real.log P - (1/3)*Real.log (Real.log Q))
noncomputable def mrtResolution (P Q η:ℝ) (j:ℕ):ℝ:=
  (j:ℝ)^2*Zbk P Q η
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
noncomputable def Zbl (P Q η:ℝ):MellinPrimeBands where
  primes j:=mrtPrimeBand (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bins j:=mrtLogBins (mrtResolution P Q η (j+1))
    (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bin j:=Zhv (mrtResolution P Q η (j+1))
  lower j:=Zav (mrtResolution P Q η (j+1))
  resolution j:=Real.exp (1/mrtResolution P Q η (j+1))
  threshold j k:=Real.exp (-Zhu η j *
    Real.log (Zav (mrtResolution P Q η (j+1)) k))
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
noncomputable def Zaq (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
  ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma Zdi {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
    (hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
  have hp:(-(s+1)).re < -1:=by simp only [neg_re,add_re,one_re]; linarith
  have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma Zdj {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
    (_hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    ‖Zaq A u s‖ ≤ D*u^(-s.re)/s.re:=by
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
lemma Zhz {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
    Zaq A u s = mellin ((Ioi u).indicator A) (-s):=by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he:Ioi u ∩ Ioi 0 = Ioi u:=Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold Zaq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma ZhA {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
    (hA:Measurable A) (hbound : ∀ t,u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ (Zaq A u) s:=by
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
  have he:Zaq A u = fun z => mellin B (-z):=funext (Zhz hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma ZhB {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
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
lemma ZhC {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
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
lemma ZhD {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (N:ℕ) : ‖∑ n ∈ Icc 1 N,χ (n:ZMod q)‖ ≤ q+1:=by
  have hr:=ZhB (NeZero.pos q)
    (f:=fun n => χ (n:ZMod q)) (by intro n; simp)
    (ZhC hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1),χ (n:ZMod q) =
      χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q):=by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q)) - χ 0‖:=by congr 1; ring
    _ ≤ ‖χ (0:ZMod q) + ∑ n ∈ Icc 1 N,χ (n:ZMod q)‖ + ‖χ 0‖:=norm_sub_le _ _
    _ ≤ q+1:=add_le_add hr (χ.norm_le_one _)
noncomputable def Zaf (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
  (∑ n ∈ Icc 1 ⌊t⌋₊,f n) - c*t
lemma Zbv (f:ℕ → ℂ) (c:ℂ) :
    Measurable (Zaf f c):=by
  exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N,f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def regularSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
  c+s*Zaq (Zaf f c) 1 s
lemma ZhE {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
    (hb : ∀ t,1 < t → ‖Zaf f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s:=by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (ZhA zero_lt_one hD (Zbv f c) hb hs))
lemma ZhF {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
    (hf : ∀ n,‖f n‖ ≤ 1) (hD:0 ≤ D)
    (hb : ∀ t,1 < t → ‖Zaf f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1):=by
  have hO:(fun n => ∑ k ∈ Icc 1 n,‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):=by
    refine isBigO_iff.mpr ⟨1,.of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one,one_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n,(1:ℝ):=sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)|:=by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA:=Zdi zero_lt_one hD (Zbv f c) hb
    (zero_lt_one.trans hs)
  have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
  have he (t:ℝ) (ht:1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
      Zaf f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
    have ht0:(t:ℂ) ≠ 0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):=by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [Zaf]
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
  dsimp [regularSeries,Zaq]
  field_simp [hs0]
  ring
lemma Zdk {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
    ∑ k ∈ Icc 0 N,f k = ∑ k ∈ Icc 1 N,f k:=by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]
lemma ZhG {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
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
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Zdk hf]
    ring
  simp only [Nat.cast_one,Complex.ofReal_natCast,Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,Zdk hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma ZhH {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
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
lemma Zdl {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
    (hD:0 ≤ D) (hb : ∀ t,1 < t → ‖Zaf f c t‖ ≤ D)
    {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) -
      Zaf f c N*(N:ℂ)^(-s) +
      s*Zaq (Zaf f c) N s -
      c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hn0:(N:ℂ) ≠ 0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi:=Zdi zero_lt_one hD (Zbv f c) hb hs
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
  have hiA:IntervalIntegrable (fun t:ℝ => Zaf f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint:(∫ t in (1:ℝ)..N,(∑ n ∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N,Zaf f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [Zaf]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab:=ZhG hf hN hs
  rw [hint,←htail] at hab
  have hpow:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):=by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc:=ZhH hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,Zaq]
  rw [hab]
  simp only [Zaf,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma ZhI {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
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
lemma ZhJ {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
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
lemma ZhK {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
    (hf0:f 0 = 0) (hf : ∀ n,‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD:0 ≤ D)
    (hb : ∀ t,1 ≤ t → ‖Zaf f c t‖ ≤ D)
    (hε:0 < ε) (hε1:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
    (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hNP:=zero_lt_one.trans_le hNR
  have hs0:0 < s.re:=by linarith
  have hhalf:1/2 ≤ s.re:=by linarith
  have htail:=Zdj hNP hD (Zbv f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖Zaf f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):=by
    rw [norm_mul,←Complex.ofReal_natCast N,Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖Zaf f c N*(N:ℂ)^(-s)‖ +
      ‖s*Zaq (Zaf f c) N s‖ ≤ 2*(N:ℝ)^ε:=by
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
      simpa using ZhJ hε hNR hs)
  have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):=Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [Zdl hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ +
        (‖Zaf f c N*(N:ℂ)^(-s)‖ +
        ‖s*Zaq (Zaf f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - Zaf f c N*(N:ℂ)^(-s) +
             s*Zaq (Zaf f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) - Zaf f c N*(N:ℂ)^(-s)‖ +
             ‖s*Zaq (Zaf f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _:=by
          have htri:=norm_sub_le (∑ n ∈ Icc 1 N,f n*(n:ℂ)^(-s)) (Zaf f c N*(N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (ZhI hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _:=by ring
lemma ZhL {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
      f 0 = 0 → (∀ n,‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t,1 ≤ t → ‖Zaf f c t‖ ≤ D) →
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
  have hcut:=ZhK hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε):=hcut
    _ ≤ K₀*(2*B)^(2*ε):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _:=by rw [Real.mul_rpow (by norm_num) (by linarith:0 ≤ B)]; ring
def ZaC (f:ℕ → ℂ) (n:ℕ):ℂ:=if n = 0 then 0 else f n
lemma Zdm (f:ℕ → ℂ):ZaC f 0 = 0:=by simp [ZaC]
lemma Zdn {f:ℕ → ℂ} (hf : ∀ n,‖f n‖ ≤ 1) (n:ℕ) :
    ‖ZaC f n‖ ≤ 1:=by
  by_cases hn:n=0 <;> simp [ZaC,hn,hf]
lemma ZhM (f:ℕ → ℂ) (N:ℕ) :
    ∑ n ∈ Icc 1 N,ZaC f n = ∑ n ∈ Icc 1 N,f n:=by
  apply sum_congr rfl
  intro n hn
  simp [ZaC,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f:ℕ → ℂ) (s:ℂ) :
    LSeries (ZaC f) s = LSeries f s:=by
  apply LSeries_congr
  intro n hn
  simp [ZaC,hn]
lemma Zbm {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) (t:ℝ) :
    ‖Zaf (ZaC (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:=by
  simpa [Zaf,ZhM] using ZhD hχ ⌊t⌋₊
lemma Zdo {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}
    (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
    regularSeries (ZaC (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:=by
  let f:=ZaC (fun n => χ (n:ZMod q))
  have hfrac:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0 < s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (ZhE (by positivity:(0:ℝ) ≤ q+1)
      (fun t _ => Zbm hχ t) hs).differentiableWithinAt
  have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re}:=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he:regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
    rw [ZhF (Zdn (fun n => χ.norm_le_one _))
      (by positivity:(0:ℝ) ≤ q+1) (fun t _ => Zbm hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0< s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
    ∃ K:ℝ,0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ s:ℂ,1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=ZhL hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he:=h _ 0 (q+1) (Zdm _) (Zdn (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => Zbm hχ t) s hs
  rw [Zdo hχ (by linarith)] at he
  convert! he using 1
  congr 3
  ring
end LargePrimeGaps
end OAI

namespace OAI
namespace JointDickman
open Finset Complex
lemma ZhN (S:Finset ℕ) (a:ℕ → ℂ)
    (hS : ∀ n ∈ S,0 < n) (t:ℝ) :
    Zaa S a t =
      ∑ n ∈ S,(n:ℂ)^(-((1:ℂ)+(t:ℂ)*I))*a n:=by
  unfold Zaa
  apply sum_congr rfl
  intro n hn
  have hn0:(n:ℂ) ≠ 0:=by exact_mod_cast (hS n hn).ne'
  have hexp : -((1:ℂ)+(t:ℂ)*I) = (-1:ℂ)+(-((t:ℂ)*I)):=by ring
  rw [hexp,cpow_add _ _ hn0,cpow_neg_one,cpow_def_of_ne_zero hn0,← Complex.natCast_log]
  have he:(Real.log (n:ℝ):ℂ) * -((t:ℂ)*I) =
      ((-Real.log (n:ℝ)*t:ℝ):ℂ)*I:=by push_cast; ring
  rw [he]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
noncomputable def ZaP (f:ArithmeticFunction ℂ) (H x:ℝ):ℂ:=
  (x:ℂ)*(∑ n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,f n/(n:ℂ))/(H:ℂ)
theorem Zcd {x H:ℝ} (hx:0 ≤ x) (hH:0 ≤ H) :
    ((Ioc ⌊x⌋₊ ⌊x+H⌋₊).card:ℝ) ≤ H+1:=by
  have hfloor : ⌊x⌋₊ ≤ ⌊x+H⌋₊:=Nat.floor_mono (by linarith)
  rw [Nat.card_Ioc,Nat.cast_sub hfloor]
  have hl:=Nat.lt_floor_add_one x
  have hu:=Nat.floor_le (show 0 ≤ x+H by linarith)
  have hl' : x < (⌊x⌋₊ : ℝ)+1:=hl
  linarith
theorem ZhO (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {x H:ℝ} (hx:0 < x) (hH:0 < H) :
    ‖Zab f H x - ZaP f H x‖ ≤ (H+1)/x:=by
  let S:=Ioc ⌊x⌋₊ ⌊x+H⌋₊
  have hn (n:ℕ) (hn:n ∈ S):x < (n:ℝ) ∧ (n:ℝ) ≤ x+H:=by
    obtain ⟨hl,hu⟩:=mem_Ioc.mp hn
    exact ⟨Nat.lt_of_floor_lt hl,(Nat.le_floor_iff (by linarith:0 ≤ x+H)).mp hu⟩
  have hweight (n:ℕ) (hnS:n ∈ S) : |1 - x/(n:ℝ)| ≤ H/x:=by
    have hn':=hn n hnS
    have hn0:(0:ℝ) < n:=hx.trans hn'.1
    have hratio:x/(n:ℝ) ≤ 1:=(div_le_one hn0).mpr hn'.1.le
    rw [abs_of_nonneg (by linarith)]
    apply (le_div_iff₀ hx).mpr
    have hdiv:=(div_mul_cancel₀ x hn0.ne')
    have hh:(1 - x/(n:ℝ))*x ≤ H:=by
      have hsmall:(1 - x/(n:ℝ))*x ≤
          (1 - x/(n:ℝ))*n:=
        mul_le_mul_of_nonneg_left hn'.1.le (by linarith)
      nlinarith
    exact hh
  have heq:Zab f H x - ZaP f H x =
      (∑ n ∈ S,((1 - x/(n:ℝ):ℝ):ℂ)*f n)/(H:ℂ):=by
    unfold Zab ZaP
    rw [← sub_div,mul_sum,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  rw [heq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH]
  have hs : ‖∑ n ∈ S,((1 - x/(n:ℝ):ℝ):ℂ)*f n‖ ≤
      (S.card:ℝ)*(H/x):=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ S,H/x:=by
        apply sum_le_sum
        intro n hnS
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_mul (hweight n hnS) (hf n) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      _ = _:=by simp
  calc
    _ ≤ ((S.card:ℝ)*(H/x))/H:=
      div_le_div_of_nonneg_right hs hH.le
    _ = (S.card:ℝ)/x:=by field_simp [hH.ne',hx.ne']
    _ ≤ (H+1)/x:=div_le_div_of_nonneg_right (Zcd hx.le hH.le) hx.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem ZhP {x η δ:ℝ} (hx:0 ≤ x)
    (hη:0 ≤ η) (hη1:η ≤ 1) (hδ:0 ≤ δ) (hδ1:δ ≤ 1) :
    x*(Real.exp (η*δ) - 1) ≤ 2*η*δ*x ∧
      x*Real.exp δ - x*Real.exp ((1 - η)*δ) ≤ 6*η*δ*x:=by
  have ht:0 ≤ η*δ:=mul_nonneg hη hδ
  have ht1:η*δ ≤ 1:=(mul_le_mul hη1 hδ1 hδ (by norm_num)).trans_eq (one_mul 1)
  have hp:=Real.abs_exp_sub_one_le (show |η*δ| ≤ 1 by rwa [abs_of_nonneg ht])
  have hm:=Real.abs_exp_sub_one_le (show |-(η*δ)| ≤ 1 by simpa only [abs_neg,abs_of_nonneg ht] using ht1)
  have hlo:Real.exp (η*δ) - 1 ≤ 2*η*δ:=by
    rw [abs_of_nonneg ht] at hp
    exact (le_abs_self _).trans (by simpa only [mul_assoc] using hp)
  have hhi:1 - Real.exp (-(η*δ)) ≤ 2*η*δ:=by
    rw [abs_neg,abs_of_nonneg ht] at hm
    have hh:=(neg_le_abs (Real.exp (-(η*δ)) - 1)).trans hm
    linarith
  have hexp:Real.exp δ ≤ 3:=
    (Real.exp_le_exp.mpr hδ1).trans Real.exp_one_lt_three.le
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hlo hx]
  · have he:Real.exp ((1 - η)*δ) = Real.exp δ*Real.exp (-(η*δ)):=by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hmul:=mul_le_mul_of_nonneg_left hhi (mul_nonneg hx (Real.exp_pos δ).le)
    have hcap:=mul_le_mul_of_nonneg_right hexp (mul_nonneg hx ht)
    nlinarith
lemma Zce {a b:ℝ} (ha:0 ≤ a) (hab:a ≤ b) :
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).card:ℝ) ≤ b - a+1:=by
  have he:a+(b - a) = b:=by ring
  simpa only [he] using Zcd ha (sub_nonneg.mpr hab)
theorem ZhQ {x η δ:ℝ} (hx:0 ≤ x)
    (hη:0 ≤ η) (hη1:η ≤ 1) (hδ:0 ≤ δ) (hδ1:δ ≤ 1) :
    ((Ioc ⌊x⌋₊ ⌊x*Real.exp (η*δ)⌋₊).card:ℝ) +
      ((Ioc ⌊x*Real.exp ((1 - η)*δ)⌋₊ ⌊x*Real.exp δ⌋₊).card:ℝ) ≤
        8*η*δ*x+2:=by
  have hlo:x ≤ x*Real.exp (η*δ):=by
    have hh:1 ≤ Real.exp (η*δ):=Real.one_le_exp_iff.mpr (mul_nonneg hη hδ)
    nlinarith
  have hhi:x*Real.exp ((1 - η)*δ) ≤ x*Real.exp δ:=by
    apply mul_le_mul_of_nonneg_left _ hx
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcount1:=Zce hx hlo
  have hcount2:=Zce
    (mul_nonneg hx (Real.exp_pos _).le) hhi
  obtain ⟨hw1,hw2⟩:=ZhP hx hη hη1 hδ hδ1
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
lemma ZhR (f:ℕ → ℂ) {C a b:ℝ}
    (hC:0 ≤ C) (hf : ∀ n,‖f n‖ ≤ C) (ha:0 ≤ a) (hab:a ≤ b) :
    ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f n‖ ≤ C*(b - a+1):=by
  calc
    _ ≤ ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,‖f n‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,C:=sum_le_sum (fun n _ => hf n)
    _ = C*((Ioc ⌊a⌋₊ ⌊b⌋₊).card:ℝ):=by simp [mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Zce ha hab) hC
theorem ZhS (f:ℕ → ℂ) {C d D:ℝ} (N:ℕ)
    (hC:0 ≤ C) (hf : ∀ n,‖f n‖ ≤ C) (hd:0 < d)
    (hgrid : ∀ j ≤ N,‖∑ n ∈ Ioc 0 ⌊(j:ℝ)*d⌋₊,f n‖ ≤ D)
    {u:ℝ} (hu:u ∈ Set.Icc 0 ((N:ℝ)*d)) :
    ‖∑ n ∈ Ioc 0 ⌊u⌋₊,f n‖ ≤ D+C*(d+1):=by
  let j:=⌊u/d⌋₊
  have hur:0 ≤ u/d:=div_nonneg hu.1 hd.le
  have hjN:j ≤ N:=by
    apply Nat.floor_le_of_le
    exact (div_le_iff₀ hd).mpr hu.2
  have hjlo:(j:ℝ)*d ≤ u:=by
    have hh:=Nat.floor_le hur
    exact (le_div_iff₀ hd).mp hh
  have hjhi:u ≤ (j:ℝ)*d+d:=by
    have hh:=Nat.lt_floor_add_one (u/d)
    have hh':=(div_lt_iff₀ hd).mp hh
    linarith
  have hj0:0 ≤ (j:ℝ)*d:=by positivity
  have hsplit:(∑ n ∈ Ioc 0 ⌊u⌋₊,f n) =
      (∑ n ∈ Ioc 0 ⌊(j:ℝ)*d⌋₊,f n) +
        (∑ n ∈ Ioc ⌊(j:ℝ)*d⌋₊ ⌊u⌋₊,f n):=by
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hjlo),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ Ioc 0 ⌊(j:ℝ)*d⌋₊,f n‖ +
        ‖∑ n ∈ Ioc ⌊(j:ℝ)*d⌋₊ ⌊u⌋₊,f n‖:=norm_add_le _ _
    _ ≤ D+C*(u - (j:ℝ)*d+1):=
      add_le_add (hgrid j hjN) (ZhR f hC hf hj0 hjlo)
    _ ≤ _:=by gcongr; linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZhT (f:ℝ → ℕ → ℂ) {C:ℝ}
    (hC:0 ≤ C) (hf : ∀ x n,‖f x n‖ ≤ C)
    (hmean : ∀ A:ℝ,0 < A → Tendsto
      (fun x:ℝ => (∑ n ∈ Ioc 0 ⌊A*x⌋₊,f x n)/(x:ℂ)) atTop (𝓝 0))
    (R:ℝ) (_hR:0 ≤ R) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ x:ℝ in atTop,∀ u ∈ Set.Icc (0:ℝ) (R*x),
      ‖∑ n ∈ Ioc 0 ⌊u⌋₊,f x n‖ ≤ ε*x:=by
  obtain ⟨m,hm⟩:=exists_nat_gt (max 1 (4*C/ε))
  have hm1:(1:ℝ) < m:=(le_max_left _ _).trans_lt hm
  have hm0:(0:ℝ) < m:=by linarith
  have hmpos:0 < m:=by exact_mod_cast hm0
  have hCm:C/(m:ℝ) ≤ ε/4:=by
    apply (div_le_iff₀ hm0).mpr
    have hh:=(div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hm)
    nlinarith
  let N:=⌈R*(m:ℝ)⌉₊
  have hgrid (j:ℕ) : ∀ᶠ x:ℝ in atTop,
      ‖∑ n ∈ Ioc 0 ⌊((j:ℝ)/m)*x⌋₊,f x n‖ ≤ (ε/2)*x:=by
    by_cases hj:j = 0
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      simp only [hj,Nat.cast_zero,zero_div,zero_mul,Nat.floor_zero,Ioc_self,sum_empty,norm_zero]
      exact mul_nonneg (by positivity) hx
    · have hjr:0 < (j:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hj
      have hh:=((hmean ((j:ℝ)/m) (div_pos hjr hm0)).norm).eventually
        (gt_mem_nhds (show ‖(0:ℂ)‖ < ε/2 by simpa using (show 0 < ε/2 by positivity)))
      filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with x hx hx0
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0] at hx
      exact ((div_lt_iff₀ hx0).mp hx).le
  have hall : ∀ᶠ x:ℝ in atTop,∀ j ∈ range (N+1),
      ‖∑ n ∈ Ioc 0 ⌊((j:ℝ)/m)*x⌋₊,f x n‖ ≤ (ε/2)*x:=
    (eventually_all_finset (range (N+1))).mpr (fun j _ => hgrid j)
  filter_upwards [hall,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*C/ε)]
    with x hx hx0 hxlarge
  intro u hu
  have hcover:R*x ≤ (N:ℝ)*(x/m):=by
    have hh:=mul_le_mul_of_nonneg_right (Nat.le_ceil (R*(m:ℝ)))
      (show 0 ≤ x/m by positivity)
    change R*(m:ℝ)*(x/m) ≤ (N:ℝ)*(x/m) at hh
    simpa only [mul_assoc,mul_div_cancel₀ _ hm0.ne'] using hh
  have hmesh:=ZhS (f x) N hC (hf x) (div_pos hx0 hm0)
    (fun j hj => by
      have hh:=hx j (mem_range.mpr (by omega))
      have he:(j:ℝ)*(x/m) = ((j:ℝ)/m)*x:=by ring
      simpa only [he] using hh)
    (show u ∈ Set.Icc (0:ℝ) ((N:ℝ)*(x/m)) from ⟨hu.1,hu.2.trans hcover⟩)
  have hCsmall:C ≤ (ε/4)*x:=by
    have hh:=(div_le_iff₀ hε).mp hxlarge
    nlinarith
  have hCmesh:C*(x/m) ≤ (ε/4)*x:=by
    have hh:=mul_le_mul_of_nonneg_right hCm hx0.le
    convert! hh using 1
    ring
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
lemma Zcf {ι:Type*} [Fintype ι]
    (E:ι → Finset ℕ) (z:ι → ℂ) (hz : ∀ i,‖z i‖ ≤ 1) (n:ℕ) :
    ‖binLabel E z n‖ ≤ 1:=by
  by_cases hn:n = 0
  · simp [hn]
  · rw [ZaQ hn,norm_prod]
    apply Finset.prod_le_one
    · intro i _
      exact norm_nonneg _
    · intro i _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hz i)
noncomputable def ZaG (J:ℕ) (ζ:Fin (J-1) → ℂ)
    (μ:ℂ) (P:Finset ℕ) (t:ℕ → ℝ) (x:ℝ):ArithmeticFunction ℂ:=
  ⟨fun n => (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n - μ) *
    (Zac P t n:ℂ),by simp⟩
lemma Zcg {J:ℕ} (ζ:Fin (J-1) → ℂ)
    (hζ : ∀ i,‖ζ i‖ ≤ 1) {μ:ℂ} (hμ : ‖μ‖ ≤ 1)
    {P:Finset ℕ} (t:ℕ → ℝ) (ht : ∀ p ∈ P,0 ≤ t p ∧ t p ≤ 1)
    (x:ℝ) (n:ℕ) : ‖ZaG J ζ μ P t x n‖ ≤ 2:=by
  change ‖(binLabel _ ζ n - μ)*(Zac P t n:ℂ)‖ ≤ 2
  have hl : ‖binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ n - μ‖ ≤ 2:=
    (norm_sub_le _ _).trans (by linarith [Zcf (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ hζ n])
  have hw : ‖(Zac P t n:ℂ)‖ ≤ 1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Zax ht n).1]
    exact (Zax ht n).2
  rw [norm_mul]
  exact (mul_le_mul hl hw (norm_nonneg _) (by norm_num)).trans_eq (mul_one 2)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology
lemma ZbI (S:Finset ℕ) (a:ℕ → ℂ) :
    Continuous (Zaa S a):=by
  unfold Zaa
  fun_prop
lemma ZhU (S:Finset ℕ) (a:ℕ → ℂ)
    {T δ:ℝ} (hT:0 ≤ T) (_hδ:0 ≤ δ)
    (hbound : ∀ t:ℝ,|t| ≤ T → ‖Zaa S a t‖ ≤ δ) :
    (∫ t in -T..T,‖Zaa S a t‖ ^ 2) ≤ 2*T*δ^2:=by
  have hi:IntervalIntegrable (fun t => ‖Zaa S a t‖^2) volume (-T) T:=
    ((ZbI S a).norm.pow 2).intervalIntegrable (-T) T
  have hh:=intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hi
    (intervalIntegrable_const (c:=δ^2)) (fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (hbound t (abs_le.mpr ht)) 2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,
    ←two_mul] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
noncomputable def ZaH (f:ArithmeticFunction ℂ) (δ v:ℝ):ℂ:=
  (∑ n ∈ Ioc ⌊Real.exp v⌋₊ ⌊Real.exp (v+δ)⌋₊,
    f n/(n:ℂ))/(δ:ℂ)
theorem Zbw {x H:ℝ} (hx:0 < x) (hH:0 < H) :
    0 < Real.log ((x+H)/x) ∧
      H/(x+H) ≤ Real.log ((x+H)/x) ∧
      Real.log ((x+H)/x) ≤ H/x:=by
  have hsum:0 < x+H:=by positivity
  have hr:0 < (x+H)/x:=div_pos hsum hx
  have hr1:1 < (x+H)/x:=(lt_div_iff₀ hx).mpr (by linarith)
  refine ⟨Real.log_pos hr1,?_,?_⟩
  · calc
      H/(x+H) = 1 - ((x+H)/x)⁻¹:=by field_simp [hx.ne',hsum.ne']; ring
      _ ≤ _:=Real.one_sub_inv_le_log_of_pos hr
  · calc
      _ ≤ (x+H)/x - 1:=Real.log_le_sub_one_of_pos hr
      _ = H/x:=by field_simp [hx.ne']; ring
theorem ZhV (f:ArithmeticFunction ℂ)
    {x H:ℝ} (hx:0 < x) (hH:0 < H) :
    ZaH f (Real.log ((x+H)/x)) (Real.log x) =
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,f n/(n:ℂ)) /
        (Real.log ((x+H)/x):ℂ):=by
  have hsum:0 < x+H:=by positivity
  have he:Real.log x+Real.log ((x+H)/x) = Real.log (x+H):=by
    rw [Real.log_div hsum.ne' hx.ne']
    ring
  simp only [ZaH,he,Real.exp_log hx,Real.exp_log hsum]
theorem ZhW (f:ArithmeticFunction ℂ)
    {x H:ℝ} (hx:0 < x) (hH:0 < H) :
    ZaP f H x =
      ((x*Real.log ((x+H)/x)/H:ℝ):ℂ) *
        ZaH f (Real.log ((x+H)/x)) (Real.log x):=by
  rw [ZhV f hx hH]
  have hδ:=(Zbw hx hH).1
  unfold ZaP
  push_cast
  field_simp [show (Real.log ((x+H)/x):ℂ) ≠ 0 by exact_mod_cast hδ.ne',
    show (H:ℂ) ≠ 0 by exact_mod_cast hH.ne']
theorem ZhX (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {x H:ℝ} (hx:0 < x) (hH:0 < H) :
    ‖Zab f H x‖ ≤
      ‖ZaH f (Real.log ((x+H)/x)) (Real.log x)‖ +
        (H+1)/x:=by
  have hδ:=Zbw hx hH
  have hfactor0:0 ≤ x*Real.log ((x+H)/x)/H:=
    div_nonneg (mul_nonneg hx.le hδ.1.le) hH.le
  have hfactor1:x*Real.log ((x+H)/x)/H ≤ 1:=by
    apply (div_le_one hH).mpr
    have ht:=mul_le_mul_of_nonneg_left hδ.2.2 hx.le
    simpa only [mul_div_cancel₀ _ hx.ne'] using ht
  have hrecip : ‖ZaP f H x‖ ≤
      ‖ZaH f (Real.log ((x+H)/x)) (Real.log x)‖:=by
    rw [ZhW f hx hH,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hfactor0]
    exact mul_le_of_le_one_left (norm_nonneg _) hfactor1
  calc
    _ = ‖(Zab f H x - ZaP f H x) +
        ZaP f H x‖:=by rw [sub_add_cancel]
    _ ≤ ‖Zab f H x - ZaP f H x‖ +
        ‖ZaP f H x‖:=norm_add_le _ _
    _ ≤ (H+1)/x +
        ‖ZaH f (Real.log ((x+H)/x)) (Real.log x)‖:=
      add_le_add (ZhO f hf hx hH) hrecip
    _ = _:=add_comm _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
lemma Zdp (f:ArithmeticFunction ℂ) (hf : ∀ n,‖f n‖ ≤ 1)
    {x H:ℝ} (hx:0 ≤ x) (hH:0 ≤ H) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,f n‖ ≤ H+1:=by
  calc
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,‖f n‖:=norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,(1:ℝ):=sum_le_sum (fun n _ => hf n)
    _ = ((Ioc ⌊x⌋₊ ⌊x+H⌋₊).card:ℝ):=by simp
    _ ≤ _:=Zcd hx hH
lemma ZhY (f:ArithmeticFunction ℂ) (hf : ∀ n,‖f n‖ ≤ 1)
    {x H K:ℝ} (hx:0 ≤ x) (hH:0 ≤ H) (hHK:H ≤ K) :
    ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊x+K⌋₊,f n) -
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,f n‖ ≤ K - H+1:=by
  have hab : ⌊x⌋₊ ≤ ⌊x+H⌋₊:=Nat.floor_mono (by linarith)
  have hbc : ⌊x+H⌋₊ ≤ ⌊x+K⌋₊:=Nat.floor_mono (by linarith)
  have hsub:Ioc ⌊x⌋₊ ⌊x+H⌋₊ ⊆ Ioc ⌊x⌋₊ ⌊x+K⌋₊:=
    fun _ hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hbc⟩
  have hset:Ioc ⌊x⌋₊ ⌊x+K⌋₊ \ Ioc ⌊x⌋₊ ⌊x+H⌋₊ =
      Ioc ⌊x+H⌋₊ ⌊x+K⌋₊:=by
    ext n
    simp only [Finset.mem_sdiff,mem_Ioc]
    omega
  rw [← sum_sdiff hsub,add_sub_cancel_right,hset]
  have he:x+H+(K - H) = x+K:=by ring
  simpa only [he] using Zdp f hf (by linarith:0 ≤ x+H)
    (sub_nonneg.mpr hHK)
lemma ZhZ (f:ArithmeticFunction ℂ) (hf : ∀ n,‖f n‖ ≤ 1)
    {x H:ℝ} (hx:0 ≤ x) (hH:1 ≤ H) : ‖Zab f H x‖ ≤ 2:=by
  have hH0:0 < H:=by linarith
  rw [Zab,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH0]
  apply (div_le_iff₀ hH0).mpr
  exact (Zdp f hf hx hH0.le).trans (by linarith)
theorem Zia (f:ArithmeticFunction ℂ) (hf : ∀ n,‖f n‖ ≤ 1)
    {x H K:ℝ} (hx:0 ≤ x) (hH:1 ≤ H) (hHK:H ≤ K) :
    ‖Zab f H x - Zab f K x‖ ≤
      3*(K - H+1)/H:=by
  have hH0:0 < H:=by linarith
  have hK0:0 < K:=hH0.trans_le hHK
  let S:=∑ n ∈ Ioc ⌊x⌋₊ ⌊x+H⌋₊,f n
  let T:=∑ n ∈ Ioc ⌊x⌋₊ ⌊x+K⌋₊,f n
  have he:Zab f H x - Zab f K x =
      (S - T)/(H:ℂ)+(((K - H)/H:ℝ):ℂ)*Zab f K x:=by
    dsimp [S,T,Zab]
    push_cast
    field_simp [show (H:ℂ) ≠ 0 by exact_mod_cast hH0.ne',
      show (K:ℂ) ≠ 0 by exact_mod_cast hK0.ne']
    ring
  have htail : ‖S - T‖ ≤ K - H+1:=by
    rw [norm_sub_rev]
    exact ZhY f hf hx hH0.le hHK
  have hcoef:0 ≤ (K - H)/H:=div_nonneg (sub_nonneg.mpr hHK) hH0.le
  rw [he]
  calc
    _ ≤ ‖(S - T)/(H:ℂ)‖ +
        ‖(((K - H)/H:ℝ):ℂ)*Zab f K x‖:=norm_add_le _ _
    _ = ‖S - T‖ / H+((K - H)/H) * ‖Zab f K x‖:=by
      rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hH0,Real.norm_eq_abs,abs_of_nonneg hcoef]
    _ ≤ (K - H+1)/H+((K - H)/H)*2:=
      add_le_add (div_le_div_of_nonneg_right htail hH0.le)
        (mul_le_mul_of_nonneg_left (ZhZ f hf hx (hH.trans hHK)) hcoef)
    _ = (3*(K - H)+1)/H:=by ring
    _ ≤ _:=div_le_div_of_nonneg_right (by linarith) hH0.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open PublishedInputs
theorem Zib (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {X H ε x:ℝ} (hX:0 < X) (hH:1 ≤ H)
    (hx:x ∈ Set.Icc X ((1+ε)*X)) :
    ‖Zab f H x‖ ≤
      ‖ZaH f (Real.log ((X+H)/X)) (Real.log x)‖ +
        (3*ε+3/H+H/X+1/X):=by
  have hx0:0 < x:=hX.trans_le hx.1
  have hH0:0 < H:=by linarith
  let K:ℝ:=H*x/X
  have hK0:0 < K:=div_pos (mul_pos hH0 hx0) hX
  have hHK:H ≤ K:=by
    apply (le_div_iff₀ hX).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hH0.le]
  have hKupper:K ≤ (1+ε)*H:=by
    apply (div_le_iff₀ hX).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hH0.le]
  have hratio:(x+K)/x = (X+H)/X:=by
    dsimp [K]
    field_simp
  have hlog:=ZhX f hf hx0 hK0
  rw [hratio] at hlog
  have hdiff:=Zia f hf hx0.le hH hHK
  have herror:3*(K - H+1)/H ≤ 3*ε+3/H:=by
    calc
      _ ≤ 3*(ε*H+1)/H:=by gcongr; linarith
      _ = _:=by field_simp
  have hweight:(K+1)/x = H/X+1/x:=by
    dsimp [K]
    field_simp
  have hinv:1/x ≤ 1/X:=one_div_le_one_div_of_le hX hx.1
  calc
    _ = ‖(Zab f H x - Zab f K x) +
        Zab f K x‖:=by rw [sub_add_cancel]
    _ ≤ ‖Zab f H x - Zab f K x‖ +
        ‖Zab f K x‖:=norm_add_le _ _
    _ ≤ 3*(K - H+1)/H +
        (‖ZaH f (Real.log ((X+H)/X)) (Real.log x)‖ +
          (K+1)/x):=add_le_add hdiff hlog
    _ ≤ _:=by rw [hweight]; linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped SchwartzMap
noncomputable def ZaW (η:ℝ) (hη:0 < η) (hηhalf:η < 1/2) :
    ContDiffBump (1/2:ℝ) where
  rIn:=1/2 - η
  rOut:=1/2
  rIn_pos:=by linarith
  rIn_lt_rOut:=by linarith
noncomputable def Zar (η:ℝ) (hη:0 < η) (hηhalf:η < 1/2) :
    𝓢(ℝ,ℂ):=
  ((ZaW η hη hηhalf).hasCompactSupport.toSchwartzMap
    (ZaW η hη hηhalf).contDiff).postcompCLM Complex.ofRealCLM
theorem Zch (η:ℝ) (hη:0 < η) (hηhalf:η < 1/2)
    (v:ℝ):Zar η hη hηhalf v =
      ((ZaW η hη hηhalf v:ℝ):ℂ):=rfl
theorem Zic (η:ℝ) (hη:0 < η)
    (hηhalf:η < 1/2) (v:ℝ) : ‖Zar η hη hηhalf v‖ ≤ 1:=by
  rw [Zch,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ZaW η hη hηhalf).nonneg]
  exact (ZaW η hη hηhalf).le_one
theorem Zid (η:ℝ) (hη:0 < η)
    (hηhalf:η < 1/2) {v:ℝ} (hv:v ∈ Set.Icc η (1 - η)) :
    Zar η hη hηhalf v = 1:=by
  rw [Zch]
  have hh:ZaW η hη hηhalf v = 1:=by
    apply (ZaW η hη hηhalf).one_of_mem_closedBall
    change dist v (1/2:ℝ) ≤ 1/2 - η
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hv.1,hv.2]
  rw [hh,Complex.ofReal_one]
theorem Zie (η:ℝ) (hη:0 < η)
    (hηhalf:η < 1/2) {v:ℝ} (hv:v ≤ 0 ∨ 1 ≤ v) :
    Zar η hη hηhalf v = 0:=by
  rw [Zch]
  have hh:ZaW η hη hηhalf v = 0:=by
    apply (ZaW η hη hηhalf).zero_of_le_dist
    change (1/2:ℝ) ≤ dist v (1/2:ℝ)
    rw [Real.dist_eq]
    rcases hv with hv | hv
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rw [hh,Complex.ofReal_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped SchwartzMap
lemma Zif {η δ x y:ℝ}
    (hη:0 < η) (hηhalf:η < 1/2) (hδ:0 < δ) (hx:0 < x) (hy:0 < y)
    (hout:y ≤ x ∨ x*Real.exp δ ≤ y) :
    Zar η hη hηhalf ((Real.log x+δ - Real.log y)/δ) = 0:=by
  apply Zie
  rcases hout with hlo | hhi
  · right
    apply (le_div_iff₀ hδ).mpr
    have hh:=Real.log_le_log hy hlo
    linarith
  · left
    apply div_nonpos_of_nonpos_of_nonneg _ hδ.le
    have hh:=Real.log_le_log (mul_pos hx (Real.exp_pos δ)) hhi
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero δ),Real.log_exp] at hh
    linarith
lemma Zig {η δ x y:ℝ}
    (hη:0 < η) (hηhalf:η < 1/2) (hδ:0 < δ) (hx:0 < x) (hy:0 < y)
    (hlo:x*Real.exp (η*δ) ≤ y)
    (hhi:y ≤ x*Real.exp ((1 - η)*δ)) :
    Zar η hη hηhalf ((Real.log x+δ - Real.log y)/δ) = 1:=by
  apply Zid
  constructor
  · apply (le_div_iff₀ hδ).mpr
    have hh:=Real.log_le_log hy hhi
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero _),Real.log_exp] at hh
    nlinarith
  · apply (div_le_iff₀ hδ).mpr
    have hh:=Real.log_le_log (mul_pos hx (Real.exp_pos _)) hlo
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero _),Real.log_exp] at hh
    nlinarith
theorem Zih (f:ℕ → ℂ) {K N:ℕ} {η δ x:ℝ}
    (hη:0 < η) (hηhalf:η < 1/2) (hδ:0 < δ) (hx:0 < x)
    (hK:K ≤ ⌊x⌋₊) (hN : ⌊x*Real.exp δ⌋₊ ≤ N) :
    mellinPacket (Ioc K N) f
      (ZaE (Zar η hη hηhalf) δ hδ)
      (Real.log x+δ) =
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x*Real.exp δ⌋₊,
      (f n/(n:ℂ))*Zar η hη hηhalf
        ((Real.log x+δ - Real.log (n:ℝ))/δ))/(δ:ℂ):=by
  rw [Zff]
  simp_rw [ZcL,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  symm
  apply sum_subset
  · intro n hn
    rcases mem_Ioc.mp hn with ⟨hlo,hhi⟩
    exact mem_Ioc.mpr ⟨hK.trans_lt hlo,hhi.trans hN⟩
  · intro n hn hnout
    have hn0:0 < (n:ℝ):=by
      have hh:=(Nat.zero_le K).trans_lt (mem_Ioc.mp hn).1
      exact_mod_cast hh
    have hout:(n:ℝ) ≤ x ∨ x*Real.exp δ ≤ (n:ℝ):=by
      by_cases hnx:n ≤ ⌊x⌋₊
      · left
        exact (show (n:ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hnx).trans (Nat.floor_le hx.le)
      · right
        have hnupper : ⌊x*Real.exp δ⌋₊ < n:=by
          have : ¬ n ≤ ⌊x*Real.exp δ⌋₊:=by
            intro hh
            exact hnout (mem_Ioc.mpr ⟨Nat.lt_of_not_ge hnx,hh⟩)
          omega
        exact (Nat.lt_of_floor_lt hnupper).le
    rw [Zif hη hηhalf hδ hx hn0 hout,mul_zero]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zii {η δ x:ℝ}
    (hη:0 < η) (hηhalf:η < 1/2) (hδ:0 < δ) (hδ1:δ ≤ 1) (hx:0 < x) :
    (((Ioc ⌊x⌋₊ ⌊x*Real.exp δ⌋₊).filter fun n:ℕ =>
      Zar η hη hηhalf
        ((Real.log x+δ - Real.log (n:ℝ))/δ) ≠ 1).card:ℝ) ≤
          8*η*δ*x+2:=by
  let W:=Ioc ⌊x⌋₊ ⌊x*Real.exp δ⌋₊
  let B:=W.filter fun n:ℕ => Zar η hη hηhalf
    ((Real.log x+δ - Real.log (n:ℝ))/δ) ≠ 1
  let L:=Ioc ⌊x⌋₊ ⌊x*Real.exp (η*δ)⌋₊
  let U:=Ioc ⌊x*Real.exp ((1 - η)*δ)⌋₊ ⌊x*Real.exp δ⌋₊
  have hsub:B ⊆ L ∪ U:=by
    intro n hn
    obtain ⟨hnW,hnB⟩:=mem_filter.mp hn
    obtain ⟨hnlo,hnhi⟩:=mem_Ioc.mp hnW
    have hxn:x < (n:ℝ):=Nat.lt_of_floor_lt hnlo
    have hn0:0 < (n:ℝ):=hx.trans hxn
    by_cases hlo:(n:ℝ) ≤ x*Real.exp (η*δ)
    · exact mem_union_left U (mem_Ioc.mpr ⟨hnlo,Nat.le_floor hlo⟩)
    · by_cases hhi:x*Real.exp ((1 - η)*δ) < (n:ℝ)
      · exact mem_union_right L (mem_Ioc.mpr
          ⟨(Nat.floor_lt (mul_nonneg hx.le (Real.exp_pos _).le)).mpr hhi,hnhi⟩)
      · exact False.elim (hnB (Zig
          hη hηhalf hδ hx hn0 (le_of_not_ge hlo) (le_of_not_gt hhi)))
  have hcard:(B.card:ℝ) ≤ (L.card:ℝ)+(U.card:ℝ):=by
    exact_mod_cast (card_le_card hsub).trans (card_union_le L U)
  exact hcard.trans (ZhQ hx.le hη.le (by linarith) hδ.le hδ1)
theorem Zij (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {K N:ℕ} {η δ x:ℝ}
    (hη:0 < η) (hηhalf:η < 1/2) (hδ:0 < δ) (hδ1:δ ≤ 1) (hx:0 < x)
    (hK:K ≤ ⌊x⌋₊) (hN : ⌊x*Real.exp δ⌋₊ ≤ N) :
    ‖ZaH f δ (Real.log x) -
      mellinPacket (Ioc K N) f
        (ZaE (Zar η hη hηhalf) δ hδ)
        (Real.log x+δ)‖ ≤ 16*η+4/(δ*x):=by
  let W:=Ioc ⌊x⌋₊ ⌊x*Real.exp δ⌋₊
  let w:=fun n:ℕ => Zar η hη hηhalf
    ((Real.log x+δ - Real.log (n:ℝ))/δ)
  let B:=W.filter fun n:ℕ => w n ≠ 1
  have hsum:(∑ n ∈ W,(f n/(n:ℂ) - (f n/(n:ℂ))*w n)) =
      ∑ n ∈ B,(f n/(n:ℂ) - (f n/(n:ℂ))*w n):=by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnB
    have hw:w n = 1:=by
      by_contra h
      exact hnB (mem_filter.mpr ⟨hn,h⟩)
    rw [hw,mul_one,sub_self]
  have hterm (n:ℕ) (hn:n ∈ B) :
      ‖f n/(n:ℂ) - (f n/(n:ℂ))*w n‖ ≤ 2/x:=by
    have hxn:x < (n:ℝ):=Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hn0:0 < (n:ℝ):=hx.trans hxn
    have hrecip : ‖f n/(n:ℂ)‖ ≤ 1/x:=by
      rw [norm_div,Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (hf n) hn0.le).trans
        (one_div_le_one_div_of_le hx hxn.le)
    have hw : ‖w n‖ ≤ 1:=Zic _ _ _ _
    calc
      _ ≤ ‖f n/(n:ℂ)‖ + ‖(f n/(n:ℂ))*w n‖:=norm_sub_le _ _
      _ ≤ 1/x+(1/x)*1:=by
        rw [norm_mul]
        exact add_le_add hrecip (mul_le_mul hrecip hw (norm_nonneg _) (by positivity))
      _ = 2/x:=by ring
  have hnorm : ‖∑ n ∈ W,(f n/(n:ℂ) - (f n/(n:ℂ))*w n)‖ ≤
      (B.card:ℝ)*(2/x):=by
    rw [hsum]
    exact (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq (by simp))
  have hcard:(B.card:ℝ) ≤ 8*η*δ*x+2:=
    Zii hη hηhalf hδ hδ1 hx
  rw [Zih f hη hηhalf hδ hx hK hN]
  unfold ZaH
  rw [Real.exp_add,Real.exp_log hx,← sub_div,← sum_sub_distrib,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  calc
    _ ≤ ((B.card:ℝ)*(2/x))/δ:=div_le_div_of_nonneg_right hnorm hδ.le
    _ ≤ ((8*η*δ*x+2)*(2/x))/δ:=by gcongr
    _ = 16*η+4/(δ*x):=by field_simp; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset PublishedInputs
theorem Zik (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {K N:ℕ} {X H ε η x:ℝ}
    (hX:0 < X) (hH:1 ≤ H) (hHX:H ≤ X)
    (hη:0 < η) (hηhalf:η < 1/2)
    (hx:x ∈ Set.Icc X ((1+ε)*X))
    (hK:K ≤ ⌊X⌋₊) (hN : ⌊(1+ε)*(X+H)⌋₊ ≤ N) :
    let δ:=Real.log ((X+H)/X)
    let hδ:=(Zbw hX (by linarith:0 < H)).1
    ‖Zab f H x‖ ≤
      ‖mellinPacket (Ioc K N) f
        (ZaE (Zar η hη hηhalf) δ hδ)
        (Real.log x+δ)‖ +
      (3*ε+11/H+H/X+1/X+16*η):=by
  dsimp only
  let δ:=Real.log ((X+H)/X)
  have hH0:0 < H:=by linarith
  obtain ⟨hδ,hδlo,hδhi⟩:=Zbw hX hH0
  have hδ1:δ ≤ 1:=hδhi.trans ((div_le_one hX).mpr hHX)
  have hx0:0 < x:=hX.trans_le hx.1
  have htop:x*Real.exp δ ≤ (1+ε)*(X+H):=by
    dsimp [δ]
    rw [Real.exp_log (div_pos (by linarith) hX)]
    calc
      _ ≤ ((1+ε)*X)*((X+H)/X):=
        mul_le_mul_of_nonneg_right hx.2 (by positivity)
      _ = _:=by field_simp
  have happrox:=Zij f hf hη hηhalf hδ hδ1 hx0
    (hK.trans (Nat.floor_mono hx.1)) ((Nat.floor_mono htop).trans hN)
  have hwindow:=Zib f hf hX hH hx
  have hlower:H ≤ 2*δ*x:=by
    have hbase:=(div_le_iff₀ (show 0 < X+H by linarith)).mp hδlo
    have hdouble:δ*(X+H) ≤ 2*δ*X:=by nlinarith
    have hxmul:=mul_le_mul_of_nonneg_left hx.1 hδ.le
    nlinarith
  have hendpoint:4/(δ*x) ≤ 8/H:=by
    apply (div_le_div_iff₀ (mul_pos hδ hx0) hH0).mpr
    nlinarith
  have htriangle:=norm_add_le
    (ZaH f δ (Real.log x) -
      mellinPacket (Ioc K N) f
        (ZaE (Zar η hη hηhalf) δ hδ)
        (Real.log x+δ))
    (mellinPacket (Ioc K N) f
      (ZaE (Zar η hη hηhalf) δ hδ)
      (Real.log x+δ))
  rw [sub_add_cancel] at htriangle
  change ‖Zab f H x‖ ≤ _
  change ‖Zab f H x‖ ≤
    ‖ZaH f δ (Real.log x)‖ + _ at hwindow
  dsimp only [δ] at hendpoint htriangle hwindow
  simp only [div_eq_mul_inv] at hwindow hendpoint happrox htriangle ⊢
  linarith only [hwindow,hendpoint,happrox,htriangle]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory
open scoped SchwartzMap
theorem Zil (P:𝓢(ℝ,ℂ)) {X Y:ℝ}
    (hX:0 < X) (hXY:X ≤ Y) (δ:ℝ) :
    (∫ x in X..Y,‖P (Real.log x+δ)‖ ^ 2) ≤
      Y * ∫ v:ℝ,‖P v‖ ^ 2:=by
  let Q:ℝ → ℝ:=fun v => ‖P (v+δ)‖ ^ 2
  have hQ:Continuous Q:=(P.continuous.comp (continuous_id.add_const δ)).norm.pow 2
  have hlog:ContinuousOn Real.log (Set.uIcc X Y):=by
    rw [Set.uIcc_of_le hXY]
    intro x hx
    exact (Real.continuousAt_log (hX.trans_le hx.1).ne').continuousWithinAt
  have hinv:ContinuousOn (fun x:ℝ => x⁻¹) (Set.uIcc X Y):=by
    apply continuousOn_id.inv₀
    intro x hx
    rw [Set.uIcc_of_le hXY] at hx
    exact (hX.trans_le hx.1).ne'
  have hG:ContinuousOn (fun x => Q (Real.log x)) (Set.uIcc X Y):=
    hQ.comp_continuousOn hlog
  have hchange:(∫ x in X..Y,Q (Real.log x)*x⁻¹) =
      ∫ v in Real.log X..Real.log Y,Q v:=by
    apply intervalIntegral.integral_comp_mul_deriv (f:=Real.log) (f':=fun x => x⁻¹) (g:=Q)
    · intro x hx
      rw [Set.uIcc_of_le hXY] at hx
      exact Real.hasDerivAt_log (hX.trans_le hx.1).ne'
    · exact hinv
    · exact hQ
  have hbound:(∫ x in X..Y,Q (Real.log x)) ≤
      Y * ∫ v in Real.log X..Real.log Y,Q v:=by
    rw [← hchange,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hXY hG.intervalIntegrable
      ((continuousOn_const.mul (hG.mul hinv)).intervalIntegrable)
    intro x hx
    have hx0:0 < x:=hX.trans_le hx.1
    have hratio:1 ≤ Y*x⁻¹:=by
      rw [← div_eq_mul_inv]
      exact (one_le_div hx0).mpr hx.2
    have hq:0 ≤ Q (Real.log x):=sq_nonneg _
    change Q (Real.log x) ≤ Y*(Q (Real.log x)*x⁻¹)
    nlinarith [mul_le_mul_of_nonneg_left hratio hq]
  have hI:Integrable Q:=by
    have hp:=(P.memLp 2).integrable_norm_pow (by norm_num:(2:ℕ) ≠ 0)
    exact hp.comp_add_right δ
  have hwhole:(∫ v in Real.log X..Real.log Y,Q v) ≤ ∫ v:ℝ,Q v:=by
    rw [intervalIntegral.integral_of_le (Real.log_le_log hX hXY)]
    exact setIntegral_le_integral hI (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have heq:(∫ v:ℝ,Q v) = ∫ v:ℝ,‖P v‖ ^ 2:=
    integral_add_right_eq_self (fun v:ℝ => ‖P v‖ ^ 2) δ
  exact hbound.trans ((mul_le_mul_of_nonneg_left hwhole (hX.trans_le hXY).le).trans_eq
    (congrArg (Y * ·) heq))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory PublishedInputs
theorem Zim (η:ℝ) (hη:0 < η) (hηhalf:η < 1/2) :
    ∃ C:ℝ,0 < C ∧ ∀ (f:ArithmeticFunction ℂ),(∀ n,‖f n‖ ≤ 1) →
      ∀ (K N:ℕ) (X H ε:ℝ),0 < X → 1 ≤ H → H ≤ X → 0 ≤ ε → ε ≤ 1 →
      K ≤ ⌊X⌋₊ → ⌊(1+ε)*(X+H)⌋₊ ≤ N →
      ∀ A B:ℝ,0 ≤ A → 0 ≤ B →
      (∀ T:ℝ,1 ≤ T →
        (∫ t in -T..T,‖Zae
          (Ioc K N) f t‖ ^ 2) ≤ A+B*T) →
      (1/X)*(∫ x in X..(1+ε)*X,‖Zab f H x‖ ^ 2) ≤
        C*(A+B*X/H) +
          2*ε*(3*ε+11/H+H/X+1/X+16*η)^2:=by
  obtain ⟨C,hC,hCbound⟩:=
    Zfm (Zar η hη hηhalf)
  refine ⟨8*C,by positivity,?_⟩
  intro f hf K N X H ε hX hH hHX hε hε1 hK hN A B hA hB hspectral
  have hH0:0 < H:=by linarith
  let δ:=Real.log ((X+H)/X)
  have hwidth:=Zbw hX hH0
  have hδ:0 < δ:=hwidth.1
  have hδ1:δ ≤ 1:=hwidth.2.2.trans ((div_le_one hX).mpr hHX)
  let Y:=(1+ε)*X
  have hXY:X ≤ Y:=by dsimp [Y]; nlinarith
  have hY2:Y ≤ 2*X:=by dsimp [Y]; nlinarith
  let P:=mellinPacket (Ioc K N) f
    (ZaE (Zar η hη hηhalf) δ hδ)
  let E:=3*ε+11/H+H/X+1/X+16*η
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have hP:(∫ v:ℝ,‖P v‖ ^ 2) ≤ C*(A+B/δ):=
    hCbound _ _ δ hδ hδ1 A B hA hB hspectral
  have hPnonneg:0 ≤ ∫ v:ℝ,‖P v‖ ^ 2:=
    integral_nonneg (fun _ => sq_nonneg _)
  have hlog:ContinuousOn (fun x => ‖P (Real.log x+δ)‖ ^ 2) (Set.uIcc X Y):=by
    rw [Set.uIcc_of_le hXY]
    intro x hx
    exact ((P.continuous.continuousAt.comp ((Real.continuousAt_log
      (hX.trans_le hx.1).ne').add_const δ)).norm.pow 2).continuousWithinAt
  have hpoint (x:ℝ) (hx:x ∈ Set.Icc X Y) :
      ‖Zab f H x‖ ^ 2 ≤ 2 * ‖P (Real.log x+δ)‖ ^ 2+2*E^2:=by
    have hh:=Zik f hf hX hH hHX hη hηhalf hx hK hN
    change ‖Zab f H x‖ ≤ ‖P (Real.log x+δ)‖ + E at hh
    have hn:=norm_nonneg (Zab f H x)
    have hp:=norm_nonneg (P (Real.log x+δ))
    nlinarith [sq_nonneg (‖P (Real.log x+δ)‖ - E)]
  have hshort:(∫ x in X..Y,‖Zab f H x‖ ^ 2) ≤
      2*Y*(C*(A+B/δ))+2*(Y - X)*E^2:=by
    calc
      _ ≤ ∫ x in X..Y,2 * ‖P (Real.log x+δ)‖ ^ 2+2*E^2:=
        intervalIntegral.integral_mono_on hXY (ZbS f hf hH0 X Y)
          ((hlog.const_mul 2).add continuousOn_const).intervalIntegrable hpoint
      _ = 2*(∫ x in X..Y,‖P (Real.log x+δ)‖ ^ 2)+2*(Y - X)*E^2:=by
        rw [intervalIntegral.integral_add (hlog.const_mul 2).intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      _ ≤ 2*(Y * ∫ v:ℝ,‖P v‖ ^ 2)+2*(Y - X)*E^2:=by
        gcongr
        exact Zil P hX hXY δ
      _ ≤ _:=by
        have hh:=mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*Y by positivity)
        nlinarith only [hh]
  have hlow:H ≤ 2*δ*X:=by
    have hh:=(div_le_iff₀ (show 0 < X+H by linarith)).mp hwidth.2.1
    have hmul:=mul_le_mul_of_nonneg_left hHX hδ.le
    nlinarith
  have hBδ:B/δ ≤ 2*(B*X/H):=by
    calc
      B/δ ≤ (2*B*X)/H:=by
        apply (div_le_div_iff₀ hδ hH0).mpr
        nlinarith [mul_le_mul_of_nonneg_left hlow hB]
      _ = _:=by ring
  have hbudget:2*Y*(C*(A+B/δ)) ≤ 8*C*X*(A+B*X/H):=by
    have hsmall:0 ≤ B*X/H:=by positivity
    have hfirst:2*Y*(C*(A+B/δ)) ≤
        2*(2*X)*(C*(A+2*(B*X/H))):=by gcongr
    nlinarith [mul_nonneg (by positivity:0 ≤ C*X) hA]
  have hscaled:=mul_le_mul_of_nonneg_left (hshort.trans (add_le_add hbudget (le_refl (2*(Y - X)*E^2))))
    (show 0 ≤ 1/X by positivity)
  have hright:(1/X)*(8*C*X*(A+B*X/H)+2*(Y - X)*E^2) =
      8*C*(A+B*X/H)+2*ε*E^2:=by
    dsimp [Y]
    field_simp
    ring
  rw [hright] at hscaled
  exact hscaled
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory PublishedInputs
theorem Zin (η:ℝ) (hη:0 < η) (hηhalf:η < 1/2)
    (m:ℕ) (hm:0 < m) :
    ∃ C:ℝ,0 < C ∧ ∀ (f:ArithmeticFunction ℂ),(∀ n,‖f n‖ ≤ 1) →
      ∀ X H:ℝ,0 < X → 1 ≤ H → H ≤ X → ∀ A B:ℝ,0 ≤ A → 0 ≤ B →
      (∀ T:ℝ,1 ≤ T →
        (∫ t in -T..T,‖Zae (Ioc ⌊X⌋₊ ⌊4*X⌋₊) f t‖ ^ 2) ≤ A+B*T) →
      (1/X)*(∫ x in X..2*X,‖Zab f H x‖ ^ 2) ≤
        C*(A+B*X/H) +
          2*(3/(m:ℝ)+11/H+H/X+1/X+16*η)^2:=by
  obtain ⟨C,hC,hblock⟩:=Zim η hη hηhalf
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hm1:(1:ℝ) ≤ m:=by exact_mod_cast hm
  refine ⟨4*(m:ℝ)*C,by positivity,?_⟩
  intro f hf X H hX hH hHX A B hA hB hspectral
  have hH0:0 < H:=by linarith
  let a:ℕ → ℝ:=fun j => X+(j:ℝ)*(X/m)
  let e:ℕ → ℝ:=fun j => (X/m)/a j
  let E:ℝ:=3/(m:ℝ)+11/H+H/X+1/X+16*η
  have hE:0 ≤ E:=by dsimp [E]; positivity
  have ha0:a 0 = X:=by simp [a]
  have ham:a m = 2*X:=by dsimp [a]; field_simp; ring
  have ha (j:ℕ) (hj:j ≤ m):a j ∈ Set.Icc X (2*X):=by
    have hj' : (j:ℝ) ≤ m:=by exact_mod_cast hj
    dsimp [a]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hh:=mul_le_mul_of_nonneg_right hj' (show 0 ≤ X/m by positivity)
      rw [mul_div_cancel₀ X hm0.ne'] at hh
      linarith
  have hap (j:ℕ) (hj:j ≤ m):0 < a j:=hX.trans_le (ha j hj).1
  have he (j:ℕ) (hj:j ≤ m):e j ∈ Set.Icc (0:ℝ) (1/(m:ℝ)):=by
    constructor
    · dsimp [e]; positivity
    · dsimp [e]
      apply (div_le_iff₀ (hap j hj)).mpr
      have hh:=div_le_div_of_nonneg_right (ha j hj).1 hm0.le
      simpa only [one_div_mul_eq_div] using hh
  have hstep (j:ℕ) (hj:j ≤ m):(1+e j)*a j = a (j+1):=by
    dsimp [e]
    rw [add_mul,one_mul,div_mul_cancel₀ _ (hap j hj).ne']
    simp only [a,Nat.cast_add,Nat.cast_one]
    ring
  have hcell (j:ℕ) (hj:j < m) :
      (∫ x in a j..a (j+1),‖Zab f H x‖ ^ 2) ≤
        2*X*C*(A+2*(B*X/H))+2*(X/m)*E^2:=by
    have hjle:=hj.le
    have hU:=ha j hjle
    have hU0:=hap j hjle
    have he':=he j hjle
    have he1:e j ≤ 1:=he'.2.trans ((one_div_le_one_div_of_le (by norm_num) hm1).trans_eq (one_div_one))
    have hHU:H ≤ a j:=hHX.trans hU.1
    let Ej:=3*e j+11/H+H/a j+1/a j+16*η
    have hEj0:0 ≤ Ej:=by dsimp [Ej]; positivity
    have hEj:Ej ≤ E:=by
      have h3:=mul_le_mul_of_nonneg_left he'.2 (by norm_num:(0:ℝ) ≤ 3)
      have hratio:=div_le_div_of_nonneg_left hH0.le hX hU.1
      have hinv:=one_div_le_one_div_of_le hX hU.1
      dsimp [Ej,E]
      simp only [div_eq_mul_inv] at h3 hratio hinv ⊢
      linarith only [h3,hratio,hinv]
    have hupper:(1+e j)*(a j+H) ≤ 4*X:=by
      have hh:=(ha (j+1) (by omega)).2
      have heH:=mul_le_mul_of_nonneg_right he1 hH0.le
      have hstep':=hstep j hjle
      nlinarith
    have hb:=hblock f hf ⌊X⌋₊ ⌊4*X⌋₊ (a j) H (e j) hU0 hH hHU he'.1 he1
      (Nat.floor_mono hU.1) (Nat.floor_mono hupper) A B hA hB hspectral
    rw [hstep j hjle] at hb
    have hraw:(∫ x in a j..a (j+1),‖Zab f H x‖ ^ 2) ≤
        a j*(C*(A+B*a j/H)+2*e j*Ej^2):=by
      have hh:(∫ x in a j..a (j+1),‖Zab f H x‖ ^ 2)/a j ≤
          C*(A+B*a j/H)+2*e j*Ej^2:=by
        simpa only [one_div_mul_eq_div,Ej] using hb
      simpa only [mul_comm] using (div_le_iff₀ hU0).mp hh
    have hmain:a j*(C*(A+B*a j/H)) ≤
        2*X*C*(A+2*(B*X/H)):=by
      have hr:B*a j/H ≤ 2*(B*X/H):=by
        calc
          _ ≤ B*(2*X)/H:=by gcongr; exact hU.2
          _ = _:=by ring
      calc
        _ ≤ (2*X)*(C*(A+2*(B*X/H))):=by gcongr; exact hU.2
        _ = _:=by ring
    have herr:a j*(2*e j*Ej^2) ≤ 2*(X/m)*E^2:=by
      have heq:a j*(2*e j*Ej^2) = 2*(X/m)*Ej^2:=by
        dsimp [e]
        field_simp
      rw [heq]
      gcongr
    calc
      _ ≤ a j*(C*(A+B*a j/H))+a j*(2*e j*Ej^2):=by
        simpa only [mul_add] using hraw
      _ ≤ _:=add_le_add hmain herr
  have hsplit:=intervalIntegral.sum_integral_adjacent_intervals
    (a:=a) (n:=m) (fun j _ => ZbS f hf hH0 (a j) (a (j+1)))
  rw [ha0,ham] at hsplit
  have hsum:=sum_le_sum (fun j hj => hcell j (mem_range.mp hj))
  rw [hsplit,sum_const,nsmul_eq_mul,card_range] at hsum
  have hscale:=mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1/X by positivity)
  have hright:(1/X)*((m:ℝ) *
      (2*X*C*(A+2*(B*X/H))+2*(X/m)*E^2)) =
      2*(m:ℝ)*C*(A+2*(B*X/H))+2*E^2:=by field_simp
  rw [hright] at hscale
  have hlast:2*(m:ℝ)*C*(A+2*(B*X/H)) ≤
      4*(m:ℝ)*C*(A+B*X/H):=by
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)*C by positivity) hA]
  exact hscale.trans (add_le_add hlast le_rfl)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical
lemma Zio (N:ℕ) [NeZero N] (E:ℕ → Prop) :
    (Zaz (Fin N)).probability (fun j => E j.val) =
      (((range N).filter E).card:ℝ)/N:=by
  unfold TwoPointCorrelations.FiniteLaw.probability TwoPointCorrelations.FiniteLaw.average
    Zaz
  simp only [Fintype.card_fin]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun n:ℕ => if E n then (1:ℝ) else 0) N]
  rw [sum_boole]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped Classical
lemma Zip (S:Finset ℕ) (a b:ℕ → ℂ) (t:ℝ) :
    Zaa S (fun n => a n-b n) t =
      Zaa S a t-Zaa S b t:=by
  unfold Zaa
  simp_rw [sub_div,sub_mul]
  rw [Finset.sum_sub_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
lemma Ziq (Q Y:ℝ) (hQ:1 ≤ Real.log Q) :
    ∃ j:ℕ,Y < Real.log (mrtBandUpper Q (j+1)):=by
  obtain ⟨j,hj⟩:=exists_nat_gt Y
  refine ⟨j,hj.trans_le ?_⟩
  have hjs:(j:ℝ) ≤ (j+1:ℕ):=by exact_mod_cast (show j ≤ j+1 by omega)
  exact hjs.trans (Zht Q (j+1) (by omega) hQ)
noncomputable def Zbn (Q Y:ℝ) (hQ:1 ≤ Real.log Q):ℕ:=
  Nat.find (Ziq Q Y hQ)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology
noncomputable def Zah (H:ℝ):ℝ:=(Real.log H)^(300000:ℝ)
noncomputable def Zag (H:ℝ):ℝ:=H^(1/2:ℝ)
noncomputable def ZaM (H:ℝ):ℝ:=
  Zbk (Zah H) (Zag H) (1/12)
lemma Zci:Tendsto Zah atTop atTop:=
  (tendsto_rpow_atTop (by norm_num:(0:ℝ) < 300000)).comp Real.tendsto_log_atTop
lemma Zir:Tendsto Zag atTop atTop:=
  tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/2)
lemma Zis :
    Tendsto (fun H => Zah H/Zag H) atTop (𝓝 0):=
  ZbA 300000 (by norm_num)
lemma Zit :
    Tendsto (fun H => Zag H/H) atTop (𝓝 0):=by
  have hh:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  dsimp [Zag]
  have he:H^(1/2:ℝ)/H = H^(-1/2:ℝ):=by
    calc
      _ = H^(1/2:ℝ)/H^(1:ℝ):=by rw [Real.rpow_one]
      _ = H^((1/2:ℝ)-1):=(Real.rpow_sub hH _ _).symm
      _ = _:=by norm_num
  simpa only [neg_div] using he.symm
lemma Ziu :
    ∀ᶠ H:ℝ in atTop,ZaM H =
      Real.exp ((74999/3:ℝ)*Real.log (Real.log H) - (1/3:ℝ)*Real.log (1/2:ℝ)):=by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ)] with H hH hH0
  unfold ZaM Zbk Zah Zag
  rw [Real.log_rpow hH,Real.log_rpow hH0,
    Real.log_mul (by norm_num:(1/2:ℝ) ≠ 0) hH.ne']
  congr 1
  ring
lemma Zdq:Tendsto ZaM atTop atTop:=by
  have hm:=(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (by norm_num:(0:ℝ) < 74999/3)
  have hl:Tendsto (fun H:ℝ => (74999/3:ℝ)*Real.log (Real.log H) -
      (1/3:ℝ)*Real.log (1/2:ℝ)) atTop atTop:=by
    simpa only [sub_eq_add_neg,Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (-((1/3:ℝ)*Real.log (1/2:ℝ))) hm
  have hh:=Real.tendsto_exp_atTop.comp hl
  exact hh.congr' (Ziu.mono fun _ h => h.symm)
theorem Zcj :
    ∀ᶠ H:ℝ in atTop,
      2*Real.exp 1 ≤ Zah H ∧
      Zah H ≤ Zag H ∧
      2 ≤ Real.log (Zah H) ∧ 1 ≤ Real.log (Zag H) ∧
      8192*(Real.log (Real.log (Zag H))+1) ≤
        (1/12:ℝ)*Real.log (Zah H) ∧
      2 ≤ ZaM H:=by
  have hPlog:=Real.tendsto_log_atTop.comp Zci
  have hQlog:=Real.tendsto_log_atTop.comp Zir
  filter_upwards [Zci.eventually (eventually_ge_atTop (2*Real.exp 1)),
    Zis.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    hPlog.eventually (eventually_ge_atTop 2),hQlog.eventually (eventually_ge_atTop 1),
    Zdq.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℝ)] with H hP hPQ hLP hLQ hR hLL hH
  have hH0:0 < H:=by linarith
  have hlogH:0 < Real.log H:=Real.log_pos hH
  refine ⟨hP,(div_le_one (Real.rpow_pos_of_pos hH0 _)).mp hPQ,hLP,hLQ,?_,hR⟩
  rw [Zah,Zag,Real.log_rpow hlogH,Real.log_rpow hH0,
    Real.log_mul (by norm_num:(1/2:ℝ) ≠ 0) hlogH.ne']
  simp only [Function.comp_apply] at hLL
  have hhalf:Real.log (1/2:ℝ) ≤ 0:=Real.log_nonpos (by norm_num) (by norm_num)
  nlinarith
theorem Ziv :
    Tendsto (fun H => Real.log (Zah H)/Real.log (Zag H))
      atTop (𝓝 0):=by
  have hh:=(ZbA 1 (by norm_num:(0:ℝ) < 1)).comp
    Real.tendsto_log_atTop
  simp only [Real.rpow_one] at hh
  have hs:=hh.const_mul 600000
  simp only [mul_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with H hH
  have hH0:0 < H:=by linarith
  have hlog:0 < Real.log H:=Real.log_pos hH
  rw [Zah,Zag,Real.log_rpow hlog,Real.log_rpow hH0]
  dsimp only [Function.comp_apply]
  ring
noncomputable def Zck (H:ℝ):ℝ:=
  2816*Real.exp 1*(H⁻¹+1)*(8/(Zah H)+4/(ZaM H)) +
  1024*Real.exp 2*(Zag H/H+1)/(ZaM H) +
  2*(H⁻¹+1)/(Zah H)
theorem Ziw:Tendsto Zck atTop (𝓝 0):=by
  have hH:Tendsto (fun H:ℝ => H⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have hP:=tendsto_inv_atTop_zero.comp Zci
  have hR:=tendsto_inv_atTop_zero.comp Zdq
  have hQ:=Zit
  have h1:=((hH.add_const 1).const_mul (2816*Real.exp 1)).mul
    ((hP.const_mul 8).add (hR.const_mul 4))
  have h2:=((hQ.add_const 1).const_mul (1024*Real.exp 2)).mul hR
  have h3:=((hH.add_const 1).const_mul 2).mul hP
  unfold Zck
  simpa only [Function.comp_apply,mul_zero,add_zero,div_eq_mul_inv,mul_assoc]
    using (h1.add h2).add h3
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology
noncomputable def Zas (C H:ℝ):ℝ:=
  5632*Real.exp 1*(8/Zah H+4/ZaM H)+
    2048*Real.exp 2/ZaM H+4/Zah H+
    96*Real.exp 1*C*Real.log (Zah H)/Real.log (Zag H)
noncomputable def Zaw (C H:ℝ):ℝ:=
  5632*Real.exp 1*(8/Zah H+4/ZaM H)+
    2048*Real.exp 2*Zag H/ZaM H+4/Zah H+
    48*Real.exp 1*C*Real.log (Zah H)/Real.log (Zag H)
theorem Zix (C:ℝ) :
    Tendsto (fun H => Zas C H+Zaw C H/H) atTop (𝓝 0):=by
  have h1:=Ziw.const_mul 2
  have h2:=((tendsto_inv_atTop_zero.add_const 2).mul Ziv).const_mul
    (48*Real.exp 1*C)
  have hh:=h1.add h2
  simp only [mul_zero,add_zero] at hh
  convert! hh using 1
  funext H
  dsimp only [Zas,Zaw,Zck]
  ring
theorem ZbJ {C:ℝ} (hC:0 ≤ C) :
    ∀ᶠ H:ℝ in atTop,0 ≤ Zas C H ∧ 0 ≤ Zaw C H:=by
  filter_upwards [Zcj] with H hH
  have hP:0 ≤ Zah H:=by linarith [hH.1,Real.exp_pos 1]
  have hQ:0 ≤ Zag H:=hP.trans hH.2.1
  have hR:0 ≤ ZaM H:=by linarith [hH.2.2.2.2.2]
  have hlogP:0 ≤ Real.log (Zah H):=by linarith [hH.2.2.1]
  have hlogQ:0 ≤ Real.log (Zag H):=by linarith [hH.2.2.2.1]
  constructor <;> dsimp [Zas,Zaw] <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
set_option maxHeartbeats 2000000 in
theorem Zdr [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ H:ℝ in atTop,∀ hQ:1 ≤ Real.log (Zag H),
    ∀ᶠ N:ℕ in atTop,
      let B:=Zbl (Zah H) (Zag H) (1/12)
      let J:=Zbn (Zag H) (Real.sqrt (Real.log (N:ℝ))) hQ
      ∀ (F:ℕ → ℂ),Multiplicative F → (∀ n,‖F n‖ ≤ 1) →
      ∀ (S:Set ℝ) (T:ℝ),MeasurableSet S → 0 < T →
      S ⊆ Set.Ioc (-T) T →
      (∫ t in S,‖Zaa (Ioc N (2*N)) F t‖^2) ≤
        4*(∫ t in S ∩ Zbh B.bins (B.polynomial F) B.threshold J,
          ‖Zaa (Ioc N (2*N)) F t‖^2)+
        Zas C H+Zaw C H*T/N:=by
  have h:=hGiven.out.1
  rw [loss.choose_spec,band.choose_spec,lastP.choose_spec,multLaw.choose_spec] at h
  obtain ⟨c,hc,h⟩:=h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with u hu
  intro hq
  filter_upwards [hu hq] with n hn
  intro p j F hf hF S T hs ht hsub
  exact sub_nonpos.mp (hn F hf hF S T hs ht hsub)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Ziy (g:ℕ → ℂ) (w:ℕ → ℝ)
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
lemma Zds {E:Type*} [AddCommMonoid E] (g:ℤ → E)
    (L:ℤ) (N:ℕ) :
    ∑ n ∈ Icc L (L+(N:ℤ)-1),g n = ∑ i ∈ range N,g (L+i):=by
  rw [Int.Icc_eq_finset_map,sum_map]
  simp only [sub_add_cancel,add_sub_cancel_left,Int.toNat_natCast]
  rfl
lemma Ziz (g:ℤ → ℂ) (w:ℤ → ℝ)
    (L R:ℤ) {D:ℝ} (hD:0 ≤ D)
    (hw : ∀ n,L ≤ n → 0 ≤ w n)
    (hanti:AntitoneOn w (Set.Ici L))
    (hpartial : ∀ V,L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,w n • g n‖ ≤ D*w L:=by
  by_cases hLR:L ≤ R
  · let N:=(R+1-L).toNat
    have hN:(N:ℤ) = R+1-L:=Int.toNat_of_nonneg (by omega)
    have hR:R = L+(N:ℤ)-1:=by omega
    rw [hR,Zds]
    have hh:=Ziy (fun i => g (L+i))
      (fun i => w (L+i)) hD (fun i => hw _ (by omega))
      (fun i j hij => hanti (by simp) (by simp) (by omega))
      (N:=N) (by
        intro k hk
        by_cases hk0:k = 0
        · simpa [hk0] using hD
        · rw [←Zds]
          exact hpartial _ (by omega) (by omega))
    simpa only [Nat.cast_zero,add_zero] using hh
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR),sum_empty,norm_zero]
    exact mul_nonneg hD (hw L le_rfl)
lemma ZiA (g:ℤ → ℂ) (L R:ℤ)
    {D σ:ℝ} (hL:0 < L) (hD:0 ≤ D) (hσ:0 ≤ σ)
    (hpartial : ∀ V,L ≤ V → V ≤ R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,(((n:ℝ)^(-σ):ℝ):ℂ)*g n‖ ≤ D*(L:ℝ)^(-σ):=by
  have hh:=Ziz g (fun n => (n:ℝ)^(-σ)) L R hD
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
def ZaD (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Filter Problem337
open scoped Topology
theorem ZiB [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |Z| → |Z| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R,ZaD (a*n+Z*Real.log n)‖ ≤
          A*U^(1-δ):=by
  exact hGiven.out.2.2.2.2 B hB
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Complex Problem337
noncomputable def Zbo {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (k:ZMod q):ℂ:=
  (q:ℂ)⁻¹*ZMod.dft (fun n => χ n) k
lemma ZiC {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (k:ZMod q) :
    ‖Zbo χ k‖ ≤ 1:=by
  have hsum : ‖ZMod.dft (fun n => χ n) k‖ ≤ (q:ℝ):=by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ n:ZMod q,‖ZMod.stdAddChar (-(n*k)) • χ n‖:=norm_sum_le _ _
      _ ≤ ∑ _n:ZMod q,(1:ℝ):=by
        apply sum_le_sum
        intro n _
        simpa [smul_eq_mul,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe] using χ.norm_le_one n
      _ = q:=by simp
  rw [Zbo,norm_mul,norm_inv,Complex.norm_natCast]
  have hq:0 < (q:ℝ):=by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)).trans_eq
    (inv_mul_cancel₀ hq.ne')
lemma ZiD {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (n:ZMod q) :
    χ n = ∑ k:ZMod q,Zbo χ k*ZMod.stdAddChar (k*n):=by
  have h:=congrFun ((ZMod.dft (N:=q) (E:=ℂ)).symm_apply_apply (fun n => χ n)) n
  rw [ZMod.invDFT_apply] at h
  rw [←h,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Zbo,smul_eq_mul]
  ring
lemma ZiE {q:ℕ} [NeZero q] (k:ZMod q) (n:ℤ) :
    ZMod.stdAddChar (k*(n:ZMod q)) =
      ZaD ((k.val:ℝ)/q*(n:ℝ)):=by
  conv_lhs => rw [←ZMod.natCast_zmod_val k]
  have he:(k.val:ZMod q)*(n:ZMod q) = ((k.val:ℤ)*n:ℤ):=by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold ZaD
  congr 1
  push_cast
  ring
lemma ZiF (x y:ℝ) :
    ZaD (x+y) = ZaD x*ZaD y:=
  ZeG x y
lemma ZiG {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (S:Finset ℤ) (Z:ℝ) :
    (∑ n ∈ S,χ (n:ZMod q)*ZaD (Z*Real.log (n:ℝ))) =
      ∑ k:ZMod q,Zbo χ k *
        ∑ n ∈ S,ZaD ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ)):=by
  conv_lhs => arg 2; ext n; rw [ZiD χ (n:ZMod q),sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [ZiE,ZiF,mul_assoc]
lemma ZiH {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (S:Finset ℤ) (Z K:ℝ) (_hK:0 ≤ K)
    (hbound : ∀ a:ℝ,‖∑ n ∈ S,
      ZaD (a*(n:ℝ)+Z*Real.log (n:ℝ))‖ ≤ K) :
    ‖∑ n ∈ S,χ (n:ZMod q)*ZaD (Z*Real.log (n:ℝ))‖ ≤ (q:ℝ)*K:=by
  rw [ZiG]
  calc
    _ ≤ ∑ k:ZMod q,‖Zbo χ k *
        ∑ n ∈ S,ZaD ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ))‖:=norm_sum_le _ _
    _ ≤ ∑ _k:ZMod q,K:=by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact (mul_le_mul (ZiC χ k)
        (hbound _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = (q:ℝ)*K:=by simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Problem337
open scoped Topology
lemma ZiI (t:ℝ) {n:ℤ} (hn:0 < n) :
    (n:ℂ)^(-((t:ℂ)*I)) =
      ZaD ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hnC:(n:ℂ) ≠ 0:=by exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←Complex.ofReal_log hn0.le]
  unfold ZaD
  congr 1
  push_cast
  field_simp
theorem ZiJ [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (t:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(1-δ):=by
  obtain ⟨A,δ,hA,hδ,hbound⟩:=ZiB B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro q _ χ t L R hlo hhi hL hR
  have he:(∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Finset.Icc L R,χ (n:ZMod q)*
        ZaD ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
    apply Finset.sum_congr rfl
    intro n hn
    have hLn:(L:ℝ) ≤ (n:ℝ):=by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0:(0:ℝ) < n:=hU.trans_le (hL.trans hLn)
    rw [ZiI t (by exact_mod_cast hn0)]
  rw [he]
  have hh:=ZiH χ (Finset.Icc L R) (-t/(2*Real.pi))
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
lemma ZiK {q:ℕ} (χ:DirichletCharacter ℂ q)
    (σ t:ℝ) {n:ℤ} (hn:0 < n) :
    χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) =
      (((n:ℝ)^(-σ):ℝ):ℂ)*(χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))):=by
  have hnR:(0:ℝ) < n:=by exact_mod_cast hn
  rw [show -((σ:ℂ)+(t:ℂ)*I) = ((-σ:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring]
  rw [cpow_add _ _ (by exact_mod_cast (ne_of_gt hn))]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←ofReal_cpow hnR.le]
  ring
lemma ZiL {U L σ δ D:ℝ}
    (hU:1 ≤ U) (hUL:U ≤ L) (hσ:1 ≤ σ) (hD:0 ≤ D) :
    D*U^(1-δ)*L^(-σ) ≤ D*U^(-δ):=by
  have hL:0 < L:=lt_of_lt_of_le zero_lt_one (hU.trans hUL)
  have hw:L^(-σ) ≤ U^(-1:ℝ):=by
    exact (Real.rpow_le_rpow_of_exponent_le (hU.trans hUL) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hU) hUL (by norm_num))
  calc
    _ ≤ D*U^(1-δ)*U^(-1:ℝ):=mul_le_mul_of_nonneg_left hw (by positivity)
    _ = D*U^(-δ):=by rw [mul_assoc,←Real.rpow_add (by linarith)]; congr 2; ring
theorem ZiM [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (σ t:ℝ) (L R:ℤ),1 ≤ σ →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(-δ):=by
  obtain ⟨A,δ,hA,hδ,hh⟩:=ZiJ B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with U hh hU
  intro q _ χ σ t L R hσ hlo hhi hL hR
  have hL0:0 < L:=by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hU.trans hL))
  have he:(∑ n ∈ Icc L R,χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) =
      ∑ n ∈ Icc L R,(((n:ℝ)^(-σ):ℝ):ℂ)*
        (χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))):=by
    apply sum_congr rfl
    intro n hn
    exact ZiK χ σ t (hL0.trans_le (mem_Icc.mp hn).1)
  rw [he]
  have hb:=ZiA
    (fun n => χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) L R hL0
    (D:=(q:ℝ)*A*U^(1-δ)) (by positivity) (by linarith:0 ≤ σ)
    (fun V _ hV => hh q χ t L V hlo hhi hL ((by exact_mod_cast hV:(V:ℝ) ≤ R).trans hR))
  exact hb.trans (ZiL hU hL hσ (by positivity))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zdt (f:ℤ → ℂ) {a b c:ℤ} (hab:a ≤ b) (hbc:b ≤ c) :
    (∑ n ∈ Ioc a b,f n)+(∑ n ∈ Ioc b c,f n) = ∑ n ∈ Ioc a c,f n:=by
  rw [←Ioc_union_Ioc_eq_Ioc hab hbc,sum_union]
  apply disjoint_left.mpr
  intro n hn hn'
  have:=mem_Ioc.mp hn
  have:=mem_Ioc.mp hn'
  omega
lemma ZiN (f:ℤ → ℂ) {N:ℤ} (hN:0 < N)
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
      rw [←Zdt f hpow hnext]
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
lemma Zdu {E:Type*} [AddCommMonoid E] (f:ℤ → E) (a b:ℕ) :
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
lemma ZiO {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) (s:ℂ) (hs:1 ≤ s.re)
    (hs2:s.re ≤ 2) (N:ℕ) (hN:1 ≤ N) (ht : |s.im| ≤ N) :
    ‖χ.LFunction s - ∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-s)‖ ≤ 4*((q:ℝ)+1):=by
  have hs0:0 < s.re:=by linarith
  have hNR:(1:ℝ) ≤ N:=by exact_mod_cast hN
  have hN0:(0:ℝ) < N:=by linarith
  let A:=Zaf (ZaC (fun n => χ (n:ZMod q))) 0
  have he:=Zdl (Zdm (fun n => χ (n:ZMod q)))
    (D:=(q:ℝ)+1) (by positivity) (fun t _ => Zbm hχ t) hN hs0
  rw [Zdo hχ hs0] at he
  simp only [zero_mul,sub_zero] at he
  have hp:(∑ n ∈ Icc 1 N,ZaC (fun n => χ (n:ZMod q)) n*(n:ℂ)^(-s)) =
      ∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-s):=by
    apply sum_congr rfl
    intro n hn
    have hn0:n ≠ 0:=by have:=(mem_Icc.mp hn).1; omega
    simp [ZaC,hn0]
  rw [hp] at he
  have htbound:=Zdj hN0 (by positivity:(0:ℝ) ≤ q+1)
    (Zbv _ (0:ℂ))
    (fun t (_:(N:ℝ) < t) => Zbm hχ t) hs0
  have hpow:(N:ℝ)^(-s.re) ≤ (N:ℝ)⁻¹:=by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hNR (show -s.re ≤ -1 by linarith)
  have hnorm : ‖s‖ ≤ 2+(N:ℝ):=by
    have hh:=Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at hh
    linarith
  have htail : ‖Zaq A N s‖ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹:=by
    exact htbound.trans (by
      calc
        _ ≤ ((q:ℝ)+1)*(N:ℝ)^(-s.re):=div_le_self (by positivity) hs
        _ ≤ _:=mul_le_mul_of_nonneg_left hpow (by positivity))
  have hc : ‖A N*(N:ℂ)^(-s)‖ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹:=by
    rw [norm_mul,show (N:ℂ) = ((N:ℝ):ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0,neg_re]
    exact mul_le_mul (Zbm hχ N) hpow (by positivity) (by positivity)
  have herr:χ.LFunction s - ∑ n ∈ Icc 1 N,χ (n:ZMod q)*(n:ℂ)^(-s) =
      -(A N*(N:ℂ)^(-s))+s*Zaq A N s:=by
    dsimp [A]
    rw [he]
    abel
  rw [herr]
  calc
    _ ≤ ‖A N*(N:ℂ)^(-s)‖ + ‖s‖*‖Zaq A N s‖:=by
      simpa only [norm_neg,norm_mul] using norm_add_le (-(A N*(N:ℂ)^(-s))) (s*Zaq A N s)
    _ ≤ ((q:ℝ)+1)*(N:ℝ)⁻¹+(2+(N:ℝ))*(((q:ℝ)+1)*(N:ℝ)⁻¹):=
      add_le_add hc (mul_le_mul hnorm htail (norm_nonneg _) (by positivity))
    _ ≤ 4*((q:ℝ)+1):=by
      have hNi:(N:ℝ)*(N:ℝ)⁻¹ = 1:=mul_inv_cancel₀ hN0.ne'
      have hile:(N:ℝ)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hNR
      nlinarith [Nat.cast_nonneg (α:=ℝ) q]
lemma ZiP {q:ℕ} (χ:DirichletCharacter ℂ q)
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
lemma ZiQ {α:ℝ} (hα:0 < α) :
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
noncomputable def ZbK (H α β X:ℝ):Finset ℕ:=
  Icc ⌊H*Real.log (X^α)⌋₊ ⌊H*Real.log (X^β)⌋₊
lemma ZiR {H α β X:ℝ} (hH:1 ≤ H)
    (hβ:0 ≤ β) (hX:1 ≤ X) {k:ℕ} (hk:k ∈ ZbK H α β X) :
    Real.exp (-1)*X^α ≤ Zav H k ∧ Zav H k ≤ X^β:=by
  exact Zhy hH (Real.rpow_pos_of_pos (by linarith) _)
    (Real.one_le_rpow hX hβ) hk
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem ZiS (A:ℝ) {α β:ℝ} (hα:0 < α) (hβ:β < 1) :
    ∀ᶠ N:ℕ in atTop,∀ a:ℝ,
      Real.exp (-1)*(N:ℝ)^α ≤ a → a ≤ (N:ℝ)^β →
      A ≤ a ∧ 1 ≤ a ∧ 2 ≤ (N:ℝ)/a ∧ 2*(N:ℝ) ≤ a^(4/α):=by
  have hgrow:=((tendsto_rpow_atTop hα).const_mul_atTop (Real.exp_pos (-1))).comp
    tendsto_natCast_atTop_atTop
  have hratio:=(tendsto_rpow_atTop (show 0<1-β by linarith)).comp
    tendsto_natCast_atTop_atTop
  have hlog:=(ZiQ hα).filter_mono tendsto_natCast_atTop_atTop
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
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
set_option maxHeartbeats 2000000 in
theorem Zdv [hGiven:Fact LocalBounds] (P₀ Q₀ H:ℝ)
    (hP₀:2*Real.exp 1 ≤ P₀) (hPQ:P₀ ≤ Q₀)
    (hlogP:1 ≤ Real.log P₀) (hQ₀:1 ≤ Real.log Q₀)
    (hH₀:2 ≤ Zbk P₀ Q₀ (1/12)) (hH:2 ≤ H)
    {α β:ℝ} (hα:0 < α) (hαβ:α ≤ β) (hβ:β < 1/12) :
    ∃ D:ℝ,0 < D ∧ ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      let P:=mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)
      let K:=ZbK H α β N
      let J:=Zbn Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      let B:=Zbl P₀ Q₀ (1/12)
      ∀ (F:ℕ → ℂ),Multiplicative F → (∀ n,‖F n‖ ≤ 1) →
      ∀ (E:Set ℝ) (T b:ℝ),MeasurableSet E → 0 < T → T ≤ N →
      E ⊆ Set.Ioc (-T) T → E ⊆ Zbh B.bins (B.polynomial F) B.threshold J →
      (∀ k ∈ K,∀ t ∈ E,‖ZaU P F N (Zav H k) t‖ ≤ b) →
      (∫ t in E,‖Zaa (Ioc N (2*N)) F t‖^2) ≤
        ε+22528*Real.exp 1/H+D*b^2+
        48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N:=by
  have h:=hGiven.out.2.1
  rw [multLaw.choose_spec,res.choose_spec,band.choose_spec,bins.choose_spec,cof.choose_spec,
    powerLoss.choose_spec] at h
  obtain ⟨d,hd,h⟩:=h P₀ Q₀ H hP₀ hPQ hlogP hQ₀ hH₀ hH α β hα hαβ hβ
  refine ⟨d,hd,fun e he => ?_⟩
  filter_upwards [h e he] with n hn
  intro P K J V F hf hF E T c hE ht htn he1 he2 he3
  rw [add_assoc e,add_assoc e]
  exact sub_le_iff_le_add.mp (hn F hf hF E T c hE ht htn he1 he2 he3)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem ZiT : ∃ C M:ℝ,0 < C ∧ 0 ≤ M ∧
    ∀ P Q R:ℝ,2 ≤ P → P ≤ Q → 1 ≤ R → Real.log Q=R*Real.log P →
    ∀ (A N:ℕ) [NeZero N] (r:ℕ),
      (Zaz (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A+j.val)) ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+
        ((2*r+1:ℕ):ℝ)*2^(2*r)*Q^(4*r)/(N:ℝ):=by
  obtain ⟨C,hC,hbound⟩:=Zhr
  obtain ⟨M,hM,hmass⟩:=ZcY
  refine ⟨C,M,hC,hM,?_⟩
  intro P Q R hP hPQ hR hrel A N _ r
  have hP0:0 < P:=by linarith
  have hQ1:1 ≤ Q:=by linarith
  have hR0:0 < R:=by linarith
  have hlP:0 < Real.log P:=Real.log_pos (by linarith)
  have he:Real.log (Real.log Q)-Real.log (Real.log P)=Real.log R:=by
    rw [hrel,Real.log_mul hR0.ne' hlP.ne']
    ring
  have hm:(∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) ≤ Real.log R+M:=by
    have hh:=(abs_le.mp (hmass P Q hP hPQ)).2
    rw [he] at hh
    linarith
  have hmain:C*Real.log P/Real.log Q=C/R:=by
    rw [hrel]
    field_simp
  have hb:((mrtPrimeBand P Q).card:ℝ)*Q+1 ≤ 2*Q^2:=by
    have hc:=Zhs P Q (by linarith)
    have hh:=mul_le_mul_of_nonneg_right hc (by linarith:0 ≤ Q)
    nlinarith [sq_nonneg (Q-1)]
  have hpow:=pow_le_pow_left₀ (by positivity:0 ≤ ((mrtPrimeBand P Q).card:ℝ)*Q+1) hb (2*r)
  have hpow' : (((mrtPrimeBand P Q).card:ℝ)*Q+1)^(2*r) ≤ 2^(2*r)*Q^(4*r):=by
    convert! hpow using 1
    rw [mul_pow,← pow_mul]
    congr 2
    omega
  have hh:=hbound P Q hP hPQ A N r
  rw [hmain] at hh
  apply hh.trans
  apply add_le_add
  · exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  · have hp:=mul_le_mul_of_nonneg_left hpow'
      (by positivity:0 ≤ 1/(N:ℝ)*((2*r+1:ℕ):ℝ))
    convert! hp using 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
lemma ZiU {β:ℝ} (r:ℕ)
    (hβ:β*(4*r:ℕ)<1) :
    Tendsto (fun X:ℝ => ((2*r+1:ℕ):ℝ)*2^(2*r)*(X^β)^(4*r)/X)
      atTop (𝓝 0):=by
  have hpow:=tendsto_rpow_neg_atTop (show 0 < 1-β*(4*r:ℕ) by linarith)
  have hh:=hpow.const_mul (((2*r+1:ℕ):ℝ)*2^(2*r))
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [← Real.rpow_mul_natCast hX.le,
    show -(1-β*(4*r:ℕ))=β*(4*r:ℕ)-1 by ring,Real.rpow_sub_one hX.ne']
  ring
theorem ZiV : ∃ C M:ℝ,0 < C ∧ 0 ≤ M ∧
    ∀ R β:ℝ,1 ≤ R → 0 < β → ∀ r:ℕ,β*(4*r:ℕ)<1 →
    ∀ ε:ℝ,0 < ε → ∀ᶠ X:ℝ in atTop,
    ∀ (A N:ℕ) [NeZero N],X ≤ (N:ℝ) →
      (Zaz (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand (X^(β/R)) (X^β)) (A+j.val)) ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+ε:=by
  obtain ⟨C,M,hC,hM,hbound⟩:=ZiT
  refine ⟨C,M,hC,hM,?_⟩
  intro R β hR hβ r hsmall ε hε
  have hR0:0 < R:=by linarith
  have hleft:=tendsto_rpow_atTop (div_pos hβ hR0)
  filter_upwards [hleft.eventually (eventually_ge_atTop 2),eventually_gt_atTop (1:ℝ),
    (ZiU r hsmall).eventually (eventually_lt_nhds hε)] with
    X hP hX herr
  intro A N _ hXN
  have hN0:(0:ℝ)< N:=by exact_mod_cast NeZero.pos N
  have hPQ:X^(β/R) ≤ X^β:=by
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    exact (div_le_self hβ.le hR)
  have hlog:Real.log (X^β)=R*Real.log (X^(β/R)):=by
    rw [Real.log_rpow (by linarith:0< X),Real.log_rpow (by linarith:0< X)]
    field_simp
  have hh:=hbound (X^(β/R)) (X^β) R hP hPQ hR hlog A N r
  apply hh.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ((2*r+1:ℕ):ℝ)*2^(2*r)*(X^β)^(4*r)/X:=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hXN
    _ ≤ ε:=herr.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
lemma ZiW (A N:ℕ) [NeZero N] (E:ℕ → Prop) :
    (Zaz (Fin N)).probability (fun j => E (A+j.val)) =
      (((Ico A (A+N)).filter E).card:ℝ)/N:=by
  rw [Zio N (fun n => E (A+n))]
  have he:(((range N).filter (fun n => E (A+n))).image (fun n => A+n)) =
      (Ico A (A+N)).filter E:=by
    ext n
    simp only [mem_image,mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨k,⟨hk,hEk⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,hEk⟩
    · rintro ⟨⟨hlo,hhi⟩,hEn⟩
      refine ⟨n-A,⟨by omega,?_⟩,by omega⟩
      simpa only [Nat.add_sub_of_le hlo] using hEn
  rw [← he,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
lemma ZiX (N:ℕ) [NeZero N] (E:ℕ → Prop) :
    (Zaz (Fin N)).probability (fun j => E (N+1+j.val)) =
      (((Ioc N (2*N)).filter E).card:ℝ)/N:=by
  rw [ZiW]
  have he:Ico (N+1) (N+1+N)=Ioc N (2*N):=by
    ext n
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [he]
theorem ZiY : ∃ C M:ℝ,0 < C ∧ 0 ≤ M ∧
    ∀ R β:ℝ,1 ≤ R → 0 < β → ∀ r:ℕ,β*(4*r:ℕ)<1 →
    ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      (((Ioc N (2*N)).filter fun n =>
        mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^(β/R)) ((N:ℝ)^β)) n).card:ℝ)/N ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+ε:=by
  obtain ⟨C,M,hC,hM,hbound⟩:=ZiV
  refine ⟨C,M,hC,hM,?_⟩
  intro R β hR hβ r hsmall ε hε
  have hh:=(hbound R β hR hβ r hsmall ε hε).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with N hN hN0
  let:NeZero N:=⟨hN0.ne'⟩
  have hb:=hN (N+1) N le_rfl
  rwa [ZiX] at hb
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem Zdw {ε d:ℝ} (hε:0 < ε) (hd:0 < d) :
    ∃ α β:ℝ,0 < α ∧ α ≤ β ∧ β < d ∧
      ∀ᶠ N:ℕ in atTop,
        (((Ioc N (2*N)).filter fun n =>
          mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)) n).card:ℝ)/N ≤ ε:=by
  obtain ⟨C,M,hC,_hM,hbound⟩:=ZiY
  let R:=max 1 (3*C/ε)
  have hR:1 ≤ R:=le_max_left _ _
  have hR0:0 < R:=by linarith
  have hmain:C/R ≤ ε/3:=by
    apply (div_le_iff₀ hR0).mpr
    have hh:=(div_le_iff₀ hε).mp (show 3*C/ε ≤ R from le_max_right _ _)
    nlinarith
  obtain ⟨r,hr⟩:=pow_unbounded_of_one_lt
    (3*Real.exp (2*(Real.log R+M))/ε) (by norm_num:(1:ℝ)<2)
  have htail:Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1) ≤ ε/3:=by
    have hp:(2:ℝ)^r ≤ 2^(2*r+1):=pow_le_pow_right₀ (by norm_num) (by omega)
    have hh:=(div_lt_iff₀ hε).mp (hr.trans_le hp)
    apply (div_le_iff₀ (by positivity:(0:ℝ)<2^(2*r+1))).mpr
    nlinarith
  let β:=min (d/2) (1/(8*((r:ℝ)+1)))
  have hβ:0 < β:=lt_min (by positivity) (by positivity)
  have hβd:β < d:=(min_le_left _ _).trans_lt (by linarith)
  have hsmall:β*(4*r:ℕ)<1:=by
    have hb:=min_le_right (d/2) (1/(8*((r:ℝ)+1)))
    change β ≤ _ at hb
    have hh:=(le_div_iff₀ (by positivity:0<8*((r:ℝ)+1))).mp hb
    push_cast
    nlinarith [show (0:ℝ)≤ r by positivity]
  refine ⟨β/R,β,div_pos hβ hR0,div_le_self hβ.le hR,hβd,?_⟩
  filter_upwards [hbound R β hR hβ r hsmall (ε/3) (by positivity)] with N hN
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem ZiZ :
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
lemma Zja {c d A B:ℝ} (hcd:c < d)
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
theorem Zjb [hGiven:Fact LocalBounds] : ∃ C X₀:ℝ,0 < C ∧
    ∀ N:ℕ,X₀ ≤ N →
    ∀ F:ℕ → ℂ,F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ Q P:Finset ℕ,(∀ p ∈ Q,p.Prime) → (∀ p ∈ P,p.Prime) →
    ∀ t M:ℝ,0 ≤ M →
      (∀ v:ℝ,|v-t| ≤ Real.log (N:ℝ)^8 →
        2*M ≤ Zaj F (Zad v) N) →
      ‖∑ n ∈ Icc 1 N,(Zau F Q n*conj (Zad t n)) /
        ((Zay P n:ℂ)+1)‖ ≤
      C*N*((M+1)*Real.exp (-M)+Real.log (Real.log N)/Real.log N):=by
  obtain ⟨C,X₀,hC,hmean⟩:=Zgq
  refine ⟨C,X₀,hC,?_⟩
  intro N hN F hF1 hFm hFb Q P hQ hP t M hM hd
  apply ZfO (Icc 1 N) P
    (fun n => Zau F Q n*conj (Zad t n))
  intro u hu hu1
  let G:=Zal (Zau F Q) P u
  have hG1:G 1 = 1:=ZgA F hF1 Q P hQ hP u
  have hGm:Multiplicative G:=
    (Zgy F hFm Q hQ).Zal P hP u
  have hGb:OneBounded G:=
    (Zgz F hFb Q).Zal P hu hu1
  have hh:=hmean N hN (ZaN G t)
    (Zgt G hG1 t) (Zgw G hGm t)
    (Zgu G hGb t) M hM (by
      intro v hv
      rw [Zgv]
      have hv' : |(t+v)-t| ≤ Real.log (N:ℝ)^8:=by
        simpa only [add_sub_cancel_left] using abs_le.mpr hv
      have hl:=hd (t+v) hv'
      have hm:=ZfP F (Zad (t+v)) Q P hu hu1 N
        (fun p hp => hFb p ((mem_filter.mp hp).2.pos))
        (fun p _ => by rw [ZbY])
      change Zaj F (Zad (t+v)) N ≤
        2*Zaj G (Zad (t+v)) N at hm
      linarith)
  convert! hh using 1
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [ZaN,G,Zal]
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical ComplexConjugate
theorem Zjc [hGiven:Fact LocalBounds] :
    ∃ C K X₀:ℝ,0 < C ∧ 0 ≤ K ∧
    ∀ (N:ℕ) (a:ℝ),1 ≤ a → X₀ ≤ (⌊(N:ℝ)/a⌋₊ : ℝ) →
    ∀ (F:ℕ → ℂ),F 1 = 1 → Multiplicative F → OneBounded F →
    ∀ (Q P:Finset ℕ),(∀ p ∈ Q,p.Prime) → (∀ p ∈ P,p.Prime) →
    ∀ (t M:ℝ),0 ≤ M →
      (∀ v:ℝ,|v-t| ≤ Real.log (⌊(2*N:ℝ)/a⌋₊ : ℝ)^8 →
        2*M+K ≤ Zaj F (Zad v) ⌊(2*N:ℝ)/a⌋₊) →
      ‖ZaU P (Zau F Q) N a t‖ ≤ C *
        ((M+1)*Real.exp (-M) +
          Real.log (Real.log (⌊(2*N:ℝ)/a⌋₊ : ℝ)) /
            Real.log (⌊(2*N:ℝ)/a⌋₊ : ℝ)):=by
  obtain ⟨C,X₁,hC,hmean⟩:=Zjb
  obtain ⟨K,hK,hcut⟩:=Zgo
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
  obtain ⟨hm0,hmn,hn3⟩:=Zcb N ha0 hx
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
  have hbound:=ZgI P (Zau F Q) N ha hx t
    (A:=3*C*(D+E)) (by positivity) ?_
  · change ‖ZaU P (Zau F Q) N a t‖ ≤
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
        2*M ≤ Zaj F (Zad v) k:=by
      intro v hv
      have hdist:=hcut F hFb k n hk2 hkn hkn3 v
      have hlow:=hd v (hv.trans (pow_le_pow_left₀ hlog0 hlog 8))
      change 2*M+K ≤ Zaj F (Zad v) n at hlow
      linarith
    have hpref:=hmean k (hmX.trans (by exact_mod_cast hmk)) F hF1 hFm hFb Q P hQ hP
      t M hM hdk
    have herror:=Zgp hk2 hkn hkn3 hlln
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
namespace JointDickman
open Complex Finset PublishedInputs
open scoped ComplexConjugate
lemma Zjd (f:ArithmeticFunction ℂ) (N:ℕ) (t:ℝ) :
    TwoPointCorrelations.Zaj f (TwoPointCorrelations.Zad t) N =
      ZaA f N t:=by
  have hS:TwoPointCorrelations.primesUpTo N = (Icc 2 N).filter Nat.Prime:=by
    ext p
    simp only [TwoPointCorrelations.primesUpTo,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨hp,hprime⟩
      exact ⟨⟨hprime.two_le,by omega⟩,hprime⟩
    · rintro ⟨⟨_,hp⟩,hprime⟩
      exact ⟨by omega,hprime⟩
  unfold TwoPointCorrelations.Zaj ZaA
  rw [hS,Nat.floor_natCast]
  apply sum_congr rfl
  intro p _
  unfold TwoPointCorrelations.Zad
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  rw [neg_mul]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped Classical
noncomputable def ZaI (f:ArithmeticFunction ℂ)
    (E:Finset ℕ) (w:ℕ → ℝ):ArithmeticFunction ℂ:=
  ⟨fun n => f n*(Zac E w n:ℂ),by simp⟩
lemma Zdx (f:ArithmeticFunction ℂ)
    (hf:f.IsMultiplicative) {E:Finset ℕ} (hE : ∀ p ∈ E,p.Prime) (w:ℕ → ℝ) :
    (ZaI f E w).IsMultiplicative:=by
  have hw:=ZbC hE w
  refine ⟨?_,?_⟩
  · change f 1*(Zac E w 1:ℂ)=1
    rw [hf.1,hw.1]
    simp
  · intro m n hcop
    change f (m*n)*(Zac E w (m*n):ℂ)=
      (f m*(Zac E w m:ℂ))*(f n*(Zac E w n:ℂ))
    rw [hf.2 hcop,hw.2 hcop,Complex.ofReal_mul]
    ring
lemma Zdy (f:ArithmeticFunction ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {E:Finset ℕ} {w:ℕ → ℝ}
    (hw : ∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) (n:ℕ) :
    ‖ZaI f E w n‖ ≤ 1:=by
  change ‖f n*(Zac E w n:ℂ)‖ ≤ 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Zax hw n).1]
  exact (mul_le_mul (hf n) (Zax hw n).2
    (Zax hw n).1 zero_le_one).trans_eq (mul_one 1)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
lemma Zcl (a b:ℤ):Ioc a b = Icc (a+1) b:=by
  ext n
  simp only [mem_Ioc,mem_Icc]
  omega
theorem Zje [hGiven:Fact LocalBounds] (B:ℝ) (hB:1/2 ≤ B) :
    ∃ A δ U₀:ℝ,0 < A ∧ 0 < δ ∧ 1 ≤ U₀ ∧
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
        (σ t:ℝ) (N:ℤ) (K:ℕ),
        U₀ ≤ (N:ℝ) → 1 ≤ σ →
        ((2:ℝ)^K*(N:ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (N:ℝ)^B →
        ‖∑ n ∈ Ioc N ((2:ℤ)^K*N),χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          ((q:ℝ)*A)*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)):=by
  obtain ⟨A,δ,hA,hδ,hh⟩:=ZiM B hB
  obtain ⟨U₀,hU₀⟩:=eventually_atTop.mp hh
  refine ⟨A,δ,max 1 U₀,hA,hδ,le_max_left _ _,?_⟩
  intro q _ χ σ t N K hN hσ hlo hhi
  have hN1:(1:ℝ) ≤ N:=(le_max_left _ _).trans hN
  have hN0:0 < N:=by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  apply ZiN _ hN0 (by positivity) hδ
  intro j hj
  have hNj:(N:ℝ) ≤ (2:ℝ)^j*(N:ℝ):=by
    nlinarith [one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2) (n:=j)]
  have hUj:U₀ ≤ (2:ℝ)^j*(N:ℝ):=((le_max_right _ _).trans hN).trans hNj
  have hpow:(2:ℝ)^j*(N:ℝ) ≤ (2:ℝ)^K*(N:ℝ):=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj.le) (by linarith)
  rw [Zcl]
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
theorem Zjf {B:ℝ} (hB:2 ≤ B) (U₀:ℝ) :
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
theorem Zjg {v:ℂ} {r:ℝ} (hr:r < 1) (hv : ‖v‖ ≤ r) :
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
theorem Zdz {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (p:Nat.Primes) :
    ‖Zap χ s p‖ ≤ ‖(p.val:ℂ)^(-s)‖:=by
  rw [Zap,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
noncomputable def Zbx {q:ℕ} (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  ∑' p:Nat.Primes,-Complex.log (1-Zap χ s p)
theorem Zjh {q:ℕ} (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re) :
    Summable (fun p:Nat.Primes => -Complex.log (1-Zap χ s p)):=by
  convert! (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1
theorem Zji {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {s:ℂ} (hs:1 < s.re):Complex.exp (Zbx χ s) = χ.LFunction s:=by
  rw [χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_eulerProduct_exp_log hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
noncomputable def ZaX {q:ℕ}
    (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=
  ∑' p:Nat.Primes,Zap χ s p
noncomputable def Zbp:ℝ:=
  ∑' p:Nat.Primes,2*(p.val:ℝ)^(-2:ℝ)
theorem Zcm {q:ℕ}
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    Summable (fun p:Nat.Primes => Zap χ s p):=by
  apply Summable.of_norm
  convert! (summable_dirichletSummand χ hs).subtype Nat.Prime using 1
theorem Zjj {q:ℕ}
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    ‖Zbx χ s - ZaX χ s‖ ≤
      Zbp:=by
  have hsum:Summable (fun p:Nat.Primes => 2*(p.val:ℝ)^(-2:ℝ)):=
    ((Real.summable_nat_rpow.mpr (by norm_num:(-2:ℝ) < -1)).subtype Nat.Prime).mul_left 2
  have hpoint (p:Nat.Primes) :
      ‖-Complex.log (1-Zap χ s p)-Zap χ s p‖ ≤
        2*(p.val:ℝ)^(-2:ℝ):=by
    have hhalf : ‖Zap χ s p‖ ≤ 1/2:=
      (Zdz χ p).trans (Complex.norm_prime_cpow_le_one_half p hs)
    have hnorm : ‖Zap χ s p‖ ≤ (p.val:ℝ)^(-1:ℝ):=by
      calc
        _ ≤ ‖(p.val:ℂ)^(-s)‖:=Zdz χ p
        _ = (p.val:ℝ)^(-s.re):=by
          rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
        _ ≤ _:=Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast p.property.one_le) (by linarith)
    have hlog:=Zjg (by norm_num:(1/2:ℝ) < 1)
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
  rw [Zbx,ZaX,
    ←Summable.tsum_sub (Zjh χ hs)
      (Zcm χ hs)]
  have herror:=hsum.of_norm_bounded hpoint
  exact (norm_tsum_le_tsum_norm herror.norm).trans
    (herror.norm.tsum_le_tsum hpoint hsum)
theorem Zjk {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    (Zbx χ s).re = Real.log ‖χ.LFunction s‖:=by
  rw [←Zji χ hs,Complex.norm_exp,Real.log_exp]
theorem ZdA {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:1 < s.re) :
    |(ZaX χ s).re - Real.log ‖χ.LFunction s‖| ≤
      Zbp:=by
  rw [←Zjk χ hs,abs_sub_comm]
  exact (Complex.abs_re_le_norm (Zbx χ s-ZaX χ s)).trans
    (Zjj χ hs)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Finset
open scoped BigOperators
theorem Zjl {ι:Type*} (S:Finset ι) (a b v:ι → ℝ)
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
noncomputable def Zbb {q:ℕ} (χ:DirichletCharacter ℂ q)
    (t:ℝ) (p:Nat.Primes):ℂ:=
  χ (p.val:ZMod q)*Complex.exp (-((t*Real.log p.val:ℝ):ℂ)*Complex.I)
theorem Zjm {q:ℕ} (χ:DirichletCharacter ℂ q)
    (t:ℝ) (p:Nat.Primes) : ‖Zbb χ t p‖ ≤ 1:=by
  rw [Zbb,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_im,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_sub,neg_zero,Real.exp_zero,mul_one]
  exact χ.norm_le_one (p.val:ZMod q)
theorem ZdB {q:ℕ} (χ:DirichletCharacter ℂ q)
    (σ t:ℝ) (p:Nat.Primes) :
    Zap χ ((σ:ℂ)+(t:ℂ)*I) p =
      Zbb χ t p*((p.val:ℝ)^(-σ):ℝ):=by
  have hp:(0:ℝ) < p.val:=by exact_mod_cast p.property.pos
  have hpC:(p.val:ℂ) ≠ 0:=by exact_mod_cast p.property.ne_zero
  rw [Zap,Complex.cpow_def_of_ne_zero hpC]
  rw [show (p.val:ℂ) = ((p.val:ℝ):ℂ) by simp,
    ←Complex.ofReal_log hp.le]
  have he:(Real.log (p.val:ℝ):ℂ)*(-((σ:ℂ)+(t:ℂ)*I)) =
      -((t*Real.log p.val:ℝ):ℂ)*I+((Real.log p.val*(-σ):ℝ):ℂ):=by
    push_cast; ring
  rw [he,Complex.exp_add,←Complex.ofReal_exp,←Real.rpow_def_of_pos hp]
  simp only [Zbb]
  ring
noncomputable def primeCutoff (X:ℝ):Finset Nat.Primes:=
  (Icc 2 ⌊X⌋₊).subtype Nat.Prime
theorem Zcn (f:ℕ → ℝ) (X:ℝ) :
    (∑ p ∈ primeCutoff X,f p.val) = ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,f p:=by
  exact sum_subtype_eq_sum_filter f
theorem Zjn {q:ℕ} (χ:DirichletCharacter ℂ q)
    (X t:ℝ) :
    PublishedInputs.ZaA (Zat χ) X t =
      ∑ p ∈ primeCutoff X,(1-(Zbb χ t p).re)/(p.val:ℝ):=by
  unfold PublishedInputs.ZaA
  rw [←Zcn]
  apply sum_congr rfl
  intro p _
  rw [ZbT χ p.property]
  rfl
theorem Zjo {q:ℕ} (χ:DirichletCharacter ℂ q)
    (X t:ℝ) {σ:ℝ} (hσ:1 < σ) :
    2*(∑ p ∈ primeCutoff X,(p.val:ℝ)^(-σ)) -
      (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) -
      (ZaX χ ((σ:ℂ)+(t:ℂ)*I)).re ≤
      PublishedInputs.ZaA (Zat χ) X t:=by
  have hs:1 < ((σ:ℂ)+(t:ℂ)*I).re:=by simpa using hσ
  have hb:Summable (fun p:Nat.Primes => (p.val:ℝ)^(-σ)):=
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime
  have hlin:(∑' p:Nat.Primes,(Zbb χ t p).re*(p.val:ℝ)^(-σ)) =
      (ZaX χ ((σ:ℂ)+(t:ℂ)*I)).re:=by
    rw [ZaX,Complex.re_tsum (Zcm χ hs)]
    apply tsum_congr
    intro p
    rw [ZdB,Complex.mul_re]
    simp
  rw [Zjn]
  simp_rw [div_eq_mul_inv]
  rw [←hlin]
  apply Zjl (primeCutoff X)
    (fun p => (p.val:ℝ)⁻¹) (fun p => (p.val:ℝ)^(-σ))
    (fun p => (Zbb χ t p).re) hb
    (fun _ => by positivity)
    (fun p => (Complex.abs_re_le_norm _).trans (Zjm χ t p))
  intro p _
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.property.one_le) (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma Zjp {p δ:ℝ} (hp:1 ≤ p) (_hδ:0 ≤ δ) :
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
lemma Zjq {X:ℝ} (hX:1 ≤ X) :
    (∑ p ∈ primeCutoff X,Real.log p.val/(p.val:ℝ)) ≤
      Real.log X+(Real.log 4+4):=by
  rw [Zcn (fun p:ℕ => Real.log (p:ℝ)/(p:ℝ)),ZbR,
    Erdos970.Mertens.ZbM]
  linarith [Erdos970.Mertens.E₁p.le hX]
lemma Zjr {X δ:ℝ} (hX:1 ≤ X) (hδ:0 ≤ δ) :
    (∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X,(p.val:ℝ)^(-(1+δ))) ≤
      δ*(Real.log X+(Real.log 4+4)):=by
  calc
    _ = ∑ p ∈ primeCutoff X,((p.val:ℝ)⁻¹-(p.val:ℝ)^(-(1+δ))):=by
      rw [sum_sub_distrib]
    _ ≤ ∑ p ∈ primeCutoff X,δ*(Real.log p.val/(p.val:ℝ)):=by
      apply sum_le_sum
      intro p _
      exact Zjp (by exact_mod_cast p.property.one_le) hδ
    _ = δ*∑ p ∈ primeCutoff X,Real.log p.val/(p.val:ℝ):=by rw [mul_sum]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Zjq hX) hδ
lemma Zjs {X:ℝ} (hX:2 ≤ X) :
    (∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X,(p.val:ℝ)^(-(1+1/Real.log X))) ≤
      1+(Real.log 4+4)/Real.log 2:=by
  have hlog:0 < Real.log X:=Real.log_pos (by linarith)
  have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hC:0 ≤ Real.log 4+4:=by positivity
  calc
    _ ≤ (1/Real.log X)*(Real.log X+(Real.log 4+4)):=
      Zjr (by linarith) (by positivity)
    _ = 1+(Real.log 4+4)/Real.log X:=by field_simp
    _ ≤ _:=add_le_add_right (div_le_div_of_nonneg_left hC hlog2
      (Real.log_le_log (by norm_num) hX)) _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def ZaY (s:ℂ):ℂ:=
  if s = 1 then 1 else (s-1)*riemannZeta s
@[simp] theorem Zjt:ZaY 1 = 1:=by simp [ZaY]
theorem Zco {s:ℂ} (hs:s ≠ 1):ZaY s = (s-1)*riemannZeta s:=by
  simp only [ZaY,hs,ite_false]
theorem Zju:ContinuousAt ZaY 1:=by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,Zjt]
  apply riemannZeta_residue_one.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (Zco hs).symm
theorem ZdC {s:ℂ} (hs:s ≠ 1) :
    DifferentiableAt ℂ ZaY s:=by
  have heq:ZaY =ᶠ[𝓝 s] (fun t => (t-1)*riemannZeta t):=by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact Zco ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq heq
theorem Zjv:AnalyticAt ℂ ZaY 1:=by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ Zju
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ZdC hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set
theorem Zjw:Differentiable ℂ ZaY:=by
  intro s
  by_cases hs:s = 1
  · subst s
    exact Zjv.differentiableAt
  · exact ZdC hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Set Complex
theorem Zjx : ∃ C:ℝ,0 < C ∧
    ∀ s:ℂ,‖s‖ ≤ 6 → s ≠ 1 → ‖riemannZeta s‖ ≤ C/‖s-1‖:=by
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:ℂ) 6).exists_bound_of_continuousOn
    Zjw.continuous.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun s hs hs1 => ?_⟩
  have hbound:=hC s (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs)
  rw [Zco hs1,norm_mul] at hbound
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
lemma Zjy {σ:ℝ} (hσ:1 < σ) :
    (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) ≤
      Real.log ‖riemannZeta (σ:ℂ)‖+Zbp:=by
  let χ:DirichletCharacter ℂ 1:=1
  have hs:1 < (σ:ℂ).re:=hσ
  have hlin:(ZaX χ (σ:ℂ)).re =
      ∑' p:Nat.Primes,(p.val:ℝ)^(-σ):=by
    rw [ZaX,Complex.re_tsum (Zcm χ hs)]
    apply tsum_congr
    intro p
    have hp:=ZdB χ σ 0 p
    have hpone:(p.val:ZMod 1) = 1:=Subsingleton.elim _ _
    simpa [Zbb,χ,hpone] using congrArg Complex.re hp
  have h:=(abs_le.mp (ZdA χ hs)).2
  rw [hlin] at h
  simpa using (show (∑' p:Nat.Primes,(p.val:ℝ)^(-σ)) ≤
    Real.log ‖χ.LFunction (σ:ℂ)‖+Zbp by linarith)
lemma Zjz : ∃ C:ℝ,∀ X:ℝ,Real.exp 1 ≤ X →
    (∑' p:Nat.Primes,(p.val:ℝ)^(-(1+1/Real.log X))) ≤
      Real.log (Real.log X)+C:=by
  obtain ⟨K,hK,hbound⟩:=Zjx
  refine ⟨Real.log K+Zbp,?_⟩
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
  have h:=Zjy hσ
  dsimp [σ] at h hlogbound
  linarith
lemma ZjA : ∃ C:ℝ,∀ X:ℝ,2 ≤ X →
    Real.log (Real.log X)-C ≤ ∑ p ∈ primeCutoff X,(p.val:ℝ)⁻¹:=by
  obtain ⟨C,hC⟩:=Erdos970.Mertens.ZcC
  refine ⟨C,?_⟩
  intro X hX
  have h:=(abs_le.mp (hC X hX)).1
  rw [Zcn (fun p:ℕ => (p:ℝ)⁻¹),ZbR]
  simp only [one_div] at h
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
theorem ZjB : ∃ C:ℝ,
    ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q)
      (X:ℝ),max 2 (Real.exp 1) ≤ X → ∀ t:ℝ,
      Real.log (Real.log X) -
        Real.log ‖χ.LFunction ((1+1/Real.log X:ℝ)+(t:ℂ)*I)‖ - C ≤
        PublishedInputs.ZaA (Zat χ) X t:=by
  obtain ⟨K,hK⟩:=Zjz
  obtain ⟨M,hM⟩:=ZjA
  let E:ℝ:=1+(Real.log 4+4)/Real.log 2
  refine ⟨2*M+2*E+K+Zbp,?_⟩
  intro q _ χ X hX t
  have hX2:2 ≤ X:=(le_max_left _ _).trans hX
  have hXe:Real.exp 1 ≤ X:=(le_max_right _ _).trans hX
  have hlog:0 < Real.log X:=Real.log_pos (by linarith)
  have hs:1 < 1+1/Real.log X:=by linarith [one_div_pos.mpr hlog]
  have hdist:=Zjo χ X t hs
  have hmass:=hM X hX2
  have hdamp:=Zjs hX2
  have htotal:=hK X hXe
  have hsC:1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re:=by simpa using hs
  have hlinear:=(abs_le.mp (ZdA χ hsC)).2
  dsimp [E]
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
set_option maxHeartbeats 2000000 in
theorem ZjC [hGiven:Fact LocalBounds] {J:ℕ} (hJ:0 < J)
    (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) {A H α β:ℝ}
    (hA:0 < A) (hH:2 ≤ H) (hα:0 < α) (hαβ:α ≤ β)
    (hαJ:α ≤ (1:ℝ)/J) (hβ:β < 1/12) {ε:ℝ} (hε:0 < ε) :
    ∃ T:ℝ,0 < T ∧ ∀ᶠ N:ℕ in atTop,
      ∀ x:ℝ,(N:ℝ)/A ≤ x →
      ∀ ζ:Fin (J-1) → ℂ,(∀ i,‖ζ i‖ ≤ 1) →
      ∀ w:ℕ → ℝ,(∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ k ∈ ZbK H α β N,∀ t:ℝ,T ≤ |t| → |t| ≤ N →
      ‖ZaU (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β))
        (ZaI
          (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E w)
        N (Zav H k) t‖ ≤ ε:=by
  have h:=hGiven.out.2.2.1
  rw [wm.choose_spec,bins.choose_spec,cof.choose_spec,bin.choose_spec] at h
  exact h J hJ E hE A H α β hA hH hα hαβ hαJ hβ ε hε
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem ZjD [hGiven:Fact LocalBounds] (P₀ Q₀:ℝ)
    (hP₀:2*Real.exp 1 ≤ P₀) (hPQ:P₀ ≤ Q₀)
    (hlogP:1 ≤ Real.log P₀) (hQ₀:1 ≤ Real.log Q₀)
    (hH₀:2 ≤ Zbk P₀ Q₀ (1/12))
    {J:ℕ} (hJ:0 < J) (E₀:Finset ℕ) (hE₀ : ∀ p ∈ E₀,p.Prime)
    {A ε:ℝ} (hA:0 < A) (hε:0 < ε) :
    ∃ T₀:ℝ,0 < T₀ ∧ ∀ᶠ N:ℕ in atTop,
      let B:=Zbl P₀ Q₀ (1/12)
      let L:=Zbn Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      ∀ x:ℝ,(N:ℝ)/A ≤ x →
      ∀ ζ:Fin (J-1) → ℂ,(∀ i,‖ζ i‖ ≤ 1) →
      ∀ w:ℕ → ℝ,(∀ p ∈ E₀,0 ≤ w p ∧ w p ≤ 1) →
      let F:=ZaI
        (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E₀ w
      ∀ S:Set ℝ,MeasurableSet S → S ⊆ Set.Ioc (-(N:ℝ)) N →
      S ⊆ Zbh B.bins (B.polynomial F) B.threshold L →
      (∀ t ∈ S,T₀ ≤ |t|) →
      (∫ t in S,‖Zaa (Ioc N (2*N)) F t‖^2) ≤ ε:=by
  let H:=max 2 (90112*Real.exp 1/ε)
  have hH:2 ≤ H:=le_max_left _ _
  have hHpos:0 < H:=by linarith
  have hwidth:22528*Real.exp 1/H ≤ ε/4:=by
    apply (div_le_iff₀ hHpos).mpr
    have hh:=(div_le_iff₀ hε).mp (show 90112*Real.exp 1/ε ≤ H from le_max_right _ _)
    nlinarith only [hh]
  have hd:0 < min (1/12:ℝ) ((1:ℝ)/J):=lt_min (by norm_num) (by positivity)
  obtain ⟨α,β,hα,hαβ,hβsmall,hdensity⟩:=
    Zdw (show 0<ε/(192*Real.exp 1) by positivity) hd
  have hβ:β < 1/12:=hβsmall.trans_le (min_le_left _ _)
  have hαJ:α ≤ (1:ℝ)/J:=hαβ.trans (hβsmall.le.trans (min_le_right _ _))
  obtain ⟨D,hD,henergy⟩:=Zdv P₀ Q₀ H hP₀ hPQ hlogP hQ₀ hH₀ hH hα hαβ hβ
  let b:=min 1 (ε/(4*D))
  have hb:0 < b:=lt_min (by norm_num) (by positivity)
  have hb1:b ≤ 1:=min_le_left _ _
  have hbcost:D*b^2 ≤ ε/4:=by
    have hh:=(le_div_iff₀ (by positivity:0<4*D)).mp
      (show b ≤ ε/(4*D) from min_le_right _ _)
    have hb2:b^2 ≤ b:=by nlinarith only [hb,hb1]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hb2 hD.le]
  obtain ⟨T₀,hT₀,hcofactor⟩:=ZjC hJ E₀ hE₀ hA hH hα hαβ hαJ hβ hb
  refine ⟨T₀,hT₀,?_⟩
  filter_upwards [henergy (ε/4) (by positivity),hcofactor,hdensity,
    eventually_ge_atTop (1:ℕ)] with N henergy hcofactor hdensity hN
  dsimp only at henergy ⊢
  intro x hx ζ hζ w hw S hSm hSN hSres hST
  let F:=ZaI
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E₀ w
  have hmult:=Zdx
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ)
    (ZbQ _ _) hE₀ w
  have hnorm : ∀ n,‖F n‖ ≤ 1:=Zdy _
    (Zcf _ ζ hζ) hw
  have he:=henergy F (fun _ _ _ _ hcop => hmult.2 hcop) hnorm
    S N b hSm (by exact_mod_cast lt_of_lt_of_le (by norm_num:0<1) hN) le_rfl hSN hSres
    (by
      intro k hk t ht
      apply hcofactor x hx ζ hζ w hw k hk t (hST t ht)
      obtain ⟨hlo,hhi⟩:=hSN ht
      exact abs_le.mpr ⟨hlo.le,hhi⟩)
  have hdensity' : 48*Real.exp 1*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)))).card:ℝ)/N ≤ ε/4:=by
    have hh:=mul_le_mul_of_nonneg_left hdensity (by positivity:0 ≤ 48*Real.exp 1)
    convert! hh using 1 <;> field_simp
    norm_num
  change (∫ t in S,‖Zaa (Ioc N (2*N)) F t‖^2) ≤ ε
  linarith only [he,hwidth,hbcost,hdensity']
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem ZjE [hGiven:Fact LocalBounds] {J:ℕ} (hJ:0 < J)
    : ∃ C:ℝ,0 < C ∧ ∀ᶠ H:ℝ in atTop,
    ∀ (E:Finset ℕ),(∀ p ∈ E,p.Prime) → ∀ A:ℝ,0 < A →
    ∃ T₀:ℝ,0 < T₀ ∧
    ∀ᶠ N:ℕ in atTop,∀ x:ℝ,(N:ℝ)/A ≤ x →
      ∀ ζ:Fin (J-1) → ℂ,(∀ i,‖ζ i‖ ≤ 1) →
      ∀ w:ℕ → ℝ,(∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ S:Set ℝ,MeasurableSet S → ∀ T:ℝ,0 < T → T ≤ N →
      S ⊆ Set.Ioc (-T) T → (∀ t ∈ S,T₀ ≤ |t|) →
      (∫ t in S,‖Zaa (Ioc N (2*N))
        (ZaI
          (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E w) t‖^2) ≤
        4/H+Zas C H+Zaw C H*T/N:=by
  obtain ⟨C,hC,hcanonical⟩:=Zdr
  refine ⟨C,hC,?_⟩
  filter_upwards [hcanonical,Zcj,
    eventually_gt_atTop (0:ℝ)] with H hcan hscale hH
  obtain ⟨hP,hPQ,hlogP,hQ,hbudget,hR⟩:=hscale
  intro E hE A hA
  obtain ⟨T₀,hT₀,hex⟩:=ZjD (Zah H) (Zag H)
    hP hPQ (by linarith) hQ hR hJ E hE hA (by positivity:0<(1:ℝ)/H)
  refine ⟨T₀,hT₀,?_⟩
  filter_upwards [hcan hQ,hex] with N hcan hex
  dsimp only at hcan hex
  intro x hx ζ hζ w hw S hSm T hT hTN hS hST
  let F:=ZaI
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E w
  let B:=Zbl (Zah H) (Zag H) (1/12)
  let L:=Zbn (Zag H) (Real.sqrt (Real.log (N:ℝ))) hQ
  let R:=S ∩ Zbh B.bins (B.polynomial F) B.threshold L
  have hRm:MeasurableSet R:=hSm.inter
    (ZcZ _ _ _ (B.Zda F) L)
  have hRN:R ⊆ Set.Ioc (-(N:ℝ)) N:=by
    intro t ht
    have hh:=hS ht.1
    exact ⟨by linarith [hh.1],hh.2.trans hTN⟩
  have he:=hex x hx ζ hζ w hw R hRm hRN Set.inter_subset_right
    (fun t ht => hST t ht.1)
  have hm:=Zdx
    (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ)
    (ZbQ _ _) hE w
  have hn : ∀ n,‖F n‖ ≤ 1:=Zdy _
    (Zcf _ ζ hζ) hw
  have hc:=hcan F (fun _ _ _ _ hcop => hm.2 hcop) hn S T hSm hT hS
  dsimp only [R,B,L] at he
  linear_combination hc+4*he
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Complex
theorem ZjF (a:ℕ → ℂ) {X Y T D t:ℝ}
    (hX:0 < X) (hXY:X ≤ Y) (hY:Y ≤ 4*X) (hT:0 ≤ T) (hD:0 ≤ D) (ht : |t| ≤ T)
    (hprefix : ∀ u ∈ Set.Icc X Y,‖∑ n ∈ Icc 0 ⌊u⌋₊,a n‖ ≤ D) :
    ‖Zaa (Ioc ⌊X⌋₊ ⌊Y⌋₊) a t‖ ≤
      (5+3*T)*D/X:=by
  let s:ℂ:=1+(t:ℂ)*I
  let φ:ℝ → ℂ:=fun u => (u:ℂ)^(-s)
  let φ' : ℝ → ℂ:=fun u => (-s)*(u:ℂ)^(-(s+1))
  have hs:s.re = 1:=by simp [s]
  have hs0:s ≠ 0:=by intro hh; rw [hh] at hs; simp at hs
  have hsnorm : ‖s‖ ≤ 1+T:=by
    have hh:=norm_add_le (1:ℂ) ((t:ℂ)*I)
    simp only [norm_one,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh.trans (by linarith)
  have hd (u:ℝ) (hu:u ∈ Set.Icc X Y):HasDerivAt φ (φ' u) u:=by
    have hu0:0 < u:=hX.trans_le hu.1
    dsimp [φ,φ']
    rw [show -(s+1) = -s - 1 by ring]
    exact hasDerivAt_ofReal_cpow_const hu0.ne' (neg_ne_zero.mpr hs0)
  have hc:ContinuousOn φ' (Set.Icc X Y):=by
    intro u hu
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (hX.trans_le hu.1).ne'))).continuousWithinAt
  have hv (u:ℝ) (hu:u ∈ Set.Icc X Y) : ‖φ u‖ ≤ 1/X:=by
    have hu0:0 < u:=hX.trans_le hu.1
    dsimp [φ]
    rw [norm_cpow_eq_rpow_re_of_pos hu0,neg_re,hs]
    simpa only [Real.rpow_neg_one,one_div] using one_div_le_one_div_of_le hX hu.1
  have hv' (u:ℝ) (hu:u ∈ Set.Icc X Y) : ‖φ' u‖ ≤ (1+T)/X^2:=by
    have hu0:0 < u:=hX.trans_le hu.1
    have hp:X^2 ≤ u^2:=pow_le_pow_left₀ hX.le hu.1 2
    dsimp [φ']
    rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos hu0]
    have he:(-(s+1)).re = (-2:ℝ):=by norm_num [hs]
    rw [he]
    have hpow:u^(-2:ℝ) = 1/u^2:=by
      rw [Real.rpow_neg hu0.le,Real.rpow_two,one_div]
    rw [hpow,one_div,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hsnorm (sq_nonneg u)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hX) hp)
  have hb:=ZeH a φ φ' hX.le hXY hD
    (show 0 ≤ 1/X by positivity) (show 0 ≤ (1+T)/X^2 by positivity)
    hd hc hv hv' hprefix
  rw [ZhN _ _ (by
    intro n hn
    exact (Nat.zero_le ⌊X⌋₊).trans_lt (mem_Ioc.mp hn).1)]
  change ‖∑ n ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊,φ n*a n‖ ≤ _
  apply hb.trans
  calc
    _ ≤ D*(2*(1/X)+(1+T)/X^2*(4*X-X)):=by gcongr
    _ = _:=by field_simp; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ZjG (f:ℝ → ℕ → ℂ) {C:ℝ}
    (hC:0 ≤ C) (hf : ∀ x n,‖f x n‖ ≤ C) (hf0 : ∀ x,f x 0 = 0)
    (hmean : ∀ A:ℝ,0 < A → Tendsto
      (fun x:ℝ => (∑ n ∈ Ioc 0 ⌊A*x⌋₊,f x n)/(x:ℂ)) atTop (𝓝 0))
    {a b T ε:ℝ} (ha:0 < a) (hb:0 < b) (hT:0 ≤ T) (hε:0 < ε) :
    ∀ᶠ x:ℝ in atTop,∀ N:ℕ,a*x ≤ N → (N:ℝ) ≤ b*x →
      ∀ t:ℝ,|t| ≤ T → ‖Zaa (Ioc N (2*N)) (f x) t‖ ≤ ε:=by
  let δ:=ε*a/(5+3*T)
  have hd:0 < 5+3*T:=by linarith
  have hδ:0 < δ:=by dsimp [δ]; positivity
  filter_upwards [ZhT f hC hf hmean (2*b)
    (by positivity) hδ,eventually_gt_atTop (0:ℝ)] with x hpre hx
  intro N hlo hhi t ht
  have hn:(0:ℝ)< N:=(mul_pos ha hx).trans_le hlo
  have hp : ∀ u ∈ Set.Icc (N:ℝ) (2*(N:ℝ)),
      ‖∑ n ∈ Icc 0 ⌊u⌋₊,f x n‖ ≤ δ*x:=by
    intro u hu
    rw [←Ioc_insert_left (Nat.zero_le ⌊u⌋₊),sum_insert (by simp),hf0,zero_add]
    exact hpre u ⟨hn.le.trans hu.1,hu.2.trans (by linarith)⟩
  have hh:=ZjF (f x) hn
    (by linarith:(N:ℝ) ≤ 2*N) (by linarith:2*(N:ℝ) ≤ 4*N)
    hT (mul_nonneg hδ.le hx.le) ht hp
  have heq:(2*N:ℝ) = ((2*N:ℕ):ℝ):=by push_cast; rfl
  rw [heq,Nat.floor_natCast,Nat.floor_natCast] at hh
  apply hh.trans
  calc
    (5+3*T)*(δ*x)/(N:ℝ) = ε*(a*x)/(N:ℝ):=by dsimp [δ]; field_simp
    _ ≤ ε:=(div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left hlo hε.le)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology
theorem ZjH {J:ℕ} (hJ:0< J)
    (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖≤1) (μ:ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D:ℝ,0< D → Tendsto (Zbg J ζ μ D) atTop (𝓝 0))
    (E:Finset ℕ) (hE : ∀ p∈E,p.Prime) (w:ℕ → ℝ)
    (hw : ∀ p∈E,0≤ w p ∧ w p≤1)
    {a b U ε:ℝ} (ha:0< a) (hb:0< b) (hU:0< U) (hε:0<ε) :
    ∀ᶠ x:ℝ in atTop,∀ N:ℕ,a*x≤ N → (N:ℝ)≤ b*x →
      (∫ t in -U..U,‖Zaa (Ioc N (2*N))
        (ZaG J ζ μ E w x) t‖^2) ≤ ε:=by
  let δ:=Real.sqrt (ε/(2*U))
  have hδ:0<δ:=Real.sqrt_pos.mpr (by positivity)
  have hpref : ∀ D:ℝ,0< D → Tendsto
      (fun x:ℝ => (∑ n ∈ Ioc 0 ⌊D*x⌋₊,
        ZaG J ζ μ E w x n)/(x:ℂ)) atTop (𝓝 0):=by
    intro D hD
    have hh:=(Zfc hJ ζ μ hmean hE w hD).const_mul (D:ℂ)
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp only [ZbW,ZaG,ArithmeticFunction.coe_mk]
    have hDc:(D:ℂ)≠0:=by exact_mod_cast hD.ne'
    have hxc:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
    field_simp
  have hlo:=ZjG
    (fun x n => ZaG J ζ μ E w x n) (by norm_num:(0:ℝ)≤2)
    (Zcg ζ hζ hμ w hw)
    (fun x => (ZaG J ζ μ E w x).map_zero)
    hpref ha hb hU.le hδ
  filter_upwards [hlo] with x hx
  intro N hN hN'
  have hh:=ZhU (Ioc N (2*N))
    (ZaG J ζ μ E w x) hU.le hδ.le (hx N hN hN')
  apply hh.trans_eq
  dsimp [δ]
  rw [Real.sq_sqrt (by positivity)]
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
lemma ZdD (K:Finset ℕ) (f:ℕ → ℂ) (c:ℂ) (t:ℝ) :
    Zaa K (fun n => c*f n) t = c*Zaa K f t:=by
  simp only [Zaa,mul_div_assoc,mul_assoc,mul_sum]
lemma ZjI (K:Finset ℕ) (f g:ℕ → ℂ) {c:ℂ}
    (hc : ‖c‖ ≤ 1) {T:ℝ} (hT:0 ≤ T) {S:Set ℝ}
    (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S,‖Zaa K (fun n => f n-c*g n) t‖^2) ≤
      2*(∫ t in S,‖Zaa K f t‖^2)+
      2*(∫ t in S,‖Zaa K g t‖^2):=by
  have hi (a:ℕ → ℂ):=ZbZ
    (ZbI K a) hT hS
  calc
    _ ≤ ∫ t in S,(2*‖Zaa K f t‖^2+
        2*‖Zaa K g t‖^2):=by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        (((hi f).const_mul 2).add ((hi g).const_mul 2))
      intro t _
      rw [Zip,ZdD]
      have hn:=norm_sub_le (Zaa K f t) (c*Zaa K g t)
      have hm : ‖c*Zaa K g t‖ ≤ ‖Zaa K g t‖:=by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hc
      change ‖Zaa K f t-c*Zaa K g t‖^2 ≤
        2*‖Zaa K f t‖^2+2*‖Zaa K g t‖^2
      nlinarith [norm_nonneg (Zaa K f t),
        norm_nonneg (Zaa K g t),
        norm_nonneg (Zaa K f t-c*Zaa K g t),
        sq_nonneg (‖Zaa K f t‖-‖Zaa K g t‖)]
    _ = _:=by
      rw [integral_add ((hi f).const_mul 2) ((hi g).const_mul 2),
        integral_const_mul,integral_const_mul]
lemma ZjJ (K:Finset ℕ) (f:ℕ → ℂ)
    {T U:ℝ} (hT:0 ≤ T) (hU:0 ≤ U) :
    (∫ t in -T..T,‖Zaa K f t‖^2) ≤
      (∫ t in -U..U,‖Zaa K f t‖^2)+
      (∫ t in Set.Ioc (-T) T \ Set.Ioc (-U) U,‖Zaa K f t‖^2):=by
  have hi:=ZbZ
    (ZbI K f) hT (Set.Subset.refl (Set.Ioc (-T) T))
  have he:=integral_inter_add_sdiff measurableSet_Ioc hi (t:=Set.Ioc (-U) U)
  have hb:=ZfH (ZbI K f)
    hU (Set.inter_subset_right:Set.Ioc (-T) T ∩ Set.Ioc (-U) U ⊆ Set.Ioc (-U) U)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  rw [←he]
  exact add_le_add hb le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
lemma ZjK (f:ℕ → ℂ) {C:ℝ}
    (_hC:0 ≤ C) (hf : ∀ n,‖f n‖ ≤ C) {N:ℕ} (hN:0 < N)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zaa (Ioc N (2*N)) f t‖^2) ≤
      16*Real.exp 1*C^2*(T/N+1):=by
  have hn:(0:ℝ)< N:=by exact_mod_cast hN
  have hs:(∑ n ∈ Ioc N (2*N),‖f n/(n:ℂ)‖^2) ≤ C^2/(N:ℝ):=by
    calc
      _ ≤ ∑ n ∈ Ioc N (2*N),C^2*((n:ℝ)^2)⁻¹:=by
        apply sum_le_sum
        intro n hmem
        have hnr:(0:ℝ)< n:=by exact_mod_cast hN.trans (mem_Ioc.mp hmem).1
        rw [norm_div,Complex.norm_natCast,div_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf n) 2) (by positivity)
      _ = C^2*(∑ n ∈ Ioc N (2*N),((n:ℝ)^2)⁻¹):=(mul_sum _ _ _).symm
      _ ≤ C^2*((N:ℝ)⁻¹-((2*N:ℕ):ℝ)⁻¹):=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN.ne' (by omega)) (sq_nonneg _)
      _ ≤ C^2/(N:ℝ):=by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)
  have hb:=ZfC (Ioc N (2*N)) (N:=2*N) (by
    intro n hn'
    exact mem_Ioc.mpr ⟨hN.trans (mem_Ioc.mp hn').1,(mem_Ioc.mp hn').2⟩)
    (fun n => f n/(n:ℂ)) hT
  change (∫ t in -T..T,‖Zaa (Ioc N (2*N)) f t‖^2) ≤ _ at hb
  calc
    _ ≤ 8*Real.exp 1*(T+((2*N:ℕ):ℝ))*(C^2/N):=
      hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 8*Real.exp 1*C^2*(T/N+2):=by push_cast; field_simp
    _ ≤ _:=by
      have hd:0 ≤ T/(N:ℝ):=by positivity
      nlinarith only [mul_nonneg (show 0 ≤ Real.exp 1*C^2 by positivity) hd]
lemma ZdE (f:ℕ → ℂ) {C A B:ℝ}
    (hC:0 ≤ C) (hf : ∀ n,‖f n‖ ≤ C) (hA:0 ≤ A) (hB:0 ≤ B)
    {N:ℕ} (hN:0 < N)
    (hb : ∀ T:ℝ,1 ≤ T → T ≤ N →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N)) f t‖^2) ≤ A+B*T/N) :
    ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N)) f t‖^2) ≤
        A+(B+32*Real.exp 1*C^2)*T/N:=by
  intro T hT
  have hn:(0:ℝ)< N:=by exact_mod_cast hN
  by_cases hTN:T ≤ N
  · apply (hb T hT hTN).trans
    have hpos:0 ≤ 32*Real.exp 1*C^2*T/N:=by positivity
    linear_combination hpos
  · have ht:(N:ℝ)< T:=lt_of_not_ge hTN
    have hratio:1 ≤ T/(N:ℝ):=(le_div_iff₀ hn).mpr (by simpa using ht.le)
    have he:=ZjK f hC hf hN (by linarith:0< T)
    have hc:=mul_le_mul_of_nonneg_left hratio (show 0 ≤ 16*Real.exp 1*C^2 by positivity)
    have hbt:0 ≤ B*T/N:=by positivity
    linear_combination he+hc+hbt+hA
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Classical Topology
lemma ZjL {J:ℕ} (ζ:Fin (J-1) → ℂ)
    (μ:ℂ) (E:Finset ℕ) (w:ℕ → ℝ) (x:ℝ) :
    (ZaG J ζ μ E w x:ℕ → ℂ) = fun n =>
      ZaI (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E w n-
      μ*ZaI
        (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) (fun _ => (1:ℂ))) E w n:=by
  funext n
  by_cases hn:n=0
  · subst n
    simp
  · simp only [ZaG,ZaI,ArithmeticFunction.coe_mk,
      ZaQ hn,one_pow,prod_const_one]
    ring
theorem ZjM [hGiven:Fact LocalBounds] {J:ℕ} (hJ:0< J)
    (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖≤1) (μ:ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D:ℝ,0< D → Tendsto (Zbg J ζ μ D) atTop (𝓝 0)) :
    ∃ C:ℝ,0< C ∧ ∀ᶠ H:ℝ in atTop,
    ∀ (E:Finset ℕ),(∀ p∈E,p.Prime) → ∀ w:ℕ → ℝ,
    (∀ p∈E,0≤ w p ∧ w p≤1) → ∀ A:ℝ,0< A →
    ∀ᶠ x:ℝ in atTop,∀ N:ℕ,(A/2)*x≤ N → (N:ℝ)≤(2*A)*x →
    ∀ T:ℝ,1≤ T →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N))
        (ZaG J ζ μ E w x) t‖^2) ≤
        17/H+4*Zas C H+(4*Zaw C H+128*Real.exp 1)*T/N:=by
  obtain ⟨C,hC,haw⟩:=ZjE hJ
  refine ⟨C,hC,?_⟩
  filter_upwards [haw,ZbJ hC.le,eventually_gt_atTop (0:ℝ)] with H haw hpos hH
  intro E hE w hw A hA
  obtain ⟨U,hU,haw⟩:=haw E hE (2*A) (by positivity)
  obtain ⟨M,hM⟩:=eventually_atTop.mp (haw.and (eventually_gt_atTop (0:ℕ)))
  have hlo:=ZjH hJ ζ hζ μ hμ hmean E hE w hw
    (show 0< A/2 by positivity) (show 0<2*A by positivity) hU (show 0<(1:ℝ)/H by positivity)
  filter_upwards [hlo,eventually_ge_atTop ((M:ℝ)/(A/2)),eventually_gt_atTop (0:ℝ)]
    with x hlo hx hx0
  intro N hNx hxN
  have hMN:M≤ N:=by
    have hh:=(div_le_iff₀ (show 0< A/2 by positivity)).mp hx
    have hh' : (M:ℝ)≤ N:=hh.trans (by nlinarith only [hNx])
    exact_mod_cast hh'
  obtain ⟨haw,hN⟩:=hM N hMN
  have hbound:(N:ℝ)/(2*A)≤ x:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [hxN])
  let f:=ZaG J ζ μ E w x
  have hfn : ∀ n,‖f n‖≤2:=Zcg ζ hζ hμ w hw x
  suffices hall : ∀ T:ℝ,1≤ T →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N)) f t‖^2) ≤
        17/H+4*Zas C H+
        (4*Zaw C H+32*Real.exp 1*(2:ℝ)^2)*T/N by
    intro T hT
    have hh:=hall T hT
    dsimp only [f] at hh
    exact hh.trans_eq (by ring)
  apply (ZdE f (by norm_num:(0:ℝ)≤2) hfn
    (add_nonneg (by positivity) (mul_nonneg (by norm_num) hpos.1))
    (mul_nonneg (by norm_num) hpos.2) hN ?_)
  intro T hT hTN
  let S:=Set.Ioc (-T) T \ Set.Ioc (-U) U
  have hSm:MeasurableSet S:=measurableSet_Ioc.diff measurableSet_Ioc
  have hST : ∀ t∈S,U≤|t|:=by
    intro t ht
    by_contra hh
    have ha:=abs_lt.mp (lt_of_not_ge hh)
    exact ht.2 ⟨ha.1,ha.2.le⟩
  have he (z:Fin (J-1) → ℂ) (hz : ∀ i,‖z i‖≤1):=
    haw x hbound z hz w hw S hSm T (by linarith) hTN Set.sdiff_subset hST
  have hc:=ZjI (Ioc N (2*N))
    (ZaI (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) ζ) E w)
    (ZaI (binLabel (fun i:Fin (J-1) => primeBin x J (i.val+1)) (fun _ => (1:ℂ))) E w)
    hμ (show 0≤ T by linarith) (Set.sdiff_subset:S ⊆ Set.Ioc (-T) T)
  rw [←ZjL ζ μ E w x] at hc
  have hs:=ZjJ (Ioc N (2*N)) f (show 0≤ T by linarith) hU.le
  have hl:=hlo N hNx hxN
  have h1:=he ζ hζ
  have h2:=he (fun _ => 1) (by intro i; simp)
  change (∫ t in -T..T,‖Zaa (Ioc N (2*N)) f t‖^2) ≤ _
  dsimp only [f,S] at hs ⊢
  linear_combination hs+hc+hl+2*h1+2*h2
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
lemma ZjN (a:ℕ → ℂ) {K L N:ℕ}
    (hKL:K ≤ L) (hLN:L ≤ N) (t:ℝ) :
    Zae (Ioc K N) a t =
      Zae (Ioc K L) a t+Zae (Ioc L N) a t:=by
  simp only [ZcO]
  exact ZcP a hKL hLN _
lemma ZjO (a:ℕ → ℂ) (ha : ∀ n,‖a n‖ ≤ 1)
    {K L:ℕ} (hK:0 < K) (_hKL:K ≤ L) (t:ℝ) :
    ‖Zae (Ioc K L) a t‖ ≤ (L - K:ℕ)/(K:ℝ):=by
  have hKr:(0:ℝ) < K:=by exact_mod_cast hK
  unfold Zae
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Ioc K L,1/(K:ℝ):=by
      apply sum_le_sum
      intro n hn
      have hKn:K ≤ n:=(mem_Ioc.mp hn).1.le
      have hnr:(0:ℝ) < n:=hKr.trans_le (by exact_mod_cast hKn)
      rw [norm_mul,ZeD,mul_one,norm_div,Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (ha n) hnr.le).trans
        (one_div_le_one_div_of_le hKr (by exact_mod_cast hKn))
    _ = _:=by simp [Nat.card_Ioc,div_eq_mul_inv]
lemma ZjP {X:ℝ} (hX:0 ≤ X) :
    4 * ⌊X⌋₊ ≤ ⌊4*X⌋₊ ∧ ⌊4*X⌋₊ ≤ 4 * ⌊X⌋₊ + 3:=by
  have hlo:=Nat.floor_le hX
  have hhi:=Nat.lt_floor_add_one X
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  · have hh : ⌊4*X⌋₊ < 4 * ⌊X⌋₊ + 4:=by
      apply (Nat.floor_lt (by positivity:(0:ℝ) ≤ 4*X)).mpr
      push_cast
      linarith
    omega
theorem ZjQ (a:ℕ → ℂ) (ha : ∀ n,‖a n‖ ≤ 1)
    {X A B:ℝ} (hX:1 ≤ X)
    (hbound : ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zae (Ioc ⌊X⌋₊ (4 * ⌊X⌋₊)) a t‖ ^ 2) ≤ A+B*T) :
    ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zae (Ioc ⌊X⌋₊ ⌊4*X⌋₊) a t‖ ^ 2) ≤
        2*A+(2*B+3/(⌊X⌋₊ : ℝ)^2)*T:=by
  let N:=⌊X⌋₊
  have hN:0 < N:=by
    change 0 < ⌊X⌋₊
    exact Nat.floor_pos.mpr hX
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  obtain ⟨hlo,hhi⟩:=ZjP (show 0 ≤ X by linarith)
  have htail (t:ℝ) : ‖Zae (Ioc (4*N) ⌊4*X⌋₊) a t‖ ≤ 3/(4*(N:ℝ)):=by
    have hh:=ZjO a ha
      (show 0 < 4*N by omega) hlo t
    have hdiff : ⌊4*X⌋₊ - 4*N ≤ 3:=by omega
    have hdiff' : ((⌊4*X⌋₊ - 4*N:ℕ):ℝ) ≤ 3:=by exact_mod_cast hdiff
    apply hh.trans
    push_cast
    exact div_le_div_of_nonneg_right hdiff' (by positivity)
  intro T hT
  have hpoint (t:ℝ) : ‖Zae (Ioc N ⌊4*X⌋₊) a t‖ ^ 2 ≤
      2 * ‖Zae (Ioc N (4*N)) a t‖ ^ 2+2*(3/(4*(N:ℝ)))^2:=by
    rw [ZjN a (by omega:N ≤ 4*N) hlo]
    have hh:=norm_add_le (Zae (Ioc N (4*N)) a t)
      (Zae (Ioc (4*N) ⌊4*X⌋₊) a t)
    have hb:=htail t
    have hn:=norm_nonneg (Zae (Ioc N (4*N)) a t)
    have ht:=norm_nonneg (Zae (Ioc (4*N) ⌊4*X⌋₊) a t)
    have hs:=norm_nonneg (Zae (Ioc N (4*N)) a t +
      Zae (Ioc (4*N) ⌊4*X⌋₊) a t)
    have he:0 ≤ 3/(4*(N:ℝ)):=by positivity
    nlinarith [sq_nonneg (‖Zae (Ioc N (4*N)) a t‖ - 3/(4*(N:ℝ)))]
  have hI (L U:ℕ):IntervalIntegrable
      (fun t => ‖Zae (Ioc L U) a t‖ ^ 2) volume (-T) T:=
    ((ZcN _ _).norm.pow 2).intervalIntegrable _ _
  have hi:=intervalIntegral.integral_mono (by linarith : -T ≤ T) (hI _ _)
    (((hI _ _).const_mul 2).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add ((hI _ _).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have herr:(T - -T)*(2*(3/(4*(N:ℝ)))^2) ≤ 3/(N:ℝ)^2*T:=by
    field_simp
    nlinarith
  have hb:=hbound T hT
  change (∫ t in -T..T,‖Zae (Ioc N (4*N)) a t‖ ^ 2) ≤ A+B*T at hb
  change (∫ t in -T..T,‖Zae (Ioc N ⌊4*X⌋₊) a t‖ ^ 2) ≤ _
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory PublishedInputs
lemma ZjR {X H a b:ℝ} {N:ℕ}
    (hN:1≤(N:ℝ)) (hXN:X≤2*N) (hH:0< H) (_ha:0≤ a) (hb:0≤ b) :
    8*a+(8*b/(N:ℝ)+3/(N:ℝ)^2)*X/H ≤ 8*a+16*b/H+6/H:=by
  have hn:(0:ℝ)< N:=by linarith
  have h1:X/(N:ℝ)≤2:=(div_le_iff₀ hn).mpr (by nlinarith only [hXN])
  have h2:X/(N:ℝ)^2≤2:=(div_le_iff₀ (sq_pos_of_pos hn)).mpr (by
    nlinarith only [hXN,hN])
  have hb':=mul_le_mul_of_nonneg_left h1 (show 0≤8*b/H by positivity)
  have hc':=mul_le_mul_of_nonneg_left h2 (show 0≤3/H by positivity)
  linear_combination hb'+hc'
theorem ZjS (η:ℝ) (hη:0<η) (hηhalf:η<1/2)
    (m:ℕ) (hm:0< m) :
    ∃ C:ℝ,0< C ∧ ∀ f:ArithmeticFunction ℂ,(∀ n,‖f n‖≤1) →
      ∀ X H a b:ℝ,2≤ X → 1≤ H → H^2≤ X → 0≤ a → 0≤ b →
      (∀ (N:ℕ),N=⌊X⌋₊ ∨ N=2*⌊X⌋₊ → ∀ T:ℝ,1≤ T →
        (∫ t in -T..T,‖Zaa (Ioc N (2*N)) f t‖^2) ≤ a+b*T/N) →
      (1/X)*(∫ x in X..2*X,‖Zab f H x‖^2) ≤
        C*(8*a+16*b/H+6/H)+2*(3/(m:ℝ)+13/H+16*η)^2:=by
  obtain ⟨C,hC,hshort⟩:=Zin η hη hηhalf m hm
  refine ⟨C,hC,?_⟩
  intro f hf X H a b hX hH hHX ha hb hspec
  let N:=⌊X⌋₊
  have hXp:0< X:=by linarith
  have hHp:0< H:=by linarith
  have hNnat:1≤ N:=(Nat.le_floor_iff hXp.le).mpr (by simp only [Nat.cast_one]; linarith)
  have hN:1≤(N:ℝ):=by exact_mod_cast hNnat
  have hNp:(0:ℝ)< N:=by linarith
  have hXN:X≤2*N:=by
    have hh:=Nat.lt_floor_add_one X
    change X<(N:ℝ)+1 at hh
    linarith
  have hNX:H≤ X:=by nlinarith only [hH,hHX]
  have htwo:=Zfo f N ha (by positivity:0≤ b/(N:ℝ))
    (by intro T hT; convert! hspec N (Or.inl rfl) T hT using 1; ring)
    (by
      intro T hT
      have hh:=hspec (2*N) (Or.inr rfl) T hT
      rw [show 2*(2*N)=4*N by omega] at hh
      have hn2:(N:ℝ)≤((2*N:ℕ):ℝ):=by push_cast; linarith
      have hbT:0≤ b*T:=by positivity
      apply hh.trans
      have hd:=div_le_div_of_nonneg_left hbT hNp hn2
      convert! add_le_add_left hd a using 1 <;> ring)
  have hfull:=ZjQ f hf (by linarith:1≤ X) htwo
  have hi:=hshort f hf X H hXp hH hNX
    (8*a) (8*b/(N:ℝ)+3/(N:ℝ)^2) (by positivity) (by positivity) (by
      intro T hT
      convert! hfull T hT using 1; ring)
  have hbgt:=ZjR hN hXN hHp ha hb
  have hHratio:H/X≤1/H:=by
    apply (div_le_div_iff₀ hXp hHp).mpr
    nlinarith only [hHX]
  have hXinv:1/X≤1/H:=one_div_le_one_div_of_le hHp hNX
  have hsmooth:2*(3/(m:ℝ)+11/H+H/X+1/X+16*η)^2 ≤
      2*(3/(m:ℝ)+13/H+16*η)^2:=by
    have hsum:3/(m:ℝ)+11/H+H/X+1/X+16*η ≤ 3/(m:ℝ)+13/H+16*η:=by
      linear_combination hHratio+hXinv
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by norm_num)
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hbgt hC.le) hsmooth)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Topology
lemma ZjT {ε:ℝ} (hε:0 < ε) :
    ∃ η:ℝ,0 < η ∧ η < 1/2 ∧ ∃ m:ℕ,0 < m ∧
      2*(3/(m:ℝ)+16*η)^2 < ε:=by
  have hden:Tendsto (fun n:ℕ => (n:ℝ)+3) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hi:=tendsto_inv_atTop_zero.comp hden
  have ht:Tendsto (fun n:ℕ => 2*(19/((n:ℝ)+3))^2) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero,zero_pow (by norm_num:2 ≠ 0)] using
      ((hi.const_mul 19).pow 2).const_mul 2
  obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨1/((n:ℝ)+3),by positivity,?_,n+3,by omega,?_⟩
  · apply (div_lt_div_iff₀ (by positivity:(0:ℝ) < (n:ℝ)+3) (by norm_num:(0:ℝ) < 2)).mpr
    have:=Nat.cast_nonneg (α:=ℝ) n
    linarith
  · convert! hn using 1
    push_cast
    ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Topology
theorem ZdF
    (f:ℕ → ℝ → ArithmeticFunction ℂ) (hf : ∀ B x n,‖f B x n‖≤1)
    (A H a b:ℕ → ℝ) (hA : ∀ B,0< A B) (hH:Tendsto H atTop atTop)
    (hpos : ∀ᶠ B in atTop,0≤ a B ∧ 0≤ b B)
    (hbudget:Tendsto (fun B => a B+b B/H B) atTop (𝓝 0))
    (hspec : ∀ᶠ B in atTop,∀ᶠ x:ℝ in atTop,
      ∀ N:ℕ,(A B/2)*x≤ N → (N:ℝ)≤(2*A B)*x → ∀ T:ℝ,1≤ T →
        (∫ t in -T..T,‖Zaa (Ioc N (2*N)) (f B x) t‖^2) ≤
          a B+b B*T/N) :
    ∀ ε:ℝ,0<ε → ∀ᶠ B in atTop,∀ᶠ x:ℝ in atTop,
      (1/(A B*x))*(∫ z in (A B*x)..2*(A B*x),‖Zab (f B x) (H B) z‖^2)<ε:=by
  intro ε hε
  obtain ⟨η,hη,hηhalf,m,hm,hsmall⟩:=ZjT (half_pos hε)
  obtain ⟨C,hC,hshort⟩:=ZjS η hη hηhalf m hm
  have hi:=tendsto_inv_atTop_zero.comp hH
  have hcost:Tendsto (fun B => C*(16*(a B+b B/H B)+6/H B)+
      2*(3/(m:ℝ)+13/H B+16*η)^2) atTop
      (𝓝 (2*(3/(m:ℝ)+16*η)^2)):=by
    have hb:=((hbudget.const_mul 16).add (hi.const_mul 6)).const_mul C
    have he:=((((hi.const_mul 13).const_add (3/(m:ℝ))).add_const (16*η)).pow 2).const_mul 2
    convert! hb.add he using 1 <;> simp [Function.comp_apply,div_eq_mul_inv]
  have hnum:=hcost.eventually (gt_mem_nhds (hsmall.trans (half_lt_self hε)))
  filter_upwards [hspec,hpos,hnum,hH.eventually_ge_atTop 1] with B hspec hpos hnum hHB
  have hX:Tendsto (fun x:ℝ => A B*x) atTop atTop:=tendsto_id.const_mul_atTop (hA B)
  filter_upwards [hspec,hX.eventually_ge_atTop 2,hX.eventually_ge_atTop ((H B)^2)]
    with x hspec hX2 hXH
  have hfl:A B*x/2 ≤ (⌊A B*x⌋₊:ℝ):=by
    have hh:=Nat.lt_floor_add_one (A B*x)
    linarith
  have hfu:(⌊A B*x⌋₊:ℝ)≤ A B*x:=Nat.floor_le (by linarith)
  have hs:=hshort (f B x) (hf B x) (A B*x) (H B) (a B) (b B)
    hX2 hHB hXH hpos.1 hpos.2 (by
      intro N hN T hT
      apply hspec N _ _ T hT
      · rcases hN with rfl | rfl <;> push_cast <;> nlinarith only [hfl]
      · rcases hN with rfl | rfl <;> push_cast <;> nlinarith only [hfu,hX2])
  apply hs.trans_lt
  apply lt_of_le_of_lt _ hnum
  have hb:8*a B+16*b B/H B+6/H B≤16*(a B+b B/H B)+6/H B:=by
    have ha:=hpos.1
    linear_combination 8*ha
  exact add_le_add (mul_le_mul_of_nonneg_left hb hC.le) le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem ZdG (C d k e:ℝ) :
    Tendsto (fun H => d/H+k*Zas C H+
      (k*Zaw C H+e)/H) atTop (𝓝 0):=by
  have hh:=((Zix C).const_mul k).add
    (tendsto_inv_atTop_zero.const_mul (d+e))
  simp only [mul_zero,add_zero] at hh
  convert! hh using 1
  funext H
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory PublishedInputs
noncomputable def Zbc (f:ArithmeticFunction ℂ):ArithmeticFunction ℂ:=
  ⟨fun n => f n/2,by simp⟩
lemma ZjU (f:ArithmeticFunction ℂ) (hf : ∀ n,‖f n‖≤2) (n:ℕ) :
    ‖Zbc f n‖≤1:=by
  change ‖f n/2‖≤1
  rw [norm_div]
  norm_num
  linarith [hf n]
lemma ZjV (f:ArithmeticFunction ℂ) (K:Finset ℕ) (t:ℝ) :
    Zaa K (Zbc f) t = Zaa K f t/2:=by
  rw [←mul_one_div (Zaa K f t) 2,mul_comm]
  rw [←ZdD]
  congr 1
  funext n
  change f n/2=(1/2)*f n
  ring
lemma ZjW (f:ArithmeticFunction ℂ) (K:Finset ℕ) (T:ℝ) :
    (∫ t in -T..T,‖Zaa K (Zbc f) t‖^2) =
      (∫ t in -T..T,‖Zaa K f t‖^2)/4:=by
  simp_rw [ZjV,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,div_pow]
  rw [show (2:ℝ)^2=4 by norm_num]
  rw [intervalIntegral.integral_div]
lemma ZjX (f:ArithmeticFunction ℂ) (H z:ℝ) :
    Zab (Zbc f) H z = Zab f H z/2:=by
  simp only [Zab,Zbc,ArithmeticFunction.coe_mk]
  rw [←sum_div]
  ring
lemma ZjY (f:ArithmeticFunction ℂ) (H X:ℝ) :
    (1/X)*(∫ z in X..2*X,‖Zab f H z‖^2) =
      4*((1/X)*(∫ z in X..2*X,‖Zab (Zbc f) H z‖^2)):=by
  simp_rw [ZjX,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,div_pow]
  rw [show (2:ℝ)^2=4 by norm_num]
  rw [intervalIntegral.integral_div]
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Classical Topology
theorem ZjZ [hGiven:Fact LocalBounds]
    {J:ℕ} (hJ:0< J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖≤1)
    (μ:ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D:ℝ,0< D → Tendsto (Zbg J ζ μ D) atTop (𝓝 0))
    (P:ℕ → Finset ℕ) (hP : ∀ B p,p∈P B → p.Prime)
    (w:ℕ → ℕ → ℝ) (hw : ∀ B p,p∈P B → 0≤ w B p ∧ w B p≤1)
    (A H scale:ℕ → ℝ) (hA : ∀ B,0< A B)
    (hH:Tendsto H atTop atTop) (hscale:Tendsto scale atTop atTop) :
    ∀ ε:ℝ,0<ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖ZbB (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (Zac (P B) (w B)) (H B) z‖^2)<ε:=by
  obtain ⟨C,hC,hs⟩:=ZjM hJ ζ hζ μ hμ hmean
  let g B x:=ZaG J ζ μ (P B) (w B) x
  let f B x:=Zbc (g B x)
  have hf : ∀ B x n,‖f B x n‖≤1:=fun B x => ZjU _
    (Zcg ζ hζ hμ (w B) (hw B) x)
  have hpos : ∀ᶠ B in atTop,0≤17/H B+4*Zas C (H B) ∧
      0≤4*Zaw C (H B)+128*Real.exp 1:=by
    filter_upwards [hH.eventually (ZbJ hC.le),hH.eventually_gt_atTop 0] with B hp hB
    exact ⟨add_nonneg (by positivity) (mul_nonneg (by norm_num) hp.1),
      add_nonneg (mul_nonneg (by norm_num) hp.2) (by positivity)⟩
  have hbudget:=(ZdG C 17 4 (128*Real.exp 1)).comp hH
  have hspec : ∀ᶠ B in atTop,∀ᶠ x:ℝ in atTop,∀ N:ℕ,
      (A B/2)*x≤ N → (N:ℝ)≤(2*A B)*x → ∀ T:ℝ,1≤ T →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N)) (f B x) t‖^2) ≤
        17/H B+4*Zas C (H B)+(4*Zaw C (H B)+128*Real.exp 1)*T/N:=by
    filter_upwards [hH.eventually hs] with B hsB
    filter_upwards [hsB (P B) (hP B) (w B) (hw B) (A B) (hA B)] with x hx
    intro N hlo hhi T hT
    have he:=hx N hlo hhi T hT
    change (∫ t in -T..T,‖Zaa (Ioc N (2*N)) (Zbc (g B x)) t‖^2) ≤ _
    rw [ZjW]
    have hn:0≤∫ t in -T..T,‖Zaa (Ioc N (2*N)) (g B x) t‖^2:=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    exact (show (∫ t in -T..T,‖Zaa (Ioc N (2*N)) (g B x) t‖^2)/4 ≤
      (∫ t in -T..T,‖Zaa (Ioc N (2*N)) (g B x) t‖^2) by linarith).trans he
  have he:=ZdF f hf A H
    (fun B => 17/H B+4*Zas C (H B))
    (fun B => 4*Zaw C (H B)+128*Real.exp 1) hA hH hpos hbudget hspec
  intro ε hε
  filter_upwards [he (ε/4) (by positivity)] with B hb
  filter_upwards [hscale.eventually hb] with n hn
  have hid (z:ℝ):ZbB
      (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
      (Zac (P B) (w B)) (H B) z = Zab (g B (scale n)) (H B) z:=rfl
  simp_rw [hid]
  rw [ZjY]
  change 4*((1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
    ‖Zab (f B (scale n)) (H B) z‖^2))<ε
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
theorem ZdH [hGiven:Fact LocalBounds] {B:ℝ} (hB:2 ≤ B)
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ T:ℝ in atTop,∀ t σ:ℝ,
      |t| = T → 1 ≤ σ → σ ≤ 2 →
      ‖χ.LFunction ((σ:ℂ)+(t:ℂ)*I)‖ ≤ (1/B)*Real.log T+C:=by
  obtain ⟨A,δ,U₀,hA,hδ,hU₀,hmid⟩:=Zje B (by linarith)
  have hden:0 < 1-(2:ℝ)^(-δ):=sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let C:ℝ:=1+Real.log 2+4*((q:ℝ)+1)+((q:ℝ)*A)/(1-(2:ℝ)^(-δ))
  have hC:0 < C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [Zjf hB U₀] with T hscale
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
  have htail:=ZiO χ hχ ((σ:ℂ)+(t:ℂ)*I)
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
    have hh:=Zdt f (a:=0) (b:=N) (c:=M)
      (by exact_mod_cast (Nat.zero_le N)) (by exact_mod_cast hNM)
    rw [Zcl 0,Zcl 0] at hh
    simp only [zero_add] at hh
    have heN:=Zdu f 1 N
    have heM:=Zdu f 1 M
    simp only [Nat.cast_one] at heN heM
    rw [←heN,←heM] at hh
    simpa [f] using hh
  have hhead:=ZiP χ ((σ:ℂ)+(t:ℂ)*I)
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
lemma Zka {A:ℝ} (hA:0 ≤ A)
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
theorem Zkb [hGiven:Fact LocalBounds] {q:ℕ} [NeZero q]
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
  obtain ⟨C,hC,hlarge⟩:=ZdH hB χ hχ
  obtain ⟨T₀,hT₀⟩:=eventually_atTop.mp hlarge
  obtain ⟨K,hK,hsmall⟩:=Zka (show (0:ℝ) ≤ 1 by norm_num) χ hχ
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
open Complex Filter Finset PublishedInputs
open scoped Topology
theorem Zkc [hGiven:Fact LocalBounds] {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) (A:ℝ) (hA:1 ≤ A)
    {η:ℝ} (hη:0 < η) : ∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t| ≤ X^A →
      ‖χ.LFunction (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X:=by
  let B:ℝ:=2+2*A/η
  have hA0:0 < A:=by linarith
  have hB:2 ≤ B:=by
    dsimp [B]
    linarith [div_pos (mul_pos (by norm_num:(0:ℝ)<2) hA0) hη]
  have hB0:0 < B:=by linarith
  have hcoef:1/B ≤ η/(2*A):=by
    apply (div_le_iff₀ hB0).mpr
    have he:(η/(2*A))*B = η/A+1:=by dsimp [B]; field_simp
    rw [he]
    linarith [div_pos hη hA0]
  obtain ⟨C,_,hlarge⟩:=ZdH hB χ hχ
  obtain ⟨T₀,hT₀⟩:=eventually_atTop.mp hlarge
  filter_upwards [Zkb χ hχ hη,
    eventually_ge_atTop (max T₀ (Real.exp 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C/η))]
    with X hbase hX hXC
  intro t ht
  by_cases hsmall : |t| ≤ X
  · exact hbase t hsmall
  have hXe:Real.exp 1 ≤ X:=(le_max_right _ _).trans hX
  have hXT:T₀ ≤ X:=(le_max_left _ _).trans hX
  have hX0:0 < X:=(Real.exp_pos 1).trans_le hXe
  have hlog1:1 ≤ Real.log X:=by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog0:0 < Real.log X:=by linarith
  have ht0:0 < |t|:=by linarith
  have hσ1:1 ≤ 1+1/Real.log X:=by linarith [one_div_pos.mpr hlog0]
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
theorem Zkd [hGiven:Fact LocalBounds] {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) (A:ℝ) (hA:1 ≤ A) (R:ℝ) :
    ∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t| ≤ X^A →
      R ≤ ZaA (Zat χ) X t:=by
  obtain ⟨C,hC⟩:=ZjB
  filter_upwards [Zkc χ hχ A hA
    (Real.exp_pos (-(R+C+1))),eventually_ge_atTop (max 2 (Real.exp 1))]
    with X hbound hX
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
  rw [Real.log_mul (Real.exp_pos _).ne' hlog.ne',Real.log_exp] at hl
  have hd:=hC q χ X hX t
  linarith
theorem Zke [hGiven:Fact LocalBounds] {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (P:Finset ℕ) (A:ℝ) (hA:1 ≤ A) (R:ℝ) :
    ∀ᶠ X:ℝ in atTop,∀ f:ArithmeticFunction ℂ,
      (∀ n,‖f n‖ ≤ 1) →
      (∀ p:ℕ,p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = χ p) →
      ∀ t:ℝ,|t| ≤ X^A → R ≤ ZaA f X t:=by
  let M:ℝ:=-Real.log c+1+∑ p ∈ P,1/(p:ℝ)
  have htail:=(Zep ZeI hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [Zkd χ hχ A hA (R+2*M),htail]
    with X hX htailX
  intro f hf heq t ht
  have hg:=ZcH χ
  have hh:=ZeO f (Zat χ) hf hg P X (X^c) t (by
    intro p hp hpP hpX
    rw [heq p hp hpP hpX,ZbT χ hp])
  have hd:=hX t ht
  dsimp only [M] at hd
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations PublishedInputs
open scoped Topology
theorem Zkf [hGiven:Fact LocalBounds] {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1) {c:ℝ} (hc:0 < c) (hc1:c ≤ 1)
    (E:Finset ℕ) {ε:ℝ} (hε:0 < ε) :
    ∃ K:ℕ,2 ≤ K ∧ ∀ (N:ℕ) (a:ℝ),1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f:ArithmeticFunction ℂ,f.IsMultiplicative → (∀ n,‖f n‖ ≤ 1) →
      (∀ p:ℕ,p.Prime → p ∉ E → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c → f p = χ p) →
      ∀ Q P:Finset ℕ,(∀ p ∈ Q,p.Prime) → (∀ p ∈ P,p.Prime) →
      ∀ t:ℝ,|t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
        ‖ZaU P (Zau f Q) N a t‖ ≤ ε:=by
  obtain ⟨C,D,X₀,hC,_,hbound⟩:=Zjc
  have hMsmall : ∀ᶠ M:ℝ in atTop,C*distanceError M < ε/2:=(ZeJ.const_mul C).eventually
    (eventually_lt_nhds (by simpa using (show 0 < ε/2 by positivity)))
  obtain ⟨M,hM,hMsmall⟩:=((eventually_ge_atTop (0:ℝ)).and hMsmall).exists
  have hlog:Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr:Tendsto (fun n:ℕ => C*(Real.log (Real.log (n:ℝ))/Real.log n))
      atTop (𝓝 0):=by
    have hh:=(ZbA 1 (by norm_num:(0:ℝ)<1)).comp hlog
    simpa only [Function.comp_def,Real.rpow_one,mul_zero] using hh.const_mul C
  have hheight : ∀ᶠ n:ℕ in atTop,(Real.log n)^8 ≤ (n:ℝ):=by
    have hh:=((ZbA 8 (by norm_num:(0:ℝ)<1)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds (by norm_num:(0:ℝ)<1))
    filter_upwards [hh,eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_def,Real.rpow_one,Real.rpow_ofNat] at hn
    exact (div_le_one (by exact_mod_cast (show 0< n by omega))).mp hn
  have hevent:=(tendsto_natCast_atTop_atTop.eventually
    (Zke χ hχ hc hc1 E 3 (by norm_num) (2*M+D))).and
    ((herr.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))).and
    ((hlog.eventually (eventually_ge_atTop 1)).and hheight))
  obtain ⟨K₀,hK₀⟩:=eventually_atTop.mp hevent
  let K:=max K₀ (max ⌈X₀⌉₊ 3)
  refine ⟨K,by dsimp [K]; omega,?_⟩
  intro N a ha hm f hf hfb heq Q P hQ hP t hthi
  let m:=⌊(N:ℝ)/a⌋₊
  let n:=⌊(2*N:ℝ)/a⌋₊
  have hm3:3 ≤ m:=(le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have ha0:0 < a:=by linarith
  have hm2:(2:ℝ) ≤ m:=by exact_mod_cast (show 2 ≤ m by omega)
  have hx:2 ≤ (N:ℝ)/a:=hm2.trans (Nat.floor_le (by positivity))
  obtain ⟨_,hmn,_⟩:=Zcb N ha0 hx
  change m ≤ n at hmn
  have hnK:K₀ ≤ n:=(le_max_left _ _).trans (hm.trans hmn)
  obtain ⟨hdis,herrn,hlogn,hheightn⟩:=hK₀ n hnK
  have hn3:(3:ℝ) ≤ n:=by exact_mod_cast hm3.trans hmn
  have hmX:X₀ ≤ (m:ℝ):=(Nat.le_ceil X₀).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hdist : ∀ v:ℝ,|v-t| ≤ (Real.log (n:ℝ))^8 →
      2*M+D ≤ Zaj f (Zad v) n:=by
    intro v hv
    have hvhi : |v| ≤ (n:ℝ)^(3:ℝ):=by
      have htri' : |v| ≤ |v-t|+|t|:=by
        calc
          _ = |(v-t)+t|:=by congr 1; ring
          _ ≤ _:=abs_add_le _ _
      rw [Real.rpow_ofNat]
      change |t| ≤ (n:ℝ)^2 at hthi
      nlinarith
    rw [Zjd]
    exact hdis f hfb heq v hvhi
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
open scoped Classical Topology
theorem Zkg [hGiven:Fact LocalBounds] {ι:Type*} [Fintype ι]
    {J:ℕ} (hJ:0 < J) (j:ι → ℕ) (hj : ∀ i,1 ≤ j i)
    (E:Finset ℕ) (hE : ∀ p ∈ E,p.Prime) {A H α β:ℝ}
    (hA:0 < A) (hH:2 ≤ H) (hα:0 < α) (hαβ:α ≤ β)
    (hαJ:α ≤ (1:ℝ)/J) (hβ:β < 1/12)
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,∀ x:ℝ,(N:ℝ)/A ≤ x →
      ∀ (m:ℕ) (a:ι → Fin m) (w:ℕ → ℝ),
      (∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) →
      ∀ k ∈ ZbK H α β N,∀ t:ℝ,|t| ≤ N →
      ‖ZaU (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β))
        (Zao (fun i => primeBin x J (j i))
          (Zac E w) a χ) N (Zav H k) t‖ ≤ ε:=by
  have hc:0 < α/4:=by positivity
  have hc1:α/4 ≤ 1:=by linarith
  have hroot:0 < (1:ℝ)/J:=by positivity
  obtain ⟨K,_hK,hbound⟩:=Zkf χ hχ hc hc1 E hε
  have hdiv:Tendsto (fun N:ℕ => (N:ℝ)/A) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_div_const hA
  have hscale:=(Zja (show α/4<(1:ℝ)/J by linarith)
    (by norm_num:(0:ℝ)<2) hA).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hscale,ZiZ,
    ZiS 1 hα (show β<1 by linarith),
    hdiv.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (K:ℝ)),eventually_ge_atTop (1:ℕ)] with
    N hscale hfloor hrange hdiv1 hKroot hN
  intro x hx m a w hw k hk t ht
  let F:=Zao (fun i => primeBin x J (j i))
    (Zac E w) a χ
  have hn:(0:ℝ)< N:=by exact_mod_cast lt_of_lt_of_le (by norm_num:0<1) hN
  have hn1:(1:ℝ)≤ N:=by exact_mod_cast hN
  have hx1:1 ≤ x:=hdiv1.trans hx
  have hends:=ZiR (show 1≤ H by linarith)
    (show 0≤β by linarith) hn1 hk
  have ha:=(hrange _ hends.1 hends.2).2.1
  have haQuarter:Zav H k ≤ (N:ℝ)^(1/4:ℝ):=hends.2.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  obtain ⟨hm,hnorm,hnupper⟩:=hfloor _ ha haQuarter
  have hmK:K ≤ ⌊(N:ℝ)/Zav H k⌋₊:=by exact_mod_cast hKroot.trans hm
  have hcupper:(⌊(2*N:ℝ)/Zav H k⌋₊:ℝ)^(α/4) ≤ (2*(N:ℝ))^(α/4):=
    Real.rpow_le_rpow (by positivity) hnupper hc.le
  have hrootx:((N:ℝ)/A)^((1:ℝ)/J) ≤ x^((1:ℝ)/J):=
    Real.rpow_le_rpow (by positivity) hx hroot.le
  have hmult:F.IsMultiplicative:=ZbV _ _
    (ZbC hE w) a χ
  have hnormF : ∀ n,‖F n‖ ≤ 1:=by
    intro n
    apply Zbs _ _ _ a χ n
    intro v
    rw [abs_of_nonneg (Zax hw v).1]
    exact (Zax hw v).2
  have heq : ∀ p:ℕ,p.Prime → p ∉ E →
      (p:ℝ) ≤ (⌊(2*N:ℝ)/Zav H k⌋₊:ℝ)^(α/4) → F p=χ p:=by
    intro p hp hpE hpc
    apply ZeY hJ j hj hE w a χ hx1 hp hpE
    exact hpc.trans (hcupper.trans ((show (2*(N:ℝ))^(α/4)<((N:ℝ)/A)^((1:ℝ)/J)
      from hscale).le.trans hrootx))
  have hh:=hbound N (Zav H k) ha hmK F hmult hnormF heq
    ∅ (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)) (by simp)
    (fun _ hp => Zca hp) t (ht.trans hnorm)
  have hempty:Zau F ∅=(F:ℕ → ℂ):=by
    funext n
    simp [Zau,mrtPrimeMask,mrtPrimeAvoids]
  rwa [hempty] at hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem Zkh [hGiven:Fact LocalBounds] (P₀ Q₀:ℝ)
    (hP₀:2*Real.exp 1 ≤ P₀) (hPQ:P₀ ≤ Q₀)
    (hlogP:1 ≤ Real.log P₀) (hQ₀:1 ≤ Real.log Q₀)
    (hH₀:2 ≤ Zbk P₀ Q₀ (1/12))
    {ι:Type*} [Fintype ι] {J:ℕ} (hJ:0 < J) (j:ι → ℕ) (hj : ∀ i,1 ≤ j i)
    (E₀:Finset ℕ) (hE₀ : ∀ p ∈ E₀,p.Prime)
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1)
    {A ε:ℝ} (hA:0 < A) (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,
      let B:=Zbl P₀ Q₀ (1/12)
      let L:=Zbn Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      ∀ x:ℝ,(N:ℝ)/A ≤ x → ∀ (m:ℕ) (a:ι → Fin m) (w:ℕ → ℝ),
      (∀ p ∈ E₀,0 ≤ w p ∧ w p ≤ 1) →
      let F:=Zao (fun i => primeBin x J (j i))
        (Zac E₀ w) a χ
      ∀ S:Set ℝ,MeasurableSet S → S ⊆ Set.Ioc (-(N:ℝ)) N →
      S ⊆ Zbh B.bins (B.polynomial F) B.threshold L →
      (∫ t in S,‖Zaa (Ioc N (2*N)) F t‖^2) ≤ ε:=by
  let H:=max 2 (90112*Real.exp 1/ε)
  have hH:2 ≤ H:=le_max_left _ _
  have hHpos:0 < H:=by linarith
  have hwidth:22528*Real.exp 1/H ≤ ε/4:=by
    apply (div_le_iff₀ hHpos).mpr
    have hh:=(div_le_iff₀ hε).mp (show 90112*Real.exp 1/ε ≤ H from le_max_right _ _)
    nlinarith only [hh]
  have hd:0 < min (1/12:ℝ) ((1:ℝ)/J):=lt_min (by norm_num) (by positivity)
  obtain ⟨α,β,hα,hαβ,hβsmall,hdensity⟩:=
    Zdw (show 0<ε/(192*Real.exp 1) by positivity) hd
  have hβ:β < 1/12:=hβsmall.trans_le (min_le_left _ _)
  have hαJ:α ≤ (1:ℝ)/J:=hαβ.trans (hβsmall.le.trans (min_le_right _ _))
  obtain ⟨D,hD,henergy⟩:=Zdv P₀ Q₀ H hP₀ hPQ hlogP hQ₀ hH₀ hH hα hαβ hβ
  let b:=min 1 (ε/(4*D))
  have hb:0 < b:=lt_min (by norm_num) (by positivity)
  have hb1:b ≤ 1:=min_le_left _ _
  have hbcost:D*b^2 ≤ ε/4:=by
    have hh:=(le_div_iff₀ (by positivity:0<4*D)).mp
      (show b ≤ ε/(4*D) from min_le_right _ _)
    have hb2:b^2 ≤ b:=by nlinarith only [hb,hb1]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hb2 hD.le]
  filter_upwards [henergy (ε/4) (by positivity),
    Zkg hJ j hj E₀ hE₀ hA hH hα hαβ hαJ hβ χ hχ hb,
    hdensity,eventually_ge_atTop (1:ℕ)] with N henergy hcofactor hdensity hN
  dsimp only at henergy ⊢
  intro x hx m a w hw S hSm hSN hSres
  let F:=Zao (fun i => primeBin x J (j i))
    (Zac E₀ w) a χ
  have hmult:F.IsMultiplicative:=ZbV _ _
    (ZbC hE₀ w) a χ
  have hnorm : ∀ n,‖F n‖ ≤ 1:=by
    intro n
    apply Zbs _ _ _ a χ n
    intro v
    rw [abs_of_nonneg (Zax hw v).1]
    exact (Zax hw v).2
  have he:=henergy F (fun _ _ _ _ hcop => hmult.2 hcop) hnorm
    S N b hSm (by exact_mod_cast lt_of_lt_of_le (by norm_num:0<1) hN) le_rfl hSN hSres
    (by
      intro k hk t ht
      apply hcofactor x hx m a w hw k hk t
      obtain ⟨hlo,hhi⟩:=hSN ht
      exact abs_le.mpr ⟨hlo.le,hhi⟩)
  have hdensity' : 48*Real.exp 1*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)))).card:ℝ)/N ≤ ε/4:=by
    have hh:=mul_le_mul_of_nonneg_left hdensity (by positivity:0 ≤ 48*Real.exp 1)
    convert! hh using 1 <;> field_simp
    norm_num
  change (∫ t in S,‖Zaa (Ioc N (2*N)) F t‖^2) ≤ ε
  linarith only [he,hwidth,hbcost,hdensity']
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem Zki [hGiven:Fact LocalBounds]
    {ι:Type*} [Fintype ι] {J:ℕ} (hJ:0 < J) (j:ι → ℕ) (hj : ∀ i,1 ≤ j i)
    : ∃ C:ℝ,0 < C ∧ ∀ᶠ H:ℝ in atTop,
      ∀ (E:Finset ℕ),(∀ p ∈ E,p.Prime) →
      ∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ A:ℝ,0 < A → ∀ᶠ N:ℕ in atTop,
      ∀ x:ℝ,(N:ℝ)/A ≤ x → ∀ (m:ℕ) (a:ι → Fin m) (w:ℕ → ℝ),
      (∀ p ∈ E,0 ≤ w p ∧ w p ≤ 1) → ∀ T:ℝ,1 ≤ T →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N))
        (Zao (fun i => primeBin x J (j i))
          (Zac E w) a χ) t‖^2) ≤
        4/H+Zas C H+(Zaw C H+32*Real.exp 1)*T/N:=by
  obtain ⟨C,hC,hcanonical⟩:=Zdr
  refine ⟨C,hC,?_⟩
  filter_upwards [hcanonical,ZbJ hC.le,
    Zcj,eventually_gt_atTop (0:ℝ)] with H hcan hpos hscale hH
  obtain ⟨hP,hPQ,hlogP,hQ,hbudget,hR⟩:=hscale
  intro E hE q _ χ hχ A hA
  have hex:=Zkh (Zah H) (Zag H)
    hP hPQ (by linarith) hQ hR hJ j hj E hE χ hχ hA (by positivity:0<(1:ℝ)/H)
  filter_upwards [hcan hQ,hex,eventually_gt_atTop (0:ℕ)] with N hcan hex hN
  dsimp only at hcan hex
  intro x hx m a w hw
  let F:=Zao (fun i => primeBin x J (j i))
    (Zac E w) a χ
  let B:=Zbl (Zah H) (Zag H) (1/12)
  let L:=Zbn (Zag H) (Real.sqrt (Real.log (N:ℝ))) hQ
  have hmult:=ZbV (fun i => primeBin x J (j i)) (Zac E w)
    (ZbC hE w) a χ
  have hnorm : ∀ n,‖F n‖ ≤ 1:=by
    apply Zbs
    intro n
    rw [abs_of_nonneg (Zax hw n).1]
    exact (Zax hw n).2
  have hall:=ZdE F (by norm_num:(0:ℝ)≤1) hnorm
    (show 0 ≤ 4/H+Zas C H from add_nonneg (by positivity) hpos.1)
    hpos.2 hN ?_
  · simpa only [one_pow,mul_one] using hall
  intro T hT hTN
  have hT0:0< T:=by linarith
  let S:=Set.Ioc (-T) T ∩ Zbh B.bins (B.polynomial F) B.threshold L
  have hSm:MeasurableSet S:=measurableSet_Ioc.inter
    (ZcZ _ _ _ (B.Zda F) L)
  have hSN:S ⊆ Set.Ioc (-(N:ℝ)) N:=by
    intro t ht
    exact ⟨by linarith [ht.1.1],ht.1.2.trans hTN⟩
  have he:=hex x hx m a w hw S hSm hSN Set.inter_subset_right
  have hc:=hcan F (fun _ _ _ _ hcop => hmult.2 hcop) hnorm
    (Set.Ioc (-T) T) T measurableSet_Ioc hT0 (Set.Subset.refl _)
  rw [←intervalIntegral.integral_of_le (by linarith : -T≤ T)] at hc
  change (∫ t in S,‖Zaa (Ioc N (2*N)) F t‖^2) ≤ 1/H at he
  change (∫ t in -T..T,‖Zaa (Ioc N (2*N)) F t‖^2) ≤ _
  dsimp only [S,B,L] at he
  linear_combination hc+4*he
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Classical Topology
theorem Zkj [hGiven:Fact LocalBounds] {ι:Type*} [Fintype ι]
    {J:ℕ} (hJ:0< J) (j:ι → ℕ) (hj : ∀ i,1≤ j i)
    (P:ℕ → Finset ℕ) (hP : ∀ B p,p∈P B → p.Prime)
    (w:ℕ → ℕ → ℝ) (hw : ∀ B p,p∈P B → 0≤ w B p ∧ w B p≤1)
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ≠1)
    (m:ℕ) (a:ι → Fin m) (A H scale:ℕ → ℝ) (hA : ∀ B,0< A B)
    (hH:Tendsto H atTop atTop) (hscale:Tendsto scale atTop atTop) :
    ∀ ε:ℝ,0<ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖Zab (Zao
          (fun i => primeBin (scale n) J (j i)) (Zac (P B) (w B)) a χ) (H B) z‖^2)<ε:=by
  obtain ⟨C,hC,hs⟩:=Zki hJ j hj
  let f B x:=Zao (fun i => primeBin x J (j i))
    (Zac (P B) (w B)) a χ
  have hf : ∀ B x n,‖f B x n‖≤1:=by
    intro B x n
    apply Zbs
    intro v
    rw [abs_of_nonneg (Zax (hw B) v).1]
    exact (Zax (hw B) v).2
  have hpos : ∀ᶠ B in atTop,0≤4/H B+Zas C (H B) ∧
      0≤ Zaw C (H B)+32*Real.exp 1:=by
    filter_upwards [hH.eventually (ZbJ hC.le),hH.eventually_gt_atTop 0] with B hpos hHB
    exact ⟨add_nonneg (by positivity) hpos.1,add_nonneg hpos.2 (by positivity)⟩
  have hbudget:=(ZdG C 4 1 (32*Real.exp 1)).comp hH
  simp only [one_mul] at hbudget
  have hspec : ∀ᶠ B in atTop,∀ᶠ x:ℝ in atTop,∀ N:ℕ,
      (A B/2)*x≤ N → (N:ℝ)≤(2*A B)*x → ∀ T:ℝ,1≤ T →
      (∫ t in -T..T,‖Zaa (Ioc N (2*N)) (f B x) t‖^2) ≤
        4/H B+Zas C (H B)+(Zaw C (H B)+32*Real.exp 1)*T/N:=by
    filter_upwards [hH.eventually hs] with B hsB
    have hAB:=hA B
    obtain ⟨M,hM⟩:=eventually_atTop.mp (hsB (P B) (hP B) q χ hχ (2*A B) (by positivity))
    filter_upwards [eventually_ge_atTop ((M:ℝ)/(A B/2))] with x hx
    intro N hlo hhi T hT
    have hMN:M≤ N:=by
      have hh:=(div_le_iff₀ (show 0< A B/2 by positivity)).mp hx
      have hn:(M:ℝ)≤ N:=hh.trans (by nlinarith only [hlo])
      exact_mod_cast hn
    exact hM N hMN x ((div_le_iff₀ (by positivity)).mpr (by nlinarith only [hhi]))
      m a (w B) (hw B) T hT
  have he:=ZdF f hf A H
    (fun B => 4/H B+Zas C (H B))
    (fun B => Zaw C (H B)+32*Real.exp 1) hA hH hpos hbudget hspec
  intro ε hε
  filter_upwards [he ε hε] with B hb
  exact hscale.eventually hb
end JointDickman
end OAI

namespace OAI
namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory
open scoped Topology
theorem Zkk {ι:Type*} (S:Finset ι) (c:ι → ℂ)
    (f:ℕ → ℕ → ι → ArithmeticFunction ℂ)
    (hf : ∀ B n i,i∈S → ∀ k,‖f B n i k‖≤1)
    (H:ℕ → ℝ) (X:ℕ → ℕ → ℝ)
    (hH:Tendsto H atTop atTop) (hX : ∀ B,Tendsto (X B) atTop atTop)
    (hcomponent : ∀ i∈S,∀ ε:ℝ,0<ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/X B n)*(∫ z in X B n..2*X B n,‖Zab (f B n i) (H B) z‖^2)<ε) :
    ∀ ε:ℝ,0<ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/X B n)*(∫ z in X B n..2*X B n,‖ZaS S c (f B n) (H B) z‖^2)<ε:=by
  intro ε hε
  let K:=(∑ i ∈ S,‖c i‖^2)*(S.card:ℝ)
  have hK:0 ≤ K:=mul_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  let δ:=ε/(K+1)
  have hδ:0 < δ:=div_pos hε (by positivity)
  have hsmall i (hi:i ∈ S):=hcomponent i hi δ hδ
  filter_upwards [(eventually_all_finset S).mpr hsmall,hH.eventually_gt_atTop 0] with B hsmall hHB
  filter_upwards [(eventually_all_finset S).mpr hsmall,(hX B).eventually_gt_atTop 0] with n hsmall hXB
  have he:=ZeL S c (f B n) (hf B n) hHB hXB
  have hs:(∑ i ∈ S,(1/X B n)*(∫ z in X B n..2*X B n,
      ‖Zab (f B n i) (H B) z‖^2)) ≤ (S.card:ℝ)*δ:=by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun i hi => (hsmall i hi).le)
  have he':=he.trans (mul_le_mul_of_nonneg_left hs (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hkδ:K*δ < ε:=by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity:0 < K+1)).mpr
    nlinarith
  exact he'.trans_lt (by simpa only [K,mul_assoc] using hkδ)
end JointDickman.PublishedInputs
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem Zkl [hGiven:Fact LocalBounds]
    (_hKMT:CharacterDistanceDivergence) (_hM:PrimeReciprocalMertensInput)
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (J:ℕ) (hJ:0 < J) (k:ι → ℕ) (hk : ∀ i,1 ≤ k i)
    (ζ:ι → ℂ) (μ:ℂ)
    (P:ℕ → Finset ℕ) (hP : ∀ B p,p ∈ P B → p.Prime)
    (t:ℕ → ℕ → ℝ) (ht : ∀ B p,p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ ≠ 1)
    (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖ZaT (fun i => primeBin (scale n) J (k i)) ζ μ
          (Zac (P B) (t B)) χ (H B) z‖^2) < ε:=by
  obtain ⟨c,hc⟩:=ZeC ζ μ J
  let E n i:=primeBin (scale n) J (k i)
  let X B n:=A B*scale n
  let f B n (a:ι → Fin (J+1)):=Zao (E n) (Zac (P B) (t B)) a χ
  have hw B n : |Zac (P B) (t B) n| ≤ 1:=by
    rw [abs_of_nonneg (Zax (ht B) n).1]
    exact (Zax (ht B) n).2
  have hX B:Tendsto (X B) atTop atTop:=hscale.const_mul_atTop (hA B)
  have hwindow B : ∀ᶠ n in atTop,∀ v:ℕ,1 ≤ v → (v:ℝ) ≤ 3*X B n →
      binLabel (E n) ζ v-μ = ∑ a:ι → Fin (J+1),c a*(binLabel (E n) (fun i => ZaR (a i)) v:ℂ):=by
    filter_upwards [hscale.eventually (ZeS J hJ (3*A B))] with n hn v hv hvX
    apply hc (E n) v (by omega)
    intro i
    apply hn (k i) (hk i) v hv
    simpa only [X,mul_assoc] using hvX
  have hbound:=Zkk univ c f
    (fun B n a _ v => Zbs _ _ (hw B) a χ v)
    H X hH hX (fun a _ => Zkj hJ k hk P hP t ht χ hχ
      (J+1) a A H scale hA hH hscale)
  have hi B : ∀ᶠ n in atTop,
      (∫ z in X B n..2*X B n,‖ZaT (E n) ζ μ
        (Zac (P B) (t B)) χ (H B) z‖^2) =
      (∫ z in X B n..2*X B n,‖ZaS univ c (f B n) (H B) z‖^2):=by
    filter_upwards [hwindow B,(hX B).eventually_gt_atTop 0,
      (hX B).eventually_ge_atTop (H B)] with n hn hpos hlen
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le (by linarith:X B n ≤ 2*X B n)] at hz
    dsimp only
    rw [ZeZ (E n) ζ μ (Zac (P B) (t B)) χ J c
      (3*X B n) (H B) z hn (by linarith [hz.2])]
  intro ε hε
  filter_upwards [hbound ε hε] with B hb
  filter_upwards [hb,hi B] with n hn he
  change (1/X B n)*(∫ z in X B n..2*X B n,‖ZaT (E n) ζ μ
    (Zac (P B) (t B)) χ (H B) z‖^2) < ε
  rw [he]
  exact hn
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem Zkm [hGiven:Fact LocalBounds]
    (hKMT:CharacterDistanceDivergence) (hM:PrimeReciprocalMertensInput)
    {J:ℕ} (hJ:0 < J) (ζ:Fin (J-1) → ℂ) (hζ : ∀ i,‖ζ i‖≤1) (μ:ℂ) (hμ : ‖μ‖≤1)
    (hmean : ∀ D:ℝ,0 < D → Tendsto (Zbg J ζ μ D) atTop (𝓝 0))
    (P:ℕ → Finset ℕ) (hP : ∀ B p,p ∈ P B → p.Prime)
    (t:ℕ → ℕ → ℝ) (ht : ∀ B p,p ∈ P B → 0 ≤ t B p ∧ t B p ≤ 1)
    {q:ℕ} [NeZero q] (A scale H:ℕ → ℝ) (hA : ∀ B,0 < A B)
    (hscale:Tendsto scale atTop atTop) (hH:Tendsto H atTop atTop) :
    ∀ ε:ℝ,0 < ε → ∀ᶠ B in atTop,∀ᶠ n in atTop,
      ∀ χ:DirichletCharacter ℂ q,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖ZaT (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (Zac (P B) (t B)) χ (H B) z‖^2) < ε:=by
  have hp B p (h:p ∈ P B ∪ q.primeFactors):p.Prime:=by
    rcases mem_union.mp h with h | h
    · exact hP B p h
    · exact (Nat.mem_primeFactors.mp h).1
  have hb B p (h:p ∈ P B ∪ q.primeFactors) :
      0 ≤ (if p ∈ q.primeFactors then 0 else t B p) ∧ (if p ∈ q.primeFactors then 0 else t B p) ≤ (1:ℝ):=by
    by_cases hh:p ∈ q.primeFactors
    · simp [hh]
    · simpa only [if_neg hh] using ht B p ((mem_union.mp h).resolve_right hh)
  have hprincipal:=ZjZ hJ ζ hζ μ hμ hmean
    (fun B => P B ∪ q.primeFactors) hp (fun B p => if p ∈ q.primeFactors then 0 else t B p) hb
    A H scale hA hH hscale
  intro ε hε
  have hc (χ:DirichletCharacter ℂ q) : ∀ᶠ B in atTop,∀ᶠ n in atTop,
      (1/(A B*scale n))*(∫ z in (A B*scale n)..2*(A B*scale n),
        ‖ZaT (fun i:Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ μ
          (Zac (P B) (t B)) χ (H B) z‖^2) < ε:=by
    by_cases he:χ = 1
    · subst χ
      simpa only [Zfe,Zbt] using hprincipal ε hε
    · exact Zkl hKMT hM J hJ
        (fun i:Fin (J-1) => i.val+1) (fun _ => by omega) ζ μ P hP t ht χ he
        A scale H hA hscale hH ε hε
  filter_upwards [eventually_all.mpr hc] with B hb
  exact eventually_all.mpr hb
end JointDickman
end OAI

open Filter Topology Finset OAI.JointDickman OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4:=by
  intro aff pow cf hal kt ph mr
  letI:Fact LocalBounds:=⟨aff,pow,cf,hal,ph⟩
  rw [twist.choose_spec,center.choose_spec,bin.choose_spec]
  rw [distChar.choose_spec] at kt
  intro j hj z hz u hu h P hp t ht q hq
  exact Zkm kt mr hj z hz u hu h P hp t ht (q:=q)
