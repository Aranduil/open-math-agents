import OMAStatements.S_mo_496898
import Mathlib

/-!
将 Tao–Ziegler 的分组策略用于阶乘平移量。下文用固定平移量的
Möbius 权二次矩渐近式，只有单素数标记一项需要 Bombieri–Vinogradov。
参考 Terence Tao, Tamar Ziegler, Infinite partial sumsets in the primes,
https://arxiv.org/abs/2301.10303, §§3–4.

以下 BV 和筛权分析引理取自 open-math-agents
proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard.lean
(origin/main c4641b6)，保留其 H1 和 H3 的出处及命名。
删除不相关的结论，将 z8 特化到恒等置换并去掉对称性要求。
- Leaf `R3.H1` (`952172e980bf650d53f90742aeb2689f4b8072da`, Bombieri–Vinogradov):
  adapted from OpenAI `openai/math` (`3344da59991ed94f9ba711217b29c1d760badfa6`),
  `OAI.NumberTheory.PrimeGaps` (Apache License 2.0), via
  `proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1.lean`.
- Leaf `R3.H3` (`522faebfb5e9641fc39434642e89fee13c753410`, weighted 9-block sieve):
  `kent234535` (via `[site]`, 2026-12-27); analytic lemmas adapted from OpenAI
  `OAI.NumberTheory.PrimeGaps` (Apache License 2.0) via
  `proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H3.lean`.
-/
namespace BFM_R3
open scoped ContDiff

def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-b)⌋₊,
        (((Finset.range q).sup fun c => if Nat.Coprime c q then
          NNReal.mk |(∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c),
            ArithmeticFunction.vonMangoldt n) - x / q.totient| (abs_nonneg _) else 0 : NNReal) : ℝ))
        ≤ M * x * Real.log x ^ (-A)
end BFM_R3
namespace BFM_H1
-- Port: same statement as Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1; proof reused from proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1.lean
open ArithmeticFunction renaming vonMangoldt → 𝒜,moebius → 𝒞,zeta → 𝒲,vonMangoldt_nonneg → 𝒸,LSeriesSummable_mul → 𝓂,mul_apply → 𝓛,LSeries_mul' → 𝓧,pmul_apply → 𝓭,abs_moebius_le_one → 𝓱,vonMangoldt_sum → 𝓵,log → 𝓸,vonMangoldt_le_log → 𝔗,zeta_apply_ne → 𝔛,intCoe_apply → 𝔞,vonMangoldt_ne_zero_iff → 𝕹,vonMangoldt_mul_zeta → 𝕺,pmul_comm → 𝕻,one_apply → 𝕼,natCoe_apply → 𝕽,mul_zeta_apply → 𝕾,coe_mul_zeta_apply → 𝕿,coe_moebius_mul_coe_zeta → 𝖀,add_apply → 𝖁
open Complex renaming norm_real → 𝒴,re_le_norm → 𝓁,ofReal_re → 𝓃,norm_cpow_eq_rpow_re_of_pos → 𝓈,abs_im_le_norm → 𝓏,re → 𝓒,ofReal_im → 𝓘,ofReal_natCast → 𝓙,mul_im → 𝓪,sub_re → 𝓮,mul_re → 𝓯,ofReal_sub → 𝓲,ofReal_one → 𝓳,add_im → 𝓶,I_re → 𝓹,I_im → 𝓺,continuous_ofReal → 𝓽,add_re → 𝔄,real_smul → 𝔅,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝔊,neg_re → 𝔒,norm_deriv_le_of_forall_mem_sphere_norm_le → 𝔓,continuous_re → 𝔤,ofReal_div → 𝔬,norm_le_abs_re_add_abs_im → 𝔮,cpow_one → 𝔱,cpow_add → 𝔲,one_im → 𝔾,normSq_eq_norm_sq → 𝕁,ext → 𝕏,ofReal_ofNat → 𝕓,norm_natCast → 𝕔,cpow_neg_one → 𝕕,ofReal_sum → 𝕞,ofReal_mul → 𝕟,norm_conj → 𝕣,mul_conj → 𝕪,one_re → 𝕶,sub_im → 𝖜,smul_im → 𝖝,re_add_im → 𝖞,reCLM → 𝖟,pos_iff → Ā,ofReal_pow → ā,ofReal_neg → Ă,ofReal_cpow → ă,ofReal_add → Ą,ofRealCLM → ą,norm_intCast → Ć,norm_exp_I_mul_ofReal_sub_one → ć,norm_exp → Ĉ,norm_I → ĉ,nonneg_iff → Ċ,ne_zero_of_re_pos → ċ,mul_cpow_ofReal_nonneg → Č,le_def → č,im → Ď,hasSum_taylorSeries_on_ball → ď,exp_two_pi_mul_I → Đ,exp_nat_mul → đ,exp_int_mul → Ē,exp_conj → ē,exp_add → Ĕ,exp → ĕ,differentiableOn_dslope → Ė,cpow_neg → ė,cpow_ne_zero_iff → Ę,continuousAt_ofReal_cpow_const → ę,conj_ofReal → Ě,conj_I → ě,abs_re_le_norm → Ĝ
open Finset renaming sum_congr → 𝒦,Icc → 𝒪,sum_le_sum → 𝒬,range → 𝒰,mem_Icc → 𝒳,Ioc → 𝒵,sum_le_sum_of_subset_of_nonneg → 𝒶,mem_filter → 𝒹,mul_sum → 𝒽,univ → 𝓀,mem_sigma → 𝓆,sum_add_distrib → 𝓊,sum_nonneg → 𝓐,mem_Ioc → 𝓑,mem_range → 𝓔,sum_mul → 𝓚,sum_filter → 𝓡,mem_Ico → 𝓰,sum_image → 𝓻,insert_Icc_add_one_left_eq_Icc → 𝓾,sum_comm → 𝔁,sum_eq_zero → 𝔂,mem_univ → 𝔏,sum_const → 𝔙,image_subset_iff → 𝔚,sum_sub_distrib → 𝔡,sum_div → 𝔧,filter_subset → 𝔨,Ico → 𝔭,sum_subset → 𝔰,sum_sigma → 𝔴,mem_image → 𝔵,mem_of_mem_erase → 𝕌,sum_range_succ → 𝕐,card_filter_le → 𝕒,sum_erase_add → 𝕘,disjoint_left → 𝕙,sum_product → 𝕡,mem_product → 𝕢,sum_sigma' → 𝕨,mem_insert → 𝕩,sum_union → 𝕯,mem_union → 𝕰,mem_erase → 𝕱,card_univ → 𝕲,sum_bij → 𝕸,sup_le → 𝖅,univ_eq_empty → ğ,sum_sq_le_sum_mul_sum_of_sq_le_mul → Ġ,sum_range_sub → ġ,sum_range_by_parts → Ģ,sum_mul_sq_le_sq_mul_sq → ģ,sum_ite_eq' → Ĥ,sum_filter_add_sum_filter_not → ĥ,sum_empty → Ħ,sum_cons → ħ,sum_apply → Ĩ,sum_Ioc_consecutive → ĩ,sum_Ico_consecutive → Ī,range_mono → ī,prod_nonneg → Ĭ,mem_insert_self → ĭ,mem_insert_of_mem → Į,le_sup → į,induction_on → İ,cons_induction → ı,card_range → Ĳ,card_le_card → ĳ,abs_sum_le_sum_abs → Ĵ,Icc_self → ĵ
open Fintype renaming card → 𝕆,sum_sigma → 𝕠,sum_of_injective → 𝖚,sum_bijective → 𝖛
open Function renaming update_of_ne → 𝓴,Injective → 𝕗,comp_def → 𝖙
open Int renaming cast_natCast → 𝔀,one_le_abs → 𝖍,cast_zero → 𝖏,cast_sub → 𝖓,cast_mul → 𝖔
open NNReal renaming coe_le_coe → 𝔈,mk → 𝖒,coe_nonneg → ĝ,coe_mk → Ğ
open Nat renaming cast_nonneg → 𝒯,mem_divisors → 𝒻,lt_floor_add_one → 𝓋,mem_divisorsAntidiagonal → 𝓓,Coprime → 𝓗,totient_pos → 𝓜,floor_le → 𝓩,pos_of_ne_zero → 𝓫,floor_natCast → 𝓷,zero_le → 𝓿,div_le_self → 𝔃,pos_of_dvd_of_pos → 𝔍,le_of_dvd → 𝔎,add_le_add_right → 𝔐,cast_one → 𝔖,div_mul_cancel → 𝔘,card_eq_fintype_card → 𝔜,le_floor_iff → 𝔣,one_le_iff_ne_zero → 𝔦,le_div_iff_mul_le → 𝔩,cast_zero → 𝔯,cast_mul → 𝔸,add_sub_of_le → 𝔹,le_ceil → 𝕀,floor_mono → 𝕄,range_succ_eq_Icc_zero → 𝕊,strong_induction_on → 𝕖,cast_pow → 𝕚,le_succ → 𝕤,div_pos → 𝕥,pow_le_pow_left → 𝕫,mul_div_cancel' → 𝕬,div_le_div_left → 𝕭,ceil_lt_add_one → 𝕮,log_mono_right → 𝕴,add_sub_cancel → 𝕵,dvd_prime_pow → 𝕷,cast_ne_zero → 𝖄,mul_le_mul → 𝖋,cast_ofNat → 𝖌,succ_pos → 𝖐,card_Icc → 𝖑,sub_lt → 𝖖,sub_le → 𝖗
open Rat renaming cast_natCast → 𝔢,cast_sum → 𝔶,cast_inv → 𝔷
open Real renaming log → 𝒢,sqrt → 𝒥,rpow_le_rpow_of_exponent_le → 𝒩,norm_eq_abs → 𝒱,rpow_add → 𝒷,sqrt_nonneg → 𝒾,rpow_nonneg → 𝒿,rpow_neg → 𝓅,rpow_pos_of_pos → 𝓉,sq_sqrt → 𝓌,one_le_rpow → 𝓍,rpow_one → 𝓎,mul_rpow → 𝓠,sqrt_le_sqrt → 𝓢,sqrt_eq_rpow → 𝓣,rpow_le_rpow → 𝓥,log_le_log → 𝓦,rpow_le_rpow_of_nonpos → 𝓨,rpow_mul_natCast → 𝓬,rpow_def_of_pos → 𝓼,rpow_natCast → 𝔉,log_nonneg → 𝔑,log_pos → 𝔔,exp → 𝔟,log_pow → 𝔥,pi_pos → 𝔪,sqrt_le_left → 𝔳,rpow_zero → 𝕂,log_le_sub_one_of_pos → 𝕃,sqrt_mul → 𝕍,rpow_mul → 𝕎,exp_le_exp → 𝖃,sqrt_pos → 𝖈,rpow_two → 𝖉,rpow_sub → 𝖊,sqrt_sq → 𝖎,tendsto_log_atTop → Ň,summable_nat_rpow → ň,rpow_neg_one → ŉ,rpow_le_one_of_one_le_of_nonpos → Ŋ,pi_gt_three → ŋ,one_rpow → Ō,natLog_le_logb → ō,mul_abs_le_abs_sin → Ŏ,logb → ŏ,log_zero → Ő,log_two_gt_d9 → ő,log_exp → Œ,inv_rpow → œ,fourier_iteratedDeriv → Ŕ,fourierInv_eq_fourier_neg → ŕ,fourierChar → Ŗ,exp_pos → ŗ,exp_log → Ř,exp_add → ř,div_rpow → Ś
open Set renaming uIcc_of_le → 𝔫,InjOn → 𝖂,mem_Ioc → 𝖕,uIcc → 𝖘
open ZMod renaming stdAddChar → 𝓇,isUnit_iff_coprime → 𝓖,stdAddChar_apply → 𝕛,natCast_zmod_val → 𝕝,stdAddChar_coe → 𝕧,inv_coe_unit → 𝕳,dft → 𝖇,val_zero → ķ,val_lt → ĸ,val_injective → Ĺ,unitOfCoprime → ĺ,toCircle → Ļ,natCast_self → ļ,natCast_eq_natCast_iff' → Ľ,finEquiv → ľ,dft_mul_const → Ŀ,dft_dft → ŀ,dft_comp_neg → Ł,dft_apply → ł,coe_unitOfCoprime → Ń,cast_natCast → ń,LSeriesSummable_of_one_lt_re → Ņ


/-! Bombieri–Vinogradov, step H1 of reduction Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.
Proof adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6,
OAI.NumberTheory.PrimeGaps (Apache-2.0; theorem OAI.LargePrimeGaps.bombieriVinogradov via
Siegel–Walfisz). Declarations outside the kernel closure of that theorem were removed. -/

-- OrthantIntegrals
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divisorMultiplicity (k n : ℕ) : ℕ := (𝒲                       ^ k) n
theorem divisorMultiplicity_succ (k n : ℕ) :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, 𝕾                                ]
theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒪          1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ 𝒪          1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (𝒪          1 Q).sigma fun q => q.divisors
  let t := (𝒪          1 Q) ×ˢ (𝒪          1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝓆.mp                hx
    obtain ⟨hq1,hqQ⟩ := 𝒳.mp              hq
    obtain ⟨hdq,hq0⟩ := 𝒻.mp                hd
    have hd0 : 0 < d := 𝔍                     hdq hq1
    have hdle : d ≤ q := 𝔎             hq1 hdq
    have hdivpos : 0 < q/d := 𝕥           hdle hd0
    exact 𝕢.mpr                  ⟨𝒳.mpr              ⟨hd0, hdle.trans hqQ⟩,
      𝒳.mpr              ⟨hdivpos, (𝔃               q d).trans hqQ⟩⟩
  have he_inj : 𝖂         e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝓆.mp                hx
    obtain ⟨hq',hd'⟩ := 𝓆.mp                hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒻.mp                hd).1
    have hdq' : d' ∣ q' := (𝒻.mp                hd').1
    have hqq : q = q' := by
      rw [← 𝔘                  hdq, ← 𝔘                  hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒪          1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [𝔴               ]
    apply 𝒦                rfl
    intro q hq
    rw [𝔧             ]
    apply 𝒦                rfl
    intro d hd
    have hdq := (𝒻.mp                hd).1
    dsimp only [e]
    rw [div_div, ← 𝔸           , 𝕬                   hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [𝓻                he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) :=
      𝒶                                     (𝔚.mpr                       he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒯               _)) (𝒯               _))
    _ = _ := by
      simp only [t, 𝕡                 , div_eq_mul_inv, 𝓚             , 𝒽             ,
        harmonic_eq_sum_Icc, 𝔶           , 𝔷           , 𝔢               ]
      rw [𝔁              ]
theorem sum_divisorMultiplicity_reciprocal_le (k Q : ℕ) :
    (∑ q ∈ 𝒪          1 Q, (divisorMultiplicity k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := 𝔦.mpr                      hQ
      simp [divisorMultiplicity, 𝕼                           , ite_div, hQ1]
  | succ k ih =>
    have h := reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n : ℝ))
      (fun n => 𝒯               _) Q
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, 𝔶           , 𝔷           , 𝔢               ]
      exact 𝓐                 fun _ _ => inv_nonneg.mpr (𝒯               _))
noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (𝒵          L U).filter (fun n => n % q = c), f n
noncomputable def residuePrefix (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c
end LargePrimeGaps
end OAI
-- MangoldtBounds
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def endpointError (x : ℝ) (q : ℕ) : NNReal :=
  (𝒰            q).sup fun c => if 𝓗           c q then
    𝖒         (|residuePrefix 𝒜                              ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem endpointClassError_le (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : 𝓗           c q) :
    |residuePrefix 𝒜                              X q c - (X:ℝ)/q.totient| ≤
      (endpointError X q : ℝ) := by
  have h := į             (f := fun c => if 𝓗           c q then
    𝖒         (|residuePrefix 𝒜                              ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (𝓔.mpr                hc)
  have hr := 𝔈.mpr                 h
  simpa only [if_pos hcop, Ğ            , 𝓷                , endpointError] using hr
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ 𝒪          1 ⌊x^(1/2:ℝ) * (𝒢        x)^(-b)⌋₊,
        (endpointError x q : ℝ)) ≤ M*x*(𝒢        x)^(-A)
theorem harmonic_le_twice_log {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ 𝒢        (X:ℝ)) :
    (harmonic Q : ℝ) ≤ 2 * 𝒢        (X:ℝ) := by
  have hmono : (harmonic Q : ℝ) ≤ (harmonic X : ℝ) := by
    simp only [harmonic, 𝔶           , 𝔷           , 𝔢               ]
    exact 𝒶                                     (ī                 hQX) (by intros; positivity)
  have hh := harmonic_le_one_add_log X
  linarith
end LargePrimeGaps
end OAI
-- CharacterErrors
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
noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒵          0 ⌊x⌋₊, χ (n:ZMod q)*(𝒜                              n:ℂ)
noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗           c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix 𝒜                              ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓖                       c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [Ľ                           ,Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [𝒽             ,←mul_assoc]
  rw [𝔁              ]
  simp_rw [←𝓚             ,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,𝕞                 ,𝓡                ,𝒽             ]
  apply 𝒦                rfl
  intro n _
  split_ifs <;> simp
theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗           c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix 𝒜                              ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓖                       c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,𝕳                ]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (𝓜.mpr               hq)
  simp only [primeCharacterError,mul_sub,𝔡                     ]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Ĥ                 ,𝔏              ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp
theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗           c q) :
    |residuePrefix 𝒜                              ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr               hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix 𝒜                              ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,𝕔                   ,𝒴                ,𝒱               ,mul_comm]
    _ = ‖∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := congrArg norm hh.symm
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ (c:ZMod q)⁻¹*primeCharacterError x χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply 𝒬                
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
noncomputable def characterMeanError (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ)
theorem characterMeanError_nonneg (x : ℝ) (q : ℕ) : 0≤characterMeanError x q := by
  unfold characterMeanError
  positivity
theorem endpointError_le_characterMeanError (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤characterMeanError x q := by
  change (endpointError x q:ℝ)≤(⟨characterMeanError x q,characterMeanError_nonneg x q⟩:NNReal)
  apply 𝔈.mpr                
  apply 𝖅            
  intro c hc
  split_ifs with hcop
  · exact 𝔈.mp                 (endpointClassError_le_character_sum x hq (𝓔.mp                hc) hcop)
  · exact bot_le
theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(𝒵          0 X).filter (fun n => ¬𝓗           n q),
      𝒜                              n)≤(Nat.log 2 X:ℝ)*𝒢        q := by
  classical
  let S := (𝒵          0 X).filter (fun n => ¬𝓗           n q ∧ 𝒜                              n≠0)
  have he : (∑ n∈(𝒵          0 X).filter (fun n => ¬𝓗           n q),
      𝒜                              n)=∑ n∈S,𝒜                              n := by
    simp only [S,𝓡                ]
    apply 𝒦                rfl
    intro n _
    by_cases hcop : 𝓗           n q <;> by_cases hn : 𝒜                              n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := 𝒹.mp                 hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := 𝕹.mp                                          hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := 𝕫                   hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (𝓑.mp              hnI).2
    apply 𝒻.mpr               
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,𝒜                              n :=
      𝒶                                     hsub (fun _ _ _ => 𝒸                                    )
    _ = 𝒢        ((q^(Nat.log 2 X):ℕ):ℝ) := 𝓵                                 
    _ = _ := by rw [𝕚           ,𝔥           ]
theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q := by
  have hsame (n : ℕ) (hn : 𝓗           n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [𝔀               ] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬𝓗           n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((𝓖                       n q).mp h))
  calc
    _ = ‖∑ n∈𝒵          0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒜                              n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,𝔡                     ]
    _ ≤ ∑ n∈𝒵          0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒜                              n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(𝒵          0 ⌊x⌋₊).filter (fun n => ¬𝓗           n q),𝒜                              n := by
      rw [𝓡                ]
      apply 𝒬                
      intro n _
      by_cases hn : 𝓗           n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,𝒴                ,𝒱               ,
          abs_of_nonneg 𝒸                                    ]
        exact mul_le_of_le_one_left 𝒸                                    
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq
theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ
theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)
theorem characterMeanError_le_primitive_average (x : ℝ) {q : ℕ} (hq : 0<q) :
    characterMeanError x q≤
      (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr               hq
  have hcard : 𝕆            (DirichletCharacter ℂ q)=q.totient := by
    simpa only [𝔜                       ] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold characterMeanError
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q,(‖primeCharacterError x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q))/(q.totient:ℝ) :=
      div_le_div_of_nonneg_right (𝒬                 (fun χ _ => primeCharacterError_le_primitive x hq χ)) hphi.le
    _ = _ := by
      rw [𝓊                     ,𝔙               ,𝕲               ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'
noncomputable def primitiveErrorMass (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ∈(𝓀           : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
    ‖primeCharacterError x χ‖
theorem primitiveErrorMass_nonneg (x : ℝ) (d : ℕ) : 0≤primitiveErrorMass x d := by
  unfold primitiveErrorMass
  positivity
theorem induced_primitive_sum_le (x : ℝ) {q : ℕ} (hq : 0<q) :
    (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)≤
      ∑ d∈q.divisors,primitiveErrorMass x d := by
  classical
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ)=χ := by
    dsimp [lift,i]
    rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : 𝕗                  i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (𝓀           : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : 𝓀.image           i⊆S := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := 𝔵.mp                hp
    exact 𝓆.mpr                ⟨𝒻.mpr                ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
      𝒹.mpr                 ⟨𝔏               _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ p∈𝓀.image           i,‖primeCharacterError x p.2‖ := by
      rw [𝓻                (fun _ _ _ _ h => hi h)]
    _ ≤ ∑ p∈S,‖primeCharacterError x p.2‖ :=
      𝒶                                     hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by rw [𝔴               ]; rfl
theorem endpointError_le_primitive_conductors (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q := by
  apply (endpointError_le_characterMeanError x hq).trans
  apply (characterMeanError_le_primitive_average x hq).trans
  exact add_le_add_left (div_le_div_of_nonneg_right (induced_primitive_sum_le x hq) (𝒯               _)) _
theorem nat_le_card_divisors_mul_totient (q : ℕ) : q≤q.divisors.card*q.totient := by
  calc
    q = ∑ d∈q.divisors,d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d∈q.divisors,q.totient := by
      apply 𝒬                
      intro d hd
      exact 𝔎             (𝓜.mpr               (𝓫                  (𝒻.mp                hd).2))
        (Nat.totient_dvd_of_dvd (𝒻.mp                hd).1)
    _ = _ := by simp
theorem divisorMultiplicity_two (q : ℕ) : divisorMultiplicity 2 q=q.divisors.card := by
  rw [show 2=1+1 from rfl,divisorMultiplicity_succ]
  calc
    _ = ∑ _d∈q.divisors,1 := by
      apply 𝒦                rfl
      intro d hd
      simp [divisorMultiplicity,𝔛                               
        (𝔍                     (𝒻.mp                hd).1 (𝓫                  (𝒻.mp                hd).2)).ne']
    _ = _ := by simp
theorem sum_totient_reciprocal_le (Q : ℕ) :
    (∑ q∈𝒪          1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2 := by
  apply le_trans (𝒬                 (g:=fun q => (divisorMultiplicity 2 q:ℝ)/(q:ℝ)) ?_)
    (sum_divisorMultiplicity_reciprocal_le 2 Q)
  intro q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast (𝒳.mp              hq).1
  have hp : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr               (𝒳.mp              hq).1
  rw [divisorMultiplicity_two,div_le_div_iff₀ hp hq0,one_mul]
  exact_mod_cast nat_le_card_divisors_mul_totient q
theorem reciprocal_totient_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒪          1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      (∑ d ∈ 𝒪          1 Q, f d / (d.totient : ℝ)) * (harmonic Q : ℝ)^2 := by
  classical
  let s := (𝒪          1 Q).sigma fun q => q.divisors
  let t := (𝒪          1 Q) ×ˢ (𝒪          1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝓆.mp                hx
    obtain ⟨hq1,hqQ⟩ := 𝒳.mp              hq
    obtain ⟨hdq,hq0⟩ := 𝒻.mp                hd
    have hd0 : 0 < d := 𝔍                     hdq hq1
    have hdle : d ≤ q := 𝔎             hq1 hdq
    have hdivpos : 0 < q/d := 𝕥           hdle hd0
    exact 𝕢.mpr                  ⟨𝒳.mpr              ⟨hd0, hdle.trans hqQ⟩,
      𝒳.mpr              ⟨hdivpos, (𝔃               q d).trans hqQ⟩⟩
  have he_inj : 𝖂         e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝓆.mp                hx
    obtain ⟨hq',hd'⟩ := 𝓆.mp                hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒻.mp                hd).1
    have hdq' : d' ∣ q' := (𝒻.mp                hd').1
    have hqq : q = q' := by
      rw [← 𝔘                  hdq, ← 𝔘                  hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒪          1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      ∑ x ∈ s, f (e x).1 / (e x).1.totient / (e x).2.totient := by
    dsimp only [s]
    rw [𝔴               ]
    apply 𝒬                
    intro q hq
    rw [𝔧             ]
    apply 𝒬                
    intro d hd
    have hdq := (𝒻.mp                hd).1
    have hq0 : 0<q := (𝒳.mp              hq).1
    have hd0 : 0<d := 𝔍                     hdq hq0
    have hk0 : 0<q/d := 𝕥           (𝔎             hq0 hdq) hd0
    have ht : (d.totient:ℝ)*(q/d).totient≤q.totient := by
      have hh := Nat.totient_super_multiplicative d (q/d)
      rw [𝕬                   hdq] at hh
      exact_mod_cast hh
    dsimp only [e]
    rw [div_div]
    exact div_le_div_of_nonneg_left (hf d) (mul_pos
      (by exact_mod_cast 𝓜.mpr               hd0) (by exact_mod_cast 𝓜.mpr               hk0)) ht
  apply hsum.trans
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) := by
      rw [𝓻                he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) :=
      𝒶                                     (𝔚.mpr                       he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒯               _)) (𝒯               _))
    _ = (∑ d∈𝒪          1 Q,f d/(d.totient:ℝ))*(∑ k∈𝒪          1 Q,(1:ℝ)/k.totient) := by
      simp only [t,𝕡                 ,div_eq_mul_inv,one_mul,𝓚             ,𝒽             ]
      rw [𝔁              ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q)
      (𝓐                 (fun _ _ => div_nonneg (hf _) (𝒯               _)))
theorem endpointErrors_le_primitive_weighted_sum (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒪          1 Q,(endpointError x q:ℝ))≤
      (∑ d∈𝒪          1 Q,primitiveErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
      (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        Q := by
  calc
    _ ≤ ∑ q∈𝒪          1 Q,((∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q) :=
      𝒬                 (fun q hq => endpointError_le_primitive_conductors x (𝒳.mp              hq).1)
    _ = (∑ q∈𝒪          1 Q,(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ))+
        ∑ q∈𝒪          1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        q := 𝓊                     
    _ ≤ _ := by
      apply add_le_add (reciprocal_totient_divisor_sum_le _ (primitiveErrorMass_nonneg x) Q)
      calc
        _ ≤ ∑ _q∈𝒪          1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢        Q := by
          apply 𝒬                
          intro q hq
          exact mul_le_mul_of_nonneg_left (𝓦              
            (by exact_mod_cast (𝒳.mp              hq).1) (by exact_mod_cast (𝒳.mp              hq).2))
            (𝒯               _)
        _ = _ := by simp [mul_assoc]
noncomputable def arithmeticCutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticCutoff T f n=if n≤T then f n else 0 := rfl
theorem vaughan_identity (U V : ℕ) :
    𝒜                              =
      arithmeticCutoff U 𝒜                             +
      arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ)*𝓸                     -
      arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ)*
        arithmeticCutoff U 𝒜                             *(𝒲                      :ArithmeticFunction ℝ)+
      ((𝒞                         :ArithmeticFunction ℝ)-arithmeticCutoff V 𝒞                         )*
        (𝒜                             -arithmeticCutoff U 𝒜                             )*
        (𝒲                      :ArithmeticFunction ℝ) := by
  rw [←𝕺                                      ]
  have hmu : (𝒞                         :ArithmeticFunction ℝ)*𝒲                      =1 :=
    𝖀                                          
  linear_combination
    (arithmeticCutoff U 𝒜                             -𝒜                             )*hmu
noncomputable def vaughanSecondCoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  (𝒜                             -arithmeticCutoff U 𝒜                             )*
    (𝒲                      :ArithmeticFunction ℝ)
theorem vaughanSecondCoefficient_eq (U n : ℕ) :
    vaughanSecondCoefficient U n=
      ∑ d∈n.divisors,if U<d then 𝒜                              d else 0 := by
  rw [vaughanSecondCoefficient,𝕿                                    ]
  apply 𝒦                rfl
  intro d _
  change 𝒜                              d-(if d≤U then 𝒜                              d else 0)=_
  by_cases hd : d≤U
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
theorem vaughanSecondCoefficient_nonneg (U n : ℕ) :
    0≤vaughanSecondCoefficient U n := by
  rw [vaughanSecondCoefficient_eq]
  exact 𝓐                 (fun _ _ => by split_ifs <;> positivity)
theorem vaughanSecondCoefficient_le_log (U n : ℕ) :
    vaughanSecondCoefficient U n≤𝒢        n := by
  rw [vaughanSecondCoefficient_eq,←𝓵                                 ]
  apply 𝒬                
  intro d _
  split_ifs
  · rfl
  · exact 𝒸                                    
theorem vaughanSecondCoefficient_zero_of_le {U n : ℕ} (hn : n≤U) :
    vaughanSecondCoefficient U n=0 := by
  rw [vaughanSecondCoefficient_eq]
  apply 𝔂                 
  intro d hd
  have hdle := 𝔎             (𝓫                  (𝒻.mp                hd).2)
    (𝒻.mp                hd).1
  exact if_neg (by omega)
end LargePrimeGaps
end OAI
-- AdditiveSieve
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
theorem symmetric_kernel_quadratic_le {ι : Type*} (s : Finset ι) (a : ι→ℝ)
    (w : ι→ι→ℝ) (hw : ∀ i∈s,∀ j∈s,0≤w i j)
    (hs : ∀ i∈s,∀ j∈s,w i j=w j i) :
    (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j) := by
  have hh : (∑ i∈s,∑ j∈s,a i*a j*w i j)≤
      ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2 := by
    apply 𝒬                
    intro i hi
    apply 𝒬                
    intro j hj
    have h := mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
    nlinarith
  have hswap : (∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j) := by
    rw [𝔁              ]
    apply 𝒦                rfl
    intro i hi
    apply 𝒦                rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←𝔧             ,𝓊                     ]
      rw [hswap]
      simp only [𝒽             ]
      ring
theorem norm_sum_smul_sq_le_gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖) := by
  calc
    _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,𝒽             ,map_sum]
      rw [𝔁              ]
      apply 𝒦                rfl
      intro i _
      apply 𝒦                rfl
      intro j _
      change (c j * (conj (c i) * inner ℂ (v i) (v j))).re = _
      congr 1
      ring
    _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖ := by
      apply 𝒬                
      intro i _
      apply 𝒬                
      intro j _
      simpa only [norm_mul,𝕣                ,mul_assoc] using
        𝓁                  (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _ ≤ _ := symmetric_kernel_quadratic_le s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,𝕣                ])
theorem gram_large_sieve {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2 := by
  let c : ι→ℂ := fun i => inner ℂ (v i) x
  let y : E := ∑ i∈s,c i • v i
  let A : ℝ := ∑ i∈s,‖c i‖^2
  have hA : 0≤A := 𝓐                 (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A := by
    apply (norm_sum_smul_sq_le_gram s v c).trans
    calc
      _ ≤ ∑ i∈s,‖c i‖^2*B := 𝒬                
        (fun i hi => mul_le_mul_of_nonneg_left (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←𝓚             ,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ) := by
    simp only [y,inner_sum,inner_smul_right,A,𝕞                 ]
    apply 𝒦                rfl
    intro i _
    change inner ℂ (v i) x * inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [𝕁                        ,c] using 𝕪                (inner ℂ (v i) x)
  have hn := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,𝒴                ,𝒱               ,abs_of_nonneg hA] at hn
  have hn2 : A^2≤‖x‖^2*‖y‖^2 := by
    nlinarith [norm_nonneg x,norm_nonneg y]
  have hprod := mul_le_mul_of_nonneg_left hy (sq_nonneg ‖x‖)
  change A≤B*‖x‖^2
  by_cases hA0 : A=0
  · rw [hA0]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right (a := A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
    calc
      A*A = A^2 := by ring
      _ ≤ _ := hn2.trans hprod
      _ = (B*‖x‖^2)*A := by ring
noncomputable def bvExp (x : ℝ) : ℂ := ĕ           (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Ĉ               ]
theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Ĕ              ]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←ē               ]
  congr 1
  simp only [map_mul, ě             , Ě                  ]
  push_cast
  ring
theorem bvExp_nat_mul (n : ℕ) (x : ℝ) : bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←đ                  ]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,ć                                    ]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos 𝔪          ]
    nlinarith [𝔪          ]
  have h := Ŏ                       hs
  rw [abs_mul,abs_of_pos 𝔪          ] at h
  have hpi : Real.pi≠0 := ne_of_gt 𝔪          
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,𝒱               ,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈𝒰            N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
  have ha : 0 < |x| := abs_pos.mpr hx0
  have hden := bvExp_sub_one_lower hx
  have hn : 0<‖bvExp x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he := geom_sum_mul (bvExp x) N
  have hnorm := congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bvExp x^N-1‖≤2 := by
    calc
      _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow]; norm_num
  have htimes : ‖∑ n∈𝒰            N,bvExp x^n‖*(4*|x|)≤2 := by
    exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [bvExp_nat_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
theorem reciprocal_sum_le_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ) (D : ℕ)
    (ht : ∀ i∈s,1≤t i ∧ t i≤D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(harmonic D:ℝ) := by
  classical
  let r : ι→ℕ := fun i => ⌊t i⌋₊
  have hr : ∀ i∈s,r i∈𝒪          1 D := by
    intro i hi
    exact 𝒳.mpr              ⟨Nat.le_floor (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : 𝖂         r s := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    have hil := 𝓩            (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := 𝓩            (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu := 𝓋                    (t i)
    have hju := 𝓋                    (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _ ≤ ∑ i∈s,1/(r i:ℝ) := by
      apply 𝒬                
      intro i hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (𝒳.mp              (hr i hi)).1
      · exact 𝓩            (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    _ = ∑ k∈s.image r,1/(k:ℝ) := (𝓻                (f := fun k : ℕ => (1:ℝ)/k) hinj).symm
    _ ≤ ∑ k∈𝒪          1 D,1/(k:ℝ) :=
      𝒶                                     (𝔚.mpr                       hr)
        (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]
theorem reciprocal_sum_le_scaled_harmonic {ι : Type*} (s : Finset ι) (t : ι→ℝ)
    {D : ℕ} (hD : 0<D) (ht : ∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ) := by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hh := reciprocal_sum_le_harmonic s (fun i => (D:ℝ)*t i) D
    (fun i hi => ⟨by have h := mul_le_mul_of_nonneg_left (ht i hi).1 hDr.le
                     field_simp at h
                     nlinarith,
      by nlinarith [(ht i hi).2]⟩)
    (fun i hi j hj hij => by
      rw [←mul_sub,abs_mul,abs_of_pos hDr]
      have h := (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
      nlinarith)
  have hm := mul_le_mul_of_nonneg_left hh hDr.le
  rw [𝒽             ] at hm
  calc
    _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)) := by
      apply 𝒦                rfl
      intro i _
      field_simp
    _ ≤ _ := hm
@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Ē                  ,Đ                       ,one_zpow]
theorem bvExp_sub_int (x : ℝ) (m : ℤ) : bvExp (x-m)=bvExp x := by
  rw [sub_eq_add_neg,bvExp_add]
  have h : bvExp (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]
noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)
theorem abs_bvCentered_le (x : ℝ) : |bvCentered x|≤1/2 := by
  have hl := Int.floor_le (x+1/2)
  have hu := Int.lt_floor_add_one (x+1/2)
  dsimp [bvCentered]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bvExp_centered (x : ℝ) : bvExp (bvCentered x)=bvExp x := bvExp_sub_int _ _
theorem exponential_sum_centered (N : ℕ) (x : ℝ) :
    (∑ n∈𝒰            N,bvExp ((n:ℝ)*bvCentered x))=
      ∑ n∈𝒰            N,bvExp ((n:ℝ)*x) := by
  simp_rw [bvExp_nat_mul,bvExp_centered]
theorem centered_difference_separated {ι : Type*} (s : Finset ι) (θ : ι→ℝ) {D : ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)| := by
  have h := hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [bvCentered]
  convert h using 2
  push_cast
  ring
theorem exponential_kernel_row_bound {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s,‖∑ n∈𝒰            N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
  classical
  let t := s.erase i
  let r := fun j => bvCentered (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j| := by
    intro j hj
    rcases 𝕱.mp                hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0 := by
    intro j hj hj0
    have h := hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k| := by
    intro j hj k hk hjk
    exact centered_difference_separated s θ hsep (θ i)
      (𝕌                       hj) (𝕌                       hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ) := by
    intro b
    apply reciprocal_sum_le_scaled_harmonic _ _ hD
    · intro j hj
      exact ⟨hr j ((𝒹.mp                 hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h := hpair j ((𝒹.mp                 hj).1) k ((𝒹.mp                 hk).1) hjk
      have hjb := (𝒹.mp                 hj).2
      have hkb := (𝒹.mp                 hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ) := by
    have hp := hhalf true
    have hm := hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he := ĥ                                    t (fun j => 0≤r j) (fun j => 1/|r j|)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈𝒰            N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
    calc
      _ ≤ ∑ j∈t,1/(2*|r j|) := by
        apply 𝒬                
        intro j hj
        rw [←exponential_sum_centered]
        exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
      _ = (∑ j∈t,1/|r j|)/2 := by
        rw [𝔧             ]
        apply 𝒦                rfl
        intro j _
        ring
      _ ≤ _ := by linarith
  rw [←𝕘                    _ _ hi]
  have hd : ‖∑ n∈𝒰            N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd]
  linarith
noncomputable def bvExponentialVector (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
theorem inner_bvExponentialVector (N : ℕ) (θ η : ℝ) :
    inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
      ∑ n∈𝒰            N,bvExp ((n:ℝ)*(θ-η)) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  simp_rw [mul_comm (bvExp _)]
  simp_rw [conj_bvExp,←bvExp_add]
  have he : ∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η) := by
    intro n
    ring
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => bvExp ((n:ℝ)*(θ-η))) N
theorem inner_bvExponentialVector_coefficients (N : ℕ) (θ : ℝ) (a : Fin N→ℂ) :
    inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bvExponentialVector]
  apply 𝒦                rfl
  intro n _
  rw [conj_bvExp]
  congr 2
  ring
theorem additive_large_sieve {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) (a : Fin N→ℂ) :
    (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
      ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have hH : 0≤(harmonic D:ℝ) := by
    rw [harmonic_eq_sum_Icc,𝔶           ]
    exact 𝓐                 (fun _ _ => by simp only [𝔷           ,𝔢               ]; positivity)
  have hB : 0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by positivity
  have hr : ∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
      (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
    intro i hi
    simp_rw [inner_bvExponentialVector]
    have hh := exponential_kernel_row_bound s (fun i => -θ i) hD
      (fun j hj k hk hjk m => by
        have h := hsep j hj k hk hjk (-m)
        have he : -θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)) := by
          push_cast
          ring
        rw [he,abs_neg]
        exact h) N hi
    convert hh using 1
    apply 𝒦                rfl
    intro j _
    congr 1
    apply 𝒦                rfl
    intro n _
    congr 1
    ring
  have h := gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
  simpa only [inner_bvExponentialVector_coefficients,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
theorem rat_abs_lower (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast 𝖍              hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (𝒯               _)
theorem rational_frequency_separation {r t : ℚ} {Q : ℕ}
    (hr : 0≤r ∧ r<1) (ht : 0≤t ∧ t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m| := by
  have hu0 : r-t-(m:ℚ)≠0 := by
    intro he
    have hm0 : m=0 := by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,𝖏            ,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := 𝔎             (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := 𝖋              hrQ htQ
      _ = _ := by ring
  have hl := rat_abs_lower (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl
theorem rational_additive_large_sieve (s : Finset ℚ) {Q : ℕ} (hQ : 0<Q)
    (hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N : ℕ) (a : Fin N→ℂ) :
    (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  have h := additive_large_sieve s (fun r => (r:ℝ)) (pow_pos hQ 2)
    (fun r hr t ht hrt m => rational_frequency_separation
      ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
      (hs r hr).2.2 (hs t ht).2.2 m) N a
  simpa only [𝕚           ] using h
end LargePrimeGaps
end OAI
-- MultiplicativeSieve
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
theorem conj_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (𝓇               a)=𝓇               (-a) := by
  rw [𝕛                    ,𝕛                    ,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (Ļ             a) |>.symm
theorem conj_gaussSum_eq_dft_inverse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    conj (gaussSum χ 𝓇              )=𝖇        (χ⁻¹ : DirichletCharacter ℂ q) 1 := by
  simp only [gaussSum,map_sum,map_mul,ł             ,smul_eq_mul,mul_one]
  apply 𝒦                rfl
  intro a _
  rw [conj_stdAddChar]
  have h : conj (χ a)=(χ⁻¹) a := MulChar.star_apply' χ a
  rw [h,mul_comm]
theorem primitive_gauss_mul_conjugate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ 𝓇              *conj (gaussSum χ 𝓇              )=(q:ℂ) := by
  have hf : 𝖇        χ=(fun k => χ⁻¹ (-k)*gaussSum χ 𝓇              ) := by
    funext k
    exact hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hh := congrFun (ŀ            χ) (-1)
  rw [hf,Ŀ                 ,Ł                ] at hh
  change 𝖇        (χ⁻¹ : DirichletCharacter ℂ q) (-(-1))*gaussSum χ 𝓇              =_ at hh
  simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
  rw [conj_gaussSum_eq_dft_inverse,mul_comm]
  exact hh
theorem primitive_gauss_norm_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ 𝓇‖              ^2=(q:ℝ) := by
  have h := primitive_gauss_mul_conjugate hχ
  rw [𝕪               ,𝕁                        ] at h
  exact_mod_cast h
noncomputable def characterUnitVector {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)
theorem conj_character_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u)=χ (u.val⁻¹) := by
  change star (χ (u:ZMod q))=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,𝕳                ]
theorem inner_characterUnitVector {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,characterUnitVector]
  simp_rw [conj_character_unit]
  have he : (∑ χ : DirichletCharacter ℂ q,χ v*χ (u.val⁻¹))=
      ∑ χ : DirichletCharacter ℂ q,χ (u.val⁻¹)*χ v := by
    apply 𝒦                rfl
    intro χ _
    rw [mul_comm]
  rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]
theorem character_transform_bound {q : ℕ} [NeZero q] (f : (ZMod q)ˣ→ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖∑ u : (ZMod q)ˣ, f u*χ u‖^2)≤
      (q.totient:ℝ)*(∑ u : (ZMod q)ˣ,‖f u‖^2) := by
  classical
  have hv : ∀ u : (ZMod q)ˣ,(∑ v : (ZMod q)ˣ,
      ‖inner ℂ (characterUnitVector u) (characterUnitVector v)‖)=(q.totient:ℝ) := by
    intro u
    simp only [inner_characterUnitVector]
    simp_rw [apply_ite norm]
    simp
  have h := norm_sum_smul_sq_le_gram 𝓀           (fun u : (ZMod q)ˣ => characterUnitVector u) f
  simp_rw [hv] at h
  rw [←𝓚             ,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Ĩ               ,Pi.smul_apply,
    smul_eq_mul] using h
noncomputable def sequenceCharacterSum {q N : ℕ} (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def modularFourierSum {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : ZMod q) : ℂ :=
  ∑ n:Fin N,a n*𝓇               (((n:ℕ):ZMod q)*u)
theorem primitive_inverse {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  change (χ⁻¹).conductor=q
  rw [DirichletCharacter.conductor_inv]
  exact hχ
theorem multiply_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : ZMod q→ℂ) :
    (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u := by
  symm
  apply 𝖚                        Units.val Units.val_injective
  · intro x hx
    have hu : ¬IsUnit x := by
      rintro ⟨u,rfl⟩
      exact hx ⟨u,rfl⟩
    rw [MulChar.map_nonunit _ hu,zero_mul]
  · intro u
    rfl
theorem primitive_character_gauss_expansion {q N : ℕ} [NeZero q]
    (a : Fin N→ℂ) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum (χ⁻¹) 𝓇              *sequenceCharacterSum a χ=
      ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u := by
  have hg (n:Fin N) := gaussSum_mulShift_of_isPrimitive 𝓇              
    (primitive_inverse hχ) (((n:ℕ):ZMod q))
  simp only [inv_inv] at hg
  unfold sequenceCharacterSum
  rw [𝒽             ]
  calc
    _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (𝓇.mulShift               (((n:ℕ):ZMod q))) := by
      apply 𝒦                rfl
      intro n _
      rw [hg]
      ring
    _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x := by
      simp only [gaussSum,AddChar.mulShift_apply,𝒽             ,modularFourierSum]
      rw [𝔁              ]
      apply 𝒦                rfl
      intro x _
      apply 𝒦                rfl
      intro n _
      ring
    _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q) := multiply_sum_units _ _
    _ = _ := by
      apply 𝒦                rfl
      intro u _
      rw [mul_comm]
theorem primitive_character_energy_le {q N : ℕ} [NeZero q] (a : Fin N→ℂ) :
    (q:ℝ)/(q.totient:ℝ)*
        (∑ χ∈(𝓀           : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2 := by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr               (NeZero.pos q)
  have hs : (q:ℝ)*
        (∑ χ∈(𝓀           : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2) := by
    rw [𝒽             ]
    calc
      _ = ∑ χ∈(𝓀           : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 := by
        apply 𝒦                rfl
        intro χ hχ
        have hp := (𝒹.mp                 hχ).2
        have h := congrArg (fun z:ℂ => ‖z‖^2) (primitive_character_gauss_expansion a hp)
        rwa [norm_mul,mul_pow,primitive_gauss_norm_sq (primitive_inverse hp)] at h
      _ ≤ ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
        𝒶                                     (𝔨                    _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2 := by
        exact 𝖛                     (fun χ : DirichletCharacter ℂ q => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _ ≤ _ := character_transform_bound _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
noncomputable def unitFrequency {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℚ := (u.val.val:ℚ)/q
theorem unitFrequency_den {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (unitFrequency u).den=q := by
  have hc : 𝓗           u.val.val q := (𝓖                       _ _).mp
    (by simpa only [𝕝                    ] using u.isUnit)
  have he : unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ) := by
    rw [Rat.divInt_eq_div]
    simp only [unitFrequency,𝔀               ]
  rw [he,Rat.den_divInt]
  simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
    Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
theorem unitFrequency_bounds {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    0≤unitFrequency u ∧ unitFrequency u<1 := by
  have hq : (0:ℚ)<q := by exact_mod_cast NeZero.pos q
  exact ⟨div_nonneg (𝒯               _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ĸ           u.val)⟩
noncomputable def fareyFrequency {Q : ℕ} (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ) : ℚ := unitFrequency x.2
theorem fareyFrequency_injective (Q : ℕ) :
    𝕗                  (fareyFrequency (Q:=Q)) := by
  rintro ⟨q,u⟩ ⟨r,v⟩ he
  have hd := congrArg Rat.den he
  simp only [fareyFrequency,unitFrequency_den] at hd
  have hqr : q=r := Fin.ext (by omega)
  subst r
  have hv : u=v := by
    apply Units.val_injective
    apply Ĺ                 
    change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
    have hq : ((q.val+1:ℕ):ℚ)≠0 := by positivity
    have he' := (div_left_inj' hq).mp he
    exact_mod_cast he'
  subst v
  rfl
theorem modularFourierSum_eq_bvExp {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : (ZMod q)ˣ) :
    modularFourierSum (q:=q) a (u:ZMod q)=
      ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)) := by
  unfold modularFourierSum
  apply 𝒦                rfl
  intro n _
  congr 1
  have he : (((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q) := by simp
  rw [←he]
  have hh := 𝕧                   (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
  simp only [𝔀               ] at hh
  rw [hh]
  unfold bvExp unitFrequency
  push_cast
  congr 1
  ring
theorem multiplicative_large_sieve (Q N : ℕ) (a : Fin N→ℂ) :
    (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
      (∑ χ∈(𝓀           : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
        ‖sequenceCharacterSum a χ‖^2))≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  classical
  by_cases hQ : Q=0
  · subst Q
    simp only [ğ                   ,Ħ               ,𝔯            ,zero_pow (by decide : 2≠0),
      zero_mul,add_zero]
    positivity
  have hQpos : 0<Q := 𝓫                  hQ
  let s : Finset ℚ := 𝓀.image           (fareyFrequency (Q:=Q))
  have hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q := by
    intro r hr
    obtain ⟨⟨q,u⟩,_,rfl⟩ := 𝔵.mp                hr
    exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
      rw [fareyFrequency,unitFrequency_den]
      omega⟩
  calc
    _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
      𝒬                 (fun _ _ => primitive_character_energy_le a)
    _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2 := by
      dsimp only [s]
      rw [𝓻                (fareyFrequency_injective Q).injOn,𝕠                ]
      apply 𝒦                rfl
      intro q _
      apply 𝒦                rfl
      intro u _
      rw [modularFourierSum_eq_bvExp]
      rfl
    _ ≤ _ := rational_additive_large_sieve s hQpos hs N a
theorem weighted_sum_mul_sq_le {ι : Type*} (s : Finset ι) (w f g : ι→ℝ)
    (hw : ∀ i∈s,0≤w i) :
    (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2) := by
  apply Ġ                                        
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)
noncomputable def primitiveCharacterMean (Q : ℕ)
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) : ℝ :=
  ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
    ∑ χ∈(𝓀           : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
theorem primitiveCharacterMean_nonneg {Q : ℕ}
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)
    (hf : ∀ q χ,0≤f q χ) : 0≤primitiveCharacterMean Q f := by
  apply 𝓐                
  intro q _
  exact mul_nonneg (by positivity) (𝓐                 (fun χ _ => hf q χ))
theorem primitiveCharacterMean_cauchy {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    (primitiveCharacterMean Q (fun q χ=>f q χ*g q χ))^2≤
      primitiveCharacterMean Q (fun q χ=>f q χ^2)*
      primitiveCharacterMean Q (fun q χ=>g q χ^2) := by
  classical
  let w : (Σ q:Fin Q,DirichletCharacter ℂ (q.val+1))→ℝ := fun x =>
    if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
  have hw (x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1)) : 0≤w x := by
    dsimp [w]
    split <;> positivity
  have hsum (a : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
      (∑ x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1),w x*a x.1 x.2)=
        primitiveCharacterMean Q a := by
    rw [𝕠                ]
    unfold primitiveCharacterMean
    apply 𝒦                rfl
    intro q _
    rw [𝒽             ,𝓡                ]
    apply 𝒦                rfl
    intro χ _
    dsimp [w]
    split <;> simp_all
  have h:=weighted_sum_mul_sq_le 𝓀           w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
    (fun x _ => hw x)
  rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
    ←hsum (fun q χ=>g q χ^2)]
  exact h
theorem bilinear_multiplicative_large_sieve (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    (primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖))^2≤
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
  have h:=primitiveCharacterMean_cauchy (Q:=Q)
    (fun _ χ=>‖sequenceCharacterSum a χ‖) (fun _ χ=>‖sequenceCharacterSum b χ‖)
  simp only [norm_mul]
  exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
    (primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _))
    ((primitiveCharacterMean_nonneg _ (fun _ _ => sq_nonneg _)).trans (multiplicative_large_sieve Q M a)))
theorem exponential_kernel_offdiagonal_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s.erase i,‖∑ n∈𝒰            N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
  have h:=exponential_kernel_row_bound s θ hD hsep N hi
  rw [←𝕘                    _ _ hi] at h
  have hd : ‖∑ n∈𝒰            N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd] at h
  linarith
theorem residue_frequency_separation {q : ℕ} [NeZero q] {a b : ZMod q}
    (hab : a≠b) (m : ℤ) :
    1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m| := by
  have hz : (a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0 := by
    intro he
    have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
    simp only [𝖓           ,𝔀               ,𝖔           ,ļ                ,mul_zero,
      sub_zero,𝖏            ,𝕝                    ] at h
    exact hab (sub_eq_zero.mp h)
  have hnum : (1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)| := by
    exact_mod_cast 𝖍              hz
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he : (a.val:ℝ)/q-(b.val:ℝ)/q-m=
      ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ) := by
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hq]
  simpa only [𝖓           ,𝖔           ,𝔀               ] using
    div_le_div_of_nonneg_right hnum hq.le
theorem modularFourierSum_one {q N : ℕ} [NeZero q] (u : ZMod q) :
    modularFourierSum (q:=q) (fun _:Fin N=>1) u=
      ∑ n∈𝒰            N,bvExp ((n:ℝ)*((u.val:ℝ)/q)) := by
  unfold modularFourierSum
  rw [←Fin.sum_univ_eq_sum_range]
  apply 𝒦                rfl
  intro n _
  rw [one_mul]
  have he : (((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u := by simp
  rw [←he]
  have hh:=𝕧                   (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
  simp only [𝔀               ] at hh
  rw [hh]
  unfold bvExp
  push_cast
  congr 1
  ring
theorem primitive_polya_vinogradov {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤𝒥         q*(harmonic q:ℝ) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q) := ⟨hq⟩
  let θ : ZMod q→ℝ := fun x=>(x.val:ℝ)/q
  let f : ZMod q→ℝ := fun u=>‖∑ n∈𝒰            N,bvExp ((n:ℝ)*θ u)‖
  have hr : (∑ u∈(𝓀           : Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ) := by
    have h:=exponential_kernel_offdiagonal_bound 𝓀           θ (by omega : 0<q)
      (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (𝔏               (0:ZMod q))
    simpa only [θ,ķ            ,𝔯            ,zero_div,sub_zero,f] using h
  have hu : 𝓀.image           (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(𝓀           : Finset (ZMod q)).erase 0 := by
    intro x hx
    obtain ⟨u,_,rfl⟩:=𝔵.mp                hx
    exact 𝕱.mpr                ⟨Units.ne_zero u,𝔏               _⟩
  have hg:=primitive_character_gauss_expansion (fun _:Fin N=>1) hχ
  have hnorm : ‖gaussSum (χ⁻¹) 𝓇‖              *
      ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ) := by
    calc
      _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := by
        simpa only [norm_mul,sequenceCharacterSum,one_mul] using congrArg norm hg
      _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖ := norm_sum_le _ _
      _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q) := by
        apply 𝒬                
        intro u _
        rw [norm_mul,modularFourierSum_one]
        exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
      _ = ∑ x∈𝓀.image           (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x := by
        rw [𝓻                Units.val_injective.injOn]
      _ ≤ ∑ x∈(𝓀           : Finset (ZMod q)).erase 0,f x :=
        𝒶                                     hu (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hr
  have hgn : ‖gaussSum (χ⁻¹) 𝓇‖              =𝒥         q := by
    have hs:=primitive_gauss_norm_sq (primitive_inverse hχ)
    rw [←hs,𝖎            (norm_nonneg _)]
  rw [hgn] at hnorm
  have hsq : (𝒥         (q:ℝ))^2=(q:ℝ) := 𝓌            (𝒯               _)
  have hpos : 0<𝒥         (q:ℝ) := 𝖈.mpr             (by exact_mod_cast (show 0<q by omega))
  have he : (q:ℝ)*(harmonic q:ℝ)=𝒥         q*(𝒥         q*(harmonic q:ℝ)) := by
    calc
      _ = (𝒥         (q:ℝ))^2*(harmonic q:ℝ) := by rw [hsq]
      _ = _ := by ring
  rw [he] at hnorm
  exact (mul_le_mul_iff_right₀ hpos).mp hnorm
end LargePrimeGaps
end OAI
-- VaughanIdentity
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
theorem monotone_weighted_prefix_bound (g : ℕ→ℂ) (w : ℕ→ℝ) (hw : Monotone w)
    (hw0 : 0≤w 0) {B : ℝ} (hB : 0≤B) (N : ℕ)
    (hg : ∀ n≤N,‖∑ i∈𝒰            n,g i‖≤B) :
    ‖∑ i∈𝒰            N,(w i:ℂ)*g i‖≤2*w (N-1)*B := by
  have hwpos (n : ℕ) : 0≤w n := hw0.trans (hw (𝓿           n))
  have hd (n : ℕ) : 0≤w (n+1)-w n := sub_nonneg.mpr (hw (by omega))
  have he:=Ģ                         w g N
  simp only [𝔅                ] at he
  rw [he]
  calc
    _ ≤ ‖(w (N-1):ℂ)*(∑ i∈𝒰            N,g i)‖+
        ‖∑ i∈𝒰            (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈𝒰            (i+1),g j)‖ := norm_sub_le _ _
    _ ≤ w (N-1)*B+(∑ i∈𝒰            (N-1),(w (i+1)-w i)*B) := by
      apply add_le_add
      · rw [norm_mul,𝒴                ,𝒱               ,abs_of_nonneg (hwpos _)]
        exact mul_le_mul_of_nonneg_left (hg N le_rfl) (hwpos _)
      · refine (norm_sum_le _ _).trans (𝒬                 ?_)
        intro i hi
        rw [norm_mul,𝒴                ,𝒱               ,abs_of_nonneg (hd _)]
        exact mul_le_mul_of_nonneg_left (hg (i+1) (by have h:=𝓔.mp                hi; omega)) (hd _)
    _ = w (N-1)*B+(w (N-1)-w 0)*B := by
      rw [←𝓚             ,ġ                   ]
    _ ≤ _ := by nlinarith
theorem log_nat_monotone : Monotone (fun n:ℕ=>𝒢        n) := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simp only [𝔯            ,Ő            ]
    by_cases hm : m=0
    · simp [hm]
    · exact 𝔑               (by exact_mod_cast 𝔦.mpr                      hm)
  · exact 𝓦               (by exact_mod_cast 𝓫                  hn) (by exact_mod_cast hnm)
theorem primitive_log_character_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n∈𝒰            N,(𝒢        n:ℂ)*χ (n:ZMod q)‖≤
      2*𝒢        N*(𝒥         q*(harmonic q:ℝ)) := by
  have hH : 0≤(harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hB : 0≤𝒥         q*(harmonic q:ℝ) := mul_nonneg (𝒾                _) hH
  have h:=monotone_weighted_prefix_bound (fun n=>χ (n:ZMod q)) (fun n:ℕ=>𝒢        n)
    log_nat_monotone (by simp) hB N (fun n _ => by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
      exact primitive_polya_vinogradov hq hχ n)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_nat_monotone (𝖗          N 1)) (by norm_num)) hB)
theorem primitive_typeI_log_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒪          1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒰            (X/d+1),(𝒢        n:ℂ)*χ (n:ZMod q))‖≤
      (∑ d∈𝒪          1 D,‖a d‖)*
        (2*𝒢        (X+1:ℕ)*(𝒥         q*(harmonic q:ℝ))) := by
  calc
    _ ≤ ∑ d∈𝒪          1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒰            (X/d+1),(𝒢        n:ℂ)*χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒪          1 D,‖a d‖*(2*𝒢        (X+1:ℕ)*(𝒥         q*(harmonic q:ℝ))) := by
      apply 𝒬                
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · exact (primitive_log_character_bound hq hχ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_nat_monotone (𝔐                    (𝔃               X d) 1)) (by norm_num))
            (mul_nonneg (𝒾                _) (by exact_mod_cast (harmonic_pos (by omega : q≠0)).le)))
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓚             ]
theorem primitive_typeI_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒪          1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒰            (X/d+1),χ (n:ZMod q))‖≤
      (∑ d∈𝒪          1 D,‖a d‖)*(𝒥         q*(harmonic q:ℝ)) := by
  calc
    _ ≤ ∑ d∈𝒪          1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒰            (X/d+1),χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒪          1 D,‖a d‖*(𝒥         q*(harmonic q:ℝ)) := by
      apply 𝒬                
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
        exact primitive_polya_vinogradov hq hχ (X/d+1)
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓚             ]
noncomputable def sequenceSize {N : ℕ} (a : Fin N→ℂ) : ℝ :=
  𝒥         (∑ n:Fin N,‖a n‖^2)
theorem sequenceSize_nonneg {N : ℕ} (a : Fin N→ℂ) : 0 ≤ sequenceSize a := 𝒾                _
theorem sequenceSize_sq {N : ℕ} (a : Fin N→ℂ) :
    sequenceSize a^2=∑ n:Fin N,‖a n‖^2 := 𝓌            (𝓐                 (fun _ _=>sq_nonneg _))
noncomputable def sequenceMask {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) : Fin N→ℂ :=
  fun n=>if p n then a n else 0
theorem sequenceMask_size_le {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a) ≤ sequenceSize a := by
  apply 𝓢                
  apply 𝒬                
  intro n _
  dsimp [sequenceMask]
  split <;> simp
theorem sequenceMask_size_partition {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)^2+sequenceSize (sequenceMask (fun n=>¬p n) a)^2=
      sequenceSize a^2 := by
  rw [sequenceSize_sq,sequenceSize_sq,sequenceSize_sq,←𝓊                     ]
  apply 𝒦                rfl
  intro n _
  by_cases h:p n <;> simp [sequenceMask,h]
theorem sequenceMask_cauchy {M N : ℕ} (p : Fin M→Prop) (r : Fin N→Prop)
    (a : Fin M→ℂ) (b : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)*sequenceSize (sequenceMask r b)+
      sequenceSize (sequenceMask (fun m=>¬p m) a)*sequenceSize (sequenceMask (fun n=>¬r n) b) ≤
      sequenceSize a*sequenceSize b := by
  have h:=ģ                              (𝓀           : Finset Bool)
    (fun z=>if z then sequenceSize (sequenceMask p a) else sequenceSize (sequenceMask (fun m=>¬p m) a))
    (fun z=>if z then sequenceSize (sequenceMask r b) else sequenceSize (sequenceMask (fun n=>¬r n) b))
  simp at h
  rw [sequenceMask_size_partition,sequenceMask_size_partition,←mul_pow] at h
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))
    (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))) (mul_nonneg (sequenceSize_nonneg a) (sequenceSize_nonneg b))).mp h
noncomputable def sieveBilinearConstant (Q M N : ℕ) : ℝ :=
  𝒥         ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
    𝒥         ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
theorem sieveBilinearConstant_nonneg (Q M N : ℕ) : 0 ≤ sieveBilinearConstant Q M N := by
  unfold sieveBilinearConstant
  positivity
theorem bilinear_primitive_mean_le (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    primitiveCharacterMean Q (fun _ χ=>‖sequenceCharacterSum a χ*sequenceCharacterSum b χ‖) ≤
      sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  have h:=bilinear_multiplicative_large_sieve Q M N a b
  have hH : 0 ≤ (harmonic (Q^2):ℝ) := by
    by_cases hh:Q=0
    · simp [hh]
    · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
  have hM : 0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have hN : 0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have he : (sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b)^2=
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)) := by
    rw [mul_pow,mul_pow,sequenceSize_sq,sequenceSize_sq]
    unfold sieveBilinearConstant
    rw [mul_pow,𝓌            hM,𝓌            hN]
    ring
  rw [←he] at h
  exact (sq_le_sq₀ (primitiveCharacterMean_nonneg _ (fun _ _=>norm_nonneg _))
    (mul_nonneg (mul_nonneg (sieveBilinearConstant_nonneg _ _ _) (sequenceSize_nonneg _))
      (sequenceSize_nonneg _))).mp h
theorem primitiveCharacterMean_mono {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,f q χ ≤ g q χ) : primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply 𝒬                
  intro q _
  exact mul_le_mul_of_nonneg_left (𝒬                 (fun χ _=>h q χ)) (by positivity)
theorem primitiveCharacterMean_add {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>f q χ+g q χ)=
      primitiveCharacterMean Q f+primitiveCharacterMean Q g := by
  simp only [primitiveCharacterMean,𝓊                     ,mul_add]
noncomputable def triangularCharacterSum {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
theorem triangularCharacterSum_split {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (H : ℕ) :
    triangularCharacterSum a b t χ=
      triangularCharacterSum (sequenceMask (fun m=>t m ≤ H) a) (sequenceMask (fun n=>n.val<H) b) t χ+
      sequenceCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) χ*
        sequenceCharacterSum (sequenceMask (fun n=>n.val<H) b) χ+
      triangularCharacterSum (sequenceMask (fun m=>¬t m ≤ H) a) (sequenceMask (fun n=>¬n.val<H) b) t χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [𝓚             ]
  simp only [𝒽             ,←𝓊                     ]
  apply 𝒦                rfl
  intro m _
  apply 𝒦                rfl
  intro n _
  by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
    simp [sequenceMask,hm,hn,ht] <;> (try omega) ; ring
theorem triangularCharacterSum_single {q M N L : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (hb : ∀ n,b n≠0→n.val=L) :
    triangularCharacterSum a b t χ=
      sequenceCharacterSum (sequenceMask (fun m=>L<t m) a) χ*sequenceCharacterSum b χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [𝓚             ]
  simp only [𝒽             ]
  apply 𝒦                rfl
  intro m _
  apply 𝒦                rfl
  intro n _
  by_cases hn:b n=0
  · simp [hn,sequenceMask]
  · have he:=hb n hn
    by_cases ht:L<t m <;> simp [sequenceMask,he,ht] ; ring
theorem triangular_primitive_mean_dyadic (Q M N k L : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (hb : ∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  induction k generalizing L a b with
  | zero =>
    have he (q:Fin Q) (χ : DirichletCharacter ℂ (q.val+1)) :=
      triangularCharacterSum_single a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega : n.val=L))
    simp only [he,𝔯            ,zero_add,one_mul]
    exact (bilinear_primitive_mean_le Q M N _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sequenceMask_size_le _ _) (sieveBilinearConstant_nonneg _ _ _))
        (sequenceSize_nonneg _))
  | succ k ih =>
    let H:=L+2^k
    let p : Fin M→Prop := fun m=>t m ≤ H
    let r : Fin N→Prop := fun n=>n.val<H
    let a₀:=sequenceMask p a
    let a₁:=sequenceMask (fun m=>¬p m) a
    let b₀:=sequenceMask r b
    let b₁:=sequenceMask (fun n=>¬r n) b
    have hb₀ : ∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ n.val<H := by
        dsimp [b₀,sequenceMask,r] at hn
        split at hn <;> simp_all
      exact ⟨(hb n hn'.1).1,hn'.2⟩
    have hb₁ : ∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k := by
      intro n hn
      have hn' : b n≠0 ∧ ¬n.val<H := by
        dsimp [b₁,sequenceMask,r] at hn
        split at hn <;> simp_all
      have h:=hb n hn'.1
      simp only [pow_succ] at h
      dsimp [H]
      omega
    have hsplit := primitiveCharacterMean_mono (Q:=Q)
      (f:=fun _ χ=>‖triangularCharacterSum a b t χ‖)
      (g:=fun _ χ=>‖triangularCharacterSum a₀ b₀ t χ‖+
        ‖sequenceCharacterSum a₁ χ*sequenceCharacterSum b₀ χ‖+
        ‖triangularCharacterSum a₁ b₁ t χ‖) (fun _ χ=>by
          rw [triangularCharacterSum_split a b t χ H]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    rw [primitiveCharacterMean_add,primitiveCharacterMean_add] at hsplit
    have h0:=ih L a₀ b₀ hb₀
    have h1:=ih H a₁ b₁ hb₁
    have hR:=bilinear_primitive_mean_le Q M N a₁ b₀
    have hpair:=sequenceMask_cauchy p r a b
    have hcross : sequenceSize a₁*sequenceSize b₀ ≤ sequenceSize a*sequenceSize b :=
      mul_le_mul (sequenceMask_size_le _ _) (sequenceMask_size_le _ _)
        (sequenceSize_nonneg _) (sequenceSize_nonneg _)
    have hC:=sieveBilinearConstant_nonneg Q M N
    have hk : 0 ≤ (k:ℝ)+1 := by positivity
    have hp:=mul_le_mul_of_nonneg_left hpair (mul_nonneg hk hC)
    have hc:=mul_le_mul_of_nonneg_left hcross hC
    change sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁ ≤ _ at hpair
    change ((k:ℝ)+1)*sieveBilinearConstant Q M N*
      (sequenceSize a₀*sequenceSize b₀+sequenceSize a₁*sequenceSize b₁) ≤ _ at hp
    push_cast
    nlinarith only [hsplit,h0,h1,hR,hp,hc]
theorem triangular_primitive_mean_le (Q M N k : ℕ) (hk : N ≤ 2^k)
    (a : Fin M→ℂ) (b : Fin N→ℂ) (t : Fin M→ℕ) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum a b t χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*sequenceSize a*sequenceSize b := by
  apply triangular_primitive_mean_dyadic Q M N k 0 a b t
  intro n _
  exact ⟨𝓿           _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
theorem sum_divisorsAntidiagonal_hyperbola (X : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ n∈𝒪          1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈𝒪          1 X,∑ m∈𝒪          1 (X/d),F d m := by
  rw [𝕨                ,𝕨                ]
  apply 𝕸              (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=𝓆.mp                hx
    obtain ⟨hn1,hnX⟩:=𝒳.mp              hn
    obtain ⟨hdm,hn0⟩:=𝓓.mp                            hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0 < m := by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact 𝓆.mpr                ⟨𝒳.mpr              ⟨hd,by nlinarith⟩,
      𝒳.mpr              ⟨hm,(𝔩                     hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (𝓓.mp                            (𝓆.mp                hx).2).1
    have hn': d'*m' = n' := (𝓓.mp                            (𝓆.mp                hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=𝓆.mp                hy
    obtain ⟨hd1,hdX⟩:=𝒳.mp              hd
    obtain ⟨hm1,hmX⟩:=𝒳.mp              hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact 𝓆.mpr                ⟨𝒳.mpr              ⟨by nlinarith,
      by have h: m*d ≤ X:=(𝔩                     hd1).mp hmX; nlinarith⟩,
      𝓓.mpr                            ⟨rfl,by positivity⟩⟩
  · intro x _; rfl
noncomputable def arithmeticCharacterSum {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒪          1 X,(f n:ℂ)*χ (n:ZMod q)
theorem arithmeticCharacterSum_convolution {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ d∈𝒪          1 X,(f d:ℂ)*χ (d:ZMod q)*
        (∑ m∈𝒪          1 (X/d),(g m:ℂ)*χ (m:ZMod q)) := by
  unfold arithmeticCharacterSum
  calc
    _ = ∑ n∈𝒪          1 X,∑ p∈n.divisorsAntidiagonal,
        (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)) := by
      apply 𝒦                rfl
      intro n _
      rw [𝓛                           ]
      push_cast
      rw [𝓚             ]
      apply 𝒦                rfl
      intro p hp
      have he: p.1*p.2=n := (𝓓.mp                            hp).1
      rw [←he,𝔸           ,map_mul]
      ring
    _ = _ := by
      rw [sum_divisorsAntidiagonal_hyperbola X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
      simp only [𝒽             ,mul_assoc]
@[simp] theorem arithmeticCharacterSum_add {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f+g) χ=arithmeticCharacterSum X f χ+arithmeticCharacterSum X g χ := by
  simp [arithmeticCharacterSum,𝖁                           ,add_mul,𝓊                     ]
@[simp] theorem arithmeticCharacterSum_sub {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f-g) χ=arithmeticCharacterSum X f χ-arithmeticCharacterSum X g χ := by
  unfold arithmeticCharacterSum
  rw [←𝔡                     ]
  apply 𝒦                rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
  ring
theorem vaughan_character_identity {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X 𝒜                              χ=
      arithmeticCharacterSum X (arithmeticCutoff U 𝒜                             ) χ+
      arithmeticCharacterSum X (arithmeticCutoff V 𝒞                         *𝓸                     ) χ-
      arithmeticCharacterSum X (arithmeticCutoff V 𝒞                         *
        arithmeticCutoff U 𝒜                             *𝒲                      ) χ+
      arithmeticCharacterSum X ((𝒞                         -arithmeticCutoff V 𝒞                         )*
        vaughanSecondCoefficient U) χ := by
  have h:=congrArg (fun f=>arithmeticCharacterSum X f χ) (vaughan_identity U V)
  simpa only [arithmeticCharacterSum_add,arithmeticCharacterSum_sub,vaughanSecondCoefficient,mul_assoc] using h
end LargePrimeGaps
end OAI
-- VaughanBounds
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
theorem sequenceSize_le_of_norm_le {N : ℕ} (a : Fin N→ℂ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ n,‖a n‖ ≤ A) : sequenceSize a ≤ 𝒥         N*A := by
  have hh : sequenceSize a^2 ≤ (N:ℝ)*A^2 := by
    rw [sequenceSize_sq]
    calc
      _ ≤ ∑ _n:Fin N,A^2 := 𝒬                 (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      _ = _ := by simp
  have hs : (𝒥         (N:ℝ))^2=(N:ℝ) := 𝓌            (𝒯               _)
  apply (sq_le_sq₀ (sequenceSize_nonneg _) (mul_nonneg (𝒾                _) hA)).mp
  simpa only [mul_pow,hs] using hh
noncomputable def vaughanFirstSequence (V M : ℕ) : Fin M→ℂ :=
  fun m=>if V < m.val then (𝒞                          m.val:ℂ) else 0
noncomputable def vaughanSecondSequence (U N : ℕ) : Fin N→ℂ :=
  fun n=>(vaughanSecondCoefficient U n.val:ℂ)
theorem vaughanFirstSequence_norm_le (V M : ℕ) (m : Fin M) :
    ‖vaughanFirstSequence V M m‖ ≤ 1 := by
  unfold vaughanFirstSequence
  split_ifs
  · rw [Ć                   ]
    exact_mod_cast (𝓱                                     (n:=m.val))
  · simp
theorem vaughanFirstSequence_size_le (V M : ℕ) :
    sequenceSize (vaughanFirstSequence V M) ≤ 𝒥         M := by
  simpa only [mul_one] using sequenceSize_le_of_norm_le (vaughanFirstSequence V M)
    zero_le_one (vaughanFirstSequence_norm_le V M)
theorem vaughanSecondSequence_norm_le (U N : ℕ) (n : Fin N) :
    ‖vaughanSecondSequence U N n‖ ≤ 𝒢        N := by
  rw [vaughanSecondSequence,𝒴                ,𝒱               ,
    abs_of_nonneg (vaughanSecondCoefficient_nonneg _ _)]
  exact (vaughanSecondCoefficient_le_log _ _).trans (log_nat_monotone n.isLt.le)
theorem vaughanSecondSequence_size_le (U N : ℕ) :
    sequenceSize (vaughanSecondSequence U N) ≤ 𝒥         N*𝒢        N := by
  apply sequenceSize_le_of_norm_le _ _ (vaughanSecondSequence_norm_le U N)
  simpa using log_nat_monotone (𝓿           N)
theorem vaughan_typeII_block_mean (Q X U V M N k : ℕ) (hk : N ≤ 2^k)
    (p : Fin M→Prop) (r : Fin N→Prop) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum
      (sequenceMask p (vaughanFirstSequence V M))
      (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*𝒥         M*(𝒥         N*𝒢        N) := by
  have h:=triangular_primitive_mean_le Q M N k hk
    (sequenceMask p (vaughanFirstSequence V M))
    (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1)
  apply h.trans
  have hC : 0 ≤ ((k:ℝ)+1)*sieveBilinearConstant Q M N :=
    mul_nonneg (by positivity) (sieveBilinearConstant_nonneg _ _ _)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      ((sequenceMask_size_le _ _).trans (vaughanFirstSequence_size_le _ _)) hC
  · exact (sequenceMask_size_le _ _).trans (vaughanSecondSequence_size_le _ _)
  · exact sequenceSize_nonneg _
  · exact mul_nonneg hC (𝒾                _)
theorem sum_Icc_one_eq_range_of_zero {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) (hF : F 0=0) (N : ℕ) :
    (∑ n∈𝒪          1 N,F n)=∑ n∈𝒰            (N+1),F n := by
  apply 𝔰                
  · intro n hn
    have h:=𝒳.mp              hn
    exact 𝓔.mpr                (by omega)
  · intro n hn hn'
    have h:=𝓔.mp                hn
    have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
    have he:n=0:=by omega
    simpa [he] using hF
theorem sum_range_filter_prefix {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) {N K : ℕ} (hK : K ≤ N) :
    (∑ n∈𝒰            (N+1),if n<K+1 then F n else 0)=
      ∑ n∈𝒰            (K+1),F n := by
  rw [←𝓡                ]
  congr 1
  ext n
  simp only [𝒹                ,𝓔               ]
  omega
theorem arithmeticCharacterSum_convolution_triangular {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
        (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution]
  rw [sum_Icc_one_eq_range_of_zero (fun d=>(f d:ℂ)*χ (d:ZMod q)*
    (∑ m∈𝒪          1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
  have he : triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
      (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒰            (X+1),∑ n∈𝒰            (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum
    trans ∑ m:Fin (X+1),∑ n∈𝒰            (X+1),
      if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒦                rfl
      intro m _
      exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
        if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒰            (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  apply 𝒦                rfl
  intro m _
  rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [←sum_range_filter_prefix (fun n=>(g n:ℂ)*χ (n:ZMod q)) (𝔃               X m)]
  rw [𝒽             ]
  apply 𝒦                rfl
  intro n _
  split_ifs <;> ring
theorem vaughan_typeII_exact {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞                         -arithmeticCutoff V 𝒞                         )*
        vaughanSecondCoefficient U) χ=
      triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution_triangular]
  congr 1
  funext m
  change (((𝒞                          m.val:ℝ)-
    (if m.val ≤ V then (𝒞                          m.val:ℝ) else 0):ℝ):ℂ)=_
  by_cases hm:m.val ≤ V
  · simp [vaughanFirstSequence,hm,not_lt_of_ge hm]
  · simp [vaughanFirstSequence,hm,lt_of_not_ge hm]
noncomputable def arithmeticL1 (X : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n∈𝒪          1 X,|f n|
theorem arithmeticCharacterSum_le_l1 {q : ℕ} (X : ℕ)
    (f : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    ‖arithmeticCharacterSum X f χ‖ ≤ arithmeticL1 X f := by
  apply (norm_sum_le _ _).trans
  apply 𝒬                
  intro n _
  rw [norm_mul,𝒴                ,𝒱               ]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
theorem arithmeticL1_cutoff_le (X D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ n∈𝒪          1 D,|f n| ≤ A) :
    arithmeticL1 X (arithmeticCutoff D f) ≤ (D:ℝ)*A := by
  have he : arithmeticL1 X (arithmeticCutoff D f)=
      ∑ n∈(𝒪          1 X).filter (fun n=>n ≤ D),|f n| := by
    simp only [arithmeticL1,arithmeticCutoff_apply,𝓡                ]
    apply 𝒦                rfl
    intro n _
    split_ifs <;> simp
  rw [he]
  have hs : (𝒪          1 X).filter (fun n=>n ≤ D) ⊆ 𝒪          1 D := by
    intro n hn
    obtain ⟨hn,hnD⟩:=𝒹.mp                 hn
    exact 𝒳.mpr              ⟨(𝒳.mp              hn).1,hnD⟩
  calc
    _ ≤ ∑ _n∈(𝒪          1 X).filter (fun n=>n ≤ D),A :=
      𝒬                 (fun n hn=>hf n (hs hn))
    _ = (((𝒪          1 X).filter (fun n=>n ≤ D)).card:ℝ)*A := by simp
    _ ≤ (D:ℝ)*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast (by simpa using ĳ                   hs)
theorem arithmeticCharacterSum_log_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*𝓸                     ) χ‖ ≤
      arithmeticL1 X f*(2*𝒢        (X+1:ℕ)*(𝒥         q*(harmonic q:ℝ))) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒪          1 (X/d),
      (𝓸                      n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒰            (X/d+1),(𝒢        n:ℂ)*χ (n:ZMod q) := by
    exact sum_Icc_one_eq_range_of_zero _ (by simp) _
  simp only [he]
  have h:=primitive_typeI_log_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒴                ,𝒱               ] using h
theorem arithmeticCharacterSum_zeta_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*(𝒲                      :ArithmeticFunction ℝ)) χ‖ ≤
      arithmeticL1 X f*(𝒥         q*(harmonic q:ℝ)) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒪          1 (X/d),
      ((𝒲                      :ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒰            (X/d+1),χ (n:ZMod q) := by
    trans ∑ n∈𝒪          1 (X/d),χ (n:ZMod q)
    · apply 𝒦                rfl
      intro n hn
      have hn0:n≠0:=by have h:=(𝒳.mp              hn).1; omega
      simp [𝕽                              ,𝔛                                hn0]
    · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
  simp only [he]
  have h:=primitive_typeI_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒴                ,𝒱               ] using h
theorem arithmeticCutoff_mul_support (U V n : ℕ) (f g : ArithmeticFunction ℝ)
    (hn : U*V < n) : (arithmeticCutoff U f*arithmeticCutoff V g) n=0 := by
  rw [𝓛                           ]
  apply 𝔂                 
  intro p hp
  have he:p.1*p.2=n:=(𝓓.mp                            hp).1
  by_cases h1:p.1 ≤ U
  · by_cases h2:p.2 ≤ V
    · have h:=𝖋              h1 h2
      omega
    · simp [arithmeticCutoff_apply,h2]
  · simp [arithmeticCutoff_apply,h1]
theorem vaughanShortCoefficient_abs_le (U V n : ℕ) :
    |(arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜                             ) n| ≤ 𝒢        n := by
  rw [𝓛                           ]
  calc
    _ ≤ ∑ p∈n.divisorsAntidiagonal,
        |arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ) p.1*
          arithmeticCutoff U 𝒜                              p.2| := Ĵ                         _ _
    _ ≤ ∑ p∈n.divisorsAntidiagonal,𝒜                              p.2 := by
      apply 𝒬                
      intro p _
      rw [abs_mul]
      have hm: |arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ) p.1| ≤ 1 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · rw [𝔞                              ]
          exact_mod_cast (𝓱                                     (n:=p.1))
        · simp
      have hl: |arithmeticCutoff U 𝒜                              p.2| ≤
          𝒜                              p.2 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · exact (abs_of_nonneg 𝒸                                    ).le
        · simp
      exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>𝒜                              d),
        𝓵                                 ]
theorem arithmeticCutoff_eq_of_support (D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ n,D<n→f n=0) : arithmeticCutoff D f=f := by
  ext n
  by_cases hn:n ≤ D
  · simp [arithmeticCutoff_apply,hn]
  · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]
theorem vonMangoldt_cutoff_l1 (X U : ℕ) :
    arithmeticL1 X (arithmeticCutoff U 𝒜                             ) ≤ (U:ℝ)*𝒢        U := by
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝓿           U)
  · intro n hn
    rw [abs_of_nonneg 𝒸                                    ]
    exact 𝔗.trans                                     (log_nat_monotone (𝒳.mp              hn).2)
theorem moebius_cutoff_l1 (X V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ)) ≤ V := by
  have h:=arithmeticL1_cutoff_le X V (𝒞                         :ArithmeticFunction ℝ)
    zero_le_one (fun n _=>by
      rw [𝔞                              ]
      exact_mod_cast (𝓱                                     (n:=n)))
  simpa only [mul_one] using h
theorem vaughanShortCoefficient_l1 (X U V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜                             ) ≤ (V*U:ℕ)*𝒢        (V*U:ℕ) := by
  let f:=arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ)*
    arithmeticCutoff U 𝒜                             
  have he : arithmeticCutoff (V*U) f=f :=
    arithmeticCutoff_eq_of_support _ _ (fun n hn=>arithmeticCutoff_mul_support V U n _ _ hn)
  change arithmeticL1 X f ≤ _
  rw [←he]
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝓿           (V*U))
  · intro n hn
    exact (vaughanShortCoefficient_abs_le U V n).trans (log_nat_monotone (𝒳.mp              hn).2)
theorem primitive_vaughan_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X U V : ℕ) :
    ‖arithmeticCharacterSum X 𝒜                              χ‖ ≤
      (U:ℝ)*𝒢        U+
      (V:ℝ)*(2*𝒢        (X+1:ℕ)*(𝒥         q*(harmonic q:ℝ)))+
      ((V*U:ℕ)*𝒢        (V*U:ℕ))*(𝒥         q*(harmonic q:ℝ))+
      ‖triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ‖ := by
  have hH : 0 ≤ (harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hK : 0 ≤ 𝒥         q*(harmonic q:ℝ) := mul_nonneg (𝒾                _) hH
  have hL : 0 ≤ (2:ℝ)*𝒢        (X+1:ℕ)*(𝒥         q*(harmonic q:ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (𝔑               (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
  have h0 := (arithmeticCharacterSum_le_l1 X (arithmeticCutoff U 𝒜                             ) χ).trans
    (vonMangoldt_cutoff_l1 X U)
  have h1 := (arithmeticCharacterSum_log_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ))).trans
      (mul_le_mul_of_nonneg_right (moebius_cutoff_l1 X V) hL)
  have h2 := (arithmeticCharacterSum_zeta_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒞                         :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜                             )).trans
      (mul_le_mul_of_nonneg_right (vaughanShortCoefficient_l1 X U V) hK)
  rw [vaughan_character_identity,vaughan_typeII_exact]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ le_rfl
  apply le_trans (norm_sub_le _ _)
  apply add_le_add _ h2
  exact (norm_add_le _ _).trans (add_le_add h0 h1)
noncomputable def hyperbolaBlock {q : ℕ} (X D E : ℕ)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m∈𝔭          D E,a m*χ (m:ZMod q)*
    (∑ n∈𝒰            (X/m+1),b n*χ (n:ZMod q))
theorem hyperbolaBlock_eq_triangle {q : ℕ} (X D E : ℕ) (hD : 0 < D)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E a b χ=
      triangularCharacterSum (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
        (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ := by
  classical
  have hf : (𝒰            E).filter (fun m=>D ≤ m)=𝔭          D E := by
    ext m
    simp only [𝒹                ,𝓔               ,𝓰             ]
    omega
  have he : triangularCharacterSum
      (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
      (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒰            E,∑ n∈𝒰            (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum sequenceMask
    trans ∑ m:Fin E,∑ n∈𝒰            (X/D+1),
      if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒦                rfl
      intro m _
      by_cases hm:D ≤ m.val <;>
        simpa only [hm,ite_true,ite_false] using
          (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
            if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒰            (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  unfold hyperbolaBlock
  rw [←hf,𝓡                ]
  apply 𝒦                rfl
  intro m _
  by_cases hm:D ≤ m
  · simp only [hm,ite_true]
    rw [←sum_range_filter_prefix (fun n=>b n*χ (n:ZMod q)) (𝕭                   hm hD)]
    rw [𝒽             ]
    apply 𝒦                rfl
    intro n _
    split_ifs <;> ring
  · simp [hm]
theorem sum_Ico_one_pow_two {A : Type*} [AddCommMonoid A] (F : ℕ→A) (k : ℕ) :
    (∑ m∈𝔭          1 (2^k),F m)=
      ∑ j∈𝒰            k,∑ m∈𝔭          (2^j) (2^(j+1)),F m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝕐                    ,←ih,Ī                         ]
    · exact one_le_pow₀ (by omega)
    · exact pow_le_pow_right₀ (by omega) (𝕤           k)
theorem vaughan_hyperbolaBlock_mean (Q X U V D E k : ℕ) (hD : 0 < D)
    (hk : X/D+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞                          m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q E (X/D+1)*𝒥         E*
        (𝒥         ((X/D+1:ℕ):ℝ)*𝒢        ((X/D+1:ℕ):ℝ)) := by
  have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
    (fun m=>D ≤ m.val) (fun _=>True)
  have hr : sequenceMask (fun _ : Fin (X/D+1)=>True)
      (vaughanSecondSequence U (X/D+1))=vaughanSecondSequence U (X/D+1) := by
    funext n
    simp [sequenceMask]
  rw [hr] at h
  have he : (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞                          m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖)=
      (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖triangularCharacterSum
        (sequenceMask (fun m:Fin E=>D ≤ m.val) (vaughanFirstSequence V E))
        (vaughanSecondSequence U (X/D+1)) (fun m=>X/m.val+1) χ‖) := by
    funext q χ
    rw [hyperbolaBlock_eq_triangle X D E hD]
    rfl
  rw [he]
  exact h
theorem hyperbolaBlock_extend {q : ℕ} (X E : ℕ) (hE : X+1 ≤ E)
    (a b : ℕ→ℂ) (hb : b 0=0) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ := by
  unfold hyperbolaBlock
  apply 𝔰                
  · intro m hm
    exact 𝓰.mpr              ⟨(𝓰.mp              hm).1,
      ((𝓰.mp              hm).2).trans_le hE⟩
  · intro m hm hm'
    have hx : X < m := by
      have h:=𝓰.mp              hm
      have hh : ¬(1 ≤ m ∧ m < X+1) := by simpa only [𝓰             ] using hm'
      omega
    simp [Nat.div_eq_of_lt hx,hb]
theorem arithmeticCharacterSum_convolution_dyadic {q : ℕ} (X k : ℕ)
    (hk : X+1 ≤ 2^k) (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ j∈𝒰            k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution]
  have he : (∑ m∈𝒪          1 X,(f m:ℂ)*χ (m:ZMod q)*
      ∑ n∈𝒪          1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
      hyperbolaBlock X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
    unfold hyperbolaBlock
    rw [show 𝔭          1 (X+1)=𝒪          1 X by ext m; simp]
    apply 𝒦                rfl
    intro m _
    rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
  exact sum_Ico_one_pow_two _ k
theorem vaughan_typeII_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞                         -arithmeticCutoff V 𝒞                         )*
        vaughanSecondCoefficient U) χ=
      ∑ j∈𝒰            k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒞                          m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution_dyadic X k hk]
  have hf : (fun m=>(((𝒞                         -
        arithmeticCutoff V 𝒞                         ):ArithmeticFunction ℝ) m:ℂ))=
      (fun m=>if V < m then (𝒞                          m:ℂ) else 0) := by
    funext m
    change (((𝒞                          m:ℝ)-
      (if m ≤ V then (𝒞                          m:ℝ) else 0):ℝ):ℂ)=_
    by_cases hm:m ≤ V
    · simp [hm,not_lt_of_ge hm]
    · simp [hm,lt_of_not_ge hm]
  rw [hf]
end LargePrimeGaps
end OAI
-- DyadicMeans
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
theorem primitiveCharacterMean_sum {ι : Type*} (Q : ℕ) (s : Finset ι)
    (f : ι→(q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>∑ i∈s,f i q χ)=
      ∑ i∈s,primitiveCharacterMean Q (f i) := by
  induction s using ı                     with
  | empty => simp [primitiveCharacterMean]
  | cons a s ha ih =>
    simp only [ħ              ,primitiveCharacterMean_add,ih]
theorem vaughan_hyperbolaBlock_zero_left {q : ℕ} (X U V D E : ℕ)
    (hE : E ≤ V+1) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞                          m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝔂                 
  intro m hm
  have h:=𝓰.mp              hm
  have hn:¬V < m:=by omega
  simp [hn]
theorem vaughan_hyperbolaBlock_zero_right {q : ℕ} (X U V D E : ℕ)
    (hD : 0 < D) (hU : X/D ≤ U) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞                          m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝔂                 
  intro m hm
  have hmD: D ≤ m:=(𝓰.mp              hm).1
  have hnU:X/m ≤ U:=(𝕭                   hmD hD).trans hU
  have hz:(∑ n∈𝒰            (X/m+1),(vaughanSecondCoefficient U n:ℂ)*χ (n:ZMod q))=0 := by
    apply 𝔂                 
    intro n hn
    have hnle:n ≤ U:=by have h:=𝓔.mp                hn; omega
    simp [vaughanSecondCoefficient_zero_of_le hnle]
  rw [hz,mul_zero]
theorem vaughan_typeII_active_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞                         -arithmeticCutoff V 𝒞                         )*
        vaughanSecondCoefficient U) χ=
      ∑ j∈(𝒰            k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        hyperbolaBlock X (2^j) (2^(j+1))
          (fun m=>if V < m then (𝒞                          m:ℂ) else 0)
          (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [vaughan_typeII_dyadic X U V k hk]
  symm
  apply 𝔰                 (𝔨                    _ _)
  intro j hj hj'
  have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j) := by
    simpa only [𝒹                ,hj,true_and] using hj'
  by_cases hl:V+1 < 2^(j+1)
  · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
      (pow_pos (by omega) _) (by omega) χ
  · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
theorem vaughan_typeII_active_mean (Q X U V k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞                         -arithmeticCutoff V 𝒞                         )*
        vaughanSecondCoefficient U) χ‖) ≤
      ∑ j∈(𝒰            k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        ((k:ℝ)+1)*sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          𝒥         ((2^(j+1):ℕ):ℝ)*
            (𝒥         ((X/2^j+1:ℕ):ℝ)*𝒢        ((X/2^j+1:ℕ):ℝ)) := by
  have h:=primitiveCharacterMean_mono (Q:=Q)
    (f:=fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞                         -arithmeticCutoff V 𝒞                         )*
        vaughanSecondCoefficient U) χ‖)
    (g:=fun _ χ=>∑ j∈(𝒰            k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
      ‖hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒞                          m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) (fun _ χ=>by
          rw [vaughan_typeII_active_dyadic X U V k hk]
          exact norm_sum_le _ _)
  rw [primitiveCharacterMean_sum] at h
  apply h.trans
  apply 𝒬                
  intro j _
  exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
    (pow_pos (by omega) _) ((𝔐                    (𝔃               _ _) 1).trans hk)
theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    𝒥         (a+b) ≤ 𝒥         a+𝒥         b := by
  apply (sq_le_sq₀ (𝒾                _) (add_nonneg (𝒾                _) (𝒾                _))).mp
  rw [𝓌            (add_nonneg ha hb)]
  nlinarith [𝓌            ha,𝓌            hb,𝒾                a,𝒾                b]
theorem sqrt_bilinear_expansion {m n z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (𝒥         (m+z)*𝒥         (n+z))*𝒥         m*𝒥         n ≤
      m*n+𝒥         z*(m*𝒥         n+n*𝒥         m)+z*𝒥         m*𝒥         n := by
  have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
    (𝒾                _) (by positivity : 0 ≤ 𝒥         m+𝒥         z)
  calc
    _ ≤ ((𝒥         m+𝒥         z)*(𝒥         n+𝒥         z))*𝒥         m*𝒥         n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (𝒾                _)) (𝒾                _)
    _ = (𝒥         m)^2*(𝒥         n)^2+
        𝒥         z*((𝒥         m)^2*𝒥         n+(𝒥         n)^2*𝒥         m)+
        (𝒥         z)^2*𝒥         m*𝒥         n := by ring
    _ = _ := by rw [𝓌            hm,𝓌            hn,𝓌            hz]
theorem sqrt_product_le_twice {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hab : a*b ≤ 4*x) :
    𝒥         a*𝒥         b ≤ 2*𝒥         x := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,𝓌            ha,𝓌            hb,𝓌            hx]
  norm_num
  exact hab
theorem sqrt_bilinear_hyperbolic_bound {m n x t z : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : 0 < t) (hz : 0 ≤ z)
    (hmn : m*n ≤ 4*x) (hmt : m*t ≤ 4*x) (hnt : n*t ≤ 4*x) :
    (𝒥         (m+z)*𝒥         (n+z))*𝒥         m*𝒥         n ≤
      4*x+𝒥         z*(8*x/𝒥         t)+z*(2*𝒥         x) := by
  have hmn' := sqrt_product_le_twice hm hn hx hmn
  have hmt' := sqrt_product_le_twice hm ht.le hx hmt
  have hnt' := sqrt_product_le_twice hn ht.le hx hnt
  have hcross : (m*𝒥         n+n*𝒥         m)*𝒥         t ≤ 8*x := by
    calc
      _ = (𝒥         m*𝒥         n)*
          (𝒥         m*𝒥         t+𝒥         n*𝒥         t) := by
        calc
          _ = ((𝒥         m)^2*𝒥         n+(𝒥         n)^2*𝒥         m)*𝒥         t := by
            rw [𝓌            hm,𝓌            hn]
          _ = _ := by ring
      _ ≤ (2*𝒥         x)*(4*𝒥         x) :=
        mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith [𝓌            hx]
  have hc : m*𝒥         n+n*𝒥         m ≤ 8*x/𝒥         t :=
    (le_div_iff₀ (𝖈.mpr             ht)).mpr hcross
  apply (sqrt_bilinear_expansion hm hn hz).trans
  simpa only [mul_assoc] using
    (add_le_add (add_le_add hmn (mul_le_mul_of_nonneg_left hc (𝒾                _)))
      (mul_le_mul_of_nonneg_left hmn' hz))
theorem vaughan_active_dimensions (X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
    (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X := by
  have hD : 0 < 2^j := pow_pos (by omega) _
  have hprod : (T+1)*2^j ≤ X := (𝔩                     hD).mp (by omega)
  have hX : 2^j ≤ X := by nlinarith
  have hdiv := Nat.div_mul_le_self X (2^j)
  have hpow : 2^(j+1)=2*2^j := by rw [pow_succ]; omega
  have harea : (2^(j+1))*(X/2^j+1) ≤ 4*X := by rw [hpow]; nlinarith
  refine ⟨harea,?_,?_⟩
  · rw [hpow]
    nlinarith
  · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
noncomputable def vaughanBilinearBound (Q X T : ℕ) : ℝ :=
  let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
  4*(X:ℝ)+𝒥         z*(8*(X:ℝ)/𝒥         (T+1:ℕ))+z*(2*𝒥         X)
theorem harmonic_real_nonneg (n : ℕ) : 0 ≤ (harmonic n:ℝ) := by
  by_cases hn:n=0
  · simp [hn]
  · exact_mod_cast (harmonic_pos hn).le
theorem vaughanBilinearBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanBilinearBound Q X T := by
  have hh:=harmonic_real_nonneg (Q^2)
  unfold vaughanBilinearBound
  positivity
theorem vaughan_active_bilinear_bound (Q X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
      𝒥         ((2^(j+1):ℕ):ℝ)*𝒥         ((X/2^j+1:ℕ):ℝ) ≤
        vaughanBilinearBound Q X T := by
  obtain ⟨hmn,hmt,hnt⟩:=vaughan_active_dimensions X T j hleft hright
  apply sqrt_bilinear_hyperbolic_bound (𝒯               _) (𝒯               _)
    (𝒯               _) (by positivity) (mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _))
  · exact_mod_cast hmn
  · exact_mod_cast hmt
  · exact_mod_cast hnt
theorem vaughan_typeII_equal_cutoff_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞                         -arithmeticCutoff T 𝒞                         )*
        vaughanSecondCoefficient T) χ‖) ≤
      (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢        (X+1:ℕ) := by
  apply (vaughan_typeII_active_mean Q X T T k hk).trans
  let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢        (X+1:ℕ)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
      (𝔑               (by exact_mod_cast (show 1 ≤ X+1 by omega)))
  apply le_trans (b:=∑ _j∈(𝒰            k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
  · apply 𝒬                
    intro j hj
    obtain ⟨hl,hr⟩ := (𝒹.mp                 hj).2
    have hb:=vaughan_active_bilinear_bound Q X T j hl hr
    have hlog : 𝒢        ((X/2^j+1:ℕ):ℝ) ≤ 𝒢        (X+1:ℕ) :=
      log_nat_monotone (𝔐                    (𝔃               _ _) 1)
    have hlog0 : 0 ≤ 𝒢        ((X/2^j+1:ℕ):ℝ) :=
      𝔑               (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
    calc
      _ = ((k:ℝ)+1)*(sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          𝒥         ((2^(j+1):ℕ):ℝ)*𝒥         ((X/2^j+1:ℕ):ℝ))*
            𝒢        ((X/2^j+1:ℕ):ℝ) := by ring
      _ ≤ K := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hlog hlog0
        (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
  · rw [𝔙               ,nsmul_eq_mul]
    have hc : (((𝒰            k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k := by
      exact_mod_cast (𝕒                     (𝒰            k) _).trans_eq (Ĳ                 k)
    exact (mul_le_mul_of_nonneg_right hc hK).trans_eq (by dsimp [K]; ring)
theorem primitiveCharacterMean_mono_primitive {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
    primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply 𝒬                
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply 𝒬                
  intro χ hχ
  exact h q χ (𝒹.mp                 hχ).2
theorem primitiveCharacterMean_constant_le (Q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    primitiveCharacterMean Q (fun _ _=>A) ≤ (Q:ℝ)^2*A := by
  classical
  calc
    _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A := by
      apply 𝒬                
      intro q _
      let d:=q.val+1
      have hd:0 < d:=by dsimp [d]; omega
      let : NeZero d:=⟨by omega⟩
      have hphi:0 < (d.totient:ℝ):=by exact_mod_cast 𝓜.mpr               hd
      have hcard:𝕆            (DirichletCharacter ℂ d)=d.totient := by
        simpa only [𝔜                       ] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hnum:(((𝓀           : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient := by
        exact_mod_cast (𝕒                     (𝓀           : Finset (DirichletCharacter ℂ d)) _).trans_eq
          (by rw [𝕲               ,hcard])
      change (d:ℝ)/d.totient*(∑ _χ∈(𝓀           : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,A) ≤ _
      rw [𝔙               ,nsmul_eq_mul]
      calc
        _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum hA) (by positivity)
        _ = (d:ℝ)*A := by field_simp
        _ ≤ (Q:ℝ)*A := mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
    _ = _ := by simp; ring
noncomputable def vaughanShortBound (Q X T : ℕ) : ℝ :=
  let K:=𝒥         Q*(1+𝒢        Q)
  (T:ℝ)*𝒢        T+(T:ℝ)*(2*𝒢        (X+1:ℕ)*K)+
    ((T*T:ℕ)*𝒢        (T*T:ℕ))*K
theorem log_nat_nonneg (n : ℕ) : 0 ≤ 𝒢        (n:ℝ) := by
  simpa using log_nat_monotone (𝓿           n)
theorem vaughanShortBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanShortBound Q X T := by
  have hQ:=log_nat_nonneg Q
  have hT:=log_nat_nonneg T
  have hX:=log_nat_nonneg (X+1)
  have hTT:=log_nat_nonneg (T*T)
  unfold vaughanShortBound
  positivity
theorem polya_constant_le {q Q : ℕ} (hqQ : q ≤ Q) :
    𝒥         q*(harmonic q:ℝ) ≤ 𝒥         Q*(1+𝒢        Q) := by
  apply mul_le_mul (𝓢                 (by exact_mod_cast hqQ))
    ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (log_nat_monotone hqQ)))
    (harmonic_real_nonneg _) (𝒾                _)
theorem primitive_vaughan_bound_uniform {q Q : ℕ} (hq : 1 < q) (hqQ : q ≤ Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X T : ℕ) :
    ‖arithmeticCharacterSum X 𝒜                              χ‖ ≤
      vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒞                         -arithmeticCutoff T 𝒞                         )*
          vaughanSecondCoefficient T) χ‖ := by
  rw [vaughan_typeII_exact]
  apply (primitive_vaughan_bound hq hχ X T T).trans
  apply add_le_add_left
  unfold vaughanShortBound
  apply add_le_add
  · apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒯               _)
  · exact mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (𝒯               _) (log_nat_nonneg _))
theorem finite_vaughan_primitive_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
      ‖arithmeticCharacterSum X 𝒜                              χ‖ else 0) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢        (X+1:ℕ) := by
  have h:=primitiveCharacterMean_mono_primitive (Q:=Q)
    (f:=fun q χ=>if 1 < q.val+1 then ‖arithmeticCharacterSum X 𝒜                              χ‖ else 0)
    (g:=fun _ χ=>vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒞                         -arithmeticCutoff T 𝒞                         )*
          vaughanSecondCoefficient T) χ‖) (fun q χ hχ=>by
      by_cases hq:1 < q.val+1
      · rw [if_pos hq]
        exact primitive_vaughan_bound_uniform hq (by omega) hχ X T
      · rw [if_neg hq]
        exact add_nonneg (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
  rw [primitiveCharacterMean_add] at h
  exact h.trans (add_le_add (primitiveCharacterMean_constant_le _ (vaughanShortBound_nonneg _ _ _))
    (vaughan_typeII_equal_cutoff_mean Q X T k hk))
theorem primitive_ne_one {q : ℕ} (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  let : NeZero q:=⟨by omega⟩
  intro he
  have hc:=hχ
  rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
  omega
theorem primeCharacterPrefix_nat {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    primeCharacterPrefix (X:ℝ) χ=arithmeticCharacterSum X 𝒜                              χ := by
  have he : 𝒵          0 X=𝒪          1 X := by ext n; simp; omega
  simp only [primeCharacterPrefix,arithmeticCharacterSum,𝓷                ,he,mul_comm]
theorem primitiveErrorMass_eq_vonMangoldt_sum (X : ℕ) {q : ℕ} (hq : 1 < q) :
    primitiveErrorMass (X:ℝ) q=
      ∑ χ∈(𝓀           : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖arithmeticCharacterSum X 𝒜                              χ‖ := by
  apply 𝒦                rfl
  intro χ hχ
  rw [primeCharacterError,if_neg (primitive_ne_one hq (𝒹.mp                 hχ).2),
    sub_zero,primeCharacterPrefix_nat]
theorem sum_Icc_one_eq_sum_fin {A : Type*} [AddCommMonoid A] (F : ℕ→A) (Q : ℕ) :
    (∑ d∈𝒪          1 Q,F d)=∑ q:Fin Q,F (q.val+1) := by
  classical
  apply 𝕸              (fun d hd=>(⟨d-1,by have h:=𝒳.mp              hd; omega⟩:Fin Q))
  · intro d hd
    exact 𝔏               _
  · intro a ha b hb he
    have hh:=congrArg Fin.val he
    have h1:=𝒳.mp              ha
    have h2:=𝒳.mp              hb
    dsimp at hh
    omega
  · intro q _
    refine ⟨q.val+1,𝒳.mpr              ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    simp
  · intro d hd
    have h:=𝒳.mp              hd
    simp only [show d-1+1=d by omega]
theorem conductor_interval_error_le_vaughan (Q X T k R : ℕ) (hR : 1 ≤ R)
    (hk : X+1 ≤ 2^k) :
    (R:ℝ)*(∑ d∈𝒵          R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢        (X+1:ℕ) := by
  have hf : (𝒪          1 Q).filter (fun d=>R < d)=𝒵          R Q := by
    ext d
    simp only [𝒹                ,𝒳             ,𝓑             ]
    omega
  have he : (∑ d∈𝒵          R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))=
      ∑ q:Fin Q,if R < q.val+1 then primitiveErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0 := by
    rw [←hf,𝓡                ,sum_Icc_one_eq_sum_fin]
  rw [he,𝒽             ]
  apply le_trans (b:=primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
    ‖arithmeticCharacterSum X 𝒜                              χ‖ else 0))
  · apply 𝒬                
    intro q _
    by_cases hq:R < q.val+1
    · have hq1:1 < q.val+1:=by omega
      simp only [if_pos hq,if_pos hq1]
      rw [←primitiveErrorMass_eq_vonMangoldt_sum X hq1]
      have hrq:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
      calc
        _ ≤ ((q.val+1:ℕ):ℝ)*(primitiveErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq.le)
            (div_nonneg (primitiveErrorMass_nonneg _ _) (𝒯               _))
        _ = _ := by ring
    · simp only [if_neg hq,mul_zero]
      apply mul_nonneg (by positivity)
      apply 𝓐                
      intro χ _
      split_ifs <;> positivity
  · exact finite_vaughan_primitive_mean Q X T k hk
theorem vaughanShortBound_mono {Q P : ℕ} (hQP : Q ≤ P) (X T : ℕ) :
    vaughanShortBound Q X T ≤ vaughanShortBound P X T := by
  have hK : 𝒥         Q*(1+𝒢        Q) ≤ 𝒥         P*(1+𝒢        P) :=
    mul_le_mul (𝓢                 (by exact_mod_cast hQP))
      (add_le_add le_rfl (log_nat_monotone hQP))
      (by have h:=log_nat_nonneg Q; positivity) (𝒾                _)
  unfold vaughanShortBound
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒯               _)))
    (mul_le_mul_of_nonneg_left hK (mul_nonneg (𝒯               _) (log_nat_nonneg _)))
noncomputable def conductorHarmonicBound (Q : ℕ) : ℝ := 1+𝒢        (Q^2:ℕ)
theorem conductorHarmonicBound_pos (Q : ℕ) : 0 < conductorHarmonicBound Q := by
  unfold conductorHarmonicBound
  have h:=log_nat_nonneg (Q^2)
  linarith
theorem conductor_harmonic_le {q Q : ℕ} (hqQ : q ≤ Q) :
    (harmonic (q^2):ℝ) ≤ conductorHarmonicBound Q := by
  exact (harmonic_le_one_add_log _).trans
    (add_le_add le_rfl (log_nat_monotone (𝕫                   hqQ 2)))
noncomputable def highConductorBlockBound (Q X T R k : ℕ) : ℝ :=
  2*(Q:ℝ)*vaughanShortBound Q X T+
    ((k:ℝ)*((k:ℝ)+1)*𝒢        (X+1:ℕ))*
      (4*(X:ℝ)/(R:ℝ)+16*𝒥         (conductorHarmonicBound Q)*(X:ℝ)/𝒥         (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥         X)
theorem highConductorBlockBound_nonneg (Q X T R k : ℕ) :
    0 ≤ highConductorBlockBound Q X T R k := by
  have hs:=vaughanShortBound_nonneg Q X T
  have hh:=(conductorHarmonicBound_pos Q).le
  have hl:=log_nat_nonneg (X+1)
  unfold highConductorBlockBound
  positivity
theorem vaughanBilinearBound_doubling (Q X T D : ℕ) (hD : 1 ≤ D) (hQ : 2*D ≤ Q) :
    vaughanBilinearBound (2*D) X T ≤ (D:ℝ)*
      (4*(X:ℝ)/(D:ℝ)+16*𝒥         (conductorHarmonicBound Q)*(X:ℝ)/𝒥         (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥         X) := by
  let H:=conductorHarmonicBound Q
  have hH : 0 ≤ H := (conductorHarmonicBound_pos Q).le
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hQr : 2*(D:ℝ) ≤ Q := by exact_mod_cast hQ
  have hz : ((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
    mul_le_mul_of_nonneg_left (conductor_harmonic_le hQ) (sq_nonneg _)
  have hs : 𝒥         (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
      ((2*D:ℕ):ℝ)*𝒥         H := by
    apply (𝓢                 hz).trans_eq
    rw [𝕍             (sq_nonneg _),𝖎            (𝒯               _)]
  have htail : (((2*D:ℕ):ℝ)^2*H)*(2*𝒥         X) ≤
      (D:ℝ)*(4*(Q:ℝ)*H*𝒥         X) := by
    calc
      _ = (2*(D:ℝ))*(4*(D:ℝ)*H*𝒥         X) := by push_cast; ring
      _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*𝒥         X) :=
        mul_le_mul_of_nonneg_right hQr (by positivity)
      _ = _ := by ring
  unfold vaughanBilinearBound
  calc
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒥         H)*(8*(X:ℝ)/𝒥         (T+1:ℕ))+
        ((((2*D:ℕ):ℝ)^2*H)*(2*𝒥         X)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity)))
        (mul_le_mul_of_nonneg_right hz (by positivity))
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒥         H)*(8*(X:ℝ)/𝒥         (T+1:ℕ))+
        (D:ℝ)*(4*(Q:ℝ)*H*𝒥         X) := add_le_add le_rfl htail
    _ = _ := by
      change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*𝒥         H*(X:ℝ)/𝒥         (T+1:ℕ)+
        4*(Q:ℝ)*H*𝒥         X)
      push_cast
      field_simp
      ring
end LargePrimeGaps
end OAI
-- ConductorBounds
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
theorem conductor_doubling_error_le (Q X T k D : ℕ) (hD : 1 ≤ D)
    (hQ : 2*D ≤ Q) (hk : X+1 ≤ 2^k) :
    (∑ d∈𝒵          D (2*D),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      highConductorBlockBound Q X T D k := by
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hdq : ((2*D:ℕ):ℝ) ≤ Q := by exact_mod_cast hQ
  have hsq : (((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ) := by
    nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from 𝒯               _]
  have hshort : (((2*D:ℕ):ℝ)^2)*vaughanShortBound (2*D) X T ≤
      (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T) := by
    calc
      _ ≤ (((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_left (vaughanShortBound_mono hQ X T) (sq_nonneg _)
      _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_right hsq (vaughanShortBound_nonneg _ _ _)
      _ = _ := by push_cast; ring
  have hbilin:=vaughanBilinearBound_doubling Q X T D hD hQ
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒢        (X+1:ℕ) := by
    have h:=log_nat_nonneg (X+1)
    positivity
  have h:=(conductor_interval_error_le_vaughan (2*D) X T k D hD hk).trans
    (add_le_add hshort (by
      convert mul_le_mul_of_nonneg_left hbilin hC using 1
      ring))
  apply (mul_le_mul_iff_right₀ hDr).mp
  convert h using 1
  unfold highConductorBlockBound
  ring
theorem highConductorBlockBound_antitone_radius (Q X T k : ℕ) {R D : ℕ}
    (hR : 1 ≤ R) (hRD : R ≤ D) :
    highConductorBlockBound Q X T D k ≤ highConductorBlockBound Q X T R k := by
  have hdiv : 4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < R by omega))
      (by exact_mod_cast hRD)
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒢        (X+1:ℕ) := by
    have h:=log_nat_nonneg (X+1)
    positivity
  unfold highConductorBlockBound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
theorem sum_Ioc_dyadic {A : Type*} [AddCommMonoid A] (F : ℕ→A) (r n : ℕ) :
    (∑ d∈𝒵          (2^r) (2^(r+n)),F d)=
      ∑ j∈𝒰            n,∑ d∈𝒵          (2^(r+j)) (2^(r+j+1)),F d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝕐                    ,←ih]
    exact (ĩ                          F (show 2^r ≤ 2^(r+n) from
      pow_le_pow_right₀ (by omega) (by omega))
      (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
theorem high_conductor_error_le (X T k r n : ℕ) (hk : X+1 ≤ 2^k) :
    (∑ d∈𝒵          (2^r) (2^(r+n)),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k := by
  rw [sum_Ioc_dyadic]
  calc
    _ ≤ ∑ _j∈𝒰            n,highConductorBlockBound (2^(r+n)) X T (2^r) k := by
      apply 𝒬                
      intro j hj
      have hjn:=𝓔.mp                hj
      have hD : 1 ≤ 2^(r+j) := one_le_pow₀ (by omega)
      have hpow : 2^(r+j+1)=2*2^(r+j) := by rw [pow_succ]; omega
      rw [hpow]
      apply (conductor_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
      · exact highConductorBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
          (pow_le_pow_right₀ (by omega) (by omega))
      · rw [←hpow]
        exact pow_le_pow_right₀ (by omega) (by omega)
    _ = _ := by simp
theorem endpoint_errors_finite_vaughan_reduction (X T k r n : ℕ) (hk : X+1 ≤ 2^k) :
    (∑ q∈𝒪          1 (2^(r+n)),(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒪          1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒢        (2^(r+n):ℕ) := by
  have hR : 2^r ≤ 2^(r+n) := pow_le_pow_right₀ (by omega) (by omega)
  have hRpos : 1 ≤ 2^r := one_le_pow₀ (by omega)
  have he : 𝒪          1 (2^(r+n))=𝒪          1 (2^r)∪𝒵          (2^r) (2^(r+n)) := by
    ext d
    simp only [𝒳             ,𝕰               ,𝓑             ]
    omega
  have hd : Disjoint (𝒪          1 (2^r)) (𝒵          (2^r) (2^(r+n))) := by
    apply 𝕙.mpr                   
    intro d h1 h2
    have h1':=𝒳.mp              h1
    have h2':=𝓑.mp              h2
    omega
  have h:=endpointErrors_le_primitive_weighted_sum (X:ℝ) (2^(r+n))
  simp only [𝓷                ] at h
  apply h.trans
  rw [he,𝕯                hd]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (high_conductor_error_le X T k r n hk)) (sq_nonneg _)) le_rfl
theorem endpoint_errors_finite_vaughan_reduction_of_le (X T k r n Q : ℕ)
    (hk : X+1 ≤ 2^k) (hQ : Q ≤ 2^(r+n)) :
    (∑ q∈𝒪          1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒪          1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒢        (2^(r+n):ℕ) := by
  apply le_trans ?_ (endpoint_errors_finite_vaughan_reduction X T k r n hk)
  apply 𝒶                                    
  · intro q hq
    have h:=𝒳.mp              hq
    exact 𝒳.mpr              ⟨h.1,h.2.trans hQ⟩
  · intro q _ _
    exact ĝ                 _
theorem endpointError_le_floor (x : ℝ) (q : ℕ) :
    (endpointError x q:ℝ) ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+
      |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
  have hb : 0 ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
    positivity
  change (endpointError x q:ℝ) ≤
    ((⟨(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
  apply 𝔈.mpr                
  apply 𝖅            
  intro c hc
  split_ifs with hcop
  · apply 𝔈.mp                
    change |residuePrefix 𝒜                              ⌊x⌋₊ q c-x/q.totient| ≤ _
    calc
      _ ≤ |residuePrefix 𝒜                              ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
          |(⌊x⌋₊:ℝ)/q.totient-x/q.totient| := abs_sub_le _ _ _
      _ ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
        apply add_le_add (endpointClassError_le ⌊x⌋₊ (𝓔.mp                hc) hcop)
        rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from 𝒯               _),abs_sub_comm]
  · exact bot_le
theorem sum_endpointError_le_floor (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒪          1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒪          1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+
        |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2 := by
  apply (𝒬                 (fun q _ => endpointError_le_floor x q)).trans
  rw [𝓊                     ]
  apply add_le_add le_rfl
  calc
    _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈𝒪          1 Q,(1:ℝ)/(q.totient:ℝ)) := by
      rw [𝒽             ]
      apply 𝒦                rfl
      intro q _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q) (abs_nonneg _)
theorem sum_endpointError_le_floor_add_harmonic {x : ℝ} (hx : 0 ≤ x) (Q : ℕ) :
    (∑ q∈𝒪          1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒪          1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2 := by
  apply (sum_endpointError_le_floor x Q).trans
  apply add_le_add le_rfl
  have h1 : 0 ≤ x-(⌊x⌋₊:ℝ) := sub_nonneg.mpr (𝓩            hx)
  have h2 : |x-(⌊x⌋₊:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg h1]
    have h:=𝓋                    x
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢        x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(𝒢        x)^(-A)
theorem primitiveErrorMass_div_le {x M : ℝ} (hM : 0 ≤ M) {d : ℕ} (hd : 0 < d)
    (h : ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    primitiveErrorMass x d/(d.totient:ℝ) ≤ M := by
  classical
  let : NeZero d := ⟨by omega⟩
  have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast 𝓜.mpr               hd
  have hcard : 𝕆            (DirichletCharacter ℂ d) = d.totient := by
    simpa only [𝔜                       ] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  apply (div_le_iff₀ hphi).mpr
  calc
    _ ≤ ∑ _χ ∈ (𝓀           : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive, M := by
      exact 𝒬                 (fun χ hχ => h χ (𝒹.mp                 hχ).2)
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, M :=
      𝒶                                     (𝔨                    _ _) (fun _ _ _ => hM)
    _ = _ := by simp [hcard, mul_comm]
theorem small_conductor_mass_le {x M : ℝ} (hM : 0 ≤ M) (R : ℕ)
    (h : ∀ d : ℕ, 0 < d → d ≤ R → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    (∑ d ∈ 𝒪          1 R, primitiveErrorMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M := by
  calc
    _ ≤ ∑ _d ∈ 𝒪          1 R, M := by
      apply 𝒬                
      intro d hd
      obtain ⟨hd0, hdR⟩ := 𝒳.mp              hd
      exact primitiveErrorMass_div_le hM (by omega) (h d (by omega) hdR)
    _ = _ := by simp
noncomputable def dyadicExponent (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊+1
theorem dyadicExponent_mono : Monotone dyadicExponent := by
  intro x y hxy
  exact 𝔐                    (𝕴                  (𝕄              hxy)) 1
theorem dyadicUpper_bounds {x : ℝ} (hx : 1 ≤ x) :
    x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (𝓋                    x).trans_le
    exact_mod_cast hlo
  · unfold dyadicExponent
    rw [pow_succ]
    push_cast
    have hh : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
      (by exact_mod_cast hup : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (𝓩            (by linarith))
    push_cast at hh
    nlinarith
theorem log_add_one_le_twice {X : ℕ} (hX : 2 ≤ X) :
    𝒢        (X+1:ℕ) ≤ 2*𝒢        (X:ℝ) := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ 𝒢        ((X:ℝ)^2) := 𝓦               (by positivity) (by push_cast; nlinarith)
    _ = _ := by rw [𝔥           ]; ring
theorem vaughanBinaryExponent_bounds {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ 𝒢        (X:ℝ)) :
    X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
      (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*𝒢        (X:ℝ) := by
  constructor
  · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega : 1 ≤ X+1))).1.le
  · rw [dyadicExponent, 𝓷                ]
    push_cast
    have hn := ō                   (X+1) 2
    have hl2 : (1:ℝ)/2 ≤ 𝒢        2 := by linarith [ő                 ]
    have hd : 𝒢        (X+1:ℕ)/𝒢        2 ≤ 4*𝒢        (X:ℝ) := by
      apply (div_le_iff₀ (𝔔            (by norm_num : (1:ℝ)<2))).mpr
      have h := log_add_one_le_twice hX
      nlinarith
    norm_num only [ŏ        , 𝖌             ] at hn
    linarith
theorem vaughanShortBound_power_le {Q X T : ℕ} (hX : 2 ≤ X)
    (hL : 1 ≤ 𝒢        (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
    vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(𝒢        (X:ℝ))^2 := by
  let x : ℝ := X
  let L : ℝ := 𝒢        x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL0 : 0 ≤ L := by dsimp [L,x]; linarith
  have htX : (T:ℝ) ≤ x := hT.trans (by
    simpa only [𝓎            ] using 𝒩                                hx1
      (by norm_num : (1/16:ℝ) ≤ 1))
  have htL : 𝒢        (T:ℝ) ≤ L := log_nat_monotone (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
  have hqL : 𝒢        (Q:ℝ) ≤ L := log_nat_monotone hQX
  have hxxL : 𝒢        (X+1:ℕ) ≤ 2*L := log_add_one_le_twice hX
  have hqroot : 𝒥         Q ≤ 2*x^(1/4:ℝ) := by
    apply (𝓢                 hQ).trans_eq
    rw [𝕍             (by norm_num : (0:ℝ) ≤ 4), 𝓣                ,
      𝓣                , ←𝕎             hx.le]
    norm_num
  have hK : 𝒥         Q*(1+𝒢        Q) ≤ 4*x^(1/4:ℝ)*L := by
    calc
      _ ≤ (2*x^(1/4:ℝ))*(2*L) := mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
        (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
      _ = _ := by ring
  have ht2 : ((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ) := by
    calc
      _ = (T:ℝ)^2 := by push_cast; ring
      _ ≤ (x^(1/16:ℝ))^2 := pow_le_pow_left₀ (𝒯               T) hT 2
      _ = _ := by rw [←𝔉                ,←𝕎             hx.le]; norm_num
  have httL : 𝒢        (T*T:ℕ) ≤ 2*L := by
    calc
      _ = 2*𝒢        (T:ℝ) := by rw [𝔸           , ←pow_two,𝔥           ]; norm_num
      _ ≤ _ := by linarith
  have he1 : x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
    𝒩                                hx1 (by norm_num)
  have he2 : x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
    𝒩                                hx1 (by norm_num)
  have h1 : (T:ℝ)*𝒢        T ≤ x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(3/8:ℝ)*L := mul_le_mul (hT.trans he1) htL (log_nat_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [L,x] at *; nlinarith) (by positivity)
  have h2 : (T:ℝ)*(2*𝒢        (X+1:ℕ)*(𝒥         Q*(1+𝒢        Q))) ≤
      16*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)) := by gcongr
      _ = 16*x^(5/16:ℝ)*L^2 := by
        rw [show (5/16:ℝ)=1/16+1/4 by norm_num,𝒷             hx]; ring
      _ ≤ _ := by gcongr
  have h3 : (((T*T:ℕ):ℝ)*𝒢        (T*T:ℕ))*(𝒥         Q*(1+𝒢        Q)) ≤
      8*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L) := by gcongr
      _ = _ := by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,𝒷             hx]; ring
  unfold vaughanShortBound
  dsimp only
  change _ ≤ 32*x^(3/8:ℝ)*L^2
  nlinarith [mul_nonneg (𝒿                hx.le (3/8:ℝ)) (sq_nonneg L)]
theorem conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒢        (X:ℝ)) :
    conductorHarmonicBound Q ≤ 3*𝒢        (X:ℝ) := by
  unfold conductorHarmonicBound
  rw [𝕚           ,𝔥           ]
  have h := log_nat_monotone hQ
  norm_num only [𝖌             ]
  linarith
theorem sqrt_conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒢        (X:ℝ)) :
    𝒥         (conductorHarmonicBound Q) ≤ 2*𝒢        (X:ℝ) := by
  apply (𝓢                 (conductorHarmonicBound_le hQ hL)).trans
  apply (𝔳                 (by linarith)).mpr
  nlinarith
theorem rpow_absorption {x L a b c : ℝ} (hx : 0 < x) (hL : 0 < L)
    (h : L^a ≤ x^b) : x^(1-b)*L^c ≤ x*L^(c-a) := by
  calc
    _ = (x^(1-b)*L^(c-a))*L^a := by
      rw [mul_assoc,←𝒷             hL,sub_add_cancel]
    _ ≤ (x^(1-b)*L^(c-a))*x^b :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_right_comm,←𝒷             hx,sub_add_cancel,𝓎            ]
theorem rpow_absorption_of_exponents {x L a b a' b' c : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ L) (h : L^a ≤ x^b) (ha : a' ≤ a) (hb : b ≤ b') :
    x^(1-b')*L^c ≤ x*L^(c-a') :=
  rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
    ((𝒩                                hL ha).trans
      (h.trans (𝒩                                hx hb)))
theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (𝒢        x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [𝒱               , abs_of_nonneg (𝒿                (𝔑               hx) _),
    abs_of_nonneg (𝒿                (by linarith : 0≤x) _),one_mul] using h
theorem highConductorBlockBound_log_le {Q X T R k : ℕ} {A : ℝ}
    (hA : 0 < A) (hX : 2 ≤ X) (hL : 1 ≤ 𝒢        (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒢        (X:ℝ))^(-A-10))
    (hR : (𝒢        (X:ℝ))^(A+10) ≤ (R:ℝ))
    (hk : (k:ℝ) ≤ 6*𝒢        (X:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
    (hTroot : (X:ℝ)^(1/32:ℝ) ≤ 𝒥         (T+1:ℕ))
    (hpower : (𝒢        (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    highConductorBlockBound Q X T R k ≤
      8000*(X:ℝ)*(𝒢        (X:ℝ))^(-A-3) := by
  let x : ℝ := X
  let L : ℝ := 𝒢        x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝕂             ] using 𝒩                                hL1
      (show -A-10 ≤ 0 by linarith)
  have hQweak : (Q:ℝ) ≤ 4*x^(1/2:ℝ) := by
    apply hQ.trans
    exact (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq (mul_one _)
  have hsnonneg := vaughanShortBound_nonneg Q X T
  have hHnonneg := (conductorHarmonicBound_pos Q).le
  have hshort := vaughanShortBound_power_le hX hL hQX hQweak hT
  have hshortAbs : x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3) := by
    convert rpow_absorption_of_exponents (c:=2) hx1 hL1 hpower
      (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hshortTotal : 2*(Q:ℝ)*vaughanShortBound Q X T ≤ 256*x*L^(-A-3) := by
    calc
      _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2) := by gcongr
      _ = 256*(x^(7/8:ℝ)*L^2) := by
        rw [show (7/8:ℝ)=1/2+3/8 by norm_num, 𝒷             hx]; ring
      _ ≤ _ := by nlinarith [hshortAbs]
  have hcoef : (k:ℝ)*((k:ℝ)+1)*𝒢        (X+1:ℕ) ≤ 84*L^3 := by
    calc
      _ ≤ (6*L)*(7*L)*(2*L) := by
        gcongr
        · dsimp [L,x] at *; linarith
        · exact log_add_one_le_twice hX
      _ = _ := by ring
  have hRpos : 0 < (R:ℝ) := (𝓉                    hL0 _).trans_le hR
  have hb1 : 4*x/(R:ℝ) ≤ 4*x*L^(-A-6) := by
    calc
      _ ≤ 4*x/L^(A+10) := div_le_div_of_nonneg_left (by positivity)
        (𝓉                    hL0 _) hR
      _ = 4*x*L^(-A-10) := by
        rw [show -A-10=-(A+10) by ring,𝓅             hL0.le,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩                                hL1 (by linarith)) (by positivity)
  have habs2 : x^(31/32:ℝ)*L ≤ x*L^(-A-6) := by
    convert rpow_absorption_of_exponents (c:=1) hx1 hL1 hpower
      (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hb2 : 16*𝒥         (conductorHarmonicBound Q)*x/𝒥         (T+1:ℕ) ≤
      32*x*L^(-A-6) := by
    calc
      _ ≤ 16*(2*L)*x/x^(1/32:ℝ) := by
        apply div_le_div₀ (by positivity) ?_ (𝓉                    hx _) hTroot
        gcongr
        exact sqrt_conductorHarmonicBound_le hQX hL
      _ = 32*(x^(31/32:ℝ)*L) := by
        rw [show (31/32:ℝ)=1-1/32 by norm_num,𝖊             hx,𝓎            ]
        ring
      _ ≤ _ := by nlinarith [habs2]
  have hb3 : 4*(Q:ℝ)*conductorHarmonicBound Q*𝒥         X ≤ 48*x*L^(-A-6) := by
    calc
      _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ) := by
        rw [𝓣                ]
        gcongr
        exact conductorHarmonicBound_le hQX hL
      _ = 48*x*L^(-A-9) := by
        rw [show -A-9=(-A-10)+1 by ring,𝒷             hL0,𝓎            ]
        have hh : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by rw [←𝒷             hx]; norm_num
        calc
          _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L) := by ring
          _ = _ := by rw [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩                                hL1 (by linarith)) (by positivity)
  have hbracket := add_le_add (add_le_add hb1 hb2) hb3
  have hlarge : ((k:ℝ)*((k:ℝ)+1)*𝒢        (X+1:ℕ))*
      (4*x/(R:ℝ)+16*𝒥         (conductorHarmonicBound Q)*x/𝒥         (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥         X) ≤ 7056*x*L^(-A-3) := by
    calc
      _ ≤ (84*L^3)*(84*x*L^(-A-6)) := by
        apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
      _ = _ := by
        rw [show -A-3=(-A-6)+3 by ring,𝒷             hL0]
        norm_num
        ring
  unfold highConductorBlockBound
  change _ ≤ 8000*x*L^(-A-3)
  nlinarith [mul_pos hx (𝓉                    hL0 (-A-3))]
end LargePrimeGaps
end OAI
-- LogParameters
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
theorem exists_vaughan_log_parameters {A : ℝ} (hA : 0 < A) {X : ℕ}
    (hX : 16 ≤ X) (hL : 2 ≤ 𝒢        (X:ℝ))
    (hpower : (𝒢        (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    ∃ T k r n : ℕ,
      X+1 ≤ 2^k ∧
      2*(X:ℝ)^(1/2:ℝ)*(𝒢        (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
      2^(r+n) ≤ X ∧
      ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒢        (X:ℝ))^(-A-10) ∧
      (𝒢        (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
      ((2^r:ℕ):ℝ) ≤ 2*(𝒢        (X:ℝ))^(A+10) ∧
      (n:ℝ) ≤ 6*𝒢        (X:ℝ) ∧
      (k:ℝ) ≤ 6*𝒢        (X:ℝ) ∧
      (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
      (X:ℝ)^(1/32:ℝ) ≤ 𝒥         (T+1:ℕ) := by
  let x : ℝ := X
  let L : ℝ := 𝒢        x
  let B : ℝ := A+10
  let y : ℝ := 2*x^(1/2:ℝ)*L^(-B)
  let T : ℕ := ⌊x^(1/16:ℝ)⌋₊
  let k : ℕ := dyadicExponent (X+1:ℕ)
  let r : ℕ := dyadicExponent (L^B)
  let m : ℕ := dyadicExponent y
  have hx16 : (16:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := by linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hLB : 1 ≤ L^B := 𝓍                hL1 hB.le
  have hneg : L^(-B) ≤ 1 := by
    simpa only [𝕂             ] using 𝒩                                hL1 (neg_nonpos.mpr hB.le)
  have hLL : L^B*L^B ≤ x^(1/2:ℝ) := by
    calc
      _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ) := mul_le_mul hpower hpower (by positivity) (by positivity)
      _ = x^(1/16:ℝ) := by rw [←𝒷             hx]; norm_num
      _ ≤ _ := 𝒩                                hx1 (by norm_num)
  have heB : -B = -A-10 := by dsimp [B]; ring
  have hyeq : y = 2*(X:ℝ)^(1/2:ℝ)*(𝒢        (X:ℝ))^(-A-10) := by
    simp only [y,heB,L,x]
  have hLy : L^B ≤ y := by
    have he : L^B*L^(-B)=1 := by rw [←𝒷             hL0]; simp
    calc
      _ = (L^B*L^B)*L^(-B) := by rw [mul_assoc,he,mul_one]
      _ ≤ x^(1/2:ℝ)*L^(-B) := mul_le_mul_of_nonneg_right hLL (by positivity)
      _ ≤ y := by dsimp [y]; nlinarith [mul_nonneg (𝒿                hx.le (1/2:ℝ)) (𝒿                hL0.le (-B))]
  have hy1 : 1 ≤ y := hLB.trans hLy
  have hry : r ≤ m := dyadicExponent_mono hLy
  have hrbounds := dyadicUpper_bounds hLB
  have hmbounds := dyadicUpper_bounds hy1
  have hsqrt : 4*x^(1/2:ℝ) ≤ x := by
    rw [←𝓣                ]
    have hs : 𝒥         x ≤ x/4 := by
      apply (𝔳                 (by positivity)).mpr
      nlinarith
    linarith
  have hymX : 2*y ≤ x := by
    calc
      _ = 4*x^(1/2:ℝ)*L^(-B) := by dsimp [y]; ring
      _ ≤ 4*x^(1/2:ℝ) := (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq (mul_one _)
      _ ≤ _ := hsqrt
  have hmX : 2^m ≤ X := by
    have hh : ((2^m:ℕ):ℝ) ≤ (X:ℝ) := hmbounds.2.trans hymX
    exact_mod_cast hh
  have hymk : y ≤ (X+1:ℕ) := by
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x := by linarith
    push_cast
    change y ≤ x+1
    linarith
  have hmk : m ≤ k := dyadicExponent_mono hymk
  have hkbounds := vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ 𝒢        (X:ℝ) by linarith)
  have hrnm : r+(m-r)=m := 𝔹                 hry
  refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
  · rw [hrnm,←hyeq]
    exact hmbounds.1.le
  · simpa only [hrnm] using hmX
  · rw [hrnm]
    calc
      _ ≤ 2*y := hmbounds.2
      _ = _ := by rw [hyeq]; ring
  · exact hrbounds.1.le
  · exact hrbounds.2
  · exact (by exact_mod_cast (𝖗          m r).trans hmk : ((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
  · exact 𝓩            (𝒿                hx.le _)
  · have ht := (𝓋                    (x^(1/16:ℝ))).le
    have hh := 𝓢                 ht
    change 𝒥         (x^(1/16:ℝ)) ≤ 𝒥         ((T:ℝ)+1) at hh
    rw [𝓣                ,←𝕎             hx.le] at hh
    norm_num at hh
    simpa only [Nat.cast_add,𝔖           ] using hh
theorem endpoint_errors_nat_log_bound {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    {X Q : ℕ} (hX : 16 ≤ X) (hL : 2 ≤ 𝒢        (X:ℝ))
    (hpower : (𝒢        (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
    (hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(𝒢        (X:ℝ))^(-A-10))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢        (X:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (X:ℝ) χ‖ ≤ M*(X:ℝ)*(𝒢        (X:ℝ))^(-2*A-14)) :
    (∑ q∈𝒪          1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      (8*M+192024)*(X:ℝ)*(𝒢        (X:ℝ))^(-A) := by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    exists_vaughan_log_parameters hA hX hL hpower
  let P : ℕ := 2^(r+n)
  let R : ℕ := 2^r
  let x : ℝ := X
  let L : ℝ := 𝒢        x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hQP : Q ≤ P := by
    change Q ≤ 2^(r+n)
    exact_mod_cast hQ.trans hcover
  have hH : (harmonic P:ℝ) ≤ 2*L := harmonic_le_twice_log hPX hL1
  have hH2 : (harmonic P:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg P]
  have hsmallR : (∑ d∈𝒪          1 R,primitiveErrorMass x d/(d.totient:ℝ)) ≤
      (R:ℝ)*(M*x*L^(-2*A-14)) := by
    apply small_conductor_mass_le (by positivity)
    intro d hd hdR χ hχ
    apply hsmall d hd ?_ χ hχ
    calc
      (d:ℝ) ≤ R := by exact_mod_cast hdR
      _ ≤ 2*L^(A+10) := hRhi
      _ ≤ L*L^(A+10) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L^(A+11) := by rw [show A+11=1+(A+10) by ring,𝒷             hL0 1 (A+10),𝓎            ]
  have hsmallTotal : (∑ d∈𝒪          1 R,primitiveErrorMass x d/(d.totient:ℝ)) *
      (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A) := by
    calc
      _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2) := by
        apply mul_le_mul (hsmallR.trans (mul_le_mul_of_nonneg_right hRhi (by positivity))) hH2
          (sq_nonneg _) (by positivity)
      _ = 8*M*x*L^(-A-2) := by
        conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
          𝒷             hL0,𝒷             hL0,𝖉            ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩                                hL1 (by linarith)) (by positivity)
  have hhi := highConductorBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  have hhighTotal : ((n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2 ≤
      192000*x*L^(-A) := by
    calc
      _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2) := by
        apply mul_le_mul (mul_le_mul hn hhi (highConductorBlockBound_nonneg _ _ _ _ _) (by positivity))
          hH2 (sq_nonneg _) (by positivity)
      _ = _ := by
        conv_rhs => rw [show -A=(-A-3)+1+2 by ring,𝒷             hL0,𝒷             hL0,
          𝓎            ,𝖉            ]
        ring
  have hlog2 : (Nat.log 2 X:ℝ) ≤ 6*L := by
    have hmono : Nat.log 2 X ≤ dyadicExponent (X+1:ℕ) := by
      unfold dyadicExponent
      rw [𝓷                ]
      exact (𝕴                  (𝕤           X)).trans (𝕤           _)
    exact (by exact_mod_cast hmono : (Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
      (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) hL1).2
  have hlogP : 𝒢        (P:ℝ) ≤ L := log_nat_monotone hPX
  have hcost : (P:ℝ)*(Nat.log 2 X:ℝ)*𝒢        P ≤ 24*x*L^(-A) := by
    calc
      _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L := by
        gcongr
      _ = 24*x^(1/2:ℝ)*L^(-A-8) := by
        rw [show -A-8=(-A-10)+1+1 by ring,𝒷             hL0,𝒷             hL0,𝓎            ]
        ring
      _ ≤ _ := by
        have hsx : x^(1/2:ℝ) ≤ x := by
          simpa only [𝓎            ] using (𝒩                                hx1
            (by norm_num : (1/2:ℝ) ≤ 1))
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsx (by norm_num : (0:ℝ) ≤ 24))
          (𝒩                                hL1 (by linarith)) (by positivity) (by positivity)
  have hfinite := endpoint_errors_finite_vaughan_reduction_of_le X T k r n Q hk hQP
  apply hfinite.trans
  change ((∑ d∈𝒪          1 R,primitiveErrorMass x d/(d.totient:ℝ))+
    (n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2+
      (P:ℝ)*(Nat.log 2 X:ℝ)*𝒢        P ≤ (8*M+192024)*x*L^(-A)
  rw [add_mul]
  nlinarith [hsmallTotal,hhighTotal,hcost]
theorem endpoint_errors_real_log_bound {A M x : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hX : 16 ≤ ⌊x⌋₊) (hL : 2 ≤ 𝒢        (⌊x⌋₊:ℝ))
    (hpower : (𝒢        (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢        (⌊x⌋₊:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(𝒢        (⌊x⌋₊:ℝ))^(-2*A-14)) :
    (∑ q∈𝒪          1 ⌊x^(1/2:ℝ)*(𝒢        x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
      ((8*M+192028)*(2:ℝ)^A)*x*(𝒢        x)^(-A) := by
  let X : ℕ := ⌊x⌋₊
  let Q : ℕ := ⌊x^(1/2:ℝ)*(𝒢        x)^(-(A+10))⌋₊
  let L : ℝ := 𝒢        (X:ℝ)
  have hX16 : (16:ℝ) ≤ X := by
    change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
    exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hfloor : (X:ℝ) ≤ x := 𝓩            hx
  have hceil : x < (X:ℝ)+1 := 𝓋                    x
  have hL1 : 1 ≤ L := by dsimp [L,X]; linarith
  have hL0 : 0 < L := by linarith
  have hloglo : L ≤ 𝒢        x := 𝓦               hX0 hfloor
  have hlogx0 : 0 < 𝒢        x := hL0.trans_le hloglo
  have hloghi : 𝒢        x ≤ 2*L :=
    calc
      _ ≤ 𝒢        (X+1:ℕ) := 𝓦               (hX0.trans_le hfloor) (by push_cast; linarith)
      _ ≤ _ := log_add_one_le_twice (by omega)
  have hroot : x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
    rw [←𝓣                ,←𝓣                ]
    calc
      _ ≤ 𝒥         (4*(X:ℝ)) := 𝓢                 (by linarith)
      _ = _ := by rw [𝕍             (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) := by
    calc
      _ ≤ x^(1/2:ℝ)*(𝒢        x)^(-(A+10)) := 𝓩            (by positivity)
      _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)) := mul_le_mul hroot
        (𝓨                           hL0 hloglo (by linarith)) (by positivity) (by positivity)
      _ = _ := by congr 1; congr 1; ring
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝕂             ] using 𝒩                                hL1
      (show -A-10 ≤ 0 by linarith)
  have hQX : Q ≤ X := by
    have hrootsmall : 2*(X:ℝ)^(1/2:ℝ) ≤ X := by
      rw [←𝓣                ]
      have hs : 𝒥         (X:ℝ) ≤ (X:ℝ)/2 := by
        apply (𝔳                 (by positivity)).mpr
        nlinarith
      linarith
    have hh₁ : 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hneg
        (by positivity : 0 ≤ 2*(X:ℝ)^(1/2:ℝ))
    have hh : (Q:ℝ) ≤ X := hQ.trans (hh₁.trans hrootsmall)
    exact_mod_cast hh
  have hnat := endpoint_errors_nat_log_bound hA hM hX hL hpower hQ hsmall
  have hH : (harmonic Q:ℝ) ≤ 2*L := harmonic_le_twice_log hQX hL1
  have habs : L^2 ≤ (X:ℝ)*L^(-A) := by
    convert rpow_absorption_of_exponents (c:=2) hX1 hL1 hpower
      (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  have htotal : (∑ q∈𝒪          1 Q,(endpointError x q:ℝ)) ≤
      (8*M+192028)*(X:ℝ)*L^(-A) := by
    have hh := sum_endpointError_le_floor_add_harmonic hx Q
    have hH2 : (harmonic Q:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg Q]
    nlinarith [hnat,hh,habs,hH2]
  have hlogscale : L^(-A) ≤ (2:ℝ)^A*(𝒢        x)^(-A) := by
    calc
      _ ≤ (𝒢        x/2)^(-A) := 𝓨                           (by linarith)
        (by linarith) (by linarith)
      _ = _ := by
        rw [Ś             (by linarith : 0 ≤ 𝒢        x) (by norm_num : (0:ℝ) ≤ 2),
          𝓅             (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
        ring
  apply htotal.trans
  calc
    _ ≤ (8*M+192028)*x*((2:ℝ)^A*(𝒢        x)^(-A)) := by gcongr
    _ = _ := by ring
theorem bombieriVinogradov_of_siegelWalfisz (hs : SiegelWalfisz) : BombieriVinogradov := by
  intro A hA
  obtain ⟨M,hM,x₀,hx₀,hSW⟩ := hs (2*A+14) (A+11) (by linarith) (by linarith)
  refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have he : ∀ᶠ x : ℝ in atTop,
      (∑ q∈𝒪          1 ⌊x^(1/2:ℝ)*(𝒢        x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
        ((8*M+192028)*(2:ℝ)^A)*x*(𝒢        x)^(-A) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
      (Ň.comp                      hf).eventually_ge_atTop 2,
      hf.eventually_ge_atTop x₀,
      hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num : (0:ℝ)<1/32))]
      with x hx hX hL hxsw hp
    apply endpoint_errors_real_log_bound hA hM.le hx hX hL hp
    intro d hd hdL χ hχ
    convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
    congr 1
    congr 1
    ring
  obtain ⟨z,hz⟩ := eventually_atTop.mp he
  refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
  intro x hx
  exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
noncomputable def poleRemovedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
noncomputable def primeLogDerivativeRegular {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (poleRemovedL χ) s / poleRemovedL χ s
theorem poleRemovedL_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (poleRemovedL χ) := by
  unfold poleRemovedL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ
theorem poleRemovedL_ne_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    poleRemovedL χ s ≠ 0 := by
  unfold poleRemovedL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁, 𝓴                     hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
theorem primeLogDerivativeRegular_analyticAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : poleRemovedL χ s ≠ 0) :
    AnalyticAt ℂ (primeLogDerivativeRegular χ) s := by
  have h := (poleRemovedL_differentiable χ).analyticAt s
  exact h.deriv.neg.div h hs
theorem primeLogDerivativeRegular_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    primeLogDerivativeRegular χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒜                              n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒜                              n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ = 1
  · subst χ
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁, 𝓴                     hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) = _
    field_simp
    ring
  · simp [primeLogDerivativeRegular, poleRemovedL, hχ]
end LargePrimeGaps
end OAI
-- DirichletGrowth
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
noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))
lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, 𝒱               , abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (𝒿                (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using 𝕖                       with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := 𝔹                 (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (𝖖          (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ľ             q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply 𝒦                rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz
lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [𝕊                         , ←𝓾                                     (𝓿           N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)
noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t
lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul 𝓽.measurable                        )
noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s
lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [𝓎            , one_mul, 𝒱               ]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←𝔱                (t:ℂ)]
      rw [←𝔲                _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring
lemma sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←𝓾                                     (𝓿           N)]
  simp [hf]
lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := ċ                         hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (ę                                      _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (𝒵          1 N) : Finset ℕ) = 𝒪          1 N := by
    ext k
    simp only [𝕩                ,𝓑             ,𝒳             ]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [𝔖           , 𝓙                     , 𝓳                 ] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,ĵ              ,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [𝔖           ,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ 𝖘        1 N := by rw [𝔫              hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [𝓳                 ,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp
lemma regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←𝔱                (t:ℂ)]
    rw [←𝔲                _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [𝔫              hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [𝔫              hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←𝔱                (N:ℂ)]
    rw [←𝔲                _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [𝓙                     ] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,𝓷                ,𝓙                     ]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    ň.mpr                      (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,𝓈                                   hn0,𝔒             ]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (𝒿                hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := 𝒩                                hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←𝒷             hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (𝓥                 hn0.le hnN (by positivity))
          (𝒿                hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => 𝒿                n.cast_nonneg _))
      (𝒿                N.cast_nonneg _)
lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ 𝖘        1 N := by rw [𝔫              hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [𝓈                                   (zero_lt_one.trans ht.1),𝔒             ]
      exact 𝒩                                ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le
lemma regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←𝓙                      N, 𝓈                                   hNP,𝔒             ]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (𝒿                hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := 𝒿                hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←𝓎             (N:ℝ)]
      rw [←𝒷             hNP]
      apply 𝒩                                hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (𝒿                hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := 𝒩                                hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring
lemma regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => 𝒿                n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := 𝕀           B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := 𝕮                   (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (𝓥                 N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [𝓠             (by norm_num) (by linarith : 0 ≤ B)]; ring
def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n
lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]
lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]
lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]
lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,𝔙               ,nsmul_eq_mul,
    mul_one,𝖑           ,𝕵                 ,one_mul]
  rw [←𝓙                     ,←𝓲                 ,𝒴                ,𝒱               ]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (𝓩            ht0))]
  have := 𝓋                    t
  linarith
lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  rw [regularSeries_character_eq hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring
lemma regularSeries_deriv_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_norm_small_power hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s ≤ ε/2) : 1-ε ≤ z.re := by
    have hd := 𝓁                  (s-z)
    rw [𝓮             ,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularSeries f c) (Metric.ball s (ε/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularSeries_differentiableAt hD (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z ∈ Metric.sphere s (ε/2)) :
      ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖+2 ≤ 2*(‖s‖+2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K*((D+1)*(‖z‖+2))^(2*ε) := h f c D hf0 hf hc hD hb z hzR
      _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε) := mul_le_mul_of_nonneg_left
        (𝓥                 (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [𝓠             (by positivity) (by positivity)]; ring
  have hder := 𝔓                                                  hε2 hd hbnd
  convert hder using 1
  ring
end LargePrimeGaps
end OAI
-- TaylorBounds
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
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M)
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [𝒱               ,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (𝒱                _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := 𝒬                 (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [𝒱               ,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith
noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,𝒴                ,𝒱               ] using hz
  have hs := (ď                                   hf hmem).map 𝖟             𝔤                    
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←ā                 ,𝓯             ,𝓃                ,𝓘                ,
    mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := 𝔊                                                          n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Ĝ                      _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp
lemma signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,𝓃                ]
lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,𝓮             ]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Ċ.mp                  h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (č.mp              (ha1.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,𝓮             ,𝓃                ]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < 𝒢        Q := 𝔔            (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < 𝒢        z := 𝔔            hz
  let N : ℕ := ⌈60*𝒢        Q⌉₊
  have hNlo : 60*𝒢        Q ≤ (N:ℝ) := 𝕀           _
  have hNhi : (N:ℝ) < 60*𝒢        Q+1 := 𝕮                   (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from 𝔦.mpr                      (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : 𝒢        (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := 𝕃                          (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = 𝔟        (𝒢        (5/6:ℝ)*(N:ℝ)) := by
        rw [←𝔉                ,𝓼                    (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ 𝔟        (𝒢        Q*(-10)) := by
        apply 𝖃.mpr              
        have hN0 : (0:ℝ) ≤ N := 𝒯               N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (𝓼                    hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←𝔉                ,←𝒷             hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := 𝒩                                hQ1 (by norm_num)
        _ = Q⁻¹ := ŉ                 Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*𝒢        z ≤ ε := by
      have := 𝕃                          hz0
      linarith
    calc
      _ = 𝔟        (𝒢        z*(N:ℝ)) := by rw [←𝔉                ,𝓼                    hz0]
      _ ≤ 𝔟        (𝒢        z+(𝒢        Q)*ε) := by
        apply 𝖃.mpr              
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [ř           ,Ř            hz0,𝓼                    hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [𝓅             hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (𝓉                    hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def zetaRegular : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun _ => 1)) 1
lemma zetaRegular_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaRegular s :=
  regularSeries_differentiableAt zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (by simp))
    zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hs,LSeries_positiveCoefficients]
  rw [show (fun _ : ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1 := by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0 < s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*zetaRegular s+1) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_differentiableAt hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*zetaRegular s+1 := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,𝓴                     hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,𝓴                     hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h
lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Ō            ,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring
lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := 𝓁                  ((2:ℂ)-s)
  rw [𝓮             ,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith
lemma zetaRegular_norm_le_seventeen {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖zetaRegular s‖ ≤ 17 := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have h := regularSeries_norm_simple zero_le_one (fun _ ht => discrepancy_constant_bound ht.le) hp
  change ‖zetaRegular s‖ ≤ _ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith
lemma LFunction_norm_polynomial {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1) := by
  obtain ⟨hre,hnorm⟩ := closedBall_two_re_norm hs
  have hp : 0 < s.re := by linarith
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => discrepancy_character_bound hχ t) hp
  rw [regularSeries_character_eq hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [𝒯               (α:=ℝ) q]
noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Ė                               hs).mpr hP
  have hz : DifferentiableOn ℂ zetaRegular {s : ℂ | 0 < s.re} :=
    fun s hs => (zetaRegular_differentiableAt hs).differentiableWithinAt
  exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1) := by
  rw [regularizedZetaProduct,zetaRegular_eq hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring
lemma regularizedZetaProduct_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
    DiffContOnCl ℂ (regularizedZetaProduct P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s ∈ Metric.closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B := by
  have hsRe (s : ℂ) (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) : 0 < s.re := by
    have := (closedBall_two_re_norm hs).1
    linarith
  have hder (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖ ≤ 4*B := by
    have hsub : Metric.closedBall s (1/4:ℝ) ⊆ Metric.closedBall (2:ℂ) (7/4:ℝ) := by
      intro z hz
      have hdist := dist_triangle z s (2:ℂ)
      have hz' := Metric.mem_closedBall.mp hz
      have hs' := Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := 𝔓                                                  (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1; ring
  have hone : (1:ℂ) ∈ Metric.closedBall (2:ℂ) (3/2:ℝ) := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s ∈ Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖ ≤ 4*B := by
    by_cases hs1 : s = 1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd := (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (regularizedZetaProduct_differentiableOn hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖ := norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f := fun _ => rfl
lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g') := by
  intro k
  simp only [𝓛                           ]
  apply 𝒦                rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (𝕷                 hp).mp (𝒻.mp               
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (𝕷                 hp).mp (𝒻.mp               
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (𝒲                       : ArithmeticFunction ℂ) (p^k) = 1 := by
  simp [hp.ne_zero]
lemma primePower_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1 := by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]
lemma primePower_character {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k) = χ (p : ZMod q)^k := by
  simp [toArithmeticFunction,hp.ne_zero]
lemma arithmetic_convolution_nonneg {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n := by
  rw [𝓛                           ]
  exact 𝓐                 (fun x _ => mul_nonneg (hf x.1) (hg x.2))
noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  𝒲                       * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadraticCoefficients_multiplicative {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (biquadraticCoefficients χ ψ).IsMultiplicative := by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))
lemma biquadraticCoefficients_comm {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    biquadraticCoefficients χ ψ = biquadraticCoefficients ψ χ := by
  unfold biquadraticCoefficients
  rw [𝕻                           ]
  ring
lemma biquadratic_prime_zero {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 0) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) ψ.zetaMul := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1 := by
    intro k
    rw [primePower_character χ hp, hχ,primePower_one hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1 := by
    intro k
    rw [𝓭                            ,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (𝒲                       : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h
lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 𝒲                       := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [𝓭                            ,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (𝒲                       : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (𝒲                       : ArithmeticFunction ℂ)*𝒲                      *
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadratic_prime_neg_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (χ.zetaMul*χ.zetaMul) := by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)) := by
    intro k
    rw [primePower_character ψ hp,primePower_character χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      𝒲                       := by
    intro k
    rw [𝓭                            ,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (𝒲                       : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (𝒲                       : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*𝒲                       = χ.zetaMul*χ.zetaMul := by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,biquadraticCoefficients] using h
lemma biquadraticCoefficients_nonneg {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0 ≤ biquadraticCoefficients χ ψ n := by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0 ≤ biquadraticCoefficients χ ψ (p^k) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [biquadratic_prime_zero χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [biquadratic_prime_one χ ψ hp h1 k]
      exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_zero ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [biquadraticCoefficients_comm χ ψ,biquadratic_prime_one ψ χ hp h1 k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [biquadratic_prime_neg_one χ ψ hp hm hm' k]
        exact arithmetic_convolution_nonneg (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(biquadraticCoefficients_multiplicative χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod, Nat.support_factorization] using
      Ĭ                  (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI
-- SiegelBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quadratic_character_im {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, (f n).im=0) (hc : c.im=0) (hD : 0 ≤ D)
    (hb : ∀ t, 1<t → ‖seriesDiscrepancy f c t‖ ≤ D) {x : ℝ} (hx : 0<x) :
    (regularSeries f c x).im=0 := by
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (discrepancyTail (seriesDiscrepancy f c) 1 x).im=0 := by
    unfold discrepancyTail
    change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0 := by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←ă                   (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [𝓪             ,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,𝓪             ,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,𝓪             ,hc,he]
lemma quadratic_LFunction_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0 := by
  rw [←regularSeries_character_eq hχ hx]
  apply regularSeries_im_zero _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => discrepancy_character_bound hχ t) hx
  intro n
  simp only [positiveCoefficients]
  split_ifs <;> simp [quadratic_character_im hχ2]
lemma LSeries_character_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s := by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact Ņ                                 χ hs
lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (𝒲                       : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (𝒲                       : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,𝓧                               hz
    (LSeries_character_summable χ hs),LSeries_character_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quadratic_LFunction_re_pos_of_one_lt {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re := by
  have hp := LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [LSeries_zetaMul_eq χ hx] at hp
  have hr := (Ā.mp               hp).1
  rw [𝓯             ,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    𝔤.comp                     ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝓽                        )
  have hn : 0≤(χ.LFunction 1).re := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (quadratic_LFunction_re_pos_of_one_lt hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply 𝕏          
  · simpa using he.symm
  · simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
lemma quadratic_LFunction_re_pos_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) : 0<(χ.LFunction β).re := by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    𝔤.comp                     ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝓽                        )
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(quadratic_LFunction_re_pos_one hχ hχ2).le⟩)
  apply hz x hx
  apply 𝕏          
  · simpa using hxe
  · simpa using quadratic_LFunction_im hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def productCharacter {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r) * ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q) := by
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ĺ                  n hn)
  simp only [Ń                     ] at h
  rw [ń                 hqm] at h
  exact h
lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [𝓖                      ])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [𝓖                      ]),mul_zero]
    · rw [χ.map_nonunit (by rwa [𝓖                      ]),zero_mul]
lemma productCharacter_quadratic {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (productCharacter χ ψ)^2=1 := by
  simp [productCharacter,mul_pow,←map_pow,hχ,hψ]
lemma productCharacter_ne_one_of_levels_ne {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    productCharacter χ ψ≠1 := by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q) := by
    calc
      _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc := congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc
lemma productCharacter_toArithmeticFunction {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (productCharacter χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)) := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [𝓭                            ]
    simp [toArithmeticFunction,hn,productCharacter_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n, 0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1=((P 1).re:ℂ) := by apply 𝕏           <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [𝓃                ]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,𝓮             ,hR,
      ←𝓳                 ,←𝓲                 ,←𝔬                 ,𝓃                ]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [𝓳                 ,𝓃                ]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n := by
    apply (signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := residue_polynomial_lower (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [signedTaylorCoeff] using ha0) han hv
  convert hr using 1
  congr 2
  ring
lemma zeta_re_neg_near_one {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0 := by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←𝕓                   ,←𝓲                 ,
      𝒴                ,𝒱               ,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (𝓁                  (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,𝓮             ,←𝓳                 ,
    ←𝓲                 ,←𝔬                 ,𝓃                ] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (𝒲                       : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact 𝓂                                     
    (𝓂                                     
      (𝓂                                      (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
      (LSeries_character_summable ψ hs)) (LSeries_character_summable (productCharacter χ ψ) hs)
lemma LSeries_biquadratic_eq {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (biquadraticCoefficients χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s) := by
  have hz := LSeries_zeta_complex_summable hs
  have hχ := LSeries_character_summable χ hs
  have hψ := LSeries_character_summable ψ hs
  have hp := LSeries_character_summable (productCharacter χ ψ) hs
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction,
    𝓧                               (𝓂                                      (𝓂                                      hz hχ) hψ) hp,
    𝓧                               (𝓂                                      hz hχ) hψ,
    𝓧                               hz hχ,LSeries_zeta_complex_eq hs,
    LSeries_character_eq χ hs,LSeries_character_eq ψ hs,
    LSeries_character_eq (productCharacter χ ψ) hs]
  ring
lemma quadratic_residue_lower_of_no_root {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0 := by
    rw [𝓯             ,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (𝓁                  _)
  apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => LFunction_norm_polynomial hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => LSeries_zetaMul_eq χ hs) hv
    (by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one)
lemma biquadratic_norm_bound {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : productCharacter χ ψ≠1)
    {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(productCharacter χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2 := by
  have hq0 : (0:ℝ)≤q := 𝒯               q
  have hr0 : (0:ℝ)≤r := 𝒯               r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [𝔸           ] at hp'
  calc
    _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)) := by
      simp only [norm_mul]
      gcongr
      · exact LFunction_norm_polynomial hχ hs
      · exact LFunction_norm_polynomial hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]
lemma biquadratic_residue_lower_of_root {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : productCharacter ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖ := by
  let P := fun s => ψ.LFunction s*χ.LFunction s*(productCharacter ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s ∈ Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2 := fun s hs => biquadratic_norm_bound hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using quadratic_LFunction_im hχ hχ2 (x:=1) zero_lt_one
  have hip : ((productCharacter ψ χ).LFunction 1).im=0 := by
    simpa using quadratic_LFunction_im hp (productCharacter_quadratic hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,𝓪             ,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (𝓁                  (P 1))
  simpa only [P,norm_mul] using this
lemma quadratic_siegel_eventual {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  classical
  let β₀ : ℝ := 1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩ := hex
    have hβ1 : β<1 := lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β := hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := LFunction_norm_small_power (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ := 3*((r:ℝ)+3)
    let U : ℝ := ‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U := by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (𝓉                    hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := 𝒯               r; linarith
    have hqr : r+1≠q := by
      have hr := (le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : productCharacter ψ χ≠1 :=
      productCharacter_ne_one_of_levels_ne hψprim hχprim hχ2 hqr
    have hl := biquadratic_residue_lower_of_root hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (productCharacter ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [𝒯               (α:=ℝ) q,𝒯               (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply 𝓥                 (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [𝓠             hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := 𝓉                    hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←𝒷             hQ0]; congr 1; ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)) := by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply quadratic_residue_lower_of_no_root hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma finite_positive_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ, 0<c ∧ ∀ i∈S,c≤f i := by
  classical
  induction S using İ                   with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Į                        hi))
    refine ⟨min c (f a),lt_min hc (hf a (ĭ                      _ _)),?_⟩
    intro i hi
    rcases 𝕩.mp                 hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)
lemma LFunction_one_finite_lower (N : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N → χ≠1 → c≤‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩ := ih
    obtain ⟨d,hd,hdb⟩ := finite_positive_lower
      ((𝓀           : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (𝒹.mp                 hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)
theorem quadratic_siegel {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖ := by
  obtain ⟨c,Q₀,hc,hcb⟩ := quadratic_siegel_eventual hε hε1
  obtain ⟨d,hd,hdb⟩ := LFunction_one_finite_lower ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (𝒿                (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := 𝕀           Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Ŋ                                    (by have := 𝒯               (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
-- ZeroFreeBounds
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D := by
  induction N using 𝕖                       with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := 𝔹                 (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (𝖖          (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)
lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,𝕔                   ]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _ ≤ ∑ n∈range q,‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈range q,(1:ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp
lemma characterMean_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    characterMean χ=0 := by simp [characterMean,char_sum_range_zero hχ]
lemma discrepancy_characterMean_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) t‖≤2*q+3 := by
  let c := characterMean χ
  have hc : ‖c‖≤1 := characterMean_norm_le χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,characterMean]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c) := by
    rw [𝕊                         ,←𝓾                                     (𝓿           ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←𝓙                     ,←𝓲                 ,𝒴                ,𝒱               ,
      abs_of_nonpos (sub_nonpos.mpr (𝓩            ht0))]
    have := 𝓋                    t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,𝖑           ,
      𝕵                 ,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (q:ℝ)*2+2+1 := by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring
lemma LFunction_regularSeries_characterMean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s = regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ) s+
      characterMean χ/(s-1) := by
  rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => discrepancy_characterMean_bound χ ht.le) hs,
    sub_add_cancel,LSeries_positiveCoefficients,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε) := by
  obtain ⟨K,hK,h⟩ := regularSeries_deriv_norm_small_power hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact regularSeries_character_eq hχ hz
  rw [←he.deriv_eq]
  have hb := h _ 0 (q+1) (positiveCoefficients_zero _) (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring
noncomputable def characterRegular {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) (characterMean χ)
lemma character_line_bounds {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖characterRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1 → ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := LFunction_deriv_norm_small_power hε hε1
  let K := 1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q := 𝒯               q
  have ht : 0≤|t| := abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb := h₀ _ (characterMean χ) (2*q+3) (positiveCoefficients_zero _)
      (positiveCoefficients_norm_le (fun n => χ.norm_le_one _)) (characterMean_norm_le χ)
      (by positivity) (fun t ht => discrepancy_characterMean_bound χ ht) s (by linarith)
    change ‖characterRegular χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (𝓥                 (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓠             (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (𝓥                 (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓠             (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖ := by
  let S := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a := by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ := 1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1 := by
    have hp : (1:ℝ)≤D^7 := one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E := one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh := h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2) := by
  have h := 𝔮                                 ((1:ℂ)+δ+I*u)
  simp only [𝔄             ,𝕶             ,𝓃                ,𝓯             ,𝓹           ,
    𝓺           ,𝓘                ,mul_zero,zero_mul,sub_self,add_zero,𝓶             ,
    𝔾             ,𝓪             ,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]
lemma LFunction_norm_le_regular_add_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖characterRegular χ s‖+1/‖s-1‖ := by
  rw [LFunction_regularSeries_characterMean χ hs]
  apply (norm_add_le _ _).trans
  dsimp [characterRegular]
  apply add_le_add le_rfl
  rw [norm_div]
  exact div_le_div_of_nonneg_right (characterMean_norm_le χ) (norm_nonneg _)
lemma characterRegular_eq_nonprincipal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : characterRegular χ s=χ.LFunction s := by
  rw [characterRegular,characterMean_eq_zero hχ,regularSeries_character_eq hχ hs]
lemma nonprincipal_line_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
    simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1 ∧ |t|≤c/(2*K*P^2)
  · have hdiff := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t| := by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,ĉ             ,one_mul,
        𝒴                ,𝒱               ]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P) := by
      calc
        _ ≤ K*P*|t| := hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖ := by
      have htri := norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi' := hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := div_le_div_of_nonneg_left (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _ ≤ _ := hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖ := by
      apply three_four_one_lower (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ := by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2) := by
          simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒴                ,𝒱               ,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ := by
        have hl := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒴                ,𝒱               ,abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2 := by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t| := lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖ := by
            have h := 𝓏                      ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c := by
            apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h := hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c ≤ K*P^2+K*P^2/c := add_le_add (mul_le_mul_of_nonneg_left hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [characterRegular_eq_nonprincipal hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [mul_le_mul_of_nonneg_left hP2 hK0.le,div_pos hK0 hc])
      have hprod := χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _ ≤ _ := hLo
lemma nonprincipal_line_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖ := by
  obtain ⟨K,hK,hgrowth⟩ := character_line_bounds (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := quadratic_siegel (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c := min c₀ 1
  have hc : 0<c := lt_min hc₀ zero_lt_one
  have hc1 : c≤1 := min_le_right _ _
  let d := min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒯               (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍                hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [𝒯               (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [𝓅             hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (𝓨                           (by positivity) hq (by linarith))
          (𝒿                hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←𝓬                     hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [𝓅             hX0.le,div_eq_mul_inv] using hh
lemma character_interior_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hKP : 1≤K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ := by
    have hp := LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖ := by
      simpa using 𝓁                  ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le hδ1 hu)
    have hfrac := div_le_div_of_nonneg_left zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd := mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ := by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ := by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh := χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif := line_growth_lipschitz (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒴                ,𝒱               ,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (character_interior_lower χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma nonprincipal_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1≤σ → σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := character_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := nonprincipal_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒯               (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍                hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝓅             hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓬                     hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝓅             hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
-- PrincipalGrowth
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1-ε/2 ≤ s.re →
      ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
      ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) := by
  obtain ⟨K₀,hK₀,h₀⟩ := regularSeries_norm_small_power hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := regularSeries_deriv_norm_small_power hε hε1
  let K := 1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (positiveCoefficients_zero _) (positiveCoefficients_norm_le (by simp))
    (by simp) zero_le_one (fun t ht => discrepancy_constant_bound ht) s hs
  change ‖zetaRegular s‖ ≤ _ at hb₀
  change ‖deriv zetaRegular s‖ ≤ _ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [𝓠             (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝓉                    (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝓉                    (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) (hs1 : s≠1) :
    deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2 := by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => zetaRegular z+1/(z-1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [zetaRegular_eq hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh := (zetaRegular_differentiableAt hs).hasDerivAt.add hd
  simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2 ≤ 4*(|t|+2)) (hwn : ‖w‖+2 ≤ 4*(|t|+2)) :
    ‖f z-f w‖ ≤ D*‖z-w‖ := by
  let S := ({s : ℂ | 1 ≤ s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk 𝓶              𝖝              ) t
  have hS : Convex ℝ S := ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 1 ≤ |t| →
      (∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖characterRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
        ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)) := by
  obtain ⟨K₀,hK₀,h₀⟩ := character_line_bounds hε hε1
  obtain ⟨K₁,hK₁,h₁⟩ := zetaRegular_bounds hε hε1
  let K := K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := 𝓍                (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [𝔖           ,show (1:ℝ)+2=3 by norm_num] at hb
    rw [𝓠             (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := 𝓏                      (s-1)
      simp only [𝖜             ,𝔾             ,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := 𝓥                 (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [𝓠             (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _ ≤ K₁*(‖s‖+2)^(2*ε)+1 := add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
lemma zeta_high_line_lower_aux {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1, ∀ s : ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
      ‖characterRegular ψ s‖ ≤ K*P)
    (hd : ∀ s : ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
    (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖ := by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1 ≤ K*P := one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖ := by
    apply three_four_one_lower (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ := by
      have hn : ‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2) := by
        simpa using line_sample_norm hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒴                ,𝒱               ,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖ ≤ _
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ := by
      have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl := horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ := by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒴                ,𝒱               ,abs_of_pos hδ]
      rw [hden] at hl
      have hh := norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P := by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2) := by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          line_sample_norm hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp := LFunction_norm_le_regular_add_pole (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖ := by
        have hb := 𝓏                      ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1 := div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod := (1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ := by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring
lemma zeta_high_line_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ |t| →
      c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ := (|t|+2)^(ε/7)
  have hP : 1 ≤ P := 𝓍                (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←𝓬                     (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [𝓅             (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
      ‖characterRegular ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖ := by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2) := by
      simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := line_sample_norm hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1 ≤ s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s := by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif := horizontal_growth_lipschitz hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ := by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒴                ,𝒱               ,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P) := by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = _ := by field_simp
    have htri := norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖ := by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt := character_interior_lower (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
lemma zeta_high_strip_lower {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c ∧ ∀ σ t : ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖ := by
  obtain ⟨K,hK,hg⟩ := zeta_high_line_bounds (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := zeta_high_line_lower (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ := (|t|+2)
  let P : ℝ := X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍                hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝓅             hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓬                     hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝓅             hX0.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s : ℂ} (hs : 0 < s.re) :
    deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s := by
  have he : poleRemovedL (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*zetaRegular z+1) := by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
  have hh := (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_differentiableAt hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1-ε/4 ≤ s.re →
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε := by
  obtain ⟨K,hK,hb⟩ := zetaRegular_bounds (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [principal_deriv_eq_regular (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖ := by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring
lemma principal_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := by
  obtain ⟨c₀,hc₀,hl⟩ := zeta_high_strip_lower hε hε1
  let F := poleRemovedL (1:DirichletCharacter ℂ 1)
  let S : Set ℂ := (fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1 := by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using 𝖞                 z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S := by
    intro z hz
    exact (((poleRemovedL_differentiable 1).continuous.continuousAt).inv₀
      (poleRemovedL_ne_zero 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let D := max M 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ := (σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1 ≤ (|t|+2)^ε := 𝓍                hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Ď          hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,𝓴                     hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := 𝓏                      (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [𝓅             (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
    rw [he,norm_mul]
    calc
      _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t| ≤ 1 := le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb := (hM z hzS).trans (le_max_left M 1)
    have hn : 0 < ‖F z‖ := norm_pos_iff.mpr (poleRemovedL_ne_zero 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D ≤ ‖F z‖ := by
      apply (div_le_iff₀ hD).mpr
      have hh := (div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring
end LargePrimeGaps
end OAI
-- RieszBounds
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
noncomputable def logRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ := (-deriv f s / f s)/(s*(s+1))
lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := 𝓁                  (z-w)
  rw [𝓮             ,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg 𝓒          h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (𝓁                  w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := 𝓁                  (w+1)
    simp only [𝔄             ,𝕶             ] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [𝓏                      z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := 𝓏                      (z+1)
    simp only [𝓶             ,𝔾             ,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith
lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (logRiesz f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2 := by
  have hmem : z∈Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0 := by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖*‖w+1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖ ≤ 2*M/m := by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [logRiesz,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring
lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤  z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact 𝔊                                                          n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2 ≤ 1/4 := by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2) ≤ (c*W/P)/2 := by
    calc
      _ = (K*d)*W/P := by field_simp
      _ ≤ (c/2)*W/P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := logRiesz_iteratedDeriv_bound n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp
lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := 𝓁                  (((σ:ℂ)+I*t)-w)
  simp only [𝓮             ,𝔄             ,𝓃                ,𝓯             ,
    𝓹           ,𝓺           ,𝓘                ,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := 𝔮                                 ((σ:ℂ)+I*t)
  simp only [𝔄             ,𝓶             ,𝓃                ,𝓘                ,
    𝓯             ,𝓪             ,𝓹           ,𝓺           ,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]
lemma nonprincipal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (𝖐            n)
    linarith
  obtain ⟨c,hc,hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K := K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q:ℝ)+2)*(|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [𝒯               (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := 𝓍                hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,𝓅             hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2) ≤ 3*X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀*((q+2)*(‖w‖+2))^ε := h
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (𝓥                 (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [𝓠             (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←𝓬                     hX0.le,he]
  simp only [𝓶             ,𝓘                ,𝓪             ,𝓹           ,𝓺           ,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝓠             (by positivity) (by positivity),𝓅             (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←𝒷             (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
end LargePrimeGaps
end OAI
-- MellinSmoothing
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma hasMellin_rieszKernel {s : ℂ} (hs : 0<s.re) :
    HasMellin rieszKernel s (1/(s*(s+1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=rieszKernel := by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh
lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,𝖕          ,hx,hx1]
  · simp [rieszKernel,𝖕          ,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (𝓁                  s)
  have hb : 1≤‖s+1‖ := by have h := 𝓁                  (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := 𝓏                      s
  have hbi : |s.im|≤‖s+1‖ := by simpa using 𝓏                      (s+1)
  have hp : 1≤‖s‖*‖s+1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖ := by
    simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith
lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ := by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0 := by
    intro h
    have := congrArg 𝓒          h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg 𝓒          h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [𝓶             ,𝓘                ,𝓪             ,𝓹           ,mul_zero,
    𝓃                ,𝓺           ,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=rieszKernel x := by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)) := by
  let ε : ℝ := 1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (𝖐            n)
    linarith
  obtain ⟨c,hc,hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := principal_deriv_growth hε hε1
  let K := 3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d ≤ c/2 := by
    have h := min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d ≤ c/(2*K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ := (|t|+2)
  let P : ℝ := X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := 𝓍                hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [𝓠             (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←𝓬                     hX0.le,he]
  simp only [𝓶             ,𝓘                ,𝓪             ,𝓹           ,𝓺           ,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝓅             (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←𝒷             (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
lemma primitive_logRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)) := by
  obtain ⟨D₀,hD₀,h₀⟩ := nonprincipal_logRiesz_bound n
  obtain ⟨D₁,hD₁,h₁⟩ := principal_logRiesz_bound n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := 𝓍                (by linarith [𝒯               (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [𝔖           ] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [𝔖           ] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg 𝓒          h
    simp at hh
    linarith
  exact (primeLogDerivativeRegular_analyticAt χ (poleRemovedL_ne_zero χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analyticAt_iteratedDeriv_local {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t := ą.contDiff.contDiffAt                
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f : ℂ → ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ, AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n * iteratedDeriv n f (z+a*t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t := by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd := ((analyticAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [𝖙                ,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [𝒱               ] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) : Integrable g := by
  exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma integral_norm_le_of_decay_bound {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ M*decayMajorant t) :
    ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t) := by
  rw [←integral_const_mul]
  exact integral_mono (integrable_of_decay_bound hg hb).norm
    (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ, Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu : 0 < |u|) :
    ‖𝓕⁻ g u‖ ≤ M/|u|^n := by
  have he := congrFun (Ŕ                          (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Ŗ                volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [𝒴                ,𝒱               ,abs_of_pos 𝔪          ]
  simp only [Ă                 ] at hn'
  rw [hc] at hn'
  rw [ŕ                             ]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [ŋ               ]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,𝔅                ,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (𝓫                  hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,𝔅                ]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [𝕟                 ,Č                              (𝒯               n) hy.le]
  simp only [𝓙                     ,ė               ]
  ring
lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,𝓈                                   hy,
    𝔒             ,𝔄             ,𝓃                ,𝓯             ,𝓘                ,
    𝓹           ,𝓺           ,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring
lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))) := by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0 := by
      intro hh; have := congrArg 𝓒          hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg 𝓒          hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (𝖄.mpr                hn))
      · intro t; exact Ę.mpr                        (.inl (𝖄.mpr                hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  obtain ⟨hi,hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,𝔅                ]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n
noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈𝒵          0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=𝒵          0 ⌊x⌋₊)]
  · apply 𝒦                rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := 𝓑.mp              hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (𝔣                hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),rieszKernel,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ) := by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (𝓑.mpr              ⟨𝓫                  hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((𝔣                hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,rieszKernel,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=rieszSum a x := by
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def poleRieszKernel (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel {s : ℂ} (hs : 1<s.re) :
    HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))) := by
  have h₀ := hasMellin_rieszKernel (s:=s) (by linarith)
  have h₁ := hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm := mellin_cpow_smul rieszKernel s (-1)
  have hh := hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf := hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)) := by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
  simpa only [smul_eq_mul] using hhalf
lemma poleRieszKernel_continuousAt {y : ℝ} (hy : 0<y) :
    ContinuousAt poleRieszKernel y := by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
  apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
  simp only [𝕕                   ]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := 𝓽.continuousAt                        
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg 𝓒          h; simp at this; linarith
      · intro h; have := congrArg 𝓒          h; simp at this; linarith
    · intro h; have := congrArg 𝓒          h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using 𝓁                  ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using mul_le_mul_of_nonneg_right hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=poleRieszKernel y := by
  have hm (t : ℝ) : mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (hasMellin_poleRieszKernel (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin poleRieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact poleRiesz_verticalIntegrable hσ
  rw [←mellinInv_mellin_eq σ poleRieszKernel hy
    (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
  simp only [mellinInv,hm]
lemma poleRieszKernel_inv {x : ℝ} (hx : 1≤x) :
    poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ) := by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x := one_div_pos.mpr hx0
  have hy1 : 1/x≤1 := (div_le_one hx0).mpr hx
  rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [𝕕                   ,𝔬                 ,𝓳                 ,inv_div,div_one,
    𝓲                 ,Ą                 ,𝕟                 ,𝕓                   ]
  have hn : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring
lemma mellinInv_integrable {σ y : ℝ} (hy : 0<y) {f : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)) := by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc := he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,𝓈                                   hy,𝔒             ,
    𝔄             ,𝓃                ,𝓯             ,𝓘                ,𝓹           ,𝓺           ,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,𝔅                ,mul_add]
  rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
-- RieszDecay
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable def logRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ := logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (logRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  convert vertical_contDiff h using 1
  ext t
  dsimp [logRieszVertical]
  congr 1
  ring
lemma logRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logRieszVertical χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)) := by
    intro t
    apply logRiesz_poleRemoved_analyticAt
    simpa using hσ
  have he : logRieszVertical χ σ=(fun t : ℝ => logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ t : ℝ, 1≤σ → σ≤2 →
        ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t := by
  obtain ⟨D,hD,hb⟩ := primitive_logRiesz_bound n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t := by
    dsimp [decayMajorant]
    apply 𝓨                           (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t) := by gcongr
    _ = _ := by ring
lemma logRieszVertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (logRieszVertical χ σ)) := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  exact integrable_of_decay_bound
    ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)
lemma logRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1≤σ → σ≤2 → 1<x →
        ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒢        x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<𝒢        x := 𝔔            hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=𝒢        x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    𝓈                                   (one_div_pos.mpr hx0)]
  have he : -(𝒢        (1/x))=𝒢        x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (𝒢        x)‖ ≤ _
  rw [one_div,œ             hx0.le,←𝓅             hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|𝒢        x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(𝒢        x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(𝒜                              n:ℂ)
noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0
lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num
lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤𝒢        n := by
  rw [primeCoefficients,norm_mul,𝒴                ,𝒱               ,
    abs_of_nonneg 𝒸                                    ]
  exact (mul_le_of_le_one_left 𝒸                                     (χ.norm_le_one _)).trans
    𝔗                                    
lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg 𝓒          h; simp at this; linarith
  rw [hlog,he,characterMain]
  split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (logRiesz (poleRemovedL χ)) σ := by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi := (logRieszVertical_integrable χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => logRieszVertical χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => logRiesz (poleRemovedL χ) (σ+t*I)) := by
    ext t
    dsimp [logRieszVertical]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi
lemma primeRiesz_mellinInv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
      rieszSum (primeCoefficients χ) x-characterMain χ*poleRieszKernel (1/x) := by
  have he : rieszSum (primeCoefficients χ) x=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*poleRieszKernel (1/x) := by
    rw [←rieszSum_mellinInv hσ.le hx _ (primeCoefficients_summable χ (by simpa using hσ))]
    calc
      _ = mellinInv σ (fun s => logRiesz (poleRemovedL χ) s+
          characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) := by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [primeRiesz_identity χ (by simpa using hσ)]
      _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
          mellinInv σ (fun s => characterMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        mellinInv_add_of_verticalIntegrable (one_div_pos.mpr hx)
          (logRiesz_verticalIntegrable χ hp hσ.le hσ2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
      _ = _ := by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (one_div_pos.mpr hx)]
  linear_combination -he
lemma primeRiesz_error_bound (n : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ σ x : ℝ, 1<σ → σ≤2 → 1<x →
        ‖rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒢        x)^n+1 := by
  obtain ⟨D,hD,hb⟩ := logRiesz_mellinInv_bound n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := primeRiesz_mellinInv χ hp hσ hσ2 (by linarith : 0<x)
  rw [poleRieszKernel_inv hx.le] at he
  have he' : rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2=
      mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+characterMain χ*((-1+1/(2*x):ℝ):ℂ) := by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,𝒴                ,𝒱               ]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈𝒵          0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈𝒵          0 ⌊x⌋₊, a n)+
      ∑ n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := 𝕄              (by linarith)
  have he : 𝒵          0 ⌊x+h⌋₊=𝒵          0 ⌊x⌋₊ ∪ 𝒵          ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [𝓑             ,𝕰               ]
    omega
  have hd : Disjoint (𝒵          0 ⌊x⌋₊) (𝒵          ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [𝕙                   ]
    intro n h₁ h₂
    simp only [𝓑             ] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,𝕯                hd]
  have hs : (∑ n∈𝒵          0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈𝒵          0 ⌊x⌋₊, a n)+
      ∑ n∈𝒵          0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [𝒽             ,←𝓊                     ]
    apply 𝒦                rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring
lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := 𝕄              (by linarith)
  have hn (n : ℕ) (hn : n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := 𝓑.mp              hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [𝓋                    x]
    have hup : (n:ℝ)≤x+h := (𝔣                (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((𝒵          ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := 𝓋                    x
    have hup := 𝓩            (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply 𝒬                
      intro n hn'
      rw [norm_mul,𝒴                ,𝒱               ,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((𝒵          ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈𝒵          0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈𝒵          0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈𝒵          0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈𝒵          0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,𝒴                ,𝒱               ,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,𝒴                ,𝒱               ,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h, mul_comm _ h, hd]
  exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma weightedPrefix_eq_mul_rieszSum (a : ℕ → ℂ) {x : ℝ} (hx : 0<x) :
    weightedPrefix a x=(x:ℂ)*rieszSum a x := by
  unfold weightedPrefix rieszSum
  rw [𝒽             ]
  apply 𝒦                rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp
lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/𝒢        x)=𝔟        1*x := by
  have hx0 : 0<x := by linarith
  have hlog : 𝒢        x≠0 := (𝔔            hx).ne'
  rw [𝒷             hx0,𝓎            ,𝓼                    hx0]
  rw [mul_one_div_cancel hlog]
  ring
lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤𝒢        x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒢        x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*𝔟        1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<𝒢        x := 𝔔            hx
  have hσ : 1<1+1/𝒢        x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/𝒢        x≤2 := by
    have : 1/𝒢        x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,𝒴                ,𝒱               ,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/𝒢        x)/(𝒢        x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*𝔟        1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒢        x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,𝓅             hlog.le,𝔉                ]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := 𝕀           a
      gcongr
end LargePrimeGaps
end OAI
-- Main
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharacterError_log_bound (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ, 0<M ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 2≤x → 1≤𝒢        x → (𝒢        x)^(2*A+2)≤x →
        (q:ℝ)≤(𝒢        x)^B →
        ‖primeCharacterError x χ‖≤M*x*(𝒢        x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := 𝒢        x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := 𝓉                    hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := 𝓍                hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (𝒩                                hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤𝒢        (x+h) := 𝓦               hx0 hyx
  have hLy1 : 1≤𝒢        (x+h) := hL.trans hLy
  have hLy2 : 𝒢        (x+h)≤2*L := by
    calc
      _ ≤ 𝒢        (x^2) := 𝓦               (by linarith) (by nlinarith)
      _ = _ := by rw [𝔥           ]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := 𝒯               (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [𝓎            ] using
        𝒩                                hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := 𝓍                hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(𝒢        (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (𝓨                           hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈𝒵          ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (𝓑.mp              hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (𝔣                (by linarith : 0≤x+h)).mp (𝓑.mp              hn).2
    exact (primeCoefficients_norm_le χ n).trans ((𝓦               hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈𝒵          0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
    classical
    simp only [primeCharacterError,primeCharacterPrefix,primeCoefficients,characterMain]
    split_ifs <;> simp
  rw [heq]
  have hu := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity)
    (primeCoefficients χ) (characterMain χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 at hu
  have hδ : ‖characterMain χ‖*h/2≤h := by
    have := mul_le_mul_of_nonneg_right (characterMain_norm_le χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A) := by
    calc
      _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h := by
        apply div_le_div_of_nonneg_right _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _ = 15*D*x*L^(-A)+3*L^K := by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A) := by
          rw [←𝒷             hL0,←𝒷             hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←𝒷             hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←𝓅             hL0.le]
    exact mul_le_mul_of_nonneg_left
      (𝒩                                hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,𝖊             hL0,𝓎            ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩                                hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring
theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤𝒢        x ∧ (𝒢        x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (𝔟        1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [𝓎            ] using hp⟩
    rw [←Œ            (1:ℝ)]
    exact 𝓦               (ŗ            _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog
theorem bombieriVinogradov : BombieriVinogradov :=
  bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end LargePrimeGaps
end OAI

theorem solution : BFM_R3.H1 := OAI.LargePrimeGaps.bombieriVinogradov
end BFM_H1
namespace BFM_H3
section
/- 分析引理改编自 OpenAI, OAI.NumberTheory.PrimeGaps (github.com/openai/math,
Apache License 2.0), via lefttosolve2/open-math-agents,
proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H3.lean.
保留原引理的缩写。 -/
open ArithmeticFunction renaming vonMangoldt → 𝒧,moebius → 𝒴,vonMangoldt_apply_prime → 𝓽,isMultiplicative_zeta → 𝔴,zeta → ĕ,vonMangoldt_le_log → Ė,one_apply → ė,mul_zeta_apply → Ę,mul_apply → ę,moebius_ne_zero_iff_squarefree → Ě,moebius_apply_prime → ě,isMultiplicative_moebius → Ĝ,add_apply → ĝ,abs_moebius_le_one → Ğ
open ArithmeticFunction.IsMultiplicative renaming prod_primeFactors → 𝕰,map_prod → 𝕱
open Complex renaming exp → 𝒵,ofReal_zero → 𝒹,ofReal_mul → 𝒾,ofReal_natCast → 𝓀,norm_real → 𝓃,ofReal_sum → 𝓉,I → 𝓚,continuous_re → 𝓬,ofReal_pow → 𝓷,continuous_ofReal → 𝓼,mul_re → 𝓿,ofReal_div → 𝔁,ofRealCLM → 𝔆,norm_exp → 𝔋,ofReal_inv → 𝔖,re_sum → 𝔝,ofReal_re → 𝔞,ofReal_im → 𝔟,ofReal_sub → 𝔵,real_smul → 𝕂,exp_sum → 𝕏,neg_re → 𝕓,norm_natCast → 𝕔,natCast_log → 𝕙,ofReal_one → 𝕜,exp_add → 𝕹,neg_im → 𝕼,ofReal_intCast → 𝖆,ofReal_prod → 𝖖,re_le_norm → 𝖛,div_re → Ċ,add_re → ċ,re → Ī
open Filter.Eventually renaming of_forall → 𝔡
open Finset renaming univ → 𝒝,mem_filter → 𝒞,sum_congr → 𝒡,mem_univ → 𝒥,mul_sum → 𝒦,sum_le_sum → 𝒨,Ioc → 𝒩,mem_Ioc → 𝒪,mem_image → 𝒱,Icc → 𝒶,sum_filter → 𝒺,sum_add_distrib → 𝒻,sum_le_sum_of_subset_of_nonneg → 𝒼,sum_nonneg → 𝒽,sum_coe_sort → 𝒿,card_univ → 𝓁,sum_const → 𝓂,prod_congr → 𝓄,mem_Icc → 𝓇,sum_sub_distrib → 𝓈,sum_div → 𝓊,sum_comm → 𝓏,mem_insert_of_mem → 𝓐,prod_mul_distrib → 𝓒,mem_range → 𝓖,mem_insert_self → 𝓗,card_image_of_injective → 𝓘,sum_mul → 𝓛,card_le_card_of_injOn → 𝓜,prod_le_prod → 𝓪,card_le_card → 𝓳,range → 𝓴,mem_erase → 𝓶,mem_Ico → 𝓸,mem_product → 𝓹,induction_on → 𝔀,sum_mul_sum → 𝔂,sum_subset → 𝔉,sum_equiv → 𝔌,sum_product' → 𝔏,prod_pos → 𝔔,Ico → 𝔗,sum_eq_zero → 𝔘,mem_biUnion → 𝔙,mem_image_of_mem → 𝔛,dvd_lcm → 𝔢,prod_const → 𝔣,sum_neg_distrib → 𝔥,dvd_prod_of_mem → 𝔦,sum_apply → 𝔩,le_sup → 𝔪,single_le_sum → 𝔫,prod_coe_sort → 𝔬,card_insert_of_notMem → 𝔯,powersetCard → 𝔱,mem_powerset → 𝔲,sum_Ico_eq_sum_range → 𝔳,ext_iff → 𝔷,sum_subtype → 𝔸,subset_univ → 𝔹,prod_insert → 𝔺,image_image → 𝔾,card_image_of_injOn → 𝔿,abs_sum_le_sum_abs → 𝕄,sum_insert → 𝕆,mem_insert → 𝕇,sum_image → 𝕌,prod_inv_distrib → 𝕍,prod_le_prod' → 𝕕,filter_subset → 𝕖,card_le_univ → 𝕛,prod_filter → 𝕞,mem_subtype → 𝕟,eq_empty_iff_forall_notMem → 𝕢,sum_ite_eq → 𝕤,range_mono → 𝕥,sum_le_univ_sum_of_nonneg → 𝕨,sum_fiberwise_of_maps_to → 𝕯,mem_sigma → 𝕳,sum_mul_sq_le_sq_mul_sq → 𝕴,nonempty_iff_ne_empty → 𝕻,prod_subtype_of_mem → 𝖀,prod_ne_zero_iff → 𝖅,card_biUnion_le → 𝖈,card_singleton → 𝖋,card_filter_le → 𝖌,sum_singleton → 𝖒,sum_erase_add → 𝖓,disjoint_left → 𝖔,card_image_le → 𝖕,sum_powerset → 𝖙,notMem_erase → 𝖚,prod_nonneg → 𝖝,prod_le_one → 𝖞,card_le_one → 𝖟,lcm_insert → Ą,mem_coe → Ē,lcm_dvd → ē,sup_le → Ģ,prod → ĩ,ext → Į
open Fintype renaming card → 𝒣,mem_piFinset → 𝒰,card_fin → 𝓆,sum_equiv → 𝓙,piFinset → 𝓥,sum_prod_type → 𝓫,equivFin → 𝓵,card_perm → 𝕡,prod_sum → 𝕭,card_fun → 𝕮,card_congr → 𝖘,sum_mul_sum → ń,prod_equiv → Ņ,ofInjective → ņ,card_subtype_compl → Ň,card_piFinset → ň
open Function renaming Injective → 𝒢,comp_def → 𝒷,comp_apply → 𝓅,Surjective → 𝓨,support → ŀ,id_def → Ł,Bijective → Ń
open Int renaming natAbs_natCast → 𝔄,emod_eq_emod_iff_emod_sub_eq_zero → 𝔓,dvd_of_emod_eq_zero → 𝕐,natAbs_dvd_natAbs → 𝕘,natAbs → 𝕩,natAbs_eq_zero → ĉ,natAbs_sub_le → đ,natCast_inj → Ĥ
open List renaming map_map → 𝖐,map_cons → ħ,finRange → Ĩ
open NNReal renaming coe_nonneg → 𝔈,mk → 𝕗,coe_le_coe → ă,coe_mk → ġ
open Nat renaming Primes → 𝒠,Prime → 𝒯,cast_nonneg → 𝒲,ModEq → 𝓍,modEq_zero_iff_dvd → 𝓎,prod_primeFactors_of_squarefree → 𝓠,primesLE → 𝓢,cast_add → 𝓣,Coprime → 𝓦,mem_primeFactors → 𝓧,div_add_mod → 𝓭,mem_divisors → 𝓯,pos_of_ne_zero → 𝓰,cast_one → 𝓱,prime_of_mem_primeFactors → 𝓲,mod_eq_of_lt → 𝓺,mem_primesLE → 𝓻,cast_mul → 𝔃,mul_comm → 𝔑,mul_le_mul_left → 𝔕,cast_prod → 𝔚,mod_lt → 𝔜,pos_of_mem_divisors → 𝔤,floor_le → 𝔨,le_floor_iff → 𝔮,div_le_div_right → 𝔰,sub_add_cancel → 𝕅,le_of_dvd → 𝕎,div_mul_le_self → 𝕠,totient_eq_div_primeFactors_mul → 𝕧,coprime_primes → 𝕫,add_sub_cancel → 𝕬,cast_sub → 𝕵,cast_pow → 𝕶,floor_natCast → 𝕷,mul_one → 𝕽,mul_add → 𝕾,add_mod → 𝕿,totient_pos → 𝖁,cast_ofNat → 𝖄,eq_of_mul_eq_mul_left → 𝖇,cast_zero → 𝖉,eq_zero_of_dvd_of_lt → 𝖊,add_sub_cancel_left → 𝖑,card_Icc → 𝖗,factorial_ne_zero → 𝖜,lt_floor_add_one → ā,add_right_cancel → Ă,primeCounting' → ć,div_mul_cancel → Ĉ,dvd_prime_pow → ď,add_sub_of_le → Đ,div_le_self → ģ,mul_assoc → ĭ,div_self → İ,card_Ioc → ı,add_mul → Ĵ
open Nat.ModEq renaming refl → 𝕸,add_left_cancel → 𝕺,add_right_cancel' → ľ,add_right_cancel → Ŀ
open Rat renaming cast_natCast → 𝔒,cast_sum → 𝕀,cast_inv → 𝕁
open Real renaming log → 𝒜,exp → 𝒤,log_nonneg → 𝒬,norm_eq_abs → 𝒭,tendsto_log_atTop → 𝒸,log_le_log → 𝓋,exp_pos → 𝓑,sqrt → 𝓓,exp_le_exp → 𝓡,rpow_one → 𝓩,summable_one_div_nat_rpow → 𝓮,rpow_def_of_pos → 𝓾,one_le_exp → 𝔅,rpow_add → 𝔇,log_pos → 𝔍,rpow_nonneg → 𝔎,rpow_natCast → 𝔧,rpow_neg → 𝔭,exp_log → 𝔶,log_le_sub_one_of_pos → 𝕃,rpow_sub → 𝕉,exp_sum → 𝕑,exp_add → 𝕒,rpow_pos_of_pos → 𝕚,add_one_le_exp → 𝕝,sq_sqrt → 𝕲,rpow_le_rpow_of_nonpos → 𝖂,isLittleO_log_id_atTop → 𝖃,log_pow → 𝖍,log_mul → 𝖎,log_exp → 𝖏,exp_le_one_iff → Ā,sqrt_eq_rpow → Ć,exp_nat_mul → Ď,log_prod → Ħ,log_inv → Ĭ
open Set renaming range → 𝒳,indicator_of_notMem → 𝓌,indicator_of_mem → 𝓔,mem_univ → 𝔐,mem_ofPred_eq → 𝕊,mem_range → 𝕣,countable_univ → 𝕪,mem_range_self → ą,ofPred_forall → č,InjOn → ğ,mem_preimage → Ġ,not_subset → ĥ,indicator → ī,mem_Icc → ĳ,mem_pi → ĵ,univ → ļ
open ZMod renaming chineseRemainder → 𝔊,val_natCast → Č

section
namespace OAI
namespace LargePrimeGaps
noncomputable def theta (n:ℕ):ℝ:=if 𝒯 n then 𝒜 n else 0
noncomputable def average (X:ℕ) (f:ℕ → ℝ):ℝ :=
  (∑ m ∈ 𝒩 X (2 * X),f m) / (X:ℝ)
noncomputable def detector (X:ℕ) (B:Finset ℕ) (m:ℕ):ℝ :=
  (∑ b ∈ B,theta (m + b)) / 𝒜 (X:ℝ)
noncomputable def aD (lam:ℝ) (X:ℕ):ℕ :=
  ⌊lam * 𝒜 (X:ℝ)⌋₊
theorem b9 {X:ℕ} (hX:2 ≤ X):0 < 𝒜 (X:ℝ) := 𝔍 (by exact_mod_cast (show 1 < X by omega))
theorem theta_nonneg (n:ℕ):0 ≤ theta n:=by
  by_cases hn:𝒯 n
  · simp only [theta,if_pos hn]
    exact (b9 hn.two_le).le
  · simp [theta,hn]
theorem S9 (n:ℕ):0 < theta n ↔ 𝒯 n:=by
  by_cases hn:𝒯 n
  · simp only [theta,hn,iff_true]
    exact b9 hn.two_le
  · simp [theta,hn]
open Filter
theorem kF {lam:ℝ} (c8:0 ≤ lam) {X:ℕ} (hX:2 ≤ X) :
    (aD lam X:ℝ) ≤ lam * 𝒜 (X:ℝ) := 𝔨 (mul_nonneg c8 (b9 hX).le)
theorem Jy (lam:ℝ) (c8:0 < lam) :
    ∀ᶠ X:ℕ in atTop,aD lam X ≤ X:=by
  have he:=tendsto_natCast_atTop_atTop.eventually (𝖃.bound
    (by positivity:0 < 1 / lam))
  filter_upwards [he,eventually_ge_atTop 2] with X hbound hX
  have hlog:=b9 hX
  simp only [𝒭,id_eq,abs_of_nonneg hlog.le,
    abs_of_nonneg (show (0:ℝ) ≤ (X:ℝ) from 𝒲 X)] at hbound
  have hmul:lam * 𝒜 (X:ℝ) ≤ (X:ℝ):=by
    calc
      lam * 𝒜 (X:ℝ) ≤ lam * ((1 / lam) * (X:ℝ)) :=
        mul_le_mul_of_nonneg_left hbound c8.le
      _ = (X:ℝ):=by field_simp
  exact_mod_cast (kF c8.le hX).trans hmul
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
noncomputable def e6 {ι:Type*} (X:ℕ) (d:ι → ℕ):ι → ℝ :=
  fun i=>𝒜 (d i:ℝ) / 𝒜 (X:ℝ)
noncomputable def aV {ι:Type*} [Fintype ι]
    (X:ℕ) (F:(ι → ℝ) → ℝ) (d:ι → ℕ):ℝ :=
  (∏ i,(𝒴 (d i):ℝ)) * F (e6 X d)
noncomputable def aO {ι:Type*} [Fintype ι] [DecidableEq ι]
    (X:ℕ) (F:(ι → ℝ) → ℝ) (m:ℕ) (b:ι → ℕ):ℝ :=
  ∑ d ∈ 𝓥 (fun i=>(m + b i).divisors),aV X F d
def eo {ι:Type*} [Fintype ι] (F:(ι → ℝ) → ℝ) (rho:ℝ):Prop :=
  ∀ v:ι → ℝ,(∀ i,0 ≤ v i) → rho < ∑ i,v i → F v = 0
theorem gY {ι:Type*} [Fintype ι]
    {X:ℕ} {F:(ι → ℝ) → ℝ} {d:ι → ℕ} :
    aV X F d ≠ 0 ↔
      (∀ i,Squarefree (d i)) ∧ F (e6 X d) ≠ 0:=by
  simp only [aV,mul_ne_zero_iff,𝖅, 𝒥,forall_true_left,Int.cast_ne_zero, Ě]
theorem kP {ι:Type*} {X:ℕ} (hX:2 ≤ X)
    {d:ι → ℕ} (hd:∀ i,0 < d i) (i:ι):0 ≤ e6 X d i:=by
  exact div_nonneg (𝒬 (by exact_mod_cast hd i)) (b9 hX).le
theorem q5 {ι:Type*} [Fintype ι]
    {X:ℕ} (hX:2 ≤ X) {F:(ι → ℝ) → ℝ} {rho:ℝ}
    (cD:eo F rho) {d:ι → ℕ} (hd:∀ i,0 < d i)
    (hF:F (e6 X d) ≠ 0) :
    ((∏ i,d i:ℕ):ℝ) ≤ 𝒤 (rho * 𝒜 (X:ℝ)):=by
  have hsum:∑ i,e6 X d i ≤ rho:=by
    by_contra! hgt
    exact hF (cD _ (kP hX hd) hgt)
  have hlog:∑ i,𝒜 (d i:ℝ) ≤ rho * 𝒜 (X:ℝ):=by
    apply (div_le_iff₀ (b9 hX)).mp
    simpa only [e6,𝓊] using hsum
  calc
    ((∏ i,d i:ℕ):ℝ) = 𝒤 (∑ i,𝒜 (d i:ℝ)):=by
      rw [𝕑,𝔚]
      apply 𝓄 rfl
      intro i _
      exact (𝔶 (by exact_mod_cast hd i)).symm
    _ ≤ 𝒤 (rho * 𝒜 (X:ℝ)):=𝓡.mpr hlog
theorem vT {ι:Type*} [Fintype ι]
    {X:ℕ} (hX:2 ≤ X) {F:(ι → ℝ) → ℝ} {rho:ℝ}
    (cD:eo F rho) {d:ι → ℕ} (hd:∀ i,0 < d i)
    (hF:F (e6 X d) ≠ 0) (i:ι) :
    d i ≤ ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊:=by
  have hprod:0 < ∏ i,d i:=𝔔 fun i _=>hd i
  have hle:d i ≤ ∏ i,d i:=𝕎 hprod (𝔦 _ (𝒥 i))
  exact (𝔮 (𝓑 _).le).mpr
    ((by exact_mod_cast hle:(d i:ℝ) ≤ ((∏ i,d i:ℕ):ℝ)).trans
      (q5 hX cD hd hF))
theorem uO {ι:Type*} [Fintype ι]
    (X:ℕ) (F:(ι → ℝ) → ℝ) (d:ι → ℕ) :
    |aV X F d| ≤ |F (e6 X d)|:=by
  rw [aV,abs_mul,Finset.abs_prod]
  have hp:(∏ i,|(𝒴 (d i):ℝ)|) ≤ 1:=by
    apply 𝖞
    · intro i _
      exact abs_nonneg _
    · intro i _
      exact_mod_cast (Ğ (n:=d i))
  simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg (F (e6 X d)))
theorem Ob {ι:Type*} [Fintype ι] [DecidableEq ι]
    {X:ℕ} (hX:2 ≤ X) {F:(ι → ℝ) → ℝ} {rho:ℝ}
    (cD:eo F rho) (m:ℕ) (hm:0 < m) (b:ι → ℕ) :
    aO X F m b =
      ∑ d ∈ (𝓥 (fun _:ι => 𝒶 1 ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊)).filter
          (fun d=>∀ i,d i ∣ m + b i),aV X F d:=by
  classical
  unfold aO
  symm
  apply 𝔉
  · intro d hd
    have Ym:=𝒰.mp (𝒞.mp hd).1
    have WB:=(𝒞.mp hd).2
    apply 𝒰.mpr
    intro i
    exact 𝓯.mpr ⟨WB i,by omega⟩
  · intro d hd Uq
    by_contra hne
    have Ao:∀ i,0 < d i:=by
      intro i
      have hdmem:=𝒰.mp hd i
      exact 𝔤 hdmem
    have hF:=(gY.mp hne).2
    apply Uq
    apply 𝒞.mpr
    refine ⟨𝒰.mpr (fun i=>?_),fun i=>?_⟩
    · exact 𝓇.mpr ⟨Ao i,vT hX cD Ao hF i⟩
    · exact (𝓯.mp (𝒰.mp hd i)).1
def dY (X q c:ℕ):Finset ℕ :=
  (𝒩 X (2 * X)).filter fun m=>m % q = c
theorem vV (X:ℕ) {q c:ℕ} (hq:0 < q) (hc:c < q) :
    |((dY X q c).card:ℝ) - (X:ℝ) / (q:ℝ)| ≤ 2:=by
  have Oa:(dY X q c).card ≤
      (𝒶 (X / q) ((2 * X) / q)).card:=by
    apply 𝓜 (fun m=>m / q)
    · intro m hm
      obtain ⟨SM,hmc⟩:=𝒞.mp hm
      obtain ⟨U7,Uj⟩:=𝒪.mp SM
      exact 𝓇.mpr ⟨𝔰 U7.le,𝔰 Uj⟩
    · intro m hm n hn heq
      have hmc:=(𝒞.mp hm).2
      have hnc:=(𝒞.mp hn).2
      have Ur:=𝓭 m q
      have hndiv:=𝓭 n q
      change m / q = n / q at heq
      rw [heq,hmc] at Ur
      rw [hnc] at hndiv
      omega
  have V6:(Finset.Ioo (X / q) ((2 * X) / q)).card ≤
      (dY X q c).card:=by
    apply 𝓜 (fun k=>q * k + c)
    · intro k hk
      obtain ⟨Yz,YA⟩:=Finset.mem_Ioo.mp hk
      have hrX:=𝔜 X hq
      have Xm:=𝔜 (2 * X) hq
      have WC:=𝓭 X q
      have V7:=𝓭 (2 * X) q
      change q * k + c ∈ dY X q c
      simp only [dY,𝒞,𝒪]
      refine ⟨⟨?_,?_⟩,?_⟩
      · have hh:=𝔕 q (show X / q + 1 ≤ k by omega)
        simp only [𝕾,𝕽] at hh
        omega
      · have hh:=𝔕 q (show k + 1 ≤ (2 * X) / q by omega)
        simp only [𝕾,𝕽] at hh
        omega
      · simp [𝕿,𝓺 hc]
    · intro k _ l _ heq
      exact 𝖇 hq (Ă heq)
  rw [𝖗] at Oa
  rw [Nat.card_Ioo] at V6
  have hord:X / q ≤ (2 * X) / q:=𝔰 (by omega)
  have hu:(dY X q c).card + X / q ≤ (2 * X) / q + 1:=by omega
  have hl:(2 * X) / q ≤ (dY X q c).card + X / q + 1:=by omega
  have hrX:=𝔜 X hq
  have Xm:=𝔜 (2 * X) hq
  have WC:=𝓭 X q
  have V7:=𝓭 (2 * X) q
  have VJ:(dY X q c).card * q ≤ X + 2 * q:=by
    have hh:=𝔕 q hu
    rw [𝔑]
    simp only [𝕾,𝕽] at hh
    omega
  have VK:X ≤ (dY X q c).card * q + 2 * q:=by
    have hh:=𝔕 q hl
    rw [𝔑]
    simp only [𝕾,𝕽] at hh
    omega
  have S8:(0:ℝ) < q:=by exact_mod_cast hq
  have VN:((dY X q c).card:ℝ) * q ≤ (X:ℝ) + 2 * q:=by
    exact_mod_cast VJ
  have XB:(X:ℝ) ≤ ((dY X q c).card:ℝ) * q + 2 * q:=by
    exact_mod_cast VK
  have hu':((dY X q c).card:ℝ) ≤ (X:ℝ) / q + 2:=by
    have hh:=(le_div_iff₀ S8).mpr VN
    simpa [add_div,S8.ne'] using hh
  have hl':(X:ℝ) / q ≤ ((dY X q c).card:ℝ) + 2:=by
    apply (div_le_iff₀ S8).mpr
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩
def bD {ι:Type*} [Fintype ι] (d:ι → ℕ):ℕ:=𝒝.lcm d
theorem kS {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,0 < d i):0 < bD d:=by
  apply 𝓰
  exact Finset.lcm_ne_zero_iff.mpr fun i _=>(hd i).ne'
theorem q6 {ι:Type*} [Fintype ι] (d:ι → ℕ) :
    bD d ∣ ∏ i,d i := ē fun _ hi=>𝔦 d hi
theorem O1 {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,0 < d i):bD d ≤ ∏ i,d i := 𝕎 (𝔔 fun i _=>hd i) (q6 d)
theorem Tf {ι:Type*} (s:Finset ι) (d:ι → ℕ) (m c:ℕ) :
    𝓍 (s.lcm d) m c ↔ ∀ i ∈ s,𝓍 (d i) m c:=by
  classical
  constructor
  · intro h i hi
    exact h.of_dvd (𝔢 hi)
  · induction s using 𝔀 with
    | empty=>intro _; exact Nat.modEq_one
    | @insert a s ha ih =>
      intro h
      rw [Ą]
      exact Nat.mod_lcm (h a (𝓗 a s))
        (ih fun i hi=>h i (𝓐 hi))
theorem k7 {ι:Type*} [Fintype ι]
    (d b:ι → ℕ) {c:ℕ} (hc:∀ i,d i ∣ c + b i) (m:ℕ) :
    (∀ i,d i ∣ m + b i) ↔ 𝓍 (bD d) m c:=by
  rw [bD,Tf]
  simp only [𝒥,forall_true_left]
  constructor
  · intro hm i
    apply Ŀ (𝕸 (b i))
    exact (𝓎.mpr (hm i)).trans (𝓎.mpr (hc i)).symm
  · intro hm i
    exact ((hm i |>.add_right (b i)).dvd_iff (dvd_refl (d i))).mpr (hc i)
def jL {ι:Type*} [Fintype ι] (d b:ι → ℕ):Prop :=
  ∃ c < bD d,∀ i,d i ∣ c + b i
theorem zH {ι:Type*} [Fintype ι] {d b:ι → ℕ}
    (hd:∀ i,0 < d i) {m:ℕ} (hm:∀ i,d i ∣ m + b i):jL d b:=by
  refine ⟨m % bD d,𝔜 _ (kS hd),?_⟩
  apply (k7 d b hm _).mpr
  simp [𝓍]
def qE {ι:Type*} [Fintype ι] (d b:ι → ℕ):Prop :=
  ∀ p,𝒯 p → p ∣ bD d →
    ∀ i j,p ∣ d i → p ∣ d j → 𝓍 p (b i) (b j)
theorem oB {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} (h:jL d b):qE d b:=by
  obtain ⟨c,_,hc⟩:=h
  intro p _ _ i j hpi hpj
  apply 𝕺 (𝕸 c)
  exact (𝓎.mpr (hpi.trans (hc i))).trans
    (𝓎.mpr (hpj.trans (hc j))).symm
theorem r5 {n k:ℕ} (hn:Squarefree n)
    (h:∀ p,𝒯 p → p ∣ n → p ∣ k):n ∣ k:=by
  by_cases hk:k = 0
  · simp [hk]
  rw [← 𝓠 hn,Nat.prod_primeFactors_dvd_iff hk]
  intro p hp
  obtain ⟨hpp,hpn,_⟩:=𝓧.mp hp
  exact 𝓧.mpr ⟨hpp,h p hpp hpn,hk⟩
theorem oC {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} (hd:∀ i,Squarefree (d i)) (h:qE d b) :
    jL d b:=by
  classical
  have Ao:∀ i,0 < d i:=fun i=>𝓰 (hd i).ne_zero
  let P:={p:ℕ // p ∈ (bD d).primeFactors}
  have hp:∀ p:P,𝒯 p.val:=fun p=>𝓲 p.property
  have hit:∀ p:P,∃ i,p.val ∣ d i:=by
    intro p
    have hpq:=(𝓧.mp p.property).2.1
    obtain ⟨i,_,hi⟩:=((hp p).prime.dvd_finsetProd_iff d).mp
      (hpq.trans (q6 d))
    exact ⟨i,hi⟩
  choose idx hidx using hit
  let a:P → ℕ:=fun p=>(p.val - b (idx p) % p.val) % p.val
  obtain ⟨c,hc⟩:=Nat.chineseRemainderOfFinset a (fun p:P=>p.val) 𝒝
    (fun p _=>(hp p).ne_zero) (by
      intro p _ q _ hpq
      exact (𝕫 (hp p) (hp q)).mpr fun heq=>hpq (Subtype.ext heq))
  apply zH Ao (m:=c)
  intro i
  apply r5 (hd i)
  intro p hpp hpi
  have hpq:p ∣ bD d:=hpi.trans (𝔢 (𝒥 i))
  let p':P:=⟨p,𝓧.mpr ⟨hpp,hpq,(kS Ao).ne'⟩⟩
  have hshift:𝓍 p (b (idx p')) (b i):=h p hpp hpq (idx p') i (hidx p') hpi
  have hres:𝓍 p c (a p'):=hc p' (𝒥 _)
  have hb:b (idx p') % p < p:=𝔜 _ hpp.pos
  have hzero:𝓍 p (a p' + b (idx p')) 0:=by
    change (((p - b (idx p') % p) % p + b (idx p')) % p) = 0 % p
    rw [Nat.zero_mod,𝕿,Nat.mod_mod]
    calc
      ((p - b (idx p') % p) % p + b (idx p') % p) % p =
          ((p - b (idx p') % p) + b (idx p') % p) % p:=by
            rw [𝕿 (p - b (idx p') % p) (b (idx p') % p) p, 𝓺 hb]
      _ = 0:=by rw [𝕅 hb.le,Nat.mod_self]
  exact 𝓎.mp ((hres.add hshift.symm).trans hzero)
theorem n7 {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} (hd:∀ i,Squarefree (d i)) :
    jL d b ↔ qE d b :=
  ⟨oB,oC hd⟩
noncomputable def j6 {ι:Type*} [Fintype ι] (X:ℕ) (d b:ι → ℕ):Finset ℕ :=
  (𝒩 X (2 * X)).filter fun m=>∀ i,d i ∣ m + b i
theorem q7 {ι:Type*} [Fintype ι] (X:ℕ)
    (d b:ι → ℕ) {c:ℕ} (hc:c < bD d) (yD:∀ i,d i ∣ c + b i) :
    j6 X d b = dY X (bD d) c:=by
  classical
  ext m
  simp only [j6,dY,𝒞]
  rw [k7 d b yD,𝓍,𝓺 hc]
theorem nU {ι:Type*} [Fintype ι] (X:ℕ)
    {d b:ι → ℕ} (hd:∀ i,0 < d i) (h:¬ jL d b) :
    j6 X d b = ∅:=by
  classical
  apply 𝕢.mpr
  intro m hm
  exact h (zH hd (𝒞.mp hm).2)
theorem Nd {ι:Type*} [Fintype ι] (X:ℕ)
    {d b:ι → ℕ} (hd:∀ i,0 < d i) (h:jL d b) :
    |((j6 X d b).card:ℝ) - (X:ℝ) / (bD d:ℝ)| ≤ 2:=by
  obtain ⟨c,hc,yD⟩:=h
  rw [q7 X d b hc yD]
  exact vV X (kS hd) hc
theorem qo {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):Squarefree (bD d):=by
  have hq:0 < bD d:=kS fun i=>𝓰 (hd i).ne_zero
  apply Squarefree.squarefree_of_dvd (y:=primorial (bD d))
  · apply ē
    intro i _
    apply r5 (hd i)
    intro p hp hpi
    apply hp.dvd_primorial_iff.mpr
    exact 𝕎 hq (hpi.trans (𝔢 (𝒥 i)))
  · exact squarefree_primorial _
theorem DQ {m c a q:ℕ} (hq:0 < q)
    (hmc:𝓍 q m c) (hcop:¬ 𝓦 (c + a) q) (hlt:q < m + a) :
    ¬ 𝒯 (m + a):=by
  intro hp
  have hnq:𝓦 (m + a) q:=hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq hlt)
  apply hcop
  rw [Nat.coprime_iff_gcd_eq_one,← (hmc.add_right a).gcd_eq]
  exact hnq.gcd_eq_one
noncomputable def kA {ι:Type*} [Fintype ι] (d b:ι → ℕ):ℝ:=by
  classical
  exact if jL d b then (bD d:ℝ)⁻¹ else 0
theorem JG {ι:Type*} [Fintype ι] (X:ℕ)
    {d b:ι → ℕ} (hd:∀ i,0 < d i) :
    |((j6 X d b).card:ℝ) - (X:ℝ) * kA d b| ≤ 2:=by
  classical
  by_cases h:jL d b
  · simpa [kA,h,div_eq_mul_inv] using Nd X hd h
  · simp [kA,h,nU X hd h]
theorem Iv {ι:Type*} [Fintype ι]
    (X:ℕ) (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ) (b:ι → ℕ) :
    (∑ m ∈ 𝒩 X (2 * X),∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) =
      ∑ d ∈ s,A d * ((j6 X d b).card:ℝ):=by
  classical
  rw [𝓏]
  apply 𝒡 rfl
  intro d _
  rw [← 𝒺]
  simp only [j6,𝓂,nsmul_eq_mul,mul_comm]
theorem KO {ι:Type*} [Fintype ι]
    {X:ℕ} (hX:0 < X) (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ)
    (b:ι → ℕ) (hs:∀ d ∈ s,∀ i,0 < d i) :
    |average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) -
        ∑ d ∈ s,A d * kA d b| ≤
      2 / (X:ℝ) * ∑ d ∈ s,|A d|:=by
  classical
  have hXR:(0:ℝ) < X:=by exact_mod_cast hX
  have hexp:average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) -
      ∑ d ∈ s,A d * kA d b =
      (X:ℝ)⁻¹ * ∑ d ∈ s,A d * (((j6 X d b).card:ℝ) -
        (X:ℝ) * kA d b):=by
    unfold average
    rw [Iv]
    simp only [𝓊,𝒦,← 𝓈]
    apply 𝒡 rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp,abs_mul,abs_of_pos (inv_pos.mpr hXR)]
  have he:|∑ d ∈ s,A d * (((j6 X d b).card:ℝ) -
        (X:ℝ) * kA d b)| ≤ 2 * ∑ d ∈ s,|A d|:=by
    apply (𝕄 _ _).trans
    rw [𝒦]
    apply 𝒨
    intro d hd
    rw [abs_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (JG X (hs d hd)) (abs_nonneg _)
  calc
    _ ≤ (X:ℝ)⁻¹ * (2 * ∑ d ∈ s,|A d|):=mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hXR.le)
    _ = _:=by ring
def g4 (n Y:ℕ):Finset (Fin n → ℕ) :=
  (𝓥 (fun _:Fin n=>𝒶 1 Y)).filter fun d=>∏ i,d i ≤ Y
theorem AG (n Y:ℕ) :
    ((g4 (n + 1) Y).card:ℝ) ≤
      (Y:ℝ) * (harmonic Y:ℝ) ^ n:=by
  classical
  let B:=𝓥 (fun _:Fin n=>𝒶 1 Y)
  let A:(Fin n → ℕ) → Finset (Fin (n + 1) → ℕ) :=
    fun e=>(𝒶 1 (Y / ∏ i,e i)).image fun v=>Fin.cons v e
  have hsubset:g4 (n + 1) Y ⊆ B.biUnion A:=by
    intro d hd
    obtain ⟨KQ,hprod⟩:=𝒞.mp hd
    have WE:Fin.tail d ∈ B:=𝒰.mpr
      fun i=>(𝒰.mp KQ) i.succ
    have Ao:∀ i,0 < d i:=fun i=>(𝓇.mp
      (𝒰.mp KQ i)).1
    have WH:0 < ∏ i:Fin n,Fin.tail d i:=𝔔 fun i _=>Ao i.succ
    refine 𝔙.mpr ⟨Fin.tail d,WE,?_⟩
    apply 𝒱.mpr
    refine ⟨d 0,𝓇.mpr ⟨Ao 0,?_⟩,Fin.cons_self_tail d⟩
    apply (Nat.le_div_iff_mul_le WH).mpr
    simpa only [Fin.prod_univ_succ,Fin.tail] using hprod
  have hcard:(g4 (n + 1) Y).card ≤
      ∑ e ∈ B,Y / ∏ i,e i:=by
    calc
      _ ≤ (B.biUnion A).card:=𝓳 hsubset
      _ ≤ ∑ e ∈ B,(A e).card:=𝖈
      _ ≤ ∑ e ∈ B,(𝒶 1 (Y / ∏ i,e i)).card := 𝒨 fun _ _=>𝖕
      _ = _:=by simp only [𝖗,𝕬]
  calc
    ((g4 (n + 1) Y).card:ℝ) ≤
        ∑ e ∈ B,((Y / ∏ i,e i:ℕ):ℝ):=by exact_mod_cast hcard
    _ ≤ ∑ e ∈ B,(Y:ℝ) / ((∏ i,e i:ℕ):ℝ) := 𝒨 fun _ _=>Nat.cast_div_le
    _ = (Y:ℝ) * ∑ e ∈ B,∏ i,(e i:ℝ)⁻¹:=by
      simp only [div_eq_mul_inv,𝔚,𝕍,𝒦]
    _ = (Y:ℝ) * (harmonic Y:ℝ) ^ n:=by
      congr 1
      dsimp only [B]
      rw [Finset.sum_prod_piFinset _ (fun (_:Fin n) (a:ℕ)=>(a:ℝ)⁻¹)]
      simp only [𝔣,𝓁,𝓆]
      congr 1
      simp only [harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
theorem vW (n Y:ℕ) :
    ((g4 (n + 1) Y).card:ℝ) ≤
      (Y:ℝ) * (1 + 𝒜 (Y:ℝ)) ^ n:=by
  apply (AG n Y).trans
  apply mul_le_mul_of_nonneg_left _ (𝒲 Y)
  apply pow_le_pow_left₀ (by
    simp only [harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
    exact 𝒽 fun _ _=>inv_nonneg.mpr (𝒲 _))
  exact harmonic_le_one_add_log Y
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
theorem qQ {n X:ℕ} (hX:2 ≤ X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho)
    (m:ℕ) (hm:0 < m) (b:Fin n → ℕ) :
    aO X F m b =
      ∑ d ∈ g4 n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
        if ∀ i,d i ∣ m + b i then aV X F d else 0:=by
  classical
  rw [Ob hX cD m hm b,← 𝒺]
  symm
  apply 𝔉
  · intro d hd
    simp only [𝒞] at hd ⊢
    exact ⟨(𝒞.mp hd.1).1,hd.2⟩
  · intro d hd Uq
    by_contra hne
    simp only [𝒞] at hd
    obtain ⟨KQ,hdiv⟩:=hd
    have Ao:∀ i,0 < d i:=fun i =>
      (𝓇.mp (𝒰.mp KQ i)).1
    have hF:=(gY.mp hne).2
    have hp:∏ i,d i ≤ ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊ :=
      (𝔮 (𝓑 _).le).mpr (q5 hX cD Ao hF)
    exact Uq (𝒞.mpr ⟨𝒞.mpr ⟨KQ,hp⟩,hdiv⟩)
noncomputable def kT {n:ℕ} (X:ℕ) (F:(Fin n → ℝ) → ℝ)
    (rho:ℝ) (b:Fin n → ℕ):ℝ :=
  ∑ d ∈ g4 n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
    aV X F d * kA d b
theorem JH {n X:ℕ} (hX:2 ≤ X)
    {F:(Fin (n + 1) → ℝ) → ℝ} {rho M:ℝ} (cD:eo F rho)
    (hM:0 ≤ M) (hbound:∀ v,(∀ i,0 ≤ v i) → |F v| ≤ M)
    (b:Fin (n + 1) → ℕ) :
    |average X (fun m=>aO X F m b) - kT X F rho b| ≤
      2 * M / (X:ℝ) * ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊ *
       (1 + 𝒜 (⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊:ℝ)) ^ n:=by
  classical
  let Y:ℕ:=⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊
  let s:=g4 (n + 1) Y
  have hs:∀ d ∈ s,∀ i,0 < d i:=by
    intro d hd i
    exact (𝓇.mp (𝒰.mp (𝒞.mp hd).1 i)).1
  have heq:average X (fun m=>aO X F m b) =
      average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then aV X F d else 0):=by
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m hm
    exact qQ hX cD m
      (lt_trans (by omega:0 < X) (𝒪.mp hm).1) b
  rw [heq]
  have he:=KO (by omega:0 < X) s (aV X F) b hs
  have he':|average X (fun m=>∑ d ∈ s,if ∀ i,d i ∣ m + b i then aV X F d else 0) -
      kT X F rho b| ≤ 2 / (X:ℝ) * ∑ d ∈ s,|aV X F d|:=by
    convert he using 1
    congr 2
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m _
    apply 𝒡 rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have habs:∑ d ∈ s,|aV X F d| ≤ (s.card:ℝ) * M:=by
    calc
      _ ≤ ∑ _d ∈ s,M:=𝒨 fun d hd =>
        (uO X F d).trans (hbound _ (kP hX (hs d hd)))
      _ = _:=by simp
  have hcard:=vW n Y
  have hXR:(0:ℝ) < X:=by exact_mod_cast (by omega:0 < X)
  calc
    2 / (X:ℝ) * ∑ d ∈ s,|aV X F d| ≤
        2 / (X:ℝ) * ((s.card:ℝ) * M) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ 2 / (X:ℝ) * (((Y:ℝ) * (1 + 𝒜 (Y:ℝ)) ^ n) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM) (by positivity)
    _ = _:=by ring
theorem vE {n X:ℕ} (hX:2 ≤ X)
    (hlog:1 ≤ 𝒜 (X:ℝ)) {F:(Fin (n + 1) → ℝ) → ℝ} {rho M:ℝ}
    (i7:0 ≤ rho) (cD:eo F rho) (hM:0 ≤ M)
    (hbound:∀ v,(∀ i,0 ≤ v i) → |F v| ≤ M) (b:Fin (n + 1) → ℕ) :
    |average X (fun m=>aO X F m b) - kT X F rho b| ≤
      (2 * M * (1 + rho) ^ n) * (𝒜 (X:ℝ)) ^ n * 𝒤 (-(1 - rho) * 𝒜 (X:ℝ)):=by
  let L:=𝒜 (X:ℝ)
  let Y:ℕ:=⌊𝒤 (rho * L)⌋₊
  have hL:0 ≤ L:=le_trans (by norm_num) hlog
  have hY:1 ≤ Y:=(𝔮 (𝓑 _).le).mpr
    (by simpa using Real.one_le_exp_iff.mpr (mul_nonneg i7 hL))
  have XF:(0:ℝ) < Y:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hY)
  have hfloor:(Y:ℝ) ≤ 𝒤 (rho * L):=𝔨 (𝓑 _).le
  have Yn:𝒜 (Y:ℝ) ≤ rho * L:=by
    simpa only [𝖏] using 𝓋 XF hfloor
  have XG:0 ≤ 𝒜 (Y:ℝ):=𝒬 (by exact_mod_cast hY)
  have W8:1 + 𝒜 (Y:ℝ) ≤ (1 + rho) * L:=by nlinarith
  have hXR:(0:ℝ) < X:=by exact_mod_cast (by omega:0 < X)
  apply (JH hX cD hM hbound b).trans
  calc
    2 * M / (X:ℝ) * (Y:ℝ) * (1 + 𝒜 (Y:ℝ)) ^ n ≤
        2 * M / (X:ℝ) * 𝒤 (rho * L) * ((1 + rho) * L) ^ n:=by
      gcongr
    _ = (2 * M * (1 + rho) ^ n) * L ^ n * 𝒤 (-(1 - rho) * L):=by
      rw [show -(1 - rho) * L = rho * L - L by ring,Real.exp_sub,𝔶 hXR]
      rw [mul_pow]
      ring
def nP (n Y q:ℕ):Finset (Fin n → ℕ) :=
  (𝓥 (fun _:Fin n=>𝒶 1 Y)).filter
    fun d=>(∀ i,Squarefree (d i)) ∧ bD d = q
theorem FH {q:ℕ} (hq:Squarefree q) :
    q.divisors.card = 2 ^ q.primeFactors.card:=by
  rw [Nat.card_divisors hq.ne_zero]
  calc
    _ = ∏ _p ∈ q.primeFactors,(2:ℕ):=by
      apply 𝓄 rfl
      intro p hp
      have h:=𝓧.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hq h.1 h.2.1]
    _ = _:=by simp
theorem Cv (n Y q:ℕ) (hq:0 < q) :
    (nP n Y q).card ≤ (q.divisors.card) ^ n:=by
  classical
  calc
    _ ≤ (𝓥 (fun _:Fin n=>q.divisors)).card:=by
      apply 𝓳
      intro d hd
      have hd':=(𝒞.mp hd).2
      apply 𝒰.mpr
      intro i
      apply 𝓯.mpr
      exact ⟨hd'.2 ▸ 𝔢 (𝒥 i),hq.ne'⟩
    _ = _:=by simp
theorem yF (n Y q:ℕ) (hq:Squarefree q) :
    (nP n Y q).card ≤ (2 ^ n) ^ q.primeFactors.card:=by
  have h:=Cv n Y q (𝓰 hq.ne_zero)
  rw [FH hq,← pow_mul,𝔑,pow_mul] at h
  exact h
def jY {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ):Prop :=
  ∃ c < bD d,(∀ i,d i ∣ c + b i) ∧ 𝓦 (c + a) (bD d)
noncomputable def f9 {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ):ℝ:=by
  classical
  exact if jY d b a then ((bD d).totient:ℝ)⁻¹ else 0
noncomputable def gQ (X H q:ℕ):NNReal :=
  ((𝓴 (H + 1)) ×ˢ (𝓴 q)).sup fun ac =>
    if 𝓦 (ac.2 + ac.1) q then
      𝕗 (|(∑ m ∈ dY X q ac.2,theta (m + ac.1)) - (X:ℝ) / q.totient|)
        (abs_nonneg _) else 0
theorem Qo {X H q a c:ℕ} (ha:a ≤ H) (hc:c < q)
    (hcop:𝓦 (c + a) q) :
    |(∑ m ∈ dY X q c,theta (m + a)) - (X:ℝ) / q.totient| ≤
      (gQ X H q:ℝ):=by
  have hm:(a,c) ∈ (𝓴 (H + 1)) ×ˢ (𝓴 q):=by simp; omega
  have h:=𝔪 (f:=fun ac:ℕ × ℕ =>
    if 𝓦 (ac.2 + ac.1) q then
      𝕗 (|(∑ m ∈ dY X q ac.2,theta (m + ac.1)) -
        (X:ℝ) / q.totient|) (abs_nonneg _) else 0) hm
  have hr:=ă.mpr h
  simpa only [Prod.fst,Prod.snd,if_pos hcop,ġ,gQ] using hr
theorem oT {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} {a c:ℕ} (hc:c < bD d)
    (yD:∀ i,d i ∣ c + b i) :
    jY d b a ↔ 𝓦 (c + a) (bD d):=by
  constructor
  · rintro ⟨c',hc',WI,WJ⟩
    have hmod:=(k7 d b yD c').mp WI
    change c' % bD d = c % bD d at hmod
    rw [𝓺 hc',𝓺 hc] at hmod
    simpa [hmod] using WJ
  · intro hcop
    exact ⟨c,hc,yD,hcop⟩
theorem uW {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} {a:ℕ} (h:jY d b a):jL d b:=by
  obtain ⟨c,hc,hs,_⟩:=h
  exact ⟨c,hc,hs⟩
theorem JI {ι:Type*} [Fintype ι]
    {X H a:ℕ} {d b:ι → ℕ} (hd:∀ i,0 < d i)
    (hmod:bD d ≤ X) (ha:a ≤ H) :
    |(∑ m ∈ j6 X d b,theta (m + a)) - (X:ℝ) * f9 d b a| ≤
      (gQ X H (bD d):ℝ):=by
  classical
  by_cases h:jL d b
  · obtain ⟨c,hc,yD⟩:=h
    by_cases hcop:𝓦 (c + a) (bD d)
    · rw [q7 X d b hc yD,f9,
        if_pos ((oT hc yD).mpr hcop)]
      simpa only [div_eq_mul_inv] using Qo (X:=X) ha hc hcop
    · have hr:¬ jY d b a :=
        fun hr=>hcop ((oT hc yD).mp hr)
      have hz:∑ m ∈ j6 X d b,theta (m + a) = 0:=by
        apply 𝔘
        intro m hm
        obtain ⟨hmX,Ur⟩:=𝒞.mp hm
        have YB:=(𝒪.mp hmX).1
        have hn:=DQ (kS hd)
          ((k7 d b yD m).mp Ur) hcop (by omega)
        simp [theta,hn]
      simp only [hz,f9,if_neg hr,mul_zero,sub_zero,abs_zero]
      exact 𝔈 _
  · rw [nU X hd h]
    have hr:¬ jY d b a:=fun hr=>h (uW hr)
    simp only [Finset.sum_empty,f9,if_neg hr,mul_zero,sub_zero,abs_zero]
    exact 𝔈 _
def Bn {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ):Prop :=
  qE d b ∧ ∀ p,𝒯 p → p ∣ bD d →
    ∀ i,p ∣ d i → ¬ 𝓍 p (b i) a
theorem pW {ι:Type*} [Fintype ι]
    {d b:ι → ℕ} {a:ℕ} (hd:∀ i,Squarefree (d i)) :
    jY d b a ↔ Bn d b a:=by
  constructor
  · intro h
    refine ⟨oB (uW h),?_⟩
    obtain ⟨c,_,yD,hcop⟩:=h
    intro p hp hpq i hpi hba
    have hcb:𝓍 p (c + b i) 0:=𝓎.mpr (hpi.trans (yD i))
    have hca:p ∣ c + a:=𝓎.mp ((hba.add_left c).symm.trans hcb)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hca hpq) hcop
  · rintro ⟨hlocal,WK⟩
    obtain ⟨c,hc,yD⟩:=oC hd hlocal
    refine ⟨c,hc,yD,?_⟩
    by_contra hcop
    obtain ⟨p,hp,Xn,hpq⟩:=𝒯.not_coprime_iff_dvd.mp hcop
    obtain ⟨i,_,hpi⟩:=(hp.prime.dvd_finsetProd_iff d).mp
      (hpq.trans (q6 d))
    apply WK p hp hpq i hpi
    have hcb:𝓍 p (c + b i) 0:=𝓎.mpr (hpi.trans (yD i))
    have hca:𝓍 p (c + a) 0:=𝓎.mpr Xn
    exact 𝕺 (𝕸 c) (hcb.trans hca.symm)
theorem Iw {ι:Type*} [Fintype ι]
    (X a:ℕ) (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ) (b:ι → ℕ) :
    (∑ m ∈ 𝒩 X (2 * X),
      (∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) * theta (m + a)) =
      ∑ d ∈ s,A d * ∑ m ∈ j6 X d b,theta (m + a):=by
  classical
  simp only [𝓛,ite_mul,zero_mul]
  rw [𝓏]
  apply 𝒡 rfl
  intro d _
  rw [← 𝒺,← 𝒦]
  rfl
theorem BW {ι:Type*} [Fintype ι]
    {X H a:ℕ} (hX:0 < X) (ha:a ≤ H)
    (s:Finset (ι → ℕ)) (A:(ι → ℕ) → ℝ) (b:ι → ℕ)
    (hs:∀ d ∈ s,(∀ i,0 < d i) ∧ bD d ≤ X) :
    |average X (fun m =>
        (∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) * theta (m + a)) -
      ∑ d ∈ s,A d * f9 d b a| ≤
      (X:ℝ)⁻¹ * ∑ d ∈ s,|A d| * (gQ X H (bD d):ℝ):=by
  classical
  have hXR:(0:ℝ) < X:=by exact_mod_cast hX
  have hexp:average X (fun m =>
      (∑ d ∈ s,if ∀ i,d i ∣ m + b i then A d else 0) * theta (m + a)) -
        ∑ d ∈ s,A d * f9 d b a =
      (X:ℝ)⁻¹ * ∑ d ∈ s,A d * ((∑ m ∈ j6 X d b,theta (m + a)) -
        (X:ℝ) * f9 d b a):=by
    unfold average
    rw [Iw]
    let T:(ι → ℕ) → ℝ:=fun d=>∑ m ∈ j6 X d b,theta (m + a)
    change (∑ d ∈ s,A d * T d) / X - (∑ d ∈ s,A d * f9 d b a) =
      (X:ℝ)⁻¹ * ∑ d ∈ s,A d * (T d - (X:ℝ) * f9 d b a)
    rw [𝓊,𝒦,← 𝓈]
    apply 𝒡 rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp,abs_mul,abs_of_pos (inv_pos.mpr hXR)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXR.le)
  apply (𝕄 _ _).trans
  apply 𝒨
  intro d hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (JI (hs d hd).1 (hs d hd).2 ha)
    (abs_nonneg _)
theorem yI (n Y:ℕ) (s:Finset (Fin n → ℕ))
    (E:ℕ → ℝ) (hE:∀ q,0 ≤ E q)
    (KQ:∀ d ∈ s,∀ i,d i ∈ 𝒶 1 Y)
    (hsq:∀ d ∈ s,∀ i,Squarefree (d i))
    (hmod:∀ d ∈ s,bD d ≤ Y) :
    (∑ d ∈ s,E (bD d)) ≤
      ∑ q ∈ 𝒶 1 Y,if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card:ℕ):ℝ) * E q else 0:=by
  classical
  have hmap:∀ d ∈ s,bD d ∈ 𝒶 1 Y:=by
    intro d hd
    exact 𝓇.mpr ⟨kS
      (fun i=>(𝓇.mp (KQ d hd i)).1),hmod d hd⟩
  rw [← 𝕯 hmap]
  apply 𝒨
  intro q YC
  let T:=s.filter fun d=>bD d = q
  have hT:T ⊆ nP n Y q:=by
    intro d hd
    obtain ⟨hds,hdq⟩:=𝒞.mp hd
    simp only [nP,𝒞,𝒰]
    exact ⟨KQ d hds,hsq d hds,hdq⟩
  have heq:(∑ d ∈ T,E (bD d)) = (T.card:ℝ) * E q:=by
    calc
      _ = ∑ _d ∈ T,E q:=𝒡 rfl fun d hd=>by
        rw [(𝒞.mp hd).2]
      _ = _:=by simp
  change (∑ d ∈ T,E (bD d)) ≤ _
  rw [heq]
  by_cases hq:Squarefree q
  · rw [if_pos hq]
    have hcard:=(𝓳 hT).trans (yF n Y q hq)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hE q)
  · rw [if_neg hq]
    have hT0:T = ∅:=by
      apply 𝕢.mpr
      intro d hd
      obtain ⟨hds,hdq⟩:=𝒞.mp hd
      exact hq (hdq ▸ qo (hsq d hds))
    simp [hT0]
def qu (n Y:ℕ):Finset (Fin n → ℕ) :=
  (g4 n Y).filter fun d=>∀ i,Squarefree (d i)
theorem sO {n X:ℕ} (hX:2 ≤ X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho)
    (m:ℕ) (hm:0 < m) (b:Fin n → ℕ) :
    aO X F m b =
      ∑ d ∈ qu n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
        if ∀ i,d i ∣ m + b i then aV X F d else 0:=by
  classical
  rw [qQ hX cD m hm b]
  symm
  apply 𝔉 (𝕖 _ _)
  intro d hd hnot
  have hz:aV X F d = 0:=by
    by_contra hne
    exact hnot (𝒞.mpr ⟨hd,(gY.mp hne).1⟩)
  simp only [hz,ite_self]
noncomputable def lU {n:ℕ} (X:ℕ)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ) (b:Fin n → ℕ) (a:ℕ):ℝ :=
  ∑ d ∈ qu n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
    aV X F d * f9 d b a
theorem QW {X:ℕ} (hX:2 ≤ X) {rho:ℝ} (qG:rho ≤ 1) :
    ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊ ≤ X:=by
  have hXR:(0:ℝ) < X:=by exact_mod_cast (by omega:0 < X)
  apply Nat.floor_le_of_le
  calc
    𝒤 (rho * 𝒜 (X:ℝ)) ≤ 𝒤 (𝒜 (X:ℝ)):=by
      apply 𝓡.mpr
      nlinarith [b9 hX]
    _ = _:=𝔶 hXR
theorem LY {n X H a:ℕ} (hX:2 ≤ X) (ha:a ≤ H)
    {F:(Fin n → ℝ) → ℝ} {rho M:ℝ} (qG:rho ≤ 1)
    (cD:eo F rho) (hM:0 ≤ M)
    (hbound:∀ v,(∀ i,0 ≤ v i) → |F v| ≤ M) (b:Fin n → ℕ) :
    |average X (fun m=>aO X F m b * theta (m + a)) -
      lU X F rho b a| ≤
      M / (X:ℝ) * ∑ q ∈ 𝒶 1 ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊,
        if Squarefree q then (((2 ^ n) ^ q.primeFactors.card:ℕ):ℝ) *
          (gQ X H q:ℝ) else 0:=by
  classical
  let Y:ℕ:=⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊
  let s:=qu n Y
  have KQ:∀ d ∈ s,∀ i,d i ∈ 𝒶 1 Y:=by
    intro d hd i
    exact 𝒰.mp (𝒞.mp (𝒞.mp hd).1).1 i
  have hpos:∀ d ∈ s,∀ i,0 < d i:=fun d hd i=>(𝓇.mp (KQ d hd i)).1
  have hsq:∀ d ∈ s,∀ i,Squarefree (d i):=fun d hd=>(𝒞.mp hd).2
  have hmod:∀ d ∈ s,bD d ≤ Y:=by
    intro d hd
    exact (O1 (hpos d hd)).trans (𝒞.mp (𝒞.mp hd).1).2
  have hs:∀ d ∈ s,(∀ i,0 < d i) ∧ bD d ≤ X :=
    fun d hd=>⟨hpos d hd,(hmod d hd).trans (QW hX qG)⟩
  have he:=BW (by omega:0 < X) ha s (aV X F) b hs
  have hexp:average X (fun m=>aO X F m b * theta (m + a)) =
      average X (fun m=>(∑ d ∈ s,if ∀ i,d i ∣ m + b i then
        aV X F d else 0) * theta (m + a)):=by
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m hm
    dsimp only
    rw [sO hX cD m (by
      have:=(𝒪.mp hm).1
      omega) b]
  rw [hexp]
  have he':|average X (fun m=>(∑ d ∈ s,if ∀ i,d i ∣ m + b i then
        aV X F d else 0) * theta (m + a)) - lU X F rho b a| ≤
      (X:ℝ)⁻¹ * ∑ d ∈ s,|aV X F d| *
        (gQ X H (bD d):ℝ):=by
    convert he using 1
    congr 2
    unfold average
    congr 1
    apply 𝒡 rfl
    intro m _
    dsimp only
    congr 1
    apply 𝒡 rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have hcoeff:∑ d ∈ s,|aV X F d| *
      (gQ X H (bD d):ℝ) ≤
      M * ∑ d ∈ s,(gQ X H (bD d):ℝ):=by
    rw [𝒦]
    apply 𝒨
    intro d hd
    exact mul_le_mul_of_nonneg_right
      ((uO X F d).trans (hbound _ (kP hX (hpos d hd))))
      (𝔈 _)
  have V8:=yI n Y s
    (fun q=>(gQ X H q:ℝ)) (fun q=>𝔈 _) KQ hsq hmod
  calc
    (X:ℝ)⁻¹ * ∑ d ∈ s,|aV X F d| *
        (gQ X H (bD d):ℝ) ≤
      (X:ℝ)⁻¹ * (M * ∑ d ∈ s,(gQ X H (bD d):ℝ)) :=
        mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ ≤ (X:ℝ)⁻¹ * (M * ∑ q ∈ 𝒶 1 Y,if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card:ℕ):ℝ) * (gQ X H q:ℝ) else 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V8 hM) (by positivity)
    _ = _:=by ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def qB {j:ℕ} (t:Fin j → ℝ):ℝ:=∑ i,t i
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def alpha (lambda:ℝ) (j:ℕ):ℝ:=lambda^j / j.factorial
noncomputable def f8 {j:ℕ} (f:(Fin (j+1) → ℝ) → ℝ)
    (t:Fin j → ℝ):ℝ:=∫ u:ℝ,f (Fin.snoc t u)
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def fG {j:ℕ} (f:(Fin j → ℝ) → ℝ):ℝ:=∫ t,f t^2
noncomputable def lZ (lambda:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ):ℝ :=
  ∑ j ∈ 𝓴 (k+1),alpha lambda j * fG (f j)
noncomputable def Oc (lambda:ℝ) (k:ℕ)
    (f:(j:ℕ) → (Fin j → ℝ) → ℝ):ℝ :=
  lambda * ∑ j ∈ 𝓴 (k+1),alpha lambda j *
    fG (fun t=>f j t + f8 (f (j+1)) t)
@[simp] theorem Wz (j:ℕ):fG (0:(Fin j → ℝ) → ℝ) = 0:=by
  simp [fG]
@[simp] theorem Ue (j:ℕ) :
    f8 (0:(Fin (j+1) → ℝ) → ℝ) = 0:=by
  funext t
  simp [f8]
def g3 {j:ℕ} (f:(Fin j → ℝ) → ℝ):Prop :=
  ∀ (e:Equiv.Perm (Fin j)) (t:Fin j → ℝ),f (t ∘ e) = f t
def aP (j:ℕ) (tau:ℝ):Set (Fin j → ℝ) :=
  {t | (∀ i,0 < t i) ∧ qB t < tau}
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem vX {j:ℕ} {f:(Fin (j+1) → ℝ) → ℝ}
    (hf:ŀ f ⊆ {t | ∀ i,0 < t i}) (t:Fin j → ℝ) :
    f8 f t = ∫ u in Ici (0:ℝ),f (Fin.snoc t u):=by
  unfold f8
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu:u ∈ Ici (0:ℝ)
  · rw [𝓔 hu]
  · rw [𝓌 hu]
    by_contra hn
    apply hu
    change 0 ≤ u
    simpa only [Fin.snoc_last] using (hf hn (Fin.last j)).le
def dN (tau:ℝ) (k:ℕ) (f:(j:ℕ) → (Fin j → ℝ) → ℝ):Prop :=
  0 < k ∧
  (∀ j,j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j) ⊆ aP j tau ∧ g3 (f j)) ∧
  (∀ j,k < j → f j = 0)
def gT (k n:ℕ):ℕ:=(ĕ ^ k) n
theorem LZ (k:ℕ):gT k 1 = 1:=by
  exact (𝔴.pow).1
theorem vY (k n:ℕ) :
    gT (k+1) n = ∑ d ∈ n.divisors,gT k d:=by
  simp only [gT,pow_succ,Ę]
theorem JK (k:ℕ) {p:ℕ} (hp:𝒯 p) :
    gT k p = k:=by
  induction k with
  | zero=>simp [gT,hp.ne_one]
  | succ k ih =>
    rw [vY,hp.divisors]
    simp [hp.ne_one.symm,LZ,ih,Nat.add_comm]
theorem Cw (k:ℕ) {q:ℕ} (hq:Squarefree q) :
    gT k q = k ^ q.primeFactors.card:=by
  rw [gT,← 𝕰
    (𝔴.pow) hq]
  calc
    _ = ∏ p ∈ q.primeFactors,k:=𝓄 rfl fun p hp =>
      JK k (𝓲 hp)
    _ = _:=by simp
theorem JL (f:ℕ → ℝ) (hf:∀ n,0 ≤ f n) (Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,(∑ d ∈ q.divisors,f d) / (q:ℝ)) ≤
      (∑ d ∈ 𝒶 1 Q,f d / (d:ℝ)) * (harmonic Q:ℝ):=by
  classical
  let s:=(𝒶 1 Q).sigma fun q=>q.divisors
  let t:=(𝒶 1 Q) ×ˢ (𝒶 1 Q)
  let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x=>(x.2,x.1/x.2)
  have V9:∀ x ∈ s,e x ∈ t:=by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩:=𝕳.mp hx
    obtain ⟨hq1,Vm⟩:=𝓇.mp hq
    obtain ⟨hdq,hq0⟩:=𝓯.mp hd
    have hd0:0 < d:=Nat.pos_of_dvd_of_pos hdq hq1
    have Wa:d ≤ q:=𝕎 hq1 hdq
    have VO:0 < q/d:=Nat.div_pos Wa hd0
    exact 𝓹.mpr ⟨𝓇.mpr ⟨hd0,Wa.trans Vm⟩,
      𝓇.mpr ⟨VO,(ģ q d).trans Vm⟩⟩
  have Wb:ğ e s:=by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:=𝕳.mp hx
    obtain ⟨hq',hd'⟩:=𝕳.mp hy
    have hed:d = d':=congrArg Prod.fst he
    have heq:q/d = q'/d':=congrArg Prod.snd he
    have hdq:d ∣ q:=(𝓯.mp hd).1
    have Xo:d' ∣ q':=(𝓯.mp hd').1
    have hqq:q = q':=by
      rw [← Ĉ hdq,← Ĉ Xo,heq,hed]
    subst d'
    subst q'
    rfl
  have hsum:(∑ q ∈ 𝒶 1 Q,(∑ d ∈ q.divisors,f d) / (q:ℝ)) =
      ∑ x ∈ s,f (e x).1 / (e x).1 / (e x).2:=by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply 𝒡 rfl
    intro q hq
    rw [𝓊]
    apply 𝒡 rfl
    intro d hd
    have hdq:=(𝓯.mp hd).1
    dsimp only [e]
    rw [div_div,← 𝔃,Nat.mul_div_cancel' hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e,f x.1 / (x.1:ℝ) / (x.2:ℝ):=by
      rw [𝕌 Wb]
    _ ≤ ∑ x ∈ t,f x.1 / (x.1:ℝ) / (x.2:ℝ) := 𝒼 (Finset.image_subset_iff.mpr V9)
        (fun x _ _=>div_nonneg (div_nonneg (hf _) (𝒲 _)) (𝒲 _))
    _ = _:=by
      simp only [t,Finset.sum_product,div_eq_mul_inv,𝓛,𝒦,
        harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
      rw [𝓏]
theorem vF (k Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,(gT k q:ℝ) / (q:ℝ)) ≤
      (harmonic Q:ℝ) ^ k:=by
  induction k with
  | zero =>
    by_cases hQ:Q = 0
    · subst Q; simp
    · have hQ1:1 ≤ Q:=Nat.one_le_iff_ne_zero.mpr hQ
      simp [gT,ė,ite_div,hQ1]
  | succ k ih =>
    have h:=JL (fun n=>(gT k n:ℝ))
      (fun n=>𝒲 _) Q
    simp only [vY,Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc,𝕀,𝕁,𝔒]
      exact 𝒽 fun _ _=>inv_nonneg.mpr (𝒲 _))
theorem oD (T Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,if Squarefree q then (T:ℝ)^q.primeFactors.card / q else 0) ≤
      (harmonic Q:ℝ)^T:=by
  classical
  apply (𝒨 (g:=fun q=>(gT T q:ℝ)/(q:ℝ)) ?_).trans
    (vF T Q)
  intro q _
  split_ifs with hq
  · rw [Cw T hq,𝕶]
  · positivity
theorem KR {q:ℕ} (hq:Squarefree q) :
    q ≤ 2 ^ q.primeFactors.card * q.totient:=by
  rw [𝕧,𝓠 hq, İ (𝓰 hq.ne_zero),one_mul]
  calc
    q = ∏ p ∈ q.primeFactors,p:=(𝓠 hq).symm
    _ ≤ ∏ p ∈ q.primeFactors,2 * (p-1):=by
      apply 𝕕
      intro p hp
      have:=(𝓲 hp).two_le
      omega
    _ = _:=by rw [𝓒,𝔣]
theorem FU (K Q:ℕ) (E:ℕ → ℝ) (hE:∀ q,0 ≤ E q)
    {X L:ℝ} (hX:0 ≤ X) (hL:0 ≤ L)
    (hb:∀ q ∈ 𝒶 1 Q,Squarefree q →
      E q ≤ X/(q:ℝ) * (L + 2^q.primeFactors.card)) :
    (∑ q ∈ 𝒶 1 Q,if Squarefree q then (K:ℝ)^q.primeFactors.card * E q else 0)^2 ≤
      (∑ q ∈ 𝒶 1 Q,E q) * X *
        (L * (harmonic Q:ℝ)^(K^2) + (harmonic Q:ℝ)^(2*K^2)):=by
  classical
  let s:=𝒶 1 Q
  let w:ℕ → ℝ:=fun q=>if Squarefree q then (K:ℝ)^q.primeFactors.card else 0
  have hcs:=𝕴 s (fun q=>𝓓 (E q))
    (fun q=>w q * 𝓓 (E q))
  have heq1:∀ q,𝓓 (E q) * (w q * 𝓓 (E q)) = w q * E q:=by
    intro q
    calc
      _ = w q * (𝓓 (E q))^2:=by ring
      _ = _:=by rw [𝕲 (hE q)]
  simp only [heq1,mul_pow,𝕲 (hE _)] at hcs
  have EH:(∑ q ∈ s,w q ^ 2 * E q) ≤
      X * (L * (harmonic Q:ℝ)^(K^2) + (harmonic Q:ℝ)^(2*K^2)):=by
    have hterm:∀ q ∈ s,w q^2 * E q ≤
        X * (L * (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)):=by
      intro q hq
      have S8:(0:ℝ) < q:=by exact_mod_cast (𝓇.mp hq).1
      by_cases hsq:Squarefree q
      · simp only [w,if_pos hsq]
        calc
          _ ≤ ((K:ℝ)^q.primeFactors.card)^2 * (X/(q:ℝ) * (L+2^q.primeFactors.card)) :=
            mul_le_mul_of_nonneg_left (hb q hq hsq) (sq_nonneg _)
          _ = _:=by
            rw [𝔃,𝖄,𝕶,mul_pow,← pow_mul,𝔑,
              pow_mul]
            ring
      · simp [w,hsq]
    calc
      _ ≤ ∑ q ∈ s,X * (L *
          (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)) := 𝒨 hterm
      _ = X * (L * (∑ q ∈ s,if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card/q else 0) +
          ∑ q ∈ s,if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card/q else 0):=by
        simp only [𝒦,𝒻,mul_add]
      _ ≤ _:=mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (oD (K^2) Q) hL)
          (oD (2*K^2) Q)) hX
  have WL:0 ≤ ∑ q ∈ s,E q:=𝒽 fun q _=>hE q
  have h:=hcs.trans (mul_le_mul_of_nonneg_left EH WL)
  simp only [w,ite_mul,zero_mul] at h
  simpa only [mul_assoc] using h
theorem KV {X H q a c:ℕ} (hX:1 ≤ X) (hq:0 < q)
    (hqX:q ≤ X) (ha:a ≤ H) (hc:c < q) (hsq:Squarefree q) :
    |(∑ m ∈ dY X q c,theta (m+a)) - (X:ℝ)/q.totient| ≤
      (X:ℝ)/(q:ℝ) * (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card):=by
  have S8:(0:ℝ) < q:=by exact_mod_cast hq
  have Xp:(0:ℝ) < q.totient:=by exact_mod_cast 𝖁.mpr hq
  have hXq:(1:ℝ) ≤ (X:ℝ)/q:=(le_div_iff₀ S8).mpr (by simpa using (show (q:ℝ) ≤ X by exact_mod_cast hqX))
  have UG:(1:ℝ) ≤ 2*X+H:=by exact_mod_cast (show 1 ≤ 2*X+H by omega)
  have hlog:0 ≤ 𝒜 (2*X+H):=𝒬 UG
  have Wd:∀ m ∈ dY X q c,theta (m+a) ≤ 𝒜 (2*X+H):=by
    intro m hm
    have Uj:=(𝒪.mp (𝒞.mp hm).1).2
    by_cases hp:𝒯 (m+a)
    · rw [theta,if_pos hp]
      exact 𝓋 (by exact_mod_cast hp.pos) (by exact_mod_cast (show m+a ≤ 2*X+H by omega))
    · simpa [theta,hp]
  have hsum:(∑ m ∈ dY X q c,theta (m+a)) ≤
      3 * ((X:ℝ)/q) * 𝒜 (2*X+H):=by
    calc
      _ ≤ ∑ m ∈ dY X q c,𝒜 (2*X+H):=𝒨 Wd
      _ = ((dY X q c).card:ℝ) * 𝒜 (2*X+H):=by simp
      _ ≤ ((X:ℝ)/q+2) * 𝒜 (2*X+H):=by
        apply mul_le_mul_of_nonneg_right _ hlog
        have hh:=(abs_le.mp (vV X hq hc)).2
        linarith
      _ ≤ _:=mul_le_mul_of_nonneg_right (by linarith) hlog
  have Xq:(X:ℝ)/q.totient ≤ (X:ℝ)/q * (2:ℝ)^q.primeFactors.card:=by
    have ht:(q:ℝ) ≤ (2:ℝ)^q.primeFactors.card * q.totient:=by
      exact_mod_cast KR hsq
    apply (div_le_iff₀ Xp).mpr
    have hx:=mul_le_mul_of_nonneg_left ht (show 0 ≤ (X:ℝ)/q by positivity)
    field_simp at hx ⊢
    nlinarith
  calc
    _ ≤ (∑ m ∈ dY X q c,theta (m+a)) + (X:ℝ)/q.totient:=by
      have hs0:0 ≤ ∑ m ∈ dY X q c,theta (m+a) := 𝒽 fun m _=>theta_nonneg (m+a)
      have ht0:0 ≤ (X:ℝ)/q.totient:=by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    _ ≤ 3 * ((X:ℝ)/q) * 𝒜 (2*X+H) + (X:ℝ)/q * 2^q.primeFactors.card :=
      add_le_add hsum Xq
    _ = _:=by ring
theorem Qr {X H q:ℕ} (hX:1 ≤ X) (hq:0 < q)
    (hqX:q ≤ X) (hsq:Squarefree q) :
    (gQ X H q:ℝ) ≤
      (X:ℝ)/(q:ℝ) * (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card):=by
  have hnonneg:0 ≤ (X:ℝ)/(q:ℝ) *
      (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card):=by
    have:0 ≤ 𝒜 (2*X+H):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H by omega))
    positivity
  change gQ X H q ≤ 𝕗 _ hnonneg
  apply Ģ
  rintro ⟨a,c⟩ hac
  have ha:a ≤ H:=by simpa using (𝓹.mp hac).1
  have hc:c < q:=𝓖.mp (𝓹.mp hac).2
  dsimp only
  split_ifs
  · exact KV hX hq hqX ha hc hsq
  · exact zero_le
noncomputable def eO (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
  ∑ n ∈ (𝒩 L U).filter (fun n=>n % q = c),f n
noncomputable def kG (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
  eO f 0 Y q c
theorem nV (f:ℕ → ℝ) {L U:ℕ} (hLU:L ≤ U) (q c:ℕ) :
    kG f U q c - kG f L q c = eO f L U q c:=by
  classical
  have hunion:𝒩 0 U = 𝒩 0 L ∪ 𝒩 L U:=by
    ext n
    simp only [𝒪,Finset.mem_union]
    omega
  have hd:Disjoint ((𝒩 0 L).filter fun n=>n % q = c)
      ((𝒩 L U).filter fun n=>n % q = c):=by
    apply 𝖔.mpr
    intro n hn hm
    have hl:=(𝒪.mp (𝒞.mp hn).1).2
    have hu:=(𝒪.mp (𝒞.mp hm).1).1
    omega
  simp only [kG,eO,hunion,Finset.filter_union,Finset.sum_union hd]
  ring
theorem F3 (f:ℕ → ℝ) (X q a:ℕ) {c:ℕ} (hc:c < q) :
    (∑ m ∈ dY X q c,f (m+a)) =
      eO f (X+a) (2*X+a) q ((c+a)%q):=by
  classical
  apply Finset.sum_bij (fun m _=>m+a)
  · intro m hm
    obtain ⟨hm,hmc⟩:=𝒞.mp hm
    obtain ⟨U7,Uj⟩:=𝒪.mp hm
    apply 𝒞.mpr
    refine ⟨𝒪.mpr ⟨by omega,by omega⟩,?_⟩
    have hh:𝓍 q m c:=by
      change m % q = c % q
      rw [hmc,𝓺 hc]
    exact hh.add_right a
  · intro m _ n _ heq
    omega
  · intro n hn
    obtain ⟨hn,hnc⟩:=𝒞.mp hn
    obtain ⟨YH,YI⟩:=𝒪.mp hn
    have ha:a ≤ n:=by omega
    refine ⟨n-a,𝒞.mpr ⟨𝒪.mpr ⟨by omega,by omega⟩,?_⟩, 𝕅 ha⟩
    have hh:𝓍 q ((n-a)+a) (c+a):=by
      change ((n-a)+a) % q = (c+a) % q
      simpa only [𝕅 ha] using hnc
    have hhc:=ľ a hh
    simpa only [𝓍,𝓺 hc] using hhc
  · intro m _
    rfl
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem Cz (n:ℕ):theta n ≤ 𝒧 n:=by
  by_cases hn:𝒯 n
  · simp [theta,hn,𝓽 hn]
  · simp [theta,hn]
theorem JM (Y:ℕ) :
    (∑ n ∈ 𝒩 0 Y,(𝒧 n - theta n)) =
      Chebyshev.psi Y - Chebyshev.theta Y:=by
  simp only [𝓈,Chebyshev.psi,Chebyshev.theta,𝕷,
    theta,𝒺]
theorem Ek (f:ℕ → ℝ) (hf:∀ n,0 ≤ f n) (L U q c:ℕ) :
    0 ≤ eO f L U q c:=𝒽 fun n _=>hf n
theorem DU {U:ℕ} (hU:1 ≤ U) (L q c:ℕ) :
    |eO 𝒧 L U q c - eO theta L U q c| ≤
      2 * 𝓓 U * 𝒜 U:=by
  have hdiff:0 ≤ eO 𝒧 L U q c -
      eO theta L U q c:=by
    rw [eO,eO,← 𝓈]
    exact 𝒽 fun n _=>sub_nonneg.mpr (Cz n)
  rw [abs_of_nonneg hdiff,eO,eO,← 𝓈]
  calc
    _ ≤ ∑ n ∈ 𝒩 0 U,(𝒧 n - theta n):=by
      apply 𝒼
      · intro n hn
        obtain ⟨hn,_⟩:=𝒞.mp hn
        obtain ⟨YU,Wf⟩:=𝒪.mp hn
        exact 𝒪.mpr ⟨by omega,Wf⟩
      · intro n _ _
        exact sub_nonneg.mpr (Cz n)
    _ = Chebyshev.psi U - Chebyshev.theta U:=JM U
    _ ≤ _:=Chebyshev.psi_sub_theta_le (by exact_mod_cast hU)
theorem Bp {L U bound:ℕ} (hU:U ≤ bound) (hb:1 ≤ bound)
    (q c:ℕ):eO theta L U q c ≤ (U-L:ℕ) * 𝒜 bound:=by
  have hlog:0 ≤ 𝒜 (bound:ℝ):=𝒬 (by exact_mod_cast hb)
  calc
    _ ≤ ∑ n ∈ (𝒩 L U).filter (fun n=>n % q = c),𝒜 bound:=by
      apply 𝒨
      intro n hn
      have Wf:=(𝒪.mp (𝒞.mp hn).1).2
      by_cases hp:𝒯 n
      · rw [theta,if_pos hp]
        exact 𝓋 (by exact_mod_cast hp.pos) (by exact_mod_cast Wf.trans hU)
      · simpa [theta,hp]
    _ = (((𝒩 L U).filter (fun n=>n % q = c)).card:ℝ) * 𝒜 bound:=by simp
    _ ≤ (U-L:ℕ) * 𝒜 bound:=by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact_mod_cast (𝖌 (𝒩 L U) (fun n=>n % q = c)).trans_eq
        (ı L U)
theorem CJ {X H a:ℕ} (hX:1 ≤ X) (ha:a ≤ H) (q c:ℕ) :
    |eO theta (X+a) (2*X+a) q c - eO theta X (2*X) q c| ≤
      2*(H:ℝ) * 𝒜 (2*X+H):=by
  have hid:eO theta (X+a) (2*X+a) q c - eO theta X (2*X) q c =
      eO theta (2*X) (2*X+a) q c - eO theta X (X+a) q c:=by
    rw [← nV theta (by omega),← nV theta (by omega),
      ← nV theta (by omega),← nV theta (by omega)]
    ring
  rw [hid]
  have hA:=Bp (L:=2*X) (U:=2*X+a) (bound:=2*X+H)
    (by omega) (by omega) q c
  have hB:=Bp (L:=X) (U:=X+a) (bound:=2*X+H)
    (by omega) (by omega) q c
  simp only [𝖑,𝓣,𝔃,𝖄] at hA hB
  have hA0:=Ek theta theta_nonneg (2*X) (2*X+a) q c
  have hB0:=Ek theta theta_nonneg X (X+a) q c
  have haR:(a:ℝ) ≤ H:=by exact_mod_cast ha
  have hlog:0 ≤ 𝒜 (2*(X:ℝ)+H):=𝒬 (by
    exact_mod_cast (show 1 ≤ 2*X+H by omega))
  have YV:=mul_le_mul_of_nonneg_right haR hlog
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
noncomputable def gW (x:ℝ) (q:ℕ):NNReal :=
  (𝓴 q).sup fun c=>if 𝓦 c q then
    𝕗 (|kG 𝒧 ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem Bq (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:𝓦 c q) :
    |kG 𝒧 X q c - (X:ℝ)/q.totient| ≤
      (gW X q:ℝ):=by
  have h:=𝔪 (f:=fun c=>if 𝓦 c q then
    𝕗 (|kG 𝒧 ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (𝓖.mpr hc)
  have hr:=ă.mpr h
  simpa only [if_pos hcop,ġ,𝕷,gW] using hr
def dQ:Prop :=
  ∀ A:ℝ,0 < A → ∃ b:ℝ,0 < b ∧ ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
    ∀ x:ℝ,x₀ ≤ x →
      (∑ q ∈ 𝒶 1 ⌊x^(1/2:ℝ) * (𝒜 x)^(-b)⌋₊,
        (gW x q:ℝ)) ≤ M*x*(𝒜 x)^(-A)
theorem s7 (X:ℕ) {q c:ℕ}
    (hc:c < q) (hcop:𝓦 c q) :
    |eO 𝒧 X (2*X) q c - (X:ℝ)/q.totient| ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ):=by
  rw [← nV _ (by omega)]
  have hid:kG 𝒧 (2*X) q c -
      kG 𝒧 X q c - (X:ℝ)/q.totient =
      (kG 𝒧 (2*X) q c - ((2*X:ℕ):ℝ)/q.totient) -
      (kG 𝒧 X q c - (X:ℝ)/q.totient):=by
    push_cast
    ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add (Bq (2*X) hc hcop)
    (Bq X hc hcop))
theorem yJ {X H q a c:ℕ} (hX:1 ≤ X)
    (ha:a ≤ H) (hc:c < q) (hcop:𝓦 (c+a) q) :
    |(∑ m ∈ dY X q c,theta (m+a)) - (X:ℝ)/q.totient| ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H):=by
  let r:=(c+a)%q
  have hq:0 < q:=by omega
  have hr:r < q:=𝔜 _ hq
  have WM:𝓦 r q:=by
    change Nat.gcd ((c+a)%q) q = 1
    rw [← Nat.gcd_rec q (c+a),Nat.gcd_comm]
    exact hcop
  rw [F3 theta X q a hc]
  have hs:=CJ hX ha q r
  have hp:=DU (U:=2*X) (by omega) X q r
  have he:=s7 X hr WM
  have htri:=abs_sub_le (eO theta (X+a) (2*X+a) q r)
    (eO theta X (2*X) q r) ((X:ℝ)/q.totient)
  have Vq:=abs_sub_le (eO theta X (2*X) q r)
    (eO 𝒧 X (2*X) q r) ((X:ℝ)/q.totient)
  rw [abs_sub_comm (eO 𝒧 _ _ _ _)] at hp
  norm_cast at hp
  simpa only [r] using (show |eO theta (X+a) (2*X+a) q r - (X:ℝ)/q.totient| ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H) by
    push_cast at hp
    linarith)
theorem DX {X H q:ℕ} (hX:1 ≤ X) :
    (gQ X H q:ℝ) ≤
      (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H):=by
  have hlog:0 ≤ 𝒜 (2*(X:ℝ)):=𝒬 (by
    exact_mod_cast (show 1 ≤ 2*X by omega))
  have Yo:0 ≤ 𝒜 (2*(X:ℝ)+H):=𝒬 (by
    exact_mod_cast (show 1 ≤ 2*X+H by omega))
  have hnonneg:0 ≤ (gW (2*X:ℕ) q:ℝ) + (gW X q:ℝ) +
      2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
      2*(H:ℝ) * 𝒜 (2*X+H):=by positivity
  change gQ X H q ≤ 𝕗 _ hnonneg
  apply Ģ
  rintro ⟨a,c⟩ hac
  have ha:a ≤ H:=by simpa using (𝓹.mp hac).1
  have hc:c < q:=𝓖.mp (𝓹.mp hac).2
  dsimp only
  split_ifs with hcop
  · exact yJ hX ha hc hcop
  · exact zero_le
theorem zK {X:ℕ} (hX:1 ≤ X) (H Q:ℕ) :
    (∑ q ∈ 𝒶 1 Q,(gQ X H q:ℝ)) ≤
      (∑ q ∈ 𝒶 1 Q,(gW (2*X:ℕ) q:ℝ)) +
      (∑ q ∈ 𝒶 1 Q,(gW X q:ℝ)) +
      (Q:ℝ) * (2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H)):=by
  apply (𝒨 (fun q _=>DX (H:=H) (q:=q) hX)).trans_eq
  simp only [𝒻,𝓂,𝖗,𝕬,
    nsmul_eq_mul]
  ring
noncomputable def jf (rho:ℝ) (X:ℕ):ℕ:=⌊(X:ℝ)^rho⌋₊
theorem F5 {rho:ℝ} (i7:rho < 1/2) (b:ℝ) :
    ∀ᶠ x:ℝ in atTop,x^rho ≤ x^(1/2:ℝ) * (𝒜 x)^(-b):=by
  have h:=(isLittleO_log_rpow_rpow_atTop b (show (0:ℝ) < 1/2-rho by linarith)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_gt_atTop 1] with x hx hx1
  have hx0:0 < x:=by linarith
  have hL:0 < 𝒜 x:=𝔍 hx1
  simp only [𝒭,abs_of_nonneg (𝔎 hL.le _),
    abs_of_nonneg (𝔎 hx0.le _),one_mul] at hx
  rw [𝔭 hL.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (𝕚 hL b)).mpr
  calc
    _ ≤ x^rho * x^(1/2-rho):=mul_le_mul_of_nonneg_left hx (𝔎 hx0.le _)
    _ = _:=by rw [← 𝔇 hx0]; congr 1; ring
theorem JN (x:ℝ) (Q:ℕ) :
    0 ≤ ∑ q ∈ 𝒶 1 Q,(gW x q:ℝ):=by positivity
theorem zL (k6:dQ) {rho:ℝ}
    (i7:0 ≤ rho) (jZ:rho < 1/2) {k:ℕ} (hk:1 ≤ k) (A:ℕ) :
    Tendsto (fun X:ℕ =>
      ((∑ q ∈ 𝒶 1 (jf rho X),(gW (k*X:ℕ) q:ℝ)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  obtain ⟨b,hb,M,hM,x₀,hx₀,hest⟩:=k6 (A+1) (by positivity)
  have XH:(0:ℝ) < k:=by exact_mod_cast (show 0<k by omega)
  have Vr:Tendsto (fun X:ℕ=>(X:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have UK:Tendsto (fun X:ℕ=>((k*X:ℕ):ℝ)) atTop atTop:=by
    simpa only [𝔃] using Vr.const_mul_atTop XH
  have Ut:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp Vr
  have hlim:Tendsto (fun X:ℕ=>(M*(k:ℝ)) / 𝒜 (X:ℝ)) atTop (nhds 0):=by
    simpa only [div_eq_mul_inv,mul_zero,𝒷] using
      (tendsto_inv_atTop_zero.comp Ut).const_mul (M*(k:ℝ))
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact mul_nonneg (div_nonneg (JN _ _) (𝒲 _))
      (pow_nonneg (b9 hX).le _)
  · filter_upwards [eventually_ge_atTop 2,UK.eventually (eventually_ge_atTop x₀),
        UK.eventually (F5 jZ b)] with X hX hx TJ
    have hX0:(0:ℝ) < X:=by exact_mod_cast (show 0<X by omega)
    have Qg:0 < 𝒜 (X:ℝ):=b9 hX
    have YJ:(0:ℝ) < ((k*X:ℕ):ℝ):=by positivity
    have Wg:(X:ℝ) ≤ ((k*X:ℕ):ℝ):=by exact_mod_cast (Nat.le_mul_of_pos_left X hk)
    have Xr:𝒜 (X:ℝ) ≤ 𝒜 ((k*X:ℕ):ℝ):=𝓋 hX0 Wg
    have hQ:jf rho X ≤
        ⌊(((k*X:ℕ):ℝ))^(1/2:ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-b)⌋₊ :=
      Nat.floor_le_floor ((Real.rpow_le_rpow hX0.le Wg i7).trans TJ)
    have hsum:(∑ q ∈ 𝒶 1 (jf rho X),
        (gW (k*X:ℕ) q:ℝ)) ≤
        M * ((k*X:ℕ):ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)):=by
      apply le_trans _ (hest _ hx)
      apply 𝒼 (Finset.Icc_subset_Icc le_rfl hQ)
      intro q _ _
      exact 𝔈 _
    have XC:(𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)) ≤
        (𝒜 (X:ℝ))^(-(A+1:ℝ)) := 𝖂 Qg Xr (by have:=𝒲 (α:=ℝ) A; linarith)
    calc
      _ ≤ (M * ((k*X:ℕ):ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)) / X) *
          (𝒜 (X:ℝ))^A :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hX0.le) (by positivity)
      _ ≤ (M * ((k*X:ℕ):ℝ) * (𝒜 (X:ℝ))^(-(A+1:ℝ)) / X) *
          (𝒜 (X:ℝ))^A:=by gcongr
      _ = (M*(k:ℝ)) / 𝒜 (X:ℝ):=by
        rw [𝔭 Qg.le]
        have hnat:(A:ℝ)+1 = ((A+1:ℕ):ℝ):=by push_cast; rfl
        rw [hnat,𝔧,pow_succ,𝔃]
        field_simp
theorem r6 (H:ℕ → ℕ) {D B:ℝ}
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) :
    ∀ᶠ X:ℕ in atTop,H X ≤ X:=by
  have hlim:Tendsto (fun X:ℕ=>D * ((𝒜 (X:ℝ))^B / (X:ℝ)))
      atTop (nhds 0):=by
    have hh:=((isLittleO_log_rpow_rpow_atTop B (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
    simpa only [𝓩,𝒷,mul_zero] using hh.const_mul D
  filter_upwards [hH,hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 1] with X Uh oA hX
  have hX0:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
  have hh:D*(𝒜 (X:ℝ))^B ≤ (X:ℝ):=by
    rw [← mul_div_assoc] at oA
    exact (div_lt_one hX0).mp oA |>.le
  exact_mod_cast Uh.trans hh
theorem CQ {X H:ℕ} (hX:3 ≤ X) (hH:H ≤ X) :
    𝒜 (2*(X:ℝ)+H) ≤ 2 * 𝒜 (X:ℝ):=by
  have YZ:(3:ℝ) ≤ X:=by exact_mod_cast hX
  have YM:(H:ℝ) ≤ X:=by exact_mod_cast hH
  have hX0:(0:ℝ)<X:=by linarith
  calc
    _ ≤ 𝒜 ((X:ℝ)^2):=𝓋 (by positivity) (by nlinarith)
    _ = _:=by rw [𝖍]; norm_num
theorem F6 {x L:ℝ} (hx:0<x) (rho b:ℝ) :
    x^rho * x^b * L / x = L / x^(1-rho-b):=by
  rw [div_eq_mul_inv L,← 𝔭 hx.le]
  have he : -(1-rho-b) = rho+b-1:=by ring
  rw [he,𝕉 hx,𝔇 hx,𝓩]
  ring
theorem BZ (H:ℕ → ℕ) {rho D B:ℝ}
    (jZ:rho < 1/2) (hD:0 < D)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A:ℕ) :
    Tendsto (fun X:ℕ =>
      ((jf rho X:ℝ) *
        (2*𝓓 (2*(X:ℝ))*𝒜 (2*(X:ℝ)) +
          2*(H X:ℝ)*𝒜 (2*(X:ℝ)+H X)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  have WO:Tendsto (fun X:ℕ =>
      (𝒜 (X:ℝ))^((A:ℝ)+1) / (X:ℝ)^(1/2-rho)) atTop (nhds 0):=by
    exact ((isLittleO_log_rpow_rpow_atTop ((A:ℝ)+1) (by linarith)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
  have WQ:Tendsto (fun X:ℕ =>
      (𝒜 (X:ℝ))^(B+(A:ℝ)+1) / (X:ℝ)^(1-rho)) atTop (nhds 0):=by
    exact ((isLittleO_log_rpow_rpow_atTop (B+(A:ℝ)+1) (by linarith)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
  have hlim:=(WO.const_mul 8).add (WQ.const_mul (4*D))
  simp only [mul_zero,add_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 3] with X hX
    have Vt:0 ≤ 𝒜 (2*(X:ℝ)):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X by omega))
    have Vv:0 ≤ 𝒜 (2*(X:ℝ)+H X):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H X by omega))
    have hlog:0 ≤ 𝒜 (X:ℝ):=(b9 (by omega)).le
    positivity
  · filter_upwards [hH,r6 H hH,
      eventually_ge_atTop 3] with X Uh Xt hX
    have hX0:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
    have hL:0<𝒜 (X:ℝ):=b9 (by omega)
    have Vt:𝒜 (2*(X:ℝ)) ≤ 2*𝒜 (X:ℝ):=by
      simpa only [𝖉,add_zero] using CQ (H:=0) hX (Nat.zero_le X)
    have Vv:=CQ hX Xt
    have XL:0 ≤ 𝒜 (2*(X:ℝ)):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X by omega))
    have XM:0 ≤ 𝒜 (2*(X:ℝ)+H X):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H X by omega))
    have hroot:𝓓 (2*(X:ℝ)) ≤ 2*(X:ℝ)^(1/2:ℝ):=by
      rw [← Ć]
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [𝕲 hX0.le]
    have hQ:(jf rho X:ℝ) ≤ (X:ℝ)^rho := 𝔨 (𝔎 hX0.le _)
    calc
      _ ≤ ((X:ℝ)^rho *
          (2*(2*(X:ℝ)^(1/2:ℝ))*(2*𝒜 (X:ℝ)) +
            2*(D*(𝒜 (X:ℝ))^B)*(2*𝒜 (X:ℝ))) / X) *
          (𝒜 (X:ℝ))^A:=by gcongr
      _ = 8*((𝒜 (X:ℝ))^((A:ℝ)+1)/(X:ℝ)^(1/2-rho)) +
          (4*D)*((𝒜 (X:ℝ))^(B+(A:ℝ)+1)/(X:ℝ)^(1-rho)):=by
        have XO:(𝒜 (X:ℝ))^((A:ℝ)+1) = (𝒜 (X:ℝ))^A * 𝒜 (X:ℝ):=by
          rw [𝔇 hL,𝔧,𝓩]
        have Xv:(𝒜 (X:ℝ))^(B+(A:ℝ)+1) =
            (𝒜 (X:ℝ))^B * (𝒜 (X:ℝ))^A * 𝒜 (X:ℝ):=by
          rw [𝔇 hL,𝔇 hL,𝔧,𝓩]
        rw [XO,Xv]
        have h1:=F6 (L:=𝒜 (X:ℝ)) hX0 rho (1/2)
        have h2:=F6 (L:=𝒜 (X:ℝ)) hX0 rho 0
        simp only [Real.rpow_zero,mul_one,sub_zero] at h2
        have hex:(1:ℝ)-rho-1/2 = 1/2-rho:=by ring
        rw [hex] at h1
        calc
          _ = 8 * (𝒜 (X:ℝ))^A *
                ((X:ℝ)^rho*(X:ℝ)^(1/2:ℝ)*𝒜 (X:ℝ)/(X:ℝ)) +
              (4*D)*(𝒜 (X:ℝ))^B*(𝒜 (X:ℝ))^A *
                ((X:ℝ)^rho*𝒜 (X:ℝ)/(X:ℝ)):=by ring
          _ = _:=by rw [h1,h2]; ring
theorem Iz (k6:dQ) (H:ℕ → ℕ)
    {rho D B:ℝ} (i7:0 ≤ rho) (jZ:rho < 1/2) (hD:0 < D)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A:ℕ) :
    Tendsto (fun X:ℕ =>
      ((∑ q ∈ 𝒶 1 (jf rho X),(gQ X (H X) q:ℝ)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  have h1:=zL k6 i7 jZ (k:=1) (by norm_num) A
  have h2:=zL k6 i7 jZ (k:=2) (by norm_num) A
  have htail:=BZ H jZ hD hH A
  have hlim:=(h2.add h1).add htail
  simp only [add_zero,one_mul] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hL:=(b9 hX).le
    positivity
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hh:=mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (zK (X:=X) (by omega)
        (H X) (jf rho X)) (show (0:ℝ)≤X by positivity))
      (pow_nonneg (b9 hX).le A)
    convert hh using 1 <;> try with_reducible_and_instances rfl
    ring
theorem sP (Q:ℕ):0 ≤ (harmonic Q:ℝ):=by
  simp only [harmonic,𝕀,𝕁,𝔒]
  positivity
theorem Od {Q X:ℕ} (XP:Q ≤ X) (hL:1 ≤ 𝒜 (X:ℝ)) :
    (harmonic Q:ℝ) ≤ 2 * 𝒜 (X:ℝ):=by
  have hmono:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):=by
    simp only [harmonic,𝕀,𝕁,𝔒]
    exact 𝒼 (𝕥 XP) (by intros; positivity)
  have hh:=harmonic_le_one_add_log X
  linarith
theorem Sb {rho:ℝ} (i7:rho ≤ 1) {X:ℕ} (hX:1 ≤ X) :
    jf rho X ≤ X:=by
  have hX1:(1:ℝ) ≤ X:=by exact_mod_cast hX
  have hh:=Real.rpow_le_rpow_of_exponent_le hX1 i7
  rw [𝓩] at hh
  have hfloor:=𝔨 (𝔎 (𝒲 X) rho)
  exact_mod_cast hfloor.trans hh
theorem IG (K:ℕ) {X H Q:ℕ}
    (hX:3 ≤ X) (hH:H ≤ X) (hQ:Q ≤ X) (hL:1 ≤ 𝒜 (X:ℝ)) :
    3*𝒜 (2*(X:ℝ)+H)*(harmonic Q:ℝ)^(K^2) +
      (harmonic Q:ℝ)^(2*K^2) ≤
    (6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)) * (𝒜 (X:ℝ))^(2*K^2+1):=by
  have hL0:0 ≤ 𝒜 (X:ℝ):=by linarith
  have Wh:=Od hQ hL
  have hlog:=CQ hX hH
  have WR:(𝒜 (X:ℝ))^(K^2+1) ≤ (𝒜 (X:ℝ))^(2*K^2+1) :=
    pow_le_pow_right₀ hL (by omega)
  have hpow2:(𝒜 (X:ℝ))^(2*K^2) ≤ (𝒜 (X:ℝ))^(2*K^2+1) :=
    pow_le_pow_right₀ hL (by omega)
  calc
    _ ≤ (3*(2*𝒜 (X:ℝ)))*(2*𝒜 (X:ℝ))^(K^2) +
        (2*𝒜 (X:ℝ))^(2*K^2):=by
      apply add_le_add
      · apply mul_le_mul
        · linarith
        · exact pow_le_pow_left₀ (sP Q) Wh _
        · exact pow_nonneg (sP Q) _
        · positivity
      · exact pow_le_pow_left₀ (sP Q) Wh _
    _ = 6*(2:ℝ)^(K^2)*(𝒜 (X:ℝ))^(K^2+1) +
        (2:ℝ)^(2*K^2)*(𝒜 (X:ℝ))^(2*K^2):=by rw [mul_pow,mul_pow,pow_succ]; ring
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_left WR (show (0:ℝ)≤6*2^(K^2) by positivity),
      mul_le_mul_of_nonneg_left hpow2 (show (0:ℝ)≤2^(2*K^2) by positivity)]
noncomputable def kV (K X H Q:ℕ):ℝ :=
  ∑ q ∈ 𝒶 1 Q,if Squarefree q then (K:ℝ)^q.primeFactors.card *
    (gQ X H q:ℝ) else 0
theorem w7 (K X H Q:ℕ):0 ≤ kV K X H Q:=by
  classical
  apply 𝒽
  intro q _
  split_ifs <;> positivity
theorem JO (K:ℕ) {X H Q:ℕ}
    (hX:3 ≤ X) (hH:H ≤ X) (hQ:Q ≤ X) (hL:1 ≤ 𝒜 (X:ℝ)) :
    (kV K X H Q)^2 ≤
      (∑ q ∈ 𝒶 1 Q,(gQ X H q:ℝ)) * X *
      ((6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)) * (𝒜 (X:ℝ))^(2*K^2+1)):=by
  have hlog:0 ≤ 3 * 𝒜 (2*(X:ℝ)+H):=by
    have hh:0 ≤ 𝒜 (2*(X:ℝ)+H):=𝒬 (by
      exact_mod_cast (show 1 ≤ 2*X+H by omega))
    positivity
  apply (FU K Q (fun q=>(gQ X H q:ℝ))
    (fun q=>𝔈 _) (𝒲 X) hlog ?_).trans
  · apply mul_le_mul_of_nonneg_left (IG K hX hH hQ hL)
    positivity
  · intro q hq hsq
    obtain ⟨hq1,Vm⟩:=𝓇.mp hq
    exact Qr (by omega) hq1 (Vm.trans hQ) hsq
theorem IL (k6:dQ) (K:ℕ) (H:ℕ → ℕ)
    {rho D B:ℝ} (i7:0 ≤ rho) (jZ:rho < 1/2) (hD:0 < D)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A:ℕ) :
    Tendsto (fun X:ℕ=>(kV K X (H X) (jf rho X) / X) *
      (𝒜 (X:ℝ))^A) atTop (nhds 0):=by
  let c:ℝ:=6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)
  have hc:0 ≤ c:=by dsimp [c]; positivity
  have hlim:=(Iz k6 H i7 jZ hD hH
    (2*K^2+1+2*A)).const_mul c
  simp only [mul_zero] at hlim
  have hsqrt:=hlim.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  have Ut:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ hsqrt
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact mul_nonneg (div_nonneg (w7 _ _ _ _) (𝒲 _))
      (pow_nonneg (b9 hX).le _)
  · filter_upwards [eventually_ge_atTop 3,r6 H hH,
      Ut.eventually (eventually_ge_atTop 1)] with X hX Uh Qg
    have hX0:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
    have hs:=JO K hX Uh
      (Sb (by linarith:rho ≤ 1) (by omega)) Qg
    have hh:((kV K X (H X) (jf rho X) / X) *
        (𝒜 (X:ℝ))^A)^2 ≤
        c * (((∑ q ∈ 𝒶 1 (jf rho X),(gQ X (H X) q:ℝ)) / X) *
          (𝒜 (X:ℝ))^(2*K^2+1+2*A)):=by
      have hm:=mul_le_mul_of_nonneg_right hs
        (show 0 ≤ (𝒜 (X:ℝ))^(2*A)/(X:ℝ)^2 by positivity)
      dsimp only [c]
      convert hm using 1 <;> try with_reducible_and_instances rfl
      · rw [mul_pow,div_pow,← pow_mul,𝔑 A 2]
        ring
      · rw [pow_add]
        field_simp
    have hnonneg:0 ≤ (kV K X (H X) (jf rho X) / X) *
        (𝒜 (X:ℝ))^A:=by
      apply mul_nonneg (div_nonneg (w7 _ _ _ _) hX0.le)
      exact pow_nonneg (by linarith) _
    have hh':=Real.sqrt_le_sqrt hh
    simpa only [Real.sqrt_sq hnonneg] using hh'
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def g7 (H:Finset ℤ) (p:ℕ):ℕ :=
  (H.image fun a=>a % (p:ℤ)).card
noncomputable def d5 (H:Finset ℤ) (p:ℕ):ℝ :=
  (1 - (g7 H p:ℝ)/(p:ℝ)) / (1 - 1/(p:ℝ))^H.card
noncomputable def g9 (H:Finset ℤ):ℝ :=
  ∏' p:𝒠,d5 H p
noncomputable def qH (H:Finset ℤ) (y:ℕ):ℝ :=
  ∏ p ∈ 𝓢 y,d5 H p
theorem CX (H:Finset ℤ) (p:ℕ):g7 H p ≤ H.card := 𝖕
theorem Nh (s:ℕ) {u:ℝ} (hu0:0 ≤ u) (hu1:u ≤ 1) :
    0 ≤ (1-u)^s - (1-(s:ℝ)*u) ∧
    (1-u)^s - (1-(s:ℝ)*u) ≤ (s:ℝ)^2*u^2:=by
  induction s with
  | zero=>simp
  | succ s ih =>
    have hid:(1-u)^(s+1) - (1-((s+1:ℕ):ℝ)*u) =
        (1-u)*((1-u)^s-(1-(s:ℝ)*u))+(s:ℝ)*u^2:=by
      rw [pow_succ,𝓣,𝓱]
      ring
    rw [hid]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) ih.1) (by positivity)
    · have hh:=mul_le_mul_of_nonneg_left ih.2 (by linarith:0≤1-u)
      have hpos:0 ≤ (s:ℝ)^2*u^2:=by positivity
      have hsm:(1-u)*((s:ℝ)^2*u^2) ≤ (s:ℝ)^2*u^2:=by nlinarith
      push_cast
      nlinarith [sq_nonneg u,𝒲 (α:=ℝ) s]
theorem El (s:ℕ) {p:ℕ} (hp:2 ≤ p) :
    |(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s - 1| ≤
      ((s:ℝ)^2 * (2:ℝ)^s) / (p:ℝ)^2:=by
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hp0:(0:ℝ)<p:=by linarith
  have hu0:0 ≤ (1:ℝ)/p:=by positivity
  have hu1:(1:ℝ)/p ≤ 1/2:=(one_div_le_one_div_of_le (by norm_num) hpR)
  have hs:=Nh s hu0 (by linarith)
  have hm:(s:ℝ)*(1/(p:ℝ))=(s:ℝ)/(p:ℝ):=by ring
  rw [hm] at hs
  have hd0:0 < (1-(1:ℝ)/p)^s:=pow_pos (by linarith) _
  have hdp:(1/2:ℝ)^s ≤ (1-1/(p:ℝ))^s :=
    pow_le_pow_left₀ (by norm_num) (by linarith) s
  have hnum:(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s ≤ 1:=by
    apply (div_le_one hd0).mpr
    nlinarith [hs.1]
  rw [abs_of_nonpos (by linarith:(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s-1≤0)]
  calc
    _ = ((1-1/(p:ℝ))^s - (1-(s:ℝ)/(p:ℝ))) / (1-1/(p:ℝ))^s:=by simp only [sub_div,div_self hd0.ne']; ring
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1-1/(p:ℝ))^s:=by
      apply div_le_div_of_nonneg_right _ hd0.le
      exact hs.2
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1/2:ℝ)^s :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdp
    _ = _:=by simp only [div_pow,one_pow]; field_simp
theorem DY (H:Finset ℤ) {p:ℕ}
    (hp:2 * H.sup 𝕩 < p):g7 H p = H.card:=by
  apply 𝔿
  intro a ha b hb hab
  have hd:(p:ℤ) ∣ a-b:=𝕐
    (𝔓.mp hab)
  have UN:p ∣ (a-b).natAbs:=by
    simpa only [𝔄] using 𝕘.mpr hd
  have hlt:(a-b).natAbs < p:=by
    have h1:=𝔪 (f:=𝕩) ha
    have h2:=𝔪 (f:=𝕩) hb
    have h3:=đ a b
    omega
  exact sub_eq_zero.mp (ĉ.mp (𝖊 UN hlt))
theorem F7 (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (Wi:2 * H.sup 𝕩 < p) :
    |d5 H p - 1| ≤ ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2:=by
  simpa only [d5,DY H Wi] using
    El H.card hp
theorem EI (H:Finset ℤ) :
    Summable (fun p:ℕ=>if p.Prime then d5 H p - 1 else 0):=by
  have hh:Summable (fun p:ℕ=>((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2):=by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num:1<2)).mul_left
        ((H.card:ℝ)^2 * (2:ℝ)^H.card))
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max 2 (2*H.sup 𝕩+1))] with p hp
  split_ifs with hprime
  · rw [𝒭]
    exact F7 H (by omega) (by omega)
  · simp only [norm_zero]
    positivity
theorem F9 (H:Finset ℤ) :
    Multipliable (fun p:𝒠=>d5 H p):=by
  apply (𝒠.multipliable_iff_multipliable_ite (d5 H)).mpr
  have hh:=Real.multipliable_one_add_of_summable (EI H)
  apply hh.congr
  intro p
  split_ifs <;> ring
def iw (H:Finset ℤ):ℕ :=
  ∏ a ∈ H,∏ b ∈ H.erase a,(a-b).natAbs
theorem Br (H:Finset ℤ):0 < iw H:=by
  classical
  apply 𝔔
  intro a _
  apply 𝔔
  intro b hb
  have hba:b ≠ a:=(𝓶.mp hb).1
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hba.symm)
theorem sW {H:Finset ℤ} {p:ℕ}
    {a b:ℤ} (ha:a ∈ H) (hb:b ∈ H) (hab:a ≠ b)
    (hmod:a % (p:ℤ) = b % (p:ℤ)):p ∣ iw H:=by
  have hd:(p:ℤ) ∣ a-b:=𝕐
    (𝔓.mp hmod)
  have UN:p ∣ (a-b).natAbs:=by
    simpa only [𝔄] using 𝕘.mpr hd
  exact UN.trans ((𝔦 (fun b=>(a-b).natAbs)
    (𝓶.mpr ⟨hab.symm,hb⟩)).trans
    (𝔦 (fun a=>∏ b ∈ H.erase a,(a-b).natAbs) ha))
theorem B8 (H:Finset ℤ) {p:ℕ}
    (hp:¬p ∣ iw H):g7 H p = H.card:=by
  apply 𝔿
  intro a ha b hb hab
  by_contra hne
  exact hp (sW ha hb hne hab)
theorem O2 (H:Finset ℤ) {M:ℕ}
    (hM:∀ a ∈ H,∀ b ∈ H,(a-b).natAbs ≤ M) :
    iw H ≤ M^(H.card*(H.card-1)):=by
  classical
  calc
    _ ≤ ∏ a ∈ H,M^(H.card-1):=by
      apply 𝕕
      intro a ha
      calc
        _ ≤ ∏ _b ∈ H.erase a,M:=𝕕 fun b hb =>
          hM a ha b (𝓶.mp hb).2
        _ = _:=by simp [Finset.card_erase_of_mem ha]
    _ = _:=by simp [← pow_mul,𝔑]
theorem s8 {x:ℝ} (hx:1/2 ≤ x) :
    |𝒜 x| ≤ 2*|x-1|:=by
  have hx0:0<x:=by linarith
  by_cases hx1:1 ≤ x
  · rw [abs_of_nonneg (𝒬 hx1),abs_of_nonneg (by linarith)]
    linarith [𝕃 hx0]
  · have hx1':x ≤ 1:=le_of_not_ge hx1
    rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1'),abs_of_nonpos (by linarith)]
    have hh:=𝕃 (inv_pos.mpr hx0)
    rw [Ĭ] at hh
    have hi:x⁻¹-1 ≤ 2*(1-x):=by
      have hh:(1:ℝ) / x ≤ 2*(1-x)+1:=(div_le_iff₀ hx0).mpr (by nlinarith)
      simpa only [one_div] using (sub_le_iff_le_add).mpr hh
    linarith
theorem Ga {u:ℝ} (hu0:0≤u) (hu1:u≤1/2) :
    |𝒜 (1-u)| ≤ 2*u:=by
  have hh:=s8 (x:=1-u) (by linarith)
  simpa only [sub_sub_cancel_left,abs_neg,abs_of_nonneg hu0] using hh
theorem Bv (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (hps:2 * H.card ≤ p):1/2 ≤ d5 H p:=by
  have hp0:(0:ℝ)<p:=by exact_mod_cast (show 0<p by omega)
  have hs:(2:ℝ)*H.card ≤ p:=by exact_mod_cast hps
  have hn:(g7 H p:ℝ) ≤ H.card:=by exact_mod_cast CX H p
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hd0:0 ≤ 1-(1:ℝ)/p:=by
    have hh:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2) hpR
    linarith
  have hd1:1-(1:ℝ)/p ≤ 1:=sub_le_self _ (by positivity)
  have hpow:(1-(1:ℝ)/p)^H.card ≤ 1:=pow_le_one₀ hd0 hd1
  have hn0:1/2 ≤ 1-(g7 H p:ℝ)/p:=by
    have hh:(g7 H p:ℝ)/p ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
    linarith
  unfold d5
  have Ao:0 < 1-(1:ℝ)/p:=by
    have hh:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<2) hpR
    linarith
  exact hn0.trans (le_div_self (by linarith) (pow_pos Ao _) hpow)
theorem JQ (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (hps:2*H.card ≤ p) (hdiv:¬p ∣ iw H) :
    |𝒜 (d5 H p)| ≤
      2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2:=by
  have h1:=s8 (Bv H hp hps)
  have h2:|d5 H p-1| ≤ ((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2:=by
    simpa only [d5,B8 H hdiv] using
      El H.card hp
  calc
    _ ≤ 2*|d5 H p-1|:=h1
    _ ≤ 2*(((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2):=by gcongr
    _ = _:=by ring
theorem L6 (H:Finset ℤ) {p:ℕ} (hp:2 ≤ p)
    (hps:2*H.card ≤ p) :
    |𝒜 (d5 H p)| ≤ 4*(H.card:ℝ)/(p:ℝ):=by
  have hp0:(0:ℝ)<p:=by exact_mod_cast (show 0<p by omega)
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hs:(2:ℝ)*H.card ≤ p:=by exact_mod_cast hps
  have hn:(g7 H p:ℝ) ≤ H.card:=by exact_mod_cast CX H p
  have hn0:0 ≤ (g7 H p:ℝ)/p:=by positivity
  have hn1:(g7 H p:ℝ)/p ≤ 1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hq1:(1:ℝ)/p ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hpR
  have Vt:=Ga hn0 hn1
  have Vv:=Ga (by positivity:0≤(1:ℝ)/p) hq1
  rw [d5,Real.log_div (by linarith:(1-(g7 H p:ℝ)/p) ≠ 0)
    (pow_ne_zero _ (by linarith:(1-(1:ℝ)/p) ≠ 0)),𝖍]
  calc
    _ ≤ |𝒜 (1-(g7 H p:ℝ)/p)| +
          |(H.card:ℝ)*𝒜 (1-(1:ℝ)/p)|:=abs_sub _ _
    _ = |𝒜 (1-(g7 H p:ℝ)/p)| +
          (H.card:ℝ)*|𝒜 (1-(1:ℝ)/p)|:=by rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ H.card from 𝒲 _)]
    _ ≤ 2*((g7 H p:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)):=by gcongr
    _ ≤ _:=by
      have hh:=div_le_div_of_nonneg_right hn hp0.le
      calc
        _ ≤ 2*((H.card:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)):=by gcongr
        _ = _:=by ring
theorem CY {S:Finset ℕ} {y:ℕ} (hy:0 < y)
    (hS:∀ n ∈ S,y < n):(∑ n ∈ S,(1:ℝ)/(n:ℝ)^2) ≤ 1/(y:ℝ):=by
  classical
  by_cases hempty:S = ∅
  · subst S
    simp
  let N:=S.sup id
  have hsub:S ⊆ 𝔗 y (N+1):=by
    intro n hn
    exact 𝓸.mpr ⟨(hS n hn).le,Nat.lt_succ_iff.mpr (𝔪 (f:=id) hn)⟩
  have hN:y ≤ N+1:=by
    obtain ⟨n,hn⟩:=𝕻.mpr hempty
    exact (𝓸.mp (hsub hn)).1.trans (𝓸.mp (hsub hn)).2.le
  have Xw:(∑ n ∈ 𝔗 y (N+1),((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
      1/(y:ℝ)-1/(N+1:ℕ):=by
    rw [Finset.sum_Ico_eq_sub _ hN]
    have hh (k:ℕ):(∑ n ∈ 𝓴 k,((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
        (1:ℝ)/(0:ℕ)-1/(k:ℝ):=by
      simpa only [𝓣,𝓱] using
        Finset.sum_range_sub' (fun n:ℕ=>(1:ℝ)/(n:ℝ)) k
    rw [hh,hh]
    ring
  have hstep (n:ℕ) (hn:y < n) :
      (1:ℝ)/(n:ℝ)^2 ≤ (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ):=by
    have hn1:(1:ℝ)<n:=by exact_mod_cast (show 1<n by omega)
    have hid:(1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) = 1/((n:ℝ)*((n:ℝ)-1)):=by
      field_simp [show (n:ℝ) ≠ 0 by linarith,show (n:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [hid]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  let T:=S.image (fun n=>n-1)
  have hi:ğ (fun n:ℕ=>n-1) ↑S:=by
    intro n hn m hm he
    have:=hS n hn
    have:=hS m hm
    change n-1=m-1 at he
    omega
  have he:(∑ n ∈ S,((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ))) =
      ∑ n ∈ T,((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)):=by
    rw [𝕌 hi]
    apply 𝒡 rfl
    intro n hn
    rw [𝕵 (by have:=hS n hn; omega),𝓱]
    congr 2
    ring
  calc
    _ ≤ ∑ n ∈ S,((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) := 𝒨 fun n hn=>hstep n (hS n hn)
    _ = _:=he
    _ ≤ ∑ n ∈ 𝔗 y (N+1),((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)):=by
      apply 𝒼
      · intro m hm
        obtain ⟨n,hn,rfl⟩:=𝒱.mp hm
        have:=hS n hn
        have hsup:n ≤ N:=𝔪 (f:=id) hn
        simp only [𝓸]
        change y ≤ n-1 ∧ n-1<N+1
        omega
      · intro n hn _
        have hn0:(0:ℝ)<n:=by exact_mod_cast (hy.trans_le (𝓸.mp hn).1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
    _ = 1/(y:ℝ)-1/(N+1:ℕ):=Xw
    _ ≤ _:=sub_le_self _ (by positivity)
theorem B9 {D y:ℕ} (hD:0 < D) (hy:1 < y)
    (S:Finset ℕ) (hS:∀ p ∈ S,𝒯 p ∧ y < p ∧ p ∣ D) :
    (∑ p ∈ S,(1:ℝ)/(p:ℝ)) ≤ 𝒜 D / ((y:ℝ)*𝒜 y):=by
  have hy0:(0:ℝ)<y:=by exact_mod_cast (show 0<y by omega)
  have hy1:(1:ℝ)<y:=by exact_mod_cast hy
  have WS:0 < 𝒜 (y:ℝ):=𝔍 hy1
  have hsub:S ⊆ D.primeFactors:=fun p hp =>
    𝓧.mpr ⟨(hS p hp).1,(hS p hp).2.2,hD.ne'⟩
  have hprod:(∏ p ∈ S,p) ≤ D:=𝕎 hD
    ((Finset.prod_dvd_prod_of_subset S D.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd D))
  have Vf:(0:ℝ) < ∏ p ∈ S,(p:ℝ):=𝔔 fun p hp=>by
    exact_mod_cast (hS p hp).1.pos
  have WT:(∑ p ∈ S,𝒜 (p:ℝ)) ≤ 𝒜 D:=by
    rw [← Ħ (s:=S) (f:=fun p:ℕ=>(p:ℝ))
      (fun p hp=>(ne_of_gt (by exact_mod_cast (hS p hp).1.pos:(0:ℝ)<p)))]
    exact 𝓋 Vf (by
      simpa only [𝔚] using (show ((∏ p ∈ S,p:ℕ):ℝ) ≤ (D:ℝ) by exact_mod_cast hprod))
  calc
    _ ≤ ∑ p ∈ S,𝒜 (p:ℝ) / ((y:ℝ)*𝒜 y):=by
      apply 𝒨
      intro p hp
      have hpy:(y:ℝ)≤p:=by exact_mod_cast (hS p hp).2.1.le
      have WV:=𝓋 hy0 hpy
      calc
        _ ≤ 1/(y:ℝ):=one_div_le_one_div_of_le hy0 hpy
        _ = 𝒜 (y:ℝ)/((y:ℝ)*𝒜 y):=by field_simp
        _ ≤ _:=div_le_div_of_nonneg_right WV (by positivity)
    _ = (∑ p ∈ S,𝒜 (p:ℝ))/((y:ℝ)*𝒜 y):=(𝓊 _ _ _).symm
    _ ≤ _:=div_le_div_of_nonneg_right WT (by positivity)
noncomputable def jV (H:Finset ℤ) (y:ℕ):ℝ :=
  2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(y:ℝ) +
    4*(H.card:ℝ)*𝒜 (iw H)/((y:ℝ)*𝒜 y)
theorem Gb (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) (S:Finset ℕ)
    (hS:∀ p ∈ S,𝒯 p ∧ y < p) :
    (∑ p ∈ S,|𝒜 (d5 H p)|) ≤ jV H y:=by
  classical
  let K:ℝ:=2*((H.card:ℝ)^2*(2:ℝ)^H.card)
  have hK:0≤K:=by dsimp [K]; positivity
  have hsum:(∑ p ∈ S,|𝒜 (d5 H p)|) ≤
      (∑ p ∈ S,K*(1/(p:ℝ)^2)) +
      ∑ p ∈ S.filter (fun p=>p ∣ iw H),4*(H.card:ℝ)*(1/(p:ℝ)):=by
    rw [𝒺,← 𝒻]
    apply 𝒨
    intro p hp
    by_cases hd:p ∣ iw H
    · simp only [hd,ite_true]
      have hh:=L6 H (hS p hp).1.two_le (hys.trans (hS p hp).2.le)
      calc
        _ ≤ 4*(H.card:ℝ)/(p:ℝ):=hh
        _ ≤ K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)):=by
          have h0:0≤K*(1/(p:ℝ)^2):=by positivity
          simpa only [mul_one_div] using
            (le_add_of_nonneg_left h0:4*(H.card:ℝ)*(1/(p:ℝ)) ≤
              K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)))
    · simp only [hd,ite_false,add_zero]
      simpa only [K,mul_one_div] using
        JQ H (hS p hp).1.two_le (hys.trans (hS p hp).2.le) hd
  have hinv:=CY (show 0<y by omega) (fun p hp=>(hS p hp).2)
  have hdiv:=B9 (Br H) hy
    (S.filter (fun p=>p ∣ iw H)) (by
      intro p hp
      obtain ⟨hpS,hd⟩:=𝒞.mp hp
      exact ⟨(hS p hpS).1,(hS p hpS).2,hd⟩)
  calc
    _ ≤ _:=hsum
    _ = K*(∑ p ∈ S,1/(p:ℝ)^2) +
        4*(H.card:ℝ)*(∑ p ∈ S.filter (fun p=>p ∣ iw H),1/(p:ℝ)):=by
      rw [𝒦,𝒦]
    _ ≤ K*(1/(y:ℝ)) + 4*(H.card:ℝ)*(𝒜 (iw H)/((y:ℝ)*𝒜 y)):=by
      exact add_le_add (mul_le_mul_of_nonneg_left hinv hK)
        (mul_le_mul_of_nonneg_left hdiv (by positivity))
    _ = _:=by unfold jV K; ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def gd (H:Finset ℤ) (y p:ℕ):ℝ :=
  if p.Prime ∧ y<p then d5 H p else 1
noncomputable def nW (H:Finset ℤ) (y:ℕ):ℝ :=
  ∏' p:ℕ,gd H y p
theorem zO (H:Finset ℤ) {y:ℕ} (hys:2*H.card ≤ y) (p:ℕ) :
    0 < gd H y p:=by
  unfold gd
  split_ifs with h
  · have hh:=Bv H h.1.two_le (hys.trans h.2.le)
    linarith
  · norm_num
theorem p7 (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) :
    Summable (fun p:ℕ=>𝒜 (gd H y p)) ∧
    |∑' p:ℕ,𝒜 (gd H y p)| ≤ jV H y:=by
  have hfin (S:Finset ℕ) :
      (∑ p ∈ S,|𝒜 (gd H y p)|) ≤ jV H y:=by
    have hh:=Gb H hy hys (S.filter (fun p=>p.Prime ∧ y<p))
      (fun p hp=>(𝒞.mp hp).2)
    simpa only [𝒺,gd,apply_ite 𝒜,
      Real.log_one,apply_ite abs,abs_zero] using hh
  have hs:=summable_of_sum_le (fun p=>abs_nonneg (𝒜 (gd H y p))) hfin
  refine ⟨summable_abs_iff.mp hs,?_⟩
  calc
    _ ≤ ∑' p:ℕ,|𝒜 (gd H y p)|:=by
      simpa only [𝒭] using norm_tsum_le_tsum_norm (f:=fun p:ℕ=>𝒜 (gd H y p)) (by
        simpa only [𝒭] using hs)
    _ ≤ _:=hs.tsum_le_of_sum_le hfin
theorem CZ (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) :
    0 < nW H y ∧ |𝒜 (nW H y)| ≤ jV H y:=by
  have hs:=p7 H hy hys
  have he:nW H y = 𝒤 (∑' p:ℕ,𝒜 (gd H y p)) :=
    (Real.rexp_tsum_eq_tprod (zO H hys) hs.1).symm
  rw [he,𝖏]
  exact ⟨𝓑 _,hs.2⟩
theorem QX (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) (oA:jV H y ≤ 1) :
    |nW H y - 1| ≤ 2*jV H y:=by
  obtain ⟨hpos,hlog⟩:=CZ H hy hys
  have he:=Real.abs_exp_sub_one_le (hlog.trans oA)
  rw [𝔶 hpos] at he
  exact he.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
theorem vG (H:Finset ℤ) {y:ℕ} (hy:1<y)
    (hys:2*H.card ≤ y) :
    g9 H = qH H y * nW H y:=by
  classical
  let head:ℕ → ℝ:=fun p=>if p ∈ 𝓢 y then d5 H p else 1
  have hh:HasProd head (qH H y):=by
    have hh:HasProd head (∏ p ∈ 𝓢 y,head p) :=
      hasProd_prod_of_ne_finset_one (s:=𝓢 y) (f:=head)
      (fun p hp=>if_neg hp)
    simpa only [head,qH,Finset.prod_ite_mem,Finset.inter_self] using hh
  have ht:=Real.hasProd_of_hasSum_log (zO H hys)
    (p7 H hy hys).1.hasSum
  have hp:(fun p=>head p * gd H y p) =
      (fun p:ℕ=>if p.Prime then d5 H p else 1):=by
    funext p
    simp only [head,gd,𝓻]
    split_ifs <;> first | omega | simp_all
  have htt:HasProd (gd H y) (nW H y):=by
    simpa only [nW,← ht.tprod_eq] using ht
  have Tz:=hh.mul htt
  rw [hp] at Tz
  simpa only [g9,𝒠.tprod_eq_tprod_ite] using Tz.tprod_eq
noncomputable def j7 {s q:ℕ} [NeZero q] (a:Fin s → ZMod q):ℝ :=
  ∑ x:ZMod q,∏ i:Fin s,if IsUnit (x-a i) then (1:ℝ) else 0
noncomputable def dV {s q:ℕ} [NeZero q] (a:Fin s → ZMod q):ℝ :=
  ((q:ℝ)/q.totient)^s * j7 a / q
theorem QY (q:ℕ) [NeZero q] :
    (∑ x:ZMod q,if IsUnit x then (1:ℝ) else 0) = (q.totient:ℝ):=by
  classical
  have he:(𝒝.filter fun x:ZMod q=>IsUnit x) =
      𝒝.image (fun x:(ZMod q)ˣ=>(x:ZMod q)):=by
    ext x
    simp only [𝒞,𝒥,true_and,𝒱]
    change IsUnit x ↔ ∃ u:(ZMod q)ˣ,(u:ZMod q) = x
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u,hu⟩
    · rintro ⟨u,rfl⟩
      exact u.isUnit
  simp only [← 𝒺,𝓂,nsmul_eq_mul,mul_one,he]
  rw [𝓘 _ Units.val_injective,𝓁,
    ZMod.card_units_eq_totient]
theorem IQ {q:ℕ} [NeZero q] (x:ZMod q) :
    (∑ a:ZMod q,if IsUnit (x-a) then (1:ℝ) else 0) = (q.totient:ℝ):=by
  classical
  have hh:=(Equiv.subLeft x).sum_comp (fun a:ZMod q=>if IsUnit a then (1:ℝ) else 0)
  exact hh.trans (QY q)
theorem Sd (s q:ℕ) [NeZero q] :
    (∑ a:Fin s → ZMod q,j7 a) = (q:ℝ)*(q.totient:ℝ)^s:=by
  classical
  unfold j7
  rw [𝓏]
  have hf (x:ZMod q) :
      (∑ a:Fin s → ZMod q,∏ i:Fin s,if IsUnit (x-a i) then (1:ℝ) else 0) =
      (q.totient:ℝ)^s:=by
    calc
      _ = ∏ _i:Fin s,∑ b:ZMod q,if IsUnit (x-b) then (1:ℝ) else 0 :=
        (𝕭 (fun (_i:Fin s) (b:ZMod q) =>
          if IsUnit (x-b) then (1:ℝ) else 0)).symm
      _ = _:=by simp only [IQ,𝔣,𝓁,𝓆]
  simp_rw [hf]
  simp
theorem JR (s q:ℕ) [NeZero q] :
    (∑ a:Fin s → ZMod q,dV a) = (q:ℝ)^s:=by
  classical
  have hq:(q:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne q
  have ht:(q.totient:ℝ) ≠ 0:=by
    exact_mod_cast (𝖁.mpr (NeZero.pos q)).ne'
  unfold dV
  rw [← 𝓊,← 𝒦,Sd]
  rw [div_pow]
  field_simp
theorem Se {s m n:ℕ} [NeZero m] [NeZero n]
    (hcop:m.Coprime n) (a:Fin s → ZMod (m*n)) :
    j7 a =
      j7 (fun i=>(𝔊 hcop (a i)).1) *
      j7 (fun i=>(𝔊 hcop (a i)).2):=by
  classical
  let e:=𝔊 hcop
  have hu (y:ZMod (m*n)):IsUnit y ↔ IsUnit (e y):=by
    constructor
    · intro hy
      exact hy.map e.toMonoidHom
    · intro hy
      have hh:=hy.map e.symm.toMonoidHom
      change IsUnit (e.symm (e y)) at hh
      simpa only [e.symm_apply_apply] using hh
  have hi (x:ZMod (m*n)) (i:Fin s) :
      (if IsUnit (x-a i) then (1:ℝ) else 0) =
      (if IsUnit ((e x).1-(e (a i)).1) then (1:ℝ) else 0) *
      (if IsUnit ((e x).2-(e (a i)).2) then (1:ℝ) else 0):=by
    simp only [hu,e.map_sub,Prod.isUnit_iff,Prod.fst_sub,Prod.snd_sub]
    split_ifs <;> first | omega | simp_all
  unfold j7
  simp_rw [hi,𝓒]
  have he:=e.toEquiv.sum_comp (fun x:ZMod m × ZMod n =>
      (∏ i:Fin s,if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i:Fin s,if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0))
  change _ = _ at he
  calc
    _ = ∑ x:ZMod m × ZMod n,
      (∏ i:Fin s,if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i:Fin s,if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0):=he
    _ = _:=by
      rw [𝓫]
      exact (ń
        (fun x:ZMod m=>∏ i:Fin s,if IsUnit (x-(e (a i)).1) then (1:ℝ) else 0)
        (fun x:ZMod n=>∏ i:Fin s,if IsUnit (x-(e (a i)).2) then (1:ℝ) else 0)).symm
theorem JT {s m n:ℕ} [NeZero m] [NeZero n]
    (hcop:m.Coprime n) (a:Fin s → ZMod (m*n)) :
    dV a =
      dV (fun i=>(𝔊 hcop (a i)).1) *
      dV (fun i=>(𝔊 hcop (a i)).2):=by
  rw [dV,Se hcop,Nat.totient_mul hcop]
  simp only [dV,𝔃,mul_div_mul_comm,mul_pow]
  ring
theorem Ru (s:ℕ) (P:Fin s → Prop) [DecidablePred P] :
    (∏ i:Fin s,if P i then (1:ℝ) else 0) = if ∀ i,P i then 1 else 0:=by
  classical
  by_cases h:∀ i,P i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i,hi⟩:=not_forall.mp h
    exact Finset.prod_eq_zero (𝒥 i) (if_neg hi)
theorem Rw {s p:ℕ} [NeZero p] (hp:𝒯 p) (a:Fin s → ZMod p) :
    j7 a = (p:ℝ) - (𝒝.image a).card:=by
  classical
  let:Fact p.Prime:=⟨hp⟩
  have he:(𝒝.filter fun x:ZMod p=>∀ i,x ≠ a i) = 𝒝 \ 𝒝.image a:=by
    ext x
    simp [eq_comm]
  unfold j7
  simp_rw [isUnit_iff_ne_zero,sub_ne_zero,Ru]
  simp only [← 𝒺,𝓂,nsmul_eq_mul,mul_one,he]
  rw [Finset.card_sdiff_of_subset (𝔹 _),𝕵]
  · simp [ZMod.card]
  · exact 𝓳 (𝔹 _)
theorem Gd {s p:ℕ} [NeZero p] (hp:𝒯 p) (a:Fin s → ZMod p) :
    dV a =
      (1 - ((𝒝.image a).card:ℝ)/(p:ℝ)) / (1-1/(p:ℝ))^s:=by
  classical
  have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hp1:(p:ℝ)-1 ≠ 0:=sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [dV,Rw hp,Nat.totient_prime hp]
  rw [𝕵 hp.one_le,𝓱]
  have hd:(1:ℝ)-1/p = ((p:ℝ)-1)/p:=by field_simp
  rw [hd]
  simp only [div_pow]
  field_simp
noncomputable def gR {s:ℕ} (a:Fin s → ℤ) (q:ℕ):ℝ :=
  if h:q=0 then 0 else
    let _:NeZero q:=⟨h⟩
    dV (fun i=>(a i:ZMod q))
theorem nD {s q:ℕ} [NeZero q] (a:Fin s → ℤ) :
    gR a q = dV (fun i=>(a i:ZMod q)):=by
  simp only [gR,dif_neg (NeZero.ne q)]
theorem Sh {s m n:ℕ} [NeZero m] [NeZero n]
    (hcop:m.Coprime n) (a:Fin s → ℤ) :
    gR a (m*n) = gR a m * gR a n:=by
  simp only [nD]
  rw [JT hcop]
  simp only [map_intCast,Prod.fst_intCast,Prod.snd_intCast]
theorem Sj {s:ℕ} (a:Fin s → ℤ):gR a 1 = 1:=by
  classical
  have hu (x:ZMod 1):IsUnit x:=by
    convert isUnit_one (M:=ZMod 1) using 1
    exact Subsingleton.elim _ _
  simp only [nD,dV,j7,hu,ite_true]
  simp
theorem Qt {s:ℕ} (a:Fin s → ℤ) (P:Finset ℕ)
    (hP:∀ p ∈ P,𝒯 p) :
    gR a (∏ p ∈ P,p) = ∏ p ∈ P,gR a p:=by
  classical
  induction P using 𝔀 with
  | empty=>simp [Sj]
  | @insert p P hp ih =>
    have hpP:=hP p (𝓗 p P)
    have hP' (q) (hq:q ∈ P):=hP q (𝓐 hq)
    let hp0:NeZero p:=⟨hpP.ne_zero⟩
    let TK:NeZero (∏ q ∈ P,q):=⟨𝖅.mpr
      (fun q hq=>(hP' q hq).ne_zero)⟩
    have hc:p.Coprime (∏ q ∈ P,q):=𝓦.prod_right fun q hq=>by
      apply hpP.coprime_iff_not_dvd.mpr
      intro hd
      have he:=((hP' q hq).dvd_iff_eq hpP.ne_one).mp hd
      exact hp (he.symm ▸ hq)
    simp only [𝔺 hp]
    rw [Sh hc,ih hP']
theorem Gh {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    0 ≤ j7 a:=by
  unfold j7
  positivity
theorem SX {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    j7 a ≤ (q:ℝ):=by
  classical
  calc
    _ ≤ ∑ _x:ZMod q,(1:ℝ):=by
      unfold j7
      apply 𝒨
      intro x _
      exact 𝖞 (fun _ _=>by positivity) (fun _ _=>by split_ifs <;> norm_num)
    _ = _:=by simp
theorem nF {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    0 ≤ dV a :=
  div_nonneg (mul_nonneg (by positivity) (Gh a)) (𝒲 _)
theorem KX {s q:ℕ} [NeZero q] (a:Fin s → ZMod q) :
    dV a ≤ (q:ℝ)^s:=by
  have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
  have ht:(1:ℝ) ≤ q.totient:=by exact_mod_cast 𝖁.mpr (NeZero.pos q)
  have hdiv:(q:ℝ)/q.totient ≤ q:=(div_le_self hq.le ht)
  unfold dV
  calc
    _ ≤ (q:ℝ)^s * q / q:=div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv s) (SX a)
        (Gh a) (by positivity)) hq.le
    _ = _:=mul_div_cancel_right₀ _ hq.ne'
theorem JX (H:Finset ℤ) {q:ℕ} [NeZero q] :
    g7 H q = (H.image fun a:ℤ=>(a:ZMod q)).card:=by
  classical
  have he:(H.image fun a=>a % (q:ℤ)).image (fun a:ℤ=>(a:ZMod q)) =
      H.image (fun a:ℤ=>(a:ZMod q)):=by
    rw [𝔾]
    congr 1
    funext a
    exact ZMod.intCast_mod a q
  rw [← he]
  symm
  apply 𝔿
  intro a ha b hb heq
  obtain ⟨a',_,rfl⟩:=𝒱.mp ha
  obtain ⟨b',_,rfl⟩:=𝒱.mp hb
  have hh:=(ZMod.intCast_eq_intCast_iff _ _ q).mp heq
  change (a' % (q:ℤ)) % (q:ℤ) = (b' % (q:ℤ)) % (q:ℤ) at hh
  simpa only [Int.emod_emod] using hh
theorem O4 {s p:ℕ} (hp:𝒯 p) (a:Fin s → ℤ)
    (ha:𝒢 a) :
    gR a p = d5 (𝒝.image a) p:=by
  let:NeZero p:=⟨hp.ne_zero⟩
  rw [nD,Gd hp,d5,
    JX,𝔾, 𝓘 _ ha,𝓁,𝓆]
  rfl
theorem KY {s y:ℕ} (a:Fin s → ℤ) (ha:𝒢 a) :
    gR a (∏ p ∈ 𝓢 y,p) = qH (𝒝.image a) y:=by
  rw [Qt a _ (fun p hp=>(𝓻.mp hp).2)]
  exact 𝓄 rfl fun p hp=>O4 (𝓻.mp hp).2 a ha
def vZ (h q c:ℕ):Finset ℕ:=(𝓴 h).filter fun n=>n%q=c
theorem K3 (h:ℕ) {q c:ℕ} (hq:0<q) (hc:c<q) :
    h/q ≤ (vZ h q c).card ∧ (vZ h q c).card ≤ h/q+1:=by
  have hlo:(𝓴 (h/q)).card ≤ (vZ h q c).card:=by
    apply 𝓜 (fun k=>q*k+c)
    · intro k hk
      have hh:=𝔕 q (Nat.succ_le_of_lt (𝓖.mp hk))
      have hh':q*k+q ≤ q*(h/q):=by simpa only [Nat.mul_succ] using hh
      refine 𝒞.mpr ⟨𝓖.mpr (by
        change q*k+c<h
        have hd:q*(h/q) ≤ h:=by simpa only [𝔑] using 𝕠 h q
        omega),?_⟩
      simp only [𝕿,Nat.mul_mod_right,zero_add,𝓺 hc]
    · intro k _ l _ heq
      exact 𝖇 hq (Ă heq)
  have hup:(vZ h q c).card ≤ (𝓴 (h/q+1)).card:=by
    apply 𝓜 (fun n=>n/q)
    · intro n hn
      have hh:n/q ≤ h/q:=𝔰 (𝓖.mp (𝒞.mp hn).1).le
      exact 𝓖.mpr (by dsimp only; omega)
    · intro n hn m hm heq
      have WX:=(𝒞.mp hn).2
      have WZ:=(𝒞.mp hm).2
      have Wj:=𝓭 n q
      have Wk:=𝓭 m q
      change n/q=m/q at heq
      rw [heq,WX] at Wj
      rw [WZ] at Wk
      omega
  simpa only [Finset.card_range] using And.intro hlo hup
noncomputable def tO (a:ℤ) (h q:ℕ) [NeZero q] (r:ZMod q):Finset (Fin h) :=
  𝒝.filter fun n=>(a:ZMod q)+(n:ℕ)=r
theorem w8 (a:ℤ) (h q:ℕ) [NeZero q] (r:ZMod q) :
    h/q ≤ (tO a h q r).card ∧ (tO a h q r).card ≤ h/q+1:=by
  classical
  have hpred (n:ℕ):(a:ZMod q)+(n:ZMod q)=r ↔ n%q=(r-(a:ZMod q)).val:=by
    rw [← eq_sub_iff_add_eq']
    constructor
    · intro he
      simpa only [Č] using congrArg ZMod.val he
    · intro he
      apply ZMod.val_injective q
      simpa only [Č] using he
  have hc:(tO a h q r).card = (vZ h q (r-(a:ZMod q)).val).card:=by
    apply Finset.card_bij (fun (n:Fin h) _=>(n:ℕ))
    · intro n hn
      refine 𝒞.mpr ⟨𝓖.mpr n.isLt,?_⟩
      exact (hpred n).mp (𝒞.mp hn).2
    · intro n _ m _ he
      exact Fin.ext he
    · intro n hn
      obtain ⟨hn,hmod⟩:=𝒞.mp hn
      refine ⟨⟨n,𝓖.mp hn⟩,?_,rfl⟩
      exact 𝒞.mpr ⟨𝒥 _,(hpred n).mpr hmod⟩
  rw [hc]
  exact K3 h (NeZero.pos q) (ZMod.val_lt _)
noncomputable def jM {s h q:ℕ} (a:Fin s → ℤ) (n:Fin s → Fin h):Fin s → ZMod q :=
  fun i=>(a i:ZMod q)+(n i:ℕ)
theorem L7 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ) (r:Fin s → ZMod q) :
    (𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card =
      ∏ i:Fin s,(tO (a i) h q (r i)).card:=by
  classical
  have he:(𝒝.filter fun n:Fin s → Fin h=>jM a n = r) = 𝓥 (fun i=>tO (a i) h q (r i)):=by
    ext n
    simp only [𝒞,𝒥,true_and,𝒰,
      tO,funext_iff,jM]
  rw [he,ň]
theorem L9 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ)
    (f:(Fin s → ZMod q) → ℝ) (hf:∀ r,0≤f r) :
    ((h/q:ℕ):ℝ)^s * (∑ r,f r) ≤ (∑ n:Fin s → Fin h,f (jM a n)) ∧
    (∑ n:Fin s → Fin h,f (jM a n)) ≤ ((h/q+1:ℕ):ℝ)^s * (∑ r,f r):=by
  classical
  have he:(∑ n:Fin s → Fin h,f (jM a n)) =
      ∑ r:Fin s → ZMod q,
        ((𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card:ℝ) * f r:=by
    rw [← Finset.sum_fiberwise 𝒝 (jM (q:=q) a) (fun n=>f (jM a n))]
    apply 𝒡 rfl
    intro r _
    calc
      _ = ∑ _n ∈ 𝒝.filter (fun n:Fin s → Fin h=>jM a n = r),f r:=by
        apply 𝒡 rfl
        intro n hn
        rw [(𝒞.mp hn).2]
      _ = _:=by simp
  rw [he]
  have hcard (r:Fin s → ZMod q):((h/q:ℕ):ℝ)^s ≤
      ((𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card:ℝ) ∧
      ((𝒝.filter fun n:Fin s → Fin h=>jM a n = r).card:ℝ) ≤
        ((h/q+1:ℕ):ℝ)^s:=by
    rw [L7,𝔚]
    constructor
    · calc
        _ = ∏ _i:Fin s,((h/q:ℕ):ℝ):=by simp
        _ ≤ _:=𝓪 (fun _ _=>by positivity) fun i _=>by
          exact_mod_cast (w8 (a i) h q (r i)).1
    · calc
        _ ≤ ∏ _i:Fin s,((h/q+1:ℕ):ℝ) := 𝓪 (fun _ _=>by positivity) fun i _=>by
            exact_mod_cast (w8 (a i) h q (r i)).2
        _ = _:=by simp
  simp only [𝒦]
  exact ⟨𝒨 fun r _=>mul_le_mul_of_nonneg_right (hcard r).1 (hf r), 𝒨 fun r _=>mul_le_mul_of_nonneg_right (hcard r).2 (hf r)⟩
def cw {s h:ℕ} (a:Fin s → ℤ) (n:Fin s → Fin h):Fin s → ℤ :=
  fun i=>a i + (n i:ℕ)
theorem K4 {s h:ℕ} (a:Fin s → ℤ) {i j:Fin s} (hij:i≠j) :
    (𝒝.filter fun n:Fin s → Fin h=>cw a n i = cw a n j).card ≤
      h^(s-1):=by
  classical
  have hc:𝒣 {k:Fin s // k ≠ j} = s-1:=by
    rw [Ň]
    simp
  calc
    _ ≤ (𝒝:Finset ({k:Fin s // k ≠ j} → Fin h)).card:=by
      apply 𝓜 (fun n k=>n k.val)
      · intro n _
        exact 𝒥 _
      · intro n hn m hm he
        have hi:=congrFun he ⟨i,hij⟩
        have hn':=(𝒞.mp hn).2
        have hm':=(𝒞.mp hm).2
        funext k
        by_cases hk:k=j
        · subst k
          unfold cw at hn' hm'
          have hci:(n i:ℕ)=(m i:ℕ):=congrArg Fin.val hi
          apply Fin.ext
          omega
        · exact congrFun he ⟨k,hk⟩
    _ = _:=by simp only [𝓁,𝕮,𝓆,hc]
theorem IT {s h:ℕ} (a:Fin s → ℤ) :
    (𝒝.filter fun n:Fin s → Fin h=>¬ 𝒢 (cw a n)).card ≤
      s^2 * h^(s-1):=by
  classical
  let pairs:Finset (Fin s × Fin s):=𝒝.filter fun ij=>ij.1 ≠ ij.2
  let bad (ij:Fin s × Fin s):=𝒝.filter fun n:Fin s → Fin h =>
    cw a n ij.1 = cw a n ij.2
  have hsub:(𝒝.filter fun n:Fin s → Fin h=>¬ 𝒢 (cw a n)) ⊆
      pairs.biUnion bad:=by
    intro n hn
    have hni:=(𝒞.mp hn).2
    simp only [𝒢,not_forall] at hni
    obtain ⟨i,j,he,hne⟩:=hni
    exact 𝔙.mpr ⟨(i,j),𝒞.mpr ⟨𝒥 _,hne⟩,
      𝒞.mpr ⟨𝒥 _,he⟩⟩
  calc
    _ ≤ (pairs.biUnion bad).card:=𝓳 hsub
    _ ≤ pairs.card * h^(s-1):=Finset.card_biUnion_le_card_mul pairs bad _ fun ij hij =>
      K4 a (𝒞.mp hij).2
    _ ≤ s^2 * h^(s-1):=Nat.mul_le_mul_right _ (by
      calc
        pairs.card ≤ (𝒝:Finset (Fin s × Fin s)).card:=𝖌 _ _
        _ = _:=by simp [pow_two])
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def aW {s h:ℕ} (a:Fin s → ℤ):Finset (Fin s → Fin h) :=
  𝒝.filter fun n=>𝒢 (cw a n)
noncomputable def lV {s h:ℕ} (a:Fin s → ℤ) (q:ℕ):ℝ :=
  (∑ n:Fin s → Fin h,gR (cw a n) q)/(h:ℝ)^s
noncomputable def fO {s h:ℕ} (a:Fin s → ℤ) (q:ℕ):ℝ :=
  (∑ n ∈ aW (h:=h) a,gR (cw a n) q)/(h:ℝ)^s
noncomputable def i9 {s h:ℕ} (a:Fin s → ℤ):ℝ :=
  (∑ n ∈ aW (h:=h) a,g9 (𝒝.image (cw a n)))/(h:ℝ)^s
theorem O5 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ) (n:Fin s → Fin h) :
    gR (cw a n) q = dV (jM (q:=q) a n):=by
  rw [nD]
  congr 1
  funext i
  simp only [cw,jM,Int.cast_add,Int.cast_natCast]
theorem w9 {s h q:ℕ} [NeZero q] (hh:0<h) (hq:q≤h)
    (a:Fin s → ℤ) :
    (1-(q:ℝ)/h)^s ≤ lV (h:=h) a q ∧
    lV (h:=h) a q ≤ (1+(q:ℝ)/h)^s:=by
  have Sl:(0:ℝ)<h:=by exact_mod_cast hh
  have S8:(q:ℝ)≤h:=by exact_mod_cast hq
  have hdiv:((h/q:ℕ):ℝ)*(q:ℝ) ≤ h:=by exact_mod_cast 𝕠 h q
  have hfloor:(h:ℝ)-(q:ℝ) ≤ ((h/q:ℕ):ℝ)*(q:ℝ):=by
    have he:=𝓭 h q
    have hm:=𝔜 h (NeZero.pos q)
    have heR:((h/q:ℕ):ℝ)*(q:ℝ)+(h%q:ℕ)=h:=by
      exact_mod_cast (by simpa only [𝔑] using he:h/q*q+h%q=h)
    have hmR:((h%q:ℕ):ℝ)<q:=by exact_mod_cast hm
    linarith
  have hb:=L9 (h:=h) a (@dV s q _) nF
  rw [JR] at hb
  simp_rw [← O5] at hb
  unfold lV
  constructor
  · calc
      _ = ((h:ℝ)-(q:ℝ))^s/(h:ℝ)^s:=by rw [← div_pow]; congr 1; field_simp
      _ ≤ (((h/q:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s:=div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr S8) hfloor s) (by positivity)
      _ ≤ _:=by rw [mul_pow]; exact div_le_div_of_nonneg_right hb.1 (by positivity)
  · calc
      _ ≤ (((h/q+1:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s:=by
        rw [mul_pow]; exact div_le_div_of_nonneg_right hb.2 (by positivity)
      _ ≤ ((h:ℝ)+(q:ℝ))^s/(h:ℝ)^s:=div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) s) (by positivity)
      _ = _:=by rw [← div_pow]; congr 1; field_simp
theorem r7 {s h q:ℕ} [NeZero q] (a:Fin s → ℤ) :
    fO (h:=h) a q ≤ lV (h:=h) a q:=by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply 𝒼 (𝕖 _ _)
  intro n _ _
  rw [nD]
  exact nF _
theorem AH {s h q:ℕ} [NeZero q] (hh:0<h)
    (a:Fin s → ℤ) :
    lV (h:=h) a q - fO (h:=h) a q ≤
      (s:ℝ)^2*(q:ℝ)^s/(h:ℝ):=by
  classical
  by_cases hs:s=0
  · subst s
    have hall:aW (h:=h) a = 𝒝:=by
      ext n
      simp [aW,𝒢]
    simp [lV,fO,hall]
  have Sl:(0:ℝ)<h:=by exact_mod_cast hh
  have hsum:=Finset.sum_filter_add_sum_filter_not (𝒝:Finset (Fin s → Fin h))
    (fun n=>𝒢 (cw a n)) (fun n=>gR (cw a n) q)
  have hb:(∑ n ∈ 𝒝.filter (fun n:Fin s → Fin h=>¬𝒢 (cw a n)),
      gR (cw a n) q) ≤ (s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s:=by
    calc
      _ ≤ ((𝒝.filter fun n:Fin s → Fin h=>¬𝒢 (cw a n)).card:ℝ) *
          (q:ℝ)^s:=by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ ((q:ℝ)^s) (fun n _=>by
          rw [nD]
          exact KX _)
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast IT (h:=h) a)
        (by positivity)
  unfold lV fO aW
  rw [← sub_div]
  calc
    _ ≤ ((s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s)/(h:ℝ)^s:=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hsum]
    _ = _:=by
      have hp:(h:ℝ)^s=(h:ℝ)^(s-1)*(h:ℝ):=by
        rw [← pow_succ]; congr 1; omega
      rw [hp]
      field_simp
noncomputable def j9 (s h q:ℕ):ℝ :=
  |(1-(q:ℝ)/h)^s-1| + |(1+(q:ℝ)/h)^s-1| + (s:ℝ)^2*(q:ℝ)^s/h
theorem C4 {s h q:ℕ} [NeZero q] (hh:0<h) (hq:q≤h)
    (a:Fin s → ℤ) :
    |fO (h:=h) a q-1| ≤ j9 s h q:=by
  have hb:=w9 hh hq a
  have hd:=AH (q:=q) hh a
  have hle:=r7 (q:=q) (h:=h) a
  unfold j9
  apply abs_le.mpr
  constructor
  · have hl:=neg_abs_le ((1-(q:ℝ)/h)^s-1)
    have hpos:=abs_nonneg ((1+(q:ℝ)/h)^s-1)
    linarith
  · have hu:=le_abs_self ((1+(q:ℝ)/h)^s-1)
    have hpos:=abs_nonneg ((1-(q:ℝ)/h)^s-1)
    have hnn:0≤(s:ℝ)^2*(q:ℝ)^s/h:=by positivity
    linarith
noncomputable def dH (s M y:ℕ):ℝ :=
  2*((s:ℝ)^2*(2:ℝ)^s)/(y:ℝ) +
    4*(s:ℝ)*((s*(s-1):ℕ):ℝ)*𝒜 M/((y:ℝ)*𝒜 y)
theorem EK {s M y:ℕ} (a:Fin s → ℤ)
    (ha:𝒢 a) (hy:1<y)
    (hd:∀ i j,(a i-a j).natAbs ≤ M) :
    jV (𝒝.image a) y ≤ dH s M y:=by
  have hc:(𝒝.image a).card=s:=by
    rw [𝓘 _ ha,𝓁,𝓆]
  have hb:=O2 (𝒝.image a) (M:=M) (by
    intro x hx z hz
    obtain ⟨i,_,rfl⟩:=𝒱.mp hx
    obtain ⟨j,_,rfl⟩:=𝒱.mp hz
    exact hd i j)
  rw [hc] at hb
  have hl:𝒜 (iw (𝒝.image a)) ≤
      ((s*(s-1):ℕ):ℝ)*𝒜 M:=by
    rw [← 𝖍]
    apply 𝓋
    · exact_mod_cast Br (𝒝.image a)
    · exact_mod_cast hb
  unfold jV dH
  rw [hc]
  apply add_le_add le_rfl
  calc
    _ ≤ 4*(s:ℝ)*(((s*(s-1):ℕ):ℝ)*𝒜 M)/((y:ℝ)*𝒜 y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_nonneg (by positivity) (𝒬 (by exact_mod_cast (show 1≤y by omega))))
    _ = _:=by ring
def nI {s h:ℕ} (a:Fin s → ℤ) (M:ℕ):Prop :=
  ∀ (n:Fin s → Fin h) i j,(cw a n i-cw a n j).natAbs ≤ M
theorem Cc (s:ℕ) {M y:ℕ} (hM:0<M) (hy:1<y) :
    0 ≤ dH s M y:=by
  have Yp:0≤𝒜 (M:ℝ):=𝒬 (by exact_mod_cast hM)
  have WS:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast (show 1≤y by omega))
  unfold dH
  positivity
theorem C7 {s h M y:ℕ} (a:Fin s → ℤ)
    (hy:1<y) (hys:2*s≤y) (hd:nI (h:=h) a M)
    (hB:dH s M y≤1) :
    |i9 (h:=h) a-fO (h:=h) a (primorial y)| ≤
      2*dH s M y*fO (h:=h) a (primorial y):=by
  classical
  let:NeZero (primorial y):=⟨(primorial_pos y).ne'⟩
  have hpoint (n:Fin s → Fin h) (hn:n∈aW a) :
      |g9 (𝒝.image (cw a n))-gR (cw a n) (primorial y)| ≤
      2*dH s M y*gR (cw a n) (primorial y):=by
    have hi:=(𝒞.mp hn).2
    have hc:(𝒝.image (cw a n)).card=s:=by
      rw [𝓘 _ hi,𝓁,𝓆]
    have hut:=EK (cw a n) hi hy (hd n)
    have ht:=QX (𝒝.image (cw a n)) hy (by simpa only [hc] using hys)
      (hut.trans hB)
    have hp:0 ≤ gR (cw a n) (primorial y):=by
      rw [nD]
      exact nF _
    rw [vG _ hy (by simpa only [hc] using hys),
      ← KY _ hi,← primorial_eq_prod_primesLE]
    calc
      _ = gR (cw a n) (primorial y)*|nW (𝒝.image (cw a n)) y-1|:=by
        rw [← mul_sub_one,abs_mul,abs_of_nonneg hp]
      _ ≤ gR (cw a n) (primorial y)*(2*dH s M y) :=
        mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hut (by norm_num))) hp
      _ = _:=by ring
  unfold i9 fO
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity:0≤(h:ℝ)^s),← 𝓈]
  calc
    _ ≤ (∑ n ∈ aW a,|g9 (𝒝.image (cw a n))-
        gR (cw a n) (primorial y)|)/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝕄 _ _) (by positivity)
    _ ≤ (∑ n ∈ aW a,2*dH s M y*
        gR (cw a n) (primorial y))/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝒨 hpoint) (by positivity)
    _ = _:=by rw [← 𝒦]; ring
theorem Oe {s h M y:ℕ} (a:Fin s → ℤ) (hh:0<h)
    (hM:0<M) (hy:1<y) (hys:2*s≤y) (hd:nI (h:=h) a M)
    (hB:dH s M y≤1) (hq:primorial y≤h) :
    |i9 (h:=h) a-1| ≤ j9 s h (primorial y) +
      2*dH s M y*(1+(primorial y:ℝ)/h)^s:=by
  let:NeZero (primorial y):=⟨(primorial_pos y).ne'⟩
  have hb:=Cc s hM hy
  calc
    _ ≤ |i9 (h:=h) a-fO (h:=h) a (primorial y)| +
        |fO (h:=h) a (primorial y)-1|:=abs_sub_le _ _ _
    _ ≤ 2*dH s M y*fO (h:=h) a (primorial y) +
        j9 s h (primorial y):=add_le_add
      (C7 a hy hys hd hB) (C4 hh hq a)
    _ ≤ 2*dH s M y*(1+(primorial y:ℝ)/h)^s +
        j9 s h (primorial y):=add_le_add_left
      (mul_le_mul_of_nonneg_left ((r7 (q:=primorial y) a).trans (w9 hh hq a).2)
        (show 0 ≤ 2*dH s M y from mul_nonneg (by norm_num) hb)) _
    _ = _:=by ring
noncomputable def jC (s:ℕ):ℝ:=2*((s:ℝ)+1)*𝒜 4
noncomputable def e8 (s h:ℕ):ℕ:=⌊𝒜 h/jC s⌋₊
theorem lA (s:ℕ):0<jC s:=by
  unfold jC
  positivity
theorem nQ (s:ℕ):Tendsto (e8 s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const (lA s)
    (𝒸.comp tendsto_natCast_atTop_atTop))
theorem EO (s:ℕ) :
    Tendsto (fun h:ℕ=>(e8 s h:ℝ)/𝒜 h) atTop (𝓝 (1/jC s)):=by
  have hh:=(tendsto_nat_floor_mul_div_atTop (a:=1/jC s)
    (one_div_nonneg.mpr (lA s).le)).comp
    (𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [e8,one_div_mul_eq_div,𝒷] using hh
theorem C8 (s:ℕ) :
    Tendsto (fun h:ℕ=>𝒜 h/(e8 s h:ℝ)) atTop (𝓝 (jC s)):=by
  simpa only [inv_div,one_div,inv_inv] using (EO s).inv₀
    (one_div_ne_zero (lA s).ne')
theorem v7 (s:ℕ) {h:ℕ} (hh:0<h) :
    (primorial (e8 s h):ℝ)^(s+1) ≤ (h:ℝ)^(1/2:ℝ):=by
  have Sl:(0:ℝ)<h:=by exact_mod_cast hh
  have hlog:0≤𝒜 (h:ℝ):=𝒬 (by exact_mod_cast hh)
  have hfloor:=𝔨 (div_nonneg hlog (lA s).le)
  change (e8 s h:ℝ) ≤ 𝒜 h/jC s at hfloor
  have hb:=(le_div_iff₀ (lA s)).mp hfloor
  have hexp:((e8 s h:ℝ)*((s:ℝ)+1))*𝒜 4 ≤ 𝒜 h*(1/2):=by
    unfold jC at hb
    nlinarith
  calc
    _ ≤ ((4:ℝ)^(e8 s h))^(s+1):=pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast primorial_le_four_pow (e8 s h)) _
    _ = 𝒤 (((e8 s h:ℝ)*((s:ℝ)+1))*𝒜 4):=by
      rw [← pow_mul,← 𝔶 (by norm_num:(0:ℝ)<4),← Ď]
      rw [𝖏]
      push_cast
      congr 1
    _ ≤ _:=by rw [𝓾 Sl]; exact 𝓡.mpr hexp
theorem nC (s r:ℕ) (hr:r ≤ s+1) :
    Tendsto (fun h:ℕ=>(primorial (e8 s h):ℝ)^r/(h:ℝ)) atTop (𝓝 0):=by
  have ht:Tendsto (fun h:ℕ=>(h:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact 𝔡 fun h=>by positivity
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have Sl:(0:ℝ)<h:=by exact_mod_cast hh
    calc
      _ ≤ (primorial (e8 s h):ℝ)^(s+1)/(h:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (Nat.pow_le_pow_right
          (primorial_pos (e8 s h)) hr)) Sl.le
      _ ≤ (h:ℝ)^(1/2:ℝ)/(h:ℝ):=div_le_div_of_nonneg_right
        (v7 s (by omega)) Sl.le
      _ = _:=by
        have he:=𝕉 Sl (1/2:ℝ) 1
        norm_num only [𝓩,show (1/2:ℝ)-1=-(1/2) by norm_num] at he
        exact he.symm
theorem kW (s:ℕ) :
    Tendsto (fun h:ℕ=>(primorial (e8 s h):ℝ)/(h:ℝ)) atTop (𝓝 0):=by
  simpa only [pow_one] using nC s 1 (by omega)
theorem yP (s:ℕ) {K:ℕ} (hK:0<K) :
    Tendsto (fun h:ℕ=>𝒜 (K*h:ℕ)/(e8 s h:ℝ)) atTop (𝓝 (jC s)):=by
  have hy:=tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (nQ s)
  have hz:Tendsto (fun h:ℕ=>𝒜 (K:ℝ)/(e8 s h:ℝ)) atTop (𝓝 0):=by
    simpa only [mul_zero,div_eq_mul_inv,Pi.inv_apply,𝓅] using hy.inv_tendsto_atTop.const_mul (𝒜 (K:ℝ))
  have ht:=hz.add (C8 s)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  rw [𝔃,𝖎 (by exact_mod_cast hK.ne') (by exact_mod_cast (show h≠0 by omega)),add_div]
theorem o7 (s:ℕ) {K:ℕ} (hK:0<K) :
    Tendsto (fun h:ℕ=>dH s (K*h) (e8 s h)) atTop (𝓝 0):=by
  have hy:=tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (nQ s)
  have hl:=𝒸.comp hy
  have ht:=(hy.inv_tendsto_atTop.const_mul (2*((s:ℝ)^2*(2:ℝ)^s))).add
    (((yP s hK).mul hl.inv_tendsto_atTop).const_mul
      (4*(s:ℝ)*((s*(s-1):ℕ):ℝ)))
  simp only [mul_zero,add_zero] at ht
  convert ht using 1
  ext h
  unfold dH
  simp only [div_eq_mul_inv,mul_inv_rev,Pi.inv_apply,𝓅]
  ring
theorem IU (s:ℕ) :
    Tendsto (fun h:ℕ=>j9 s h (primorial (e8 s h))) atTop (𝓝 0):=by
  have hq:=kW s
  have hl:=((tendsto_const_nhds (x:=(1:ℝ)).sub hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hu:=((tendsto_const_nhds (x:=(1:ℝ)).add hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hd:=(nC s s (by omega)).const_mul ((s:ℝ)^2)
  have ht:=(hl.abs.add hu.abs).add hd
  simp only [sub_zero,one_pow,sub_self,add_zero,abs_zero,mul_zero] at ht
  convert ht using 1
  ext h
  unfold j9
  ring
noncomputable def K5 (s K h:ℕ):ℝ :=
  j9 s h (primorial (e8 s h)) +
    2*dH s (K*h) (e8 s h)*
      (1+(primorial (e8 s h):ℝ)/h)^s
theorem K6 (s:ℕ) {K:ℕ} (hK:0<K) :
    Tendsto (K5 s K) atTop (𝓝 0):=by
  have ht:=(IU s).add
    (((o7 s hK).const_mul 2).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).add (kW s) |>.pow s))
  simp only [mul_zero,zero_mul,add_zero] at ht
  exact ht
theorem AO (s:ℕ) {K:ℕ} (hK:0<K) :
    ∀ᶠ h:ℕ in atTop,∀ a:Fin s → ℤ,nI (h:=h) a (K*h) →
      |i9 (h:=h) a-1| ≤ K5 s K h:=by
  have hB:=(o7 s hK).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))
  have hq:=(kW s).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))
  filter_upwards [eventually_ge_atTop 1,(nQ s).eventually_ge_atTop 2,
      (nQ s).eventually_ge_atTop (2*s),hB,hq] with h hh hy hys hB hq
  intro a hd
  have XQ:primorial (e8 s h) ≤ h:=by
    have Sl:(0:ℝ)<h:=by exact_mod_cast hh
    have ht:=(div_lt_one Sl).mp hq
    exact_mod_cast ht.le
  exact Oe a (by omega) (Nat.mul_pos hK (by omega)) (by omega) hys hd hB.le XQ
theorem Mb (s:ℕ) {K:ℕ} (hK:0<K) {ε:ℝ} (hε:0<ε) :
    ∃ h₀:ℕ,∀ h≥h₀,∀ a:Fin s → ℤ,nI (h:=h) a (K*h) →
      |i9 (h:=h) a-1| < ε:=by
  have he:=(K6 s hK).eventually (gt_mem_nhds hε)
  have hb:=(AO s hK).and he
  obtain ⟨h₀,hh₀⟩:=Filter.eventually_atTop.mp hb
  exact ⟨h₀,fun h hh a hd=>((hh₀ h hh).1 a hd).trans_lt (hh₀ h hh).2⟩
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
theorem l8 (s:ℝ) (n:ℕ) :
    0 ≤ 𝒧 n / ((n:ℝ)^s*𝒜 n):=by
  positivity
theorem C9 (s:ℝ) (n:ℕ) :
    𝒧 n / ((n:ℝ)^s*𝒜 n) ≤ 1/(n:ℝ)^s:=by
  by_cases hn:n≤1
  · interval_cases n <;> simp
    positivity
  have hnR:(1:ℝ)<n:=by exact_mod_cast (show 1<n by omega)
  have hlog:0<𝒜 (n:ℝ):=𝔍 hnR
  have hpow:0<(n:ℝ)^s:=𝕚 (by linarith) _
  calc
    _ ≤ 𝒜 (n:ℝ)/((n:ℝ)^s*𝒜 n) :=
      div_le_div_of_nonneg_right Ė (mul_pos hpow hlog).le
    _ = _:=by field_simp
theorem Gk (X:ℕ) {s:ℝ} (hs:1<s) :
    (∑ p ∈ 𝓢 X,1/(p:ℝ)^s) ≤ 𝒜 (riemannZeta (s:ℂ)).re:=by
  have hsum:Summable (fun n:ℕ=>𝒧 n / ((n:ℝ)^s*𝒜 n)) :=
    (𝓮.mpr hs).of_nonneg_of_le
      (l8 s) (C9 s)
  rw [log_riemannZeta_eq hs]
  calc
    _ = ∑ p ∈ 𝓢 X,𝒧 p / ((p:ℝ)^s*𝒜 p):=by
      apply 𝒡 rfl
      intro p hp
      have hpP:=(𝓻.mp hp).2
      have hl:𝒜 (p:ℝ)≠0:=(𝔍 (by exact_mod_cast hpP.one_lt)).ne'
      rw [𝓽 hpP]
      field_simp
    _ ≤ _:=Summable.sum_le_tsum _ (fun n _=>l8 s n) hsum
theorem Mc (X:ℕ) (hX:2≤X) :
    (∑ p ∈ 𝓢 X,(1:ℝ)/p) ≤ 𝒤 1*𝒜 (riemannZeta ((1+1/𝒜 X:ℝ):ℂ)).re:=by
  have hlog:0<𝒜 (X:ℝ):=𝔍 (by exact_mod_cast hX)
  have hs:1<(1:ℝ)+1/𝒜 X:=lt_add_of_pos_right 1 (one_div_pos.mpr hlog)
  calc
    _ ≤ ∑ p ∈ 𝓢 X,𝒤 1*(1/(p:ℝ)^(1+1/𝒜 X)):=by
      apply 𝒨
      intro p hp
      have hpP:=(𝓻.mp hp).2
      have hpX:=(𝓻.mp hp).1
      have hp0:(0:ℝ)<p:=by exact_mod_cast hpP.pos
      have XR:𝒜 (p:ℝ)≤𝒜 (X:ℝ):=𝓋 hp0 (by exact_mod_cast hpX)
      have he:(p:ℝ)^(1/𝒜 X:ℝ) ≤ 𝒤 1:=by
        rw [𝓾 hp0]
        apply 𝓡.mpr
        simpa only [mul_one_div] using (div_le_one hlog).mpr XR
      calc
        _ = (p:ℝ)^(1/𝒜 X:ℝ)/(p:ℝ)^(1+1/𝒜 X:ℝ):=by
          rw [𝔇 hp0,𝓩]
          field_simp
        _ ≤ 𝒤 1/(p:ℝ)^(1+1/𝒜 X:ℝ):=div_le_div_of_nonneg_right he (by positivity)
        _ = _:=by ring
    _ = 𝒤 1*(∑ p ∈ 𝓢 X,1/(p:ℝ)^(1+1/𝒜 X:ℝ)):=by rw [𝒦]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Gk X hs) (𝓑 _).le
theorem oW :
    ∀ᶠ X:ℕ in atTop,(∑ p ∈ 𝓢 X,(1:ℝ)/p) ≤ 𝒤 1*(1+𝒜 (𝒜 X)):=by
  have hlog:=𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx:Tendsto (fun X:ℕ=>(1:ℝ)+1/𝒜 X) atTop (𝓝[>] 1):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [one_div,add_zero,Pi.inv_apply,𝒷] using tendsto_const_nhds.add hlog.inv_tendsto_atTop
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact lt_add_of_pos_right 1 (one_div_pos.mpr (𝔍 (by exact_mod_cast hX)))
  have hζ:Tendsto (fun s:ℝ=>𝒜 (riemannZeta (s:ℂ)).re + 𝒜 (s-1))
      (𝓝[>] 1) (𝓝 0) :=
    log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_zero_of_tendsto tendsto_const_nhds
  have hb:=(hζ.comp hx).eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1))
  filter_upwards [hb,eventually_ge_atTop 2] with X W9 hX
  have he:𝒜 (riemannZeta ((1+1/𝒜 X:ℝ):ℂ)).re ≤ 1+𝒜 (𝒜 X):=by
    dsimp only [𝓅] at W9
    rw [add_sub_cancel_left,one_div,Ĭ] at W9
    simp only [one_div] at *
    linarith
  exact (Mc X hX).trans (mul_le_mul_of_nonneg_left he (𝓑 _).le)
open Asymptotics
theorem Ni :
    ∃ c>0,∃ ε>0,∀ z:ℂ,z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖:=by
  obtain ⟨c,hc,hbound⟩:=(differentiable_riemannZeta₁ 1).isBigO_sub.exists_pos
  have hb:=hbound.bound
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨ε,hε,hεb⟩:=hb
  refine ⟨c,hc,ε,hε,fun z hz hze=>?_⟩
  have hs:(1:ℂ)+z≠1:=by simpa using hz
  have ht:=@hεb (1+z) (by simpa only [dist_eq_norm,add_sub_cancel_left] using hze)
  have he:z*riemannZeta (1+z) = riemannZeta₁ (1+z):=by
    rw [riemannZeta_eq_inv_sub_mul hs,add_sub_cancel_left,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  simpa only [riemannZeta₁_one,add_sub_cancel_left,he] using ht
theorem En :
    ∃ c>0,∃ ε>0,∀ z:ℂ,z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ ∧
      1/2 ≤ ‖z*riemannZeta (1+z)‖ ∧ ‖z*riemannZeta (1+z)‖ ≤ 3/2:=by
  obtain ⟨c,hc,ε,hε,hb⟩:=Ni
  refine ⟨c,hc,min ε (1/(2*c)),lt_min hε (by positivity),fun z hz hze=>?_⟩
  have he:=hb z hz (hze.trans_le (min_le_left _ _))
  have XD:c*‖z‖<1/2:=by
    have hh:=hze.trans_le (min_le_right _ _)
    have hm:=(lt_div_iff₀ (show 0<2*c by positivity)).mp hh
    nlinarith
  refine ⟨he,?_,?_⟩
  · have ht:=norm_sub_norm_le (1:ℂ) (z*riemannZeta (1+z))
    rw [norm_one,norm_sub_rev] at ht
    linarith
  · have ht:=norm_sub_norm_le (z*riemannZeta (1+z)) (1:ℂ)
    rw [norm_one] at ht
    linarith
theorem q8 {ι:Type*} (s:Finset ι) (f g:ι → ℂ)
    (B e:ι → ℝ) (hB:∀ i∈s,1≤B i)
    (hf:∀ i∈s,‖f i‖≤B i) (hg:∀ i∈s,‖g i‖≤B i)
    (he:∀ i∈s,‖f i-g i‖≤e i) :
    ‖(∏ i∈s,f i)-(∏ i∈s,g i)‖ ≤ (∏ i∈s,B i)*(∑ i∈s,e i):=by
  classical
  induction s using 𝔀 with
  | empty=>simp
  | @insert a s ha ih =>
    have Wm:∀ i∈s,1≤B i:=fun i hi=>hB i (𝓐 hi)
    have hfs:∀ i∈s,‖f i‖≤B i:=fun i hi=>hf i (𝓐 hi)
    have hgs:∀ i∈s,‖g i‖≤B i:=fun i hi=>hg i (𝓐 hi)
    have hes:∀ i∈s,‖f i-g i‖≤e i:=fun i hi=>he i (𝓐 hi)
    have XS:=hB a (𝓗 _ _)
    have hga:=hg a (𝓗 _ _)
    have hea:=he a (𝓗 _ _)
    have Wn:0≤e a:=(norm_nonneg _).trans hea
    have TK:0≤∏ i∈s,B i:=𝖝 (fun i hi=>(Wm i hi).trans' zero_le_one)
    have Yq:0≤∑ i∈s,e i:=𝒽 fun i hi=>(norm_nonneg _).trans (hes i hi)
    have hprod:‖∏ i∈s,f i‖≤∏ i∈s,B i:=by
      rw [norm_prod]
      exact 𝓪 (fun i _=>norm_nonneg _) hfs
    have hi:=ih Wm hfs hgs hes
    simp only [𝔺 ha,𝕆 ha]
    calc
      _ = ‖(f a-g a)*(∏ i∈s,f i)+g a*((∏ i∈s,f i)-(∏ i∈s,g i))‖:=by congr 1; ring
      _ ≤ ‖f a-g a‖*‖∏ i∈s,f i‖+‖g a‖*‖(∏ i∈s,f i)-(∏ i∈s,g i)‖:=by
        simpa only [norm_mul] using norm_add_le ((f a-g a)*(∏ i∈s,f i)) (g a*((∏ i∈s,f i)-(∏ i∈s,g i)))
      _ ≤ e a*(∏ i∈s,B i)+B a*((∏ i∈s,B i)*(∑ i∈s,e i)):=by
        gcongr
      _ ≤ (B a*(∏ i∈s,B i))*(e a+∑ i∈s,e i):=by
        nlinarith [mul_nonneg Wn TK,mul_nonneg (sub_nonneg.mpr XS) (mul_nonneg Wn TK)]
theorem O6 {ι:Type*} (s:Finset ι) (f:ι → ℂ)
    {B e:ℝ} (hB:1≤B) (hf:∀ i∈s,‖f i‖≤B) (he:∀ i∈s,‖f i-1‖≤e) :
    ‖(∏ i∈s,f i)-1‖ ≤ B^s.card*(s.card*e):=by
  simpa only [𝔣,𝓂,nsmul_eq_mul,Finset.prod_const_one,one_pow]
    using q8 s f (fun _=>1) (fun _=>B) (fun _=>e)
      (fun _ _=>hB) hf (by simpa using fun _ _=>hB) he
noncomputable def jc {ι:Type*} (s:Finset ι):Finset (Finset ι):=by
  classical
  exact s.powerset.erase ∅
theorem tQ {ι:Type*} {s S:Finset ι} :
    S∈jc s ↔ S.Nonempty ∧ S⊆s:=by
  classical
  simp [jc,𝕻]
theorem K8 {ι:Type*} {s:Finset ι} (hs:s.Nonempty) :
    (∑ S∈jc s,(-1:ℤ)^S.card) = -1:=by
  classical
  have h:=𝖓 s.powerset (fun S=>(-1:ℤ)^S.card) (Finset.empty_mem_powerset s)
  rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hs] at h
  simpa only [Finset.card_empty,pow_zero,add_eq_zero_iff_eq_neg,jc] using h
theorem M5 {ι:Type*} (s:Finset ι) (f:ι → ℤ) {c:ℂ} (hc:c≠0) :
    (∏ i∈s,c^(f i)) = c^(∑ i∈s,f i):=by
  classical
  induction s using 𝔀 with
  | empty=>simp
  | @insert a s ha ih=>simp only [𝔺 ha,𝕆 ha,zpow_add₀ hc,ih]
noncomputable def oX {ι:Type*} (s:Finset ι) (w:ι → ℂ):ℂ :=
  ∏ S∈jc s,(∑ i∈S,w i)^(-((-1:ℤ)^S.card))
theorem Qv {a:ℂ} (ha:1/2≤‖a‖):‖a⁻¹-1‖≤2*‖a-1‖:=by
  have ha0:a≠0:=norm_pos_iff.mp (by linarith)
  have he:a⁻¹-1 = -(a-1)/a:=by field_simp; ring
  rw [he,norm_div,norm_neg]
  apply (div_le_iff₀ (by linarith:0<‖a‖)).mpr
  nlinarith [norm_nonneg (a-1)]
noncomputable def cV (u:ℝ):ℂ:=1+𝓚*(u:ℂ)
@[simp] theorem Qj (u:ℝ):(cV u).re=1:=by simp [cV]
theorem M6 (u:ℝ):‖cV u‖≤1+|u|:=by
  simpa [cV] using norm_add_le (1:ℂ) (𝓚*(u:ℂ))
theorem Sm {ι:Type*} (S:Finset ι) (u:ι → ℝ) :
    (∑ i∈S,cV (u i)).re=(S.card:ℝ):=by simp
theorem xg {ι:Type*} {S:Finset ι} (hS:S.Nonempty) (u:ι → ℝ) :
    1≤‖∑ i∈S,cV (u i)‖:=by
  have hc:(1:ℝ)≤S.card:=by exact_mod_cast hS.card_pos
  have hr:=𝖛 (∑ i∈S,cV (u i))
  rw [Sm] at hr
  exact hc.trans hr
theorem s6 {ι:Type*} {S:Finset ι} (hS:S.Nonempty) (u:ι → ℝ) :
    ∑ i∈S,cV (u i)≠0 :=
  norm_pos_iff.mp ((by norm_num:(0:ℝ)<1).trans_le (xg hS u))
theorem xB {ι:Type*} (S:Finset ι) (u:ι → ℝ)
    {U:ℝ} (hu:∀ i∈S,|u i|≤U) :
    ‖∑ i∈S,cV (u i)‖ ≤ S.card*(1+U):=by
  calc
    _ ≤ ∑ i∈S,‖cV (u i)‖:=norm_sum_le _ _
    _ ≤ ∑ _i∈S,(1+U):=𝒨 fun i hi=>(M6 _).trans (by linarith [hu i hi])
    _ = _:=by simp; ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
theorem I7 {ι:Type*} (s:Finset ι) (f:ι → ℂ)
    {e:ℝ} (he:0≤e) (hf:∀ i∈s,‖f i‖≤2) (hd:∀ i∈s,‖f i-1‖≤e) :
    ‖(∏ i∈s,f i)-1-(∑ i∈s,(f i-1))‖ ≤ (s.card:ℝ)^2*2^s.card*e^2:=by
  classical
  induction s using 𝔀 with
  | empty=>simp
  | @insert a s ha ih =>
    have hfs:∀ i∈s,‖f i‖≤2:=fun i hi=>hf i (𝓐 hi)
    have hds:∀ i∈s,‖f i-1‖≤e:=fun i hi=>hd i (𝓐 hi)
    have hfa:=hf a (𝓗 _ _)
    have hda:=hd a (𝓗 _ _)
    have hi:=ih hfs hds
    have hsum:‖∑ i∈s,(f i-1)‖≤ s.card*e:=by
      exact (norm_sum_le _ _).trans (by simpa using 𝒨 hds)
    have hcard:0≤(s.card:ℝ):=𝒲 _
    have hpow:(1:ℝ)≤2^s.card:=one_le_pow₀ (by norm_num)
    simp only [𝔺 ha,𝕆 ha,𝔯 ha, 𝓣,𝓱,pow_succ]
    calc
      _ = ‖f a*((∏ i∈s,f i)-1-(∑ i∈s,(f i-1)))+(f a-1)*(∑ i∈s,(f i-1))‖:=by congr 1; ring
      _ ≤ ‖f a‖*‖(∏ i∈s,f i)-1-(∑ i∈s,(f i-1))‖+‖f a-1‖*‖∑ i∈s,(f i-1)‖:=by
        simpa only [norm_mul] using norm_add_le (f a*((∏ i∈s,f i)-1-(∑ i∈s,(f i-1)))) ((f a-1)*(∑ i∈s,(f i-1)))
      _ ≤ 2*((s.card:ℝ)^2*2^s.card*e^2)+e*(s.card*e):=by gcongr
      _ ≤ ((s.card:ℝ)+1)^2*(2^s.card*2)*e^2:=by
        have hcoeff:(s.card:ℝ)≤(4*(s.card:ℝ)+2)*2^s.card:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg e)]
theorem qI {a:ℂ} {r:ℝ} (ha:‖a‖≤r) :
    1-r≤‖1-a‖:=by
  have hh:=norm_sub_norm_le (1:ℂ) a
  rw [norm_one] at hh
  linarith
theorem l6 {a:ℂ} {r:ℝ} (hr:r≤1/2) (ha:‖a‖≤r)
    {σ:ℤ} (hσ:σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1‖≤2*r:=by
  have hr0:0≤r:=(norm_nonneg _).trans ha
  have hl:=qI ha
  have hn:1-a≠0:=norm_pos_iff.mp (by linarith)
  obtain rfl | rfl:=hσ
  · simpa only [zpow_one,sub_sub_cancel_left,norm_neg] using ha.trans (by linarith:r≤2*r)
  · rw [zpow_neg_one]
    have hid:(1-a)⁻¹-1=a/(1-a):=by field_simp; ring
    rw [hid,norm_div]
    apply (div_le_iff₀ (by linarith:0<‖1-a‖)).mpr
    nlinarith
theorem La {a:ℂ} {r:ℝ} (hr:r≤1/2) (ha:‖a‖≤r)
    {σ:ℤ} (hσ:σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1+(σ:ℂ)*a‖≤2*r^2:=by
  have hr0:0≤r:=(norm_nonneg _).trans ha
  have hl:=qI ha
  have hn:1-a≠0:=norm_pos_iff.mp (by linarith)
  obtain rfl | rfl:=hσ
  · simp; positivity
  · simp only [zpow_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul]
    have hid:(1-a)⁻¹-1+-a=a^2/(1-a):=by field_simp; ring
    rw [hid,norm_div,norm_pow]
    apply (div_le_iff₀ (by linarith:0<‖1-a‖)).mpr
    nlinarith [sq_nonneg r,norm_nonneg a,sq_nonneg (r-‖a‖)]
noncomputable def l9 {ι:Type*} (s:Finset ι) (σ:ι → ℤ)
    (a:ι → ℂ) (ρ:ℝ):ℂ :=
  (1+(ρ:ℂ)*(∑ i∈s,(σ i:ℂ)*a i))*(∏ i∈s,(1-a i)^(σ i))
theorem I8 {ι:Type*} (s:Finset ι) (σ:ι → ℤ)
    (a:ι → ℂ) {ρ r:ℝ} (hr0:0≤r) (hr:r≤1/2)
    (Xb:0≤ρ) (hρ:ρ≤2) (XT:|ρ-1|≤2*r)
    (hσ:∀ i∈s,σ i=1 ∨ σ i= -1) (ha:∀ i∈s,‖a i‖≤r) :
    ‖l9 s σ a ρ-1‖ ≤
      ((1+s.card)*(4*(s.card:ℝ)^2*2^s.card+2*s.card)+2*s.card+2*(s.card:ℝ)^2)*r^2:=by
  classical
  let A:ℂ:=∑ i∈s,(σ i:ℂ)*a i
  let T:ℂ:=∏ i∈s,(1-a i)^(σ i)
  have hsig (i:ι) (hi:i∈s):‖(σ i:ℂ)‖=1:=by
    rcases hσ i hi with hh | hh <;> simp [hh]
  have hA:‖A‖≤ s.card*r:=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i∈s,r:=𝒨 fun i hi=>by rw [norm_mul,hsig i hi,one_mul]; exact ha i hi
      _ = _:=by simp
  have he:‖T-1+A‖≤(4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2:=by
    have hf:∀ i∈s,‖(1-a i)^(σ i)‖≤2:=by
      intro i hi
      have hh:=l6 hr (ha i hi) (hσ i hi)
      have hn:=norm_sub_norm_le ((1-a i)^(σ i)) (1:ℂ)
      rw [norm_one] at hn
      linarith
    have hprod:=I7 s (fun i=>(1-a i)^(σ i)) (by positivity:0≤2*r)
      hf (fun i hi=>l6 hr (ha i hi) (hσ i hi))
    have herr:‖∑ i∈s,((1-a i)^(σ i)-1+(σ i:ℂ)*a i)‖≤ s.card*(2*r^2):=by
      exact (norm_sum_le _ _).trans (by simpa using 𝒨 (fun i hi=>La hr (ha i hi) (hσ i hi)))
    have hid:T-1+A = (T-1-(∑ i∈s,((1-a i)^(σ i)-1)))+
        (∑ i∈s,((1-a i)^(σ i)-1+(σ i:ℂ)*a i)):=by
      rw [𝒻]; dsimp [A]; ring
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add hprod herr).trans (by ring_nf; rfl))
  have hP:‖1+(ρ:ℂ)*A‖≤1+s.card:=by
    calc
      _ ≤ 1+ρ*‖A‖:=by simpa only [norm_one,norm_mul,𝓃,𝒭,abs_of_nonneg Xb] using norm_add_le (1:ℂ) ((ρ:ℂ)*A)
      _ ≤ 1+2*(s.card*r):=by gcongr
      _ ≤ 1+s.card:=by nlinarith [𝒲 (α:=ℝ) s.card]
  have hid:l9 s σ a ρ-1 =
      (1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A-(ρ:ℂ)*A^2:=by dsimp [l9,A,T]; ring
  rw [hid]
  calc
    _ ≤ ‖1+(ρ:ℂ)*A‖*‖T-1+A‖+‖(ρ:ℂ)-1‖*‖A‖+‖(ρ:ℂ)‖*‖A‖^2:=by
      have h1:=norm_sub_le ((1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A) ((ρ:ℂ)*A^2)
      have h2:=norm_add_le ((1+(ρ:ℂ)*A)*(T-1+A)) (((ρ:ℂ)-1)*A)
      simp only [norm_mul,norm_pow] at h1 h2
      linarith
    _ ≤ (1+s.card)*((4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2)+(2*r)*(s.card*r)+2*(s.card*r)^2:=by
      have Y0:‖(ρ:ℂ)‖≤2:=by simpa only [𝓃,𝒭,abs_of_nonneg Xb] using hρ
      have Y1:‖(ρ:ℂ)-1‖≤2*r:=by exact_mod_cast XT
      gcongr
    _ = _:=by ring
theorem AY {z:ℂ} (hz:z.re≤0) :
    ‖𝒵 z-1‖ ≤ ‖z‖:=by
  have hd (t:ℝ):HasDerivAt (fun t:ℝ=>𝒵 ((t:ℂ)*z))
      (𝒵 ((t:ℂ)*z)*z) t:=by
    simpa using ((𝔆.hasDerivAt (x:=t)).mul_const z).cexp
  have hb (t:ℝ) (ht:t∈Set.Ico (0:ℝ) 1) :
      ‖𝒵 ((t:ℂ)*z)*z‖ ≤ ‖z‖:=by
    rw [norm_mul,𝔋]
    have he:𝒤 ((t:ℂ)*z).re ≤ 1:=by
      rw [Ā]
      simpa only [𝓿,𝔞,𝔟,zero_mul,sub_zero]
        using mul_nonpos_of_nonneg_of_nonpos ht.1 hz
    exact mul_le_of_le_one_left (norm_nonneg z) he
  simpa only [𝕜,one_mul,𝒹,zero_mul,
    Complex.exp_zero] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _=>(hd t).hasDerivWithinAt) hb
noncomputable def bY {ι:Type*} (p:ℕ) (z:ι → ℂ) (S:Finset ι):ℂ := 𝒵 (-(𝒜 p:ℂ)*(∑ i∈S,z i))
theorem Bw {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    ‖bY p z S‖ ≤ 1:=by
  rw [bY,𝔋,Ā]
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast hp)
  have hs:0≤∑ i∈S,(z i).re:=𝒽 hz
  simpa only [𝓿,𝕓,𝔞,𝕼, 𝔟,neg_zero,zero_mul,sub_zero,𝔝]
    using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
theorem Bz {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    ‖bY p z S-1‖ ≤ 𝒜 p*(∑ i∈S,‖z i‖):=by
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast hp)
  have hexp:(-(𝒜 p:ℂ)*(∑ i∈S,z i)).re≤0:=by
    have hs:0≤∑ i∈S,(z i).re:=𝒽 hz
    simpa only [𝓿,𝕓,𝔞,𝕼, 𝔟,neg_zero,zero_mul,sub_zero,𝔝]
      using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
  calc
    _ ≤ ‖-(𝒜 p:ℂ)*(∑ i∈S,z i)‖:=AY hexp
    _ = 𝒜 p*‖∑ i∈S,z i‖:=by rw [norm_mul,norm_neg,𝓃,𝒭,abs_of_nonneg hlog]
    _ ≤ _:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) hlog
@[simp] theorem nY {ι:Type*} (p:ℕ) (S:Finset ι) :
    bY p (fun _=>(0:ℂ)) S = 1:=by simp [bY]
noncomputable def kB {ι:Type*} (p δ:ℕ) (A:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  1+((p:ℂ)-δ)⁻¹*(∑ S∈A,(-1:ℂ)^S.card*bY p z S)
noncomputable def jG {ι:Type*} (p δ:ℕ) (A B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  kB p δ A z * ∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)
theorem qJ (n:ℕ):(-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1:=by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow
theorem kM {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    ‖(p:ℂ)⁻¹*bY p z S‖ ≤ (p:ℝ)⁻¹:=by
  rw [norm_mul,norm_inv,𝕔]
  exact mul_le_of_le_one_right (by positivity) (Bw hp z S hz)
theorem v8 {p δ:ℕ} (hp:2≤p) (hδ:δ≤1) :
    0<(p:ℝ)-δ ∧ ((p:ℝ)-δ)⁻¹≤2*(p:ℝ)⁻¹ ∧
      0≤(p:ℝ)/((p:ℝ)-δ) ∧ (p:ℝ)/((p:ℝ)-δ)≤2 ∧
        |(p:ℝ)/((p:ℝ)-δ)-1|≤2*(p:ℝ)⁻¹:=by
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hdR:(δ:ℝ)≤1:=by exact_mod_cast hδ
  have hd0:(0:ℝ)≤δ:=by positivity
  have hp0:(0:ℝ)<p:=by linarith
  have hpd:(0:ℝ)<p-δ:=by linarith
  refine ⟨hpd,?_,by positivity,?_,?_⟩
  · rw [inv_eq_one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ hpd hp0).mpr
    linarith
  · exact (div_le_iff₀ hpd).mpr (by linarith)
  · have hid:(p:ℝ)/(p-δ)-1 = δ/(p-δ):=by field_simp; ring
    rw [hid,abs_of_nonneg (by positivity)]
    change (δ:ℝ)/((p:ℝ)-δ)≤2/(p:ℝ)
    apply (div_le_div_iff₀ hpd hp0).mpr
    nlinarith
theorem Ry {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A:Finset (Finset ι)) (z:ι → ℂ) :
    jG p δ A A z = l9 A
      (fun S=>(-1:ℤ)^S.card) (fun S=>(p:ℂ)⁻¹*bY p z S)
      ((p:ℝ)/((p:ℝ)-δ)):=by
  have hp0:(p:ℂ)≠0:=by exact_mod_cast (by omega:p≠0)
  have hpd:(p:ℂ)-(δ:ℂ)≠0:=by exact_mod_cast (v8 hp hδ).1.ne'
  unfold jG kB l9
  congr 1
  push_cast
  rw [𝒦,𝒦]
  congr 1
  apply 𝒡 rfl
  intro S _
  field_simp
theorem Da {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ S∈A,∀ i∈S,0≤(z i).re) :
    ‖jG p δ A A z-1‖ ≤
      ((1+A.card)*(4*(A.card:ℝ)^2*2^A.card+2*A.card)+2*A.card+2*(A.card:ℝ)^2)/(p:ℝ)^2:=by
  rw [Ry hp hδ]
  have hd:=v8 hp hδ
  have hr:(p:ℝ)⁻¹≤1/2:=by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by exact_mod_cast (by omega:0<p)) (by norm_num)).mpr
    have hh:(2:ℝ)≤p:=by exact_mod_cast hp
    linarith
  simpa only [inv_pow,div_eq_mul_inv] using
    I8 A (fun S=>(-1:ℤ)^S.card)
      (fun S=>(p:ℂ)⁻¹*bY p z S) (by positivity) hr hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      (fun S _=>qJ S.card)
      (fun S hS=>kM (by omega) z S (hz S hS))
theorem Oi {a b:ℂ} (ha:‖a‖≤1/2) (hb:‖b‖≤1/2)
    {σ:ℤ} (hσ:σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-(1-b)^σ‖≤4*‖a-b‖:=by
  have hla:=qI ha
  have hlb:=qI hb
  have hna:1-a≠0:=norm_pos_iff.mp (by linarith)
  have hnb:1-b≠0:=norm_pos_iff.mp (by linarith)
  obtain rfl | rfl:=hσ
  · simp only [zpow_one]
    have hid:(1-a)-(1-b)= -(a-b):=by ring
    rw [hid,norm_neg]
    nlinarith [norm_nonneg (a-b)]
  · simp only [zpow_neg_one]
    have hid:(1-a)⁻¹-(1-b)⁻¹=(a-b)/((1-a)*(1-b)):=by field_simp; ring
    rw [hid,norm_div,norm_mul]
    have hp:1/4≤‖1-a‖*‖1-b‖:=by nlinarith
    apply (div_le_iff₀ (by positivity:0<‖1-a‖*‖1-b‖)).mpr
    nlinarith [norm_nonneg (a-b)]
theorem oF {p:ℕ} (hp:2≤p):(p:ℝ)⁻¹≤1/2:=by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (by omega:0<p)) (by norm_num)).mpr
  have hh:(2:ℝ)≤p:=by exact_mod_cast hp
  linarith
theorem Oj {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ S∈A,∀ i∈S,0≤(z i).re) :
    ‖kB p δ A z‖ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹):=by
  have hsum:‖∑ S∈A,(-1:ℂ)^S.card*bY p z S‖≤A.card:=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _S∈A,(1:ℝ):=𝒨 fun S hS=>by
        simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
          using Bw (by omega) z S (hz S hS)
      _ = _:=by simp
  have hd:=v8 hp hδ
  have hn:‖((p:ℂ)-δ)⁻¹‖≤2*(p:ℝ)⁻¹:=by
    rw [norm_inv,← 𝓀 p,← 𝓀 δ,
      ← 𝔵,𝓃,𝒭,abs_of_pos hd.1]
    exact hd.2.1
  calc
    _ ≤ 1+‖((p:ℂ)-δ)⁻¹‖*‖∑ S∈A,(-1:ℂ)^S.card*bY p z S‖:=by
      simpa only [kB,norm_one,norm_mul] using norm_add_le (1:ℂ)
        (((p:ℂ)-δ)⁻¹*(∑ S∈A,(-1:ℂ)^S.card*bY p z S))
    _ ≤ 1+(2*(p:ℝ)⁻¹)*A.card:=by gcongr
    _ = 2*A.card*(p:ℝ)⁻¹+1:=by ring
    _ ≤ _:=𝕝 _
theorem Ol {ι:Type*} {p:ℕ} (hp:2≤p)
    (B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ S∈B,∀ i∈S,0≤(z i).re) :
    ‖∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)‖ ≤ 𝒤 (2*B.card*(p:ℝ)⁻¹):=by
  have hb (S:Finset ι) (hS:S∈B) :
      ‖(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹):=by
    have hh:=l6 (oF hp)
      (kM (by omega) z S (hz S hS)) (qJ S.card)
    have hn:=norm_sub_norm_le ((1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝕝 _)
  calc
    _ ≤ ∏ _S∈B,𝒤 (2*(p:ℝ)⁻¹):=by
      rw [norm_prod]
      exact 𝓪 (fun _ _=>norm_nonneg _) hb
    _ = 𝒤 (2*B.card*(p:ℝ)⁻¹):=by
      rw [← 𝕑]
      congr 1
      simp only [𝓂,nsmul_eq_mul]
      ring
theorem Om {ι:Type*} {p δ:ℕ} (hp:2≤p) (hδ:δ≤1)
    (A B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖jG p δ A B z‖ ≤ 𝒤 (2*(A.card+B.card)*(p:ℝ)⁻¹):=by
  rw [jG,norm_mul]
  calc
    _ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹)*𝒤 (2*B.card*(p:ℝ)⁻¹) :=
      mul_le_mul (Oj hp hδ A z (fun _ _ i _=>hz i))
        (Ol hp B z (fun _ _ i _=>hz i)) (norm_nonneg _) (𝓑 _).le
    _ = _:=by rw [← 𝕒]; congr 1; ring
theorem Md {ι:Type*} [Fintype ι] {p δ:ℕ}
    (hp:2≤p) (hδ:δ≤1) (A:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖kB p δ A z-kB p δ A (fun _=>0)‖ ≤
      2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖):=by
  classical
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤p))
  have hs (S:Finset ι):∑ i∈S,‖z i‖≤∑ i,‖z i‖ := 𝕨 (fun _=>norm_nonneg _)
  have he (S:Finset ι):‖bY p z S-1‖≤𝒜 p*(∑ i,‖z i‖) :=
    (Bz (by omega) z S (fun i _=>hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hd:=v8 hp hδ
  have hn:‖((p:ℂ)-δ)⁻¹‖≤2*(p:ℝ)⁻¹:=by
    rw [norm_inv,← 𝓀 p,← 𝓀 δ,
      ← 𝔵,𝓃,𝒭,abs_of_pos hd.1]
    exact hd.2.1
  have hid:kB p δ A z-kB p δ A (fun _=>0) =
      ((p:ℂ)-δ)⁻¹*∑ S∈A,(-1:ℂ)^S.card*(bY p z S-1):=by
    simp only [kB,nY,mul_one,𝓈,mul_sub]
    ring
  rw [hid,norm_mul]
  have hsum:‖∑ S∈A,(-1:ℂ)^S.card*(bY p z S-1)‖≤
      A.card*(𝒜 p*(∑ i,‖z i‖)):=by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _S∈A,𝒜 p*(∑ i,‖z i‖):=𝒨 fun S _=>by
        simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using he S
      _ = _:=by simp
  calc
    _ ≤ (2*(p:ℝ)⁻¹)*(A.card*(𝒜 p*(∑ i,‖z i‖))):=by gcongr
    _ = _:=by ring
theorem Me {ι:Type*} [Fintype ι] {p:ℕ}
    (hp:2≤p) (B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖(∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)) -
      (∏ S∈B,(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))‖ ≤ 𝒤 (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖)):=by
  classical
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤p))
  have hs (S:Finset ι):∑ i∈S,‖z i‖≤∑ i,‖z i‖ := 𝕨 (fun _=>norm_nonneg _)
  have he (S:Finset ι):‖bY p z S-1‖≤𝒜 p*(∑ i,‖z i‖) :=
    (Bz (by omega) z S (fun i _=>hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hbn (w:ι → ℂ) (hw:∀ i,0≤(w i).re) (S:Finset ι) :
      ‖(1-(p:ℂ)⁻¹*bY p w S)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹):=by
    have hh:=l6 (oF hp)
      (kM (by omega) w S (fun i _=>hw i)) (qJ S.card)
    have hn:=norm_sub_norm_le ((1-(p:ℂ)⁻¹*bY p w S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝕝 _)
  have hg (S:Finset ι):‖(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹):=by
    simpa only [nY,mul_one] using hbn (fun _=>0) (by simp) S
  have hd (S:Finset ι) :
      ‖(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card)-(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤
        4*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖):=by
    have ha:=(kM (by omega:1≤p) z S (fun i _=>hz i)).trans (oF hp)
    have hb:‖(p:ℂ)⁻¹‖≤1/2:=by simpa only [norm_inv,𝕔] using oF hp
    calc
      _ ≤ 4*‖(p:ℂ)⁻¹*bY p z S-(p:ℂ)⁻¹‖:=Oi ha hb (qJ S.card)
      _ = 4*(p:ℝ)⁻¹*‖bY p z S-1‖:=by
        rw [← mul_sub_one,norm_mul,norm_inv,𝕔,mul_assoc]
      _ ≤ 4*(p:ℝ)⁻¹*(𝒜 p*(∑ i,‖z i‖)):=mul_le_mul_of_nonneg_left (he S) (by positivity)
      _ = _:=by ring
  have hh:=q8 B
    (fun S=>(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card))
    (fun S=>(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))
    (fun _=>𝒤 (2*(p:ℝ)⁻¹)) (fun _=>4*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))
    (fun _ _=>𝔅 (by positivity)) (fun S _=>hbn z hz S)
    (fun S _=>hg S) (fun S _=>hd S)
  have ht:∏ _S∈B,𝒤 (2*(p:ℝ)⁻¹)=𝒤 (2*B.card*(p:ℝ)⁻¹):=by
    rw [← 𝕑]
    congr 1
    simp only [𝓂,nsmul_eq_mul]
    ring
  rw [ht] at hh
  convert hh using 1
  simp only [𝓂,nsmul_eq_mul]
  ring
theorem Mh {ι:Type*} [Fintype ι] {p δ:ℕ}
    (hp:2≤p) (hδ:δ≤1) (A B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    ‖jG p δ A B z-jG p δ A B (fun _=>0)‖ ≤ 𝒤 (2*(A.card+B.card)*(p:ℝ)⁻¹)*
        ((2*A.card+4*B.card)*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖)):=by
  let T:=fun w:ι → ℂ=>∏ S∈B,(1-(p:ℂ)⁻¹*bY p w S)^((-1:ℤ)^S.card)
  have hT:=Ol hp B z (fun _ _ i _=>hz i)
  have Y3:‖T z-T (fun _=>0)‖≤ 𝒤 (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖)):=by
    simpa only [T,nY,mul_one] using Me hp B z hz
  have hp0:=Oj hp hδ A (fun _=>0) (by simp)
  have hPd:=Md hp hδ A z hz
  have hlog:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤p))
  have XZ:1≤𝒤 (2*A.card*(p:ℝ)⁻¹):=𝔅 (by positivity)
  have hid:jG p δ A B z-jG p δ A B (fun _=>0) =
      (kB p δ A z-kB p δ A (fun _=>0))*T z +
        kB p δ A (fun _=>0)*(T z-T (fun _=>0)):=by dsimp [jG,T]; ring
  rw [hid]
  calc
    _ ≤ ‖kB p δ A z-kB p δ A (fun _=>0)‖*‖T z‖ +
        ‖kB p δ A (fun _=>0)‖*‖T z-T (fun _=>0)‖:=by
      simpa only [norm_mul] using norm_add_le
        ((kB p δ A z-kB p δ A (fun _=>0))*T z)
        (kB p δ A (fun _=>0)*(T z-T (fun _=>0)))
    _ ≤ (2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹)+ 𝒤 (2*A.card*(p:ℝ)⁻¹)*(𝒤 (2*B.card*(p:ℝ)⁻¹)*
          (4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))):=by gcongr
    _ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹)*
        ((2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹))+ 𝒤 (2*A.card*(p:ℝ)⁻¹)*(𝒤 (2*B.card*(p:ℝ)⁻¹)*
          (4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))):=by
      have hnn:0 ≤ (2*(A.card:ℝ)*(p:ℝ)⁻¹*𝒜 p*(∑ i,‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹):=by positivity
      exact add_le_add (le_mul_of_one_le_left hnn XZ) le_rfl
    _ = _:=by
      rw [show 2*((A.card:ℝ)+B.card)*(p:ℝ)⁻¹=2*A.card*(p:ℝ)⁻¹+2*B.card*(p:ℝ)⁻¹ by ring, 𝕒]
      ring
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
noncomputable def cP {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α):Finset (Finset ι):=by
  classical
  exact R.biUnion fun r=>jc (𝒝.filter fun i=>b i=r)
theorem n8 {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α) (S:Finset ι) :
    S∈cP b R ↔ S.Nonempty ∧ ∃ r∈R,∀ i∈S,b i=r:=by
  classical
  simp only [cP,𝔙,tQ]
  constructor
  · rintro ⟨r,hr,hS,hsub⟩
    exact ⟨hS,r,hr,fun i hi=>(𝒞.mp (hsub hi)).2⟩
  · rintro ⟨hS,r,hr,hsub⟩
    exact ⟨r,hr,hS,fun i hi=>𝒞.mpr ⟨𝒥 _,hsub i hi⟩⟩
theorem p8 {ι α:Type*} [Fintype ι] (b:ι → α)
    {r s:α} (hrs:r≠s) :
    Disjoint (jc (𝒝.filter fun i=>b i=r))
      (jc (𝒝.filter fun i=>b i=s)):=by
  classical
  apply 𝖔.mpr
  intro S X0 hSs
  rcases tQ.mp X0 with ⟨hS,hR⟩
  have hT:=(tQ.mp hSs).2
  rcases hS with ⟨i,hi⟩
  exact hrs ((𝒞.mp (hR hi)).2.symm.trans (𝒞.mp (hT hi)).2)
theorem oc {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α) (hR:∀ r∈R,∃ i,b i=r) :
    (∑ S∈cP b R,(-1:ℤ)^S.card) = -(R.card:ℤ):=by
  classical
  rw [cP,Finset.sum_biUnion]
  · have hs (r:α) (hr:r∈R):(𝒝.filter fun i=>b i=r).Nonempty:=by
      rcases hR r hr with ⟨i,hi⟩
      exact ⟨i,𝒞.mpr ⟨𝒥 _,hi⟩⟩
    calc
      _ = ∑ _r∈R,(-1:ℤ):=𝒡 rfl (fun r hr=>K8 (hs r hr))
      _ = _:=by simp
  · intro r _ s _ hrs
    exact p8 b hrs
theorem dK {ι α:Type*} [Fintype ι] [DecidableEq α] (b:ι → α)
    (S:Finset ι) :
    S∈cP b (𝒝.image b) ↔
      S.Nonempty ∧ ∀ i∈S,∀ j∈S,b i=b j:=by
  classical
  rw [n8]
  constructor
  · rintro ⟨hS,r,_,hb⟩
    exact ⟨hS,fun i hi j hj=>(hb i hi).trans (hb j hj).symm⟩
  · rintro ⟨hS,hb⟩
    rcases hS with ⟨i,hi⟩
    exact ⟨⟨i,hi⟩,b i,𝔛 _ (𝒥 _),fun j hj=>hb j hj i hi⟩
theorem Lb {ι α:Type*} [Fintype ι]
    (p δ:ℕ) (b:ι → α) (R:Finset α) (hR:∀ r∈R,∃ i,b i=r) :
    kB p δ (cP b R) (fun _=>0) =
      1-((p:ℂ)-δ)⁻¹*(R.card:ℂ):=by
  have hs:(∑ S∈cP b R,(-1:ℂ)^S.card) = -(R.card:ℂ):=by
    exact_mod_cast oc b R hR
  simp only [kB,nY,mul_one,hs]
  ring
theorem s9 {ι α β:Type*} [Fintype ι]
    (p δ:ℕ) (b:ι → α) (R:Finset α) (c:ι → β) (T:Finset β)
    (hR:∀ r∈R,∃ i,b i=r) (hT:∀ t∈T,∃ i,c i=t)
    (hp:1-(p:ℂ)⁻¹≠0) :
    jG p δ (cP b R) (cP c T) (fun _=>0) =
      (1-((p:ℂ)-δ)⁻¹*(R.card:ℂ))*(1-(p:ℂ)⁻¹)^(-(T.card:ℤ)):=by
  rw [jG,Lb p δ b R hR]
  simp only [nY,mul_one]
  rw [M5 _ _ hp,oc c T hT]
noncomputable def dM {ι:Type*} [Fintype ι] (b:ι → ℤ):Finset (Finset ι) :=
  cP b (𝒝.image b)
noncomputable def gP {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ):Finset (Finset ι) :=
  cP (fun i=>b i%(p:ℤ)) (𝒝.image fun i=>b i%(p:ℤ))
noncomputable def d6 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ):Finset (Finset ι) :=
  cP (fun i=>b i%(p:ℤ)) ((𝒝.image fun i=>b i%(p:ℤ)).erase (a%(p:ℤ)))
theorem m8 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ) (S:Finset ι) :
    S∈d6 b p a ↔ S.Nonempty ∧
      (∀ i∈S,∀ j∈S,b i%(p:ℤ)=b j%(p:ℤ)) ∧ ∀ i∈S,b i%(p:ℤ)≠a%(p:ℤ):=by
  rw [d6,n8]
  constructor
  · rintro ⟨hS,r,hr,hb⟩
    exact ⟨hS,(fun i hi j hj=>(hb i hi).trans (hb j hj).symm),fun i hi =>
      (hb i hi) ▸ (𝓶.mp hr).1⟩
  · rintro ⟨hS,hb,ha⟩
    rcases hS with ⟨i,hi⟩
    exact ⟨⟨i,hi⟩,b i%(p:ℤ),𝓶.mpr ⟨ha i hi, 𝔛 _ (𝒥 _)⟩,fun j hj=>hb j hj i hi⟩
theorem q9 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ)
    (h:∀ i j,b i%(p:ℤ)=b j%(p:ℤ) → b i=b j):gP b p=dM b:=by
  apply Į
  intro S
  constructor
  · intro hs
    rcases (dK (fun i=>b i%(p:ℤ)) S).mp hs with ⟨hn,he⟩
    exact (dK b S).mpr ⟨hn,fun i hi j hj=>h i j (he i hi j hj)⟩
  · intro hs
    rcases (dK b S).mp hs with ⟨hn,he⟩
    exact (dK (fun i=>b i%(p:ℤ)) S).mpr
      ⟨hn,fun i hi j hj=>congrArg (fun a=>a%(p:ℤ)) (he i hi j hj)⟩
theorem yQ {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ)
    (h:∀ i j,b i%(p:ℤ)=b j%(p:ℤ) → b i=b j) (ha:∀ i,b i%(p:ℤ)≠a%(p:ℤ)) :
    d6 b p a=dM b:=by
  rw [d6]
  have hn:a%(p:ℤ)∉(𝒝.image fun i=>b i%(p:ℤ)):=by
    intro hm
    rcases 𝒱.mp hm with ⟨i,_,hi⟩
    exact ha i hi
  rw [Finset.erase_eq_of_notMem hn]
  exact q9 b p h
theorem oK {p:ℕ} (hp:2≤p):1-(p:ℂ)⁻¹≠0:=by
  have hpR:(2:ℝ)≤p:=by exact_mod_cast hp
  have hr:1-(p:ℝ)⁻¹≠0:=by
    have:=(inv_lt_one₀ (by linarith:0<(p:ℝ))).mpr (by linarith:1<(p:ℝ))
    linarith
  have hc:((1-(p:ℝ)⁻¹:ℝ):ℂ)≠0:=by exact_mod_cast hr
  simpa using hc
theorem O7 {ι:Type*} [Fintype ι] (b:ι → ℤ) {p:ℕ} (hp:2≤p) :
    jG p 0 (gP b p) (dM b) (fun _=>0) =
      (d5 (𝒝.image b) p:ℂ):=by
  rw [gP,dM,s9 p 0 _ _ _ _
    (fun r hr=>by rcases 𝒱.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (fun r hr=>by rcases 𝒱.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (oK hp)]
  simp only [𝖉,sub_zero,zpow_neg,zpow_natCast,d5,g7, 𝔾,𝒷]
  push_cast
  simp only [div_eq_mul_inv]
  ring
theorem Nj (H:Finset ℤ) (p:ℕ) (a:ℤ) :
    g7 (insert a H) p = ((H.image fun b=>b%(p:ℤ)).erase (a%(p:ℤ))).card+1:=by
  unfold g7
  rw [Finset.image_insert]
  have h:=Finset.card_erase_add_one (𝓗 (a%(p:ℤ))
    (H.image fun b=>b%(p:ℤ)))
  simpa only [Finset.erase_insert_eq_erase] using h.symm
theorem QZ {ι:Type*} [Fintype ι] (b:ι → ℤ) (a:ℤ)
    (ha:∀ i,b i≠a) {p:ℕ} (hp:2≤p) :
    jG p 1 (d6 b p a) (dM b) (fun _=>0) =
      (d5 (insert a (𝒝.image b)) p:ℂ):=by
  have ha':a∉𝒝.image b:=by
    simpa only [𝒱,𝒥,true_and,not_exists] using ha
  rw [d6,dM,s9 p 1 _ _ _ _
    (fun r hr=>by
      rcases 𝒱.mp (𝓶.mp hr).2 with ⟨i,_,hi⟩
      exact ⟨i,hi⟩)
    (fun r hr=>by rcases 𝒱.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (oK hp)]
  have hp0:(p:ℂ)≠0:=by exact_mod_cast (by omega:p≠0)
  have hp1:(p:ℂ)-1≠0:=by
    intro he
    have hh:(p:ℂ)=1:=sub_eq_zero.mp he
    have:p=1:=by exact_mod_cast hh
    omega
  have Yr:=oK hp
  simp only [𝓱,zpow_neg,zpow_natCast,d5,
    Nj,𝔯 ha',𝔾,𝒷]
  push_cast
  rw [pow_succ]
  field_simp
  ring
theorem jI {ι:Type*} {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)):Multipliable f:=by
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hf
theorem uY {ι:Type*} {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) :
    ‖(∏' i,f i)-1‖≤𝒤 (∑' i,‖f i-1‖)-1:=by
  have hm:=jI hf
  apply le_of_tendsto ((hm.hasProd.sub_const 1).norm)
  filter_upwards [] with S
  calc
    _ ≤ 𝒤 (∑ i∈S,‖f i-1‖)-1:=by
      simpa only [add_sub_cancel] using Finset.norm_prod_one_add_sub_one_le S (fun i=>f i-1)
    _ ≤ _:=sub_le_sub_right (𝓡.mpr (hf.sum_le_tsum S (fun _ _=>norm_nonneg _))) 1
theorem zP {ι:Type*} (S:Finset ι) {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) :
    (∏' i,f i) = (∏ i∈S,f i)*(∏' i:{i // i∉S},f i):=by
  classical
  have hs:=jI (hf.subtype (fun i=>i∈S))
  have ht:=jI (hf.subtype (fun i=>i∉S))
  have hh:=hs.tprod_mul_tprod_compl ht
  rw [Finset.tprod_subtype'] at hh
  exact hh.symm
theorem zQ {ι:Type*} (S:Finset ι) {f:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) :
    ‖(∏' i,f i)-(∏ i∈S,f i)‖ ≤
      ‖∏ i∈S,f i‖*(𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1):=by
  rw [zP S hf,← mul_sub_one,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (uY (hf.subtype (fun i=>i∉S))) (norm_nonneg _)
theorem Mj {ι:Type*} (S:Finset ι) {f g:ι → ℂ}
    (hf:Summable (fun i=>‖f i-1‖)) (hg:Summable (fun i=>‖g i-1‖))
    (B e:ι → ℝ) (hB:∀ i∈S,1≤B i)
    (hfn:∀ i∈S,‖f i‖≤B i) (hgn:∀ i∈S,‖g i‖≤B i)
    (he:∀ i∈S,‖f i-g i‖≤e i) :
    ‖(∏' i,f i)-(∏' i,g i)‖ ≤ (∏ i∈S,B i)*
      ((∑ i∈S,e i)+(𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1)+
        (𝒤 (∑' i:{i // i∉S},‖g i-1‖)-1)):=by
  have hpf:‖∏ i∈S,f i‖≤∏ i∈S,B i:=by
    rw [norm_prod]
    exact 𝓪 (fun _ _=>norm_nonneg _) hfn
  have hpg:‖∏ i∈S,g i‖≤∏ i∈S,B i:=by
    rw [norm_prod]
    exact 𝓪 (fun _ _=>norm_nonneg _) hgn
  have hdf:=zQ S hf
  have hdg:=zQ S hg
  have hp:=q8 S f g B e hB hfn hgn he
  have hfp:0≤𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1 :=
    sub_nonneg.mpr (𝔅 (tsum_nonneg fun _=>norm_nonneg _))
  have hgp:0≤𝒤 (∑' i:{i // i∉S},‖g i-1‖)-1 :=
    sub_nonneg.mpr (𝔅 (tsum_nonneg fun _=>norm_nonneg _))
  have htri:=norm_sub_le_norm_sub_add_norm_sub (∏' i,f i) (∏ i∈S,f i) (∏' i,g i)
  have Vq:=norm_sub_le_norm_sub_add_norm_sub (∏ i∈S,f i) (∏ i∈S,g i) (∏' i,g i)
  rw [norm_sub_rev (∏ i∈S,g i)] at Vq
  calc
    _ ≤ ‖(∏' i,f i)-(∏ i∈S,f i)‖+‖(∏ i∈S,f i)-(∏ i∈S,g i)‖+
        ‖(∏' i,g i)-(∏ i∈S,g i)‖:=by linarith
    _ ≤ (∏ i∈S,B i)*(𝒤 (∑' i:{i // i∉S},‖f i-1‖)-1)+
        (∏ i∈S,B i)*(∑ i∈S,e i)+
        (∏ i∈S,B i)*(𝒤 (∑' i:{i // i∉S},‖g i-1‖)-1):=by
      exact add_le_add (add_le_add (hdf.trans (mul_le_mul_of_nonneg_right hpf hfp)) hp)
        (hdg.trans (mul_le_mul_of_nonneg_right hpg hgp))
    _ = _:=by ring
theorem Db {ι:Type*} (S:Finset ι) (n:ι → ℕ)
    (hn:𝒢 n) {y:ℕ} (hy:0<y) (hl:∀ i∈S,y<n i) :
    (∑ i∈S,(1:ℝ)/(n i:ℝ)^2) ≤ 1/(y:ℝ):=by
  classical
  rw [← 𝕌 (f:=fun k:ℕ=>(1:ℝ)/(k:ℝ)^2) (fun _ _ _ _ h=>hn h)]
  apply CY hy
  intro k hk
  rcases 𝒱.mp hk with ⟨i,hi,rfl⟩
  exact hl i hi
theorem oY {ι:Type*} (n:ι → ℕ)
    (hn:𝒢 n) {y:ℕ} (hy:0<y) (hl:∀ i,y<n i)
    (f:ι → ℝ) {K:ℝ} (hK:0≤K) (hf:∀ i,0≤f i)
    (hbound:∀ i,f i≤K/(n i:ℝ)^2) :
    Summable f ∧ (∑' i,f i)≤K/(y:ℝ):=by
  have hh (S:Finset ι):(∑ i∈S,f i)≤K/(y:ℝ):=by
    calc
      _ ≤ ∑ i∈S,K/(n i:ℝ)^2:=𝒨 fun i _=>hbound i
      _ = K*(∑ i∈S,(1:ℝ)/(n i:ℝ)^2):=by rw [𝒦]; simp [div_eq_mul_inv]
      _ ≤ K*(1/(y:ℝ)):=mul_le_mul_of_nonneg_left
        (Db S n hn hy (fun i _=>hl i)) hK
      _ = _:=by ring
  exact ⟨summable_of_sum_le hf hh,Real.tsum_le_of_sum_le hf hh⟩
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
section O8
open scoped FourierTransform SchwartzMap
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def Jw:V ≃L[ℝ] V :=
  Units.mk0 ((2*Real.pi)⁻¹) (inv_ne_zero (by positivity)) • ContinuousLinearEquiv.refl ℝ V
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem xG (u:V) :
    Jw u = (2*Real.pi)⁻¹ • u:=rfl
noncomputable def je (G:SchwartzMap V ℂ):SchwartzMap V ℂ :=
  (((2*Real.pi)^Module.finrank ℝ V)⁻¹:ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Jw (𝓕⁻ G)
theorem Ml (G:SchwartzMap V ℂ) (v:V) :
    (∫ u:V,je G u * 𝒵 (-𝓚*(inner ℝ u v:ℂ))) = G v:=by
  let A:ℝ:=2*Real.pi
  have hA:0<A:=by dsimp [A]; positivity
  let f:=fun u:V=>(𝓕⁻ G) u * 𝒵 (-𝓚*((A*inner ℝ u v:ℝ):ℂ))
  have TQ:(∫ u:V,f (A⁻¹ • u)) = A^Module.finrank ℝ V • ∫ u:V,f u:=by
    simpa only [inv_pow,inv_inv] using Measure.integral_comp_smul_of_nonneg volume f A⁻¹ (hR:= (inv_pos.mpr hA).le)
  have hinv:(∫ u:V,f u) = G v:=by
    have hh:=congrArg (fun H:SchwartzMap V ℂ=>H v) (FourierTransform.fourier_fourierInv_eq (F:=SchwartzMap V ℂ) G)
    rw [SchwartzMap.fourier_coe,Real.fourier_eq'] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [] with u
    dsimp only [f,A]
    rw [smul_eq_mul,mul_comm]
    congr 2
    push_cast
    ring_nf
  calc
    _ = ∫ u:V,(A^Module.finrank ℝ V)⁻¹ • f (A⁻¹ • u):=by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [je,smul_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply,𝓅,
        xG]
      dsimp only [f,A]
      rw [real_inner_smul_left]
      have ht:2*Real.pi*((2*Real.pi)⁻¹*inner ℝ u v) = inner ℝ u v:=by field_simp
      rw [ht]
      simp only [𝕂,mul_assoc]
    _ = (A^Module.finrank ℝ V)⁻¹ • ∫ u:V,f (A⁻¹ • u):=integral_smul _ _
    _ = (A^Module.finrank ℝ V)⁻¹ • (A^Module.finrank ℝ V • G v):=by rw [TQ,hinv]
    _ = G v:=by rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hA.ne'),one_smul]
noncomputable def qK (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F):SchwartzMap V ℂ :=
  (show HasCompactSupport (fun v=>𝒵 (ℓ v:ℂ)*F v) from hF.mul_left).toSchwartzMap
    (((𝔆.contDiff.comp ℓ.contDiff).cexp).mul hFs)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem BG (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:V) :
    qK ℓ F hF hFs v = 𝒵 (ℓ v:ℂ)*F v:=rfl
noncomputable def bU (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F):SchwartzMap V ℂ :=
  je (qK ℓ F hF hFs)
theorem qv (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:V) :
    (∫ u:V,bU ℓ F hF hFs u * 𝒵 (-(ℓ v:ℂ)-𝓚*(inner ℝ u v:ℂ))) = F v:=by
  calc
    _ = 𝒵 (-(ℓ v:ℂ)) *
        ∫ u:V,bU ℓ F hF hFs u * 𝒵 (-𝓚*(inner ℝ u v:ℂ)):=by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [sub_eq_add_neg,𝕹]
      ring_nf
    _ = 𝒵 (-(ℓ v:ℂ)) * (𝒵 (ℓ v:ℂ)*F v):=by
      rw [bU,Ml,BG]
    _ = F v:=by rw [← mul_assoc,← 𝕹]; simp
end O8
def g8 (y:ℕ):Finset 𝒠:=(𝓢 y).subtype 𝒯
@[simp] theorem o8 (y:ℕ) (p:𝒠) :
    p∈g8 y ↔ (p:ℕ)≤y:=by
  exact (𝕟 (p:=𝒯) (s:=𝓢 y) (a:=p)).trans
    (by rw [𝓻]; exact and_iff_left p.property)
noncomputable def g5 {ι:Type*} (δ:ℕ) (A:ℕ → Finset (Finset ι))
    (B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  ∏' p:𝒠,jG p δ (A p) B z
noncomputable def dS (m:ℕ):ℝ :=
  (1+m)*(4*(m:ℝ)^2*2^m+2*m)+2*m+2*(m:ℝ)^2
theorem kd (m:ℕ):0≤dS m:=by
  unfold dS
  positivity
theorem n9 {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y:ℕ} (hy:0<y)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    Summable (fun p:𝒠=>‖jG p δ (A p) B z-1‖):=by
  apply (g8 y).summable_compl_iff.mp
  apply (oY
    (fun p:{p:𝒠 // p∉g8 y}=>(p.val:ℕ))
    (fun _ _ he=>Subtype.ext (Subtype.ext he)) hy
    (fun p=>by have:=p.property; simp only [o8,not_le] at this; exact this)
    (fun p=>‖jG p.val δ (A p.val) B z-1‖)
    (kd B.card) (fun _=>norm_nonneg _) ?_).1
  intro p
  have hp:y<(p.val:ℕ):=by
    have:=p.property
    simpa only [o8,not_le] using this
  rw [hgen p.val hp]
  exact Da p.val.property.two_le hδ B z (fun _ _ i _=>hz i)
theorem Dd {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y:ℕ} (hy:0<y)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    (∑' p:{p:𝒠 // p∉g8 y},‖jG p.val δ (A p.val) B z-1‖) ≤
      dS B.card/(y:ℝ):=by
  apply (oY
    (fun p:{p:𝒠 // p∉g8 y}=>(p.val:ℕ))
    (fun _ _ he=>Subtype.ext (Subtype.ext he)) hy
    (fun p=>by have:=p.property; simp only [o8,not_le] at this; exact this)
    (fun p=>‖jG p.val δ (A p.val) B z-1‖)
    (kd B.card) (fun _=>norm_nonneg _) ?_).2
  intro p
  have hp:y<(p.val:ℕ):=by
    have:=p.property
    simpa only [o8,not_le] using this
  rw [hgen p.val hp]
  exact Da p.val.property.two_le hδ B z (fun _ _ i _=>hz i)
noncomputable def c7 (y:ℕ):ℝ :=
  ∑ p∈g8 y,(p:ℝ)⁻¹
theorem Nk {ι:Type*} [Fintype ι] {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y R:ℕ} (hy:2≤y)
    (hA:∀ p:𝒠,(A p).card≤R) (hB:B.card≤R)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    ‖g5 δ A B z-g5 δ A B (fun _=>0)‖ ≤ 𝒤 (4*R*c7 y)*
        (𝒤 (2*R)*6*R*𝒜 y*(∑ i,‖z i‖)*c7 y+
          2*(𝒤 (dS B.card/(y:ℝ))-1)):=by
  let Z:ℝ:=∑ i,‖z i‖
  have hZ:0≤Z:=𝒽 fun _ _=>norm_nonneg _
  have hy0:0<y:=by omega
  have Y4:(0:ℝ)<y:=by exact_mod_cast hy0
  have hly:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤y))
  have hf:=n9 hδ A B z hz hy0 hgen
  have hg:=n9 hδ A B (fun _=>0) (by simp) hy0 hgen
  let b:𝒠 → ℝ:=fun p=>𝒤 (4*R*(p:ℝ)⁻¹)
  let e:𝒠 → ℝ:=fun p=>𝒤 (2*R)*6*R*𝒜 y*Z*(p:ℝ)⁻¹
  have hbn (p:𝒠):1≤b p:=𝔅 (by positivity)
  have hnorm (w:ι → ℂ) (hw:∀ i,0≤(w i).re) (p:𝒠) :
      ‖jG p δ (A p) B w‖≤b p:=by
    apply (Om p.property.two_le hδ (A p) B w hw).trans
    apply 𝓡.mpr
    have haR:((A p).card:ℝ)≤R:=by exact_mod_cast hA p
    have hbR:(B.card:ℝ)≤R:=by exact_mod_cast hB
    have hp0:0≤(p:ℝ)⁻¹:=by positivity
    nlinarith
  have hd (p:𝒠) (hp:p∈g8 y) :
      ‖jG p δ (A p) B z-jG p δ (A p) B (fun _=>0)‖≤e p:=by
    have haR:((A p).card:ℝ)≤R:=by exact_mod_cast hA p
    have hbR:(B.card:ℝ)≤R:=by exact_mod_cast hB
    have hp0:(0:ℝ)<p:=by exact_mod_cast p.property.pos
    have hpl:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast p.property.one_le)
    have hpu:𝒜 (p:ℝ)≤𝒜 (y:ℝ) := 𝓋 hp0 (by exact_mod_cast (o8 y p).mp hp)
    have hp2:(p:ℝ)⁻¹≤1/2:=oF p.property.two_le
    have hpe:2*((A p).card+B.card)*(p:ℝ)⁻¹≤2*R:=by
      nlinarith [mul_nonneg (by positivity:(0:ℝ)≤R) (sub_nonneg.mpr hp2),
        mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) (show (0:ℝ)≤2*R-((A p).card+B.card) by linarith)]
    have hpc:(2*(A p).card+4*B.card:ℝ)≤6*R:=by linarith
    calc
      _ ≤ 𝒤 (2*((A p).card+B.card)*(p:ℝ)⁻¹)*
          ((2*(A p).card+4*B.card)*(p:ℝ)⁻¹*𝒜 p*Z) :=
        Mh p.property.two_le hδ (A p) B z hz
      _ ≤ 𝒤 (2*R)*((6*R)*(p:ℝ)⁻¹*𝒜 y*Z):=by gcongr
      _ = e p:=by dsimp only [e]; ring
  have hh:=Mj (g8 y) hf hg b e
    (fun p _=>hbn p) (fun p _=>hnorm z hz p)
    (fun p _=>hnorm (fun _=>0) (by simp) p) hd
  have Wq:(∏ p∈g8 y,b p) = 𝒤 (4*R*c7 y):=by
    dsimp only [b,c7]
    rw [← 𝕑,𝒦]
  have W0:(∑ p∈g8 y,e p) = 𝒤 (2*R)*6*R*𝒜 y*Z*c7 y:=by
    simp only [e,c7,𝒦]
  have htf:=Dd hδ A B z hz hy0 hgen
  have htg:=Dd hδ A B (fun _=>0) (by simp) hy0 hgen
  rw [Wq,W0] at hh
  calc
    _ ≤ 𝒤 (4*R*c7 y)*
        (𝒤 (2*R)*6*R*𝒜 y*Z*c7 y+
          (𝒤 (dS B.card/(y:ℝ))-1)+
          (𝒤 (dS B.card/(y:ℝ))-1)):=by
      apply hh.trans
      gcongr
    _ = _:=by dsimp only [Z]; ring
theorem qO {a b:ℤ} {D p:ℕ}
    (ha:a.natAbs≤D) (hb:b.natAbs≤D) (hp:2*D<p)
    (hab:a%(p:ℤ)=b%(p:ℤ)):a=b:=by
  have hd:(p:ℤ)∣a-b:=𝕐
    (𝔓.mp hab)
  have UN:p∣(a-b).natAbs:=by
    simpa only [𝔄] using 𝕘.mpr hd
  have hlt:(a-b).natAbs<p:=by have:=đ a b; omega
  exact sub_eq_zero.mp (ĉ.mp (𝖊 UN hlt))
theorem Dh {ι:Type*} [Fintype ι] (b:ι → ℤ)
    {D p:ℕ} (hb:∀ i,(b i).natAbs≤D) (hp:2*D<p) :
    gP b p=dM b :=
  q9 b p (fun i j he=>qO (hb i) (hb j) hp he)
theorem v9 {ι:Type*} [Fintype ι] (b:ι → ℤ)
    (a:ℤ) (ha:∀ i,b i≠a) {D p:ℕ} (hb:∀ i,(b i).natAbs≤D)
    (UO:a.natAbs≤D) (hp:2*D<p) :
    d6 b p a=dM b :=
  yQ b p a
    (fun i j he=>qO (hb i) (hb j) hp he)
    (fun i he=>ha i (qO (hb i) UO hp he))
theorem oL {ι:Type*} [Fintype ι] (S:Finset (Finset ι)) :
    S.card≤2^𝒣 ι:=by
  classical
  simpa only [Fintype.card_finset] using 𝕛 S
theorem r8 (H:Finset ℤ) :
    HasProd (fun p:𝒠=>(d5 H p:ℂ)) (g9 H:ℂ):=by
  exact (F9 H).hasProd.map Complex.ofRealHom.toMonoidHom
    𝓼
theorem J4 {ι:Type*} [Fintype ι] (b:ι → ℤ) :
    g5 0 (gP b) (dM b) (fun _=>0) =
      (g9 (𝒝.image b):ℂ):=by
  rw [g5]
  exact ((r8 _).congr_fun fun p =>
    O7 b p.property.two_le).tprod_eq
theorem Mr {ι:Type*} [Fintype ι] (b:ι → ℤ) (a:ℤ)
    (ha:∀ i,b i≠a) :
    g5 1 (fun p=>d6 b p a) (dM b) (fun _=>0) =
      (g9 (insert a (𝒝.image b)):ℂ):=by
  rw [g5]
  exact ((r8 _).congr_fun fun p =>
    QZ b a ha p.property.two_le).tprod_eq
theorem Q7 {ι:Type*} {p:ℕ} (hp:0<p)
    (z:ι → ℂ) (S:Finset ι) :
    (p:ℂ)^(-(1+∑ i∈S,z i)) = (p:ℂ)⁻¹*bY p z S:=by
  have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp0,← 𝕙]
  rw [show (𝒜 p:ℂ)*(-(1+∑ i∈S,z i)) =
    -(𝒜 p:ℂ)+(-(𝒜 p:ℂ)*(∑ i∈S,z i)) by ring, 𝕹,Complex.exp_neg,𝕙,Complex.exp_log hp0]
  simp only [bY,𝕙]
noncomputable def lW {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  ∏ S∈B,riemannZeta (1+∑ i∈S,z i)^((-1:ℤ)^S.card)
theorem Lc {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ)
    (hB:∀ S∈B,S.Nonempty) (hz:∀ i,0<(z i).re) :
    HasProd (fun p:𝒠 =>
      ∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^(-((-1:ℤ)^S.card)))
      (lW B z):=by
  apply hasProd_prod
  intro S hS
  have hs:1<(1+∑ i∈S,z i).re:=by
    simp only [ċ,Complex.one_re,𝔝]
    exact lt_add_of_pos_right _ (Finset.sum_pos (fun i _=>hz i) (hB S hS))
  have he:=riemannZeta_eulerProduct_hasProd hs
  have hc (p:𝒠):(p:ℂ)^(-(1+∑ i∈S,z i)) =
      (p:ℂ)⁻¹*bY p z S:=Q7 p.property.pos z S
  rcases qJ S.card with hp | hn
  · simpa only [hp,zpow_neg_one,zpow_one,hc] using he
  · have he':=he.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
    simpa only [hn,neg_neg,zpow_one,zpow_neg_one,inv_inv,hc] using he'
theorem J6 {ι:Type*} {p:ℕ} (hp:2≤p)
    (z:ι → ℂ) (S:Finset ι) (hz:∀ i∈S,0≤(z i).re) :
    1-(p:ℂ)⁻¹*bY p z S ≠ 0:=by
  have hpR:(1:ℝ)<p:=by exact_mod_cast (by omega:1<p)
  have hb:=(kM (by omega) z S hz).trans_lt
    ((inv_lt_one₀ (by positivity:(0:ℝ)<p)).mpr hpR)
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at hb
  exact hb.false
theorem O9 {ι:Type*} {p:ℕ} (hp:2≤p) (δ:ℕ)
    (A B:Finset (Finset ι)) (z:ι → ℂ) (hz:∀ i,0≤(z i).re) :
    kB p δ A z = jG p δ A B z *
      ∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^(-((-1:ℤ)^S.card)):=by
  rw [jG,mul_assoc,← 𝓒]
  have he:(∏ S∈B,(1-(p:ℂ)⁻¹*bY p z S)^((-1:ℤ)^S.card) *
      (1-(p:ℂ)⁻¹*bY p z S)^(-((-1:ℤ)^S.card))) = 1:=by
    apply Finset.prod_eq_one
    intro S _
    rw [← zpow_add₀ (J6 hp z S (fun i _=>hz i)),add_neg_cancel,
      zpow_zero]
  rw [he,mul_one]
theorem SY {ι:Type*} (δ:ℕ)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)) (z:ι → ℂ)
    (hB:∀ S∈B,S.Nonempty) (hz:∀ i,0<(z i).re) {H:ℂ}
    (hH:HasProd (fun p:𝒠=>jG p δ (A p) B z) H) :
    HasProd (fun p:𝒠=>kB p δ (A p) z) (H*lW B z):=by
  exact (hH.mul (Lc B z hB hz)).congr_fun fun p =>
    O9 p.property.two_le δ (A p) B z (fun i=>(hz i).le)
abbrev fq {κ:Type*} (A:κ → Type*) :=
  Σ P:Finset κ,(p:P) → A p
noncomputable def jv {κ:Type*} {A:κ → Type*}
    (w:(p:κ) → A p → ℂ) (c:fq A):ℂ :=
  ∏ p:c.1,w p (c.2 p)
noncomputable def jw {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (p:κ):ℝ:=∑ a,‖w p a‖
theorem kH {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (p:κ):0≤jw w p := 𝒽 fun _ _=>norm_nonneg _
theorem Dj {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (P:Finset κ) :
    (∑ c:(p:P) → A p,‖jv w ⟨P,c⟩‖) = ∏ p∈P,jw w p:=by
  classical
  simp only [jv,norm_prod,jw]
  rw [← 𝕭 (fun (p:P) (a:A p)=>‖w p a‖)]
  exact 𝔬 P (fun p=>∑ a,‖w p a‖)
theorem Sz {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (P:Finset κ) :
    (∑ c:(p:P) → A p,jv w ⟨P,c⟩) = ∏ p∈P,∑ a,w p a:=by
  classical
  simp only [jv]
  rw [← 𝕭 (fun (p:P) (a:A p)=>w p a)]
  exact 𝔬 P (fun p=>∑ a,w p a)
theorem oM {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (hw:Summable (jw w)) :
    Summable (fun c:fq A=>‖jv w c‖):=by
  classical
  apply (summable_sigma_of_nonneg (fun _=>norm_nonneg _)).mpr
  refine ⟨fun _=>(hasSum_fintype _).summable,?_⟩
  simp_rw [tsum_fintype,Dj]
  exact summable_finsetProd_of_summable_nonneg (kH w) hw
theorem Pd {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (hw:Summable (jw w)) :
    HasProd (fun p=>1+∑ a,w p a) (∑' c:fq A,jv w c):=by
  classical
  have hs:=(oM w hw).of_norm
  apply hasProd_one_add_of_hasSum_prod
  exact hs.hasSum.sigma fun P=>by
    simpa only [Sz] using
      hasSum_fintype (fun c:(p:P) → A p=>jv w ⟨P,c⟩)
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
theorem Ka {κ:Type*} [DecidableEq κ] {A:κ → Type*} [∀ p,Fintype (A p)]
    (w:(p:κ) → A p → ℂ) (hw:Summable (jw w)) :
    (∑' c:fq A,‖jv w c‖) ≤ 𝒤 (∑' p,jw w p):=by
  classical
  have hc:=oM w hw
  rw [hc.tsum_sigma]
  simp_rw [tsum_fintype,Dj]
  have hs:=summable_finsetProd_of_summable_nonneg (kH w) hw
  apply hs.tsum_le_of_sum_le
  intro T
  calc
    _ ≤ ∑ s∈(T.biUnion id).powerset,∏ p∈s,jw w p := 𝒼 (fun s hs=>𝔲.mpr
        (Finset.subset_biUnion_of_mem id hs))
        (fun s _ _=>𝖝 fun _ _=>kH w _)
    _ = ∏ p∈T.biUnion id,(1+jw w p):=(Finset.prod_one_add _).symm
    _ ≤ 𝒤 (∑ p∈T.biUnion id,jw w p) :=
      Real.prod_one_add_le_exp_sum _ (kH w)
    _ ≤ _:=𝓡.mpr (hw.sum_le_tsum _ fun p _=>kH w p)
theorem Ja {ι:Type*} {p:ℕ} (hp:1≤p)
    (z:ι → ℂ) (S:Finset ι) (hS:S.Nonempty) {ε:ℝ} (hε:0≤ε)
    (hz:∀ i∈S,ε≤(z i).re) :
    ‖bY p z S‖ ≤ (p:ℝ)^(-ε):=by
  have hpR:(0:ℝ)<p:=by exact_mod_cast (by omega:0<p)
  have hl:0≤𝒜 (p:ℝ):=𝒬 (by exact_mod_cast hp)
  obtain ⟨i,hi⟩:=hS
  have hs:ε≤∑ j∈S,(z j).re:=(hz i hi).trans
    (𝔫 (fun j hj=>hε.trans (hz j hj)) hi)
  rw [bY,𝔋,𝓾 hpR]
  apply 𝓡.mpr
  simp only [𝓿,𝕓,𝔞,𝕼, 𝔟,neg_zero,zero_mul,sub_zero,𝔝]
  nlinarith
noncomputable def oG {ι:Type*} (δ:ℕ) (z:ι → ℂ)
    (p:𝒠) (S:Finset ι):ℂ :=
  ((p:ℂ)-δ)⁻¹*((-1:ℂ)^S.card*bY p z S)
theorem EU {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (z:ι → ℂ) (p:𝒠) (S:Finset ι) (hS:S.Nonempty)
    {ε:ℝ} (hε:0≤ε) (hz:∀ i∈S,ε≤(z i).re) :
    ‖oG δ z p S‖ ≤ 2/(p:ℝ)^(1+ε):=by
  have hd:=v8 p.property.two_le hδ
  have he':‖(p:ℂ)-δ‖ = (p:ℝ)-δ:=by
    have h:=Complex.norm_of_nonneg hd.1.le
    simpa using h
  have hp0:(0:ℝ)<p:=by exact_mod_cast p.property.pos
  calc
    _ = ((p:ℝ)-δ)⁻¹*‖bY p z S‖:=by
      simp only [oG,norm_mul,norm_inv,he',norm_pow,norm_neg,
        norm_one,one_pow,one_mul]
    _ ≤ (2*(p:ℝ)⁻¹)*(p:ℝ)^(-ε) :=
      mul_le_mul hd.2.1 (Ja p.property.one_le z S hS hε hz)
        (norm_nonneg _) (by positivity)
    _ = _:=by rw [𝔭 hp0.le,𝔇 hp0,𝓩]; field_simp
theorem EW {s:ℝ} (hs:1<s) :
    (∑' p:𝒠,1/(p:ℝ)^s) ≤ 𝒜 (riemannZeta (s:ℂ)).re:=by
  have hsum:Summable (fun n:ℕ=>𝒧 n / ((n:ℝ)^s*𝒜 n)) :=
    (𝓮.mpr hs).of_nonneg_of_le
      (l8 s) (C9 s)
  have hprime:=(𝓮.mpr hs).comp_injective
    (fun p q:𝒠=>Subtype.ext)
  have he (p:𝒠) :
      𝒧 (p:ℕ)/((p:ℝ)^s*𝒜 (p:ℝ)) = 1/(p:ℝ)^s:=by
    have hl:𝒜 (p:ℝ)≠0:=(𝔍 (by exact_mod_cast p.property.one_lt)).ne'
    rw [𝓽 p.property]
    field_simp
  rw [log_riemannZeta_eq hs]
  apply hprime.tsum_le_tsum_of_inj (fun p:𝒠=>(p:ℕ)) (fun _ _=>Subtype.ext)
    (fun n _=>l8 s n) (fun p=>(he p).symm.le) hsum
noncomputable def ko {ι:Type*} (δ:ℕ) (A:ℕ → Finset (Finset ι))
    (z:ι → ℂ) (p:𝒠) (S:{S // S∈A p}):ℂ:=oG δ z p S
theorem tj {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0≤ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) (p:𝒠) :
    jw (ko δ A z) p ≤ (2*R)/(p:ℝ)^(1+ε):=by
  classical
  have hb:∀ S:{S // S∈A p},‖ko δ A z p S‖ ≤ 2/(p:ℝ)^(1+ε) :=
    fun S=>EU hδ z p S (hA p S S.property) hε (fun _ _=>hz _)
  have hh:=𝒨 (s:=𝒝) (fun S _=>hb S)
  have hs:((A p).card:ℝ) ≤ R:=by exact_mod_cast hR p
  simp only [𝓂,nsmul_eq_mul,𝓁,Fintype.card_coe] at hh
  exact hh.trans (by calc
    _ ≤ (R:ℝ)*(2/(p:ℝ)^(1+ε)):=mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _:=by ring)
theorem lX {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    Summable (jw (ko δ A z)):=by
  have hs:=(𝓮.mpr (by linarith:1<1+ε)).comp_injective
    (fun p q:𝒠=>Subtype.ext)
  have hs':Summable (fun p:𝒠=>(2*R)/(p:ℝ)^(1+ε)):=by
    simpa only [𝒷,mul_one_div] using hs.mul_left (2*R:ℝ)
  exact hs'.of_nonneg_of_le (kH _) (tj hδ A z
    hε.le hA hR hz)
theorem Kd {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    HasProd (fun p:𝒠=>kB p δ (A p) z)
      (∑' c:fq (fun p:𝒠=>{S // S∈A p}),
        jv (ko δ A z) c):=by
  apply (Pd _ (lX hδ A z hε hA hR hz)).congr_fun
  intro p
  simp only [kB,ko,oG,← 𝒦,
    ]
  congr 2
  exact (𝒿 (A p) (fun S=>(-1:ℂ)^S.card*bY p z S)).symm
theorem Dk {ι:Type*} {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    (∑' c:fq (fun p:𝒠=>{S // S∈A p}),
        ‖jv (ko δ A z) c‖) ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+ε:ℝ):ℂ)).re):=by
  have hsum:=lX hδ A z hε hA hR hz
  refine (Ka _ hsum).trans (𝓡.mpr ?_)
  have hs:=(𝓮.mpr (by linarith:1<1+ε)).comp_injective
    (fun p q:𝒠=>Subtype.ext)
  have hs':Summable (fun p:𝒠=>(2*R)/(p:ℝ)^(1+ε)):=by
    simpa only [𝒷,mul_one_div] using hs.mul_left (2*R:ℝ)
  calc
    _ ≤ ∑' p:𝒠,(2*R)/(p:ℝ)^(1+ε) :=
      hsum.tsum_le_tsum (tj hδ A z hε.le hA hR hz) hs'
    _ = (2*R:ℝ)*(∑' p:𝒠,1/(p:ℝ)^(1+ε)):=by
      simp only [← tsum_mul_left,mul_one_div]
    _ ≤ _:=mul_le_mul_of_nonneg_left (EW (by linarith)) (by positivity)
noncomputable def gI {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠):Finset ι:=by
  classical
  exact if hp:p∈c.1 then (c.2 ⟨p,hp⟩).val else ∅
@[simp] theorem jT {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) {p:𝒠} (hp:p∈c.1) :
    gI c p = (c.2 ⟨p,hp⟩).val:=by simp [gI,hp]
@[simp] theorem qw {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) {p:𝒠} (hp:p∉c.1) :
    gI c p = ∅:=by simp [gI,hp]
noncomputable def gC {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι):ℕ:=by
  classical
  exact ∏ p∈c.1.filter (fun p=>i∈gI c p),(p:ℕ)
theorem oN {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι) :
    Squarefree (gC c i):=by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    exact Nat.coprime_iff_isRelPrime.mp ((𝕫 p.property q.property).mpr
      (fun he=>hpq (Subtype.ext he)))
  · intro p _
    exact p.property.prime.squarefree
theorem wc {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠) (i:ι) :
    (p:ℕ) ∣ gC c i ↔ i∈gI c p:=by
  classical
  rw [gC,p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    have he:p=q:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hpq)
    simpa [he] using (𝒞.mp hq).2
  · intro hi
    have hp:p∈c.1:=by
      by_contra hn
      simp [qw c hn] at hi
    exact ⟨p,𝒞.mpr ⟨hp,hi⟩,dvd_refl _⟩
noncomputable def jE {ι:Type*} [Fintype ι] (d:ι → ℕ):Finset 𝒠:=by
  classical
  exact (𝒝.biUnion fun i=>(d i).primeFactors).subtype 𝒯
theorem BH {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,d i≠0) (p:𝒠):p∈jE d ↔ ∃ i,(p:ℕ)∣d i:=by
  classical
  refine (𝕟 (a:=(⟨p.val,p.property⟩:{n:ℕ // 𝒯 n}))).trans ?_
  simp only [𝔙,𝒥,true_and,𝓧,
    p.property,true_and]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,hd i⟩
noncomputable def dO {ι:Type*} [Fintype ι]
    (d:ι → ℕ) (p:𝒠):Finset ι:=by
  classical
  exact 𝒝.filter fun i=>(p:ℕ)∣d i
@[simp] theorem Pe {ι:Type*} [Fintype ι]
    (d:ι → ℕ) (p:𝒠) (i:ι):i∈dO d p ↔ (p:ℕ)∣d i:=by
  classical
  simp [dO]
theorem m4 {ι:Type*} [Fintype ι] (d:ι → ℕ)
    (hd:∀ i,d i≠0) (p:𝒠) :
    (dO d p).Nonempty ↔ p∈jE d:=by
  rw [BH hd]
  simp [Finset.Nonempty]
theorem EY {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠)
    (h:(gI c p).Nonempty):gI c p∈A p:=by
  classical
  by_cases hp:p∈c.1
  · rw [jT c hp]
    exact (c.2 ⟨p,hp⟩).property
  · simp [qw c hp] at h
theorem wA {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (p:𝒠) :
    dO (gC c) p = gI c p:=by
  ext i
  simp [wc]
theorem Qw {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (c:fq (fun p:𝒠=>{S // S∈A p})) :
    jE (gC c) = c.1:=by
  classical
  ext p
  rw [← m4 _ (fun i=>(oN c i).ne_zero),
    wA]
  by_cases hp:p∈c.1
  · simp only [hp,iff_true,jT c hp]
    exact hA p _ (c.2 ⟨p,hp⟩).property
  · simp [hp]
theorem RV {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    {c e:fq (fun p:𝒠=>{S // S∈A p})}
    (h:∀ p,gI c p = gI e p):c=e:=by
  classical
  have hc (p:𝒠):p∈c.1 ↔ (gI c p).Nonempty:=by
    by_cases hp:p∈c.1
    · simp only [hp,true_iff,jT c hp]
      exact hA p _ (c.2 ⟨p,hp⟩).property
    · simp [hp]
  have he (p:𝒠):p∈e.1 ↔ (gI e p).Nonempty:=by
    by_cases hp:p∈e.1
    · simp only [hp,true_iff,jT e hp]
      exact hA p _ (e.2 ⟨p,hp⟩).property
    · simp [hp]
  have hce:c.1=e.1:=Į fun p=>by rw [hc,he,h]
  rcases c with ⟨P,c⟩
  rcases e with ⟨Q,e⟩
  dsimp only at hce
  subst Q
  congr 1
  funext p
  apply Subtype.ext
  simpa only [jT ⟨P,c⟩ p.property,
    jT ⟨P,e⟩ p.property] using h p
def cZ {ι:Type*} [Fintype ι] (A:ℕ → Finset (Finset ι)) :=
  {d:ι → ℕ // (∀ i,Squarefree (d i)) ∧
    ∀ p:𝒠,(dO d p).Nonempty → dO d p∈A p}
noncomputable def ro {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (d:cZ A):fq (fun p:𝒠=>{S // S∈A p}) :=
  ⟨jE d.val,fun p=>⟨dO d.val p,
    d.property.2 p ((m4 d.val
      (fun i=>(d.property.1 i).ne_zero) p).mpr p.property)⟩⟩
theorem Eo {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (d:cZ A) (p:𝒠) :
    gI (ro d) p = dO d.val p:=by
  classical
  by_cases hp:p∈jE d.val
  · exact jT (ro d) hp
  · rw [qw (ro d) hp]
    apply Eq.symm
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h=>hp
      ((m4 d.val (fun i=>(d.property.1 i).ne_zero) p).mp h))
theorem Gm {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (d:cZ A):gC (ro d) = d.val:=by
  funext i
  apply (Nat.Squarefree.ext_iff (oN _ i) (d.property.1 i)).mpr
  intro p hp
  let p':𝒠:=⟨p,hp⟩
  exact (wc (ro d) p' i).trans
    ((Iff.of_eq (congrArg (fun S:Finset ι=>i∈S) (Eo d p'))).trans
      (Pe d.val p' i))
noncomputable def T8 {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})):cZ A :=
  ⟨gC c,oN c,fun p h=>by
    rw [wA] at h ⊢
    exact EY c p h⟩
noncomputable def qP {ι:Type*} [Fintype ι]
    (A:ℕ → Finset (Finset ι)) (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty) :
    fq (fun p:𝒠=>{S // S∈A p}) ≃ cZ A where
  toFun:=T8
  invFun:=ro
  left_inv c:=by
    apply RV hA
    intro p
    rw [Eo]
    exact wA c p
  right_inv d:=Subtype.ext (Gm d)
theorem Gp {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    {M:Type*} [CommMonoid M]
    (c:fq (fun p:𝒠=>{S // S∈A p})) (f:𝒠 → ι → M) :
    (∏ i,∏ p∈c.1.filter (fun p=>i∈gI c p),f p i) =
      ∏ p∈c.1,∏ i∈gI c p,f p i:=by
  classical
  simp_rw [𝕞]
  rw [Finset.prod_comm]
  apply 𝓄 rfl
  intro p _
  rw [← 𝕞]
  congr 1
  ext i
  simp
theorem Nl {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι) :
    𝒴 (gC c i) =
      ∏ _p∈c.1.filter (fun p=>i∈gI c p),(-1:ℤ):=by
  classical
  unfold gC
  rw [𝕱 (fun p:𝒠=>(p:ℕ))
    Ĝ _ (fun p _ q _ hpq =>
      (𝕫 p.property q.property).mpr (fun h=>hpq (Subtype.ext h)))]
  apply 𝓄 rfl
  intro p _
  exact ě p.property
theorem Gq {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) :
    (∏ i,𝒴 (gC c i)) =
      ∏ p∈c.1,(-1:ℤ)^(gI c p).card:=by
  classical
  simp_rw [Nl]
  rw [Gp c (fun _ _=>(-1:ℤ))]
  simp only [𝔣]
theorem Q8 {ι:Type*} {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (i:ι) :
    𝒜 (gC c i) =
      ∑ p∈c.1.filter (fun p=>i∈gI c p),𝒜 (p:ℕ):=by
  classical
  rw [gC,𝔚]
  exact Ħ (fun p _=>by exact_mod_cast p.property.ne_zero)
theorem Ld {ι:Type*} (p:ℕ) (z:ι → ℂ) (S:Finset ι) :
    bY p z S = ∏ i∈S,𝒵 (-(𝒜 p:ℂ)*z i):=by
  rw [bY,𝒦,𝕏]
theorem Qy {ι:Type*} [Fintype ι] {A:ℕ → Finset (Finset ι)}
    (c:fq (fun p:𝒠=>{S // S∈A p})) (z:ι → ℂ) :
    (∏ p∈c.1,bY p z (gI c p)) = 𝒵 (-∑ i,(𝒜 (gC c i):ℂ)*z i):=by
  classical
  simp_rw [Ld]
  rw [← Gp c (fun p i=>𝒵 (-(𝒜 (p:ℕ):ℂ)*z i)),
    ← 𝔥,𝕏]
  apply 𝓄 rfl
  intro i _
  rw [← 𝕏,Q8,𝓉]
  congr 1
  simp only [𝓛,← 𝔥,neg_mul]
noncomputable def iz {ι:Type*} [Fintype ι] (δ:ℕ) (d:ι → ℕ):ℂ :=
  ∏ p∈jE d,((p:ℂ)-δ)⁻¹
noncomputable def aZ {ι:Type*} [Fintype ι] (δ:ℕ)
    (d:ι → ℕ) (z:ι → ℂ):ℂ :=
  iz δ d * (∏ i,(𝒴 (d i):ℂ)) * 𝒵 (-∑ i,(𝒜 (d i):ℂ)*z i)
theorem kO {ι:Type*} [Fintype ι]
    {A:ℕ → Finset (Finset ι)} (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (δ:ℕ) (c:fq (fun p:𝒠=>{S // S∈A p})) (z:ι → ℂ) :
    jv (ko δ A z) c =
      aZ δ (gC c) z:=by
  classical
  have hcast:(∏ i,(𝒴 (gC c i):ℂ)) =
      ∏ p∈c.1,(-1:ℂ)^(gI c p).card:=by
    exact_mod_cast Gq c
  rw [aZ,iz,Qw hA c,hcast,
    ← Qy c z,← 𝓒,← 𝓒]
  unfold jv ko oG
  rw [← 𝔬 c.1]
  apply 𝓄 rfl
  intro p _
  rw [← jT c p.property]
  ring
theorem og {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    Summable (fun d:cZ A=>‖aZ δ d.val z‖):=by
  apply (qP A hA).summable_iff.mp
  change Summable (fun c=>‖aZ δ (gC c) z‖)
  simp_rw [← kO hA δ]
  exact oM _ (lX hδ A z hε hA hR hz)
theorem Ph {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    HasProd (fun p:𝒠=>kB p δ (A p) z)
      (∑' d:cZ A,aZ δ d.val z):=by
  rw [← (qP A hA).tsum_eq
    (fun d=>aZ δ d.val z)]
  change HasProd _ (∑' c,aZ δ (gC c) z)
  simp_rw [← kO hA δ]
  exact Kd hδ A z hε hA hR hz
theorem Kh {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re) :
    (∑' d:cZ A,‖aZ δ d.val z‖) ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+ε:ℝ):ℂ)).re):=by
  rw [← (qP A hA).tsum_eq
    (fun d=>‖aZ δ d.val z‖)]
  change (∑' c,‖aZ δ (gC c) z‖) ≤ _
  simp_rw [← kO hA δ]
  exact Dk hδ A z hε hA hR hz
theorem Nm {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)) (z:ι → ℂ) {ε:ℝ} (hε:0<ε)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (hz:∀ i,ε≤(z i).re)
    (hB:∀ S∈B,S.Nonempty) {H:ℂ}
    (hH:HasProd (fun p:𝒠=>jG p δ (A p) B z) H) :
    (∑' d:cZ A,aZ δ d.val z) =
      H*lW B z:=by
  exact (Ph hδ A z hε hA hR hz).unique
    (SY δ A B z hB (fun i=>hε.trans_le (hz i)) hH)
theorem Pk {ι:Type*} (s:Finset ι) (d:ι → ℕ)
    {p:ℕ} (hp:𝒯 p):p∣s.lcm d ↔ ∃ i∈s,p∣d i:=by
  classical
  induction s using 𝔀 with
  | empty=>simp [hp.not_dvd_one]
  | @insert i s hi ih =>
    rw [Ą]
    change p∣Nat.lcm (d i) (s.lcm d) ↔ _
    simp only [hp.dvd_lcm,ih,𝕇,exists_eq_or_imp]
theorem rD {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,d i≠0) :
    jE d = (bD d).primeFactors.subtype 𝒯:=by
  ext p
  change p∈jE d ↔
    (⟨p.val,p.property⟩:{n:ℕ // 𝒯 n})∈(bD d).primeFactors.subtype 𝒯
  rw [BH hd p,𝕟,𝓧]
  have hq0:𝒝.lcm d ≠ 0 :=
    (kS (fun i=>𝓰 (hd i))).ne'
  simp only [p.property,true_and,bD,Pk _ _ p.property, 𝒥,true_and]
  exact ⟨fun h=>⟨h,hq0⟩,fun h=>h.1⟩
theorem zR {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):bD d = ∏ p∈jE d,(p:ℕ):=by
  rw [rD (fun i=>(hd i).ne_zero)]
  change bD d = ĩ ((bD d).primeFactors.subtype 𝒯)
    (fun p:{n:ℕ // 𝒯 n}=>p.val)
  rw [𝖀 (fun p:ℕ=>p)
    (fun p hp=>𝓲 hp)]
  exact (𝓠 (qo hd)).symm
theorem zS {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)) :
    (bD d).totient = ∏ p∈jE d,((p:ℕ)-1):=by
  rw [rD (fun i=>(hd i).ne_zero)]
  change (bD d).totient = ĩ ((bD d).primeFactors.subtype 𝒯)
    (fun p:{n:ℕ // 𝒯 n}=>p.val-1)
  rw [𝖀 (fun p:ℕ=>p-1)
    (fun p hp=>𝓲 hp)]
  rw [𝕧, 𝓠 (qo hd), İ (kS (fun i=>𝓰 (hd i).ne_zero)),one_mul]
theorem Np {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):iz 0 d = (bD d:ℂ)⁻¹:=by
  simp only [iz,𝖉,sub_zero,𝕍]
  rw [zR hd,𝔚]
theorem Oo {ι:Type*} [Fintype ι] {d:ι → ℕ}
    (hd:∀ i,Squarefree (d i)):iz 1 d = ((bD d).totient:ℂ)⁻¹:=by
  simp only [iz,𝓱,𝕍]
  rw [zS hd,𝔚]
  congr 1
  apply 𝓄 rfl
  intro p _
  simp only [𝕵 p.property.one_le,𝓱]
open scoped ContDiff
end LargePrimeGaps
end OAI
end
section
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
noncomputable def aR (ι:Type*) [Fintype ι]:EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i,EuclideanSpace.proj i
@[simp] theorem oq {ι:Type*} [Fintype ι] (v:EuclideanSpace ℝ ι) :
    aR ι v = ∑ i,v i:=by simp [aR]
noncomputable def jR {ι:Type*} (L:ℝ) (d:ι → ℕ):EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i=>𝒜 (d i)/L)
@[simp] theorem Nq {ι:Type*} (L:ℝ) (d:ι → ℕ) (i:ι) :
    jR L d i = 𝒜 (d i)/L:=rfl
noncomputable def f6 {ι:Type*} (L:ℝ) (u:EuclideanSpace ℝ ι) (i:ι):ℂ :=
  (1+𝓚*(u i:ℂ))/(L:ℂ)
@[simp] theorem U6 {ι:Type*} (L:ℝ) (u:EuclideanSpace ℝ ι) (i:ι) :
    (f6 L u i).re = L⁻¹:=by
  simp [f6,Complex.div_ofReal_re]
theorem vH {ι:Type*} [Fintype ι] (δ:ℕ) (d:ι → ℕ)
    (z w:ι → ℂ) (h:∀ i,(z i).re=(w i).re) :
    ‖aZ δ d z‖ = ‖aZ δ d w‖:=by
  simp only [aZ,norm_mul,𝔋,𝕓, 𝔝,𝓿,𝔞,𝔟,zero_mul,
    sub_zero,h]
theorem kZ {ι:Type*} [Fintype ι] (δ:ℕ) (d:ι → ℕ)
    (L:ℝ) (u:EuclideanSpace ℝ ι) :
    ‖aZ δ d (f6 L u)‖ =
      ‖aZ δ d (fun _=>(L⁻¹:ℝ))‖:=by
  apply vH
  intro i
  simp
theorem l5 {ι:Type*} [Fintype ι]
    (δ:ℕ) (d:ι → ℕ) (L:ℝ) :
    Continuous (fun u:EuclideanSpace ℝ ι=>aZ δ d (f6 L u)):=by
  unfold aZ f6
  fun_prop
theorem Ra {ι:Type*} [Fintype ι] (L:ℝ) (d:ι → ℕ)
    (u:EuclideanSpace ℝ ι) :
    (∑ i,(𝒜 (d i):ℂ)*f6 L u i) =
      (aR ι (jR L d):ℂ) + 𝓚*(inner ℝ u (jR L d):ℂ):=by
  simp only [oq,𝓉,PiLp.inner_apply,
    Real.inner_apply,Nq,𝒦,
    ← 𝒻]
  apply 𝒡 rfl
  intro i _
  simp only [f6,𝒾,𝔖,div_eq_mul_inv]
  ring
theorem tq {ι:Type*} [Fintype ι]
    (δ:ℕ) (d:ι → ℕ) (L:ℝ) (F:EuclideanSpace ℝ ι → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    (∫ u:EuclideanSpace ℝ ι,bU (aR ι) F hF hFs u *
      aZ δ d (f6 L u)) =
    iz δ d * (∏ i,(𝒴 (d i):ℂ)) *
      F (jR L d):=by
  simp only [aZ,Ra,neg_add_rev]
  rw [← qv (aR ι) F hF hFs (jR L d),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [sub_eq_add_neg]
  ring_nf
theorem rT {ι:Type*} [Fintype ι]
    (δ:ℕ) (d:ι → ℕ) (L:ℝ) (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Integrable (fun u=>Φ u * aZ δ d (f6 L u)):=by
  apply Φ.integrable.mul_bdd (l5 δ d L).aestronglyMeasurable
  filter_upwards [] with u
  exact (kZ δ d L u).le
noncomputable def lG {ι:Type*} [Fintype ι] (δ:ℕ)
    (A:ℕ → Finset (Finset ι)) (L:ℝ) (F:EuclideanSpace ℝ ι → ℂ):ℂ :=
  ∑' d:cZ A,
    iz δ d.val * (∏ i,(𝒴 (d.val i):ℂ)) *
      F (jR L d.val)
theorem r9 {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    lG δ A L F =
      ∫ u:EuclideanSpace ℝ ι,bU (aR ι) F hF hFs u *
        ∑' d:cZ A,aZ δ d.val (f6 L u):=by
  let:Countable (cZ A):=by unfold cZ; infer_instance
  let Φ:=bU (aR ι) F hF hFs
  have hs:=og hδ A (fun _=>(L⁻¹:ℝ)) (inv_pos.mpr hL)
    hA hR (fun _=>le_rfl)
  have hint (d:cZ A) :
      Integrable (fun u=>Φ u * aZ δ d.val (f6 L u)) :=
    rT δ d.val L Φ
  have hsum:Summable (fun d:cZ A =>
      ∫ u:EuclideanSpace ℝ ι,‖Φ u*aZ δ d.val (f6 L u)‖):=by
    simp_rw [norm_mul,kZ,integral_mul_const]
    exact hs.mul_left _
  have he:=(hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  simp only [tq,Φ] at he
  rw [lG,he]
  apply integral_congr_ae
  filter_upwards [] with u
  exact tsum_mul_left
theorem pQ {ι:Type*} [Fintype ι] (d b:ι → ℕ) :
    (∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈gP (fun i=>(b i:ℤ)) p) ↔ qE d b:=by
  constructor
  · intro h p hp _ i j hi hj
    have hm:=h ⟨p,hp⟩ ⟨i,by simp [dO,hi]⟩
    rw [gP,dK] at hm
    have he:=hm.2 i (by simp [dO,hi]) j (by simp [dO,hj])
    change b i % p = b j % p
    exact_mod_cast he
  · intro h p hp
    rw [gP,dK]
    refine ⟨hp,?_⟩
    intro i hi j hj
    have hi':p.val∣d i:=by simpa [dO] using hi
    have hj':p.val∣d j:=by simpa [dO] using hj
    have hq:p.val∣bD d:=hi'.trans (𝔢 (𝒥 i))
    have he:b i % p.val=b j % p.val:=h p.val p.property hq i j hi' hj'
    exact_mod_cast he
theorem tw {ι:Type*} [Fintype ι] (d b:ι → ℕ) (a:ℕ) :
    (∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈d6 (fun i=>(b i:ℤ)) p a) ↔
      Bn d b a:=by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply (pQ d b).mp
      intro p hp
      have hm:=(m8 _ _ _ _).mp (h p hp)
      rw [gP,dK]
      exact ⟨hm.1,hm.2.1⟩
    · intro p hp _ i hi he
      have hm:=(m8 _ _ _ _).mp
        (h ⟨p,hp⟩ ⟨i,by simp [dO,hi]⟩)
      apply hm.2.2 i (by simp [dO,hi])
      change b i % p=a % p at he
      exact_mod_cast he
  · rintro ⟨h,hmark⟩ p hp
    rw [m8]
    have hu:=(pQ d b).mpr h p hp
    rw [gP,dK] at hu
    refine ⟨hu.1,hu.2,?_⟩
    intro i hi he
    have hi':p.val∣d i:=by simpa [dO] using hi
    apply hmark p.val p.property (hi'.trans (𝔢 (𝒥 i))) i hi'
    change b i % p.val=a % p.val
    exact_mod_cast he
theorem A8 {n:ℕ} (X:ℕ)
    (F:(Fin n → ℝ) → ℝ) (b:Fin n → ℕ) :
    lG 0 (gP (fun i=>(b i:ℤ))) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) =
      ∑' d:Fin n → ℕ,((aV X F d * kA d b:ℝ):ℂ):=by
  let P:=fun d:Fin n → ℕ=>(∀ i,Squarefree (d i)) ∧
    ∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈gP (fun i=>(b i:ℤ)) p
  change (∑' d:{d // P d},iz 0 d.val *
    (∏ i,(𝒴 (d.val i):ℂ)) *
      (F (jR (𝒜 X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d=>iz 0 d *
    (∏ i,(𝒴 (d i):ℂ)) *
      (F (jR (𝒜 X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd:P d
  · rw [𝓔 (show d ∈ {d | P d} from hd),Np hd.1]
    have hc:=(n7 hd.1).mpr ((pQ d b).mp hd.2)
    simp only [aV,kA,if_pos hc,𝒾, 𝖖,𝖆,𝔖,𝓀]
    change (bD d:ℂ)⁻¹ * (∏ i,(𝒴 (d i):ℂ)) *
      (F (e6 X d):ℂ) = _
    ring
  · rw [𝓌 (show d ∉ {d | P d} from hd)]
    have hv:aV X F d * kA d b = 0:=by
      by_contra hv
      have hf:=(gY.mp (mul_ne_zero_iff.mp hv).1).1
      have hc:jL d b:=by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [kA,hc])
      exact hd ⟨hf,(pQ d b).mpr
        ((n7 hf).mp hc)⟩
    rw [hv,𝒹]
theorem Dl {n:ℕ} (X:ℕ)
    (F:(Fin n → ℝ) → ℝ) (b:Fin n → ℕ) (a:ℕ) :
    lG 1 (fun p=>d6 (fun i=>(b i:ℤ)) p a) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) =
      ∑' d:Fin n → ℕ,((aV X F d * f9 d b a:ℝ):ℂ):=by
  let P:=fun d:Fin n → ℕ=>(∀ i,Squarefree (d i)) ∧
    ∀ p:𝒠,(dO d p).Nonempty →
      dO d p∈d6 (fun i=>(b i:ℤ)) p a
  change (∑' d:{d // P d},iz 1 d.val *
    (∏ i,(𝒴 (d.val i):ℂ)) *
      (F (jR (𝒜 X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d=>iz 1 d *
    (∏ i,(𝒴 (d i):ℂ)) *
      (F (jR (𝒜 X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd:P d
  · rw [𝓔 (show d ∈ {d | P d} from hd),Oo hd.1]
    have hc:=(pW hd.1).mpr ((tw d b a).mp hd.2)
    simp only [aV,f9,if_pos hc,𝒾, 𝖖,𝖆,𝔖,𝓀]
    change ((bD d).totient:ℂ)⁻¹ * (∏ i,(𝒴 (d i):ℂ)) *
      (F (e6 X d):ℂ) = _
    ring
  · rw [𝓌 (show d ∉ {d | P d} from hd)]
    have hv:aV X F d * f9 d b a = 0:=by
      by_contra hv
      have hf:=(gY.mp (mul_ne_zero_iff.mp hv).1).1
      have hc:jY d b a:=by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [f9,hc])
      exact hd ⟨hf,(tw d b a).mpr
        ((pW hf).mp hc)⟩
    rw [hv,𝒹]
theorem tA {n X:ℕ} (hX:2≤X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho)
    {d:Fin n → ℕ} (hd:aV X F d≠0) :
    d ∈ g4 n ⌊𝒤 (rho * 𝒜 (X:ℝ))⌋₊:=by
  obtain ⟨hsq,hF⟩:=gY.mp hd
  have hp:∀ i,0<d i:=fun i=>𝓰 (hsq i).ne_zero
  refine 𝒞.mpr ⟨𝒰.mpr ?_,?_⟩
  · intro i
    exact 𝓇.mpr ⟨hp i,vT hX cD hp hF i⟩
  · exact (𝔮 (𝓑 _).le).mpr (q5 hX cD hp hF)
theorem vI {n X:ℕ} (hX:2≤X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho) (b:Fin n → ℕ) :
    lG 0 (gP (fun i=>(b i:ℤ))) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) = (kT X F rho b:ℂ):=by
  rw [A8,kT,𝓉]
  apply tsum_eq_sum
  intro d hd
  have hc:aV X F d=0:=by
    by_contra hc
    exact hd (tA hX cD hc)
  simp only [hc,zero_mul,𝒹]
theorem wT {n X:ℕ} (hX:2≤X)
    {F:(Fin n → ℝ) → ℝ} {rho:ℝ} (cD:eo F rho) (b:Fin n → ℕ) (a:ℕ) :
    lG 1 (fun p=>d6 (fun i=>(b i:ℤ)) p a) (𝒜 X)
      (fun v=>(F v.ofLp:ℂ)) = (lU X F rho b a:ℂ):=by
  rw [Dl,lU,𝓉]
  apply tsum_eq_sum
  intro d hd
  have hc:aV X F d=0:=by
    by_contra hc
    exact hd (𝒞.mpr ⟨tA hX cD hc,
      (gY.mp hc).1⟩)
  simp only [hc,zero_mul,𝒹]
theorem EZ {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (K:EuclideanSpace ℝ ι → ℂ)
    {R B:ℝ} (hR:0<R) (hB:0≤B) (hKm:AEStronglyMeasurable K volume)
    (hK:∀ u,‖K u‖≤B) (k:ℕ) :
    ‖∫ u in {u | R<‖u‖},Φ u*K u‖ ≤
      (B/R^k) * ∫ u,‖u‖^k*‖Φ u‖:=by
  let S:Set (EuclideanSpace ℝ ι):={u | R<‖u‖}
  have hS:MeasurableSet S:=(isOpen_lt continuous_const continuous_norm).measurableSet
  have hp:Integrable (fun u=>Φ u*K u) :=
    Φ.integrable.mul_bdd hKm (𝔡 hK)
  have ht:Integrable (fun u:EuclideanSpace ℝ ι=>‖u‖^k*‖Φ u‖) :=
    SchwartzMap.integrable_pow_mul volume Φ k
  have hm:∀ᵐ u ∂volume.restrict S,
      ‖Φ u*K u‖ ≤ (B/R^k)*(‖u‖^k*‖Φ u‖):=by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hpow:R^k≤‖u‖^k:=pow_le_pow_left₀ hR.le hu.le k
    rw [norm_mul]
    have Wr:1≤‖u‖^k/R^k:=(one_le_div (pow_pos hR k)).mpr hpow
    calc
      ‖Φ u‖*‖K u‖ ≤ ‖Φ u‖*B:=mul_le_mul_of_nonneg_left (hK u) (norm_nonneg _)
      _ ≤ (‖Φ u‖*B)*(‖u‖^k/R^k):=le_mul_of_one_le_right (by positivity) Wr
      _ = (B/R^k)*(‖u‖^k*‖Φ u‖):=by ring
  calc
    _ ≤ ∫ u in S,‖Φ u*K u‖:=norm_integral_le_integral_norm _
    _ ≤ ∫ u in S,(B/R^k)*(‖u‖^k*‖Φ u‖) :=
      integral_mono_ae hp.integrableOn.norm ((ht.const_mul _).integrableOn) hm
    _ ≤ ∫ u,(B/R^k)*(‖u‖^k*‖Φ u‖) :=
      setIntegral_le_integral (ht.const_mul _) (by filter_upwards [] with u; positivity)
    _ = _:=integral_const_mul _ _
theorem rE {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) :
    Continuous (fun u:EuclideanSpace ℝ ι =>
      ∑' d:cZ A,aZ δ d.val (f6 L u)):=by
  refine continuous_tsum (fun d=>l5 δ d.val L)
    (og hδ A (fun _=>(L⁻¹:ℝ)) (inv_pos.mpr hL) hA hR
      (fun _=>by simp)) ?_
  intro d u
  exact (kZ δ d.val L u).le
theorem rF {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R) (u:EuclideanSpace ℝ ι) :
    ‖∑' d:cZ A,aZ δ d.val (f6 L u)‖ ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re):=by
  exact (norm_tsum_le_tsum_norm (og hδ A _ (inv_pos.mpr hL)
    hA hR (by intro i; simp))).trans
    (Kh hδ A _ (inv_pos.mpr hL) hA hR (by intro i; simp))
theorem Jb {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) {L U:ℝ} (hL:0<L) (hU:0<U)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k:ℕ) :
    ‖∫ u in {u | U<‖u‖},Φ u *
      (∑' d:cZ A,aZ δ d.val (f6 L u))‖ ≤
      (𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/U^k) *
        ∫ u,‖u‖^k*‖Φ u‖:=by
  apply EZ Φ _ hU (𝓑 _).le
    (rE hδ A hL hA hR).aestronglyMeasurable
    (rF hδ A hL hA hR)
theorem A9 :
    ∃ L₀>0,∀ L:ℝ,L₀≤L → ∀ R:ℕ, 𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re) ≤ ((3/2)*L)^(2*R):=by
  obtain ⟨c,hc,ε,hε,SD⟩:=En
  refine ⟨1+ε⁻¹,by positivity,fun L hL R=>?_⟩
  have hL0:0<L:=lt_of_lt_of_le (by positivity) hL
  have Ya:L⁻¹<ε:=(inv_lt_comm₀ hL0 hε).mpr (by linarith)
  have hnorm:‖(L⁻¹:ℂ)‖=L⁻¹:=by
    rw [show (L⁻¹:ℂ)=((L⁻¹:ℝ):ℂ) by simp,𝓃,𝒭,
      abs_of_pos (inv_pos.mpr hL0)]
  have hb:=(SD (L⁻¹:ℂ) (inv_ne_zero (by exact_mod_cast hL0.ne')) (by rw [hnorm]; exact Ya)).2.2
  rw [norm_mul,hnorm] at hb
  have hz:(riemannZeta ((1+L⁻¹:ℝ):ℂ)).re ≤ (3/2)*L:=by
    have hcast:((1+L⁻¹:ℝ):ℂ)=1+(L⁻¹:ℂ):=by simp
    rw [hcast]
    apply (𝖛 _).trans
    calc
      _ = L * (L⁻¹ * ‖riemannZeta (1+(L⁻¹:ℂ))‖):=by field_simp
      _ ≤ L*(3/2):=mul_le_mul_of_nonneg_left hb hL0.le
      _ = _:=by ring
  have hzpos:0<(riemannZeta ((1+L⁻¹:ℝ):ℂ)).re :=
    riemannZeta_re_pos_of_one_lt (by linarith [inv_pos.mpr hL0])
  calc
    _ = (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re^(2*R):=by
      rw [show (2:ℝ)*R=((2*R:ℕ):ℝ) by norm_cast,Ď,𝔶 hzpos]
    _ ≤ _:=pow_le_pow_left₀ hzpos.le hz _
theorem Kj {ι:Type*} (i:ι) :
    jc {i} = {{i}}:=by
  classical
  ext S
  simp [jc,Finset.subset_singleton_iff]
  aesop
theorem Pq {ι:Type*} [DecidableEq ι] {i j:ι} (hij:i≠j) :
    jc {i,j} = {{i},{j},{i,j}}:=by
  classical
  ext S
  simp only [jc,𝓶,𝔲, 𝕇,Finset.mem_singleton]
  constructor
  · rintro ⟨hne,he⟩
    have h:S=∅ ∨ S={i} ∨ S={j} ∨ S={i,j}:=by
      have hp:=𝔲.mpr he
      simp [Finset.powerset_insert] at hp
      aesop
    exact h.resolve_left (hne)
  · rintro (rfl|rfl|rfl) <;> simp
theorem Oq {ι:Type*} (i:ι) (w:ι → ℂ) :
    oX {i} w = w i:=by
  simp [oX,Kj]
theorem RW {ι:Type*} [DecidableEq ι] {i j:ι} (hij:i≠j) (w:ι → ℂ) :
    oX {i,j} w = w i*w j/(w i+w j):=by
  rw [oX,Pq hij]
  have h1:({j}:Finset ι)≠{i,j}:=by simp [𝔷,hij]
  have h2:({i}:Finset ι)≠{j}:=by simp [hij]
  have h3:({i}:Finset ι)≠{i,j}:=by simp [𝔷,hij.symm]
  simp [h1,h2,h3,hij,div_eq_mul_inv]
  ring
@[simp] theorem uZ (y:ℕ) :
    c7 y = ∑ p∈𝓢 y,(1:ℝ)/p:=by
  simp only [c7,g8,one_div]
  exact Finset.sum_subtype_of_mem (fun p:ℕ=>(p:ℝ)⁻¹) (fun p hp=>(𝓻.mp hp).2)
theorem u6:Monotone dS:=by
  intro m n hmn
  unfold dS
  gcongr
  norm_num
theorem m5 (y:ℕ):0≤c7 y:=by
  unfold c7
  exact 𝒽 (fun _ _=>by positivity)
theorem Nr {x:ℝ} (hx:0≤x) (hx1:x≤1) :
    𝒤 x-1≤2*x:=by
  have h:=Real.norm_exp_sub_one_sub_id_le (x:=x) (by simpa only [𝒭,abs_of_nonneg hx] using hx1)
  rw [𝒭,𝒭,abs_of_nonneg hx] at h
  have hh:=(abs_le.mp h).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
noncomputable def jg (R:ℕ) (s:ℝ) (y:ℕ):ℝ := 𝒤 (4*R*c7 y)*
    (𝒤 (2*R)*6*R*𝒜 y*(y:ℝ)^(-s)*c7 y+
      2*(𝒤 (dS R/(y:ℝ))-1))
theorem Kk {ι:Type*} [Fintype ι] {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y R:ℕ} (hy:2≤y)
    (hA:∀ p:𝒠,(A p).card≤R) (hB:B.card≤R)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) {s:ℝ}
    (Ro:∑ i,‖z i‖ ≤ (y:ℝ)^(-s)) :
    ‖g5 δ A B z-g5 δ A B (fun _=>0)‖ ≤ jg R s y:=by
  apply (Nk hδ A B z hz hy hA hB hgen).trans
  unfold jg
  have hlog:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast (by omega:1≤y))
  have hr:=m5 y
  have hK:=u6 hB
  gcongr
end LargePrimeGaps
end OAI
end
section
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
theorem m6 (a:ℝ) {s:ℝ} (hs:0<s) :
    Tendsto (fun y:ℕ=>(𝒜 (y:ℝ))^a/(y:ℝ)^s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop a hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem Km (R:ℕ) {s:ℝ} (hs:0<s) :
    Tendsto (jg R s) atTop (𝓝 0):=by
  let c:ℝ:=𝒤 1
  let a:ℝ:=4*R*c
  let M:ℝ:=𝒤 a
  let K:ℝ:=dS R
  let E₁:ℕ → ℝ:=fun y=>(M*𝒤 (2*R)*6*R*c)*
    ((𝒜 (y:ℝ))^(a+2)/(y:ℝ)^s)
  let E₂:ℕ → ℝ:=fun y=>(4*M*K)*((𝒜 (y:ℝ))^a/(y:ℝ))
  have h₁:Tendsto E₁ atTop (𝓝 0):=by
    simpa only [mul_zero,E₁] using (m6 (a+2) hs).const_mul _
  have h₂:Tendsto E₂ atTop (𝓝 0):=by
    simpa only [mul_zero,𝓩,E₂] using
      (m6 a (s:=1) zero_lt_one).const_mul (4*M*K)
  have he:∀ᶠ y:ℕ in atTop,0≤jg R s y ∧
      jg R s y ≤ E₁ y+E₂ y:=by
    have ht:=𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [oW,ht.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max K 1)] with y hr hl hy
    change 1 ≤ 𝒜 (y:ℝ) at hl
    have hy0:(0:ℝ)<y:=lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hy)
    have hK0:0≤K:=kd R
    have hKy:K/(y:ℝ)≤1:=(div_le_one hy0).mpr ((le_max_left _ _).trans hy)
    have hp0:=m5 y
    have hr':c7 y ≤ c*(1+𝒜 (𝒜 y)):=by
      simpa only [uZ,c] using hr
    have hr'':c7 y ≤ c*𝒜 y:=by
      apply hr'.trans
      apply mul_le_mul_of_nonneg_left _ (𝓑 _).le
      linarith [𝕃 (show 0<𝒜 (y:ℝ) by linarith)]
    have hp:𝒤 (4*R*c7 y) ≤ M*(𝒜 (y:ℝ))^a:=by
      calc
        _ ≤ 𝒤 (4*R*(c*(1+𝒜 (𝒜 y)))):=by gcongr
        _ = _:=by
          rw [𝓾 (show 0<𝒜 (y:ℝ) by linarith)]
          dsimp only [M,a]
          rw [← 𝕒]
          congr 1
          ring
    have hex:𝒤 (K/(y:ℝ))-1 ≤ 2*(K/(y:ℝ)) :=
      Nr (by positivity) hKy
    have hnonneg:0≤𝒤 (K/(y:ℝ))-1:=sub_nonneg.mpr (𝔅 (by positivity))
    constructor
    · unfold jg
      exact mul_nonneg (𝓑 _).le (add_nonneg (by positivity) (mul_nonneg (by norm_num) hnonneg))
    · calc
        _ ≤ (M*(𝒜 (y:ℝ))^a)*
              (𝒤 (2*R)*6*R*𝒜 y*(y:ℝ)^(-s)*(c*𝒜 y)+4*K/(y:ℝ)):=by
            unfold jg
            apply mul_le_mul hp ?_ (add_nonneg (by positivity) (mul_nonneg (by norm_num) hnonneg))
              (by positivity)
            gcongr
            calc
              _ ≤ 2*(2*(K/(y:ℝ))):=mul_le_mul_of_nonneg_left hex (by norm_num)
              _ = _:=by ring
        _ = E₁ y+E₂ y:=by
          dsimp only [E₁,E₂]
          rw [𝔭 hy0.le,𝔇 (show 0<𝒜 (y:ℝ) by linarith),Real.rpow_two]
          ring
  apply squeeze_zero'
  · exact he.mono (fun _=>And.left)
  · exact he.mono (fun _=>And.right)
  · simpa only [add_zero] using h₁.add h₂
section Rz
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open LineDeriv
theorem Mt (G:SchwartzMap V ℂ) (m u:V) :
    je (∂_{m} G) u = -𝓚*(inner ℝ u m:ℂ)*je G u:=by
  have hg:(inner ℝ · m).HasTemperateGrowth:=by fun_prop
  simp only [je,SchwartzMap.fourierInv_lineDerivOp_eq,
    smul_apply,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,𝓅,
    xG,SchwartzMap.smulLeftCLM_apply hg,real_inner_smul_left,
    smul_eq_mul,𝕂]
  push_cast
  field_simp
theorem RA (G H:SchwartzMap V ℂ) (u:V) :
    je (G+H) u = je G u+je H u:=by
  simp only [je,FourierTransform.fourierInv_add,map_add,smul_add,add_apply]
theorem xO (c:ℂ) (G:SchwartzMap V ℂ) (u:V) :
    je (c • G) u = c*je G u:=by
  simp only [je,FourierTransform.fourierInv_smul,map_smul,smul_apply,𝕂,smul_eq_mul]
  ring
noncomputable def o9 (ℓ:V →L[ℝ] ℝ) (m:V) (G:SchwartzMap V ℂ) :
    SchwartzMap V ℂ:=(ℓ m:ℂ) • G + (-1:ℂ) • (∂_{m} G)
theorem Dm (ℓ:V →L[ℝ] ℝ) (m:V)
    (G:SchwartzMap V ℂ) (u:V) :
    je (o9 ℓ m G) u =
      ((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ))*je G u:=by
  rw [o9,RA,xO,
    xO,Mt]
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Nu (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (m v:V) :
    o9 ℓ m (qK ℓ F hF hFs) v = 𝒵 (ℓ v:ℂ)*(-fderiv ℝ F v m):=by
  have hlin:=𝔆.hasFDerivAt.comp v ℓ.hasFDerivAt
  have he:=hlin.cexp
  have hf:=he.mul ((hFs.differentiable (by simp)).differentiableAt.hasFDerivAt (x:=v))
  simp only [o9,add_apply,smul_apply,smul_eq_mul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv,BG]
  change (ℓ m:ℂ)*(𝒵 (ℓ v:ℂ)*F v) +
    -1*(fderiv ℝ (fun v=>𝒵 (ℓ v:ℂ)*F v) v m) = _
  have hd:=congrArg (fun A:V →L[ℝ] ℂ=>A m) hf.fderiv
  simp only [𝓅,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,smul_eq_mul] at hd
  change (fderiv ℝ (fun x=>𝒵 (ℓ x:ℂ)*F x) v) m = 𝒵 (ℓ v:ℂ)*fderiv ℝ F v m + F v*(𝒵 (ℓ v:ℂ)*(ℓ m:ℂ)) at hd
  rw [hd]
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pC (F:V → ℂ) (hFs:ContDiff ℝ ∞ F) (m:V) :
    ContDiff ℝ ∞ (fun v => -fderiv ℝ F v m):=by
  exact (hFs.fderiv_right (by simp)).clm_apply contDiff_const |>.neg
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Bc (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (m:V) :
    o9 ℓ m (qK ℓ F hF hFs) =
      qK ℓ (fun v => -fderiv ℝ F v m) (hF.fderiv_apply ℝ m |>.neg)
        (pC F hFs m):=by
  ext v
  exact Nu ℓ F hF hFs m v
theorem DZ (ℓ:V →L[ℝ] ℝ) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (m u:V) :
    bU ℓ (fun v => -fderiv ℝ F v m) (hF.fderiv_apply ℝ m |>.neg)
        (pC F hFs m) u =
      ((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ))*bU ℓ F hF hFs u:=by
  unfold bU
  rw [← Bc,Dm]
noncomputable def dL (ms:List V) (F:V → ℂ):V → ℂ :=
  ms.foldr (fun m H v => -fderiv ℝ H v m) F
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem k3 (ms:List V) (F:V → ℂ) (hF:HasCompactSupport F) :
    HasCompactSupport (dL ms F):=by
  induction ms with
  | nil=>exact hF
  | cons m ms ih=>exact (ih.fderiv_apply ℝ m).neg
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem lB (ms:List V) (F:V → ℂ) (hFs:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (dL ms F):=by
  induction ms with
  | nil=>exact hFs
  | cons m ms ih=>exact pC _ ih m
theorem qL (ℓ:V →L[ℝ] ℝ) (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (u:V) :
    bU ℓ (dL ms F) (k3 ms F hF)
        (lB ms F hFs) u =
      (ms.map (fun m=>((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ)))).prod *
        bU ℓ F hF hFs u:=by
  induction ms with
  | nil=>simp [dL]
  | cons m ms ih =>
    change bU ℓ (fun v => -fderiv ℝ (dL ms F) v m) _ _ u = _
    rw [DZ ℓ (dL ms F)
      (k3 ms F hF) (lB ms F hFs),ih]
    simp only [ħ,List.prod_cons,mul_assoc]
theorem oH (ℓ:V →L[ℝ] ℝ) (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:V) :
    (∫ u:V,bU ℓ F hF hFs u *
      (ms.map (fun m=>((ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ)))).prod * 𝒵 (-(ℓ v:ℂ)-𝓚*(inner ℝ u v:ℂ))) = dL ms F v:=by
  rw [← qv ℓ (dL ms F)
    (k3 ms F hF) (lB ms F hFs) v]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qL,mul_comm (bU ℓ F hF hFs u)]
end Rz
noncomputable def gJ {ι:Type*} (B:Finset (Finset ι)) (w:ι → ℂ):ℂ :=
  ∏ S∈B,(∑ i∈S,w i)^(-((-1:ℤ)^S.card))
noncomputable def kQ {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ):ℂ :=
  ∏ S∈B,((∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i))^((-1:ℤ)^S.card)
theorem Qz {ι α:Type*} [Fintype ι] (b:ι → α)
    (R:Finset α) (w:ι → ℂ) :
    gJ (cP b R) w =
      ∏ r∈R,oX (𝒝.filter fun i=>b i=r) w:=by
  classical
  unfold gJ cP oX
  rw [Finset.prod_biUnion]
  intro r _ s _ hrs
  exact p8 b hrs
theorem Lg {ι:Type*} (B:Finset (Finset ι))
    (w:ι → ℂ) {c:ℂ} (hc:c≠0) {t:ℕ}
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    gJ B (fun i=>c*w i) = c^t*gJ B w:=by
  classical
  unfold gJ
  simp_rw [← 𝒦,mul_zpow]
  rw [𝓒,M5 _ _ hc,𝔥,ht,
    neg_neg,zpow_natCast]
theorem Dp {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ)
    (hz:∀ S∈B,∑ i∈S,z i≠0) :
    lW B z=gJ B z*kQ B z:=by
  classical
  unfold lW gJ kQ
  rw [← 𝓒]
  apply 𝓄 rfl
  intro S hS
  rw [mul_zpow,← mul_assoc,← zpow_add₀ (hz S hS),neg_add_cancel,zpow_zero,one_mul]
theorem E0 {ι:Type*} [Fintype ι]
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (u:ι → ℝ)
    {U:ℝ} (hU:0≤U) (hu:∀ i,|u i|≤U) :
    ‖gJ B (fun i=>cV (u i))‖ ≤
      ((max (𝒣 ι) 1:ℕ)*(1+U):ℝ)^B.card:=by
  have hbase:(1:ℝ)≤(max (𝒣 ι) 1:ℕ)*(1+U):=by
    have h:(1:ℝ)≤(max (𝒣 ι) 1:ℕ):=by exact_mod_cast le_max_right _ _
    nlinarith
  rw [gJ,norm_prod]
  calc
    _ ≤ ∏ _S∈B,((max (𝒣 ι) 1:ℕ)*(1+U):ℝ):=by
      apply 𝓪 (fun _ _=>norm_nonneg _)
      intro S hS
      rcases neg_one_pow_eq_or ℤ S.card with h | h
      · rw [h,zpow_neg_one,norm_inv]
        exact (inv_le_one_of_one_le₀ (xg (hB S hS) u)).trans hbase
      · rw [h,neg_neg,zpow_one]
        apply (xB S u (fun i _=>hu i)).trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (𝕛 S).trans (le_max_left _ _)
    _ = _:=by simp
theorem Gt {ι:Type*} (B:Finset (Finset ι)) (z:ι → ℂ)
    {c ε:ℝ} (hc:0<c) (hε:0≤ε)
    (hz:∀ S∈B,
      ‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)-1‖≤c*ε ∧
      1/2≤‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)‖ ∧
      ‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)‖≤3/2) :
    ‖kQ B z-1‖ ≤ 2^B.card*(B.card*(2*c*ε)):=by
  apply O6 _ _ (by norm_num:(1:ℝ)≤2)
  · intro S hS
    rcases neg_one_pow_eq_or ℤ S.card with h | h
    · rw [h,zpow_one]
      linarith [(hz S hS).2.2]
    · rw [h,zpow_neg_one,norm_inv]
      exact (inv_le_comm₀ (by linarith [(hz S hS).2.1] :
        0<‖(∑ i∈S,z i)*riemannZeta (1+∑ i∈S,z i)‖) (by norm_num)).mpr
        (by simpa only [one_div] using (hz S hS).2.1)
  · intro S hS
    rcases neg_one_pow_eq_or ℤ S.card with h | h
    · rw [h,zpow_one]
      nlinarith [(hz S hS).1]
    · rw [h,zpow_neg_one]
      exact (Qv (hz S hS).2.1).trans (by nlinarith [(hz S hS).1])
theorem E3 :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] (B:Finset (Finset ι)),
      (∀ S∈B,S.Nonempty) → ∀ u:ι → ℝ,∀ {L U:ℝ},0<L → 0≤U →
      (∀ i,|u i|≤U) → (𝒣 ι:ℝ)*(1+U)/L<ε →
      ‖kQ B (fun i=>cV (u i)/(L:ℂ))-1‖ ≤
        2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))):=by
  obtain ⟨c,hc,ε,hε,SD⟩:=En
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ B hB u L U hL hU hu oA
  apply Gt B _ hc (by positivity)
  intro S hS
  have hsum:(∑ i∈S,cV (u i)/(L:ℂ)) =
      (∑ i∈S,cV (u i))/(L:ℂ):=(𝓊 _ _ _).symm
  have hnz:(∑ i∈S,cV (u i)/(L:ℂ))≠0:=by
    rw [hsum]
    exact div_ne_zero (s6 (hB S hS) u) (by exact_mod_cast hL.ne')
  have hn:‖∑ i∈S,cV (u i)/(L:ℂ)‖ ≤ (𝒣 ι:ℝ)*(1+U)/L:=by
    rw [hsum,norm_div,𝓃,𝒭,abs_of_pos hL]
    apply div_le_div_of_nonneg_right _ hL.le
    apply (xB S u (fun i _=>hu i)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast 𝕛 S) (by positivity)
  have hp:=SD _ hnz (hn.trans_lt oA)
  exact ⟨hp.1.trans (mul_le_mul_of_nonneg_left hn hc.le),hp.2⟩
theorem vN {ι:Type*}
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (u:ι → ℝ)
    {t:ℕ} (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) {L:ℝ} (hL:0<L) :
    (L:ℂ)^t*lW B (fun i=>cV (u i)/(L:ℂ)) =
      gJ B (fun i=>cV (u i))*
        kQ B (fun i=>cV (u i)/(L:ℂ)):=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hnz:∀ S∈B,∑ i∈S,cV (u i)/(L:ℂ)≠0:=by
    intro S hS
    rw [← 𝓊]
    exact div_ne_zero (s6 (hB S hS) u) hLc
  have hk:gJ B (fun i=>cV (u i)/(L:ℂ)) =
      (L:ℂ)⁻¹^t*gJ B (fun i=>cV (u i)):=by
    simpa only [div_eq_mul_inv,mul_comm] using
      Lg B (fun i=>cV (u i)) (inv_ne_zero hLc) ht
  rw [Dp _ _ hnz,hk,inv_pow,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero t hLc),one_mul]
noncomputable def e5 (R y:ℕ):ℝ := 𝒤 (4*R*c7 y+dS R/(y:ℝ))
theorem Ep {ι:Type*} {δ:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (z:ι → ℂ) (hz:∀ i,0≤(z i).re) {y R:ℕ} (hy:0<y)
    (hA:∀ p:𝒠,(A p).card≤R) (hB:B.card≤R)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B) :
    ‖g5 δ A B z‖ ≤ e5 R y:=by
  have hf:=n9 hδ A B z hz hy hgen
  have ht:=uY (hf.subtype (fun p=>p∉g8 y))
  have htail:=Dd hδ A B z hz hy hgen
  have hpref:‖∏ p∈g8 y,jG p δ (A p) B z‖ ≤ 𝒤 (4*R*c7 y):=by
    rw [norm_prod]
    calc
      _ ≤ ∏ p∈g8 y,𝒤 (4*R*(p:ℝ)⁻¹):=by
        apply 𝓪 (fun _ _=>norm_nonneg _)
        intro p _
        apply (Om p.property.two_le hδ (A p) B z hz).trans
        apply 𝓡.mpr
        have haR:((A p).card:ℝ)≤R:=by exact_mod_cast hA p
        have hbR:(B.card:ℝ)≤R:=by exact_mod_cast hB
        have hp0:0≤(p:ℝ)⁻¹:=by positivity
        nlinarith
      _ = _:=by rw [← 𝕑]; congr 1; simp [c7,𝒦]
  have hn:‖∏' p:{p:𝒠 // p∉g8 y},jG p.val δ (A p.val) B z‖ ≤ 𝒤 (dS R/(y:ℝ)):=by
    have hh:=norm_le_norm_sub_add (∏' p:{p:𝒠 // p∉g8 y},
      jG p.val δ (A p.val) B z) 1
    rw [norm_one] at hh
    have he:𝒤 (∑' p:{p:𝒠 // p∉g8 y},
      ‖jG p.val δ (A p.val) B z-1‖) ≤ 𝒤 (dS R/(y:ℝ)):=by
      apply 𝓡.mpr
      apply htail.trans
      exact div_le_div_of_nonneg_right (u6 hB) (by positivity)
    linarith
  unfold g5
  rw [zP (g8 y) hf,norm_mul]
  apply (mul_le_mul hpref hn (norm_nonneg _) (𝓑 _).le).trans_eq
  exact (𝕒 _ _).symm
theorem zU {ι:Type*} [Fintype ι] {δ R:ℕ} (hδ:δ≤1)
    (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι))
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (hB:∀ S∈B,S.Nonempty) {y:ℕ} (hy:0<y)
    (hgen:∀ p:𝒠,y<(p:ℕ) → A p=B)
    (u:ι → ℝ) {t:ℕ} (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ))
    {L:ℝ} (hL:0<L) :
    (L:ℂ)^t*(∑' d:cZ A,
      aZ δ d.val (fun i=>cV (u i)/(L:ℂ))) =
      g5 δ A B (fun i=>cV (u i)/(L:ℂ))*
      gJ B (fun i=>cV (u i))*
      kQ B (fun i=>cV (u i)/(L:ℂ)):=by
  have hz (i:ι):(cV (u i)/(L:ℂ)).re = 1/L:=by
    simp [cV,Ċ]
  have hn (i:ι):0≤(cV (u i)/(L:ℂ)).re:=by rw [hz]; positivity
  have hH:=jI
    (n9 hδ A B _ hn hy hgen)
  rw [Nm hδ A B _ (by positivity:0<1/L) hA hR
    (fun i=>(hz i).ge) hB hH.hasProd]
  have he:=vN B hB u ht hL
  change (L:ℂ)^t*(g5 δ A B _*_) = _
  calc
    _ = g5 δ A B _*((L:ℂ)^t*lW B _):=by ring
    _ = _:=by rw [he]; ring
theorem QC {H H₀ K N:ℂ} {E M Z:ℝ}
    (hE:‖H-H₀‖≤E) (hM:‖H₀‖≤M) (hZ:‖N-1‖≤Z) :
    ‖H*K*N-H₀*K‖ ≤ ‖K‖*(E*(1+Z)+M*Z):=by
  have he0:0≤E:=(norm_nonneg _).trans hE
  have hM0:0≤M:=(norm_nonneg _).trans hM
  have hN:‖N‖≤1+Z:=by
    have:=norm_le_norm_sub_add N 1
    rw [norm_one] at this
    linarith
  calc
    _ = ‖K*((H-H₀)*N+H₀*(N-1))‖:=by congr 1; ring
    _ ≤ ‖K‖*(‖H-H₀‖*‖N‖+‖H₀‖*‖N-1‖):=by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [norm_mul] using (norm_add_le ((H-H₀)*N) (H₀*(N-1)))) (norm_nonneg _)
    _ ≤ _:=by gcongr
theorem Dq :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] {δ R:ℕ},δ≤1 →
      ∀ (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ S∈B,S.Nonempty) → B.card≤R → ∀ {y:ℕ},2≤y →
      (∀ p:𝒠,y<(p:ℕ) → A p=B) →
      ∀ (u:ι → ℝ) {t:ℕ},(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s:ℝ},0<L → 0≤U → (∀ i,|u i|≤U) →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (∑ i,‖cV (u i)/(L:ℂ)‖)≤(y:ℝ)^(-s) →
      ‖(L:ℂ)^t*(∑' d:cZ A,
        aZ δ d.val (fun i=>cV (u i)/(L:ℂ))) -
        g5 δ A B (fun _=>0)*gJ B (fun i=>cV (u i))‖ ≤
      ‖gJ B (fun i=>cV (u i))‖*
        (jg R s y*(1+2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))))+
         e5 R y*(2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))))):=by
  obtain ⟨c,hc,ε,hε,SD⟩:=E3
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB Rb y hy hgen u t ht L U s hL hU hu oA Ro
  rw [zU hδ A B hA hR hB (by omega) hgen u ht hL]
  apply QC
  · exact Kk hδ A B _
      (fun i=>by simp [cV,Ċ]; positivity) hy hR Rb hgen Ro
  · exact Ep hδ A B _ (by simp) (by omega) hR Rb hgen
  · exact SD B hB u hL hU hu oA
noncomputable def eD {ι:Type*} (B:Finset (Finset ι))
    (u:EuclideanSpace ℝ ι):ℂ:=gJ B (fun i=>cV (u i))
theorem wB {ι:Type*} [Fintype ι]
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty):Continuous (eD B):=by
  unfold eD gJ
  apply continuous_finsetProd
  intro S hS
  apply Continuous.zpow₀
  · apply continuous_finsetSum
    intro i _
    unfold cV
    fun_prop
  · intro u
    exact Or.inl (s6 (hB S hS) (fun i=>u i))
theorem qU {ι:Type*} [Fintype ι]
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (u:EuclideanSpace ℝ ι) :
    ‖eD B u‖ ≤ ((max (𝒣 ι) 1:ℕ):ℝ)^B.card*
      2^(B.card-1)*(1+‖u‖^B.card):=by
  apply (E0 B hB (fun i=>u i) (norm_nonneg _)
    (fun i=>by simpa only [𝒭] using PiLp.norm_apply_le u i)).trans
  rw [mul_pow,mul_assoc]
  gcongr
  simpa only [one_pow] using add_pow_le (by norm_num:(0:ℝ)≤1) (norm_nonneg u) B.card
theorem tB {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k:ℕ) :
    Integrable (fun u=>‖Φ u‖*(1+‖u‖^k)):=by
  have hi:=Φ.integrable.norm.add (SchwartzMap.integrable_pow_mul volume Φ k)
  apply hi.congr
  filter_upwards [] with u
  dsimp; ring
end LargePrimeGaps
end OAI
end
section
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
theorem lJ {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) :
    Integrable (fun u=>Φ u*eD B u):=by
  have hm:=(tB Φ B.card).const_mul
    (((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1))
  apply hm.mono' ((Φ.continuous.mul (wB B hB)).aestronglyMeasurable)
  filter_upwards [] with u
  simp only [Pi.mul_apply]
  rw [norm_mul]
  calc
    _ ≤ ‖Φ u‖*(((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1)*(1+‖u‖^B.card)) :=
      mul_le_mul_of_nonneg_left (qU B hB u) (norm_nonneg _)
    _ = _:=by ring
noncomputable def dD {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B:Finset (Finset ι)):ℂ :=
  ∫ u,Φ u*eD B u
noncomputable def lK {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B:Finset (Finset ι)):ℝ :=
  ∫ u,‖Φ u*eD B u‖
theorem Lh {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty)
    (S:Set (EuclideanSpace ℝ ι)) (hS:MeasurableSet S)
    (f:EuclideanSpace ℝ ι → ℂ) (hf:IntegrableOn (fun u=>Φ u*f u) S)
    (H:ℂ) {E:ℝ} (hE:0≤E)
    (he:∀ u∈S,‖f u-H*eD B u‖≤‖eD B u‖*E) :
    ‖(∫ u in S,Φ u*f u)-H*(∫ u in S,Φ u*eD B u)‖ ≤
      lK Φ B*E:=by
  have hi:=lJ Φ B hB
  have hH:IntegrableOn (fun u=>Φ u*(H*eD B u)) S:=by
    simpa only [mul_left_comm] using (hi.const_mul H).integrableOn (s:=S)
  have Yb:H*(∫ u in S,Φ u*eD B u) =
      ∫ u in S,Φ u*(H*eD B u):=by
    rw [← integral_const_mul]
    congr 1; ext u; ring
  rw [Yb,← integral_sub hf hH]
  calc
    _ ≤ ∫ u in S,‖Φ u*f u-Φ u*(H*eD B u)‖:=norm_integral_le_integral_norm _
    _ ≤ ∫ u in S,‖Φ u*eD B u‖*E:=by
      apply integral_mono_ae (hf.sub hH).norm (hi.norm.mul_const E).integrableOn
      filter_upwards [ae_restrict_mem hS] with u hu
      simp only [Pi.sub_apply]
      rw [← mul_sub,norm_mul,norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left (he u hu) (norm_nonneg (Φ u))]
    _ ≤ ∫ u,‖Φ u*eD B u‖*E :=
      setIntegral_le_integral (hi.norm.mul_const E) (by filter_upwards [] with u; positivity)
    _ = lK Φ B*E:=by rw [integral_mul_const]; rfl
theorem nZ (R:ℕ) {s:ℝ} (hs:0<s) :
    Tendsto (fun y:ℕ=>e5 R y/(y:ℝ)^s) atTop (𝓝 0):=by
  let c:ℝ:=𝒤 1
  let a:ℝ:=4*R*c
  let M:ℝ:=𝒤 (a+dS R)
  have hlim:=(m6 a hs).const_mul M
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hlim)
  · filter_upwards [] with y
    unfold e5
    positivity
  · have ht:=𝒸.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [oW,
      ht.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1] with y hr hl hy
    change 1≤𝒜 (y:ℝ) at hl
    have hly:0<𝒜 (y:ℝ):=by linarith
    have hr':c7 y ≤ c*(1+𝒜 (𝒜 y)):=by
      simpa only [uZ,c] using hr
    have hK:dS R/(y:ℝ)≤dS R :=
      div_le_self (kd R) hy
    have hb:e5 R y ≤ M*(𝒜 (y:ℝ))^a:=by
      calc
        _ ≤ 𝒤 (4*R*(c*(1+𝒜 (𝒜 y)))+dS R):=by
          unfold e5
          gcongr
        _ = _:=by
          rw [𝓾 hly]
          dsimp only [M,a]
          rw [← 𝕒]
          congr 1
          ring
    calc
      _ ≤ (M*(𝒜 (y:ℝ))^a)/(y:ℝ)^s :=
        div_le_div_of_nonneg_right hb (𝔎 (by positivity) _)
      _ = M*((𝒜 (y:ℝ))^a/(y:ℝ)^s):=by ring
noncomputable def kq (R:ℕ) (c s:ℝ) (y:ℕ):ℝ :=
  jg R s y*(1+(2^R*(R*(2*c)))*(y:ℝ)^(-s))+
    e5 R y*(2^R*(R*(2*c)))*(y:ℝ)^(-s)
theorem Lj (R:ℕ) (c:ℝ) {s:ℝ} (hs:0<s) :
    Tendsto (kq R c s) atTop (𝓝 0):=by
  have hy:Tendsto (fun y:ℕ=>(y:ℝ)^(-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁:=(Km R hs).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add (hy.const_mul (2^R*(R*(2*c)))))
  have h₂:=(nZ R hs).mul_const (2^R*(R*(2*c)))
  have he:(fun y:ℕ=>e5 R y/(y:ℝ)^s*(2^R*(R*(2*c)))) =
      (fun y:ℕ=>e5 R y*(2^R*(R*(2*c)))*(y:ℝ)^(-s)):=by
    ext y
    rw [𝔭 (by positivity:(0:ℝ)≤y)]
    ring
  rw [he] at h₂
  unfold kq
  simpa only [zero_mul,mul_zero,add_zero,zero_add] using h₁.add h₂
theorem rV {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (k:ℕ) :
    Integrable (fun u=>‖u‖^k*‖Φ u*eD B u‖):=by
  have hi:=((SchwartzMap.integrable_pow_mul volume Φ k).add
    (SchwartzMap.integrable_pow_mul volume Φ (k+B.card))).const_mul
    (((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1))
  apply hi.mono' ((continuous_norm.pow k).mul
    ((Φ.continuous.mul (wB B hB)).norm)).aestronglyMeasurable
  filter_upwards [] with u
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity),norm_mul]
  calc
    _ ≤ ‖u‖^k*(‖Φ u‖*((((max (𝒣 ι) 1:ℕ):ℝ)^B.card*
      2^(B.card-1))*(1+‖u‖^B.card))):=by
      gcongr; exact qU B hB u
    _ = _:=by rw [pow_add]; ring
theorem Je {V:Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] (μ:Measure V) (f:V → ℂ)
    (hf:Integrable f μ) (k:ℕ) (hk:Integrable (fun u=>‖u‖^k*‖f u‖) μ)
    {U:ℝ} (hU:0<U) :
    ‖∫ u in {u | U<‖u‖},f u ∂μ‖ ≤ (∫ u,‖u‖^k*‖f u‖ ∂μ)/U^k:=by
  let S:Set V:={u | U<‖u‖}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const continuous_norm.measurable
  have hbound:∀ᵐ u ∂μ.restrict S,‖f u‖≤(U^k)⁻¹*(‖u‖^k*‖f u‖):=by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hp:U^k≤‖u‖^k:=pow_le_pow_left₀ hU.le hu.le k
    have hdiv:1≤(U^k)⁻¹*‖u‖^k:=by
      rw [← div_eq_inv_mul]
      exact (one_le_div (pow_pos hU k)).mpr hp
    calc
      _ ≤ ((U^k)⁻¹*‖u‖^k)*‖f u‖:=by nlinarith [norm_nonneg (f u)]
      _ = _:=by ring
  calc
    _ ≤ ∫ u in S,‖f u‖ ∂μ:=norm_integral_le_integral_norm _
    _ ≤ ∫ u in S,(U^k)⁻¹*(‖u‖^k*‖f u‖) ∂μ :=
      integral_mono_ae hf.integrableOn.norm ((hk.const_mul _).integrableOn) hbound
    _ ≤ ∫ u,(U^k)⁻¹*(‖u‖^k*‖f u‖) ∂μ :=
      setIntegral_le_integral (hk.const_mul _) (by filter_upwards [] with u; positivity)
    _ = _:=by rw [integral_const_mul]; ring
theorem Jg {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (k:ℕ)
    {U:ℝ} (hU:0<U) :
    ‖∫ u in {u | U<‖u‖},Φ u*eD B u‖ ≤
      (∫ u,‖u‖^k*‖Φ u*eD B u‖)/U^k :=
  Je volume _ (lJ Φ B hB) k
    (rV Φ B hB k) hU
theorem wC (R:ℕ) (s:ℝ) {y:ℕ} (hy:1≤y) :
    0≤jg R s y:=by
  have hl:0≤𝒜 (y:ℝ):=𝒬 (by exact_mod_cast hy)
  have hp:=m5 y
  have he:0≤𝒤 (dS R/(y:ℝ))-1 :=
    sub_nonneg.mpr (𝔅 (by
      exact div_nonneg (kd R) (by positivity)))
  unfold jg
  positivity
theorem Mv (R:ℕ) {c:ℝ} (hc:0≤c) (s:ℝ)
    {y:ℕ} (hy:1≤y):0≤kq R c s y:=by
  have he:=wC R s hy
  have hm:0≤e5 R y:=(𝓑 _).le
  unfold kq
  positivity
theorem Jh {ι:Type*} [Fintype ι] (u:ι → ℝ)
    {L U:ℝ} (hL:0<L) (hu:∀ i,|u i|≤U) :
    (∑ i,‖cV (u i)/(L:ℂ)‖) ≤ (𝒣 ι:ℝ)*(1+U)/L:=by
  calc
    _ ≤ ∑ _i:ι,(1+U)/L:=by
      apply 𝒨
      intro i _
      rw [norm_div,𝓃,𝒭,abs_of_pos hL]
      apply div_le_div_of_nonneg_right _ hL.le
      exact (M6 (u i)).trans (by linarith [hu i])
    _ = _:=by simp; ring
theorem tW :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] {δ R:ℕ},δ≤1 →
      ∀ (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ S∈B,S.Nonempty) → B.card≤R → ∀ {y:ℕ},2≤y →
      (∀ p:𝒠,y<(p:ℕ) → A p=B) →
      ∀ (u:ι → ℝ) {t:ℕ},(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s:ℝ},0<L → 0≤U → (∀ i,|u i|≤U) →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (𝒣 ι:ℝ)*(1+U)/L≤(y:ℝ)^(-s) →
      ‖(L:ℂ)^t*(∑' d:cZ A,
        aZ δ d.val (fun i=>cV (u i)/(L:ℂ))) -
        g5 δ A B (fun _=>0)*gJ B (fun i=>cV (u i))‖ ≤
      ‖gJ B (fun i=>cV (u i))‖*kq R c s y:=by
  obtain ⟨c,hc,ε,hε,SH⟩:=Dq
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB Rb y hy hgen u t ht L U s hL hU hu oA Ro
  apply (SH hδ A B hA hR hB Rb hy hgen u ht hL hU hu oA
    ((Jh u hL hu).trans Ro)).trans
  have hE:=wC R s (show 1≤y by omega)
  have hCB:(B.card:ℝ)≤R:=by exact_mod_cast Rb
  have h2:(2:ℝ)^B.card≤2^R:=pow_le_pow_right₀ (by norm_num) Rb
  have hζ:2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))) ≤
      (2^R*(R*(2*c)))*(y:ℝ)^(-s):=by
    calc
      _ ≤ 2^R*(R*(2*c*(y:ℝ)^(-s))):=by gcongr
      _ = _:=by ring
  unfold kq
  have hM:0≤e5 R y:=(𝓑 _).le
  have hmul:=mul_le_mul_of_nonneg_left hζ hM
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add_right hζ 1) hE
  · calc
      _ ≤ e5 R y*((2^R*(R*(2*c)))*(y:ℝ)^(-s)):=hmul
      _ = _:=by ring
theorem Bd {ι:Type*} [Fintype ι] {δ R:ℕ}
    (hδ:δ≤1) (A:ℕ → Finset (Finset ι)) {L:ℝ} (hL:0<L)
    (hA:∀ p:𝒠,∀ S∈A p,S.Nonempty)
    (hR:∀ p:𝒠,(A p).card≤R)
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Integrable (fun u=>Φ u * (∑' d:cZ A,
      aZ δ d.val (f6 L u))):=by
  exact Φ.integrable.mul_bdd
    (rE hδ A hL hA hR).aestronglyMeasurable
    (𝔡 (rF hδ A hL hA hR))
theorem Lk {V:Type*} [MeasurableSpace V]
    (μ:Measure V) (f g:V → ℂ) (hf:Integrable f μ) (hg:Integrable g μ)
    (S:Set V) (hS:MeasurableSet S) (H:ℂ) {E:ℝ}
    (he:‖(∫ u in S,f u ∂μ)-H*(∫ u in S,g u ∂μ)‖≤E) :
    ‖(∫ u,f u ∂μ)-H*(∫ u,g u ∂μ)‖ ≤
      E + ‖∫ u in Sᶜ,f u ∂μ‖ + ‖H‖*‖∫ u in Sᶜ,g u ∂μ‖:=by
  rw [← integral_add_compl hS hf,← integral_add_compl hS hg]
  calc
    _ = ‖((∫ u in S,f u ∂μ)-H*(∫ u in S,g u ∂μ)) +
      ((∫ u in Sᶜ,f u ∂μ)-H*(∫ u in Sᶜ,g u ∂μ))‖:=by congr 1; ring
    _ ≤ ‖(∫ u in S,f u ∂μ)-H*(∫ u in S,g u ∂μ)‖ +
      ‖(∫ u in Sᶜ,f u ∂μ)-H*(∫ u in Sᶜ,g u ∂μ)‖:=norm_add_le _ _
    _ ≤ E + (‖∫ u in Sᶜ,f u ∂μ‖ + ‖H‖*‖∫ u in Sᶜ,g u ∂μ‖):=by
      apply add_le_add he
      simpa only [norm_mul] using norm_sub_le (∫ u in Sᶜ,f u ∂μ)
        (H*(∫ u in Sᶜ,g u ∂μ))
    _ = _:=by ring
theorem wW :
    ∃ c>0,∃ ε>0,∀ {ι:Type*} [Fintype ι] {δ R:ℕ},δ≤1 →
      ∀ (A:ℕ → Finset (Finset ι)) (B:Finset (Finset ι)),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ S∈B,S.Nonempty) → B.card≤R → ∀ {y:ℕ},2≤y →
      (∀ p:𝒠,y<(p:ℕ) → A p=B) →
      ∀ (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) {t:ℕ},
      (∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s:ℝ},0<L → 0<U →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (𝒣 ι:ℝ)*(1+U)/L≤(y:ℝ)^(-s) → ∀ k₁ k₂:ℕ,
      ‖(L:ℂ)^t*(∫ u,Φ u*(∑' d:cZ A,
        aZ δ d.val (f6 L u))) -
        g5 δ A B (fun _=>0)*dD Φ B‖ ≤
      lK Φ B*kq R c s y +
      L^t*(𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/U^k₁)*
        (∫ u,‖u‖^k₁*‖Φ u‖) +
      e5 R y*(∫ u,‖u‖^k₂*‖Φ u*eD B u‖)/U^k₂:=by
  obtain ⟨c,hc,ε,hε,SH⟩:=tW
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB Rb y hy hgen Φ t ht L U s hL hU oA SZ k₁ k₂
  let T:=fun u:EuclideanSpace ℝ ι=>∑' d:cZ A,
    aZ δ d.val (f6 L u)
  let S:Set (EuclideanSpace ℝ ι):={u | ‖u‖≤U}
  have hS:MeasurableSet S:=measurableSet_le continuous_norm.measurable measurable_const
  have hSc:Sᶜ={u | U<‖u‖}:=by ext u; simp [S]
  have hT:Integrable (fun u=>Φ u*T u):=Bd hδ A hL hA hR Φ
  have hcT:Integrable (fun u=>Φ u*((L:ℂ)^t*T u)):=by
    simpa only [mul_left_comm] using hT.const_mul ((L:ℂ)^t)
  have hK:=lJ Φ B hB
  have hpoint:∀ u∈S,‖(L:ℂ)^t*T u-g5 δ A B (fun _=>0)*
      eD B u‖≤‖eD B u‖*kq R c s y:=by
    intro u hu
    have hui:∀ i,|u i|≤U:=by
      intro i
      have hh:|u i|≤‖u‖:=by simpa only [𝒭] using PiLp.norm_apply_le u i
      exact hh.trans hu
    exact SH hδ A B hA hR hB Rb hy hgen (fun i=>u i) ht hL hU.le hui oA SZ
  have he:=Lh Φ B hB S hS (fun u=>(L:ℂ)^t*T u)
    hcT.integrableOn (g5 δ A B (fun _=>0))
    (Mv R hc.le s (y:=y) (by omega)) hpoint
  have hall:=Lk volume (fun u=>Φ u*((L:ℂ)^t*T u))
    (fun u=>Φ u*eD B u) hcT hK S hS
    (g5 δ A B (fun _=>0)) he
  have hid:∀ D:Set (EuclideanSpace ℝ ι),
      (∫ u in D,Φ u*((L:ℂ)^t*T u)) = (L:ℂ)^t*∫ u in D,Φ u*T u:=by
    intro D
    rw [← integral_const_mul]
    congr 1; ext u; ring
  have Ws:(∫ u,Φ u*((L:ℂ)^t*T u))=(L:ℂ)^t*∫ u,Φ u*T u:=by
    rw [← integral_const_mul]
    congr 1; ext u; ring
  rw [Ws,hid,hSc] at hall
  apply hall.trans
  rw [norm_mul,norm_pow,𝓃,𝒭,abs_of_pos hL]
  apply add_le_add
  · apply add_le_add_right
    have hb:=Jb hδ A hL hU hA hR Φ k₁
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (pow_nonneg hL.le t)
  · have hH:=Ep hδ A B (fun _=>(0:ℂ)) (by intro i; simp)
      (y:=y) (by omega) hR Rb hgen
    have hb:=Jg Φ B hB k₂ hU
    calc
      _ ≤ e5 R y*((∫ u,‖u‖^k₂*‖Φ u*eD B u‖)/U^k₂) :=
        mul_le_mul hH hb (norm_nonneg _) (𝓑 _).le
      _ = _:=by ring
noncomputable def gX (b:ℕ) (L:ℝ):ℕ:=⌊L^b⌋₊
noncomputable def jD (b:ℕ):ℝ:=(4*(b:ℝ))⁻¹
theorem xP {b:ℕ} (hb:0<b):0<jD b:=by
  unfold jD
  positivity
theorem rG {b:ℕ} (hb:0<b) :
    Tendsto (gX b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop (by omega:b≠0))
theorem Ot (C:ℝ) {L:ℝ} (hL:0<L) :
    C*(1+𝓓 L)/L = C*(L^(-1:ℝ)+L^(-(1/2):ℝ)):=by
  have hp:L^(1/2:ℝ)/L = L^(-(1/2):ℝ):=by
    calc
      _ = L^(1/2:ℝ)/L^(1:ℝ):=by rw [𝓩]
      _ = L^((1/2:ℝ)-1):=(𝕉 hL _ _).symm
      _ = _:=by norm_num
  rw [Ć,Real.rpow_neg_one,← hp]
  ring
theorem Nv (C:ℝ) :
    Tendsto (fun L:ℝ=>C*(1+𝓓 L)/L) atTop (𝓝 0):=by
  have h₁:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1)
  have h₂:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/2)
  have hh:=(h₁.add h₂).const_mul C
  simp only [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (Ot C hL).symm
theorem Nw (C:ℝ) {L:ℝ} (hL:0<L) :
    (C*(1+𝓓 L)/L)/(L^(-(1/4):ℝ)) =
      C*(L^(-(3/4):ℝ)+L^(-(1/4):ℝ)):=by
  rw [Ot C hL,mul_div_assoc,add_div,← 𝕉 hL,← 𝕉 hL]
  norm_num
theorem Cd (C:ℝ) :
    ∀ᶠ L:ℝ in atTop,C*(1+𝓓 L)/L≤L^(-(1/4):ℝ):=by
  have h₁:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<3/4)
  have h₂:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/4)
  have hh:=(h₁.add h₂).const_mul C
  simp only [add_zero,mul_zero] at hh
  filter_upwards [hh.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with L h hL
  apply (div_le_one (𝕚 hL _)).mp
  rw [Nw C hL]
  exact h.le
theorem Ny {b:ℕ} (hb:0<b) {L:ℝ} (hL:1≤L) :
    L^(-(1/4):ℝ) ≤ (gX b L:ℝ)^(-jD b):=by
  have hLb:1≤L^b:=one_le_pow₀ hL
  have hy:0<(gX b L:ℝ):=by
    have:1≤gX b L:=(Nat.one_le_floor_iff _).mpr hLb
    exact_mod_cast (show 0<gX b L by omega)
  have hyle:(gX b L:ℝ)≤L^b:=𝔨 (by positivity)
  have hb0:(b:ℝ)≠0:=by exact_mod_cast hb.ne'
  have hexp:(b:ℝ)*(-jD b)=-(1/4:ℝ):=by
    unfold jD
    field_simp
  calc
    _ = L^((b:ℝ)*(-jD b)):=by rw [hexp]
    _ = (L^b)^(-jD b):=by
      rw [Real.rpow_mul (by linarith),𝔧]
    _ ≤ _:=𝖂 hy hyle (by
      have:=xP hb; linarith)
theorem D4 {b:ℕ} (hb:0<b) (C:ℝ) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,0<L ∧ 2≤gX b L ∧
      C*(1+𝓓 L)/L<ε ∧
      C*(1+𝓓 L)/L≤(gX b L:ℝ)^(-jD b):=by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (rG hb).eventually (eventually_ge_atTop 2),
    (Nv C).eventually_lt_const hε,
    Cd C] with L hL hy Yc hbound
  exact ⟨by linarith,hy,Yc,hbound.trans (Ny hb hL)⟩
theorem E4 (a:ℕ → ℝ)
    (ha:Tendsto (fun y:ℕ=>a y/(y:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ y:ℕ in atTop,a y≤y:=by
  filter_upwards [ha.eventually_lt_const zero_lt_one,eventually_ge_atTop 1] with y h hy
  exact ((div_le_one (by exact_mod_cast hy:0<(y:ℝ))).mp h.le)
theorem wD (a:ℕ → ℝ)
    (ha:Tendsto (fun y:ℕ=>a y/(y:ℝ)) atTop (𝓝 0))
    {b:ℕ} (hb:0<b) :
    ∀ᶠ L:ℝ in atTop,a (gX b L)≤L^b:=by
  filter_upwards [(rG hb).eventually (E4 a ha),
    eventually_ge_atTop (0:ℝ)] with L h hL
  exact h.trans (𝔨 (pow_nonneg hL b))
theorem Qk {L:ℝ} (hL:0≤L) (n:ℕ) :
    (𝓓 L)^(2*n) = L^n:=by rw [pow_mul,𝕲 hL]
theorem Nz {L Z I:ℝ} (hL:0<L) (hI:0≤I) (R t:ℕ)
    (hZ:Z≤((3/2:ℝ)*L)^(2*R)) :
    L^t*(Z/(𝓓 L)^(2*(2*R+t+1)))*I≤((3/2:ℝ)^(2*R)*I)/L:=by
  rw [Qk hL.le]
  calc
    _ ≤ L^t*((((3/2:ℝ)*L)^(2*R))/L^(2*R+t+1))*I:=by gcongr
    _ = _:=by rw [mul_pow,pow_add,pow_add,pow_one]; field_simp
theorem NA {L Z I:ℝ} (hL:0<L) (hI:0≤I) (b:ℕ)
    (hZ:Z≤L^b) :
    Z*I/(𝓓 L)^(2*(b+1))≤I/L:=by
  rw [Qk hL.le]
  calc
    _ ≤ L^b*I/L^(b+1):=by gcongr
    _ = _:=by rw [pow_succ]; field_simp
theorem mo {ι:Type*} [Fintype ι]
    (Φ:SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B:Finset (Finset ι))
    (hB:∀ S∈B,S.Nonempty) (R t b:ℕ) (Rb:B.card≤R) (hb:0<b)
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℝ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L:ℝ in atTop,∀ δ:ℕ,δ≤1 → ∀ A:ℕ → Finset (Finset ι),
      (∀ p:𝒠,∀ S∈A p,S.Nonempty) →
      (∀ p:𝒠,(A p).card≤R) →
      (∀ p:𝒠,gX b L<(p:ℕ) → A p=B) →
      ‖(L:ℂ)^t*(∫ u,Φ u*(∑' d:cZ A,
        aZ δ d.val (f6 L u))) -
        g5 δ A B (fun _=>0)*dD Φ B‖ ≤ E L:=by
  obtain ⟨c,hc,ε,hε,Vg⟩:=wW
  obtain ⟨L₀,hL₀,hz⟩:=A9
  let I₁:ℝ:=(3/2:ℝ)^(2*R)*(∫ u,‖u‖^(2*(2*R+t+1))*‖Φ u‖)
  let I₂:ℝ:=∫ u,‖u‖^(2*(b+1))*‖Φ u*eD B u‖
  let E:ℝ → ℝ:=fun L=>lK Φ B*
    kq R c (jD b) (gX b L) + I₁/L + I₂/L
  refine ⟨E,?_,?_⟩
  · have SH:=((Lj R c (xP hb)).comp
      (rG hb)).const_mul (lK Φ B)
    have h₁:Tendsto (fun L:ℝ=>I₁/L) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
    have h₂:Tendsto (fun L:ℝ=>I₂/L) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero,add_zero,𝒷,E] using (SH.add h₁).add h₂
  · have hM:Tendsto (fun y:ℕ=>e5 R y/(y:ℝ)) atTop (𝓝 0):=by
      simpa only [𝓩] using nZ R zero_lt_one
    filter_upwards [D4 hb (𝒣 ι:ℝ) hε,
      wD (e5 R) hM hb,
      eventually_ge_atTop L₀] with L TQ SI Xx
    intro δ hδ A hA hR hgen
    obtain ⟨hL,hy,oA,SZ⟩:=TQ
    have hbound:=Vg hδ A B hA hR hB Rb hy hgen Φ ht hL
      (Real.sqrt_pos.mpr hL) oA SZ (2*(2*R+t+1)) (2*(b+1))
    apply hbound.trans
    apply add_le_add
    · apply add_le_add_right
      exact Nz hL (integral_nonneg (fun _=>by positivity)) R t (hz L Xx R)
    · exact NA hL (integral_nonneg (fun _=>by positivity)) b SI
end LargePrimeGaps
end OAI
end
section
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
section S5
open scoped FourierTransform SchwartzMap ContDiff
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def cO (ℓ:V →L[ℝ] ℝ) (m u:V):ℂ :=
  (ℓ m:ℂ)+𝓚*(inner ℝ u m:ℂ)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem Er (ℓ:V →L[ℝ] ℝ) (m u:V) :
    (cO ℓ m u).re = ℓ m:=by simp [cO]
noncomputable def jt {α:Type*} [Fintype α] (m:α → V) (y:α → ℝ):V :=
  ∑ i,y i • m i
noncomputable def c9 (α:Type*) [Fintype α]:Measure (α → ℝ) :=
  Measure.pi (fun _:α=>volume.restrict (Ioi 0))
instance {α:Type*} [Fintype α]:SigmaFinite (c9 α):=by
  unfold c9
  infer_instance
theorem jh (α:Type*) [Fintype α] :
    c9 α = volume.restrict (Set.pi univ (fun _:α=>Ioi (0:ℝ))):=by
  rw [volume_pi,Measure.restrict_pi_pi]
  rfl
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ND {α:Type*} [Fintype α] (ℓ:V →L[ℝ] ℝ)
    (m:α → V) (u:V) (y:α → ℝ) :
    (∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))) = 𝒵 (-(ℓ (jt m y):ℂ)-𝓚*(inner ℝ u (jt m y):ℂ)):=by
  rw [← 𝕏]
  congr 1
  simp only [jt,map_sum,map_smul,smul_eq_mul,inner_sum,inner_smul_right, 𝓉,𝒾]
  rw [← 𝔥,𝒦,← 𝓈]
  apply 𝒡 rfl
  intro i _
  unfold cO
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Lm {α:Type*} [Fintype α] (ℓ:V →L[ℝ] ℝ)
    (m:α → V) (u:V) (y:α → ℝ) :
    ‖∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))‖ =
      ∏ i,𝒤 (-ℓ (m i) * y i):=by
  rw [norm_prod]
  apply 𝓄 rfl
  intro i _
  simp [𝔋,cO]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem E5 {α:Type*} [Fintype α]
    (ℓ:V →L[ℝ] ℝ) (m:α → V) (hm:∀ i,0<ℓ (m i)) (u:V) :
    (∫ y,∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))
      ∂c9 α) = ∏ i,(cO ℓ (m i) u)⁻¹:=by
  rw [c9,integral_fintype_prod_eq_prod
    (fun i (y:ℝ)=>𝒵 (-cO ℓ (m i) u * (y:ℂ)))]
  apply 𝓄 rfl
  intro i _
  simpa using integral_exp_mul_complex_Ioi (a:=-cO ℓ (m i) u)
    (by simp [hm i]) 0
theorem wX {α:Type*} [Fintype α]
    (Ψ:SchwartzMap V ℂ) (ℓ:V →L[ℝ] ℝ) (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    Integrable (fun z:V × (α → ℝ)=>Ψ z.1 *
      ∏ i,𝒵 (-cO ℓ (m i) z.1 * (z.2 i:ℂ)))
      (volume.prod (c9 α)):=by
  have he:Integrable (fun y:α → ℝ=>∏ i,𝒤 (-ℓ (m i)*y i))
      (c9 α):=by
    exact Integrable.fintype_prod (f:=fun i y=>𝒤 (-ℓ (m i)*y))
      (μ:=fun _=>volume.restrict (Ioi 0))
      (fun i=>integrableOn_exp_mul_Ioi (by linarith [hm i]) 0)
  have hb:=(Ψ.integrable (μ:=volume)).norm.mul_prod he
  apply hb.mono'
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul (Ψ.continuous.comp continuous_fst)
    apply continuous_finsetProd
    intro i _
    unfold cO
    fun_prop
  · filter_upwards [] with z
    rw [norm_mul,Lm]
theorem wI {α:Type*} [Fintype α]
    (Ψ:SchwartzMap V ℂ) (ℓ:V →L[ℝ] ℝ) (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    (∫ u:V,Ψ u*(∏ i,(cO ℓ (m i) u)⁻¹)) =
      ∫ y,(∫ u:V,Ψ u * 𝒵 (-(ℓ (jt m y):ℂ)-𝓚*(inner ℝ u (jt m y):ℂ)))
        ∂c9 α:=by
  calc
    _ = ∫ u:V,∫ y,Ψ u*(∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ)))
        ∂c9 α:=by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [integral_const_mul,E5 ℓ m hm]
    _ = ∫ y,(∫ u:V,Ψ u*(∏ i,𝒵 (-cO ℓ (m i) u * (y i:ℂ))))
        ∂c9 α :=
      integral_integral_swap (wX Ψ ℓ m hm)
    _ = _:=by simp only [ND]
theorem D5 {α:Type*} [Fintype α]
    (ℓ:V →L[ℝ] ℝ) (F:V → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    (∫ u:V,bU ℓ F hF hFs u*(∏ i,(cO ℓ (m i) u)⁻¹)) =
      ∫ y,F (jt m y) ∂c9 α:=by
  rw [wI _ ℓ m hm]
  simp only [qv]
theorem pD {α:Type*} [Fintype α]
    (ℓ:V →L[ℝ] ℝ) (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (m:α → V) (hm:∀ i,0<ℓ (m i)) :
    (∫ u:V,bU ℓ F hF hFs u *
      (ms.map (fun m=>cO ℓ m u)).prod *
      (∏ i,(cO ℓ (m i) u)⁻¹)) =
      ∫ y,dL ms F (jt m y) ∂c9 α:=by
  rw [← D5 ℓ (dL ms F)
    (k3 ms F hF) (lB ms F hFs) m hm]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qL ℓ ms F hF hFs u]
  simp only [cO,mul_comm (bU ℓ F hF hFs u)]
end S5
theorem Mw {ι:Type*} (S:Finset ι) (hS:S.card≤2) (w:ι → ℂ) :
    oX S w = (∏ i∈S,w i)*if S.card=2 then (∑ i∈S,w i)⁻¹ else 1:=by
  classical
  have hc:S.card=0 ∨ S.card=1 ∨ S.card=2:=by omega
  rcases hc with hc|hc|hc
  · have hs:S=∅:=Finset.card_eq_zero.mp hc
    subst S
    simp [oX,jc]
  · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp hc
    simp [Oq]
  · obtain ⟨i,j,hij,rfl⟩:=Finset.card_eq_two.mp hc
    simp [RW hij,hij,div_eq_mul_inv]
theorem u7 {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2) (w:ι → ℂ) :
    gJ (cP b R) w =
      (∏ i,w i)*(∏ r∈R.filter (fun r=>(𝒝.filter fun i=>b i=r).card=2),
        (∑ i∈𝒝.filter (fun i=>b i=r),w i)⁻¹):=by
  classical
  rw [Qz]
  calc
    _ = ∏ r∈R,(∏ i∈𝒝.filter (fun i=>b i=r),w i)*
        (if (𝒝.filter (fun i=>b i=r)).card=2 then
          (∑ i∈𝒝.filter (fun i=>b i=r),w i)⁻¹ else 1):=by
      apply 𝓄 rfl
      intro r hr
      exact Mw _ (hcard r hr) w
    _ = _:=by
      rw [𝓒,Finset.prod_fiberwise_of_maps_to (fun i _=>hR i)]
      congr 1
      exact (𝕞 ..).symm
section Ou
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def e9 (ι:Type*) [Fintype ι] :
    List (EuclideanSpace ℝ ι):=by
  classical
  exact 𝒝.toList.map (fun i=>EuclideanSpace.single i (1:ℝ))
noncomputable def j3 {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α):Finset α:=by
  classical
  exact R.filter (fun r=>(𝒝.filter (fun i=>b i=r)).card=2)
noncomputable def ow {ι α:Type*} [Fintype ι]
    (b:ι → α) (r:α):EuclideanSpace ℝ ι:=by
  classical
  exact ∑ i∈𝒝.filter (fun i=>b i=r),EuclideanSpace.single i (1:ℝ)
@[simp] theorem Gv {ι:Type*} [Fintype ι]
    (i:ι) (u:EuclideanSpace ℝ ι) :
    cO (aR ι) (EuclideanSpace.single i (1:ℝ)) u =
      cV (u i):=by
  classical
  simp [cO,cV,oq,EuclideanSpace.inner_single_right]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Pv {α:Type*} (ℓ:V →L[ℝ] ℝ) (S:Finset α)
    (m:α → V) (u:V) :
    cO ℓ (∑ i∈S,m i) u = ∑ i∈S,cO ℓ (m i) u:=by
  simp [cO,map_sum,inner_sum,𝓉,𝒦,𝒻]
@[simp] theorem u9 {ι α:Type*} [Fintype ι]
    (b:ι → α) (r:α) (u:EuclideanSpace ℝ ι) :
    cO (aR ι) (ow b r) u =
      ∑ i∈𝒝.filter (fun i=>b i=r),cV (u i):=by
  classical
  simp [ow,Pv]
@[simp] theorem lD {ι:Type*} [Fintype ι]
    (u:EuclideanSpace ℝ ι) :
    ((e9 ι).map (fun m=>cO (aR ι) m u)).prod =
      ∏ i,cV (u i):=by
  classical
  simp [e9,𝖐,𝒷]
theorem RD {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (r:j3 b R) :
    0 < aR ι (ow b r.val):=by
  classical
  have hr:(𝒝.filter (fun i=>b i=r.val)).card=2 :=
    (𝒞.mp r.property).2
  have h:=congrArg Ī (u9 b r.val (0:EuclideanSpace ℝ ι))
  simp only [Er,𝔝,Qj,𝓂] at h
  rw [h,hr]
  norm_num
theorem Jj {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2)
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dD (bU (aR ι) F hF hFs) (cP b R) =
      ∫ y,dL (e9 ι) F
        (jt (fun r:j3 b R=>ow b r.val) y)
          ∂c9 (j3 b R):=by
  classical
  rw [← pD (aR ι) (e9 ι)
    F hF hFs (fun r:j3 b R=>ow b r.val) (RD b R)]
  unfold dD
  apply integral_congr_ae
  filter_upwards [] with u
  rw [eD,u7 b R hR hcard,lD]
  simp only [u9]
  have hp:=𝔬 (s:=j3 b R)
    (f:=fun r:α=>(∑ i∈𝒝.filter (fun i=>b i=r),cV (u i))⁻¹)
  rw [hp,mul_assoc]
  rfl
end Ou
theorem Dr {ι:Type*} [Fintype ι] (b:ι → ℤ) :
    ∀ S∈dM b,S.Nonempty:=by
  intro S hS
  exact ((n8 b (𝒝.image b) S).mp hS).1
theorem NR {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) :
    ∀ S∈gP b p,S.Nonempty:=by
  intro S hS
  exact ((n8 _ _ S).mp hS).1
theorem E9 {ι:Type*} [Fintype ι] (b:ι → ℤ) (p:ℕ) (a:ℤ) :
    ∀ S∈d6 b p a,S.Nonempty:=by
  intro S hS
  exact ((m8 b p a S).mp hS).1
theorem Pw {ι:Type*} [Fintype ι] (b:ι → ℤ) :
    (∑ S∈dM b,(-1:ℤ)^S.card) = -((𝒝.image b).card:ℤ):=by
  apply oc
  intro r hr
  obtain ⟨i,_,hi⟩:=𝒱.mp hr
  exact ⟨i,hi⟩
theorem qX {ι:Type*} [Fintype ι]
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (t β:ℕ) (hβ:0<β)
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℝ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L:ℝ in atTop,∀ b:ι → ℤ,dM b=B → ∀ D:ℕ,
      (∀ i,(b i).natAbs≤D) → 2*D≤gX β L →
      ‖(L:ℂ)^t*lG 0 (gP b) L F -
        (g9 (𝒝.image b):ℂ)*
          dD (bU (aR ι) F hF hFs) B‖ ≤ E L:=by
  obtain ⟨E,hE,hbound⟩:=mo
    (bU (aR ι) F hF hFs) B hB
    (2^𝒣 ι) t β (oL B) hβ ht
  refine ⟨E,hE,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hbound hL
  intro b hb D hD hDL
  have hA:=fun p:𝒠=>NR b p
  have hR:=fun p:𝒠=>oL (gP b p)
  have hgen:∀ p:𝒠,gX β L<(p:ℕ) → gP b p=B:=by
    intro p hp
    exact (Dh b hD (hDL.trans_lt hp)).trans hb
  have h:=hbound 0 (by omega) (gP b) hA hR hgen
  rw [← r9 (by omega) (gP b) hL hA hR F hF hFs] at h
  rw [← hb,J4] at h
  simpa only [hb] using h
theorem rW {ι:Type*} [Fintype ι]
    (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F)
    (B:Finset (Finset ι)) (hB:∀ S∈B,S.Nonempty) (t β:ℕ) (hβ:0<β)
    (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℝ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L:ℝ in atTop,∀ b:ι → ℤ,dM b=B → ∀ a:ℤ,
      (∀ i,b i≠a) → ∀ D:ℕ,(∀ i,(b i).natAbs≤D) → a.natAbs≤D →
      2*D≤gX β L →
      ‖(L:ℂ)^t*lG 1 (fun p=>d6 b p a) L F -
        (g9 (insert a (𝒝.image b)):ℂ)*
          dD (bU (aR ι) F hF hFs) B‖ ≤ E L:=by
  obtain ⟨E,hE,hbound⟩:=mo
    (bU (aR ι) F hF hFs) B hB
    (2^𝒣 ι) t β (oL B) hβ ht
  refine ⟨E,hE,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hbound hL
  intro b hb a ha D hD UO hDL
  have hA:=fun p:𝒠=>E9 b p a
  have hR:=fun p:𝒠=>oL (d6 b p a)
  have hgen:∀ p:𝒠,gX β L<(p:ℕ) → d6 b p a=B:=by
    intro p hp
    exact (v9 b a ha hD UO (hDL.trans_lt hp)).trans hb
  have h:=hbound 1 (by omega) (fun p=>d6 b p a) hA hR hgen
  rw [← r9 (by omega) (fun p=>d6 b p a)
    hL hA hR F hF hFs] at h
  rw [← hb,Mr b a ha] at h
  simpa only [hb] using h
theorem wY {n:ℕ}
    (F:(Fin (n+1) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M)
    (B:Finset (Finset (Fin (n+1)))) (hB:∀ S∈B,S.Nonempty)
    (t β:ℕ) (hβ:0<β) (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ X:ℕ in atTop,∀ b:Fin (n+1) → ℕ,
      dM (fun i=>(b i:ℤ))=B → ∀ D:ℕ,
      (∀ i,b i≤D) → 2*D≤gX β (𝒜 X) →
      ‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b):ℂ) -
        (g9 (𝒝.image fun i=>(b i:ℤ)):ℂ)*
          dD (bU (aR (Fin (n+1)))
            (fun v=>(F v.ofLp:ℂ)) hF hFs) B‖ ≤ E X:=by
  obtain ⟨E,hE,S6⟩:=qX
    (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)) hF hFs B hB t β hβ ht
  let err:ℝ → ℝ:=fun L=>(2*M*(1+rho)^n)*L^(n+t)*𝒤 (-(1-rho)*L)
  have herr:Tendsto err atTop (𝓝 0):=by
    have h:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (n+t:ℕ) (1-rho) (by linarith)).const_mul (2*M*(1+rho)^n)
    simpa only [𝔧,mul_zero,mul_assoc,err] using h
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  refine ⟨fun X=>err (𝒜 X)+E (𝒜 X),?_,?_⟩
  · simpa only [𝒷,add_zero] using (herr.comp hlog).add (hE.comp hlog)
  filter_upwards [hlog.eventually S6,eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with X Wt hX hL
  intro b hb D hD hDL
  have hb':∀ i,((b i:ℤ)).natAbs≤D:=by simpa only [𝔄] using hD
  have hden:=Wt (fun i=>(b i:ℤ)) hb D hb' hDL
  rw [vI hX cD b] at hden
  have hcomp:‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b):ℂ)-
      (𝒜 X:ℂ)^t*(kT X F rho b:ℂ)‖ ≤ err (𝒜 X):=by
    rw [← mul_sub,← 𝔵,norm_mul,norm_pow,𝓃, 𝓃,𝒭,𝒭,abs_of_nonneg (by linarith:0≤𝒜 X)]
    have hh:=mul_le_mul_of_nonneg_left
      (vE hX hL i7 cD hM hbound b)
      (pow_nonneg (by linarith:0≤𝒜 X) t)
    convert hh using 1
    all_goals first | rfl | (simp only [err,pow_add]; ring)
  apply le_trans ?_ (add_le_add hcomp hden)
  simpa only [dist_eq_norm] using (dist_triangle
    ((𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b):ℂ))
    ((𝒜 X:ℂ)^t*(kT X F rho b:ℂ)) _)
theorem zV (k6:dQ) {n:ℕ}
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M)
    (B:Finset (Finset (Fin n))) (hB:∀ S∈B,S.Nonempty)
    (t β:ℕ) (hβ:0<β) (ht:(∑ S∈B,(-1:ℤ)^S.card) = -(t:ℤ))
    (H:ℕ → ℕ) {D₀ B₀:ℝ} (hD₀:0<D₀)
    (hH:∀ᶠ X:ℕ in atTop,(H X:ℝ)≤D₀*(𝒜 (X:ℝ))^B₀) :
    ∃ E:ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ X:ℕ in atTop,∀ b:Fin n → ℕ,
      dM (fun i=>(b i:ℤ))=B → ∀ a:ℕ,a≤H X →
      (∀ i,b i≠a) → ∀ D:ℕ,(∀ i,b i≤D) → a≤D →
      2*D≤gX β (𝒜 X) →
      ‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b*theta (m+a)):ℂ) -
        (g9 (insert (a:ℤ) (𝒝.image fun i=>(b i:ℤ))):ℂ)*
          dD (bU (aR (Fin n))
            (fun v=>(F v.ofLp:ℂ)) hF hFs) B‖ ≤ E X:=by
  obtain ⟨E,hE,S6⟩:=rW
    (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)) hF hFs B hB t β hβ ht
  let err:ℕ → ℝ:=fun X=>M*(kV (2^n) X (H X) (jf rho X)/X)*
    (𝒜 (X:ℝ))^t
  have herr:Tendsto err atTop (𝓝 0):=by
    have h:=(IL k6 (2^n) H i7 jZ hD₀ hH t).const_mul M
    simpa only [mul_zero,mul_assoc,err] using h
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  refine ⟨fun X=>err X+E (𝒜 X),?_,?_⟩
  · simpa only [𝒷,add_zero] using herr.add (hE.comp hlog)
  filter_upwards [hlog.eventually S6,eventually_ge_atTop 2] with X Wt hX
  intro b hb a haH ha D hD UO hDL
  have hb':∀ i,((b i:ℤ)).natAbs≤D:=by simpa only [𝔄] using hD
  have ha':∀ i,(b i:ℤ)≠(a:ℤ):=fun i he=>ha i (by exact_mod_cast he)
  have hden:=Wt (fun i=>(b i:ℤ)) hb a ha' D hb'
    (by simpa only [𝔄] using UO) hDL
  rw [wT hX cD b a] at hden
  have hXR:(0:ℝ)<X:=by exact_mod_cast (by omega:0<X)
  have hY:⌊𝒤 (rho*𝒜 (X:ℝ))⌋₊ = jf rho X:=by
    unfold jf
    rw [𝓾 hXR,mul_comm rho]
  have he:=LY hX haH (by linarith:rho≤1) cD hM hbound b
  rw [hY] at he
  have he':|average X (fun m=>aO X F m b*theta (m+a))-
      lU X F rho b a| ≤
      M/X*kV (2^n) X (H X) (jf rho X):=by
    simpa only [kV,𝕶] using he
  have hcomp:‖(𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b*theta (m+a)):ℂ)-
      (𝒜 X:ℂ)^t*(lU X F rho b a:ℂ)‖ ≤ err X:=by
    rw [← mul_sub,← 𝔵,norm_mul,norm_pow,𝓃, 𝓃,𝒭,𝒭,
      abs_of_nonneg (b9 hX).le]
    have hh:=mul_le_mul_of_nonneg_left he' (pow_nonneg (b9 hX).le t)
    convert hh using 1
    all_goals first | rfl | (simp only [err]; ring)
  apply le_trans ?_ (add_le_add hcomp hden)
  simpa only [dist_eq_norm] using (dist_triangle
    ((𝒜 X:ℂ)^t*(average X (fun m=>aO X F m b*theta (m+a)):ℂ))
    ((𝒜 X:ℂ)^t*(lU X F rho b a:ℂ)) _)
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def pH {ι:Type*} [Fintype ι] (T:ℝ):Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i,-T≤x i ∧ x i≤0}
theorem oO {ι:Type*} [Fintype ι] (T:ℝ) :
    IsCompact (pH (ι:=ι) T):=by
  have h:=(isCompact_univ_pi (fun _:ι=>isCompact_Icc (a := -T) (b:=(0:ℝ)))).image
    (PiLp.homeomorph 2 (fun _:ι=>ℝ)).symm.continuous
  convert h using 1
  ext x
  constructor
  · intro hx
    refine ⟨x.ofLp,?_,?_⟩
    · simpa only [pH,𝕊,ĵ,𝔐,true_imp_iff,ĳ] using hx
    · rfl
  · rintro ⟨y,hy,rfl⟩
    change ∀ i,-T≤y i ∧ y i≤0
    simpa only [ĵ,𝔐,true_imp_iff,ĳ] using hy
noncomputable def jW {ι:Type*} [Fintype ι] (T:ℝ):EuclideanSpace ℝ ι → ℝ :=
  (pH T).indicator (fun _=>1)
theorem BK {ι:Type*} [Fintype ι] (T:ℝ) :
    HasCompactSupport (jW (ι:=ι) T):=by
  apply (oO T).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (oO T).isClosed
  exact Set.support_indicator_subset
theorem mC {ι:Type*} [Fintype ι] (T:ℝ) :
    Integrable (jW (ι:=ι) T):=by
  apply (integrable_indicator_iff (oO T).measurableSet).mpr
  exact continuous_const.continuousOn.integrableOn_compact (oO T)
end LargePrimeGaps
end OAI
end
section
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
noncomputable def jU {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ):EuclideanSpace ℝ ι → ℝ :=
  jW T ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] f
theorem Gw {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ) (hf:HasCompactSupport f) :
    HasCompactSupport (jU T f) :=
  HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (BK T) hf
theorem Jk {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ) (hf:HasCompactSupport f)
    (hfs:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (jU T f) :=
  hf.contDiff_convolution_right _ (mC T).locallyIntegrable hfs
noncomputable def Fd {ι:Type*} [Fintype ι]
    (f:EuclideanSpace ℝ ι → ℝ) (v:EuclideanSpace ℝ ι):ℝ :=
  ∫ y in {y | ∀ i,v i≤y i},f y
theorem Ln {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ)
    (hf:∀ y,f y≠0 → ∀ i,y i≤T)
    (v:EuclideanSpace ℝ ι) (hv:∀ i,0≤v i) :
    jU T f v = Fd f v:=by
  have hs:MeasurableSet {y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}:=by
    rw [č]
    exact (isClosed_iInter fun i=>isClosed_le (continuous_const (y:=v i)) (PiLp.continuous_apply 2 (fun _:ι=>ℝ) i)).measurableSet
  unfold jU Fd
  rw [convolution_def]
  change (∫ t,jW T t * f (v-t)) = _
  rw [← integral_sub_left_eq_self (fun t=>jW T t * f (v-t)) volume v]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_sub_cancel]
  by_cases hfy:f y=0
  · simp [ī,hfy]
  · by_cases hy:∀ i,v i≤y i
    · rw [𝓔 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∈pH T:=by
        intro i
        change -T≤v i-y i ∧ v i-y i≤0
        constructor <;> linarith [hf y hfy i,hv i,hy i]
      simp [jW,𝓔 Py]
    · rw [𝓌 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∉pH T:=by
        intro h
        apply hy
        intro i
        have:=(h i).2
        change v i-y i≤0 at this
        linarith
      simp [jW,𝓌 Py]
section RG
variable {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def d7 (ms:List V) (F:V → ℂ):V → ℂ :=
  ms.foldr (fun m H v => -fderiv ℝ H v m) F
theorem nJ (ms:List V) (F:V → ℂ)
    (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (d7 ms F):=by
  induction ms with
  | nil=>exact hF
  | cons m ms ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const |>.neg
theorem qV (ms:List V) (F:V → ℂ)
    (hF:HasCompactSupport F):HasCompactSupport (d7 ms F):=by
  induction ms with
  | nil=>exact hF
  | cons m ms ih=>exact (ih.fderiv_apply ℝ m).neg
theorem rH (ms:List V) (F:W → ℂ)
    (hF:ContDiff ℝ ∞ F) (A:V →L[ℝ] W) (c:W) :
    d7 ms (fun v=>F (c+A v)) =
      fun v=>d7 (ms.map A) F (c+A v):=by
  induction ms with
  | nil=>rfl
  | cons m ms ih =>
    have hd:=nJ (ms.map A) F hF
    have hA (v:V):HasFDerivAt (fun v=>c+A v) A v:=by
      simpa using (A.hasFDerivAt (x:=v)).const_add c
    ext v
    change -fderiv ℝ (d7 ms (fun v=>F (c+A v))) v m = _
    rw [ih]
    have he:=((hd.differentiable (by simp) (c+A v)).hasFDerivAt.comp v (hA v)).fderiv
    simp only [𝒷] at he
    rw [he]
    rfl
theorem Ds (ms:List V) (F:V → ℂ) :
    tsupport (d7 ms F) ⊆ tsupport F:=by
  induction ms with
  | nil=>exact Set.Subset.rfl
  | cons m ms ih =>
    change tsupport (fun v => - fderiv ℝ (d7 ms F) v m) ⊆ _
    change tsupport (-(fun v=>fderiv ℝ (d7 ms F) v m)) ⊆ _
    rw [tsupport_neg]
    exact (tsupport_fderiv_apply_subset ℝ m).trans ih
end RG
noncomputable def pI (n:ℕ):(Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  let A:(Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    { toFun:=fun x=>Fin.cons 0 x
      map_add':=by intros; ext i; cases i using Fin.cases <;> simp
      map_smul':=by intros; ext i; cases i using Fin.cases <;> simp }
  A.toContinuousLinearMap
@[simp] theorem UZ (n:ℕ) (x:Fin n → ℝ) :
    pI n x = Fin.cons 0 x:=rfl
noncomputable def jX (n:ℕ):List (Fin n → ℝ) :=
  (Ĩ n).map (fun i=>Pi.single i 1)
theorem QD (n:ℕ) (i:Fin n) :
    pI n (Pi.single i 1) = Pi.single i.succ 1:=by
  ext j
  cases j using Fin.cases with
  | zero=>simp
  | succ j=>simp [Pi.single_apply,Fin.succ_inj]
theorem Rd (n:ℕ) :
    jX (n+1) = Pi.single 0 1 :: (jX n).map (pI n):=by
  simp only [jX,List.finRange_succ,ħ,𝖐]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (QD n i).symm
theorem Dt {n:ℕ} (a:ℝ) (x:Fin n → ℝ) :
    Fin.cons a x = Pi.single 0 a + pI n x:=by
  ext i
  cases i using Fin.cases <;> simp
theorem Lq (n:ℕ) (a:ℝ) :
    IsClosedEmbedding (fun x:Fin n → ℝ=>(Fin.cons a x:Fin (n+1) → ℝ)):=by
  have h:𝒢 (pI n):=by
    intro x y hxy
    ext i
    have:=congrFun hxy i.succ
    simpa using this
  have he:=LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr h)
  have hc:=(Homeomorph.addLeft (Pi.single 0 a:Fin (n+1) → ℝ)).isClosedEmbedding.comp he
  convert hc using 1
  funext x
  exact Dt a x
theorem D6 (n:ℕ) (y:Fin n → ℝ) :
    IsClosedEmbedding (fun a:ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)):=by
  have he:IsClosedEmbedding (fun a:ℝ=>a • (Pi.single 0 1:Fin (n+1) → ℝ)) :=
    isClosedEmbedding_smul_left (by intro h; have:=congrFun h 0; simp at this)
  have hc:=(Homeomorph.addRight (Fin.cons 0 y:Fin (n+1) → ℝ)).isClosedEmbedding.comp he
  convert hc using 1
  ext a i
  cases i using Fin.cases <;> simp
noncomputable def iE {n:ℕ} (v:Fin n → ℝ):Measure (Fin n → ℝ) :=
  Measure.pi (fun i=>volume.restrict (Ioi (v i)))
instance {n:ℕ} (v:Fin n → ℝ):SigmaFinite (iE v):=by
  unfold iE
  infer_instance
instance {n:ℕ} (v:Fin n → ℝ):IsFiniteMeasureOnCompacts (iE v):=by
  unfold iE
  infer_instance
theorem Pz {n:ℕ} (v:Fin (n+1) → ℝ)
    (f:(Fin (n+1) → ℝ) → ℂ) (hf:Integrable f (iE v)) :
    (∫ x,f x ∂iE v) =
      ∫ y,(∫ a in Ioi (v 0),f (Fin.cons a y)) ∂iE (fun i=>v i.succ):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0
  have hm:=measurePreserving_piFinSuccAbove
    (fun i:Fin (n+1)=>volume.restrict (Ioi (v i))) 0
  have he:∀ p:ℝ × (Fin n → ℝ),e.symm p = Fin.cons p.1 p.2:=by
    intro p
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  dsimp only [e] at he
  have hprod:Integrable (fun p:ℝ × (Fin n → ℝ)=>f (Fin.cons p.1 p.2))
      ((volume.restrict (Ioi (v 0))).prod (iE (fun i=>v i.succ))):=by
    have hh:=(hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    simpa only [Fin.zero_succAbove,he,𝒷,iE] using hh
  calc
    _ = ∫ p:ℝ × (Fin n → ℝ),f (Fin.cons p.1 p.2)
        ∂((volume.restrict (Ioi (v 0))).prod (iE (fun i=>v i.succ))):=by
      have hh:=hm.symm.integral_comp' f
      simpa only [Fin.zero_succAbove,he,iE] using hh.symm
    _ = _:=integral_prod_symm _ hprod
theorem Dv {n:ℕ} (a:ℝ) (y:Fin n → ℝ) :
    Fin.cons a y = a • (Pi.single 0 1:Fin (n+1) → ℝ) + Fin.cons 0 y:=by
  ext i
  cases i using Fin.cases <;> simp
theorem QE {n:ℕ} (y:Fin n → ℝ) (a:ℝ) :
    HasDerivAt (fun a=>(Fin.cons a y:Fin (n+1) → ℝ)) (Pi.single 0 1) a:=by
  have he:(fun a:ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)) =
      fun a=>a • (Pi.single 0 1:Fin (n+1) → ℝ) + Fin.cons 0 y :=
    funext (fun a=>Dv a y)
  rw [he]
  simpa using ((hasDerivAt_id a).smul_const (Pi.single 0 1:Fin (n+1) → ℝ)).add_const
    (Fin.cons 0 y)
theorem PN {n:ℕ} (y:Fin n → ℝ) :
    ContDiff ℝ ∞ (fun a=>(Fin.cons a y:Fin (n+1) → ℝ)):=by
  have he:(fun a:ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)) =
      fun a=>a • (Pi.single 0 1:Fin (n+1) → ℝ) + Fin.cons 0 y :=
    funext (fun a=>Dv a y)
  rw [he]
  fun_prop
theorem PW {n:ℕ} (a:ℝ) :
    ContDiff ℝ ∞ (fun y:Fin n → ℝ=>(Fin.cons a y:Fin (n+1) → ℝ)):=by
  simp_rw [Dt]
  fun_prop
theorem Gz (n:ℕ) (F:(Fin n → ℝ) → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:Fin n → ℝ) :
    (∫ x,d7 (jX n) F x ∂iE v) = F v:=by
  induction n with
  | zero =>
    simp only [jX,List.finRange_zero,List.map_nil,d7,List.foldr_nil]
    unfold iE
    rw [Measure.pi_of_empty (x:=v)]
    exact integral_dirac F v
  | succ n ih =>
    rw [Rd]
    let ms:=(jX n).map (pI n)
    let H:=d7 ms F
    have Yd:HasCompactSupport H:=qV ms F hF
    have hHs:ContDiff ℝ ∞ H:=nJ ms F hFs
    have Tz:Integrable (d7 (Pi.single 0 1 :: ms) F) (iE v) :=
      (nJ _ F hFs).continuous.integrable_of_hasCompactSupport
        (qV _ F hF)
    rw [Pz v _ Tz]
    have hinner (y:Fin n → ℝ) :
        (∫ a in Ioi (v 0),d7 (Pi.single 0 1 :: ms) F (Fin.cons a y)) =
          H (Fin.cons (v 0) y):=by
      have hc:HasCompactSupport (fun a:ℝ=>H (Fin.cons a y)) :=
        Yd.comp_isClosedEmbedding (D6 n y)
      have hs:ContDiff ℝ ∞ (fun a:ℝ=>H (Fin.cons a y)) :=
        hHs.comp (PN y)
      have hd (a:ℝ):deriv (fun a:ℝ=>H (Fin.cons a y)) a =
          fderiv ℝ H (Fin.cons a y) (Pi.single 0 1):=by
        exact ((hHs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
          (QE y a)).deriv
      have he:(fun a:ℝ=>d7 (Pi.single 0 1 :: ms) F (Fin.cons a y)) =
          fun a => -deriv (fun a:ℝ=>H (Fin.cons a y)) a:=by
        funext a
        rw [hd]
        rfl
      rw [he,integral_neg,HasCompactSupport.integral_Ioi_deriv_eq (hs.of_le (by simp)) hc,neg_neg]
    simp_rw [hinner]
    let G:(Fin n → ℝ) → ℂ:=fun y=>F (Fin.cons (v 0) y)
    have Yf:HasCompactSupport G:=hF.comp_isClosedEmbedding (Lq n (v 0))
    have Yh:ContDiff ℝ ∞ G:=hFs.comp (PW (v 0))
    have hg:(fun y:Fin n → ℝ=>H (Fin.cons (v 0) y)) = d7 (jX n) G:=by
      have he:=rH (jX n) F hFs (pI n)
        (Pi.single 0 (v 0))
      simpa only [← Dt] using he.symm
    rw [hg,ih G Yf Yh (fun i=>v i.succ)]
    dsimp only [G]
    congr 1
    ext i
    cases i using Fin.cases <;> rfl
noncomputable def fD {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ):EuclideanSpace ℝ ι → ℂ :=
  jW T ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] F
theorem yT {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F) :
    HasCompactSupport (fD T F) :=
  HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (BK T) hF
theorem zW {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ) (hF:HasCompactSupport F)
    (hFs:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (fD T F) :=
  hF.contDiff_convolution_right _ (mC T).locallyIntegrable hFs
theorem Ci {ι:Type*} [Fintype ι]
    (T:ℝ) (F:EuclideanSpace ℝ ι → ℂ)
    (hF:∀ y,F y≠0 → ∀ i,y i≤T)
    (v:EuclideanSpace ℝ ι) (hv:∀ i,0≤v i) :
    fD T F v = ∫ y in {y | ∀ i,v i≤y i},F y:=by
  have hs:MeasurableSet {y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}:=by
    rw [č]
    exact (isClosed_iInter fun i=>isClosed_le (continuous_const (y:=v i))
      (PiLp.continuous_apply 2 (fun _:ι=>ℝ) i)).measurableSet
  unfold fD
  rw [convolution_def]
  change (∫ t,jW T t • F (v-t)) = _
  rw [← integral_sub_left_eq_self (fun t=>jW T t • F (v-t)) volume v]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_sub_cancel]
  by_cases hFy:F y=0
  · simp [ī,hFy]
  · by_cases hy:∀ i,v i≤y i
    · rw [𝓔 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∈pH T:=by
        intro i
        change -T≤v i-y i ∧ v i-y i≤0
        constructor <;> linarith [hF y hFy i,hv i,hy i]
      simp [jW,𝓔 Py]
    · rw [𝓌 (s:={y:EuclideanSpace ℝ ι | ∀ i,v i≤y i}) hy]
      have Py:v-y∉pH T:=by
        intro h
        apply hy
        intro i
        have:=(h i).2
        change v i-y i≤0 at this
        linarith
      simp [jW,𝓌 Py]
theorem GO {ι:Type*} [Fintype ι]
    (T:ℝ) (ms:List (EuclideanSpace ℝ ι)) (F:EuclideanSpace ℝ ι → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dL ms (fD T F) =
      fD T (dL ms F):=by
  induction ms with
  | nil=>rfl
  | cons m ms ih =>
    ext v
    change -fderiv ℝ (dL ms (fD T F)) v m = _
    rw [ih]
    have hc:=k3 ms F hF
    have hs:=lB ms F hFs
    unfold fD
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (mC T).locallyIntegrable (hs.of_le (by simp)) v).fderiv]
    rw [convolution_precompR_apply _ (mC T).locallyIntegrable
      (hc.fderiv ℝ) (hs.continuous_fderiv (by simp))]
    simp only [convolution_def,ContinuousLinearMap.lsmul_apply,
      dL,List.foldr_cons,smul_neg,integral_neg]
noncomputable def iG (n:ℕ):List (EuclideanSpace ℝ (Fin n)) :=
  (jX n).map (EuclideanSpace.equiv (Fin n) ℝ).symm
theorem yW (n:ℕ) (F:EuclideanSpace ℝ (Fin n) → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) (v:EuclideanSpace ℝ (Fin n)) :
    (∫ x in {x | ∀ i,v i≤x i},dL (iG n) F x) = F v:=by
  let e:=(EuclideanSpace.equiv (Fin n) ℝ).symm
  have hc:HasCompactSupport (fun x=>F (e x)) :=
    hF.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have hs:ContDiff ℝ ∞ (fun x=>F (e x)):=hFs.comp e.contDiff
  have Wv:=Gz n (fun x=>F (e x)) hc hs v.ofLp
  have ha:=rH (jX n) F hFs e.toContinuousLinearMap 0
  simp only [zero_add] at ha
  have htail:iE v.ofLp = volume.restrict (Ici v.ofLp):=by
    unfold iE
    rw [← Measure.restrict_pi_pi]
    exact Measure.restrict_congr_set (Measure.univ_pi_Ioi_ae_eq_Ici (μ:=fun _=>volume))
  change d7 (jX n) (fun x=>F (e x)) =
    fun x=>dL (iG n) F (e x) at ha
  rw [htail,ha] at Wv
  have he:=(PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (dL (iG n) F) {x | ∀ i,v i≤x i}
  convert he.symm.trans Wv using 1
  exact congrArg F (by simp [e])
@[simp] theorem zX (n:ℕ) (u:EuclideanSpace ℝ (Fin n)) :
    ((iG n).map
      (fun m=>cO (aR (Fin n)) m u)).prod =
      ∏ i,cV (u i):=by
  simp only [iG,jX,𝖐]
  change ((Ĩ n).map (fun i =>
    cO (aR (Fin n)) (EuclideanSpace.single i (1:ℝ)) u)).prod = _
  rw [← Fin.prod_univ_def]
  apply 𝓄 rfl
  intro i _
  convert Gv i u using 1
  congr 2
  exact Subsingleton.elim _ _
theorem yZ (n:ℕ) (F:EuclideanSpace ℝ (Fin n) → ℂ)
    (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dL (e9 (Fin n)) F =
      dL (iG n) F:=by
  ext v
  rw [← oH (aR (Fin n))
    (e9 (Fin n)) F hF hFs v,
    ← oH (aR (Fin n))
    (iG n) F hF hFs v]
  apply integral_congr_ae
  filter_upwards [] with u
  change bU _ F hF hFs u *
    ((e9 (Fin n)).map (fun m=>cO _ m u)).prod * _ =
    bU _ F hF hFs u *
    ((iG n).map (fun m=>cO _ m u)).prod * _
  rw [lD,zX]
theorem tZ (n:ℕ) (T:ℝ)
    (F:EuclideanSpace ℝ (Fin n) → ℂ) (hF:HasCompactSupport F)
    (hFs:ContDiff ℝ ∞ F) (hT:∀ y∈tsupport F,∀ i,y i≤T)
    (v:EuclideanSpace ℝ (Fin n)) (hv:∀ i,0≤v i) :
    dL (e9 (Fin n)) (fD T F) v =
      F v:=by
  rw [yZ n _ (yT T F hF)
    (zW T F hF hFs),GO T _ F hF hFs]
  rw [Ci T _ _ v hv]
  · exact yW n F hF hFs v
  · intro y hy i
    exact hT y (Ds (iG n) F
      (subset_tsupport _ hy)) i
theorem zY {ι:Type*} [Fintype ι]
    (T:ℝ) (f:EuclideanSpace ℝ ι → ℝ) :
    fD T (fun y=>(f y:ℂ)) =
      fun v=>(jU T f v:ℂ):=by
  ext v
  simp only [fD,jU,convolution_def,
    ContinuousLinearMap.lsmul_apply,ContinuousLinearMap.mul_apply', 𝕂,← 𝒾,integral_complex_ofReal]
noncomputable def aE {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun v=>jU tau (fun y=>f y.ofLp) (WithLp.toLp 2 v)
theorem f7 {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f):HasCompactSupport (aE tau f):=by
  have hfc:HasCompactSupport (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp) :=
    hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding
  exact (Gw tau _ hfc).comp_isClosedEmbedding
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isClosedEmbedding
theorem gN {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (aE tau f):=by
  have hfc:HasCompactSupport (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp) :=
    hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding
  have hF:ContDiff ℝ ∞ (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp) :=
    hfs.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff
  exact (Jk tau _ hfc hF).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff
theorem wJ {n:ℕ} {tau:ℝ} {f:(Fin n → ℝ) → ℝ}
    (hf:tsupport f ⊆ aP n tau) (y:Fin n → ℝ) (hy:y∈tsupport f)
    (i:Fin n):y i≤tau:=by
  have hh:=hf hy
  exact (𝔫 (fun j _=>(hh.1 j).le) (𝒥 i)).trans hh.2.le
theorem fF {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n tau) (v:Fin n → ℝ) (hv:∀ i,0≤v i) :
    aE tau f v = ∫ y in Ici v,f y:=by
  unfold aE
  rw [Ln tau _ _ _ hv]
  · unfold Fd
    have hm:=(PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding f (Ici v)
    exact hm
  · intro y hy i
    exact wJ hf y.ofLp (subset_tsupport f hy) i
end LargePrimeGaps
end OAI
end
section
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
theorem jA {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n tau):eo (aE tau f) tau:=by
  intro v hv hsum
  rw [fF tau f hf v hv]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  by_contra hne
  have hh:=hf (subset_tsupport f hne)
  have he:tau≤qB y :=
    hsum.le.trans (𝒨 (fun i _=>hy i))
  exact (not_lt_of_ge he) hh.2
theorem m7 {n:ℕ} (tau:ℝ) (f:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau)
    (v:EuclideanSpace ℝ (Fin n)) (hv:∀ i,0≤v i) :
    dL (e9 (Fin n))
      (fun y:EuclideanSpace ℝ (Fin n)=>(aE tau f y.ofLp:ℂ)) v =
      (f v.ofLp:ℂ):=by
  have hfc:HasCompactSupport (fun y:EuclideanSpace ℝ (Fin n)=>(f y.ofLp:ℂ)) :=
    (hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding).comp_left
      𝒹
  have hF:ContDiff ℝ ∞ (fun y:EuclideanSpace ℝ (Fin n)=>(f y.ofLp:ℂ)) :=
    𝔆.contDiff.comp (hfs.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff)
  have hT:∀ y∈tsupport (fun y:EuclideanSpace ℝ (Fin n)=>(f y.ofLp:ℂ)),
      ∀ i,y i≤tau:=by
    intro y hy i
    have hsub:=tsupport_comp_subset (g:=(Complex.ofReal:ℝ → ℂ)) 𝒹
      (fun y:EuclideanSpace ℝ (Fin n)=>f y.ofLp)
    have hp:=tsupport_comp_subset_preimage f (EuclideanSpace.equiv (Fin n) ℝ).continuous
    exact wJ hsupp y.ofLp (hp (hsub hy)) i
  have hh:=tZ n tau _ hfc hF hT v hv
  rw [zY] at hh
  convert hh using 1
  congr 2
noncomputable def kR (n m:ℕ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (n+m) → ℝ) :=
  (Fin.appendHomeomorph n m).toMeasurableEquiv
@[simp] theorem sw (n m:ℕ) (p:(Fin n → ℝ) × (Fin m → ℝ)) :
    kR n m p = Fin.append p.1 p.2:=rfl
theorem mK (n m:ℕ) :
    MeasurePreserving (kR n m):=by
  let e:=(MeasurableEquiv.sumPiEquivProdPi (fun _:Fin n ⊕ Fin m=>ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin (n+m)=>ℝ) finSumFinEquiv)
  have he:kR n m=e:=by
    ext p i
    change Fin.append p.1 p.2 i = e p i
    cases i using Fin.addCases with
    | left i=>simp [e,MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.piCongrLeft]
    | right i=>simp [e,MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.piCongrLeft]
  rw [he]
  exact (volume_measurePreserving_piCongrLeft (fun _:Fin (n+m)=>ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin n ⊕ Fin m=>ℝ))
noncomputable def aY {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (v:Fin (n+m) → ℝ):ℝ :=
  f (fun i=>v (i.castAdd m)) * g (fun i=>v (i.natAdd n))
@[simp] theorem jN {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (v:Fin n → ℝ) (w:Fin m → ℝ) :
    aY f g (Fin.append v w)=f v*g w:=by
  simp [aY]
theorem bF {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (hf:HasCompactSupport f) (hg:HasCompactSupport g) :
    HasCompactSupport (aY f g):=by
  have hk:IsCompact ((tsupport f) ×ˢ (tsupport g)):=hf.isCompact.prod hg.isCompact
  have hh:HasCompactSupport (fun p:(Fin n → ℝ) × (Fin m → ℝ)=>f p.1*g p.2):=by
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hk.isClosed
    intro p hp
    have hm:=mul_ne_zero_iff.mp hp
    exact ⟨subset_tsupport f hm.1,subset_tsupport g hm.2⟩
  exact hh.comp_isClosedEmbedding (Fin.appendHomeomorph n m).symm.isClosedEmbedding
theorem bZ {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (aY f g):=by
  unfold aY
  exact (hf.comp (contDiff_pi.mpr (fun i=>contDiff_apply ℝ ℝ (i.castAdd m)))).mul
    (hg.comp (contDiff_pi.mpr (fun i=>contDiff_apply ℝ ℝ (i.natAdd n))))
theorem d9 {n m:ℕ} {a b:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin m → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n a) (hg:tsupport g ⊆ aP m b) :
    tsupport (aY f g) ⊆ aP (n+m) (a+b):=by
  intro v hv
  have hleft:(fun i:Fin n=>v (i.castAdd m)) ∈ tsupport f:=by
    exact tsupport_comp_subset_preimage (f:=fun x:Fin (n+m) → ℝ =>
      fun i:Fin n=>x (i.castAdd m)) f
      (continuous_pi (fun i=>continuous_apply _)) (tsupport_mul_subset_left hv)
  have hright:(fun i:Fin m=>v (i.natAdd n)) ∈ tsupport g:=by
    exact tsupport_comp_subset_preimage (f:=fun x:Fin (n+m) → ℝ =>
      fun i:Fin m=>x (i.natAdd n)) g
      (continuous_pi (fun i=>continuous_apply _)) (tsupport_mul_subset_right hv)
  refine ⟨?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i=>exact (hf hleft).1 i
    | right i=>exact (hg hright).1 i
  · change (∑ i,v i)<a+b
    rw [Fin.sum_univ_add]
    exact add_lt_add (hf hleft).2 (hg hright).2
theorem Rg {n m:ℕ} (f:(Fin n → ℝ) → ℝ)
    (g:(Fin m → ℝ) → ℝ) (v:Fin n → ℝ) (w:Fin m → ℝ) :
    (∫ y in Ici (Fin.append v w),aY f g y) =
      (∫ y in Ici v,f y)*(∫ y in Ici w,g y):=by
  have hd:(kR n m) ⁻¹' Ici (Fin.append v w) = (Ici v) ×ˢ (Ici w):=by
    ext p
    change (∀ i,Fin.append v w i≤Fin.append p.1 p.2 i) ↔ _
    constructor
    · intro h
      exact ⟨fun i=>by simpa using h (i.castAdd m),fun i=>by simpa using h (i.natAdd n)⟩
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.addCases with
      | left i=>simpa using h1 i
      | right i=>simpa using h2 i
  have hm:=(mK n m).setIntegral_preimage_emb
    (kR n m).measurableEmbedding (aY f g) (Ici (Fin.append v w))
  rw [hd] at hm
  rw [← hm]
  simp only [sw,jN]
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_mul f g
theorem pJ {n m:ℕ} {a b:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin m → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n a) (hg:tsupport g ⊆ aP m b)
    (v:Fin n → ℝ) (w:Fin m → ℝ) (hv:∀ i,0≤v i) (hw:∀ i,0≤w i) :
    aE (a+b) (aY f g) (Fin.append v w) =
      aE a f v*aE b g w:=by
  rw [fF (a+b) _ (d9 f g hf hg),
    fF a f hf _ hv,fF b g hg _ hw,Rg]
  intro i
  cases i using Fin.addCases with
  | left i=>simpa using hv i
  | right i=>simpa using hw i
@[simp] theorem Ov (X:ℕ) {n m:ℕ}
    (d:Fin n → ℕ) (e:Fin m → ℕ) :
    e6 X (Fin.append d e)=Fin.append (e6 X d) (e6 X e):=by
  ext i
  cases i using Fin.addCases <;> simp [e6]
@[simp] theorem Kp (X:ℕ) {n m:ℕ}
    (F:(Fin n → ℝ) → ℝ) (G:(Fin m → ℝ) → ℝ) (d:Fin n → ℕ) (e:Fin m → ℕ) :
    aV X (aY F G) (Fin.append d e)=
      aV X F d*aV X G e:=by
  simp only [aV,Ov,jN,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right]
  ring
theorem zj (X M:ℕ) {n m:ℕ}
    (F:(Fin n → ℝ) → ℝ) (G:(Fin m → ℝ) → ℝ) (b:Fin n → ℕ) (c:Fin m → ℕ) :
    aO X (aY F G) M (Fin.append b c)=
      aO X F M b*aO X G M c:=by
  classical
  unfold aO
  rw [𝔂,←𝔏]
  symm
  apply 𝔌 (Fin.appendEquiv n m)
  · intro p
    simp only [𝓹,𝒰,Fin.appendEquiv_apply]
    constructor
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.addCases with
      | left i=>simpa using h1 i
      | right i=>simpa using h2 i
    · intro h
      exact ⟨fun i=>by simpa using h (i.castAdd m),fun i=>by simpa using h (i.natAdd n)⟩
  · intro p _
    exact (Kp X F G p.1 p.2).symm
theorem mD {ι:Type*} [Fintype ι] [DecidableEq ι]
    {X:ℕ} (hX:2≤X) (M:ℕ) (b:ι → ℕ) (F G:(ι → ℝ) → ℝ)
    (hFG:∀ v,(∀ i,0≤v i) → F v=G v):aO X F M b=aO X G M b:=by
  apply 𝒡 rfl
  intro d hd
  unfold aV
  congr 1
  apply hFG
  apply kP hX
  intro i
  exact 𝔤 ((𝒰.mp hd) i)
theorem k8 {n m:ℕ} {a b:ℝ}
    (f:(Fin n → ℝ) → ℝ) (g:(Fin m → ℝ) → ℝ)
    (hf:tsupport f ⊆ aP n a) (hg:tsupport g ⊆ aP m b)
    {X:ℕ} (hX:2≤X) (M:ℕ) (s:Fin n → ℕ) (t:Fin m → ℕ) :
    aO X (aE (a+b) (aY f g)) M (Fin.append s t)=
      aO X (aE a f) M s*aO X (aE b g) M t:=by
  rw [←zj]
  apply mD hX
  intro v hv
  let v1:Fin n → ℝ:=fun i=>v (i.castAdd m)
  let v2:Fin m → ℝ:=fun i=>v (i.natAdd n)
  have he:v=Fin.append v1 v2:=by ext i; cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,jN]
  exact pJ f g hf hg v1 v2 (fun i=>hv _) (fun i=>hv _)
@[simp] theorem QG (X:ℕ) {n:ℕ} (d:Fin n → ℕ) (e:ℕ) :
    e6 X (Fin.snoc d e) = Fin.snoc (e6 X d) (𝒜 e/𝒜 X):=by
  ext i
  cases i using Fin.lastCases <;> simp [e6]
theorem GZ (X:ℕ) {n:ℕ}
    (F:(Fin (n+1) → ℝ) → ℝ) (d:Fin n → ℕ) :
    aV X F (Fin.snoc d 1)=
      aV X (fun v=>F (Fin.snoc v 0)) d:=by
  simp [aV,QG,Fin.prod_univ_castSucc]
theorem zA {X M a n:ℕ} (hX:2≤X) (hM:X<M+a)
    (F:(Fin (n+1) → ℝ) → ℝ) {rho:ℝ} (i7:rho<1) (hb:eo F rho)
    (d:Fin n → ℕ) (hd:∀ i,0<d i):aV X F (Fin.snoc d (M+a))=0:=by
  have hp:0<M+a:=by omega
  have U3:=kP hX (d:=Fin.snoc d (M+a)) (by
    intro i; cases i using Fin.lastCases <;> simp [hp,hd])
  have hs:rho<∑ i,e6 X (Fin.snoc d (M+a)) i:=by
    apply i7.trans
    apply lt_of_lt_of_le _ (𝔫 (fun i _=>U3 i) (𝒥 (Fin.last n)))
    simp only [e6,Fin.snoc_last]
    apply (lt_div_iff₀ (b9 hX)).mpr
    simpa only [one_mul] using Real.log_lt_log (by exact_mod_cast (by omega:0<X))
      (by exact_mod_cast hM)
  rw [aV,hb _ U3 hs,mul_zero]
theorem SK (X M:ℕ) {n:ℕ} (F:(Fin (n+1) → ℝ) → ℝ)
    (b:Fin n → ℕ) (a:ℕ) :
    aO X F M (Fin.snoc b a)=
      ∑ r∈(M+a).divisors,∑ d∈𝓥 (fun i=>(M+b i).divisors),
        aV X F (Fin.snoc d r):=by
  classical
  unfold aO
  rw [←𝔏]
  symm
  apply 𝔌 (Fin.snocEquiv (fun _:Fin (n+1)=>ℕ))
  · intro p
    simp only [𝓹,𝒰,Fin.snocEquiv]
    constructor
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.lastCases with
      | last=>simpa using h1
      | cast i=>simpa using h2 i
    · intro h
      exact ⟨by simpa using h (Fin.last n),fun i=>by simpa using h i.castSucc⟩
  · intro p _
    rfl
theorem xQ {X M a n:ℕ} (hX:2≤X) (hM:X<M+a)
    (hp:𝒯 (M+a)) (F:(Fin (n+1) → ℝ) → ℝ)
    {rho:ℝ} (i7:rho<1) (hb:eo F rho) (b:Fin n → ℕ) :
    aO X F M (Fin.snoc b a)=aO X (fun v=>F (Fin.snoc v 0)) M b:=by
  rw [SK,hp.divisors]
  rw [𝕆 (by simpa using hp.ne_one.symm),𝖒]
  have hz:(∑ d∈𝓥 (fun i=>(M+b i).divisors),
      aV X F (Fin.snoc d (M+a)))=0:=by
    apply 𝔘
    intro d hd
    exact zA hX hM F i7 hb d
      (fun i=>𝔤 ((𝒰.mp hd) i))
  rw [hz,add_zero]
  apply 𝒡 rfl
  intro d _
  exact GZ X F d
@[simp] theorem Ow {ι α:Type*} [Fintype ι]
    (b:ι → α) (r:α) (i:ι):ow b r i=if b i=r then 1 else 0:=by
  classical
  simp [ow,WithLp.ofLp_sum,𝔩]
theorem NU {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (y:j3 b R → ℝ) (hy:∀ r,0≤y r) (i:ι) :
    0≤jt (fun r:j3 b R=>ow b r.val) y i:=by
  classical
  simp only [jt,WithLp.ofLp_sum,𝔩,PiLp.smul_apply,smul_eq_mul,Ow]
  exact 𝒽 (fun r _=>mul_nonneg (hy r) (by split_ifs <;> norm_num))
theorem Ly {ι α:Type*} [Fintype ι]
    (b:ι → α) (R:Finset α) (i:ι)
    (hi:(𝒝.filter fun j=>b j=b i).card=1)
    (y:j3 b R → ℝ) :
    jt (fun r:j3 b R=>ow b r.val) y i=0:=by
  classical
  simp only [jt,WithLp.ofLp_sum,𝔩,PiLp.smul_apply,smul_eq_mul,Ow]
  apply 𝔘
  intro r _
  have hr:b i≠r.val:=by
    intro he
    have hh:=(𝒞.mp r.property).2
    rw [←he,hi] at hh
    norm_num at hh
  simp [hr]
theorem vO {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau)
    {α:Type*} (b:Fin n → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ))) :
    dD (bU (aR (Fin n))
      (fun v=>(aE tau f v.ofLp:ℂ)) hF hFs) (cP b R) =
      ∫ y,(f (jt (fun r:j3 b R=>ow b r.val) y).ofLp:ℂ)
        ∂c9 (j3 b R):=by
  rw [Jj b R hR hcard]
  apply integral_congr_ae
  rw [jh]
  filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕪 (fun _ _=>measurableSet_Ioi))] with y hy
  exact m7 tau f hf hfs hsupp _
    (NU b R y (fun r=>(hy r (𝔐 r)).le))
theorem tD {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau)
    {α:Type*} (b:Fin n → α) (R:Finset α) (hR:∀ i,b i∈R)
    (hcard:∀ r∈R,(𝒝.filter fun i=>b i=r).card≤2)
    (i:Fin n) (hi:(𝒝.filter fun j=>b j=b i).card=1)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(aE tau f v.ofLp:ℂ))) :
    dD (bU (aR (Fin n))
      (fun v=>(aE tau f v.ofLp:ℂ)) hF hFs) (cP b R)=0:=by
  rw [vO f hf hfs hsupp b R hR hcard]
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  have hz:f (jt (fun r:j3 b R=>ow b r.val) y).ofLp=0:=by
    by_contra hne
    have hh:=(hsupp (subset_tsupport f hne)).1 i
    have he:=Ly b R i hi y
    change 0<jt (fun r:j3 b R=>ow b r.val) y i at hh
    rw [he] at hh
    exact lt_irrefl _ hh
  simp [hz]
@[simp] theorem U4 {n:ℕ} {α:Type*} (y z:Fin n → α) (i:Fin n) :
    Fin.append y z (i.addNat n)=z i:=by
  rw [←Fin.natAdd_eq_addNat,Fin.append_right]
def Dw (n:ℕ):Fin (n+n) → Fin n:=Fin.append id id
theorem Kq {n:ℕ} (r:Fin n) {K:Type*} [AddCommMonoid K]
    (w:Fin (n+n) → K) :
    (∑ i∈𝒝.filter (fun i=>Dw n i=r),w i)=w (r.castAdd n)+w (r.natAdd n):=by
  classical
  rw [𝒺,Fin.sum_univ_add]
  simp [Dw]
@[simp] theorem Tj {n:ℕ} (r:Fin n) :
    (𝒝.filter fun i=>Dw n i=r).card=2:=by
  simpa using Kq r (fun _=>(1:ℕ))
theorem z4 {n:ℕ} (i j:Fin n):i.castAdd n ≠ j.addNat n:=by
  intro h
  have hval:=congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_addNat] at hval
  omega
theorem NV {n:ℕ} (i j:Fin n):i.addNat n ≠ j.castAdd n :=
  (z4 j i).symm
end LargePrimeGaps
end OAI
end
section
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
def tP {ι:Type*} (r:Setoid ι) (α:Type*) :=
  {b:ι → α // Setoid.ker b = r}
noncomputable def Fw {ι α:Type*} {r:Setoid ι} (b:tP r α) :
    Quotient r → α :=
  Quotient.lift b.val (by
    intro i j hij
    rw [←b.property] at hij
    exact hij)
@[simp] theorem VT {ι α:Type*} {r:Setoid ι} (b:tP r α) (i:ι) :
    Fw b (Quotient.mk r i)=b.val i:=rfl
theorem Ox {ι α:Type*} {r:Setoid ι} (b:tP r α) :
    𝒢 (Fw b):=by
  intro x y
  induction x using Quotient.inductionOn with | h i =>
    induction y using Quotient.inductionOn with | h j =>
      intro h
      apply Quotient.sound
      rw [←b.property]
      exact h
noncomputable def eW {ι α:Type*} [Fintype ι] [Fintype α]
    (r:Setoid ι):Finset (ι → α):=𝒝.filter (fun b=>Setoid.ker b=r)
@[simp] theorem nL {ι α:Type*} [Fintype ι] [Fintype α]
    (r:Setoid ι) (b:ι → α):b∈eW r ↔ Setoid.ker b=r:=by
  simp [eW]
noncomputable instance UC (ι:Type*) [Fintype ι]:Fintype (Setoid ι) := ņ (fun r:Setoid ι=>r.r) (fun _ _ h=>Setoid.ext (by intro i j; exact Iff.of_eq (congrFun (congrFun h i) j)))
theorem Dx {ι α K:Type*} [Fintype ι] [Fintype α] [AddCommMonoid K]
    (f:(ι → α) → K) :
    (∑ r:Setoid ι,∑ b∈eW (α:=α) r,f b)=∑ b:ι → α,f b:=by
  classical
  simp only [eW]
  exact 𝕯 (fun _ _=>𝒥 _) _
theorem wL {ι α β:Type*} [Fintype ι]
    (a:ι → α) (b:ι → β) (hab:∀ i j,a i=a j ↔ b i=b j) :
    cP a (𝒝.image a)=cP b (𝒝.image b):=by
  classical
  ext S
  simp only [dK]
  constructor <;> rintro ⟨hS,h⟩
  · exact ⟨hS,fun i hi j hj=>(hab i j).mp (h i hi j hj)⟩
  · exact ⟨hS,fun i hi j hj=>(hab i j).mpr (h i hi j hj)⟩
theorem RH {m n:ℕ} {α:Type*} (a:Fin m → α) (b:Fin n → α) (r:α) :
    (𝒝.filter fun i=>Fin.append a b i=r).card=
      (𝒝.filter fun i=>a i=r).card+(𝒝.filter fun i=>b i=r).card:=by
  classical
  simp only [Finset.card_eq_sum_ones,𝒺,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
theorem Lz {m n:ℕ} {α:Type*}
    (a:Fin m → α) (b:Fin n → α) (ha:𝒢 a) (hb:𝒢 b) (r:α) :
    (𝒝.filter fun i=>Fin.append a b i=r).card≤2:=by
  classical
  rw [RH]
  have h1:(𝒝.filter fun i=>a i=r).card≤1:=by
    apply 𝖟.mpr
    intro i hi j hj
    exact ha ((𝒞.mp hi).2.trans (𝒞.mp hj).2.symm)
  have h2:(𝒝.filter fun i=>b i=r).card≤1:=by
    apply 𝖟.mpr
    intro i hi j hj
    exact hb ((𝒞.mp hi).2.trans (𝒞.mp hj).2.symm)
  omega
theorem Oy {m n:ℕ} {α:Type*}
    (a:Fin m → α) (b:Fin n → α) (ha:𝒢 a)
    (i:Fin m) (hi:a i∉𝒳 b) :
    (𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.castAdd n)).card=1:=by
  classical
  have he:(𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.castAdd n))=
      {i.castAdd n}:=by
    ext j
    cases j using Fin.addCases with
    | left j=>simp [ha.eq_iff]
    | right j =>
      have hn:b j≠a i:=fun h=>hi ⟨j,h⟩
      have hne:Fin.natAdd m j≠i.castAdd n:=by
        intro h
        have hv:=congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      simp [hn,hne]
  rw [he,𝖋]
theorem NW {m n:ℕ} {α:Type*}
    (a:Fin m → α) (b:Fin n → α) (hb:𝒢 b)
    (i:Fin n) (hi:b i∉𝒳 a) :
    (𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.natAdd m)).card=1:=by
  classical
  have he:(𝒝.filter fun j=>Fin.append a b j=Fin.append a b (i.natAdd m))=
      {i.natAdd m}:=by
    ext j
    cases j using Fin.addCases with
    | left j =>
      have hn:a j≠b i:=fun h=>hi ⟨j,h⟩
      have hne:j.castAdd n≠Fin.natAdd m i:=by
        intro h
        have hv:=congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      simp [hn,hne]
    | right j=>simp [hb.eq_iff]
  rw [he,𝖋]
theorem mL {m n:ℕ} {tau:ℝ}
    (f:(Fin m → ℝ) → ℝ) (g:(Fin n → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hg:HasCompactSupport g)
    (hfs:ContDiff ℝ ∞ f) (hgs:ContDiff ℝ ∞ g)
    (hsf:tsupport f ⊆ aP m tau) (hsg:tsupport g ⊆ aP n tau)
    {α:Type*} (a:Fin m → α) (b:Fin n → α)
    (ha:𝒢 a) (hb:𝒢 b) (hab:𝒳 a≠𝒳 b)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (m+n)) =>
      (aE (tau+tau) (aY f g) v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (m+n)) =>
      (aE (tau+tau) (aY f g) v.ofLp:ℂ))) :
    dD (bU (aR (Fin (m+n)))
      (fun v=>(aE (tau+tau) (aY f g) v.ofLp:ℂ)) hF hFs)
      (cP (Fin.append a b) (𝒝.image (Fin.append a b)))=0:=by
  classical
  have hh:∃ i:Fin (m+n),
      (𝒝.filter fun j=>Fin.append a b j=Fin.append a b i).card=1:=by
    by_cases hsub:𝒳 a⊆𝒳 b
    · have hnot:¬𝒳 b⊆𝒳 a:=fun h=>hab (Set.Subset.antisymm hsub h)
      obtain ⟨v,⟨i,rfl⟩,hi⟩:=ĥ.mp hnot
      exact ⟨i.natAdd m,NW a b hb i hi⟩
    · obtain ⟨v,⟨i,rfl⟩,hi⟩:=ĥ.mp hsub
      exact ⟨i.castAdd n,Oy a b ha i hi⟩
  obtain ⟨i,hi⟩:=hh
  exact tD (aY f g)
    (bF f g hf hg) (bZ f g hfs hgs)
    (d9 f g hsf hsg) (Fin.append a b) _
    (fun i=>𝔛 _ (𝒥 _))
    (fun r _=>Lz a b ha hb r) i hi hF hFs
noncomputable def RY {ι α:Type*} {r:Setoid ι} (b:tP r α) :
    Quotient r ↪ α:=⟨Fw b,Ox b⟩
noncomputable def RZ {ι α:Type*} (r:Setoid ι) (e:Quotient r ↪ α) :
    tP r α:=⟨fun i=>e (Quotient.mk r i),by
  apply Setoid.ext
  intro i j
  change e (Quotient.mk r i)=e (Quotient.mk r j) ↔ r i j
  rw [e.injective.eq_iff,Quotient.eq]⟩
noncomputable def Oz {ι α:Type*} (r:Setoid ι) :
    tP r α ≃ (Quotient r ↪ α) where
  toFun:=RY
  invFun:=RZ r
  left_inv b:=by apply Subtype.ext; rfl
  right_inv e:=by
    apply Function.Embedding.ext
    intro x
    induction x using Quotient.inductionOn with | h i=>rfl
noncomputable def RI {ι α:Type*} [Fintype ι] [Fintype α] (r:Setoid ι) :
    {b // b∈eW (α:=α) r} ≃ (Quotient r ↪ α) :=
  (Equiv.subtypeEquivRight (fun b=>nL r b)).trans (Oz r)
theorem oP {lam:ℝ} (c8:0≤lam) :
    Tendsto (fun X:ℕ=>(aD lam X:ℝ)/𝒜 X) atTop (𝓝 lam):=by
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  have hinv:=tendsto_inv_atTop_zero.comp hlog
  have hlo:Tendsto (fun X:ℕ=>lam-(𝒜 (X:ℝ))⁻¹) atTop (𝓝 lam):=by
    simpa using tendsto_const_nhds.sub hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hL:=b9 hX
    apply (le_div_iff₀ hL).mpr
    have hh:=(ā (lam*𝒜 (X:ℝ))).le
    dsimp [aD]
    have he:(lam-(𝒜 (X:ℝ))⁻¹)*𝒜 X=lam*𝒜 X-1:=by
      field_simp
    rw [he]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact (div_le_iff₀ (b9 hX)).mpr (kF c8 hX)
theorem lH {lam:ℝ} (c8:0<lam) :
    Tendsto (aD lam) atTop atTop:=by
  exact tendsto_nat_floor_atTop.comp ((𝒸.comp tendsto_natCast_atTop_atTop).const_mul_atTop c8)
theorem n5 {lam:ℝ} (c8:0≤lam) (K:ℕ) :
    ∀ᶠ X:ℕ in atTop,K*aD lam X≤gX 2 (𝒜 X):=by
  have hlog:Tendsto (fun X:ℕ=>𝒜 (X:ℝ)) atTop atTop :=
    𝒸.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop ((K:ℝ)*lam)] with X hX hL
  apply (𝔮 (by positivity:0≤(𝒜 (X:ℝ))^2)).mpr
  push_cast
  have hh:=kF c8 hX
  nlinarith [mul_le_mul_of_nonneg_left hh (𝒲 K),
    mul_le_mul_of_nonneg_right hL (b9 hX).le]
theorem p9 (s:ℕ) {K:ℕ} (hK:0<K)
    (H:ℕ → ℕ) (a:ℕ → Fin s → ℤ) (hH:Tendsto H atTop atTop)
    (hdiam:∀ᶠ X:ℕ in atTop,nI (h:=H X) (a X) (K*H X)) :
    Tendsto (fun X=>i9 (h:=H X) (a X)) atTop (𝓝 1):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h₀,hh₀⟩:=Mb s hK hε
  filter_upwards [hH.eventually_ge_atTop h₀,hdiam] with X hX hd
  exact (by simpa only [Real.dist_eq] using hh₀ (H X) hX (a X) hd)
noncomputable def bT {ι:Type*} [Fintype ι] (r:Setoid ι):ι → ℕ :=
  fun i=>(𝓵 (Quotient r) (Quotient.mk r i)).val
theorem n6 {ι:Type*} [Fintype ι] (r:Setoid ι) :
    Setoid.ker (bT r)=r:=by
  apply Setoid.ext
  intro i j
  change (𝓵 (Quotient r) (Quotient.mk r i)).val=
    (𝓵 (Quotient r) (Quotient.mk r j)).val ↔ r i j
  rw [Fin.val_inj,(𝓵 (Quotient r)).injective.eq_iff,Quotient.eq]
theorem qd {s h:ℕ} (a:ℤ) (n:Fin s → Fin h) :
    𝒢 (cw (fun _=>a) n) ↔ 𝒢 n:=by
  constructor
  · intro hn i j he
    apply hn
    simp [cw,he]
  · intro hn i j he
    apply hn
    have hv:(n i:ℕ)=(n j:ℕ):=by
      exact_mod_cast (add_left_cancel he:(n i:ℤ)=(n j:ℤ))
    exact Fin.ext hv
noncomputable def jF {ι:Type*} [Fintype ι] (r:Setoid ι) (h:ℕ) (a:ℤ) :
    {b // b∈eW (α:=Fin h) r} ≃
    {n // n∈aW (s:=𝒣 (Quotient r)) (h:=h) (fun _=>a)} :=
  (RI r).trans
    ((Equiv.embeddingCongr (𝓵 (Quotient r)) (Equiv.refl (Fin h))).trans
      ((Equiv.subtypeInjectiveEquivEmbedding _ _).symm.trans
        (Equiv.subtypeEquivRight (fun n=>by
          simp only [aW,𝒞,𝒥,true_and,
            qd]))))
@[simp] theorem Mz {ι:Type*} [Fintype ι] (r:Setoid ι) (h:ℕ) (a:ℤ)
    (b:{b // b∈eW (α:=Fin h) r}) (j:Fin (𝒣 (Quotient r))) :
    (jF r h a b).val j=
      Fw ⟨b.val,(nL r b.val).mp b.property⟩
        ((𝓵 (Quotient r)).symm j):=rfl
end LargePrimeGaps
end OAI
end
section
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
theorem G7 {ι α β:Type*} (b:ι → α) (f:α → β) (hf:𝒢 f) :
    Setoid.ker (f∘b)=Setoid.ker b:=by
  apply Setoid.ext
  intro i j
  exact hf.eq_iff
theorem NY {ι:Type*} [Fintype ι] (r:Setoid ι) :
    Setoid.ker (fun i=>(bT r i:ℤ))=r:=by
  have h:=G7 (bT r) (fun n:ℕ=>(n:ℤ)) (by intro m n hm; exact_mod_cast (show (m:ℤ)=(n:ℤ) from hm))
  exact h.trans (n6 r)
theorem OC {ι:Type*} [Fintype ι] (b c:ι → ℤ)
    (h:Setoid.ker b=Setoid.ker c):dM b=dM c:=by
  classical
  ext S
  simp only [dM,dK]
  have hc (i j:ι):b i=b j ↔ c i=c j:=by
    change (Setoid.ker b) i j ↔ (Setoid.ker c) i j
    rw [h]
  constructor <;> rintro ⟨hS,he⟩
  · exact ⟨hS,fun i hi j hj=>(hc i j).mp (he i hi j hj)⟩
  · exact ⟨hS,fun i hi j hj=>(hc i j).mpr (he i hi j hj)⟩
noncomputable def j4 {ι:Type*} [Fintype ι] (r:Setoid ι) :
    Finset (Finset ι):=dM (fun i=>(bT r i:ℤ))
theorem Et (X M:ℕ) (F:(Fin 0 → ℝ) → ℝ) (b:Fin 0 → ℕ) :
    aO X F M b=F 0:=by
  classical
  have h:𝓥 (fun i=>(M+b i).divisors)={(0:Fin 0 → ℕ)}:=by
    ext d
    simp [funext_iff]
  rw [aO,h,𝖒]
  simp only [aV,Fin.prod_univ_zero,one_mul]
  congr 1
  ext i
  exact Fin.elim0 i
theorem D7 {X M b:ℕ} (hX:2≤X) (hM:X<M+b)
    (hp:𝒯 (M+b)) (G:(Fin 1 → ℝ) → ℝ) {rho:ℝ}
    (i7:rho<1) (cD:eo G rho) :
    aO X G M (fun _=>b)=G 0:=by
  have ht:(fun _:Fin 1=>b)=Fin.snoc (0:Fin 0 → ℕ) b:=by ext i; fin_cases i; rfl
  rw [ht,xQ hX hM hp G i7 cD,Et]
  congr 1
theorem z5 {X M b Y:ℕ} (hX:2≤X) (hY:M+b≤Y) (RO:1≤Y) :
    theta (M+b)/𝒜 X≤𝒜 Y/𝒜 X:=by
  apply div_le_div_of_nonneg_right _ (b9 hX).le
  by_cases hp:𝒯 (M+b)
  · rw [theta,if_pos hp]
    exact 𝓋 (by exact_mod_cast hp.pos) (by exact_mod_cast hY)
  · rw [theta,if_neg hp]
    exact 𝒬 (by exact_mod_cast RO)
theorem Jm {X M b Y:ℕ} (hX:2≤X) (hM:X<M+b)
    (hY:M+b≤Y) (RO:1≤Y) (G:(Fin 1 → ℝ) → ℝ) {rho:ℝ}
    (i7:rho<1) (cD:eo G rho) (hG:G 0=1) :
    theta (M+b)/𝒜 X≤(𝒜 Y/𝒜 X)*aO X G M (fun _=>b)^2:=by
  by_cases hp:𝒯 (M+b)
  · rw [D7 hX hM hp G i7 cD,hG,one_pow,mul_one]
    exact z5 hX hY RO
  · rw [theta,if_neg hp,zero_div]
    exact mul_nonneg (div_nonneg (𝒬 (by exact_mod_cast RO))
      (b9 hX).le) (sq_nonneg _)
theorem G8 {α:Type*} [DecidableEq α]
    (B:Finset α) (f:α → ℝ) :
    (∑ b∈B,f b)^2=(∑ b∈B,f b^2)+∑ b∈B,∑ c∈B.erase b,f b*f c:=by
  rw [pow_two,𝔂,←𝒻]
  apply 𝒡 rfl
  intro b hb
  rw [←𝖓 B (fun c=>f b*f c) hb]
  ring
theorem LD {X M Y:ℕ} (hX:2≤X) (RO:1≤Y)
    (B:Finset ℕ) (hM:∀ b∈B,X<M+b) (hY:∀ b∈B,M+b≤Y)
    (G:(Fin 1 → ℝ) → ℝ) {rho:ℝ}
    (i7:rho<1) (cD:eo G rho) (hG:G 0=1) :
    detector X B M^2≤(𝒜 Y/𝒜 X)*detector X B M+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        aO X G M (fun _=>b)^2*aO X G M (fun _=>c)^2:=by
  classical
  let t:=fun b=>theta (M+b)/𝒜 X
  let q:=𝒜 Y/𝒜 X
  let D:=fun b=>aO X G M (fun _=>b)
  have ht (b:ℕ):0≤t b:=div_nonneg (theta_nonneg _) (b9 hX).le
  have hq:0≤q:=div_nonneg (𝒬 (by exact_mod_cast RO)) (b9 hX).le
  have he:detector X B M=∑ b∈B,t b:=by rw [detector,𝓊]
  have Oa (b:ℕ) (hb:b∈B):t b≤q:=z5 hX (hY b hb) RO
  have SI (b:ℕ) (hb:b∈B):t b≤q*(D b)^2 :=
    Jm hX (hM b hb) (hY b hb) RO G i7 cD hG
  rw [he,G8,𝒦,𝒦]
  apply add_le_add
  · apply 𝒨
    intro b hb
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (Oa b hb) (ht b)
  · apply 𝒨
    intro b hb
    rw [𝒦]
    apply 𝒨
    intro c hc
    have hcB:=Finset.mem_of_mem_erase hc
    have hh:=mul_le_mul (SI b hb) (SI c hcB) (ht c)
      (mul_nonneg hq (sq_nonneg (D b)))
    dsimp [q,D] at hh
    nlinarith
noncomputable def cW {n s h:ℕ} (p:Fin n → Fin s)
    (a:Fin s → ℕ) (u:Fin s → Fin h):Fin n → ℕ :=
  fun i=>a (p i)+(u (p i):ℕ)
theorem xT {n s h:ℕ} (p:Fin n → Fin s)
    (a:Fin s → ℕ) (u:Fin s → Fin h)
    (hu:u∈aW (fun j=>(a j:ℤ))) :
    dM (fun i=>(cW p a u i:ℤ))=
      dM (fun i=>((p i).val:ℤ)):=by
  apply OC
  apply Setoid.ext
  intro i j
  have hi:=(𝒞.mp hu).2
  change ((cW p a u i:ℤ)=(cW p a u j:ℤ)) ↔
    ((p i).val:ℤ)=((p j).val:ℤ)
  have he (i:Fin n):(cW p a u i:ℤ)=cw (fun j=>(a j:ℤ)) u (p i):=by
    simp only [cW,cw,𝓣]
  rw [he,he,hi.eq_iff]
  constructor
  · intro h; rw [h]
  · intro h; apply Fin.ext; exact_mod_cast h
theorem z6 {n s h:ℕ} (p:Fin n → Fin s)
    (hp:𝓨 p) (a:Fin s → ℕ) (u:Fin s → Fin h) :
    (𝒝.image fun i=>(cW p a u i:ℤ))=
      𝒝.image (cw (fun j=>(a j:ℤ)) u):=by
  classical
  ext x
  simp only [𝒱,𝒥,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨p i,by simp only [cw,cW,𝓣]⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩:=hp j
    exact ⟨i,by simp only [cw,cW,𝓣]⟩
theorem qg {n s:ℕ} (p:Fin n → Fin s)
    (hp:𝓨 p) :
    (∑ S∈dM (fun i=>((p i).val:ℤ)),(-1:ℤ)^S.card)=-(s:ℤ):=by
  classical
  rw [Pw]
  have he:(𝒝.image fun i=>((p i).val:ℤ))=
      𝒝.image (fun j:Fin s=>(j.val:ℤ)):=by
    ext x
    simp only [𝒱,𝒥,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨p i,rfl⟩
    · rintro ⟨j,rfl⟩; obtain ⟨i,rfl⟩:=hp j; exact ⟨i,rfl⟩
  rw [he,𝓘]
  · simp only [𝓁,𝓆]
  · intro i j hij; apply Fin.ext; exact_mod_cast (show (i.val:ℤ)=(j.val:ℤ) from hij)
theorem N4 {s h:ℕ} (a:Fin s → ℤ)
    (f g:(Fin s → Fin h) → ℂ) {L E:ℝ} (hL:0<L) (hE:0≤E)
    (herr:∀ u∈aW a,‖(L:ℂ)^s*f u-g u‖≤E) :
    ‖(∑ u∈aW a,f u)-(∑ u∈aW a,g u)/(L:ℂ)^s‖≤((h:ℝ)/L)^s*E:=by
  classical
  have hb:‖∑ u∈aW a,((L:ℂ)^s*f u-g u)‖≤(h:ℝ)^s*E:=by
    calc
      _ ≤ ∑ _u∈aW (h:=h) a,E:=norm_sum_le_of_le _ herr
      _ = ((aW (h:=h) a).card:ℝ)*E:=by simp
      _ ≤ (h:ℝ)^s*E:=by
        apply mul_le_mul_of_nonneg_right _ hE
        have hc:=𝓳 (show aW (h:=h) a⊆𝒝 from 𝔹 _)
        simpa only [𝓁,𝕮,𝓆,𝕶] using
          (show ((aW (h:=h) a).card:ℝ)≤(𝒣 (Fin s → Fin h):ℝ) from by exact_mod_cast hc)
  rw [𝓈,←𝒦] at hb
  have hLc:(L:ℂ)≠0:=by exact_mod_cast ne_of_gt hL
  have he:(∑ u∈aW a,f u)-(∑ u∈aW a,g u)/(L:ℂ)^s=
      ((L:ℂ)^s*(∑ u∈aW a,f u)-∑ u∈aW a,g u)/(L:ℂ)^s:=by
    field_simp [hLc]
  rw [he,norm_div,norm_pow,𝓃,𝒭,abs_of_pos hL]
  apply (div_le_iff₀ (pow_pos hL _)).mpr
  apply le_trans hb
  apply le_of_eq
  rw [div_pow]
  field_simp
theorem sI (s:ℕ) (H:ℕ → ℕ) (a:ℕ → Fin s → ℤ)
    (L E:ℕ → ℝ) (lam:ℝ)
    (f g:(X:ℕ) → (Fin s → Fin (H X)) → ℂ)
    (hL:∀ᶠ X in atTop,0<L X)
    (hHL:Tendsto (fun X=>(H X:ℝ)/L X) atTop (𝓝 lam))
    (hE:Tendsto E atTop (𝓝 0))
    (herr:∀ᶠ X in atTop,∀ u∈aW (a X),‖(L X:ℂ)^s*f X u-g X u‖≤E X) :
    Tendsto (fun X=>(∑ u∈aW (a X),f X u)-
      (∑ u∈aW (a X),g X u)/(L X:ℂ)^s) atTop (𝓝 0):=by
  apply squeeze_zero_norm' (a:=fun X=>((H X:ℝ)/L X)^s*|E X|)
  · filter_upwards [hL,herr] with X Qg hX
    exact N4 (a X) (f X) (g X) Qg (abs_nonneg _) (fun u hu =>
      (hX u hu).trans (le_abs_self _))
  · simpa only [abs_zero,mul_zero] using (hHL.pow s).mul hE.abs
theorem wM {s h K:ℕ} (a:Fin s → ℕ) (ha:∀ j,a j≤K*h) :
    nI (h:=h) (fun j=>(a j:ℤ)) ((K+1)*h):=by
  intro u i j
  dsimp [cw]
  have hi:=(u i).isLt
  have hj:=(u j).isLt
  have hai:=ha i
  have haj:=ha j
  have hk:K*h+h=(K+1)*h:=by ring
  omega
theorem tJ {n s K:ℕ} {lam:ℝ} (c8:0<lam)
    (p:Fin (n+1) → Fin s) (hp:𝓨 p)
    (a:ℕ → Fin s → ℕ)
    (ha:∀ᶠ X:ℕ in atTop,∀ j,a X j≤K*aD lam X)
    (F:(Fin (n+1) → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (qG:rho<1) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+1))=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ u∈aW (h:=aD lam X) (fun j=>(a X j:ℤ)),
      (average X (fun m=>aO X F m (cW p (a X) u)):ℂ)) atTop
      (𝓝 ((lam:ℂ)^s*dD
        (bU (aR (Fin (n+1)))
          (fun v=>(F v.ofLp:ℂ)) hF hFs) (dM (fun i=>((p i).val:ℤ))))):=by
  classical
  let B:=dM (fun i=>((p i).val:ℤ))
  let c:=dD (bU (aR (Fin (n+1)))
    (fun v=>(F v.ofLp:ℂ)) hF hFs) B
  let H:=aD lam
  let az:=fun X j=>(a X j:ℤ)
  let f:=fun X (u:Fin s → Fin (H X)) =>
    (average X (fun m=>aO X F m (cW p (a X) u)):ℂ)
  let g:=fun X (u:Fin s → Fin (H X)) =>
    (g9 (𝒝.image (cw (az X) u)):ℂ)*c
  obtain ⟨E,hE,herr⟩:=wY F rho i7 qG cD
    hF hFs M hM hbound B (Dr _) s 2 (by omega)
    (qg p hp)
  have TU:∀ᶠ X in atTop,∀ u∈aW (az X),
      ‖(𝒜 X:ℂ)^s*f X u-g X u‖≤E X:=by
    filter_upwards [herr,ha,n5 c8.le (2*(K+1))]
      with X hX haX TJ
    intro u hu
    have hb (i:Fin (n+1)):cW p (a X) u i≤(K+1)*H X:=by
      have hi:=(u (p i)).isLt
      have hh:=haX (p i)
      dsimp [H] at hi
      dsimp [cW,H]
      rw [Ĵ,one_mul]
      omega
    have hz:=hX (cW p (a X) u) (xT p (a X) u hu)
       ((K+1)*H X) hb (by simpa only [ĭ] using TJ)
    rw [z6 p hp] at hz
    exact hz
  have hL:∀ᶠ X:ℕ in atTop,0<𝒜 X:=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact b9 hX
  have hHL:=oP c8.le
  have he:=sI s H az (fun X=>𝒜 X) E lam f g hL hHL hE TU
  have Uv:Tendsto (fun X=>i9 (h:=H X) (az X)) atTop (𝓝 1):=by
    apply p9 s (K:=K+1) (by omega) H az (lH c8)
    filter_upwards [ha] with X hX
    exact wM (a X) hX
  have hmain:Tendsto (fun X=>(∑ u∈aW (az X),g X u)/(𝒜 X:ℂ)^s)
      atTop (𝓝 ((lam:ℂ)^s*c)):=by
    have hh:=((𝓼.continuousAt.tendsto.comp hHL).pow s).mul
      (𝓼.continuousAt.tendsto.comp Uv)
    have hh':=hh.mul_const c
    simp only [𝕜,mul_one] at hh'
    apply hh'.congr'
    filter_upwards [hL,(lH c8).eventually_ge_atTop 1] with X Qg Uh
    have Ww:((H X:ℕ):ℂ)≠0:=by exact_mod_cast (show H X≠0 by dsimp [H]; omega)
    have Xc:(𝒜 X:ℂ)≠0:=by exact_mod_cast ne_of_gt Qg
    change (((H X:ℝ)/(𝒜 X):ℝ):ℂ)^s * (i9 (h:=H X) (az X):ℂ)*c =
      (∑ u∈aW (az X),g X u)/(𝒜 X:ℂ)^s
    simp only [g,←𝓛,←𝓉,i9, 𝔁,𝓷,𝓀]
    rw [div_pow]
    field_simp
  have h:=he.add hmain
  simp only [sub_add_cancel,zero_add] at h
  exact h
theorem Rh {X:ℕ} (f g:ℕ → ℝ)
    (h:∀ m∈𝒩 X (2*X),f m≤g m):average X f≤average X g:=by
  exact div_le_div_of_nonneg_right (𝒨 h) (𝒲 X)
theorem T9 (X:ℕ) (f g:ℕ → ℝ) :
    average X (fun m=>f m+g m)=average X f+average X g:=by
  rw [average,𝒻,add_div]
  rfl
theorem kJ (X:ℕ) (c:ℝ) (f:ℕ → ℝ) :
    average X (fun m=>c*f m)=c*average X f:=by
  simp only [average,←𝒦,mul_div_assoc]
theorem iW {α:Type*} (X:ℕ) (S:Finset α) (f:α → ℕ → ℝ) :
    average X (fun m=>∑ i∈S,f i m)=∑ i∈S,average X (f i):=by
  unfold average
  rw [𝓏,𝓊]
end LargePrimeGaps
end OAI
end
section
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
theorem Kr {s K:ℕ} {lam:ℝ} (c8:0<lam)
    (a:ℕ → Fin s → ℕ)
    (ha:∀ᶠ X:ℕ in atTop,∀ j,a X j≤K*aD lam X) (c:ℂ) :
    Tendsto (fun X:ℕ =>
      (∑ u∈aW (h:=aD lam X) (fun j=>(a X j:ℤ)),
        (g9 (𝒝.image (cw (fun j=>(a X j:ℤ)) u)):ℂ)*c)/
        (𝒜 X:ℂ)^s) atTop (𝓝 ((lam:ℂ)^s*c)):=by
  classical
  let H:=aD lam
  let az:=fun X j=>(a X j:ℤ)
  have hL:∀ᶠ X:ℕ in atTop,0<𝒜 X:=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact b9 hX
  have hHL:=oP c8.le
  have Uv:Tendsto (fun X=>i9 (h:=H X) (az X)) atTop (𝓝 1):=by
    apply p9 s (K:=K+1) (by omega) H az (lH c8)
    filter_upwards [ha] with X hX
    exact wM (a X) hX
  have hh:=((𝓼.continuousAt.tendsto.comp hHL).pow s).mul
    (𝓼.continuousAt.tendsto.comp Uv)
  have hh':=hh.mul_const c
  simp only [𝕜,mul_one] at hh'
  apply hh'.congr'
  filter_upwards [hL,(lH c8).eventually_ge_atTop 1] with X Qg Uh
  have Ww:((H X:ℕ):ℂ)≠0:=by exact_mod_cast (show H X≠0 by dsimp [H]; omega)
  have Xc:(𝒜 X:ℂ)≠0:=by exact_mod_cast ne_of_gt Qg
  change (((H X:ℝ)/(𝒜 X):ℝ):ℂ)^s * (i9 (h:=H X) (az X):ℂ)*c = _
  simp only [←𝓛,←𝓉,i9, 𝔁,𝓷,𝓀]
  dsimp only [az,H]
  dsimp only [H] at Ww
  rw [div_pow]
  field_simp [Ww]
theorem R5 {s h:ℕ} (a:Fin (s+1) → ℕ) (u:Fin (s+1) → Fin h)
    (hu:u∈aW (fun j=>(a j:ℤ))) :
    (fun j:Fin s=>u j.castSucc)∈aW (fun j:Fin s=>(a j.castSucc:ℤ)):=by
  classical
  simp only [aW,𝒞,𝒥,true_and] at hu ⊢
  exact hu.comp (Fin.castSucc_injective s)
theorem LG {n s h:ℕ} (p:Fin n → Fin s)
    (a:Fin (s+1) → ℕ) (u:Fin (s+1) → Fin h)
    (hu:u∈aW (fun j=>(a j:ℤ))) (i:Fin n) :
    cW p (fun j=>a j.castSucc) (fun j=>u j.castSucc) i≠
      a (Fin.last s)+(u (Fin.last s):ℕ):=by
  intro he
  have hj:cw (fun j=>(a j:ℤ)) u (p i).castSucc=
      cw (fun j=>(a j:ℤ)) u (Fin.last s):=by
    dsimp only [cW] at he
    dsimp only [cw]
    exact_mod_cast he
  have hi:=(𝒞.mp hu).2 hj
  exact Fin.castSucc_ne_last (p i) hi
theorem D8 {n s h:ℕ} (p:Fin n → Fin s)
    (hp:𝓨 p) (a:Fin (s+1) → ℕ) (u:Fin (s+1) → Fin h) :
    insert ((a (Fin.last s)+(u (Fin.last s):ℕ):ℕ):ℤ)
      (𝒝.image fun i=>(cW p (fun j=>a j.castSucc)
        (fun j=>u j.castSucc) i:ℤ))=
      𝒝.image (cw (fun j=>(a j:ℤ)) u):=by
  classical
  rw [z6 p hp]
  ext x
  simp only [𝕇,𝒱,𝒥,true_and]
  constructor
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨Fin.last s,by simp only [cw,𝓣]⟩
    · exact ⟨j.castSucc,rfl⟩
  · rintro ⟨j,rfl⟩
    cases j using Fin.lastCases with
    | last=>left; simp only [cw,𝓣]
    | cast j=>exact Or.inr ⟨j,rfl⟩
theorem wN (k6:dQ) {n s K:ℕ}
    {lam:ℝ} (c8:0<lam) (p:Fin n → Fin s) (hp:𝓨 p)
    (a:ℕ → Fin (s+1) → ℕ)
    (ha:∀ᶠ X:ℕ in atTop,∀ j,a X j≤K*aD lam X)
    (F:(Fin n → ℝ) → ℝ) (rho:ℝ)
    (i7:0≤rho) (jZ:rho<1/2) (cD:eo F rho)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)))
    (M:ℝ) (hM:0≤M) (hbound:∀ v,(∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X:ℕ=>∑ u∈aW (h:=aD lam X) (fun j=>(a X j:ℤ)),
      (average X (fun m=>aO X F m
        (cW p (fun j=>a X j.castSucc) (fun j=>u j.castSucc))*
        theta (m+(a X (Fin.last s)+(u (Fin.last s):ℕ)))):ℂ)/(𝒜 X:ℂ)) atTop
      (𝓝 ((lam:ℂ)^(s+1)*dD
        (bU (aR (Fin n))
          (fun v=>(F v.ofLp:ℂ)) hF hFs) (dM (fun i=>((p i).val:ℤ))))):=by
  classical
  let B:=dM (fun i=>((p i).val:ℤ))
  let c:=dD (bU (aR (Fin n))
    (fun v=>(F v.ofLp:ℂ)) hF hFs) B
  let H:=aD lam
  let az:=fun X j=>(a X j:ℤ)
  let f:=fun X (u:Fin (s+1) → Fin (H X)) =>
    (average X (fun m=>aO X F m
      (cW p (fun j=>a X j.castSucc) (fun j=>u j.castSucc))*
      theta (m+(a X (Fin.last s)+(u (Fin.last s):ℕ)))):ℂ)/(𝒜 X:ℂ)
  let g:=fun X (u:Fin (s+1) → Fin (H X)) =>
    (g9 (𝒝.image (cw (az X) u)):ℂ)*c
  have hD:(0:ℝ)<(K+1:ℕ)*lam:=mul_pos (by positivity) c8
  have hH:∀ᶠ X:ℕ in atTop,(((K+1)*H X:ℕ):ℝ)≤((K+1:ℕ):ℝ)*lam*(𝒜 X)^(1:ℝ):=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    simpa only [𝔃,𝓩,mul_assoc] using
      mul_le_mul_of_nonneg_left (kF c8.le hX) (𝒲 (K+1))
  obtain ⟨E,hE,herr⟩:=zV k6 F rho i7 jZ cD
    hF hFs M hM hbound B (Dr _) s 2 (by omega)
    (qg p hp) (fun X=>(K+1)*H X) hD hH
  have hL:∀ᶠ X:ℕ in atTop,0<𝒜 X:=by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact b9 hX
  have TU:∀ᶠ X in atTop,∀ u∈aW (az X),
      ‖(𝒜 X:ℂ)^(s+1)*f X u-g X u‖≤E X:=by
    filter_upwards [herr,ha,hL,n5 c8.le (2*(K+1))]
      with X hX haX Qg TJ
    intro u hu
    have hb (j:Fin (s+1)):a X j+(u j:ℕ)≤(K+1)*H X:=by
      have hi:=(u j).isLt
      have hh:=haX j
      dsimp [H] at hi
      dsimp [H]
      rw [Ĵ,one_mul]
      omega
    have hz:=hX (cW p (fun j=>a X j.castSucc) (fun j=>u j.castSucc))
      (xT p _ _ (R5 (a X) u hu))
      (a X (Fin.last s)+(u (Fin.last s):ℕ)) (hb (Fin.last s))
      (LG p (a X) u hu) ((K+1)*H X)
      (fun i=>hb (p i).castSucc) (hb (Fin.last s))
      (by simpa only [ĭ] using TJ)
    rw [D8 p hp] at hz
    have Xc:(𝒜 X:ℂ)≠0:=by exact_mod_cast ne_of_gt Qg
    convert hz using 1
    dsimp [f,g,c,az]
    congr 1
    rw [pow_succ]
    field_simp
  have he:=sI (s+1) H az (fun X=>𝒜 X) E lam f g
    hL (oP c8.le) hE TU
  have hmain:Tendsto (fun X=>(∑ u∈aW (az X),g X u)/(𝒜 X:ℂ)^(s+1))
      atTop (𝓝 ((lam:ℂ)^(s+1)*c)):=by
    simpa only [g,az,H,←𝓛] using Kr c8 a ha c
  have hh:=he.add hmain
  simp only [sub_add_cancel,zero_add] at hh
  exact hh
noncomputable def iF {ι:Type*} [Fintype ι] (r:Setoid ι) :
    ι → Fin (𝒣 (Quotient r)) :=
  fun i=>𝓵 (Quotient r) (Quotient.mk r i)
theorem k4 {ι:Type*} [Fintype ι] (r:Setoid ι) :
    𝓨 (iF r):=by
  intro j
  obtain ⟨i,hi⟩:=Quotient.mk_surjective ((𝓵 (Quotient r)).symm j)
  refine ⟨i,?_⟩
  simp only [iF,hi,Equiv.apply_symm_apply]
theorem j5 {n:ℕ} (r:Setoid (Fin n)) (h a:ℕ)
    (b:{b // b∈eW (α:=Fin h) r}) :
    cW (iF r) (fun _=>a)
      (jF r h a b).val=(fun i=>a+(b.val i:ℕ)):=by
  funext i
  simp only [cW,iF,Mz,Equiv.symm_apply_apply]
  rfl
def bR {n:ℕ} (e:Equiv.Perm (Fin n)):Fin (n+n) → Fin n:=Fin.append id e
theorem wO {n:ℕ} (e:Equiv.Perm (Fin n)) (r:Fin n) {K:Type*} [AddCommMonoid K]
    (w:Fin (n+n) → K) :
    (∑ i∈𝒝.filter (fun i=>bR e i=r),w i)=w (r.castAdd n)+w ((e.symm r).natAdd n):=by
  classical
  rw [𝒺,Fin.sum_univ_add]
  simp [bR,←Equiv.eq_symm_apply]
@[simp] theorem vh {n:ℕ} (e:Equiv.Perm (Fin n)) (r:Fin n) :
    (𝒝.filter fun i=>bR e i=r).card=2:=by
  simpa using wO e r (fun _=>(1:ℕ))
theorem qM {n:ℕ} (e:Equiv.Perm (Fin n)) (r:Fin n) :
    @Finset.filter (Fin (n+n)) (fun i=>bR e i=r)
      (fun _=>Classical.propDecidable _) 𝒝 =
      𝒝.filter (fun i=>bR e i=r):=by
  ext i
  simp only [𝒞,𝒥,true_and]
theorem OD {n:ℕ} (e:Equiv.Perm (Fin n)) (w:Fin (n+n) → ℂ) :
    gJ (cP (bR e) 𝒝) w =
      (∏ i,w i)*(∏ i:Fin n,(w (i.castAdd n)+w ((e.symm i).natAdd n))⁻¹):=by
  rw [u7 (bR e) 𝒝 (fun i=>𝒥 _) (by
    intro r _
    rw [qM,vh])]
  simp only [qM,vh,Finset.filter_true,
    wO]
noncomputable def l7 {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n):EuclideanSpace ℝ (Fin (n+n)) :=
  EuclideanSpace.single (i.castAdd n) 1+EuclideanSpace.single ((e.symm i).natAdd n) 1
theorem BL {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n) (u:EuclideanSpace ℝ (Fin (n+n))) :
    cO (aR (Fin (n+n))) (l7 e i) u =
      cV (u (i.castAdd n))+cV (u ((e.symm i).natAdd n)):=by
  unfold l7
  simp only [cO,map_add,inner_add_right,Complex.ofReal_add,
    oq]
  simp [cV,EuclideanSpace.inner_single_right]
  ring
theorem P7 {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n) :
    0<aR (Fin (n+n)) (l7 e i):=by
  have h:=congrArg Ī (BL e i 0)
  simp only [Er,ċ,Qj] at h
  rw [h]
  norm_num
theorem qN {n:ℕ} (e:Equiv.Perm (Fin n)) (y:Fin n → ℝ) :
    (jt (l7 e) y).ofLp=Fin.append y (y ∘ e):=by
  classical
  ext i
  cases i using Fin.addCases with
  | left i=>simp [jt,l7,WithLp.ofLp_sum,𝔩,
      smul_eq_mul,Pi.single_apply,𝒻,z4]
  | right i =>
    have he (x:Fin n):i=e.symm x ↔ x=e i:=by
      constructor
      · intro h; rw [h]; simp
      · intro h; rw [h]; simp
    simp [jt,l7,WithLp.ofLp_sum,𝔩,
      smul_eq_mul,Pi.single_apply,𝒻,NV,he]
theorem xW {n:ℕ} (e:Equiv.Perm (Fin n))
    (F:EuclideanSpace ℝ (Fin (n+n)) → ℂ) (hF:HasCompactSupport F) (hFs:ContDiff ℝ ∞ F) :
    dD (bU (aR (Fin (n+n))) F hF hFs)
      (cP (bR e) 𝒝) =
      ∫ y,dL (e9 (Fin (n+n))) F (jt (l7 e) y)
        ∂c9 (Fin n):=by
  rw [←pD (aR (Fin (n+n)))
    (e9 (Fin (n+n))) F hF hFs (l7 e) (P7 e)]
  unfold dD
  apply integral_congr_ae
  filter_upwards [] with u
  rw [eD,OD,lD]
  simp only [BL,mul_assoc]
theorem diagonal {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f)
    (hsupp:tsupport f ⊆ aP n tau)
    (hF:HasCompactSupport (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
      (aE (tau+tau) (aY f f) v.ofLp:ℂ)))
    (hFs:ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
      (aE (tau+tau) (aY f f) v.ofLp:ℂ))) :
    dD (bU (aR (Fin (n+n)))
      (fun v=>(aE (tau+tau) (aY f f) v.ofLp:ℂ)) hF hFs)
      (cP (bR (Equiv.refl _)) 𝒝) = (fG f:ℂ):=by
  rw [xW]
  have he:(∫ y,dL (e9 (Fin (n+n)))
      (fun v:EuclideanSpace ℝ (Fin (n+n)) =>
        (aE (tau+tau) (aY f f) v.ofLp:ℂ)) (jt (l7 (Equiv.refl _)) y)
      ∂c9 (Fin n)) =
      ∫ y,(f y^2:ℂ) ∂c9 (Fin n):=by
    apply integral_congr_ae
    rw [jh]
    filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕪 (fun _ _=>measurableSet_Ioi))] with y hy
    rw [m7 (tau+tau) (aY f f)
      (bF f f hf hf) (bZ f f hfs hfs)
      (d9 f f hsupp hsupp)]
    · rw [qN,jN,pow_two]
      simp only [𝒾,Equiv.coe_refl,Function.comp_id]
    · intro i
      rw [qN]
      cases i using Fin.addCases with
      | left i=>simpa using (hy i (𝔐 i)).le
      | right i=>simpa using (hy i (𝔐 i)).le
  rw [he]
  simp_rw [←𝓷]
  rw [integral_complex_ofReal,jh]
  congr 1
  unfold fG
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hfz:f y=0:=by
    by_contra hne
    exact hy (fun i _=>(hsupp (subset_tsupport f hne)).1 i)
  simp [hfz]
end LargePrimeGaps
end OAI
end
section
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
theorem g6 {n:ℕ} (F:(Fin n → ℝ) → ℝ) (hF:HasCompactSupport F) :
    HasCompactSupport (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)) :=
  (hF.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding).comp_left
    𝒹
theorem iQ {n:ℕ} (F:(Fin n → ℝ) → ℝ) (hF:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun v:EuclideanSpace ℝ (Fin n)=>(F v.ofLp:ℂ)) :=
  𝔆.contDiff.comp (hF.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff)
theorem yA {n:ℕ} (f:(Fin (n+1) → ℝ) → ℝ)
    (hf:HasCompactSupport f) (hfs:ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f8 f):=by
  let K:=(fun v:Fin (n+1) → ℝ => -v (Fin.last n)) '' tsupport f
  have hK:IsCompact K:=hf.isCompact.image (continuous_apply _ |>.neg)
  let g:(Fin n → ℝ) → ℝ → ℝ:=fun t u=>f (Fin.snoc t (-u))
  have hgs:∀ t u,t∈(ļ:Set (Fin n → ℝ)) → u∉K → g t u=0:=by
    intro t u _ hu
    by_contra hn
    apply hu
    refine ⟨Fin.snoc t (-u),subset_tsupport f hn,?_⟩
    simp
  have hsm:ContDiff ℝ ∞ (fun p:(Fin n → ℝ) × ℝ=>(Fin.snoc p.1 (-p.2):Fin (n+1) → ℝ)):=by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.lastCases with
    | last=>simpa using contDiff_snd.neg
    | cast i=>simpa [𝒷] using (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hh:=MeasureTheory.contDiffOn_convolution_right_with_param
    (μ:=volume) (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ hK hgs
    (f:=fun _:ℝ=>(1:ℝ)) (continuous_const.locallyIntegrable) (hfs.comp hsm).contDiffOn
  have hg:ContDiff ℝ ∞ (fun p:(Fin n → ℝ) × ℝ =>
      ((fun _:ℝ=>(1:ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] g p.1) p.2):=by
    rwa [Set.univ_prod_univ,contDiffOn_univ] at hh
  have H:=hg.comp (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ))))
  change ContDiff ℝ ∞ (fun x=>∫ t:ℝ,f (Fin.snoc x t))
  simpa only [𝒷,convolution_def,ContinuousLinearMap.mul_apply',one_mul,
    zero_sub,g,neg_neg,f8,id_eq] using H
theorem pL {n:ℕ} (f:(Fin (n+1) → ℝ) → ℝ)
    (hf:HasCompactSupport f) :
    tsupport (f8 f) ⊆
      (fun v:Fin (n+1) → ℝ=>fun i:Fin n=>v i.castSucc) '' tsupport f:=by
  have hk:=hf.isCompact.image (continuous_pi (fun i:Fin n=>continuous_apply i.castSucc))
  apply closure_minimal _ hk.isClosed
  intro t ht
  by_contra hn
  apply ht
  unfold f8
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  by_contra hfu
  exact hn ⟨Fin.snoc t u,subset_tsupport f hfu,by ext i; simp⟩
theorem wQ {n:ℕ} (f:(Fin (n+1) → ℝ) → ℝ)
    (hf:HasCompactSupport f):HasCompactSupport (f8 f):=by
  exact (hf.isCompact.image (continuous_pi (fun i:Fin n=>continuous_apply i.castSucc))).of_isClosed_subset
    (isClosed_tsupport _) (pL f hf)
theorem lN {n:ℕ} {tau:ℝ}
    (f:(Fin (n+1) → ℝ) → ℝ) (hf:HasCompactSupport f)
    (hs:tsupport f⊆aP (n+1) tau) :
    tsupport (f8 f) ⊆aP n tau:=by
  intro t ht
  obtain ⟨v,hv,rfl⟩:=pL f hf ht
  have hv':=hs hv
  refine ⟨fun i=>hv'.1 i.castSucc,?_⟩
  have hh:qB v=qB (fun i:Fin n=>v i.castSucc)+v (Fin.last n):=by
    exact Fin.sum_univ_castSucc (fun i=>v i)
  have hp:=hv'.1 (Fin.last n)
  linarith [hv'.2]
theorem M7 {n:ℕ} (v:Fin n → ℝ) :
    Measure.pi (fun i=>volume.restrict (Ici (v i)))=volume.restrict (Ici v):=by
  rw [←Measure.restrict_pi_pi]
  congr 1
  ext x
  simp
theorem RK {n:ℕ} (v:Fin (n+1) → ℝ)
    (f:(Fin (n+1) → ℝ) → ℝ) (hf:IntegrableOn f (Ici v)) :
    (∫ x in Ici v,f x)=∫ y in Ici (fun i:Fin n=>v i.castSucc),
      ∫ a in Ici (v (Fin.last n)),f (Fin.snoc y a):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) (Fin.last n)
  have hm:=measurePreserving_piFinSuccAbove
    (fun i:Fin (n+1)=>volume.restrict (Ici (v i))) (Fin.last n)
  have he:∀ p:ℝ × (Fin n → ℝ),e.symm p=Fin.snoc p.2 p.1:=by
    intro p
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hfi:Integrable f (Measure.pi (fun i=>volume.restrict (Ici (v i)))):=by
    rw [M7]
    exact hf
  have hh:=hm.symm.integral_comp' f
  have hi:=(hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hfi
  dsimp only [e] at he
  simp only [Fin.succAbove_last_apply,he,𝒷,M7] at hh hi
  rw [←hh]
  exact integral_prod_symm _ hi
theorem Ec {n:ℕ} {tau:ℝ}
    (f:(Fin (n+1) → ℝ) → ℝ) (hf:HasCompactSupport f)
    (hfs:ContDiff ℝ ∞ f) (hs:tsupport f⊆aP (n+1) tau)
    (v:Fin n → ℝ) (hv:∀ i,0≤v i) :
    aE tau f (Fin.snoc v 0)=aE tau (f8 f) v:=by
  have hs':=lN f hf hs
  rw [fF tau f hs,fF tau _ hs' _ hv]
  · rw [RK _ _ (hfs.continuous.integrable_of_hasCompactSupport hf).integrableOn]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    exact (vX (fun _ h=>(hs (subset_tsupport f h)).1) t).symm
  · intro i
    cases i using Fin.lastCases <;> simp [hv]
end LargePrimeGaps
end OAI
end
end
section
open Finset Filter MeasureTheory
open scoped Topology ContDiff Classical
noncomputable section
namespace OAI.LargePrimeGaps

set_option maxHeartbeats 800000 in
lemma short_guard :
    ∃ w : (Fin 1 → ℝ) → ℝ, HasCompactSupport w ∧ ContDiff ℝ ∞ w ∧
      tsupport w ⊆ aP 1 0.24 ∧ aE 0.24 w 0 = 1 ∧ fG w ≤ 5 := by
  let b : ContDiffBump (0.12:ℝ) := ⟨0.1,0.11,by norm_num,by norm_num⟩
  let F := fun v : Fin 1 → ℝ => b (v 0)
  have hs : ContDiff ℝ ∞ F := b.contDiff.comp (contDiff_apply ℝ ℝ (0:Fin 1))
  have hsub : tsupport F ⊆ Set.Icc (fun _ => (0.01:ℝ)) (fun _ => 0.23) := by
    apply closure_minimal _ isClosed_Icc
    intro v hv
    have hl : |v 0 - 0.12| < 0.11 := by
      by_contra! hh
      exact hv (b.zero_of_le_dist (by rw [Real.dist_eq]; exact hh))
    rw [abs_lt] at hl
    constructor <;> intro i <;> fin_cases i <;> dsimp <;> linarith
  have hc : HasCompactSupport F := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub
  have ht : tsupport F ⊆ aP 1 0.24 := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := hsub hv
    simp only [aP,Set.mem_ofPred_eq,qB,Fin.sum_univ_one]
    exact ⟨fun i => lt_of_lt_of_le (by norm_num : (0:ℝ)<0.01) (h₁ i),
      lt_of_le_of_lt (h₂ 0) (by norm_num : (0.23:ℝ)<0.24)⟩
  let A := ∫ v, F v
  have ha : 1/5 ≤ A := by
    let s := Set.Icc (fun _ : Fin 1 => (0.02:ℝ)) (fun _ => 0.22)
    have he : ∀ v ∈ s, F v = 1 := by
      intro v hv
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      have h₁ : 0.02 ≤ v 0 := hv.1 0
      have h₂ : v 0 ≤ 0.22 := hv.2 0
      change _ ∧ _ ≤ (0.1:ℝ)
      constructor <;> norm_num [b] <;> linarith
    calc
      1/5 = ∫ _ : Fin 1 → ℝ in s, (1:ℝ) := by
        rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc_pi_toReal (by intro i; norm_num)]
        norm_num [Fin.prod_univ_one]
      _ = ∫ v in s, F v := setIntegral_congr_fun measurableSet_Icc (fun v hv => (he v hv).symm)
      _ ≤ A := setIntegral_le_integral (hs.continuous.integrable_of_hasCompactSupport hc)
        (Eventually.of_forall (fun v => b.nonneg' (v 0)))
  have hA : 0 < A := by linarith
  let w := fun v => F v / A
  have hw : HasCompactSupport w := hc.comp_left (g:=fun x:ℝ=>x/A) (by simp)
  have hws : ContDiff ℝ ∞ w := hs.div_const A
  have hwt : tsupport w ⊆ aP 1 0.24 :=
    (tsupport_comp_subset (g:=fun x:ℝ=>x/A) (by simp) F).trans ht
  have h1 : (∫ v, w v) = 1 := by unfold w; rw [integral_div]; exact div_self hA.ne'
  refine ⟨w,hw,hws,hwt,?_,?_⟩
  · rw [fF _ _ hwt 0 (fun _ => le_rfl),setIntegral_eq_integral_of_forall_compl_eq_zero,h1]
    intro v hv
    by_contra hne
    exact hv (fun i => ((hwt (subset_tsupport w hne)).1 i).le)
  · have hw2 : HasCompactSupport (fun v => w v ^ 2) :=
      hw.comp_left (g:=fun x : ℝ => x^2) (by norm_num)
    calc
      fG w ≤ ∫ v, 5 * w v := by
        apply integral_mono ((hws.continuous.pow 2).integrable_of_hasCompactSupport hw2)
          ((hws.continuous.integrable_of_hasCompactSupport hw).const_mul 5)
        intro v
        have hl : 0 ≤ w v := div_nonneg b.nonneg hA.le
        have hu : w v ≤ 5 := (div_le_iff₀ hA).mpr ((show F v ≤ 1 from b.le_one).trans (by linarith))
        change w v ^ 2 ≤ 5 * w v
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hu hl
      _ = 5 := by rw [integral_const_mul,h1,mul_one]
end OAI.LargePrimeGaps
end
end
end BFM_H3

/-! ## 一维权函数

用支撑互不相交的两个缩放副本取平均，使 ∫ x g(x)² dx 减半而保持 ∫ g 不变。
最后选择组大小 J 并缩放，使 ∫ g² = 1 且 (∫ g)² = 1/(1000 J)。 -/

namespace Tri
open Filter MeasureTheory Finset
open scoped ContDiff Topology
noncomputable section

def moment (g : ℝ → ℝ) := ∫ x, x * g x ^ 2

structure Shape (g : ℝ → ℝ) (s : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  nn : ∀ x, 0 ≤ g x
  band : ∃ a > 0, ∀ x, g x ≠ 0 → a ≤ x ∧ x ≤ s

lemma Shape.sub {g s} (h : Shape g s) : tsupport g ⊆ Set.Ioc 0 s := by
  obtain ⟨a,ha,hg⟩ := h.band
  have hs : tsupport g ⊆ Set.Icc a s := closure_minimal (fun x hx => hg x hx) isClosed_Icc
  exact fun x hx => ⟨ha.trans_le (hs hx).1, (hs hx).2⟩

lemma Shape.compact {g s} (h : Shape g s) : HasCompactSupport g :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.sub.trans Set.Ioc_subset_Icc_self)

lemma Shape.int {g s} (h : Shape g s) : Integrable g :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

lemma Shape.sqComp {g s} (h : Shape g s) : HasCompactSupport (fun x => g x ^ 2) :=
  h.compact.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

lemma Shape.intM {g s} (h : Shape g s) : Integrable (fun x => x * g x ^ 2) := by
  have hc : HasCompactSupport (fun x => x * g x ^ 2) :=
    h.sqComp.isCompact.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
  have hd : Continuous (fun x => x * g x ^ 2) := continuous_id.mul (h.smooth.continuous.pow 2)
  exact hd.integrable_of_hasCompactSupport hc

def dil (g : ℝ → ℝ) (d x : ℝ) := g (x / d) / d

lemma dil_shape {g : ℝ → ℝ} (h : Shape g 1) {d : ℝ} (hd : 0 < d) :
    Shape (dil g d) d := by
  obtain ⟨a, ha, hsub⟩ := h.band
  refine ⟨(h.smooth.comp (contDiff_id.div_const d)).div_const d,
    fun x => div_nonneg (h.nn _) hd.le, a*d, by positivity, fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hsub (x/d) (fun hz => hx (by simp [dil,hz]))
  exact ⟨(le_div_iff₀ hd).mp h₁, by simpa using (div_le_iff₀ hd).mp h₂⟩

lemma dil_int (g : ℝ → ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ x, dil g d x) = ∫ x, g x := by
  unfold dil
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hd, smul_eq_mul]
  field_simp

lemma dil_moment (g : ℝ → ℝ) {d : ℝ} (hd : 0 < d) :
    moment (dil g d) = moment g := by
  rw [moment,moment,← dil_int (fun x => x * g x ^ 2) hd]
  apply integral_congr_ae
  filter_upwards with x
  unfold dil
  ring

lemma initShape : ∃ g, Shape g 1 ∧ (∫ x, g x) = 1 := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have hb : Shape b 1 := by
    refine ⟨b.contDiff,b.nonneg',1/4,by norm_num,fun x hx => ?_⟩
    have hl : |x - 1/2| < 1/4 := by
      by_contra! hn
      exact hx (b.zero_of_le_dist (by rw [Real.dist_eq]; exact hn))
    rw [abs_lt] at hl
    constructor <;> linarith
  have hi : 0 < ∫ x, b x := integral_pos_of_integrable_nonneg_nonzero
    hb.smooth.continuous hb.int hb.nn (x := 1/2) (by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; norm_num)
  refine ⟨fun x => b x / (∫ t, b t),⟨hb.smooth.div_const _,
    fun x => div_nonneg (hb.nn _) hi.le,?_⟩,?_⟩
  · obtain ⟨a,ha,h⟩ := hb.band
    exact ⟨a,ha,fun x hx => h x (fun hz => hx (by simp [hz]))⟩
  · rw [integral_div, div_self hi.ne']

/-- 对两个互不相交的缩放副本取平均，保持积分并使一阶矩减半。 -/
lemma halve {g : ℝ → ℝ} (hg : Shape g 1) (hi : (∫ x, g x) = 1) :
    ∃ f, Shape f 1 ∧ (∫ x, f x) = 1 ∧ moment f = moment g / 2 := by
  obtain ⟨a,ha,h⟩ := hg.band
  let d := min (a/2) 1
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := min_le_right _ _
  have hda : d < a := (min_le_left _ _).trans_lt (by linarith)
  have hj := dil_shape hg hd
  obtain ⟨b,hb,k⟩ := hj.band
  refine ⟨fun x => (g x + dil g d x) / 2,
    ⟨(hg.smooth.add hj.smooth).div_const _, fun x =>
      div_nonneg (add_nonneg (hg.nn _) (hj.nn _)) (by norm_num),
      min a b,by positivity,?_⟩,?_,?_⟩
  · intro x hx
    by_cases he : g x = 0
    · obtain ⟨hl,hu⟩ := k x (fun hz => hx (by simp [hz,he]))
      exact ⟨(min_le_right _ _).trans hl, hu.trans hd1⟩
    · exact ⟨(min_le_left _ _).trans (h x he).1,(h x he).2⟩
  · rw [integral_div,integral_add hg.int hj.int,dil_int g hd,hi]
    norm_num
  · have he (x : ℝ) : x * ((g x + dil g d x) / 2) ^ 2 =
        (x * g x ^ 2 + x * dil g d x ^ 2) / 4 := by
      by_cases hx : g x = 0
      · rw [hx]; ring
      · have : dil g d x = 0 := by
          by_contra hn
          exact (not_le.mpr hda) ((h x hx).1.trans (k x hn).2)
        rw [this]; ring
    change (∫ x, x * ((g x + dil g d x) / 2) ^ 2) = _
    simp_rw [he]
    rw [integral_div,integral_add hg.intM hj.intM]
    change (moment g + moment (dil g d))/4 = _
    rw [dil_moment g hd]; ring

lemma smallMoment {ε : ℝ} (he : 0 < ε) :
    ∃ g, Shape g 1 ∧ (∫ x, g x) = 1 ∧ moment g ≤ ε := by
  obtain ⟨g,hg,hi⟩ := initShape
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|moment g|+1) by positivity)
    (by norm_num : (1:ℝ)/2 < 1)
  have aux (l : ℕ) : ∃ f, Shape f 1 ∧ (∫ x, f x) = 1 ∧
      moment f = ((1:ℝ)/2)^l * moment g := by
    induction l with
    | zero => exact ⟨g,hg,hi,by simp⟩
    | succ l ih =>
      obtain ⟨f,hf,h₁,h₂⟩ := ih
      obtain ⟨u,hu,h₃,h₄⟩ := halve hf h₁
      exact ⟨u,hu,h₃,by rw [h₄,h₂,pow_succ]; ring⟩
  obtain ⟨f,hf,h₁,h₂⟩ := aux n
  refine ⟨f,hf,h₁,?_⟩
  rw [h₂]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (by positivity)).trans ((lt_div_iff₀ (by positivity)).mp hn).le

structure Profile (g : ℝ → ℝ) : Prop extends Shape g 0.001 where
  unit : (∫ x, g x ^ 2) = 1

lemma makeProfile {ε : ℝ} (he : 0 < ε) :
    ∃ (J : ℕ) (g : ℝ → ℝ), 0 < J ∧ Profile g ∧
      (∫ x, g x) ^ 2 = 1 / (1000 * J) ∧ J * moment g ≤ ε / 1000 := by
  obtain ⟨g,hg,hi,hm⟩ := smallMoment he
  let V := ∫ x, g x ^ 2
  have hv : 0 < V := by
    obtain ⟨x,hx⟩ : ∃ x, g x ≠ 0 := by
      by_contra! h
      simp [h] at hi
    have hd : Continuous (fun x => g x ^ 2) := hg.smooth.continuous.pow 2
    exact integral_pos_of_integrable_nonneg_nonzero hd
      (hd.integrable_of_hasCompactSupport hg.sqComp)
      (fun x => sq_nonneg _) (x := x) (pow_ne_zero _ hx)
  obtain ⟨J,hJ⟩ := exists_nat_gt V
  have hJ' : 0 < J := by exact_mod_cast hv.trans hJ
  let d := V / (1000 * J)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 0.001 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    linarith
  let c := Real.sqrt (1 / (1000 * J))
  have hc : c ^ 2 = 1 / (1000 * J) := Real.sq_sqrt (by positivity)
  have hj := dil_shape hg hd
  refine ⟨J, fun x => c * dil g d x, hJ', ⟨⟨contDiff_const.mul hj.smooth,
    fun x => mul_nonneg (Real.sqrt_nonneg _) (hj.nn _),?_⟩,?_⟩,?_,?_⟩
  · obtain ⟨a,ha,h⟩ := hj.band
    refine ⟨a,ha,fun x hx => ?_⟩
    exact ⟨(h x (mul_ne_zero_iff.mp hx).2).1, (h x (mul_ne_zero_iff.mp hx).2).2.trans hd'⟩
  · simp_rw [mul_pow,dil,div_pow]
    rw [integral_const_mul,integral_div,Measure.integral_comp_div (fun x => g x ^ 2),
      abs_of_pos hd,smul_eq_mul,hc]
    change 1 / (1000 * (J:ℝ)) * (d * V / d ^ 2) = 1
    unfold d
    field_simp
  · rw [integral_const_mul,dil_int g hd,hi,mul_one,hc]
  · have h : moment (fun x => c * dil g d x) = c^2 * moment g := by
      rw [← dil_moment g hd,moment,moment,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [h,hc,← mul_assoc,show (J:ℝ) * (1 / (1000 * J)) = 1 / 1000 by field_simp]
    linarith

end
end Tri

/-! ## 固定平移量的二次矩

valW 是对 f 的累次尾积分施加 Möbius 变换所得的筛权振幅。
square_limit 把未标记的平方均值和标记一个素数的平方均值都化为
奇异级数与平方积分的乘积。在素数处可删去对应坐标并对该坐标积分。 -/

namespace Tri

open BFM_H3.OAI.LargePrimeGaps
open Filter MeasureTheory Finset
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {τ : ℝ}

structure Test (f : (Fin n → ℝ) → ℝ) (τ : ℝ) : Prop where
  c : HasCompactSupport f
  d : ContDiff ℝ ∞ f
  s : tsupport f ⊆ aP n τ

def valW (τ : ℝ) (f : (Fin n → ℝ) → ℝ) (b : Fin n → ℕ) (X m : ℕ) :=
  aO X (aE τ f) m b

def offsets (b : Fin n → ℕ) : Finset ℤ := univ.image fun i => (b i : ℤ)

def more (a : Option ℕ) (H : Finset ℤ) :=
  match a with
  | none => H
  | some u => insert (u : ℤ) H

def mark (a : Option ℕ) (m : ℕ) :=
  match a with
  | none => (1 : ℝ)
  | some u => theta (m + u)

def mean (n X : ℕ) (w : ℕ → ℝ) := Real.log X ^ n * average X w

lemma offset_dup (b : Fin n → ℕ) :
    offsets (Fin.append b b) = offsets b := by
  ext u
  simp only [offsets,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.addCases with
    | left i => exact ⟨i,by simpa using hi⟩
    | right i => exact ⟨i,by simpa using hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.castAdd n,by simp⟩

lemma offset_snoc (b : Fin n → ℕ) (a : ℕ) :
    offsets (Fin.snoc b a) = insert (a:ℤ) (offsets b) := by
  ext u
  simp only [offsets,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.lastCases with
    | last => left; simpa using hi.symm
    | cast i => exact Or.inr ⟨i,by simpa using hi⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨Fin.last n,by simp⟩
    · exact ⟨i.castSucc,by simp⟩

lemma dup_pattern (b : Fin n → ℕ) (hb : Function.Injective b) :
    dM (fun i => ((Fin.append b b i : ℕ) : ℤ)) = cP (bR (Equiv.refl (Fin n))) univ := by
  let r := bR (Equiv.refl (Fin n))
  have he (i : Fin (n+n)) : Fin.append b b i = b (r i) := by
    cases i using Fin.addCases <;> simp [r,bR]
  have hr : univ.image r = univ := by
    apply eq_univ_of_forall
    exact fun i => mem_image.mpr ⟨i.castAdd n,mem_univ _,by simp [r,bR]⟩
  change _ = cP r univ
  rw [← hr]
  ext S
  simp only [dM,dK,Int.natCast_inj,he,hb.eq_iff]

lemma logBound (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, 2 * D ≤ gX 1 (Real.log X) :=
  (((rG (by decide : 0 < 1)).comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

/-- 固定平移量时的筛权极限。标记一个素数时，额外因子为 log p。 -/
lemma raw_limit {k : ℕ} (b : Fin k → ℕ) (a : Option ℕ)
    (ha : ∀ u, a = some u → ∀ i, b i ≠ u) (hk : a = none → 0 < k)
    (F : (Fin k → ℝ) → ℝ) (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F)
    (hτ : 0 ≤ τ) (hτ' : τ < 1/2) (hs : eo F τ) :
    Tendsto (fun X => (mean (offsets b).card X (fun m => aO X F m b * mark a m) : ℂ))
      atTop (𝓝 ((g9 (more a (offsets b)) : ℂ) *
        dD (bU (aR (Fin k)) (fun v => (F v.ofLp : ℂ)) (g6 _ hc) (iQ _ hd))
          (dM (fun i => (b i : ℤ))))) := by
  obtain ⟨M,hM⟩ := hd.continuous.bounded_above_of_compact_support hc
  have hm := (norm_nonneg _).trans (hM 0)
  have hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M := fun v _ => by simpa using hM v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  cases a with
  | none =>
    cases k with
    | zero => exact False.elim ((lt_irrefl _) (hk rfl))
    | succ k =>
      obtain ⟨E,hE,h⟩ := wY F τ hτ (by linarith) hs (g6 _ hc) (iQ _ hd) M hm hbound
        _ (Dr (fun i => (b i : ℤ))) _ 1 (by decide) (Pw _)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
        (Eventually.of_forall fun _ => norm_nonneg _)
      filter_upwards [h,logBound (univ.sup b)] with X hx hD
      simpa only [mean,offsets,more,mark,mul_one,Complex.ofReal_mul,Complex.ofReal_pow]
        using hx b rfl _ (fun i => le_sup (f := b) (mem_univ i)) hD
  | some u =>
    have hu : ∀ᶠ X : ℕ in atTop, (u:ℝ) ≤ ((u:ℝ)+1) * Real.log X ^ (0:ℝ) :=
      Eventually.of_forall fun X => by simp
    obtain ⟨E,hE,h⟩ := zV BFM_H1.solution F τ hτ hτ' hs (g6 _ hc) (iQ _ hd) M hm hbound
      _ (Dr (fun i => (b i : ℤ))) _ 1 (by decide) (Pw _) (fun _ => u) (by positivity) hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [h,logBound (max (univ.sup b) u)] with X hx hD
    simpa only [mean,offsets,more,mark,Complex.ofReal_mul,Complex.ofReal_pow] using
      hx b rfl u le_rfl (ha u rfl) _ (fun i => (le_sup (f := b) (mem_univ i)).trans
        (le_max_left _ _)) (le_max_right _ _) hD

lemma square_limit {f : (Fin n → ℝ) → ℝ} (hf : Test f τ) (ht : 0 ≤ τ) (ht' : τ < 1/4)
    (b : Fin n → ℕ) (hb : Function.Injective b) (a : Option ℕ)
    (ha : ∀ u, a = some u → ∀ i, b i ≠ u) (hn : a = none → 0 < n) :
    Tendsto (fun X => mean n X (fun m => valW τ f b X m ^ 2 * mark a m))
      atTop (𝓝 (g9 (more a (offsets b)) * fG f)) := by
  have had : ∀ u, a = some u → ∀ i, Fin.append b b i ≠ u := by
    intro u h i
    cases i using Fin.addCases <;> simpa using ha u h _
  have hh := raw_limit (Fin.append b b) a had (fun h => Nat.add_pos_left (hn h) _)
    (aE (τ+τ) (aY f f)) (f7 _ _ (bF _ _ hf.c hf.c))
    (gN _ _ (bF _ _ hf.c hf.c) (bZ _ _ hf.d hf.d))
    (add_nonneg ht ht) (by linarith) (jA _ _ (d9 _ _ hf.s hf.s))
  have hcard : (offsets b).card = n := by
    have hhg : Function.Injective (fun i => (b i : ℤ)) := fun i j hij => hb (Int.natCast_inj.mp hij)
    rw [offsets,card_image_of_injective _ hhg,card_univ,Fintype.card_fin]
  rw [offset_dup,hcard,dup_pattern b hb,diagonal f hf.c hf.d hf.s,← Complex.ofReal_mul] at hh
  apply (Complex.continuous_re.continuousAt.tendsto.comp hh).congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [Function.comp_apply, Complex.ofReal_re, valW, pow_two,k8 f f hf.s hf.s hX]

lemma Test.drop {f : (Fin (n+1) → ℝ) → ℝ} (h : Test f τ) : Test (f8 f) τ :=
  ⟨wQ _ h.c, yA _ h.c h.d, lN _ h.c h.s⟩

lemma prime_drop {f : (Fin (n+1) → ℝ) → ℝ} (h : Test f τ) (ht : τ < 1)
    {m X : ℕ} (hX : 2 ≤ X) (hm : X < m) (b : Fin n → ℕ) (a : ℕ) (hp : (m+a).Prime) :
    valW τ f (Fin.snoc b a) X m = valW τ (f8 f) b X m := by
  unfold valW
  rw [xQ hX (hm.trans_le (Nat.le_add_right _ _)) hp _ ht (jA _ _ h.s)]
  exact mD hX m b _ _ (Ec _ h.c h.d h.s)

lemma guard {f : (Fin n → ℝ) → ℝ} (hf : Test f τ) (b : Fin n → ℕ) (a : ℕ) :
    ∃ F, Test F (τ + 0.24) ∧ fG F ≤ fG f * 5 ∧
      ∀ {X m}, 2 ≤ X → X < m → (m+a).Prime →
        valW (τ+0.24) F (Fin.snoc b a) X m = valW τ f b X m := by
  obtain ⟨w,hc,hd,hs,hi,hw⟩ := short_guard
  refine ⟨aY f w, ⟨bF _ _ hf.c hc,bZ _ _ hf.d hd,d9 _ _ hf.s hs⟩,?_,?_⟩
  · have he : fG (aY f w) = fG f * fG w := by
      unfold fG
      rw [← (mK n 1).integral_comp' (fun t => (aY f w t)^2)]
      simp only [sw,jN,mul_pow,Measure.volume_eq_prod]
      exact integral_prod_mul (fun t => f t ^ 2) (fun t => w t ^ 2)
    rw [he]
    exact mul_le_mul_of_nonneg_left hw (integral_nonneg fun _ => sq_nonneg _)
  · intro X m hX hm hp
    have he : Fin.snoc b a = Fin.append b (fun _ : Fin 1 => a) := by
      ext i
      cases i using Fin.lastCases with
      | last => change _ = Fin.append b _ (Fin.natAdd n (0:Fin 1)); simp
      | cast i => rw [Fin.snoc_castSucc]; exact (Fin.append_left ..).symm
    have hh : aO X (aE 0.24 w) m (fun _ => a) = 1 := by
      have eb : (fun _ : Fin 1 => a) = Fin.snoc (fun _ : Fin 0 => 0) a := by ext i; fin_cases i; rfl
      rw [eb,xQ hX (hm.trans_le (Nat.le_add_right _ _)) hp _ (by norm_num : (0.24:ℝ)<1)
        (jA _ _ hs),Et]
      rwa [show Fin.snoc (0:Fin 0 → ℝ) 0 = (0:Fin 1 → ℝ) by ext i; fin_cases i; rfl]
    unfold valW
    rw [he,k8 _ _ hf.s hs hX,hh,mul_one]
end
end Tri

/-! ## 多维权函数

将各个坐标的权函数相乘，再按坐标和截断。用一阶矩控制截断损失。
积分掉一个坐标时得到下界，积分掉两个坐标时用未截断的乘积作上界。 -/

namespace Tri
open BFM_H3.OAI.LargePrimeGaps
open Filter MeasureTheory Finset
open scoped ContDiff Topology
noncomputable section
variable {n : ℕ}

def box (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) := ∏ i, g i (x i)
def cutoff : ContDiffBump (0:ℝ) := ⟨0.002,0.004,by norm_num,by norm_num⟩
def sieveFn (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) := cutoff (∑ i, x i) * box g x
def pre {α : Type} (g : Fin (n+1) → α) := fun i : Fin n => g i.castSucc
def finMass (g : ℝ → ℝ) := ∫ x, g x

lemma box_nn {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) (x) :
    0 ≤ box g x := prod_nonneg fun i _ => (h i).nn _

lemma box_band {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i))
    (x) (hx : box g x ≠ 0) (i : Fin n) : 0 < x i ∧ x i ≤ 0.001 :=
  (h i).sub (subset_tsupport _ ((prod_ne_zero_iff.mp hx) i (mem_univ _)))

lemma box_compact {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) :
    HasCompactSupport (box g) := by
  apply (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0:ℝ)) (b := 0.001))).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).isClosed
  intro x hx i _
  exact ⟨(box_band h x hx i).1.le, (box_band h x hx i).2⟩

lemma box_smooth {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) :
    ContDiff ℝ ∞ (box g) := by
  have hg := fun i => (h i).smooth
  unfold box
  fun_prop

lemma sieve_test {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) :
    Test (sieveFn g) 0.005 := by
  have hs : tsupport (sieveFn g) ⊆ tsupport (box g) := tsupport_mul_subset_right
  refine ⟨(box_compact h).isCompact.of_isClosed_subset (isClosed_tsupport _) hs,
    (cutoff.contDiff.comp (show ContDiff ℝ ∞ (fun x : Fin n → ℝ => ∑ i, x i) by
      fun_prop)).mul (box_smooth h),?_⟩
  have hc : tsupport (sieveFn g) ⊆ {x | ∑ i, x i ≤ 0.004} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    intro x hx
    by_contra! hn
    have he : cutoff (∑ i, x i) = 0 := cutoff.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]
      exact le_trans (le_of_lt (lt_of_not_ge hn)) (le_abs_self _))
    exact hx (by simp [sieveFn,he])
  intro x hx
  refine ⟨fun i => ?_, lt_of_le_of_lt (hc hx) (by norm_num : (0.004:ℝ)<0.005)⟩
  have hb : tsupport (box g) ⊆ {x | x i ∈ tsupport (g i)} := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply i))
    intro y hy
    exact subset_tsupport _ ((prod_ne_zero_iff.mp (show box g y ≠ 0 from hy)) i (mem_univ _))
  exact ((h i).sub (hb (hs hx))).1

lemma intSq {f : (Fin n → ℝ) → ℝ} (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    Integrable (fun x => f x ^ 2) := by
  have h : HasCompactSupport (fun x => f x ^ 2) := hc.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  exact (hd.continuous.pow 2).integrable_of_hasCompactSupport h

lemma box_unit {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) : fG (box g) = 1 := by
  unfold fG box
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_volume_eq_prod (fun i x => g i x ^ 2)]
  exact prod_eq_one fun i _ => (h i).unit

lemma box_moment {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) (i : Fin n) :
    (∫ x, x i * box g x ^ 2) = moment (g i) := by
  let r := fun (j : Fin n) (t : ℝ) => (if j = i then t else 1) * g j t ^ 2
  have he (x : Fin n → ℝ) : x i * box g x ^ 2 = ∏ j, r j (x j) := by
    simp only [r,prod_mul_distrib,box,prod_pow]
    simp
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod r, prod_eq_single i]
  · simp [r,moment]
  · intro j _ hj
    simpa [r,hj] using (h j).unit
  · simp

lemma box_total {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) :
    Integrable (fun x => (∑ i, x i) * box g x ^ 2) ∧
    (∫ x, (∑ i, x i) * box g x ^ 2) = ∑ i, moment (g i) := by
  have hi (i : Fin n) (_ : i ∈ univ) : Integrable (fun x => x i * box g x ^ 2) := by
    have hc : HasCompactSupport (fun x => x i * box g x ^ 2) := by
      have hc' : HasCompactSupport (fun x => box g x ^ 2) :=
        (box_compact h).comp_left (g := fun t : ℝ => t^2) (by norm_num)
      exact hc'.isCompact.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right
    exact ((continuous_apply i).mul ((box_smooth h).continuous.pow 2)).integrable_of_hasCompactSupport hc
  simp_rw [sum_mul]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => box_moment h i

lemma sieve_norm {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) :
    fG (sieveFn g) ≤ 1 := by
  rw [← box_unit h]
  apply integral_mono (intSq (sieve_test h).c (sieve_test h).d)
    (intSq (box_compact h) (box_smooth h))
  intro x
  change (cutoff _ * box g x) ^ 2 ≤ box g x ^ 2
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ cutoff.nonneg cutoff.le_one)

lemma box_snoc (g : Fin (n+1) → ℝ → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    box g (Fin.snoc x t) = box (pre g) x * g (Fin.last n) t := by
  simp [box, Fin.prod_univ_castSucc, pre]

lemma marg_exact {g : Fin (n+1) → ℝ → ℝ} (h : ∀ i, Profile (g i))
    (x : Fin n → ℝ) (hx : ∑ i, x i ≤ 0.001) :
    f8 (sieveFn g) x = box (pre g) x * finMass (g (Fin.last n)) := by
  unfold f8 finMass
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold sieveFn
  rw [box_snoc]
  by_cases he : box g (Fin.snoc x t) = 0
  · rw [box_snoc] at he
    rw [he,mul_zero]
  have hband := box_band h _ he
  have ht := (hband (Fin.last n)).2
  rw [Fin.snoc_last] at ht
  have hlo := Finset.sum_nonneg (s := univ) (fun i _ => (hband i).1.le)
  rw [cutoff.one_of_mem_closedBall,one_mul]
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hlo,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  change _ ≤ (0.002:ℝ)
  linarith

lemma marg_lower {g : Fin (n+1) → ℝ → ℝ} (h : ∀ i, Profile (g i))
    (hsmall : ∑ i, moment (pre g i) ≤ 1/2000) :
    finMass (g (Fin.last n)) ^ 2 / 2 ≤ fG (f8 (sieveFn g)) := by
  let c := finMass (g (Fin.last n)) ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have hu : ∀ i, Profile (pre g i) := fun _ => h _
  obtain ⟨hs,he⟩ := box_total hu
  have hi := intSq (box_compact hu) (box_smooth hu)
  have hw := (sieve_test h).drop
  let F := fun x => (box (pre g) x ^ 2 - 1000 * ((∑ i, x i) * box (pre g) x ^ 2)) * c
  have hle : (∫ x, F x) ≤ fG (f8 (sieveFn g)) := by
    apply integral_mono ((hi.sub (hs.const_mul 1000)).mul_const c) (intSq hw.c hw.d)
    intro x
    change F x ≤ f8 (sieveFn g) x ^ 2
    by_cases hx : ∑ i, x i ≤ 0.001
    · rw [marg_exact h x hx,mul_pow]
      have hx0 : 0 ≤ (∑ i, x i) * box (pre g) x ^ 2 := by
        by_cases hz : box (pre g) x = 0
        · simp [hz]
        exact mul_nonneg (sum_nonneg fun i _ => (box_band hu _ hz i).1.le) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hc
    · apply le_trans _ (sq_nonneg _)
      refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) hc
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  apply le_trans _ hle
  unfold F
  rw [integral_mul_const,integral_sub hi (hs.const_mul 1000),integral_const_mul,he]
  change c / 2 ≤ (fG (box (pre g)) - 1000 * _) * c
  rw [box_unit hu]
  nlinarith [mul_le_mul_of_nonneg_right hsmall hc]

lemma dom_integral {f u : ℝ → ℝ} (hu : Integrable u) (h : ∀ t, 0 ≤ f t ∧ f t ≤ u t) :
    0 ≤ (∫ t, f t) ∧ (∫ t, f t) ≤ ∫ t, u t := by
  refine ⟨integral_nonneg fun t => (h t).1,?_⟩
  by_cases hi : Integrable f
  · exact integral_mono hi hu fun t => (h t).2
  · rw [integral_undef hi]
    exact integral_nonneg fun t => (h t).1.trans (h t).2

lemma marg_upper {g : Fin (n+1) → ℝ → ℝ} (h : ∀ i, Profile (g i)) (x) :
    0 ≤ f8 (sieveFn g) x ∧ f8 (sieveFn g) x ≤ box (pre g) x * finMass (g (Fin.last n)) := by
  unfold f8 finMass
  rw [← integral_const_mul]
  apply dom_integral ((h _).int.const_mul _)
  intro t
  rw [← box_snoc]
  exact ⟨mul_nonneg cutoff.nonneg (box_nn h _),mul_le_of_le_one_left (box_nn h _) cutoff.le_one⟩

lemma pair_upper {g : Fin (n+2) → ℝ → ℝ} (h : ∀ i, Profile (g i)) :
    fG (f8 (f8 (sieveFn g))) ≤
      finMass (pre g (Fin.last n)) ^ 2 * finMass (g (Fin.last (n+1))) ^ 2 := by
  let c := finMass (g (Fin.last (n+1)))
  let d := finMass (pre g (Fin.last n))
  have hu : ∀ i, Profile (pre (pre g) i) := fun _ => h _
  have hk := (sieve_test h).drop.drop
  have hle (x) : 0 ≤ f8 (f8 (sieveFn g)) x ∧
      f8 (f8 (sieveFn g)) x ≤ box (pre (pre g)) x * d * c := by
    unfold d finMass
    rw [← integral_const_mul,← integral_mul_const]
    apply dom_integral (((h _).int.const_mul _).mul_const _)
    intro t
    change _ ∧ _ ≤ box (pre (pre g)) x * pre g (Fin.last n) t * c
    rw [← box_snoc]
    exact marg_upper h _
  calc
    _ ≤ ∫ x, box (pre (pre g)) x ^ 2 * (d^2*c^2) := by
      apply integral_mono (intSq hk.c hk.d)
        ((intSq (box_compact hu) (box_smooth hu)).mul_const _)
      intro x
      have he := pow_le_pow_left₀ (hle x).1 (hle x).2 2
      simpa only [mul_pow,mul_assoc] using he
    _ = _ := by
      rw [integral_mul_const]
      change fG (box _) * _ = _
      rw [box_unit hu,one_mul]

end
end Tri

/-! ## 素数事件的估计

重排坐标把指定的一个或两个平移量放到末尾。单点用带标记的极限。
双点保留第一个标记，第二个位置插入积分为一的辅助函数，用筛权平方的
非负性去掉第二个素数条件。重排引理改自上面 H3 的 mJ 和 qz。 -/

namespace Tri
open BFM_H3.OAI.LargePrimeGaps
open Filter MeasureTheory Finset
open scoped ContDiff Topology
noncomputable section
variable {n : ℕ}

def weight (g : Fin n → ℝ → ℝ) (b : Fin n → ℕ) (X m : ℕ) :=
  valW 0.005 (sieveFn g) b X m ^ 2

section
open Set
def Ri {ι α:Type*} (e:Equiv.Perm ι):(ι → α) ≃ (ι → α) where
  toFun f:=f ∘ e
  invFun f:=f ∘ e.symm
  left_inv f:=by funext i; simp
  right_inv f:=by funext i; simp
lemma shiftIntegral {n:ℕ} {tau:ℝ}
    (f:(Fin n → ℝ) → ℝ) (hsupp:tsupport f⊆aP n tau)
    (p:(Fin n → ℝ) → ℝ) (hp:tsupport p ⊆ aP n tau) (e:Equiv.Perm (Fin n))
    (hsym:∀ x, p (x ∘ e) = f x)
    (v:Fin n → ℝ) (hv:∀ i,0≤v i) :
    aE tau p (v ∘ e)=aE tau f v:=by
  change aE tau p (fun i=>v (e i))=aE tau f v
  rw [fF tau p hp _ (fun i=>hv (e i)),
    fF tau f hsupp _ hv]
  let q:=MeasurableEquiv.piCongrLeft (fun _:Fin n=>ℝ) e.symm
  have hq:MeasurePreserving q volume volume :=
    volume_measurePreserving_piCongrLeft (fun _:Fin n=>ℝ) e.symm
  have TW (x:Fin n → ℝ):q x=x ∘ e:=by
    funext i
    simp [q,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  have he:q ⁻¹' {x:Fin n → ℝ | ∀ i,v (e i)≤x i}={x:Fin n → ℝ | ∀ i,v i≤x i}:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,TW,Function.comp_apply]
    constructor
    · intro h i
      simpa using h (e.symm i)
    · intro h i
      exact h (e i)
  have hh:=hq.integral_comp' (fun x=>({x:Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator p x)
  have W2:(fun x=>({x:Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator p (q x))=
      ({x:Fin n → ℝ | ∀ i,v i≤x i}).indicator f:=by
    funext x
    have hx:(∀ i,v (e i)≤q x i) ↔ ∀ i,v i≤x i:=by
      simpa only [Set.mem_preimage,Set.mem_ofPred_eq] using
        (Set.ext_iff.mp he x)
    have hm:q x∈{x:Fin n → ℝ | ∀ i,v (e i)≤x i} ↔ x∈{x:Fin n → ℝ | ∀ i,v i≤x i}:=hx
    by_cases hvx:x∈{x:Fin n → ℝ | ∀ i,v i≤x i}
    · rw [Set.indicator_of_mem (hm.mpr hvx),Set.indicator_of_mem hvx,TW,hsym]
    · rw [Set.indicator_of_notMem (fun h=>hvx (hm.mp h)),Set.indicator_of_notMem hvx]
  rw [W2,integral_indicator (by measurability),integral_indicator (by measurability)] at hh
  exact hh.symm
lemma shiftSum {n X m:ℕ} (hX:2≤X)
    (F:(Fin n → ℝ) → ℝ)
    (P:(Fin n → ℝ) → ℝ) (e:Equiv.Perm (Fin n))
    (hF:∀ v,(∀ i,0≤v i) → P (v ∘ e)=F v) (b:Fin n → ℕ) :
    aO X P m (b ∘ e)=aO X F m b:=by
  classical
  unfold aO
  symm
  apply Finset.sum_equiv (Ri e)
  · intro d
    simp only [Fintype.mem_piFinset,Ri,Equiv.coe_fn_mk,Function.comp_apply]
    exact e.surjective.forall
  · intro d hd
    change aV X F d=aV X P (d ∘ e)
    unfold aV
    have hp:∀ i,0<d i:=fun i=>Nat.pos_of_mem_divisors ((Fintype.mem_piFinset.mp hd) i)
    have he:e6 X (d ∘ e)=(e6 X d) ∘ e:=rfl
    rw [he,hF _ (kP hX hp)]
    congr 1
    exact (Fintype.prod_equiv e _ _ (fun _=>rfl)).symm
end

lemma weight_perm {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i)) (b : Fin n → ℕ)
    (e : Equiv.Perm (Fin n)) {X : ℕ} (hX : 2 ≤ X) :
    weight (g ∘ e) (b ∘ e) X = weight g b X := by
  funext m
  have he (x : Fin n → ℝ) : sieveFn (g ∘ e) (x ∘ e) = sieveFn g x := by
    unfold sieveFn box
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e x]
    congr 1
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  unfold weight valW
  rw [shiftSum hX _ _ e (shiftIntegral _ (sieve_test h).s _ (sieve_test
    (g := g ∘ e) (fun _ => h _)).s e he)]

lemma offset_perm (b : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    offsets (b ∘ e) = offsets b := by
  ext u
  simp only [offsets,mem_image,mem_univ,true_and,Function.comp_apply]
  exact (e.surjective.exists (p := fun i => (b i : ℤ) = u)).symm

lemma snoc_pre {α : Type} (f : Fin (n+1) → α) :
    Fin.snoc (pre f) (f (Fin.last n)) = f := by
  ext i
  cases i using Fin.lastCases <;> simp [pre]

lemma pre_inj {b : Fin (n+1) → ℕ} (hb : Function.Injective b) :
    Function.Injective (pre b) := hb.comp (Fin.castSucc_injective _)

lemma pre_ne {b : Fin (n+1) → ℕ} (hb : Function.Injective b) (i : Fin n) :
    pre b i ≠ b (Fin.last n) := fun he => Fin.castSucc_ne_last i (hb he)

lemma primeW {g : Fin (n+1) → ℝ → ℝ} (h : ∀ i, Profile (g i))
    (b : Fin (n+1) → ℕ) {X m : ℕ} (hX : 2 ≤ X) (hm : X < m)
    (hp : (m+b (Fin.last n)).Prime) :
    weight g b X m = valW 0.005 (f8 (sieveFn g)) (pre b) X m ^ 2 := by
  have he := prime_drop (sieve_test h) (by norm_num) hX hm (pre b) _ hp
  rw [snoc_pre] at he
  rw [weight,he]

lemma moment_nn {g : ℝ → ℝ} (h : Profile g) : 0 ≤ moment g := by
  apply integral_nonneg
  intro x
  by_cases he : g x = 0
  · simp [he]
  exact mul_nonneg (h.sub (subset_tsupport g he)).1.le (sq_nonneg _)

lemma mean_compare {X : ℕ} (hX : 2 ≤ X) {f u : ℕ → ℝ} (n : ℕ)
    (h : ∀ m ∈ Ioc X (2*X), f m ≤ Real.log X * u m) :
    mean n X f ≤ mean (n+1) X u := by
  rw [mean,mean,pow_succ,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (b9 hX).le _)
  rw [BFM_H3.OAI.LargePrimeGaps.average,BFM_H3.OAI.LargePrimeGaps.average,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

def pp (u : ℕ) := {m : ℕ | (m+u).Prime}

lemma one_last {g : Fin (n+1) → ℝ → ℝ} (h : ∀ i, Profile (g i))
    (hsmall : ∑ i, moment (g i) ≤ 1/2000) {b : Fin (n+1) → ℕ} (hb : Function.Injective b)
    (hS : 0 < g9 (offsets b)) (hc : 0 < finMass (g (Fin.last n)) ^ 2) :
    ∀ᶠ X in atTop, g9 (offsets b) * finMass (g (Fin.last n)) ^ 2 / 8 ≤
      mean (n+1) X ((pp (b (Fin.last n))).indicator (weight g b X)) := by
  let u := b (Fin.last n)
  have hl := square_limit (sieve_test h).drop (by norm_num) (by norm_num)
    (pre b) (pre_inj hb) (some u) (by rintro _ h'; cases h'; exact pre_ne hb) (by simp)
  have ho : more (some u) (offsets (pre b)) = offsets b := by
    change insert _ _ = _
    rw [← offset_snoc, snoc_pre]
  rw [ho] at hl
  have hs : ∑ i, moment (pre g i) ≤ 1/2000 := by
    rw [Fin.sum_univ_castSucc] at hsmall
    exact (le_add_of_nonneg_right (moment_nn (h _))).trans hsmall
  have hlt : g9 (offsets b) * finMass (g (Fin.last n)) ^ 2 / 4 <
      g9 (offsets b) * fG (f8 (sieveFn g)) := by
    nlinarith only [mul_pos hS hc,mul_le_mul_of_nonneg_left (marg_lower h hs) hS.le]
  filter_upwards [hl.eventually (lt_mem_nhds hlt),eventually_ge_atTop 3,
    eventually_ge_atTop u] with X hlim hX hu
  have h2 : 2 ≤ X := by omega
  have hle : mean n X (fun m => valW 0.005 (f8 (sieveFn g)) (pre b) X m ^ 2 * mark (some u) m)
      ≤ mean (n+1) X (fun m => 2 * (pp u).indicator (weight g b X) m) := by
    apply mean_compare h2
    intro m hm
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hm
    by_cases hp : (m+u).Prime
    · rw [Set.indicator_of_mem (show m ∈ pp u from hp),← primeW h b h2 hm1 hp]
      have hlog : Real.log (m+u : ℕ) ≤ 2 * Real.log X := by
        rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow]
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < m+u))
        exact_mod_cast (show m+u ≤ X^2 by nlinarith)
      rw [mark,theta,if_pos hp]
      have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ weight g b X m from sq_nonneg _)
      linarith
    · simp [mark,theta,hp,Set.indicator_of_notMem (show m ∉ pp u from hp)]
  have hd : mean (n+1) X (fun m => 2 * (pp u).indicator (weight g b X) m) =
      2 * mean (n+1) X ((pp u).indicator (weight g b X)) := by
    rw [mean,mean,BFM_H3.OAI.LargePrimeGaps.average,BFM_H3.OAI.LargePrimeGaps.average,← mul_sum]
    ring
  rw [hd] at hle
  exact le_of_lt (by linarith only [lt_of_lt_of_le hlim hle])

lemma two_last {g : Fin (n+2) → ℝ → ℝ} (h : ∀ i, Profile (g i))
    {b : Fin (n+2) → ℕ} (hb : Function.Injective b) (hS : 0 < g9 (offsets b))
    (hc : 0 < finMass (g (Fin.last (n+1))) ^ 2)
    (hd : 0 < finMass (pre g (Fin.last n)) ^ 2) :
    ∀ᶠ X in atTop, mean (n+2) X
      ((pp (b (Fin.last (n+1))) ∩ pp (pre b (Fin.last n))).indicator (weight g b X)) ≤
      6 * g9 (offsets b) * finMass (g (Fin.last (n+1))) ^ 2 * finMass (pre g (Fin.last n)) ^ 2 := by
  let u := b (Fin.last (n+1))
  let v := pre b (Fin.last n)
  obtain ⟨F,hF,hsmall,hval⟩ := guard (sieve_test h).drop.drop (pre (pre b)) v
  have hl := square_limit hF (by norm_num) (by norm_num)
    (pre b) (pre_inj hb) (some u) (by rintro _ he; cases he; exact pre_ne hb) (by simp)
  have ho : more (some u) (offsets (pre b)) = offsets b := by
    change insert _ _ = _
    rw [← offset_snoc, snoc_pre]
  rw [ho] at hl
  have hlt : g9 (offsets b) * fG F <
      6 * g9 (offsets b) * finMass (g (Fin.last (n+1))) ^ 2 * finMass (pre g (Fin.last n)) ^ 2 := by
    have H := hsmall.trans (mul_le_mul_of_nonneg_right (pair_upper h) (by norm_num))
    nlinarith only [mul_le_mul_of_nonneg_left H hS.le, mul_pos (mul_pos hS hc) hd]
  filter_upwards [hl.eventually (gt_mem_nhds hlt),eventually_ge_atTop 2] with X hlim hX
  apply le_trans _ (le_of_lt hlim)
  rw [mean,mean,pow_succ _ (n+1),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (b9 hX).le _)
  rw [BFM_H3.OAI.LargePrimeGaps.average,BFM_H3.OAI.LargePrimeGaps.average,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro m hm
  have hm1 := (mem_Ioc.mp hm).1
  by_cases hp : m ∈ pp u ∩ pp v
  · rw [Set.indicator_of_mem hp,primeW h b hX hm1 hp.1]
    have he := prime_drop (sieve_test h).drop (by norm_num) hX hm1 (pre (pre b)) v hp.2
    have hw := hval hX hm1 hp.2
    have hbb : Fin.snoc (pre (pre b)) v = pre b := snoc_pre _
    rw [hbb] at he hw
    rw [he,hw,mark,theta,if_pos (show (m+u).Prime from hp.1),mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X))
      (by exact_mod_cast (show X ≤ m+u by omega))
  · rw [Set.indicator_of_notMem hp,mul_zero]
    exact mul_nonneg (sq_nonneg _) (theta_nonneg _)

lemma one_est {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i))
    (hsmall : ∑ i, moment (g i) ≤ 1/2000) {b : Fin n → ℕ} (hb : Function.Injective b)
    (hS : 0 < g9 (offsets b)) (i : Fin n) (hc : 0 < finMass (g i) ^ 2) :
    ∀ᶠ X in atTop, g9 (offsets b) * finMass (g i) ^ 2 / 8 ≤
      mean n X ((pp (b i)).indicator (weight g b X)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap (Fin.last n) i
    have he : e (Fin.last n) = i := Equiv.swap_apply_left _ _
    have ht : ∑ j, moment ((g ∘ e) j) ≤ 1/2000 :=
      (Equiv.sum_comp e (fun i => moment (g i))).trans_le hsmall
    have H := one_last (g := g ∘ e) (fun _ => h _) ht (hb.comp e.injective)
      (by rwa [offset_perm]) (by rwa [Function.comp_apply,he])
    filter_upwards [H,eventually_ge_atTop 2] with X hH hX
    simpa only [weight_perm h b e hX,offset_perm,Function.comp_apply,he] using hH

lemma two_est {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i))
    {b : Fin n → ℕ} (hb : Function.Injective b) (hS : 0 < g9 (offsets b))
    (i j : Fin n) (hne : i ≠ j)
    (hc : 0 < finMass (g i) ^ 2) (hd : 0 < finMass (g j) ^ 2) :
    ∀ᶠ X in atTop, mean n X ((pp (b i) ∩ pp (b j)).indicator (weight g b X)) ≤
      6 * g9 (offsets b) * finMass (g i) ^ 2 * finMass (g j) ^ 2 := by
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => exact False.elim (hne (Subsingleton.elim _ _))
  | n+2 =>
    let l := Fin.last (n+1)
    let k := (Fin.last n).castSucc
    let e₁ := Equiv.swap l i
    have hel : e₁ l = i := Equiv.swap_apply_left _ _
    let e := (Equiv.swap k (e₁.symm j)).trans e₁
    have he : e l = i := by
      have hne' : l ≠ e₁.symm j := fun h' => hne (by rw [← hel,h',Equiv.apply_symm_apply])
      rw [show e l = e₁ (Equiv.swap k (e₁.symm j) l) from rfl,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm hne', hel]
    have he' : e k = j := by simp [e]
    have H := two_last (g := g ∘ e) (fun _ => h _) (hb.comp e.injective)
      (by rwa [offset_perm]) (by change 0 < finMass (g (e l)) ^ 2; rwa [he])
      (by change 0 < finMass (g (e k)) ^ 2; rwa [he'])
    filter_upwards [H,eventually_ge_atTop 2] with X hH hX
    rw [weight_perm h b e hX,offset_perm] at hH
    change mean _ X ((pp (b (e l)) ∩ pp (b (e k))).indicator (weight g b X)) ≤
      6 * g9 (offsets b) * finMass (g (e l)) ^ 2 * finMass (g (e k)) ^ 2 at hH
    rwa [he,he'] at hH

lemma total_est {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i))
    {b : Fin n → ℕ} (hb : Function.Injective b) (hS : 0 < g9 (offsets b)) (hn : 0 < n) :
    ∀ᶠ X in atTop, mean n X (weight g b X) ≤ 2 * g9 (offsets b) := by
  have hl := square_limit (sieve_test h) (by norm_num) (by norm_num) b hb none
    (by simp) (fun _ => hn)
  have hu : g9 (offsets b) * fG (sieveFn g) < 2 * g9 (offsets b) := by
    linarith [mul_le_mul_of_nonneg_left (sieve_norm h) hS.le]
  filter_upwards [hl.eventually (gt_mem_nhds hu)] with X hX
  simp only [mark,mul_one] at hX
  exact hX.le

open scoped NNReal ENNReal

lemma discrete_measure (n X : ℕ) (hX : 2 ≤ X) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∃ μ : FiniteMeasure ℕ, ∀ s : Set ℕ,
      (μ : Measure ℕ).real s = mean n X (s.indicator w) := by
  let c := fun m => Real.log X ^ n * w m / X
  have hc (m : ℕ) : 0 ≤ c m :=
    div_nonneg (mul_nonneg (pow_nonneg (b9 hX).le _) (hw _)) (Nat.cast_nonneg _)
  let r : ℕ → Measure ℕ := fun m => NNReal.mk (c m) (hc m) • Measure.dirac m
  let μ := ∑ m ∈ Ioc X (2*X), r m
  have : IsFiniteMeasure μ := by unfold μ r; infer_instance
  refine ⟨⟨μ,this⟩, fun s => ?_⟩
  change μ.real s = _
  rw [Measure.real,show μ s = _ from Measure.finsetSum_apply _ r s,
    ENNReal.toReal_sum (fun m _ => measure_ne_top _ _),mean,BFM_H3.OAI.LargePrimeGaps.average,
    ← mul_div_assoc,mul_sum,sum_div]
  apply sum_congr rfl
  intro m _
  by_cases h : m ∈ s <;> simp [r, Measure.smul_apply, h, c]

lemma finite_est {g : Fin n → ℝ → ℝ} (h : ∀ i, Profile (g i))
    (hsmall : ∑ i, moment (g i) ≤ 1/2000) {b : Fin n → ℕ} (hb : Function.Injective b)
    (hS : 0 < g9 (offsets b)) (hc : ∀ i, 0 < finMass (g i) ^ 2) (hn : 0 < n) (N : ℕ) :
    ∃ μ : FiniteMeasure ℕ, (μ : Measure ℕ).real Set.univ ≤ 2 * g9 (offsets b) ∧
      (∀ i, g9 (offsets b) * finMass (g i) ^ 2 / 8 ≤
        (μ : Measure ℕ).real (pp (b i) ∩ Set.Ioi N)) ∧
      (∀ i j, i ≠ j → (μ : Measure ℕ).real (pp (b i) ∩ pp (b j)) ≤
        6 * g9 (offsets b) * finMass (g i) ^ 2 * finMass (g j) ^ 2) := by
  have hlo := eventually_all.mpr (fun i => one_est h hsmall hb hS i (hc i))
  have hhi : ∀ᶠ X in atTop, ∀ i j, i ≠ j →
      mean n X ((pp (b i) ∩ pp (b j)).indicator (weight g b X)) ≤
        6 * g9 (offsets b) * finMass (g i) ^ 2 * finMass (g j) ^ 2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · simp [he]
    exact (two_est h hb hS i j he (hc i) (hc j)).mono fun _ hu _ => hu
  obtain ⟨X,hX,hN,ht,hl,hu⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop N).and
    ((total_est h hb hS hn).and (hlo.and hhi)))).exists
  obtain ⟨μ,hμ⟩ := discrete_measure n X hX (weight g b X) (fun _ => sq_nonneg _)
  refine ⟨μ,by rw [hμ,Set.indicator_univ]; exact ht, fun i => ?_, fun i j he => ?_⟩
  · rw [hμ]
    apply (hl i).trans_eq
    unfold mean BFM_H3.OAI.LargePrimeGaps.average
    congr 2
    apply sum_congr rfl
    intro m hm
    have hmn : m ∈ Set.Ioi N := hN.trans_lt (mem_Ioc.mp hm).1
    by_cases hm' : m ∈ pp (b i)
    · rw [Set.indicator_of_mem hm',Set.indicator_of_mem (show m ∈ pp (b i) ∩ Set.Ioi N from ⟨hm',hmn⟩)]
    · rw [Set.indicator_of_notMem hm',Set.indicator_of_notMem (show m ∉ pp (b i) ∩ Set.Ioi N from fun hh => hm' hh.1)]
  · rw [hμ]
    exact hu i j he

end
end Tri

/-! ## 从各组的统一概率下界到三角形构造

沿用本题旧稿的紧致性和阶乘子列论证。取阶乘对之前各列的平移量整除，
从而让包括对角线在内的整个下三角都有显式真因子。 -/

namespace FactorialShifts

open Finset

def shift (k : ℕ) : ℕ := Nat.factorial (k + 2)

lemma shift_strictMono : StrictMono shift := by
  intro i j hij
  exact (Nat.factorial_lt (by omega : 0 < i + 2)).mpr (Nat.add_lt_add_right hij 2)

/-- 模 p 的前 p - 1 项已经包含 0，此后每一项均为 0。 -/
lemma admissible (p : ℕ) (hp : p.Prime) : ∃ r < p, ∀ k, shift k % p ≠ r := by
  let residues := (range (p - 1)).image (fun k => shift k % p)
  have hp2 := hp.two_le
  have hc : residues.card < (range p).card := by
    refine lt_of_le_of_lt card_image_le ?_
    rw [card_range, card_range]
    omega
  obtain ⟨r, hr, hmiss⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨r, mem_range.mp hr, fun k hk => hmiss ?_⟩
  apply mem_image.mpr
  by_cases h : k < p - 1
  · exact ⟨k, mem_range.mpr h, hk⟩
  · have vanish : ∀ m, p ≤ m + 2 → shift m % p = 0 :=
      fun m hm => Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp.pos hm)
    exact ⟨p - 2, mem_range.mpr (by omega),
      (vanish _ (by omega)).trans ((vanish k (by omega)).symm.trans hk)⟩

/-- 存在无限指标集，其中任意有限子集都有任意大的共同平移量，使平移后的各项都是素数。 -/
def Recurrent (h : ℕ → ℕ) : Prop :=
  ∃ s : Set ℕ, s.Infinite ∧ ∀ t : Finset ℕ, (↑t : Set ℕ) ⊆ s →
    ∀ N : ℕ, ∃ b > N, ∀ i ∈ t, (h i + b).Prime

/-- 将 b i 用作阶乘序列的下标。选取下一个平移量时只需照顾截至该下标的有限前缀。
由于 u 严格递增，b i 不超过 u (b i)，因此连对角线上的和也有真因子 b i。 -/
theorem of_recurrent (h : Recurrent shift) : type_of% @OMA.S_mo_496898.main := by
  obtain ⟨s, hs, htr⟩ := h
  obtain ⟨u, hu, hmem⟩ := Nat.exists_strictMono_subsequence (P := fun n => n ∈ s)
    (fun n => by obtain ⟨m, hm, hnm⟩ := hs.exists_gt n; exact ⟨m, hnm, hm⟩)
  have next (k : ℕ) : ∃ c > k, ∀ i ≤ k, (shift (u i) + c).Prime := by
    have sub : (↑((range (k + 1)).image u) : Set ℕ) ⊆ s := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hmem i
    obtain ⟨c, hkc, hc⟩ := htr _ sub k
    exact ⟨c, hkc, fun i hi => hc _ (mem_image_of_mem u (mem_range.mpr (by omega)))⟩
  choose g hgt hprime using next
  let b : ℕ → ℕ := fun n => Nat.recOn n 2 fun _ => g
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun n => hgt (b n)
  refine ⟨fun i => shift (u (b i)), b, shift_strictMono.comp (hu.comp hb), hb, ?_, ?_⟩
  · intro i j hij
    cases j with
    | zero => omega
    | succ j => exact hprime (b j) (b i) (hb.monotone (by omega))
  · intro i j hji
    have hbj : 1 < b j := lt_of_lt_of_le (by decide : 1 < 2) (hb.monotone (Nat.zero_le j))
    have hd : b j ∣ shift (u (b i)) :=
      Nat.dvd_factorial (by omega) ((hb.monotone hji).trans
        (hu.le_apply.trans (Nat.le_add_right _ 2)))
    have hlt : b j < shift (u (b i)) + b j :=
      Nat.lt_add_of_pos_left (Nat.factorial_pos _)
    refine ⟨hbj.trans hlt, fun hp => ?_⟩
    exact (hp.eq_one_or_self_of_dvd _ (dvd_add hd (dvd_refl _))).elim
      (ne_of_gt hbj) (ne_of_lt hlt)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-- 每个有限事件族可使用不同的概率测度。先用紧致性统一测度，再用 Bergelson 交集引理提取无限子族。 -/
lemma compact_hits {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    (E : ℕ → Set X) (he : ∀ i, IsClopen (E i)) (δ : ℝ≥0) (hd : 0 < δ)
    (mass : ∀ t : Finset ℕ, ∃ μ : ProbabilityMeasure X, ∀ i ∈ t, δ ≤ μ (E i)) :
    ∃ x : X, {i | x ∈ E i}.Infinite := by
  let F (i : ℕ) := {μ : ProbabilityMeasure X | δ ≤ μ (E i)}
  have closed (i : ℕ) : IsClosed (F i) := by
    have cont : Continuous (fun μ : ProbabilityMeasure X => μ (E i)) :=
      continuous_iff_continuousAt.mpr fun _ =>
        ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (he i)
    exact isClosed_le continuous_const cont
  obtain ⟨μ, hμ⟩ := CompactSpace.iInter_nonempty closed (fun s => by
    obtain ⟨μ, hm⟩ := mass s
    exact ⟨μ, Set.mem_iInter₂.mpr hm⟩)
  have lb (i : ℕ) : (δ : ℝ≥0∞) ≤ (μ : Measure X) (E i) := by
    rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure]
    exact ENNReal.coe_le_coe.mpr (Set.mem_iInter.mp hμ i)
  obtain ⟨s, hs, hpos⟩ := bergelson' (fun i => (he i).isOpen.measurableSet)
    (ENNReal.coe_ne_zero.mpr hd.ne') lb
  have inter : (⋂ i : s, E i.val).Nonempty := by
    refine CompactSpace.iInter_nonempty (fun i : s => (he i.val).isClosed) ?_
    intro t
    have hsub : (↑(t.image Subtype.val) : Set ℕ) ⊆ s := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact i.property
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero
      (hpos hsub (t.image Subtype.val).finite_toSet).ne'
    exact ⟨x, Set.mem_iInter₂.mpr fun i hi =>
      Set.mem_iInter₂.mp hx i.val (Finset.mem_image_of_mem Subtype.val hi)⟩
  obtain ⟨x, hx⟩ := inter
  exact ⟨x, hs.mono fun i hi => Set.mem_iInter.mp hx ⟨i, hi⟩⟩

/-- 每个平移量只记录有限个坐标。命中坐标 k 就保证平移量大于 k。 -/
def pattern (h : ℕ → ℕ) (b : ℕ) : ℕ → Bool :=
  fun k => decide (k < b ∧ (h k + b).Prime)

def coord (k : ℕ) : Set (ℕ → Bool) := {x | x k = true}

lemma coord_clopen (k : ℕ) : IsClopen (coord k) :=
  (isClopen_discrete {true}).preimage (continuous_apply k)

lemma recurrent_of_point {h : ℕ → ℕ} {x : ℕ → Bool}
    (hx : x ∈ closure (Set.range (pattern h))) (hinf : {k | x k = true}.Infinite) :
    Recurrent h := by
  refine ⟨_, hinf, fun t ht N => ?_⟩
  obtain ⟨j, hj, hjN⟩ := hinf.exists_gt N
  let U := ⋂ k ∈ insert j t, coord k
  have ho : IsOpen U := (isClopen_biInter_finset fun k _ => coord_clopen k).isOpen
  have hmem : x ∈ U := by
    refine Set.mem_iInter₂.mpr fun k hk => ?_
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hj
    · exact ht hk
  obtain ⟨_, hy, b, rfl⟩ := mem_closure_iff_nhds.mp hx U (ho.mem_nhds hmem)
  have hb (k : ℕ) (hk : k ∈ insert j t) : k < b ∧ (h k + b).Prime :=
    of_decide_eq_true (Set.mem_iInter₂.mp hy k hk)
  exact ⟨b, hjN.trans (hb j (Finset.mem_insert_self _ _)).1,
    fun k hk => (hb k (Finset.mem_insert_of_mem hk)).2⟩

/-- 只要求每个有限组集存在同一个概率测度，令其中每一组的命中概率都有统一正下界。 -/
def BlockEstimate (h : ℕ → ℕ) : Prop :=
  ∃ (B : ℕ → Finset ℕ) (δ : ℝ≥0), 0 < δ ∧ (∀ i, ∀ k ∈ B i, i ≤ k) ∧
    ∀ t : Finset ℕ, ∃ μ : ProbabilityMeasure ℕ, ∀ i ∈ t,
      δ ≤ μ {b | ∃ k ∈ B i, k < b ∧ (h k + b).Prime}

theorem recurrent_of_blocks {h : ℕ → ℕ} (est : BlockEstimate h) : Recurrent h := by
  obtain ⟨B, δ, hd, hB, hm⟩ := est
  let K := closure (Set.range (pattern h))
  have : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let f : ℕ → K := fun b => ⟨pattern h b, subset_closure (Set.mem_range_self b)⟩
  let E (i : ℕ) : Set K := Subtype.val ⁻¹' (⋃ k ∈ B i, coord k)
  have he (i : ℕ) : IsClopen (E i) :=
    (isClopen_biUnion_finset fun k _ => coord_clopen k).preimage continuous_subtype_val
  have mass (t : Finset ℕ) : ∃ ν : ProbabilityMeasure K, ∀ i ∈ t, δ ≤ ν (E i) := by
    obtain ⟨μ, hμ⟩ := hm t
    have hmf : Measurable f := measurable_of_countable _
    refine ⟨μ.map hmf.aemeasurable, fun i hi => ?_⟩
    rw [ProbabilityMeasure.map_apply _ _ (he i).isOpen.measurableSet]
    refine (hμ i hi).trans (μ.apply_mono ?_)
    rintro b ⟨k, hk, hb⟩
    exact Set.mem_iUnion₂.mpr ⟨k, hk, decide_eq_true hb⟩
  obtain ⟨x, hx⟩ := compact_hits E he δ hd mass
  apply recurrent_of_point x.property
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨i, hi, hiN⟩ := hx.exists_gt N
  change x.val ∈ ⋃ k ∈ B i, coord k at hi
  obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.mp hi
  exact ⟨k, hmem, hiN.trans_le (hB i k hk)⟩

theorem of_blocks (est : BlockEstimate shift) : type_of% @OMA.S_mo_496898.main :=
  of_recurrent (recurrent_of_blocks est)

/-- 只计算恰好命中一个指标的事件。这些事件互不相交，故可将其概率相加以估计并集。 -/
lemma union_lower (μ : Measure ℕ) [IsFiniteMeasure μ] (B : Finset ℕ)
    (A : ℕ → Set ℕ) (hB : 0 < B.card) (u v : ℝ) (hv : 0 ≤ v)
    (single : ∀ k ∈ B, u / B.card ≤ μ.real (A k))
    (pairs : ∀ k ∈ B, ∀ l ∈ B, k ≠ l → μ.real (A k ∩ A l) ≤ v / (B.card : ℝ) ^ 2) :
    u - v ≤ μ.real (⋃ k ∈ B, A k) := by
  let R (k : ℕ) := ⋃ l ∈ B.erase k, A k ∩ A l
  let U (k : ℕ) := A k \ R k
  have hp : 0 < (B.card : ℝ) := by exact_mod_cast hB
  have disj : Set.PairwiseDisjoint (↑B) U := by
    intro k _ l hl hkl
    refine Set.disjoint_left.mpr fun x hx hy => hx.2 ?_
    exact Set.mem_iUnion₂.mpr ⟨l, mem_erase.mpr ⟨Ne.symm hkl, hl⟩, hx.1, hy.1⟩
  have hlower (k : ℕ) (hk : k ∈ B) : (u - v) / B.card ≤ μ.real (U k) := by
    have hr : μ.real (R k) ≤ v / B.card := by
      calc
        _ ≤ ∑ l ∈ B.erase k, μ.real (A k ∩ A l) :=
          measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _l ∈ B.erase k, v / (B.card : ℝ) ^ 2 :=
          sum_le_sum fun l hl => pairs k hk l (mem_erase.mp hl).2 (mem_erase.mp hl).1.symm
        _ ≤ ∑ _l ∈ B, v / (B.card : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
        _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp
    rw [sub_div]
    exact (sub_le_sub (single k hk) hr).trans (le_measureReal_sdiff (measure_ne_top _ _))
  calc
    u - v = ∑ _k ∈ B, (u - v) / B.card := by rw [sum_const, nsmul_eq_mul]; field_simp
    _ ≤ ∑ k ∈ B, μ.real (U k) := sum_le_sum hlower
    _ = μ.real (⋃ k ∈ B, U k) :=
      (measureReal_biUnion_finset disj (fun _ _ => MeasurableSet.of_discrete)).symm
    _ ≤ _ := measureReal_mono (Set.iUnion₂_mono fun _ _ => Set.sdiff_subset) (measure_ne_top _ _)

def hit (h : ℕ → ℕ) (k : ℕ) : Set ℕ := {b | k < b ∧ (h k + b).Prime}
end FactorialShifts

namespace Tri
open BFM_H3.OAI.LargePrimeGaps FactorialShifts
open Filter MeasureTheory Finset
open scoped NNReal ENNReal
noncomputable section

lemma positive_series {n : ℕ} (r : Fin n → ℕ) : 0 < g9 (offsets (shift ∘ r)) := by
  let H := offsets (shift ∘ r)
  let y := 2 * H.card + 2
  have hy : 1 < y := by unfold y; omega
  have hys : 2 * H.card ≤ y := by unfold y; omega
  rw [vG H hy hys]
  apply mul_pos _ (CZ H hy hys).1
  apply prod_pos
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  obtain ⟨a,ha,hm⟩ := admissible p hprime
  have hlt : g7 H p < p := by
    let S := (range p).erase a
    have hsub : (H.image fun t => t % (p:ℤ)) ⊆ S.image (fun i : ℕ => (i:ℤ)) := by
      intro t ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      refine mem_image.mpr ⟨shift (r i) % p,mem_erase.mpr ⟨hm _,mem_range.mpr
        (Nat.mod_lt _ hprime.pos)⟩,?_⟩
      simp
    apply lt_of_le_of_lt ((card_le_card hsub).trans card_image_le)
    simpa [S] using card_erase_lt_of_mem (s := range p) (mem_range.mpr ha)
  have hp' : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
  have hg : (g7 H p : ℝ) < p := by exact_mod_cast hlt
  have pos : (0:ℝ) < p := by linarith
  exact div_pos (sub_pos.mpr ((div_lt_one pos).mpr hg))
    (pow_pos (sub_pos.mpr ((div_lt_one pos).mpr hp')) _)

lemma index_est (s : Finset ℕ) (hs : s.Nonempty)
    (g : ℕ → ℝ → ℝ) (h : ∀ i, Profile (g i))
    (hc : ∀ i, 0 < finMass (g i) ^ 2)
    (hsmall : ∑ i ∈ s, moment (g i) ≤ 1/2000) :
    ∃ (μ : FiniteMeasure ℕ) (C : ℝ), 0 < C ∧ (μ : Measure ℕ).real Set.univ ≤ 2 * C ∧
      (∀ i ∈ s, C * finMass (g i) ^ 2 / 8 ≤ (μ : Measure ℕ).real (hit shift i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (μ : Measure ℕ).real (hit shift i ∩ hit shift j) ≤
        6 * C * finMass (g i) ^ 2 * finMass (g j) ^ 2) := by
  let e := (Fintype.equivFin s).symm
  let r := fun i => (e i).val
  have he (x : s) : r (e.symm x) = x.val := by simp [r]
  have hr : Function.Injective r := Subtype.val_injective.comp e.injective
  have hS := positive_series r
  have hs' : 0 < Fintype.card s := by simpa using card_pos.mpr hs
  have hsum : ∑ i, moment ((g ∘ r) i) ≤ 1/2000 := by
    rw [show (fun i => moment ((g ∘ r) i)) = (fun x : s => moment (g x.val)) ∘ e from rfl]
    exact (Equiv.sum_comp e (fun x : s => moment (g x.val))).trans_le
      (by rw [Finset.sum_coe_sort s (fun i => moment (g i))]; exact hsmall)
  obtain ⟨μ,hu,hl,hp⟩ := finite_est (g := g ∘ r) (fun i => h _) hsum
    (shift_strictMono.injective.comp hr) hS (fun i => hc _) hs' (s.sup id)
  refine ⟨μ,_,hS,hu,fun i hi => ?_,fun i hi j hj hij => ?_⟩
  · have hh := hl (e.symm ⟨i,hi⟩)
    simp only [Function.comp_apply,he] at hh
    apply hh.trans
    apply measureReal_mono _ (measure_ne_top _ _)
    intro m hm
    have hsi : i ≤ s.sup id := le_sup (f := id) hi
    exact ⟨hsi.trans_lt hm.2,by rw [Nat.add_comm]; exact hm.1⟩
  · have hh := hp (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)
      (fun H => hij (congrArg Subtype.val (e.symm.injective H)))
    simp only [Function.comp_apply,he] at hh
    apply le_trans _ hh
    apply measureReal_mono _ (measure_ne_top _ _)
    intro m hm
    exact ⟨by change (m+shift i).Prime; rw [Nat.add_comm]; exact hm.1.2,
      by change (m+shift j).Prime; rw [Nat.add_comm]; exact hm.2.2⟩

def group (J : ℕ → ℕ) (i : ℕ) := (range (J i)).image (Nat.pair i)

lemma group_card (J : ℕ → ℕ) (i : ℕ) : (group J i).card = J i := by
  have hinj : Function.Injective (Nat.pair i) := fun _ _ heq => (Nat.pair_eq_pair.mp heq).2
  rw [group,card_image_of_injective _ hinj,card_range]

lemma group_id {J : ℕ → ℕ} {i k : ℕ} (hk : k ∈ group J i) : (Nat.unpair k).1 = i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hk
  simp

lemma group_prob {J : ℕ → ℕ} {i : ℕ} (hi : 0 < J i)
    (μ : FiniteMeasure ℕ) (C : ℝ) (hC : 0 < C) (hu : (μ : Measure ℕ).real Set.univ ≤ 2*C)
    (hl : ∀ k ∈ group J i, C * (1 / (1000 * J i)) / 8 ≤ (μ : Measure ℕ).real (hit shift k))
    (hp : ∀ k ∈ group J i, ∀ l ∈ group J i, k ≠ l →
      (μ : Measure ℕ).real (hit shift k ∩ hit shift l) ≤
        6 * C * (1 / (1000 * J i)) * (1 / (1000 * J i))) :
    (0.00005 : ℝ≥0) ≤ μ.normalize {b | ∃ k ∈ group J i, k < b ∧ (shift k + b).Prime} := by
  have hb := union_lower (μ : Measure ℕ) (group J i) (hit shift) (by rwa [group_card])
    (C/8000) (6*C/1000000) (by positivity) (by
      intro k hk
      rw [group_card]
      apply le_trans _ (hl k hk)
      exact le_of_eq (by ring)) (by
      intro k hk l hl' hne
      rw [group_card]
      apply (hp k hk l hl' hne).trans
      exact le_of_eq (by ring))
  let E := {b | ∃ k ∈ group J i, k < b ∧ (shift k + b).Prime}
  have heq : (⋃ k ∈ group J i, hit shift k) = E := by
    ext x
    simp only [E,Set.mem_iUnion,Set.mem_ofPred_eq,hit,exists_prop]
  rw [heq,FiniteMeasure.measureReal_eq_coe_coeFn,μ.self_eq_mass_mul_normalize E,
    NNReal.coe_mul] at hb
  change (μ.mass : ℝ) ≤ 2*C at hu
  have hnn : 0 ≤ (μ.normalize E : ℝ) := NNReal.coe_nonneg _
  have hlb := hb.trans (mul_le_mul_of_nonneg_right hu hnn)
  apply NNReal.coe_le_coe.mp
  change ((0.00005 : ℝ≥0) : ℝ) ≤ (μ.normalize E : ℝ)
  norm_num
  apply le_of_mul_le_mul_left _ hC
  linarith

/-- 每一组的一阶矩预算按几何级数衰减。无论取多少组，同一截断函数都适用。 -/
theorem factorial_blocks : BlockEstimate shift := by
  let ε := fun i : ℕ => (1/2:ℝ) / 2 / 2^i
  have he (i : ℕ) : 0 < ε i := by unfold ε; positivity
  choose J u hJ hu hmass hm using fun i => makeProfile (he i)
  let g := fun k : ℕ => u (Nat.unpair k).1
  have hg : ∀ k, Profile (g k) := fun _ => hu _
  have hc (k : ℕ) : 0 < finMass (g k) ^ 2 := by
    unfold finMass g
    rw [hmass]
    have := hJ (Nat.unpair k).1
    positivity
  refine ⟨group J,0.00005,by norm_num,?_,?_⟩
  · intro i k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact Nat.left_le_pair i j
  intro t
  let T := insert 0 t
  let s := T.biUnion (group J)
  have sub : ∀ i ∈ T, group J i ⊆ s :=
    fun i hi _ hk => mem_biUnion.mpr ⟨i,hi,hk⟩
  have hs : s.Nonempty :=
    (card_pos.mp (show 0 < (group J 0).card by rw [group_card]; exact hJ _)).mono
      (sub 0 (mem_insert_self _ _))
  have hdis : Set.PairwiseDisjoint (T : Set ℕ) (group J) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun k hi hj => hij ((group_id hi).symm.trans (group_id hj))
  have hsmall : ∑ k ∈ s, moment (g k) ≤ 1/2000 := by
    have hsum : ∑ i ∈ T, ε i ≤ 1/2 :=
      sum_le_hasSum T (fun i _ => (he i).le) (hasSum_geometric_two' (1/2:ℝ))
    unfold s
    rw [sum_biUnion hdis]
    calc
      _ ≤ ∑ i ∈ T, ε i / 1000 := by
        apply sum_le_sum
        intro i _
        have eq : ∑ k ∈ group J i, moment (g k) = ∑ _k ∈ group J i, moment (u i) := by
          exact sum_congr rfl fun k hk => by rw [show g k = u i by unfold g; rw [group_id hk]]
        rw [eq,sum_const,nsmul_eq_mul,group_card]
        exact hm _
      _ ≤ _ := by rw [← sum_div]; linarith
  obtain ⟨μ,C,hC,ht,hl,hp⟩ := index_est s hs g hg hc hsmall
  refine ⟨μ.normalize, fun i hi => ?_⟩
  have hsub := sub i (mem_insert_of_mem hi)
  have hkg (k : ℕ) (hk : k ∈ group J i) :
      finMass (g k) ^ 2 = 1 / (1000 * J i) := by
    unfold finMass g
    rw [group_id hk,hmass]
  apply group_prob (hJ i) μ C hC ht
  · intro k hk
    rw [← hkg k hk]
    exact hl k (hsub hk)
  · intro k hk l hu' hne
    have H := hp k (hsub hk) l (hsub hu') hne
    rwa [hkg k hk,hkg l hu'] at H

end
end Tri

theorem OMA.solution : type_of% @OMA.S_mo_496898.main :=
  FactorialShifts.of_blocks Tri.factorial_blocks
