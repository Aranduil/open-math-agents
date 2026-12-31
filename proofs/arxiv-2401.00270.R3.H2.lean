import OMAReductions.R_arxiv_2401_00270_R3
import Mathlib

open Finset Filter in
private def LowerSieve : Prop :=
  ∀ (N : ℕ) (B : ℝ), ∃ m : ℝ, 0 < m ∧ ∀ᶠ x : ℝ in atTop,
    let t (i : Fin (N+1)) := Real.log x ^ (1 / 10 : ℝ) * (16 : ℝ) ^ i.val
    let P (i : Fin (N+1)) := (range (⌊Real.exp (2 * t i)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp (t i) < (q : ℝ))
    let w := Real.log x ^ max B 1
    let M (n : ℕ) := (∏ r ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (r : ℝ) / ((r : ℝ) - 1)) *
      (if ∀ r ∈ n.primeFactors, w < (r : ℝ) then 1 else 0)
    let d (a h : ℕ) := ((a * h : ℕ) : ℤ) - 2
    let Q (a : ℕ) := (Icc 1 (⌊2*x⌋₊ + 2)).filter (fun h : ℕ =>
      h.Prime ∧ h % 4 = 3 ∧ x < (d a h : ℝ) ∧ (d a h : ℝ) ≤ 2*x)
    ∀ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
      let a := ∏ i, (u i).val
      m * x / ((a : ℝ) * Real.log x) ≤ ∑ h ∈ Q a, M (d a h).toNat
/- 
改编自 Félix Doublet 发起的 bcc-primes（OpenAI Codex，GPT-6），版本 e5375e40。
包含 Scott D. Hughes 的 chowla-shifted-primes-lean v1.0.0 的改编。
Copyright 2026 Scott D. Hughes. Apache License 2.0.
https://github.com/FelixDou/bcc-primes
合并数学依赖，裁剪无关结论，适配 Lean 4.33.1。
-/
/- Siegel–Walfisz 部分从 openai/math，OAI.NumberTheory.PrimeGaps
(3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0) 改编。
沿用 open-math-agents 的 Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1
与 Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.H1 中的移植。 -/
section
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
def divisorMultiplicity (k n : ℕ) : ℕ := (𝒲 ^ k) n
theorem divisorMultiplicity_succ (k n : ℕ) :
    divisorMultiplicity (k+1) n = ∑ d ∈ n.divisors, divisorMultiplicity k d := by
  simp only [divisorMultiplicity, pow_succ, 𝕾 ]
theorem reciprocal_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ 𝒪 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (𝒪 1 Q).sigma fun q => q.divisors
  let t := (𝒪 1 Q) ×ˢ (𝒪 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝓆.mp hx
    obtain ⟨hq1,hqQ⟩ := 𝒳.mp hq
    obtain ⟨hdq,hq0⟩ := 𝒻.mp hd
    have hd0 : 0 < d := 𝔍 hdq hq1
    have hdle : d ≤ q := 𝔎 hq1 hdq
    have hdivpos : 0 < q/d := 𝕥 hdle hd0
    exact 𝕢.mpr ⟨𝒳.mpr ⟨hd0, hdle.trans hqQ⟩,
      𝒳.mpr ⟨hdivpos, (𝔃 q d).trans hqQ⟩⟩
  have he_inj : 𝖂 e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝓆.mp hx
    obtain ⟨hq',hd'⟩ := 𝓆.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒻.mp hd).1
    have hdq' : d' ∣ q' := (𝒻.mp hd').1
    have hqq : q = q' := by
      rw [← 𝔘 hdq, ← 𝔘 hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [𝔴 ]
    apply 𝒦 rfl
    intro q hq
    rw [𝔧 ]
    apply 𝒦 rfl
    intro d hd
    have hdq := (𝒻.mp hd).1
    dsimp only [e]
    rw [div_div, ← 𝔸 , 𝕬 hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [𝓻 he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) :=
      𝒶 (𝔚.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒯 _)) (𝒯 _))
    _ = _ := by
      simp only [t, 𝕡 , div_eq_mul_inv, 𝓚 , 𝒽 ,
        harmonic_eq_sum_Icc, 𝔶 , 𝔷 , 𝔢 ]
      rw [𝔁 ]
theorem sum_divisorMultiplicity_reciprocal_le (k Q : ℕ) :
    (∑ q ∈ 𝒪 1 Q, (divisorMultiplicity k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := 𝔦.mpr hQ
      simp [divisorMultiplicity, 𝕼 , ite_div, hQ1]
  | succ k ih =>
    have h := reciprocal_divisor_sum_le (fun n => (divisorMultiplicity k n : ℝ))
      (fun n => 𝒯 _) Q
    simp only [divisorMultiplicity_succ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, 𝔶 , 𝔷 , 𝔢 ]
      exact 𝓐 fun _ _ => inv_nonneg.mpr (𝒯 _))
noncomputable def residueSlice (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (𝒵 L U).filter (fun n => n % q = c), f n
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
  (𝒰 q).sup fun c => if 𝓗 c q then
    𝖒 (|residuePrefix 𝒜 ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem endpointClassError_le (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : 𝓗 c q) :
    |residuePrefix 𝒜 X q c - (X:ℝ)/q.totient| ≤
      (endpointError X q : ℝ) := by
  have h := į (f := fun c => if 𝓗 c q then
    𝖒 (|residuePrefix 𝒜 ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (𝓔.mpr hc)
  have hr := 𝔈.mpr h
  simpa only [if_pos hcop, Ğ , 𝓷 , endpointError] using hr
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ 𝒪 1 ⌊x^(1/2:ℝ) * (𝒢 x)^(-b)⌋₊,
        (endpointError x q : ℝ)) ≤ M*x*(𝒢 x)^(-A)
theorem harmonic_le_twice_log {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ 𝒢 (X:ℝ)) :
    (harmonic Q : ℝ) ≤ 2 * 𝒢 (X:ℝ) := by
  have hmono : (harmonic Q : ℝ) ≤ (harmonic X : ℝ) := by
    simp only [harmonic, 𝔶 , 𝔷 , 𝔢 ]
    exact 𝒶 (ī hQX) (by intros; positivity)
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
  ∑ n∈𝒵 0 ⌊x⌋₊, χ (n:ZMod q)*(𝒜 n:ℂ)
noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0
theorem character_prefix_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗 c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterPrefix x χ=
      (q.totient:ℂ)*(residuePrefix 𝒜 ⌊x⌋₊ q c:ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓖 c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c := by
    rw [Ľ ,Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold primeCharacterPrefix
  simp_rw [𝒽 ,←mul_assoc]
  rw [𝔁 ]
  simp_rw [←𝓚 ,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,𝕞 ,𝓡 ,𝒽 ]
  apply 𝒦 rfl
  intro n _
  split_ifs <;> simp
theorem character_error_orthogonality (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗 c q) :
    ∑ χ : DirichletCharacter ℂ q, χ (c:ZMod q)⁻¹*primeCharacterError x χ=
      (q.totient:ℂ)*((residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ) := by
  classical
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q) := (𝓖 c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,𝕳 ]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (𝓜.mpr hq)
  simp only [primeCharacterError,mul_sub,𝔡 ]
  rw [character_prefix_orthogonality x hq hc hcop]
  simp only [mul_ite,mul_zero,Ĥ ,𝔏 ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp
theorem endpointClassError_le_character_sum (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : 𝓗 c q) :
    |residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q, ‖primeCharacterError x χ‖)/(q.totient:ℝ) := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh := character_error_orthogonality x hq hc hcop
  calc
    _ = ‖(q.totient:ℂ)*((residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖ := by
      rw [norm_mul,𝕔 ,𝒴 ,𝒱 ,mul_comm]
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
  · exact 𝔈.mp (endpointClassError_le_character_sum x hq (𝓔.mp hc) hcop)
  · exact bot_le
theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(𝒵 0 X).filter (fun n => ¬𝓗 n q),
      𝒜 n)≤(Nat.log 2 X:ℝ)*𝒢 q := by
  classical
  let S := (𝒵 0 X).filter (fun n => ¬𝓗 n q ∧ 𝒜 n≠0)
  have he : (∑ n∈(𝒵 0 X).filter (fun n => ¬𝓗 n q),
      𝒜 n)=∑ n∈S,𝒜 n := by
    simp only [S,𝓡 ]
    apply 𝒦 rfl
    intro n _
    by_cases hcop : 𝓗 n q <;> by_cases hn : 𝒜 n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩ := 𝒹.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩ := 𝕹.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p∣q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k := 𝕫 hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (𝓑.mp hnI).2
    apply 𝒻.mpr 
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,𝒜 n :=
      𝒶 hsub (fun _ _ _ => 𝒸 )
    _ = 𝒢 ((q^(Nat.log 2 X):ℕ):ℝ) := 𝓵 
    _ = _ := by rw [𝕚 ,𝔥 ]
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
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have hsame (n : ℕ) (hn : 𝓗 n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
    simpa only [𝔀 ] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬𝓗 n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((𝓖 n q).mp h))
  calc
    _ = ‖∑ n∈𝒵 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒜 n:ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix,sub_mul,𝔡 ]
    _ ≤ ∑ n∈𝒵 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (𝒜 n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈(𝒵 0 ⌊x⌋₊).filter (fun n => ¬𝓗 n q),𝒜 n := by
      rw [𝓡 ]
      apply 𝒬 
      intro n _
      by_cases hn : 𝓗 n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,𝒴 ,𝒱 ,
          abs_of_nonneg 𝒸 ]
        exact mul_le_of_le_one_left 𝒸 
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq
theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have he : primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter=
      primeCharacterPrefix x χ-primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError,primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ
theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖≤‖primeCharacterError x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ-primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)
theorem characterMeanError_le_primitive_average (x : ℝ) {q : ℕ} (hq : 0<q) :
    characterMeanError x q≤
      (∑ χ : DirichletCharacter ℂ q,‖primeCharacterError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr hq
  have hcard : 𝕆 (DirichletCharacter ℂ q)=q.totient := by
    simpa only [𝔜 ] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold characterMeanError
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q,(‖primeCharacterError x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q))/(q.totient:ℝ) :=
      div_le_div_of_nonneg_right (𝒬 (fun χ _ => primeCharacterError_le_primitive x hq χ)) hphi.le
    _ = _ := by
      rw [𝓊 ,𝔙 ,𝕲 ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'
noncomputable def primitiveErrorMass (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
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
  have hi : 𝕗 i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d =>
    (𝓀 : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : 𝓀.image i⊆S := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := 𝔵.mp hp
    exact 𝓆.mpr ⟨𝒻.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
      𝒹.mpr ⟨𝔏 _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ p∈𝓀.image i,‖primeCharacterError x p.2‖ := by
      rw [𝓻 (fun _ _ _ _ h => hi h)]
    _ ≤ ∑ p∈S,‖primeCharacterError x p.2‖ :=
      𝒶 hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by rw [𝔴 ]; rfl
theorem endpointError_le_primitive_conductors (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := by
  apply (endpointError_le_characterMeanError x hq).trans
  apply (characterMeanError_le_primitive_average x hq).trans
  exact add_le_add_left (div_le_div_of_nonneg_right (induced_primitive_sum_le x hq) (𝒯 _)) _
theorem nat_le_card_divisors_mul_totient (q : ℕ) : q≤q.divisors.card*q.totient := by
  calc
    q = ∑ d∈q.divisors,d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _d∈q.divisors,q.totient := by
      apply 𝒬 
      intro d hd
      exact 𝔎 (𝓜.mpr (𝓫 (𝒻.mp hd).2))
        (Nat.totient_dvd_of_dvd (𝒻.mp hd).1)
    _ = _ := by simp
theorem divisorMultiplicity_two (q : ℕ) : divisorMultiplicity 2 q=q.divisors.card := by
  rw [show 2=1+1 from rfl,divisorMultiplicity_succ]
  calc
    _ = ∑ _d∈q.divisors,1 := by
      apply 𝒦 rfl
      intro d hd
      simp [divisorMultiplicity,𝔛 
        (𝔍 (𝒻.mp hd).1 (𝓫 (𝒻.mp hd).2)).ne']
    _ = _ := by simp
theorem sum_totient_reciprocal_le (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2 := by
  apply le_trans (𝒬 (g:=fun q => (divisorMultiplicity 2 q:ℝ)/(q:ℝ)) ?_)
    (sum_divisorMultiplicity_reciprocal_le 2 Q)
  intro q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast (𝒳.mp hq).1
  have hp : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr (𝒳.mp hq).1
  rw [divisorMultiplicity_two,div_le_div_iff₀ hp hq0,one_mul]
  exact_mod_cast nat_le_card_divisors_mul_totient q
theorem reciprocal_totient_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      (∑ d ∈ 𝒪 1 Q, f d / (d.totient : ℝ)) * (harmonic Q : ℝ)^2 := by
  classical
  let s := (𝒪 1 Q).sigma fun q => q.divisors
  let t := (𝒪 1 Q) ×ˢ (𝒪 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝓆.mp hx
    obtain ⟨hq1,hqQ⟩ := 𝒳.mp hq
    obtain ⟨hdq,hq0⟩ := 𝒻.mp hd
    have hd0 : 0 < d := 𝔍 hdq hq1
    have hdle : d ≤ q := 𝔎 hq1 hdq
    have hdivpos : 0 < q/d := 𝕥 hdle hd0
    exact 𝕢.mpr ⟨𝒳.mpr ⟨hd0, hdle.trans hqQ⟩,
      𝒳.mpr ⟨hdivpos, (𝔃 q d).trans hqQ⟩⟩
  have he_inj : 𝖂 e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝓆.mp hx
    obtain ⟨hq',hd'⟩ := 𝓆.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝒻.mp hd).1
    have hdq' : d' ∣ q' := (𝒻.mp hd').1
    have hqq : q = q' := by
      rw [← 𝔘 hdq, ← 𝔘 hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒪 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ)) ≤
      ∑ x ∈ s, f (e x).1 / (e x).1.totient / (e x).2.totient := by
    dsimp only [s]
    rw [𝔴 ]
    apply 𝒬 
    intro q hq
    rw [𝔧 ]
    apply 𝒬 
    intro d hd
    have hdq := (𝒻.mp hd).1
    have hq0 : 0<q := (𝒳.mp hq).1
    have hd0 : 0<d := 𝔍 hdq hq0
    have hk0 : 0<q/d := 𝕥 (𝔎 hq0 hdq) hd0
    have ht : (d.totient:ℝ)*(q/d).totient≤q.totient := by
      have hh := Nat.totient_super_multiplicative d (q/d)
      rw [𝕬 hdq] at hh
      exact_mod_cast hh
    dsimp only [e]
    rw [div_div]
    exact div_le_div_of_nonneg_left (hf d) (mul_pos
      (by exact_mod_cast 𝓜.mpr hd0) (by exact_mod_cast 𝓜.mpr hk0)) ht
  apply hsum.trans
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) := by
      rw [𝓻 he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) :=
      𝒶 (𝔚.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒯 _)) (𝒯 _))
    _ = (∑ d∈𝒪 1 Q,f d/(d.totient:ℝ))*(∑ k∈𝒪 1 Q,(1:ℝ)/k.totient) := by
      simp only [t,𝕡 ,div_eq_mul_inv,one_mul,𝓚 ,𝒽 ]
      rw [𝔁 ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q)
      (𝓐 (fun _ _ => div_nonneg (hf _) (𝒯 _)))
theorem endpointErrors_le_primitive_weighted_sum (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(endpointError x q:ℝ))≤
      (∑ d∈𝒪 1 Q,primitiveErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
      (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 Q := by
  calc
    _ ≤ ∑ q∈𝒪 1 Q,((∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ)+
        (Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q) :=
      𝒬 (fun q hq => endpointError_le_primitive_conductors x (𝒳.mp hq).1)
    _ = (∑ q∈𝒪 1 Q,(∑ d∈q.divisors,primitiveErrorMass x d)/(q.totient:ℝ))+
        ∑ q∈𝒪 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 q := 𝓊 
    _ ≤ _ := by
      apply add_le_add (reciprocal_totient_divisor_sum_le _ (primitiveErrorMass_nonneg x) Q)
      calc
        _ ≤ ∑ _q∈𝒪 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*𝒢 Q := by
          apply 𝒬 
          intro q hq
          exact mul_le_mul_of_nonneg_left (𝓦 
            (by exact_mod_cast (𝒳.mp hq).1) (by exact_mod_cast (𝒳.mp hq).2))
            (𝒯 _)
        _ = _ := by simp [mul_assoc]
noncomputable def arithmeticCutoff (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    arithmeticCutoff T f n=if n≤T then f n else 0 := rfl
theorem vaughan_identity (U V : ℕ) :
    𝒜 =
      arithmeticCutoff U 𝒜 +
      arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*𝓸 -
      arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
        arithmeticCutoff U 𝒜 *(𝒲 :ArithmeticFunction ℝ)+
      ((𝒞 :ArithmeticFunction ℝ)-arithmeticCutoff V 𝒞 )*
        (𝒜 -arithmeticCutoff U 𝒜 )*
        (𝒲 :ArithmeticFunction ℝ) := by
  rw [←𝕺 ]
  have hmu : (𝒞 :ArithmeticFunction ℝ)*𝒲 =1 :=
    𝖀 
  linear_combination
    (arithmeticCutoff U 𝒜 -𝒜 )*hmu
noncomputable def vaughanSecondCoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  (𝒜 -arithmeticCutoff U 𝒜 )*
    (𝒲 :ArithmeticFunction ℝ)
theorem vaughanSecondCoefficient_eq (U n : ℕ) :
    vaughanSecondCoefficient U n=
      ∑ d∈n.divisors,if U<d then 𝒜 d else 0 := by
  rw [vaughanSecondCoefficient,𝕿 ]
  apply 𝒦 rfl
  intro d _
  change 𝒜 d-(if d≤U then 𝒜 d else 0)=_
  by_cases hd : d≤U
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
theorem vaughanSecondCoefficient_nonneg (U n : ℕ) :
    0≤vaughanSecondCoefficient U n := by
  rw [vaughanSecondCoefficient_eq]
  exact 𝓐 (fun _ _ => by split_ifs <;> positivity)
theorem vaughanSecondCoefficient_le_log (U n : ℕ) :
    vaughanSecondCoefficient U n≤𝒢 n := by
  rw [vaughanSecondCoefficient_eq,←𝓵 ]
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
  have hdle := 𝔎 (𝓫 (𝒻.mp hd).2)
    (𝒻.mp hd).1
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
    rw [𝔁 ]
    apply 𝒦 rfl
    intro i hi
    apply 𝒦 rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←𝔧 ,𝓊 ]
      rw [hswap]
      simp only [𝒽 ]
      ring
theorem norm_sum_smul_sq_le_gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖) := by
  calc
    _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,𝒽 ,map_sum]
      rw [𝔁 ]
      apply 𝒦 rfl
      intro i _
      apply 𝒦 rfl
      intro j _
      change (c j * (conj (c i) * inner ℂ (v i) (v j))).re = _
      congr 1
      ring
    _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖ := by
      apply 𝒬 
      intro i _
      apply 𝒬 
      intro j _
      simpa only [norm_mul,𝕣 ,mul_assoc] using
        𝓁 (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _ ≤ _ := symmetric_kernel_quadratic_le s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,𝕣 ])
theorem gram_large_sieve {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2 := by
  let c : ι→ℂ := fun i => inner ℂ (v i) x
  let y : E := ∑ i∈s,c i • v i
  let A : ℝ := ∑ i∈s,‖c i‖^2
  have hA : 0≤A := 𝓐 (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A := by
    apply (norm_sum_smul_sq_le_gram s v c).trans
    calc
      _ ≤ ∑ i∈s,‖c i‖^2*B := 𝒬 
        (fun i hi => mul_le_mul_of_nonneg_left (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←𝓚 ,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ) := by
    simp only [y,inner_sum,inner_smul_right,A,𝕞 ]
    apply 𝒦 rfl
    intro i _
    change inner ℂ (v i) x * inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [𝕁 ,c] using 𝕪 (inner ℂ (v i) x)
  have hn := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,𝒴 ,𝒱 ,abs_of_nonneg hA] at hn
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
noncomputable def bvExp (x : ℝ) : ℂ := ĕ (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Ĉ ]
theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Ĕ ]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←ē ]
  congr 1
  simp only [map_mul, ě , Ě ]
  push_cast
  ring
theorem bvExp_nat_mul (n : ℕ) (x : ℝ) : bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←đ ]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,ć ]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos 𝔪 ]
    nlinarith [𝔪 ]
  have h := Ŏ hs
  rw [abs_mul,abs_of_pos 𝔪 ] at h
  have hpi : Real.pi≠0 := ne_of_gt 𝔪 
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,𝒱 ,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈𝒰 N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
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
  have htimes : ‖∑ n∈𝒰 N,bvExp x^n‖*(4*|x|)≤2 := by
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
  have hr : ∀ i∈s,r i∈𝒪 1 D := by
    intro i hi
    exact 𝒳.mpr ⟨Nat.le_floor (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : 𝖂 r s := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    have hil := 𝓩 (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := 𝓩 (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu := 𝓋 (t i)
    have hju := 𝓋 (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _ ≤ ∑ i∈s,1/(r i:ℝ) := by
      apply 𝒬 
      intro i hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (𝒳.mp (hr i hi)).1
      · exact 𝓩 (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    _ = ∑ k∈s.image r,1/(k:ℝ) := (𝓻 (f := fun k : ℕ => (1:ℝ)/k) hinj).symm
    _ ≤ ∑ k∈𝒪 1 D,1/(k:ℝ) :=
      𝒶 (𝔚.mpr hr)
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
  rw [𝒽 ] at hm
  calc
    _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)) := by
      apply 𝒦 rfl
      intro i _
      field_simp
    _ ≤ _ := hm
@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Ē ,Đ ,one_zpow]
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
    (∑ n∈𝒰 N,bvExp ((n:ℝ)*bvCentered x))=
      ∑ n∈𝒰 N,bvExp ((n:ℝ)*x) := by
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
    (∑ j∈s,‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by
  classical
  let t := s.erase i
  let r := fun j => bvCentered (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j| := by
    intro j hj
    rcases 𝕱.mp hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0 := by
    intro j hj hj0
    have h := hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k| := by
    intro j hj k hk hjk
    exact centered_difference_separated s θ hsep (θ i)
      (𝕌 hj) (𝕌 hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ) := by
    intro b
    apply reciprocal_sum_le_scaled_harmonic _ _ hD
    · intro j hj
      exact ⟨hr j ((𝒹.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h := hpair j ((𝒹.mp hj).1) k ((𝒹.mp hk).1) hjk
      have hjb := (𝒹.mp hj).2
      have hkb := (𝒹.mp hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ) := by
    have hp := hhalf true
    have hm := hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he := ĥ t (fun j => 0≤r j) (fun j => 1/|r j|)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
    calc
      _ ≤ ∑ j∈t,1/(2*|r j|) := by
        apply 𝒬 
        intro j hj
        rw [←exponential_sum_centered]
        exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
      _ = (∑ j∈t,1/|r j|)/2 := by
        rw [𝔧 ]
        apply 𝒦 rfl
        intro j _
        ring
      _ ≤ _ := by linarith
  rw [←𝕘 _ _ hi]
  have hd : ‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd]
  linarith
noncomputable def bvExponentialVector (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
theorem inner_bvExponentialVector (N : ℕ) (θ η : ℝ) :
    inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
      ∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ-η)) := by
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
  apply 𝒦 rfl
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
    rw [harmonic_eq_sum_Icc,𝔶 ]
    exact 𝓐 (fun _ _ => by simp only [𝔷 ,𝔢 ]; positivity)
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
    apply 𝒦 rfl
    intro j _
    congr 1
    apply 𝒦 rfl
    intro n _
    congr 1
    ring
  have h := gram_large_sieve s (fun i => bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
  simpa only [inner_bvExponentialVector_coefficients,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
theorem rat_abs_lower (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)| := by
  have hn : r.num≠0 := fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)| := by
    exact_mod_cast 𝖍 hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact div_le_div_of_nonneg_right ha (𝒯 _)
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
    simp only [hm0,𝖏 ,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2 := by
    rw [Rat.sub_intCast_den]
    calc
      _ ≤ r.den*t.den := 𝔎 (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _ ≤ Q*Q := 𝖋 hrQ htQ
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
  simpa only [𝕚 ] using h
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
    conj (𝓇 a)=𝓇 (-a) := by
  rw [𝕛 ,𝕛 ,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (Ļ a) |>.symm
theorem conj_gaussSum_eq_dft_inverse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    conj (gaussSum χ 𝓇 )=𝖇 (χ⁻¹ : DirichletCharacter ℂ q) 1 := by
  simp only [gaussSum,map_sum,map_mul,ł ,smul_eq_mul,mul_one]
  apply 𝒦 rfl
  intro a _
  rw [conj_stdAddChar]
  have h : conj (χ a)=(χ⁻¹) a := MulChar.star_apply' χ a
  rw [h,mul_comm]
theorem primitive_gauss_mul_conjugate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ 𝓇 *conj (gaussSum χ 𝓇 )=(q:ℂ) := by
  have hf : 𝖇 χ=(fun k => χ⁻¹ (-k)*gaussSum χ 𝓇 ) := by
    funext k
    exact hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hh := congrFun (ŀ χ) (-1)
  rw [hf,Ŀ ,Ł ] at hh
  change 𝖇 (χ⁻¹ : DirichletCharacter ℂ q) (-(-1))*gaussSum χ 𝓇 =_ at hh
  simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
  rw [conj_gaussSum_eq_dft_inverse,mul_comm]
  exact hh
theorem primitive_gauss_norm_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ 𝓇‖ ^2=(q:ℝ) := by
  have h := primitive_gauss_mul_conjugate hχ
  rw [𝕪 ,𝕁 ] at h
  exact_mod_cast h
noncomputable def characterUnitVector {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q) := WithLp.toLp 2 (fun χ => χ u)
theorem conj_character_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u)=χ (u.val⁻¹) := by
  change star (χ (u:ZMod q))=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,𝕳 ]
theorem inner_characterUnitVector {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    inner ℂ (characterUnitVector u) (characterUnitVector v)=if u=v then (q.totient:ℂ) else 0 := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,characterUnitVector]
  simp_rw [conj_character_unit]
  have he : (∑ χ : DirichletCharacter ℂ q,χ v*χ (u.val⁻¹))=
      ∑ χ : DirichletCharacter ℂ q,χ (u.val⁻¹)*χ v := by
    apply 𝒦 rfl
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
  have h := norm_sum_smul_sq_le_gram 𝓀 (fun u : (ZMod q)ˣ => characterUnitVector u) f
  simp_rw [hv] at h
  rw [←𝓚 ,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,characterUnitVector,Ĩ ,Pi.smul_apply,
    smul_eq_mul] using h
noncomputable def sequenceCharacterSum {q N : ℕ} (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def modularFourierSum {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : ZMod q) : ℂ :=
  ∑ n:Fin N,a n*𝓇 (((n:ℕ):ZMod q)*u)
theorem primitive_inverse {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  change (χ⁻¹).conductor=q
  rw [DirichletCharacter.conductor_inv]
  exact hχ
theorem multiply_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : ZMod q→ℂ) :
    (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u := by
  symm
  apply 𝖚 Units.val Units.val_injective
  · intro x hx
    have hu : ¬IsUnit x := by
      rintro ⟨u,rfl⟩
      exact hx ⟨u,rfl⟩
    rw [MulChar.map_nonunit _ hu,zero_mul]
  · intro u
    rfl
theorem primitive_character_gauss_expansion {q N : ℕ} [NeZero q]
    (a : Fin N→ℂ) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum (χ⁻¹) 𝓇 *sequenceCharacterSum a χ=
      ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u := by
  have hg (n:Fin N) := gaussSum_mulShift_of_isPrimitive 𝓇 
    (primitive_inverse hχ) (((n:ℕ):ZMod q))
  simp only [inv_inv] at hg
  unfold sequenceCharacterSum
  rw [𝒽 ]
  calc
    _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (𝓇.mulShift (((n:ℕ):ZMod q))) := by
      apply 𝒦 rfl
      intro n _
      rw [hg]
      ring
    _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x := by
      simp only [gaussSum,AddChar.mulShift_apply,𝒽 ,modularFourierSum]
      rw [𝔁 ]
      apply 𝒦 rfl
      intro x _
      apply 𝒦 rfl
      intro n _
      ring
    _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q) := multiply_sum_units _ _
    _ = _ := by
      apply 𝒦 rfl
      intro u _
      rw [mul_comm]
theorem primitive_character_energy_le {q N : ℕ} [NeZero q] (a : Fin N→ℂ) :
    (q:ℝ)/(q.totient:ℝ)*
        (∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2 := by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast 𝓜.mpr (NeZero.pos q)
  have hs : (q:ℝ)*
        (∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖sequenceCharacterSum a χ‖^2)≤
      (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2) := by
    rw [𝒽 ]
    calc
      _ = ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 := by
        apply 𝒦 rfl
        intro χ hχ
        have hp := (𝒹.mp hχ).2
        have h := congrArg (fun z:ℂ => ‖z‖^2) (primitive_character_gauss_expansion a hp)
        rwa [norm_mul,mul_pow,primitive_gauss_norm_sq (primitive_inverse hp)] at h
      _ ≤ ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
        𝒶 (𝔨 _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2 := by
        exact 𝖛 (fun χ : DirichletCharacter ℂ q => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _ ≤ _ := character_transform_bound _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
noncomputable def unitFrequency {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℚ := (u.val.val:ℚ)/q
theorem unitFrequency_den {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (unitFrequency u).den=q := by
  have hc : 𝓗 u.val.val q := (𝓖 _ _).mp
    (by simpa only [𝕝 ] using u.isUnit)
  have he : unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ) := by
    rw [Rat.divInt_eq_div]
    simp only [unitFrequency,𝔀 ]
  rw [he,Rat.den_divInt]
  simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
    Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
theorem unitFrequency_bounds {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    0≤unitFrequency u ∧ unitFrequency u<1 := by
  have hq : (0:ℚ)<q := by exact_mod_cast NeZero.pos q
  exact ⟨div_nonneg (𝒯 _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ĸ u.val)⟩
noncomputable def fareyFrequency {Q : ℕ} (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ) : ℚ := unitFrequency x.2
theorem fareyFrequency_injective (Q : ℕ) :
    𝕗 (fareyFrequency (Q:=Q)) := by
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
  apply 𝒦 rfl
  intro n _
  congr 1
  have he : (((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q) := by simp
  rw [←he]
  have hh := 𝕧 (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
  simp only [𝔀 ] at hh
  rw [hh]
  unfold bvExp unitFrequency
  push_cast
  congr 1
  ring
theorem multiplicative_large_sieve (Q N : ℕ) (a : Fin N→ℂ) :
    (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
      (∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
        ‖sequenceCharacterSum a χ‖^2))≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2) := by
  classical
  by_cases hQ : Q=0
  · subst Q
    simp only [ğ ,Ħ ,𝔯 ,zero_pow (by decide : 2≠0),
      zero_mul,add_zero]
    positivity
  have hQpos : 0<Q := 𝓫 hQ
  let s : Finset ℚ := 𝓀.image (fareyFrequency (Q:=Q))
  have hs : ∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q := by
    intro r hr
    obtain ⟨⟨q,u⟩,_,rfl⟩ := 𝔵.mp hr
    exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
      rw [fareyFrequency,unitFrequency_den]
      omega⟩
  calc
    _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
      𝒬 (fun _ _ => primitive_character_energy_le a)
    _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2 := by
      dsimp only [s]
      rw [𝓻 (fareyFrequency_injective Q).injOn,𝕠 ]
      apply 𝒦 rfl
      intro q _
      apply 𝒦 rfl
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
    ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
theorem primitiveCharacterMean_nonneg {Q : ℕ}
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)
    (hf : ∀ q χ,0≤f q χ) : 0≤primitiveCharacterMean Q f := by
  apply 𝓐 
  intro q _
  exact mul_nonneg (by positivity) (𝓐 (fun χ _ => hf q χ))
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
    rw [𝕠 ]
    unfold primitiveCharacterMean
    apply 𝒦 rfl
    intro q _
    rw [𝒽 ,𝓡 ]
    apply 𝒦 rfl
    intro χ _
    dsimp [w]
    split <;> simp_all
  have h:=weighted_sum_mul_sq_le 𝓀 w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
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
    (∑ j∈s.erase i,‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ) := by
  have h:=exponential_kernel_row_bound s θ hD hsep N hi
  rw [←𝕘 _ _ hi] at h
  have hd : ‖∑ n∈𝒰 N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd] at h
  linarith
theorem residue_frequency_separation {q : ℕ} [NeZero q] {a b : ZMod q}
    (hab : a≠b) (m : ℤ) :
    1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m| := by
  have hz : (a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0 := by
    intro he
    have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
    simp only [𝖓 ,𝔀 ,𝖔 ,ļ ,mul_zero,
      sub_zero,𝖏 ,𝕝 ] at h
    exact hab (sub_eq_zero.mp h)
  have hnum : (1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)| := by
    exact_mod_cast 𝖍 hz
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he : (a.val:ℝ)/q-(b.val:ℝ)/q-m=
      ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ) := by
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hq]
  simpa only [𝖓 ,𝖔 ,𝔀 ] using
    div_le_div_of_nonneg_right hnum hq.le
theorem modularFourierSum_one {q N : ℕ} [NeZero q] (u : ZMod q) :
    modularFourierSum (q:=q) (fun _:Fin N=>1) u=
      ∑ n∈𝒰 N,bvExp ((n:ℝ)*((u.val:ℝ)/q)) := by
  unfold modularFourierSum
  rw [←Fin.sum_univ_eq_sum_range]
  apply 𝒦 rfl
  intro n _
  rw [one_mul]
  have he : (((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u := by simp
  rw [←he]
  have hh:=𝕧 (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
  simp only [𝔀 ] at hh
  rw [hh]
  unfold bvExp
  push_cast
  congr 1
  ring
theorem primitive_polya_vinogradov {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤𝒥 q*(harmonic q:ℝ) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q) := ⟨hq⟩
  let θ : ZMod q→ℝ := fun x=>(x.val:ℝ)/q
  let f : ZMod q→ℝ := fun u=>‖∑ n∈𝒰 N,bvExp ((n:ℝ)*θ u)‖
  have hr : (∑ u∈(𝓀 : Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ) := by
    have h:=exponential_kernel_offdiagonal_bound 𝓀 θ (by omega : 0<q)
      (fun _ _ _ _ hne m => residue_frequency_separation hne m) N (𝔏 (0:ZMod q))
    simpa only [θ,ķ ,𝔯 ,zero_div,sub_zero,f] using h
  have hu : 𝓀.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(𝓀 : Finset (ZMod q)).erase 0 := by
    intro x hx
    obtain ⟨u,_,rfl⟩:=𝔵.mp hx
    exact 𝕱.mpr ⟨Units.ne_zero u,𝔏 _⟩
  have hg:=primitive_character_gauss_expansion (fun _:Fin N=>1) hχ
  have hnorm : ‖gaussSum (χ⁻¹) 𝓇‖ *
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
      _ = ∑ x∈𝓀.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x := by
        rw [𝓻 Units.val_injective.injOn]
      _ ≤ ∑ x∈(𝓀 : Finset (ZMod q)).erase 0,f x :=
        𝒶 hu (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hr
  have hgn : ‖gaussSum (χ⁻¹) 𝓇‖ =𝒥 q := by
    have hs:=primitive_gauss_norm_sq (primitive_inverse hχ)
    rw [←hs,𝖎 (norm_nonneg _)]
  rw [hgn] at hnorm
  have hsq : (𝒥 (q:ℝ))^2=(q:ℝ) := 𝓌 (𝒯 _)
  have hpos : 0<𝒥 (q:ℝ) := 𝖈.mpr (by exact_mod_cast (show 0<q by omega))
  have he : (q:ℝ)*(harmonic q:ℝ)=𝒥 q*(𝒥 q*(harmonic q:ℝ)) := by
    calc
      _ = (𝒥 (q:ℝ))^2*(harmonic q:ℝ) := by rw [hsq]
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
    (hg : ∀ n≤N,‖∑ i∈𝒰 n,g i‖≤B) :
    ‖∑ i∈𝒰 N,(w i:ℂ)*g i‖≤2*w (N-1)*B := by
  have hwpos (n : ℕ) : 0≤w n := hw0.trans (hw (𝓿 n))
  have hd (n : ℕ) : 0≤w (n+1)-w n := sub_nonneg.mpr (hw (by omega))
  have he:=Ģ w g N
  simp only [𝔅 ] at he
  rw [he]
  calc
    _ ≤ ‖(w (N-1):ℂ)*(∑ i∈𝒰 N,g i)‖+
        ‖∑ i∈𝒰 (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈𝒰 (i+1),g j)‖ := norm_sub_le _ _
    _ ≤ w (N-1)*B+(∑ i∈𝒰 (N-1),(w (i+1)-w i)*B) := by
      apply add_le_add
      · rw [norm_mul,𝒴 ,𝒱 ,abs_of_nonneg (hwpos _)]
        exact mul_le_mul_of_nonneg_left (hg N le_rfl) (hwpos _)
      · refine (norm_sum_le _ _).trans (𝒬 ?_)
        intro i hi
        rw [norm_mul,𝒴 ,𝒱 ,abs_of_nonneg (hd _)]
        exact mul_le_mul_of_nonneg_left (hg (i+1) (by have h:=𝓔.mp hi; omega)) (hd _)
    _ = w (N-1)*B+(w (N-1)-w 0)*B := by
      rw [←𝓚 ,ġ ]
    _ ≤ _ := by nlinarith
theorem log_nat_monotone : Monotone (fun n:ℕ=>𝒢 n) := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simp only [𝔯 ,Ő ]
    by_cases hm : m=0
    · simp [hm]
    · exact 𝔑 (by exact_mod_cast 𝔦.mpr hm)
  · exact 𝓦 (by exact_mod_cast 𝓫 hn) (by exact_mod_cast hnm)
theorem primitive_log_character_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n∈𝒰 N,(𝒢 n:ℂ)*χ (n:ZMod q)‖≤
      2*𝒢 N*(𝒥 q*(harmonic q:ℝ)) := by
  have hH : 0≤(harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hB : 0≤𝒥 q*(harmonic q:ℝ) := mul_nonneg (𝒾 _) hH
  have h:=monotone_weighted_prefix_bound (fun n=>χ (n:ZMod q)) (fun n:ℕ=>𝒢 n)
    log_nat_monotone (by simp) hB N (fun n _ => by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
      exact primitive_polya_vinogradov hq hχ n)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_nat_monotone (𝖗 N 1)) (by norm_num)) hB)
theorem primitive_typeI_log_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒪 1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),(𝒢 n:ℂ)*χ (n:ZMod q))‖≤
      (∑ d∈𝒪 1 D,‖a d‖)*
        (2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ))) := by
  calc
    _ ≤ ∑ d∈𝒪 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),(𝒢 n:ℂ)*χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒪 1 D,‖a d‖*(2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ))) := by
      apply 𝒬 
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · exact (primitive_log_character_bound hq hχ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_nat_monotone (𝔐 (𝔃 X d) 1)) (by norm_num))
            (mul_nonneg (𝒾 _) (by exact_mod_cast (harmonic_pos (by omega : q≠0)).le)))
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓚 ]
theorem primitive_typeI_bound {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈𝒪 1 D,a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),χ (n:ZMod q))‖≤
      (∑ d∈𝒪 1 D,‖a d‖)*(𝒥 q*(harmonic q:ℝ)) := by
  calc
    _ ≤ ∑ d∈𝒪 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈𝒰 (X/d+1),χ (n:ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ d∈𝒪 1 D,‖a d‖*(𝒥 q*(harmonic q:ℝ)) := by
      apply 𝒬 
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
        exact primitive_polya_vinogradov hq hχ (X/d+1)
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [𝓚 ]
noncomputable def sequenceSize {N : ℕ} (a : Fin N→ℂ) : ℝ :=
  𝒥 (∑ n:Fin N,‖a n‖^2)
theorem sequenceSize_nonneg {N : ℕ} (a : Fin N→ℂ) : 0 ≤ sequenceSize a := 𝒾 _
theorem sequenceSize_sq {N : ℕ} (a : Fin N→ℂ) :
    sequenceSize a^2=∑ n:Fin N,‖a n‖^2 := 𝓌 (𝓐 (fun _ _=>sq_nonneg _))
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
  rw [sequenceSize_sq,sequenceSize_sq,sequenceSize_sq,←𝓊 ]
  apply 𝒦 rfl
  intro n _
  by_cases h:p n <;> simp [sequenceMask,h]
theorem sequenceMask_cauchy {M N : ℕ} (p : Fin M→Prop) (r : Fin N→Prop)
    (a : Fin M→ℂ) (b : Fin N→ℂ) :
    sequenceSize (sequenceMask p a)*sequenceSize (sequenceMask r b)+
      sequenceSize (sequenceMask (fun m=>¬p m) a)*sequenceSize (sequenceMask (fun n=>¬r n) b) ≤
      sequenceSize a*sequenceSize b := by
  have h:=ģ (𝓀 : Finset Bool)
    (fun z=>if z then sequenceSize (sequenceMask p a) else sequenceSize (sequenceMask (fun m=>¬p m) a))
    (fun z=>if z then sequenceSize (sequenceMask r b) else sequenceSize (sequenceMask (fun n=>¬r n) b))
  simp at h
  rw [sequenceMask_size_partition,sequenceMask_size_partition,←mul_pow] at h
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))
    (mul_nonneg (sequenceSize_nonneg _) (sequenceSize_nonneg _))) (mul_nonneg (sequenceSize_nonneg a) (sequenceSize_nonneg b))).mp h
noncomputable def sieveBilinearConstant (Q M N : ℕ) : ℝ :=
  𝒥 ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
    𝒥 ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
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
    rw [mul_pow,𝓌 hM,𝓌 hN]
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
  exact mul_le_mul_of_nonneg_left (𝒬 (fun χ _=>h q χ)) (by positivity)
theorem primitiveCharacterMean_add {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>f q χ+g q χ)=
      primitiveCharacterMean Q f+primitiveCharacterMean Q g := by
  simp only [primitiveCharacterMean,𝓊 ,mul_add]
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
  rw [𝓚 ]
  simp only [𝒽 ,←𝓊 ]
  apply 𝒦 rfl
  intro m _
  apply 𝒦 rfl
  intro n _
  by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
    simp [sequenceMask,hm,hn,ht] <;> (try omega) ; ring
theorem triangularCharacterSum_single {q M N L : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (hb : ∀ n,b n≠0→n.val=L) :
    triangularCharacterSum a b t χ=
      sequenceCharacterSum (sequenceMask (fun m=>L<t m) a) χ*sequenceCharacterSum b χ := by
  unfold triangularCharacterSum sequenceCharacterSum
  rw [𝓚 ]
  simp only [𝒽 ]
  apply 𝒦 rfl
  intro m _
  apply 𝒦 rfl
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
    simp only [he,𝔯 ,zero_add,one_mul]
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
  exact ⟨𝓿 _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
theorem sum_divisorsAntidiagonal_hyperbola (X : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ n∈𝒪 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈𝒪 1 X,∑ m∈𝒪 1 (X/d),F d m := by
  rw [𝕨 ,𝕨 ]
  apply 𝕸 (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=𝓆.mp hx
    obtain ⟨hn1,hnX⟩:=𝒳.mp hn
    obtain ⟨hdm,hn0⟩:=𝓓.mp hdm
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
    exact 𝓆.mpr ⟨𝒳.mpr ⟨hd,by nlinarith⟩,
      𝒳.mpr ⟨hm,(𝔩 hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m = n := (𝓓.mp (𝓆.mp hx).2).1
    have hn': d'*m' = n' := (𝓓.mp (𝓆.mp hy).2).1
    subst d'; subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn; rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=𝓆.mp hy
    obtain ⟨hd1,hdX⟩:=𝒳.mp hd
    obtain ⟨hm1,hmX⟩:=𝒳.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact 𝓆.mpr ⟨𝒳.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(𝔩 hd1).mp hmX; nlinarith⟩,
      𝓓.mpr ⟨rfl,by positivity⟩⟩
  · intro x _; rfl
noncomputable def arithmeticCharacterSum {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒪 1 X,(f n:ℂ)*χ (n:ZMod q)
theorem arithmeticCharacterSum_convolution {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ d∈𝒪 1 X,(f d:ℂ)*χ (d:ZMod q)*
        (∑ m∈𝒪 1 (X/d),(g m:ℂ)*χ (m:ZMod q)) := by
  unfold arithmeticCharacterSum
  calc
    _ = ∑ n∈𝒪 1 X,∑ p∈n.divisorsAntidiagonal,
        (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)) := by
      apply 𝒦 rfl
      intro n _
      rw [𝓛 ]
      push_cast
      rw [𝓚 ]
      apply 𝒦 rfl
      intro p hp
      have he: p.1*p.2=n := (𝓓.mp hp).1
      rw [←he,𝔸 ,map_mul]
      ring
    _ = _ := by
      rw [sum_divisorsAntidiagonal_hyperbola X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
      simp only [𝒽 ,mul_assoc]
@[simp] theorem arithmeticCharacterSum_add {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f+g) χ=arithmeticCharacterSum X f χ+arithmeticCharacterSum X g χ := by
  simp [arithmeticCharacterSum,𝖁 ,add_mul,𝓊 ]
@[simp] theorem arithmeticCharacterSum_sub {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f-g) χ=arithmeticCharacterSum X f χ-arithmeticCharacterSum X g χ := by
  unfold arithmeticCharacterSum
  rw [←𝔡 ]
  apply 𝒦 rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
  ring
theorem vaughan_character_identity {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X 𝒜 χ=
      arithmeticCharacterSum X (arithmeticCutoff U 𝒜 ) χ+
      arithmeticCharacterSum X (arithmeticCutoff V 𝒞 *𝓸 ) χ-
      arithmeticCharacterSum X (arithmeticCutoff V 𝒞 *
        arithmeticCutoff U 𝒜 *𝒲 ) χ+
      arithmeticCharacterSum X ((𝒞 -arithmeticCutoff V 𝒞 )*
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
    (hA : 0 ≤ A) (ha : ∀ n,‖a n‖ ≤ A) : sequenceSize a ≤ 𝒥 N*A := by
  have hh : sequenceSize a^2 ≤ (N:ℝ)*A^2 := by
    rw [sequenceSize_sq]
    calc
      _ ≤ ∑ _n:Fin N,A^2 := 𝒬 (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      _ = _ := by simp
  have hs : (𝒥 (N:ℝ))^2=(N:ℝ) := 𝓌 (𝒯 _)
  apply (sq_le_sq₀ (sequenceSize_nonneg _) (mul_nonneg (𝒾 _) hA)).mp
  simpa only [mul_pow,hs] using hh
noncomputable def vaughanFirstSequence (V M : ℕ) : Fin M→ℂ :=
  fun m=>if V < m.val then (𝒞 m.val:ℂ) else 0
noncomputable def vaughanSecondSequence (U N : ℕ) : Fin N→ℂ :=
  fun n=>(vaughanSecondCoefficient U n.val:ℂ)
theorem vaughanFirstSequence_norm_le (V M : ℕ) (m : Fin M) :
    ‖vaughanFirstSequence V M m‖ ≤ 1 := by
  unfold vaughanFirstSequence
  split_ifs
  · rw [Ć ]
    exact_mod_cast (𝓱 (n:=m.val))
  · simp
theorem vaughanFirstSequence_size_le (V M : ℕ) :
    sequenceSize (vaughanFirstSequence V M) ≤ 𝒥 M := by
  simpa only [mul_one] using sequenceSize_le_of_norm_le (vaughanFirstSequence V M)
    zero_le_one (vaughanFirstSequence_norm_le V M)
theorem vaughanSecondSequence_norm_le (U N : ℕ) (n : Fin N) :
    ‖vaughanSecondSequence U N n‖ ≤ 𝒢 N := by
  rw [vaughanSecondSequence,𝒴 ,𝒱 ,
    abs_of_nonneg (vaughanSecondCoefficient_nonneg _ _)]
  exact (vaughanSecondCoefficient_le_log _ _).trans (log_nat_monotone n.isLt.le)
theorem vaughanSecondSequence_size_le (U N : ℕ) :
    sequenceSize (vaughanSecondSequence U N) ≤ 𝒥 N*𝒢 N := by
  apply sequenceSize_le_of_norm_le _ _ (vaughanSecondSequence_norm_le U N)
  simpa using log_nat_monotone (𝓿 N)
theorem vaughan_typeII_block_mean (Q X U V M N k : ℕ) (hk : N ≤ 2^k)
    (p : Fin M→Prop) (r : Fin N→Prop) :
    primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum
      (sequenceMask p (vaughanFirstSequence V M))
      (sequenceMask r (vaughanSecondSequence U N)) (fun m=>X/m.val+1) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q M N*𝒥 M*(𝒥 N*𝒢 N) := by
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
  · exact mul_nonneg hC (𝒾 _)
theorem sum_Icc_one_eq_range_of_zero {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) (hF : F 0=0) (N : ℕ) :
    (∑ n∈𝒪 1 N,F n)=∑ n∈𝒰 (N+1),F n := by
  apply 𝔰 
  · intro n hn
    have h:=𝒳.mp hn
    exact 𝓔.mpr (by omega)
  · intro n hn hn'
    have h:=𝓔.mp hn
    have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
    have he:n=0:=by omega
    simpa [he] using hF
theorem sum_range_filter_prefix {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) {N K : ℕ} (hK : K ≤ N) :
    (∑ n∈𝒰 (N+1),if n<K+1 then F n else 0)=
      ∑ n∈𝒰 (K+1),F n := by
  rw [←𝓡 ]
  congr 1
  ext n
  simp only [𝒹 ,𝓔 ]
  omega
theorem arithmeticCharacterSum_convolution_triangular {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
        (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution]
  rw [sum_Icc_one_eq_range_of_zero (fun d=>(f d:ℂ)*χ (d:ZMod q)*
    (∑ m∈𝒪 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
  have he : triangularCharacterSum (fun m:Fin (X+1)=>(f m.val:ℂ))
      (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒰 (X+1),∑ n∈𝒰 (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum
    trans ∑ m:Fin (X+1),∑ n∈𝒰 (X+1),
      if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒦 rfl
      intro m _
      exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
        if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒰 (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  apply 𝒦 rfl
  intro m _
  rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [←sum_range_filter_prefix (fun n=>(g n:ℂ)*χ (n:ZMod q)) (𝔃 X m)]
  rw [𝒽 ]
  apply 𝒦 rfl
  intro n _
  split_ifs <;> ring
theorem vaughan_typeII_exact {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ=
      triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution_triangular]
  congr 1
  funext m
  change (((𝒞 m.val:ℝ)-
    (if m.val ≤ V then (𝒞 m.val:ℝ) else 0):ℝ):ℂ)=_
  by_cases hm:m.val ≤ V
  · simp [vaughanFirstSequence,hm,not_lt_of_ge hm]
  · simp [vaughanFirstSequence,hm,lt_of_not_ge hm]
noncomputable def arithmeticL1 (X : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n∈𝒪 1 X,|f n|
theorem arithmeticCharacterSum_le_l1 {q : ℕ} (X : ℕ)
    (f : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    ‖arithmeticCharacterSum X f χ‖ ≤ arithmeticL1 X f := by
  apply (norm_sum_le _ _).trans
  apply 𝒬 
  intro n _
  rw [norm_mul,𝒴 ,𝒱 ]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
theorem arithmeticL1_cutoff_le (X D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ n∈𝒪 1 D,|f n| ≤ A) :
    arithmeticL1 X (arithmeticCutoff D f) ≤ (D:ℝ)*A := by
  have he : arithmeticL1 X (arithmeticCutoff D f)=
      ∑ n∈(𝒪 1 X).filter (fun n=>n ≤ D),|f n| := by
    simp only [arithmeticL1,arithmeticCutoff_apply,𝓡 ]
    apply 𝒦 rfl
    intro n _
    split_ifs <;> simp
  rw [he]
  have hs : (𝒪 1 X).filter (fun n=>n ≤ D) ⊆ 𝒪 1 D := by
    intro n hn
    obtain ⟨hn,hnD⟩:=𝒹.mp hn
    exact 𝒳.mpr ⟨(𝒳.mp hn).1,hnD⟩
  calc
    _ ≤ ∑ _n∈(𝒪 1 X).filter (fun n=>n ≤ D),A :=
      𝒬 (fun n hn=>hf n (hs hn))
    _ = (((𝒪 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A := by simp
    _ ≤ (D:ℝ)*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast (by simpa using ĳ hs)
theorem arithmeticCharacterSum_log_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*𝓸 ) χ‖ ≤
      arithmeticL1 X f*(2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ))) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒪 1 (X/d),
      (𝓸 n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒰 (X/d+1),(𝒢 n:ℂ)*χ (n:ZMod q) := by
    exact sum_Icc_one_eq_range_of_zero _ (by simp) _
  simp only [he]
  have h:=primitive_typeI_log_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒴 ,𝒱 ] using h
theorem arithmeticCharacterSum_zeta_convolution_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖arithmeticCharacterSum X (f*(𝒲 :ArithmeticFunction ℝ)) χ‖ ≤
      arithmeticL1 X f*(𝒥 q*(harmonic q:ℝ)) := by
  rw [arithmeticCharacterSum_convolution]
  have he (d : ℕ) : (∑ n∈𝒪 1 (X/d),
      ((𝒲 :ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
      ∑ n∈𝒰 (X/d+1),χ (n:ZMod q) := by
    trans ∑ n∈𝒪 1 (X/d),χ (n:ZMod q)
    · apply 𝒦 rfl
      intro n hn
      have hn0:n≠0:=by have h:=(𝒳.mp hn).1; omega
      simp [𝕽 ,𝔛 hn0]
    · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
  simp only [he]
  have h:=primitive_typeI_bound hq hχ X X (fun d=>(f d:ℂ))
  simpa only [arithmeticL1,𝒴 ,𝒱 ] using h
theorem arithmeticCutoff_mul_support (U V n : ℕ) (f g : ArithmeticFunction ℝ)
    (hn : U*V < n) : (arithmeticCutoff U f*arithmeticCutoff V g) n=0 := by
  rw [𝓛 ]
  apply 𝔂 
  intro p hp
  have he:p.1*p.2=n:=(𝓓.mp hp).1
  by_cases h1:p.1 ≤ U
  · by_cases h2:p.2 ≤ V
    · have h:=𝖋 h1 h2
      omega
    · simp [arithmeticCutoff_apply,h2]
  · simp [arithmeticCutoff_apply,h1]
theorem vaughanShortCoefficient_abs_le (U V n : ℕ) :
    |(arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜 ) n| ≤ 𝒢 n := by
  rw [𝓛 ]
  calc
    _ ≤ ∑ p∈n.divisorsAntidiagonal,
        |arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ) p.1*
          arithmeticCutoff U 𝒜 p.2| := Ĵ _ _
    _ ≤ ∑ p∈n.divisorsAntidiagonal,𝒜 p.2 := by
      apply 𝒬 
      intro p _
      rw [abs_mul]
      have hm: |arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ) p.1| ≤ 1 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · rw [𝔞 ]
          exact_mod_cast (𝓱 (n:=p.1))
        · simp
      have hl: |arithmeticCutoff U 𝒜 p.2| ≤
          𝒜 p.2 := by
        rw [arithmeticCutoff_apply]
        split_ifs
        · exact (abs_of_nonneg 𝒸 ).le
        · simp
      exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>𝒜 d),
        𝓵 ]
theorem arithmeticCutoff_eq_of_support (D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ n,D<n→f n=0) : arithmeticCutoff D f=f := by
  ext n
  by_cases hn:n ≤ D
  · simp [arithmeticCutoff_apply,hn]
  · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]
theorem vonMangoldt_cutoff_l1 (X U : ℕ) :
    arithmeticL1 X (arithmeticCutoff U 𝒜 ) ≤ (U:ℝ)*𝒢 U := by
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝓿 U)
  · intro n hn
    rw [abs_of_nonneg 𝒸 ]
    exact 𝔗.trans (log_nat_monotone (𝒳.mp hn).2)
theorem moebius_cutoff_l1 (X V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)) ≤ V := by
  have h:=arithmeticL1_cutoff_le X V (𝒞 :ArithmeticFunction ℝ)
    zero_le_one (fun n _=>by
      rw [𝔞 ]
      exact_mod_cast (𝓱 (n:=n)))
  simpa only [mul_one] using h
theorem vaughanShortCoefficient_l1 (X U V : ℕ) :
    arithmeticL1 X (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜 ) ≤ (V*U:ℕ)*𝒢 (V*U:ℕ) := by
  let f:=arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
    arithmeticCutoff U 𝒜 
  have he : arithmeticCutoff (V*U) f=f :=
    arithmeticCutoff_eq_of_support _ _ (fun n hn=>arithmeticCutoff_mul_support V U n _ _ hn)
  change arithmeticL1 X f ≤ _
  rw [←he]
  apply arithmeticL1_cutoff_le
  · simpa using log_nat_monotone (𝓿 (V*U))
  · intro n hn
    exact (vaughanShortCoefficient_abs_le U V n).trans (log_nat_monotone (𝒳.mp hn).2)
theorem primitive_vaughan_bound {q : ℕ} (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X U V : ℕ) :
    ‖arithmeticCharacterSum X 𝒜 χ‖ ≤
      (U:ℝ)*𝒢 U+
      (V:ℝ)*(2*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ)))+
      ((V*U:ℕ)*𝒢 (V*U:ℕ))*(𝒥 q*(harmonic q:ℝ))+
      ‖triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ‖ := by
  have hH : 0 ≤ (harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hK : 0 ≤ 𝒥 q*(harmonic q:ℝ) := mul_nonneg (𝒾 _) hH
  have hL : 0 ≤ (2:ℝ)*𝒢 (X+1:ℕ)*(𝒥 q*(harmonic q:ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (𝔑 (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
  have h0 := (arithmeticCharacterSum_le_l1 X (arithmeticCutoff U 𝒜 ) χ).trans
    (vonMangoldt_cutoff_l1 X U)
  have h1 := (arithmeticCharacterSum_log_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ))).trans
      (mul_le_mul_of_nonneg_right (moebius_cutoff_l1 X V) hL)
  have h2 := (arithmeticCharacterSum_zeta_convolution_bound hq hχ X
    (arithmeticCutoff V (𝒞 :ArithmeticFunction ℝ)*
      arithmeticCutoff U 𝒜 )).trans
      (mul_le_mul_of_nonneg_right (vaughanShortCoefficient_l1 X U V) hK)
  rw [vaughan_character_identity,vaughan_typeII_exact]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ le_rfl
  apply le_trans (norm_sub_le _ _)
  apply add_le_add _ h2
  exact (norm_add_le _ _).trans (add_le_add h0 h1)
noncomputable def hyperbolaBlock {q : ℕ} (X D E : ℕ)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m∈𝔭 D E,a m*χ (m:ZMod q)*
    (∑ n∈𝒰 (X/m+1),b n*χ (n:ZMod q))
theorem hyperbolaBlock_eq_triangle {q : ℕ} (X D E : ℕ) (hD : 0 < D)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E a b χ=
      triangularCharacterSum (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
        (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ := by
  classical
  have hf : (𝒰 E).filter (fun m=>D ≤ m)=𝔭 D E := by
    ext m
    simp only [𝒹 ,𝓔 ,𝓰 ]
    omega
  have he : triangularCharacterSum
      (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
      (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
      ∑ m∈𝒰 E,∑ n∈𝒰 (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0 := by
    unfold triangularCharacterSum sequenceMask
    trans ∑ m:Fin E,∑ n∈𝒰 (X/D+1),
      if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply 𝒦 rfl
      intro m _
      by_cases hm:D ≤ m.val <;>
        simpa only [hm,ite_true,ite_false] using
          (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
            if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈𝒰 (X/D+1),
        if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  unfold hyperbolaBlock
  rw [←hf,𝓡 ]
  apply 𝒦 rfl
  intro m _
  by_cases hm:D ≤ m
  · simp only [hm,ite_true]
    rw [←sum_range_filter_prefix (fun n=>b n*χ (n:ZMod q)) (𝕭 hm hD)]
    rw [𝒽 ]
    apply 𝒦 rfl
    intro n _
    split_ifs <;> ring
  · simp [hm]
theorem sum_Ico_one_pow_two {A : Type*} [AddCommMonoid A] (F : ℕ→A) (k : ℕ) :
    (∑ m∈𝔭 1 (2^k),F m)=
      ∑ j∈𝒰 k,∑ m∈𝔭 (2^j) (2^(j+1)),F m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝕐 ,←ih,Ī ]
    · exact one_le_pow₀ (by omega)
    · exact pow_le_pow_right₀ (by omega) (𝕤 k)
theorem vaughan_hyperbolaBlock_mean (Q X U V D E k : ℕ) (hD : 0 < D)
    (hk : X/D+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) ≤
      ((k:ℝ)+1)*sieveBilinearConstant Q E (X/D+1)*𝒥 E*
        (𝒥 ((X/D+1:ℕ):ℝ)*𝒢 ((X/D+1:ℕ):ℝ)) := by
  have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
    (fun m=>D ≤ m.val) (fun _=>True)
  have hr : sequenceMask (fun _ : Fin (X/D+1)=>True)
      (vaughanSecondSequence U (X/D+1))=vaughanSecondSequence U (X/D+1) := by
    funext n
    simp [sequenceMask]
  rw [hr] at h
  have he : (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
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
    exact 𝓰.mpr ⟨(𝓰.mp hm).1,
      ((𝓰.mp hm).2).trans_le hE⟩
  · intro m hm hm'
    have hx : X < m := by
      have h:=𝓰.mp hm
      have hh : ¬(1 ≤ m ∧ m < X+1) := by simpa only [𝓰 ] using hm'
      omega
    simp [Nat.div_eq_of_lt hx,hb]
theorem arithmeticCharacterSum_convolution_dyadic {q : ℕ} (X k : ℕ)
    (hk : X+1 ≤ 2^k) (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ j∈𝒰 k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution]
  have he : (∑ m∈𝒪 1 X,(f m:ℂ)*χ (m:ZMod q)*
      ∑ n∈𝒪 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
      hyperbolaBlock X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ := by
    unfold hyperbolaBlock
    rw [show 𝔭 1 (X+1)=𝒪 1 X by ext m; simp]
    apply 𝒦 rfl
    intro m _
    rw [sum_Icc_one_eq_range_of_zero (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
  exact sum_Ico_one_pow_two _ k
theorem vaughan_typeII_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ=
      ∑ j∈𝒰 k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒞 m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [arithmeticCharacterSum_convolution_dyadic X k hk]
  have hf : (fun m=>(((𝒞 -
        arithmeticCutoff V 𝒞 ):ArithmeticFunction ℝ) m:ℂ))=
      (fun m=>if V < m then (𝒞 m:ℂ) else 0) := by
    funext m
    change (((𝒞 m:ℝ)-
      (if m ≤ V then (𝒞 m:ℝ) else 0):ℝ):ℂ)=_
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
  induction s using ı with
  | empty => simp [primitiveCharacterMean]
  | cons a s ha ih =>
    simp only [ħ ,primitiveCharacterMean_add,ih]
theorem vaughan_hyperbolaBlock_zero_left {q : ℕ} (X U V D E : ℕ)
    (hE : E ≤ V+1) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝔂 
  intro m hm
  have h:=𝓰.mp hm
  have hn:¬V < m:=by omega
  simp [hn]
theorem vaughan_hyperbolaBlock_zero_right {q : ℕ} (X U V D E : ℕ)
    (hD : 0 < D) (hU : X/D ≤ U) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E
      (fun m=>if V < m then (𝒞 m:ℂ) else 0)
      (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 := by
  apply 𝔂 
  intro m hm
  have hmD: D ≤ m:=(𝓰.mp hm).1
  have hnU:X/m ≤ U:=(𝕭 hmD hD).trans hU
  have hz:(∑ n∈𝒰 (X/m+1),(vaughanSecondCoefficient U n:ℂ)*χ (n:ZMod q))=0 := by
    apply 𝔂 
    intro n hn
    have hnle:n ≤ U:=by have h:=𝓔.mp hn; omega
    simp [vaughanSecondCoefficient_zero_of_le hnle]
  rw [hz,mul_zero]
theorem vaughan_typeII_active_dyadic {q : ℕ} (X U V k : ℕ) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ=
      ∑ j∈(𝒰 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        hyperbolaBlock X (2^j) (2^(j+1))
          (fun m=>if V < m then (𝒞 m:ℂ) else 0)
          (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ := by
  rw [vaughan_typeII_dyadic X U V k hk]
  symm
  apply 𝔰 (𝔨 _ _)
  intro j hj hj'
  have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j) := by
    simpa only [𝒹 ,hj,true_and] using hj'
  by_cases hl:V+1 < 2^(j+1)
  · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
      (pow_pos (by omega) _) (by omega) χ
  · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
theorem vaughan_typeII_active_mean (Q X U V k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ‖) ≤
      ∑ j∈(𝒰 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        ((k:ℝ)+1)*sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          𝒥 ((2^(j+1):ℕ):ℝ)*
            (𝒥 ((X/2^j+1:ℕ):ℝ)*𝒢 ((X/2^j+1:ℕ):ℝ)) := by
  have h:=primitiveCharacterMean_mono (Q:=Q)
    (f:=fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff V 𝒞 )*
        vaughanSecondCoefficient U) χ‖)
    (g:=fun _ χ=>∑ j∈(𝒰 k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
      ‖hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then (𝒞 m:ℂ) else 0)
        (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ‖) (fun _ χ=>by
          rw [vaughan_typeII_active_dyadic X U V k hk]
          exact norm_sum_le _ _)
  rw [primitiveCharacterMean_sum] at h
  apply h.trans
  apply 𝒬 
  intro j _
  exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
    (pow_pos (by omega) _) ((𝔐 (𝔃 _ _) 1).trans hk)
theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    𝒥 (a+b) ≤ 𝒥 a+𝒥 b := by
  apply (sq_le_sq₀ (𝒾 _) (add_nonneg (𝒾 _) (𝒾 _))).mp
  rw [𝓌 (add_nonneg ha hb)]
  nlinarith [𝓌 ha,𝓌 hb,𝒾 a,𝒾 b]
theorem sqrt_bilinear_expansion {m n z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (𝒥 (m+z)*𝒥 (n+z))*𝒥 m*𝒥 n ≤
      m*n+𝒥 z*(m*𝒥 n+n*𝒥 m)+z*𝒥 m*𝒥 n := by
  have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
    (𝒾 _) (by positivity : 0 ≤ 𝒥 m+𝒥 z)
  calc
    _ ≤ ((𝒥 m+𝒥 z)*(𝒥 n+𝒥 z))*𝒥 m*𝒥 n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (𝒾 _)) (𝒾 _)
    _ = (𝒥 m)^2*(𝒥 n)^2+
        𝒥 z*((𝒥 m)^2*𝒥 n+(𝒥 n)^2*𝒥 m)+
        (𝒥 z)^2*𝒥 m*𝒥 n := by ring
    _ = _ := by rw [𝓌 hm,𝓌 hn,𝓌 hz]
theorem sqrt_product_le_twice {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hab : a*b ≤ 4*x) :
    𝒥 a*𝒥 b ≤ 2*𝒥 x := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,𝓌 ha,𝓌 hb,𝓌 hx]
  norm_num
  exact hab
theorem sqrt_bilinear_hyperbolic_bound {m n x t z : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : 0 < t) (hz : 0 ≤ z)
    (hmn : m*n ≤ 4*x) (hmt : m*t ≤ 4*x) (hnt : n*t ≤ 4*x) :
    (𝒥 (m+z)*𝒥 (n+z))*𝒥 m*𝒥 n ≤
      4*x+𝒥 z*(8*x/𝒥 t)+z*(2*𝒥 x) := by
  have hmn' := sqrt_product_le_twice hm hn hx hmn
  have hmt' := sqrt_product_le_twice hm ht.le hx hmt
  have hnt' := sqrt_product_le_twice hn ht.le hx hnt
  have hcross : (m*𝒥 n+n*𝒥 m)*𝒥 t ≤ 8*x := by
    calc
      _ = (𝒥 m*𝒥 n)*
          (𝒥 m*𝒥 t+𝒥 n*𝒥 t) := by
        calc
          _ = ((𝒥 m)^2*𝒥 n+(𝒥 n)^2*𝒥 m)*𝒥 t := by
            rw [𝓌 hm,𝓌 hn]
          _ = _ := by ring
      _ ≤ (2*𝒥 x)*(4*𝒥 x) :=
        mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith [𝓌 hx]
  have hc : m*𝒥 n+n*𝒥 m ≤ 8*x/𝒥 t :=
    (le_div_iff₀ (𝖈.mpr ht)).mpr hcross
  apply (sqrt_bilinear_expansion hm hn hz).trans
  simpa only [mul_assoc] using
    (add_le_add (add_le_add hmn (mul_le_mul_of_nonneg_left hc (𝒾 _)))
      (mul_le_mul_of_nonneg_left hmn' hz))
theorem vaughan_active_dimensions (X T j : ℕ)
    (hleft : T+1 < 2^(j+1)) (hright : T < X/2^j) :
    (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
    (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X := by
  have hD : 0 < 2^j := pow_pos (by omega) _
  have hprod : (T+1)*2^j ≤ X := (𝔩 hD).mp (by omega)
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
  4*(X:ℝ)+𝒥 z*(8*(X:ℝ)/𝒥 (T+1:ℕ))+z*(2*𝒥 X)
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
      𝒥 ((2^(j+1):ℕ):ℝ)*𝒥 ((X/2^j+1:ℕ):ℝ) ≤
        vaughanBilinearBound Q X T := by
  obtain ⟨hmn,hmt,hnt⟩:=vaughan_active_dimensions X T j hleft hright
  apply sqrt_bilinear_hyperbolic_bound (𝒯 _) (𝒯 _)
    (𝒯 _) (by positivity) (mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _))
  · exact_mod_cast hmn
  · exact_mod_cast hmt
  · exact_mod_cast hnt
theorem vaughan_typeII_equal_cutoff_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X
      ((𝒞 -arithmeticCutoff T 𝒞 )*
        vaughanSecondCoefficient T) χ‖) ≤
      (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ) := by
  apply (vaughan_typeII_active_mean Q X T T k hk).trans
  let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
      (𝔑 (by exact_mod_cast (show 1 ≤ X+1 by omega)))
  apply le_trans (b:=∑ _j∈(𝒰 k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
  · apply 𝒬 
    intro j hj
    obtain ⟨hl,hr⟩ := (𝒹.mp hj).2
    have hb:=vaughan_active_bilinear_bound Q X T j hl hr
    have hlog : 𝒢 ((X/2^j+1:ℕ):ℝ) ≤ 𝒢 (X+1:ℕ) :=
      log_nat_monotone (𝔐 (𝔃 _ _) 1)
    have hlog0 : 0 ≤ 𝒢 ((X/2^j+1:ℕ):ℝ) :=
      𝔑 (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
    calc
      _ = ((k:ℝ)+1)*(sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)*
          𝒥 ((2^(j+1):ℕ):ℝ)*𝒥 ((X/2^j+1:ℕ):ℝ))*
            𝒢 ((X/2^j+1:ℕ):ℝ) := by ring
      _ ≤ K := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hlog hlog0
        (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
  · rw [𝔙 ,nsmul_eq_mul]
    have hc : (((𝒰 k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k := by
      exact_mod_cast (𝕒 (𝒰 k) _).trans_eq (Ĳ k)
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
  exact h q χ (𝒹.mp hχ).2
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
      have hphi:0 < (d.totient:ℝ):=by exact_mod_cast 𝓜.mpr hd
      have hcard:𝕆 (DirichletCharacter ℂ d)=d.totient := by
        simpa only [𝔜 ] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hnum:(((𝓀 : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient := by
        exact_mod_cast (𝕒 (𝓀 : Finset (DirichletCharacter ℂ d)) _).trans_eq
          (by rw [𝕲 ,hcard])
      change (d:ℝ)/d.totient*(∑ _χ∈(𝓀 : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,A) ≤ _
      rw [𝔙 ,nsmul_eq_mul]
      calc
        _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum hA) (by positivity)
        _ = (d:ℝ)*A := by field_simp
        _ ≤ (Q:ℝ)*A := mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
    _ = _ := by simp; ring
noncomputable def vaughanShortBound (Q X T : ℕ) : ℝ :=
  let K:=𝒥 Q*(1+𝒢 Q)
  (T:ℝ)*𝒢 T+(T:ℝ)*(2*𝒢 (X+1:ℕ)*K)+
    ((T*T:ℕ)*𝒢 (T*T:ℕ))*K
theorem log_nat_nonneg (n : ℕ) : 0 ≤ 𝒢 (n:ℝ) := by
  simpa using log_nat_monotone (𝓿 n)
theorem vaughanShortBound_nonneg (Q X T : ℕ) : 0 ≤ vaughanShortBound Q X T := by
  have hQ:=log_nat_nonneg Q
  have hT:=log_nat_nonneg T
  have hX:=log_nat_nonneg (X+1)
  have hTT:=log_nat_nonneg (T*T)
  unfold vaughanShortBound
  positivity
theorem polya_constant_le {q Q : ℕ} (hqQ : q ≤ Q) :
    𝒥 q*(harmonic q:ℝ) ≤ 𝒥 Q*(1+𝒢 Q) := by
  apply mul_le_mul (𝓢 (by exact_mod_cast hqQ))
    ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (log_nat_monotone hqQ)))
    (harmonic_real_nonneg _) (𝒾 _)
theorem primitive_vaughan_bound_uniform {q Q : ℕ} (hq : 1 < q) (hqQ : q ≤ Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X T : ℕ) :
    ‖arithmeticCharacterSum X 𝒜 χ‖ ≤
      vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒞 -arithmeticCutoff T 𝒞 )*
          vaughanSecondCoefficient T) χ‖ := by
  rw [vaughan_typeII_exact]
  apply (primitive_vaughan_bound hq hχ X T T).trans
  apply add_le_add_left
  unfold vaughanShortBound
  apply add_le_add
  · apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒯 _)
  · exact mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (𝒯 _) (log_nat_nonneg _))
theorem finite_vaughan_primitive_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
      ‖arithmeticCharacterSum X 𝒜 χ‖ else 0) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ) := by
  have h:=primitiveCharacterMean_mono_primitive (Q:=Q)
    (f:=fun q χ=>if 1 < q.val+1 then ‖arithmeticCharacterSum X 𝒜 χ‖ else 0)
    (g:=fun _ χ=>vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((𝒞 -arithmeticCutoff T 𝒞 )*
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
    primeCharacterPrefix (X:ℝ) χ=arithmeticCharacterSum X 𝒜 χ := by
  have he : 𝒵 0 X=𝒪 1 X := by ext n; simp; omega
  simp only [primeCharacterPrefix,arithmeticCharacterSum,𝓷 ,he,mul_comm]
theorem primitiveErrorMass_eq_vonMangoldt_sum (X : ℕ) {q : ℕ} (hq : 1 < q) :
    primitiveErrorMass (X:ℝ) q=
      ∑ χ∈(𝓀 : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖arithmeticCharacterSum X 𝒜 χ‖ := by
  apply 𝒦 rfl
  intro χ hχ
  rw [primeCharacterError,if_neg (primitive_ne_one hq (𝒹.mp hχ).2),
    sub_zero,primeCharacterPrefix_nat]
theorem sum_Icc_one_eq_sum_fin {A : Type*} [AddCommMonoid A] (F : ℕ→A) (Q : ℕ) :
    (∑ d∈𝒪 1 Q,F d)=∑ q:Fin Q,F (q.val+1) := by
  classical
  apply 𝕸 (fun d hd=>(⟨d-1,by have h:=𝒳.mp hd; omega⟩:Fin Q))
  · intro d hd
    exact 𝔏 _
  · intro a ha b hb he
    have hh:=congrArg Fin.val he
    have h1:=𝒳.mp ha
    have h2:=𝒳.mp hb
    dsimp at hh
    omega
  · intro q _
    refine ⟨q.val+1,𝒳.mpr ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    simp
  · intro d hd
    have h:=𝒳.mp hd
    simp only [show d-1+1=d by omega]
theorem conductor_interval_error_le_vaughan (Q X T k R : ℕ) (hR : 1 ≤ R)
    (hk : X+1 ≤ 2^k) :
    (R:ℝ)*(∑ d∈𝒵 R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*𝒢 (X+1:ℕ) := by
  have hf : (𝒪 1 Q).filter (fun d=>R < d)=𝒵 R Q := by
    ext d
    simp only [𝒹 ,𝒳 ,𝓑 ]
    omega
  have he : (∑ d∈𝒵 R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))=
      ∑ q:Fin Q,if R < q.val+1 then primitiveErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0 := by
    rw [←hf,𝓡 ,sum_Icc_one_eq_sum_fin]
  rw [he,𝒽 ]
  apply le_trans (b:=primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
    ‖arithmeticCharacterSum X 𝒜 χ‖ else 0))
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
            (div_nonneg (primitiveErrorMass_nonneg _ _) (𝒯 _))
        _ = _ := by ring
    · simp only [if_neg hq,mul_zero]
      apply mul_nonneg (by positivity)
      apply 𝓐 
      intro χ _
      split_ifs <;> positivity
  · exact finite_vaughan_primitive_mean Q X T k hk
theorem vaughanShortBound_mono {Q P : ℕ} (hQP : Q ≤ P) (X T : ℕ) :
    vaughanShortBound Q X T ≤ vaughanShortBound P X T := by
  have hK : 𝒥 Q*(1+𝒢 Q) ≤ 𝒥 P*(1+𝒢 P) :=
    mul_le_mul (𝓢 (by exact_mod_cast hQP))
      (add_le_add le_rfl (log_nat_monotone hQP))
      (by have h:=log_nat_nonneg Q; positivity) (𝒾 _)
  unfold vaughanShortBound
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (𝒯 _)))
    (mul_le_mul_of_nonneg_left hK (mul_nonneg (𝒯 _) (log_nat_nonneg _)))
noncomputable def conductorHarmonicBound (Q : ℕ) : ℝ := 1+𝒢 (Q^2:ℕ)
theorem conductorHarmonicBound_pos (Q : ℕ) : 0 < conductorHarmonicBound Q := by
  unfold conductorHarmonicBound
  have h:=log_nat_nonneg (Q^2)
  linarith
theorem conductor_harmonic_le {q Q : ℕ} (hqQ : q ≤ Q) :
    (harmonic (q^2):ℝ) ≤ conductorHarmonicBound Q := by
  exact (harmonic_le_one_add_log _).trans
    (add_le_add le_rfl (log_nat_monotone (𝕫 hqQ 2)))
noncomputable def highConductorBlockBound (Q X T R k : ℕ) : ℝ :=
  2*(Q:ℝ)*vaughanShortBound Q X T+
    ((k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ))*
      (4*(X:ℝ)/(R:ℝ)+16*𝒥 (conductorHarmonicBound Q)*(X:ℝ)/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X)
theorem highConductorBlockBound_nonneg (Q X T R k : ℕ) :
    0 ≤ highConductorBlockBound Q X T R k := by
  have hs:=vaughanShortBound_nonneg Q X T
  have hh:=(conductorHarmonicBound_pos Q).le
  have hl:=log_nat_nonneg (X+1)
  unfold highConductorBlockBound
  positivity
theorem vaughanBilinearBound_doubling (Q X T D : ℕ) (hD : 1 ≤ D) (hQ : 2*D ≤ Q) :
    vaughanBilinearBound (2*D) X T ≤ (D:ℝ)*
      (4*(X:ℝ)/(D:ℝ)+16*𝒥 (conductorHarmonicBound Q)*(X:ℝ)/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X) := by
  let H:=conductorHarmonicBound Q
  have hH : 0 ≤ H := (conductorHarmonicBound_pos Q).le
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hQr : 2*(D:ℝ) ≤ Q := by exact_mod_cast hQ
  have hz : ((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
    mul_le_mul_of_nonneg_left (conductor_harmonic_le hQ) (sq_nonneg _)
  have hs : 𝒥 (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
      ((2*D:ℕ):ℝ)*𝒥 H := by
    apply (𝓢 hz).trans_eq
    rw [𝕍 (sq_nonneg _),𝖎 (𝒯 _)]
  have htail : (((2*D:ℕ):ℝ)^2*H)*(2*𝒥 X) ≤
      (D:ℝ)*(4*(Q:ℝ)*H*𝒥 X) := by
    calc
      _ = (2*(D:ℝ))*(4*(D:ℝ)*H*𝒥 X) := by push_cast; ring
      _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*𝒥 X) :=
        mul_le_mul_of_nonneg_right hQr (by positivity)
      _ = _ := by ring
  unfold vaughanBilinearBound
  calc
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒥 H)*(8*(X:ℝ)/𝒥 (T+1:ℕ))+
        ((((2*D:ℕ):ℝ)^2*H)*(2*𝒥 X)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity)))
        (mul_le_mul_of_nonneg_right hz (by positivity))
    _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*𝒥 H)*(8*(X:ℝ)/𝒥 (T+1:ℕ))+
        (D:ℝ)*(4*(Q:ℝ)*H*𝒥 X) := add_le_add le_rfl htail
    _ = _ := by
      change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*𝒥 H*(X:ℝ)/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*H*𝒥 X)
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
    (∑ d∈𝒵 D (2*D),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      highConductorBlockBound Q X T D k := by
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hdq : ((2*D:ℕ):ℝ) ≤ Q := by exact_mod_cast hQ
  have hsq : (((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ) := by
    nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from 𝒯 _]
  have hshort : (((2*D:ℕ):ℝ)^2)*vaughanShortBound (2*D) X T ≤
      (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T) := by
    calc
      _ ≤ (((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_left (vaughanShortBound_mono hQ X T) (sq_nonneg _)
      _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T :=
        mul_le_mul_of_nonneg_right hsq (vaughanShortBound_nonneg _ _ _)
      _ = _ := by push_cast; ring
  have hbilin:=vaughanBilinearBound_doubling Q X T D hD hQ
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ) := by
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
  have hC : 0 ≤ (k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ) := by
    have h:=log_nat_nonneg (X+1)
    positivity
  unfold highConductorBlockBound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
theorem sum_Ioc_dyadic {A : Type*} [AddCommMonoid A] (F : ℕ→A) (r n : ℕ) :
    (∑ d∈𝒵 (2^r) (2^(r+n)),F d)=
      ∑ j∈𝒰 n,∑ d∈𝒵 (2^(r+j)) (2^(r+j+1)),F d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [𝕐 ,←ih]
    exact (ĩ F (show 2^r ≤ 2^(r+n) from
      pow_le_pow_right₀ (by omega) (by omega))
      (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
theorem high_conductor_error_le (X T k r n : ℕ) (hk : X+1 ≤ 2^k) :
    (∑ d∈𝒵 (2^r) (2^(r+n)),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
      (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k := by
  rw [sum_Ioc_dyadic]
  calc
    _ ≤ ∑ _j∈𝒰 n,highConductorBlockBound (2^(r+n)) X T (2^r) k := by
      apply 𝒬 
      intro j hj
      have hjn:=𝓔.mp hj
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
    (∑ q∈𝒪 1 (2^(r+n)),(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒪 1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒢 (2^(r+n):ℕ) := by
  have hR : 2^r ≤ 2^(r+n) := pow_le_pow_right₀ (by omega) (by omega)
  have hRpos : 1 ≤ 2^r := one_le_pow₀ (by omega)
  have he : 𝒪 1 (2^(r+n))=𝒪 1 (2^r)∪𝒵 (2^r) (2^(r+n)) := by
    ext d
    simp only [𝒳 ,𝕰 ,𝓑 ]
    omega
  have hd : Disjoint (𝒪 1 (2^r)) (𝒵 (2^r) (2^(r+n))) := by
    apply 𝕙.mpr 
    intro d h1 h2
    have h1':=𝒳.mp h1
    have h2':=𝓑.mp h2
    omega
  have h:=endpointErrors_le_primitive_weighted_sum (X:ℝ) (2^(r+n))
  simp only [𝓷 ] at h
  apply h.trans
  rw [he,𝕯 hd]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (high_conductor_error_le X T k r n hk)) (sq_nonneg _)) le_rfl
theorem endpoint_errors_finite_vaughan_reduction_of_le (X T k r n Q : ℕ)
    (hk : X+1 ≤ 2^k) (hQ : Q ≤ 2^(r+n)) :
    (∑ q∈𝒪 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈𝒪 1 (2^r),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*highConductorBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*𝒢 (2^(r+n):ℕ) := by
  apply le_trans ?_ (endpoint_errors_finite_vaughan_reduction X T k r n hk)
  apply 𝒶 
  · intro q hq
    have h:=𝒳.mp hq
    exact 𝒳.mpr ⟨h.1,h.2.trans hQ⟩
  · intro q _ _
    exact ĝ _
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
    change |residuePrefix 𝒜 ⌊x⌋₊ q c-x/q.totient| ≤ _
    calc
      _ ≤ |residuePrefix 𝒜 ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
          |(⌊x⌋₊:ℝ)/q.totient-x/q.totient| := abs_sub_le _ _ _
      _ ≤ (endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ) := by
        apply add_le_add (endpointClassError_le ⌊x⌋₊ (𝓔.mp hc) hcop)
        rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from 𝒯 _),abs_sub_comm]
  · exact bot_le
theorem sum_endpointError_le_floor (x : ℝ) (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒪 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+
        |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2 := by
  apply (𝒬 (fun q _ => endpointError_le_floor x q)).trans
  rw [𝓊 ]
  apply add_le_add le_rfl
  calc
    _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈𝒪 1 Q,(1:ℝ)/(q.totient:ℝ)) := by
      rw [𝒽 ]
      apply 𝒦 rfl
      intro q _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_totient_reciprocal_le Q) (abs_nonneg _)
theorem sum_endpointError_le_floor_add_harmonic {x : ℝ} (hx : 0 ≤ x) (Q : ℕ) :
    (∑ q∈𝒪 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈𝒪 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2 := by
  apply (sum_endpointError_le_floor x Q).trans
  apply add_le_add le_rfl
  have h1 : 0 ≤ x-(⌊x⌋₊:ℝ) := sub_nonneg.mpr (𝓩 hx)
  have h2 : |x-(⌊x⌋₊:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg h1]
    have h:=𝓋 x
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢 x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(𝒢 x)^(-A)
theorem primitiveErrorMass_div_le {x M : ℝ} (hM : 0 ≤ M) {d : ℕ} (hd : 0 < d)
    (h : ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    primitiveErrorMass x d/(d.totient:ℝ) ≤ M := by
  classical
  let : NeZero d := ⟨by omega⟩
  have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast 𝓜.mpr hd
  have hcard : 𝕆 (DirichletCharacter ℂ d) = d.totient := by
    simpa only [𝔜 ] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  apply (div_le_iff₀ hphi).mpr
  calc
    _ ≤ ∑ _χ ∈ (𝓀 : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive, M := by
      exact 𝒬 (fun χ hχ => h χ (𝒹.mp hχ).2)
    _ ≤ ∑ _χ : DirichletCharacter ℂ d, M :=
      𝒶 (𝔨 _ _) (fun _ _ _ => hM)
    _ = _ := by simp [hcard, mul_comm]
theorem small_conductor_mass_le {x M : ℝ} (hM : 0 ≤ M) (R : ℕ)
    (h : ∀ d : ℕ, 0 < d → d ≤ R → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    (∑ d ∈ 𝒪 1 R, primitiveErrorMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M := by
  calc
    _ ≤ ∑ _d ∈ 𝒪 1 R, M := by
      apply 𝒬 
      intro d hd
      obtain ⟨hd0, hdR⟩ := 𝒳.mp hd
      exact primitiveErrorMass_div_le hM (by omega) (h d (by omega) hdR)
    _ = _ := by simp
noncomputable def dyadicExponent (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊+1
theorem dyadicExponent_mono : Monotone dyadicExponent := by
  intro x y hxy
  exact 𝔐 (𝕴 (𝕄 hxy)) 1
theorem dyadicUpper_bounds {x : ℝ} (hx : 1 ≤ x) :
    x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (𝓋 x).trans_le
    exact_mod_cast hlo
  · unfold dyadicExponent
    rw [pow_succ]
    push_cast
    have hh : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
      (by exact_mod_cast hup : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (𝓩 (by linarith))
    push_cast at hh
    nlinarith
theorem log_add_one_le_twice {X : ℕ} (hX : 2 ≤ X) :
    𝒢 (X+1:ℕ) ≤ 2*𝒢 (X:ℝ) := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ 𝒢 ((X:ℝ)^2) := 𝓦 (by positivity) (by push_cast; nlinarith)
    _ = _ := by rw [𝔥 ]; ring
theorem vaughanBinaryExponent_bounds {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ 𝒢 (X:ℝ)) :
    X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
      (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*𝒢 (X:ℝ) := by
  constructor
  · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega : 1 ≤ X+1))).1.le
  · rw [dyadicExponent, 𝓷 ]
    push_cast
    have hn := ō (X+1) 2
    have hl2 : (1:ℝ)/2 ≤ 𝒢 2 := by linarith [ő ]
    have hd : 𝒢 (X+1:ℕ)/𝒢 2 ≤ 4*𝒢 (X:ℝ) := by
      apply (div_le_iff₀ (𝔔 (by norm_num : (1:ℝ)<2))).mpr
      have h := log_add_one_le_twice hX
      nlinarith
    norm_num only [ŏ , 𝖌 ] at hn
    linarith
theorem vaughanShortBound_power_le {Q X T : ℕ} (hX : 2 ≤ X)
    (hL : 1 ≤ 𝒢 (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
    vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(𝒢 (X:ℝ))^2 := by
  let x : ℝ := X
  let L : ℝ := 𝒢 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL0 : 0 ≤ L := by dsimp [L,x]; linarith
  have htX : (T:ℝ) ≤ x := hT.trans (by
    simpa only [𝓎 ] using 𝒩 hx1
      (by norm_num : (1/16:ℝ) ≤ 1))
  have htL : 𝒢 (T:ℝ) ≤ L := log_nat_monotone (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
  have hqL : 𝒢 (Q:ℝ) ≤ L := log_nat_monotone hQX
  have hxxL : 𝒢 (X+1:ℕ) ≤ 2*L := log_add_one_le_twice hX
  have hqroot : 𝒥 Q ≤ 2*x^(1/4:ℝ) := by
    apply (𝓢 hQ).trans_eq
    rw [𝕍 (by norm_num : (0:ℝ) ≤ 4), 𝓣 ,
      𝓣 , ←𝕎 hx.le]
    norm_num
  have hK : 𝒥 Q*(1+𝒢 Q) ≤ 4*x^(1/4:ℝ)*L := by
    calc
      _ ≤ (2*x^(1/4:ℝ))*(2*L) := mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
        (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
      _ = _ := by ring
  have ht2 : ((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ) := by
    calc
      _ = (T:ℝ)^2 := by push_cast; ring
      _ ≤ (x^(1/16:ℝ))^2 := pow_le_pow_left₀ (𝒯 T) hT 2
      _ = _ := by rw [←𝔉 ,←𝕎 hx.le]; norm_num
  have httL : 𝒢 (T*T:ℕ) ≤ 2*L := by
    calc
      _ = 2*𝒢 (T:ℝ) := by rw [𝔸 , ←pow_two,𝔥 ]; norm_num
      _ ≤ _ := by linarith
  have he1 : x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
    𝒩 hx1 (by norm_num)
  have he2 : x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
    𝒩 hx1 (by norm_num)
  have h1 : (T:ℝ)*𝒢 T ≤ x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(3/8:ℝ)*L := mul_le_mul (hT.trans he1) htL (log_nat_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [L,x] at *; nlinarith) (by positivity)
  have h2 : (T:ℝ)*(2*𝒢 (X+1:ℕ)*(𝒥 Q*(1+𝒢 Q))) ≤
      16*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)) := by gcongr
      _ = 16*x^(5/16:ℝ)*L^2 := by
        rw [show (5/16:ℝ)=1/16+1/4 by norm_num,𝒷 hx]; ring
      _ ≤ _ := by gcongr
  have h3 : (((T*T:ℕ):ℝ)*𝒢 (T*T:ℕ))*(𝒥 Q*(1+𝒢 Q)) ≤
      8*x^(3/8:ℝ)*L^2 := by
    calc
      _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L) := by gcongr
      _ = _ := by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,𝒷 hx]; ring
  unfold vaughanShortBound
  dsimp only
  change _ ≤ 32*x^(3/8:ℝ)*L^2
  nlinarith [mul_nonneg (𝒿 hx.le (3/8:ℝ)) (sq_nonneg L)]
theorem conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒢 (X:ℝ)) :
    conductorHarmonicBound Q ≤ 3*𝒢 (X:ℝ) := by
  unfold conductorHarmonicBound
  rw [𝕚 ,𝔥 ]
  have h := log_nat_monotone hQ
  norm_num only [𝖌 ]
  linarith
theorem sqrt_conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ 𝒢 (X:ℝ)) :
    𝒥 (conductorHarmonicBound Q) ≤ 2*𝒢 (X:ℝ) := by
  apply (𝓢 (conductorHarmonicBound_le hQ hL)).trans
  apply (𝔳 (by linarith)).mpr
  nlinarith
theorem rpow_absorption {x L a b c : ℝ} (hx : 0 < x) (hL : 0 < L)
    (h : L^a ≤ x^b) : x^(1-b)*L^c ≤ x*L^(c-a) := by
  calc
    _ = (x^(1-b)*L^(c-a))*L^a := by
      rw [mul_assoc,←𝒷 hL,sub_add_cancel]
    _ ≤ (x^(1-b)*L^(c-a))*x^b :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_right_comm,←𝒷 hx,sub_add_cancel,𝓎 ]
theorem rpow_absorption_of_exponents {x L a b a' b' c : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ L) (h : L^a ≤ x^b) (ha : a' ≤ a) (hb : b ≤ b') :
    x^(1-b')*L^c ≤ x*L^(c-a') :=
  rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
    ((𝒩 hL ha).trans
      (h.trans (𝒩 hx hb)))
theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, (𝒢 x)^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [𝒱 , abs_of_nonneg (𝒿 (𝔑 hx) _),
    abs_of_nonneg (𝒿 (by linarith : 0≤x) _),one_mul] using h
theorem highConductorBlockBound_log_le {Q X T R k : ℕ} {A : ℝ}
    (hA : 0 < A) (hX : 2 ≤ X) (hL : 1 ≤ 𝒢 (X:ℝ)) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10))
    (hR : (𝒢 (X:ℝ))^(A+10) ≤ (R:ℝ))
    (hk : (k:ℝ) ≤ 6*𝒢 (X:ℝ))
    (hT : (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
    (hTroot : (X:ℝ)^(1/32:ℝ) ≤ 𝒥 (T+1:ℕ))
    (hpower : (𝒢 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    highConductorBlockBound Q X T R k ≤
      8000*(X:ℝ)*(𝒢 (X:ℝ))^(-A-3) := by
  let x : ℝ := X
  let L : ℝ := 𝒢 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝕂 ] using 𝒩 hL1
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
        rw [show (7/8:ℝ)=1/2+3/8 by norm_num, 𝒷 hx]; ring
      _ ≤ _ := by nlinarith [hshortAbs]
  have hcoef : (k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ) ≤ 84*L^3 := by
    calc
      _ ≤ (6*L)*(7*L)*(2*L) := by
        gcongr
        · dsimp [L,x] at *; linarith
        · exact log_add_one_le_twice hX
      _ = _ := by ring
  have hRpos : 0 < (R:ℝ) := (𝓉 hL0 _).trans_le hR
  have hb1 : 4*x/(R:ℝ) ≤ 4*x*L^(-A-6) := by
    calc
      _ ≤ 4*x/L^(A+10) := div_le_div_of_nonneg_left (by positivity)
        (𝓉 hL0 _) hR
      _ = 4*x*L^(-A-10) := by
        rw [show -A-10=-(A+10) by ring,𝓅 hL0.le,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩 hL1 (by linarith)) (by positivity)
  have habs2 : x^(31/32:ℝ)*L ≤ x*L^(-A-6) := by
    convert rpow_absorption_of_exponents (c:=1) hx1 hL1 hpower
      (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hb2 : 16*𝒥 (conductorHarmonicBound Q)*x/𝒥 (T+1:ℕ) ≤
      32*x*L^(-A-6) := by
    calc
      _ ≤ 16*(2*L)*x/x^(1/32:ℝ) := by
        apply div_le_div₀ (by positivity) ?_ (𝓉 hx _) hTroot
        gcongr
        exact sqrt_conductorHarmonicBound_le hQX hL
      _ = 32*(x^(31/32:ℝ)*L) := by
        rw [show (31/32:ℝ)=1-1/32 by norm_num,𝖊 hx,𝓎 ]
        ring
      _ ≤ _ := by nlinarith [habs2]
  have hb3 : 4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X ≤ 48*x*L^(-A-6) := by
    calc
      _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ) := by
        rw [𝓣 ]
        gcongr
        exact conductorHarmonicBound_le hQX hL
      _ = 48*x*L^(-A-9) := by
        rw [show -A-9=(-A-10)+1 by ring,𝒷 hL0,𝓎 ]
        have hh : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by rw [←𝒷 hx]; norm_num
        calc
          _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L) := by ring
          _ = _ := by rw [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩 hL1 (by linarith)) (by positivity)
  have hbracket := add_le_add (add_le_add hb1 hb2) hb3
  have hlarge : ((k:ℝ)*((k:ℝ)+1)*𝒢 (X+1:ℕ))*
      (4*x/(R:ℝ)+16*𝒥 (conductorHarmonicBound Q)*x/𝒥 (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*𝒥 X) ≤ 7056*x*L^(-A-3) := by
    calc
      _ ≤ (84*L^3)*(84*x*L^(-A-6)) := by
        apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
      _ = _ := by
        rw [show -A-3=(-A-6)+3 by ring,𝒷 hL0]
        norm_num
        ring
  unfold highConductorBlockBound
  change _ ≤ 8000*x*L^(-A-3)
  nlinarith [mul_pos hx (𝓉 hL0 (-A-3))]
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
    (hX : 16 ≤ X) (hL : 2 ≤ 𝒢 (X:ℝ))
    (hpower : (𝒢 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
    ∃ T k r n : ℕ,
      X+1 ≤ 2^k ∧
      2*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
      2^(r+n) ≤ X ∧
      ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10) ∧
      (𝒢 (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
      ((2^r:ℕ):ℝ) ≤ 2*(𝒢 (X:ℝ))^(A+10) ∧
      (n:ℝ) ≤ 6*𝒢 (X:ℝ) ∧
      (k:ℝ) ≤ 6*𝒢 (X:ℝ) ∧
      (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
      (X:ℝ)^(1/32:ℝ) ≤ 𝒥 (T+1:ℕ) := by
  let x : ℝ := X
  let L : ℝ := 𝒢 x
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
  have hLB : 1 ≤ L^B := 𝓍 hL1 hB.le
  have hneg : L^(-B) ≤ 1 := by
    simpa only [𝕂 ] using 𝒩 hL1 (neg_nonpos.mpr hB.le)
  have hLL : L^B*L^B ≤ x^(1/2:ℝ) := by
    calc
      _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ) := mul_le_mul hpower hpower (by positivity) (by positivity)
      _ = x^(1/16:ℝ) := by rw [←𝒷 hx]; norm_num
      _ ≤ _ := 𝒩 hx1 (by norm_num)
  have heB : -B = -A-10 := by dsimp [B]; ring
  have hyeq : y = 2*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10) := by
    simp only [y,heB,L,x]
  have hLy : L^B ≤ y := by
    have he : L^B*L^(-B)=1 := by rw [←𝒷 hL0]; simp
    calc
      _ = (L^B*L^B)*L^(-B) := by rw [mul_assoc,he,mul_one]
      _ ≤ x^(1/2:ℝ)*L^(-B) := mul_le_mul_of_nonneg_right hLL (by positivity)
      _ ≤ y := by dsimp [y]; nlinarith [mul_nonneg (𝒿 hx.le (1/2:ℝ)) (𝒿 hL0.le (-B))]
  have hy1 : 1 ≤ y := hLB.trans hLy
  have hry : r ≤ m := dyadicExponent_mono hLy
  have hrbounds := dyadicUpper_bounds hLB
  have hmbounds := dyadicUpper_bounds hy1
  have hsqrt : 4*x^(1/2:ℝ) ≤ x := by
    rw [←𝓣 ]
    have hs : 𝒥 x ≤ x/4 := by
      apply (𝔳 (by positivity)).mpr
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
  have hkbounds := vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ 𝒢 (X:ℝ) by linarith)
  have hrnm : r+(m-r)=m := 𝔹 hry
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
  · exact (by exact_mod_cast (𝖗 m r).trans hmk : ((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
  · exact 𝓩 (𝒿 hx.le _)
  · have ht := (𝓋 (x^(1/16:ℝ))).le
    have hh := 𝓢 ht
    change 𝒥 (x^(1/16:ℝ)) ≤ 𝒥 ((T:ℝ)+1) at hh
    rw [𝓣 ,←𝕎 hx.le] at hh
    norm_num at hh
    simpa only [Nat.cast_add,𝔖 ] using hh
theorem endpoint_errors_nat_log_bound {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    {X Q : ℕ} (hX : 16 ≤ X) (hL : 2 ≤ 𝒢 (X:ℝ))
    (hpower : (𝒢 (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
    (hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(𝒢 (X:ℝ))^(-A-10))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢 (X:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (X:ℝ) χ‖ ≤ M*(X:ℝ)*(𝒢 (X:ℝ))^(-2*A-14)) :
    (∑ q∈𝒪 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      (8*M+192024)*(X:ℝ)*(𝒢 (X:ℝ))^(-A) := by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    exists_vaughan_log_parameters hA hX hL hpower
  let P : ℕ := 2^(r+n)
  let R : ℕ := 2^r
  let x : ℝ := X
  let L : ℝ := 𝒢 x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hQP : Q ≤ P := by
    change Q ≤ 2^(r+n)
    exact_mod_cast hQ.trans hcover
  have hH : (harmonic P:ℝ) ≤ 2*L := harmonic_le_twice_log hPX hL1
  have hH2 : (harmonic P:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg P]
  have hsmallR : (∑ d∈𝒪 1 R,primitiveErrorMass x d/(d.totient:ℝ)) ≤
      (R:ℝ)*(M*x*L^(-2*A-14)) := by
    apply small_conductor_mass_le (by positivity)
    intro d hd hdR χ hχ
    apply hsmall d hd ?_ χ hχ
    calc
      (d:ℝ) ≤ R := by exact_mod_cast hdR
      _ ≤ 2*L^(A+10) := hRhi
      _ ≤ L*L^(A+10) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L^(A+11) := by rw [show A+11=1+(A+10) by ring,𝒷 hL0 1 (A+10),𝓎 ]
  have hsmallTotal : (∑ d∈𝒪 1 R,primitiveErrorMass x d/(d.totient:ℝ)) *
      (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A) := by
    calc
      _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2) := by
        apply mul_le_mul (hsmallR.trans (mul_le_mul_of_nonneg_right hRhi (by positivity))) hH2
          (sq_nonneg _) (by positivity)
      _ = 8*M*x*L^(-A-2) := by
        conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
          𝒷 hL0,𝒷 hL0,𝖉 ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩 hL1 (by linarith)) (by positivity)
  have hhi := highConductorBlockBound_log_le hA (show 2 ≤ X by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  have hhighTotal : ((n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2 ≤
      192000*x*L^(-A) := by
    calc
      _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2) := by
        apply mul_le_mul (mul_le_mul hn hhi (highConductorBlockBound_nonneg _ _ _ _ _) (by positivity))
          hH2 (sq_nonneg _) (by positivity)
      _ = _ := by
        conv_rhs => rw [show -A=(-A-3)+1+2 by ring,𝒷 hL0,𝒷 hL0,
          𝓎 ,𝖉 ]
        ring
  have hlog2 : (Nat.log 2 X:ℝ) ≤ 6*L := by
    have hmono : Nat.log 2 X ≤ dyadicExponent (X+1:ℕ) := by
      unfold dyadicExponent
      rw [𝓷 ]
      exact (𝕴 (𝕤 X)).trans (𝕤 _)
    exact (by exact_mod_cast hmono : (Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
      (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) hL1).2
  have hlogP : 𝒢 (P:ℝ) ≤ L := log_nat_monotone hPX
  have hcost : (P:ℝ)*(Nat.log 2 X:ℝ)*𝒢 P ≤ 24*x*L^(-A) := by
    calc
      _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L := by
        gcongr
      _ = 24*x^(1/2:ℝ)*L^(-A-8) := by
        rw [show -A-8=(-A-10)+1+1 by ring,𝒷 hL0,𝒷 hL0,𝓎 ]
        ring
      _ ≤ _ := by
        have hsx : x^(1/2:ℝ) ≤ x := by
          simpa only [𝓎 ] using (𝒩 hx1
            (by norm_num : (1/2:ℝ) ≤ 1))
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsx (by norm_num : (0:ℝ) ≤ 24))
          (𝒩 hL1 (by linarith)) (by positivity) (by positivity)
  have hfinite := endpoint_errors_finite_vaughan_reduction_of_le X T k r n Q hk hQP
  apply hfinite.trans
  change ((∑ d∈𝒪 1 R,primitiveErrorMass x d/(d.totient:ℝ))+
    (n:ℝ)*highConductorBlockBound P X T R k)*(harmonic P:ℝ)^2+
      (P:ℝ)*(Nat.log 2 X:ℝ)*𝒢 P ≤ (8*M+192024)*x*L^(-A)
  rw [add_mul]
  nlinarith [hsmallTotal,hhighTotal,hcost]
theorem endpoint_errors_real_log_bound {A M x : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hx : 0 ≤ x) (hX : 16 ≤ ⌊x⌋₊) (hL : 2 ≤ 𝒢 (⌊x⌋₊:ℝ))
    (hpower : (𝒢 (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (𝒢 (⌊x⌋₊:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(𝒢 (⌊x⌋₊:ℝ))^(-2*A-14)) :
    (∑ q∈𝒪 1 ⌊x^(1/2:ℝ)*(𝒢 x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
      ((8*M+192028)*(2:ℝ)^A)*x*(𝒢 x)^(-A) := by
  let X : ℕ := ⌊x⌋₊
  let Q : ℕ := ⌊x^(1/2:ℝ)*(𝒢 x)^(-(A+10))⌋₊
  let L : ℝ := 𝒢 (X:ℝ)
  have hX16 : (16:ℝ) ≤ X := by
    change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
    exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hfloor : (X:ℝ) ≤ x := 𝓩 hx
  have hceil : x < (X:ℝ)+1 := 𝓋 x
  have hL1 : 1 ≤ L := by dsimp [L,X]; linarith
  have hL0 : 0 < L := by linarith
  have hloglo : L ≤ 𝒢 x := 𝓦 hX0 hfloor
  have hlogx0 : 0 < 𝒢 x := hL0.trans_le hloglo
  have hloghi : 𝒢 x ≤ 2*L :=
    calc
      _ ≤ 𝒢 (X+1:ℕ) := 𝓦 (hX0.trans_le hfloor) (by push_cast; linarith)
      _ ≤ _ := log_add_one_le_twice (by omega)
  have hroot : x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
    rw [←𝓣 ,←𝓣 ]
    calc
      _ ≤ 𝒥 (4*(X:ℝ)) := 𝓢 (by linarith)
      _ = _ := by rw [𝕍 (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hQ : (Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) := by
    calc
      _ ≤ x^(1/2:ℝ)*(𝒢 x)^(-(A+10)) := 𝓩 (by positivity)
      _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)) := mul_le_mul hroot
        (𝓨 hL0 hloglo (by linarith)) (by positivity) (by positivity)
      _ = _ := by congr 1; congr 1; ring
  have hneg : L^(-A-10) ≤ 1 := by
    simpa only [𝕂 ] using 𝒩 hL1
      (show -A-10 ≤ 0 by linarith)
  have hQX : Q ≤ X := by
    have hrootsmall : 2*(X:ℝ)^(1/2:ℝ) ≤ X := by
      rw [←𝓣 ]
      have hs : 𝒥 (X:ℝ) ≤ (X:ℝ)/2 := by
        apply (𝔳 (by positivity)).mpr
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
  have htotal : (∑ q∈𝒪 1 Q,(endpointError x q:ℝ)) ≤
      (8*M+192028)*(X:ℝ)*L^(-A) := by
    have hh := sum_endpointError_le_floor_add_harmonic hx Q
    have hH2 : (harmonic Q:ℝ)^2 ≤ 4*L^2 := by nlinarith [harmonic_real_nonneg Q]
    nlinarith [hnat,hh,habs,hH2]
  have hlogscale : L^(-A) ≤ (2:ℝ)^A*(𝒢 x)^(-A) := by
    calc
      _ ≤ (𝒢 x/2)^(-A) := 𝓨 (by linarith)
        (by linarith) (by linarith)
      _ = _ := by
        rw [Ś (by linarith : 0 ≤ 𝒢 x) (by norm_num : (0:ℝ) ≤ 2),
          𝓅 (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
        ring
  apply htotal.trans
  calc
    _ ≤ (8*M+192028)*x*((2:ℝ)^A*(𝒢 x)^(-A)) := by gcongr
    _ = _ := by ring
theorem bombieriVinogradov_of_siegelWalfisz (hs : SiegelWalfisz) : BombieriVinogradov := by
  intro A hA
  obtain ⟨M,hM,x₀,hx₀,hSW⟩ := hs (2*A+14) (A+11) (by linarith) (by linarith)
  refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have he : ∀ᶠ x : ℝ in atTop,
      (∑ q∈𝒪 1 ⌊x^(1/2:ℝ)*(𝒢 x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
        ((8*M+192028)*(2:ℝ)^A)*x*(𝒢 x)^(-A) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
      (Ň.comp hf).eventually_ge_atTop 2,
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
    · rw [DirichletCharacter.LFunctionTrivChar₁, 𝓴 hs1]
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
      LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒜 n : ℂ)) s -
        (if χ = 1 then 1 / (s - 1) else 0) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (𝒜 n : ℂ)) s =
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
      DirichletCharacter.LFunctionTrivChar₁, 𝓴 hs1]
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
  rw [norm_mul, 𝒱 , abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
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
      exact mul_le_mul_of_nonneg_right (hbound t ht) (𝒿 (hu.trans ht).le _)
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
  induction N using 𝕖 with
  | h N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := 𝔹 (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (𝖖 (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ľ q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply 𝒦 rfl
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
    rw [𝕊 , ←𝓾 (𝓿 N)]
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
    Nat.measurable_floor).sub (measurable_const.mul 𝓽.measurable )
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
    simp only [𝓎 , one_mul, 𝒱 ]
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
      nth_rw 1 [←𝔱 (t:ℂ)]
      rw [←𝔲 _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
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
  rw [←𝓾 (𝓿 N)]
  simp [hf]
lemma weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := ċ hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (ę _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (𝒵 1 N) : Finset ℕ) = 𝒪 1 N := by
    ext k
    simp only [𝕩 ,𝓑 ,𝒳 ]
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
  simp only [𝔖 , 𝓙 , 𝓳 ] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,ĵ ,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [𝔖 ,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ 𝖘 1 N := by rw [𝔫 hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [𝓳 ,one_cpow]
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
    nth_rw 1 [←𝔱 (t:ℂ)]
    rw [←𝔲 _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [𝔫 hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [𝔫 hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←𝔱 (N:ℂ)]
    rw [←𝔲 _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [𝓙 ] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,𝓷 ,𝓙 ]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    ň.mpr (by linarith)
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
      rw [hn0C,𝓈 hn0,𝔒 ]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (𝒿 hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := 𝒩 hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←𝒷 hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (𝓥 hn0.le hnN (by positivity))
          (𝒿 hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => 𝒿 n.cast_nonneg _))
      (𝒿 N.cast_nonneg _)
lemma norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ 𝖘 1 N := by rw [𝔫 hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [𝓈 (zero_lt_one.trans ht.1),𝔒 ]
      exact 𝒩 ht.1.le (by linarith)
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
    rw [norm_mul, ←𝓙 N, 𝓈 hNP,𝔒 ]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (𝒿 hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := 𝒿 hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←𝓎 (N:ℝ)]
      rw [←𝒷 hNP]
      apply 𝒩 hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (𝒿 hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := 𝒩 hNR (by linarith)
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
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => 𝒿 n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := 𝕀 B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := 𝕮 (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (𝓥 N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [𝓠 (by norm_num) (by linarith : 0 ≤ B)]; ring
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
  simp only [seriesDiscrepancy,sum_positiveCoefficients,𝔙 ,nsmul_eq_mul,
    mul_one,𝖑 ,𝕵 ,one_mul]
  rw [←𝓙 ,←𝓲 ,𝒴 ,𝒱 ]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (𝓩 ht0))]
  have := 𝓋 t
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
    have hd := 𝓁 (s-z)
    rw [𝓮 ,←dist_eq_norm,dist_comm] at hd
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
        (𝓥 (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [𝓠 (by positivity) (by positivity)]; ring
  have hder := 𝔓 hε2 hd hbnd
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
    rw [𝒱 ,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (𝒱 _).symm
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
  have hsum := 𝒬 (s := range N) (fun n _ => heach n)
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
    rw [𝒱 ,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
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
    simpa [he,𝒴 ,𝒱 ] using hz
  have hs := (ď hf hmem).map 𝖟 𝔤 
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
  simp only [←ā ,𝓯 ,𝓃 ,𝓘 ,
    mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := 𝔊 n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Ĝ _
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
  rw [he,𝓃 ]
lemma signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,𝓮 ]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Ċ.mp h).1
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
  exact (č.mp (ha1.trans hl)).1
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
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,𝓮 ,𝓃 ]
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
  have hlogQ : 0 < 𝒢 Q := 𝔔 (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < 𝒢 z := 𝔔 hz
  let N : ℕ := ⌈60*𝒢 Q⌉₊
  have hNlo : 60*𝒢 Q ≤ (N:ℝ) := 𝕀 _
  have hNhi : (N:ℝ) < 60*𝒢 Q+1 := 𝕮 (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from 𝔦.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : 𝒢 (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := 𝕃 (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = 𝔟 (𝒢 (5/6:ℝ)*(N:ℝ)) := by
        rw [←𝔉 ,𝓼 (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ 𝔟 (𝒢 Q*(-10)) := by
        apply 𝖃.mpr 
        have hN0 : (0:ℝ) ≤ N := 𝒯 N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (𝓼 hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←𝔉 ,←𝒷 hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := 𝒩 hQ1 (by norm_num)
        _ = Q⁻¹ := ŉ Q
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
    have hlogz' : 60*𝒢 z ≤ ε := by
      have := 𝕃 hz0
      linarith
    calc
      _ = 𝔟 (𝒢 z*(N:ℝ)) := by rw [←𝔉 ,𝓼 hz0]
      _ ≤ 𝔟 (𝒢 z+(𝒢 Q)*ε) := by
        apply 𝖃.mpr 
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [ř ,Ř hz0,𝓼 hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [𝓅 hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (𝓉 hQ0 ε)).mpr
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
    rw [DirichletCharacter.LFunctionTrivChar₁,𝓴 hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      zetaRegular_eq_of_one_lt_re hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaRegular s = riemannZeta s-1/(s-1) := by
  have h := poleRemovedZeta_eq hs
  rw [DirichletCharacter.LFunctionTrivChar₁,𝓴 hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h
lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Ō ,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring
lemma closedBall_two_re_norm {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4 := by
  have hd := Metric.mem_closedBall.mp hs
  have hr := 𝓁 ((2:ℂ)-s)
  rw [𝓮 ,←dist_eq_norm,dist_comm] at hr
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
  nlinarith [𝒯 (α:=ℝ) q]
noncomputable def regularizedZetaProduct (P : ℂ → ℂ) (s : ℂ) : ℂ :=
  zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_differentiableOn {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s : ℂ | 0 < s.re} := by
  have hs : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd := (Ė hs).mpr hP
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
    have h := 𝔓 (by norm_num : (0:ℝ) < 1/4)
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
  simp only [𝓛 ]
  apply 𝒦 rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (𝕷 hp).mp (𝒻.mp 
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (𝕷 hp).mp (𝒻.mp 
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma primePower_zeta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (𝒲 : ArithmeticFunction ℂ) (p^k) = 1 := by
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
  rw [𝓛 ]
  exact 𝓐 (fun x _ => mul_nonneg (hf x.1) (hg x.2))
noncomputable def biquadraticCoefficients {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  𝒲 * toArithmeticFunction (χ ·) * toArithmeticFunction (ψ ·) *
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
  rw [𝕻 ]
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
    rw [𝓭 ,primePower_character χ hp,primePower_character ψ hp,
      hχ,←mul_pow,zero_mul,primePower_one hp]
  have h := ((PrimePowerEq.refl p (𝒲 : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,biquadraticCoefficients,DirichletCharacter.zetaMul] using h
lemma biquadratic_prime_one {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = 1) :
    PrimePowerEq p (biquadraticCoefficients χ ψ) (ψ.zetaMul*ψ.zetaMul) := by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 𝒲 := by
    intro k
    rw [primePower_character χ hp,hχ,one_pow,primePower_zeta hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)) := by
    intro k
    rw [𝓭 ,primePower_character χ hp,hχ,one_pow,one_mul]
  have h := ((PrimePowerEq.refl p (𝒲 : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (𝒲 : ArithmeticFunction ℂ)*𝒲 *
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
      𝒲 := by
    intro k
    rw [𝓭 ,primePower_character χ hp,primePower_character ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
  have h := ((PrimePowerEq.refl p (𝒲 : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (𝒲 : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*𝒲 = χ.zetaMul*χ.zetaMul := by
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
      Ĭ (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)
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
        ←ă (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (seriesDiscrepancy f c t * (t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [𝓪 ,hp,mul_zero,zero_add]
    have hz : (seriesDiscrepancy f c t).im=0 := by simp [seriesDiscrepancy,𝓪 ,hc,hf]
    rw [hz,zero_mul]
  simp [regularSeries,𝓪 ,hc,he]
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
  exact Ņ χ hs
lemma LSeries_character_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s : ℂ} (hs : 1<s.re) :
    LSeries (𝒲 : ArithmeticFunction ℂ) s=riemannZeta s := by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma LSeries_zetaMul_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s := by
  have hz : LSeriesSummable (𝒲 : ArithmeticFunction ℂ) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,𝓧 hz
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
  have hr := (Ā.mp hp).1
  rw [𝓯 ,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quadratic_LFunction_re_pos_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re := by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    𝔤.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝓽 )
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
    𝔤.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      𝓽 )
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
  have h := χ.changeLevel_eq_cast_of_dvd hqm (ĺ n hn)
  simp only [Ń ] at h
  rw [ń hqm] at h
  exact h
lemma productCharacter_apply {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : productCharacter χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r) := by
  by_cases hn : n.Coprime (q*r)
  · simp only [productCharacter,MulChar.mul_apply,changeLevel_natCast _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [𝓖 ])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r := fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [𝓖 ]),mul_zero]
    · rw [χ.map_nonunit (by rwa [𝓖 ]),zero_mul]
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
  · rw [𝓭 ]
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
  have hR : P 1=((P 1).re:ℂ) := by apply 𝕏 <;> simp [hreal]
  obtain ⟨hf,hbound⟩ := regularizedZetaProduct_bound hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) hs1,
      ←haP s hs,hR]
    simp only [𝓃 ]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re≤_
    rw [regularizedZetaProduct_eq hβ0 hβne,𝓮 ,hR,
      ←𝓳 ,←𝓲 ,←𝔬 ,𝓃 ]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [𝓳 ,𝓃 ]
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
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
  have hmem : (β:ℂ) ∈ Metric.closedBall 2 (7/4:ℝ) := by
    rw [Metric.mem_closedBall,dist_eq_norm,←𝕓 ,←𝓲 ,
      𝒴 ,𝒱 ,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb := (𝓁 (zetaRegular β)).trans (zetaRegular_norm_le_seventeen hmem)
  rw [zetaRegular_eq hβ0 hβne,𝓮 ,←𝓳 ,
    ←𝓲 ,←𝔬 ,𝓃 ] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (𝒲 : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma biquadraticCoefficients_summable {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (biquadraticCoefficients χ ψ) s := by
  rw [biquadraticCoefficients,←productCharacter_toArithmeticFunction]
  exact 𝓂 
    (𝓂 
      (𝓂 (LSeries_zeta_complex_summable hs) (LSeries_character_summable χ hs))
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
    𝓧 (𝓂 (𝓂 hz hχ) hψ) hp,
    𝓧 (𝓂 hz hχ) hψ,
    𝓧 hz hχ,LSeries_zeta_complex_eq hs,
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
    rw [𝓯 ,quadratic_LFunction_im hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ hβ1).le
      (quadratic_LFunction_re_pos_of_no_root hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (𝓁 _)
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
  have hq0 : (0:ℝ)≤q := 𝒯 q
  have hr0 : (0:ℝ)≤r := 𝒯 r
  have hp' := LFunction_norm_polynomial hp hs
  simp only [𝔸 ] at hp'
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
  have hreal : (P 1).im=0 := by simp [P,𝓪 ,hiψ,hiχ,hip]
  have hR := zeta_product_residue_lower (P:=P) (a:=biquadraticCoefficients ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (biquadraticCoefficients_nonneg hψ2 hχ2)
    (by simp only [(biquadraticCoefficients_multiplicative ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => biquadraticCoefficients_summable ψ χ hs))
    (fun s hs => LSeries_biquadratic_eq ψ χ hs) (by simp [P,hz]) hreal
  have := hR.trans (𝓁 (P 1))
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
        (𝓉 hD _)
    let c : ℝ := (1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := 𝒯 r; linarith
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
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [𝒯 (α:=ℝ) q,𝒯 (α:=ℝ) r]
    have hb' : ‖(productCharacter ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2) := by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          apply 𝓥 (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [𝓠 hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productCharacter ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖ := by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow := hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2) := 𝓉 hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)) := by
      rw [←𝒷 hQ0]; congr 1; ring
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
  induction S using İ with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩ := ih (fun i hi => hf i (Į hi))
    refine ⟨min c (f a),lt_min hc (hf a (ĭ _ _)),?_⟩
    intro i hi
    rcases 𝕩.mp hi with rfl|hi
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
      ((𝓀 : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (𝒹.mp hχ).2))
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
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (𝒿 (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have := 𝕀 Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Ŋ (by have := 𝒯 (α:=ℝ) q; linarith) (by linarith)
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
  induction N using 𝕖 with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _ ≤ ∑ n∈range N,‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n∈range N,D := sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N := 𝔹 (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (𝖖 (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def characterMean {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)
lemma characterMean_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖characterMean χ‖≤1 := by
  rw [characterMean,norm_div,𝕔 ]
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
    rw [𝕊 ,←𝓾 (𝓿 ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1 := by
    rw [←𝓙 ,←𝓲 ,𝒴 ,𝒱 ,
      abs_of_nonpos (sub_nonpos.mpr (𝓩 ht0))]
    have := 𝓋 t
    linarith
  have heq : seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)) := by
    rw [he]
    simp only [seriesDiscrepancy,sum_positiveCoefficients,sum_sub_distrib,sum_const,𝖑 ,
      𝕵 ,nsmul_eq_mul]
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
  have hq : (0:ℝ)≤q := 𝒯 q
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
        mul_le_mul_of_nonneg_left (𝓥 (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓠 (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)) := by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε) := hb
      _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        mul_le_mul_of_nonneg_left (𝓥 (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [𝓠 (by norm_num) hp]; ring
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
  have h := 𝔮 ((1:ℂ)+δ+I*u)
  simp only [𝔄 ,𝕶 ,𝓃 ,𝓯 ,𝓹 ,
    𝓺 ,𝓘 ,mul_zero,zero_mul,sub_self,add_zero,𝓶 ,
    𝔾 ,𝓪 ,one_mul,zero_add] at h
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
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,ĉ ,one_mul,
        𝒴 ,𝒱 ]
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
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒴 ,𝒱 ,abs_of_pos hδ]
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
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒴 ,𝒱 ,abs_of_pos hδ]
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
            have h := 𝓏 ((1:ℂ)+δ+2*I*t-1)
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
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍 hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1 → c/P≤‖χ.LFunction 1‖ := by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [𝓅 hX0.le]; rfl
      _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)) := by
        apply mul_le_mul (min_le_left _ _) (𝓨 (by positivity) hq (by linarith))
          (𝒿 hX0.le _) hc₀.le
      _ ≤ _ := hsiegel q χ hχp hχ hχ2
  have hh := nonprincipal_line_lower_aux hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε := by
    dsimp [P]
    rw [←𝓬 hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [𝓅 hX0.le,div_eq_mul_inv] using hh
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
      simpa using 𝓁 ((1:ℂ)+δ+I*u-1)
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
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒴 ,𝒱 ,abs_of_nonneg hδ]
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
  have hX : 1≤X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := 𝓍 hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖ := by
    have hh := hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝓅 hX0.le,div_eq_mul_inv] using hh
  have hb := nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓬 hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝓅 hX0.le,div_eq_mul_inv] using hb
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
  rw [𝓠 (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝓉 (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [𝓉 (by norm_num : (0:ℝ)<2) (2*ε)]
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
  have hi : Convex ℝ {s : ℂ | s.im=t} := convex_hyperplane (.mk 𝓶 𝖝 ) t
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
  have hP : 1 ≤ (|t|+2)^(2*ε) := 𝓍 (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb := (h₀ 1 ψ t).1 s hs hn
    norm_num only [𝔖 ,show (1:ℝ)+2=3 by norm_num] at hb
    rw [𝓠 (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1 ≤ ‖s-1‖ := by
      have h := 𝓏 (s-1)
      simp only [𝖜 ,𝔾 ,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖ ≤ 1 := by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [zeta_deriv_eq_regular (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := 𝓥 (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [𝓠 (by norm_num) (by positivity)] at hnorm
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
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [𝒴 ,𝒱 ,abs_of_pos hδ]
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
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,𝒴 ,𝒱 ,abs_of_pos hδ]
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
        have hb := 𝓏 ((1:ℂ)+δ+2*I*t-1)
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
  have hP : 1 ≤ P := 𝓍 (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh := zeta_high_line_lower_aux ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε := by
    dsimp [P]
    rw [←𝓬 (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [𝓅 (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh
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
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,𝒴 ,𝒱 ,abs_of_nonneg hδ]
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
  have hP : 1≤P := 𝓍 hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖ := by
    have hh := hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [𝓅 hX0.le,div_eq_mul_inv] using hh
  have hb := zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←𝓬 hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [𝓅 hX0.le,div_eq_mul_inv] using hb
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
      simpa only [mul_comm] using 𝖞 z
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
  have hP : 1 ≤ (|t|+2)^ε := 𝓍 hT hε.le
  by_cases ht : 1 ≤ |t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Ď hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z := by
      simp only [F,poleRemovedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,𝓴 hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3 ≤ ‖z-1‖ := by
      have hi := 𝓏 (z-1)
      simp [z] at hi
      linarith
    have hlow := hl σ t hσ hσ2 ht
    rw [𝓅 (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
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
lemma near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤ z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := 𝓁 (z-w)
  rw [𝓮 ,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0 := by
    intro h
    have := congrArg 𝓒 h
    simp at this
    linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (𝓁 w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := 𝓁 (w+1)
    simp only [𝔄 ,𝕶 ] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [𝓏 z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := 𝓏 (z+1)
    simp only [𝓶 ,𝔾 ,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith
lemma logRiesz_local {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤ z.re)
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
      _ ≤ (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring
lemma logRiesz_iteratedDeriv_bound {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1/4) (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M*r ≤ m/2) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n := by
  have hh := logRiesz_local hr hr1 hm hM hz hf hb hl hMr
  exact 𝔊 n hr hh.2.1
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
  have hre := 𝓁 (((σ:ℂ)+I*t)-w)
  simp only [𝓮 ,𝔄 ,𝓃 ,𝓯 ,
    𝓹 ,𝓺 ,𝓘 ,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := 𝔮 ((σ:ℂ)+I*t)
  simp only [𝔄 ,𝓶 ,𝓃 ,𝓘 ,
    𝓯 ,𝓪 ,𝓹 ,𝓺 ,zero_mul,mul_zero,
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
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (𝖐 n)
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
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [𝒯 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := 𝓍 hX hε.le
  have hlow : c*1/P ≤ ‖χ.LFunction (σ+I*t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε) ≤ _ at h
    simpa only [mul_one,𝓅 hX0.le,div_eq_mul_inv] using h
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
      _ ≤ K₀*(3*X)^ε := mul_le_mul_of_nonneg_left (𝓥 (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [𝓠 (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := logRiesz_power_bound n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←𝓬 hX0.le,he]
  simp only [𝓶 ,𝓘 ,𝓪 ,𝓹 ,𝓺 ,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝓠 (by positivity) (by positivity),𝓅 (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←𝒷 (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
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
  have hs1 : s+1≠0 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh
lemma rieszKernel_eq_max {x : ℝ} (hx : 0<x) : rieszKernel x=(max (1-x) 0:ℝ) := by
  by_cases hx1 : x≤1
  · simp [rieszKernel,𝖕 ,hx,hx1]
  · simp [rieszKernel,𝖕 ,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x : ℝ} (hx : 0<x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2) := by
  have ha : 1≤‖s‖ := hs.trans (𝓁 s)
  have hb : 1≤‖s+1‖ := by have h := 𝓁 (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖ := 𝓏 s
  have hbi : |s.im|≤‖s+1‖ := by simpa using 𝓏 (s+1)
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
    have := congrArg 𝓒 h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0 := by
    intro h
    have := congrArg 𝓒 h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [𝓶 ,𝓘 ,𝓪 ,𝓹 ,mul_zero,
    𝓃 ,𝓺 ,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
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
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (𝖐 n)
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
  have hP : 1 ≤ P := 𝓍 hX hε.le
  have hlow : c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirichletCharacter ℂ 1) (σ+I*t)‖ := hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (poleRemovedL (1:DirichletCharacter ℂ 1)) w‖ ≤ K*(|t|+2)*P := by
    intro w hw
    obtain ⟨hre,hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε := h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [𝓠 (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := logRiesz_power_bound n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (poleRemovedL_differentiable (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2 := by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ) := by
    dsimp [P]
    rw [←𝓬 hX0.le,he]
  simp only [𝓶 ,𝓘 ,𝓪 ,𝓹 ,𝓺 ,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [𝓅 (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2 := by
    rw [←𝒷 (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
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
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := 𝓍 (by linarith [𝒯 (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [𝔖 ] using hq
    have hb := h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ) := by
      calc
        D₁ ≤ max D₀ D₁ := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [𝔖 ] using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb := h₀ q χ hχp hχ σ t hσ hσ2
    simp only [poleRemovedL,hχ,ite_false]
    apply hb.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s := by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0 := by
    intro h
    have hh := congrArg 𝓒 h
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
    simpa only [𝖙 ,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
noncomputable def decayMajorant (t : ℝ) : ℝ := (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable : Integrable decayMajorant := by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [𝒱 ] using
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
  have he := congrFun (Ŕ (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn := VectorFourier.norm_fourierIntegral_le_integral_norm Ŗ volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
  have hn' := hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u| := by
    simp [𝒴 ,𝒱 ,abs_of_pos 𝔪 ]
  simp only [Ă ] at hn'
  rw [hc] at hn'
  rw [ŕ ]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [ŋ ]
  have hpow : |u|^n ≤ (2*Real.pi*|u|)^n := by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x := by
  simp [mellinInv,smul_eq_mul,𝔅 ,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y) := by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (𝓫 hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,𝔅 ]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [𝕟 ,Č (𝒯 n) hy.le]
  simp only [𝓙 ,ė ]
  ring
lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0<y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖ := by
  simp only [norm_mul,norm_div,norm_one,𝓈 hy,
    𝔒 ,𝔄 ,𝓃 ,𝓯 ,𝓘 ,
    𝓹 ,𝓺 ,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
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
      intro hh; have := congrArg 𝓒 hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0 := by
      intro hh; have := congrArg 𝓒 hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (𝖄.mpr hn))
      · intro t; exact Ę.mpr (.inl (𝖄.mpr hn))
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
  simp only [mellinInv,smul_eq_mul,𝔅 ]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n
noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈𝒵 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x : ℝ} (hx : 0<x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x := by
  classical
  rw [tsum_eq_sum (s:=𝒵 0 ⌊x⌋₊)]
  · apply 𝒦 rfl
    intro n hn
    obtain ⟨hn0,hnx⟩ := 𝓑.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x := (𝔣 hx.le).mp hnx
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
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (𝓑.mpr ⟨𝓫 hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((𝔣 hx.le).mpr h))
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
    have hs1 : s-1≠0 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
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
  simp only [𝕕 ]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y := 𝓽.continuousAt 
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ := by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h; have := congrArg 𝓒 h; simp at this; linarith
      · intro h; have := congrArg 𝓒 h; simp at this; linarith
    · intro h; have := congrArg 𝓒 h; simp at this; linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using 𝓁 ((σ:ℂ)+t*I-1)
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
  simp only [𝕕 ,𝔬 ,𝓳 ,inv_div,div_one,
    𝓲 ,Ą ,𝕟 ,𝕓 ]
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
  simp only [norm_mul,𝓈 hy,𝔒 ,
    𝔄 ,𝓃 ,𝓯 ,𝓘 ,𝓹 ,𝓺 ,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y : ℝ} (hy : 0<y) {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y := by
  simp only [mellinInv,smul_eq_mul,𝔅 ,mul_add]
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
    apply 𝓨 (by positivity)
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
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒢 x)^n := by
  obtain ⟨D,hD,hb⟩ := logRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<𝒢 x := 𝔔 hx
  have hi := logRieszVertical_integrable χ hp hσ hσ2
  have hg := logRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u:=𝒢 x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    𝓈 (one_div_pos.mpr hx0)]
  have he : -(𝒢 (1/x))=𝒢 x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (𝒢 x)‖ ≤ _
  rw [one_div,œ hx0.le,←𝓅 hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|𝒢 x|^n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(𝒢 x)^n) := by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def primeCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(𝒜 n:ℂ)
noncomputable def characterMain {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ=1 then 1 else 0
lemma characterMain_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖characterMain χ‖≤1 := by
  unfold characterMain
  split_ifs <;> norm_num
lemma primeCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (primeCoefficients χ) s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoefficients_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖primeCoefficients χ n‖≤𝒢 n := by
  rw [primeCoefficients,norm_mul,𝒴 ,𝒱 ,
    abs_of_nonneg 𝒸 ]
  exact (mul_le_of_le_one_left 𝒸 (χ.norm_le_one _)).trans
    𝔗 
lemma primeRiesz_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (primeCoefficients χ) s/(s*(s+1))=
      logRiesz (poleRemovedL χ) s+characterMain χ*(1/((s-1)*s*(s+1))) := by
  have he := primeLogDerivativeRegular_eq χ hs
  change primeLogDerivativeRegular χ s=LSeries (primeCoefficients χ) s-_ at he
  have hlog : logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)) := rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg 𝓒 h; simp at this; linarith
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
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(𝒢 x)^n+1 := by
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
  rw [norm_mul,𝒴 ,𝒱 ]
  have ht : |-1+1/(2*x)|≤1 := by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (characterMain_norm_le χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def weightedPrefix (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n∈𝒵 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma weightedPrefix_difference {x h : ℝ} (hh : 0≤h) (a : ℕ → ℂ) :
    weightedPrefix a (x+h)-weightedPrefix a x=
      (h:ℂ)*(∑ n∈𝒵 0 ⌊x⌋₊, a n)+
      ∑ n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n := by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := 𝕄 (by linarith)
  have he : 𝒵 0 ⌊x+h⌋₊=𝒵 0 ⌊x⌋₊ ∪ 𝒵 ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [𝓑 ,𝕰 ]
    omega
  have hd : Disjoint (𝒵 0 ⌊x⌋₊) (𝒵 ⌊x⌋₊ ⌊x+h⌋₊) := by
    rw [𝕙 ]
    intro n h₁ h₂
    simp only [𝓑 ] at h₁ h₂
    omega
  unfold weightedPrefix
  rw [he,𝕯 hd]
  have hs : (∑ n∈𝒵 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈𝒵 0 ⌊x⌋₊, a n)+
      ∑ n∈𝒵 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n := by
    rw [𝒽 ,←𝓊 ]
    apply 𝒦 rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring
lemma weightedPrefix_tail_bound {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ → ℂ) (ha : ∀ n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖∑ n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L) := by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := 𝕄 (by linarith)
  have hn (n : ℕ) (hn : n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h := by
    obtain ⟨h₁,h₂⟩ := 𝓑.mp hn
    have hlo : x<(n:ℝ) := by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [𝓋 x]
    have hup : (n:ℝ)≤x+h := (𝔣 (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((𝒵 ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo := 𝓋 x
    have hup := 𝓩 (by linarith : 0≤x+h)
    linarith
  calc
    _ ≤ ∑ n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊, h*L := by
      apply 𝒬 
      intro n hn'
      rw [norm_mul,𝒴 ,𝒱 ,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((𝒵 ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg hh hL)
lemma prefix_unsmoothing {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ → ℂ) (δ : ℂ) (ha : ∀ n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
    ‖(∑ n∈𝒵 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖weightedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖weightedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2 := by
  let T := ∑ n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ) := weightedPrefix a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈𝒵 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2 := by
    have hd := weightedPrefix_difference (x:=x) hh.le a
    change weightedPrefix a (x+h)-weightedPrefix a x = _+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈𝒵 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
    calc
      _ = ‖(h:ℂ)*((∑ n∈𝒵 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖ := by
        rw [norm_mul,𝒴 ,𝒱 ,abs_of_pos hh]
      _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖ := congrArg norm he
      _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by
        have hT : ‖T‖≤(h+1)*(h*L) := weightedPrefix_tail_bound hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2 := by
          simp [norm_pow,𝒴 ,𝒱 ,abs_of_pos hh]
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
  rw [𝒽 ]
  apply 𝒦 rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp
lemma rpow_one_add_inv_log {x : ℝ} (hx : 1<x) :
    x^(1+1/𝒢 x)=𝔟 1*x := by
  have hx0 : 0<x := by linarith
  have hlog : 𝒢 x≠0 := (𝔔 hx).ne'
  rw [𝒷 hx0,𝓎 ,𝓼 hx0]
  rw [mul_one_div_cancel hlog]
  ring
lemma primeWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x : ℝ, 1<x → 1≤𝒢 x →
        ‖weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒢 x)^(-a)+x := by
  obtain ⟨D,hD,hb⟩ := primeRiesz_error_bound ⌈a⌉₊
  refine ⟨D*𝔟 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<𝒢 x := 𝔔 hx
  have hσ : 1<1+1/𝒢 x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/𝒢 x≤2 := by
    have : 1/𝒢 x≤1 := (div_le_one hlog).mpr hL
    linarith
  have he : weightedPrefix (primeCoefficients χ) x-characterMain χ*(x:ℂ)^2/2=
      (x:ℂ)*(rieszSum (primeCoefficients χ) x-characterMain χ*(x:ℂ)/2) := by
    rw [weightedPrefix_eq_mul_rieszSum _ hx0]
    ring
  rw [he,norm_mul,𝒴 ,𝒱 ,abs_of_pos hx0]
  calc
    _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/𝒢 x)/(𝒢 x)^⌈a⌉₊+1) :=
      mul_le_mul_of_nonneg_left (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _ = D*𝔟 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(𝒢 x)^(-(⌈a⌉₊:ℝ))+x := by
      rw [rpow_one_add_inv_log hx,𝓅 hlog.le,𝔉 ]
      ring
    _ ≤ _ := by
      have hn : a≤(⌈a⌉₊:ℝ) := 𝕀 a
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
      ∀ x : ℝ, 2≤x → 1≤𝒢 x → (𝒢 x)^(2*A+2)≤x →
        (q:ℝ)≤(𝒢 x)^B →
        ‖primeCharacterError x χ‖≤M*x*(𝒢 x)^(-A) := by
  obtain ⟨D,hD,hb⟩ := primeWeighted_error_bound (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L := 𝒢 x
  let K := A+2
  let a := B+2*A+2
  let Q := ((q:ℝ)+2)^(1/2:ℝ)
  let h := x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K := 𝓉 hL0 _
  have hh0 : 0<h := div_pos hx0 hpK
  have hK1 : 1≤L^K := 𝓍 hL hK.le
  have hhx : h≤x := (div_le_self hx0.le hK1)
  have hKh : L^K≤x := by
    apply (𝒩 hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤𝒢 (x+h) := 𝓦 hx0 hyx
  have hLy1 : 1≤𝒢 (x+h) := hL.trans hLy
  have hLy2 : 𝒢 (x+h)≤2*L := by
    calc
      _ ≤ 𝒢 (x^2) := 𝓦 (by linarith) (by nlinarith)
      _ = _ := by rw [𝔥 ]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B := by
    have hq2 : 1≤(q:ℝ)+2 := by have := 𝒯 (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2 := by
      simpa only [𝓎 ] using
        𝒩 hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B := 𝓍 hL hB.le
    linarith
  let E (y : ℝ) := ‖weightedPrefix (primeCoefficients χ) y-characterMain χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x := hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x := by
    calc
      _ ≤ D*Q*(x+h)^2*(𝒢 (x+h))^(-a)+(x+h) := hb q χ hp (x+h) hy hLy1
      _ ≤ D*Q*(2*x)^2*L^(-a)+2*x := by
        apply add_le_add _ hy2
        apply mul_le_mul _ (𝓨 hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈𝒵 ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖primeCoefficients χ n‖≤2*L := by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (𝓑.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (𝔣 (by linarith : 0≤x+h)).mp (𝓑.mp hn).2
    exact (primeCoefficients_norm_le χ n).trans ((𝓦 hn0 hnx).trans hLy2)
  have heq : primeCharacterError x χ=
      (∑ n∈𝒵 0 ⌊x⌋₊, primeCoefficients χ n)-characterMain χ*(x:ℂ) := by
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
          rw [←𝒷 hL0,←𝒷 hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _ ≤ _ := by
        have ht : L^K≤x*L^(-A) := by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←𝒷 hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A) := by
    dsimp [h]
    rw [div_eq_mul_inv,←𝓅 hL0.le]
    exact mul_le_mul_of_nonneg_left
      (𝒩 hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A) := by
    calc
      _ = 4*x*L^(1-K) := by
        dsimp [h]
        rw [div_eq_mul_inv,𝖊 hL0,𝓎 ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (𝒩 hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖characterMain χ‖*h/2 := hu
    _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring
theorem siegelWalfisz : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩ := primeCharacterError_log_bound A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop, 2≤x ∧ 1≤𝒢 x ∧ (𝒢 x)^(2*A+2)≤x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (𝔟 1),
      eventually_log_rpow_le_rpow (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [𝓎 ] using hp⟩
    rw [←Œ (1:ℝ)]
    exact 𝓦 (ŗ _) hex
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d := ⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩ := hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog
end LargePrimeGaps
end OAI
end
section
namespace FundLemma
open Finset
noncomputable def primesLT (z : ℝ) : Finset ℕ := (Finset.range ⌈z⌉₊).filter Nat.Prime
noncomputable def V (g : ℕ → ℝ) (z : ℝ) : ℝ := ∏ p ∈ primesLT z, (1 - g p)
noncomputable def gm (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p
def Dim (g : ℕ → ℝ) (κ K z : ℝ) : Prop :=
  ∀ w : ℝ, 2 ≤ w → w < z → V g w ≤ K * (Real.log z / Real.log w) ^ κ * V g z
open Classical in
noncomputable def lvl (z D : ℝ) : Finset ℕ :=
  (Finset.range ⌈D⌉₊).filter fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < z
noncomputable def S (A : Finset ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ A.filter (fun n : ℕ => ∀ p ∈ primesLT z, ¬ p ∣ n), a n
noncomputable def Ad (A : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ := ∑ n ∈ A.filter (fun n : ℕ => d ∣ n), a n
noncomputable def Rem (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ) (z D : ℝ) : ℝ :=
  ∑ d ∈ lvl z D, |Ad A a d - X * gm g d|
def Lower : Prop :=
  ∀ κ K z D : ℝ, 0 < κ → 1 ≤ K → 2 ≤ z → z ^ (9 * κ + 1) ≤ D →
    ∀ g : ℕ → ℝ, (∀ p ∈ primesLT z, 0 ≤ g p ∧ g p < 1) → Dim g κ K z →
      ∀ (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ), (∀ n ∈ A, 0 ≤ a n) → 0 ≤ X →
        X * V g z * (1 - Real.exp (9 * κ - Real.log D / Real.log z) * K ^ 10) - Rem A a X g z D ≤ S A a z
def Upper : Prop :=
  ∀ κ K z D : ℝ, 0 < κ → 1 ≤ K → 2 ≤ z → z ^ (9 * κ + 2) ≤ D →
    ∀ g : ℕ → ℝ, (∀ p ∈ primesLT z, 0 ≤ g p ∧ g p < 1) → Dim g κ K z →
      ∀ (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ), (∀ n ∈ A, 0 ≤ a n) → 0 ≤ X →
        S A a z ≤ X * V g z * (1 + Real.exp (9 * κ - Real.log D / Real.log z) * K ^ 10) + Rem A a X g z D
def PrimesPin : Prop := primesLT 7 = {2, 3, 5} ∧ primesLT 2 = ∅ ∧ primesLT (5 / 2) = {2}
def VPin : Prop :=
  ∀ g : ℕ → ℝ, V g 2 = 1 ∧ V g 4 = (1 - g 2) * (1 - g 3) ∧ gm g 1 = 1 ∧ gm g 6 = g 2 * g 3
def LvlPin : Prop := lvl 4 7 = {1, 2, 3, 6} ∧ lvl 4 (13 / 2) = {1, 2, 3, 6} ∧ lvl 3 7 = {1, 2}
def SiftPin : Prop :=
  S (Finset.range 7) (fun _ => 1) 4 = 2 ∧ Ad (Finset.range 7) (fun _ => 1) 2 = 4 ∧
    Ad (Finset.range 7) (fun _ => 1) 1 = 7
def DimPin : Prop := ∀ κ z : ℝ, 0 ≤ κ → Dim (fun _ => 0) κ 1 z
end FundLemma
end
section
namespace Moduli
open Finset
def Good (b : ℤ) (κ : ℝ) (h : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD (h : ℤ)] ∧ (h : ℝ) < (p : ℝ) ∧
    (p : ℝ) ≤ (h : ℝ) * Real.exp (Real.log (h : ℝ) ^ κ)
open Classical in
noncomputable def exc (b : ℤ) (κ H : ℝ) : Finset ℕ :=
  (Icc 1 ⌊H⌋₊).filter fun h : ℕ => Nat.Coprime h b.natAbs ∧ ¬ Good b κ h
def ModuliBody : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ A κ : ℝ, 0 < A → 0 < κ → ∃ C H0 : ℝ, ∀ H : ℝ, H0 ≤ H →
    ((exc b κ H).card : ℝ) ≤ C * H * Real.log H ^ (-A)
noncomputable def band (c w : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))
noncomputable def Lw (w : ℝ) (n : ℕ) : ℝ :=
  (∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) *
    (if ∀ p ∈ n.primeFactors, w < (p : ℝ) then 1 else 0)
open Classical in
noncomputable def Sh (K : ℕ) (c : ℝ) (w : Fin K → ℝ) (G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ) : ℂ :=
  ∑ a : (i : Fin K) → {p : ℕ // p ∈ band c (w i)},
    if x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
        (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
      G (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat)
    else 0
def CofIn : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (w : Fin K0 → ℝ) (wc : ℝ),
            (∃ t : Fin K0 → ℕ, StrictMono t ∧ ∀ i : Fin K0, w i = Real.log x ^ κ * (8 * c) ^ (t i)) →
            (∀ i : Fin K0, c * w i ≤ Real.log x ^ θ) →
            Real.log x ^ B ≤ wc → wc ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                ‖Sh K0 c w (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Lw wc n : ℝ)) : ℂ)) ν x h‖ ≤
              C * x * Real.log x ^ (-A)
noncomputable def thetaAP (d r : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ p % d = r % d), Real.log (p : ℝ)
noncomputable def thetaCop (d : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ d), Real.log (p : ℝ)
def APIn : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d → ∀ y : ℝ, 2 ≤ y →
    |thetaAP d r y - thetaCop d y / (d.totient : ℝ)| ≤ C * (d : ℝ) * y * Real.log y ^ (-A)
noncomputable def dyadicCount (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊2 * y⌋₊).filter fun p : ℕ => p.Prime ∧ y < (p : ℝ)).card
def DyadicIn : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y → c * y / Real.log y ≤ (dyadicCount y : ℝ)
noncomputable def Vsum (c w : ℝ) : ℝ := ∑ p ∈ band c w, (1 : ℝ) / p
def BandEst : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w → |Vsum c w - Real.log c| ≤ C / w
def Main : Prop := CofIn → APIn → FundLemma.Lower → DyadicIn → BandEst → ModuliBody
def GoodPin : Prop :=
  Good 1 1 2 ∧ ¬ Good 1 1 1 ∧ (∀ κ : ℝ, ¬ Good 2 κ 2) ∧
    Good 1 (Real.log (Real.log (3 / 2)) / Real.log (Real.log 2)) 2 ∧ Good (-1) 1 3
def ExcPin : Prop := exc 1 1 2 = {1} ∧ exc 2 1 2 = {1} ∧ ¬ Good 2 1 2
end Moduli
end
section
namespace Moduli2
open Finset
def LargeFactor (κ : ℝ) (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ p + 2 ∧ (p : ℝ) * Real.exp (-(Real.log (p : ℝ) ^ κ)) ≤ (q : ℝ)
open Classical in
noncomputable def good (κ x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ LargeFactor κ p
def Body : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
    c * (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log x ≤ ((good κ x).card : ℝ)
def Main : Prop :=
  Moduli.CofIn → Moduli.APIn → FundLemma.Lower → Moduli.DyadicIn → Moduli.BandEst → Body
def FactorPin : Prop :=
  LargeFactor 0 19 ∧ LargeFactor 0 11 ∧ ¬ LargeFactor 0 23 ∧ LargeFactor 1 23 ∧
    LargeFactor (Real.log (Real.log (7 / 3)) / Real.log (Real.log 7)) 7
def GoodPin : Prop := 19 ∈ good 0 19 ∧ 19 ∉ good 0 (37 / 2) ∧ 4 ∉ good 0 5 ∧ 23 ∉ good 0 23
end Moduli2
end
section
namespace ModuliPlan
open Finset
noncomputable def k (κ : ℝ) : ℝ := min (κ / 2) (1 / 10)
noncomputable def w (N : ℕ) (κ x : ℝ) (i : Fin (N+1)) : ℝ :=
  Real.log x ^ k κ * (16 : ℝ) ^ i.val
noncomputable def sigma (N : ℕ) (κ x : ℝ) : ℝ := ∑ i, w N κ x i
noncomputable def sigmaPrefix (N : ℕ) (κ x : ℝ) : ℝ :=
  ∑ i : Fin N, w N κ x i.castSucc
noncomputable def wLast (N : ℕ) (κ x : ℝ) : ℝ := w N κ x (Fin.last N)
noncomputable def Y0 (N : ℕ) (κ x : ℝ) : ℝ := Real.exp ((3 / 2 : ℝ) * sigma N κ x)
noncomputable def phi (N : ℕ) (κ x : ℝ) : ℝ := x / Y0 N κ x
noncomputable def W (B x : ℝ) : ℝ := Real.log x ^ max B 1
noncomputable def z (B x : ℝ) : ℕ := ⌊W B x⌋₊ + 1
noncomputable def cW (B x : ℝ) : ℝ := Moduli.Lw (W B x) 1
noncomputable def sieveS (Ks : ℝ) : ℝ := 11 + 10 * Real.log Ks
noncomputable def sieveD (Ks B x : ℝ) : ℝ := (z B x : ℝ) ^ sieveS Ks
noncomputable def apPower (Ks B κ : ℝ) : ℝ :=
  (2 * sieveS Ks * max B 1 + 2) / k κ
open Classical in
noncomputable def moduli (ν : ℤ) (N : ℕ) (κ x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊phi N κ x⌋₊).filter fun h : ℕ =>
    phi N κ x / 2 < (h : ℝ) ∧ Nat.Coprime h ν.natAbs ∧ Odd ((h : ℤ) + ν)
def Prefix (N : ℕ) (κ x : ℝ) :=
  (i : Fin N) → {p : ℕ // p ∈ Moduli.band 2 (w N κ x i.castSucc)}
noncomputable def prefixProd (N : ℕ) (κ x : ℝ) (a : Prefix N κ x) : ℕ :=
  ∏ i, (a i).val
def shifted (ν : ℤ) (h a p : ℕ) : ℤ := ((a * p * h : ℕ) : ℤ) - ν
noncomputable def y1 (ν : ℤ) (h a : ℕ) (x : ℝ) : ℝ :=
  (x + (ν : ℝ)) / ((a : ℝ) * h)
noncomputable def y2 (ν : ℤ) (h a : ℕ) (x : ℝ) : ℝ :=
  (2*x + (ν : ℝ)) / ((a : ℝ) * h)
noncomputable def lastPrimes (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Finset ℕ :=
  (Moduli.band 2 (wLast N κ x)).filter fun p : ℕ =>
    x < (shifted ν h a p : ℝ) ∧ (shifted ν h a p : ℝ) ≤ 2*x
noncomputable def density (h : ℕ) (ν : ℤ) (q : ℕ) : ℝ :=
  if q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ) - 1)
noncomputable def siftSet (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Finset ℕ :=
  (lastPrimes ν N κ x h a).image fun p => (shifted ν h a p).toNat
noncomputable def siftWeight (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a n : ℕ) : ℝ :=
  ∑ p ∈ lastPrimes ν N κ x h a,
    if (shifted ν h a p).toNat = n then Real.log (p : ℝ) else 0
noncomputable def X (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : ℝ :=
  ∑ p ∈ lastPrimes ν N κ x h a, Real.log (p : ℝ)
noncomputable def weightedModel (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h a : ℕ) : ℝ :=
  ∑ p ∈ lastPrimes ν N κ x h a,
    Moduli.Lw (W B x) (shifted ν h a p).toNat * Real.log (p : ℝ)
noncomputable def modelMass (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h : ℕ) : ℝ :=
  (Moduli.Sh (N+1) 2 (w N κ x)
    (fun n => ((Moduli.Lw (W B x) n : ℝ) : ℂ)) ν x h).re
def CofData (ν : ℤ) (A κ B : ℝ) (N : ℕ) (C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ (v : Fin (N+1) → ℝ) (wc : ℝ),
    (∃ t : Fin (N+1) → ℕ, StrictMono t ∧
      ∀ i, v i = Real.log x ^ k κ * (8 * (2 : ℝ)) ^ t i) →
    (∀ i, 2 * v i ≤ Real.log x ^ (1 / 4 : ℝ)) →
    Real.log x ^ B ≤ wc → wc ≤ Real.exp (Real.log x ^ (1 - k κ)) →
    ∑ h ∈ Icc 1 (⌊2*x⌋₊ + ν.natAbs),
      ‖Moduli.Sh (N+1) 2 v
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw wc n : ℝ)) : ℂ)) ν x h‖ ≤
      C * x * Real.log x ^ (-(A+2))
def DimensionBody : Prop :=
  ∃ Ks : ℝ, 1 ≤ Ks ∧ ∀ (h : ℕ) (ν : ℤ) (z0 : ℝ), 2 ≤ z0 →
    FundLemma.Dim (density h ν) 1 Ks z0
def DensityPins : Prop :=
  density 1 1 2 = 0 ∧ density 1 1 3 = 1/2 ∧
  density 3 1 3 = 0 ∧ density 1 (-3) 3 = 0
def Dimension : Prop := Moduli.BandEst → DensityPins ∧ DimensionBody
def SliceFacts (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Prop :=
  0 < a ∧ 2 ≤ y1 ν h a x ∧
  wLast N κ x ≤ Real.log (y1 ν h a x) ∧
  Real.log (y2 ν h a x) ≤ 2 * wLast N κ x ∧
  Y0 N κ x / (2 * (a : ℝ)) ≤ y1 ν h a x ∧
  y2 ν h a x ≤ 4 * Y0 N κ x / (a : ℝ) ∧
  (ν.natAbs : ℝ) < (a : ℝ) * h ∧
  ∀ p : ℕ, p ∈ lastPrimes ν N κ x h a ↔
    p.Prime ∧ y1 ν h a x < (p : ℝ) ∧ (p : ℝ) ≤ y2 ν h a x
def SieveBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ),
    ∃ E xs : ℝ, 0 ≤ E ∧ 2 ≤ xs ∧ ∀ x : ℝ, xs ≤ x →
      ∀ h ∈ moduli ν N κ x, ∀ a : Prefix N κ x,
        SliceFacts ν N κ x h (prefixProd N κ x a) ∧
        X ν N κ x h (prefixProd N κ x a) / 2 -
          E * cW B x * y2 ν h (prefixProd N κ x a) x * Real.log x ^ (-2 : ℝ) ≤
        weightedModel ν N B κ x h (prefixProd N κ x a)
def Sieve : Prop := Moduli.APIn → FundLemma.Lower → DimensionBody → SieveBody
def ModelBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ),
    ∃ m xm : ℝ, 0 < m ∧ 2 ≤ xm ∧ ∀ x : ℝ, xm ≤ x →
      ∀ h ∈ moduli ν N κ x,
        m * Y0 N κ x * Real.log x ^ (-k κ) ≤ modelMass ν N B κ x h
def Model : Prop := SieveBody → Moduli.DyadicIn → Moduli.BandEst → ModelBody
def ScaleGood (ν : ℤ) (N : ℕ) (κ x : ℝ) (h : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ -ν [ZMOD (h : ℤ)] ∧
    x < (p : ℝ) ∧ (p : ℝ) ≤ 2*x ∧ (h : ℝ) < (p : ℝ) ∧
    (p : ℝ) ≤ 4 * Y0 N κ x * (h : ℝ)
open Classical in
noncomputable def scaleExc (ν : ℤ) (N : ℕ) (κ x : ℝ) : Finset ℕ :=
  (moduli ν N κ x).filter fun h => ¬ ScaleGood ν N κ x h
def ScaleBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ A κ : ℝ, 0 < A → 0 < κ →
    ∃ N : ℕ, ∃ C xs : ℝ, 0 < C ∧ 2 ≤ xs ∧ ∀ x : ℝ, xs ≤ x →
      ((scaleExc ν N κ x).card : ℝ) ≤
        C * phi N κ x * Real.log x ^ (k κ - A - 2)
def OneScale : Prop := Moduli.CofIn → ModelBody → ScaleBody
def CoverBody : Prop :=
  ∀ (N : ℕ) (κ : ℝ), 0 < κ → ∀ x0 : ℝ,
    ∃ u0 : ℝ, 4 ≤ u0 ∧ ∀ u : ℝ, u0 ≤ u → ∃ j : ℕ,
      x0 ≤ (2 : ℝ)^j ∧
      phi N κ ((2 : ℝ)^j) / 2 < u ∧ u ≤ phi N κ ((2 : ℝ)^j) ∧
      (2 : ℝ)^j ≤ u^3 ∧
      8 * Y0 N κ ((2 : ℝ)^j) ≤ Real.exp (Real.log (u/2) ^ κ)
def Covering : Prop := CoverBody ∧ (ScaleBody → Moduli.ModuliBody)
end ModuliPlan
end
section
namespace ModuliAuxScaleCertificates
lemma cube_certificate (u : ℝ) : u^3 - (2*u)^2 = u^2*(u-4) := by ring
lemma cube_above_square {u : ℝ} (hu : 4 <= u) : (2*u)^2 <= u^3 := by
  have h := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu)
  rw [<- cube_certificate] at h
  linarith
lemma quarter_certificate (r : ℝ) : (1/4 : ℝ)-r = 3/20+(1/10-r) := by ring
lemma saving_certificate (a r : ℝ) : -a-(r-a-1) = 9/10+(1/10-r) := by ring
lemma saving {a r : ℝ} (hr : r <= 1/10) : r-a-1 <= -a := by
  have h : 0 <= (9/10 : ℝ)+(1/10-r) := by linarith
  rw [<- saving_certificate a r] at h
  linarith
end ModuliAuxScaleCertificates
end
section
namespace ModuliAuxScale
open Filter Asymptotics Finset ModuliPlan
lemma k_pos {κ : ℝ} (hκ : 0 < κ) : 0 < k κ := by
  exact lt_min (by positivity) (by norm_num)
lemma k_le_tenth (κ : ℝ) : k κ ≤ 1 / 10 := min_le_right _ _
lemma k_le_half (κ : ℝ) : k κ ≤ κ / 2 := min_le_left _ _
lemma k_lt_quarter (κ : ℝ) : k κ < 1 / 4 := lt_of_le_of_lt (k_le_tenth κ) (by norm_num)
lemma k_lt_one (κ : ℝ) : k κ < 1 := lt_of_le_of_lt (k_le_tenth κ) (by norm_num)
lemma k_lt_self {κ : ℝ} (hκ : 0 < κ) : k κ < κ := lt_of_le_of_lt (k_le_half κ) (by linarith)
lemma witness (N : ℕ) (κ x : ℝ) :
    ∃ t : Fin (N+1) → ℕ, StrictMono t ∧
      ∀ i, w N κ x i = Real.log x ^ k κ * (8 * (2 : ℝ)) ^ t i := by
  exact ⟨Fin.val, fun _ _ h => h, fun i => by norm_num [w]⟩
noncomputable def coeff (N : ℕ) : ℝ := (3/2 : ℝ) * ∑ i : Fin (N+1), (16 : ℝ)^i.val
lemma coeff_nonneg (N : ℕ) : 0 ≤ coeff N := by unfold coeff; positivity
lemma log_Y0 (N : ℕ) (κ x : ℝ) :
    Real.log (Y0 N κ x) = coeff N * Real.log x ^ k κ := by
  simp only [Y0, Real.log_exp, sigma, w, ← Finset.mul_sum, coeff]
  ring
lemma Y0_pos (N : ℕ) (κ x : ℝ) : 0 < Y0 N κ x := Real.exp_pos _
lemma Y0_eq (N : ℕ) (κ x : ℝ) :
    Y0 N κ x = Real.exp (coeff N * Real.log x ^ k κ) := by
  rw [← log_Y0, Real.exp_log (Y0_pos N κ x)]
lemma log_Y0_bigO (N : ℕ) (κ : ℝ) :
    (fun x => Real.log (Y0 N κ x)) =O[atTop] (fun x => Real.log x ^ k κ) := by
  simpa only [log_Y0] using
    (Asymptotics.isBigO_refl (fun x : ℝ => Real.log x ^ k κ) atTop).const_mul_left (coeff N)
lemma Y0_mono (N : ℕ) {κ x y : ℝ} (hκ : 0 ≤ κ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    Y0 N κ x ≤ Y0 N κ y := by
  rw [Y0_eq, Y0_eq]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (coeff_nonneg N)
  exact Real.rpow_le_rpow (Real.log_nonneg hx)
    (Real.log_le_log (by linarith) hxy) (le_min (by positivity) (by norm_num))
lemma phi_doubling (N : ℕ) {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 1 ≤ x) :
    phi N κ (2*x) ≤ 2 * phi N κ x := by
  unfold phi
  calc
    2*x / Y0 N κ (2*x) ≤ 2*x / Y0 N κ x :=
      div_le_div_of_nonneg_left (by linarith) (Y0_pos N κ x)
        (Y0_mono N hκ hx (by linarith))
    _ = 2 * (x / Y0 N κ x) := by ring
lemma eventually_mul_rpow_le {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * t^a ≤ t^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop C), eventually_gt_atTop (0 : ℝ)] with t hC ht
  calc
    C * t^a ≤ t^(b-a) * t^a := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _)
    _ = t^b := by rw [← Real.rpow_add ht]; congr 1; ring
lemma eventually_logY0_le (N : ℕ) (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log (Y0 N κ x) ≤ ε * Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_mul_rpow_le (k_lt_one κ) (coeff N / ε))] with x hx
  rw [Real.rpow_one] at hx
  rw [log_Y0]
  have h := mul_le_mul_of_nonneg_left hx hε.le
  have he : ε * (coeff N / ε * Real.log x ^ k κ) = coeff N * Real.log x ^ k κ := by field_simp
  rwa [he] at h
lemma phi_eq_exp (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    phi N κ x = Real.exp (Real.log x - Real.log (Y0 N κ x)) := by
  rw [Real.exp_sub, Real.exp_log hx, Real.exp_log (Y0_pos N κ x), phi]
lemma phi_tendsto (N : ℕ) (κ : ℝ) : Tendsto (phi N κ) atTop atTop := by
  have h : Tendsto (fun x => Real.log x - Real.log (Y0 N κ x)) atTop atTop := by
    apply tendsto_atTop_mono' _ _
      ((Real.tendsto_log_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
    filter_upwards [eventually_logY0_le N κ (by norm_num : (0 : ℝ) < 1/2)] with x hx
    linarith
  apply (Real.tendsto_exp_atTop.comp h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (phi_eq_exp N κ hx).symm
lemma eventually_band_bound (N : ℕ) (κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ i : Fin (N+1), 2 * w N κ x i ≤ Real.log x ^ (1/4 : ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_mul_rpow_le (k_lt_quarter κ) (2 * (16 : ℝ)^N)), eventually_ge_atTop (1 : ℝ)] with x hx hx1 i
  have hi : (16 : ℝ)^i.val ≤ 16^N := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)
  have hL := Real.rpow_nonneg (Real.log_nonneg hx1) (k κ)
  calc
    2 * w N κ x i ≤ (2 * (16 : ℝ)^N) * Real.log x ^ k κ := by
      dsimp [w]; nlinarith [mul_le_mul_of_nonneg_left hi hL]
    _ ≤ _ := hx
lemma W_lower (B : ℝ) {x : ℝ} (hx : 1 ≤ Real.log x) :
    Real.log x ^ B ≤ W B x := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
lemma eventually_mul_log_le_rpow {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * Real.log t ≤ t^a := by
  have h := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg ht0 a)] using
    le_trans (le_abs_self (C * Real.log t)) ht
lemma eventually_W_upper (B κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, W B x ≤ Real.exp (Real.log x ^ (1-k κ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_mul_log_le_rpow (sub_pos.mpr (k_lt_one κ)) (max B 1)), Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with x hx hL
  rw [W, Real.rpow_def_of_pos hL]
  exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hx)
lemma band_bounds {c w0 : ℝ} {p : ℕ} (hp : p ∈ Moduli.band c w0) :
    Real.exp w0 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c*w0) := by
  obtain ⟨hpR, hpP, hpL⟩ := Finset.mem_filter.mp hp
  refine ⟨hpL, ?_⟩
  have hpF : p ≤ ⌊Real.exp (c*w0)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
  exact le_trans (by exact_mod_cast hpF) (Nat.floor_le (Real.exp_pos _).le)
lemma w_separated (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x)
    {i j : Fin (N+1)} (hij : i < j) : 2 * w N κ x i ≤ w N κ x j := by
  have hpow : (16 : ℝ)^(i.val+1) ≤ 16^j.val :=
    pow_le_pow_right₀ (by norm_num) hij
  rw [pow_succ] at hpow
  have hpow0 : 0 ≤ (16 : ℝ)^i.val := by positivity
  have hL := Real.rpow_nonneg (Real.log_nonneg hx) (k κ)
  have h2 : 2 * (16 : ℝ)^i.val ≤ 16^j.val := by linarith
  have hm := mul_le_mul_of_nonneg_left h2 hL
  dsimp [w]
  nlinarith
lemma bands_pairwise_disjoint (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Pairwise (fun i j : Fin (N+1) => Disjoint (Moduli.band 2 (w N κ x i))
      (Moduli.band 2 (w N κ x j))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨hli, hui⟩ := band_bounds hpi
  obtain ⟨hlj, huj⟩ := band_bounds hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := Real.exp_le_exp.mpr (w_separated N κ hx hlt)
    linarith
  · have h := Real.exp_le_exp.mpr (w_separated N κ hx hgt)
    linarith
def repair (ν : ℤ) (h : ℕ) : ℕ := if Odd ((h : ℤ)+ν) then h else 2*h
lemma repair_eq_or (ν : ℤ) (h : ℕ) : repair ν h = h ∨ repair ν h = 2*h := by
  unfold repair; split_ifs <;> simp
lemma odd_shift_of_bad {ν : ℤ} {h : ℕ} (hc : h.Coprime ν.natAbs)
    (hbad : ¬ Odd ((h : ℤ)+ν)) : Odd ν := by
  by_contra hn
  have heν : Even ν := Int.not_odd_iff_even.mp hn
  have hhZ : Even (h : ℤ) := by
    apply Int.not_odd_iff_even.mp
    intro hh
    exact hbad (hh.add_even heν)
  have hh : Even h := by exact_mod_cast hhZ
  have heabs : Even ν.natAbs := heν.natAbs
  have hf := Nat.eq_one_of_dvd_coprimes hc (even_iff_two_dvd.mp hh) (even_iff_two_dvd.mp heabs)
  norm_num at hf
lemma repair_coprime {ν : ℤ} {h : ℕ} (hc : h.Coprime ν.natAbs) :
    (repair ν h).Coprime ν.natAbs := by
  unfold repair
  split_ifs with ho
  · exact hc
  · exact (Nat.coprime_two_left.mpr (odd_shift_of_bad hc ho).natAbs).mul_left hc
lemma repair_odd {ν : ℤ} {h : ℕ} (hc : h.Coprime ν.natAbs) :
    Odd ((repair ν h : ℕ) + ν : ℤ) := by
  unfold repair
  split_ifs with ho
  · exact ho
  · push_cast
    exact (even_two_mul (h : ℤ)).add_odd (odd_shift_of_bad hc ho)
lemma repair_bounds (ν : ℤ) (h : ℕ) : h ≤ repair ν h ∧ repair ν h ≤ 2*h := by
  rcases repair_eq_or ν h with he | he <;> rw [he] <;> omega
lemma dvd_repair (ν : ℤ) (h : ℕ) : h ∣ repair ν h := by
  rcases repair_eq_or ν h with he | he <;> simp [he]
lemma repair_residue {ν p : ℤ} {h : ℕ}
    (hp : p ≡ -ν [ZMOD (repair ν h : ℤ)]) : p ≡ -ν [ZMOD (h : ℤ)] := by
  exact hp.of_dvd (by exact_mod_cast dvd_repair ν h)
lemma repair_fiber {ν : ℤ} {h m : ℕ} (he : repair ν h = m) : h = m ∨ h = m/2 := by
  rcases repair_eq_or ν h with hh | hh
  · exact Or.inl (hh.symm.trans he)
  · right; omega
lemma repair_fiber_card (ν : ℤ) (s : Finset ℕ) (m : ℕ) :
    (s.filter (fun h => repair ν h = m)).card ≤ 2 := by
  have hs : s.filter (fun h => repair ν h = m) ⊆ {m, m/2} := by
    intro h hh
    simpa only [Finset.mem_insert, Finset.mem_singleton] using repair_fiber (Finset.mem_filter.mp hh).2
  exact (Finset.card_le_card hs).trans (by simpa using (Finset.card_insert_le m ({m/2} : Finset ℕ)))
lemma eventually_two_rpow_lt_exp {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∀ᶠ t : ℝ in atTop, 2 * t^a < Real.exp (t^r) := by
  filter_upwards [eventually_mul_log_le_rpow hr (2*a),
    (tendsto_rpow_atTop hr).eventually (eventually_gt_atTop (2*Real.log 2)),
    eventually_gt_atTop (0 : ℝ)] with t ht hlog ht0
  have hh : Real.log 2 + a * Real.log t < t^r := by linarith
  have he := Real.exp_lt_exp.mpr hh
  simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ)<2),
    Real.rpow_def_of_pos ht0, mul_comm a (Real.log t)] using he
lemma eventually_primes_large (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ν : ℤ) :
    ∀ᶠ x : ℝ in atTop, ∀ (i : Fin (N+1)) (p : ℕ),
      p ∈ Moduli.band 2 (w N κ x i) → (z B x : ℝ) < p ∧ 2 + (ν.natAbs : ℝ) < p := by
  have hbase : Tendsto (fun x : ℝ => Real.exp (Real.log x ^ k κ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (k_pos hκ)).comp Real.tendsto_log_atTop)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_two_rpow_lt_exp (k_pos hκ) (max B 1)),
    hbase.eventually (eventually_gt_atTop (2 + (ν.natAbs : ℝ))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hz hν hL i p hp
  have hw0 := Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) (k κ)
  have hpow : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  have hw : Real.log x ^ k κ ≤ w N κ x i := by
    dsimp [w]; nlinarith
  have hp0 := (Real.exp_le_exp.mpr hw).trans_lt (band_bounds hp).1
  have hW : 1 ≤ W B x := Real.one_le_rpow hL (by exact le_trans (by norm_num) (le_max_right B 1))
  have hzW : (z B x : ℝ) ≤ W B x + 1 := by
    dsimp [z]; push_cast
    have hf := Nat.floor_le (by linarith : 0 ≤ W B x)
    linarith
  constructor
  · exact (le_trans hzW (by linarith : W B x+1 ≤ 2*W B x)).trans_lt (hz.trans hp0)
  · exact hν.trans hp0
lemma eventually_parameters (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ν : ℤ) :
    ∀ᶠ x : ℝ in atTop,
      (∀ i : Fin (N+1), 2 * w N κ x i ≤ Real.log x ^ (1/4 : ℝ)) ∧
      Real.log x ^ B ≤ W B x ∧ W B x ≤ Real.exp (Real.log x ^ (1-k κ)) ∧
      (∀ (i : Fin (N+1)) (p : ℕ), p ∈ Moduli.band 2 (w N κ x i) →
        (z B x : ℝ) < p ∧ 2 + (ν.natAbs : ℝ) < p) ∧
      Pairwise (fun i j : Fin (N+1) => Disjoint (Moduli.band 2 (w N κ x i))
        (Moduli.band 2 (w N κ x j))) := by
  filter_upwards [eventually_band_bound N κ, eventually_W_upper B κ,
    eventually_primes_large N hκ B ν, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with x hb hW hp hL hx
  exact ⟨hb, W_lower B hL, hW, hp, bands_pairwise_disjoint N κ hx⟩
lemma eventually_mul_rpow_le_mul {a b : ℝ} (hab : a < b) (C : ℝ)
    {D : ℝ} (hD : 0 < D) : ∀ᶠ t : ℝ in atTop, C*t^a ≤ D*t^b := by
  filter_upwards [eventually_mul_rpow_le hab (C/D)] with t ht
  calc
    C*t^a = D*((C/D)*t^a) := by field_simp
    _ ≤ D*t^b := mul_le_mul_of_nonneg_left ht hD.le
lemma eventually_add_mul_rpow_le {a b : ℝ} (hab : a < b) (hb : 0 < b) (C E : ℝ)
    {D : ℝ} (hD : 0 < D) : ∀ᶠ t : ℝ in atTop, E+C*t^a ≤ D*t^b := by
  filter_upwards [eventually_mul_rpow_le_mul hab C (half_pos hD),
    eventually_mul_rpow_le_mul hb E (half_pos hD)] with t hc he
  rw [Real.rpow_zero, mul_one] at he
  linarith
lemma phi_le_self (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) : phi N κ x ≤ x := by
  have hY : 1 ≤ Y0 N κ x := by
    rw [Y0_eq]
    apply Real.one_le_exp
    exact mul_nonneg (coeff_nonneg N) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  exact div_le_self (by linarith) hY
lemma eventually_sqrt_le_phi (N : ℕ) (κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ (1/2 : ℝ) ≤ phi N κ x := by
  filter_upwards [eventually_logY0_le N κ (by norm_num : (0 : ℝ)<1/2),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [phi_eq_exp N κ hx0, Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr (by linarith)
lemma dyadic_cover {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hd : ∀ j, f (j+1) ≤ 2*f j) {u : ℝ} (hu : f 0 < u) :
    ∃ j : ℕ, f j / 2 < u ∧ u ≤ f j := by
  classical
  have hex : ∃ j, u ≤ f j := (hf.eventually (eventually_ge_atTop u)).exists
  let j := Nat.find hex
  have hj : u ≤ f j := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra h
    have he : j = 0 := by omega
    rw [he] at hj
    linarith
  have hm : ¬ u ≤ f (j-1) := Nat.find_min hex (by omega)
  have hh := hd (j-1)
  have he : j-1+1 = j := by omega
  rw [he] at hh
  exact ⟨j, by linarith [lt_of_not_ge hm], hj⟩
lemma eventually_transfer (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ u : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ u^3 →
      8 * Y0 N κ x ≤ Real.exp (Real.log (u/2) ^ κ) := by
  have hd : (0 : ℝ) < (1/2 : ℝ)^κ := Real.rpow_pos_of_pos (by norm_num) _
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_add_mul_rpow_le (k_lt_self hκ) hκ
      (coeff N * (3 : ℝ)^k κ) (Real.log 8) hd),
    eventually_ge_atTop (4 : ℝ)] with u hu hu4 x hx1 hxu
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog2 : 2*Real.log 2 ≤ Real.log u := by
    calc
      2*Real.log 2 = Real.log ((2 : ℝ)^2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log u := Real.log_le_log (by norm_num) (by norm_num; exact hu4)
  have hhalf : (1/2 : ℝ)*Real.log u ≤ Real.log (u/2) := by
    rw [Real.log_div hu0.ne' (by norm_num)]
    linarith
  have hLx : Real.log x ≤ 3*Real.log u := by
    have hh := Real.log_le_log (by linarith : 0 < x) hxu
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hY : Real.log (Y0 N κ x) ≤ coeff N * (3 : ℝ)^k κ * Real.log u ^ k κ := by
    rw [log_Y0]
    have hh := Real.rpow_le_rpow (Real.log_nonneg hx1) hLx (k_pos hκ).le
    rw [Real.mul_rpow (by norm_num) hL] at hh
    exact le_trans (mul_le_mul_of_nonneg_left hh (coeff_nonneg N)) (by ring_nf; rfl)
  have hu' : Real.log 8 + Real.log (Y0 N κ x) ≤ Real.log (u/2)^κ := by
    calc
      Real.log 8 + Real.log (Y0 N κ x) ≤ Real.log 8 +
        (coeff N * (3 : ℝ)^k κ)*Real.log u^k κ := by linarith
      _ ≤ (1/2 : ℝ)^κ * Real.log u^κ := hu
      _ = ((1/2 : ℝ)*Real.log u)^κ := (Real.mul_rpow (by norm_num) hL).symm
      _ ≤ Real.log (u/2)^κ := Real.rpow_le_rpow (by positivity) hhalf hκ.le
  have hE := Real.exp_le_exp.mpr hu'
  simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ)<8),
    Real.exp_log (Y0_pos N κ x)] using hE
theorem coverBody_local : CoverBody := by
  intro N κ hκ x0
  obtain ⟨xs, hxs⟩ := eventually_atTop.mp (eventually_sqrt_le_phi N κ)
  obtain ⟨us, hus⟩ := eventually_atTop.mp (eventually_transfer N hκ)
  refine ⟨max 4 (max x0 (max xs us)), le_max_left _ _, ?_⟩
  intro u hu
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
  have hux0 : x0 ≤ u := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hu
  have huxs : xs ≤ u := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hu
  have huus : us ≤ u := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hu
  have hp : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hf := (phi_tendsto N κ).comp hp
  have hd : ∀ j : ℕ, phi N κ ((2 : ℝ)^(j+1)) ≤ 2*phi N κ ((2 : ℝ)^j) := by
    intro j
    rw [pow_succ, mul_comm ((2 : ℝ)^j)]
    exact phi_doubling N hκ.le (one_le_pow₀ (by norm_num))
  have hzero : phi N κ ((2 : ℝ)^0) < u := by
    have hh := phi_le_self N κ (by norm_num : (1 : ℝ) ≤ 1)
    norm_num only [pow_zero]
    linarith
  obtain ⟨j, hjlo, hjhi⟩ := dyadic_cover hf hd hzero
  simp only [Function.comp_apply] at hjlo hjhi
  have hx1 : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hux : u ≤ (2 : ℝ)^j := hjhi.trans (phi_le_self N κ hx1)
  have hs := hxs _ (huxs.trans hux)
  have hroot : ((2 : ℝ)^j) ^ (1/2 : ℝ) < 2*u := by linarith
  have hroot0 : 0 ≤ ((2 : ℝ)^j) ^ (1/2 : ℝ) := by positivity
  have hsq := pow_le_pow_left₀ hroot0 hroot.le 2
  have hsqeq : (((2 : ℝ)^j) ^ (1/2 : ℝ))^2 = (2 : ℝ)^j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsqeq] at hsq
  have hcube : (2 : ℝ)^j ≤ u^3 :=
    hsq.trans (ModuliAuxScaleCertificates.cube_above_square hu4)
  exact ⟨j, hux0.trans hux, hjlo, hjhi, hcube, hus u huus _ hx1 hcube⟩
lemma saving_exponent (A κ : ℝ) : k κ - A - 1 ≤ -A :=
  ModuliAuxScaleCertificates.saving (k_le_tenth κ)
lemma small_cutoff_control : ¬ ∃ j : ℕ, (65 : ℝ) ≤ (2 : ℝ)^j ∧ (2 : ℝ)^j ≤ (4 : ℝ)^3 := by
  rintro ⟨j, hj, hj'⟩
  norm_num at hj'
  linarith
end ModuliAuxScale
end
section
namespace ModuliPlanPatch
open ModuliPlan
def SliceFacts (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Prop :=
  0 < a ∧ 2 ≤ y1 ν h a x ∧
  wLast N κ x ≤ Real.log (y1 ν h a x) ∧
  Real.log (y2 ν h a x) ≤ 2 * wLast N κ x ∧
  Y0 N κ x / (2 * (a : ℝ)) ≤ y1 ν h a x ∧
  y2 ν h a x ≤ 5 * Y0 N κ x / (a : ℝ) ∧
  (ν.natAbs : ℝ) < (a : ℝ) * h ∧
  ∀ p : ℕ, p ∈ lastPrimes ν N κ x h a ↔
    p.Prime ∧ y1 ν h a x < (p : ℝ) ∧ (p : ℝ) ≤ y2 ν h a x
def SieveBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ),
    ∃ E xs : ℝ, 0 ≤ E ∧ 2 ≤ xs ∧ ∀ x : ℝ, xs ≤ x →
      ∀ h ∈ moduli ν N κ x, ∀ a : Prefix N κ x,
        SliceFacts ν N κ x h (prefixProd N κ x a) ∧
        X ν N κ x h (prefixProd N κ x a) / 2 -
          E * cW B x * y2 ν h (prefixProd N κ x a) x * Real.log x ^ (-2 : ℝ) ≤
        weightedModel ν N B κ x h (prefixProd N κ x a)
def Sieve : Prop := Moduli.APIn → FundLemma.Lower → ModuliPlan.DimensionBody → SieveBody
def Model : Prop :=
  SieveBody → Moduli.DyadicIn → Moduli.BandEst → ModuliPlan.ModelBody
end ModuliPlanPatch
end
section
namespace ModuliAux
open Finset
noncomputable section
def elementaryFactor (n : ℕ) : ℝ := 1 - 1 / (n : ℝ) ^ 2
theorem L1_product (N : ℕ) (hN : 2 ≤ N) :
    (∏ n ∈ Finset.Icc 2 N, (1 - 1 / (n : ℝ) ^ 2)) =
      ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hset : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
      rw [hset, Finset.prod_insert hnot, ih]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      push_cast
      field_simp [ne_of_gt hnpos, ne_of_gt hn1pos]
      <;> ring
theorem L1_gt_half (N : ℕ) (hN : 2 ≤ N) :
    (1 / 2 : ℝ) < ∏ n ∈ Finset.Icc 2 N, (1 - 1 / (n : ℝ) ^ 2) := by
  rw [L1_product N hN]
  have hnpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  apply (lt_div_iff₀ (show (0 : ℝ) < 2 * (N : ℝ) by positivity)).2
  nlinarith
lemma elementaryFactor_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ elementaryFactor n ∧ elementaryFactor n ≤ 1 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hfrac : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hnpos)).2
    nlinarith
  have hfrac0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
  constructor <;> dsimp [elementaryFactor] <;> linarith
lemma product_antitone_of_unit_interval
    (s t : Finset ℕ) (f : ℕ → ℝ) :
    s ⊆ t → (∀ n ∈ t, 0 ≤ f n) → (∀ n ∈ t, f n ≤ 1) →
      (∏ n ∈ t, f n) ≤ ∏ n ∈ s, f n := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
      intro hst h0 h1
      have hs : s = ∅ := Finset.subset_empty.mp hst
      subst s
      simp
  | @insert a t hat ih =>
      intro hst h0 h1
      have h0t : ∀ n ∈ t, 0 ≤ f n := by
        intro n hn
        exact h0 n (Finset.mem_insert_of_mem hn)
      have h1t : ∀ n ∈ t, f n ≤ 1 := by
        intro n hn
        exact h1 n (Finset.mem_insert_of_mem hn)
      by_cases has : a ∈ s
      · have herase : s.erase a ⊆ t := by
          intro n hn
          have hns : n ∈ s := (Finset.mem_erase.mp hn).2
          have hna : n ≠ a := (Finset.mem_erase.mp hn).1
          exact (Finset.mem_insert.mp (hst hns)).resolve_left hna
        have hrec := ih (s := s.erase a) herase h0t h1t
        calc
          (∏ n ∈ insert a t, f n) = f a * ∏ n ∈ t, f n :=
            Finset.prod_insert hat
          _ ≤ f a * ∏ n ∈ s.erase a, f n :=
            mul_le_mul_of_nonneg_left hrec (h0 a (by simp))
          _ = ∏ n ∈ s, f n := by
            conv_rhs => rw [← Finset.insert_erase has]
            rw [Finset.prod_insert (by simp)]
      · have hst' : s ⊆ t := by
          intro n hn
          rcases Finset.mem_insert.mp (hst hn) with hna | hnt
          · subst n
            exact (has hn).elim
          · exact hnt
        have ht0 : 0 ≤ ∏ n ∈ t, f n := Finset.prod_nonneg h0t
        calc
          (∏ n ∈ insert a t, f n) = f a * ∏ n ∈ t, f n :=
            Finset.prod_insert hat
          _ ≤ 1 * ∏ n ∈ t, f n :=
            mul_le_mul_of_nonneg_right (h1 a (by simp)) ht0
          _ = ∏ n ∈ t, f n := one_mul _
          _ ≤ ∏ n ∈ s, f n := ih (s := s) hst' h0t h1t
def primesLE (W : ℝ) : Finset ℕ :=
  (Finset.range (⌊W⌋₊ + 1)).filter Nat.Prime
def sieveG (h : ℕ) (ν : ℤ) (q : ℕ) : ℝ :=
  if q = 2 ∨ q ∣ h * ν.natAbs then 0 else 1 / ((q : ℝ) - 1)
def cW (W : ℝ) : ℝ := ∏ p ∈ primesLE W, (p : ℝ) / ((p : ℝ) - 1)
def cutoff (W : ℝ) : ℝ := ((⌊W⌋₊ + 1 : ℕ) : ℝ)
lemma nat_le_floor_iff_real (W : ℝ) (hW : 0 ≤ W) (p : ℕ) :
    p ≤ ⌊W⌋₊ ↔ (p : ℝ) ≤ W := by
  have hlo : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hW
  have hhi : W < (⌊W⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one W
  constructor
  · intro hp
    have : (p : ℝ) ≤ (⌊W⌋₊ : ℝ) := by exact_mod_cast hp
    linarith
  · intro hp
    have : (p : ℝ) < ((⌊W⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have : p < ⌊W⌋₊ + 1 := by exact_mod_cast this
    omega
theorem mem_primesLE (W : ℝ) (hW : 0 ≤ W) (p : ℕ) :
    p ∈ primesLE W ↔ Nat.Prime p ∧ (p : ℝ) ≤ W := by
  simp only [primesLE, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp,hprime⟩
    exact ⟨hprime, (nat_le_floor_iff_real W hW p).1 (by omega)⟩
  · rintro ⟨hprime,hp⟩
    have hpf := (nat_le_floor_iff_real W hW p).2 hp
    exact ⟨by omega, hprime⟩
theorem primesLT_cutoff_eq (W : ℝ) :
    FundLemma.primesLT (cutoff W) = primesLE W := by
  simp only [FundLemma.primesLT, cutoff, primesLE, Nat.ceil_natCast]
theorem mem_primesLT_cutoff (W : ℝ) (hW : 0 ≤ W) (p : ℕ) :
    p ∈ FundLemma.primesLT (cutoff W) ↔ Nat.Prime p ∧ (p : ℝ) ≤ W := by
  rw [primesLT_cutoff_eq]
  exact mem_primesLE W hW p
lemma normalized_factor_lower (g : ℕ → ℝ) (q : ℕ) (hq : 3 ≤ q)
    (hg : g q ≤ 1 / ((q : ℝ) - 1)) :
    elementaryFactor (q - 1) ≤
      ((q : ℝ) / ((q : ℝ) - 1)) * (1 - g q) := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    norm_num [Nat.cast_sub (show 1 ≤ q by omega)]
  have hid : elementaryFactor (q - 1) =
      ((q : ℝ) / ((q : ℝ) - 1)) * (1 - 1 / ((q : ℝ) - 1)) := by
    dsimp [elementaryFactor]
    rw [hcast]
    field_simp
    <;> ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hg 1) (by positivity)
theorem cW_mul_V_ge_one (W : ℝ) (hW : 2 ≤ W)
    (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q ∈ primesLE W, 3 ≤ q → g q ≤ 1 / ((q : ℝ) - 1)) :
    1 ≤ cW W * FundLemma.V g (cutoff W) := by
  classical
  let M : ℕ := ⌊W⌋₊
  let P : Finset ℕ := primesLE W
  let S : Finset ℕ := P.erase 2
  let T : Finset ℕ := S.image (fun q => q - 1)
  let A : ℕ → ℝ := fun q =>
    ((q : ℝ) / ((q : ℝ) - 1)) * (1 - g q)
  have hW0 : 0 ≤ W := by linarith
  have hM : 2 ≤ M := (nat_le_floor_iff_real W hW0 2).2 hW
  have h2 : 2 ∈ P := (mem_primesLE W hW0 2).2 ⟨by norm_num, hW⟩
  have hS : ∀ q ∈ S, 3 ≤ q ∧ q ≤ M := by
    intro q hq
    have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
    have hprime : Nat.Prime q := ((mem_primesLE W hW0 q).1 hqP).1
    have hlow : 2 ≤ q := hprime.two_le
    have hhigh : q ≤ M := by
      have hmem : q < ⌊W⌋₊ + 1 ∧ Nat.Prime q := by
        simpa only [P, primesLE, Finset.mem_filter, Finset.mem_range] using hqP
      dsimp [M]
      omega
    exact ⟨by omega, hhigh⟩
  have hTsub : T ⊆ Finset.Icc 2 M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
    have hq' := hS q hq
    simp only [Finset.mem_Icc]
    omega
  have hprod_all :
      (∏ n ∈ Finset.Icc 2 M, elementaryFactor n) ≤ ∏ n ∈ T, elementaryFactor n := by
    apply product_antitone_of_unit_interval T (Finset.Icc 2 M) elementaryFactor hTsub
    · intro n hn
      exact (elementaryFactor_bounds n (Finset.mem_Icc.mp hn).1).1
    · intro n hn
      exact (elementaryFactor_bounds n (Finset.mem_Icc.mp hn).1).2
  have himage : (∏ n ∈ T, elementaryFactor n) =
      ∏ q ∈ S, elementaryFactor (q - 1) := by
    dsimp [T]
    apply Finset.prod_image
    intro q hq r hr heq
    change q - 1 = r - 1 at heq
    have hq' := (hS q hq).1
    have hr' := (hS r hr).1
    omega
  have hprod_factors :
      (∏ q ∈ S, elementaryFactor (q - 1)) ≤ ∏ q ∈ S, A q := by
    apply Finset.prod_le_prod
    · intro q hq
      exact (elementaryFactor_bounds (q - 1) (by have := hS q hq; omega)).1
    · intro q hq
      exact normalized_factor_lower g q (hS q hq).1
        (hg q (Finset.mem_erase.mp hq).2 (hS q hq).1)
  have hA2 : A 2 = 2 := by norm_num [A, hg2]
  have hsplit : (∏ q ∈ P, A q) = 2 * ∏ q ∈ S, A q := by
    calc
      (∏ q ∈ P, A q) = ∏ q ∈ insert 2 (P.erase 2), A q := by
        rw [Finset.insert_erase h2]
      _ = A 2 * ∏ q ∈ P.erase 2, A q := Finset.prod_insert (by simp)
      _ = 2 * ∏ q ∈ S, A q := by rw [hA2]
  have hcombined : cW W * FundLemma.V g (cutoff W) =
      2 * ∏ q ∈ S, A q := by
    unfold cW FundLemma.V
    rw [primesLT_cutoff_eq, ← Finset.prod_mul_distrib]
    exact hsplit
  have hhalf : (1 / 2 : ℝ) < ∏ n ∈ Finset.Icc 2 M, elementaryFactor n := by
    exact L1_gt_half M hM
  have hchain : (∏ n ∈ Finset.Icc 2 M, elementaryFactor n) ≤ ∏ q ∈ S, A q := by
    exact hprod_all.trans (himage.le.trans hprod_factors)
  rw [hcombined]
  nlinarith
theorem L2_cW_mul_V_ge_one (W : ℝ) (hW : 2 ≤ W) (h : ℕ) (ν : ℤ) :
    1 ≤ cW W * FundLemma.V (sieveG h ν) (cutoff W) := by
  apply cW_mul_V_ge_one W hW (sieveG h ν) (by simp [sieveG])
  intro q _hq hq3
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  unfold sieveG
  split_ifs
  · exact div_nonneg (by norm_num) (by linarith)
  · exact le_refl _
theorem cW_eq_Lw_one (W : ℝ) : cW W = Moduli.Lw W 1 := by
  have hset : primesLE W = (Finset.Icc 1 ⌊W⌋₊).filter Nat.Prime := by
    ext p
    simp only [primesLE, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hle, hp⟩
      exact ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨by omega, hp⟩
  simp only [cW, hset, Moduli.Lw, Nat.primeFactors_one,
    Finset.notMem_empty, false_implies, implies_true, ite_true, mul_one]
theorem Lw_one_mul_V_ge_one (W : ℝ) (hW : 2 ≤ W)
    (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q ∈ FundLemma.primesLT (cutoff W),
      3 ≤ q → g q ≤ 1 / ((q : ℝ) - 1)) :
    1 ≤ Moduli.Lw W 1 * FundLemma.V g (cutoff W) := by
  rw [← cW_eq_Lw_one]
  apply cW_mul_V_ge_one W hW g hg2
  simpa only [primesLT_cutoff_eq] using hg
noncomputable def properPrimePowers (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter
    (fun n => ∃ p j : ℕ, Nat.Prime p ∧ 2 ≤ j ∧ n = p ^ j)
def powerBox (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))
lemma nat_power_mono_base (a b j : ℕ) (hab : a ≤ b) : a ^ j ≤ b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab
lemma nat_power_mono_exponent (p a b : ℕ) (hp : 1 ≤ p) (hab : a ≤ b) :
    p ^ a ≤ p ^ b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
      calc
        p ^ a ≤ p ^ b := ih
        _ ≤ p ^ (b + 1) := by
          simpa only [mul_one, pow_succ] using Nat.mul_le_mul_left (p ^ b) hp
lemma prime_power_in_box (N p j : ℕ) (hp : Nat.Prime p)
    (hj : 2 ≤ j) (hpow : p ^ j ≤ N) :
    (p,j) ∈ powerBox N := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have hsq : p * p ≤ N := by
    have hmono : p ^ 2 ≤ p ^ j := nat_power_mono_exponent p 2 j hp1 hj
    simpa only [pow_two] using hmono.trans hpow
  have hbase : p ≤ Nat.sqrt N := by
    exact Nat.le_sqrt.mpr hsq
  have htwo : 2 ^ j ≤ N := by
    exact (nat_power_mono_base 2 p j hp2).trans hpow
  have hexp : j ≤ Nat.log 2 N := by
    exact Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) htwo
  simp only [powerBox, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hp1,hbase⟩,⟨hj,hexp⟩⟩
theorem L3_integer (N : ℕ) :
    (properPrimePowers N).card ≤ Nat.sqrt N * (Nat.log 2 N - 1) := by
  classical
  have hsub : properPrimePowers N ⊆
      (powerBox N).image (fun a : ℕ × ℕ => a.1 ^ a.2) := by
    intro n hn
    have hn' : n ∈ Finset.Icc 1 N ∧
        ∃ p j : ℕ, Nat.Prime p ∧ 2 ≤ j ∧ n = p ^ j := by
      simpa only [properPrimePowers, Finset.mem_filter] using hn
    rcases hn'.2 with ⟨p,j,hp,hj,heq⟩
    have hpow : p ^ j ≤ N := by
      rw [← heq]
      exact (Finset.mem_Icc.mp hn'.1).2
    exact Finset.mem_image.mpr ⟨(p,j), prime_power_in_box N p j hp hj hpow, heq.symm⟩
  have hcard1 : (Finset.Icc 1 (Nat.sqrt N)).card = Nat.sqrt N := by
    rw [Nat.card_Icc]
    omega
  have hcard2 : (Finset.Icc 2 (Nat.log 2 N)).card = Nat.log 2 N - 1 := by
    rw [Nat.card_Icc]
    omega
  calc
    (properPrimePowers N).card ≤
        ((powerBox N).image (fun a : ℕ × ℕ => a.1 ^ a.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (powerBox N).card := Finset.card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N - 1) := by
      simp only [powerBox, Finset.card_product, hcard1, hcard2]
lemma nat_sqrt_cast_le_real_sqrt (N : ℕ) :
    (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N :=
    Nat.le_sqrt.mp (le_refl (Nat.sqrt N))
  have hsqR : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hsq
  have hreal : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg N)
  have hs0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  nlinarith
lemma nat_log_two_cast_le (N : ℕ) (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hN0 : N ≠ 0 := by omega
  have hpowNat : 2 ^ (Nat.log 2 N) ≤ N := by
    exact Nat.pow_log_le_self 2 hN0
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpowNat
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (Nat.log 2 N)) hpow
  rw [Real.log_pow] at hlog
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hl2).2
  simpa only [mul_comm] using hlog
theorem L3_real (N : ℕ) (hN : 2 ≤ N) :
    ((properPrimePowers N).card : ℝ) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) / Real.log 2 := by
  have hNat : (properPrimePowers N).card ≤ Nat.sqrt N * Nat.log 2 N :=
    (L3_integer N).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hcast : ((properPrimePowers N).card : ℝ) ≤
      (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hNat
  calc
    ((properPrimePowers N).card : ℝ) ≤
        (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := hcast
    _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) :=
      mul_le_mul (nat_sqrt_cast_le_real_sqrt N) (nat_log_two_cast_le N hN)
        (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (N : ℝ) * Real.log (N : ℝ) / Real.log 2 := by ring
end
end ModuliAux
end
noncomputable section
namespace ModuliAux
local instance (p : Prop) : Decidable p := Classical.propDecidable p
open Finset
noncomputable def oddInterval (w z : ℝ) : Finset ℕ :=
  (FundLemma.primesLT z).filter (fun q => w ≤ (q : ℝ) ∧ 3 ≤ q)
noncomputable def dimensionK (C : ℝ) : ℝ :=
  Real.exp (C / Real.log 2 + (4 : ℝ) / 3)
lemma log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)
lemma mem_primesLT_iff (z : ℝ) (q : ℕ) :
    q ∈ FundLemma.primesLT z ↔ q.Prime ∧ (q : ℝ) < z := by
  simp only [FundLemma.primesLT, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hq, hp⟩
    exact ⟨hp, (Nat.lt_ceil).mp hq⟩
  · rintro ⟨hp, hq⟩
    exact ⟨(Nat.lt_ceil).mpr hq, hp⟩
lemma mem_band_iff (c a : ℝ) (q : ℕ) :
    q ∈ Moduli.band c a ↔
      q.Prime ∧ Real.exp a < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (c * a) := by
  simp only [Moduli.band, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [Nat.le_floor_iff (le_of_lt (Real.exp_pos (c * a)))]
  tauto
lemma mem_oddInterval_iff (w z : ℝ) (q : ℕ) :
    q ∈ oddInterval w z ↔
      q.Prime ∧ 3 ≤ q ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z := by
  simp only [oddInterval, Finset.mem_filter, mem_primesLT_iff]
  tauto
lemma primesLT_mono {w z : ℝ} (hwz : w ≤ z) :
    FundLemma.primesLT w ⊆ FundLemma.primesLT z := by
  intro q hq
  rcases (mem_primesLT_iff w q).mp hq with ⟨hp, hqw⟩
  exact (mem_primesLT_iff z q).mpr ⟨hp, lt_of_lt_of_le hqw hwz⟩
lemma prime_factor_pos (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {q : ℕ} (hp : q.Prime) : 0 < 1 - g q := by
  by_cases hq : q = 2
  · subst q
    simp [hg2]
  · have hq3 : 3 ≤ q := by
      have hq2 : 2 ≤ q := hp.two_le
      omega
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hi : (1 : ℝ) / ((q : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hupper := (hg q hp hq3)
    linarith
lemma V_pos (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1)) (t : ℝ) :
    0 < FundLemma.V g t := by
  unfold FundLemma.V
  apply Finset.prod_pos
  intro q hq
  exact prime_factor_pos g hg2 hg ((mem_primesLT_iff t q).mp hq).1
lemma neg_log_factor_le (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {q : ℕ} (hp : q.Prime) (hq3 : 3 ≤ q) :
    -Real.log (1 - g q) ≤ 1 / ((q : ℝ) - 2) := by
  have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hq2 : 0 < (q : ℝ) - 2 := by linarith
  have hx : 0 < 1 - g q := prime_factor_pos g hg2 hg hp
  have hprod : g q * ((q : ℝ) - 1) ≤ 1 :=
    (le_div_iff₀ hq1).mp (hg q hp hq3)
  have hinv : (1 : ℝ) / (1 - g q) ≤
      ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    apply (div_le_div_iff₀ hx hq2).mpr
    nlinarith
  have hlog : -Real.log (1 - g q) ≤ (1 : ℝ) / (1 - g q) - 1 := by
    simpa only [one_div, Real.log_inv] using
      (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hx))
  calc
    -Real.log (1 - g q) ≤ (1 : ℝ) / (1 - g q) - 1 := hlog
    _ ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2) - 1 := sub_le_sub_right hinv 1
    _ = 1 / ((q : ℝ) - 2) := by
      field_simp [ne_of_gt hq2]
      <;> ring
lemma log_ratio_identity (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w < z) :
    Real.log (FundLemma.V g w / FundLemma.V g z) =
      ∑ q ∈ oddInterval w z, -Real.log (1 - g q) := by
  have hpw : ∀ q ∈ FundLemma.primesLT w, 1 - g q ≠ 0 := by
    intro q hq
    exact ne_of_gt (prime_factor_pos g hg2 hg ((mem_primesLT_iff w q).mp hq).1)
  have hpz : ∀ q ∈ FundLemma.primesLT z, 1 - g q ≠ 0 := by
    intro q hq
    exact ne_of_gt (prime_factor_pos g hg2 hg ((mem_primesLT_iff z q).mp hq).1)
  have hsub := primesLT_mono (le_of_lt hwz)
  have hsum := Finset.sum_sdiff (f := fun q => Real.log (1 - g q)) hsub
  have hfilter : oddInterval w z =
      (FundLemma.primesLT z \ FundLemma.primesLT w).filter (fun q => 3 ≤ q) := by
    ext q
    simp only [oddInterval, Finset.mem_filter, Finset.mem_sdiff, mem_primesLT_iff]
    constructor
    · rintro ⟨⟨hp, hqz⟩, hqw, hq3⟩
      exact ⟨⟨⟨hp, hqz⟩, by rintro ⟨_, hlt⟩; linarith⟩, hq3⟩
    · rintro ⟨⟨⟨hp, hqz⟩, hn⟩, hq3⟩
      exact ⟨⟨hp, hqz⟩, by by_contra h; exact hn ⟨hp, lt_of_not_ge h⟩, hq3⟩
  have heq : (∑ q ∈ oddInterval w z, Real.log (1 - g q)) =
      ∑ q ∈ FundLemma.primesLT z \ FundLemma.primesLT w, Real.log (1 - g q) := by
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hq3 : 3 ≤ q
    · simp [hq3]
    · have hp := ((mem_primesLT_iff z q).mp (Finset.mem_sdiff.mp hq).1).1
      have hq2 : q = 2 := by have := hp.two_le; omega
      simp [hq3, hq2, hg2]
  rw [Real.log_div (ne_of_gt (V_pos g hg2 hg w)) (ne_of_gt (V_pos g hg2 hg z))]
  unfold FundLemma.V
  rw [Real.log_prod hpw, Real.log_prod hpz, Finset.sum_neg_distrib, heq]
  linarith
lemma odd_correction_sum_range (N : ℕ) :
    (∑ j ∈ Finset.range N,
      ((1 : ℝ) / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 3))) =
      1 - 1 / (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf
lemma correction_sum_Icc (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ Finset.Icc 3 N, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) =
      3 / 2 - 1 / ((N : ℝ) - 1) - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hset : Finset.Icc 3 (N + 1) = insert (N + 1) (Finset.Icc 3 N) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), ih]
    push_cast
    have heq : (N : ℝ) + 1 - 2 = (N : ℝ) - 1 := by ring
    have heq2 : (N : ℝ) + 1 - 1 = (N : ℝ) := by ring
    rw [heq, heq2]
    ring
lemma correction_sum_le_three_halves (s : Finset ℕ)
    (hs : ∀ q ∈ s, 3 ≤ q) :
    (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) ≤ 3 / 2 := by
  let N := max 2 (s.sup id)
  have hN : 2 ≤ N := le_max_left _ _
  have hsub : s ⊆ Finset.Icc 3 N := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨hs q hq,
      (Finset.le_sup (f := id) hq).trans (le_max_right _ _)⟩
  have hsum : (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) ≤
      ∑ q ∈ Finset.Icc 3 N, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    have hqr : (3 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [correction_sum_Icc N hN] at hsum
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 ≤ (1 : ℝ) / ((N : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have h2 : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  linarith
lemma prime_correction_sum_le_one (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) :
    (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) ≤ 1 := by
  let f : ℕ → ℕ := fun q => q / 2 - 1
  let T : ℕ → ℝ := fun j => 1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 3)
  have hrep : ∀ q ∈ s, q = 2 * f q + 3 := by
    intro q hq
    have hp := (hs q hq).1
    have hq3 := (hs q hq).2
    have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    dsimp [f]
    omega
  have hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := by
    intro a ha b hb hab
    rw [hrep a ha, hrep b hb, hab]
  have hsub : s.image f ⊆ Finset.range (s.sup id + 1) := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    have hqmax : q ≤ s.sup id := Finset.le_sup (f := id) hq
    have hqrep := hrep q hq
    simp only [Finset.mem_range]
    omega
  have hsum : (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) =
      ∑ j ∈ s.image f, T j := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro q hq
    have hqr : (q : ℝ) = 2 * (f q : ℝ) + 3 := by exact_mod_cast hrep q hq
    rw [hqr]
    dsimp [T]
    congr 2 <;> ring
  rw [hsum]
  calc
    (∑ j ∈ s.image f, T j) ≤ ∑ j ∈ Finset.range (s.sup id + 1), T j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      dsimp [T]
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 1 - 1 / (2 * ((s.sup id + 1 : ℕ) : ℝ) + 1) :=
      odd_correction_sum_range _
    _ ≤ 1 := sub_le_self _ (by positivity)
lemma endpoint_reciprocal_sum_le_third (s : Finset ℕ) (w : ℝ)
    (hs : ∀ q ∈ s, (q : ℝ) = w ∧ 3 ≤ q) :
    (∑ q ∈ s, (1 : ℝ) / q) ≤ 1 / 3 := by
  by_cases hne : s.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have heq : s = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        have heqreal : (q : ℝ) = (p : ℝ) := (hs q hq).1.trans (hs p hp).1.symm
        exact_mod_cast heqreal
      · rintro rfl
        exact hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).2
    rw [heq, Finset.sum_singleton]
    exact one_div_le_one_div_of_le (by norm_num) hp3
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]
lemma interval_reciprocal_sum_le (C : ℝ) (hC : 0 ≤ C)
    (hBand : ∀ c : ℝ, 1 ≤ c → ∀ a : ℝ, Real.log 2 ≤ a →
      |Moduli.Vsum c a - Real.log c| ≤ C / a)
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w < z) :
    (∑ q ∈ oddInterval w z, (1 : ℝ) / q) ≤
      Real.log (Real.log z / Real.log w) + C / Real.log 2 + 1 / 3 := by
  have hwpos : 0 < w := by linarith
  have hzpos : 0 < z := by linarith
  have hwlog2 : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hwlog : 0 < Real.log w := lt_of_lt_of_le log_two_pos hwlog2
  have hwzlog : Real.log w < Real.log z := Real.log_lt_log hwpos hwz
  let c : ℝ := Real.log z / Real.log w
  have hc : 1 ≤ c := by
    dsimp [c]
    apply (le_div_iff₀ hwlog).mpr
    linarith
  have hexpw : Real.exp (Real.log w) = w := Real.exp_log hwpos
  have hexpz : Real.exp (c * Real.log w) = z := by
    dsimp [c]
    rw [div_mul_cancel₀ _ (ne_of_gt hwlog), Real.exp_log hzpos]
  let s := oddInterval w z
  let t : Finset ℕ := s.filter (fun q : ℕ => w < (q : ℝ))
  let e : Finset ℕ := s.filter (fun q : ℕ => ¬ w < (q : ℝ))
  have htB : t ⊆ Moduli.band c (Real.log w) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqs, hwq⟩
    rcases (mem_oddInterval_iff w z q).mp hqs with ⟨hp, hq3, hqlo, hqhi⟩
    apply (mem_band_iff c (Real.log w) q).mpr
    exact ⟨hp, by simpa only [hexpw] using hwq,
      by simpa only [hexpz] using le_of_lt hqhi⟩
  have htSum : (∑ q ∈ t, (1 : ℝ) / q) ≤ Moduli.Vsum c (Real.log w) := by
    unfold Moduli.Vsum
    apply Finset.sum_le_sum_of_subset_of_nonneg htB
    intro q hq hqt
    positivity
  have heSum : (∑ q ∈ e, (1 : ℝ) / q) ≤ 1 / 3 := by
    apply endpoint_reciprocal_sum_le_third e w
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqs, hnot⟩
    rcases (mem_oddInterval_iff w z q).mp hqs with ⟨hp, hq3, hqlo, hqhi⟩
    exact ⟨le_antisymm (le_of_not_gt hnot) hqlo, hq3⟩
  have hsplit : (∑ q ∈ t, (1 : ℝ) / q) + (∑ q ∈ e, (1 : ℝ) / q) =
      ∑ q ∈ s, (1 : ℝ) / q := by
    dsimp [t, e]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hqlo : w < (q : ℝ) <;> simp [hqlo]
  have hBandUp : Moduli.Vsum c (Real.log w) - Real.log c ≤ C / Real.log w :=
    (abs_le.mp (hBand c hc (Real.log w) hwlog2)).2
  have hCdiv : C / Real.log w ≤ C / Real.log 2 := by
    apply (div_le_div_iff₀ hwlog log_two_pos).mpr
    exact mul_le_mul_of_nonneg_left hwlog2 hC
  change (∑ q ∈ s, (1 : ℝ) / q) ≤ Real.log c + C / Real.log 2 + 1 / 3
  linarith
lemma log_ratio_le (C : ℝ) (hC : 0 ≤ C)
    (hBand : ∀ c : ℝ, 1 ≤ c → ∀ a : ℝ, Real.log 2 ≤ a →
      |Moduli.Vsum c a - Real.log c| ≤ C / a)
    (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w < z) :
    Real.log (FundLemma.V g w / FundLemma.V g z) ≤
      Real.log (Real.log z / Real.log w) +
        (C / Real.log 2 + (4 : ℝ) / 3) := by
  let s := oddInterval w z
  have hpoint : (∑ q ∈ s, -Real.log (1 - g q)) ≤
      ∑ q ∈ s, ((1 : ℝ) / q + (1 / ((q : ℝ) - 2) - 1 / q)) := by
    apply Finset.sum_le_sum
    intro q hq
    rcases (mem_oddInterval_iff w z q).mp hq with ⟨hp, hq3, hlo, hhi⟩
    have hb := neg_log_factor_le g hg2 hg hp hq3
    linarith only [hb]
  have hcorrection := prime_correction_sum_le_one s (by
    intro q hq
    rcases (mem_oddInterval_iff w z q).mp hq with ⟨hp, hq3, hlo, hhi⟩
    exact ⟨hp, hq3⟩)
  have hband := interval_reciprocal_sum_le C hC hBand hw hwz
  rw [Finset.sum_add_distrib] at hpoint
  rw [log_ratio_identity g hg2 hg hw hwz]
  dsimp [s] at hpoint hcorrection
  linarith
lemma dimensionK_ge_one {C : ℝ} (hC : 0 ≤ C) : 1 ≤ dimensionK C := by
  have hnonneg : 0 ≤ C / Real.log 2 + (4 : ℝ) / 3 := by
    have hlog := log_two_pos
    positivity
  have hexp := Real.exp_le_exp.mpr hnonneg
  simpa only [Real.exp_zero, dimensionK] using hexp
theorem dimension_with_constant (C : ℝ) (hC : 0 ≤ C)
    (hBand : ∀ c : ℝ, 1 ≤ c → ∀ a : ℝ, Real.log 2 ≤ a →
      |Moduli.Vsum c a - Real.log c| ≤ C / a) :
    1 ≤ dimensionK C ∧
      ∀ g : ℕ → ℝ, g 2 = 0 →
        (∀ q, q.Prime → 3 ≤ q →
          g q ≤ 1 / ((q : ℝ) - 1)) →
        ∀ z : ℝ, 2 ≤ z → FundLemma.Dim g 1 (dimensionK C) z := by
  refine ⟨dimensionK_ge_one hC, ?_⟩
  intro g hg2 hg z hz w hw hwz
  have hwpos : 0 < w := by linarith
  have hzpos : 0 < z := by linarith
  have hwlog : 0 < Real.log w :=
    lt_of_lt_of_le log_two_pos (Real.log_le_log (by norm_num) hw)
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hcpos : 0 < Real.log z / Real.log w := div_pos hzlog hwlog
  have hvw : 0 < FundLemma.V g w := V_pos g hg2 hg w
  have hvz : 0 < FundLemma.V g z := V_pos g hg2 hg z
  have hquotpos : 0 < FundLemma.V g w / FundLemma.V g z := div_pos hvw hvz
  have hlog := log_ratio_le C hC hBand g hg2 hg hw hwz
  have hratio : FundLemma.V g w / FundLemma.V g z ≤
      dimensionK C * (Real.log z / Real.log w) := by
    calc
      FundLemma.V g w / FundLemma.V g z =
          Real.exp (Real.log (FundLemma.V g w / FundLemma.V g z)) :=
        (Real.exp_log hquotpos).symm
      _ ≤ Real.exp (Real.log (Real.log z / Real.log w) +
          (C / Real.log 2 + (4 : ℝ) / 3)) := Real.exp_le_exp.mpr hlog
      _ = dimensionK C * (Real.log z / Real.log w) := by
        rw [Real.exp_add, Real.exp_log hcpos]
        unfold dimensionK
        ring
  have hfinal := (div_le_iff₀ hvz).mp hratio
  simpa only [Real.rpow_one] using hfinal
theorem bandEst_implies_dim :
    Moduli.BandEst → ∃ K : ℝ, 1 ≤ K ∧
      ∀ g : ℕ → ℝ, g 2 = 0 →
        (∀ q, q.Prime → 3 ≤ q →
          g q ≤ 1 / ((q : ℝ) - 1)) →
        ∀ z : ℝ, 2 ≤ z → FundLemma.Dim g 1 K z := by
  rintro ⟨C, hC, hBand⟩
  exact ⟨dimensionK C, dimension_with_constant C hC hBand⟩
def prunedDensity (P : ℕ → Prop) (q : ℕ) : ℝ :=
  if q = 2 ∨ P q then 0 else 1 / ((q : ℝ) - 1)
lemma prunedDensity_two (P : ℕ → Prop) : prunedDensity P 2 = 0 := by
  simp [prunedDensity]
lemma prunedDensity_le (P : ℕ → Prop) {q : ℕ} (hq : 3 ≤ q) :
    prunedDensity P q ≤ 1 / ((q : ℝ) - 1) := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold prunedDensity
  split_ifs
  · exact div_nonneg (by norm_num) (by linarith)
  · exact le_refl _
lemma prunedDensity_admissible (P : ℕ → Prop) {q : ℕ} (hp : q.Prime) :
    0 ≤ prunedDensity P q ∧ prunedDensity P q < 1 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  by_cases hq : q = 2
  · subst q
    simp [prunedDensity]
  · have hq3 : 3 ≤ q := by have := hp.two_le; omega
    have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    constructor
    · unfold prunedDensity
      split_ifs
      · exact le_refl _
      · exact div_nonneg (by norm_num) (by linarith)
    · exact lt_of_le_of_lt (prunedDensity_le P hq3)
        ((div_lt_one (by linarith : 0 < (q : ℝ) - 1)).mpr (by linarith))
theorem bandEst_implies_pruned_densities (hBand : Moduli.BandEst) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : ℕ → Prop) (z : ℝ), 2 ≤ z →
      FundLemma.Dim (prunedDensity P) 1 K z := by
  obtain ⟨K, hK, hdim⟩ := bandEst_implies_dim hBand
  refine ⟨K, hK, ?_⟩
  intro P z hz
  exact hdim (prunedDensity P) (prunedDensity_two P)
    (fun _ _ hq => prunedDensity_le P hq) z hz
end ModuliAux
end
section
namespace ModuliAuxSieve
open Finset
theorem exists_residue (a h d : ℕ) (ν : ℤ) (hd : 0 < d)
    (hc : Nat.Coprime d (a * h)) (hν : Int.gcd (d : ℤ) ν = 1) :
    ∃ r : ℕ, r < d ∧ Nat.Coprime r d ∧ ∀ p : ℕ,
      (d : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν ↔ p % d = r % d := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime (a * h) hc.symm
  let v : (ZMod d)ˣ := ZMod.unitOfIsCoprime ν
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hν))
  let t : (ZMod d)ˣ := u⁻¹ * v
  refine ⟨(t : ZMod d).val, ZMod.val_lt _, ZMod.val_coe_unit_coprime t, ?_⟩
  intro p
  have htv : (u : ZMod d) * (t : ZMod d) = (v : ZMod d) := by
    dsimp [t]
    simp [← mul_assoc]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, sub_eq_zero]
  rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  change (a : ZMod d) * p * h = (ν : ZMod d) ↔ (p : ZMod d) = (t : ZMod d)
  have hu : (u : ZMod d) = (a : ZMod d) * h := by simp [u]
  have hv : (v : ZMod d) = (ν : ZMod d) := by simp [v]
  rw [← hv, ← htv]
  constructor
  · intro he
    apply u.isUnit.mul_left_cancel
    simpa [hu, mul_assoc, mul_comm, mul_left_comm] using he
  · intro he
    simp [he, hu, mul_assoc, mul_comm, mul_left_comm]
theorem not_dvd_shift_of_dvd_h (a h p q : ℕ) (ν : ℤ)
    (hcop : Nat.Coprime h ν.natAbs) (hqh : q ∣ h) (hq : q ≠ 1) :
    ¬ (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν := by
  intro he
  have ht : (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hqh _)
  have hn : (q : ℤ) ∣ ν := by
    have := dvd_sub ht he
    simpa only [sub_sub_cancel] using this
  have hqone : q ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hqh (Int.natCast_dvd.mp hn)
  exact hq (Nat.dvd_one.mp hqone)
theorem not_dvd_shift_of_dvd_nu (a h p q : ℕ) (ν : ℤ) (hq : q.Prime)
    (hqn : (q : ℤ) ∣ ν) (hqh : ¬ q ∣ h) (hqp : ¬ q ∣ a * p) :
    ¬ (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν := by
  intro he
  have ht : (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) := by
    have := dvd_add he hqn
    simpa only [sub_add_cancel] using this
  exact (hq.dvd_mul.mp (Int.natCast_dvd_natCast.mp ht)).elim hqp hqh
theorem shifted_toNat_injOn (P : Finset ℕ) (a h : ℕ) (ν : ℤ)
    (hah : 0 < a * h)
    (hpos : ∀ p ∈ P, 0 ≤ ((a * p * h : ℕ) : ℤ) - ν) :
    Set.InjOn (fun p : ℕ => (((a * p * h : ℕ) : ℤ) - ν).toNat) (↑P : Set ℕ) := by
  intro p hp q hq he
  have hz := congrArg (fun n : ℕ => (n : ℤ)) he
  rw [Int.toNat_of_nonneg (hpos p hp), Int.toNat_of_nonneg (hpos q hq)] at hz
  have heq : ((a * p * h : ℕ) : ℤ) = ((a * q * h : ℕ) : ℤ) := by omega
  have hn : a * p * h = a * q * h := by exact_mod_cast heq
  apply Nat.eq_of_mul_eq_mul_left hah
  simpa [mul_assoc, mul_comm, mul_left_comm] using hn
theorem dvd_toNat_iff (d : ℕ) (m : ℤ) (hm : 0 ≤ m) :
    d ∣ m.toNat ↔ (d : ℤ) ∣ m := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hm]
theorem Ad_image_fiber (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (d : ℕ) :
    FundLemma.Ad (P.image f) (fun n => ∑ p ∈ P, if f p = n then w p else 0) d =
      ∑ p ∈ P.filter (fun p => d ∣ f p), w p := by
  classical
  unfold FundLemma.Ad
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · exact fun hp => ⟨hp.1, Finset.mem_image_of_mem f hp.1, hp.2⟩
  · intros; rfl
theorem S_image_fiber (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (z : ℝ) :
    FundLemma.S (P.image f) (fun n => ∑ p ∈ P, if f p = n then w p else 0) z =
      ∑ p ∈ P.filter (fun p => ∀ q ∈ FundLemma.primesLT z, ¬ q ∣ f p), w p := by
  classical
  unfold FundLemma.S
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · exact fun hp => ⟨hp.1, Finset.mem_image_of_mem f hp.1, hp.2⟩
  · intros; rfl
theorem Ad_one_image_fiber (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    FundLemma.Ad (P.image f) (fun n => ∑ p ∈ P, if f p = n then w p else 0) 1 =
      ∑ p ∈ P, w p := by
  rw [Ad_image_fiber]
  simp
theorem fiberWeight_nonneg (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (n : ℕ) :
    0 ≤ ∑ p ∈ P, if f p = n then w p else 0 := by
  classical
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact hw p hp
  · exact le_rfl
theorem fiberWeight_eq_of_injOn (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (hf : Set.InjOn f (↑P : Set ℕ)) (p : ℕ) (hp : p ∈ P) :
    (∑ q ∈ P, if f q = f p then w q else 0) = w p := by
  classical
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    simp only [if_neg (fun he => hqp (hf hq hp he))]
  · exact fun hn => (hn hp).elim
theorem Ad_shift_eq_residue_sum (P : Finset ℕ) (a h d r : ℕ) (ν : ℤ)
    (hpos : ∀ p ∈ P, 0 ≤ ((a * p * h : ℕ) : ℤ) - ν)
    (hr : ∀ p : ℕ, (d : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν ↔ p % d = r % d) :
    FundLemma.Ad
      (P.image fun p => (((a * p * h : ℕ) : ℤ) - ν).toNat)
      (fun n => ∑ p ∈ P,
        if (((a * p * h : ℕ) : ℤ) - ν).toNat = n then Real.log (p : ℝ) else 0) d =
      ∑ p ∈ P.filter (fun p => p % d = r % d), Real.log (p : ℝ) := by
  rw [Ad_image_fiber]
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro p hp
    exact (dvd_toNat_iff d _ (hpos p hp)).trans (hr p)
  · intros; rfl
noncomputable def intervalPrimes (y1 y2 : ℝ) : Finset ℕ :=
  (Icc 1 ⌊y2⌋₊).filter (fun p : ℕ => p.Prime ∧ y1 < (p : ℝ))
theorem mem_intervalPrimes (y1 y2 : ℝ) (hy2 : 0 ≤ y2) (p : ℕ) :
    p ∈ intervalPrimes y1 y2 ↔ p.Prime ∧ y1 < (p : ℝ) ∧ (p : ℝ) ≤ y2 := by
  simp only [intervalPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hy2]
  constructor
  · exact fun hp => ⟨hp.2.1, hp.2.2, hp.1.2⟩
  · exact fun hp => ⟨⟨hp.1.one_le, hp.2.2⟩, hp.1, hp.2.1⟩
theorem interval_log_nonneg (y1 y2 : ℝ) (p : ℕ) (hp : p ∈ intervalPrimes y1 y2) :
    0 ≤ Real.log (p : ℝ) := by
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact Real.log_nonneg (by exact_mod_cast hprime.one_le)
theorem interval_sum_sub (P : ℕ → Prop) [DecidablePred P]
    (w : ℕ → ℝ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    (∑ p ∈ (Icc 1 ⌊y2⌋₊).filter (fun p => P p ∧ y1 < (p : ℝ)), w p) =
      (∑ p ∈ (Icc 1 ⌊y2⌋₊).filter P, w p) -
        ∑ p ∈ (Icc 1 ⌊y1⌋₊).filter P, w p := by
  have hsub : (Icc 1 ⌊y1⌋₊).filter P ⊆ (Icc 1 ⌊y2⌋₊).filter P := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hy12)⟩, hp.2⟩
  have heq : (Icc 1 ⌊y2⌋₊).filter (fun p => P p ∧ y1 < (p : ℝ)) =
      (Icc 1 ⌊y2⌋₊).filter P \ (Icc 1 ⌊y1⌋₊).filter P := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc,
      Nat.le_floor_iff hy1, Nat.le_floor_iff (hy1.trans hy12)]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hP, hlo⟩
      exact ⟨⟨⟨hp1, hp2⟩, hP⟩, fun hh => (not_le_of_gt hlo) hh.1.2⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, hP⟩, hn⟩
      exact ⟨⟨hp1, hp2⟩, hP, lt_of_not_ge (fun hh => hn ⟨⟨hp1, hh⟩, hP⟩)⟩
  rw [heq]
  exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hsub)
theorem thetaAP_sub (d r : ℕ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    (∑ p ∈ (intervalPrimes y1 y2).filter (fun p => p % d = r % d),
      Real.log (p : ℝ)) = Moduli.thetaAP d r y2 - Moduli.thetaAP d r y1 := by
  unfold intervalPrimes Moduli.thetaAP
  rw [Finset.filter_filter]
  simpa only [and_assoc, and_left_comm, and_comm] using
    interval_sum_sub (fun p : ℕ => p.Prime ∧ p % d = r % d)
      (fun p : ℕ => Real.log (p : ℝ)) y1 y2 hy1 hy12
theorem thetaCop_sub (d : ℕ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    (∑ p ∈ (intervalPrimes y1 y2).filter (fun p => ¬ p ∣ d),
      Real.log (p : ℝ)) = Moduli.thetaCop d y2 - Moduli.thetaCop d y1 := by
  unfold intervalPrimes Moduli.thetaCop
  rw [Finset.filter_filter]
  simpa only [and_assoc, and_left_comm, and_comm] using
    interval_sum_sub (fun p : ℕ => p.Prime ∧ ¬ p ∣ d)
      (fun p : ℕ => Real.log (p : ℝ)) y1 y2 hy1 hy12
theorem APIn_two_ended (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d →
      ∀ y1 y2 w : ℝ, 2 ≤ y1 → y1 ≤ y2 → 0 < w →
        w ≤ Real.log y1 → w ≤ Real.log y2 →
        |(∑ p ∈ (intervalPrimes y1 y2).filter (fun p => p % d = r % d),
            Real.log (p : ℝ)) -
          (Moduli.thetaCop d y2 - Moduli.thetaCop d y1) / (d.totient : ℝ)| ≤
          2 * C * (d : ℝ) * y2 * w ^ (-A) := by
  obtain ⟨C0, hC0⟩ := hAP A hA
  refine ⟨|C0|, abs_nonneg _, ?_⟩
  intro d r hd hr y1 y2 w hy1 hy12 hw hw1 hw2
  have hy2 : 2 ≤ y2 := hy1.trans hy12
  have hendpoint : ∀ y : ℝ, 2 ≤ y → y ≤ y2 → w ≤ Real.log y →
      |Moduli.thetaAP d r y - Moduli.thetaCop d y / (d.totient : ℝ)| ≤
        |C0| * (d : ℝ) * y2 * w ^ (-A) := by
    intro y hy hyy hwy
    have hy0 : 0 ≤ y := by linarith
    have hly : 0 ≤ Real.log y := (Real.log_pos (by linarith)).le
    have hpow : Real.log y ^ (-A) ≤ w ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hw hwy (by linarith)
    calc
      _ ≤ C0 * (d : ℝ) * y * Real.log y ^ (-A) := hC0 d r hd hr y hy
      _ ≤ |C0| * (d : ℝ) * y * Real.log y ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hly _)
        apply mul_le_mul_of_nonneg_right _ hy0
        exact mul_le_mul_of_nonneg_right (le_abs_self C0) (Nat.cast_nonneg d)
      _ ≤ |C0| * (d : ℝ) * y2 * w ^ (-A) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hyy (by positivity)
        · exact hpow
        · exact Real.rpow_nonneg hly _
        · positivity
  have h1 := hendpoint y1 hy1 hy12 hw1
  have h2 := hendpoint y2 hy2 le_rfl hw2
  rw [thetaAP_sub d r y1 y2 (by linarith) hy12]
  have heq : Moduli.thetaAP d r y2 - Moduli.thetaAP d r y1 -
      (Moduli.thetaCop d y2 - Moduli.thetaCop d y1) / (d.totient : ℝ) =
      (Moduli.thetaAP d r y2 - Moduli.thetaCop d y2 / (d.totient : ℝ)) -
        (Moduli.thetaAP d r y1 - Moduli.thetaCop d y1 / (d.totient : ℝ)) := by
    rw [sub_div]
    ring
  rw [heq]
  calc
    _ ≤ |Moduli.thetaAP d r y2 - Moduli.thetaCop d y2 / (d.totient : ℝ)| +
          |Moduli.thetaAP d r y1 - Moduli.thetaCop d y1 / (d.totient : ℝ)| :=
      abs_sub _ _
    _ ≤ 2 * |C0| * (d : ℝ) * y2 * w ^ (-A) := by linarith
theorem APIn_two_ended_min (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d →
      ∀ y1 y2 : ℝ, 2 ≤ y1 → y1 ≤ y2 →
        |(∑ p ∈ (intervalPrimes y1 y2).filter (fun p => p % d = r % d),
            Real.log (p : ℝ)) -
          (Moduli.thetaCop d y2 - Moduli.thetaCop d y1) / (d.totient : ℝ)| ≤
          2 * C * (d : ℝ) * y2 * (min (Real.log y1) (Real.log y2)) ^ (-A) := by
  obtain ⟨C, hC, h⟩ := APIn_two_ended hAP A hA
  refine ⟨C, hC, ?_⟩
  intro d r hd hr y1 y2 hy1 hy12
  apply h d r hd hr y1 y2 _ hy1 hy12
  · exact lt_min (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
  · exact min_le_left _ _
  · exact min_le_right _ _
theorem thetaCop_sub_eq_sum (d : ℕ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2)
    (hnd : ∀ p ∈ intervalPrimes y1 y2, ¬ p ∣ d) :
    Moduli.thetaCop d y2 - Moduli.thetaCop d y1 =
      ∑ p ∈ intervalPrimes y1 y2, Real.log (p : ℝ) := by
  rw [← thetaCop_sub d y1 y2 hy1 hy12, Finset.filter_eq_self.mpr hnd]
theorem APIn_Ad_shift (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a h d : ℕ) (ν : ℤ), 1 ≤ d →
      Nat.Coprime d (a * h) → Int.gcd (d : ℤ) ν = 1 →
      ∀ y1 y2 w : ℝ, 2 ≤ y1 → y1 ≤ y2 → 0 < w →
        w ≤ Real.log y1 → w ≤ Real.log y2 →
        (∀ p ∈ intervalPrimes y1 y2, 0 ≤ ((a * p * h : ℕ) : ℤ) - ν) →
        (∀ p ∈ intervalPrimes y1 y2, ¬ p ∣ d) →
        |FundLemma.Ad
          ((intervalPrimes y1 y2).image fun p => (((a * p * h : ℕ) : ℤ) - ν).toNat)
          (fun n => ∑ p ∈ intervalPrimes y1 y2,
            if (((a * p * h : ℕ) : ℤ) - ν).toNat = n then Real.log (p : ℝ) else 0) d -
          (∑ p ∈ intervalPrimes y1 y2, Real.log (p : ℝ)) / (d.totient : ℝ)| ≤
            2 * C * (d : ℝ) * y2 * w ^ (-A) := by
  obtain ⟨C, hC, h⟩ := APIn_two_ended hAP A hA
  refine ⟨C, hC, ?_⟩
  intro a h0 d ν hd hcop hν y1 y2 w hy1 hy12 hw hw1 hw2 hpos hnd
  obtain ⟨r, _, hr, hres⟩ := exists_residue a h0 d ν hd hcop hν
  rw [Ad_shift_eq_residue_sum _ a h0 d r ν hpos hres]
  rw [← thetaCop_sub_eq_sum d y1 y2 (by linarith) hy12 hnd]
  exact h d r hd hr y1 y2 w hy1 hy12 hw hw1 hw2
theorem sum_lvl_le_sq_of_one_le (z D : ℝ) (hD : 1 ≤ D) :
    (∑ d ∈ FundLemma.lvl z D, (d : ℝ)) ≤ D ^ (2 : ℕ) := by
  have hD0 : 0 ≤ D := by linarith
  have hn : 1 ≤ ⌈D⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hnR : (1 : ℝ) ≤ (⌈D⌉₊ : ℝ) := by exact_mod_cast hn
  have hnlt : (⌈D⌉₊ : ℝ) ≤ D + 1 := (Nat.ceil_lt_add_one hD0).le
  have hsum : (∑ d ∈ Finset.range ⌈D⌉₊, (d : ℝ)) * 2 =
      (⌈D⌉₊ : ℝ) * ((⌈D⌉₊ : ℝ) - 1) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two ⌈D⌉₊)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one] using hh
  calc
    _ ≤ ∑ d ∈ Finset.range ⌈D⌉₊, (d : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intros; positivity
    _ ≤ D ^ (2 : ℕ) := by
      have hmul : (⌈D⌉₊ : ℝ) * ((⌈D⌉₊ : ℝ) - 1) ≤ (D + 1) * D := by
        apply mul_le_mul hnlt
        · linarith
        · linarith
        · linarith
      nlinarith [sq_nonneg (D - 1)]
theorem sum_lvl_le_sq (z D : ℝ) :
    (∑ d ∈ FundLemma.lvl z D, (d : ℝ)) ≤ D ^ (2 : ℕ) := by
  by_cases hD : 1 ≤ D
  · exact sum_lvl_le_sq_of_one_le z D hD
  · have hceil : ⌈D⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using (le_of_lt (lt_of_not_ge hD)))
    have heq : (∑ d ∈ FundLemma.lvl z D, (d : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hdlt : d < ⌈D⌉₊ := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      have : d = 0 := by omega
      simp [this]
    rw [heq]
    exact sq_nonneg D
theorem Rem_le_mul_sq (P : Finset ℕ) (weight : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ)
    (z D E : ℝ) (hE : 0 ≤ E)
    (herr : ∀ d ∈ FundLemma.lvl z D,
      |FundLemma.Ad P weight d - X * FundLemma.gm g d| ≤ E * (d : ℝ)) :
    FundLemma.Rem P weight X g z D ≤ E * D ^ (2 : ℕ) := by
  unfold FundLemma.Rem
  calc
    _ ≤ ∑ d ∈ FundLemma.lvl z D, E * (d : ℝ) := Finset.sum_le_sum herr
    _ = E * ∑ d ∈ FundLemma.lvl z D, (d : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ E * D ^ (2 : ℕ) := mul_le_mul_of_nonneg_left (sum_lvl_le_sq z D) hE
end ModuliAuxSieve
end
section
namespace ModuliSieveCore
open Finset ModuliPlan
lemma k_pos {κ : ℝ} (hκ : 0 < κ) : 0 < k κ := by
  unfold k
  exact lt_min (by linarith) (by norm_num)
lemma k_lt_one (κ : ℝ) : k κ < 1 := by
  exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
lemma density_two (h : ℕ) (ν : ℤ) : density h ν 2 = 0 := by
  simp [density]
lemma density_le (h : ℕ) (ν : ℤ) {q : ℕ} (hq : 3 ≤ q) :
    density h ν q ≤ 1 / ((q : ℝ) - 1) := by
  have : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold density
  split_ifs
  · exact div_nonneg (by norm_num) (by linarith)
  · rfl
lemma density_admissible (h : ℕ) (ν : ℤ) {q : ℕ} (hq : q.Prime) :
    0 ≤ density h ν q ∧ density h ν q < 1 := by
  by_cases he : q = 2
  · simp [he, density_two]
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hr : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  unfold density
  split_ifs
  · norm_num
  · constructor
    · exact div_nonneg (by norm_num) (by linarith)
    · exact (div_lt_one (by linarith)).mpr (by linarith)
lemma cW_mul_V (B x : ℝ) (hW : 2 ≤ W B x) (h : ℕ) (ν : ℤ) :
    1 ≤ cW B x * FundLemma.V (density h ν) (z B x) := by
  apply ModuliAux.Lw_one_mul_V_ge_one (W B x) hW (density h ν) (density_two h ν)
  intro q _ hq
  exact density_le h ν hq
lemma cW_nonneg (B x : ℝ) : 0 ≤ cW B x := by
  unfold cW Moduli.Lw
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · split_ifs <;> norm_num
lemma sieveS_ge {Ks : ℝ} (hKs : 1 ≤ Ks) : 11 ≤ sieveS Ks := by
  have := Real.log_nonneg hKs
  unfold sieveS
  linarith
lemma apPower_pos {Ks κ : ℝ} (hKs : 1 ≤ Ks) (hκ : 0 < κ) (B : ℝ) :
    0 < apPower Ks B κ := by
  have hs := sieveS_ge hKs
  have hB : 1 ≤ max B 1 := le_max_right _ _
  unfold apPower
  exact div_pos (by nlinarith) (k_pos hκ)
lemma sieveD_lower {Ks B x : ℝ} (hKs : 1 ≤ Ks) (hz : 2 ≤ (z B x : ℝ)) :
    (z B x : ℝ) ^ (10 : ℝ) ≤ sieveD Ks B x := by
  unfold sieveD
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [sieveS_ge hKs])
lemma sieve_factor {Ks B x : ℝ} (hKs : 1 ≤ Ks) (hz : 2 ≤ (z B x : ℝ)) :
    Real.exp (9 - Real.log (sieveD Ks B x) / Real.log (z B x)) * Ks ^ (10 : ℕ) =
      Real.exp (-2) := by
  have hK : 0 < Ks := by linarith
  have hz0 : 0 < (z B x : ℝ) := by linarith
  have hlz : Real.log (z B x) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  rw [sieveD, Real.log_rpow hz0, mul_div_cancel_right₀ _ hlz]
  have he : Real.exp (10 * Real.log Ks) = Ks ^ (10 : ℕ) := by
    simpa [Real.exp_log hK] using Real.exp_nat_mul (Real.log Ks) 10
  rw [← he, ← Real.exp_add]
  congr 1
  unfold sieveS
  ring
lemma exp_neg_two_lt_half : Real.exp (-2) < (1 / 2 : ℝ) := by
  have ht := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
  rw [Real.exp_neg]
  have hp := Real.exp_pos (2 : ℝ)
  simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
    (by linarith : (2 : ℝ) < Real.exp 2)
lemma lower_half (hLower : FundLemma.Lower) {Ks B x : ℝ}
    (hKs : 1 ≤ Ks) (hz : 2 ≤ (z B x : ℝ)) (g : ℕ → ℝ)
    (hg : ∀ q ∈ FundLemma.primesLT (z B x : ℝ), 0 ≤ g q ∧ g q < 1)
    (hdim : FundLemma.Dim g 1 Ks (z B x))
    (A : Finset ℕ) (weight : ℕ → ℝ) (X0 : ℝ)
    (hw : ∀ n ∈ A, 0 ≤ weight n) (hX : 0 ≤ X0) :
    X0 * FundLemma.V g (z B x) / 2 -
      FundLemma.Rem A weight X0 g (z B x) (sieveD Ks B x) ≤
      FundLemma.S A weight (z B x) := by
  have hD : (z B x : ℝ) ^ (9 * (1 : ℝ) + 1) ≤ sieveD Ks B x := by
    norm_num
    simpa using sieveD_lower hKs hz
  have h := hLower 1 Ks (z B x) (sieveD Ks B x) (by norm_num) hKs hz hD
    g hg hdim A weight X0 hw hX
  have hV : 0 ≤ FundLemma.V g (z B x) := by
    apply Finset.prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (hg p hp).2.le
  have hfac := sieve_factor hKs hz (B := B)
  norm_num only [mul_one] at h
  rw [hfac] at h
  have hc := exp_neg_two_lt_half
  nlinarith [mul_nonneg hX hV]
lemma rough_iff (B x : ℝ) (hW : 0 ≤ W B x) (n : ℕ) (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, W B x < (p : ℝ)) ↔
      ∀ p ∈ FundLemma.primesLT (z B x : ℝ), ¬ p ∣ n := by
  constructor
  · intro h p hp hpn
    have hh := (ModuliAux.mem_primesLT_cutoff (W B x) hW p).mp hp
    exact not_lt_of_ge hh.2 (h p (Nat.mem_primeFactors.mpr ⟨hh.1, hpn, hn⟩))
  · intro h p hp
    have hh := Nat.mem_primeFactors.mp hp
    by_contra he
    exact h p ((ModuliAux.mem_primesLT_cutoff (W B x) hW p).mpr
      ⟨hh.1, le_of_not_gt he⟩) hh.2.1
lemma weightedModel_eq (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h a : ℕ)
    (hW : 0 ≤ W B x)
    (hpos : ∀ p ∈ lastPrimes ν N κ x h a, 0 < shifted ν h a p) :
    weightedModel ν N B κ x h a =
      cW B x * FundLemma.S (siftSet ν N κ x h a) (siftWeight ν N κ x h a) (z B x) := by
  classical
  unfold siftSet siftWeight
  rw [ModuliAuxSieve.S_image_fiber, Finset.sum_filter, Finset.mul_sum]
  unfold weightedModel
  apply Finset.sum_congr rfl
  intro p hp
  have hn : (shifted ν h a p).toNat ≠ 0 := by
    have ht := hpos p hp
    omega
  have he := rough_iff B x hW _ hn
  change Moduli.Lw (W B x) (shifted ν h a p).toNat * Real.log (p : ℝ) = _
  have hc : (∏ q ∈ (Icc 1 ⌊W B x⌋₊).filter Nat.Prime,
      (q : ℝ) / ((q : ℝ) - 1)) = cW B x := by simp [cW, Moduli.Lw]
  rw [Moduli.Lw, hc]
  simp only [he]
  split_ifs <;> simp_all
end ModuliSieveCore
end
section
namespace ModuliSieveDecay
open Finset ModuliPlan ModuliSieveCore
lemma cutoff_le {B x : ℝ} (hL : 1 ≤ Real.log x) :
    1 ≤ W B x ∧ (z B x : ℝ) ≤ 2*W B x := by
  have hW : 1 ≤ W B x := Real.one_le_rpow hL (by linarith [le_max_right B 1])
  refine ⟨hW, ?_⟩
  have hz : (z B x : ℝ) ≤ W B x+1 := by
    unfold z
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ W B x)]
  linarith
lemma ap_budget {Ks B κ x : ℝ} (N : ℕ) (hKs : 1 ≤ Ks) (hκ : 0 < κ)
    (hL : 1 ≤ Real.log x) :
    wLast N κ x ^ (-apPower Ks B κ) * (sieveD Ks B x)^(2 : ℕ) ≤
      (2 : ℝ) ^ (2 * sieveS Ks) * Real.log x ^ (-2 : ℝ) := by
  let L := Real.log x
  let s := sieveS Ks
  let m := max B 1
  let A2 := apPower Ks B κ
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith [sieveS_ge hKs]
  have hA : 0 < A2 := apPower_pos hKs hκ B
  have hm : 1 ≤ m := le_max_right _ _
  have ht : 0 < L ^ k κ := Real.rpow_pos_of_pos hL0 _
  have hw : L ^ k κ ≤ wLast N κ x := by
    unfold wLast w
    change L ^ k κ ≤ L ^ k κ * (16 : ℝ)^N
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (n := N)]
  have hz0 : 0 ≤ (z B x : ℝ) := Nat.cast_nonneg _
  have hD : (sieveD Ks B x)^(2 : ℕ) ≤ (2 : ℝ)^(2*s) * L^(2*s*m) := by
    calc
      (sieveD Ks B x)^(2 : ℕ) = (z B x : ℝ)^(2*s) := by
        unfold sieveD
        rw [Real.rpow_pow_comm hz0, ← Real.rpow_natCast (z B x : ℝ) 2, ← Real.rpow_mul hz0]
        norm_num
        rfl
      _ ≤ (2*W B x)^(2*s) :=
        Real.rpow_le_rpow hz0 (cutoff_le hL).2 (by positivity)
      _ = (2 : ℝ)^(2*s) * L^(2*s*m) := by
        unfold W
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _)]
        rw [← Real.rpow_mul hL0.le]
        rw [show max B 1 * (2*s) = 2*s*m by dsimp [m]; ring]
  have hp : wLast N κ x ^ (-A2) ≤ L^(-(2*s*m+2)) := by
    calc
      _ ≤ (L^k κ)^(-A2) := Real.rpow_le_rpow_of_nonpos ht hw (by linarith)
      _ = L^(-(2*s*m+2)) := by
        rw [← Real.rpow_mul hL0.le]
        congr 1
        dsimp [A2, apPower, s, m]
        field_simp [ne_of_gt (k_pos hκ)]
  have hprod : L^(-(2*s*m+2)) * L^(2*s*m) = L^(-2 : ℝ) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  calc
    _ ≤ L^(-(2*s*m+2)) * ((2 : ℝ)^(2*s) * L^(2*s*m)) := by
      apply mul_le_mul hp hD
      · positivity
      · exact Real.rpow_nonneg hL0.le _
    _ = (2 : ℝ)^(2*s) * L^(-2 : ℝ) := by
      calc
        _ = (2 : ℝ)^(2*s) * (L^(-(2*s*m+2)) * L^(2*s*m)) := by ring
        _ = _ := congrArg (fun t : ℝ => (2 : ℝ)^(2*s) * t) hprod
    _ = _ := rfl
end ModuliSieveDecay
end
section
namespace ModuliSieveCombine
theorem certificate (X V c R S T : Real) :
    c*S-X/2+c*T = c*(S-X*V/2+R) + c*(T-R) + X*(c*V-1)/2 := by
  ring
theorem combine (X V c R S T : Real)
    (hc : 0 <= c) (hX : 0 <= X) (hV : 1 <= c*V)
    (hlow : X*V/2-R <= S) (hR : R <= T) :
    X/2-c*T <= c*S := by
  have h1 := mul_nonneg hc (show 0 <= S-X*V/2+R by linarith)
  have h2 := mul_nonneg hc (sub_nonneg.mpr hR)
  have h3 := mul_nonneg hX (show 0 <= c*V-1 by linarith)
  have hid := certificate X V c R S T
  linarith
theorem sign_control : Not ((2:Real)*3-4/2+2*5 =
    2*(3-4*7/2+1)+2*(5-1)-4*(2*7-1)/2) := by norm_num
end ModuliSieveCombine
end
section
namespace ModuliModelAnalytic1506
open Finset Filter ModuliPlan
open scoped Topology
lemma Lw_one_pos (W : ℝ) : 0 < Moduli.Lw W 1 := by
  simp only [Moduli.Lw, Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, forall_const, ite_true, mul_one]
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact div_pos (by linarith) (by linarith)
lemma log_Lw_one (W : ℝ) :
    Real.log (Moduli.Lw W 1) =
      ∑ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, Real.log ((p : ℝ) / (p-1)) := by
  simp only [Moduli.Lw, Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, forall_const, ite_true, mul_one]
  apply Real.log_prod
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact ne_of_gt (div_pos (by linarith) (by linarith))
lemma log_factor_bound {p : ℕ} (hp : 3 ≤ p) :
    Real.log ((p : ℝ)/(p-1)) ≤ (1 : ℝ)/p + (1/(p-2)-1/p) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (p : ℝ)) (by linarith : 0 < (p : ℝ)-1))
  have he : (p : ℝ)/(p-1)-1 = 1/(p-1) := by field_simp [ne_of_gt (by linarith : 0 < (p : ℝ)-1)]; ring
  rw [he] at h
  have hh : (1 : ℝ)/(p-1) ≤ 1/(p-2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith
lemma cW_upper (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
      |Moduli.Vsum c w - Real.log c| ≤ C/w)
    {W : ℝ} (hW : 2 ≤ W) :
    Moduli.Lw W 1 ≤ Real.exp (C / Real.log 2 + 3) / Real.log 2 * Real.log (W+1) := by
  classical
  let s := (Icc 1 ⌊W⌋₊).filter Nat.Prime
  let t := s.erase 2
  have h2 : 2 ∈ s := by
    simp only [s, mem_filter, mem_Icc]
    exact ⟨⟨by norm_num, (Nat.le_floor_iff (by linarith : 0 ≤ W)).mpr hW⟩, Nat.prime_two⟩
  have ht : ∀ q ∈ t, 3 ≤ q := by
    intro q hq
    obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
    have hp := (Finset.mem_filter.mp hqs).2.two_le
    omega
  have hsub : t ⊆ ModuliAux.oddInterval 2 (W+1) := by
    intro q hq
    have hqs := (Finset.mem_erase.mp hq).2
    have hp := Finset.mem_filter.mp hqs
    have hqW : (q : ℝ) ≤ W := (Nat.le_floor_iff (by linarith : 0 ≤ W)).mp (Finset.mem_Icc.mp hp.1).2
    exact (ModuliAux.mem_oddInterval_iff 2 (W+1) q).mpr
      ⟨hp.2, ht q hq, by exact_mod_cast hp.2.two_le, by linarith⟩
  have hrec : (∑ q ∈ t, (1 : ℝ)/q) ≤
      Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 1/3 := by
    apply le_trans _ (ModuliAux.interval_reciprocal_sum_le C hC hb (by norm_num) (by linarith : (2 : ℝ) < W+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q _ _
    positivity
  have hcorr := ModuliAux.correction_sum_le_three_halves t ht
  have htlog : (∑ q ∈ t, Real.log ((q : ℝ)/(q-1))) ≤
      (∑ q ∈ t, (1 : ℝ)/q) + 3/2 := by
    calc
      _ ≤ ∑ q ∈ t, ((1 : ℝ)/q + (1/(q-2)-1/q)) :=
        Finset.sum_le_sum fun q hq => log_factor_bound (ht q hq)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (Moduli.Lw W 1) ≤
      Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3 := by
    rw [log_Lw_one]
    have hs := Finset.sum_erase_add s (fun q : ℕ => Real.log ((q : ℝ)/(q-1))) h2
    change (∑ q ∈ t, Real.log ((q : ℝ)/(q-1))) + Real.log ((2 : ℝ)/(2-1)) = _ at hs
    norm_num at hs
    change (∑ q ∈ s, Real.log ((q : ℝ)/(q-1))) ≤ _
    linarith
  have hlogp : 0 < Real.log (W+1)/Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) ModuliAux.log_two_pos
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (Lw_one_pos W)] at he
  calc
    _ ≤ Real.exp (Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3) := he
    _ = _ := by
      rw [show Real.log (Real.log (W+1)/Real.log 2) + C/Real.log 2 + 3 =
        Real.log (Real.log (W+1)/Real.log 2) + (C/Real.log 2 + 3) by ring]
      rw [Real.exp_add, Real.exp_log hlogp]
      ring
end ModuliModelAnalytic1506
namespace ModuliModelAnalytic1506
open Finset Filter ModuliPlan
open scoped Topology
lemma w_base_le (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) (i : Fin (N+1)) :
    Real.log x ^ k κ ≤ w N κ x i := by
  have hl := Real.rpow_nonneg (Real.log_nonneg hx) (k κ)
  have hp : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  dsimp [w]
  nlinarith
lemma wLast_tendsto (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (wLast N κ) atTop atTop := by
  have hb := (tendsto_rpow_atTop (ModuliAuxScale.k_pos hκ)).comp Real.tendsto_log_atTop
  exact hb.atTop_mul_const (by positivity : (0 : ℝ) < 16^N)
lemma eventually_bands_lower (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (hB : Moduli.BandEst) :
    ∀ᶠ x : ℝ in atTop, ∀ i : Fin (N+1), (1/2 : ℝ) ≤ Moduli.Vsum 2 (w N κ x i) := by
  obtain ⟨C, hC, hb⟩ := hB
  have hd : 0 < Real.log 2 - (1/2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hbase := (tendsto_rpow_atTop (ModuliAuxScale.k_pos hκ)).comp Real.tendsto_log_atTop
  filter_upwards [hbase.eventually (eventually_ge_atTop (max (Real.log 2) (C/(Real.log 2-1/2)))),
    eventually_ge_atTop (1 : ℝ)] with x ht hx i
  have hwb := w_base_le N κ hx i
  have hw : Real.log 2 ≤ w N κ x i := (le_max_left _ _).trans (ht.trans hwb)
  have hwd : C/(Real.log 2-1/2) ≤ w N κ x i := (le_max_right _ _).trans (ht.trans hwb)
  have hmul : C ≤ (Real.log 2-1/2) * w N κ x i := by
    have hh := (div_le_iff₀ hd).mp hwd
    nlinarith
  have hwpos : 0 < w N κ x i := ModuliAux.log_two_pos.trans_le hw
  have hdiv : C / w N κ x i ≤ Real.log 2-1/2 := (div_le_iff₀ hwpos).mpr hmul
  have hh := (abs_le.mp (hb 2 (by norm_num) _ hw)).1
  linarith
lemma eventually_logW (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ W B x ∧ Real.log (W B x+1) ≤ Real.log x := by
  have hM : 1 ≤ max B 1 := le_max_right B 1
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (2*Real.log 2))),
    Real.tendsto_log_atTop.eventually (ModuliAuxScale.eventually_mul_log_le_rpow (by norm_num : (0 : ℝ)<1) (2*max B 1))]
    with x hL hlog
  have hL2 : 2 ≤ Real.log x := (le_max_left _ _).trans hL
  have hLL : 2*Real.log 2 ≤ Real.log x := (le_max_right _ _).trans hL
  have hW : 2 ≤ W B x := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) hM
    simpa [W] using le_trans hL2 (by simpa using hh)
  have hWpos : 0 < W B x := by linarith
  have hupper : W B x+1 ≤ 2*W B x := by linarith
  have hh := Real.log_le_log (by linarith : 0 < W B x+1) hupper
  rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) (ne_of_gt hWpos)] at hh
  have hlogW : Real.log (W B x) = max B 1 * Real.log (Real.log x) := by
    unfold W
    exact Real.log_rpow (by linarith : 0 < Real.log x) _
  rw [hlogW] at hh
  simp only [Real.rpow_one] at hlog
  exact ⟨hW, by linarith⟩
lemma eventually_cW_small (B : ℝ) (hB : Moduli.BandEst) {E δ : ℝ}
    (hE : 0 ≤ E) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, E*cW B x*Real.log x^(-2 : ℝ) ≤ δ := by
  obtain ⟨C, hC, hb⟩ := hB
  let K := Real.exp (C/Real.log 2+3)/Real.log 2
  have hK : 0 < K := div_pos (Real.exp_pos _) ModuliAux.log_two_pos
  filter_upwards [eventually_logW B,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (E*K/δ)))] with x hx hL
  have hL1 : 1 ≤ Real.log x := (le_max_left _ _).trans hL
  have hLδ : E*K/δ ≤ Real.log x := (le_max_right _ _).trans hL
  have hLp : 0 < Real.log x := by linarith
  have hc : cW B x ≤ K*Real.log x :=
    (cW_upper C hC hb hx.1).trans (mul_le_mul_of_nonneg_left hx.2 hK.le)
  have hpower : Real.log x^(-2 : ℝ) = ((Real.log x)^2)⁻¹ := by
    rw [Real.rpow_neg hLp.le, Real.rpow_two]
  have hmain := mul_le_mul_of_nonneg_left hc hE
  have hsmall : E*K ≤ δ*Real.log x := by
    have := (div_le_iff₀ hδ).mp hLδ
    nlinarith
  rw [hpower]
  rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hLp)]
  nlinarith
end ModuliModelAnalytic1506
namespace ModuliModelAnalytic1506
open Filter ModuliPlan
open scoped Topology
lemma eventually_slice_size (N : ℕ) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (y0 : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 < wLast N κ x ∧
      ∀ y : ℝ, Real.exp (wLast N κ x) ≤ y →
        y0 ≤ y ∧ wLast N κ x ≤ c*y/4 := by
  filter_upwards [(wLast_tendsto N hκ).eventually
    (eventually_ge_atTop (max 1 (max (8/c) (Real.log (max 2 y0)))))] with x hx
  have hw1 : 1 ≤ wLast N κ x := (le_max_left _ _).trans hx
  have hwc : 8/c ≤ wLast N κ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hwy : Real.log (max 2 y0) ≤ wLast N κ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  refine ⟨by linarith, fun y hy => ⟨?_, ?_⟩⟩
  · have he := Real.exp_le_exp.mpr hwy
    rw [Real.exp_log (by positivity : (0 : ℝ) < max 2 y0)] at he
    exact (le_max_right _ _).trans (he.trans hy)
  · have hwpos : 0 ≤ wLast N κ x := by linarith
    have hquad := Real.quadratic_le_exp_of_nonneg hwpos
    have hmul := (div_le_iff₀ hc).mp hwc
    have hquadC := mul_le_mul_of_nonneg_left (hquad.trans hy) hc.le
    nlinarith [sq_nonneg (wLast N κ x), mul_nonneg hwpos (by nlinarith : 0 ≤ c*wLast N κ x-8)]
end ModuliModelAnalytic1506
end
section
namespace Moduli2Tuple
open Finset Filter ModuliPlan ModuliAuxSieve
abbrev Tuples (N : ℕ) (κ x : ℝ) :=
  (i : Fin (N+1)) → {p : ℕ // p ∈ Moduli.band 2 (w N κ x i)}
noncomputable def tupleProd {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) : ℕ := ∏ i, (a i).val
noncomputable def lo (x : ℝ) (a : ℕ) : ℝ := (x+2)/(a : ℝ)
noncomputable def hi (x : ℝ) (a : ℕ) : ℝ := (2*x+2)/(a : ℝ)
noncomputable def primes (x : ℝ) (a : ℕ) : Finset ℕ := intervalPrimes (lo x a) (hi x a)
def shift (a h : ℕ) : ℤ := (a*h : ℕ)- (2 : ℤ)
noncomputable def siftSet (x : ℝ) (a : ℕ) : Finset ℕ := (primes x a).image fun h => (shift a h).toNat
noncomputable def weight (x : ℝ) (a n : ℕ) : ℝ :=
  ∑ h ∈ primes x a, if (shift a h).toNat = n then Real.log (h : ℝ) else 0
noncomputable def mass (x : ℝ) (a : ℕ) : ℝ := ∑ h ∈ primes x a, Real.log (h : ℝ)
noncomputable def model (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes x a, Moduli.Lw (W B x) (shift a h).toNat
noncomputable def weightedModel (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes x a, Moduli.Lw (W B x) (shift a h).toNat * Real.log (h : ℝ)
lemma tuple_bounds {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) :
    0 < tupleProd a ∧ Real.exp (sigma N κ x) ≤ (tupleProd a : ℝ) ∧
      (tupleProd a : ℝ) ≤ Real.exp (2*sigma N κ x) := by
  have hm (i : Fin (N+1)) :=
    (ModuliAux.mem_band_iff 2 (w N κ x i) (a i).val).mp (a i).property
  refine ⟨Finset.prod_pos (fun i _ => (hm i).1.pos), ?_, ?_⟩
  · unfold sigma tupleProd
    rw [Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => (hm i).2.1.le)
  · unfold sigma tupleProd
    rw [Finset.mul_sum, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => (hm i).2.2)
lemma component_le {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) (i : Fin (N+1)) :
    (a i).val ≤ tupleProd a := by
  apply Nat.le_of_dvd (tuple_bounds a).1
  exact Finset.dvd_prod_of_mem (fun j : Fin (N+1) => (a j).val) (Finset.mem_univ i)
lemma shift_cast (a h : ℕ) : (shift a h : ℝ) = (a : ℝ)*h-2 := by simp [shift]
lemma interval_mem {x : ℝ} {a h : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    h ∈ primes x a ↔ h.Prime ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x := by
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hy : 0 ≤ hi x a := by unfold hi; positivity
  rw [primes, mem_intervalPrimes _ _ hy, lo, hi, shift_cast,
    div_lt_iff₀ har, le_div_iff₀ har]
  constructor <;> rintro ⟨hp,hl,hu⟩ <;> refine ⟨hp, ?_, ?_⟩ <;> nlinarith
lemma shift_pos {x : ℝ} {a h : ℕ} (hx : 0 ≤ x) (ha : 0 < a)
    (hh : h ∈ primes x a) : 0 < shift a h := by
  have hr := (interval_mem hx ha).mp hh
  have : (0 : ℝ) < (shift a h : ℝ) := lt_of_le_of_lt hx hr.2.1
  exact_mod_cast this
lemma lo_hi {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    lo x a ≤ hi x a ∧ hi x a ≤ 2*lo x a ∧ x/(a : ℝ) ≤ lo x a := by
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hl : lo x a * a = x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  have hu : hi x a * a = 2*x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  constructor
  · exact (div_le_div_iff_of_pos_right har).mpr (by linarith)
  constructor
  · apply (mul_le_mul_iff_left₀ har).mp
    nlinarith
  · unfold lo
    exact div_le_div_of_nonneg_right (by linarith) har.le
lemma interval_gap {x : ℝ} {a : ℕ} (ha : 2 < a) : 2*lo x a-1 < hi x a := by
  have har : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hl : lo x a * a = x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  have hu : hi x a * a = 2*x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  have ha2 : (2 : ℝ) < a := by exact_mod_cast ha
  apply (mul_lt_mul_iff_left₀ har).mp
  nlinarith
lemma eventually_sigma_small (N : ℕ) (κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2*sigma N κ x ≤ Real.log x/4 := by
  filter_upwards [ModuliAuxScale.eventually_logY0_le N κ (by norm_num : (0 : ℝ)<3/16)] with x hx
  rw [Y0, Real.log_exp] at hx
  linarith
structure Geometry (N : ℕ) (κ B x : ℝ) (a : Tuples N κ x) : Prop where
  x_pos : 0 < x
  log_large : 1 ≤ Real.log x
  a_large : 2 < tupleProd a
  y_lower : Real.exp (Real.log x/2) ≤ lo x (tupleProd a)
  y_two : 2 ≤ lo x (tupleProd a)
  log_lower : Real.log x/2 ≤ Real.log (lo x (tupleProd a))
  log_upper : Real.log (hi x (tupleProd a)) ≤ 2*Real.log x
  y_above_a : (tupleProd a : ℝ) < lo x (tupleProd a)
  a_above_z : (z B x : ℝ) < tupleProd a
  components_z : ∀ i, (z B x : ℝ) < (a i).val
  components_large : ∀ i, 2 < (a i).val
lemma eventually_geometry (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x, Geometry N κ B x a := by
  filter_upwards [eventually_sigma_small N κ,
    ModuliAuxScale.eventually_primes_large N hκ B (2 : ℤ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 (2*Real.log 2))),
    eventually_ge_atTop (4 : ℝ)] with x hs hp hL hx a
  have hL4 : 4 ≤ Real.log x := (le_max_left _ _).trans hL
  have hL2 : 2*Real.log 2 ≤ Real.log x := (le_max_right _ _).trans hL
  have ha := tuple_bounds a
  have har : 0 < (tupleProd a : ℝ) := by exact_mod_cast ha.1
  have hcomp (i : Fin (N+1)) : 2 < (a i).val := by
    have := (hp i (a i).val (a i).property).2
    norm_num at this
    have h4 : 4 < (a i).val := by exact_mod_cast this
    omega
  have ha2 : 2 < tupleProd a := (hcomp 0).trans_le (component_le a 0)
  have haz : (z B x : ℝ) < tupleProd a :=
    (hp 0 (a 0).val (a 0).property).1.trans_le (by exact_mod_cast component_le a 0)
  have hau : (tupleProd a : ℝ) ≤ Real.exp (Real.log x/4) :=
    ha.2.2.trans (Real.exp_le_exp.mpr hs)
  have hex : Real.exp (Real.log x/2) * (tupleProd a : ℝ) ≤ x := by
    calc
      _ ≤ Real.exp (Real.log x/2) * Real.exp (Real.log x/4) :=
        mul_le_mul_of_nonneg_left hau (Real.exp_pos _).le
      _ = Real.exp (Real.log x/2+Real.log x/4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log (by linarith)
  have hy : Real.exp (Real.log x/2) ≤ lo x (tupleProd a) := by
    apply (le_div_iff₀ har).mpr
    linarith
  have hyt : 2 ≤ lo x (tupleProd a) := by
    have ht := Real.exp_le_exp.mpr (show Real.log 2 ≤ Real.log x/2 by linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ)<2)] at ht
    exact ht.trans hy
  have hy0 : 0 < lo x (tupleProd a) := by linarith
  have hlu : Real.log x/2 ≤ Real.log (lo x (tupleProd a)) := by
    simpa using Real.log_le_log (Real.exp_pos _) hy
  have hyy := lo_hi (by linarith : 0 ≤ x) ha.1
  have hyhi0 : 0 < hi x (tupleProd a) := hy0.trans_le hyy.1
  have hyhi : hi x (tupleProd a) ≤ x*x := by
    have ha1 : (1 : ℝ) ≤ tupleProd a := by exact_mod_cast (show 1 ≤ tupleProd a by omega)
    apply (div_le_iff₀ har).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr ha1)]
  have hlu2 : Real.log (hi x (tupleProd a)) ≤ 2*Real.log x := by
    have ht := Real.log_le_log hyhi0 hyhi
    rw [Real.log_mul (by linarith : x ≠ 0) (by linarith : x ≠ 0)] at ht
    linarith
  have haya : (tupleProd a : ℝ) < lo x (tupleProd a) :=
    hau.trans_lt ((Real.exp_lt_exp.mpr (by linarith : Real.log x/4<Real.log x/2)).trans_le hy)
  exact ⟨by linarith, by linarith, ha2, hy, hyt, hlu, hlu2, haya, haz, (fun i => (hp i (a i).val (a i).property).1), hcomp⟩
noncomputable def g : ℕ → ℝ := ModuliAux.sieveG 1 2
lemma g_eq_density : g = density 1 2 := by
  funext q
  by_cases hq : q ∣ 1
  · have hq2 : q ∣ 2 := hq.trans (by norm_num)
    simp [g, ModuliAux.sieveG, density, hq, hq2, Int.natCast_dvd]
  · simp [g, ModuliAux.sieveG, density, hq, Int.natCast_dvd]
lemma g_two : g 2 = 0 := by rw [g_eq_density]; exact ModuliSieveCore.density_two 1 2
lemma g_admissible {q : ℕ} (hq : q.Prime) : 0 ≤ g q ∧ g q < 1 := by
  rw [g_eq_density]
  exact ModuliSieveCore.density_admissible 1 2 hq
lemma g_le {q : ℕ} (hq : 3 ≤ q) : g q ≤ 1/((q : ℝ)-1) := by
  rw [g_eq_density]
  exact ModuliSieveCore.density_le 1 2 hq
lemma g_odd {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : g q = 1/((q : ℝ)-1) := by
  have hnd : ¬ q ∣ 2 := by
    intro hd
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  simp [g, ModuliAux.sieveG, h2, hnd]
lemma gm_odd {d : ℕ} (hd : Squarefree d) (h2 : ¬ 2 ∣ d) :
    FundLemma.gm g d = 1/(d.totient : ℝ) := by
  have ht : d.totient = ∏ q ∈ d.primeFactors, (q-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
  rw [ht, Nat.cast_prod, FundLemma.gm, one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  rw [g_odd hp (by intro he; subst q; exact h2 (Nat.dvd_of_mem_primeFactors hq)),
    Nat.cast_sub hp.one_le, Nat.cast_one]
  exact one_div _
lemma gm_even {d : ℕ} (hd : d ≠ 0) (h2 : 2 ∣ d) : FundLemma.gm g d = 0 := by
  apply Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hd⟩)
  exact g_two
lemma tuple_not_dvd {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) {q : ℕ} (hq : q.Prime)
    (hne : ∀ i, q ≠ (a i).val) : ¬ q ∣ tupleProd a := by
  intro hd
  obtain ⟨i,_,hi⟩ := (Prime.dvd_finsetProd_iff hq.prime (fun i : Fin (N+1) => (a i).val)).mp hd
  have hp := ((ModuliAux.mem_band_iff _ _ _).mp (a i).property).1
  exact hne i ((Nat.dvd_prime hp).mp hi |>.resolve_left hq.ne_one)
lemma small_not_dvd_tuple {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {q : ℕ} (hq : q.Prime) (hqz : (q : ℝ) < z B x) :
    ¬ q ∣ tupleProd a := by
  apply tuple_not_dvd a hq
  intro i he
  have hz := hs.components_z i
  have : (q : ℝ) = (a i).val := by exact_mod_cast he
  linarith
lemma prime_above_z {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {h : ℕ} (hh : h ∈ primes x (tupleProd a)) :
    h.Prime ∧ (z B x : ℝ) < h ∧ 2 < h := by
  have hi := (mem_intervalPrimes _ _
    (show 0 ≤ hi x (tupleProd a) from
      (by linarith [hs.y_two, (lo_hi hs.x_pos.le (tuple_bounds a).1).1])) h).mp hh
  have hal : (tupleProd a : ℝ) < h := hs.y_above_a.trans hi.2.1
  refine ⟨hi.1, hs.a_above_z.trans hal, ?_⟩
  have ha2 : (2 : ℝ) < tupleProd a := by exact_mod_cast hs.a_large
  exact_mod_cast ha2.trans hal
lemma shift_not_even {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {h : ℕ} (hh : h ∈ primes x (tupleProd a)) :
    ¬ (2 : ℤ) ∣ shift (tupleProd a) h := by
  have ha : ¬ 2 ∣ tupleProd a := tuple_not_dvd a Nat.prime_two (by
    intro i he
    have hi := hs.components_large i
    omega)
  have hhp := prime_above_z hs hh
  have hh2 : ¬ 2 ∣ h := by
    intro hd
    have := (Nat.dvd_prime hhp.1).mp hd
    omega
  have hn : ¬ 2 ∣ tupleProd a * h := fun hd => (Nat.prime_two.dvd_mul.mp hd).elim ha hh2
  simpa [shift] using not_dvd_shift_of_dvd_nu (tupleProd a) 1 h 2 (2 : ℤ)
    Nat.prime_two (by norm_num) (by norm_num) hn
lemma Ad_even_zero {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {d : ℕ} (hd : 2 ∣ d) :
    FundLemma.Ad (siftSet x (tupleProd a)) (weight x (tupleProd a)) d = 0 := by
  classical
  unfold siftSet weight
  rw [Ad_image_fiber]
  apply Finset.sum_eq_zero
  intro h hh
  have hm := Finset.mem_filter.mp hh
  have hspos := shift_pos hs.x_pos.le (tuple_bounds a).1 hm.1
  have hdiv := (dvd_toNat_iff d _ hspos.le).mp hm.2
  exact (shift_not_even hs hm.1 ((Int.natCast_dvd_natCast.mpr hd).trans hdiv)).elim
lemma pointwise_remainders (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a → ∀ d ∈ FundLemma.lvl (z B x) D,
      |FundLemma.Ad (siftSet x (tupleProd a)) (weight x (tupleProd a)) d -
        mass x (tupleProd a) * FundLemma.gm g d| ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*(d : ℝ) := by
  obtain ⟨C,hC,herror⟩ := APIn_Ad_shift hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs d hd
  have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
  have hqz : ∀ q ∈ d.primeFactors, (q : ℝ) < z B x := (Finset.mem_filter.mp hd).2.2
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hLp : 0 < Real.log x/2 := by linarith [hs.log_large]
  by_cases h2 : 2 ∣ d
  · rw [gm_even hsq.ne_zero h2, Ad_even_zero hs h2]
    simp only [mul_zero, sub_self, abs_zero]
    positivity
  · have hcop : Nat.Coprime d (tupleProd a * 1) := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hqa
      have hqf := Nat.mem_primeFactors.mpr ⟨hq,hqd,hsq.ne_zero⟩
      exact small_not_dvd_tuple hs hq (hqz q hqf) (by simpa using hqa)
    have hc2 : Nat.Coprime d 2 := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hq2
      have hqeq := (Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one
      subst q
      exact h2 hqd
    have hgcd : Int.gcd (d : ℤ) 2 = 1 := by
      simpa [Int.gcd] using hc2.gcd_eq_one
    have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hlog2 : Real.log x/2 ≤ Real.log (hi x (tupleProd a)) :=
      hs.log_lower.trans (Real.log_le_log (by linarith [hs.y_two]) hy12)
    have hno : ∀ h ∈ intervalPrimes (lo x (tupleProd a)) (hi x (tupleProd a)), ¬ h ∣ d := by
      intro h hh hhd
      have hhp := prime_above_z hs hh
      have hpf := Nat.mem_primeFactors.mpr ⟨hhp.1,hhd,hsq.ne_zero⟩
      exact not_lt_of_ge hhp.2.1.le (hqz h hpf)
    have he := herror (tupleProd a) 1 d 2 (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero)
      hcop hgcd (lo x (tupleProd a)) (hi x (tupleProd a)) (Real.log x/2)
      hs.y_two hy12 (by linarith [hs.log_large]) hs.log_lower hlog2
      (by intro h hh; simpa [shift] using (shift_pos hs.x_pos.le (tuple_bounds a).1 hh).le) hno
    rw [gm_odd hsq h2, ← div_eq_mul_one_div]
    unfold siftSet Moduli2Tuple.weight mass
    simpa only [primes, shift, mul_one, mul_assoc, mul_left_comm, mul_comm] using he
lemma remainder_bound (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a →
      FundLemma.Rem (siftSet x (tupleProd a)) (weight x (tupleProd a))
        (mass x (tupleProd a)) g (z B x) D ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*D^(2 : ℕ) := by
  obtain ⟨C,hC,he⟩ := pointwise_remainders hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs
  apply Rem_le_mul_sq
  · have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
    exact mul_nonneg (mul_nonneg (by positivity) hy2) (Real.rpow_nonneg (by linarith [hs.log_large]) _)
  · exact he N κ B x D a hs
noncomputable def apExponent (Ks B : ℝ) : ℝ := 2*sieveS Ks*max B 1+3
lemma apExponent_pos {Ks : ℝ} (hKs : 1 ≤ Ks) (B : ℝ) : 0 < apExponent Ks B := by
  have hs := ModuliSieveCore.sieveS_ge hKs
  have hm := le_max_right B (1 : ℝ)
  unfold apExponent
  nlinarith
lemma ap_budget {Ks B x : ℝ} (hKs : 1 ≤ Ks) (hL : 1 ≤ Real.log x) :
    (Real.log x/2)^(-apExponent Ks B)*(sieveD Ks B x)^(2 : ℕ) ≤
      (2 : ℝ)^(apExponent Ks B+2*sieveS Ks)*Real.log x^(-3 : ℝ) := by
  let L := Real.log x
  let s := sieveS Ks
  let m := max B 1
  let A2 := apExponent Ks B
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith [ModuliSieveCore.sieveS_ge hKs]
  have hz0 : 0 ≤ (z B x : ℝ) := Nat.cast_nonneg _
  have hD : (sieveD Ks B x)^(2 : ℕ) ≤ (2 : ℝ)^(2*s)*L^(2*s*m) := by
    calc
      (sieveD Ks B x)^(2 : ℕ) = (z B x : ℝ)^(2*s) := by
        unfold sieveD
        rw [Real.rpow_pow_comm hz0, ← Real.rpow_natCast (z B x : ℝ) 2, ← Real.rpow_mul hz0]
        norm_num
        rfl
      _ ≤ (2*W B x)^(2*s) :=
        Real.rpow_le_rpow hz0 (ModuliSieveDecay.cutoff_le hL).2 (by positivity)
      _ = (2 : ℝ)^(2*s)*L^(2*s*m) := by
        unfold W
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
        rw [show max B 1*(2*s) = 2*s*m by dsimp [m]; ring]
  have he : (L/2)^(-A2) = L^(-A2)*(2 : ℝ)^A2 := by
    rw [Real.div_rpow hL0.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have hp : L^(-A2)*L^(2*s*m) = L^(-3 : ℝ) := by
    rw [← Real.rpow_add hL0]
    congr 1
    dsimp [A2, apExponent, s, m]
    ring
  calc
    (L/2)^(-A2)*(sieveD Ks B x)^2 ≤
        (L^(-A2)*(2 : ℝ)^A2)*((2 : ℝ)^(2*s)*L^(2*s*m)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ((2 : ℝ)^A2*(2 : ℝ)^(2*s))*(L^(-A2)*L^(2*s*m)) := by ring
    _ = (2 : ℝ)^(A2+2*s)*L^(-3 : ℝ) := by rw [hp, Real.rpow_add (by norm_num)]
lemma mass_nonneg (x : ℝ) (a : ℕ) : 0 ≤ mass x a := by
  exact Finset.sum_nonneg (fun h hh => interval_log_nonneg _ _ h hh)
lemma weight_nonneg (x : ℝ) (a n : ℕ) : 0 ≤ weight x a n := by
  apply fiberWeight_nonneg
  exact fun h hh => interval_log_nonneg _ _ h hh
lemma weightedModel_eq {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) (hW : 0 ≤ W B x) :
    weightedModel B x (tupleProd a) =
      cW B x*FundLemma.S (siftSet x (tupleProd a)) (weight x (tupleProd a)) (z B x) := by
  classical
  unfold siftSet Moduli2Tuple.weight
  rw [S_image_fiber, Finset.sum_filter, Finset.mul_sum]
  unfold Moduli2Tuple.weightedModel
  apply Finset.sum_congr rfl
  intro h hh
  have hn : (shift (tupleProd a) h).toNat ≠ 0 := by
    have ht := shift_pos hs.x_pos.le (tuple_bounds a).1 hh
    omega
  have he := ModuliSieveCore.rough_iff B x hW _ hn
  have hc : (∏ q ∈ (Icc 1 ⌊W B x⌋₊).filter Nat.Prime,
      (q : ℝ)/((q : ℝ)-1)) = cW B x := by simp [cW, Moduli.Lw]
  rw [Moduli.Lw, hc]
  simp only [he]
  split_ifs <;> simp_all
theorem sieve (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hBand : Moduli.BandEst)
    (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      Geometry N κ B x a ∧
      mass x (tupleProd a)/2 - E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        weightedModel B x (tupleProd a) := by
  obtain ⟨Ks,hKs,hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  obtain ⟨C,hC,hRem⟩ := remainder_bound hAP (apExponent Ks B) (apExponent_pos hKs B)
  let E : ℝ := 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_geometry N hκ B, ModuliModelAnalytic1506.eventually_logW B]
    with x hgeo hlogW a
  have hs := hgeo a
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hz : 2 ≤ (z B x : ℝ) := by
    unfold z
    push_cast
    linarith [Nat.lt_floor_add_one (W B x), hlogW.1]
  have hR := hRem N κ B x (sieveD Ks B x) a hs
  have hRb : FundLemma.Rem (siftSet x (tupleProd a)) (weight x (tupleProd a))
      (mass x (tupleProd a)) g (z B x) (sieveD Ks B x) ≤
        E*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left (ap_budget hKs hs.log_large (B := B))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hy2)
    dsimp [E]
    calc
      _ ≤ (2*C*hi x (tupleProd a)*(Real.log x/2)^(-apExponent Ks B))*(sieveD Ks B x)^2 := hR
      _ ≤ 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
        nlinarith only [hb]
  have hX := mass_nonneg x (tupleProd a)
  have hLow := ModuliSieveCore.lower_half hLower hKs hz g
    (fun q hq => g_admissible ((ModuliAux.mem_primesLT_iff _ q).mp hq).1)
    (hdim g g_two (fun q _ hq => g_le hq) (z B x) hz)
    (siftSet x (tupleProd a)) (weight x (tupleProd a)) (mass x (tupleProd a))
    (fun n _ => weight_nonneg x (tupleProd a) n) hX
  have hc := ModuliSieveCore.cW_nonneg B x
  have hV : 1 ≤ cW B x*FundLemma.V g (z B x) := by
    rw [g_eq_density]
    exact ModuliSieveCore.cW_mul_V B x hlogW.1 1 2
  have he := weightedModel_eq hs (by linarith [hlogW.1])
  have hf := ModuliSieveCombine.combine (mass x (tupleProd a)) (FundLemma.V g (z B x))
    (cW B x) (FundLemma.Rem (siftSet x (tupleProd a)) (weight x (tupleProd a))
      (mass x (tupleProd a)) g (z B x) (sieveD Ks B x))
    (FundLemma.S (siftSet x (tupleProd a)) (weight x (tupleProd a)) (z B x))
    (E*hi x (tupleProd a)*Real.log x^(-3 : ℝ)) hc hX hV hLow hRb
  refine ⟨hs,?_⟩
  rw [he]
  convert hf using 1
  ring
lemma dyadic_card_le {y v : ℝ} (hy : 2 ≤ y) (hv : 2*y-1 < v)
    (s : Finset ℕ) (hs : ∀ h : ℕ, h ∈ s ↔ h.Prime ∧ y < (h : ℝ) ∧ (h : ℝ) ≤ v) :
    Moduli.dyadicCount y ≤ s.card+1 := by
  classical
  let t := (Icc 1 ⌊2*y⌋₊).filter fun h : ℕ => h.Prime ∧ y < (h : ℝ)
  have hmiss : ∀ h ∈ t \ s, 2*y-1 < (h : ℝ) ∧ (h : ℝ) ≤ 2*y := by
    intro h hh
    obtain ⟨hht,hhs⟩ := Finset.mem_sdiff.mp hh
    obtain ⟨hhI,hhP,hhy⟩ := Finset.mem_filter.mp hht
    have hhu := (Nat.le_floor_iff (by linarith : 0 ≤ 2*y)).mp (Finset.mem_Icc.mp hhI).2
    have hvh : v < (h : ℝ) := by
      by_contra hn
      exact hhs ((hs h).mpr ⟨hhP,hhy,le_of_not_gt hn⟩)
    exact ⟨hv.trans hvh,hhu⟩
  have hcard : (t \ s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro h hh j hj
    have hhr := hmiss h hh
    have hjr := hmiss j hj
    have hhj : (h : ℝ) < j+1 := by linarith
    have hjh : (j : ℝ) < h+1 := by linarith
    have hhn : h < j+1 := by exact_mod_cast hhj
    have hjn : j < h+1 := by exact_mod_cast hjh
    omega
  have hinter : (t ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
  have heq := Finset.card_sdiff_add_card_inter t s
  change t.card ≤ _
  omega
lemma mass_lower {N : ℕ} {κ B x c : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a)
    (hdy : c*lo x (tupleProd a)/Real.log (lo x (tupleProd a)) ≤
      (Moduli.dyadicCount (lo x (tupleProd a)) : ℝ))
    (hlog : Real.log (lo x (tupleProd a)) ≤ c*lo x (tupleProd a)/2) :
    (c/2)*lo x (tupleProd a) ≤ mass x (tupleProd a) := by
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hcard := dyadic_card_le hs.y_two (interval_gap hs.a_large) (primes x (tupleProd a))
    (fun h => mem_intervalPrimes _ _ hy2 h)
  have hcardR : (Moduli.dyadicCount (lo x (tupleProd a)) : ℝ) ≤
      (primes x (tupleProd a)).card+1 := by exact_mod_cast hcard
  have hlp : 0 < Real.log (lo x (tupleProd a)) := Real.log_pos (by linarith [hs.y_two])
  have hcardlog : ((primes x (tupleProd a)).card : ℝ)*Real.log (lo x (tupleProd a)) ≤
      mass x (tupleProd a) := by
    calc
      _ = ∑ h ∈ primes x (tupleProd a), Real.log (lo x (tupleProd a)) := by simp
      _ ≤ mass x (tupleProd a) := by
        apply Finset.sum_le_sum
        intro h hh
        have hhlo := (mem_intervalPrimes _ _ hy2 h).mp hh
        exact Real.log_le_log (by linarith [hs.y_two]) hhlo.2.1.le
  have he := mul_le_mul_of_nonneg_right (hdy.trans hcardR) hlp.le
  rw [div_mul_cancel₀ _ (ne_of_gt hlp)] at he
  nlinarith
lemma eventually_log_le_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, Real.log y ≤ c*y/2 := by
  filter_upwards [ModuliAuxScale.eventually_mul_log_le_rpow (by norm_num : (0 : ℝ)<1) (2/c)]
    with y hy
  rw [Real.rpow_one] at hy
  have ht := mul_le_mul_of_nonneg_left hy hc.le
  have he : c*((2/c)*Real.log y) = 2*Real.log y := by field_simp
  rw [he] at ht
  linarith
lemma eventually_mass_lower (hDy : Moduli.DyadicIn) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      (c/2)*lo x (tupleProd a) ≤ mass x (tupleProd a) := by
  obtain ⟨c,hc,y0,hdy⟩ := hDy
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (eventually_log_le_linear hc)
  have ht : Tendsto (fun x : ℝ => Real.exp (Real.log x/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_geometry N hκ B, ht.eventually (eventually_ge_atTop (max y0 Y))]
    with x hgeo hx a
  have hs := hgeo a
  exact mass_lower hs
    (hdy _ (((le_max_left _ _).trans hx).trans hs.y_lower))
    (hY _ (((le_max_right _ _).trans hx).trans hs.y_lower))
lemma Lw_nonneg (W0 : ℝ) (n : ℕ) : 0 ≤ Moduli.Lw W0 n := by
  unfold Moduli.Lw
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact div_nonneg (by positivity) (by linarith)
  · split_ifs <;> norm_num
lemma weightedModel_le {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) :
    weightedModel B x (tupleProd a) ≤ 2*Real.log x*model B x (tupleProd a) := by
  classical
  unfold Moduli2Tuple.weightedModel model
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h hh
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hhu := (mem_intervalPrimes _ _ hy2 h).mp hh
  have hl : Real.log (h : ℝ) ≤ 2*Real.log x :=
    (Real.log_le_log (by exact_mod_cast hhu.1.pos) hhu.2.2).trans hs.log_upper
  exact (mul_le_mul_of_nonneg_left hl (Lw_nonneg _ _)).trans_eq (mul_comm _ _)
theorem lower (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*(x/(tupleProd a : ℝ))/Real.log x ≤ model B x (tupleProd a) := by
  obtain ⟨E,hE,hsieve⟩ := sieve hAP hLower hBand N hκ B
  obtain ⟨c,hc,hmass⟩ := eventually_mass_lower hDy N hκ B
  have hsmall := ModuliModelAnalytic1506.eventually_cW_small B hBand hE
    (by positivity : 0 < c/16)
  have hfinal : ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      (c/16)*(x/(tupleProd a : ℝ))/Real.log x ≤ model B x (tupleProd a) := by
    filter_upwards [hsieve,hmass,hsmall] with x hx hm he a
    obtain ⟨hs,hsiev⟩ := hx a
    have hL : 0 < Real.log x := by linarith [hs.log_large]
    have hlo : 0 ≤ lo x (tupleProd a) := by linarith [hs.y_two]
    have hyy := lo_hi hs.x_pos.le (tuple_bounds a).1
    have hhi : 0 ≤ hi x (tupleProd a) := hlo.trans hyy.1
    have hcoef : E*cW B x*Real.log x^(-3 : ℝ) ≤ c/16 := by
      have hp : Real.log x^(-3 : ℝ) ≤ Real.log x^(-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs.log_large (by norm_num)
      exact (mul_le_mul_of_nonneg_left hp
        (mul_nonneg hE (ModuliSieveCore.cW_nonneg B x))).trans he
    have herr : E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        (c/8)*lo x (tupleProd a) := by
      have he1 := mul_le_mul_of_nonneg_right hcoef hhi
      have he2 := mul_le_mul_of_nonneg_left hyy.2.1 (show 0 ≤ c/16 by positivity)
      nlinarith only [he1,he2]
    have hmain : (c/8)*lo x (tupleProd a) ≤ weightedModel B x (tupleProd a) := by
      have hmx := hm a
      linarith
    have hwm := weightedModel_le hs
    have hlow : ((c/16)*lo x (tupleProd a))/Real.log x ≤ model B x (tupleProd a) := by
      apply (div_le_iff₀ hL).mpr
      nlinarith only [hmain,hwm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyy.2.2 (show 0 ≤ c/16 by positivity)) hL.le).trans hlow
  obtain ⟨X0,hX0⟩ := eventually_atTop.mp hfinal
  exact ⟨c/16,X0,by positivity,hX0⟩
theorem lower_normalized (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*x/((tupleProd a : ℝ)*Real.log x) ≤ model B x (tupleProd a) := by
  obtain ⟨m,X0,hm,hbound⟩ := lower hAP hLower hDy hBand N hκ B
  refine ⟨m,X0,hm,?_⟩
  intro x hx a
  simpa only [div_mul_eq_div_div, mul_div_assoc] using hbound x hx a
lemma primes_eq_bounded {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    primes x a = ((Icc 1 (⌊2*x⌋₊+2)).filter fun h : ℕ =>
      h.Prime ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x) := by
  classical
  ext h
  rw [interval_mem hx ha, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hh
    refine ⟨⟨hh.1.one_le,?_⟩,hh⟩
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hpu := hh.2.2
    rw [shift_cast] at hpu
    have hsmall : ((h-2 : ℕ) : ℝ) ≤ 2*x := by
      rw [Nat.cast_sub hh.1.two_le, Nat.cast_ofNat]
      nlinarith [mul_nonneg (sub_nonneg.mpr har) (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hfloor : h-2 ≤ ⌊2*x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ 2*x)).mpr hsmall
    omega
  · exact fun hh => hh.2
lemma model_eq_bounded {x B : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    model B x a = ∑ h ∈ ((Icc 1 (⌊2*x⌋₊+2)).filter fun h : ℕ =>
      h.Prime ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x),
      Moduli.Lw (W B x) (shift a h).toNat := by
  unfold model
  rw [primes_eq_bounded hx ha]
end Moduli2Tuple
end
section
namespace BCC.Residue
open Finset ModuliAuxSieve
set_option maxHeartbeats 1300000 in
lemma combine {d r : ℕ} (hc : d.Coprime 2) (hr : r.Coprime d) :
    ∃ b : ℕ, b.Coprime (4*d) ∧ ∀ p : ℕ,
      (p % 4 = 3 ∧ p % d = r % d) ↔ p % (4*d) = b % (4*d) := by
  have hcd : Nat.Coprime 4 d := by
    simpa using (hc.symm.pow_left 2)
  let b := Nat.chineseRemainder hcd 3 r
  have h1 : b.val.Coprime 4 := Nat.coprime_iff_gcd_eq_one.mpr
    (b.property.1.gcd_eq.trans (by decide))
  have h2 : b.val.Coprime d := Nat.coprime_iff_gcd_eq_one.mpr
    (b.property.2.gcd_eq.trans hr.gcd_eq_one)
  refine ⟨b.val, Nat.coprime_mul_iff_right.mpr ⟨h1,h2⟩, ?_⟩
  intro p
  change (p ≡ 3 [MOD 4] ∧ p ≡ r [MOD d]) ↔ p ≡ b.val [MOD 4*d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcd]
  exact ⟨fun h => ⟨h.1.trans b.property.1.symm,h.2.trans b.property.2.symm⟩,
    fun h => ⟨h.1.trans b.property.1,h.2.trans b.property.2⟩⟩
noncomputable def restricted (y₁ y₂ : ℝ) :=
  (intervalPrimes y₁ y₂).filter fun p => p % 4 = 3
set_option maxHeartbeats 1300000 in
theorem progression (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a d : ℕ), 1 ≤ d →
      Nat.Coprime d (a * 1) → Nat.Coprime d 2 →
      ∀ y₁ y₂ w : ℝ, 2 ≤ y₁ → y₁ ≤ y₂ → 0 < w →
        w ≤ Real.log y₁ → w ≤ Real.log y₂ →
        (∀ p ∈ intervalPrimes y₁ y₂, 0 ≤ ((a * p * 1 : ℕ) : ℤ) - 2) →
        (∀ p ∈ intervalPrimes y₁ y₂, ¬ p ∣ d) →
        |FundLemma.Ad
          ((restricted y₁ y₂).image fun p => (((a * p * 1 : ℕ) : ℤ) - 2).toNat)
          (fun n => ∑ p ∈ restricted y₁ y₂,
            if (((a * p * 1 : ℕ) : ℤ) - 2).toNat = n then Real.log (p : ℝ) else 0) d -
          ((∑ p ∈ intervalPrimes y₁ y₂, Real.log (p : ℝ)) / 2) / (d.totient : ℝ)| ≤
            2 * C * (d : ℝ) * y₂ * w ^ (-A) := by
  obtain ⟨C,hC,h⟩ := APIn_two_ended hAP A hA
  refine ⟨4*C,by positivity,?_⟩
  intro a d hd hcop hc y₁ y₂ w hy₁ hy₁₂ hw hw₁ hw₂ hpos hnd
  have hgcd : Int.gcd (d : ℤ) 2 = 1 := by simpa [Int.gcd] using hc.gcd_eq_one
  obtain ⟨r, _, hr, hres⟩ := exists_residue a 1 d 2 hd hcop hgcd
  obtain ⟨b,hb,he⟩ := combine hc hr
  have hcd : Nat.Coprime 4 d := by simpa using hc.symm.pow_left 2
  have hnd' : ∀ p ∈ intervalPrimes y₁ y₂, ¬ p ∣ 4*d := by
    intro p hp hpd
    have hpp := (mem_intervalPrimes _ _ (by linarith : 0 ≤ y₂) p).mp hp
    rcases hpp.1.dvd_mul.mp hpd with h4 | h'
    · have h2 := hpp.1.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using h4)
      have hl : 2 < p := by exact_mod_cast hy₁.trans_lt hpp.2.1
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by decide) h2)
    · exact hnd p hp h'
  have hset :
      (restricted y₁ y₂).filter (fun p => p % d = r % d) =
      (intervalPrimes y₁ y₂).filter (fun p => p % (4*d) = b % (4*d)) := by
    ext p
    simp only [restricted, mem_filter, and_assoc, he]
  have herr := h (4*d) b (by omega) hb y₁ y₂ w hy₁ hy₁₂ hw hw₁ hw₂
  rw [thetaCop_sub_eq_sum _ _ _ (by linarith) hy₁₂ hnd', Nat.totient_mul hcd,
    show Nat.totient 4 = 2 by decide, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat, div_mul_eq_div_div] at herr
  rw [Ad_shift_eq_residue_sum (restricted y₁ y₂) a 1 d r 2
    (fun p hp => hpos p (mem_filter.mp hp).1) hres, hset]
  exact herr.trans_eq (by ring)
end BCC.Residue
end
section
namespace BCC.Model
open Finset Filter ModuliPlan ModuliAuxSieve Moduli2Tuple
noncomputable def primes3 (x : ℝ) (a : ℕ) : Finset ℕ :=
  Residue.restricted (lo x a) (hi x a)
set_option maxHeartbeats 1300000 in
lemma mem_primes {x : ℝ} {a h : ℕ} (hh : h ∈ primes3 x a) :
    h ∈ primes x a := (Finset.mem_filter.mp hh).1
noncomputable def halfMass (x : ℝ) (a : ℕ) := mass x a / 2
set_option maxHeartbeats 1300000 in
lemma halfMass_nonneg (x : ℝ) (a : ℕ) : 0 ≤ halfMass x a :=
  div_nonneg (mass_nonneg x a) (by norm_num)
noncomputable def sift3 (x : ℝ) (a : ℕ) : Finset ℕ := (primes3 x a).image fun h => (shift a h).toNat
noncomputable def weight3 (x : ℝ) (a n : ℕ) : ℝ :=
  ∑ h ∈ primes3 x a, if (shift a h).toNat = n then Real.log (h : ℝ) else 0
noncomputable def model3 (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes3 x a, Moduli.Lw (W B x) (shift a h).toNat
noncomputable def weighted3 (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes3 x a, Moduli.Lw (W B x) (shift a h).toNat * Real.log (h : ℝ)
set_option maxHeartbeats 1300000 in
lemma Ad_even_zero3 {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {d : ℕ} (hd : 2 ∣ d) :
    FundLemma.Ad (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) d = 0 := by
  classical
  unfold sift3 weight3
  rw [Ad_image_fiber]
  apply Finset.sum_eq_zero
  intro h hh
  have hm := Finset.mem_filter.mp hh
  have hspos := shift_pos hs.x_pos.le (tuple_bounds a).1 (mem_primes hm.1)
  have hdiv := (dvd_toNat_iff d _ hspos.le).mp hm.2
  exact (shift_not_even hs (mem_primes hm.1) ((Int.natCast_dvd_natCast.mpr hd).trans hdiv)).elim
set_option maxHeartbeats 1300000 in
lemma pointwise_remainders3 (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a → ∀ d ∈ FundLemma.lvl (z B x) D,
      |FundLemma.Ad (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) d -
        halfMass x (tupleProd a) * FundLemma.gm g d| ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*(d : ℝ) := by
  obtain ⟨C,hC,herror⟩ := Residue.progression hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs d hd
  have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
  have hqz : ∀ q ∈ d.primeFactors, (q : ℝ) < z B x := (Finset.mem_filter.mp hd).2.2
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hLp : 0 < Real.log x/2 := by linarith [hs.log_large]
  by_cases h2 : 2 ∣ d
  · rw [gm_even hsq.ne_zero h2, Ad_even_zero3 hs h2]
    simp only [mul_zero, sub_self, abs_zero]
    positivity
  · have hcop : Nat.Coprime d (tupleProd a * 1) := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hqa
      have hqf := Nat.mem_primeFactors.mpr ⟨hq,hqd,hsq.ne_zero⟩
      exact small_not_dvd_tuple hs hq (hqz q hqf) (by simpa using hqa)
    have hc2 : Nat.Coprime d 2 := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hq2
      have hqeq := (Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one
      subst q
      exact h2 hqd
    have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hlog2 : Real.log x/2 ≤ Real.log (hi x (tupleProd a)) :=
      hs.log_lower.trans (Real.log_le_log (by linarith [hs.y_two]) hy12)
    have hno : ∀ h ∈ intervalPrimes (lo x (tupleProd a)) (hi x (tupleProd a)), ¬ h ∣ d := by
      intro h hh hhd
      have hhp := prime_above_z hs hh
      have hpf := Nat.mem_primeFactors.mpr ⟨hhp.1,hhd,hsq.ne_zero⟩
      exact not_lt_of_ge hhp.2.1.le (hqz h hpf)
    have he := herror (tupleProd a) d (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero)
      hcop hc2 (lo x (tupleProd a)) (hi x (tupleProd a)) (Real.log x/2)
      hs.y_two hy12 (by linarith [hs.log_large]) hs.log_lower hlog2
      (by intro h hh; simpa [shift] using (shift_pos hs.x_pos.le (tuple_bounds a).1 hh).le) hno
    rw [gm_odd hsq h2, ← div_eq_mul_one_div]
    unfold sift3 weight3 halfMass mass
    simpa only [primes3, primes, shift, mul_one, mul_assoc, mul_left_comm, mul_comm] using he
set_option maxHeartbeats 1300000 in
lemma remainder_bound3 (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a →
      FundLemma.Rem (sift3 x (tupleProd a)) (weight3 x (tupleProd a))
        (halfMass x (tupleProd a)) g (z B x) D ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*D^(2 : ℕ) := by
  obtain ⟨C,hC,he⟩ := pointwise_remainders3 hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs
  apply Rem_le_mul_sq
  · have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
    exact mul_nonneg (mul_nonneg (by positivity) hy2) (Real.rpow_nonneg (by linarith [hs.log_large]) _)
  · exact he N κ B x D a hs
set_option maxHeartbeats 1300000 in
lemma weight_nonneg3 (x : ℝ) (a n : ℕ) : 0 ≤ weight3 x a n := by
  apply fiberWeight_nonneg
  exact fun h hh => interval_log_nonneg _ _ h (mem_primes hh)
set_option maxHeartbeats 1300000 in
lemma weightedModel_eq3 {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) (hW : 0 ≤ W B x) :
    weighted3 B x (tupleProd a) =
      cW B x*FundLemma.S (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) (z B x) := by
  classical
  unfold sift3 weight3
  rw [S_image_fiber, Finset.sum_filter, Finset.mul_sum]
  unfold weighted3
  apply Finset.sum_congr rfl
  intro h hh
  have hn : (shift (tupleProd a) h).toNat ≠ 0 := by
    have ht := shift_pos hs.x_pos.le (tuple_bounds a).1 (mem_primes hh)
    omega
  have he := ModuliSieveCore.rough_iff B x hW _ hn
  have hc : (∏ q ∈ (Icc 1 ⌊W B x⌋₊).filter Nat.Prime,
      (q : ℝ)/((q : ℝ)-1)) = cW B x := by simp [cW, Moduli.Lw]
  rw [Moduli.Lw, hc]
  simp only [he]
  split_ifs <;> simp_all
set_option maxHeartbeats 1300000 in
theorem sieve3 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hBand : Moduli.BandEst)
    (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      Geometry N κ B x a ∧
      halfMass x (tupleProd a)/2 - E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        weighted3 B x (tupleProd a) := by
  obtain ⟨Ks,hKs,hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  obtain ⟨C,hC,hRem⟩ := remainder_bound3 hAP (apExponent Ks B) (apExponent_pos hKs B)
  let E : ℝ := 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_geometry N hκ B, ModuliModelAnalytic1506.eventually_logW B]
    with x hgeo hlogW a
  have hs := hgeo a
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hz : 2 ≤ (z B x : ℝ) := by
    unfold z
    push_cast
    linarith [Nat.lt_floor_add_one (W B x), hlogW.1]
  have hR := hRem N κ B x (sieveD Ks B x) a hs
  have hRb : FundLemma.Rem (sift3 x (tupleProd a)) (weight3 x (tupleProd a))
      (halfMass x (tupleProd a)) g (z B x) (sieveD Ks B x) ≤
        E*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left (ap_budget hKs hs.log_large (B := B))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hy2)
    dsimp [E]
    calc
      _ ≤ (2*C*hi x (tupleProd a)*(Real.log x/2)^(-apExponent Ks B))*(sieveD Ks B x)^2 := hR
      _ ≤ 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
        nlinarith only [hb]
  have hX := halfMass_nonneg x (tupleProd a)
  have hLow := ModuliSieveCore.lower_half hLower hKs hz g
    (fun q hq => g_admissible ((ModuliAux.mem_primesLT_iff _ q).mp hq).1)
    (hdim g g_two (fun q _ hq => g_le hq) (z B x) hz)
    (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) (halfMass x (tupleProd a))
    (fun n _ => weight_nonneg3 x (tupleProd a) n) hX
  have hc := ModuliSieveCore.cW_nonneg B x
  have hV : 1 ≤ cW B x*FundLemma.V g (z B x) := by
    rw [g_eq_density]
    exact ModuliSieveCore.cW_mul_V B x hlogW.1 1 2
  have he := weightedModel_eq3 hs (by linarith [hlogW.1])
  have hf := ModuliSieveCombine.combine (halfMass x (tupleProd a)) (FundLemma.V g (z B x))
    (cW B x) (FundLemma.Rem (sift3 x (tupleProd a)) (weight3 x (tupleProd a))
      (halfMass x (tupleProd a)) g (z B x) (sieveD Ks B x))
    (FundLemma.S (sift3 x (tupleProd a)) (weight3 x (tupleProd a)) (z B x))
    (E*hi x (tupleProd a)*Real.log x^(-3 : ℝ)) hc hX hV hLow hRb
  refine ⟨hs,?_⟩
  rw [he]
  convert hf using 1
  ring
set_option maxHeartbeats 1300000 in
lemma weightedModel_le3 {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) :
    weighted3 B x (tupleProd a) ≤ 2*Real.log x*model3 B x (tupleProd a) := by
  classical
  unfold weighted3 model3
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h hh
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hhu := (mem_intervalPrimes _ _ hy2 h).mp (mem_primes hh)
  have hl : Real.log (h : ℝ) ≤ 2*Real.log x :=
    (Real.log_le_log (by exact_mod_cast hhu.1.pos) hhu.2.2).trans hs.log_upper
  exact (mul_le_mul_of_nonneg_left hl (Lw_nonneg _ _)).trans_eq (mul_comm _ _)
set_option maxHeartbeats 1300000 in
theorem lower3 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*(x/(tupleProd a : ℝ))/Real.log x ≤ model3 B x (tupleProd a) := by
  obtain ⟨E,hE,hsieve⟩ := sieve3 hAP hLower hBand N hκ B
  obtain ⟨c,hc,hmass⟩ := eventually_mass_lower hDy N hκ B
  have hsmall := ModuliModelAnalytic1506.eventually_cW_small B hBand hE
    (by positivity : 0 < c/32)
  have hfinal : ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      (c/32)*(x/(tupleProd a : ℝ))/Real.log x ≤ model3 B x (tupleProd a) := by
    filter_upwards [hsieve,hmass,hsmall] with x hx hm he a
    obtain ⟨hs,hsiev⟩ := hx a
    have hL : 0 < Real.log x := by linarith [hs.log_large]
    have hlo : 0 ≤ lo x (tupleProd a) := by linarith [hs.y_two]
    have hyy := lo_hi hs.x_pos.le (tuple_bounds a).1
    have hhi : 0 ≤ hi x (tupleProd a) := hlo.trans hyy.1
    have hcoef : E*cW B x*Real.log x^(-3 : ℝ) ≤ c/32 := by
      have hp : Real.log x^(-3 : ℝ) ≤ Real.log x^(-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs.log_large (by norm_num)
      exact (mul_le_mul_of_nonneg_left hp
        (mul_nonneg hE (ModuliSieveCore.cW_nonneg B x))).trans he
    have herr : E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        (c/16)*lo x (tupleProd a) := by
      have he1 := mul_le_mul_of_nonneg_right hcoef hhi
      have he2 := mul_le_mul_of_nonneg_left hyy.2.1 (show 0 ≤ c/32 by positivity)
      nlinarith only [he1,he2]
    have hmain : (c/16)*lo x (tupleProd a) ≤ weighted3 B x (tupleProd a) := by
      have hmx := hm a
      unfold halfMass at hsiev
      linarith
    have hwm := weightedModel_le3 hs
    have hlow : ((c/32)*lo x (tupleProd a))/Real.log x ≤ model3 B x (tupleProd a) := by
      apply (div_le_iff₀ hL).mpr
      nlinarith only [hmain,hwm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyy.2.2 (show 0 ≤ c/32 by positivity)) hL.le).trans hlow
  obtain ⟨X0,hX0⟩ := eventually_atTop.mp hfinal
  exact ⟨c/32,X0,by positivity,hX0⟩
set_option maxHeartbeats 1300000 in
theorem lower_normalized3 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*x/((tupleProd a : ℝ)*Real.log x) ≤ model3 B x (tupleProd a) := by
  obtain ⟨m,X0,hm,hbound⟩ := lower3 hAP hLower hDy hBand N hκ B
  refine ⟨m,X0,hm,?_⟩
  intro x hx a
  simpa only [div_mul_eq_div_div, mul_div_assoc] using hbound x hx a
set_option maxHeartbeats 1300000 in
lemma model_eq {x B : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    model3 B x a =
    ∑ h ∈ (Icc 1 (⌊2*x⌋₊+2)).filter (fun h : ℕ =>
      h.Prime ∧ h % 4 = 3 ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x),
      Moduli.Lw (W B x) (shift a h).toNat := by
  apply sum_congr _ fun _ _ => rfl
  change (primes x a).filter (fun h => h % 4 = 3) = _
  rw [primes_eq_bounded hx ha]
  ext h
  simp only [mem_filter]
  tauto
set_option maxHeartbeats 1300000 in
theorem h2 (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) : LowerSieve := by
  intro N B
  obtain ⟨m,X0,hm,hbound⟩ := lower_normalized3 hAP hLower hDy hBand N
    (by norm_num : (0:ℝ) < 1) B
  refine ⟨m,hm,?_⟩
  filter_upwards [eventually_ge_atTop X0, eventually_ge_atTop (0:ℝ)] with x hx hx0
  have hw : w N 1 x = fun i : Fin (N+1) => Real.log x ^ (1/10:ℝ) * (16:ℝ)^i.val := by
    funext i
    norm_num [w,k]
  have hv : ∀ a : Tuples N 1 x, m*x/((tupleProd a : ℝ)*Real.log x) ≤
      ∑ h ∈ (Icc 1 (⌊2*x⌋₊+2)).filter (fun h : ℕ =>
        h.Prime ∧ h % 4 = 3 ∧ x < (shift (tupleProd a) h : ℝ) ∧ (shift (tupleProd a) h : ℝ) ≤ 2*x),
        Moduli.Lw (W B x) (shift (tupleProd a) h).toNat := by
    intro a
    exact (hbound x hx a).trans_eq (model_eq hx0 (tuple_bounds a).1)
  unfold Tuples tupleProd at hv
  rw [hw] at hv
  exact hv
end BCC.Model
end
section
namespace PrimesAPJob
open Finset
def PsiNP : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
    χ.conductor ≠ 1 → ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
        C * (q : ℝ) * x * Real.log x ^ (-A)
noncomputable def thetaAP (d r : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ p % d = r % d), Real.log (p : ℝ)
noncomputable def thetaCop (d : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ d), Real.log (p : ℝ)
def APBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d → ∀ y : ℝ, 2 ≤ y →
    |thetaAP d r y - thetaCop d y / (d.totient : ℝ)| ≤ C * (d : ℝ) * y * Real.log y ^ (-A)
lemma sqrt_absorb (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 2 ≤ y →
      Real.sqrt y ≤ K * y * Real.log y ^ (-A) := by
  let ε : ℝ := 1 / (2 * A)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨(ε ^ A)⁻¹, by positivity, ?_⟩
  intro y hy
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hεA : ε * A = 1 / 2 := by dsimp [ε]; field_simp
  have hp : Real.log y ^ A ≤ Real.sqrt y / ε ^ A := by
    have h := Real.rpow_le_rpow hlog.le (Real.log_le_rpow_div hy0 hε) hA.le
    rw [Real.div_rpow (Real.rpow_nonneg hy0 _) hε.le, ← Real.rpow_mul hy0,
      hεA, ← Real.sqrt_eq_rpow] at h
    exact h
  have hm : Real.sqrt y * Real.log y ^ A ≤ y / ε ^ A := by
    calc
      _ ≤ Real.sqrt y * (Real.sqrt y / ε ^ A) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
      _ = y / ε ^ A := by rw [← mul_div_assoc, Real.mul_self_sqrt hy0]
  calc
    Real.sqrt y = (Real.sqrt y * Real.log y ^ A) / Real.log y ^ A := by
      rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hlog _).ne']
    _ ≤ (y / ε ^ A) / Real.log y ^ A := div_le_div_of_nonneg_right hm (by positivity)
    _ = (ε ^ A)⁻¹ * y * Real.log y ^ (-A) := by
      rw [Real.rpow_neg hlog.le]; ring
lemma twist_prime_error (d : ℕ) (χ : DirichletCharacter ℂ d) (y : ℝ) :
    ‖(∑ n ∈ Icc 1 ⌊y⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ))‖ ≤
        Chebyshev.psi y - Chebyshev.theta y := by
  classical
  have hs : Ioc 0 ⌊y⌋₊ = Icc 1 ⌊y⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, hs, sum_filter, sum_filter,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  by_cases hp : n.Prime
  · simp only [hp, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self,
      norm_zero, ite_false, not_true_eq_false, le_refl]
  · simp only [hp, ite_false, sub_zero, not_false_eq_true, ite_true, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
    exact mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      (χ.norm_le_one _)
lemma character_average_bound (d r : ℕ) (hd : 1 ≤ d) (hr : Nat.Coprime r d)
    (s : Finset ℕ) (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ s, χ n * (a n : ℂ)‖ ≤ B) :
    |(∑ n ∈ s.filter (fun n => n % d = r % d), a n) -
      (∑ n ∈ s.filter (fun n => Nat.Coprime n d), a n) / (d.totient : ℝ)| ≤ B := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hu : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hr
  have huinv : IsUnit ((r : ZMod d)⁻¹) := by
    rw [← hu.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  have hφ : (0 : ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hφC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  let T : DirichletCharacter ℂ d → ℂ := fun χ => ∑ n ∈ s, χ n * (a n : ℂ)
  have hprincipal : T 1 = ((∑ n ∈ s.filter (fun n => Nat.Coprime n d), a n : ℝ) : ℂ) := by
    dsimp [T]
    push_cast
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hc : Nat.Coprime n d
    · rw [if_pos hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hc), one_mul]
    · rw [if_neg hc, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n d).mp hc),
        zero_mul]
  have htotal : (∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d)⁻¹ * T χ) =
      (d.totient : ℂ) * ((∑ n ∈ s.filter (fun n => n % d = r % d), a n : ℝ) : ℂ) := by
    dsimp [T]
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    push_cast
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro n _
    have he : (r : ZMod d) = (n : ZMod d) ↔ n % d = r % d := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact eq_comm
    by_cases hn : n % d = r % d <;> simp [he, hn]
  have hmain : (d.totient : ℂ) *
      (((∑ n ∈ s.filter (fun n => n % d = r % d), a n) -
        (∑ n ∈ s.filter (fun n => Nat.Coprime n d), a n) / (d.totient : ℝ) : ℝ) : ℂ) =
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)), χ (r : ZMod d)⁻¹ * T χ := by
    rw [sum_erase_eq_sub (mem_univ _), htotal, MulChar.one_apply huinv, one_mul,
      hprincipal]
    push_cast
    field_simp
  have hcardle : (univ.erase (1 : DirichletCharacter ℂ d)).card ≤ d.totient := by
    simpa only [card_univ, hcard] using
      (card_erase_le (s := (univ : Finset (DirichletCharacter ℂ d))) (a := 1))
  have hnorm : ‖∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)),
      χ (r : ZMod d)⁻¹ * T χ‖ ≤ (d.totient : ℝ) * B := by
    calc
      _ ≤ ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)),
          ‖χ (r : ZMod d)⁻¹ * T χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)), B := by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
          (ht χ (mem_erase.mp hχ).1)
      _ = ((univ.erase (1 : DirichletCharacter ℂ d)).card : ℝ) * B := by simp
      _ ≤ (d.totient : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardle) hB
  rw [← hmain, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact (mul_le_mul_iff_right₀ hφ).mp (by simpa only [mul_comm] using hnorm)
theorem apBody : PsiNP → APBody := by
  intro h A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨H, hH0, hH⟩ := sqrt_absorb A hA
  refine ⟨max C 0 + max K 0 * H, ?_⟩
  intro d r hd hr y hy
  have : NeZero d := ⟨by omega⟩
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  let scale : ℝ := (d : ℝ) * y * Real.log y ^ (-A)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hscale1 : y * Real.log y ^ (-A) ≤ scale := by
    calc
      _ = 1 * (y * Real.log y ^ (-A)) := (one_mul _).symm
      _ ≤ (d : ℝ) * (y * Real.log y ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
      _ = scale := by dsimp [scale]; ring
  have hE : Chebyshev.psi y - Chebyshev.theta y ≤ (max K 0 * H) * scale := by
    calc
      _ ≤ K * Real.sqrt y := hK y
      _ ≤ max K 0 * Real.sqrt y :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max K 0 * (H * y * Real.log y ^ (-A)) :=
        mul_le_mul_of_nonneg_left (hH y hy) (le_max_right _ _)
      _ = (max K 0 * H) * (y * Real.log y ^ (-A)) := by ring
      _ ≤ (max K 0 * H) * scale :=
        mul_le_mul_of_nonneg_left hscale1 (by positivity)
  have htw : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)‖ ≤
        (max C 0 + max K 0 * H) * scale := by
    intro χ hχ
    let M : ℂ := ∑ n ∈ Icc 1 ⌊y⌋₊,
      χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
    let P : ℂ := ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime,
      χ p * (Real.log (p : ℝ) : ℂ)
    have hM : ‖M‖ ≤ max C 0 * scale := by
      calc
        _ ≤ C * scale := by
          simpa only [M, scale, mul_assoc] using
            hC d χ hd (fun hc => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc)) y hy
        _ ≤ max C 0 * scale :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hscale
    have hMP : ‖M - P‖ ≤ (max K 0 * H) * scale :=
      (twist_prime_error d χ y).trans hE
    have htri : ‖P‖ ≤ ‖M‖ + ‖M - P‖ := by
      calc
        ‖P‖ = ‖M - (M - P)‖ := by congr 1; abel
        _ ≤ ‖M‖ + ‖M - P‖ := norm_sub_le _ _
    exact htri.trans ((add_le_add hM hMP).trans_eq (by ring))
  have havg := character_average_bound d r hd hr ((Icc 1 ⌊y⌋₊).filter Nat.Prime)
    (fun p => Real.log (p : ℝ)) ((max C 0 + max K 0 * H) * scale) (by positivity) htw
  have hcop : ((Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun p => Nat.Coprime p d) =
      (Icc 1 ⌊y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ d) := by
    rw [filter_filter]
    apply filter_congr
    intro p _
    exact and_congr_right fun hp => hp.coprime_iff_not_dvd
  rw [hcop, filter_filter] at havg
  simpa only [thetaAP, thetaCop, scale, mul_assoc] using havg
theorem theta_pin :
    thetaAP 4 3 11 = Real.log 3 + Real.log 7 + Real.log 11 ∧
    thetaAP 4 7 (21 / 2) = Real.log 3 + Real.log 7 ∧
    thetaAP 1 0 3 = Real.log 2 + Real.log 3 ∧
    thetaCop 6 7 = Real.log 5 + Real.log 7 ∧
    thetaCop 1 3 = Real.log 2 + Real.log 3 := by
  have h11 : (Icc 1 11).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 % 4) =
      {3, 7, 11} := by decide
  have h10 : (Icc 1 10).filter (fun p : ℕ => p.Prime ∧ p % 4 = 7 % 4) =
      {3, 7} := by decide
  have h3 : (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ p % 1 = 0 % 1) =
      {2, 3} := by decide
  have hc7 : (Icc 1 7).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 6) =
      {5, 7} := by decide
  have hc3 : (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 1) =
      {2, 3} := by decide
  have hf : ⌊(21 / 2 : ℝ)⌋₊ = 10 := by
    apply Nat.floor_eq_iff (by norm_num) |>.2
    norm_num
  simp only [thetaAP, thetaCop, hf,
    show ⌊(11 : ℝ)⌋₊ = 11 by norm_num,
    show ⌊(3 : ℝ)⌋₊ = 3 by norm_num,
    show ⌊(7 : ℝ)⌋₊ = 7 by norm_num,
    h11, h10, h3, hc7, hc3]
  norm_num [Finset.sum_insert, Finset.sum_singleton, add_assoc]
end PrimesAPJob
end
section
namespace Band
noncomputable def Vsum (c w : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p
def VsumPins : Prop :=
  (∀ c w : ℝ, Vsum c w =
      ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p) ∧
  (∀ c w : ℝ, ∀ p : ℕ,
      p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
        p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {3, 5, 7}) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 5 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {7, 11, 13, 17, 19, 23}) ∧
  Vsum 2 (Real.log 5) ≠ 0 ∧
  Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 ∧
  Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 ∧
  (∀ c w : ℝ, c * w ≤ w → Vsum c w = 0) ∧
  (∀ c w : ℝ, 0 ≤ Vsum c w) ∧
  Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7
end Band
end
section
namespace Band
theorem mem_band (c w : ℝ) (p : ℕ) :
    p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
      p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.exp_pos _).le]
  tauto
theorem pin2 : ∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {3, 5, 7} := by
  rintro c w rfl rfl
  have h7 : Real.exp (2 * (Real.log 7 / 2)) = 7 := by
    rw [show (2 : ℝ) * (Real.log 7 / 2) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have he2 : Real.exp (Real.log 7 / 2) * Real.exp (Real.log 7 / 2) = 7 := by
    rw [← Real.exp_add, show Real.log 7 / 2 + Real.log 7 / 2 = Real.log 7 by ring,
      Real.exp_log (by norm_num)]
  have hepos : 0 < Real.exp (Real.log 7 / 2) := Real.exp_pos _
  have hlo : (2 : ℝ) < Real.exp (Real.log 7 / 2) := by nlinarith
  have hhi : Real.exp (Real.log 7 / 2) < 3 := by nlinarith
  ext p
  rw [mem_band, h7]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp7 : p ≤ 7 := by exact_mod_cast h2
    have hp3 : 3 ≤ p := by
      by_contra h
      push Not at h
      have : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp h
      linarith
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
theorem pin3 : ∀ c w : ℝ, c = 2 → w = Real.log 5 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {7, 11, 13, 17, 19, 23} := by
  rintro c w rfl rfl
  have h5 : Real.exp (Real.log 5) = 5 := Real.exp_log (by norm_num)
  have h25 : Real.exp (2 * Real.log 5) = 25 := by
    rw [two_mul, Real.exp_add, h5]; norm_num
  ext p
  rw [mem_band, h5, h25]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp25 : p ≤ 25 := by exact_mod_cast h2
    have hp5 : 5 < p := by exact_mod_cast h1
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
theorem val_log7 : Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 := by
  rw [Vsum, pin2 2 (Real.log 7 / 2) rfl rfl]
  simp
  norm_num
theorem val_log5 :
    Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 := by
  rw [Vsum, pin3 2 (Real.log 5) rfl rfl]
  simp
  norm_num
theorem nonvac : Vsum 2 (Real.log 5) ≠ 0 := by
  rw [val_log5]; norm_num
theorem empty_band (c w : ℝ) (h : c * w ≤ w) : Vsum c w = 0 := by
  rw [Vsum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_band] at hp
  obtain ⟨_, h1, h2⟩ := hp
  have : Real.exp (c * w) ≤ Real.exp w := Real.exp_le_exp.mpr h
  exfalso
  linarith
theorem nonneg (c w : ℝ) : 0 ≤ Vsum c w :=
  Finset.sum_nonneg (fun p _ => by positivity)
theorem val_neg : Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 := by
  have h7 : Real.exp ((-2) * (-(Real.log 7 / 2))) = 7 := by
    rw [show (-2 : ℝ) * (-(Real.log 7 / 2)) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have hlt : Real.exp (-(Real.log 7 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 7)
    linarith
  have hset : (Finset.range (⌊Real.exp ((-2) * (-(Real.log 7 / 2)))⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (-(Real.log 7 / 2)) < (p : ℝ)) = {2, 3, 5, 7} := by
    ext p
    rw [mem_band, h7]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have hp7 : p ≤ 7 := by exact_mod_cast h2
      interval_cases p <;> revert hp <;> norm_num
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
  rw [Vsum, hset]
  simp
  norm_num
theorem vsumPins : VsumPins :=
  ⟨fun _ _ => rfl, mem_band, pin2, pin3, nonvac, val_log7, val_log5, empty_band, nonneg, val_neg⟩
end Band
end
noncomputable section
namespace MertensV3
def primeLogSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)
def primePowerLogSum (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)
def CorePins : Prop :=
  (∀ x : ℝ, primeLogSum x =
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) ∧
  (∀ x : ℝ, primePowerLogSum x =
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)) ∧
  Real.log (0 : ℝ) = 0 ∧
  Real.log (1 : ℝ) = 0 ∧
  (1 : ℝ) / 0 = 0 ∧
  ⌊(0 : ℝ)⌋₊ = 0 ∧
  ⌊(1 : ℝ)⌋₊ = 1 ∧
  (∀ x : ℝ, x ≤ 0 → ⌊x⌋₊ = 0) ∧
  (∀ x : ℝ, x < 2 → primeLogSum x = 0 ∧ primePowerLogSum x = 0) ∧
  ArithmeticFunction.vonMangoldt 0 = 0 ∧
  ArithmeticFunction.vonMangoldt 1 = 0 ∧
  ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 4 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 6 = 0 ∧
  primeLogSum 2 = Real.log 2 / 2 ∧
  primePowerLogSum 2 = Real.log 2 / 2 ∧
  primeLogSum 4 = Real.log 2 / 2 + Real.log 3 / 3 ∧
  primePowerLogSum 4 = 3 * Real.log 2 / 4 + Real.log 3 / 3 ∧
  Real.log (Nat.factorial 0 : ℝ) = 0 ∧
  Real.log (Nat.factorial 0 : ℝ) / (0 : ℝ) = 0
end MertensV3
end
section
namespace MertensV3
def FactorialBounds : Prop :=
  CorePins ∧ ∀ n : ℕ, 1 ≤ n →
    |Real.log (Nat.factorial n : ℝ) / (n : ℝ) - Real.log (n : ℝ)| ≤ 1
end MertensV3
end
noncomputable section
namespace MertensV3
def primeCorrection (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n,
    Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
def CorrectionPins : Prop :=
  CorePins ∧
  (∀ n : ℕ, primeCorrection n =
    ∑ p ∈ Nat.primesLE n,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ∧
  primeCorrection 0 = 0 ∧
  primeCorrection 1 = 0 ∧
  primeCorrection 2 = Real.log 2 / 2 ∧
  primeCorrection 4 = Real.log 2 / 2 + Real.log 3 / 6 ∧
  (∀ n : ℕ, ∀ p ∈ Nat.primesLE n,
    0 < (p : ℝ) * ((p : ℝ) - 1))
end MertensV3
end
section
namespace MertensV3
def LegendreComparison : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    (n : ℝ) * primeLogSum (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * primeLogSum (n : ℝ) + (n : ℝ) * primeCorrection n
end MertensV3
end
section
namespace MertensV3
def CorrectionBound : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    0 ≤ primeCorrection n ∧ primeCorrection n ≤ 2
end MertensV3
end
section
namespace MertensV3
def First : Prop :=
  CorePins ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |primeLogSum x - Real.log x| ≤ C
end MertensV3
end
section
namespace MertensV3
theorem first_of (h7 : FactorialBounds) (h17 : LegendreComparison) (h19 : CorrectionBound) :
    First := by
  refine ⟨h7.1, 4, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hA : primeLogSum x = primeLogSum (⌊x⌋₊ : ℝ) := by
    simp only [primeLogSum, Nat.floor_natCast]
  rw [hA]
  set n := ⌊x⌋₊ with hn
  have ha : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hLo, hUp⟩ := h17.2 n
  have hF := h7.2 n (by omega)
  have hT := (h19.2 n).2
  have hθ := Chebyshev.theta_le_log4_mul_x ha.le
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le] at hF
  obtain ⟨hF1, hF2⟩ := hF
  have hupper : (n : ℝ) * (primeLogSum n - Real.log n) ≤ (n : ℝ) * (1 + Real.log 4) := by
    nlinarith
  have hlower : (n : ℝ) * (-3) ≤ (n : ℝ) * (primeLogSum n - Real.log n) := by
    nlinarith
  have hU' : primeLogSum n - Real.log n ≤ 1 + Real.log 4 := le_of_mul_le_mul_left hupper ha
  have hL' : -3 ≤ primeLogSum n - Real.log n := le_of_mul_le_mul_left hlower ha
  have hlog1 : Real.log n ≤ Real.log x := Real.log_le_log ha hnx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  rw [abs_le]
  constructor <;> linarith
end MertensV3
end
section
namespace MertensV3
theorem factorialBounds_of (h3 : CorePins) : FactorialBounds := by
  refine ⟨h3, fun n hn => ?_⟩
  have ha : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hU : Real.log (Nat.factorial n : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow n)
  have hL : (n : ℝ) * Real.log n - Real.log (Nat.factorial n : ℝ) ≤ n := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) ha.le n
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
    exact h'
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le]
  constructor <;> linarith
end MertensV3
end
section
namespace MertensV3
theorem correctionPins_of (hcore : CorePins) : CorrectionPins := by
  refine ⟨hcore, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [primeCorrection]
  · simp [primeCorrection]
  · have h : Nat.primesLE 2 = {2} := by decide
    norm_num [primeCorrection, h]
  · have h : Nat.primesLE 4 = {2, 3} := by decide
    norm_num [primeCorrection, h]
  · intro n p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    exact mul_pos (by linarith) (by linarith)
end MertensV3
end
section
namespace MertensV3
open Finset
lemma telescope_step (a : ℝ) (ha : 1 ≤ a) :
    Real.log (a + 1) / ((a + 1) * (a + 1 - 1)) ≤
      (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hd : Real.log (a + 1) - Real.log a ≤ 1 / a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (a + 1) / a by positivity)
    rw [Real.log_div ha1.ne' ha0.ne'] at h
    have e : (a + 1) / a - 1 = 1 / a := by field_simp; ring
    linarith
  have hd' : a * (Real.log (a + 1) - Real.log a) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hd ha0.le
    rwa [mul_one_div_cancel ha0.ne'] at h
  have hd0 : 0 ≤ Real.log (a + 1) - Real.log a := by
    have := Real.log_le_log ha0 (by linarith : a ≤ a + 1)
    linarith
  have e : (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1)
      - Real.log (a + 1) / ((a + 1) * (a + 1 - 1))
      = (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) := by
    have : a + 1 - 1 = a := by ring
    rw [this]
    field_simp
    ring
  have hnum : 0 ≤ 2 - (a + 1) * (Real.log (a + 1) - Real.log a) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hd0]
  have : 0 ≤ (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) :=
    div_nonneg hnum (by positivity)
  linarith
lemma primeCorrection_succ_le (n : ℕ) :
    primeCorrection (n + 1) ≤ primeCorrection n +
      Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
  have hterm : 0 ≤ Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    apply div_nonneg (Real.log_nonneg (by linarith))
    have : (n : ℝ) + 1 - 1 = n := by ring
    rw [this]
    positivity
  unfold primeCorrection
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, Finset.range_add_one,
    Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    push_cast
    linarith
  · linarith
lemma primeCorrection_add_g_le (n : ℕ) (hn : 1 ≤ n) :
    primeCorrection n + (Real.log n + 2) / n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [primeCorrection, Nat.primesLE_one]
  | succ m hm ih =>
    have h1 := primeCorrection_succ_le m
    have h2 := telescope_step (m : ℝ) (by exact_mod_cast hm)
    push_cast
    linarith
theorem correctionBound_of (h16 : CorrectionPins) : CorrectionBound := by
  refine ⟨h16, fun n => ⟨?_, ?_⟩⟩
  · unfold primeCorrection
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [primeCorrection, Nat.primesLE_zero]
    · have h := primeCorrection_add_g_le n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hg : 0 ≤ (Real.log n + 2) / n :=
        div_nonneg (by linarith [Real.log_nonneg hn']) (by linarith)
      linarith
end MertensV3
end
section
namespace MertensV3
open Finset
lemma not_isPrimePow_six : ¬ IsPrimePow (6 : ℕ) := by
  intro h
  have h23 : Nat.Coprime 2 3 := by norm_num
  have := (h23.isPrimePow_dvd_mul h).1 (by norm_num)
  omega
lemma vonMangoldt_three : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
  norm_num
lemma vonMangoldt_two : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num
lemma vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), vonMangoldt_two]
theorem corePins : CorePins := by
  refine ⟨fun _ => rfl, fun _ => rfl, Real.log_zero, Real.log_one, div_zero 1,
    Nat.floor_zero, Nat.floor_one, fun _ hx => Nat.floor_of_nonpos hx, ?_,
    ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
    vonMangoldt_two, vonMangoldt_four,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.2 not_isPrimePow_six, ?_, ?_, ?_, ?_, ?_,
    div_zero _⟩
  ·
    intro x hx
    have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
    obtain h0 | h1 : ⌊x⌋₊ = 0 ∨ ⌊x⌋₊ = 1 := by omega
    · simp [primeLogSum, primePowerLogSum, h0, Nat.primesLE_zero]
    · simp [primeLogSum, primePowerLogSum, h1, Nat.primesLE_one]
  ·
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  ·
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two]
    norm_num
  ·
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  ·
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two,
      vonMangoldt_three, vonMangoldt_four]
    push_cast
    ring
  ·
    simp
end MertensV3
end
section
open Finset
namespace MertensV3
lemma exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith
lemma exponent_upper (n p : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  calc
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hp n
    _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [hcast]
example : Real.log (Nat.factorial 0 : ℝ) = 0 := by simp
example : Real.log (Nat.factorial 1 : ℝ) = 0 := by simp
end MertensV3
end
section
open Finset
namespace MertensV3
lemma log_factorial_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp
lemma correction_split (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / ((p : ℝ) - 1) * Real.log p =
      (n : ℝ) * (Real.log p / p) +
        (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp
  <;> ring
theorem legendreComparison_of (hcorr : CorrectionPins) : LegendreComparison := by
  refine ⟨hcorr, fun n => ?_⟩
  have hsum := log_factorial_primes n
  have ha : primeLogSum (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p := by
    simp [primeLogSum]
  have ht : Chebyshev.theta (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log n
  constructor
  · rw [ha, ht, hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have h := mul_le_mul_of_nonneg_right (exponent_lower n p hprime) hlog
    convert h using 1 <;> ring
  · rw [hsum, ha, primeCorrection, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      (n.factorial.factorization p : ℝ) * Real.log p ≤
          (n : ℝ) / ((p : ℝ) - 1) * Real.log p :=
        mul_le_mul_of_nonneg_right (exponent_upper n p hprime) hlog
      _ = _ := correction_split n p hprime
end MertensV3
end
section
namespace MertensV3
def PartialSummation : Prop :=
  Band.VsumPins ∧ CorePins ∧
  (First → ∃ C : ℝ, 0 ≤ C ∧
    ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ C / w)
end MertensV3
end
section
open Real MeasureTheory Finset
namespace MertensV3.Transfer
noncomputable def cM (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0
theorem primeLogSum_eq_sum_Icc (x : ℝ) :
    MertensV3.primeLogSum x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, cM k := by
  unfold MertensV3.primeLogSum cM
  rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
theorem vsum_eq_abel_lhs (c w : ℝ) :
    Band.Vsum c w =
      ∑ k ∈ Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊, (Real.log k)⁻¹ * cM k := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hset : (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))
      = (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
      Nat.floor_lt ha]
    tauto
  unfold Band.Vsum
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold cM
  split_ifs with hp
  · have hk : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
    have hl : Real.log k ≠ 0 := (Real.log_pos hk).ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  · simp
theorem abel_band (c w : ℝ) (hc : 1 ≤ c) (hw : 0 < w) :
    Band.Vsum c w = (c * w)⁻¹ * MertensV3.primeLogSum (Real.exp (c * w))
        - w⁻¹ * MertensV3.primeLogSum (Real.exp w)
        + ∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
            t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : (1 : ℝ) < Real.exp w := Real.one_lt_exp_iff.mpr hw
  have hdiff : ∀ t ∈ Set.Icc (Real.exp w) (Real.exp (c * w)),
      DifferentiableAt ℝ (fun x => (Real.log x)⁻¹) t := by
    intro t ht
    have := ht.1
    exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith)
  have hint : IntegrableOn (deriv (fun x => (Real.log x)⁻¹))
      (Set.Icc (Real.exp w) (Real.exp (c * w))) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have key := sum_mul_eq_sub_sub_integral_mul cM (f := fun x => (Real.log x)⁻¹) ha hab hdiff hint
  simp only [Real.deriv_inv_log, Real.log_exp] at key
  rw [vsum_eq_abel_lhs, key, primeLogSum_eq_sum_Icc, primeLogSum_eq_sum_Icc]
  have hneg : (∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        -t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k)
      = -∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext t
    ring
  simp only [primeLogSum_eq_sum_Icc]
  rw [hneg]
  ring
end MertensV3.Transfer
end
section
open Real MeasureTheory Finset
namespace MertensV3.Transfer
theorem bound_core (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (a b c w : ℝ) (ha2 : 2 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hw0 : 0 < w)
    (hlogA : Real.log a = w) (hlogB : Real.log b = c * w) :
    |(c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
        - Real.log c| ≤ 2 * C0 / w := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hcw0 : 0 < c * w := mul_pos hc0 hw0
  have hg_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have hh_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop
  have hg_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Ioc a b) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Ioc a b) :=
    hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgA_int : IntegrableOn
      (fun t : ℝ => t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) (Set.Ioc a b) := by
    have := integrableOn_mul_sum_Icc cM (m := 0) (by linarith) hg_cont.integrableOn_Icc
    simp only [← primeLogSum_eq_sum_Icc] at this
    exact this.mono_set Set.Ioc_subset_Icc_self
  have hE1 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t = Real.log c := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log ha1 hb1, hlogA, hlogB,
      Real.log_mul hc0.ne' hw0.ne']
    ring
  have hE2 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 = w⁻¹ - (c * w)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log_sq ha1 hb1, hlogA, hlogB]
  have hI : |(∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
      - Real.log c| ≤ C0 * (w⁻¹ - (c * w)⁻¹) := by
    rw [← hE1, ← MeasureTheory.integral_sub hgA_int hh_int, ← hE2,
      ← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le (MeasureTheory.Integrable.const_mul hg_int C0)
    apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    have heq : t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t - t⁻¹ / Real.log t
        = t⁻¹ / Real.log t ^ 2 * (MertensV3.primeLogSum t - Real.log t) := by
      field_simp
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm C0]
    exact mul_le_mul_of_nonneg_left (hF t ht2) (by positivity)
  have hX : |(c * w)⁻¹ * (MertensV3.primeLogSum b - c * w)| ≤ (c * w)⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcw0)]
    have := hF b (by linarith)
    rw [hlogB] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hcw0).le
  have hY : |w⁻¹ * (MertensV3.primeLogSum a - w)| ≤ w⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hw0)]
    have := hF a ha2
    rw [hlogA] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hw0).le
  have hdecomp : (c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) - Real.log c
      = (c * w)⁻¹ * (MertensV3.primeLogSum b - c * w) - w⁻¹ * (MertensV3.primeLogSum a - w)
        + ((∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
          - Real.log c) := by
    field_simp
    ring
  have htot : 2 * C0 / w = (c * w)⁻¹ * C0 + w⁻¹ * C0 + C0 * (w⁻¹ - (c * w)⁻¹) := by
    field_simp
    ring
  rw [hdecomp, htot]
  have hX' := abs_le.mp hX
  have hY' := abs_le.mp hY
  have hI' := abs_le.mp hI
  exact abs_le.mpr ⟨by linarith [hX'.1, hY'.2, hI'.1], by linarith [hX'.2, hY'.1, hI'.2]⟩
theorem band_bound (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (c w : ℝ) (hc : 1 ≤ c) (hw : Real.log 2 ≤ w) :
    |Band.Vsum c w - Real.log c| ≤ 2 * C0 / w := by
  have hw0 : 0 < w := lt_of_lt_of_le (Real.log_pos one_lt_two) hw
  have ha2 : (2 : ℝ) ≤ Real.exp w := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp w := Real.exp_le_exp.mpr hw
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abel_band c w hc hw0]
  exact bound_core C0 hF (Real.exp w) (Real.exp (c * w)) c w ha2 hab hc hw0
    (Real.log_exp w) (Real.log_exp (c * w))
end MertensV3.Transfer
end
section
namespace MertensV3.Transfer
theorem partialSummation (h3 : MertensV3.CorePins) (h5 : Band.VsumPins) :
    MertensV3.PartialSummation := by
  refine ⟨h5, h3, ?_⟩
  rintro ⟨_, C0, hC0, hF⟩
  exact ⟨2 * C0, by positivity, fun c hc w hw => band_bound C0 hF c w hc hw⟩
end MertensV3.Transfer
end
section
namespace FundLemmaPlan
open Finset FundLemma
open Classical
noncomputable def admitted (beta : ℝ) (lower : Bool) (y z : ℝ) : Finset ℕ :=
  (primesLT z).filter fun p => lower = true ∨ (p : ℝ) ^ (beta + 1) < y
noncomputable def B (beta : ℝ) (lower : Bool) (y z : ℝ) : Finset ℕ :=
  insert 1 ((admitted beta lower y z).attach.biUnion fun p =>
    (B beta (!lower) (y / p.1) p.1).image (p.1 * ·))
termination_by ⌈z⌉₊
decreasing_by
  rw [Nat.ceil_natCast]
  exact Finset.mem_range.mp
    ((Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).1)
noncomputable def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
noncomputable def sieve (beta : ℝ) (lower : Bool) (y z : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (B beta lower y z).filter (fun d => d ∣ m), mu d
noncomputable def indicator (z : ℝ) (m : ℕ) : ℝ :=
  if ∀ p ∈ primesLT z, ¬ p ∣ m then 1 else 0
noncomputable def main (beta : ℝ) (lower : Bool) (g : ℕ → ℝ) (y z : ℝ) : ℝ :=
  ∑ d ∈ B beta lower y z, mu d * gm g d
noncomputable def ordered (T : Finset ℕ) : List ℕ := T.sort (· ≥ ·)
noncomputable def primeAt (T : Finset ℕ) (m : ℕ) : ℕ :=
  (ordered T).getD (m - 1) 1
noncomputable def prefixProd (T : Finset ℕ) (m : ℕ) : ℝ :=
  (((ordered T).take m).prod : ℕ)
noncomputable def cut (beta : ℝ) (T : Finset ℕ) (m : ℕ) : ℝ :=
  prefixProd T m * (primeAt T m : ℝ) ^ beta
noncomputable def failures (beta D z : ℝ) (n : ℕ) : Finset (Finset ℕ) :=
  ((primesLT z).powersetCard n).filter fun T =>
    0 < n ∧ D ≤ cut beta T n ∧
      ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → cut beta T m < D
noncomputable def term (g : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  (∏ p ∈ T, g p) * V g (primeAt T T.card)
noncomputable def Vn (beta : ℝ) (g : ℕ → ℝ) (D z : ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ failures beta D z n, term g T
noncomputable def VnCut (beta : ℝ) (g : ℕ → ℝ) (D z L : ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)), term g T
noncomputable def primeSum (g : ℕ → ℝ) (z L : ℝ) : ℝ :=
  ∑ p ∈ (primesLT z).filter (fun p : ℕ => L ≤ (p : ℝ)), g p
noncomputable def rho (beta : ℝ) : ℝ := (beta - 1) / (beta + 1)
noncomputable def sifting (D z : ℝ) : ℝ := Real.log D / Real.log z
noncomputable def zn (beta z : ℝ) (n : ℕ) : ℝ :=
  z ^ (rho beta ^ ((n : ℝ) / 2))
noncomputable def delta (beta D z : ℝ) (n : ℕ) : ℝ :=
  ((sifting D z - 1) / (beta - 1)) * rho beta ^ ((n + 1) / 2)
def admissibleDensity (g : ℕ → ℝ) (z : ℝ) : Prop :=
  ∀ p ∈ primesLT z, 0 ≤ g p ∧ g p < 1
def parityRange (beta D z : ℝ) (n : ℕ) : Prop :=
  if n % 2 = 0 then beta ≤ sifting D z else beta + 1 ≤ sifting D z
noncomputable def decay : ℝ := Real.exp (10 / 9) / 9
def SieveSupport : Prop :=
  (∀ (beta y z : ℝ) (m : ℕ),
    sieve beta true y z m ≤ indicator z m ∧ indicator z m ≤ sieve beta false y z m) ∧
  (∀ (beta y z : ℝ) (lower : Bool) (d : ℕ), d ∈ B beta lower y z →
    Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < z) ∧
  (∀ (beta y z : ℝ) (lower : Bool), 1 ≤ beta → 2 ≤ z → z ≤ y →
    B beta lower y z ⊆ lvl z y) ∧
  B 2 true 24 4 = {1, 2, 3} ∧ B 2 true 25 4 = {1, 2, 3, 6} ∧
  B 2 false 8 3 = {1} ∧ B 2 false (17 / 2) 3 = {1, 2}
def SequenceBounds : Prop :=
  ∀ beta z D : ℝ, 1 ≤ beta → 2 ≤ z → z ≤ D →
    ∀ (g : ℕ → ℝ) (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ),
      (∀ m ∈ A, 0 ≤ a m) →
      X * main beta true g D z - Rem A a X g z D ≤ S A a z ∧
      S A a z ≤ X * main beta false g D z + Rem A a X g z D
def MainTermIdentity : Prop :=
  (∀ (beta D z : ℝ) (g : ℕ → ℝ),
    V g z = main beta true g D z +
      ∑ n ∈ (range ((primesLT z).card + 1)).filter (fun n => n % 2 = 0), Vn beta g D z n) ∧
  (∀ (beta D z : ℝ) (g : ℕ → ℝ),
    V g z = main beta false g D z -
      ∑ n ∈ (range ((primesLT z).card + 1)).filter (fun n => n % 2 = 1), Vn beta g D z n) ∧
  (∀ (beta D z : ℝ) (g : ℕ → ℝ) (n : ℕ), admissibleDensity g z → 0 ≤ Vn beta g D z n) ∧
  (∀ (beta D z : ℝ) (g : ℕ → ℝ), Vn beta g D z 0 = 0) ∧
  (∀ g : ℕ → ℝ, Vn 2 g 24 4 2 = g 2 * g 3 ∧
    Vn 2 g 24 4 1 = g 3 * (1 - g 2)) ∧
  ordered {2, 3, 5} = [5, 3, 2] ∧ primeAt {2, 3, 5} 2 = 3 ∧
  prefixProd {2, 3, 5} 2 = 15 ∧ cut 2 {2, 3, 5} 2 = 135
def Localisation : Prop :=
  (∀ (beta D z : ℝ) (n : ℕ) (T : Finset ℕ),
    1 < beta → 0 < D → 2 ≤ z → T ∈ failures beta D z n →
    (∀ l : ℕ, 1 ≤ l → l < n → l % 2 = (n - 1) % 2 →
      prefixProd T l < D * z ^ (-(sifting D z - 1) * rho beta ^ (l / 2))) ∧
    z ^ delta beta D z n ≤ (primeAt T n : ℝ) ∧
    (parityRange beta D z n → zn beta z n ≤ (primeAt T n : ℝ))) ∧
  (∀ (beta D z : ℝ) (n : ℕ), 1 < beta → 0 < D → 2 ≤ z →
    (n : ℝ) ≤ sifting D z - beta →
    failures beta D z n = ∅ ∧ ∀ g : ℕ → ℝ, Vn beta g D z n = 0)
def OneDepthBound : Prop :=
  (∀ (beta D z L : ℝ) (g : ℕ → ℝ) (n : ℕ),
    0 < n → admissibleDensity g z →
    VnCut beta g D z L n ≤ V g L * primeSum g z L ^ n / (n.factorial : ℝ)) ∧
  (∀ (z L : ℝ) (g : ℕ → ℝ), L ≤ z → admissibleDensity g z →
    primeSum g z L ≤ Real.log (V g L / V g z)) ∧
  (∀ (kappa K z : ℝ) (g : ℕ → ℝ) (n : ℕ),
    0 < kappa → 1 ≤ K → 2 ≤ z → admissibleDensity g z → Dim g kappa K z →
    V g (zn (9 * kappa + 1) z n) ≤ V g z * K * Real.exp ((n : ℝ) / 9)) ∧
  (∀ (kappa K D z : ℝ) (g : ℕ → ℝ) (n : ℕ),
    0 < kappa → 1 ≤ K → 0 < D → 2 ≤ z → 0 < n →
    admissibleDensity g z → Dim g kappa K z → parityRange (9 * kappa + 1) D z n →
    Vn (9 * kappa + 1) g D z n ≤
      V g z * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)))
def LowerWeight : Prop :=
  ∀ kappa K z D : ℝ, 0 < kappa → 1 ≤ K → 2 ≤ z → 0 < D →
    9 * kappa + 1 ≤ sifting D z →
    ∀ g : ℕ → ℝ, admissibleDensity g z → Dim g kappa K z →
      (1 - Real.exp (9 * kappa - sifting D z) * K ^ 10) * V g z ≤
        main (9 * kappa + 1) true g D z
def UpperWeight : Prop :=
  ∀ kappa K z D : ℝ, 0 < kappa → 1 ≤ K → 2 ≤ z → 0 < D →
    9 * kappa + 2 ≤ sifting D z →
    ∀ g : ℕ → ℝ, admissibleDensity g z → Dim g kappa K z →
      main (9 * kappa + 1) false g D z ≤
        (1 + Real.exp (9 * kappa - sifting D z) * K ^ 10) * V g z
end FundLemmaPlan
end
section
namespace FundLemmaPlanRoot
open FundLemma FundLemmaPlan
private theorem levelFacts {z D b : ℝ} (hz : 2 ≤ z) (hb : 1 ≤ b)
    (hD : z ^ b ≤ D) : 0 < D ∧ z ≤ D ∧ b ≤ sifting D z := by
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hD0 : 0 < D := (Real.rpow_pos_of_pos hz0 b).trans_le hD
  refine ⟨hD0, ?_, ?_⟩
  · calc
      z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ b := Real.rpow_le_rpow_of_exponent_le hz1 hb
      _ ≤ D := hD
  · apply (le_div_iff₀ hzlog).mpr
    have h := Real.log_le_log (Real.rpow_pos_of_pos hz0 b) hD
    rw [Real.log_rpow hz0] at h
    exact h
theorem lower_of (hseq : SequenceBounds) (hweight : LowerWeight) : FundLemma.Lower := by
  intro kappa K z D hk hK hz hD g hg hdim A a X ha hX
  have hb : 1 ≤ 9 * kappa + 1 := by linarith
  obtain ⟨hD0, hzD, hs⟩ := levelFacts hz hb hD
  have hw := hweight kappa K z D hk hK hz hD0 hs g hg hdim
  have hq := (hseq (9 * kappa + 1) z D hb hz hzD g A a X ha).1
  have hmul := mul_le_mul_of_nonneg_left hw hX
  unfold sifting at hmul
  nlinarith only [hmul, hq]
theorem upper_of (hseq : SequenceBounds) (hweight : UpperWeight) : FundLemma.Upper := by
  intro kappa K z D hk hK hz hD g hg hdim A a X ha hX
  have hb : 1 ≤ 9 * kappa + 2 := by linarith
  have hb' : 1 ≤ 9 * kappa + 1 := by linarith
  obtain ⟨hD0, hzD, hs⟩ := levelFacts hz hb hD
  have hw := hweight kappa K z D hk hK hz hD0 hs g hg hdim
  have hq := (hseq (9 * kappa + 1) z D hb' hz hzD g A a X ha).2
  have hmul := mul_le_mul_of_nonneg_left hw hX
  unfold sifting at hmul
  nlinarith only [hmul, hq]
end FundLemmaPlanRoot
end
section
namespace FundLemmaSequence
open Finset FundLemma FundLemmaPlan
open Classical
lemma sum_indicator (A : Finset ℕ) (a : ℕ → ℝ) (z : ℝ) :
    (∑ m ∈ A, a m * indicator z m) = S A a z := by
  simp only [indicator, S, sum_filter, mul_ite, mul_one, mul_zero]
lemma sum_sieve (beta : ℝ) (lower : Bool) (D z : ℝ) (A : Finset ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ A, a m * sieve beta lower D z m) =
      ∑ d ∈ B beta lower D z, mu d * Ad A a d := by
  simp only [sieve, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  simp only [Ad, sum_filter, mul_sum]
  apply sum_congr rfl
  intro m hm
  by_cases h : d ∣ m <;> simp [h, mul_comm]
lemma abs_mu_le_one (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
lemma remainder_bound (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ)
    (z D : ℝ) (T : Finset ℕ) (hT : T ⊆ lvl z D) :
    |∑ d ∈ T, mu d * (Ad A a d - X * gm g d)| ≤ Rem A a X g z D := by
  calc
    |∑ d ∈ T, mu d * (Ad A a d - X * gm g d)|
        ≤ ∑ d ∈ T, |mu d * (Ad A a d - X * gm g d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T, |Ad A a d - X * gm g d| := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_mu_le_one d)
    _ ≤ Rem A a X g z D :=
      sum_le_sum_of_subset_of_nonneg hT (fun d _ _ => abs_nonneg _)
lemma sum_decompose (beta : ℝ) (lower : Bool) (D z : ℝ)
    (g : ℕ → ℝ) (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) :
    (∑ d ∈ B beta lower D z, mu d * Ad A a d) =
      X * main beta lower g D z +
        ∑ d ∈ B beta lower D z, mu d * (Ad A a d - X * gm g d) := by
  rw [main, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  ring
theorem sequenceBounds (h : SieveSupport) : SequenceBounds := by
  intro beta z D hb hz hD g A a X ha
  have hlo : (∑ m ∈ A, a m * sieve beta true D z m) ≤
      ∑ m ∈ A, a m * indicator z m := by
    apply sum_le_sum
    intro m hm
    exact mul_le_mul_of_nonneg_left (h.1 beta D z m).1 (ha m hm)
  have hup : (∑ m ∈ A, a m * indicator z m) ≤
      ∑ m ∈ A, a m * sieve beta false D z m := by
    apply sum_le_sum
    intro m hm
    exact mul_le_mul_of_nonneg_left (h.1 beta D z m).2 (ha m hm)
  rw [sum_sieve, sum_indicator, sum_decompose beta true D z g A a X] at hlo
  rw [sum_sieve, sum_indicator, sum_decompose beta false D z g A a X] at hup
  have hlr := remainder_bound A a X g z D (B beta true D z)
    (h.2.2.1 beta D z true hb hz hD)
  have hur := remainder_bound A a X g z D (B beta false D z)
    (h.2.2.1 beta D z false hb hz hD)
  constructor
  · have := (abs_le.mp hlr).1
    linarith
  · have := (abs_le.mp hur).2
    linarith
end FundLemmaSequence
end
section
namespace FundLemmaComb
open Finset FundLemma
open Classical
lemma mem_primesLT {p : ℕ} {z : ℝ} :
    p ∈ primesLT z ↔ Nat.Prime p ∧ (p : ℝ) < z := by
  simp only [primesLT, mem_filter, mem_range, Nat.lt_ceil]
  exact and_comm
lemma primesLT_mono {w z : ℝ} (h : w ≤ z) : primesLT w ⊆ primesLT z := by
  intro p hp
  obtain ⟨hp, hpw⟩ := mem_primesLT.mp hp
  exact mem_primesLT.mpr ⟨hp, hpw.trans_le h⟩
lemma primesLT_eq_empty {z : ℝ} (hz : z ≤ 2) : primesLT z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hpz⟩ := mem_primesLT.mp hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith
lemma primesLT_filter_lt {p : ℕ} {z : ℝ} (hp : (p : ℝ) ≤ z) :
    (primesLT z).filter (fun q => q < p) = primesLT p := by
  ext q
  simp only [mem_filter, mem_primesLT]
  constructor
  · rintro ⟨⟨hq, _⟩, hqp⟩
    exact ⟨hq, by exact_mod_cast hqp⟩
  · rintro ⟨hq, hqp⟩
    exact ⟨⟨hq, hqp.trans_le hp⟩, by exact_mod_cast hqp⟩
lemma prod_one_sub_eq {α : Type*} [LinearOrder α] (P : Finset α) (f : α → ℝ) :
    (∏ p ∈ P, (1 - f p)) =
      1 - ∑ p ∈ P, f p * ∏ q ∈ P.filter (fun q => q < p), (1 - f q) := by
  have h := Finset.prod_one_add_ordered P (fun p => -f p)
  simp only [← sub_eq_add_neg, neg_mul, sum_neg_distrib] at h
  exact h
lemma V_buchstab (g : ℕ → ℝ) (z : ℝ) :
    V g z = 1 - ∑ p ∈ primesLT z, g p * V g p := by
  rw [V, prod_one_sub_eq]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [primesLT_filter_lt (mem_primesLT.mp hp).2.le]
  rfl
lemma prod_avoid {α : Type*} (P : Finset α) (D : α → Prop) [DecidablePred D] :
    (∏ p ∈ P, (1 - (if D p then 1 else 0 : ℝ))) =
      if ∀ p ∈ P, ¬D p then 1 else 0 := by
  by_cases h : ∀ p ∈ P, ¬D p
  · rw [if_pos h]
    apply prod_eq_one
    intro p hp
    rw [if_neg (h p hp)]
    norm_num
  · push Not at h
    obtain ⟨p, hp, hD⟩ := h
    have hn : ¬∀ p ∈ P, ¬D p := fun h => h p hp hD
    rw [if_neg hn]
    exact prod_eq_zero hp (by simp [hD])
lemma indicator_buchstab (m : ℕ) (z : ℝ) :
    (if ∀ p ∈ primesLT z, ¬p ∣ m then 1 else 0 : ℝ) =
      1 - ∑ p ∈ primesLT z,
        (if p ∣ m then 1 else 0 : ℝ) *
          (if ∀ q ∈ primesLT (p : ℝ), ¬q ∣ m then 1 else 0 : ℝ) := by
  have hV (w : ℝ) : V (fun p => if p ∣ m then 1 else 0) w =
      (if ∀ p ∈ primesLT w, ¬p ∣ m then 1 else 0 : ℝ) := by
    exact prod_avoid (primesLT w) (fun p => p ∣ m)
  simpa only [hV] using V_buchstab (fun p => if p ∣ m then 1 else 0) z
lemma moebius_mul_prime {p d : ℕ} (hp : Nat.Prime p) (hpd : ¬p ∣ d) :
    ArithmeticFunction.moebius (p * d) = -ArithmeticFunction.moebius d := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr hpd), ArithmeticFunction.moebius_apply_prime hp]
  ring
lemma moebius_mul_prime_real {p d : ℕ} (hp : Nat.Prime p) (hpd : ¬p ∣ d) :
    (ArithmeticFunction.moebius (p * d) : ℝ) = -(ArithmeticFunction.moebius d : ℝ) := by
  rw [moebius_mul_prime hp hpd, Int.cast_neg]
lemma gm_mul_of_coprime (g : ℕ → ℝ) {a b : ℕ} (hab : Nat.Coprime a b) :
    gm g (a * b) = gm g a * gm g b := by
  simp only [gm, hab.primeFactors_mul, prod_union hab.disjoint_primeFactors]
lemma gm_prime (g : ℕ → ℝ) {p : ℕ} (hp : Nat.Prime p) : gm g p = g p := by
  simp [gm, hp.primeFactors]
lemma gm_mul_prime (g : ℕ → ℝ) {p d : ℕ} (hp : Nat.Prime p) (hpd : ¬p ∣ d) :
    gm g (p * d) = g p * gm g d := by
  rw [gm_mul_of_coprime g (hp.coprime_iff_not_dvd.mpr hpd), gm_prime g hp]
lemma prime_not_dvd_prod {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {p : ℕ} (hp : Nat.Prime p) (hpP : p ∉ P) : ¬p ∣ ∏ q ∈ P, q := by
  intro h
  have hn : (∏ q ∈ P, q) ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => (hP q hq).ne_zero)
  have hm := Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩
  rw [Nat.primeFactors_prod hP] at hm
  exact hpP hm
lemma squarefree_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hprime : Nat.Prime p := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    rw [prod_insert hp, Nat.squarefree_mul
      (hprime.coprime_iff_not_dvd.mpr (prime_not_dvd_prod hP' hprime hp))]
    exact ⟨hprime.squarefree, ih hP'⟩
lemma gm_prod_primes (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    gm g (∏ p ∈ P, p) = ∏ p ∈ P, g p := by
  rw [gm, Nat.primeFactors_prod hP]
lemma moebius_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    ArithmeticFunction.moebius (∏ p ∈ P, p) = (-1 : ℤ) ^ P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hprime : Nat.Prime p := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    rw [prod_insert hp, moebius_mul_prime hprime (prime_not_dvd_prod hP' hprime hp),
      ih hP', card_insert_of_notMem hp, pow_succ]
    ring
lemma prime_prod_injective {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hQ : ∀ p ∈ Q, Nat.Prime p)
    (h : (∏ p ∈ P, p) = ∏ q ∈ Q, q) : P = Q := by
  simpa only [Nat.primeFactors_prod hP, Nat.primeFactors_prod hQ] using
    congrArg Nat.primeFactors h
lemma V_eq_one_of_le_two (g : ℕ → ℝ) {z : ℝ} (hz : z ≤ 2) : V g z = 1 := by
  simp [V, primesLT_eq_empty hz]
lemma V_nonneg (g : ℕ → ℝ) (z : ℝ) (hg : ∀ p ∈ primesLT z, g p ≤ 1) :
    0 ≤ V g z := by
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp))
lemma V_pos (g : ℕ → ℝ) (z : ℝ) (hg : ∀ p ∈ primesLT z, g p < 1) :
    0 < V g z := by
  exact prod_pos (fun p hp => sub_pos.mpr (hg p hp))
lemma V_le_one (g : ℕ → ℝ) (z : ℝ)
    (hg : ∀ p ∈ primesLT z, 0 ≤ g p ∧ g p ≤ 1) : V g z ≤ 1 := by
  exact prod_le_one (fun p hp => sub_nonneg.mpr (hg p hp).2)
    (fun p hp => by linarith [(hg p hp).1])
lemma V_antitone (g : ℕ → ℝ) {w z : ℝ} (hwz : w ≤ z)
    (hg : ∀ p ∈ primesLT z, 0 ≤ g p ∧ g p ≤ 1) : V g z ≤ V g w := by
  exact prod_le_prod_of_subset_of_le_one (primesLT_mono hwz)
    (fun p hp => sub_nonneg.mpr (hg p hp).2)
    (fun p hp _ => by linarith [(hg p hp).1])
lemma V_split (g : ℕ → ℝ) {w z : ℝ} (hwz : w ≤ z) :
    V g z = V g w * ∏ p ∈ (primesLT z).filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p) := by
  have hlt : (primesLT z).filter (fun p : ℕ => (p : ℝ) < w) = primesLT w := by
    ext p
    simp only [mem_filter, mem_primesLT]
    constructor
    · rintro ⟨⟨hp, _⟩, hpw⟩
      exact ⟨hp, hpw⟩
    · rintro ⟨hp, hpw⟩
      exact ⟨⟨hp, hpw.trans_le hwz⟩, hpw⟩
  have h := prod_filter_mul_prod_filter_not (primesLT z)
    (fun p : ℕ => (p : ℝ) < w) (fun p => 1 - g p)
  simpa only [hlt, not_lt, V] using h.symm
section ElementarySymmetric
variable {α : Type*} [DecidableEq α]
noncomputable def esymm (P : Finset α) (f : α → ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p
omit [DecidableEq α] in
lemma esymm_zero (P : Finset α) (f : α → ℝ) : esymm P f 0 = 1 := by
  simp [esymm]
omit [DecidableEq α] in
lemma esymm_eq_zero_of_card_lt (P : Finset α) (f : α → ℝ) {n : ℕ} (hn : P.card < n) :
    esymm P f n = 0 := by
  simp [esymm, powersetCard_eq_empty.mpr hn]
omit [DecidableEq α] in
lemma esymm_nonneg (P : Finset α) (f : α → ℝ) (n : ℕ)
    (hf : ∀ p ∈ P, 0 ≤ f p) : 0 ≤ esymm P f n := by
  apply sum_nonneg
  intro T hT
  exact prod_nonneg (fun p hp => hf p ((mem_powersetCard.mp hT).1 hp))
omit [DecidableEq α] in
lemma esymm_mono {P Q : Finset α} (hPQ : P ⊆ Q) (f : α → ℝ) (n : ℕ)
    (hf : ∀ p ∈ Q, 0 ≤ f p) : esymm P f n ≤ esymm Q f n := by
  apply sum_le_sum_of_subset_of_nonneg (powersetCard_mono hPQ)
  intro T hT _
  exact prod_nonneg (fun p hp => hf p ((mem_powersetCard.mp hT).1 hp))
lemma sum_powersetCard_containing (P : Finset α) (f : α → ℝ) (n : ℕ)
    {p : α} (hp : p ∈ P) :
    (∑ T ∈ (P.powersetCard (n + 1)).filter (fun T => p ∈ T), ∏ q ∈ T, f q) =
      f p * esymm (P.erase p) f n := by
  rw [esymm, mul_sum]
  refine sum_bij' (fun T _ => T.erase p) (fun U _ => insert p U) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT, hpT⟩ := mem_filter.mp hT
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
    apply mem_powersetCard.mpr
    constructor
    · intro q hq
      obtain ⟨hqp, hqT⟩ := mem_erase.mp hq
      exact mem_erase.mpr ⟨hqp, hsub hqT⟩
    · rw [card_erase_of_mem hpT, hcard]
      omega
  · intro U hU
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
    have hpU : p ∉ U := fun h => (mem_erase.mp (hsub h)).1 rfl
    apply mem_filter.mpr
    constructor
    · apply mem_powersetCard.mpr
      exact ⟨insert_subset hp (hsub.trans (erase_subset p P)), by simp [hpU, hcard]⟩
    · exact mem_insert_self _ _
  · intro T hT
    exact insert_erase (mem_filter.mp hT).2
  · intro U hU
    have hpU : p ∉ U := fun h =>
      (mem_erase.mp ((mem_powersetCard.mp hU).1 h)).1 rfl
    exact erase_insert hpU
  · intro T hT
    exact (mul_prod_erase T f (mem_filter.mp hT).2).symm
lemma esymm_succ_mul (P : Finset α) (f : α → ℝ) (n : ℕ) :
    (n + 1 : ℝ) * esymm P f (n + 1) =
      ∑ p ∈ P, f p * esymm (P.erase p) f n := by
  calc
    (n + 1 : ℝ) * esymm P f (n + 1) =
        ∑ T ∈ P.powersetCard (n + 1), ∑ p ∈ T, ∏ q ∈ T, f q := by
      rw [esymm, mul_sum]
      apply sum_congr rfl
      intro T hT
      simp [(mem_powersetCard.mp hT).2]
    _ = ∑ T ∈ P.powersetCard (n + 1),
        ∑ p ∈ P, if p ∈ T then ∏ q ∈ T, f q else 0 := by
      apply sum_congr rfl
      intro T hT
      apply sum_subset_zero_on_sdiff (mem_powersetCard.mp hT).1
      · intro p hp
        exact if_neg (mem_sdiff.mp hp).2
      · intro p hp
        exact (if_pos hp).symm
    _ = ∑ p ∈ P, ∑ T ∈ P.powersetCard (n + 1),
        if p ∈ T then ∏ q ∈ T, f q else 0 := sum_comm
    _ = ∑ p ∈ P, f p * esymm (P.erase p) f n := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, sum_powersetCard_containing P f n hp]
lemma esymm_succ_le (P : Finset α) (f : α → ℝ) (n : ℕ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    (n + 1 : ℝ) * esymm P f (n + 1) ≤ (∑ p ∈ P, f p) * esymm P f n := by
  rw [esymm_succ_mul, sum_mul]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_left (esymm_mono (erase_subset p P) f n hf) (hf p hp)
lemma factorial_mul_esymm_le (P : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) :
    (n.factorial : ℝ) * esymm P f n ≤ (∑ p ∈ P, f p) ^ n := by
  induction n with
  | zero => simp [esymm]
  | succ n ih =>
    have hfac : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
    have hsum : 0 ≤ ∑ p ∈ P, f p := sum_nonneg hf
    calc
      ((n + 1).factorial : ℝ) * esymm P f (n + 1) =
          (n.factorial : ℝ) * ((n + 1 : ℝ) * esymm P f (n + 1)) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      _ ≤ (n.factorial : ℝ) * ((∑ p ∈ P, f p) * esymm P f n) :=
        mul_le_mul_of_nonneg_left (esymm_succ_le P f n hf) hfac
      _ = (∑ p ∈ P, f p) * ((n.factorial : ℝ) * esymm P f n) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ n :=
        mul_le_mul_of_nonneg_left ih hsum
      _ = (∑ p ∈ P, f p) ^ (n + 1) := by rw [pow_succ]; ring
lemma elementary_symmetric_bound (P : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) :
    (∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) ≤
      (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by
  apply (le_div_iff₀ (show (0 : ℝ) < n.factorial by exact_mod_cast n.factorial_pos)).mpr
  simpa only [esymm, mul_comm] using factorial_mul_esymm_le P f hf n
lemma subfamily_symmetric_bound (P : Finset α) (F : Finset (Finset α))
    (f : α → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) (hF : F ⊆ P.powersetCard n) :
    (∑ T ∈ F, ∏ p ∈ T, f p) ≤ (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by
  apply le_trans _ (elementary_symmetric_bound P f hf n)
  apply sum_le_sum_of_subset_of_nonneg hF
  intro T hT _
  exact prod_nonneg (fun p hp => hf p ((mem_powersetCard.mp hT).1 hp))
lemma weighted_subfamily_bound (P : Finset α) (F : Finset (Finset α))
    (f : α → ℝ) (w : Finset α → ℝ) (C : ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hC : 0 ≤ C) (n : ℕ) (hF : F ⊆ P.powersetCard n)
    (hw : ∀ T ∈ F, w T ≤ C * ∏ p ∈ T, f p) :
    (∑ T ∈ F, w T) ≤ C * (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by
  calc
    (∑ T ∈ F, w T) ≤ ∑ T ∈ F, C * ∏ p ∈ T, f p := sum_le_sum hw
    _ = C * ∑ T ∈ F, ∏ p ∈ T, f p := (mul_sum F _ C).symm
    _ ≤ C * ((∑ p ∈ P, f p) ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (subfamily_symmetric_bound P F f hf n hF) hC
    _ = C * (∑ p ∈ P, f p) ^ n / (n.factorial : ℝ) := by ring
end ElementarySymmetric
end FundLemmaComb
end
section
namespace FundLemmaSupport
open Finset FundLemma FundLemmaPlan FundLemmaComb
open Classical
lemma prime_of_mem_primesLT {p : ℕ} {z : ℝ} (hp : p ∈ primesLT z) : p.Prime :=
  (mem_primesLT.mp hp).1
lemma lt_of_mem_primesLT {p : ℕ} {z : ℝ} (hp : p ∈ primesLT z) : (p : ℝ) < z :=
  (mem_primesLT.mp hp).2
lemma primesLT_natCast_subset {p : ℕ} {z : ℝ} (hp : p ∈ primesLT z) :
    primesLT p ⊆ primesLT z := primesLT_mono (lt_of_mem_primesLT hp).le
lemma notMem_primesLT_self {p : ℕ} : p ∉ primesLT p := by simp [mem_primesLT]
theorem primesLT_induction {P : ℝ → Prop} (h : ∀ z, (∀ p ∈ primesLT z, P p) → P z) (z : ℝ) :
    P z := by
  suffices ∀ n : ℕ, ∀ z : ℝ, ⌈z⌉₊ = n → P z from this _ z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro z rfl
    exact h z fun p hp ↦ ih p (by simpa using Finset.mem_range.mp (Finset.mem_filter.mp hp).1) p (by simp)
variable {beta : ℝ} {lower : Bool} {y z : ℝ} {p d : ℕ}
theorem mem_admitted :
    p ∈ admitted beta lower y z ↔ p ∈ primesLT z ∧ (lower = true ∨ (p : ℝ) ^ (beta + 1) < y) :=
  mem_filter
@[simp] theorem admitted_true : admitted beta true y z = primesLT z := by
  simp [admitted]
theorem admitted_false :
    admitted beta false y z = (primesLT z).filter fun p : ℕ ↦ (p : ℝ) ^ (beta + 1) < y := by
  simp [admitted]
theorem admitted_subset : admitted beta lower y z ⊆ primesLT z :=
  filter_subset _ _
theorem B_eq (lower : Bool) (y z : ℝ) :
    B beta lower y z = insert 1 ((admitted beta lower y z).biUnion fun p ↦
      (B beta (!lower) (y / p) p).image (p * ·)) := by
  rw [B]
  ext d
  simp
theorem one_mem_B : 1 ∈ B beta lower y z := by
  rw [B_eq]
  exact mem_insert_self _ _
theorem mem_B : d ∈ B beta lower y z ↔
    d = 1 ∨ ∃ p ∈ admitted beta lower y z, ∃ e ∈ B beta (!lower) (y / p) p, d = p * e := by
  rw [B_eq]
  simp [eq_comm (a := d)]
theorem squarefree_and_primeFactors_subset (hd : d ∈ B beta lower y z) :
    Squarefree d ∧ d.primeFactors ⊆ primesLT z := by
  induction z using primesLT_induction generalizing lower y d with
  | h z ih =>
    rcases mem_B.1 hd with rfl | ⟨p, hp, e, he, rfl⟩
    · simp
    have hpz := admitted_subset hp
    have hpp := prime_of_mem_primesLT hpz
    obtain ⟨hse, hpe⟩ := ih p hpz he
    have hne : ¬ p ∣ e := fun h ↦
      notMem_primesLT_self (hpe (Nat.mem_primeFactors.2 ⟨hpp, h, hse.ne_zero⟩))
    refine ⟨Nat.squarefree_mul_iff.2 ⟨(Nat.Prime.coprime_iff_not_dvd hpp).2 hne,
      hpp.squarefree, hse⟩, ?_⟩
    rw [Nat.primeFactors_mul hpp.ne_zero hse.ne_zero, hpp.primeFactors]
    exact union_subset (singleton_subset_iff.2 hpz) (hpe.trans (primesLT_natCast_subset hpz))
theorem squarefree_of_mem_B (hd : d ∈ B beta lower y z) : Squarefree d :=
  (squarefree_and_primeFactors_subset hd).1
theorem primeFactors_subset_of_mem_B (hd : d ∈ B beta lower y z) :
    d.primeFactors ⊆ primesLT z :=
  (squarefree_and_primeFactors_subset hd).2
theorem pos_of_mem_B (hd : d ∈ B beta lower y z) : 0 < d :=
  Nat.pos_of_ne_zero (squarefree_of_mem_B hd).ne_zero
theorem lt_of_prime_dvd_of_mem_B {q : ℕ} (hq : q.Prime) (hd : d ∈ B beta lower y z)
    (hqd : q ∣ d) : (q : ℝ) < z :=
  lt_of_mem_primesLT <| primeFactors_subset_of_mem_B hd <|
    Nat.mem_primeFactors.2 ⟨hq, hqd, (pos_of_mem_B hd).ne'⟩
theorem not_dvd_of_mem_B (hp : p.Prime) (hd : d ∈ B beta lower y p) : ¬ p ∣ d :=
  fun h ↦ (lt_irrefl _) (lt_of_prime_dvd_of_mem_B hp hd h)
theorem coprime_of_mem_B (hp : p.Prime) (hd : d ∈ B beta lower y p) :
    p.Coprime d :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_of_mem_B hp hd)
theorem pairwiseDisjoint_B_image (lower : Bool) (y z : ℝ) :
    (admitted beta lower y z : Set ℕ).PairwiseDisjoint fun p ↦
      (B beta (!lower) (y / p) p).image (p * ·) := by
  intro p hp q hq hpq
  simp only [Function.onFun]
  rw [disjoint_left]
  simp only [mem_image, not_exists, not_and]
  rintro _ ⟨d, hd, rfl⟩ e he hde
  have hp' := prime_of_mem_primesLT (admitted_subset hp)
  have hq' := prime_of_mem_primesLT (admitted_subset hq)
  have key : ∀ {p q d e : ℕ}, p.Prime → q.Prime → p ≠ q → e ∈ B beta (!lower) (y / q) q →
      q * e = p * d → (p : ℝ) < q := by
    intro p q d e hp hq hpq he h
    have : p ∣ q * e := h ▸ dvd_mul_right p d
    rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 h') hpq
    · exact lt_of_prime_dvd_of_mem_B hp he h'
  exact lt_asymm (key hp' hq' hpq he hde) (key hq' hp' (Ne.symm hpq) hd hde.symm)
theorem one_notMem_biUnion_B (lower : Bool) (y z : ℝ) :
    1 ∉ (admitted beta lower y z).biUnion fun p ↦
      (B beta (!lower) (y / p) p).image (p * ·) := by
  simp only [mem_biUnion, mem_image, not_exists, not_and]
  intro p hp d _ h
  exact (prime_of_mem_primesLT (admitted_subset hp)).one_lt.ne'
    (Nat.eq_one_of_mul_eq_one_right h)
theorem sum_B {M : Type*} [AddCommMonoid M] (f : ℕ → M) (lower : Bool) (y z : ℝ) :
    ∑ d ∈ B beta lower y z, f d =
      f 1 + ∑ p ∈ admitted beta lower y z, ∑ d ∈ B beta (!lower) (y / p) p, f (p * d) := by
  rw [B_eq, sum_insert (one_notMem_biUnion_B lower y z),
    sum_biUnion (pairwiseDisjoint_B_image lower y z)]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left (prime_of_mem_primesLT (admitted_subset hp)).pos h
theorem card_B (lower : Bool) (y z : ℝ) :
    #(B beta lower y z) = 1 + ∑ p ∈ admitted beta lower y z, #(B beta (!lower) (y / p) p) := by
  simpa using sum_B (fun _ ↦ (1 : ℕ)) lower y z
theorem card_primeFactors_mul_of_mem_B (hp : p.Prime)
    (hd : d ∈ B beta lower y p) : #(p * d).primeFactors = #d.primeFactors + 1 := by
  rw [Nat.primeFactors_mul hp.ne_zero (pos_of_mem_B hd).ne', hp.primeFactors,
    singleton_union, card_insert_of_notMem]
  exact fun h ↦ not_dvd_of_mem_B hp hd (Nat.dvd_of_mem_primeFactors h)
lemma B_of_le_two (beta y z : ℝ) (lower : Bool) (hz : z ≤ 2) :
    B beta lower y z = {1} := by
  rw [B_eq]
  simp [admitted, primesLT_eq_empty hz]
lemma primesLT_three : primesLT 3 = {2} := by
  norm_num [primesLT]
  decide
lemma primesLT_four : primesLT 4 = {2, 3} := by
  norm_num [primesLT]
  decide
lemma B_two_three (lower : Bool) (y : ℝ) :
    B 2 lower y 3 = if lower = true ∨ 8 < y then {1, 2} else {1} := by
  have ha : admitted 2 lower y 3 = if lower = true ∨ 8 < y then {2} else ∅ := by
    unfold admitted
    rw [primesLT_three, filter_singleton]
    norm_num [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [B_eq, ha]
  split_ifs <;> simp [B_of_le_two]
lemma pin_24 : B 2 true 24 4 = {1, 2, 3} := by
  rw [B_eq, admitted_true, primesLT_four]
  norm_num [B_of_le_two, B_two_three]
lemma pin_25 : B 2 true 25 4 = {1, 2, 3, 6} := by
  rw [B_eq, admitted_true, primesLT_four]
  norm_num [B_of_le_two, B_two_three]
  decide
lemma pin_8 : B 2 false 8 3 = {1} := by
  norm_num [B_two_three]
lemma pin_17_half : B 2 false (17 / 2) 3 = {1, 2} := by
  norm_num [B_two_three]
@[simp] lemma mu_one : mu 1 = 1 := by simp [mu]
lemma mu_mul_of_mem_B (hp : p.Prime) (hd : d ∈ B beta lower y p) :
    mu (p * d) = -mu d := by
  exact moebius_mul_prime_real hp (not_dvd_of_mem_B hp hd)
lemma indicator_nonneg (z : ℝ) (m : ℕ) : 0 ≤ indicator z m := by
  unfold indicator
  split_ifs <;> norm_num
lemma indicator_eq (z : ℝ) (m : ℕ) :
    indicator z m = 1 - ∑ p ∈ (primesLT z).filter (· ∣ m), indicator p m := by
  simpa only [indicator, sum_filter, ite_mul, one_mul, zero_mul] using
    indicator_buchstab m z
theorem sieve_eq (lower : Bool) (y z : ℝ) (m : ℕ) :
    sieve beta lower y z m =
      1 - ∑ p ∈ (admitted beta lower y z).filter (· ∣ m), sieve beta (!lower) (y / p) p m := by
  rw [sieve, sum_filter, sum_B, sum_filter, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [one_dvd, ite_true, mu_one]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  have hp' := prime_of_mem_primesLT (admitted_subset hp)
  split_ifs with hpm
  · rw [sieve, sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    have key : p * d ∣ m ↔ d ∣ m :=
      ⟨fun h ↦ (dvd_mul_left d p).trans h,
        fun h ↦ Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_of_mem_B hp' hd) hpm h⟩
    simp only [key, mu_mul_of_mem_B hp' hd]
    split_ifs <;> simp
  · simp only [neg_zero]
    refine sum_eq_zero fun d _ ↦ ?_
    rw [if_neg]
    exact fun h ↦ hpm ((dvd_mul_right p d).trans h)
theorem sieve_le_indicator_le (beta y z : ℝ) (m : ℕ) :
    sieve beta true y z m ≤ indicator z m ∧ indicator z m ≤ sieve beta false y z m := by
  induction z using primesLT_induction generalizing y with
  | h z ih =>
    constructor
    · rw [sieve_eq, indicator_eq, admitted_true]
      refine sub_le_sub_left (sum_le_sum fun p hp ↦ ?_) _
      exact (ih p (mem_filter.1 hp).1 (y / p)).2
    · rw [sieve_eq, indicator_eq]
      refine sub_le_sub_left ?_ _
      calc ∑ p ∈ (admitted beta false y z).filter (· ∣ m), sieve beta (!false) (y / p) p m
          ≤ ∑ p ∈ (admitted beta false y z).filter (· ∣ m), indicator p m :=
            sum_le_sum fun p hp ↦
              (ih p (admitted_subset (mem_filter.1 hp).1) (y / p)).1
        _ ≤ ∑ p ∈ (primesLT z).filter (· ∣ m), indicator p m :=
            sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ admitted_subset)
              fun p _ _ ↦ indicator_nonneg p m
theorem lt_of_mem_B (hbeta : 1 ≤ beta) (hd : d ∈ B beta lower y z)
    (hω : (if lower then 2 else 1) ≤ #d.primeFactors) : (d : ℝ) < y := by
  induction z using primesLT_induction generalizing lower y d with
  | h z ih =>
    rcases mem_B.1 hd with rfl | ⟨p, hp, e, he, rfl⟩
    · cases lower <;> simp at hω
    have hpz := admitted_subset hp
    have hpp := prime_of_mem_primesLT hpz
    have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [card_primeFactors_mul_of_mem_B hpp he] at hω
    have key : (if (!lower) then 2 else 1) ≤ #e.primeFactors → ((p * e : ℕ) : ℝ) < y := by
      intro h
      have := ih p hpz he h
      push_cast
      rwa [lt_div_iff₀' hpos] at this
    cases lower
    · rw [mem_admitted] at hp
      have hcut : (p : ℝ) ^ (beta + 1) < y := hp.2.resolve_left (by simp)
      by_cases h2 : 2 ≤ #e.primeFactors
      · exact key (by simpa using h2)
      have he' : e ≤ p ^ #e.primeFactors := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_B he)]
        exact prod_le_pow_card _ _ _ fun q hq ↦
          (Nat.cast_lt.1 (lt_of_mem_primesLT (primeFactors_subset_of_mem_B he hq))).le
      have hpe : p * e ≤ p ^ 2 := by
        calc p * e ≤ p * p ^ #e.primeFactors := Nat.mul_le_mul_left p he'
          _ = p ^ (#e.primeFactors + 1) := by ring
          _ ≤ p ^ 2 := Nat.pow_le_pow_right hpp.pos (by omega)
      have hpow : (p : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ (beta + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hpp.one_lt.le) (by norm_num; linarith)
      exact (le_trans (by exact_mod_cast hpe) hpow).trans_lt hcut
    · exact key (by simp at hω ⊢; omega)
theorem lt_of_mem_B_level (hbeta : 1 ≤ beta) (hz : 2 ≤ z) (hzy : z ≤ y)
    (hd : d ∈ B beta lower y z) : (d : ℝ) < y := by
  by_cases h2 : 2 ≤ #d.primeFactors
  · exact lt_of_mem_B hbeta hd (by split_ifs <;> omega)
  by_cases hd1 : d = 1
  · subst d
    norm_num only [Nat.cast_one]
    linarith
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hqmem : q ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqd, (squarefree_of_mem_B hd).ne_zero⟩
  have hsingleton : d.primeFactors = {q} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hqmem, fun p hp => ?_⟩
    exact card_le_one.mp (by omega) p hp q hqmem
  have hdq : d = q := by
    rw [← Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_B hd), hsingleton]
    simp
  rw [hdq]
  exact (lt_of_prime_dvd_of_mem_B hq hd hqd).trans_le hzy
theorem B_subset_lvl (beta y z : ℝ) (lower : Bool)
    (hbeta : 1 ≤ beta) (hz : 2 ≤ z) (hzy : z ≤ y) :
    B beta lower y z ⊆ lvl z y := by
  intro d hd
  refine mem_filter.mpr ⟨?_, squarefree_of_mem_B hd, ?_⟩
  · exact mem_range.mpr (Nat.lt_ceil.mpr (lt_of_mem_B_level hbeta hz hzy hd))
  · intro p hp
    exact lt_of_mem_primesLT (primeFactors_subset_of_mem_B hd hp)
theorem sieveSupport : SieveSupport := by
  refine ⟨sieve_le_indicator_le, ?_, B_subset_lvl, pin_24, pin_25, pin_8, pin_17_half⟩
  intro beta y z lower d hd
  exact ⟨squarefree_of_mem_B hd,
    fun p hp => lt_of_mem_primesLT (primeFactors_subset_of_mem_B hd hp)⟩
end FundLemmaSupport
end
section
namespace FundLemmaWeightAssembly
open Finset FundLemma FundLemmaPlan
open Classical
def ScalarTail : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ) (t : ℝ), b ≤ 1 → 0 ≤ t →
    (∀ n ∈ S, 2 ≤ n ∧ n % 2 = b ∧ t < (n : ℝ)) →
    (∑ n ∈ S, (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ))) ≤
      Real.exp (-1 - t)
theorem v_nonneg (g : ℕ → ℝ) (z : ℝ) (hg : admissibleDensity g z) :
    0 ≤ V g z := by
  apply Finset.prod_nonneg
  intro p hp
  exact sub_nonneg.mpr (le_of_lt (hg p hp).2)
theorem depth_sum_le
    (hL : Localisation) (hB : OneDepthBound) (hT : ScalarTail)
    (kappa K z D : ℝ) (g : ℕ → ℝ) (b : ℕ)
    (hk : 0 < kappa) (hK : 1 ≤ K) (hz : 2 ≤ z) (hD : 0 < D)
    (hg : admissibleDensity g z) (hdim : Dim g kappa K z)
    (hb : b ≤ 1) (ht : 0 ≤ sifting D z - (9 * kappa + 1))
    (hpar : ∀ n : ℕ, n % 2 = b → parityRange (9 * kappa + 1) D z n)
    (hmin : ∀ n : ℕ, n % 2 = b → sifting D z - (9 * kappa + 1) < (n : ℝ) →
      2 ≤ n) :
    (∑ n ∈ (range ((primesLT z).card + 1)).filter (fun n => n % 2 = b),
      Vn (9 * kappa + 1) g D z n) ≤
        V g z * K ^ 10 * Real.exp (9 * kappa - sifting D z) := by
  let t := sifting D z - (9 * kappa + 1)
  let S : Finset ℕ := (range ((primesLT z).card + 1)).filter (fun n => n % 2 = b)
  let T : Finset ℕ := S.filter (fun (n : ℕ) => t < (n : ℝ))
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hvanish : ∀ (n : ℕ), n ∈ S → n ∉ T → Vn (9 * kappa + 1) g D z n = 0 := by
    intro n hn hnt
    have hnle : (n : ℝ) ≤ t := by
      by_contra hnle
      exact hnt (Finset.mem_filter.mpr ⟨hn, lt_of_not_ge hnle⟩)
    exact (hL.2 (9 * kappa + 1) D z n (by linarith) hD hz hnle).2 g
  have heq : (∑ n ∈ T, Vn (9 * kappa + 1) g D z n) =
      ∑ n ∈ S, Vn (9 * kappa + 1) g D z n :=
    Finset.sum_subset hsub hvanish
  have hTmem : ∀ (n : ℕ), n ∈ T → 2 ≤ n ∧ n % 2 = b ∧ t < (n : ℝ) := by
    intro n hn
    obtain ⟨hnS, hnt⟩ := Finset.mem_filter.mp hn
    have hnb : n % 2 = b := (Finset.mem_filter.mp hnS).2
    exact ⟨hmin n hnb hnt, hnb, hnt⟩
  have hC : 0 ≤ V g z * K ^ 10 := mul_nonneg (v_nonneg g z hg) (pow_nonneg (by linarith) _)
  calc
    (∑ n ∈ S, Vn (9 * kappa + 1) g D z n) =
        ∑ n ∈ T, Vn (9 * kappa + 1) g D z n := heq.symm
    _ ≤ ∑ n ∈ T, V g z * K ^ 10 *
        (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact hB.2.2.2 kappa K D z g n hk hK hD hz
        (by have := (hTmem n hn).1; omega) hg hdim (hpar n (hTmem n hn).2.1)
    _ = V g z * K ^ 10 *
        (∑ n ∈ T, (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ))) := by
      rw [Finset.mul_sum]
    _ ≤ V g z * K ^ 10 * Real.exp (-1 - t) :=
      mul_le_mul_of_nonneg_left (hT T b t hb ht hTmem) hC
    _ = V g z * K ^ 10 * Real.exp (9 * kappa - sifting D z) := by
      congr 2
      dsimp [t]
      ring
theorem lower_from_tail
    (hM : MainTermIdentity) (hL : Localisation) (hB : OneDepthBound)
    (hT : ScalarTail) : LowerWeight := by
  intro kappa K z D hk hK hz hD hs g hg hdim
  have ht : 0 ≤ sifting D z - (9 * kappa + 1) := by linarith
  have hpar : ∀ n : ℕ, n % 2 = 0 → parityRange (9 * kappa + 1) D z n := by
    intro n hn
    simpa [parityRange, hn] using hs
  have hmin : ∀ n : ℕ, n % 2 = 0 →
      sifting D z - (9 * kappa + 1) < (n : ℝ) → 2 ≤ n := by
    intro n hn hnt
    have hnpos : 0 < n := by exact_mod_cast (lt_of_le_of_lt ht hnt)
    omega
  have hsum := depth_sum_le hL hB hT kappa K z D g 0 hk hK hz hD hg hdim
    (by norm_num) ht hpar hmin
  have hid := hM.1 (9 * kappa + 1) D z g
  nlinarith
theorem upper_from_tail
    (hM : MainTermIdentity) (hL : Localisation) (hB : OneDepthBound)
    (hT : ScalarTail) : UpperWeight := by
  intro kappa K z D hk hK hz hD hs g hg hdim
  have ht1 : 1 ≤ sifting D z - (9 * kappa + 1) := by linarith
  have ht : 0 ≤ sifting D z - (9 * kappa + 1) := by linarith
  have hpar : ∀ n : ℕ, n % 2 = 1 → parityRange (9 * kappa + 1) D z n := by
    intro n hn
    simp only [parityRange, hn, Nat.one_ne_zero, ↓reduceIte]
    linarith
  have hmin : ∀ n : ℕ, n % 2 = 1 →
      sifting D z - (9 * kappa + 1) < (n : ℝ) → 2 ≤ n := by
    intro n _ hnt
    have hn1 : 1 < n := by exact_mod_cast (lt_of_le_of_lt ht1 hnt)
    omega
  have hsum := depth_sum_le hL hB hT kappa K z D g 1 hk hK hz hD hg hdim
    (by norm_num) ht hpar hmin
  have hid := hM.2.1 (9 * kappa + 1) D z g
  nlinarith
end FundLemmaWeightAssembly
end
section
namespace FundLemmaWeightTail
open Finset
theorem factorial_lower (n : ℕ) (hn : 2 ≤ n) :
    Real.exp 2 / 2 * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    rw [this]; simp [Nat.factorial]; field_simp; ring_nf; norm_num
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have key : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 / (m : ℝ))
      have h0 : 0 ≤ 1 + 1 / (m : ℝ) := by positivity
      calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m :=
            pow_le_pow_left₀ h0 (by linarith) m
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp
    have hid : (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
        = ((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / (m : ℝ)) ^ m * (((m : ℝ) + 1) / Real.exp 1) := by
      push_cast
      have : (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / m := by field_simp
      rw [this, div_pow, div_pow, div_pow, pow_succ, pow_succ]
      field_simp
    rw [hid, Nat.factorial_succ]; push_cast
    have hA : 0 ≤ Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    have hB : 0 ≤ ((m : ℝ) + 1) / Real.exp 1 := by positivity
    calc Real.exp 2 / 2 * (((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / (m : ℝ)) ^ m * (((m : ℝ) + 1) / Real.exp 1))
        = (Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m) * (1 + 1 / (m : ℝ)) ^ m * (((m : ℝ) + 1) / Real.exp 1) := by ring
      _ ≤ (Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m) * Real.exp 1 * (((m : ℝ) + 1) / Real.exp 1) := by
          gcongr
      _ = (Real.exp 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m) * ((m : ℝ) + 1) := by field_simp
      _ ≤ (m.factorial : ℝ) * ((m : ℝ) + 1) := by gcongr
      _ = ((m : ℝ) + 1) * (m.factorial : ℝ) := by ring
noncomputable def a : ℝ := Real.exp (10 / 9) / 9
theorem a_pos : 0 < a := by unfold a; positivity
theorem e_lt : Real.exp 1 < (11 : ℝ) / 4 := by
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith
theorem a_lt : a < (11 : ℝ) / 32 := by
  have h9 : Real.exp (1 / 9) < 1 / (1 - 1 / 9) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have hsplit : Real.exp (10 / 9) = Real.exp 1 * Real.exp (1 / 9) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hmul : Real.exp 1 * Real.exp (1 / 9) < (11 / 4 : ℝ) * (9 / 8) := by
    calc
      _ < (11 / 4 : ℝ) * Real.exp (1 / 9) :=
        mul_lt_mul_of_pos_right e_lt (Real.exp_pos _)
      _ < (11 / 4 : ℝ) * (9 / 8) := by
        apply mul_lt_mul_of_pos_left _ (by norm_num)
        norm_num at h9 ⊢
        exact h9
  unfold a
  rw [hsplit]
  linarith
theorem ae_le_one : a * Real.exp 1 ≤ 1 := by
  have h := mul_le_mul (le_of_lt a_lt) (le_of_lt e_lt)
    (le_of_lt (Real.exp_pos 1)) (by norm_num : (0 : ℝ) ≤ 11 / 32)
  norm_num at h
  linarith
theorem coefficient_le : 2 * Real.exp 1 * a ^ 2 ≤ 1 - a := by
  have ha : 0 ≤ a := le_of_lt a_pos
  have he : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  have hasq : a ^ 2 ≤ (11 / 32 : ℝ) ^ 2 := by nlinarith [a_lt]
  have hprod := mul_le_mul (by linarith [e_lt] : 2 * Real.exp 1 ≤ 2 * (11 / 4 : ℝ))
    hasq (sq_nonneg a) (by norm_num : (0 : ℝ) ≤ 2 * (11 / 4))
  nlinarith [a_lt]
theorem term_le_geometric (n : ℕ) (hn : 2 ≤ n) :
    (((n : ℝ) * a / Real.exp 1) ^ n / (n.factorial : ℝ)) ≤
      (2 / Real.exp 1 ^ 2) * a ^ n := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hfac := factorial_lower n hn
  have ha : 0 ≤ a := le_of_lt a_pos
  have hC : 0 ≤ (2 / Real.exp 1 ^ 2) * a ^ n := by positivity
  rw [div_le_iff₀ hf]
  calc
    ((n : ℝ) * a / Real.exp 1) ^ n =
      ((2 / Real.exp 1 ^ 2) * a ^ n) *
        (Real.exp 2 / 2 * ((n : ℝ) / Real.exp 1) ^ n) := by
      rw [he2, div_pow, mul_pow, div_pow]
      field_simp
    _ ≤ ((2 / Real.exp 1 ^ 2) * a ^ n) * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfac hC
theorem all_integer_tail (S : Finset ℕ) (t : ℝ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ t < (n : ℝ)) :
    (∑ n ∈ S, (((n : ℝ) * a / Real.exp 1) ^ n / (n.factorial : ℝ))) ≤
      Real.exp (-1 - t) := by
  by_cases hne : S.Nonempty
  · let m : ℕ := S.min' hne
    let M : ℕ := S.max' hne + 1
    have hmS : m ∈ S := Finset.min'_mem S hne
    have hm2 : 2 ≤ m := (hS m hmS).1
    have hmt : t < (m : ℝ) := (hS m hmS).2
    have ha : 0 ≤ a := le_of_lt a_pos
    have ha1 : a < 1 := by linarith [a_lt]
    have hd : 0 < 1 - a := by linarith
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hC : 0 ≤ 2 / Real.exp 1 ^ 2 := by positivity
    have hsub : S ⊆ Ico m M := by
      intro n hn
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le S n hn,
        Nat.lt_succ_of_le (Finset.le_max' S n hn)⟩
    have hgeom : (∑ n ∈ S, a ^ n) ≤ a ^ m / (1 - a) := by
      calc
        _ ≤ ∑ n ∈ Ico m M, a ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
        _ ≤ a ^ m / (1 - a) := geom_sum_Ico_le_of_lt_one ha ha1
    have hq : (∑ n ∈ S, (((n : ℝ) * a / Real.exp 1) ^ n / (n.factorial : ℝ))) ≤
        (2 / Real.exp 1 ^ 2) * (a ^ m / (1 - a)) := by
      calc
        _ ≤ ∑ n ∈ S, (2 / Real.exp 1 ^ 2) * a ^ n := by
          apply Finset.sum_le_sum
          intro n hn
          exact term_le_geometric n (hS n hn).1
        _ = (2 / Real.exp 1 ^ 2) * ∑ n ∈ S, a ^ n := by rw [Finset.mul_sum]
        _ ≤ (2 / Real.exp 1 ^ 2) * (a ^ m / (1 - a)) :=
          mul_le_mul_of_nonneg_left hgeom hC
    have hexpm : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
      simpa using Real.exp_nat_mul (1 : ℝ) m
    have hpow : (a * Real.exp 1) ^ m ≤ (a * Real.exp 1) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) ae_le_one hm2
    have hprod : a ^ m * Real.exp (1 + t) ≤ Real.exp 1 * (a * Real.exp 1) ^ 2 := by
      calc
        _ = Real.exp 1 * (a ^ m * Real.exp t) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp 1 * (a ^ m * Real.exp (m : ℝ)) := by
          gcongr
        _ = Real.exp 1 * (a * Real.exp 1) ^ m := by rw [hexpm, mul_pow]
        _ ≤ Real.exp 1 * (a * Real.exp 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow he.le
    have hcancel : Real.exp (-1 - t) * Real.exp (1 + t) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2 <;> ring
    apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (1 + t))).mp
    rw [hcancel]
    calc
      _ ≤ ((2 / Real.exp 1 ^ 2) * (a ^ m / (1 - a))) * Real.exp (1 + t) :=
        mul_le_mul_of_nonneg_right hq (le_of_lt (Real.exp_pos _))
      _ = ((2 / Real.exp 1 ^ 2) / (1 - a)) * (a ^ m * Real.exp (1 + t)) := by ring
      _ ≤ ((2 / Real.exp 1 ^ 2) / (1 - a)) * (Real.exp 1 * (a * Real.exp 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 2 * Real.exp 1 * a ^ 2 / (1 - a) := by field_simp
      _ ≤ 1 := (div_le_one hd).mpr coefficient_le
  · have hSE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hSE, Finset.sum_empty]
    exact le_of_lt (Real.exp_pos _)
end FundLemmaWeightTail
end
section
namespace FundLemmaWeight
open FundLemmaPlan
theorem scalar_tail : FundLemmaWeightAssembly.ScalarTail := by
  intro S b t _ _ hS
  have hmin : ∀ n ∈ S, 2 ≤ n ∧ t < (n : ℝ) := by
    intro n hn
    exact ⟨(hS n hn).1, (hS n hn).2.2⟩
  simpa only [decay, FundLemmaWeightTail.a] using
    FundLemmaWeightTail.all_integer_tail S t hmin
theorem lower_of (h16 : MainTermIdentity) (h17 : Localisation)
    (h18 : OneDepthBound) : LowerWeight :=
  FundLemmaWeightAssembly.lower_from_tail h16 h17 h18 scalar_tail
theorem upper_of (h16 : MainTermIdentity) (h17 : Localisation)
    (h18 : OneDepthBound) : UpperWeight :=
  FundLemmaWeightAssembly.upper_from_tail h16 h17 h18 scalar_tail
end FundLemmaWeight
end
section
namespace MTIAnth
open Finset FundLemma FundLemmaPlan
open Classical
theorem mem_primesLT {z : ℝ} {p : ℕ} : p ∈ primesLT z ↔ p < ⌈z⌉₊ ∧ p.Prime := by
  unfold primesLT
  rw [Finset.mem_filter, Finset.mem_range]
theorem mem_primesLT_natCast {p q : ℕ} : q ∈ primesLT (p : ℝ) ↔ q < p ∧ q.Prime := by
  rw [mem_primesLT, Nat.ceil_natCast]
theorem primesLT_sub {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) : primesLT (p : ℝ) ⊆ primesLT z := by
  intro q hq
  rw [mem_primesLT_natCast] at hq
  rw [mem_primesLT] at hp ⊢
  exact ⟨lt_trans hq.1 hp.1, hq.2⟩
theorem card_primesLT_lt {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) :
    (primesLT (p : ℝ)).card < (primesLT z).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (primesLT_sub hp)]
  exact ⟨p, hp, fun h => lt_irrefl p (mem_primesLT_natCast.mp h).1⟩
theorem V_rec (g : ℕ → ℝ) (z : ℝ) : V g z = 1 - ∑ p ∈ primesLT z, g p * V g p := by
  unfold V
  rw [Finset.prod_one_sub_ordered]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext q
  rw [Finset.mem_filter, mem_primesLT, mem_primesLT_natCast]
  have := (mem_primesLT.mp hp).1
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨lt_trans h1 this, h2⟩, h1⟩
theorem B_unfold (beta : ℝ) (f : Bool) (y z : ℝ) :
    B beta f y z = insert 1 ((admitted beta f y z).attach.biUnion fun p =>
      (B beta (!f) (y / p.1) p.1).image (p.1 * ·)) := by
  rw [B]
theorem mem_admitted {beta : ℝ} {f : Bool} {y z : ℝ} {p : ℕ} :
    p ∈ admitted beta f y z ↔ p ∈ primesLT z ∧ (f = true ∨ (p : ℝ) ^ (beta + 1) < y) := by
  unfold admitted
  rw [Finset.mem_filter]
theorem B_support (beta : ℝ) : ∀ (k : ℕ) (f : Bool) (y z : ℝ), ⌈z⌉₊ = k →
    ∀ d ∈ B beta f y z, 0 < d ∧ ∀ q ∈ d.primeFactors, q < k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f y z hk d hd
    rw [B_unfold] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨one_pos, by simp⟩
    · obtain ⟨⟨p, hp⟩, _, hd⟩ := Finset.mem_biUnion.mp hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      have hp1 := mem_primesLT.mp (mem_admitted.mp hp).1
      rw [hk] at hp1
      obtain ⟨he0, hef⟩ := ih p hp1.1 (!f) (y / p) p (Nat.ceil_natCast p) e he
      refine ⟨Nat.mul_pos hp1.2.pos he0, ?_⟩
      intro q hq
      rw [Nat.primeFactors_mul hp1.2.ne_zero he0.ne', Finset.mem_union, hp1.2.primeFactors,
        Finset.mem_singleton] at hq
      rcases hq with rfl | hq
      · exact hp1.1
      · exact lt_trans (hef q hq) hp1.1
theorem mu_one : mu 1 = 1 := by simp [mu]
theorem gm_one (g : ℕ → ℝ) : gm g 1 = 1 := by simp [gm]
theorem mu_mul_prime {p e : ℕ} (hp : p.Prime) (hpe : ¬ p ∣ e) : mu (p * e) = - mu e := by
  unfold mu
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe), ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring
theorem gm_mul_prime (g : ℕ → ℝ) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hpe : p ∉ e.primeFactors) : gm g (p * e) = g p * gm g e := by
  unfold gm
  rw [Nat.primeFactors_mul hp.ne_zero he.ne', hp.primeFactors, ← Finset.insert_eq,
    Finset.prod_insert hpe]
theorem main_rec (beta : ℝ) (f : Bool) (g : ℕ → ℝ) (y z : ℝ) :
    main beta f g y z = 1 - ∑ p ∈ admitted beta f y z, g p * main beta (!f) g (y / p) p := by
  have hsupp : ∀ p ∈ admitted beta f y z, ∀ e ∈ B beta (!f) (y / p) p,
      0 < e ∧ ∀ q ∈ e.primeFactors, q < p := fun p _ e he =>
    B_support beta p (!f) (y / p) p (Nat.ceil_natCast p) e he
  have hprime : ∀ p ∈ admitted beta f y z, p.Prime := fun p hp =>
    (mem_primesLT.mp (mem_admitted.mp hp).1).2
  have h1 : 1 ∉ (admitted beta f y z).attach.biUnion
      (fun p => (B beta (!f) (y / p.1) p.1).image (p.1 * ·)) := by
    intro h
    obtain ⟨⟨p, hp⟩, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨e, _, he1⟩ := Finset.mem_image.mp h
    exact (hprime p hp).ne_one (Nat.eq_one_of_mul_eq_one_right he1)
  have hdisj : ((admitted beta f y z).attach : Set {x // x ∈ admitted beta f y z}).PairwiseDisjoint
      (fun p => (B beta (!f) (y / p.1) p.1).image (p.1 * ·)) := by
    intro p₁ _ p₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hd1
    obtain ⟨e₂, he₂, h⟩ := Finset.mem_image.mp hd2
    apply hne
    apply Subtype.ext
    have hp1 := hprime _ p₁.2
    have hp2 := hprime _ p₂.2
    obtain ⟨he1pos, hf1⟩ := hsupp _ p₁.2 e₁ he₁
    obtain ⟨he2pos, hf2⟩ := hsupp _ p₂.2 e₂ he₂
    have h' : p₂.1 * e₂ = p₁.1 * e₁ := h
    have a : p₁.1 ≤ p₂.1 := by
      have hdvd : p₁.1 ∣ p₂.1 * e₂ := ⟨e₁, h'⟩
      rcases (Nat.Prime.dvd_mul hp1).mp hdvd with h'' | h''
      · exact Nat.le_of_dvd hp2.pos h''
      · exact (hf2 _ (Nat.mem_primeFactors.mpr ⟨hp1, h'', he2pos.ne'⟩)).le
    have b : p₂.1 ≤ p₁.1 := by
      have hdvd : p₂.1 ∣ p₁.1 * e₁ := ⟨e₂, h'.symm⟩
      rcases (Nat.Prime.dvd_mul hp2).mp hdvd with h'' | h''
      · exact Nat.le_of_dvd hp1.pos h''
      · exact (hf1 _ (Nat.mem_primeFactors.mpr ⟨hp2, h'', he1pos.ne'⟩)).le
    omega
  unfold main
  rw [B_unfold beta f y z, Finset.sum_insert h1, Finset.sum_biUnion hdisj, mu_one, gm_one, one_mul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_attach (admitted beta f y z)
    (fun p => ∑ d ∈ (B beta (!f) (y / p) p).image (p * ·), mu d * gm g d)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (hprime p hp).pos h),
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨he0, hef⟩ := hsupp p hp e he
  have hpe : p ∉ e.primeFactors := fun h => lt_irrefl p (hef p h)
  have hpd : ¬ p ∣ e := fun h => hpe (Nat.mem_primeFactors.mpr ⟨hprime p hp, h, he0.ne'⟩)
  rw [mu_mul_prime (hprime p hp) hpd, gm_mul_prime g (hprime p hp) he0 hpe]
  ring
theorem ordered_insert {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) :
    ordered (insert p T) = p :: ordered T := by
  unfold ordered
  exact Finset.sort_insert _ (fun b hb => (h b hb).le) (fun hp => lt_irrefl p (h p hp))
theorem prefixProd_insert {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) (m : ℕ) :
    prefixProd (insert p T) (m + 1) = p * prefixProd T m := by
  unfold prefixProd
  rw [ordered_insert h, List.take_succ_cons, List.prod_cons, Nat.cast_mul]
theorem prefixProd_zero (T : Finset ℕ) : prefixProd T 0 = 1 := by
  simp [prefixProd]
theorem primeAt_insert_one {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) :
    primeAt (insert p T) 1 = p := by
  unfold primeAt
  rw [ordered_insert h]
  rfl
theorem primeAt_insert {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) {m : ℕ} (hm : 1 ≤ m) :
    primeAt (insert p T) (m + 1) = primeAt T m := by
  unfold primeAt
  rw [ordered_insert h]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp
theorem cut_insert {beta : ℝ} {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) {m : ℕ} (hm : 1 ≤ m) :
    cut beta (insert p T) (m + 1) = p * cut beta T m := by
  unfold cut
  rw [prefixProd_insert h, primeAt_insert h hm]
  ring
theorem cut_insert_one {beta : ℝ} {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) (hp : 0 < p) :
    cut beta (insert p T) 1 = (p : ℝ) ^ (beta + 1) := by
  unfold cut
  rw [primeAt_insert_one h, prefixProd_insert h 0, prefixProd_zero,
    Real.rpow_add_one (Nat.cast_ne_zero.mpr hp.ne')]
  ring
theorem mem_failures {beta D z : ℝ} {n : ℕ} {T : Finset ℕ} :
    T ∈ failures beta D z n ↔ T ⊆ primesLT z ∧ T.card = n ∧ 0 < n ∧ D ≤ cut beta T n ∧
      ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → cut beta T m < D := by
  unfold failures
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  simp only [and_assoc]
theorem lt_of_mem_failures {beta y : ℝ} {p n : ℕ} {T : Finset ℕ} (hT : T ∈ failures beta y p n) :
    ∀ q ∈ T, q < p := fun q hq => (mem_primesLT_natCast.mp ((mem_failures.mp hT).1 hq)).1
theorem failures_succ (beta y z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    failures beta y z (n + 1) =
      ((primesLT z).filter (fun p : ℕ => (n + 1) % 2 = 0 ∨ (p : ℝ) ^ (beta + 1) < y)).biUnion
        (fun p => (failures beta (y / p) p n).image (insert p)) := by
  ext T
  rw [Finset.mem_biUnion]
  constructor
  · intro hT
    obtain ⟨hsub, hcard, -, hcut, htest⟩ := mem_failures.mp hT
    have hne : T.Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    have hpT : T.max' hne ∈ T := T.max'_mem hne
    have hlt : ∀ q ∈ T.erase (T.max' hne), q < T.max' hne := fun q hq =>
      lt_of_le_of_ne (T.le_max' q (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq)
    have hTeq : T = insert (T.max' hne) (T.erase (T.max' hne)) := (Finset.insert_erase hpT).symm
    have hpz := hsub hpT
    have hpp : (T.max' hne).Prime := (mem_primesLT.mp hpz).2
    have hp0 : (0 : ℝ) < (T.max' hne : ℕ) := by exact_mod_cast hpp.pos
    refine ⟨T.max' hne, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨hpz, ?_⟩
      by_cases hpar : (n + 1) % 2 = 0
      · exact Or.inl hpar
      · right
        have := htest 1 one_pos (by omega) (by omega)
        rw [hTeq, cut_insert_one hlt hpp.pos] at this
        exact this
    · rw [Finset.mem_image]
      refine ⟨T.erase (T.max' hne), ?_, hTeq.symm⟩
      rw [mem_failures]
      refine ⟨?_, ?_, by omega, ?_, ?_⟩
      · intro q hq
        rw [mem_primesLT_natCast]
        exact ⟨hlt q hq, (mem_primesLT.mp (hsub (Finset.mem_of_mem_erase hq))).2⟩
      · rw [Finset.card_erase_of_mem hpT, hcard]
        rfl
      · rw [hTeq, cut_insert hlt hn] at hcut
        rw [div_le_iff₀' hp0]
        exact hcut
      · intro m hm0 hmn hmpar
        have := htest (m + 1) (by omega) (by omega) (by omega)
        rw [hTeq, cut_insert hlt hm0] at this
        rw [lt_div_iff₀' hp0]
        exact this
  · rintro ⟨p, hp, hT⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hpz, hpar⟩ := hp
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hsub, hcard, -, hcut, htest⟩ := mem_failures.mp hT'
    have hlt := lt_of_mem_failures hT'
    have hpp : p.Prime := (mem_primesLT.mp hpz).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpT' : p ∉ T' := fun h => lt_irrefl p (hlt p h)
    rw [mem_failures]
    refine ⟨?_, ?_, by omega, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpz
      · exact primesLT_sub hpz (hsub hq)
    · rw [Finset.card_insert_of_notMem hpT', hcard]
    · rw [cut_insert hlt hn]
      rw [div_le_iff₀' hp0] at hcut
      exact hcut
    · intro m hm0 hmn hmpar
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [cut_insert_one hlt hpp.pos]
        rcases hpar with h | h
        · omega
        · exact h
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [cut_insert hlt (by omega : 1 ≤ k)]
        have := htest k (by omega) (by omega) (by omega)
        rw [lt_div_iff₀' hp0] at this
        exact this
theorem term_insert (g : ℕ → ℝ) {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) (hT : 1 ≤ T.card) :
    term g (insert p T) = g p * term g T := by
  have hpT : p ∉ T := fun hp => lt_irrefl p (h p hp)
  unfold term
  rw [Finset.prod_insert hpT, Finset.card_insert_of_notMem hpT, primeAt_insert h hT]
  ring
theorem Vn_succ (beta : ℝ) (g : ℕ → ℝ) (y z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Vn beta g y z (n + 1) =
      ∑ p ∈ (primesLT z).filter (fun p : ℕ => (n + 1) % 2 = 0 ∨ (p : ℝ) ^ (beta + 1) < y),
        g p * Vn beta g (y / p) p n := by
  unfold Vn
  rw [failures_succ beta y z hn, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro T hT
      rw [term_insert g (lt_of_mem_failures hT) (by rw [(mem_failures.mp hT).2.1]; exact hn)]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : p ∉ T₁ := fun h => lt_irrefl p (lt_of_mem_failures hT₁ p h)
      have h2 : p ∉ T₂ := fun h => lt_irrefl p (lt_of_mem_failures hT₂ p h)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
      exact congrArg (fun S => S.erase p) heq
  · intro p₁ _ p₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨T₂, hT₂, heq⟩ := Finset.mem_image.mp hT2
    apply hne
    have a : p₁ ∈ insert p₂ T₂ := by
      rw [heq]
      exact Finset.mem_insert_self p₁ T₁
    have b : p₂ ∈ insert p₁ T₁ := by
      rw [← heq]
      exact Finset.mem_insert_self p₂ T₂
    rcases Finset.mem_insert.mp a with a | a
    · exact a
    · rcases Finset.mem_insert.mp b with b | b
      · exact b.symm
      · have := lt_of_mem_failures hT₂ p₁ a
        have := lt_of_mem_failures hT₁ p₂ b
        omega
theorem cut_singleton {beta : ℝ} {p : ℕ} (hp : 0 < p) : cut beta {p} 1 = (p : ℝ) ^ (beta + 1) := by
  rw [← Finset.insert_empty]
  exact cut_insert_one (by simp) hp
theorem primeAt_singleton (p : ℕ) : primeAt {p} 1 = p := by
  unfold primeAt ordered
  rw [Finset.sort_singleton]
  rfl
theorem Vn_one (beta : ℝ) (g : ℕ → ℝ) (y z : ℝ) :
    Vn beta g y z 1 =
      ∑ p ∈ (primesLT z).filter (fun p : ℕ => ¬ (p : ℝ) ^ (beta + 1) < y), g p * V g p := by
  unfold Vn
  have hset : failures beta y z 1 =
      ((primesLT z).filter (fun p : ℕ => ¬ (p : ℝ) ^ (beta + 1) < y)).image (fun p => {p}) := by
    ext T
    rw [mem_failures, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hcard, -, hcut, -⟩
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨p, ?_, rfl⟩
      rw [Finset.mem_filter]
      have hpz := hsub (Finset.mem_singleton_self p)
      refine ⟨hpz, ?_⟩
      rw [cut_singleton (mem_primesLT.mp hpz).2.pos] at hcut
      exact not_lt.mpr hcut
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      refine ⟨Finset.singleton_subset_iff.mpr hp.1, Finset.card_singleton p, one_pos, ?_,
        fun m h1 h2 _ => by omega⟩
      rw [cut_singleton (mem_primesLT.mp hp.1).2.pos]
      exact not_lt.mp hp.2
  rw [hset, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  apply Finset.sum_congr rfl
  intro p _
  unfold term
  rw [Finset.prod_singleton, Finset.card_singleton, primeAt_singleton]
theorem Vn_zero (beta : ℝ) (g : ℕ → ℝ) (D z : ℝ) : Vn beta g D z 0 = 0 := by
  unfold Vn failures
  simp
theorem main_identity (beta : ℝ) (g : ℕ → ℝ) : ∀ N : ℕ, ∀ y z : ℝ, (primesLT z).card ≤ N →
    V g z - main beta true g y z =
        ∑ n ∈ range (N + 1), (if n % 2 = 0 then Vn beta g y z n else 0) ∧
    main beta false g y z - V g z =
        ∑ n ∈ range (N + 1), (if n % 2 = 1 then Vn beta g y z n else 0) := by
  intro N
  induction N with
  | zero =>
    intro y z hz
    have hemp : primesLT z = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hz)
    have hadm : ∀ f, admitted beta f y z = ∅ := fun f => by
      unfold admitted
      rw [hemp]
      rfl
    rw [main_rec beta true, main_rec beta false, V_rec, hadm, hadm, hemp]
    simp [Vn_zero]
  | succ N ih =>
    intro y z hz
    have hsub : ∀ p ∈ primesLT z, (primesLT (p : ℝ)).card ≤ N := fun p hp => by
      have := card_primesLT_lt hp
      omega
    constructor
    ·
      have hadm : admitted beta true y z = primesLT z := by
        unfold admitted
        exact Finset.filter_true_of_mem (fun p _ => Or.inl rfl)
      have step : ∀ p ∈ primesLT z, g p * main beta false g (y / p) p - g p * V g p =
          ∑ n ∈ range (N + 1), g p * (if n % 2 = 1 then Vn beta g (y / p) p n else 0) := by
        intro p hp
        rw [← Finset.mul_sum, ← (ih (y / p) p (hsub p hp)).2]
        ring
      have key : ∀ n ∈ range (N + 1),
          ∑ p ∈ primesLT z, g p * (if n % 2 = 1 then Vn beta g (y / p) p n else 0) =
            if (n + 1) % 2 = 0 then Vn beta g y z (n + 1) else 0 := by
        intro n _
        by_cases hpar : n % 2 = 1
        · rw [if_pos (by omega), Vn_succ beta g y z (by omega),
            Finset.filter_true_of_mem (fun p _ => Or.inl (by omega))]
          apply Finset.sum_congr rfl
          intro p _
          rw [if_pos hpar]
        · rw [if_neg (by omega)]
          apply Finset.sum_eq_zero
          intro p _
          rw [if_neg hpar, mul_zero]
      have e1 : ∑ p ∈ primesLT z, g p * main beta false g (y / p) p -
          ∑ p ∈ primesLT z, g p * V g p =
            ∑ n ∈ range (N + 1), (if (n + 1) % 2 = 0 then Vn beta g y z (n + 1) else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl step, Finset.sum_comm,
          Finset.sum_congr rfl key]
      rw [Finset.sum_range_succ', main_rec beta true, V_rec, hadm, Vn_zero]
      simp only [Bool.not_true]
      rw [← e1]
      simp
    ·
      have hadm : admitted beta false y z =
          (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y) := by
        unfold admitted
        apply Finset.filter_congr
        intro p _
        simp
      have step : ∀ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y),
          g p * V g p - g p * main beta true g (y / p) p =
            ∑ n ∈ range (N + 1), g p * (if n % 2 = 0 then Vn beta g (y / p) p n else 0) := by
        intro p hp
        rw [← Finset.mul_sum, ← (ih (y / p) p (hsub p (Finset.mem_filter.mp hp).1)).1]
        ring
      have key : ∀ n ∈ range (N + 1),
          ∑ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y),
              g p * (if n % 2 = 0 then Vn beta g (y / p) p n else 0) +
            (if n = 0 then Vn beta g y z 1 else 0) =
            if (n + 1) % 2 = 1 then Vn beta g y z (n + 1) else 0 := by
        intro n _
        by_cases h0 : n = 0
        · subst h0
          rw [if_pos rfl, if_pos (by norm_num)]
          rw [Finset.sum_eq_zero (fun p _ => by rw [if_pos rfl, Vn_zero, mul_zero]), zero_add]
        · rw [if_neg h0, add_zero]
          by_cases hpar : n % 2 = 0
          · rw [if_pos (by omega), Vn_succ beta g y z (by omega)]
            have hf : (primesLT z).filter
                (fun p : ℕ => (n + 1) % 2 = 0 ∨ (p : ℝ) ^ (beta + 1) < y) =
                (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y) := by
              apply Finset.filter_congr
              intro p _
              constructor
              · rintro (h | h)
                · omega
                · exact h
              · intro h
                exact Or.inr h
            rw [hf]
            apply Finset.sum_congr rfl
            intro p _
            rw [if_pos hpar]
          · rw [if_neg (by omega)]
            apply Finset.sum_eq_zero
            intro p _
            rw [if_neg hpar, mul_zero]
      have e1 : ∑ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y), g p * V g p -
          ∑ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y),
            g p * main beta true g (y / p) p + Vn beta g y z 1 =
            ∑ n ∈ range (N + 1), (if (n + 1) % 2 = 1 then Vn beta g y z (n + 1) else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl step, Finset.sum_comm,
          ← Finset.sum_congr rfl key, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq' (range (N + 1)) 0 (fun _ => Vn beta g y z 1)]
        simp
      have e2 := Vn_one beta g y z
      have e3 := Finset.sum_filter_add_sum_filter_not (primesLT z)
        (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y) (fun p => g p * V g p)
      rw [Finset.sum_range_succ', main_rec beta false, V_rec, hadm, Vn_zero]
      simp only [Bool.not_false]
      rw [← e1]
      simp only [Nat.zero_mod, zero_ne_one, if_false, add_zero]
      linarith
theorem primeAt_mem_or (T : Finset ℕ) (m : ℕ) : primeAt T m ∈ T ∨ primeAt T m = 1 := by
  unfold primeAt
  by_cases h : m - 1 < (ordered T).length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact (Finset.mem_sort _).mp (List.getElem_mem h)
  · right
    exact List.getD_eq_default _ _ (not_lt.mp h)
theorem V_nonneg_of {g : ℕ → ℝ} {z x : ℝ} (hg : admissibleDensity g z)
    (hx : primesLT x ⊆ primesLT z) : 0 ≤ V g x := by
  unfold V
  apply Finset.prod_nonneg
  intro p hp
  have := (hg p (hx hp)).2
  linarith
theorem Vn_nonneg (beta D z : ℝ) (g : ℕ → ℝ) (n : ℕ) (hg : admissibleDensity g z) :
    0 ≤ Vn beta g D z n := by
  unfold Vn
  apply Finset.sum_nonneg
  intro T hT
  have hsub := (mem_failures.mp hT).1
  unfold term
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    exact (hg p (hsub hp)).1
  · apply V_nonneg_of hg
    rcases primeAt_mem_or T T.card with h | h
    · exact primesLT_sub (hsub h)
    · rw [h]
      intro q hq
      rw [mem_primesLT_natCast] at hq
      obtain ⟨h1, h2⟩ := hq
      have : q = 0 := by omega
      subst this
      exact absurd h2 Nat.not_prime_zero
theorem primesLT_four : primesLT (4 : ℝ) = {2, 3} := by
  ext q
  rw [mem_primesLT, show ⌈(4 : ℝ)⌉₊ = 4 by norm_num]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    interval_cases q
    · exact absurd h2 Nat.not_prime_zero
    · exact absurd h2 Nat.not_prime_one
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, Nat.prime_two⟩
    · exact ⟨by norm_num, Nat.prime_three⟩
theorem primesLT_nat2 : primesLT ((2 : ℕ) : ℝ) = ∅ := by
  ext q
  rw [mem_primesLT_natCast]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  interval_cases q
  · exact Nat.not_prime_zero h2
  · exact Nat.not_prime_one h2
theorem primesLT_nat3 : primesLT ((3 : ℕ) : ℝ) = {2} := by
  ext q
  rw [mem_primesLT_natCast, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    interval_cases q
    · exact absurd h2 Nat.not_prime_zero
    · exact absurd h2 Nat.not_prime_one
    · rfl
  · rintro rfl
    exact ⟨by norm_num, Nat.prime_two⟩
theorem V_nat2 (g : ℕ → ℝ) : V g ((2 : ℕ) : ℝ) = 1 := by
  unfold V
  rw [primesLT_nat2, Finset.prod_empty]
theorem V_nat3 (g : ℕ → ℝ) : V g ((3 : ℕ) : ℝ) = 1 - g 2 := by
  unfold V
  rw [primesLT_nat3, Finset.prod_singleton]
theorem rpow_two_three : ((2 : ℕ) : ℝ) ^ ((2 : ℝ) + 1) = 8 := by
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num
theorem rpow_three_three : ((3 : ℕ) : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num
theorem pin_Vn1 (g : ℕ → ℝ) : Vn 2 g 24 4 1 = g 3 * (1 - g 2) := by
  rw [Vn_one, Finset.sum_filter, primesLT_four, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3),
    if_neg (by rw [rpow_two_three]; norm_num), if_pos (by rw [rpow_three_three]; norm_num), V_nat3]
  ring
theorem pin_Vn2 (g : ℕ → ℝ) : Vn 2 g 24 4 2 = g 2 * g 3 := by
  rw [Vn_succ 2 g 24 4 (le_refl 1), Finset.filter_true_of_mem (fun p _ => Or.inl (by norm_num)),
    primesLT_four, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3), Vn_one, Vn_one, primesLT_nat2,
    Finset.filter_empty, Finset.sum_empty, primesLT_nat3, Finset.sum_filter, Finset.sum_singleton,
    if_pos (by rw [rpow_two_three]; norm_num), V_nat2]
  ring
theorem set235 : ({2, 3, 5} : Finset ℕ) = insert 5 (insert 3 {2}) := by
  decide
theorem pin_ordered : ordered {2, 3, 5} = [5, 3, 2] := by
  rw [set235, ordered_insert (by intro q hq; simp at hq; omega),
    ordered_insert (by intro q hq; simp at hq; omega)]
  unfold ordered
  rw [Finset.sort_singleton]
theorem pin_primeAt : primeAt {2, 3, 5} 2 = 3 := by
  unfold primeAt
  rw [pin_ordered]
  rfl
theorem pin_prefixProd : prefixProd {2, 3, 5} 2 = 15 := by
  unfold prefixProd
  rw [pin_ordered]
  norm_num
theorem pin_cut : cut 2 {2, 3, 5} 2 = 135 := by
  unfold cut
  rw [pin_prefixProd, pin_primeAt, Real.rpow_two]
  norm_num
theorem mainTermIdentity : MainTermIdentity := by
  unfold MainTermIdentity
  refine ⟨?_, ?_, ?_, ?_, ?_, pin_ordered, pin_primeAt, pin_prefixProd, pin_cut⟩
  · intro beta D z g
    have h := (main_identity beta g _ D z le_rfl).1
    rw [Finset.sum_filter]
    linarith
  · intro beta D z g
    have h := (main_identity beta g _ D z le_rfl).2
    rw [Finset.sum_filter]
    linarith
  · intro beta D z g n hg
    exact Vn_nonneg beta D z g n hg
  · intro beta D z g
    exact Vn_zero beta g D z
  · intro g
    exact ⟨pin_Vn2 g, pin_Vn1 g⟩
end MTIAnth
end
section
namespace ODBProof1484
open Finset FundLemma FundLemmaPlan
open Classical
theorem mem_primesLT {z : ℝ} {p : ℕ} : p ∈ primesLT z ↔ p.Prime ∧ (p : ℝ) < z := by
  unfold primesLT
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact And.comm
theorem primesLT_eq_empty {x : ℝ} (hx : x ≤ 2) : primesLT x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  rw [mem_primesLT] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  linarith [hp.2]
theorem V_eq_one (g : ℕ → ℝ) {x : ℝ} (hx : x ≤ 2) : V g x = 1 := by
  unfold V
  rw [primesLT_eq_empty hx, Finset.prod_empty]
theorem primesLT_mono {x y : ℝ} (hxy : x ≤ y) : primesLT x ⊆ primesLT y := by
  intro p hp
  rw [mem_primesLT] at hp ⊢
  exact ⟨hp.1, lt_of_lt_of_le hp.2 hxy⟩
theorem V_split (g : ℕ → ℝ) {L z : ℝ} (hLz : L ≤ z) (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ p ∈ primesLT z ∧ L ≤ (p : ℝ)) :
    V g z = V g L * ∏ p ∈ P, (1 - g p) := by
  unfold V
  rw [← Finset.prod_filter_mul_prod_filter_not (primesLT z) (fun p : ℕ => (p : ℝ) < L)]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, mem_primesLT]
    constructor
    · rintro ⟨⟨hp, _⟩, hpL⟩
      exact ⟨hp, hpL⟩
    · rintro ⟨hp, hpL⟩
      exact ⟨⟨hp, lt_of_lt_of_le hpL hLz⟩, hpL⟩
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    rw [Finset.mem_filter, hP, not_lt]
theorem V_pos {g : ℕ → ℝ} {L z : ℝ} (hg : admissibleDensity g z) (hLz : L ≤ z) : 0 < V g L := by
  unfold V
  apply Finset.prod_pos
  intro p hp
  have := (hg p (primesLT_mono hLz hp)).2
  linarith
theorem V_anti {g : ℕ → ℝ} {z L x : ℝ} (hg : admissibleDensity g z) (hLx : L ≤ x) (hxz : x ≤ z) :
    V g x ≤ V g L := by
  rw [V_split g hLx ((primesLT x).filter (fun p : ℕ => L ≤ (p : ℝ))) (fun p => Finset.mem_filter)]
  have h1 := V_pos hg (le_trans hLx hxz)
  have h2 : ∏ p ∈ (primesLT x).filter (fun p : ℕ => L ≤ (p : ℝ)), (1 - g p) ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      have := (hg p (primesLT_mono hxz (Finset.mem_filter.mp hp).1)).2
      linarith
    · intro p hp
      have := (hg p (primesLT_mono hxz (Finset.mem_filter.mp hp).1)).1
      linarith
  calc V g L * _ ≤ V g L * 1 := mul_le_mul_of_nonneg_left h2 h1.le
    _ = V g L := mul_one _
theorem primeAt_spec (T : Finset ℕ) (n : ℕ) (hn : 0 < n) (hcard : T.card = n) :
    primeAt T n ∈ T ∧ ∀ p ∈ T, primeAt T n ≤ p := by
  have hlen : (ordered T).length = n := by
    unfold ordered
    rw [Finset.length_sort]
    exact hcard
  have hidx : n - 1 < (ordered T).length := by omega
  have hget : primeAt T n = (ordered T)[n - 1] := by
    unfold primeAt
    exact List.getD_eq_getElem _ _ hidx
  have hpw : List.Pairwise (fun a b : ℕ => a ≥ b) (ordered T) := by
    unfold ordered
    exact Finset.pairwise_sort _ _
  constructor
  · rw [hget]
    have h : (ordered T)[n - 1] ∈ ordered T := List.getElem_mem hidx
    unfold ordered at h
    exact (Finset.mem_sort _).mp h
  · intro p hp
    have hp' : p ∈ ordered T := by
      unfold ordered
      exact (Finset.mem_sort _).mpr hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    rw [hget]
    rcases lt_or_eq_of_le (show i ≤ n - 1 by omega) with h | h
    · exact (List.pairwise_iff_getElem.mp hpw) i (n - 1) hi hidx h
    · subst h
      exact le_refl _
theorem bernoulli_aux (S x : ℝ) (hS : 0 ≤ S) (hx : 0 ≤ x) (n : ℕ) :
    S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n ≤ (S + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hSx : 0 ≤ S + x := add_nonneg hS hx
    have hextra : 0 ≤ ((k : ℝ) + 1) * x * x * S ^ k := by positivity
    have expand : (S ^ (k + 1) + ((k : ℝ) + 1) * x * S ^ k) * (S + x) =
        S ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * x * S ^ (k + 1) +
          ((k : ℝ) + 1) * x * x * S ^ k := by
      push_cast
      ring
    calc S ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * x * S ^ (k + 1)
        ≤ (S ^ (k + 1) + ((k : ℝ) + 1) * x * S ^ k) * (S + x) := by
          rw [expand]
          linarith
      _ ≤ (S + x) ^ (k + 1) * (S + x) := mul_le_mul_of_nonneg_right ih hSx
      _ = (S + x) ^ (k + 1 + 1) := by ring
theorem esymm_le (f : ℕ → ℝ) (P : Finset ℕ) (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) :
    (∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (n.factorial : ℝ) ≤ (∑ p ∈ P, f p) ^ n := by
  induction P using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, zero_mul]
      exact pow_nonneg (le_refl _) _
  | insert a P ha ih =>
    have hfP : ∀ p ∈ P, 0 ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a P)
    cases n with
    | zero => simp
    | succ n =>
      have hdisj : Disjoint (P.powersetCard (n + 1)) ((P.powersetCard n).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_image] at hT2
        obtain ⟨T', _, rfl⟩ := hT2
        have hsub := (Finset.mem_powersetCard.mp hT1).1
        exact ha (hsub (Finset.mem_insert_self a T'))
      have hinj : Set.InjOn (insert a) (↑(P.powersetCard n) : Set (Finset ℕ)) := by
        intro T1 hT1 T2 hT2 h
        have h1 : a ∉ T1 := fun h' => ha ((Finset.mem_powersetCard.mp hT1).1 h')
        have h2 : a ∉ T2 := fun h' => ha ((Finset.mem_powersetCard.mp hT2).1 h')
        have := congrArg (fun T => Finset.erase T a) h
        simp only [Finset.erase_insert h1, Finset.erase_insert h2] at this
        exact this
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.sum_insert ha]
      have hins : ∀ T ∈ P.powersetCard n, ∏ p ∈ insert a T, f p = f a * ∏ p ∈ T, f p := by
        intro T hT
        have : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
        exact Finset.prod_insert this
      rw [Finset.sum_congr rfl hins, ← Finset.mul_sum]
      have h1 := ih hfP (n + 1)
      have h0 := ih hfP n
      have hS : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg hfP
      have hB := bernoulli_aux (∑ p ∈ P, f p) (f a) hS hfa n
      rw [Nat.factorial_succ] at h1 ⊢
      push_cast at h1 ⊢
      have h2 : ((n : ℝ) + 1) * f a * ((∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (n.factorial : ℝ))
          ≤ ((n : ℝ) + 1) * f a * (∑ p ∈ P, f p) ^ n :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
      calc ((∑ T ∈ P.powersetCard (n + 1), ∏ p ∈ T, f p) +
            f a * ∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (((n : ℝ) + 1) * (n.factorial : ℝ))
          = (∑ T ∈ P.powersetCard (n + 1), ∏ p ∈ T, f p) * (((n : ℝ) + 1) * (n.factorial : ℝ)) +
            ((n : ℝ) + 1) * f a * ((∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (n.factorial : ℝ)) := by
            ring
        _ ≤ (∑ p ∈ P, f p) ^ (n + 1) + ((n : ℝ) + 1) * f a * (∑ p ∈ P, f p) ^ n := add_le_add h1 h2
        _ ≤ (∑ p ∈ P, f p + f a) ^ (n + 1) := hB
        _ = (f a + ∑ p ∈ P, f p) ^ (n + 1) := by ring
theorem clauseA_core (beta D z L : ℝ) (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hg : admissibleDensity g z) (P : Finset ℕ) (hP : ∀ p, p ∈ P ↔ p ∈ primesLT z ∧ L ≤ (p : ℝ)) :
    VnCut beta g D z L n ≤ V g L * (∑ p ∈ P, g p) ^ n / (n.factorial : ℝ) := by
  unfold VnCut
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hmem : ∀ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
      T ∈ P.powersetCard n ∧ L ≤ (primeAt T n : ℝ) ∧ (primeAt T n : ℝ) < z ∧ T.card = n ∧
        T ⊆ primesLT z := by
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨hTf, hL⟩ := hT
    unfold failures at hTf
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hTf
    obtain ⟨⟨hsub, hcard⟩, _⟩ := hTf
    obtain ⟨hin, hmin⟩ := primeAt_spec T n hn hcard
    have hz : (primeAt T n : ℝ) < z := (mem_primesLT.mp (hsub hin)).2
    refine ⟨?_, hL, hz, hcard, hsub⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hcard⟩
    intro p hp
    rw [hP]
    exact ⟨hsub hp, le_trans hL (by exact_mod_cast hmin p hp)⟩
  rcases lt_or_ge L z with hLz | hzL
  ·
    have hVL : 0 < V g L := V_pos hg hLz.le
    have hterm : ∀ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
        term g T ≤ V g L * ∏ p ∈ T, g p := by
      intro T hT
      obtain ⟨_, hL, hz, hcard, hsub⟩ := hmem T hT
      unfold term
      rw [hcard]
      have hprod : 0 ≤ ∏ p ∈ T, g p := Finset.prod_nonneg (fun p hp => (hg p (hsub hp)).1)
      have hV : V g (primeAt T n) ≤ V g L := V_anti hg hL hz.le
      calc (∏ p ∈ T, g p) * V g (primeAt T n) ≤ (∏ p ∈ T, g p) * V g L :=
            mul_le_mul_of_nonneg_left hV hprod
        _ = V g L * ∏ p ∈ T, g p := mul_comm _ _
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => (hg p ((hP p).mp hp).1).1
    have hsubset : (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)) ⊆
        P.powersetCard n := fun T hT => (hmem T hT).1
    have hnonneg : ∀ T ∈ P.powersetCard n,
        T ∉ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)) →
          0 ≤ ∏ p ∈ T, g p := by
      intro T hT _
      exact Finset.prod_nonneg (fun p hp => hgP p ((Finset.mem_powersetCard.mp hT).1 hp))
    have hes := esymm_le g P hgP n
    have hes' : ∑ T ∈ P.powersetCard n, ∏ p ∈ T, g p ≤ (∑ p ∈ P, g p) ^ n / (n.factorial : ℝ) := by
      rw [le_div_iff₀ hfact]
      exact hes
    calc ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)), term g T
        ≤ ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
            V g L * ∏ p ∈ T, g p := Finset.sum_le_sum hterm
      _ = V g L * ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
            ∏ p ∈ T, g p := by rw [Finset.mul_sum]
      _ ≤ V g L * ∑ T ∈ P.powersetCard n, ∏ p ∈ T, g p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg) hVL.le
      _ ≤ V g L * ((∑ p ∈ P, g p) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hes' hVL.le
      _ = V g L * (∑ p ∈ P, g p) ^ n / (n.factorial : ℝ) := by ring
  ·
    have hempty : (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T hT
      obtain ⟨_, hL, hz, _, _⟩ := hmem T hT
      linarith
    have hPempty : P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp1, hp2⟩ := (hP p).mp hp
      have := (mem_primesLT.mp hp1).2
      linarith
    rw [hempty, hPempty, Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.pos_iff_ne_zero.mp hn),
      mul_zero, zero_div]
theorem clauseA (beta D z L : ℝ) (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hg : admissibleDensity g z) :
    VnCut beta g D z L n ≤ V g L * primeSum g z L ^ n / (n.factorial : ℝ) := by
  unfold primeSum
  exact clauseA_core beta D z L g n hn hg _ (fun p => Finset.mem_filter)
theorem clauseB_core (z L : ℝ) (g : ℕ → ℝ) (hLz : L ≤ z) (hg : admissibleDensity g z)
    (P : Finset ℕ) (hP : ∀ p, p ∈ P ↔ p ∈ primesLT z ∧ L ≤ (p : ℝ)) :
    ∑ p ∈ P, g p ≤ Real.log (V g L / V g z) := by
  have hsplit := V_split g hLz P hP
  have hVL := V_pos hg hLz
  have hfac : ∀ p ∈ P, 0 < 1 - g p := by
    intro p hp
    have := (hg p ((hP p).mp hp).1).2
    linarith
  have hQpos : 0 < ∏ p ∈ P, (1 - g p) := Finset.prod_pos hfac
  have hdiv : V g L / V g z = (∏ p ∈ P, (1 - g p))⁻¹ := by
    rw [hsplit]
    field_simp
  rw [hdiv, Real.log_inv, Real.log_prod (fun p hp => (hfac p hp).ne'), ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have := Real.log_le_sub_one_of_pos (hfac p hp)
  linarith
theorem clauseB (z L : ℝ) (g : ℕ → ℝ) (hLz : L ≤ z) (hg : admissibleDensity g z) :
    primeSum g z L ≤ Real.log (V g L / V g z) := by
  unfold primeSum
  exact clauseB_core z L g hLz hg _ (fun p => Finset.mem_filter)
theorem rho_props (kappa : ℝ) (hk : 0 < kappa) :
    0 < rho (9 * kappa + 1) ∧ rho (9 * kappa + 1) < 1 := by
  unfold rho
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]
    linarith
theorem neg_log_rho_le (kappa : ℝ) (hk : 0 < kappa) :
    -Real.log (rho (9 * kappa + 1)) ≤ 2 / (9 * kappa) := by
  have hr := rho_props kappa hk
  rw [← Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr.1)
  have e : (rho (9 * kappa + 1))⁻¹ - 1 = 2 / (9 * kappa) := by
    unfold rho
    have h1 : (9 * kappa + 1 - 1) ≠ 0 := by linarith
    have h2 : (9 * kappa + 1 + 1) ≠ 0 := by linarith
    field_simp
    ring
  linarith
theorem zn_facts (kappa z : ℝ) (n : ℕ) (hk : 0 < kappa) (hz : 1 < z) :
    1 < zn (9 * kappa + 1) z n ∧ zn (9 * kappa + 1) z n ≤ z ∧
      Real.log (zn (9 * kappa + 1) z n) =
        rho (9 * kappa + 1) ^ ((n : ℝ) / 2) * Real.log z := by
  have hr := rho_props kappa hk
  have hpos : 0 < rho (9 * kappa + 1) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hr.1 _
  have hle : rho (9 * kappa + 1) ^ ((n : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hr.1.le hr.2.le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · unfold zn
    exact Real.one_lt_rpow hz hpos
  · unfold zn
    calc z ^ (rho (9 * kappa + 1) ^ ((n : ℝ) / 2)) ≤ z ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz.le hle
      _ = z := Real.rpow_one z
  · unfold zn
    exact Real.log_rpow (by linarith) _
theorem ratio_bound (kappa z w : ℝ) (n : ℕ) (hk : 0 < kappa) (hz : 1 < z)
    (hw : zn (9 * kappa + 1) z n ≤ w) :
    (Real.log z / Real.log w) ^ kappa ≤ Real.exp ((n : ℝ) / 9) := by
  have hr := rho_props kappa hk
  obtain ⟨hzn1, _, hlogzn⟩ := zn_facts kappa z n hk hz
  have hr0 : 0 < rho (9 * kappa + 1) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hr.1 _
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hlogzn_pos : 0 < Real.log (zn (9 * kappa + 1) z n) := Real.log_pos hzn1
  have hlogw : Real.log (zn (9 * kappa + 1) z n) ≤ Real.log w :=
    Real.log_le_log (by linarith) hw
  have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le hlogzn_pos hlogw
  have hq : Real.log z / Real.log w ≤ 1 / rho (9 * kappa + 1) ^ ((n : ℝ) / 2) := by
    rw [div_le_div_iff₀ hlogw_pos hr0]
    rw [hlogzn] at hlogw
    linarith
  have hq0 : 0 ≤ Real.log z / Real.log w := div_nonneg hlogz.le hlogw_pos.le
  have hlog_inv : Real.log (1 / rho (9 * kappa + 1) ^ ((n : ℝ) / 2)) =
      ((n : ℝ) / 2) * (-Real.log (rho (9 * kappa + 1))) := by
    rw [one_div, Real.log_inv, Real.log_rpow hr.1]
    ring
  calc (Real.log z / Real.log w) ^ kappa ≤ (1 / rho (9 * kappa + 1) ^ ((n : ℝ) / 2)) ^ kappa :=
        Real.rpow_le_rpow hq0 hq hk.le
    _ = Real.exp (kappa * ((n : ℝ) / 2) * (-Real.log (rho (9 * kappa + 1)))) := by
        rw [Real.rpow_def_of_pos (by positivity), hlog_inv]
        ring_nf
    _ ≤ Real.exp ((n : ℝ) / 9) := by
        apply Real.exp_le_exp.mpr
        have h := neg_log_rho_le kappa hk
        calc kappa * ((n : ℝ) / 2) * (-Real.log (rho (9 * kappa + 1)))
            ≤ kappa * ((n : ℝ) / 2) * (2 / (9 * kappa)) := by
              apply mul_le_mul_of_nonneg_left h
              positivity
          _ = (n : ℝ) / 9 := by
              field_simp
theorem clauseC (kappa K z : ℝ) (g : ℕ → ℝ) (n : ℕ) (hk : 0 < kappa) (hK : 1 ≤ K) (hz : 2 ≤ z)
    (hg : admissibleDensity g z) (hdim : Dim g kappa K z) :
    V g (zn (9 * kappa + 1) z n) ≤ V g z * K * Real.exp ((n : ℝ) / 9) := by
  have hVz : 0 < V g z := V_pos hg le_rfl
  have hexp : 1 ≤ Real.exp ((n : ℝ) / 9) := Real.one_le_exp (by positivity)
  have hKexp : 1 ≤ K * Real.exp ((n : ℝ) / 9) := by nlinarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨_, hzn_le, _⟩ := zn_facts kappa z n hk (by linarith)
  rcases lt_or_eq_of_le hzn_le with hlt | heq
  · by_cases h2 : 2 ≤ zn (9 * kappa + 1) z n
    · have hD := hdim _ h2 hlt
      have hb := ratio_bound kappa z (zn (9 * kappa + 1) z n) n hk (by linarith) le_rfl
      calc V g (zn (9 * kappa + 1) z n)
          ≤ K * (Real.log z / Real.log (zn (9 * kappa + 1) z n)) ^ kappa * V g z := hD
        _ ≤ K * Real.exp ((n : ℝ) / 9) * V g z := by
            apply mul_le_mul_of_nonneg_right _ hVz.le
            exact mul_le_mul_of_nonneg_left hb hK0
        _ = V g z * K * Real.exp ((n : ℝ) / 9) := by ring
    · replace h2 := not_le.mp h2
      rw [V_eq_one g h2.le]
      rcases lt_or_eq_of_le hz with hz2 | hz2
      · have hD := hdim 2 le_rfl hz2
        rw [V_eq_one g le_rfl] at hD
        have hb := ratio_bound kappa z 2 n hk (by linarith) h2.le
        calc (1 : ℝ) ≤ K * (Real.log z / Real.log 2) ^ kappa * V g z := hD
          _ ≤ K * Real.exp ((n : ℝ) / 9) * V g z := by
              apply mul_le_mul_of_nonneg_right _ hVz.le
              exact mul_le_mul_of_nonneg_left hb hK0
          _ = V g z * K * Real.exp ((n : ℝ) / 9) := by ring
      · rw [← hz2, V_eq_one g le_rfl]
        linarith
  · rw [heq]
    calc V g z = V g z * 1 := (mul_one _).symm
      _ ≤ V g z * (K * Real.exp ((n : ℝ) / 9)) := mul_le_mul_of_nonneg_left hKexp hVz.le
      _ = V g z * K * Real.exp ((n : ℝ) / 9) := by ring
theorem scalar_bound (Vz K : ℝ) (n : ℕ) (hVz : 0 ≤ Vz) (hK : 1 ≤ K) (hn : 0 < n) :
    (Vz * K * Real.exp ((n : ℝ) / 9)) * (Real.log K + (n : ℝ) / 9) ^ n / (n.factorial : ℝ) ≤
      Vz * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) := by
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : Real.log K + (n : ℝ) / 9 ≤ ((n : ℝ) / 9) * Real.exp (9 * Real.log K / n) := by
    have hx := Real.add_one_le_exp (9 * Real.log K / n)
    have e : ((n : ℝ) / 9) * (9 * Real.log K / n + 1) = Real.log K + (n : ℝ) / 9 := by
      field_simp
    calc Real.log K + (n : ℝ) / 9 = ((n : ℝ) / 9) * (9 * Real.log K / n + 1) := e.symm
      _ ≤ ((n : ℝ) / 9) * Real.exp (9 * Real.log K / n) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
  have h2 : (Real.exp (9 * Real.log K / n)) ^ n = K ^ 9 := by
    rw [← Real.exp_nat_mul]
    have e : (n : ℝ) * (9 * Real.log K / n) = ((9 : ℕ) : ℝ) * Real.log K := by
      field_simp
      push_cast
      ring
    rw [e, Real.exp_nat_mul, Real.exp_log hK0]
  have h3 : (Real.log K + (n : ℝ) / 9) ^ n ≤ ((n : ℝ) / 9) ^ n * K ^ 9 := by
    calc (Real.log K + (n : ℝ) / 9) ^ n ≤ (((n : ℝ) / 9) * Real.exp (9 * Real.log K / n)) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
      _ = ((n : ℝ) / 9) ^ n * K ^ 9 := by rw [mul_pow, h2]
  have h4 : (n : ℝ) * decay / Real.exp 1 = ((n : ℝ) / 9) * Real.exp (1 / 9) := by
    unfold decay
    have e : Real.exp (10 / 9) = Real.exp (1 / 9) * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [e]
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
  have h5 : (Real.exp (1 / 9)) ^ n = Real.exp ((n : ℝ) / 9) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h4, mul_pow, h5]
  calc Vz * K * Real.exp ((n : ℝ) / 9) * (Real.log K + (n : ℝ) / 9) ^ n / (n.factorial : ℝ)
      ≤ Vz * K * Real.exp ((n : ℝ) / 9) * (((n : ℝ) / 9) ^ n * K ^ 9) / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfact.le
        apply mul_le_mul_of_nonneg_left h3
        positivity
    _ = Vz * K ^ 10 * (((n : ℝ) / 9) ^ n * Real.exp ((n : ℝ) / 9) / (n.factorial : ℝ)) := by
        ring
theorem clauseD (hloc : Localisation) (kappa K D z : ℝ) (g : ℕ → ℝ) (n : ℕ) (hk : 0 < kappa)
    (hK : 1 ≤ K) (hD : 0 < D) (hz : 2 ≤ z) (hn : 0 < n) (hg : admissibleDensity g z)
    (hdim : Dim g kappa K z) (hpar : parityRange (9 * kappa + 1) D z n) :
    Vn (9 * kappa + 1) g D z n ≤
      V g z * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) := by
  have hβ : 1 < 9 * kappa + 1 := by linarith
  have hVn : Vn (9 * kappa + 1) g D z n =
      VnCut (9 * kappa + 1) g D z (zn (9 * kappa + 1) z n) n := by
    unfold Vn VnCut
    rw [Finset.filter_true_of_mem]
    intro T hT
    exact (hloc.1 _ D z n T hβ hD hz hT).2.2 hpar
  rw [hVn]
  obtain ⟨_, hLz, _⟩ := zn_facts kappa z n hk (by linarith)
  have hA := clauseA (9 * kappa + 1) D z (zn (9 * kappa + 1) z n) g n hn hg
  have hB := clauseB z (zn (9 * kappa + 1) z n) g hLz hg
  have hC := clauseC kappa K z g n hk hK hz hg hdim
  have hG0 : 0 ≤ primeSum g z (zn (9 * kappa + 1) z n) := by
    unfold primeSum
    exact Finset.sum_nonneg (fun p hp => (hg p (Finset.mem_filter.mp hp).1).1)
  have hVz := V_pos hg (le_refl z)
  have hVL := V_pos hg hLz
  have hK0 : 0 < K := by linarith
  have hratio : V g (zn (9 * kappa + 1) z n) / V g z ≤ K * Real.exp ((n : ℝ) / 9) := by
    rw [div_le_iff₀ hVz]
    linarith
  have hGle : primeSum g z (zn (9 * kappa + 1) z n) ≤ Real.log K + (n : ℝ) / 9 := by
    calc primeSum g z (zn (9 * kappa + 1) z n)
        ≤ Real.log (V g (zn (9 * kappa + 1) z n) / V g z) := hB
      _ ≤ Real.log (K * Real.exp ((n : ℝ) / 9)) := Real.log_le_log (div_pos hVL hVz) hratio
      _ = Real.log K + (n : ℝ) / 9 := by
          rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc VnCut (9 * kappa + 1) g D z (zn (9 * kappa + 1) z n) n
      ≤ V g (zn (9 * kappa + 1) z n) * primeSum g z (zn (9 * kappa + 1) z n) ^ n /
          (n.factorial : ℝ) := hA
    _ ≤ (V g z * K * Real.exp ((n : ℝ) / 9)) * (Real.log K + (n : ℝ) / 9) ^ n /
          (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfact.le
        exact mul_le_mul hC (pow_le_pow_left₀ hG0 hGle n) (pow_nonneg hG0 n) (by positivity)
    _ ≤ V g z * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) :=
        scalar_bound (V g z) K n hVz.le hK hn
theorem oneDepthBound (hloc : Localisation) : OneDepthBound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro beta D z L g n hn hg
    exact clauseA beta D z L g n hn hg
  · intro z L g hLz hg
    exact clauseB z L g hLz hg
  · intro kappa K z g n hk hK hz hg hdim
    exact clauseC kappa K z g n hk hK hz hg hdim
  · intro kappa K D z g n hk hK hD hz hn hg hdim hpar
    exact clauseD hloc kappa K D z g n hk hK hD hz hn hg hdim hpar
end ODBProof1484
end
section
namespace FundLemmaLocAstra
open FundLemma FundLemmaPlan
set_option maxHeartbeats 1300000 in
lemma ordered_length (T : Finset ℕ) : (ordered T).length = T.card := by
  simp [ordered]
set_option maxHeartbeats 1300000 in
lemma mem_ordered (T : Finset ℕ) (p : ℕ) : p ∈ ordered T ↔ p ∈ T := by
  simp [ordered]
set_option maxHeartbeats 1300000 in
lemma ordered_nodup (T : Finset ℕ) : (ordered T).Nodup := by
  unfold ordered
  exact Finset.sort_nodup _ _
set_option maxHeartbeats 1300000 in
lemma ordered_weakly_decreasing (T : Finset ℕ) :
    (ordered T).Pairwise (fun a b : ℕ => b ≤ a) := by
  unfold ordered
  exact Finset.pairwise_sort T (fun a b => b ≤ a)
set_option maxHeartbeats 1300000 in
lemma pairwise_strict_of_weak_nodup (L : List ℕ) :
    L.Pairwise (fun a b : ℕ => b ≤ a) → L.Nodup →
      L.Pairwise (fun a b : ℕ => b < a) := by
  induction L with
  | nil =>
      intro _ _
      exact List.Pairwise.nil
  | cons a L ih =>
      intro h hn
      rcases List.pairwise_cons.mp h with ⟨ha, ht⟩
      rcases List.nodup_cons.mp hn with ⟨hna, hnt⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih ht hnt⟩
      intro b hb
      have hba : b ≤ a := ha b hb
      have hne : b ≠ a := by
        intro he
        apply hna
        simpa [he] using hb
      omega
set_option maxHeartbeats 1300000 in
lemma ordered_strictly_decreasing (T : Finset ℕ) :
    (ordered T).Pairwise (fun a b : ℕ => b < a) :=
  pairwise_strict_of_weak_nodup (ordered T)
    (ordered_weakly_decreasing T) (ordered_nodup T)
set_option maxHeartbeats 1300000 in
lemma list_getD_mem (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    L.getD i 1 ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
      cases i with
      | zero => simp
      | succ i =>
          have hi' : i < L.length := by simpa using hi
          have hm := ih i hi'
          simpa using (List.mem_cons_of_mem a hm)
set_option maxHeartbeats 1300000 in
lemma list_getD_antitone (L : List ℕ) :
    L.Pairwise (fun a b : ℕ => b ≤ a) →
      ∀ i j : ℕ, i ≤ j → j < L.length → L.getD j 1 ≤ L.getD i 1 := by
  induction L with
  | nil =>
      intro _ i j _ hj
      simp at hj
  | cons a L ih =>
      intro h i j hij hj
      rcases List.pairwise_cons.mp h with ⟨ha, ht⟩
      cases i with
      | zero =>
          cases j with
          | zero => simp
          | succ j =>
              have hj' : j < L.length := by simpa using hj
              have hmem := list_getD_mem L j hj'
              simpa using (ha (L.getD j 1) hmem)
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              have hij' : i ≤ j := by omega
              have hj' : j < L.length := by simpa using hj
              simpa using (ih ht i j hij' hj')
set_option maxHeartbeats 1300000 in
lemma list_take_prod_succ (L : List ℕ) (m : ℕ) (hm : m < L.length) :
    (L.take (m + 1)).prod = (L.take m).prod * L.getD m 1 := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a L ih =>
      cases m with
      | zero => simp
      | succ m =>
          have hm' : m < L.length := by simpa using hm
          have hh := congrArg (fun k : ℕ => a * k) (ih m hm')
          simpa [Nat.mul_assoc] using hh
set_option maxHeartbeats 1300000 in
lemma prefixProd_zero (T : Finset ℕ) : prefixProd T 0 = 1 := by
  simp [prefixProd]
set_option maxHeartbeats 1300000 in
lemma prefixProd_succ (T : Finset ℕ) (m : ℕ) (hm : m < T.card) :
    prefixProd T (m + 1) = prefixProd T m * (primeAt T (m + 1) : ℝ) := by
  have hm' : m < (ordered T).length := by simpa [ordered_length] using hm
  have hh := congrArg (fun k : ℕ => (k : ℝ))
    (list_take_prod_succ (ordered T) m hm')
  simpa [prefixProd, primeAt] using hh
set_option maxHeartbeats 1300000 in
lemma primeAt_mem (T : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (hmc : m ≤ T.card) :
    primeAt T m ∈ T := by
  have hi : m - 1 < (ordered T).length := by rw [ordered_length]; omega
  have hh := list_getD_mem (ordered T) (m - 1) hi
  exact (mem_ordered T (primeAt T m)).mp (by simpa [primeAt] using hh)
set_option maxHeartbeats 1300000 in
lemma primeAt_antitone (T : Finset ℕ) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ T.card) :
    primeAt T j ≤ primeAt T i := by
  have hidx : i - 1 ≤ j - 1 := by omega
  have hjidx : j - 1 < (ordered T).length := by rw [ordered_length]; omega
  exact list_getD_antitone (ordered T) (ordered_weakly_decreasing T)
    (i - 1) (j - 1) hidx hjidx
set_option maxHeartbeats 1300000 in
lemma primesLT_mem_info {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) :
    Nat.Prime p ∧ (p : ℝ) < z := by
  rcases Finset.mem_filter.mp hp with ⟨hr, hprime⟩
  have hc : p < ⌈z⌉₊ := Finset.mem_range.mp hr
  refine ⟨hprime, ?_⟩
  exact Nat.lt_ceil.mp hc
set_option maxHeartbeats 1300000 in
lemma primeAt_prime {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : Nat.Prime (primeAt T m) :=
  (primesLT_mem_info (hT (primeAt_mem T m hm hmc))).1
set_option maxHeartbeats 1300000 in
lemma primeAt_bounds {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) :
    2 ≤ (primeAt T m : ℝ) ∧ (primeAt T m : ℝ) < z := by
  have hp := primesLT_mem_info (hT (primeAt_mem T m hm hmc))
  exact ⟨by exact_mod_cast hp.1.two_le, hp.2⟩
set_option maxHeartbeats 1300000 in
lemma primeAt_pos {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : 0 < (primeAt T m : ℝ) := by
  have hp := (primeAt_bounds hT hm hmc).1
  linarith
set_option maxHeartbeats 1300000 in
lemma prefixProd_pos {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z) :
    ∀ m : ℕ, m ≤ T.card → 0 < prefixProd T m := by
  intro m
  induction m with
  | zero => intro _; simp [prefixProd_zero]
  | succ m ih =>
      intro hm
      have hmc : m < T.card := by omega
      rw [prefixProd_succ T m hmc]
      exact mul_pos (ih (by omega)) (primeAt_pos hT (by omega) hm)
set_option maxHeartbeats 1300000 in
lemma cut_pos {beta z : ℝ} {T : Finset ℕ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : 0 < cut beta T m := by
  unfold cut
  exact mul_pos (prefixProd_pos hT m hmc)
    (Real.rpow_pos_of_pos (primeAt_pos hT hm hmc) beta)
noncomputable def logPrefix (T : Finset ℕ) (m : ℕ) : ℝ :=
  Real.log (prefixProd T m)
noncomputable def logPrime (T : Finset ℕ) (m : ℕ) : ℝ :=
  Real.log (primeAt T m : ℝ)
set_option maxHeartbeats 1300000 in
lemma logPrefix_zero (T : Finset ℕ) : logPrefix T 0 = 0 := by
  simp [logPrefix, prefixProd_zero]
set_option maxHeartbeats 1300000 in
lemma logPrefix_succ {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : m < T.card) :
    logPrefix T (m + 1) = logPrefix T m + logPrime T (m + 1) := by
  unfold logPrefix logPrime
  rw [prefixProd_succ T m hm,
    Real.log_mul (ne_of_gt (prefixProd_pos hT m (by omega)))
      (ne_of_gt (primeAt_pos (m := m + 1) hT (by omega) (by omega)))]
set_option maxHeartbeats 1300000 in
lemma log_cut {beta z : ℝ} {T : Finset ℕ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) :
    Real.log (cut beta T m) = logPrefix T m + beta * logPrime T m := by
  unfold cut logPrefix logPrime
  rw [Real.log_mul (ne_of_gt (prefixProd_pos hT m hmc))
      (ne_of_gt (Real.rpow_pos_of_pos (primeAt_pos hT hm hmc) beta)),
    Real.log_rpow (primeAt_pos hT hm hmc)]
set_option maxHeartbeats 1300000 in
lemma logPrime_antitone {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ T.card) :
    logPrime T j ≤ logPrime T i := by
  apply Real.log_le_log (primeAt_pos hT (by omega) hj)
  exact_mod_cast primeAt_antitone T i j hi hij hj
set_option maxHeartbeats 1300000 in
lemma logPrime_lt_log_z {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : logPrime T m < Real.log z := by
  exact Real.log_lt_log (primeAt_pos hT hm hmc) (primeAt_bounds hT hm hmc).2
set_option maxHeartbeats 1300000 in
lemma failure_membership {beta D z : ℝ} {n : ℕ} {T : Finset ℕ}
    (hT : T ∈ failures beta D z n) :
    T ⊆ primesLT z ∧ T.card = n ∧ 0 < n ∧ D ≤ cut beta T n ∧
      ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → cut beta T m < D := by
  classical
  rcases Finset.mem_filter.mp hT with ⟨hpow, hn, hfail, hpass⟩
  rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, hcard⟩
  exact ⟨hsub, hcard, hn, hfail, hpass⟩
structure LogChain (beta A Z : ℝ) (n : ℕ) (F x : ℕ → ℝ) : Prop where
  positive : 0 < n
  zero : F 0 = 0
  step : ∀ m : ℕ, m < n → F (m + 1) = F m + x (m + 1)
  upper : ∀ m : ℕ, 1 ≤ m → m ≤ n → x m < Z
  antitone : ∀ m : ℕ, 1 ≤ m → m < n → x (m + 1) ≤ x m
  terminal : A ≤ F n + beta * x n
  passed : ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → F m + beta * x m < A
set_option maxHeartbeats 1300000 in
lemma logChain_of_failure {beta D z : ℝ} {n : ℕ} {T : Finset ℕ}
    (hD : 0 < D) (hT : T ∈ failures beta D z n) :
    LogChain beta (Real.log D) (Real.log z) n (logPrefix T) (logPrime T) := by
  rcases failure_membership hT with ⟨hsub, hcard, hn, hfail, hpass⟩
  refine {
    positive := hn
    zero := logPrefix_zero T
    step := ?_
    upper := ?_
    antitone := ?_
    terminal := ?_
    passed := ?_ }
  · intro m hm
    exact logPrefix_succ hsub (by omega)
  · intro m hm hmn
    exact logPrime_lt_log_z hsub hm (by omega)
  · intro m hm hmn
    exact logPrime_antitone hsub hm (by omega) (by omega)
  · have hh := Real.log_le_log hD hfail
    rw [log_cut (beta := beta) (m := n) hsub (by omega) (by omega)] at hh
    exact hh
  · intro m hm hmn hpar
    have hp := hpass m hm hmn hpar
    have hh := Real.log_lt_log (cut_pos (beta := beta) (m := m) hsub (by omega) (by omega)) hp
    rw [log_cut (beta := beta) (m := m) hsub (by omega) (by omega)] at hh
    exact hh
set_option maxHeartbeats 1300000 in
lemma rho_positive {beta : ℝ} (hb : 1 < beta) : 0 < rho beta := by
  unfold rho
  exact div_pos (by linarith) (by linarith)
set_option maxHeartbeats 1300000 in
lemma rho_less_one {beta : ℝ} (hb : 1 < beta) : rho beta < 1 := by
  unfold rho
  apply (div_lt_iff₀ (by linarith : 0 < beta + 1)).mpr
  linarith
set_option maxHeartbeats 1300000 in
lemma rho_cancel {beta : ℝ} (hb : 1 < beta) :
    rho beta / (beta - 1) = 1 / (beta + 1) := by
  have hm : beta - 1 ≠ 0 := ne_of_gt (by linarith : 0 < beta - 1)
  have hp : beta + 1 ≠ 0 := ne_of_gt (by linarith : 0 < beta + 1)
  unfold rho
  field_simp [hm, hp]
  <;> ring
set_option maxHeartbeats 1300000 in
lemma log_two_step {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (H : LogChain beta A Z n F x)
    {l : ℕ} (hl : 2 ≤ l) (hln : l < n) (hpar : l % 2 = (n - 1) % 2) :
    F l < rho beta * F (l - 2) + (1 - rho beta) * A := by
  have hp : 0 < beta + 1 := by linarith
  have eprev : l - 2 + 1 = l - 1 := by omega
  have elast : l - 1 + 1 = l := by omega
  have hprev : F (l - 1) = F (l - 2) + x (l - 1) := by
    simpa only [eprev] using H.step (l - 2) (by omega)
  have hlast : F l = F (l - 1) + x l := by
    simpa only [elast] using H.step (l - 1) (by omega)
  have hant : x l ≤ x (l - 1) := by
    simpa only [elast] using H.antitone (l - 1) (by omega) (by omega)
  have hpass : F (l - 1) + beta * x (l - 1) < A :=
    H.passed (l - 1) (by omega) (by omega) (by omega)
  have hcut : F (l - 2) + (beta + 1) * x (l - 1) < A := by
    linarith
  have hx : x (l - 1) < (A - F (l - 2)) / (beta + 1) := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith [hcut]
  have hprod : F l ≤ F (l - 2) + 2 * x (l - 1) := by linarith
  have htwo := mul_lt_mul_of_pos_left hx (by norm_num : (0 : ℝ) < 2)
  have hid : F (l - 2) + 2 * ((A - F (l - 2)) / (beta + 1)) =
      rho beta * F (l - 2) + (1 - rho beta) * A := by
    unfold rho
    field_simp [ne_of_gt hp]
    <;> ring
  calc
    F l ≤ F (l - 2) + 2 * x (l - 1) := hprod
    _ < F (l - 2) + 2 * ((A - F (l - 2)) / (beta + 1)) := by linarith
    _ = rho beta * F (l - 2) + (1 - rho beta) * A := hid
set_option maxHeartbeats 1300000 in
lemma prefix_log_bound {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (hZ : 0 < Z) (H : LogChain beta A Z n F x) :
    ∀ l : ℕ, 1 ≤ l → l < n → l % 2 = (n - 1) % 2 →
      F l < A - (A - Z) * rho beta ^ (l / 2) := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
      intro hl hln hpar
      by_cases h1 : l = 1
      · subst l
        calc
          F 1 = x 1 := by simpa [H.zero] using H.step 0 (by omega)
          _ < Z := H.upper 1 (by omega) (by omega)
          _ = A - (A - Z) * rho beta ^ ((1 : ℕ) / 2) := by norm_num <;> ring
      have hl2 : 2 ≤ l := by omega
      have hrec := log_two_step hb H hl2 hln hpar
      by_cases h2 : l = 2
      · subst l
        have hrec' : F 2 < (1 - rho beta) * A := by simpa [H.zero] using hrec
        have hrZ : 0 < rho beta * Z := mul_pos (rho_positive hb) hZ
        have hid : A - (A - Z) * rho beta ^ ((2 : ℕ) / 2) =
            (1 - rho beta) * A + rho beta * Z := by norm_num <;> ring
        rw [hid]
        linarith
      have hih : F (l - 2) < A - (A - Z) * rho beta ^ ((l - 2) / 2) :=
        ih (l - 2) (by omega) (by omega) (by omega) (by omega)
      have hscaled := mul_lt_mul_of_pos_left hih (rho_positive hb)
      have he : l / 2 = (l - 2) / 2 + 1 := by omega
      calc
        F l < rho beta * F (l - 2) + (1 - rho beta) * A := hrec
        _ < rho beta * (A - (A - Z) * rho beta ^ ((l - 2) / 2)) +
            (1 - rho beta) * A := by linarith
        _ = A - (A - Z) * rho beta ^ (l / 2) := by rw [he, pow_succ] <;> ring
set_option maxHeartbeats 1300000 in
lemma delta_log_bound {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (hZ : 0 < Z) (H : LogChain beta A Z n F x) :
    (A - Z) / (beta - 1) * rho beta ^ ((n + 1) / 2) < x n := by
  have hp : 0 < beta + 1 := by linarith
  have hprev : F (n - 1) < A - (A - Z) * rho beta ^ ((n - 1) / 2) := by
    by_cases hn : n = 1
    · subst n
      calc
        F 0 = 0 := H.zero
        _ < Z := hZ
        _ = A - (A - Z) * rho beta ^ (((1 : ℕ) - 1) / 2) := by norm_num <;> ring
    · exact prefix_log_bound hb hZ H (n - 1) (by have := H.positive; omega)
        (by have := H.positive; omega) rfl
  have en : n - 1 + 1 = n := by have := H.positive; omega
  have hstep : F n = F (n - 1) + x n := by
    simpa only [en] using H.step (n - 1) (by have := H.positive; omega)
  have hnum : (A - Z) * rho beta ^ ((n - 1) / 2) < (beta + 1) * x n := by
    linarith [H.terminal]
  have hquot : ((A - Z) * rho beta ^ ((n - 1) / 2)) / (beta + 1) < x n := by
    apply (div_lt_iff₀ hp).mpr
    nlinarith [hnum]
  have he : (n + 1) / 2 = (n - 1) / 2 + 1 := by have := H.positive; omega
  calc
    (A - Z) / (beta - 1) * rho beta ^ ((n + 1) / 2) =
        (A - Z) * rho beta ^ ((n - 1) / 2) * (rho beta / (beta - 1)) := by
          rw [he, pow_succ]
          ring
    _ = ((A - Z) * rho beta ^ ((n - 1) / 2)) / (beta + 1) := by
          rw [rho_cancel hb]
          ring
    _ < x n := hquot
set_option maxHeartbeats 1300000 in
lemma sqrt_rho_le {beta : ℝ} (hb : 1 < beta) :
    Real.sqrt (rho beta) ≤ beta / (beta + 1) := by
  have hp : 0 < beta + 1 := by linarith
  have hbeta : 0 < beta := by linarith
  have hq : 0 < beta / (beta + 1) := div_pos hbeta hp
  have hid : (beta / (beta + 1)) ^ 2 - rho beta = 1 / (beta + 1) ^ 2 := by
    unfold rho
    field_simp [ne_of_gt hp]
    <;> ring
  have hpos : 0 < 1 / (beta + 1) ^ 2 := by positivity
  have hsq : rho beta < (beta / (beta + 1)) ^ 2 := by linarith
  have hs := Real.sq_sqrt (le_of_lt (rho_positive hb))
  have hspos := Real.sqrt_nonneg (rho beta)
  by_contra h
  have hlt : beta / (beta + 1) < Real.sqrt (rho beta) := lt_of_not_ge h
  have hmul : 0 < (Real.sqrt (rho beta) - beta / (beta + 1)) *
      (Real.sqrt (rho beta) + beta / (beta + 1)) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith
set_option maxHeartbeats 1300000 in
lemma parity_exponent (beta s : ℝ) (n : ℕ) (hb : 1 < beta)
    (hrange : if n % 2 = 0 then beta ≤ s else beta + 1 ≤ s) :
    rho beta ^ ((n : ℝ) / 2) ≤ ((s - 1) / (beta - 1)) * rho beta ^ ((n + 1) / 2) := by
  have hm : 0 < beta - 1 := by linarith
  have hp : 0 < beta + 1 := by linarith
  have hr : 0 < rho beta := rho_positive hb
  by_cases hn : n % 2 = 0
  · have hs : beta ≤ s := by simpa [hn] using hrange
    have hcoef : 1 ≤ (s - 1) / (beta - 1) := by
      apply (le_div_iff₀ hm).mpr
      linarith
    have hn' : n = 2 * (n / 2) := by omega
    have hnreal : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn'
    have hreal : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := by linarith
    have hnat : (n + 1) / 2 = n / 2 := by omega
    rw [hreal, Real.rpow_natCast, hnat]
    have h := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (le_of_lt hr) (n / 2))
    simpa only [one_mul] using h
  · have hs : beta + 1 ≤ s := by simpa [hn] using hrange
    have hn' : n = 2 * (n / 2) + 1 := by omega
    have hnreal : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hn'
    have hreal : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) + (1 / 2 : ℝ) := by linarith
    have hnat : (n + 1) / 2 = n / 2 + 1 := by omega
    have hcoefid : ((s - 1) / (beta - 1)) * rho beta = (s - 1) / (beta + 1) := by
      calc
        ((s - 1) / (beta - 1)) * rho beta =
            (s - 1) * (rho beta / (beta - 1)) := by ring
        _ = (s - 1) / (beta + 1) := by rw [rho_cancel hb] <;> ring
    have hroot : Real.sqrt (rho beta) ≤ ((s - 1) / (beta - 1)) * rho beta := by
      rw [hcoefid]
      calc
        Real.sqrt (rho beta) ≤ beta / (beta + 1) := sqrt_rho_le hb
        _ ≤ (s - 1) / (beta + 1) := by
          apply (le_div_iff₀ hp).mpr
          have hcancel : (beta / (beta + 1)) * (beta + 1) = beta := by
            field_simp [ne_of_gt hp]
            <;> ring
          rw [hcancel]
          linarith
    have hpow : rho beta ^ ((n : ℝ) / 2) =
        rho beta ^ (n / 2) * Real.sqrt (rho beta) := by
      rw [hreal, Real.rpow_add hr, Real.rpow_natCast, Real.sqrt_eq_rpow]
      <;> norm_num
    rw [hpow, hnat, pow_succ]
    calc
      rho beta ^ (n / 2) * Real.sqrt (rho beta) ≤
          rho beta ^ (n / 2) * (((s - 1) / (beta - 1)) * rho beta) :=
        mul_le_mul_of_nonneg_left hroot (pow_nonneg (le_of_lt hr) (n / 2))
      _ = ((s - 1) / (beta - 1)) * (rho beta ^ (n / 2) * rho beta) := by ring
set_option maxHeartbeats 1300000 in
lemma log_level_lt {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (H : LogChain beta A Z n F x) : A < ((n : ℝ) + beta) * Z := by
  have hF : ∀ m : ℕ, m ≤ n → F m ≤ (m : ℝ) * Z := by
    intro m
    induction m with
    | zero => intro _; simp [H.zero]
    | succ m ih =>
        intro hm
        have hstep := H.step m (by omega)
        have hupper := H.upper (m + 1) (by omega) hm
        have hprev := ih (by omega)
        rw [hstep]
        push_cast
        linarith
  have hlast : beta * x n < beta * Z :=
    mul_lt_mul_of_pos_left (H.upper n (by have := H.positive; omega) le_rfl) (by linarith)
  calc
    A ≤ F n + beta * x n := H.terminal
    _ ≤ (n : ℝ) * Z + beta * x n := by linarith [hF n le_rfl]
    _ < (n : ℝ) * Z + beta * Z := by linarith
    _ = ((n : ℝ) + beta) * Z := by ring
set_option maxHeartbeats 1300000 in
lemma lt_of_log_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a < Real.log b) : a < b := by
  have he := Real.exp_lt_exp.mpr h
  simpa only [Real.exp_log ha, Real.exp_log hb] using he
set_option maxHeartbeats 1300000 in
lemma le_of_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a ≤ Real.log b) : a ≤ b := by
  have he := Real.exp_le_exp.mpr h
  simpa only [Real.exp_log ha, Real.exp_log hb] using he
set_option maxHeartbeats 1300000 in
lemma sifting_mul_log {D z : ℝ} (hZ : 0 < Real.log z) :
    sifting D z * Real.log z = Real.log D := by
  unfold sifting
  field_simp [ne_of_gt hZ]
  <;> ring
set_option maxHeartbeats 1300000 in
lemma log_prefix_rhs {beta D z : ℝ} (hD : 0 < D) (hz : 0 < z)
    (hZ : 0 < Real.log z) (l : ℕ) :
    Real.log (D * z ^ (-(sifting D z - 1) * rho beta ^ (l / 2))) =
      Real.log D - (Real.log D - Real.log z) * rho beta ^ (l / 2) := by
  rw [Real.log_mul (ne_of_gt hD)
      (ne_of_gt (Real.rpow_pos_of_pos hz (-(sifting D z - 1) * rho beta ^ (l / 2)))),
    Real.log_rpow hz]
  calc
    Real.log D + (-(sifting D z - 1) * rho beta ^ (l / 2)) * Real.log z =
        Real.log D - (sifting D z * Real.log z - Real.log z) * rho beta ^ (l / 2) := by ring
    _ = Real.log D - (Real.log D - Real.log z) * rho beta ^ (l / 2) := by
      rw [sifting_mul_log hZ]
set_option maxHeartbeats 1300000 in
lemma delta_mul_log {beta D z : ℝ} (hZ : 0 < Real.log z) (n : ℕ) :
    delta beta D z n * Real.log z =
      (Real.log D - Real.log z) / (beta - 1) * rho beta ^ ((n + 1) / 2) := by
  unfold delta
  calc
    ((sifting D z - 1) / (beta - 1) * rho beta ^ ((n + 1) / 2)) * Real.log z =
        ((sifting D z - 1) * Real.log z) / (beta - 1) * rho beta ^ ((n + 1) / 2) := by ring
    _ = (Real.log D - Real.log z) / (beta - 1) * rho beta ^ ((n + 1) / 2) := by
      rw [sub_mul, sifting_mul_log hZ, one_mul]
set_option maxHeartbeats 1300000 in
theorem localisation : FundLemmaPlan.Localisation := by
  classical
  constructor
  · intro beta D z n T hb hD hz hT
    have hzpos : 0 < z := by linarith
    have hz1 : 1 < z := by linarith
    have hZ : 0 < Real.log z := Real.log_pos hz1
    rcases failure_membership hT with ⟨hsub, hcard, hn, hfail, hpass⟩
    have H := logChain_of_failure hD hT
    have hp : 0 < (primeAt T n : ℝ) := primeAt_pos hsub (by omega) (by omega)
    have hdelta : z ^ delta beta D z n ≤ (primeAt T n : ℝ) := by
      apply le_of_log_le (Real.rpow_pos_of_pos hzpos _) hp
      rw [Real.log_rpow hzpos, delta_mul_log (beta := beta) (D := D) hZ n]
      exact (delta_log_bound hb hZ H).le
    refine ⟨?_, hdelta, ?_⟩
    · intro l hl hln hpar
      have hlog := prefix_log_bound hb hZ H l hl hln hpar
      have hpp : 0 < prefixProd T l := prefixProd_pos hsub l (by omega)
      have hrhs : 0 < D * z ^ (-(sifting D z - 1) * rho beta ^ (l / 2)) :=
        mul_pos hD (Real.rpow_pos_of_pos hzpos _)
      apply lt_of_log_lt hpp hrhs
      rw [log_prefix_rhs (beta := beta) hD hzpos hZ l]
      exact hlog
    · intro hpar
      have hexp : rho beta ^ ((n : ℝ) / 2) ≤ delta beta D z n := by
        exact parity_exponent beta (sifting D z) n hb (by simpa only [parityRange] using hpar)
      have hcut : zn beta z n ≤ z ^ delta beta D z n := by
        unfold zn
        apply le_of_log_le (Real.rpow_pos_of_pos hzpos _) (Real.rpow_pos_of_pos hzpos _)
        rw [Real.log_rpow hzpos, Real.log_rpow hzpos]
        exact mul_le_mul_of_nonneg_right hexp (le_of_lt hZ)
      exact hcut.trans hdelta
  · intro beta D z n hb hD hz hrange
    have hz1 : 1 < z := by linarith
    have hZ : 0 < Real.log z := Real.log_pos hz1
    have hempty : failures beta D z n = ∅ := by
      apply Finset.ext
      intro T
      constructor
      · intro hT
        exfalso
        have H := logChain_of_failure hD hT
        have hlt := log_level_lt hb H
        have hle : ((n : ℝ) + beta) * Real.log z ≤ Real.log D := by
          apply (le_div_iff₀ hZ).mp
          change (n : ℝ) + beta ≤ Real.log D / Real.log z
          dsimp [sifting] at hrange
          linarith
        linarith
      · intro hT
        simp at hT
    refine ⟨hempty, ?_⟩
    intro g
    simp [Vn, hempty]
end FundLemmaLocAstra
end
section
namespace AuditFundLemma
theorem sieveSupport : FundLemmaPlan.SieveSupport := FundLemmaSupport.sieveSupport
theorem sequenceBounds : FundLemmaPlan.SequenceBounds := FundLemmaSequence.sequenceBounds sieveSupport
theorem mainTermIdentity : FundLemmaPlan.MainTermIdentity := MTIAnth.mainTermIdentity
theorem localisation : FundLemmaPlan.Localisation := FundLemmaLocAstra.localisation
theorem oneDepthBound : FundLemmaPlan.OneDepthBound := ODBProof1484.oneDepthBound localisation
theorem lowerWeight : FundLemmaPlan.LowerWeight := FundLemmaWeight.lower_of mainTermIdentity localisation oneDepthBound
theorem upperWeight : FundLemmaPlan.UpperWeight := FundLemmaWeight.upper_of mainTermIdentity localisation oneDepthBound
theorem lower : FundLemma.Lower := FundLemmaPlanRoot.lower_of sequenceBounds lowerWeight
end AuditFundLemma
end
section
namespace DyadicPrimesJob
noncomputable def dyadicCount (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊2 * y⌋₊).filter fun p : ℕ => p.Prime ∧ y < (p : ℝ)).card
open scoped BigOperators
lemma centralBinom_le_with_count (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let Q := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  have hdisj : Disjoint S Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (Finset.mem_filter.mp hp).1
    have hq' := (Finset.mem_filter.mp hq).1
    simp only [Finset.mem_range] at hp'
    simp only [Finset.mem_Ioc] at hq'
    omega
  have hfactor : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ Q, f p := by
    rw [← Finset.prod_union hdisj]
    have hsub : S ∪ Q ⊆ Finset.range (2 * n + 1) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        apply Finset.mem_range.mpr
        omega
      · exact Finset.mem_range.mpr (by
          have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          omega)
    have heq : (∏ p ∈ S ∪ Q, f p) = ∏ p ∈ Finset.range (2 * n + 1), f p := by
      apply Finset.prod_subset hsub
      intro p hp hnot
      dsimp only [f]
      by_cases hpp : p.Prime
      · have hsmall : 2 * n / 3 < p := by
          by_contra! h
          apply hnot
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hpp⟩)
        have hpn : p ≤ n := by
          by_contra! h
          apply hnot
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨h, by have := Finset.mem_range.mp hp; omega⟩, hpp⟩)
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn
          (by omega), pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hpp, pow_zero]
    rw [heq]
    exact n.prod_pow_factorization_centralBinom.symm
  have hsmall : (∏ p ∈ S, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_lt.le, hle⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hp, hgt⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.one_lt.le ?_).trans
          (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hgt))
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) (fun _ _ => Nat.zero_le _)
        (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
  rw [hfactor]
  apply mul_le_mul' hsmall
  calc
    (∏ p ∈ Q, f p) ≤ ∏ p ∈ Q, 2 * n :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => Nat.pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ Q.card := Finset.prod_const _
lemma eventually_log_error : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    4 ≤ n ∧ Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤
      (n : ℝ) * Real.log 4 / 6 := by
  have hfour : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show 0 < Real.log 4 / 24 by positivity)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hlog
  refine ⟨max 4 ⌈x0⌉₊, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htwo : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have htwo1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  have hx0le : x0 ≤ 2 * (n : ℝ) := by
    have hceil : (⌈x0⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (le_max_right 4 ⌈x0⌉₊).trans hn
    exact (Nat.le_ceil x0).trans (hceil.trans (by linarith))
  have hlognonneg := Real.log_nonneg htwo1
  have hlogbound : Real.log (2 * (n : ℝ)) ≤
      (Real.log 4 / 24) * Real.sqrt (2 * (n : ℝ)) := by
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg hlognonneg, abs_of_nonneg (Real.sqrt_nonneg _)] using
      hx0 (2 * (n : ℝ)) hx0le
  have hs : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hs1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) :=
    (Real.le_sqrt (by norm_num) htwo.le).mpr (by simpa using htwo1)
  have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log hnpos (by linarith)
  refine ⟨hn4, ?_⟩
  calc
    Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ))
        ≤ Real.log (2 * (n : ℝ)) +
            Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) :=
      add_le_add hlogn (mul_le_mul_of_nonneg_right hs hlognonneg)
    _ ≤ 2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) := by
      nlinarith only [mul_le_mul_of_nonneg_right hs1 hlognonneg]
    _ ≤ 2 * Real.sqrt (2 * (n : ℝ)) *
          ((Real.log 4 / 24) * Real.sqrt (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hlogbound (by positivity)
    _ = (Real.log 4 / 12) * Real.sqrt (2 * (n : ℝ)) ^ 2 := by ring
    _ = (n : ℝ) * Real.log 4 / 6 := by
      rw [Real.sq_sqrt htwo.le]
      ring
theorem dyadic_nat : ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    c * (n : ℝ) / Real.log (n : ℝ) ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  have hfour : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨n0, hn0⟩ := eventually_log_error
  refine ⟨Real.log 4 / 12, by positivity, n0, ?_⟩
  intro n hn
  obtain ⟨hn4, herror⟩ := hn0 n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let q := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
  have hprodNat : 4 ^ n ≤ n *
      ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ q) :=
    (Nat.four_pow_lt_mul_centralBinom n hn4).le.trans
      (Nat.mul_le_mul_left n (centralBinom_le_with_count n (by omega)))
  have hprod : (4 : ℝ) ^ n ≤ (n : ℝ) *
      ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * (n : ℝ)) ^ q) := by
    exact_mod_cast hprodNat
  have hlogs := Real.log_le_log (by positivity : (0 : ℝ) < 4 ^ n) hprod
  rw [Real.log_mul hnpos.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlogs
  simp only [Real.log_pow] at hlogs
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
  have hthird := mul_le_mul_of_nonneg_right hdiv hfour.le
  have hq : (n : ℝ) * Real.log 4 / 6 ≤ (q : ℝ) * Real.log (2 * (n : ℝ)) := by
    linarith only [hlogs, herror, hthird]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hnpos.ne']
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2
    linarith only [h]
  have hbig := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  apply (div_le_iff₀ hlogn).mpr
  linarith only [hq, hbig]
theorem dyadic_real : ∃ c : ℝ, 0 < c ∧ ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y →
    c * y / Real.log y ≤ (dyadicCount y : ℝ) := by
  obtain ⟨c, hc, n0, hn0⟩ := dyadic_nat
  refine ⟨c / 2, by positivity, (n0 : ℝ) + 4, ?_⟩
  intro y hy
  have hy4 : (4 : ℝ) ≤ y := by linarith only [hy, (Nat.cast_nonneg n0 : (0 : ℝ) ≤ n0)]
  have hyn0 : (n0 : ℝ) ≤ y := by linarith only [hy]
  let n := ⌊y⌋₊
  have hn0le : n0 ≤ n := Nat.le_floor hyn0
  have hn2 : 2 ≤ n := Nat.le_floor (show (2 : ℝ) ≤ y by linarith only [hy4])
  have hn2real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith only [hn2real]
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith only [hy4])
  have hnext : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hy2n : y ≤ 2 * (n : ℝ) := by linarith only [hnext, hn2real]
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hn2real])
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith only [hy4])
  have hlogs : Real.log (n : ℝ) ≤ Real.log y := Real.log_le_log hnpos hny
  have hcount : ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ dyadicCount y := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hnp, hpn⟩ := Finset.mem_Ioc.mp hpI
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hprime.one_lt.le, ?_⟩, hprime, ?_⟩
    · apply Nat.le_floor
      have hpnreal : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hpn
      linarith only [hpnreal, hny]
    · have hsucc : n + 1 ≤ p := by omega
      have hsuccreal : (n : ℝ) + 1 ≤ p := by exact_mod_cast hsucc
      exact hnext.trans_le hsuccreal
  have hnatural := (div_le_iff₀ hlogn).mp (hn0 n hn0le)
  have hcountreal :
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) ≤ (dyadicCount y : ℝ) := by
    exact_mod_cast hcount
  have hbound : c * (n : ℝ) ≤ (dyadicCount y : ℝ) * Real.log (n : ℝ) :=
    hnatural.trans (mul_le_mul_of_nonneg_right hcountreal hlogn.le)
  apply (div_le_iff₀ hlogy).mpr
  calc
    c / 2 * y ≤ c * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hy2n hc.le
      linarith only [h]
    _ ≤ (dyadicCount y : ℝ) * Real.log (n : ℝ) := hbound
    _ ≤ (dyadicCount y : ℝ) * Real.log y :=
      mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg _)
theorem dyadicCount_pin : dyadicCount 5 = 1 ∧ dyadicCount (11 / 2) = 2 ∧ dyadicCount 1 = 1 := by
  have h10 : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  have h11 : Finset.Icc (1 : ℕ) 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have h2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hf11 : ⌊2 * (11 / 2 : ℝ)⌋₊ = 11 := by
    rw [show (2 : ℝ) * (11 / 2) = 11 by norm_num]
    norm_num
  constructor
  · norm_num [dyadicCount, h10, Finset.filter_insert, Finset.filter_singleton]
  constructor
  · unfold dyadicCount
    rw [hf11, h11]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  · norm_num [dyadicCount, h2, Finset.filter_insert, Finset.filter_singleton]
end DyadicPrimesJob
end
namespace BCC.Progressions
open Finset Filter OAI.LargePrimeGaps

lemma logcost {x : ℝ} (hx : 2 ≤ x) : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
  have hn := Real.natLog_le_logb ⌊x⌋₊ 2
  norm_num only [Real.logb, Nat.cast_ofNat] at hn
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hf : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have h := Real.log_le_log (show (0:ℝ) < ⌊x⌋₊ by positivity) (Nat.floor_le (by linarith : 0 ≤ x))
  have hv := (le_div_iff₀ hl).mp hn
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊x⌋₊)]

set_option maxHeartbeats 1200000 in
theorem psi : PrimesAPJob.PsiNP := by
  classical
  intro A hA
  obtain ⟨K,hK,X,hX,hk⟩ := siegelWalfisz A A hA hA
  obtain ⟨Y,hy⟩ := eventually_atTop.mp (eventually_log_rpow_le_rpow (1+A) (s := 1) (by norm_num))
  let T := max X Y
  let B := Real.log 4 + 4
  let C := max (K+2) (B * max 1 (Real.log T ^ A))
  refine ⟨C,?_⟩
  intro q χ hq hχ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hB : 0 < B := by unfold B; positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have : NeZero q := ⟨by omega⟩
  have hχ1 : χ ≠ 1 := fun he => hχ (he ▸ DirichletCharacter.conductor_one)
  have hi : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext; simp; omega
  rw [hi]
  change ‖primeCharacterPrefix x χ‖ ≤ _
  have hC : K+2 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  by_cases hs : T ≤ x ∧ (q:ℝ) ≤ Real.log x ^ A
  · obtain ⟨ht,hsmall⟩ := hs
    obtain ⟨hxX,hxY⟩ := max_le_iff.mp ht
    have hpow := hy x hxY
    rw [Real.rpow_add hl, Real.rpow_one, Real.rpow_one] at hpow
    have hu : Real.log x ≤ x * Real.log x ^ (-A) := by
      rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hpow
    have hcond := Nat.le_of_dvd (by omega : 0 < q) χ.conductor_dvd_level
    have hb := hk x hxX χ.conductor (Nat.pos_of_ne_zero (fun hz => by have hd := χ.conductor_dvd_level; rw [hz, zero_dvd_iff] at hd; omega)) ((Nat.cast_le.mpr hcond).trans hsmall)
      _ χ.primitiveCharacter_isPrimitive
    have ha := primeCharacterError_le_primitive x hq χ
    have he : primeCharacterPrefix x χ = primeCharacterError x χ := by
      rw [primeCharacterError, if_neg hχ1, sub_zero]
    rw [he]
    have hm : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < q)]
    calc
      _ ≤ _ := ha
      _ ≤ K*x*Real.log x^(-A) + (2*(x*Real.log x^(-A)))*q :=
        add_le_add hb (mul_le_mul ((logcost hx).trans (by gcongr)) hm
          (Real.log_nonneg hq1) (by positivity))
      _ ≤ K*x*Real.log x^(-A)*q + (2*(x*Real.log x^(-A)))*q :=
        add_le_add_left (le_mul_of_one_le_right (by positivity) hq1) _
      _ = (K+2)*q*x*Real.log x^(-A) := by ring
      _ ≤ _ := by gcongr
  · have hc : B * Real.log x ^ A ≤ C * q := by
      have hc' : B * max 1 (Real.log T ^ A) ≤ C := le_max_right _ _
      rcases le_or_gt T x with ht|ht
      · have hd : (q:ℝ) ≥ Real.log x ^ A := le_of_not_ge fun h => hs ⟨ht,h⟩
        exact mul_le_mul ((le_mul_of_one_le_right hB.le (le_max_left ..)).trans hc') hd
          (by positivity) hC0.le
      · exact (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hl.le (Real.log_le_log hx0 ht.le) hA.le).trans (le_max_right ..))
          hB.le).trans (hc'.trans (le_mul_of_one_le_right hC0.le hq1))
    have hh : ‖primeCharacterPrefix x χ‖ ≤ Chebyshev.psi x := by
      unfold primeCharacterPrefix Chebyshev.psi
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    refine hh.trans ((Chebyshev.psi_le_const_mul_self hx0.le).trans ?_)
    rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_right_comm]
    exact mul_le_mul_of_nonneg_right hc hx0.le

theorem ap : Moduli.APIn := PrimesAPJob.apBody psi
theorem bands : Moduli.BandEst :=
  (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins).2.2
    (MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
      (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
      (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins)))
theorem h2 : LowerSieve :=
  Model.h2 ap AuditFundLemma.lower DyadicPrimesJob.dyadic_real bands
end BCC.Progressions

open Finset Filter in
private def Harmonic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
    c ≤ ∑ q ∈ (range (⌊Real.exp (2*t)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp t < (q : ℝ)),
      if q % 4 = 3 then (1 : ℝ) / q else 0
section
namespace SqTwistPlan
open Finset
def MertensLam : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log x| ≤ C
def Chi4Recip : Prop :=
  ∃ L : ℝ, 2 / 3 ≤ L ∧ ∀ z : ℝ, 1 ≤ z →
    |∑ m ∈ Icc 1 ⌊z⌋₊, ((ZMod.χ₄ m : ℤ) : ℝ) / (m : ℝ) - L| ≤ 1 / z
def Chi4Log : Prop :=
  ∀ N : ℕ, |∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤ 1
def Chi4Lam : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ)| ≤ C
end SqTwistPlan
end
section
namespace Opus1387M
open Finset ArithmeticFunction
lemma log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) := by
  have hf (n : ℕ) : ∑ k ∈ Ioc 0 n, Real.log k = Real.log n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero n)), add_comm]
  rw [← hf, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  simp [ArithmeticFunction.log_apply]
lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [← Real.log_pow]
  exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow N)
lemma log_factorial_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  have ha : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) ha.le N
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
  linarith
lemma sandwich (N : ℕ) :
    (N : ℝ) * (∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ)) - ∑ n ∈ Ioc 0 N, vonMangoldt n ≤
        Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ (N : ℝ) * ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) := by
  have hI : Icc 1 N = Ioc 0 N := by
    ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [log_factorial_eq, hI, mul_sum, ← sum_sub_distrib]
  constructor
  · apply sum_le_sum
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hL : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hdiv : N < (N / n + 1) * n := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hn0
    have hr : (N : ℝ) < ((N / n : ℕ) + 1 : ℝ) * n := by exact_mod_cast hdiv
    have hr' : (N : ℝ) / n ≤ (N / n : ℕ) + 1 := ((div_lt_iff₀ hnR).2 hr).le
    have e : (N : ℝ) * (vonMangoldt n / n) - vonMangoldt n = vonMangoldt n * ((N : ℝ) / n - 1) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  · apply sum_le_sum
    intro n hn
    have hn0 : 0 < n := (mem_Ioc.1 hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hL : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
    have hle : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
    have e : (N : ℝ) * (vonMangoldt n / n) = vonMangoldt n * ((N : ℝ) / n) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hle hL
lemma nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) ∧
      ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) ≤ Real.log N + (Real.log 4 + 4) := by
  have ha : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := sandwich N
  have hU := log_factorial_le N
  have hL := log_factorial_ge N hN
  have hpsi : ∑ n ∈ Ioc 0 N, vonMangoldt n ≤ (Real.log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) ha.le
    simpa [Chebyshev.psi, Nat.floor_natCast] using h
  set S := ∑ n ∈ Icc 1 N, vonMangoldt n / (n : ℝ) with hS
  constructor
  ·
    have : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * S := by nlinarith
    exact le_of_mul_le_mul_left this ha
  ·
    have : (N : ℝ) * S ≤ (N : ℝ) * (Real.log N + (Real.log 4 + 4)) := by nlinarith
    exact le_of_mul_le_mul_left this ha
theorem mertensLam : SqTwistPlan.MertensLam := by
  refine ⟨6, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  set N := ⌊x⌋₊ with hN
  have ha : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hlo, hhi⟩ := nat_bounds N hN1
  have hlog1 : Real.log N ≤ Real.log x := Real.log_le_log ha hnx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 < 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  rw [abs_le]
  constructor <;> linarith
end Opus1387M
end
section
namespace Opus1387F
open Finset ArithmeticFunction
lemma chi_bounds (n : ℕ) : -1 ≤ ((ZMod.χ₄ n : ℤ) : ℝ) ∧ ((ZMod.χ₄ n : ℤ) : ℝ) ≤ 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num
lemma tail_bound : ∃ E : ℝ, 0 ≤ E ∧ ∀ s : Finset ℕ,
    ∑ n ∈ s, (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) ≤ E := by
  have hsum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) 0
  have heq : (fun n : ℕ => (if n.Prime then 0 else vonMangoldt.residueClass (0 : ZMod 1) n) / (n : ℝ)) =
      fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
    funext n
    have hmem : n ∈ {m : ℕ | (m : ZMod 1) = 0} := Subsingleton.elim _ _
    have h1 : vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n :=
      Set.indicator_of_mem hmem _
    rw [h1]
  rw [heq] at hsum
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg n)
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg
  refine ⟨∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) / (n : ℝ), tsum_nonneg hnn, fun s => ?_⟩
  exact hsum.sum_le_tsum s (fun n _ => hnn n)
end Opus1387F
end
section
namespace Chi4Alt1386
open Finset Filter
open scoped Topology
noncomputable def c (n : ℕ) : ℝ := ((ZMod.χ₄ n : ℤ) : ℝ)
lemma c_even (k : ℕ) : c (2*k) = 0 := by
  unfold c
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  norm_num
lemma c_odd (k : ℕ) : c (2*k+1) = (-1:ℝ)^k := by
  have h := ZMod.χ₄_eq_neg_one_pow (n := 2*k+1) (by omega)
  have hd : (2*k+1)/2 = k := by omega
  simpa [c, hd] using congrArg (fun x : ℤ => (x : ℝ)) h
lemma sum_even (w : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ Icc 1 (2*k), c n * w n) =
      ∑ i ∈ range k, (-1:ℝ)^i * w (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega,
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih, sum_range_succ]
    simp only [show 2*k+1+1 = 2*(k+1) by omega, c_even, zero_mul, add_zero, c_odd]
lemma sum_all (w : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, c n * w n) =
      ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i * w (2*i+1) := by
  rcases Nat.even_or_odd N with h | h
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp h
    simpa only [show (2*k+1)/2 = k by omega] using sum_even w k
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp h
    have he := sum_even w (k+1)
    rw [show 2*(k+1) = (2*k+1)+1 by omega, sum_Icc_succ_top (by omega)] at he
    have hz : c (2*k+1+1) = 0 := by rw [show 2*k+1+1 = 2*(k+1) by omega]; exact c_even _
    simpa [hz, show (2*k+1+1)/2 = k+1 by omega] using he
lemma alt_bounds (f : ℕ → ℝ) (hf : Antitone f) (hp : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, (-1:ℝ)^i * f i ∧
    (∑ i ∈ range n, (-1:ℝ)^i * f i) ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using hp 0
  | succ n ih =>
    have hs : (∑ i ∈ range (n+1), (-1:ℝ)^i * f i) =
        f 0 - ∑ i ∈ range n, (-1:ℝ)^i * f (i+1) := by
      rw [sum_range_succ']
      simp_rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, sum_neg_distrib]
      simp only [pow_zero, one_mul]
      ring
    rw [hs]
    have hb := ih (fun i => f (i+1)) (fun _ _ h => hf (Nat.add_le_add_right h 1))
      (fun i => hp (i+1))
    have hm := hf (show 0 ≤ 1 by omega)
    constructor <;> linarith
lemma alt_error (f : ℕ → ℝ) (hf : Antitone f) (hp : ∀ i, 0 ≤ f i)
    {L : ℝ} (hL : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) atTop (𝓝 L))
    (n : ℕ) : |(∑ i ∈ range n, (-1:ℝ)^i * f i) - L| ≤ f n := by
  have lo := hf.alternating_series_le_tendsto hL
  have hi := hf.tendsto_le_alternating_series hL
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hn
    have h0 := lo k
    have h1 := hi k
    simp only [sum_range_succ, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul] at h1
    rw [abs_le]
    constructor <;> linarith [hp (2*k)]
  · obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp hn
    have h0 := lo (k+1)
    have h1 := hi k
    rw [show 2*(k+1) = (2*k+1)+1 by omega, sum_range_succ] at h0
    have hs : (-1:ℝ)^(2*k+1) = -1 := by simp [pow_add, pow_mul]
    rw [hs, neg_one_mul] at h0
    rw [abs_le]
    constructor <;> linarith [hp (2*k+1)]
end Chi4Alt1386
end
section
namespace Chi4Lam1386
open Finset Chi4Alt1386
lemma c_mul (d m : ℕ) : c (d*m) = c d * c m := by
  unfold c
  rw [Nat.cast_mul, map_mul, Int.cast_mul]
lemma c_abs (d : ℕ) : |c d| ≤ 1 := by
  unfold c
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num
noncomputable def a : ArithmeticFunction ℝ :=
  ⟨fun n => c n * ArithmeticFunction.vonMangoldt n / (n:ℝ), by simp⟩
noncomputable def b : ArithmeticFunction ℝ :=
  ⟨fun n => c n / (n:ℝ), by simp⟩
lemma conv (n : ℕ) : (a*b) n = c n * Real.log n / (n:ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc
    (∑ z ∈ n.divisorsAntidiagonal, a z.1 * b z.2) =
        ∑ z ∈ n.divisorsAntidiagonal, (c n / (n:ℝ)) * ArithmeticFunction.vonMangoldt z.1 := by
      apply sum_congr rfl
      intro z hz
      have hp := (Nat.mem_divisorsAntidiagonal.mp hz).1
      change (c z.1 * ArithmeticFunction.vonMangoldt z.1 / (z.1:ℝ)) * (c z.2 / (z.2:ℝ)) = _
      rw [← hp, c_mul, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = c n / (n:ℝ) * Real.log n := by
      rw [← mul_sum, Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.vonMangoldt d),
        ArithmeticFunction.vonMangoldt_sum]
    _ = _ := by ring
lemma icc_eq_ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  simpa using Icc_add_one_left_eq_Ioc (0:ℕ) N
lemma conv_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)) =
      ∑ d ∈ Icc 1 N, a d * ∑ m ∈ Icc 1 (N/d), b m := by
  simp_rw [icc_eq_ioc]
  rw [← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  exact sum_congr rfl (fun n _ => (conv n).symm)
lemma error_bound (L : ℝ)
    (hrec : ∀ z : ℝ, 1 ≤ z → |∑ m ∈ Icc 1 ⌊z⌋₊, c m / (m:ℝ) - L| ≤ 1/z)
    (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)| ≤ Real.log 4 + 4 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ ∑ d ∈ Icc 1 N, |a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N, ArithmeticFunction.vonMangoldt d / (N:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd1 := (mem_Icc.mp hd).1
      have hdN := (mem_Icc.mp hd).2
      have hdr : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hdNr : (d:ℝ) ≤ N := by exact_mod_cast hdN
      have hz : 1 ≤ (N:ℝ)/(d:ℝ) := (one_le_div hdr).mpr hdNr
      have hr := hrec ((N:ℝ)/(d:ℝ)) hz
      rw [Nat.floor_div_natCast, Nat.floor_natCast, one_div_div] at hr
      change |(∑ m ∈ Icc 1 (N/d), b m) - L| ≤ (d:ℝ)/(N:ℝ) at hr
      have ha : |a d| ≤ ArithmeticFunction.vonMangoldt d / (d:ℝ) := by
        change |c d * ArithmeticFunction.vonMangoldt d / (d:ℝ)| ≤ _
        rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_pos hdr]
        exact div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_right (c_abs d) ArithmeticFunction.vonMangoldt_nonneg)
          hdr.le
      rw [abs_mul]
      calc
        _ ≤ (ArithmeticFunction.vonMangoldt d / (d:ℝ)) * ((d:ℝ)/(N:ℝ)) :=
          mul_le_mul ha hr (abs_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdr.le)
        _ = _ := by field_simp [ne_of_gt hdr, ne_of_gt hNr]
    _ = Chebyshev.psi (N:ℝ) / (N:ℝ) := by
      rw [← sum_div]
      congr 1
      simp only [Chebyshev.psi, Nat.floor_natCast, icc_eq_ioc]
    _ ≤ Real.log 4 + 4 := by
      apply (div_le_iff₀ hNr).mpr
      exact Chebyshev.psi_le_const_mul_self hNr.le
theorem main (hrec : SqTwistPlan.Chi4Recip) (hlog : SqTwistPlan.Chi4Log) :
    SqTwistPlan.Chi4Lam := by
  obtain ⟨L,hL,hrec⟩ := hrec
  have hLp : 0 < L := by linarith
  have hK : 0 ≤ Real.log 4 + 4 := by positivity
  refine ⟨(3/2:ℝ)*(5+Real.log 4), by positivity, ?_⟩
  intro N
  by_cases hN : N = 0
  · subst N
    simp
    positivity
  have hN1 : 1 ≤ N := by omega
  have he := error_bound L hrec N hN1
  have ht := hlog N
  change |∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)| ≤ 1 at ht
  let S := ∑ n ∈ Icc 1 N, a n
  let E := ∑ d ∈ Icc 1 N, a d * ((∑ m ∈ Icc 1 (N/d), b m) - L)
  have hid : L*S = (∑ n ∈ Icc 1 N, c n * Real.log n / (n:ℝ)) - E := by
    rw [conv_sum]
    dsimp [S,E]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    ring
  have hb : L*|S| ≤ 5+Real.log 4 := by
    rw [← abs_of_pos hLp, ← abs_mul, hid]
    exact (abs_sub _ _).trans (by dsimp [E]; linarith)
  have hs : 0 ≤ |S| := abs_nonneg S
  change |S| ≤ _
  have hlow := mul_le_mul_of_nonneg_right hL hs
  nlinarith [hlow]
end Chi4Lam1386
end
section
namespace Chi4Log1386
open Finset Chi4Alt1386
noncomputable def f (i : ℕ) : ℝ := Real.log (2*(i:ℝ)+3)/(2*(i:ℝ)+3)
lemma f_nonneg (i : ℕ) : 0 ≤ f i := by
  apply div_nonneg
  · apply Real.log_nonneg
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · positivity
lemma f_antitone : Antitone f := by
  have he : Real.exp 1 ≤ (3:ℝ) := by linarith [Real.exp_one_lt_d9]
  intro i j hij
  apply Real.log_div_self_antitoneOn
  · change Real.exp 1 ≤ 2*(i:ℝ)+3
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · change Real.exp 1 ≤ 2*(j:ℝ)+3
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hij) 3
lemma reindex (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * Real.log n / (n:ℝ)) =
    ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i *
      (Real.log (2*(i:ℝ)+1)/(2*(i:ℝ)+1)) := by
  simpa [c, Nat.cast_add, Nat.cast_mul, mul_div_assoc] using
    sum_all (fun n => Real.log n / (n:ℝ)) N
lemma tail (k : ℕ) :
    (∑ i ∈ range (k+1), (-1:ℝ)^i * (Real.log (2*(i:ℝ)+1)/(2*(i:ℝ)+1))) =
      -(∑ i ∈ range k, (-1:ℝ)^i * f i) := by
  rw [sum_range_succ']
  norm_num only [Nat.cast_zero, mul_zero, zero_add, Real.log_one, zero_div, mul_zero,
    add_zero]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.cast_add, Nat.cast_one, pow_succ, f]
  rw [show 2*((i:ℝ)+1)+1 = 2*(i:ℝ)+3 by ring]
  ring
theorem main : SqTwistPlan.Chi4Log := by
  intro N
  rw [reindex]
  generalize (N+1)/2 = k
  cases k with
  | zero => simp
  | succ k =>
    rw [tail, abs_neg]
    have hb := alt_bounds f f_antitone f_nonneg k
    rw [abs_of_nonneg hb.1]
    refine hb.2.trans ?_
    unfold f
    norm_num only [Nat.cast_zero, mul_zero, zero_add]
    exact (div_le_one (by norm_num)).mpr (Real.log_le_self (by norm_num))
end Chi4Log1386
end
section
namespace Chi4Recip1386
open Finset Filter Chi4Alt1386
open scoped Topology
lemma recip_antitone : Antitone (fun i : ℕ => 1 / (2*(i:ℝ)+1)) := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hij) 1
lemma recip_sum (N : ℕ) :
    (∑ m ∈ Icc 1 N, ((ZMod.χ₄ m : ℤ) : ℝ) / (m:ℝ)) =
      ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i / (2*(i:ℝ)+1) := by
  simpa [c, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul] using
    sum_all (fun m => (m:ℝ)⁻¹) N
theorem main : SqTwistPlan.Chi4Recip := by
  refine ⟨Real.pi/4, ?_, ?_⟩
  · linarith [Real.pi_gt_three]
  intro z hz
  rw [recip_sum]
  have herr := alt_error (fun i : ℕ => 1/(2*(i:ℝ)+1)) recip_antitone
    (fun _ => by positivity) (L := Real.pi/4)
    (by simpa [div_eq_mul_inv] using Real.tendsto_sum_pi_div_four) ((⌊z⌋₊+1)/2)
  simp only [mul_one_div] at herr
  refine herr.trans ?_
  apply one_div_le_one_div_of_le (by linarith)
  have hnat : ⌊z⌋₊+1 ≤ 2*((⌊z⌋₊+1)/2)+1 := by omega
  have hc : (⌊z⌋₊:ℝ)+1 ≤ 2*(((⌊z⌋₊+1)/2:ℕ):ℝ)+1 := by exact_mod_cast hnat
  exact (Nat.lt_floor_add_one z).le.trans hc
end Chi4Recip1386
end
section
namespace BCC.Band
open Finset Filter ArithmeticFunction
noncomputable def wt (n : ℕ) : ℝ :=
  vonMangoldt n / (n:ℝ) - ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n:ℝ)
noncomputable def rem (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / (n:ℝ)
noncomputable def eligible (n : ℕ) : ℝ :=
  if n.Prime then (if n % 4 = 3 then (1:ℝ)/n else 0) else 0
lemma wt_upper {n : ℕ} (hn : 2 < n) {t : ℝ} (hu : (n:ℝ) ≤ Real.exp (2*t)) :
    wt n ≤ 4*t * eligible n + 2 * rem n := by
  unfold wt eligible rem
  by_cases hp : n.Prime
  · have hn2 : n % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
    rw [if_pos hp, if_pos hp, vonMangoldt_apply_prime hp]
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, if_neg (by omega : ¬n%4 = 3)]
      simp
    · rw [ZMod.χ₄_nat_three_mod_four h, if_pos h]
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hl := (Real.log_le_iff_le_exp hn0).mpr hu
      push_cast
      field_simp
      linarith
  · rw [if_neg hp, if_neg hp, mul_zero, zero_add, mul_div_assoc]
    have ha := (Opus1387F.chi_bounds n).1
    have hb : 0 ≤ vonMangoldt n / (n:ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    nlinarith
lemma wt_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |(∑ n ∈ Icc 1 ⌊Real.exp t⌋₊, wt n) - t| ≤ C := by
  obtain ⟨C, hC, hc⟩ := Opus1387M.mertensLam
  obtain ⟨D, hD, hd⟩ := Chi4Lam1386.main Chi4Recip1386.main Chi4Log1386.main
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro t ht
  have h := hc (Real.exp t) (Real.one_le_exp_iff.mpr ht)
  rw [Real.log_exp] at h
  simp only [wt, sum_sub_distrib]
  rw [sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add h (hd _))
theorem h3 : Harmonic := by
  obtain ⟨C, hC, hc⟩ := wt_bound
  obtain ⟨E, hE, he⟩ := Opus1387F.tail_bound
  refine ⟨1/8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*(C+E))] with t ht hbig
  let U := Icc 1 ⌊Real.exp (2*t)⌋₊
  let V := Icc 1 ⌊Real.exp t⌋₊
  let s := U \ V
  have hsub : V ⊆ U := Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))
  have hlo := abs_le.mp (hc (2*t) (by linarith))
  have hhi := abs_le.mp (hc t (by linarith))
  have hmain : t - 2*C ≤ ∑ n ∈ s, wt n := by
    dsimp only [s]
    rw [sum_sdiff_eq_sub hsub]
    dsimp only [U,V]
    linarith only [hlo.1, hhi.2]
  have hs (n : ℕ) (hn : n ∈ s) : 2 < n ∧ (n:ℝ) ≤ Real.exp (2*t) := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hn
    obtain ⟨h3,h4⟩ := mem_Icc.mp h1
    have h5 : ⌊Real.exp t⌋₊ < n := lt_of_not_ge fun h => h2 (mem_Icc.mpr ⟨h3,h⟩)
    have h6 : 2 ≤ ⌊Real.exp t⌋₊ := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp t])
    exact ⟨h6.trans_lt h5, (Nat.le_floor_iff (Real.exp_pos _).le).mp h4⟩
  have hmajor := hmain.trans (sum_le_sum fun n hn => wt_upper (hs n hn).1 (hs n hn).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hmajor
  have hrem : ∑ n ∈ s, rem n ≤ E := he s
  have heq : s.filter Nat.Prime =
      (range (⌊Real.exp (2*t)⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ Real.exp t < (q:ℝ)) := by
    apply Finset.ext
    intro q
    rw [mem_filter, mem_filter, mem_range, ← Nat.floor_lt (Real.exp_pos t).le]
    dsimp only [s, U, V]
    rw [Finset.mem_sdiff, mem_Icc, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_,_⟩,_⟩,hp⟩
      exact ⟨by omega, hp, by omega⟩
    · rintro ⟨_,hp,_⟩
      have hq := hp.pos
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩,hp⟩
  rw [← heq, sum_filter]
  change 1 / 8 ≤ ∑ n ∈ s, eligible n
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 4*t)
  linarith only [hbig,hmajor,hrem]
end BCC.Band
end

theorem OMA.solution : OMA.R_arxiv_2401_00270_R3.H2 := ⟨BCC.Progressions.h2, BCC.Band.h3⟩
