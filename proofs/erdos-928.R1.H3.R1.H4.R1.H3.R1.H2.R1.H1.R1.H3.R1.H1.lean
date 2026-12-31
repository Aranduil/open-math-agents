import OMAReductions.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman，
素数倒数估计取自 erdos-371.R1.H1 已移植的 PrimeNumberTheoremAnd
c39a751132c88b6e8080b74c74023fd95b3d8be0。按依赖裁剪并缩短局部引理名。
-/
section
open Filter Topology Real Finset OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
open scoped ComplexConjugate
def LocalBounds:Prop:=
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x)
end
namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem ZcN (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
noncomputable def Zag (S:Finset ℕ) (a:ℕ → ℂ) (t:ℝ):ℂ:=
  ∑ n ∈ S,(a n/(n:ℂ))*Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)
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
open Finset MeasureTheory
open scoped Classical
lemma sum_Icc_shift (f:ℕ → ℂ) (v D:ℕ) :
    (∑ n ∈ Icc (v+1) (v+D),f n) = ∑ m ∈ range D,f (v+m+1):=by
  symm
  apply sum_bij (fun m _ => v+m+1)
  · intro m hm
    simp only [mem_range] at hm
    simp only [mem_Icc]
    omega
  · intro m hm n hn he
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n - (v+1),?_,?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro m _
    rfl
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def Zac (P:Finset ℕ) (n:ℕ):ℕ:=
  ∑ p ∈ P,if p ∣ n then 1 else 0
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zbk (d n:ℕ):ℂ:=if d ∣ n then 1 else 0
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open scoped BigOperators
def Zbl (u:ℕ → ℂ) (Y:ℕ):ℂ:=
  ∑ v ∈ Finset.range Y,u (v+1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zbm (F:ℕ → ℂ) (X:ℕ) :
    Zbl F X = ∑ n ∈ Icc 1 X,F n:=by
  simpa only [Nat.zero_add,Zbl] using (sum_Icc_shift F 0 X).symm
theorem ZbJ (F:ℕ → ℂ) (u X:ℕ) (hu:0 < u) :
    Zbl (fun n => Zbk u n*F n) X =
      Zbl (fun z => F (u*z)) (X/u):=by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n),F n:=by
      rw [Zbm,sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn:u ∣ n <;> simp only [Zbk,hn,ite_true,ite_false,
        one_mul,zero_mul]
    _ = ∑ z ∈ Icc 1 (X/u),F (u*z):=by
      symm
      apply sum_bij (fun z _ => u*z)
      · intro z hz
        obtain ⟨hz₁,hzX⟩:=mem_Icc.mp hz
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hu hz₁,?_⟩,dvd_mul_right u z⟩
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hzX
      · intro z _ w _ heq
        exact Nat.eq_of_mul_eq_mul_left hu heq
      · intro n hn
        obtain ⟨hnI,hdiv⟩:=mem_filter.mp hn
        obtain ⟨hn₁,hnX⟩:=mem_Icc.mp hnI
        refine ⟨n/u,mem_Icc.mpr ⟨?_,Nat.div_le_div_right hnX⟩,Nat.mul_div_cancel' hdiv⟩
        exact Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hu
      · intro z _
        rfl
    _ = _:=(Zbm (fun z => F (u*z)) (X/u)).symm
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zbx (P:Finset ℕ) (n:ℕ) :
    Zac P n = (P.filter (fun p => p ∣ n)).card:=by
  simp [Zac,sum_boole]
lemma ZcO {P:Finset ℕ} {p:ℕ} (hp:p ∉ P) (n:ℕ) :
    Zac (insert p P) n =
      (if p ∣ n then 1 else 0)+Zac P n:=by
  simp only [Zac,sum_insert hp]
lemma Zbn {P:Finset ℕ} {p n:ℕ}
    (hp:p ∈ P) (hpn:p ∣ n):0 < Zac P n:=by
  rw [Zbx,card_pos]
  exact ⟨p,mem_filter.mpr ⟨hp,hpn⟩⟩
theorem ZbK (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {p:ℕ} (hp:p ∈ P) (m:ℕ) :
    Zac P (p*m) =
      (if p ∣ m then 0 else 1)+Zac P m:=by
  have hc (n:ℕ):Zac P n =
      (if p ∣ n then 1 else 0)+Zac (P.erase p) n:=by
    conv_lhs => rw [← insert_erase hp]
    exact ZcO (notMem_erase p P) n
  have he:Zac (P.erase p) (p*m) =
      Zac (P.erase p) m:=by
    unfold Zac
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
lemma ZcP (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ) :
    (∑ p ∈ P,if p ∣ n then F n/(Zac P n:ℂ) else 0) =
      if Zac P n = 0 then 0 else F n:=by
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,← Zbx]
  by_cases hn:Zac P n = 0
  · simp [hn]
  · rw [if_neg hn]
    have hn' : (Zac P n:ℂ) ≠ 0:=by exact_mod_cast hn
    field_simp
theorem ZcQ (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:ℕ → ℂ) (n:ℕ) :
    (if Zac P n = 0 then 0 else F n) =
      ∑ p ∈ P,if p ∣ n then
        F (p*(n/p)) /
          (((if p ∣ n/p then 0 else 1)+Zac P (n/p):ℕ):ℂ)
        else 0:=by
  rw [← ZcP P F n]
  apply sum_congr rfl
  intro p hp
  by_cases hpn:p ∣ n
  · simp only [hpn,ite_true]
    have he:=Nat.mul_div_cancel' hpn
    have hc:=ZbK P hP hp (n/p)
    rw [he] at hc ⊢
    rw [hc]
  · simp only [hpn,ite_false]
lemma ZcR {k:ℕ} (hk:0 < k) :
    ‖(k:ℂ)⁻¹ - ((k+1:ℕ):ℂ)⁻¹‖ ≤ 1:=by
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hkC:(k:ℂ) ≠ 0:=by exact_mod_cast hk.ne'
  have hk1C:((k+1:ℕ):ℂ) ≠ 0:=by exact_mod_cast Nat.succ_ne_zero k
  have he:(k:ℂ)⁻¹ - ((k+1:ℕ):ℂ)⁻¹ =
      ((1/((k:ℝ)*(k+1)):ℝ):ℂ):=by
    push_cast
    field_simp
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (div_le_one (by positivity)).mpr
  have hk1:(1:ℝ) ≤ k:=by exact_mod_cast hk
  nlinarith
theorem ZcS (P:Finset ℕ) {p m:ℕ}
    (hp:p ∈ P) (z:ℂ) :
    ‖z/(((if p ∣ m then 0 else 1)+Zac P m:ℕ):ℂ) -
      z/((Zac P m+1:ℕ):ℂ)‖ ≤
        if p ∣ m then ‖z‖ else 0:=by
  by_cases hpm:p ∣ m
  · simp only [hpm,ite_true,zero_add]
    rw [div_eq_mul_inv,div_eq_mul_inv,← mul_sub,norm_mul]
    have hk:=Zbn hp hpm
    exact (mul_le_mul_of_nonneg_left (ZcR hk)
      (norm_nonneg z)).trans_eq (mul_one _)
  · simp only [hpm,ite_false,Nat.add_comm 1,sub_self,norm_zero,le_refl]
lemma Zby {p:ℕ} (hp:0 < p) (N:ℕ) :
    (∑ m ∈ Icc 1 N,if p ∣ m then (1:ℝ) else 0) = (N/p:ℕ):=by
  have he:=ZbJ (fun _ => (1:ℂ)) p N hp
  simp only [Zbm,Zbk,mul_one,
    sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at he
  have hr:=congrArg Complex.re he
  simpa only [Complex.re_sum,apply_ite,Complex.one_re,Complex.zero_re,
    Complex.natCast_re] using hr
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zas (P:Finset ℕ) (n p:ℕ):ℝ:=
  if p ∣ n then 1/((Zac P (n/p)+1:ℕ):ℝ) else 0
lemma Zbz (P:Finset ℕ) (n p:ℕ) :
    0 ≤ Zas P n p:=by
  unfold Zas
  split_ifs <;> positivity
lemma ZcT (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {p n:ℕ} (hp:p ∈ P) (hpn:p ∣ n) :
    Zas P n p ≤ 1/(Zac P n:ℝ):=by
  have hcount:=ZbK P hP hp (n/p)
  rw [Nat.mul_div_cancel' hpn] at hcount
  have hc:Zac P n ≤ Zac P (n/p)+1:=by
    rw [hcount]
    split_ifs <;> omega
  have hpos:(0:ℝ) < Zac P n:=by
    exact_mod_cast Zbn hp hpn
  rw [Zas,if_pos hpn]
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hc)
theorem ZbL (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (n:ℕ) :
    (∑ p ∈ P,Zas P n p) ≤ 1:=by
  by_cases hc:Zac P n = 0
  · have hz : ∀ p ∈ P,¬p ∣ n:=by
      intro p hp hpn
      have:=Zbn hp hpn
      omega
    have hs:(∑ p ∈ P,Zas P n p) = 0:=by
      apply sum_eq_zero
      intro p hp
      simp only [Zas,if_neg (hz p hp)]
    rw [hs]
    norm_num
  · calc
      _ ≤ ∑ p ∈ P,if p ∣ n then 1/(Zac P n:ℝ) else 0:=by
        apply sum_le_sum
        intro p hp
        by_cases hpn:p ∣ n
        · rw [if_pos hpn]
          exact ZcT P hP hp hpn
        · simp only [Zas,if_neg hpn,le_refl]
      _ = 1:=by
        rw [← sum_filter,sum_const,nsmul_eq_mul,← Zbx]
        exact mul_one_div_cancel (by exact_mod_cast hc)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Set
noncomputable def Zav (T ω t:ℝ):ℂ:=
  (Real.exp (-|t| / T):ℂ)*Complex.exp ((ω*t:ℝ)*Complex.I)
lemma ZbM {T:ℝ} (ω:ℝ) {t:ℝ} (ht:0 ≤ t) :
    Zav T ω t =
      Complex.exp ((((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
  simp only [Zav,abs_of_nonneg ht,
    Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_one]
  congr 1
  ring
lemma ZbN {T:ℝ} (ω:ℝ) {t:ℝ} (ht:t ≤ 0) :
    Zav T ω t =
      Complex.exp ((((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
  simp only [Zav,abs_of_nonpos ht,neg_neg,
    Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_one]
  congr 1
  ring
lemma Zbo {T:ℝ} (hT:0 < T) (ω:ℝ) :
    Integrable (Zav T ω):=by
  have hr:IntegrableOn (Zav T ω) (Ioi 0):=by
    apply (integrableOn_exp_mul_complex_Ioi
      (a:=((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (ZbM ω ht.le).symm
  have hl:IntegrableOn (Zav T ω) (Iic 0):=by
    apply (integrableOn_exp_mul_complex_Iic
      (a:=((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (ZbN ω ht).symm
  simpa only [Iic_union_Ioi,integrableOn_univ] using hl.union hr
theorem ZcU {T:ℝ} (hT:0 < T) (ω:ℝ) :
    (∫ t:ℝ,Zav T ω t) =
      ((2*T/(1+T^2*ω^2):ℝ):ℂ):=by
  have hi:=Zbo hT ω
  have hr:(∫ t in Ioi (0:ℝ),Zav T ω t) =
      -1/(((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I):=by
    calc
      _ = ∫ t in Ioi (0:ℝ),Complex.exp
          ((((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using ZbM ω ht.le
      _ = _:=by
        simpa using integral_exp_mul_complex_Ioi
          (a:=((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl:(∫ t in Iic (0:ℝ),Zav T ω t) =
      1/(((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I):=by
    calc
      _ = ∫ t in Iic (0:ℝ),Complex.exp
          ((((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact ZbN ω ht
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
lemma ZcV {R:ℝ} (hR:0 < R) (N:ℕ) :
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
lemma ZcW (φ:ℕ → ℝ) (hφ : ∀ k,0 ≤ φ k)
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
lemma ZcX {m n N:ℕ} (hm:m ∈ Ioc 0 N) (hn:n ∈ Ioc 0 N) :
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
theorem ZcY {T:ℝ} (hT:0 < T) {N m:ℕ}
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
    have hgap:=ZcX hn hm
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
      have hd:=ZcW (fun k => (1+((k:ℝ)/R)^2)⁻¹)
        (fun _ => by positivity) hm
      have hd' : (∑ n ∈ Ioc 0 N,(1+((Nat.dist n m:ℝ)/R)^2)⁻¹) ≤
          1+2 * ∑ k ∈ Ioc 0 N,(1+((k:ℝ)/R)^2)⁻¹:=by
        simpa only [Nat.cast_zero,zero_div,zero_pow (by decide:2 ≠ 0),add_zero,
          inv_one] using hd
      exact hd'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (ZcV hR N)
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
noncomputable def Zaa {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) (t:ℝ):ℂ:=
  ∑ i ∈ S,a i*Complex.exp ((freq i*t:ℝ)*Complex.I)
lemma ZcZ (x y:ℝ) :
    Complex.exp ((x:ℂ)*Complex.I) *
        conj (Complex.exp ((y:ℂ)*Complex.I)) =
      Complex.exp (((x - y:ℝ):ℂ)*Complex.I):=by
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,conj_ofReal,conj_I,ofReal_sub]
  ring
lemma ZbO {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) (T t:ℝ) :
    ((Real.exp (-|t| / T) * ‖Zaa S a freq t‖ ^ 2:ℝ):ℂ) =
      ∑ i ∈ S,∑ j ∈ S,
        (a i*conj (a j))*Zav T (freq i - freq j) t:=by
  rw [ofReal_mul,ofReal_pow,← Complex.mul_conj']
  simp only [Zaa,map_sum,sum_mul,mul_sum]
  rw [sum_comm (s:=S) (t:=S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp:=ZcZ (freq i*t) (freq j*t)
  have he:(((freq i - freq j)*t:ℝ):ℂ)*Complex.I =
      ((freq i*t - freq j*t:ℝ):ℂ)*Complex.I:=by congr 1; push_cast; ring
  dsimp only [Zav]
  rw [he,← hp]
  ring
lemma Zda {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    Integrable (fun t:ℝ => Real.exp (-|t| / T) *
      ‖Zaa S a freq t‖ ^ 2):=by
  have hi:Integrable (fun t:ℝ => ∑ i ∈ S,∑ j ∈ S,
      (a i*conj (a j))*Zav T (freq i - freq j) t):=by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (Zbo hT (freq i - freq j)).const_mul _
  have he:(fun t:ℝ => ∑ i ∈ S,∑ j ∈ S,
      (a i*conj (a j))*Zav T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖Zaa S a freq t‖ ^ 2:ℝ):ℂ):=by
    funext t
    exact (ZbO S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex,ofReal_re] using hi.re
theorem Zdb {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖Zaa S a freq t‖ ^ 2) =
      ∑ i ∈ S,∑ j ∈ S,(a i*conj (a j)).re *
        (2*T/(1+T^2*(freq i - freq j)^2)):=by
  have he:(∫ t:ℝ,((Real.exp (-|t| / T) *
      ‖Zaa S a freq t‖ ^ 2:ℝ):ℂ)) =
      ∑ i ∈ S,∑ j ∈ S,(a i*conj (a j)) *
        ((2*T/(1+T^2*(freq i - freq j)^2):ℝ):ℂ):=by
    simp_rw [ZbO]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul,ZcU hT]
      · intro j _
        exact (Zbo hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (Zbo hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr:=congrArg Complex.re he
  simpa only [ofReal_re,Complex.re_sum,mul_re,ofReal_im,mul_zero,sub_zero] using hr
lemma Zdc {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖Zaa S a freq t‖ ^ 2) ≤
      ∑ i ∈ S,∑ j ∈ S,‖a i‖ * ‖a j‖ *
        (2*T/(1+T^2*(freq i - freq j)^2)):=by
  rw [Zdb S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul,norm_conj] using Complex.re_le_norm (a i*conj (a j))
lemma Zdd {ι:Type*} (S:Finset ι) (K:ι → ι → ℝ)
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
theorem Zde {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T C:ℝ} (hT:0 < T)
    (hrow : ∀ i ∈ S,(∑ j ∈ S,2*T/(1+T^2*(freq i - freq j)^2)) ≤ C) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖Zaa S a freq t‖ ^ 2) ≤
      C * ∑ i ∈ S,‖a i‖ ^ 2:=by
  apply (Zdc S a freq hT).trans
  apply Zdd S _ (fun i => ‖a i‖) C
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j)^2 = (freq j - freq i)^2 by ring]
lemma Zat {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ):Continuous (Zaa S a freq):=by
  unfold Zaa
  fun_prop
lemma Zdf {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zaa S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t:ℝ,Real.exp (-|t| / T) *
        ‖Zaa S a freq t‖ ^ 2:=by
  have hf:=(Zat S a freq).norm.pow 2
  have hi:=Zda S a freq hT
  have hc:Continuous (fun t:ℝ => Real.exp (-|t| / T) *
      ‖Zaa S a freq t‖ ^ 2):=by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T ≤ T:=by linarith
  calc
    _ ≤ ∫ t in -T..T,Real.exp 1*(Real.exp (-|t| / T) *
        ‖Zaa S a freq t‖ ^ 2):=by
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
      change ‖Zaa S a freq t‖ ^ 2 ≤
        Real.exp 1*(Real.exp (-|t| / T) * ‖Zaa S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖Zaa S a freq t‖]
    _ = Real.exp 1 * ∫ t in -T..T,Real.exp (-|t| / T) *
        ‖Zaa S a freq t‖ ^ 2:=intervalIntegral.integral_const_mul _ _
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
theorem ZaW (S:Finset ℕ) {N:ℕ}
    (hS:S ⊆ Ioc 0 N) (a:ℕ → ℂ) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,
      ‖Zaa S a (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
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
      _ ≤ _:=ZcY hT (hS hm)
  calc
    _ ≤ Real.exp 1 * ∫ t:ℝ,Real.exp (-|t| / T) *
        ‖Zaa S a (fun n => -Real.log (n:ℝ)) t‖ ^ 2:=
      Zdf _ _ _ hT
    _ ≤ Real.exp 1*(8*(T+(N:ℝ)) * ∑ n ∈ S,‖a n‖ ^ 2):=
      mul_le_mul_of_nonneg_left (Zde _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _:=by ring
noncomputable def Zal (b:ℕ → ℂ) (N:ℕ) (t:ℝ):ℂ:=
  Zaa (Ioc N (2*N))
    (fun n => b n/(n:ℂ)) (fun n => -Real.log (n:ℝ)) t
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
noncomputable def Zaw (N:ℕ) (δ:ℝ):Finset ℕ:=
  Ioc N ⌊δ*(N:ℝ)⌋₊ ∪ Ioc (2*N) ⌊δ*(2*N:ℕ)⌋₊
lemma Zdg (N n:ℕ) {δ:ℝ} (hδ:1 ≤ δ) :
    n ∈ Zaw N δ ↔
      (N < n ∧ (n:ℝ) ≤ δ*N) ∨
        (2*N < n ∧ (n:ℝ) ≤ δ*(2*N:ℕ)):=by
  have hδ0:0 ≤ δ:=by linarith
  simp only [Zaw,mem_union,mem_Ioc,
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg N)),
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg (2*N)))]
lemma ZbP (N:ℕ) {δ:ℝ} (hδ:1 ≤ δ) :
    ((Ioc N ⌊δ*(N:ℝ)⌋₊).card:ℝ) ≤ (δ - 1)*N:=by
  have hN:(0:ℝ) ≤ N:=Nat.cast_nonneg N
  have hl:(N:ℝ) ≤ δ*N:=by nlinarith
  have hf:N ≤ ⌊δ*(N:ℝ)⌋₊:=Nat.le_floor hl
  rw [Nat.card_Ioc,Nat.cast_sub hf]
  have hu:=Nat.floor_le (show 0 ≤ δ*(N:ℝ) by positivity)
  nlinarith
theorem Zdh (N:ℕ) {δ:ℝ} (hδ:1 ≤ δ) :
    ((Zaw N δ).card:ℝ) ≤ 3*(δ - 1)*N:=by
  have hc:=card_union_le (Ioc N ⌊δ*(N:ℝ)⌋₊)
    (Ioc (2*N) ⌊δ*(2*N:ℕ)⌋₊)
  have hc' : ((Zaw N δ).card:ℝ) ≤
      ((Ioc N ⌊δ*(N:ℝ)⌋₊).card:ℝ) +
        ((Ioc (2*N) ⌊δ*(2*N:ℕ)⌋₊).card:ℝ):=by
    exact_mod_cast hc
  have h1:=ZbP N hδ
  have h2:=ZbP (2*N) hδ
  conv at h2 => rhs; rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith
lemma Zbp {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:δ ≤ 2)
    {n:ℕ} (hn:n ∈ Zaw N δ):N < n ∧ n ≤ 4*N:=by
  have hn':=mem_union.mp hn
  have hh : ∀ M:ℕ,⌊δ*(M:ℝ)⌋₊ ≤ 2*M:=by
    intro M
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right hδ (show (0:ℝ) ≤ M from Nat.cast_nonneg M)
  rcases hn' with hn' | hn'
  · have hd:=mem_Ioc.mp hn'
    exact ⟨hd.1,(hd.2.trans (hh N)).trans (by omega)⟩
  · have hd:=mem_Ioc.mp hn'
    have hu:=hd.2.trans (hh (2*N))
    exact ⟨by omega,by omega⟩
theorem Zdi (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hb : ∀ n ∈ Zaw N δ,‖b n‖ ≤ 1)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zaa (Zaw N δ)
      (fun n => b n/(n:ℂ)) (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      96*Real.exp 1*(T/(N:ℝ)+1)*(δ - 1):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have hrange:Zaw N δ ⊆ Ioc 0 (4*N):=by
    intro n hn
    obtain ⟨hn1,hn2⟩:=Zbp hN hδ2 hn
    exact mem_Ioc.mpr ⟨by omega,hn2⟩
  have hcoeff:(∑ n ∈ Zaw N δ,‖b n/(n:ℂ)‖ ^ 2) ≤
      3*(δ - 1)/(N:ℝ):=by
    calc
      _ ≤ ∑ _n ∈ Zaw N δ,(1/(N:ℝ))^2:=by
        apply sum_le_sum
        intro n hn
        rw [norm_div,Complex.norm_natCast]
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div₀ (by norm_num) (hb n hn) hNr
          (by exact_mod_cast (Zbp hN hδ2 hn).1.le)
      _ = ((Zaw N δ).card:ℝ)*(1/(N:ℝ))^2:=by simp
      _ ≤ (3*(δ - 1)*N)*(1/(N:ℝ))^2:=
        mul_le_mul_of_nonneg_right (Zdh N hδ) (by positivity)
      _ = _:=by field_simp
  apply (ZaW (Zaw N δ) hrange
    (fun n => b n/(n:ℂ)) hT).trans
  calc
    _ ≤ 8*Real.exp 1*(T+(4*N:ℕ))*(3*(δ - 1)/(N:ℝ)):=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = 24*Real.exp 1*(T/(N:ℝ)+4)*(δ - 1):=by
      push_cast
      field_simp; ring
    _ ≤ _:=by
      have hd:0 ≤ Real.exp 1*(δ - 1):=mul_nonneg (Real.exp_pos _).le (by linarith)
      have ht:=mul_nonneg (div_nonneg hT.le hNr.le) hd
      nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def ZaQ (P:Finset ℕ) (L:ℕ → ℝ)
    (N n:ℕ):ℝ:=
  ∑ p ∈ P,Zas P n p *
    if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N then 1 else 0
lemma Zdj (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ) :
    0 ≤ ZaQ P L N n:=by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (Zbz P n p) (by split_ifs <;> norm_num)
lemma Zdk (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (L:ℕ → ℝ) (N n:ℕ):ZaQ P L N n ≤ 1:=by
  apply le_trans _ (ZbL P hP n)
  apply sum_le_sum
  intro p _
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact Zbz P n p
lemma ZbQ {X δ a p m n:ℝ} (hδ:1 ≤ δ)
    (hm:0 ≤ m) (hl:a ≤ p) (hu:p ≤ δ*a) (hn:p*m = n)
    (hwindow:X < a*m ∧ a*m ≤ 2*X) :
    X < n ∧ n ≤ 2*δ*X:=by
  have h1:=mul_le_mul_of_nonneg_right hl hm
  have h2:=mul_le_mul_of_nonneg_right hu hm
  have h3:=mul_le_mul_of_nonneg_left hwindow.2 (show 0 ≤ δ by linarith)
  constructor <;> nlinarith
lemma Zdl {X δ a p m n:ℝ} (hδ:1 ≤ δ)
    (hm:0 ≤ m) (hl:a ≤ p) (hu:p ≤ δ*a) (hn:p*m = n)
    (hinterior:δ*X < n ∧ n ≤ 2*X) :
    X < a*m ∧ a*m ≤ 2*X:=by
  have h1:=mul_le_mul_of_nonneg_right hl hm
  have h2:=mul_le_mul_of_nonneg_right hu hm
  have hd:0 < δ:=by linarith
  constructor
  · apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith
  · linarith
lemma Zdm (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (hn : ¬((N:ℝ) < n ∧ (n:ℝ) ≤ 2*δ*N)) :
    ZaQ P L N n = 0:=by
  apply sum_eq_zero
  intro p hp
  by_cases hpn:p ∣ n
  · have hmul:(p:ℝ)*(n/p:ℕ) = n:=by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw : ¬((N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N):=by
      intro h
      exact hn (ZbQ hδ (Nat.cast_nonneg _) (hL p hp).1
        (hL p hp).2 hmul h)
    rw [if_neg hw,mul_zero]
  · simp only [Zas,if_neg hpn,zero_mul]
lemma Zdn (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (hn:δ*N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) :
    ZaQ P L N n = ∑ p ∈ P,Zas P n p:=by
  apply sum_congr rfl
  intro p hp
  by_cases hpn:p ∣ n
  · have hmul:(p:ℝ)*(n/p:ℕ) = n:=by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw:=Zdl hδ (Nat.cast_nonneg _) (hL p hp).1
      (hL p hp).2 hmul hn
    rw [if_pos hw,mul_one]
  · simp only [Zas,if_neg hpn,zero_mul]
noncomputable def ZaE (P:Finset ℕ) (L:ℕ → ℝ)
    (N n:ℕ):ℝ:=
  (if N < n ∧ n ≤ 2*N then ∑ p ∈ P,Zas P n p else 0) -
    ZaQ P L N n
lemma Zdo (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (L:ℕ → ℝ) (N n:ℕ) : |ZaE P L N n| ≤ 1:=by
  have hc0:=Zdj P L N n
  have hc1:=Zdk P hP L N n
  have hr0:0 ≤ ∑ p ∈ P,Zas P n p:=
    sum_nonneg fun p _ => Zbz P n p
  have hr1:=ZbL P hP n
  unfold ZaE
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
theorem Zdp (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (hn:n ∉ Zaw N δ):ZaE P L N n = 0:=by
  have hnot:=mt (Zdg N n hδ).mpr hn
  unfold ZaE
  by_cases hwindow:N < n ∧ n ≤ 2*N
  · have hi:δ*N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N:=by
      constructor
      · by_contra h
        exact hnot (Or.inl ⟨hwindow.1,le_of_not_gt h⟩)
      · exact_mod_cast hwindow.2
    rw [if_pos hwindow,Zdn P L N n hδ hL hi,sub_self]
  · have ho : ¬((N:ℝ) < n ∧ (n:ℝ) ≤ 2*δ*N):=by
      rintro ⟨hnN,hnU⟩
      have hnN' : N < n:=by exact_mod_cast hnN
      have hn2:2*N < n:=by omega
      apply hnot
      right
      refine ⟨hn2,?_⟩
      convert! hnU using 1
      push_cast
      ring
    rw [if_neg hwindow,Zdm P L N n hδ hL ho,sub_self]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def Zam (P:Finset ℕ) (n:ℕ):ℝ:=
  ∑ p ∈ P,if p^2 ∣ n then 1 else 0
lemma ZbA (P:Finset ℕ) (n:ℕ) :
    0 ≤ Zam P n:=by
  unfold Zam
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
lemma Zdq (N p q:ℕ) (hp:p.Prime) (hq:q.Prime) :
    (∑ n ∈ Icc 1 N,(if p^2 ∣ n then (1:ℝ) else 0) *
      (if q^2 ∣ n then (1:ℝ) else 0)) ≤
      (N:ℝ)*((if p = q then 1/(p:ℝ)^2 else 0) +
        (1/(p:ℝ)^2)*(1/(q:ℝ)^2)):=by
  by_cases hpq:p = q
  · subst q
    have he (n:ℕ):(if p^2 ∣ n then (1:ℝ) else 0) *
        (if p^2 ∣ n then (1:ℝ) else 0) =
        (if p^2 ∣ n then (1:ℝ) else 0):=by split_ifs <;> norm_num
    simp_rw [he]
    rw [Zby (pow_pos hp.pos 2)]
    simp only [ite_true]
    calc
      _ ≤ (N:ℝ)/(p^2:ℕ):=Nat.cast_div_le
      _ = (N:ℝ)*(1/(p:ℝ)^2):=by push_cast; ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (Nat.cast_nonneg N)
  · have hc:Nat.Coprime (p^2) (q^2):=((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
    have hd (n:ℕ):p^2*q^2 ∣ n ↔ p^2 ∣ n ∧ q^2 ∣ n:=by
      constructor
      · intro h
        exact ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩
      · rintro ⟨h1,h2⟩
        exact hc.mul_dvd_of_dvd_of_dvd h1 h2
    have he (n:ℕ):(if p^2 ∣ n then (1:ℝ) else 0) *
        (if q^2 ∣ n then (1:ℝ) else 0) =
        (if p^2*q^2 ∣ n then (1:ℝ) else 0):=by
      simp only [hd]
      split_ifs <;> simp_all
    simp_rw [he]
    rw [Zby (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)),
      if_neg hpq,zero_add]
    convert! (Nat.cast_div_le (m:=N) (n:=p^2*q^2) :
      ((N/(p^2*q^2):ℕ):ℝ) ≤ (N:ℝ)/(p^2*q^2:ℕ)) using 1
    push_cast
    ring
theorem ZbR (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (N:ℕ) :
    (∑ n ∈ Icc 1 N,(Zam P n)^2) ≤
      (N:ℝ)*((∑ p ∈ P,1/(p:ℝ)^2) +
        (∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have he (n:ℕ):(Zam P n)^2 =
      ∑ p ∈ P,∑ q ∈ P,(if p^2 ∣ n then (1:ℝ) else 0) *
        (if q^2 ∣ n then (1:ℝ) else 0):=by
    unfold Zam
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
  simp_rw [he]
  rw [sum_comm (s:=Icc 1 N) (t:=P)]
  calc
    _ = ∑ p ∈ P,∑ q ∈ P,∑ n ∈ Icc 1 N,
        (if p^2 ∣ n then (1:ℝ) else 0) *
        (if q^2 ∣ n then (1:ℝ) else 0):=by
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ ≤ ∑ p ∈ P,∑ q ∈ P,(N:ℝ) *
        ((if p = q then 1/(p:ℝ)^2 else 0) +
          (1/(p:ℝ)^2)*(1/(q:ℝ)^2)):=by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      exact Zdq N p q (hP p hp) (hP q hq)
    _ = _:=by
      simp_rw [← mul_sum]
      congr 1
      simp only [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro p hp
        simp [hp]
      · calc
          _ = ∑ p ∈ P,(1/(p:ℝ)^2)*(∑ q ∈ P,1/(q:ℝ)^2):=by
            apply sum_congr rfl
            intro p _
            exact (mul_sum _ _ _).symm
          _ = _:=by rw [← sum_mul,pow_two]
theorem Zdr (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (2*N),‖b n‖ ≤ Zam P n) :
    (∑ n ∈ Ioc N (2*N),‖b n/(n:ℂ)‖ ^ 2) ≤
      (2/(N:ℝ))*((∑ p ∈ P,1/(p:ℝ)^2) +
        (∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (2*N),((Zam P n)/(N:ℝ))^2:=by
      apply sum_le_sum
      intro n hn
      rw [norm_div,Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (ZbA P n) (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (N:ℝ)⁻¹^2 * ∑ n ∈ Ioc N (2*N),(Zam P n)^2:=by
      simp_rw [div_eq_mul_inv,mul_pow]
      rw [← sum_mul,mul_comm]
    _ ≤ (N:ℝ)⁻¹^2 * ∑ n ∈ Icc 1 (2*N),(Zam P n)^2:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (N:ℝ)⁻¹^2*((2*N:ℕ) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (ZbR P hP (2*N))
        (by positivity)
    _ = _:=by
      push_cast
      field_simp
theorem Zds (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (2*N),‖b n‖ ≤ Zam P n)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zal b N t‖ ^ 2) ≤
      32*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have hm:=ZaW (Ioc N (2*N)) (N:=2*N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n/(n:ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8*Real.exp 1*(T+(2*N:ℕ))*((2/(N:ℝ)) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (Zdr P hP b hN hb)
        (by positivity)
    _ = 16*Real.exp 1*(T/(N:ℝ)+2) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
      push_cast
      field_simp; ring
    _ ≤ _:=by
      have hc:0 ≤ (∑ p ∈ P,1/(p:ℝ)^2) +
          (∑ p ∈ P,1/(p:ℝ)^2)^2:=by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def ZaF (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ):ℂ:=
  (if Zac P n = 0 then 0 else F n) -
    ∑ p ∈ P,if p ∣ n then
      F n/((Zac P (n/p)+1:ℕ):ℂ) else 0
theorem Zdt (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (F:ℕ → ℂ) (n:ℕ) :
    ‖ZaF P F n‖ ≤ ‖F n‖ * Zam P n:=by
  unfold ZaF
  rw [ZcQ P hP F n,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P,if p^2 ∣ n then ‖F n‖ else 0:=by
      apply sum_le_sum
      intro p hp
      by_cases hpn:p ∣ n
      · simp only [hpn,ite_true,Nat.mul_div_cancel' hpn]
        have he:p ∣ n/p ↔ p^2 ∣ n:=by
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn:p ∣ n/p ↔ p*p ∣ n)
        simpa only [he] using ZcS P hp (F n) (m:=n/p)
      · have hs : ¬p^2 ∣ n:=by
          intro hn
          apply hpn
          exact dvd_trans (by simpa only [pow_two] using (dvd_mul_right p p)) hn
        simp only [hpn,hs,ite_false,sub_self,norm_zero,le_refl]
    _ = _:=by
      unfold Zam
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
theorem Zdu (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (F:ℕ → ℂ) (hF:OneBounded F)
    {n:ℕ} (hn:0 < n) :
    ‖ZaF P F n‖ ≤ Zam P n:=by
  apply (Zdt P hP F n).trans
  exact (mul_le_mul_of_nonneg_right (hF n hn) (ZbA P n)).trans_eq
    (one_mul _)
theorem Zdv (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (F:ℕ → ℂ) (hF:OneBounded F)
    {N:ℕ} (hN:0 < N) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zal (ZaF P F) N t‖ ^ 2) ≤
      32*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  apply Zds P hP _ hN _ hT
  intro n hn
  exact Zdu P hP F hF (hN.trans (mem_Ioc.mp hn).1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def ZaX (P:Finset ℕ) (F:ℕ → ℂ)
    (n:ℕ):ℂ:=F n*((∑ p ∈ P,Zas P n p:ℝ):ℂ)
noncomputable def ZaG (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (F:ℕ → ℂ) (t:ℝ):ℂ:=
  Zaa (Ioc 0 (4*N))
    (fun n => F n*(ZaQ P L N n:ℂ)/(n:ℂ))
    (fun n => -Real.log (n:ℝ)) t
noncomputable def Zbb (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (δ:ℝ) (F:ℕ → ℂ) (t:ℝ):ℂ:=
  Zaa (Zaw N δ)
    (fun n => F n*(ZaE P L N n:ℂ)/(n:ℂ))
    (fun n => -Real.log (n:ℝ)) t
lemma Zdw (b:ℕ → ℂ) (N:ℕ) (t:ℝ) :
    Zal b N t =
      Zaa (Ioc 0 (4*N))
        (fun n => (if N < n ∧ n ≤ 2*N then b n else 0)/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
  unfold Zal Zaa
  calc
    _ = ∑ n ∈ Ioc N (2*N),
        ((if N < n ∧ n ≤ 2*N then b n else 0)/(n:ℂ)) *
          Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
      apply sum_congr rfl
      intro n hn
      rw [if_pos (mem_Ioc.mp hn)]
    _ = _:=by
      apply sum_subset
      · intro n hn
        have hn':=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro n _ hn
        simp only [mem_Ioc] at hn
        rw [if_neg hn,zero_div,zero_mul]
theorem Zdx (P:Finset ℕ) (L:ℕ → ℝ)
    {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (F:ℕ → ℂ) (t:ℝ) :
    Zal (ZaX P F) N t -
        ZaG P L N F t =
      Zbb P L N δ F t:=by
  rw [Zdw]
  unfold ZaG Zbb Zaa
  rw [← sum_sub_distrib]
  calc
    _ = ∑ n ∈ Ioc 0 (4*N),
        (F n*(ZaE P L N n:ℂ)/(n:ℂ)) *
          Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
      apply sum_congr rfl
      intro n _
      unfold ZaX ZaE
      by_cases hn:N < n ∧ n ≤ 2*N
      · simp only [if_pos hn,Complex.ofReal_sub]
        ring
      · simp only [if_neg hn,Complex.ofReal_sub,Complex.ofReal_zero]
        ring
    _ = _:=by
      symm
      apply sum_subset
      · intro n hn
        obtain ⟨hn1,hn2⟩:=Zbp hN hδ2 hn
        exact mem_Ioc.mpr ⟨by omega,hn2⟩
      · intro n _ hn
        dsimp only
        rw [Zdp P L N n hδ hL hn,
          Complex.ofReal_zero,mul_zero,zero_div,zero_mul]
lemma Zdy (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) (N:ℕ)
    (F:ℕ → ℂ) (hF:OneBounded F) {n:ℕ} (hn:0 < n) :
    ‖F n*(ZaE P L N n:ℂ)‖ ≤ 1:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (hF n hn) (Zdo P hP L N n)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
theorem Zdz (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (F:ℕ → ℂ) (hF:OneBounded F) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zbb P L N δ F t‖ ^ 2) ≤
      96*Real.exp 1*(T/(N:ℝ)+1)*(δ - 1):=by
  apply Zdi
    (fun n => F n*(ZaE P L N n:ℂ)) hN hδ hδ2 _ hT
  intro n hn
  exact Zdy P hP L N F hF
    (hN.trans (Zbp hN hδ2 hn).1)
lemma ZdA (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ) :
    (∑ p ∈ P,if p ∣ n then
      F n/((Zac P (n/p)+1:ℕ):ℂ) else 0) =
      ZaX P F n:=by
  unfold ZaX
  rw [Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro p _
  unfold Zas
  by_cases hp:p ∣ n
  · simp only [hp,ite_true,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  · simp only [hp,ite_false,Complex.ofReal_zero,mul_zero]
noncomputable def ZaY (P:Finset ℕ) (F:ℕ → ℂ)
    (n:ℕ):ℂ:=if Zac P n = 0 then 0 else F n
lemma ZdB (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ) :
    ZaY P F n =
      ZaF P F n+ZaX P F n:=by
  unfold ZaY ZaF
  rw [ZdA]
  ring
lemma ZdC (a b:ℕ → ℂ) (N:ℕ) (t:ℝ) :
    Zal (fun n => a n+b n) N t =
      Zal a N t+Zal b N t:=by
  unfold Zal Zaa
  simp only [add_div,add_mul,sum_add_distrib]
theorem ZdD (P:Finset ℕ) (L:ℕ → ℝ)
    {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (F:ℕ → ℂ) (t:ℝ) :
    Zal (ZaY P F) N t -
        ZaG P L N F t =
      Zal (ZaF P F) N t +
        Zbb P L N δ F t:=by
  have hs:ZaY P F =
      fun n => ZaF P F n+ZaX P F n:=
    funext (ZdB P F)
  rw [hs,ZdC]
  rw [← Zdx P L hN hδ hδ2 hL F t]
  ring
theorem ZdE (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (F:ℕ → ℂ) (hF:OneBounded F) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zal (ZaY P F) N t -
      ZaG P L N F t‖ ^ 2) ≤
      192*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2) +
          (∑ p ∈ P,1/(p:ℝ)^2)^2+(δ - 1)):=by
  let A:=Zal (ZaF P F) N
  let B:=Zbb P L N δ F
  have hA:Continuous A:=Zat _ _ _
  have hB:Continuous B:=Zat _ _ _
  have ha:IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume (-T) T:=
    (hA.norm.pow 2).intervalIntegrable _ _
  have hb:IntervalIntegrable (fun t => ‖B t‖ ^ 2) volume (-T) T:=
    (hB.norm.pow 2).intervalIntegrable _ _
  have hab:IntervalIntegrable (fun t => ‖A t+B t‖ ^ 2) volume (-T) T:=
    ((hA.add hB).norm.pow 2).intervalIntegrable _ _
  have hmajor:(∫ t in -T..T,‖A t+B t‖ ^ 2) ≤
      2*(∫ t in -T..T,‖A t‖ ^ 2)+2*(∫ t in -T..T,‖B t‖ ^ 2):=by
    calc
      _ ≤ ∫ t in -T..T,(2 * ‖A t‖ ^ 2+2 * ‖B t‖ ^ 2):=by
        apply intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hab
          ((ha.const_mul 2).add (hb.const_mul 2))
        intro t _
        have hh:=norm_add_le (A t) (B t)
        nlinarith [sq_nonneg (‖A t‖ - ‖B t‖),norm_nonneg (A t+B t),
          norm_nonneg (A t),norm_nonneg (B t)]
      _ = _:=by
        rw [intervalIntegral.integral_add (ha.const_mul 2) (hb.const_mul 2),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp_rw [ZdD P L hN hδ hδ2 hL F]
  change (∫ t in -T..T,‖A t+B t‖ ^ 2) ≤ _
  apply hmajor.trans
  have hma:=Zdv P hP F hF hN hT
  have hmb:=Zdz P hP L hN hδ hδ2 F hF hT
  change (∫ t in -T..T,‖A t‖ ^ 2) ≤ _ at hma
  change (∫ t in -T..T,‖B t‖ ^ 2) ≤ _ at hmb
  have hc:0 ≤ Real.exp 1*(T/(N:ℝ)+1):=by positivity
  have hs:0 ≤ (∑ p ∈ P,1/(p:ℝ)^2) +
      (∑ p ∈ P,1/(p:ℝ)^2)^2:=by positivity
  nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zao (F:ℕ → ℂ) (n:ℕ) (t:ℝ):ℂ:=
  F n/(n:ℂ)*Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)
noncomputable def Zai (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) (a t:ℝ):ℂ:=
  ∑ m ∈ Icc 1 (4*N),
    if (N:ℝ) < a*m ∧ a*m ≤ 2*N then
      Zao F m t/((Zac P m+1:ℕ):ℂ)
    else 0
lemma ZdF (F A B:ℕ → ℂ)
    {p m:ℕ} (hp:0 < p) (hm:0 < m)
    (hF:F (p*m) = A p*B m) (t:ℝ) :
    Zao F (p*m) t =
      Zao A p t*Zao B m t:=by
  have hpR:(0:ℝ) < p:=by exact_mod_cast hp
  have hmR:(0:ℝ) < m:=by exact_mod_cast hm
  have he:Complex.exp (((-Real.log ((p*m:ℕ):ℝ))*t:ℝ)*Complex.I) =
      Complex.exp (((-Real.log (p:ℝ))*t:ℝ)*Complex.I) *
        Complex.exp (((-Real.log (m:ℝ))*t:ℝ)*Complex.I):=by
    rw [Nat.cast_mul,Real.log_mul hpR.ne' hmR.ne',neg_add,add_mul,
      Complex.ofReal_add,add_mul,Complex.exp_add]
  unfold Zao
  rw [hF,Nat.cast_mul,he]
  ring
lemma ZdG (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (F:ℕ → ℂ) (t:ℝ) :
    ZaG P L N F t =
      ∑ p ∈ P,∑ n ∈ Icc 1 (4*N),
        if p ∣ n then
          if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N then
            Zao F n t /
              ((Zac P (n/p)+1:ℕ):ℂ)
          else 0
        else 0:=by
  unfold ZaG Zaa ZaQ
  simp only [Complex.ofReal_sum,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show Ioc 0 (4*N) = Icc 1 (4*N) by ext n; simp only [mem_Ioc,mem_Icc]; omega]
  apply sum_congr rfl
  intro n _
  unfold Zas Zao
  by_cases hp:p ∣ n
  · by_cases hw:(N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N
    · simp only [if_pos hp,if_pos hw,Complex.ofReal_mul,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
      ring
    · simp only [if_pos hp,if_neg hw,mul_zero,Complex.ofReal_zero,
        zero_mul,zero_div]
  · simp only [if_neg hp,zero_mul,Complex.ofReal_zero,mul_zero,zero_div]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex Finset
open scoped BigOperators ComplexConjugate
lemma ZdH {z:ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖(1 - z)⁻¹‖ ≤ Real.exp (z.re + ‖z‖ ^ 2):=by
  have hz1 : ‖z‖ < 1:=by linarith
  have hnz:1 - z ≠ 0:=by
    intro h
    have he:z = 1:=(sub_eq_zero.mp h).symm
    simp only [he,norm_one] at hz1
    exact lt_irrefl _ hz1
  have hi:(1 - ‖z‖)⁻¹ ≤ 2:=by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith:0 < 1 - ‖z‖)).mpr
    linarith
  have hrem : ‖Complex.log (1 - z)⁻¹ - z‖ ≤ ‖z‖ ^ 2:=by
    apply (Complex.norm_log_one_sub_inv_sub_self_le hz1).trans
    calc
      _ ≤ ‖z‖ ^ 2*2/2:=by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
      _ = _:=by ring
  have hre:(Complex.log (1 - z)⁻¹).re ≤ z.re + ‖z‖ ^ 2:=by
    have h:=(Complex.re_le_norm (Complex.log (1 - z)⁻¹ - z)).trans hrem
    rw [Complex.sub_re] at h
    linarith
  calc
    _ = Real.exp (Complex.log (1 - z)⁻¹).re:=by
      rw [← Complex.norm_exp,Complex.exp_log (inv_ne_zero hnz)]
    _ ≤ _:=Real.exp_le_exp.mpr hre
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
def mrtPrimeAvoids (P:Finset ℕ) (n:ℕ):Prop:=∀ p ∈ P,¬ p ∣ n
def mrtTypical {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ) (n:ℕ):Prop:=
  ∀ j ∈ J,∃ p ∈ P j,p ∣ n
theorem ZdI {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime) {d:ℕ}
    (hd:mrtPrimeAvoids (J.biUnion P) d) (n:ℕ) :
    mrtTypical J P (d*n) ↔ mrtTypical J P n:=by
  constructor
  · intro h j hj
    obtain ⟨p,hp,hpdn⟩:=h j hj
    refine ⟨p,hp,?_⟩
    exact ((hP j hj p hp).dvd_mul.mp hpdn).resolve_left
      (hd p (mem_biUnion.mpr ⟨j,hj,hp⟩))
  · intro h j hj
    obtain ⟨p,hp,hpn⟩:=h j hj
    exact ⟨p,hp,dvd_mul_of_dvd_right hpn d⟩
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
lemma ZdJ {ι:Type*} {J:Finset ι} {P:ι → Finset ℕ}
    {j:ι} (hj:j ∈ J) {n:ℕ} (hn:mrtTypical J P n) :
    0 < Zac (P j) n:=by
  obtain ⟨p,hp,hpn⟩:=hn j hj
  exact Zbn hp hpn
lemma ZdK {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    {p:ℕ} (hp:p ∈ P j) (m:ℕ) :
    mrtTypical J P (p*m) ↔ mrtTypical (J.erase j) P m:=by
  have hnot (i:ι) (hi:i ∈ J.erase j):p ∉ P i:=by
    intro hpi
    exact Finset.disjoint_left.mp (hdis (mem_erase.mp hi).2 hj (mem_erase.mp hi).1)
      hpi hp
  have hd:mrtPrimeAvoids ((J.erase j).biUnion P) p:=by
    intro q hq hqp
    obtain ⟨i,hi,hqi⟩:=mem_biUnion.mp hq
    have he:q = p:=(Nat.prime_dvd_prime_iff_eq
      (hP i (mem_erase.mp hi).2 q hqi) (hP j hj p hp)).mp hqp
    exact hnot i hi (he ▸ hqi)
  have hmul:=ZdI (J.erase j) P
    (fun i hi => hP i (mem_erase.mp hi).2) hd m
  constructor
  · intro h
    apply hmul.mp
    exact fun i hi => h i (mem_erase.mp hi).2
  · intro h i hi
    by_cases hij:i = j
    · subst i
      exact ⟨p,hp,dvd_mul_right p m⟩
    · exact hmul.mpr h i (mem_erase.mpr ⟨hij,hi⟩)
lemma ZdL {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ)
    {j:ι} (hj:j ∈ J) (F:ℕ → ℂ) (n:ℕ) :
    (if Zac (P j) n = 0 then 0 else
      if mrtTypical J P n then F n else 0) =
      if mrtTypical J P n then F n else 0:=by
  by_cases ht:mrtTypical J P n
  · have hpos:=ZdJ hj ht
    simp only [ht,ite_true,ne_of_gt hpos,ite_false]
  · simp only [ht,ite_false,ite_self]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def Zah {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) (F:ℕ → ℂ) (n:ℕ):ℂ:=
  if mrtTypical J P n then F n else 0
lemma Zbc {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) (F:ℕ → ℂ) (hF:OneBounded F) :
    OneBounded (Zah J P F):=by
  intro n hn
  unfold Zah
  split_ifs
  · exact hF n hn
  · simp
lemma ZdM {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) {j:ι} (hj:j ∈ J) (F:ℕ → ℂ) :
    ZaY (P j) (Zah J P F) =
      Zah J P F:=by
  funext n
  exact ZdL J P hj F n
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma ZdN {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    (F:ℕ → ℂ) (hF:Multiplicative F)
    {p:ℕ} (hp:p ∈ P j) {m:ℕ} (hm:0 < m) (hpm : ¬p ∣ m) :
    Zah J P F (p*m) =
      F p*Zah (J.erase j) P F m:=by
  unfold Zah
  rw [ZdK J P hP hdis hj hp]
  split_ifs
  · exact hF p m (hP j hj p hp).pos hm ((hP j hj p hp).coprime_iff_not_dvd.mpr hpm)
  · simp
noncomputable def Zbd (P:Finset ℕ)
    (active:ℕ → ℕ → Prop) (C A B:ℕ → ℂ) (n:ℕ):ℂ:=
  ∑ p ∈ P,if p ∣ n ∧ active p n then
    (C n - A p*B (n/p))/((Zac P (n/p)+1:ℕ):ℂ)
  else 0
theorem ZdO (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (active:ℕ → ℕ → Prop) (C A B:ℕ → ℂ)
    (hC:OneBounded C) (hA:OneBounded A) (hB:OneBounded B)
    (hproduct : ∀ p ∈ P,∀ m,0 < m → ¬p ∣ m → C (p*m) = A p*B m)
    {n:ℕ} (hn:0 < n) :
    ‖Zbd P active C A B n‖ ≤ 2*Zam P n:=by
  unfold Zbd
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P,if p^2 ∣ n then (2:ℝ) else 0:=by
      apply sum_le_sum
      intro p hp
      by_cases hgate:p ∣ n ∧ active p n
      · rw [if_pos hgate]
        have hm:0 < n/p:=Nat.div_pos (Nat.le_of_dvd hn hgate.1) (hP p hp).pos
        by_cases hsquare:p^2 ∣ n
        · rw [if_pos hsquare,norm_div,Complex.norm_natCast]
          have hc : ‖C n - A p*B (n/p)‖ ≤ 2:=by
            apply (norm_sub_le _ _).trans
            rw [norm_mul]
            have hab:=mul_le_mul (hA p (hP p hp).pos) (hB (n/p) hm)
              (norm_nonneg _) zero_le_one
            nlinarith [hC n hn]
          calc
            _ ≤ 2/((Zac P (n/p)+1:ℕ):ℝ):=
              div_le_div_of_nonneg_right hc (by positivity)
            _ ≤ 2:=div_le_self (by norm_num) (by norm_num)
        · have hnot : ¬p ∣ n/p:=by
            intro hd
            apply hsquare
            simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hgate.1).mp hd
          have he:C n = A p*B (n/p):=by
            calc
              C n = C (p*(n/p)):=congrArg C (Nat.mul_div_cancel' hgate.1).symm
              _ = _:=hproduct p hp (n/p) hm hnot
          rw [he,sub_self,zero_div,norm_zero,if_neg hsquare]
      · rw [if_neg hgate,norm_zero]
        split_ifs <;> norm_num
    _ = _:=by
      unfold Zam
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> norm_num
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem ZdP (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (4*N),‖b n‖ ≤ 2*Zam P n) :
    (∑ n ∈ Ioc N (4*N),‖b n/(n:ℂ)‖ ^ 2) ≤
      (16/(N:ℝ))*((∑ p ∈ P,1/(p:ℝ)^2) +
        (∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (4*N),((2*Zam P n)/(N:ℝ))^2:=by
      apply sum_le_sum
      intro n hn
      rw [norm_div,Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (mul_nonneg (by norm_num) (ZbA P n))
        (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _ = (4*(N:ℝ)⁻¹^2) * ∑ n ∈ Ioc N (4*N),(Zam P n)^2:=by
      have he (n:ℕ):((2*Zam P n)/(N:ℝ))^2 =
          (4*(N:ℝ)⁻¹^2)*(Zam P n)^2:=by ring
      simp_rw [he]
      rw [← mul_sum]
    _ ≤ (4*(N:ℝ)⁻¹^2) * ∑ n ∈ Icc 1 (4*N),(Zam P n)^2:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ (4*(N:ℝ)⁻¹^2)*((4*N:ℕ) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (ZbR P hP (4*N))
        (by positivity)
    _ = _:=by
      push_cast
      field_simp
      ring
theorem ZdQ (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (4*N),‖b n‖ ≤ 2*Zam P n)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zaa (Ioc N (4*N))
      (fun n => b n/(n:ℂ)) (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have hm:=ZaW (Ioc N (4*N)) (N:=4*N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n/(n:ℂ)) hT
  apply hm.trans
  calc
    _ ≤ 8*Real.exp 1*(T+(4*N:ℕ))*((16/(N:ℝ)) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (ZdP P hP b hN hb)
        (by positivity)
    _ = 128*Real.exp 1*(T/(N:ℝ)+4) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
      push_cast
      field_simp
      ring
    _ ≤ _:=by
      have hc:0 ≤ (∑ p ∈ P,1/(p:ℝ)^2) +
          (∑ p ∈ P,1/(p:ℝ)^2)^2:=by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma ZdR (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (hδ2:δ ≤ 2) {p:ℕ} (hp:p ∈ P) (hp0:0 < p)
    (A B:ℕ → ℂ) (t:ℝ) :
    Zao A p t*Zai P B N (L p) t =
      ∑ n ∈ Icc 1 (4*N),if p ∣ n then
        if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N then
          ((A p*B (n/p))/(n:ℂ) *
            Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)) /
              ((Zac P (n/p)+1:ℕ):ℂ)
        else 0
      else 0:=by
  let F:ℕ → ℂ:=fun n => A p*B (n/p)
  let G:ℕ → ℂ:=fun n =>
    if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N then
      Zao F n t/((Zac P (n/p)+1:ℕ):ℂ)
    else 0
  have he:=ZbJ G p (4*N) hp0
  simp only [Zbm,Zbk,ite_mul,one_mul,zero_mul] at he
  change _ = ∑ n ∈ Icc 1 (4*N),if p ∣ n then G n else 0
  rw [he]
  have hrange:Icc 1 (4*N/p) ⊆ Icc 1 (4*N):=by
    intro m hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩
  have hf (m:ℕ):F (p*m) = A p*B m:=by
    dsimp [F]
    rw [Nat.mul_div_cancel_left m hp0]
  have hexpand:(∑ m ∈ Icc 1 (4*N/p),G (p*m)) =
      ∑ m ∈ Icc 1 (4*N),G (p*m):=by
    apply sum_subset hrange
    intro m hm hout
    dsimp only [G]
    rw [Nat.mul_div_cancel_left m hp0]
    apply if_neg
    intro hw
    have hpm:=(ZbQ hδ (show (0:ℝ) ≤ m by positivity)
      (hL p hp).1 (hL p hp).2 rfl hw).2
    have hmul:(p:ℝ)*m ≤ (4*N:ℕ):=by
      have hN0:(0:ℝ) ≤ N:=Nat.cast_nonneg N
      push_cast
      nlinarith
    have hnat:p*m ≤ 4*N:=by exact_mod_cast hmul
    exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (Nat.le_div_iff_mul_le hp0).mpr (by simpa only [Nat.mul_comm] using hnat)⟩)
  rw [hexpand]
  unfold Zai
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  dsimp only [G]
  rw [Nat.mul_div_cancel_left m hp0]
  by_cases hw:(N:ℝ) < L p*m ∧ L p*m ≤ 2*N
  · rw [if_pos hw,if_pos hw,
      ZdF F A B hp0 (mem_Icc.mp hm).1 (hf m)]
    ring
  · simp only [if_neg hw,mul_zero]
noncomputable def Zbe (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (C A B:ℕ → ℂ):ℕ → ℂ:=
  Zbd P
    (fun p n => (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N)
    C A B
lemma ZdS (P:Finset ℕ) (L:ℕ → ℝ)
    (hL : ∀ p ∈ P,L p ≤ p) (N:ℕ) (C A B:ℕ → ℂ)
    {n:ℕ} (hn:n ≤ N):Zbe P L N C A B n = 0:=by
  unfold Zbe Zbd
  apply sum_eq_zero
  intro p hp
  apply if_neg
  rintro ⟨hd,hlo,_⟩
  have hprod:L p*(n/p:ℕ) ≤ (n:ℝ):=by
    have hh:=mul_le_mul_of_nonneg_right (hL p hp) (show (0:ℝ) ≤ (n/p:ℕ) by positivity)
    simpa only [← Nat.cast_mul,Nat.mul_div_cancel' hd] using hh
  have hnR:(n:ℝ) ≤ N:=by exact_mod_cast hn
  linarith
theorem ZdT (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) (N:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (C A B:ℕ → ℂ) (t:ℝ) :
    ZaG P L N C t -
      (∑ p ∈ P,Zao A p t*Zai P B N (L p) t) =
      Zaa (Ioc N (4*N))
        (fun n => Zbe P L N C A B n/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
  have hex:(∑ p ∈ P,Zao A p t*Zai P B N (L p) t) =
      ∑ p ∈ P,∑ n ∈ Icc 1 (4*N),if p ∣ n then
        if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N then
          ((A p*B (n/p))/(n:ℂ) *
            Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)) /
              ((Zac P (n/p)+1:ℕ):ℂ)
        else 0
      else 0:=by
    apply sum_congr rfl
    intro p hp
    exact ZdR P L N hδ hL hδ2 hp (hP p hp).pos A B t
  rw [ZdG,hex,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  unfold Zaa
  calc
    _ = ∑ n ∈ Icc 1 (4*N),
        (Zbe P L N C A B n/(n:ℂ)) *
          Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
      apply sum_congr rfl
      intro n _
      unfold Zbe Zbd
      rw [sum_div,sum_mul]
      apply sum_congr rfl
      intro p _
      by_cases hd:p ∣ n
      · by_cases hw:(N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ) ≤ 2*N
        · simp only [hd,hw,ite_true,and_self,Zao]
          ring
        · simp only [hd,hw,ite_true,ite_false,and_false,sub_self,zero_div,zero_mul]
      · simp only [hd,false_and,ite_false,sub_self,zero_div,zero_mul]
    _ = _:=by
      symm
      apply sum_subset
      · intro n hn
        exact mem_Icc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩
      · intro n hn hnot
        have hnN:n ≤ N:=by
          by_contra h
          exact hnot (mem_Ioc.mpr ⟨by omega,(mem_Icc.mp hn).2⟩)
        dsimp only
        rw [ZdS P L (fun p hp => (hL p hp).1) N C A B hnN]
        simp
theorem ZdU (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P,L p ≤ p ∧ (p:ℝ) ≤ δ*L p)
    (C A B:ℕ → ℂ) (hC:OneBounded C) (hA:OneBounded A) (hB:OneBounded B)
    (hproduct : ∀ p ∈ P,∀ m,0 < m → ¬p ∣ m → C (p*m) = A p*B m)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖ZaG P L N C t -
      (∑ p ∈ P,Zao A p t*Zai P B N (L p) t)‖ ^ 2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  simp_rw [ZdT P hP L N hδ hδ2 hL C A B]
  apply ZdQ P hP _ hN _ hT
  intro n hn
  exact ZdO P hP _ C A B hC hA hB hproduct
    (hN.trans (mem_Ioc.mp hn).1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZdV {r:ℕ} (v w:Fin r → ℕ)
    (hv : ∀ i,(v i).Prime) (hw : ∀ i,(w i).Prime)
    (hprod:(∏ i,v i) = ∏ i,w i):List.Perm (List.ofFn v) (List.ofFn w):=by
  have hpv:=Nat.primeFactorsList_unique (List.prod_ofFn (f:=v)) (by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hv i)
  have hpw:=Nat.primeFactorsList_unique (List.prod_ofFn (f:=w)) (by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hw i)
  rw [hprod] at hpv
  exact hpv.trans hpw.symm
lemma ZdW {r:ℕ} (v w:Fin r → ℕ)
    (hv : ∀ i,(v i).Prime) (hw : ∀ i,(w i).Prime)
    (hprod:(∏ i,v i) = ∏ i,w i) :
    v ∘ Tuple.sort v = w ∘ Tuple.sort w:=by
  have hp:=((Tuple.sort v).ofFn_comp_perm v).trans
    ((ZdV v w hv hw hprod).trans ((Tuple.sort w).ofFn_comp_perm w).symm)
  exact List.ofFn_injective (hp.eq_of_pairwise'
    (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort w).sortedLE_ofFn.pairwise)
theorem ZdX {r:ℕ} (S:Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S,∀ i,(v i).Prime) (n:ℕ) :
    (S.filter (fun v => (∏ i,v i) = n)).card ≤ r.factorial:=by
  let T:=S.filter (fun v => (∏ i,v i) = n)
  have hcard:T.card ≤ (univ:Finset (Equiv.Perm (Fin r))).card:=by
    apply card_le_card_of_injOn Tuple.sort (fun _ _ => mem_univ _)
    intro v hv w hw he
    have hv':=mem_filter.mp hv
    have hw':=mem_filter.mp hw
    have hs:=ZdW v w (hS v hv'.1) (hS w hw'.1)
      (hv'.2.trans hw'.2.symm)
    funext i
    have hi:=congrFun hs ((Tuple.sort v).symm i)
    rw [← he] at hi
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi
  simpa only [card_univ,Fintype.card_perm,Fintype.card_fin] using hcard
lemma ZbS {α:Type*} (S:Finset α) (a:α → ℂ) :
    ‖∑ i ∈ S,a i‖ ^ 2 ≤ (S.card:ℝ) * ∑ i ∈ S,‖a i‖ ^ 2:=by
  calc
    _ ≤ (∑ i ∈ S,‖a i‖)^2:=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _:=by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖a i‖)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma ZaM {F:ℝ → ℂ} (hF:Continuous F)
    {T:ℝ} (hT:0 ≤ T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    IntegrableOn (fun t => ‖F t‖ ^ 2) E:=by
  have hi:IntegrableOn (fun t => ‖F t‖ ^ 2) (Set.Ioc (-T) T):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hF.norm.pow 2).intervalIntegrable _ _)
  exact hi.mono_set hE
lemma ZbB {F:ℝ → ℂ} (hF:Continuous F)
    {T:ℝ} (hT:0 ≤ T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖F t‖ ^ 2) ≤ ∫ t in -T..T,‖F t‖ ^ 2:=by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  exact setIntegral_mono_set
    (ZaM hF hT (Set.Subset.refl _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)
theorem ZdY {ι:Type*} (J:Finset ι)
    (Q R:ι → ℝ → ℂ) (hR : ∀ j ∈ J,Continuous (R j))
    (A:ι → ℝ)
    {T:ℝ} (hT:0 ≤ T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T)
    (hQ : ∀ j ∈ J,∀ t ∈ E,‖Q j t‖ ≤ A j) :
    (∫ t in E,‖∑ j ∈ J,Q j t*R j t‖ ^ 2) ≤
      (J.card:ℝ) * ∑ j ∈ J,(A j)^2 *
        (∫ t in -T..T,‖R j t‖ ^ 2):=by
  have hi (j:ι) (hj:j ∈ J):=ZaM (hR j hj) hT hE
  calc
    _ ≤ ∫ t in E,(J.card:ℝ) * ∑ j ∈ J,(A j)^2 * ‖R j t‖ ^ 2:=by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum J (fun j hj => (hi j hj).const_mul ((A j)^2))).const_mul _)
      intro t ht
      apply (ZbS J (fun j => Q j t*R j t)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hQ j hj t ht) 2) (sq_nonneg _)
    _ = (J.card:ℝ) * ∑ j ∈ J,(A j)^2*(∫ t in E,‖R j t‖ ^ 2):=by
      rw [integral_const_mul,integral_finsetSum J (fun j hj => (hi j hj).const_mul ((A j)^2))]
      simp only [integral_const_mul]
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (ZbB (hR j hj) hT hE) (sq_nonneg _)
theorem Zbf (F G:ℝ → ℂ)
    (hF:Continuous F) (hG:Continuous G)
    {T:ℝ} (hT:0 ≤ T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖F t‖ ^ 2) ≤
      2*(∫ t in -T..T,‖F t - G t‖ ^ 2)+2*(∫ t in E,‖G t‖ ^ 2):=by
  have hiG:=ZaM hG hT hE
  have hiD:IntegrableOn (fun t => ‖F t - G t‖ ^ 2) E:=
    ZaM (hF.sub hG) hT hE
  calc
    _ ≤ ∫ t in E,(2 * ‖F t - G t‖ ^ 2+2 * ‖G t‖ ^ 2):=by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((hiD.const_mul 2).add (hiG.const_mul 2))
      intro t _
      change ‖F t‖ ^ 2 ≤ 2 * ‖F t - G t‖ ^ 2+2 * ‖G t‖ ^ 2
      have ht:=norm_add_le (F t - G t) (G t)
      rw [sub_add_cancel] at ht
      nlinarith [sq_nonneg (‖F t - G t‖ - ‖G t‖),norm_nonneg (F t),
        norm_nonneg (F t - G t),norm_nonneg (G t)]
    _ = 2*(∫ t in E,‖F t - G t‖ ^ 2)+2*(∫ t in E,‖G t‖ ^ 2):=by
      rw [integral_add (hiD.const_mul 2) (hiG.const_mul 2),
        integral_const_mul,integral_const_mul]
    _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left
      (ZbB (hF.sub hG) hT hE) (by norm_num)) le_rfl
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma ZbC (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) (a:ℝ):Continuous (Zai P F N a):=by
  unfold Zai
  apply continuous_finsetSum
  intro m _
  by_cases hw:(N:ℝ) < a*m ∧ a*m ≤ 2*N
  · simp only [if_pos hw]
    unfold Zao
    fun_prop
  · simp only [if_neg hw]
    exact continuous_const
lemma ZbT {κ:Type*} [DecidableEq κ]
    (K:Finset κ) (P:Finset ℕ) (bin:ℕ → κ)
    (hbin : ∀ p ∈ P,bin p ∈ K) (lower:κ → ℝ) (N:ℕ)
    (A B:ℕ → ℂ) (t:ℝ) :
    (∑ p ∈ P,Zao A p t*Zai P B N (lower (bin p)) t) =
      ∑ k ∈ K,
        Zaa (P.filter (fun p => bin p = k))
          (fun p => A p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t *
        Zai P B N (lower k) t:=by
  rw [← sum_fiberwise_of_maps_to hbin]
  apply sum_congr rfl
  intro k _
  unfold Zaa
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hbp:=(mem_filter.mp hp).2
  simp only [Zao,hbp]
theorem ZbU {ι:Type*}
    (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    (lower:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P j,lower p ≤ p ∧ (p:ℝ) ≤ δ*lower p)
    (F:ℕ → ℂ) (hF:Multiplicative F) (hFb:OneBounded F)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,
      ‖Zal (Zah J P F) N t -
        ∑ p ∈ P j,Zao F p t *
          Zai (P j) (Zah (J.erase j) P F) N (lower p) t‖ ^ 2) ≤
      1408*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P j,1/(p:ℝ)^2) +
          (∑ p ∈ P j,1/(p:ℝ)^2)^2+(δ - 1)):=by
  let C:=Zah J P F
  let B:=Zah (J.erase j) P F
  let D:=Zal C N
  let G:=ZaG (P j) lower N C
  let H:ℝ → ℂ:=fun t => ∑ p ∈ P j,Zao F p t *
    Zai (P j) B N (lower p) t
  have hD:Continuous D:=Zat _ _ _
  have hG:Continuous G:=Zat _ _ _
  have hR (p:ℕ):Continuous (fun t => Zai (P j) B N (lower p) t):=
    ZbC (P j) B N (lower p)
  have hH:Continuous H:=by
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (hR p)
    unfold Zao
    fun_prop
  have hboundary:=ZdE (P j) (hP j hj) lower
    hN hδ hδ2 hL C (Zbc J P F hFb) hT
  rw [ZdM J P hj F] at hboundary
  change (∫ t in -T..T,‖D t - G t‖ ^ 2) ≤ _ at hboundary
  have hproduct:=ZdU (P j) (hP j hj) lower hN hδ hδ2 hL
    C F B (Zbc J P F hFb) hFb
    (Zbc (J.erase j) P F hFb)
    (fun p hp m hm hpm => ZdN J P hP hdis hj F hF hp hm hpm)
    hT
  change (∫ t in -T..T,‖G t - H t‖ ^ 2) ≤ _ at hproduct
  have hproduct' : (∫ t in -T..T,‖G t - H t‖ ^ 2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P j,1/(p:ℝ)^2) +
          (∑ p ∈ P j,1/(p:ℝ)^2)^2+(δ - 1)):=by
    apply hproduct.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by linarith)
  have hs:=Zbf (fun t => D t - H t) (fun t => G t - H t)
    (hD.sub hH) (hG.sub hH) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t:ℝ):(D t - H t) - (G t - H t) = D t - G t:=by ring
  simp only [he,← intervalIntegral.integral_of_le (show -T ≤ T by linarith)] at hs
  apply hs.trans
  have hh:=add_le_add
    (mul_le_mul_of_nonneg_left hboundary (by norm_num:(0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hproduct' (by norm_num:(0:ℝ) ≤ 2))
  exact hh.trans_eq (by ring)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
def residueCount {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ) (r:ZMod D):ℕ:=
  ∑ j ∈ Finset.range N,if A+(j:ZMod D) = r then 1 else 0
lemma ZbV {D:ℕ} [NeZero D] (A:ZMod D) (M N:ℕ) (r:ZMod D) :
    residueCount A (M+N) r = residueCount A M r+residueCount (A+(M:ZMod D)) N r:=by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add,add_assoc]
lemma ZdZ {D:ℕ} [NeZero D] (A r:ZMod D) :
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
lemma Zea {D:ℕ} [NeZero D] (A r:ZMod D) (k:ℕ) :
    residueCount A (D*k) r = k:=by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ,ZbV,ih,ZdZ]
lemma Zeb {D:ℕ} [NeZero D] (A r:ZMod D) (N:ℕ)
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
theorem Zec {D:ℕ} [NeZero D] (A r:ZMod D) (N:ℕ) :
    residueCount A N r = N/D+if (r - A).val < N % D then 1 else 0:=by
  have hsplit:=ZbV A (D*(N/D)) (N % D) r
  have hN:D*(N/D)+N % D = N:=Nat.div_add_mod N D
  rw [hN,Zea] at hsplit
  simpa only [Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
    Zeb A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem Zed {D:ℕ} [NeZero D] (A r:ZMod D) (N:ℕ) :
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
  rw [Zec,Nat.cast_add,hquot]
  split_ifs <;> simp only [Nat.cast_one,Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def Zay {D:ℕ} [NeZero D] (A:ZMod D)
    (N:ℕ) (r:ZMod D):ℝ:=(residueCount A N r:ℝ)/N
lemma Zee {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ) :
    ∑ r:ZMod D,residueCount A N r = N:=by
  unfold residueCount
  rw [Finset.sum_comm]
  simp
lemma Zef {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ) (hN:0 < N) :
    ∑ r:ZMod D,Zay A N r = 1:=by
  have hN' : (N:ℝ) ≠ 0:=by exact_mod_cast Nat.ne_of_gt hN
  simp only [Zay,← Finset.sum_div,← Nat.cast_sum,Zee]
  exact div_self hN'
lemma Zeg {D:ℕ} [NeZero D] (A r:ZMod D)
    (N:ℕ) (hN:0 < N) : |Zay A N r - 1/(D:ℝ)| ≤ 1/(N:ℝ):=by
  have hN' : (0:ℝ) < N:=by exact_mod_cast hN
  have hD' : (D:ℝ) ≠ 0:=by exact_mod_cast NeZero.ne D
  have heq:Zay A N r - 1/(D:ℝ) =
      ((residueCount A N r:ℝ) - (N:ℝ)/D)/N:=by
    unfold Zay
    field_simp
  rw [heq,abs_div,abs_of_pos hN']
  exact div_le_div_of_nonneg_right (Zed A r N) hN'.le
noncomputable def ZbW {D:ℕ} [NeZero D] (A:ZMod D) (N:ℕ):ℝ:=
  (∑ r:ZMod D,|Zay A N r - 1/(D:ℝ)|)/2
theorem Zeh {D:ℕ} [NeZero D] (A:ZMod D)
    (N:ℕ) (hN:0 < N):ZbW A N ≤ (D:ℝ)/(2*N):=by
  unfold ZbW
  have hsum:(∑ r:ZMod D,|Zay A N r - 1/(D:ℝ)|) ≤
      (D:ℝ)/N:=by
    calc
      (∑ r:ZMod D,|Zay A N r - 1/(D:ℝ)|) ≤
          ∑ _r:ZMod D,1/(N:ℝ):=
        Finset.sum_le_sum (fun r _ => Zeg A r N hN)
      _ = (D:ℝ)/N:=by simp [ZMod.card,nsmul_eq_mul,div_eq_mul_inv]
  have:=div_le_div_of_nonneg_right hsum (by norm_num:(0:ℝ) ≤ 2)
  convert! this using 1
  ring
end TwoPointCorrelations
end OAI

namespace OAI
open Finset
namespace TwoPointCorrelations
noncomputable def Zbg {α:Type*} [Fintype α] (f g:α → ℝ):ℝ:=
  (∑ x,|f x - g x|)/2
lemma Zei {α:Type*} [Fintype α]
    (f g u:α → ℝ) (hu : ∀ x,|u x| ≤ 1) :
    |(∑ x,f x*u x) - ∑ x,g x*u x| ≤ 2*Zbg f g:=by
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
    _ = 2*Zbg f g:=by unfold Zbg; ring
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
lemma average_sum (μ:FiniteLaw α) (f:ι → α → ℝ) :
    μ.average (fun x => ∑ i,f i x) = ∑ i,μ.average (f i):=by
  simp only [average,mul_sum]
  rw [sum_comm]
end FiniteLaw
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zap (D:ℕ) [NeZero D] : FiniteLaw (ZMod D) where
  weight _:=1/D
  nonneg _:=by positivity
  total:=by simp [ZMod.card,nsmul_eq_mul,NeZero.ne D]
noncomputable def ZaH {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N):FiniteLaw (ZMod D) where
  weight:=Zay A N
  nonneg _:=by unfold Zay; positivity
  total:=Zef A N hN
lemma Zej {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) :
    Zbg (ZaH A N hN).weight (Zap D).weight ≤
      (D:ℝ)/(2*N):=
  Zeh A N hN
lemma Zek {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) (f:ZMod D → ℝ) :
    (ZaH A N hN).average f =
      (∑ j ∈ range N,f (A+(j:ZMod D)))/N:=by
  unfold FiniteLaw.average ZaH Zay residueCount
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
lemma Zel (D:ℕ) [NeZero D] :
    (Zap D).probability (fun x => x = 0) = 1/(D:ℝ):=by
  simp [FiniteLaw.probability,FiniteLaw.average,Zap]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zem {ι:Type*} [Fintype ι] (ν:ι → ℝ)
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
theorem Zen (P:Finset ℕ) (hP : ∀ p ∈ P,2 ≤ p) :
    (∏ p ∈ P,(1 - 1/(p:ℝ))) ≤ Real.exp (-(∑ p ∈ P,1/(p:ℝ))):=by
  have hp (p:P):1/(p:ℝ) ≤ 1:=by
    have hpr:(2:ℝ) ≤ (p:ℕ):=by exact_mod_cast hP p p.property
    exact (div_le_one (by linarith:(0:ℝ) < (p:ℕ))).mpr (by linarith)
  have hh:=Zem (fun p:P => 1/(p:ℝ)) hp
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
noncomputable def Zaj (y:ℝ):Finset ℕ:=(Iic ⌊y⌋₊).filter Nat.Prime
def PrimeReciprocalInput:Prop:=
  ∃ C:ℝ,∀ y:ℝ,2 ≤ y →
    |(∑ p ∈ Zaj y,1/(p:ℝ)) - Real.log (Real.log y)| ≤ C
lemma ZbX (y:ℝ) (p:ℕ) (hp:p ∈ Zaj y) :
    Nat.Prime p:=(mem_filter.mp hp).2
lemma Zeo (y:ℝ) (hy:0 ≤ y) (p:ℕ)
    (hp:p ∈ Zaj y):(p:ℝ) ≤ y:=by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
lemma Zep (y:ℝ) (hy:0 ≤ y) :
    ((Zaj y).card:ℝ) ≤ y:=by
  have hs:Zaj y ⊆ Icc 1 ⌊y⌋₊:=by
    intro p hp
    exact mem_Icc.mpr ⟨(ZbX y p hp).pos,
      mem_Iic.mp (mem_filter.mp hp).1⟩
  have hc:(Zaj y).card ≤ ⌊y⌋₊:=by
    simpa using card_le_card hs
  exact (show ((Zaj y).card:ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le hy)
theorem PrimeReciprocalInput.rough_scale (hM:PrimeReciprocalInput) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ᶠ L:ℝ in atTop,
      (99/100:ℝ)*Real.log L - C ≤
        ∑ p ∈ Zaj (Real.exp (L^(99/100:ℝ))),1/(p:ℝ) ∧
      (∑ p ∈ Zaj (Real.exp (L^(99/100:ℝ))),1/(p:ℝ)) ≤
        (5/4:ℝ)*Real.log L:=by
  obtain ⟨C,hC⟩:=hM
  have hC₀:0 ≤ C:=(abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨C,hC₀,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (4*C+1))] with L hL
  have hL₁:1 ≤ L:=(Real.one_le_exp (by linarith)).trans hL
  have hLp:0 < L:=zero_lt_one.trans_le hL₁
  have hlog:4*C+1 ≤ Real.log L:=by
    rw [← Real.log_exp (4*C+1)]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hX:1 ≤ L^(99/100:ℝ):=Real.one_le_rpow hL₁ (by norm_num)
  have hy:2 ≤ Real.exp (L^(99/100:ℝ)):=by
    linarith [Real.add_one_le_exp (L^(99/100:ℝ))]
  have hm:=abs_le.mp (hC (Real.exp (L^(99/100:ℝ))) hy)
  rw [Real.log_exp,Real.log_rpow hLp] at hm
  constructor <;> linarith [Real.log_nonneg hL₁]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
theorem ZbY [hGiven:Fact LocalBounds] : PrimeReciprocalInput:=by
  obtain ⟨a,c,hc,h⟩:=hGiven.out
  refine ⟨c/Real.log 2+|a|,fun y hy => ?_⟩
  have heq:Zaj y = (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime:=by
    ext p
    simp only [Zaj,Finset.mem_filter,Finset.mem_Iic,Finset.mem_Icc]
    exact ⟨fun t => ⟨⟨t.2.two_le,t.1⟩,t.2⟩,fun t => ⟨t.1.2,t.2⟩⟩
  rw [heq]
  have hd:=div_le_div_of_nonneg_left hc (Real.log_pos (by norm_num:(1:ℝ)<2))
    (Real.log_le_log (by norm_num) hy)
  obtain ⟨hl,hu⟩:=abs_le.mp (h y hy)
  exact abs_le.mpr ⟨by linarith [neg_le_abs a],by linarith [le_abs_self a]⟩
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q:ℝ):Finset ℕ:=
  Zaj Q \ Zaj P
lemma ZbZ {P Q:ℝ} (hPQ:P ≤ Q) :
    Zaj P ⊆ Zaj Q:=by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp,hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)),hprime⟩
lemma Zbq {P Q:ℝ} {p:ℕ} (hp:p ∈ mrtPrimeBand P Q):p.Prime:=
  ZbX Q p (Finset.mem_sdiff.mp hp).1
lemma Zbh {P Q:ℝ} (hP:0 ≤ P) (hQ:0 ≤ Q)
    {p:ℕ} (hp:p ∈ mrtPrimeBand P Q):P < p ∧ (p:ℝ) ≤ Q:=by
  have hpQ:=(Finset.mem_sdiff.mp hp).1
  have hpP:=(Finset.mem_sdiff.mp hp).2
  refine ⟨?_,Zeo Q hQ p hpQ⟩
  by_contra hnot
  have hple:(p:ℝ) ≤ P:=le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    Zbq hp⟩)
lemma Zeq {P Q:ℝ} (hPQ:P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) =
      (∑ p ∈ Zaj Q,1/(p:ℝ)) -
        ∑ p ∈ Zaj P,1/(p:ℝ):=by
  exact sum_sdiff_eq_sub (f:=fun p:ℕ => (1:ℝ)/p) (ZbZ hPQ)
theorem Zer [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 ≤ C ∧
    ∀ P Q:ℝ,2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C:=by
  obtain ⟨C,hC⟩:=ZbY
  have hC0:0 ≤ C:=(abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2*C,by positivity,?_⟩
  intro P Q hP hPQ
  rw [Zeq hPQ]
  have hQ:=hP.trans hPQ
  have he:(∑ p ∈ Zaj Q,1/(p:ℝ)) -
      (∑ p ∈ Zaj P,1/(p:ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ Zaj Q,1/(p:ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ Zaj P,1/(p:ℝ)) - Real.log (Real.log P)):=by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ,hC P hP])
theorem Zes [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ P Q:ℝ,2 ≤ P → P ≤ Q →
      Real.exp (-(∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ))) ≤
        C*Real.log P/Real.log Q:=by
  obtain ⟨C,hC0,hC⟩:=Zer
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
open scoped Classical ComplexConjugate
lemma Zca (N:ℕ) {a:ℝ} (ha:1 ≤ a) :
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
lemma Zet (N:ℕ) {a:ℝ} (ha:0 < a)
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
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma Zbr (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) {a:ℝ} (ha:1 ≤ a) (t:ℝ) :
    Zai P F N a t =
      Zaa (Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊)
        (fun n => (F n/((Zac P n+1:ℕ):ℂ))/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
  unfold Zai
  rw [← sum_filter,Zca N ha]
  unfold Zaa
  apply sum_congr rfl
  intro n _
  unfold Zao
  ring
lemma Zcb (P:Finset ℕ) (F:ℕ → ℂ)
    (hF:OneBounded F) :
    OneBounded (fun n => F n/((Zac P n+1:ℕ):ℂ)):=by
  intro n hn
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_one (by positivity:(0:ℝ) < (Zac P n+1:ℕ))).mpr
  exact (hF n hn).trans (by norm_num)
theorem Zeu (P:Finset ℕ) (F:ℕ → ℂ)
    (hF:OneBounded F) (N:ℕ) {a:ℝ} (ha:1 ≤ a)
    (hx:2 ≤ (N:ℝ)/a) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zai P F N a t‖ ^ 2) ≤
      32*Real.exp 1*(T*a/(N:ℝ)+1):=by
  let m:=⌊(N:ℝ)/a⌋₊
  let n:=⌊(2*N:ℝ)/a⌋₊
  have ha0:0 < a:=by linarith
  have hNr:(0:ℝ) < N:=lt_of_lt_of_le (by positivity:(0:ℝ) < 2*a)
    ((le_div_iff₀ ha0).mp hx)
  obtain ⟨hm,hmn,_⟩:=Zet N ha0 hx
  change 0 < m at hm
  change m ≤ n at hmn
  have hmR:(0:ℝ) < m:=by exact_mod_cast hm
  have hlower:(N:ℝ)/a ≤ 2*m:=by
    have hfloor:=Nat.lt_floor_add_one ((N:ℝ)/a)
    change (N:ℝ)/a < (m:ℝ)+1 at hfloor
    have hm1:(1:ℝ) ≤ m:=by exact_mod_cast hm
    linarith
  have hNm:(N:ℝ) ≤ 2*a*m:=by
    have hh:=(div_le_iff₀ ha0).mp hlower
    nlinarith
  have hnR:(n:ℝ) ≤ 4*m:=by
    have hfloor:=Nat.floor_le (show 0 ≤ (2*N:ℝ)/a by positivity)
    change (n:ℝ) ≤ (2*N:ℝ)/a at hfloor
    have he:(2*N:ℝ)/a = 2*((N:ℝ)/a):=by ring
    rw [he] at hfloor
    linarith
  have hcoeff:=Zcb P F hF
  have hmass:(∑ k ∈ Ioc m n,
      ‖(F k/((Zac P k+1:ℕ):ℂ))/(k:ℂ)‖ ^ 2) ≤
      (m:ℝ)⁻¹:=by
    calc
      _ ≤ ∑ k ∈ Ioc m n,((k:ℝ)^2)⁻¹:=by
        apply sum_le_sum
        intro k hk
        have hk0:0 < k:=hm.trans (mem_Ioc.mp hk).1
        have hkR:(0:ℝ) < k:=by exact_mod_cast hk0
        rw [norm_div,Complex.norm_natCast]
        calc
          _ ≤ (1/(k:ℝ))^2:=pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (hcoeff k hk0) hkR.le) 2
          _ = _:=by simp
      _ ≤ (m:ℝ)⁻¹ - (n:ℝ)⁻¹:=sum_Ioc_inv_sq_le_sub hm.ne' hmn
      _ ≤ _:=sub_le_self _ (by positivity)
  have hmean:=ZaW (Ioc m n)
    (N:=n) (by intro k hk; exact mem_Ioc.mpr ⟨by have:=(mem_Ioc.mp hk).1; omega,
      (mem_Ioc.mp hk).2⟩)
    (fun k => (F k/((Zac P k+1:ℕ):ℂ))/(k:ℂ)) hT
  have hTm:T/(m:ℝ) ≤ 2*(T*a/(N:ℝ)):=by
    apply (div_le_iff₀ hmR).mpr
    calc
      T = (T*(N:ℝ))/N:=by field_simp
      _ ≤ (T*(2*a*m))/N:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNm hT.le) hNr.le
      _ = (2*(T*a/(N:ℝ)))*m:=by ring
  have hnm:(n:ℝ)/m ≤ 4:=(div_le_iff₀ hmR).mpr hnR
  simp_rw [Zbr P F N ha]
  change (∫ t in -T..T,‖Zaa (Ioc m n)
    (fun k => (F k/((Zac P k+1:ℕ):ℂ))/(k:ℂ))
    (fun k => -Real.log (k:ℝ)) t‖ ^ 2) ≤ _
  apply hmean.trans
  calc
    _ ≤ 8*Real.exp 1*(T+(n:ℝ))*(m:ℝ)⁻¹:=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 8*Real.exp 1*(T/(m:ℝ)+(n:ℝ)/m):=by ring
    _ ≤ 8*Real.exp 1*(2*(T*a/(N:ℝ))+4):=
      mul_le_mul_of_nonneg_left (add_le_add hTm hnm) (by positivity)
    _ ≤ _:=by
      have hp:0 ≤ Real.exp 1*(T*a/(N:ℝ)):=by positivity
      nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem Zev {ι κ:Type*} [DecidableEq κ]
    (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    (K:Finset κ) (bin:ℕ → κ) (hbin : ∀ p ∈ P j,bin p ∈ K)
    (lower:κ → ℝ) {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P j,lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (hlow : ∀ k ∈ K,1 ≤ lower k) (hupper : ∀ k ∈ K,2 ≤ (N:ℝ)/lower k)
    (F:ℕ → ℂ)
    (hF:Multiplicative F)
    (hFb:OneBounded F) {T:ℝ} (hT:0 < T)
    (E:Set ℝ) (hE:E ⊆ Set.Ioc (-T) T) (A:κ → ℝ)
    (hsmall : ∀ k ∈ K,∀ t ∈ E,
      ‖Zaa ((P j).filter (fun p => bin p = k))
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖ ≤ A k) :
    (∫ t in E,‖Zal (Zah J P F) N t‖ ^ 2) ≤
      2816*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P j,1/(p:ℝ)^2) +
          (∑ p ∈ P j,1/(p:ℝ)^2)^2+(δ - 1)) +
      64*Real.exp 1*(K.card:ℝ) *
        ∑ k ∈ K,(A k)^2*(T*lower k/(N:ℝ)+1):=by
  let B:=Zah (J.erase j) P F
  let Q:κ → ℝ → ℂ:=fun k =>
    Zaa ((P j).filter (fun p => bin p = k))
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ))
  let R:κ → ℝ → ℂ:=fun k => Zai (P j) B N (lower k)
  let D:=Zal (Zah J P F) N
  let G:ℝ → ℂ:=fun t => ∑ k ∈ K,Q k t*R k t
  have hB:OneBounded B:=Zbc _ _ _ hFb
  have hR (k:κ) (_hk:k ∈ K):Continuous (R k):=
    ZbC (P j) B N (lower k)
  have hD:Continuous D:=Zat _ _ _
  have hG:Continuous G:=continuous_finsetSum K (fun k hk =>
    (Zat _ _ _).mul (hR k hk))
  have hg:=ZdY K Q R hR A hT.le hE hsmall
  have hg' : (∫ t in E,‖G t‖ ^ 2) ≤
      32*Real.exp 1*(K.card:ℝ) *
        ∑ k ∈ K,(A k)^2*(T*lower k/(N:ℝ)+1):=by
    change (∫ t in E,‖∑ k ∈ K,Q k t*R k t‖ ^ 2) ≤ _
    apply hg.trans
    calc
      _ ≤ (K.card:ℝ) * ∑ k ∈ K,(A k)^2 *
          (32*Real.exp 1*(T*lower k/(N:ℝ)+1)):=by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left
          (Zeu (P j) B hB N (hlow k hk) (hupper k hk) hT)
          (sq_nonneg _)
      _ = _:=by
        simp only [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
  have herr:=ZbU J P hP hdis hj
    (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  simp_rw [ZbT K (P j) bin hbin lower N F
    (Zah (J.erase j) P F)] at herr
  change (∫ t in -T..T,‖D t - G t‖ ^ 2) ≤ _ at herr
  apply (Zbf D G hD hG hT.le hE).trans
  calc
    _ ≤ 2*(1408*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P j,1/(p:ℝ)^2) +
          (∑ p ∈ P j,1/(p:ℝ)^2)^2+(δ - 1))) +
        2*(32*Real.exp 1*(K.card:ℝ) *
          ∑ k ∈ K,(A k)^2*(T*lower k/(N:ℝ)+1)):=
      add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num))
        (mul_le_mul_of_nonneg_left hg' (by norm_num))
    _ = _:=by ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped BigOperators Classical
lemma Zew {r:ℕ} (v:Fin r → ℕ)
    (hv : ∀ i,0 < v i) (t:ℝ) :
    (∏ i,Complex.exp (((-Real.log (v i:ℝ)*t:ℝ):ℂ)*Complex.I)) =
      Complex.exp (((-Real.log ((∏ i,v i:ℕ):ℝ)*t:ℝ):ℂ)*Complex.I):=by
  rw [← Complex.exp_sum]
  have hl:Real.log ((∏ i,v i:ℕ):ℝ) = ∑ i,Real.log (v i:ℝ):=by
    push_cast
    exact Real.log_prod fun i _ => by exact_mod_cast (hv i).ne'
  rw [hl]
  congr 1
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [← sum_mul,← sum_mul,sum_neg_distrib]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def mrtGcdTriple (v:ℕ × ℕ):ℕ × (ℕ × ℕ):=
  (Nat.gcd v.1 v.2,(v.1/Nat.gcd v.1 v.2,v.2/Nat.gcd v.1 v.2))
lemma Zcc (v:ℕ × ℕ) :
    (mrtGcdTriple v).1*(mrtGcdTriple v).2.1 = v.1:=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
lemma Zcd (v:ℕ × ℕ) :
    (mrtGcdTriple v).1*(mrtGcdTriple v).2.2 = v.2:=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
lemma Zex:Function.Injective mrtGcdTriple:=by
  intro v w h
  apply Prod.ext
  · rw [← Zcc v,← Zcc w,h]
  · rw [← Zcd v,← Zcd w,h]
lemma Zey {d e:ℕ} (hd:0 < d) :
    (mrtGcdTriple (d,e)).1 *
      ((mrtGcdTriple (d,e)).2.1*(mrtGcdTriple (d,e)).2.2) = Nat.lcm d e:=by
  change Nat.gcd d e*(d/Nat.gcd d e*(e/Nat.gcd d e)) = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd)
  calc
    _ = (Nat.gcd d e*(d/Nat.gcd d e)) *
        (Nat.gcd d e*(e/Nat.gcd d e)):=by ring
    _ = d*e:=by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    _ = Nat.gcd d e*Nat.lcm d e:=(Nat.gcd_mul_lcm d e).symm
theorem Zez (S:Finset ℕ)
    (hS : ∀ d ∈ S,0 < d)
    (hclosed : ∀ d ∈ S,∀ e:ℕ,0 < e → e ∣ d → e ∈ S) (n:ℕ) :
    ((S.filter (fun d => d ∣ n)).card)^2 ≤
      ((S ×ˢ (S ×ˢ S)).filter (fun v => v.1*(v.2.1*v.2.2) ∣ n)).card:=by
  let D:=S.filter (fun d => d ∣ n)
  have hm : ∀ v ∈ D ×ˢ D,
      mrtGcdTriple v ∈ (S ×ˢ (S ×ˢ S)).filter
        (fun w => w.1*(w.2.1*w.2.2) ∣ n):=by
    rintro ⟨d,e⟩ hv
    obtain ⟨hd,he⟩:=mem_product.mp hv
    obtain ⟨hdS,hdn⟩:=mem_filter.mp hd
    obtain ⟨heS,hen⟩:=mem_filter.mp he
    have hd0:=hS d hdS
    have he0:=hS e heS
    have hg0:=Nat.gcd_pos_of_pos_left e hd0
    have hgd:=Nat.gcd_dvd_left d e
    have hge:=Nat.gcd_dvd_right d e
    have hqd:0 < d/Nat.gcd d e:=Nat.div_pos (Nat.le_of_dvd hd0 hgd) hg0
    have hqe:0 < e/Nat.gcd d e:=Nat.div_pos (Nat.le_of_dvd he0 hge) hg0
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨hclosed d hdS _ hg0 hgd,mem_product.mpr
        ⟨hclosed d hdS _ hqd (Nat.div_dvd_of_dvd hgd),
          hclosed e heS _ hqe (Nat.div_dvd_of_dvd hge)⟩⟩
    · rw [Zey hd0]
      exact Nat.lcm_dvd hdn hen
  have hc:=card_le_card_of_injOn mrtGcdTriple hm
    (fun _ _ _ _ h => Zex h)
  simpa only [card_product,pow_two] using hc
theorem ZeA (S:Finset ℕ)
    (hS : ∀ d ∈ S,0 < d)
    (hclosed : ∀ d ∈ S,∀ e:ℕ,0 < e → e ∣ d → e ∈ S) (N:ℕ) :
    (∑ n ∈ Icc 1 N,((S.filter (fun d => d ∣ n)).card:ℝ)^2) ≤
      (N:ℝ)*(∑ d ∈ S,1/(d:ℝ))^3:=by
  let K:=S ×ˢ (S ×ˢ S)
  calc
    _ ≤ ∑ n ∈ Icc 1 N,∑ v ∈ K,
        if v.1*(v.2.1*v.2.2) ∣ n then (1:ℝ) else 0:=by
      apply sum_le_sum
      intro n _
      have hc:=Zez S hS hclosed n
      have hcR:((S.filter (fun d => d ∣ n)).card:ℝ)^2 ≤
          (((S ×ˢ (S ×ˢ S)).filter
            (fun v => v.1*(v.2.1*v.2.2) ∣ n)).card:ℝ):=by exact_mod_cast hc
      simpa only [sum_boole] using hcR
    _ = ∑ v ∈ K,∑ n ∈ Icc 1 N,
        if v.1*(v.2.1*v.2.2) ∣ n then (1:ℝ) else 0:=sum_comm
    _ ≤ ∑ v ∈ K,(N:ℝ)/(v.1*(v.2.1*v.2.2):ℕ):=by
      apply sum_le_sum
      intro v hv
      obtain ⟨h1,h23⟩:=mem_product.mp hv
      obtain ⟨h2,h3⟩:=mem_product.mp h23
      rw [Zby (Nat.mul_pos (hS _ h1) (Nat.mul_pos (hS _ h2) (hS _ h3)))]
      exact Nat.cast_div_le
    _ = (N:ℝ)*(∑ d ∈ S,1/(d:ℝ))^3:=by
      simp only [K,sum_product,Nat.cast_mul,← div_div]
      simp_rw [div_eq_mul_inv]
      simp only [← mul_sum,← sum_mul]
      ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def ZaB (P:Finset ℕ) (N:ℕ):Finset ℕ:=
  (Icc 1 N).filter (fun n => n ∈ Nat.factoredNumbers P)
lemma ZeB (P:Finset ℕ) (N:ℕ)
    {d:ℕ} (hd:d ∈ ZaB P N):0 < d:=
  (mem_Icc.mp (mem_filter.mp hd).1).1
lemma ZeC (P:Finset ℕ) (N:ℕ)
    {d:ℕ} (hd:d ∈ ZaB P N)
    {e:ℕ} (he:0 < e) (hed:e ∣ d):e ∈ ZaB P N:=by
  obtain ⟨hdN,hdP⟩:=mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨he,(Nat.le_of_dvd (mem_Icc.mp hdN).1 hed).trans (mem_Icc.mp hdN).2⟩,
    Nat.mem_factoredNumbers_of_dvd hdP hed⟩
lemma Zce {p:ℕ} (hp:p.Prime) :
    HasSum (fun k:ℕ => (1:ℝ)/(p^k:ℕ)) (1 - (1:ℝ)/p)⁻¹:=by
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have hi:(p:ℝ)⁻¹ < 1:=(inv_lt_one₀ (by positivity)).mpr hp1
  simpa only [Nat.cast_pow,one_div,inv_pow] using
    hasSum_geometric_of_lt_one (by positivity:0 ≤ (p:ℝ)⁻¹) hi
lemma ZeD {p:ℕ} (hp:p.Prime) :
    Summable (fun k:ℕ => ‖(1:ℝ)/(p^k:ℕ)‖):=by
  have he (k:ℕ) : ‖(1:ℝ)/(p^k:ℕ)‖ = 1/(p^k:ℕ):=
    Real.norm_of_nonneg (by positivity)
  simpa only [he] using (Zce hp).summable
lemma ZeE (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) :
    HasSum (fun n:Nat.factoredNumbers P => (1:ℝ)/(n.val:ℕ))
      (∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹):=by
  have h1:(1:ℝ)/(1:ℕ) = 1:=by norm_num
  have hm {m n:ℕ} (_h:m.Coprime n) :
      (1:ℝ)/(m*n:ℕ) = (1/(m:ℝ))*(1/(n:ℝ)):=by
    simp only [Nat.cast_mul,one_div,mul_inv_rev]
    ring
  obtain ⟨_,he⟩:=EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f:=fun n:ℕ => (1:ℝ)/n) h1 (fun {_ _} h => hm h)
    (fun {_} h => ZeD h) P
  have hf:P.filter Nat.Prime = P:=filter_true_of_mem hP
  rw [hf] at he
  have hprod:(∏ p ∈ P,∑' k:ℕ,(1:ℝ)/(p^k:ℕ)) =
      ∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹:=
    prod_congr rfl (fun p hp => (Zce (hP p hp)).tsum_eq)
  exact hprod ▸ he
theorem ZeF (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (N:ℕ) :
    (∑ d ∈ ZaB P N,1/(d:ℝ)) ≤
      ∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹:=by
  have hi:HasSum ((Nat.factoredNumbers P).indicator (fun n:ℕ => (1:ℝ)/n))
      (∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹):=
    (hasSum_subtype_iff_indicator (s:=Nat.factoredNumbers P)
      (f:=fun n:ℕ => (1:ℝ)/n)).mp (ZeE P hP)
  rw [← hi.tsum_eq]
  calc
    _ = ∑ d ∈ ZaB P N,
        (Nat.factoredNumbers P).indicator (fun n:ℕ => (1:ℝ)/n) d:=by
      apply sum_congr rfl
      intro d hd
      exact (Set.indicator_of_mem (mem_filter.mp hd).2 (fun n:ℕ => (1:ℝ)/n)).symm
    _ ≤ _:=hi.summable.sum_le_tsum _ (fun d _ =>
      Set.indicator_nonneg (fun n _ => by positivity) d)
lemma ZeG {p:ℕ} (hp:p.Prime) :
    (1 - (1:ℝ)/p)⁻¹ ≤ Real.exp (1/(p:ℝ)+(1/(p:ℝ))^2):=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hnon:(0:ℝ) ≤ 1/(p:ℝ):=by positivity
  have hhalf:(1:ℝ)/p ≤ 1/2:=
    one_div_le_one_div_of_le (by norm_num) hp2
  have hz : ‖(((1:ℝ)/p:ℝ):ℂ)‖ ≤ 1/2:=by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon] using hhalf
  have he:=ZdH hz
  have hpos:0 < 1 - (1:ℝ)/p:=by linarith
  have hn : ‖(1 - (((1:ℝ)/p:ℝ):ℂ))⁻¹‖ = (1 - (1:ℝ)/p)⁻¹:=by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity :
        0 ≤ (1 - (1:ℝ)/p)⁻¹)]
  simpa only [hn,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hnon] using he
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZeH {r:ℕ} (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (v:Fin r → ℕ)
    (hv:v ∈ Fintype.piFinset (fun _:Fin r => P)) :
    (∏ i,v i) ∈ Nat.factoredNumbers P:=by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hdiv
  obtain ⟨i,_,hi⟩:=(hp.prime.dvd_finsetProd_iff v).mp hdiv
  have hvi:=Fintype.mem_piFinset.mp hv i
  have he:=(Nat.prime_dvd_prime_iff_eq hp (hP _ hvi)).mp hi
  exact he.symm ▸ hvi
noncomputable def ZaR (P M:Finset ℕ) (r n:ℕ) :
    Finset ((Fin r → ℕ) × ℕ):=
  ((Fintype.piFinset (fun _:Fin r => P)) ×ˢ M).filter
    (fun v => (∏ i,v.1 i)*v.2 = n)
theorem ZeI (P M:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (r:ℕ) {n U:ℕ} (hn:0 < n) (hnU:n ≤ U) :
    (ZaR P M r n).card ≤ r.factorial *
      (((ZaB P U).filter (fun d => d ∣ n)).card):=by
  let V:=Fintype.piFinset (fun _:Fin r => P)
  let S:=ZaR P M r n
  let D:=(ZaB P U).filter (fun d => d ∣ n)
  have htuple (v:Fin r → ℕ) (hv:v ∈ V):0 < ∏ i,v i:=
    prod_pos (fun i _ => (hP _ (Fintype.mem_piFinset.mp hv i)).pos)
  have hmap : ∀ v ∈ S,(∏ i,v.1 i) ∈ D:=by
    intro v hv
    obtain ⟨hvm,hprod⟩:=mem_filter.mp hv
    obtain ⟨hvP,_⟩:=mem_product.mp hvm
    have hd:(∏ i,v.1 i) ∣ n:=hprod ▸ dvd_mul_right _ _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨htuple _ hvP,(Nat.le_of_dvd hn hd).trans hnU⟩,
      ZeH P hP v.1 hvP⟩,hd⟩
  have hfiber (d:ℕ):(S.filter (fun v => (∏ i,v.1 i) = d)).card ≤ r.factorial:=by
    apply le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
      (ZdX V (fun v hv i =>
        hP _ (Fintype.mem_piFinset.mp hv i)) d)
    · intro v hv
      obtain ⟨hvS,hvd⟩:=mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hvS).1).1,hvd⟩
    · intro v hv w hw he
      obtain ⟨hvS,_⟩:=mem_filter.mp hv
      obtain ⟨hwS,_⟩:=mem_filter.mp hw
      have hvp:=(mem_filter.mp hvS).2
      have hwp:=(mem_filter.mp hwS).2
      apply Prod.ext he
      apply Nat.eq_of_mul_eq_mul_left
        (htuple v.1 (mem_product.mp (mem_filter.mp hvS).1).1)
      calc
        _ = n:=hvp
        _ = _:=by rw [he]; exact hwp.symm
  have hcount:(∑ d ∈ D,(S.filter (fun v => (∏ i,v.1 i) = d)).card) = S.card:=by
    simpa using (sum_fiberwise_of_maps_to hmap (fun _ => (1:ℕ)))
  rw [← hcount]
  calc
    _ ≤ ∑ _d ∈ D,r.factorial:=sum_le_sum (fun d _ => hfiber d)
    _ = _:=by simp [D,Nat.mul_comm]
noncomputable def ZaS (P M:Finset ℕ)
    (a b:ℕ → ℂ) (r n:ℕ):ℂ:=
  ∑ v ∈ ZaR P M r n,(∏ i,a (v.1 i))*b v.2
theorem ZeJ (P M:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (a b:ℕ → ℂ)
    (ha : ∀ p ∈ P,‖a p‖ ≤ 1) (hb : ∀ m ∈ M,‖b m‖ ≤ 1)
    (r:ℕ) {n U:ℕ} (hn:0 < n) (hnU:n ≤ U) :
    ‖ZaS P M a b r n‖ ≤ (r.factorial:ℝ) *
      (((ZaB P U).filter (fun d => d ∣ n)).card:ℝ):=by
  have ht (v:(Fin r → ℕ) × ℕ) (hv:v ∈ ZaR P M r n) :
      ‖(∏ i,a (v.1 i))*b v.2‖ ≤ 1:=by
    obtain ⟨hvm,_⟩:=mem_filter.mp hv
    obtain ⟨hvP,hvM⟩:=mem_product.mp hvm
    rw [norm_mul,norm_prod]
    have hp:(∏ i,‖a (v.1 i)‖) ≤ 1:=
      prod_le_one (fun _ _ => norm_nonneg _)
        (fun i _ => ha _ (Fintype.mem_piFinset.mp hvP i))
    exact (mul_le_mul hp (hb _ hvM) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  calc
    _ ≤ ∑ _v ∈ ZaR P M r n,(1:ℝ):=
      (norm_sum_le _ _).trans (sum_le_sum ht)
    _ = ((ZaR P M r n).card:ℝ):=by simp
    _ ≤ _:=by exact_mod_cast ZeI P M hP r hn hnU
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZeK (a:ℕ → ℝ) (n:ℕ) :
    (∑ i ∈ range (n+1),if i = 0 then 0 else a i) = ∑ i ∈ Icc 1 n,a i:=by
  rw [Nat.range_succ_eq_Icc_zero,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true,zero_add]
  have he:Ioc 0 n = Icc 1 n:=by ext i; simp only [mem_Ioc,mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [if_neg (by have:=(mem_Icc.mp hi).1; omega)]
lemma ZeL (a:ℕ → ℝ) {m n:ℕ} (hmn:m < n) :
    (∑ i ∈ Ioc m n,a i/(i:ℝ)^2) =
      (∑ i ∈ Icc 1 n,a i)/(n:ℝ)^2 -
      (∑ i ∈ Icc 1 m,a i)/(m+1:ℕ)^2 +
      ∑ i ∈ Ioc m (n - 1),(∑ j ∈ Icc 1 i,a j) *
        (1/(i:ℝ)^2 - 1/(i+1:ℕ)^2):=by
  have he:=sum_Ioc_by_parts (fun i:ℕ => (1:ℝ)/(i:ℝ)^2)
    (fun i:ℕ => if i = 0 then 0 else a i) hmn
  simp only [smul_eq_mul,ZeK] at he
  have hl:(∑ i ∈ Ioc m n,1/(i:ℝ)^2*(if i = 0 then 0 else a i)) =
      ∑ i ∈ Ioc m n,a i/(i:ℝ)^2:=by
    apply sum_congr rfl
    intro i hi
    rw [if_neg (by have:=(mem_Ioc.mp hi).1; omega)]
    ring
  rw [hl] at he
  rw [he]
  have hs:(∑ i ∈ Ioc m (n - 1),
      (1/(i+1:ℕ)^2 - 1/(i:ℝ)^2)*(∑ j ∈ Icc 1 i,a j)) =
      -(∑ i ∈ Ioc m (n - 1),(∑ j ∈ Icc 1 i,a j) *
        (1/(i:ℝ)^2 - 1/(i+1:ℕ)^2)):=by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring
theorem ZeM (a:ℕ → ℝ) (ha : ∀ i,0 ≤ a i)
    {L U:ℕ} (hL:0 < L) (hLU:L ≤ U) {C:ℝ} (hC:0 ≤ C)
    (hprefix : ∀ n ≤ U,(∑ i ∈ Icc 1 n,a i) ≤ C*n) :
    (∑ i ∈ Ioc L U,a i/(i:ℝ)^2) ≤ 2*C/L:=by
  by_cases heq:L = U
  · subst U
    simp only [Ioc_eq_empty_of_le le_rfl,sum_empty]
    positivity
  have hlt:L < U:=lt_of_le_of_ne hLU heq
  have hLR:(0:ℝ) < L:=by exact_mod_cast hL
  have hUR:(0:ℝ) < U:=by exact_mod_cast hL.trans_le hLU
  have hgap (i:ℕ) (hi:i ∈ Ioc L (U - 1)) :
      (∑ j ∈ Icc 1 i,a j)*(1/(i:ℝ)^2 - 1/(i+1:ℕ)^2) ≤
        2*C*(1/(i:ℝ) - 1/(i+1:ℕ)):=by
    have hi0:(0:ℝ) < i:=by exact_mod_cast hL.trans (mem_Ioc.mp hi).1
    have hiU:i ≤ U:=(mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)
    have hnon:0 ≤ 1/(i:ℝ)^2 - 1/(i+1:ℕ)^2:=by
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith
    calc
      _ ≤ (C*i)*(1/(i:ℝ)^2 - 1/(i+1:ℕ)^2):=
        mul_le_mul_of_nonneg_right (hprefix i hiU) hnon
      _ ≤ _:=by
        have hg:(i:ℝ)*(1/(i:ℝ)^2 - 1/(i+1:ℕ)^2) ≤
            2*(1/(i:ℝ) - 1/(i+1:ℕ)):=by
          push_cast
          field_simp
          nlinarith
        nlinarith
  have htel:(∑ i ∈ Ioc L (U - 1),(1/(i:ℝ) - 1/(i+1:ℕ))) =
      1/(L+1:ℕ) - 1/(U:ℝ):=by
    have hset:Ioc L (U - 1) = Ico (L+1) U:=by
      ext i
      simp only [mem_Ioc,mem_Ico]
      omega
    rw [hset]
    calc
      _ = -(∑ i ∈ Ico (L+1) U,(1/(i+1:ℕ) - 1/(i:ℝ))):=by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ = _:=by
        rw [sum_Ico_sub (fun i:ℕ => (1:ℝ)/i) (show L+1 ≤ U by omega)]
        ring
  rw [ZeL a hlt]
  have htop:(∑ i ∈ Icc 1 U,a i)/(U:ℝ)^2 ≤ C/U:=by
    apply (div_le_div_of_nonneg_right (hprefix U le_rfl) (sq_nonneg _)).trans_eq
    field_simp
  have hbot:0 ≤ (∑ i ∈ Icc 1 L,a i)/(L+1:ℕ)^2:=
    div_nonneg (sum_nonneg (fun i _ => ha i)) (sq_nonneg _)
  have hsum:=sum_le_sum hgap
  rw [← mul_sum,htel] at hsum
  have hn:0 ≤ C/(U:ℝ):=div_nonneg hC hUR.le
  calc
    _ ≤ C/U+2*C*(1/(L+1:ℕ) - 1/(U:ℝ)):=by linarith
    _ = 2*C/(L+1:ℕ) - C/U:=by ring
    _ ≤ 2*C/(L+1:ℕ):=sub_le_self _ hn
    _ ≤ 2*C/L:=div_le_div_of_nonneg_left (by positivity) hLR
      (by exact_mod_cast Nat.le_add_right L 1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem ZeN (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {L U:ℕ}
    (hL:0 < L) (hLU:L ≤ U) {A:ℝ}
    (hb : ∀ n ∈ Ioc L U,‖b n‖ ≤ A *
      (((ZaB P U).filter (fun d => d ∣ n)).card:ℝ)) :
    (∑ n ∈ Ioc L U,‖b n/(n:ℂ)‖ ^ 2) ≤
      (2/(L:ℝ))*A^2*(∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹)^3:=by
  let S:=ZaB P U
  let g:ℕ → ℝ:=fun n => ((S.filter (fun d => d ∣ n)).card:ℝ)^2
  let E:=∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹
  have hE:0 ≤ E:=by
    apply prod_nonneg
    intro p hp
    have h2:(2:ℝ) ≤ p:=by exact_mod_cast (hP p hp).two_le
    have hi:(1:ℝ)/p ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) h2
    exact inv_nonneg.mpr (by linarith)
  have hpref (n:ℕ) (_hn:n ≤ U):(∑ i ∈ Icc 1 n,g i) ≤ E^3*n:=by
    have hc:=ZeA S
      (fun _ hd => ZeB P U hd)
      (fun _ hd _ he hed => ZeC P U hd he hed) n
    calc
      _ ≤ (n:ℝ)*(∑ d ∈ S,1/(d:ℝ))^3:=hc
      _ ≤ (n:ℝ)*E^3:=by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
          (ZeF P hP U) 3
      _ = _:=mul_comm _ _
  have ht:=ZeM g (fun _ => sq_nonneg _) hL hLU
    (pow_nonneg hE 3) hpref
  calc
    _ ≤ ∑ n ∈ Ioc L U,A^2*(g n/(n:ℝ)^2):=by
      apply sum_le_sum
      intro n hn
      rw [norm_div,Complex.norm_natCast,div_pow]
      apply (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2) (sq_nonneg _)).trans_eq
      dsimp [g]
      ring
    _ = A^2 * ∑ n ∈ Ioc L U,g n/(n:ℝ)^2:=(mul_sum _ _ _).symm
    _ ≤ A^2*(2*E^3/L):=
      mul_le_mul_of_nonneg_left ht (sq_nonneg A)
    _ = _:=by ring
theorem ZeO (P M:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (a b:ℕ → ℂ)
    (ha : ∀ p ∈ P,‖a p‖ ≤ 1) (hb : ∀ m ∈ M,‖b m‖ ≤ 1)
    (r:ℕ) {L U:ℕ} (hL:0 < L) (hLU:L ≤ U)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zaa (Ioc L U)
      (fun n => ZaS P M a b r n/(n:ℂ))
      (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      16*Real.exp 1*((T+U)/(L:ℝ))*(r.factorial:ℝ)^2 *
        (∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹)^3:=by
  have hs:Ioc L U ⊆ Ioc 0 U:=by
    intro n hn
    exact mem_Ioc.mpr ⟨lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le,(mem_Ioc.mp hn).2⟩
  apply (ZaW (Ioc L U) (N:=U) hs
    (fun n => ZaS P M a b r n/(n:ℂ)) hT).trans
  have hmass:=ZeN P hP
    (ZaS P M a b r) hL hLU
    (fun n hn => ZeJ P M hP a b ha hb r
      (lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le) (mem_Ioc.mp hn).2)
  calc
    _ ≤ (8*Real.exp 1*(T+U)) *
        ((2/(L:ℝ))*(r.factorial:ℝ)^2 *
          (∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹)^3):=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _:=by ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma ZeP {m n:ℕ} (hm:0 < m) (hn:0 < n) (t:ℝ) :
    Complex.exp (((-Real.log (m:ℝ)*t:ℝ):ℂ)*Complex.I) *
      Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I) =
      Complex.exp (((-Real.log ((m*n:ℕ):ℝ)*t:ℝ):ℂ)*Complex.I):=by
  rw [← Complex.exp_add,Nat.cast_mul,Real.log_mul
    (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]
  congr 1
  push_cast
  ring
lemma ZeQ {r:ℕ} (v:Fin r → ℕ)
    (hv : ∀ i,0 < v i) {m:ℕ} (hm:0 < m) (a b:ℕ → ℂ) (t:ℝ) :
    (∏ i,(a (v i)/(v i:ℂ)) *
      Complex.exp (((-Real.log (v i:ℝ)*t:ℝ):ℂ)*Complex.I)) *
      ((b m/(m:ℂ)) *
        Complex.exp (((-Real.log (m:ℝ)*t:ℝ):ℂ)*Complex.I)) =
      ((∏ i,a (v i))*b m)/((∏ i,v i)*m:ℕ) *
        Complex.exp (((-Real.log (((∏ i,v i)*m:ℕ):ℝ)*t:ℝ):ℂ)*Complex.I):=by
  rw [prod_mul_distrib,prod_div_distrib,Zew v hv t]
  have hprod:0 < ∏ i,v i:=prod_pos (fun i _ => hv i)
  have he:=ZeP hprod hm t
  rw [← he]
  push_cast
  ring
theorem ZeR (P M:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hM : ∀ m ∈ M,0 < m)
    (a b:ℕ → ℂ) (r L U:ℕ)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _:Fin r => P),∀ m ∈ M,
      L < (∏ i,v i)*m ∧ (∏ i,v i)*m ≤ U) (t:ℝ) :
    (Zaa P (fun p => a p/(p:ℂ))
      (fun p => -Real.log (p:ℝ)) t)^r *
      Zaa M (fun m => b m/(m:ℂ))
        (fun m => -Real.log (m:ℝ)) t =
      Zaa (Ioc L U)
        (fun n => ZaS P M a b r n/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
  let V:=Fintype.piFinset (fun _:Fin r => P)
  let S:=V ×ˢ M
  let mult:((Fin r → ℕ) × ℕ) → ℕ:=fun v => (∏ i,v.1 i)*v.2
  let coeff:((Fin r → ℕ) × ℕ) → ℂ:=fun v => (∏ i,a (v.1 i))*b v.2
  let term:ℕ → ℂ:=fun n => (n:ℂ)⁻¹ *
    Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)
  have hmap : ∀ v ∈ S,mult v ∈ Ioc L U:=by
    intro v hv
    exact mem_Ioc.mpr (hsupport v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2)
  have hgroup:(∑ n ∈ Ioc L U,∑ v ∈ S.filter (fun v => mult v = n),
      coeff v*term (mult v)) = ∑ v ∈ S,coeff v*term (mult v):=
    sum_fiberwise_of_maps_to hmap _
  have hright:Zaa (Ioc L U)
      (fun n => ZaS P M a b r n/(n:ℂ))
      (fun n => -Real.log (n:ℝ)) t = ∑ v ∈ S,coeff v*term (mult v):=by
    rw [← hgroup]
    unfold Zaa ZaS ZaR
    apply sum_congr rfl
    intro n _
    simp only [sum_div,sum_mul]
    apply sum_congr rfl
    intro v hv
    have he:mult v = n:=(mem_filter.mp hv).2
    change coeff v/(n:ℂ)*_ = coeff v*term (mult v)
    rw [he]
    dsimp [term]
    ring
  rw [hright]
  unfold Zaa
  rw [sum_pow',sum_mul]
  simp_rw [mul_sum]
  rw [sum_product]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro m hm
  simpa only [coeff,term,mult,div_eq_mul_inv,mul_assoc] using
    ZeQ v
      (fun i => (hP _ (Fintype.mem_piFinset.mp hv i)).pos) (hM m hm) a b t
theorem ZeS (P M:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hM : ∀ m ∈ M,0 < m)
    (a b:ℕ → ℂ) (ha : ∀ p ∈ P,‖a p‖ ≤ 1) (hb : ∀ m ∈ M,‖b m‖ ≤ 1)
    (r:ℕ) {L U:ℕ} (hL:0 < L) (hLU:L ≤ U)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _:Fin r => P),∀ m ∈ M,
      L < (∏ i,v i)*m ∧ (∏ i,v i)*m ≤ U)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖(Zaa P (fun p => a p/(p:ℂ))
      (fun p => -Real.log (p:ℝ)) t)^r *
        Zaa M (fun m => b m/(m:ℂ))
          (fun m => -Real.log (m:ℝ)) t‖ ^ 2) ≤
      16*Real.exp 1*((T+U)/(L:ℝ))*(r.factorial:ℝ)^2 *
        (∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹)^3:=by
  simp_rw [ZeR P M hP hM a b r L U hsupport]
  exact ZeO P M hP a b ha hb r hL hLU hT
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zcf (P:Finset ℕ) {Y:ℕ} (hY:0 < Y)
    (hP:P ⊆ Icc Y (2*Y)) :
    (∑ p ∈ P,(1:ℝ)/p) ≤ 2:=by
  have hYR:(0:ℝ) < Y:=by exact_mod_cast hY
  have hc:P.card ≤ 2*Y:=by
    have hh:=card_le_card hP
    rw [Nat.card_Icc] at hh
    omega
  calc
    _ ≤ ∑ _p ∈ P,(1:ℝ)/Y:=by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hYR (by exact_mod_cast (mem_Icc.mp (hP hp)).1)
    _ = (P.card:ℝ)/Y:=by simp [div_eq_mul_inv]
    _ ≤ 2:=(div_le_iff₀ hYR).mpr (by exact_mod_cast hc)
lemma ZeT (P:Finset ℕ)
    (hp : ∀ p ∈ P,p.Prime) {Y:ℕ} (hY:0 < Y)
    (hP:P ⊆ Icc Y (2*Y)) :
    (∑ p ∈ P,((1:ℝ)/p)^2) ≤ 1:=by
  calc
    _ ≤ (1/2:ℝ) * ∑ p ∈ P,(1:ℝ)/p:=by
      rw [mul_sum]
      apply sum_le_sum
      intro p hmem
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hp p hmem).two_le
      have hi:(1:ℝ)/p ≤ 1/2:=
        one_div_le_one_div_of_le (by norm_num) hp2
      nlinarith [show (0:ℝ) ≤ 1/(p:ℝ) by positivity]
    _ ≤ (1/2:ℝ)*2:=
      mul_le_mul_of_nonneg_left (Zcf P hY hP) (by norm_num)
    _ = 1:=by norm_num
theorem ZeU (P:Finset ℕ)
    (hp : ∀ p ∈ P,p.Prime) {Y:ℕ} (hY:0 < Y)
    (hP:P ⊆ Icc Y (2*Y)) :
    (∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹)^3 ≤ Real.exp 9:=by
  have hprod:(∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹) ≤
      Real.exp (∑ p ∈ P,(1/(p:ℝ)+(1/(p:ℝ))^2)):=by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hmem
      have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hp p hmem).two_le
      have hi:(1:ℝ)/p ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · exact fun p hmem => ZeG (hp p hmem)
  have hn:0 ≤ ∏ p ∈ P,(1 - (1:ℝ)/p)⁻¹:=by
    apply prod_nonneg
    intro p hmem
    have hp2:(2:ℝ) ≤ p:=by exact_mod_cast (hp p hmem).two_le
    have hi:(1:ℝ)/p ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (∑ p ∈ P,(1/(p:ℝ)+(1/(p:ℝ))^2)))^3:=
      pow_le_pow_left₀ hn hprod 3
    _ = Real.exp (3 * ∑ p ∈ P,(1/(p:ℝ)+(1/(p:ℝ))^2)):=by
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _:=by
      apply Real.exp_le_exp.mpr
      rw [sum_add_distrib]
      linarith [Zcf P hY hP,
        ZeT P hp hY hP]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem ZeV (P Q:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {Y N:ℕ} (hY:0 < Y) (hN:0 < N)
    (hbin:P ⊆ Icc Y (2*Y)) (a:ℕ → ℂ) (ha : ∀ p ∈ P,‖a p‖ ≤ 1)
    (F:ℕ → ℂ) (hF:OneBounded F) {u:ℝ} (hu:1 ≤ u)
    (r:ℕ) (hpowlo:u ≤ (Y:ℝ)^r) (hpowhi:(Y:ℝ)^r ≤ u*Y)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖(Zaa P (fun p => a p/(p:ℂ))
      (fun p => -Real.log (p:ℝ)) t)^r *
        Zai Q F N u t‖ ^ 2) ≤
      16*Real.exp 10*(T/(N:ℝ)+(2:ℝ)^(r+1)*Y) *
        (r.factorial:ℝ)^2:=by
  let M:=Ioc ⌊(N:ℝ)/u⌋₊ ⌊(2*N:ℝ)/u⌋₊
  let B:ℕ → ℂ:=fun n => F n/((Zac Q n+1:ℕ):ℂ)
  let U:ℕ:=2^(r+1)*Y*N
  have hNR:(0:ℝ) < N:=by exact_mod_cast hN
  have hM (m:ℕ) (hm:m ∈ M):0 < m:=by
    have:=(mem_Ioc.mp hm).1
    omega
  have hwindow (m:ℕ) (hm:m ∈ M):(N:ℝ) < u*m ∧ u*m ≤ 2*N:=by
    change m ∈ Ioc ⌊(N:ℝ)/u⌋₊ ⌊(2*N:ℝ)/u⌋₊ at hm
    rw [← Zca N hu] at hm
    exact (mem_filter.mp hm).2
  have hsupport : ∀ v ∈ Fintype.piFinset (fun _:Fin r => P),∀ m ∈ M,
      N < (∏ i,v i)*m ∧ (∏ i,v i)*m ≤ U:=by
    intro v hv m hm
    have hlo:Y^r ≤ ∏ i,v i:=by
      calc
        _ = ∏ _i:Fin r,Y:=by simp
        _ ≤ _:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ =>
          (mem_Icc.mp (hbin (Fintype.mem_piFinset.mp hv i))).1)
    have hhi:(∏ i,v i) ≤ (2*Y)^r:=by
      calc
        _ ≤ ∏ _i:Fin r,2*Y:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ =>
          (mem_Icc.mp (hbin (Fintype.mem_piFinset.mp hv i))).2)
        _ = _:=by simp
    have hloR:u ≤ ((∏ i,v i:ℕ):ℝ):=hpowlo.trans (by exact_mod_cast hlo)
    have hhiR:((∏ i,v i:ℕ):ℝ) ≤ (2:ℝ)^r*u*Y:=by
      calc
        _ ≤ ((2:ℝ)*Y)^r:=by exact_mod_cast hhi
        _ = (2:ℝ)^r*(Y:ℝ)^r:=mul_pow _ _ _
        _ ≤ (2:ℝ)^r*(u*Y):=
          mul_le_mul_of_nonneg_left hpowhi (by positivity)
        _ = _:=by ring
    have hm0:(0:ℝ) ≤ m:=Nat.cast_nonneg m
    have hw:=hwindow m hm
    constructor
    · have hh:=hw.1.trans_le (mul_le_mul_of_nonneg_right hloR hm0)
      exact_mod_cast hh
    · have hh:((∏ i,v i:ℕ):ℝ)*m ≤
          (2:ℝ)^(r+1)*Y*N:=by
        calc
          _ ≤ ((2:ℝ)^r*u*Y)*m:=mul_le_mul_of_nonneg_right hhiR hm0
          _ = ((2:ℝ)^r*Y)*(u*m):=by ring
          _ ≤ ((2:ℝ)^r*Y)*(2*N):=
            mul_le_mul_of_nonneg_left hw.2 (by positivity)
          _ = _:=by rw [pow_succ]; ring
      exact_mod_cast hh
  have hNU:N ≤ U:=by
    have hp:1 ≤ 2^(r+1):=one_le_pow₀ (by decide:1 ≤ (2:ℕ))
    have hfactor:1 ≤ 2^(r+1)*Y:=one_le_mul_of_one_le_of_one_le hp hY
    simpa only [U,one_mul] using Nat.mul_le_mul_right N hfactor
  have hbound:=ZeS P M hP hM a B ha
    (fun m hm => Zcb Q F hF m (hM m hm))
    r hN hNU hsupport hT
  have he (t:ℝ):Zai Q F N u t =
      Zaa M (fun m => B m/(m:ℂ))
        (fun m => -Real.log (m:ℝ)) t:=Zbr Q F N hu t
  simp_rw [he]
  apply hbound.trans
  have hratio:(T+(U:ℝ))/(N:ℝ) =
      T/(N:ℝ)+(2:ℝ)^(r+1)*Y:=by
    dsimp [U]
    push_cast
    field_simp [hNR.ne']
  rw [hratio]
  calc
    _ ≤ 16*Real.exp 1*(T/(N:ℝ)+(2:ℝ)^(r+1)*Y) *
        (r.factorial:ℝ)^2*Real.exp 9:=
      mul_le_mul_of_nonneg_left (ZeU P hP hY hbin) (by positivity)
    _ = _:=by
      rw [show Real.exp 10 = Real.exp 1*Real.exp 9 by rw [← Real.exp_add]; norm_num]
      ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem ZeW (Q R:ℝ → ℂ) (hQ:Continuous Q) (hR:Continuous R)
    (r:ℕ) {T V:ℝ} (hT:0 ≤ T) (hV:0 < V)
    {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E,V ≤ ‖Q t‖) :
    (∫ t in E,‖R t‖ ^ 2) ≤
      (∫ t in -T..T,‖Q t^r*R t‖ ^ 2)/V^(2*r):=by
  have hprod:Continuous (fun t => Q t^r*R t):=(hQ.pow r).mul hR
  have hi:=ZaM hprod hT hE
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∫ t in E,V^(2*r) * ‖R t‖ ^ 2:=by
      rw [integral_const_mul]
      ring
    _ ≤ ∫ t in E,‖Q t^r*R t‖ ^ 2:=by
      apply setIntegral_mono_of_nonneg (fun _ _ => by positivity) _ hi
      intro t ht
      rw [norm_mul,norm_pow,mul_pow,← pow_mul,Nat.mul_comm r 2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hV.le (hlarge t ht) _) (sq_nonneg _)
    _ ≤ _:=ZbB hprod hT hE
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma ZeX {ι:Type*} (J:Finset ι)
    (Q R:ι → ℝ → ℂ) (hR : ∀ j ∈ J,Continuous (R j)) (A:ι → ℝ)
    {T:ℝ} (hT:0 ≤ T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T)
    (hQ : ∀ j ∈ J,∀ t ∈ E,‖Q j t‖ ≤ A j) :
    (∫ t in E,‖∑ j ∈ J,Q j t*R j t‖ ^ 2) ≤
      (J.card:ℝ) * ∑ j ∈ J,(A j)^2*(∫ t in E,‖R j t‖ ^ 2):=by
  have hi (j:ι) (hj:j ∈ J):=ZaM (hR j hj) hT hE
  calc
    _ ≤ ∫ t in E,(J.card:ℝ) * ∑ j ∈ J,(A j)^2 * ‖R j t‖ ^ 2:=by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum J (fun j hj => (hi j hj).const_mul ((A j)^2))).const_mul _)
      intro t ht
      apply (ZbS J (fun j => Q j t*R j t)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hQ j hj t ht) 2) (sq_nonneg _)
    _ = _:=by
      rw [integral_const_mul,integral_finsetSum J (fun j hj => (hi j hj).const_mul ((A j)^2))]
      simp only [integral_const_mul]
theorem ZeY (P Q:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {Y N:ℕ} (hY:0 < Y) (hN:0 < N)
    (hbin:P ⊆ Icc Y (2*Y)) (a:ℕ → ℂ) (ha : ∀ p ∈ P,‖a p‖ ≤ 1)
    (F:ℕ → ℂ) (hF:OneBounded F) {u:ℝ} (hu:1 ≤ u)
    (r:ℕ) (hpowlo:u ≤ (Y:ℝ)^r) (hpowhi:(Y:ℝ)^r ≤ u*Y)
    {T V:ℝ} (hT:0 < T) (hV:0 < V)
    {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E,V ≤ ‖Zaa P
      (fun p => a p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) :
    (∫ t in E,‖Zai Q F N u t‖ ^ 2) ≤
      (16*Real.exp 10*(T/(N:ℝ)+(2:ℝ)^(r+1)*Y) *
        (r.factorial:ℝ)^2)/V^(2*r):=by
  have hR:Continuous (Zai Q F N u):=by
    have he:Zai Q F N u =
        Zaa (Ioc ⌊(N:ℝ)/u⌋₊ ⌊(2*N:ℝ)/u⌋₊)
          (fun n => (F n/((Zac Q n+1:ℕ):ℂ))/(n:ℂ))
          (fun n => -Real.log (n:ℝ)):=
      funext (Zbr Q F N hu)
    rw [he]
    exact Zat _ _ _
  apply (ZeW _ _ (Zat _ _ _) hR
    r hT.le hV hE hlarge).trans
  exact div_le_div_of_nonneg_right
    (ZeV P Q hP hY hN hbin a ha F hF hu r hpowlo hpowhi hT)
    (pow_nonneg hV.le _)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def ZaI {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (j:ℕ):Set ℝ:=
  {t | ∀ k ∈ K j,‖Q j k t‖ ≤ A j k}
noncomputable def ZaJ {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (j:ℕ):Set ℝ:=
  ZaI K Q A j \ ⋃ i ∈ range j,ZaI K Q A i
noncomputable def ZaN {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (J:ℕ):Set ℝ:=
  (⋃ j ∈ range J,ZaI K Q A j)ᶜ
lemma Zcg {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ)
    (hQ : ∀ j k,Continuous (Q j k)) (j:ℕ) :
    MeasurableSet (ZaI K Q A j):=by
  have he:ZaI K Q A j =
      ⋂ k ∈ K j,{t | ‖Q j k t‖ ≤ A j k}:=by
    ext t
    simp [ZaI]
  rw [he]
  exact (K j).measurableSet_biInter (fun k _ =>
    (isClosed_le (hQ j k).norm continuous_const).measurableSet)
lemma Zch {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ)
    (hQ : ∀ j k,Continuous (Q j k)) (j:ℕ) :
    MeasurableSet (ZaJ K Q A j):=
  (Zcg K Q A hQ j).diff
    ((range j).measurableSet_biUnion (fun i _ =>
      Zcg K Q A hQ i))
lemma ZeZ {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) {i j:ℕ} (hij:i ≠ j) :
    Disjoint (ZaJ K Q A i) (ZaJ K Q A j):=by
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hj.2 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_range.mpr hlt,hi.1⟩⟩)
  · exact hi.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_range.mpr hgt,hj.1⟩⟩)
theorem Zfa {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (J:ℕ) (S:Set ℝ) :
    S = (S ∩ ZaN K Q A J) ∪
      ⋃ j ∈ range J,S ∩ ZaJ K Q A j:=by
  ext t
  constructor
  · intro ht
    by_cases he : ∃ j < J,t ∈ ZaI K Q A j
    · right
      let j:=Nat.find he
      have hj:=Nat.find_spec he
      apply Set.mem_iUnion.mpr
      refine ⟨j,Set.mem_iUnion.mpr ⟨mem_range.mpr hj.1,ht,hj.2,?_⟩⟩
      intro hprev
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hprev
      obtain ⟨hij,hit⟩:=Set.mem_iUnion.mp hi
      have hil:i < j:=mem_range.mp hij
      exact Nat.find_min he hil ⟨hil.trans hj.1,hit⟩
    · left
      refine ⟨ht,?_⟩
      intro hsmall
      obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hsmall
      obtain ⟨hjJ,hjt⟩:=Set.mem_iUnion.mp hj
      exact he ⟨j,mem_range.mp hjJ,hjt⟩
  · rintro (ht | ht)
    · exact ht.1
    · obtain ⟨j,hj⟩:=Set.mem_iUnion.mp ht
      obtain ⟨_,hjt⟩:=Set.mem_iUnion.mp hj
      exact hjt.1
theorem Zfb {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) {j:ℕ} (hj:0 < j)
    {t:ℝ} (ht:t ∈ ZaJ K Q A j) :
    ∃ k ∈ K (j - 1),A (j - 1) k < ‖Q (j - 1) k t‖:=by
  have hn:t ∉ ZaI K Q A (j - 1):=by
    intro hsmall
    exact ht.2 (Set.mem_iUnion.mpr ⟨j - 1,
      Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega),hsmall⟩⟩)
  simp only [ZaI,Set.mem_ofPred_eq,not_forall,not_le,exists_prop] at hn
  exact hn
theorem Zfc {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ)
    (hQ : ∀ j k,Continuous (Q j k)) (J:ℕ) {S:Set ℝ}
    (hS:MeasurableSet S) (f:ℝ → ℝ) (hf:IntegrableOn f S) :
    (∫ t in S,f t) = (∫ t in S ∩ ZaN K Q A J,f t) +
      ∑ j ∈ range J,∫ t in S ∩ ZaJ K Q A j,f t:=by
  let E:=S ∩ ZaN K Q A J
  let B:=fun j => S ∩ ZaJ K Q A j
  have hBsub (j:ℕ):B j ⊆ S:=Set.inter_subset_left
  have hBmeas (j:ℕ):MeasurableSet (B j):=
    hS.inter (Zch K Q A hQ j)
  have hBdis:Set.Pairwise (↑(range J)) (fun i j => Disjoint (B i) (B j)):=by
    intro i _ j _ hij
    exact (ZeZ K Q A hij).mono
      Set.inter_subset_right Set.inter_subset_right
  have hsum:=integral_biUnion_finset (range J) (fun j _ => hBmeas j) hBdis
    (fun j _ => hf.mono_set (hBsub j))
  have hdis:Disjoint E (⋃ j ∈ range J,B j):=by
    apply Set.disjoint_left.mpr
    intro t ht hU
    obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hU
    obtain ⟨hjJ,hjt⟩:=Set.mem_iUnion.mp hj
    exact ht.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hjJ,hjt.2.1⟩⟩)
  have hUsub:(⋃ j ∈ range J,B j) ⊆ S:=by
    intro t ht
    obtain ⟨j,hj⟩:=Set.mem_iUnion.mp ht
    obtain ⟨_,hjt⟩:=Set.mem_iUnion.mp hj
    exact hjt.1
  conv_lhs => rw [Zfa K Q A J S]
  rw [setIntegral_union hdis ((range J).measurableSet_biUnion (fun j _ => hBmeas j))
    (hf.mono_set Set.inter_subset_left) (hf.mono_set hUsub),hsum]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma Zfd {ι:Type*} (I:Finset ι)
    (E:ι → Set ℝ) (hE : ∀ i ∈ I,MeasurableSet (E i)) {S:Set ℝ}
    (hS:MeasurableSet S) (f:ℝ → ℝ) (hf:IntegrableOn f S)
    (hf0 : ∀ t ∈ S,0 ≤ f t) (hcover : ∀ t ∈ S,∃ i ∈ I,t ∈ E i) :
    (∫ t in S,f t) ≤ ∑ i ∈ I,∫ t in S ∩ E i,f t:=by
  have hi (i:ι) (hmem:i ∈ I):IntegrableOn ((E i).indicator f) S:=
    hf.indicator (hE i hmem)
  calc
    _ ≤ ∫ t in S,∑ i ∈ I,(E i).indicator f t:=by
      apply setIntegral_mono_on hf (integrable_finsetSum I hi) hS
      intro t ht
      obtain ⟨i,hiI,hit⟩:=hcover t ht
      calc
        f t = (E i).indicator f t:=(Set.indicator_of_mem hit f).symm
        _ ≤ ∑ i ∈ I,(E i).indicator f t:=by
          apply single_le_sum _ hiI
          intro k _
          by_cases hk:t ∈ E k
          · rw [Set.indicator_of_mem hk f]
            exact hf0 t ht
          · rw [Set.indicator_of_notMem hk f]
    _ = ∑ i ∈ I,∫ t in S,(E i).indicator f t:=integral_finsetSum I hi
    _ = _:=by
      apply sum_congr rfl
      intro i hiI
      exact setIntegral_indicator (hE i hiI)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def Zad (Y u:ℝ):ℕ:=
  ⌈Real.log u/Real.log Y⌉₊
lemma Zbs {Y:ℝ} (hY:0 < Y) (r:ℕ) :
    Y^r = Real.exp ((r:ℝ)*Real.log Y):=by
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hY]
  congr 1
  ring
theorem Zbt {Y u:ℝ} (hY:1 < Y) (hu:1 ≤ u) :
    u ≤ Y^Zad Y u ∧
      Y^Zad Y u ≤ u*Y ∧
      (Zad Y u:ℝ) < Real.log u/Real.log Y+1:=by
  have hY0:0 < Y:=by linarith
  have hu0:0 < u:=by linarith
  have hlogY:0 < Real.log Y:=Real.log_pos hY
  have hquot:0 ≤ Real.log u/Real.log Y:=
    div_nonneg (Real.log_nonneg hu) hlogY.le
  have hlo:Real.log u/Real.log Y ≤ (Zad Y u:ℝ):=
    Nat.le_ceil _
  have hhi:(Zad Y u:ℝ) < Real.log u/Real.log Y+1:=
    Nat.ceil_lt_add_one hquot
  refine ⟨?_,?_,hhi⟩
  · calc
      u = Real.exp (Real.log u):=(Real.exp_log hu0).symm
      _ ≤ Real.exp ((Zad Y u:ℝ)*Real.log Y):=
        Real.exp_le_exp.mpr ((div_le_iff₀ hlogY).mp hlo)
      _ = _:=(Zbs hY0 _).symm
  · have hh:(Zad Y u:ℝ)*Real.log Y <
        Real.log u+Real.log Y:=by
      have hh:=(mul_lt_mul_of_pos_right hhi hlogY)
      rw [add_mul,div_mul_cancel₀ _ hlogY.ne',one_mul] at hh
      exact hh
    calc
      _ = Real.exp ((Zad Y u:ℝ)*Real.log Y):=
        Zbs hY0 _
      _ ≤ Real.exp (Real.log u+Real.log Y):=Real.exp_le_exp.mpr hh.le
      _ = u*Y:=by rw [Real.exp_add,Real.exp_log hu0,Real.exp_log hY0]
theorem Zfe (P Q:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {Y N:ℕ} (hY:1 < Y) (hN:0 < N)
    (hbin:P ⊆ Icc Y (2*Y)) (a:ℕ → ℂ) (ha : ∀ p ∈ P,‖a p‖ ≤ 1)
    (F:ℕ → ℂ) (hF:OneBounded F) {u:ℝ} (hu:1 ≤ u)
    {T V:ℝ} (hT:0 < T) (hV:0 < V)
    {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E,V ≤ ‖Zaa P
      (fun p => a p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) :
    (∫ t in E,‖Zai Q F N u t‖ ^ 2) ≤
      (16*Real.exp 10 *
        (T/(N:ℝ)+(2:ℝ)^(Zad Y u+1)*Y) *
          ((Zad Y u).factorial:ℝ)^2) /
        V^(2*Zad Y u):=by
  obtain ⟨hlo,hhi,_⟩:=Zbt
    (show (1:ℝ) < Y by exact_mod_cast hY) hu
  exact ZeY P Q hP (by omega) hN hbin a ha F hF hu _
    hlo hhi hT hV hE hlarge
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma Zff (P:Finset ℕ) {Y:ℝ}
    (hbin : ∀ p ∈ P,Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y) :
    P ⊆ Icc ⌈Y⌉₊ (2 * ⌈Y⌉₊):=by
  intro p hp
  refine mem_Icc.mpr ⟨Nat.ceil_le.mpr (hbin p hp).1,?_⟩
  have hh:(p:ℝ) ≤ 2*(⌈Y⌉₊ : ℝ):=
    (hbin p hp).2.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil Y) (by norm_num))
  exact_mod_cast hh
lemma Zbu {Y:ℝ} (hY:1 < Y) :
    1 < ⌈Y⌉₊ ∧ Y ≤ (⌈Y⌉₊ : ℝ) ∧ (⌈Y⌉₊ : ℝ) ≤ 2*Y ∧
      Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log Y+Real.log 2:=by
  have hY0:0 < Y:=by linarith
  have hlo:Y ≤ (⌈Y⌉₊ : ℝ):=Nat.le_ceil Y
  have hhi:(⌈Y⌉₊ : ℝ) ≤ 2*Y:=by
    have hh:=Nat.ceil_lt_add_one hY0.le
    linarith
  refine ⟨Nat.lt_ceil.mpr (by simpa using hY),hlo,hhi,?_⟩
  calc
    _ ≤ Real.log (2*Y):=Real.log_le_log (hY0.trans_le hlo) hhi
    _ = _:=by rw [Real.log_mul (by norm_num:(2:ℝ) ≠ 0) hY0.ne']; ring
theorem Zfg (P Q:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {Y:ℝ} (hY:1 < Y)
    (hbin : ∀ p ∈ P,Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y)
    {N:ℕ} (hN:0 < N) (a:ℕ → ℂ) (ha : ∀ p ∈ P,‖a p‖ ≤ 1)
    (F:ℕ → ℂ) (hF:OneBounded F) {u:ℝ} (hu:1 ≤ u)
    {T V:ℝ} (hT:0 < T) (hV:0 < V)
    {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E,V ≤ ‖Zaa P
      (fun p => a p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖) :
    (∫ t in E,‖Zai Q F N u t‖ ^ 2) ≤
      (16*Real.exp 10 *
        (T/(N:ℝ)+(2:ℝ)^(Zad ⌈Y⌉₊ u+1) * ⌈Y⌉₊) *
          ((Zad ⌈Y⌉₊ u).factorial:ℝ)^2) /
        V^(2*Zad ⌈Y⌉₊ u):=by
  exact Zfe P Q hP
    (Zbu hY).1 hN
    (Zff P hbin) a ha F hF hu hT hV hE hlarge
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem Zfh {κ β:Type*}
    (K:Finset κ) (Q:κ → ℝ → ℂ) (A lower:κ → ℝ)
    (P:Finset ℕ) (F:ℕ → ℂ) (hF:OneBounded F)
    {N:ℕ} (hN:0 < N) (hlower : ∀ k ∈ K,1 ≤ lower k)
    (B:Finset β) (Pprev:β → Finset ℕ) (Y:β → ℝ)
    (hY : ∀ b ∈ B,1 < Y b)
    (hPprev : ∀ b ∈ B,∀ p ∈ Pprev b,p.Prime)
    (hprevbin : ∀ b ∈ B,∀ p ∈ Pprev b,Y b ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y b)
    (a:β → ℕ → ℂ) (ha : ∀ b ∈ B,∀ p ∈ Pprev b,‖a b p‖ ≤ 1)
    (V:β → ℝ) (hV : ∀ b ∈ B,0 < V b)
    {T:ℝ} (hT:0 < T) {S:Set ℝ} (hS:MeasurableSet S)
    (hST:S ⊆ Set.Ioc (-T) T) (hQ : ∀ k ∈ K,Continuous (Q k))
    (hsmall : ∀ k ∈ K,∀ t ∈ S,‖Q k t‖ ≤ A k)
    (hcover : ∀ t ∈ S,∃ b ∈ B,V b ≤
      ‖Zaa (Pprev b) (fun p => a b p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) :
    (∫ t in S,‖∑ k ∈ K,Q k t*Zai P F N (lower k) t‖ ^ 2) ≤
      ∑ b ∈ B,(K.card:ℝ) * ∑ k ∈ K,(A k)^2 *
        ((16*Real.exp 10 *
          (T/(N:ℝ)+(2:ℝ)^(Zad ⌈Y b⌉₊ (lower k)+1) * ⌈Y b⌉₊) *
            ((Zad ⌈Y b⌉₊ (lower k)).factorial:ℝ)^2) /
          (V b)^(2*Zad ⌈Y b⌉₊ (lower k))):=by
  let R:κ → ℝ → ℂ:=fun k => Zai P F N (lower k)
  let G:ℝ → ℂ:=fun t => ∑ k ∈ K,Q k t*R k t
  let E:β → Set ℝ:=fun b => {t | V b ≤
    ‖Zaa (Pprev b) (fun p => a b p/(p:ℂ))
      (fun p => -Real.log (p:ℝ)) t‖}
  have hR (k:κ) (hk:k ∈ K):Continuous (R k):=by
    have he:R k = Zaa
        (Ioc ⌊(N:ℝ)/lower k⌋₊ ⌊(2*N:ℝ)/lower k⌋₊)
        (fun n => (F n/((Zac P n+1:ℕ):ℂ))/(n:ℂ))
        (fun n => -Real.log (n:ℝ)):=
      funext (Zbr P F N (hlower k hk))
    rw [he]
    exact Zat _ _ _
  have hG:Continuous G:=continuous_finsetSum K (fun k hk => (hQ k hk).mul (hR k hk))
  have hE (b:β):MeasurableSet (E b):=
    (isClosed_le continuous_const
      (Zat _ _ _).norm).measurableSet
  have hiG:IntegrableOn (fun t => ‖G t‖ ^ 2) S:=
    ZaM hG hT.le hST
  change (∫ t in S,‖G t‖ ^ 2) ≤ _
  apply (Zfd B E (fun b _ => hE b) hS
    (fun t => ‖G t‖ ^ 2) hiG (fun _ _ => sq_nonneg _) hcover).trans
  apply sum_le_sum
  intro b hb
  change (∫ t in S ∩ E b,‖∑ k ∈ K,Q k t*R k t‖ ^ 2) ≤ _
  have hsub:S ∩ E b ⊆ Set.Ioc (-T) T:=Set.inter_subset_left.trans hST
  apply (ZeX K Q R hR A hT.le hsub
    (fun k hk t ht => hsmall k hk t ht.1)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Zfg (Pprev b) P (hPprev b hb) (hY b hb)
    (hprevbin b hb) hN (a b) (ha b hb) F hF (hlower k hk) hT (hV b hb)
    hsub (fun t ht => ht.2)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem Zfi {ι κ β:Type*} [DecidableEq κ]
    (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    (K:Finset κ) (bin:ℕ → κ) (hbin : ∀ p ∈ P j,bin p ∈ K)
    (lower:κ → ℝ) {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ ≤ 2)
    (hL : ∀ p ∈ P j,lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (hlow : ∀ k ∈ K,1 ≤ lower k)
    (F:ℕ → ℂ)
    (hF:Multiplicative F)
    (hFb:OneBounded F)
    (B:Finset β) (Pprev:β → Finset ℕ) (Y:β → ℝ)
    (hY : ∀ b ∈ B,1 < Y b)
    (hprev : ∀ b ∈ B,∀ p ∈ Pprev b,p.Prime)
    (hprevbin : ∀ b ∈ B,∀ p ∈ Pprev b,Y b ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Y b)
    (V:β → ℝ) (hV : ∀ b ∈ B,0 < V b)
    {T:ℝ} (hT:0 < T) {E:Set ℝ} (hE:MeasurableSet E)
    (hET:E ⊆ Set.Ioc (-T) T) (A:κ → ℝ)
    (hsmall : ∀ k ∈ K,∀ t ∈ E,
      ‖Zaa ((P j).filter (fun p => bin p = k))
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t‖ ≤ A k)
    (hcover : ∀ t ∈ E,∃ b ∈ B,V b ≤
      ‖Zaa (Pprev b) (fun p => F p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) :
    (∫ t in E,‖Zal (Zah J P F) N t‖ ^ 2) ≤
      2816*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P j,1/(p:ℝ)^2) +
          (∑ p ∈ P j,1/(p:ℝ)^2)^2+(δ - 1)) +
      2 * ∑ b ∈ B,(K.card:ℝ) * ∑ k ∈ K,(A k)^2 *
        ((16*Real.exp 10 *
          (T/(N:ℝ)+(2:ℝ)^(Zad ⌈Y b⌉₊ (lower k)+1) * ⌈Y b⌉₊) *
            ((Zad ⌈Y b⌉₊ (lower k)).factorial:ℝ)^2) /
          (V b)^(2*Zad ⌈Y b⌉₊ (lower k))):=by
  let C:=Zah (J.erase j) P F
  let Q:κ → ℝ → ℂ:=fun k =>
    Zaa ((P j).filter (fun p => bin p = k))
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ))
  let G:ℝ → ℂ:=fun t => ∑ k ∈ K,Q k t*Zai (P j) C N (lower k) t
  let D:=Zal (Zah J P F) N
  have hG:Continuous G:=continuous_finsetSum K (fun k _ =>
    (Zat _ _ _).mul
      (ZbC (P j) C N (lower k)))
  have hc:=Zfh K Q A lower (P j) C
    (Zbc _ _ _ hFb) hN hlow B Pprev Y hY hprev hprevbin
    (fun _ => F) (fun b hb p hp => hFb p (hprev b hb p hp).pos) V hV hT hE hET
    (fun _ _ => Zat _ _ _) hsmall hcover
  change (∫ t in E,‖G t‖ ^ 2) ≤ _ at hc
  have herr:=ZbU J P hP hdis hj
    (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  simp_rw [ZbT K (P j) bin hbin lower N F
    (Zah (J.erase j) P F)] at herr
  change (∫ t in -T..T,‖D t - G t‖ ^ 2) ≤ _ at herr
  apply (Zbf D G
    (Zat _ _ _) hG hT.le hET).trans
  have hh:=add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num:(0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc (by norm_num:(0:ℝ) ≤ 2))
  exact hh.trans_eq (by ring)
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
  Zaa ((D.primes j).filter (fun p => D.bin j p = k))
    (fun p => f p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t
structure Valid (D:MellinPrimeBands) (J N:ℕ):Prop where
  prime : ∀ j ∈ range J,∀ p ∈ D.primes j,p.Prime
  disjoint:Set.PairwiseDisjoint (range J:Set ℕ) D.primes
  bin_mem : ∀ j ∈ range J,∀ p ∈ D.primes j,D.bin j p ∈ D.bins j
  resolution_one : ∀ j ∈ range J,1 ≤ D.resolution j
  resolution_two : ∀ j ∈ range J,D.resolution j ≤ 2
  prime_bounds : ∀ j ∈ range J,∀ p ∈ D.primes j,
    D.lower j (D.bin j p) ≤ p ∧ (p:ℝ) ≤ D.resolution j*D.lower j (D.bin j p)
  lower_two : ∀ j ∈ range J,∀ k ∈ D.bins j,2 ≤ D.lower j k
  upper : ∀ j ∈ range J,∀ k ∈ D.bins j,2 ≤ (N:ℝ)/D.lower j k
  threshold_pos : ∀ j ∈ range J,∀ k ∈ D.bins j,0 < D.threshold j k
noncomputable def ZaZ (D:MellinPrimeBands) (j N:ℕ) (T:ℝ):ℝ:=
  2816*Real.exp 1*(T/N+1) *
    ((∑ p ∈ D.primes j,1/(p:ℝ)^2) +
      (∑ p ∈ D.primes j,1/(p:ℝ)^2)^2+(D.resolution j - 1))
noncomputable def initialCost (D:MellinPrimeBands) (N:ℕ) (T:ℝ):ℝ:=
  64*Real.exp 1*((D.bins 0).card:ℝ) *
    ∑ k ∈ D.bins 0,(D.threshold 0 k)^2*(T*D.lower 0 k/N+1)
noncomputable def laterCost (D:MellinPrimeBands) (j N:ℕ) (T:ℝ):ℝ:=
  2 * ∑ b ∈ D.bins (j-1),((D.bins j).card:ℝ) *
    ∑ k ∈ D.bins j,(D.threshold j k)^2 *
      ((16*Real.exp 10 *
        (T/N+(2:ℝ)^(Zad ⌈D.lower (j-1) b⌉₊ (D.lower j k)+1) *
          ⌈D.lower (j-1) b⌉₊) *
        ((Zad ⌈D.lower (j-1) b⌉₊ (D.lower j k)).factorial:ℝ)^2) /
        (D.threshold (j-1) b)^(2*Zad ⌈D.lower (j-1) b⌉₊ (D.lower j k)))
lemma Zfj (f:ℕ → ℂ) (N:ℕ) (t:ℝ) :
    Zag (Ioc N (2*N)) f t = Zal f N t:=rfl
lemma Zci (D:MellinPrimeBands) (f:ℕ → ℂ) (j k:ℕ) :
    Continuous (D.polynomial f j k):=Zat _ _ _
theorem Zfk (D:MellinPrimeBands) {J N:ℕ}
    (hD:D.Valid J N) (hJ:0 < J) (hN:0 < N)
    (f:ℕ → ℂ) (hf:Multiplicative f) (hb:OneBounded f)
    {T:ℝ} (hT:0 < T) {S:Set ℝ} (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S ∩ ZaJ D.bins (D.polynomial f) D.threshold 0,
      ‖Zal (Zah (range J) D.primes f) N t‖^2) ≤
      D.ZaZ 0 N T+D.initialCost N T:=by
  have hj:0 ∈ range J:=mem_range.mpr hJ
  apply Zev (range J) D.primes hD.prime hD.disjoint hj
    (D.bins 0) (D.bin 0) (hD.bin_mem 0 hj) (D.lower 0) hN
    (hD.resolution_one 0 hj) (hD.resolution_two 0 hj) (hD.prime_bounds 0 hj)
    (fun k hk => le_trans (by norm_num) (hD.lower_two 0 hj k hk))
    (hD.upper 0 hj) f hf hb hT _ (Set.inter_subset_left.trans hS)
  intro k hk t ht
  exact ht.2.1 k hk
theorem Zfl (D:MellinPrimeBands) {J N j:ℕ}
    (hD:D.Valid J N) (hj:j ∈ range J) (hj0:0 < j) (hN:0 < N)
    (f:ℕ → ℂ) (hf:Multiplicative f) (hb:OneBounded f)
    {T:ℝ} (hT:0 < T) {S:Set ℝ} (hSm:MeasurableSet S)
    (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S ∩ ZaJ D.bins (D.polynomial f) D.threshold j,
      ‖Zal (Zah (range J) D.primes f) N t‖^2) ≤
      D.ZaZ j N T+D.laterCost j N T:=by
  have hp:j-1 ∈ range J:=mem_range.mpr (by have:=mem_range.mp hj; omega)
  apply Zfi (range J) D.primes hD.prime hD.disjoint hj
    (D.bins j) (D.bin j) (hD.bin_mem j hj) (D.lower j) hN
    (hD.resolution_one j hj) (hD.resolution_two j hj) (hD.prime_bounds j hj)
    (fun k hk => le_trans (by norm_num) (hD.lower_two j hj k hk)) f hf hb
    (D.bins (j-1)) (fun b => (D.primes (j-1)).filter (fun p => D.bin (j-1) p = b))
    (D.lower (j-1)) (fun b hb => lt_of_lt_of_le (by norm_num) (hD.lower_two _ hp b hb))
    (fun b _ p hpb => hD.prime _ hp p (mem_filter.mp hpb).1) ?_
    (D.threshold (j-1)) (hD.threshold_pos _ hp) hT
    (hSm.inter (Zch _ _ _ (D.Zci f) j))
    (Set.inter_subset_left.trans hS) (D.threshold j) ?_ ?_
  · intro b _ p hpb
    obtain ⟨hmem,heq⟩:=mem_filter.mp hpb
    have hbounds:=hD.prime_bounds (j-1) hp p hmem
    rw [heq] at hbounds
    exact ⟨hbounds.1,hbounds.2.trans (mul_le_mul_of_nonneg_right
      (hD.resolution_two _ hp) (by have:=hD.lower_two _ hp b (heq ▸ hD.bin_mem _ hp p hmem); linarith))⟩
  · intro k hk t ht
    exact ht.2.1 k hk
  · intro t ht
    obtain ⟨b,hb,hlarge⟩:=Zfb D.bins (D.polynomial f)
      D.threshold hj0 ht.2
    exact ⟨b,hb,hlarge.le⟩
theorem Zfm (D:MellinPrimeBands) {J N:ℕ}
    (hD:D.Valid J N) (hN:0 < N)
    (f:ℕ → ℂ) (hf:Multiplicative f) (hb:OneBounded f)
    {T:ℝ} (hT:0 < T) {S:Set ℝ} (hSm:MeasurableSet S)
    (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S,‖Zag (Ioc N (2*N))
      (Zah (range J) D.primes f) t‖^2) ≤
    (∫ t in S ∩ ZaN D.bins (D.polynomial f) D.threshold J,
      ‖Zag (Ioc N (2*N))
        (Zah (range J) D.primes f) t‖^2) +
    ∑ j ∈ range J,(D.ZaZ j N T +
      if j = 0 then D.initialCost N T else D.laterCost j N T):=by
  simp_rw [Zfj]
  rw [Zfc D.bins (D.polynomial f) D.threshold
    (D.Zci f) J hSm
    (fun t => ‖Zal (Zah (range J) D.primes f) N t‖^2)
    (ZaM (Zat _ _ _) hT.le hS)]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  split_ifs with hj0
  · subst j
    exact D.Zfk hD (mem_range.mp hj) hN f hf hb hT hS
  · exact D.Zfl hD hj (Nat.pos_of_ne_zero hj0) hN f hf hb hT hSm hS
end MellinPrimeBands
end JointDickman
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def avoidsEvents {ι α:Type*} (P:Finset ι) (E:ι → α → Prop) (x:α):Prop:=
  ∀ i ∈ P,¬E i x
def Zaq {ι α:Type*} (E:ι → α → Prop) (S:Finset ι) (x:α):Prop:=
  ∀ i ∈ S,E i x
noncomputable def ZaO {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (j:ℕ) (x:α):ℝ:=
  ∑ S ∈ P.powersetCard j,if Zaq E S x then 1 else 0
noncomputable def ZaC {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α):ℝ:=
  ∑ j ∈ range (r+1),(-1:ℝ)^j*ZaO P E j x
lemma Zfn {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (j:ℕ) (x:α) :
    ZaO P E j x = ((P.filter (fun i => E i x)).card.choose j:ℝ):=by
  have hfilter:(P.powersetCard j).filter (fun S => Zaq E S x) =
      (P.filter (fun i => E i x)).powersetCard j:=by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powersetCard]
    simp only [Zaq]
    constructor
    · rintro ⟨⟨hS,hcard⟩,hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi,hE i hi⟩,hcard⟩
    · rintro ⟨hS,hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1,hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold ZaO
  rw [← sum_filter,hfilter]
  simp
lemma Zcj {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaC P E r x =
      ∑ j ∈ range (r+1),(-1:ℝ)^j *
        ((P.filter (fun i => E i x)).card.choose j:ℝ):=by
  simp only [ZaC,Zfn]
lemma Zck {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (x:α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0:=by
  simp only [avoidsEvents,card_eq_zero,filter_eq_empty_iff]
lemma Zcl (n r:ℕ) :
    (∑ j ∈ range (r+1),(-1:ℝ)^j*((n+1).choose j:ℝ)) =
      (-1:ℝ)^r*(n.choose r:ℝ):=by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=r))
lemma Zcm (r:ℕ) :
    (∑ j ∈ range (r+1),(-1:ℝ)^j*(Nat.choose 0 j:ℝ)) = 1:=by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))
lemma Zfo (k r:ℕ) :
    (if k = 0 then (1:ℝ) else 0) ≤
      ∑ j ∈ range (2*r+1),(-1:ℝ)^j*(k.choose j:ℝ):=by
  cases k with
  | zero => simp only [ite_true]; rw [Zcm]
  | succ k =>
      rw [Zcl k (2*r)]
      have he:(-1:ℝ)^(2*r) = 1:=by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero,ite_false,he,one_mul]
      positivity
lemma Zfp (k r:ℕ) :
    (∑ j ∈ range ((2*r+1)+1),(-1:ℝ)^j*(k.choose j:ℝ)) ≤
      if k = 0 then (1:ℝ) else 0:=by
  cases k with
  | zero => simp only [ite_true]; rw [Zcm]
  | succ k =>
      rw [Zcl k (2*r+1)]
      have he:(-1:ℝ)^(2*r+1) = -1:=by
        rw [pow_succ,pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero,ite_false,he,neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
theorem Zfq {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    (if avoidsEvents P E x then (1:ℝ) else 0) ≤ ZaC P E (2*r) x:=by
  rw [Zcj,Zck]
  simpa using Zfo (P.filter (fun i => E i x)).card r
theorem Zfr {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaC P E (2*r+1) x ≤
      if avoidsEvents P E x then (1:ℝ) else 0:=by
  rw [Zcj,Zck]
  simpa using Zfp (P.filter (fun i => E i x)).card r
lemma Zfs {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaC P E (2*r+1) x =
      ZaC P E (2*r) x - ZaO P E (2*r+1) x:=by
  unfold ZaC
  rw [sum_range_succ]
  have he:(-1:ℝ)^(2*r+1) = -1:=by
    rw [pow_succ,pow_mul]
    norm_num
  rw [he]
  ring
theorem Zft {ι α:Type*}
    (P:Finset ι) (E:ι → α → Prop) (r:ℕ) (x:α) :
    ZaC P E (2*r) x ≤
      (if avoidsEvents P E x then (1:ℝ) else 0) +
        ZaO P E (2*r+1) x:=by
  have hh:=Zfr P E r x
  rw [Zfs] at hh
  linarith
noncomputable def ZaP {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (j:ℕ):ℝ:=
  ∑ S ∈ P.powersetCard j,μ.probability (Zaq E S)
noncomputable def Zaz {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ):ℝ:=
  ∑ j ∈ range (r+1),(-1:ℝ)^j*ZaP μ P E j
lemma Zcn {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (j:ℕ) :
    μ.average (ZaO P E j) = ZaP μ P E j:=by
  unfold ZaO ZaP FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
lemma Zco {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ) :
    μ.average (ZaC P E r) = Zaz μ P E r:=by
  unfold ZaC Zaz FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1:ℝ)^j*μ.average (ZaO P E j):=by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _:=by rw [Zcn]
theorem Zfu {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ) :
    μ.probability (avoidsEvents P E) ≤ Zaz μ P E (2*r):=by
  rw [← Zco]
  exact μ.average_mono (Zfq P E r)
theorem Zfv {ι α:Type*} [Fintype α]
    (μ:FiniteLaw α) (P:Finset ι) (E:ι → α → Prop) (r:ℕ) :
    Zaz μ P E (2*r) ≤ μ.probability (avoidsEvents P E) +
      ZaP μ P E (2*r+1):=by
  rw [← Zco,← Zcn]
  have hh:=μ.average_mono (Zft P E r)
  simpa only [FiniteLaw.probability,FiniteLaw.average,mul_add,sum_add_distrib] using hh
noncomputable def ZaT {ι:Type*}
    (P:Finset ι) (err:Finset ι → ℝ) (r:ℕ):ℝ:=
  ∑ j ∈ range (r+1),∑ S ∈ P.powersetCard j,err S
lemma Zfw {ι α β:Type*} [Fintype α] [Fintype β]
    (μ:FiniteLaw α) (ν:FiniteLaw β) (P:Finset ι)
    (E:ι → α → Prop) (F:ι → β → Prop) (r:ℕ) (err:Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset,S.card ≤ r →
      |μ.probability (Zaq E S) -
        ν.probability (Zaq F S)| ≤ err S) :
    Zaz μ P E r ≤ Zaz ν P F r +
      ZaT P err r:=by
  have heq:Zaz μ P E r - Zaz ν P F r =
      ∑ j ∈ range (r+1),∑ S ∈ P.powersetCard j,
        (-1:ℝ)^j*(μ.probability (Zaq E S) -
          ν.probability (Zaq F S)):=by
    simp only [Zaz,ZaP,mul_sum,
      mul_sub,sum_sub_distrib]
  have hb:Zaz μ P E r - Zaz ν P F r ≤
      ZaT P err r:=by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP,hcard⟩:=mem_powersetCard.mp hS
    calc
      _ ≤ |(-1:ℝ)^j*(μ.probability (Zaq E S) -
          ν.probability (Zaq F S))|:=le_abs_self _
      _ = |μ.probability (Zaq E S) -
          ν.probability (Zaq F S)|:=by
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      _ ≤ err S:=herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith
theorem Zfx {ι α β:Type*} [Fintype α] [Fintype β]
    (μ:FiniteLaw α) (ν:FiniteLaw β) (P:Finset ι)
    (E:ι → α → Prop) (F:ι → β → Prop) (r:ℕ) (err:Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset,S.card ≤ 2*r →
      |μ.probability (Zaq E S) -
        ν.probability (Zaq F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      ZaP ν P F (2*r+1)+ZaT P err (2*r):=by
  have h₁:=Zfu μ P E r
  have h₂:=Zfw μ ν P E F (2*r) err herr
  have h₃:=Zfv ν P F r
  linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
namespace FiniteLaw
noncomputable def ZaA {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i)) :
    FiniteLaw (∀ i,A i) where
  weight x:=∏ i,(μ i).weight (x i)
  nonneg x:=prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total:=by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total,prod_const_one]
lemma Zfy {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (f : ∀ i,A i → ℝ) :
    (ZaA μ).average (fun x => ∏ i,f i (x i)) =
      ∏ i,(μ i).average (f i):=by
  simp only [average,ZaA,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x*f i x)).symm
lemma ZbD {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) :
    (ZaA μ).probability (fun x => ∀ i,E i (x i)) =
      ∏ i,(μ i).probability (E i):=by
  unfold probability
  calc
    _ = (ZaA μ).average
        (fun x => ∏ i,if E i (x i) then (1:ℝ) else 0):=by
      congr 1
      funext x
      by_cases hx : ∀ i,E i (x i) <;> simp [Fintype.prod_boole,hx]
    _ = _:=Zfy μ
      (fun i x => if E i x then (1:ℝ) else 0)
lemma Zfz {α:Type*} [Fintype α] (μ:FiniteLaw α) (E:α → Prop) :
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
lemma Zcp {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) (S:Finset ι) :
    (ZaA μ).probability (Zaq (fun i x => E i (x i)) S) =
      ∏ i ∈ S,(μ i).probability (E i):=by
  have he:Zaq (fun i (x : ∀ i,A i) => E i (x i)) S =
      (fun (x : ∀ i,A i) => ∀ i,i ∈ S → E i (x i)):=rfl
  rw [he,ZbD μ (fun i a => i ∈ S → E i a)]
  have hi (i:ι):(μ i).probability (fun x => i ∈ S → E i x) =
      if i ∈ S then (μ i).probability (E i) else 1:=by
    by_cases h:i ∈ S
    · simp [h]
    · simp [probability,h,average,FiniteLaw.total]
  simp only [hi]
  simp
lemma ZfA {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) :
    (ZaA μ).probability (avoidsEvents univ (fun i x => E i (x i))) =
      ∏ i,(1 - (μ i).probability (E i)):=by
  have he:avoidsEvents univ (fun i (x : ∀ i,A i) => E i (x i)) =
      (fun (x : ∀ i,A i) => ∀ i,¬E i (x i)):=by funext x; simp [avoidsEvents]
  rw [he,ZbD μ (fun i a => ¬E i a)]
  simp only [Zfz]
end FiniteLaw
noncomputable def Zax {ι:Type*} (P:Finset ι) (a:ι → ℝ) (j:ℕ):ℝ:=
  ∑ S ∈ P.powersetCard j,∏ i ∈ S,a i
lemma ZfB {ι:Type*} [Fintype ι] [DecidableEq ι]
    {A:ι → Type*} [∀ i,Fintype (A i)] (μ : ∀ i,FiniteLaw (A i))
    (E : ∀ i,A i → Prop) (P:Finset ι) (j:ℕ) :
    ZaP (FiniteLaw.ZaA μ) P
      (fun i x => E i (x i)) j = Zax P
        (fun i => (μ i).probability (E i)) j:=by
  simp only [ZaP,Zax,
    FiniteLaw.Zcp]
theorem ZfC {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (ha : ∀ i ∈ P,0 ≤ a i) (j:ℕ) (t:ℝ) (ht:0 < t) :
    Zax P a j ≤ Real.exp (t * ∑ i ∈ P,a i)/t^j:=by
  have hm:t^j*Zax P a j =
      ∑ S ∈ P.powersetCard j,∏ i ∈ S,t*a i:=by
    unfold Zax
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hS).2]
  have hsub:P.powersetCard j ⊆ P.powerset:=by
    intro S hS
    exact mem_powerset.mpr (mem_powersetCard.mp hS).1
  have hb:t^j*Zax P a j ≤ Real.exp (t * ∑ i ∈ P,a i):=by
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
theorem ZfD {ι α:Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {A:ι → Type*} [∀ i,Fintype (A i)]
    (actual:FiniteLaw α) (E:ι → α → Prop)
    (laws : ∀ i,FiniteLaw (A i)) (bad : ∀ i,A i → Prop)
    (r:ℕ) (err:Finset ι → ℝ)
    (herr : ∀ S ∈ (univ:Finset ι).powerset,S.card ≤ 2*r →
      |actual.probability (Zaq E S) -
        ∏ i ∈ S,(laws i).probability (bad i)| ≤ err S) :
    actual.probability (avoidsEvents univ E) ≤
      (∏ i,(1 - (laws i).probability (bad i))) +
      Zax univ (fun i => (laws i).probability (bad i)) (2*r+1) +
      ZaT univ err (2*r):=by
  have hh:=Zfx actual (FiniteLaw.ZaA laws) univ
    E (fun i x => bad i (x i)) r err (fun S hS hcard => by
      rw [FiniteLaw.Zcp]
      exact herr S hS hcard)
  simpa only [FiniteLaw.ZfA,ZfB] using hh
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
lemma ZfE {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)] [NeZero (∏ i,s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j))) (x:ZMod (∏ i,s i)) :
    (Zap (∏ i,s i)).weight x =
      (FiniteLaw.ZaA (fun i => Zap (s i))).weight
        (ZMod.prodEquivPi s hcop x):=by
  simp [Zap,FiniteLaw.ZaA,one_div,
    prod_inv_distrib,Nat.cast_prod]
theorem ZfF {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)] [NeZero (∏ i,s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i,ZMod (s i) → Prop) :
    (Zap (∏ i,s i)).probability
      (fun x => ∀ i,E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i,(Zap (s i)).probability (E i):=by
  calc
    _ = (FiniteLaw.ZaA (fun i => Zap (s i))).probability
        (fun x => ∀ i,E i (x i)):=
      FiniteLaw.probability_equiv _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (ZfE s hcop) (fun x => ∀ i,E i (x i))
    _ = _:=FiniteLaw.ZbD
      (fun i => Zap (s i)) E
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def Zbv {α:Type*} [Fintype α] (f:α → ℝ):ℝ:=
  (∑ x,f x)/Fintype.card α
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def Zau (α:Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _:=1/Fintype.card α
  nonneg _:=by positivity
  total:=by simp [Fintype.card_ne_zero]
lemma ZfG {α:Type*} [Fintype α] [Nonempty α] (f:α → ℝ) :
    (Zau α).average f = Zbv f:=by
  simp only [FiniteLaw.average,Zau,← mul_sum,Zbv]
  ring
lemma ZfH {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) (f:ZMod D → ℝ) :
    (ZaH A N hN).average f =
      Zbv (fun j:Fin N => f (A+(j.val:ZMod D))):=by
  rw [Zek]
  unfold Zbv
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j:ℕ => f (A+(j:ZMod D))) N).symm
lemma ZfI {D N:ℕ} [NeZero D] [NeZero N]
    (A:ZMod D) (E:ZMod D → Prop) :
    (Zau (Fin N)).probability (fun j => E (A+(j.val:ZMod D))) =
      (ZaH A N (NeZero.pos N)).probability E:=by
  unfold FiniteLaw.probability
  rw [ZfG,ZfH]
lemma ZfJ {D:ℕ} [NeZero D]
    (A:ZMod D) (N:ℕ) (hN:0 < N) (E:ZMod D → Prop) :
    |(ZaH A N hN).probability E - (Zap D).probability E| ≤
      (D:ℝ)/N:=by
  have hd:=Zei (ZaH A N hN).weight
    (Zap D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv:=Zej A N hN
  change |(ZaH A N hN).probability E -
    (Zap D).probability E| ≤ _ at hd
  calc
    _ ≤ 2*Zbg (ZaH A N hN).weight
        (Zap D).weight:=hd
    _ ≤ 2*((D:ℝ)/(2*N)):=mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _:=by ring
theorem ZfK {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)] [NeZero (∏ i,s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (A:ZMod (∏ i,s i)) (N:ℕ) [NeZero N] (E : ∀ i,ZMod (s i) → Prop) :
    |(Zau (Fin N)).probability
        (fun j => ∀ i,E i (ZMod.prodEquivPi s hcop (A+(j.val:ZMod (∏ i,s i))) i)) -
      ∏ i,(Zap (s i)).probability (E i)| ≤ (∏ i,s i:ℕ)/(N:ℝ):=by
  rw [ZfI A
    (fun x => ∀ i,E i (ZMod.prodEquivPi s hcop x i)),← ZfF s hcop E]
  exact ZfJ A N (NeZero.pos N) _
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZfL {ι:Type*} [DecidableEq ι]
    (s:ι → ℕ) (hcop:Pairwise (fun i j => (s i).Coprime (s j))) (S:Finset ι) :
    Pairwise (fun i j:S => (s i).Coprime (s j)):=by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))
theorem ZfM {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (A N:ℕ) [NeZero N] (E : ∀ i,ZMod (s i) → Prop) (S:Finset ι) :
    |(Zau (Fin N)).probability
        (Zaq (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i))) S) -
      ∏ i ∈ S,(Zap (s i)).probability (E i)| ≤
        (∏ i ∈ S,(s i:ℝ))/N:=by
  let q:S → ℕ:=fun i => s i
  have hc:=ZfL s hcop S
  have hmap (j:Fin N) (i:S) :
      ZMod.prodEquivPi q hc ((A:ZMod (∏ i,q i))+(j.val:ZMod (∏ i,q i))) i =
        ((A+j.val:ℕ):ZMod (s i)):=by
    rw [← Nat.cast_add]
    simp only [ZMod.prodEquivPi_apply,map_natCast]
  letI:NeZero (∏ i,q i):=⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
  have hh:=ZfK q hc (A:ZMod (∏ i,q i)) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he:(fun j:Fin N => ∀ i:S,E i ((A+j.val:ℕ):ZMod (s i))) =
      Zaq (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i))) S:=by
    funext j
    simp only [Zaq,Subtype.forall]
  rw [he,Nat.cast_prod] at hh
  rw [← prod_subtype (p:=fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (Zap (s i)).probability (E i)),
    ← prod_subtype (p:=fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i:ℝ))] at hh
  exact hh
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZfN {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (Y:ℝ) (hY:0 ≤ Y) (ha : ∀ i ∈ P,0 ≤ a i ∧ a i ≤ Y) (j:ℕ) :
    Zax P a j ≤ ((P.card:ℝ)*Y)^j:=by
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
lemma ZfO {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (Y:ℝ) (hY:0 ≤ Y) (ha : ∀ i ∈ P,0 ≤ a i ∧ a i ≤ Y) (R:ℕ) :
    (∑ j ∈ range (R+1),Zax P a j) ≤
      (R+1:ℕ)*((P.card:ℝ)*Y+1)^R:=by
  have hb:1 ≤ (P.card:ℝ)*Y+1:=by
    linarith [show 0 ≤ (P.card:ℝ)*Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R+1),((P.card:ℝ)*Y+1)^R:=by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card:ℝ)*Y)^j:=ZfN P a Y hY ha j
        _ ≤ ((P.card:ℝ)*Y+1)^j:=by gcongr; linarith
        _ ≤ ((P.card:ℝ)*Y+1)^R:=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _:=by simp only [sum_const,card_range,nsmul_eq_mul]
lemma ZfP {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (C:ℝ) (N R:ℕ) :
    ZaT P (fun S => C/N * ∏ i ∈ S,a i) R =
      C/N * ∑ j ∈ range (R+1),Zax P a j:=by
  simp only [ZaT,Zax,mul_sum]
theorem ZfQ {ι:Type*} (P:Finset ι) (a:ι → ℝ)
    (Y C:ℝ) (hY:0 ≤ Y) (hC:0 ≤ C)
    (ha : ∀ i ∈ P,0 ≤ a i ∧ a i ≤ Y) (N R:ℕ) :
    ZaT P (fun S => C/N * ∏ i ∈ S,a i) R ≤
      C/N*(R+1:ℕ)*((P.card:ℝ)*Y+1)^R:=by
  rw [ZfP]
  exact (mul_le_mul_of_nonneg_left (ZfO P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem ZfR {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:ι → ℕ) [∀ i,NeZero (s i)]
    (hcop:Pairwise (fun i j => (s i).Coprime (s j)))
    (A N:ℕ) [NeZero N] (E : ∀ i,ZMod (s i) → Prop) (r:ℕ) (Y:ℝ)
    (hY:0 ≤ Y) (hs : ∀ i,(s i:ℝ) ≤ Y) :
    (Zau (Fin N)).probability
      (avoidsEvents univ (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i)))) ≤
      (∏ i,(1 - (Zap (s i)).probability (E i))) +
        Zax univ (fun i => (Zap (s i)).probability (E i))
          (2*r+1) +
        1/(N:ℝ)*(2*r+1:ℕ)*((Fintype.card ι:ℝ)*Y+1)^(2*r):=by
  have hh:=ZfD (Zau (Fin N))
    (fun i (j:Fin N) => E i ((A+j.val:ℕ):ZMod (s i)))
    (fun i => Zap (s i)) E r
    (fun S => 1/(N:ℝ) * ∏ i ∈ S,(s i:ℝ)) (fun S _ _ => by
      exact (ZfM s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using ZfQ univ (fun i => (s i:ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _,hs i⟩) N (2*r)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZfS (P:Finset ℕ) (hP : ∀ p ∈ P,Nat.Prime p) :
    Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
  intro p q hpq
  exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
    (fun h => hpq (Subtype.ext h))
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem FiniteLaw.probability_exists_le {A I:Type*} [Fintype A] [Fintype I]
    (μ:FiniteLaw A) (E:I → A → Prop) :
    μ.probability (fun x => ∃ i,E i x) ≤ ∑ i,μ.probability (E i):=by
  classical
  unfold FiniteLaw.probability
  rw [← μ.average_sum]
  apply μ.average_mono
  intro x
  by_cases hx : ∃ i,E i x
  · obtain ⟨i,hi⟩:=hx
    simp only [if_pos (show ∃ j,E j x from ⟨i,hi⟩)]
    apply (le_trans ?_ (single_le_sum (f:=fun i => if E i x then (1:ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ i)))
    simp [hi]
  · simp only [if_neg hx]
    exact sum_nonneg (fun i _ => by split_ifs <;> norm_num)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
theorem ZfT (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (A N:ℕ) [NeZero N] (r:ℕ) (Y:ℝ)
    (hY:0 ≤ Y) (hmax : ∀ p ∈ P,(p:ℝ) ≤ Y) :
    (Zau (Fin N)).probability (fun j => mrtPrimeAvoids P (A+j.val)) ≤
      Real.exp (-(∑ p ∈ P,1/(p:ℝ))) +
        Real.exp (2 * ∑ p ∈ P,1/(p:ℝ))/(2:ℝ)^(2*r+1) +
        1/(N:ℝ)*(2*r+1:ℕ)*((P.card:ℝ)*Y+1)^(2*r):=by
  let (p:P):NeZero (p:ℕ):=⟨(hP p p.property).ne_zero⟩
  have hh:=ZfR (fun p:P => (p:ℕ)) (ZfS P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he:avoidsEvents univ (fun p:P => fun j:Fin N =>
      ((A+j.val:ℕ):ZMod (p:ℕ)) = 0) =
      (fun j => mrtPrimeAvoids P (A+j.val)):=by
    funext j
    simp only [avoidsEvents,mem_univ,forall_true_left,mrtPrimeAvoids,
      Subtype.forall,ZMod.natCast_eq_zero_iff]
  simp only [he,Zel,Fintype.card_coe] at hh
  have ht:=ZfC (univ:Finset P)
    (fun p => 1/(p:ℝ)) (fun p _ => by positivity) (2*r+1) 2 (by norm_num)
  have hp:=Zen P (fun p hp => (hP p hp).two_le)
  rw [prod_subtype (p:=fun p:ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  have hsum:(∑ p:P,1/(p:ℝ)) = ∑ p ∈ P,1/(p:ℝ):=
    (sum_subtype (p:=fun p:ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => (1:ℝ)/p)).symm
  rw [hsum] at ht
  exact hh.trans (add_le_add (add_le_add hp ht) le_rfl)
theorem ZfU [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ (P Q:ℝ),2 ≤ P → P ≤ Q → ∀ (A N:ℕ) [NeZero N] (r:ℕ),
    (Zau (Fin N)).probability
      (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A+j.val)) ≤
      C*Real.log P/Real.log Q +
        Real.exp (2 * ∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ))/(2:ℝ)^(2*r+1) +
        1/(N:ℝ)*(2*r+1:ℕ) *
          (((mrtPrimeBand P Q).card:ℝ)*Q+1)^(2*r):=by
  obtain ⟨C,hC,hprod⟩:=Zes
  refine ⟨C,hC,?_⟩
  intro P Q hP hPQ A N _ r
  have hQ:0 ≤ Q:=(by linarith:(0:ℝ) ≤ P).trans hPQ
  have hh:=ZfT (mrtPrimeBand P Q)
    (fun _ hp => Zbq hp) A N r Q hQ
    (fun _ hp => (Zbh (by linarith) hQ hp).2)
  exact hh.trans (add_le_add (add_le_add (hprod P Q hP hPQ) le_rfl) le_rfl)
theorem ZfV {ι α:Type*} [Fintype ι] [Fintype α]
    (P:ι → Finset ℕ) (μ:FiniteLaw α) (n:α → ℕ) :
    μ.probability (fun x => ¬mrtTypical univ P (n x)) ≤
      ∑ i,μ.probability (fun x => mrtPrimeAvoids (P i) (n x)):=by
  have he:(fun x => ¬mrtTypical univ P (n x)) =
      (fun x => ∃ i,mrtPrimeAvoids (P i) (n x)):=by
    funext x
    simp only [mrtTypical,mem_univ,forall_true_left,mrtPrimeAvoids]
    push Not
    rfl
  rw [he]
  exact μ.probability_exists_le _
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Filter
theorem ZfW (K:ℝ) (hK:0 ≤ K) :
    ∀ᶠ L:ℝ in atTop,
      Real.exp (K*L^(99/100:ℝ)*Real.log L - L^(199/200:ℝ)) ≤
        L^(-100:ℝ):=by
  have hden:0 < K+100:=by linarith
  have hs:=(isLittleO_log_rpow_atTop
    (show 0 < (1/200:ℝ) by norm_num)).bound (show 0 < 1/(K+100) by positivity)
  filter_upwards [eventually_ge_atTop 1,hs] with L hL hsL
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have hlog:0 ≤ Real.log L:=Real.log_nonneg hL
  rw [Real.norm_eq_abs,abs_of_nonneg hlog,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hsL
  have hc:Real.log L*(K+100) ≤ L^(1/200:ℝ):=by
    apply (le_div_iff₀ hden).mp
    convert! hsL using 1
    ring
  have hm:=mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg hLp.le (99/100:ℝ))
  have he:L^(1/200:ℝ)*L^(99/100:ℝ) = L^(199/200:ℝ):=by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he] at hm
  have hx:1 ≤ L^(99/100:ℝ):=Real.one_le_rpow hL (by norm_num)
  have hlogx:100*Real.log L ≤ 100*L^(99/100:ℝ)*Real.log L:=by
    have hh:=mul_le_mul_of_nonneg_right hx (show 0 ≤ 100*Real.log L by positivity)
    nlinarith only [hh]
  rw [Real.rpow_def_of_pos hLp (-100:ℝ)]
  apply Real.exp_le_exp.mpr
  nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Filter
lemma ZfX (X T C C₀ B:ℝ) (R:ℕ)
    (hX:1 ≤ X) (hT:1 ≤ T) (hC:0 ≤ C) (hC₀:0 ≤ C₀)
    (hB:0 ≤ B) (hBexp:B ≤ Real.exp (3*X)) (hR:(R:ℝ) ≤ C*T) :
    C₀*(R+1:ℕ)*B^R ≤ Real.exp ((C₀+4*C)*X*T):=by
  have hXT:1 ≤ X*T:=by nlinarith
  have hpow:B^R ≤ Real.exp ((R:ℝ)*(3*X)):=by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hB hBexp R
  have hRexp:(R+1:ℕ) ≤ Real.exp (R:ℝ):=by
    exact_mod_cast Real.add_one_le_exp (R:ℝ)
  have hCexp:C₀ ≤ Real.exp C₀:=by linarith [Real.add_one_le_exp C₀]
  calc
    _ ≤ Real.exp C₀*Real.exp (R:ℝ)*Real.exp ((R:ℝ)*(3*X)):=by
      gcongr
    _ = Real.exp (C₀+(R:ℝ)+(R:ℝ)*(3*X)):=by
      rw [← Real.exp_add,← Real.exp_add]
    _ ≤ _:=by
      apply Real.exp_le_exp.mpr
      have h₀:C₀ ≤ C₀*(X*T):=by nlinarith
      have h₁:(R:ℝ) ≤ C*X*T:=by
        have hh:=mul_le_mul_of_nonneg_left hX (mul_nonneg hC (by linarith:0 ≤ T))
        nlinarith
      have h₂:=mul_le_mul_of_nonneg_right hR (show 0 ≤ 3*X by linarith)
      nlinarith
lemma ZfY (X Y n:ℝ) (hX:1 ≤ X)
    (hY:0 ≤ Y) (_hn:0 ≤ n) (hnY:n ≤ Y) (hYexp:Y ≤ Real.exp X) :
    n*Y+1 ≤ Real.exp (3*X):=by
  have he:2 ≤ Real.exp X:=by linarith [Real.add_one_le_exp X]
  have he₂:1 ≤ Real.exp (2*X):=Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp X*Real.exp X+1:=by
      gcongr
      exact hnY.trans hYexp
    _ = Real.exp (2*X)+1:=by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2*X)*Real.exp X:=by nlinarith
    _ = _:=by rw [← Real.exp_add]; congr 1; ring
theorem ZfZ (C C₀:ℝ) (hC:0 ≤ C) (hC₀:0 ≤ C₀) :
    ∀ᶠ L:ℝ in atTop,∀ (Y n:ℝ) (N R:ℕ),
      0 ≤ Y → 0 ≤ n → n ≤ Y → Y ≤ Real.exp (L^(99/100:ℝ)) →
      (R:ℝ) ≤ C*Real.log L →
      (1/2:ℝ)*Real.exp (L^(199/200:ℝ)) ≤ N →
      C₀/(N:ℝ)*(R+1:ℕ)*(n*Y+1)^R ≤ L^(-100:ℝ):=by
  have hK:0 ≤ C₀+4*C+1:=by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    ZfW (C₀+4*C+1) hK] with L hL hsmall
  intro Y n N R hY hn hnY hYexp hR hN
  have hL₁:1 ≤ L:=(Real.one_le_exp (by norm_num:(0:ℝ) ≤ 1)).trans hL
  have hLp:0 < L:=zero_lt_one.trans_le hL₁
  have hlog:1 ≤ Real.log L:=by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hX:1 ≤ L^(99/100:ℝ):=Real.one_le_rpow hL₁ (by norm_num)
  have hXT:1 ≤ L^(99/100:ℝ)*Real.log L:=by nlinarith
  have hnum:=ZfX (L^(99/100:ℝ)) (Real.log L) C C₀
    (n*Y+1) R hX hlog hC hC₀ (by positivity)
    (ZfY _ _ _ hX hY hn hnY hYexp) hR
  have hNp:(0:ℝ) < N:=lt_of_lt_of_le (by positivity) hN
  have hdiv:(1/(N:ℝ)) ≤ 2*Real.exp (-(L^(199/200:ℝ))):=by
    apply (div_le_iff₀ hNp).mpr
    have hh:=mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 2*Real.exp (-(L^(199/200:ℝ))) by positivity)
    have hc:(2*Real.exp (-(L^(199/200:ℝ)))) *
        ((1/2:ℝ)*Real.exp (L^(199/200:ℝ))) = 1:=by
      calc
        _ = Real.exp (-(L^(199/200:ℝ))) *
            Real.exp (L^(199/200:ℝ)):=by ring
        _ = 1:=by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [hc] at hh
    nlinarith only [hh]
  calc
    _ = (C₀*(R+1:ℕ)*(n*Y+1)^R)*(1/(N:ℝ)):=by ring
    _ ≤ Real.exp ((C₀+4*C)*L^(99/100:ℝ)*Real.log L) *
        (2*Real.exp (-(L^(199/200:ℝ)))):=by gcongr
    _ ≤ Real.exp (L^(99/100:ℝ)*Real.log L) *
        Real.exp ((C₀+4*C)*L^(99/100:ℝ)*Real.log L) *
          Real.exp (-(L^(199/200:ℝ))):=by
      have he:2 ≤ Real.exp (L^(99/100:ℝ)*Real.log L):=by
        linarith [Real.add_one_le_exp (L^(99/100:ℝ)*Real.log L)]
      calc
        _ = 2*(Real.exp ((C₀+4*C)*L^(99/100:ℝ)*Real.log L) *
            Real.exp (-(L^(199/200:ℝ)))):=by ring
        _ ≤ Real.exp (L^(99/100:ℝ)*Real.log L) *
            (Real.exp ((C₀+4*C)*L^(99/100:ℝ)*Real.log L) *
              Real.exp (-(L^(199/200:ℝ)))):=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _:=by ring
    _ = Real.exp ((C₀+4*C+1)*L^(99/100:ℝ)*Real.log L -
        L^(199/200:ℝ)):=by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ _:=hsmall
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
lemma Zga (M L:ℝ) (j:ℕ) (hL:1 ≤ L)
    (hM:M ≤ 5*Real.log L) (hj:220*Real.log L ≤ (j:ℝ)) :
    Real.exp (2*M)/(2:ℝ)^j ≤ L^(-100:ℝ):=by
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have hlog2:(1/2:ℝ) ≤ Real.log 2:=by
    have hh:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hh
    linarith
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num),
    ← Real.exp_sub,Real.rpow_def_of_pos hLp]
  apply Real.exp_le_exp.mpr
  have horder:110*Real.log L ≤ (j:ℝ)*Real.log 2:=by
    calc
      _ = (220*Real.log L)*(1/2:ℝ):=by ring
      _ ≤ (j:ℝ)*(1/2:ℝ):=mul_le_mul_of_nonneg_right hj (by norm_num)
      _ ≤ (j:ℝ)*Real.log 2:=mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith
lemma Zgb (P Q:ℝ) (hQ:0 ≤ Q) :
    ((mrtPrimeBand P Q).card:ℝ) ≤ Q:=by
  have hc:(mrtPrimeBand P Q).card ≤ (Zaj Q).card:=
    card_le_card sdiff_subset
  exact (show ((mrtPrimeBand P Q).card:ℝ) ≤ (Zaj Q).card by
    exact_mod_cast hc).trans (Zep Q hQ)
theorem Zgc [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ L:ℝ in atTop,∀ P Q:ℝ,2 ≤ P → P ≤ Q →
      Q ≤ Real.exp (L^(99/100:ℝ)) →
      ∀ (A N:ℕ) [NeZero N],
      (1/2:ℝ)*Real.exp (L^(199/200:ℝ)) ≤ N →
      (Zau (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A+j.val)) ≤
        C*Real.log P/Real.log Q+2*L^(-100:ℝ):=by
  obtain ⟨C,hC,hband⟩:=ZfU
  obtain ⟨CM,_,hmass⟩:=ZbY.rough_scale
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1),hmass,
    ZfZ 222 1 (by norm_num) (by norm_num)] with
      L hL hmass hboundary
  intro P Q hP hPQ hQmax A N _ hN
  have hL1:1 ≤ L:=(Real.one_le_exp (by norm_num:(0:ℝ) ≤ 1)).trans hL
  have hLp:0 < L:=zero_lt_one.trans_le hL1
  have hlog:1 ≤ Real.log L:=by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  let r:ℕ:=⌈110*Real.log L⌉₊
  have hrlo:110*Real.log L ≤ (r:ℝ):=Nat.le_ceil _
  have hrhi:(r:ℝ) < 110*Real.log L+1:=
    Nat.ceil_lt_add_one (by positivity)
  have hR:((2*r:ℕ):ℝ) ≤ 222*Real.log L:=by
    push_cast
    nlinarith
  have hj:220*Real.log L ≤ ((2*r+1:ℕ):ℝ):=by
    push_cast
    linarith
  have hQ0:0 ≤ Q:=by linarith
  have hsub:mrtPrimeBand P Q ⊆
      Zaj (Real.exp (L^(99/100:ℝ))):=
    sdiff_subset.trans (ZbZ hQmax)
  have hM:(∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) ≤ 5*Real.log L:=by
    calc
      _ ≤ ∑ p ∈ Zaj (Real.exp (L^(99/100:ℝ))),1/(p:ℝ):=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (5/4:ℝ)*Real.log L:=hmass.2
      _ ≤ _:=by nlinarith
  have ht:=Zga _ L (2*r+1) hL1 hM hj
  have hb:=hboundary Q ((mrtPrimeBand P Q).card:ℝ) N (2*r) hQ0
    (Nat.cast_nonneg _) (Zgb P Q hQ0) hQmax hR hN
  have hh:=hband P Q hP hPQ A N r
  simp only [one_div] at hb hh ht
  linarith
theorem Zgd [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ L:ℝ in atTop,∀ (ι:Type*) [Fintype ι] (P Q:ι → ℝ),
      (∀ i,2 ≤ P i) → (∀ i,P i ≤ Q i) →
      (∀ i,Q i ≤ Real.exp (L^(99/100:ℝ))) →
      ∀ (A N:ℕ) [NeZero N],
      (1/2:ℝ)*Real.exp (L^(199/200:ℝ)) ≤ N →
      (Zau (Fin N)).probability
        (fun j => ¬mrtTypical univ (fun i => mrtPrimeBand (P i) (Q i)) (A+j.val)) ≤
        C * ∑ i,Real.log (P i)/Real.log (Q i) +
          2*Fintype.card ι*L^(-100:ℝ):=by
  obtain ⟨C,hC,hband⟩:=Zgc
  refine ⟨C,hC,?_⟩
  filter_upwards [hband] with L hband
  intro ι _ P Q hP hPQ hQ A N _ hN
  calc
    _ ≤ ∑ i,(Zau (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand (P i) (Q i)) (A+j.val)):=
      ZfV _ _ _
    _ ≤ ∑ i,(C*Real.log (P i)/Real.log (Q i)+2*L^(-100:ℝ)):=
      sum_le_sum (fun i _ => hband (P i) (Q i) (hP i) (hPQ i) (hQ i) A N hN)
    _ = _:=by
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro i _
        ring
      · ring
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
lemma Zcq (P Q:ℝ) (hP:0 < P):mrtBandLower P Q 1 = P:=by
  simp [mrtBandLower,Real.exp_log hP]
lemma Zcr (Q:ℝ) (hQ:0 < Q):mrtBandUpper Q 1 = Q:=by
  simp [mrtBandUpper,Real.exp_log hQ]
lemma Zge (P Q:ℝ) (j:ℕ) (hj:1 ≤ j) (hQ:1 < Q) :
    Real.log (mrtBandLower P Q j)/Real.log (mrtBandUpper Q j) =
      (Real.log P/Real.log Q)/(j:ℝ)^2:=by
  have hj0:(j:ℝ) ≠ 0:=by exact_mod_cast (show j ≠ 0 by omega)
  have hq0:Real.log Q ≠ 0:=(Real.log_pos hQ).ne'
  have hpow:(Real.log Q)^j = (Real.log Q)^(j - 1)*Real.log Q:=by
    rw [← pow_succ]
    congr 1
    omega
  simp only [mrtBandLower,mrtBandUpper,Real.log_exp]
  rw [pow_add,hpow]
  field_simp [hj0,hq0]
lemma Zba (P Q:ℝ) (j:ℕ) (hj:1 ≤ j)
    (hP:2 ≤ P) (hPQ:P ≤ Q) (hlogQ:1 ≤ Real.log Q) :
    2 ≤ mrtBandLower P Q j ∧ mrtBandLower P Q j ≤ mrtBandUpper Q j:=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  have hp0:0 < P:=by linarith
  have hq0:0 < Q:=hp0.trans_le hPQ
  have hlp:0 ≤ Real.log P:=Real.log_nonneg (by linarith)
  have hlpq:Real.log P ≤ Real.log Q:=Real.log_le_log hp0 hPQ
  have hc:1 ≤ (j:ℝ)^(4*j)*Real.log Q^(j - 1):=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) (one_le_pow₀ hlogQ)
  constructor
  · calc
      2 ≤ P:=hP
      _ = Real.exp (Real.log P):=(Real.exp_log hp0).symm
      _ ≤ mrtBandLower P Q j:=by
        apply Real.exp_le_exp.mpr
        nlinarith
  · apply Real.exp_le_exp.mpr
    have hpow:(Real.log Q)^j = (Real.log Q)^(j - 1)*Real.log Q:=by
      rw [← pow_succ]
      congr 1
      omega
    calc
      (j:ℝ)^(4*j)*Real.log Q^(j - 1)*Real.log P ≤
          (j:ℝ)^(4*j)*Real.log Q^(j - 1)*Real.log Q:=
        mul_le_mul_of_nonneg_left hlpq (by positivity)
      _ = (j:ℝ)^(4*j)*Real.log Q^j:=by rw [hpow]; ring
      _ ≤ (j:ℝ)^(4*j+2)*Real.log Q^j:=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by omega)) (by positivity)
lemma Zbi (Q:ℝ) (j:ℕ) (hj:1 ≤ j)
    (hlogQ:1 ≤ Real.log Q):(j:ℝ) ≤ Real.log (mrtBandUpper Q j):=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  simp only [mrtBandUpper,Real.log_exp]
  calc
    (j:ℝ) ≤ (j:ℝ)^(4*j+2):=by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4*j+2 by omega)
    _ ≤ (j:ℝ)^(4*j+2)*Real.log Q^j:=by
      have hh:=one_le_pow₀ (n:=j) hlogQ
      nlinarith [pow_nonneg (by positivity:(0:ℝ) ≤ j) (4*j+2)]
lemma Zgf (P Q:ℝ) (J:ℕ) (hP:1 ≤ P) (hQ:1 < Q) :
    (∑ j ∈ Icc 1 J,Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) ≤ 2*Real.log P/Real.log Q:=by
  have hr:0 ≤ Real.log P/Real.log Q:=div_nonneg
    (Real.log_nonneg hP) (Real.log_pos hQ).le
  have hs:(∑ j ∈ Icc 1 J,((j:ℝ)^2)⁻¹) ≤ 2:=by
    have he:Icc 1 J = Ioo 0 (J+1):=by ext j; simp; omega
    rw [he]
    simpa using (sum_Ioo_inv_sq_le (α:=ℝ) 0 (J+1))
  calc
    _ = (Real.log P/Real.log Q) * ∑ j ∈ Icc 1 J,((j:ℝ)^2)⁻¹:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [Zge P Q j (mem_Icc.mp hj).1 hQ]
      ring
    _ ≤ (Real.log P/Real.log Q)*2:=mul_le_mul_of_nonneg_left hs hr
    _ = _:=by ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
noncomputable def Zab (η:ℝ) (j:ℕ):ℝ:=
  1/4 - η*(1+1/(2*((j:ℝ)+1)))
lemma ZbE (η:ℝ) :
    Zab η 0 = 1/4 - 3*η/2:=by
  unfold Zab
  norm_num
  ring
lemma Zcs {η:ℝ} (hη:0 ≤ η) (j:ℕ) :
    1/4 - 3*η/2 ≤ Zab η j ∧
      Zab η j ≤ 1/4 - η:=by
  have hj0:(0:ℝ) ≤ j:=Nat.cast_nonneg j
  have hi:(1:ℝ)/(2*((j:ℝ)+1)) ≤ 1/2:=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi0:(0:ℝ) ≤ 1/(2*((j:ℝ)+1)):=by positivity
  unfold Zab
  constructor
  · have hh:=mul_le_mul_of_nonneg_left hi hη
    nlinarith
  · have hh:=mul_nonneg hη hi0
    nlinarith
lemma Zct {η:ℝ} (hη:0 ≤ η) (hη' : η ≤ 1/6)
    (j:ℕ):0 ≤ Zab η j:=by
  have hh:=(Zcs hη j).1
  linarith
lemma Zgg (η:ℝ) (j:ℕ) :
    Zab η (j+1) - Zab η j =
      η/(2*((j:ℝ)+1)*((j:ℝ)+2)):=by
  have h1:(j:ℝ)+1 ≠ 0:=by positivity
  have h2:(j:ℝ)+2 ≠ 0:=by positivity
  unfold Zab
  push_cast
  field_simp [h1,h2]
  ring
lemma Zgh {η:ℝ} (hη:0 ≤ η) (j:ℕ) :
    η/(2*((j:ℝ)+2)^2) ≤
      Zab η (j+1) - Zab η j:=by
  rw [Zgg]
  apply div_le_div_of_nonneg_left hη (by positivity)
  have hj:(0:ℝ) ≤ j:=Nat.cast_nonneg j
  nlinarith
lemma Zgi {η x:ℝ} (hη:0 ≤ η) (hx:0 ≤ x) (j:ℕ) :
    2*x*(Zab η j - Zab η (j+1) +
      η/(4*((j:ℝ)+2)^2)) ≤ -η*x/(2*((j:ℝ)+2)^2):=by
  have hh:=mul_le_mul_of_nonneg_left (Zgh hη j)
    (show 0 ≤ 2*x by positivity)
  have he:2*(η/(4*((j:ℝ)+2)^2)) =
      η/(2*((j:ℝ)+2)^2):=by
    field_simp
    ring
  rw [show -η*x/(2*((j:ℝ)+2)^2) =
      -x*(η/(2*((j:ℝ)+2)^2)) by ring]
  nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma Zgj (r:ℕ) :
    (r.factorial:ℝ)^2 ≤
      Real.exp (2*(r:ℝ)*Real.log (max 1 (r:ℝ))):=by
  by_cases hr:r = 0
  · subst r
    norm_num
  · have hr1:1 ≤ r:=Nat.one_le_iff_ne_zero.mpr hr
    have hrR:(1:ℝ) ≤ r:=by exact_mod_cast hr1
    have hf:(r.factorial:ℝ) ≤ (r:ℝ)^r:=by exact_mod_cast Nat.factorial_le_pow r
    calc
      _ ≤ ((r:ℝ)^r)^2:=pow_le_pow_left₀ (by positivity) hf 2
      _ = _:=by
        rw [max_eq_right hrR,Zbs (by positivity:(0:ℝ) < r),
          ← Real.exp_nat_mul]
        congr 1
        ring
lemma Zgk {Y u:ℝ}
    (hY:1 ≤ Real.log Y) (hu:1 ≤ Real.log u) (hY0:0 < Y) (hu0:0 < u) :
    (Zad Y u:ℝ) *
        Real.log (max 1 (Zad Y u:ℝ)) ≤
      (Real.log u/Real.log Y+1)*(Real.log (Real.log u)+1):=by
  have hY1:1 < Y:=(Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1:1 ≤ u:=(Real.log_nonneg_iff hu0).mp (by linarith)
  let r:ℕ:=Zad Y u
  have hr:=(Zbt hY1 hu1).2.2.le
  change (r:ℝ) ≤ Real.log u/Real.log Y+1 at hr
  have hx0:0 < Real.log u:=by linarith
  have hquot:Real.log u/Real.log Y ≤ Real.log u:=
    div_le_self hx0.le hY
  have hmax:max 1 (r:ℝ) ≤ 2*Real.log u:=by
    apply max_le
    · linarith
    · linarith
  have hlog:Real.log (max 1 (r:ℝ)) ≤ Real.log (Real.log u)+1:=by
    calc
      _ ≤ Real.log (2*Real.log u):=Real.log_le_log (by positivity) hmax
      _ = Real.log 2+Real.log (Real.log u):=Real.log_mul (by norm_num) hx0.ne'
      _ ≤ _:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
  exact mul_le_mul hr hlog (Real.log_nonneg (le_max_left _ _))
    (by positivity)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
noncomputable def ZaK (r:ℕ) (y a:ℝ):ℝ:=
  ((r:ℝ)+1)*Real.log 2+y +
    2*(r:ℝ)*Real.log (max 1 (r:ℝ))+2*a*y
lemma Zgl {η x y:ℝ} (hη:0 ≤ η)
    (hη' : η ≤ 1/6) (hx:0 ≤ x) (j r:ℕ)
    (hr:(r:ℝ)*y ≤ x+y)
    (hcost:ZaK r y (Zab η j) ≤
      η*x/(2*((j:ℝ)+2)^2)) :
    -2*Zab η (j+1)*x +
      (((r:ℝ)+1)*Real.log 2+y) +
      2*(r:ℝ)*Real.log (max 1 (r:ℝ)) +
      2*(r:ℝ)*Zab η j*y ≤
      -η*x/(2*((j:ℝ)+2)^2):=by
  have ha:=Zct hη hη' j
  have hr':=mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*Zab η j
    by positivity)
  have hg:=Zgi hη hx j
  have he:2*x*(η/(4*((j:ℝ)+2)^2)) =
      η*x/(2*((j:ℝ)+2)^2):=by field_simp; ring
  unfold ZaK at hcost
  nlinarith
theorem Zgm {η x y τ:ℝ} (hη:0 ≤ η)
    (hη' : η ≤ 1/6) (hx:0 ≤ x) (hy:0 ≤ y) (hτ:0 ≤ τ)
    (j r:ℕ) (hr:(r:ℝ)*y ≤ x+y)
    (hcost:ZaK r y (Zab η j) ≤
      η*x/(2*((j:ℝ)+2)^2)) :
    Real.exp (-2*Zab η (j+1)*x) *
        (τ+(2:ℝ)^(r+1)*Real.exp y)*(r.factorial:ℝ)^2 /
        Real.exp (-Zab η j*y)^(2*r) ≤
      (τ+1)*Real.exp (-η*x/(2*((j:ℝ)+2)^2)):=by
  let g:=((r:ℝ)+1)*Real.log 2+y
  let f:=2*(r:ℝ)*Real.log (max 1 (r:ℝ))
  let d:=-(2*(r:ℝ)*Zab η j*y)
  have hpow:(2:ℝ)^(r+1)*Real.exp y = Real.exp g:=by
    rw [Zbs (by norm_num),← Real.exp_add]
    congr 1
    simp only [Nat.cast_add,Nat.cast_one]
    rfl
  have hden:Real.exp (-Zab η j*y)^(2*r) =
      Real.exp d:=by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [d]
    push_cast
    ring
  have hg0:0 ≤ g:=by
    dsimp [g]
    positivity
  have hg1:1 ≤ Real.exp g:=Real.one_le_exp_iff.mpr hg0
  have hsum:τ+Real.exp g ≤ (τ+1)*Real.exp g:=by nlinarith
  rw [hpow,hden]
  calc
    _ ≤ Real.exp (-2*Zab η (j+1)*x) *
        ((τ+1)*Real.exp g)*Real.exp f/Real.exp d:=by
      apply div_le_div_of_nonneg_right _ (Real.exp_pos d).le
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      · exact Zgj r
      · positivity
      · positivity
    _ = (τ+1)*Real.exp
        (-2*Zab η (j+1)*x+g+f - d):=by
      have he:Real.exp (-2*Zab η (j+1)*x+g+f - d) =
          Real.exp (-2*Zab η (j+1)*x) *
            Real.exp g*Real.exp f/Real.exp d:=by
        rw [Real.exp_sub,Real.exp_add,Real.exp_add]
      rw [he]
      ring
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity:0 ≤ τ+1)
      apply Real.exp_le_exp.mpr
      dsimp [g,f,d]
      convert! Zgl hη hη' hx j r hr hcost using 1
      ring
lemma Zgn {Y u a:ℝ}
    (hY:1 ≤ Real.log Y) (hu:1 ≤ Real.log u) (hY0:0 < Y) (hu0:0 < u) :
    ZaK (Zad Y u) (Real.log Y) a ≤
      (Real.log u/Real.log Y+2)*Real.log 2+Real.log Y +
        2*(Real.log u/Real.log Y+1)*(Real.log (Real.log u)+1) +
        2*a*Real.log Y:=by
  have hY1:1 < Y:=(Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1:1 ≤ u:=(Real.log_nonneg_iff hu0).mp (by linarith)
  have hr:=(Zbt hY1 hu1).2.2.le
  have hc:=Zgk hY hu hY0 hu0
  have hlog2:0 ≤ Real.log 2:=Real.log_nonneg (by norm_num)
  have hh:=mul_le_mul_of_nonneg_right (add_le_add_right hr 1) hlog2
  unfold ZaK
  nlinarith
theorem Zgo {η Y u τ:ℝ} (hη:0 ≤ η)
    (hη' : η ≤ 1/6) (hY:1 < Y) (hu:1 ≤ u) (hτ:0 ≤ τ) (j:ℕ)
    (hcost:ZaK (Zad Y u) (Real.log Y)
        (Zab η j) ≤
      η*Real.log u/(2*((j:ℝ)+2)^2)) :
    Real.exp (-2*Zab η (j+1)*Real.log u) *
        (τ+(2:ℝ)^(Zad Y u+1)*Y) *
        ((Zad Y u).factorial:ℝ)^2 /
        Real.exp (-Zab η j*Real.log Y) ^
          (2*Zad Y u) ≤
      (τ+1)*Real.exp (-η*Real.log u/(2*((j:ℝ)+2)^2)):=by
  have hy:=Real.log_pos hY
  have hr:=mul_le_mul_of_nonneg_right
    (Zbt hY hu).2.2.le hy.le
  rw [add_mul,div_mul_cancel₀ _ hy.ne',one_mul] at hr
  simpa only [Real.exp_log (by linarith:0 < Y)] using
    Zgm hη hη' (Real.log_nonneg hu) hy.le hτ j
      (Zad Y u) hr hcost
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma Zgp {Y u a:ℝ}
    (hY0:0 < Y) (hu0:0 < u) (hY:1 ≤ Real.log Y)
    (hYu:Real.log Y ≤ Real.log u) (ha:a ≤ 1/4) :
    ZaK (Zad Y u) (Real.log Y) a ≤
      8*(Real.log u/Real.log Y)*(Real.log (Real.log u)+1) +
        2*Real.log Y:=by
  have hu:1 ≤ Real.log u:=hY.trans hYu
  have hx0:0 ≤ Real.log u:=by linarith
  have hy0:0 < Real.log Y:=by linarith
  have hq:1 ≤ Real.log u/Real.log Y:=(le_div_iff₀ hy0).mpr (by simpa using hYu)
  have hl:1 ≤ Real.log (Real.log u)+1:=by
    linarith [Real.log_nonneg hu]
  have hlog:0 ≤ Real.log 2:=Real.log_nonneg (by norm_num)
  have hlog1:Real.log 2 ≤ 1:=by
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
  have hm:=mul_le_mul_of_nonneg_left hlog1
    (show 0 ≤ Real.log u/Real.log Y+2 by positivity)
  have hql:=mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Real.log u/Real.log Y by positivity)
  have hq1:=mul_le_mul_of_nonneg_right hq
    (show 0 ≤ Real.log (Real.log u)+1 by positivity)
  have hay:=mul_le_mul_of_nonneg_right ha hy0.le
  have hc:=Zgn hY hu hY0 hu0 (a:=a)
  nlinarith
lemma Zgq {η x y d:ℝ}
    (hx:0 ≤ x) (hy:0 < y) (hd:0 < d)
    (hsep:32*d*(Real.log x+1) ≤ η*y)
    (hsize:8*d*y ≤ η*x) :
    8*(x/y)*(Real.log x+1)+2*y ≤ η*x/(2*d):=by
  have hh:=mul_le_mul_of_nonneg_left hsep (div_nonneg hx hy.le)
  have he:x/y*(η*y) = η*x:=by field_simp
  rw [he] at hh
  apply (le_div_iff₀ (by positivity:0 < 2*d)).mpr
  nlinarith
theorem Zgr {η Y u:ℝ}
    (hη:0 ≤ η) (j:ℕ) (hY0:0 < Y) (hu0:0 < u)
    (hY:1 ≤ Real.log Y) (hYu:Real.log Y ≤ Real.log u)
    (hsep:32*((j:ℝ)+2)^2*(Real.log (Real.log u)+1) ≤
      η*Real.log Y)
    (hsize:8*((j:ℝ)+2)^2*Real.log Y ≤ η*Real.log u) :
    ZaK (Zad Y u) (Real.log Y)
        (Zab η j) ≤
      η*Real.log u/(2*((j:ℝ)+2)^2):=by
  apply (Zgp hY0 hu0 hY hYu
    (show Zab η j ≤ 1/4 by
      have hh:=(Zcs hη j).2
      linarith)).trans
  exact Zgq (by linarith:0 ≤ Real.log u)
    (by linarith:0 < Real.log Y) (by positivity) hsep hsize
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
theorem Zgs {η Y u τ:ℝ}
    (hη:0 ≤ η) (hη' : η ≤ 1/6) (j:ℕ) (hY:1 < Y)
    (hu:1 ≤ u) (hτ:0 ≤ τ)
    (hcost:ZaK (Zad ⌈Y⌉₊ u)
        (Real.log (⌈Y⌉₊ : ℝ)) (Zab η j) ≤
      η*Real.log u/(2*((j:ℝ)+2)^2)) :
    Real.exp (-2*Zab η (j+1)*Real.log u) *
        (τ+(2:ℝ)^(Zad ⌈Y⌉₊ u+1) * ⌈Y⌉₊) *
        ((Zad ⌈Y⌉₊ u).factorial:ℝ)^2 /
        Real.exp (-Zab η j*Real.log Y) ^
          (2*Zad ⌈Y⌉₊ u) ≤
      (τ+1)*Real.exp (-η*Real.log u/(2*((j:ℝ)+2)^2)):=by
  have hc:=Zbu hY
  have hlog:Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ):=
    Real.log_le_log (by linarith) hc.2.1
  have ha:=Zct hη hη' j
  have hden:Real.exp (-Zab η j*Real.log (⌈Y⌉₊ : ℝ)) ≤
      Real.exp (-Zab η j*Real.log Y):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (by linarith))
  have hp:=pow_le_pow_left₀ (Real.exp_pos _).le hden
    (2*Zad ⌈Y⌉₊ u)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans
  exact Zgo hη hη'
    (by exact_mod_cast hc.1) hu hτ j hcost
theorem Zgt {η Y u τ:ℝ}
    (hη:0 ≤ η) (hη' : η ≤ 1/6) (j:ℕ) (hY:1 < Y)
    (hlogY:1 ≤ Real.log Y)
    (hYu:Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u) (hu0:0 < u) (hτ:0 ≤ τ)
    (hsep:32*((j:ℝ)+2)^2*(Real.log (Real.log u)+1) ≤
      η*Real.log Y)
    (hsize:8*((j:ℝ)+2)^2*(Real.log Y+Real.log 2) ≤
      η*Real.log u) :
    Real.exp (-2*Zab η (j+1)*Real.log u) *
        (τ+(2:ℝ)^(Zad ⌈Y⌉₊ u+1) * ⌈Y⌉₊) *
        ((Zad ⌈Y⌉₊ u).factorial:ℝ)^2 /
        Real.exp (-Zab η j*Real.log Y) ^
          (2*Zad ⌈Y⌉₊ u) ≤
      (τ+1)*Real.exp (-η*Real.log u/(2*((j:ℝ)+2)^2)):=by
  have hc:=Zbu hY
  have hlog:Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ):=
    Real.log_le_log (by linarith) hc.2.1
  apply Zgs hη hη' j hY
    ((Real.log_nonneg_iff hu0).mp (by linarith)) hτ
  apply Zgr hη j
    (by exact_mod_cast (show 0 < ⌈Y⌉₊ by omega)) hu0 (hlogY.trans hlog) hYu
  · exact hsep.trans (mul_le_mul_of_nonneg_left hlog hη)
  · exact (mul_le_mul_of_nonneg_left hc.2.2.2 (by positivity)).trans hsize
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma Zcu (Q:ℝ) (j:ℕ) (hj:1 ≤ j)
    (hQ:1 ≤ Real.log Q) :
    Real.log (Real.log (mrtBandUpper Q j))+1 ≤
      8*(j:ℝ)^2*(Real.log (Real.log Q)+1):=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  have hj0:(0:ℝ) < j:=by linarith
  have hq0:0 < Real.log Q:=by linarith
  have hl0:0 ≤ Real.log (Real.log Q):=Real.log_nonneg hQ
  have hlj:Real.log (j:ℝ) ≤ j:=
    (Real.log_le_sub_one_of_pos hj0).trans (by linarith)
  have hj2:(j:ℝ) ≤ (j:ℝ)^2:=by nlinarith
  have hp:=mul_le_mul_of_nonneg_left hlj
    (show 0 ≤ 4*(j:ℝ)+2 by positivity)
  have hq:=mul_le_mul_of_nonneg_right hj2 hl0
  simp only [mrtBandUpper,Real.log_exp]
  rw [Real.log_mul (pow_ne_zero _ hj0.ne') (pow_ne_zero _ hq0.ne'),
    Real.log_pow,Real.log_pow]
  push_cast
  nlinarith
lemma Zcv (P Q:ℝ) (j:ℕ) (hj:1 ≤ j)
    (hP:0 ≤ Real.log P) (hQ:1 ≤ Real.log Q) :
    (j:ℝ)^4*Real.log P ≤ Real.log (mrtBandLower P Q j):=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  have hp:(j:ℝ)^4 ≤ (j:ℝ)^(4*j):=
    pow_le_pow_right₀ hj1 (by omega)
  have hq:1 ≤ Real.log Q^(j - 1):=one_le_pow₀ hQ
  simp only [mrtBandLower,Real.log_exp]
  apply mul_le_mul_of_nonneg_right _ hP
  exact hp.trans (le_mul_of_one_le_right (by positivity) hq)
lemma Zgu (P Q:ℝ) (j:ℕ)
    (hP:0 ≤ Real.log P) (hQ:0 ≤ Real.log Q) :
    ((j:ℝ)+1)^2*Real.log (mrtBandUpper Q j)*Real.log P ≤
      Real.log (mrtBandLower P Q (j+1)):=by
  have hj0:(0:ℝ) ≤ j:=Nat.cast_nonneg j
  have hp:(j:ℝ)^(4*j+2) ≤ ((j:ℝ)+1)^(4*j+2):=
    pow_le_pow_left₀ hj0 (by linarith) _
  have he:((j:ℝ)+1)^2*(j:ℝ)^(4*j+2) ≤
      ((j:ℝ)+1)^(4*(j+1)):=by
    calc
      _ ≤ ((j:ℝ)+1)^2*((j:ℝ)+1)^(4*j+2):=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _:=by rw [← pow_add]; congr 1; omega
  have hh:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg hQ j)) hP
  simpa only [mrtBandUpper,mrtBandLower,Real.log_exp,
    Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_assoc] using hh
theorem Zgv {η P Q:ℝ} (hη:0 ≤ η)
    (j:ℕ) (hj:1 ≤ j) (hP:0 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:4096*(Real.log (Real.log Q)+1) ≤ η*Real.log P) :
    32*((j:ℝ)+1)^2 *
        (Real.log (Real.log (mrtBandUpper Q (j+1)))+1) ≤
      η*Real.log (mrtBandLower P Q j):=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  have hl:0 ≤ Real.log (Real.log Q)+1:=by
    linarith [Real.log_nonneg hQ]
  have hu:=Zcu Q (j+1) (by omega) hQ
  simp only [Nat.cast_add,Nat.cast_one] at hu
  have hp:((j:ℝ)+1)^4 ≤ 16*(j:ℝ)^4:=by
    calc
      _ ≤ (2*(j:ℝ))^4:=pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _:=by ring
  calc
    _ ≤ 32*((j:ℝ)+1)^2 *
        (8*((j:ℝ)+1)^2*(Real.log (Real.log Q)+1)):=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 256*((j:ℝ)+1)^4*(Real.log (Real.log Q)+1):=by ring
    _ ≤ 4096*(j:ℝ)^4*(Real.log (Real.log Q)+1):=by
      nlinarith [mul_le_mul_of_nonneg_right hp hl]
    _ = (j:ℝ)^4*(4096*(Real.log (Real.log Q)+1)):=by ring
    _ ≤ (j:ℝ)^4*(η*Real.log P):=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = η*((j:ℝ)^4*Real.log P):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left
      (Zcv P Q j hj hP hQ) hη
theorem Zgw {η P Q:ℝ} (hη:0 ≤ η)
    (j:ℕ) (hj:1 ≤ j) (hP:0 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:16 ≤ η*Real.log P) :
    8*((j:ℝ)+1)^2*(Real.log (mrtBandUpper Q j)+Real.log 2) ≤
      η*Real.log (mrtBandLower P Q (j+1)):=by
  have hy:1 ≤ Real.log (mrtBandUpper Q j):=by
    have hh:=Zbi Q j hj hQ
    exact (show (1:ℝ) ≤ j by exact_mod_cast hj).trans hh
  have hlog2:Real.log 2 ≤ 1:=by
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
  have hp:=mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ ((j:ℝ)+1)^2*Real.log (mrtBandUpper Q j) by positivity)
  calc
    _ ≤ 16*((j:ℝ)+1)^2*Real.log (mrtBandUpper Q j):=by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤
        Real.log (mrtBandUpper Q j) by linarith)
        (show 0 ≤ 8*((j:ℝ)+1)^2 by positivity)]
    _ ≤ η*(((j:ℝ)+1)^2*Real.log (mrtBandUpper Q j)*Real.log P):=by
      nlinarith
    _ ≤ _:=mul_le_mul_of_nonneg_left
      (Zgu P Q j hP (by linarith)) hη
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
theorem Zgx {η P Q Y u τ:ℝ}
    (hη:0 ≤ η) (hη' : η ≤ 1/6) (j:ℕ)
    (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hYlo:Real.exp (-1)*mrtBandLower P Q (j+1) ≤ Y)
    (hYhi:Y ≤ mrtBandUpper Q (j+1))
    (hulo:Real.exp (-1)*mrtBandLower P Q (j+2) ≤ u)
    (huhi:u ≤ mrtBandUpper Q (j+2)) (hτ:0 ≤ τ) :
    Real.exp (-2*Zab η (j+1)*Real.log u) *
        (τ+(2:ℝ)^(Zad ⌈Y⌉₊ u+1) * ⌈Y⌉₊) *
        ((Zad ⌈Y⌉₊ u).factorial:ℝ)^2 /
        Real.exp (-Zab η j*Real.log Y) ^
          (2*Zad ⌈Y⌉₊ u) ≤
      (τ+1)*Real.exp (-η*Real.log u/(2*((j:ℝ)+2)^2)):=by
  have hP0:0 ≤ Real.log P:=by linarith
  have hbase (k:ℕ) (hk:1 ≤ k) :
      2 ≤ Real.log (mrtBandLower P Q k):=by
    have hk1:(1:ℝ) ≤ k:=by exact_mod_cast hk
    have hh:=Zcv P Q k hk hP0 hQ
    have hp:1 ≤ (k:ℝ)^4:=one_le_pow₀ hk1
    have hp2:(2:ℝ) ≤ (k:ℝ)^4*Real.log P:=by
      have hmul:=mul_le_mul hp hP (by norm_num:(0:ℝ) ≤ 2) (by positivity)
      norm_num at hmul
      exact hmul
    exact hp2.trans hh
  have hY0:0 < Y:=(mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hYlo
  have hu0:0 < u:=(mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hulo
  have hlogYlo:Real.log (mrtBandLower P Q (j+1)) - 1 ≤ Real.log Y:=by
    have hh:=Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hYlo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp] at hh
    change -1+Real.log (mrtBandLower P Q (j+1)) ≤ Real.log Y at hh
    linarith
  have hlogulo:Real.log (mrtBandLower P Q (j+2)) - 1 ≤ Real.log u:=by
    have hh:=Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hulo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp] at hh
    change -1+Real.log (mrtBandLower P Q (j+2)) ≤ Real.log u at hh
    linarith
  have hybase:=hbase (j+1) (by omega)
  have hubase:=hbase (j+2) (by omega)
  have hlogY:1 ≤ Real.log Y:=by linarith
  have hlogu:1 ≤ Real.log u:=by linarith
  have hYhalf:Real.log (mrtBandLower P Q (j+1))/2 ≤ Real.log Y:=by linarith
  have huhalf:Real.log (mrtBandLower P Q (j+2))/2 ≤ Real.log u:=by linarith
  have hY1:1 < Y:=(Real.log_pos_iff hY0.le).mp (by linarith)
  have hlogYhi:Real.log Y ≤ Real.log (mrtBandUpper Q (j+1)):=
    Real.log_le_log hY0 hYhi
  have hloguhi:Real.log u ≤ Real.log (mrtBandUpper Q (j+2)):=
    Real.log_le_log hu0 huhi
  have hhalfBudget:4096*(Real.log (Real.log Q)+1) ≤ (η/2)*Real.log P:=by
    linarith
  have hsep0:=Zgv (show 0 ≤ η/2 by positivity)
    (j+1) (by omega) hP0 hQ hhalfBudget
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_assoc,show 1+1 = 2 by decide] at hsep0
  have hsep:32*((j:ℝ)+2)^2*(Real.log (Real.log u)+1) ≤
      η*Real.log Y:=by
    calc
      _ ≤ 32*((j:ℝ)+2)^2 *
          (Real.log (Real.log (mrtBandUpper Q (j+2)))+1):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (Real.log_le_log (by linarith) hloguhi) le_rfl
      _ ≤ (η/2)*Real.log (mrtBandLower P Q (j+1)):=by
        convert! hsep0 using 1
        ring
      _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_left hYhalf hη]
  have h16:16 ≤ (η/2)*Real.log P:=by
    have hl:=Real.log_nonneg hQ
    linarith
  have hsize0:=Zgw (show 0 ≤ η/2 by positivity)
    (j+1) (by omega) hP0 hQ h16
  simp only [Nat.add_assoc,show (1:ℕ)+1 = 2 by decide,
    Nat.cast_add,Nat.cast_one] at hsize0
  have hsize:8*((j:ℝ)+2)^2*(Real.log Y+Real.log 2) ≤
      η*Real.log u:=by
    calc
      _ ≤ 8*((j:ℝ)+2)^2 *
          (Real.log (mrtBandUpper Q (j+1))+Real.log 2):=
        mul_le_mul_of_nonneg_left (add_le_add hlogYhi le_rfl) (by positivity)
      _ ≤ (η/2)*Real.log (mrtBandLower P Q (j+2)):=by
        convert! hsize0 using 1
        ring
      _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_left huhalf hη]
  have hc:=Zbu hY1
  have hYu:Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u:=by
    have hmult:1 ≤ 8*((j:ℝ)+2)^2:=by
      have hj0:(0:ℝ) ≤ j:=Nat.cast_nonneg j
      nlinarith [sq_nonneg (j:ℝ)]
    have hlog2:0 ≤ Real.log 2:=Real.log_nonneg (by norm_num)
    have hh:=le_mul_of_one_le_left
      (show 0 ≤ Real.log Y+Real.log 2 by linarith) hmult
    have he:η*Real.log u ≤ Real.log u:=
      mul_le_of_le_one_left (by linarith) (by linarith)
    exact hc.2.2.2.trans (hh.trans (hsize.trans he))
  exact Zgt hη hη' j hY1 hlogY hYu hu0 hτ hsep hsize
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma Zgy {β H:ℝ} (hβ:0 < β) (hH:0 < H) (m n:ℕ) :
    (∑ k ∈ Icc m n,Real.exp (-β*(k:ℝ)/H)) ≤
      Real.exp (-β*(m:ℝ)/H)/(1 - Real.exp (-β/H)):=by
  let q:=Real.exp (-β/H)
  have hq0:0 ≤ q:=(Real.exp_pos _).le
  have hq1:q < 1:=by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by linarith : -β < 0) hH
  have he (k:ℕ):Real.exp (-β*(k:ℝ)/H) = q^k:=by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hs:Icc m n = Ico m (n+1):=by
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  simp_rw [he]
  rw [hs]
  exact geom_sum_Ico_le_of_lt_one hq0 hq1
lemma Zgz {x:ℝ} (hx:0 < x) (hx1:x ≤ 1) :
    1/(1 - Real.exp (-x)) ≤ 2/x:=by
  have hex:1+x ≤ Real.exp x:=by linarith [Real.add_one_le_exp x]
  have hinv:Real.exp (-x) ≤ 1/(1+x):=by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) hex
  have hgap:x/2 ≤ 1 - Real.exp (-x):=by
    calc
      _ ≤ x/(1+x):=div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
      _ = 1 - 1/(1+x):=by
        field_simp [show (1:ℝ)+x ≠ 0 by positivity]
        ring
      _ ≤ _:=sub_le_sub_left hinv 1
  calc
    _ ≤ 1/(x/2):=one_div_le_one_div_of_le (by positivity) hgap
    _ = _:=by ring
theorem Zcw {β H P:ℝ}
    (hβ:0 < β) (hH:0 < H) (hβH:β ≤ H) (hP:1 ≤ P) (n:ℕ) :
    (∑ k ∈ Icc ⌊H*Real.log P⌋₊ n,Real.exp (-β*(k:ℝ)/H)) ≤
      (2*Real.exp 1*H/β)*P^(-β):=by
  have hP0:0 < P:=zero_lt_one.trans_le hP
  let m:ℕ:=⌊H*Real.log P⌋₊
  have hfloor:H*Real.log P < (m:ℝ)+1:=Nat.lt_floor_add_one _
  have hbase : -β*(m:ℝ)/H ≤ -β*Real.log P+β/H:=by
    apply (div_le_iff₀ hH).mpr
    have hh:=mul_le_mul_of_nonneg_left hfloor.le hβ.le
    field_simp [hH.ne']
    nlinarith
  have hpower:Real.exp (-β*(m:ℝ)/H) ≤ Real.exp 1*P^(-β):=by
    calc
      _ ≤ Real.exp (-β*Real.log P+β/H):=Real.exp_le_exp.mpr hbase
      _ = Real.exp (β/H)*P^(-β):=by
        rw [Real.exp_add,Real.rpow_def_of_pos hP0]
        rw [show -β*Real.log P = Real.log P*(-β) by ring,mul_comm]
      _ ≤ _:=mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((div_le_one hH).mpr hβH)) (Real.rpow_nonneg hP0.le _)
  have hgap:0 < 1 - Real.exp (-β/H):=sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith : -β < 0) hH))
  have hden:1/(1 - Real.exp (-β/H)) ≤ 2/(β/H):=by
    simpa only [neg_div] using Zgz (div_pos hβ hH)
      ((div_le_one hH).mpr hβH)
  calc
    _ ≤ Real.exp (-β*(m:ℝ)/H)/(1 - Real.exp (-β/H)):=
      Zgy hβ hH m n
    _ ≤ (Real.exp 1*P^(-β))*(2/(β/H)):=by
      rw [div_eq_mul_inv,← one_div]
      exact mul_le_mul hpower hden (le_of_lt (one_div_pos.mpr hgap)) (by positivity)
    _ = _:=by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def ZaU (H:ℝ) (p:ℕ):ℕ:=
  ⌊H*Real.log (p:ℝ)⌋₊
noncomputable def Zak (H:ℝ) (k:ℕ):ℝ:=
  Real.exp ((k:ℝ)/H)
lemma ZgA {H:ℝ} (hH:0 < H) {p:ℕ} (hp:1 ≤ p) :
    Zak H (ZaU H p) ≤ (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (1/H)*Zak H (ZaU H p):=by
  have hp1:(1:ℝ) ≤ p:=by exact_mod_cast hp
  have hp0:(0:ℝ) < p:=zero_lt_one.trans_le hp1
  have hlo:(ZaU H p:ℝ) ≤ H*Real.log p:=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hp1))
  have hhi:H*Real.log p < (ZaU H p:ℝ)+1:=Nat.lt_floor_add_one _
  constructor
  · calc
      _ ≤ Real.exp (Real.log p):=Real.exp_le_exp.mpr
        ((div_le_iff₀ hH).mpr (by nlinarith))
      _ = _:=Real.exp_log hp0
  · calc
      (p:ℝ) = Real.exp (Real.log p):=(Real.exp_log hp0).symm
      _ ≤ Real.exp (1/H+(ZaU H p:ℝ)/H):=by
        apply Real.exp_le_exp.mpr
        rw [← add_div]
        apply (le_div_iff₀ hH).mpr
        nlinarith
      _ = _:=by rw [Real.exp_add]; rfl
lemma ZgB {H P Q:ℝ} (hH:0 ≤ H)
    (hP:0 < P) {p:ℕ} (hp:P ≤ p) (hq:(p:ℝ) ≤ Q) :
    ZaU H p ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊:=by
  have hp0:(0:ℝ) < p:=hP.trans_le hp
  apply mem_Icc.mpr
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP hp) hH)
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hq) hH)
lemma ZbF {H:ℝ} (hH:2 ≤ H) :
    1 ≤ Real.exp (1/H) ∧ Real.exp (1/H) ≤ 2 ∧
      Real.exp (1/H) - 1 ≤ 2/H:=by
  have hH0:0 < H:=by linarith
  have hi0:(0:ℝ) ≤ 1/H:=by positivity
  have hi:(1:ℝ)/H ≤ 1/2:=one_div_le_one_div_of_le (by norm_num) hH
  have he:=Real.exp_bound' hi0 (show (1:ℝ)/H ≤ 1 by linarith) (n:=1) (by norm_num)
  norm_num at he
  have he' : Real.exp (1/H) ≤ 1+(1/H)*2:=by simpa only [one_div] using he
  refine ⟨Real.one_le_exp hi0,?_,?_⟩
  · nlinarith [he']
  · simpa only [div_eq_mul_inv,one_mul] using
      (show Real.exp (1/H) - 1 ≤ 2*(1/H) by linarith [he'])
lemma ZbG {H Q:ℝ} (hH:0 < H) (hQ:1 ≤ Q)
    {k:ℕ} (hk:k ≤ ⌊H*Real.log Q⌋₊):Zak H k ≤ Q:=by
  have hQ0:0 < Q:=zero_lt_one.trans_le hQ
  have hf:(⌊H*Real.log Q⌋₊ : ℝ) ≤ H*Real.log Q:=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hQ))
  have hkR:(k:ℝ) ≤ ⌊H*Real.log Q⌋₊:=by exact_mod_cast hk
  calc
    _ ≤ Real.exp (Real.log Q):=Real.exp_le_exp.mpr
      ((div_le_iff₀ hH).mpr (by nlinarith))
    _ = _:=Real.exp_log hQ0
theorem ZgC {β H P Q N T:ℝ}
    (hβ:0 < β) (hH:0 < H) (hβH:β ≤ H)
    (hP:1 ≤ P) (hQ:1 ≤ Q) (hN:0 < N) (hT:0 ≤ T) :
    (∑ k ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊,
      Real.exp (-β*(k:ℝ)/H)*(T*Zak H k/N+1)) ≤
      ((2*Real.exp 1*H/β)*P^(-β))*(T*Q/N+1):=by
  calc
    _ ≤ ∑ k ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊,
        Real.exp (-β*(k:ℝ)/H)*(T*Q/N+1):=by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ZbG hH hQ (mem_Icc.mp hk).2) hT)
        hN.le
    _ = (∑ k ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊,
        Real.exp (-β*(k:ℝ)/H))*(T*Q/N+1):=(sum_mul _ _ _).symm
    _ ≤ _:=mul_le_mul_of_nonneg_right
      (Zcw hβ hH hβH hP _) (by positivity)
lemma ZbH {H Q P:ℝ} (hH:0 ≤ H) (hQ:1 ≤ Q) :
    ((Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊).card:ℝ) ≤ H*Real.log Q+1:=by
  have hc:(Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊).card ≤ ⌊H*Real.log Q⌋₊ + 1:=by
    rw [Nat.card_Icc]
    omega
  have hf:(⌊H*Real.log Q⌋₊ : ℝ) ≤ H*Real.log Q:=
    Nat.floor_le (mul_nonneg hH (Real.log_nonneg hQ))
  have hcR:((Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊).card:ℝ) ≤
      (⌊H*Real.log Q⌋₊ : ℝ)+1:=by exact_mod_cast hc
  linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
lemma Zcx {H P:ℝ} (hH:1 ≤ H) (hP:0 < P)
    {k:ℕ} (hk : ⌊H*Real.log P⌋₊ ≤ k) :
    Real.exp (-1)*P ≤ Zak H k:=by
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
lemma Zcy {H P Q:ℝ} (hH:1 ≤ H) (hP:0 < P) (hQ:1 ≤ Q)
    {k:ℕ} (hk:k ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊) :
    Real.exp (-1)*P ≤ Zak H k ∧ Zak H k ≤ Q:=
  ⟨Zcx hH hP (mem_Icc.mp hk).1,
    ZbG (by linarith) hQ (mem_Icc.mp hk).2⟩
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def ZaV (η:ℝ) (j:ℕ) (τ Y u:ℝ):ℝ:=
  Real.exp (-Zab η (j+1)*Real.log u)^2 *
    ((16*Real.exp 10 *
      (τ+(2:ℝ)^(Zad ⌈Y⌉₊ u+1) * ⌈Y⌉₊) *
        ((Zad ⌈Y⌉₊ u).factorial:ℝ)^2) /
      Real.exp (-Zab η j*Real.log Y) ^
        (2*Zad ⌈Y⌉₊ u))
lemma ZgD {η P Q Y u τ:ℝ}
    (hη:0 ≤ η) (hη' : η ≤ 1/6) (j:ℕ)
    (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hYlo:Real.exp (-1)*mrtBandLower P Q (j+1) ≤ Y)
    (hYhi:Y ≤ mrtBandUpper Q (j+1))
    (hulo:Real.exp (-1)*mrtBandLower P Q (j+2) ≤ u)
    (huhi:u ≤ mrtBandUpper Q (j+2)) (hτ:0 ≤ τ) :
    ZaV η j τ Y u ≤ 16*Real.exp 10*(τ+1) *
      Real.exp (-η*Real.log u/(2*((j:ℝ)+2)^2)):=by
  have he:Real.exp (-Zab η (j+1)*Real.log u)^2 =
      Real.exp (-2*Zab η (j+1)*Real.log u):=by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hb:=mul_le_mul_of_nonneg_left
    (Zgx hη hη' j hP hQ hbudget hYlo hYhi hulo huhi hτ)
    (show 0 ≤ 16*Real.exp 10 by positivity)
  unfold ZaV
  rw [he]
  convert! hb using 1 <;> ring
theorem ZgE {β κ:Type*} (B:Finset β) (K:Finset κ)
    (Y:β → ℝ) (u:κ → ℝ) {η P Q τ:ℝ}
    (hη:0 ≤ η) (hη' : η ≤ 1/6) (j:ℕ)
    (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hY : ∀ b ∈ B,Real.exp (-1)*mrtBandLower P Q (j+1) ≤ Y b ∧
      Y b ≤ mrtBandUpper Q (j+1))
    (hu : ∀ k ∈ K,Real.exp (-1)*mrtBandLower P Q (j+2) ≤ u k ∧
      u k ≤ mrtBandUpper Q (j+2)) (hτ:0 ≤ τ) :
    2 * ∑ b ∈ B,(K.card:ℝ) * ∑ k ∈ K,ZaV η j τ (Y b) (u k) ≤
      32*Real.exp 10*(τ+1)*B.card*K.card *
        ∑ k ∈ K,Real.exp (-η*Real.log (u k)/(2*((j:ℝ)+2)^2)):=by
  have hb (b:β) (hmem:b ∈ B) :
      (K.card:ℝ) * ∑ k ∈ K,ZaV η j τ (Y b) (u k) ≤
      (K.card:ℝ)*(16*Real.exp 10*(τ+1) *
        ∑ k ∈ K,Real.exp (-η*Real.log (u k)/(2*((j:ℝ)+2)^2))):=by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    exact ZgD hη hη' j hP hQ hbudget
      (hY b hmem).1 (hY b hmem).2 (hu k hk).1 (hu k hk).2 hτ
  calc
    _ ≤ 2 * ∑ b ∈ B,(K.card:ℝ)*(16*Real.exp 10*(τ+1) *
        ∑ k ∈ K,Real.exp (-η*Real.log (u k)/(2*((j:ℝ)+2)^2))):=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by norm_num)
    _ = _:=by rw [sum_const,nsmul_eq_mul]; ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtLogBins (H P Q:ℝ):Finset ℕ:=
  Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊
theorem ZgF {η P Q τ H₀ H₁:ℝ}
    (hη:0 < η) (hη' : η ≤ 1/6) (j:ℕ)
    (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH₀:2 ≤ H₀) (hH₁:2 ≤ H₁) (hτ:0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins H₀ (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1)),
      ((mrtLogBins H₁ (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))).card:ℝ) *
        ∑ k ∈ mrtLogBins H₁ (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2)),
          ZaV η j τ (Zak H₀ b) (Zak H₁ k) ≤
      64*Real.exp 11*(τ+1) *
        (H₀*Real.log (mrtBandUpper Q (j+1))+1) *
        (H₁*Real.log (mrtBandUpper Q (j+2))+1) *
        (H₁/(η/(2*((j:ℝ)+2)^2))) *
        (mrtBandLower P Q (j+2))^(-(η/(2*((j:ℝ)+2)^2))):=by
  let B:=mrtLogBins H₀ (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  let K:=mrtLogBins H₁ (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))
  let β:ℝ:=η/(2*((j:ℝ)+2)^2)
  have hβ:0 < β:=by dsimp [β]; positivity
  have hβH:β ≤ H₁:=by
    have hj0:(0:ℝ) ≤ j:=Nat.cast_nonneg j
    have hd:1 ≤ 2*((j:ℝ)+2)^2:=by nlinarith [sq_nonneg (j:ℝ)]
    have hh:=div_le_self hη.le hd
    dsimp [β]
    linarith
  have hUpper (k:ℕ):1 ≤ mrtBandUpper Q (k+1):=by
    apply Real.one_le_exp
    have hk:(0:ℝ) ≤ (k+1:ℕ):=Nat.cast_nonneg _
    exact mul_nonneg (pow_nonneg hk _) (pow_nonneg (by linarith:0 ≤ Real.log Q) _)
  have hLower (k:ℕ):1 ≤ mrtBandLower P Q (k+1):=by
    apply Real.one_le_exp
    positivity
  have hU₂:1 ≤ mrtBandUpper Q (j+2):=by
    simpa only [Nat.add_assoc] using hUpper (j+1)
  have hL₂:1 ≤ mrtBandLower P Q (j+2):=by
    simpa only [Nat.add_assoc] using hLower (j+1)
  have hcB:=ZbH (P:=mrtBandLower P Q (j+1))
    (by linarith:0 ≤ H₀) (hUpper j)
  have hcK:=ZbH (P:=mrtBandLower P Q (j+2))
    (by linarith:0 ≤ H₁) hU₂
  have hh:=ZgE B K (Zak H₀) (Zak H₁)
    hη.le hη' j hP hQ hbudget
    (fun b hb => Zcy (by linarith) (Real.exp_pos _) (hUpper j) hb)
    (fun k hk => Zcy (by linarith) (Real.exp_pos _) hU₂ hk) hτ
  have hs:=Zcw hβ (by linarith:0 < H₁)
    hβH hL₂ ⌊H₁*Real.log (mrtBandUpper Q (j+2))⌋₊
  have he (k:ℕ) :
      -η*Real.log (Zak H₁ k)/(2*((j:ℝ)+2)^2) =
        -β*(k:ℝ)/H₁:=by
    simp only [Zak,Real.log_exp]
    dsimp [β]
    ring
  simp_rw [he] at hh
  apply hh.trans
  have hnB:0 ≤ H₀*Real.log (mrtBandUpper Q (j+1))+1:=
    (Nat.cast_nonneg B.card).trans hcB
  have hnK:0 ≤ H₁*Real.log (mrtBandUpper Q (j+2))+1:=
    (Nat.cast_nonneg K.card).trans hcK
  calc
    _ ≤ 32*Real.exp 10*(τ+1) *
        (H₀*Real.log (mrtBandUpper Q (j+1))+1) *
        (H₁*Real.log (mrtBandUpper Q (j+2))+1) *
        ((2*Real.exp 1*H₁/β)*(mrtBandLower P Q (j+2))^(-β)):=by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hcB (by positivity)
        · exact hcK
        · exact Nat.cast_nonneg K.card
        · positivity
      · exact hs
      · exact sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      · positivity
    _ = _:=by
      rw [show Real.exp 11 = Real.exp 10*Real.exp 1 by rw [← Real.exp_add]; norm_num]
      dsimp [β]
      ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def Zae (P Q η:ℝ):ℝ:=
  Real.exp ((1/6 - η)*Real.log P - (1/3)*Real.log (Real.log Q))
noncomputable def mrtResolution (P Q η:ℝ) (j:ℕ):ℝ:=
  (j:ℝ)^2*Zae P Q η
lemma Zbj (P Q η:ℝ):0 < Zae P Q η:=
  Real.exp_pos _
lemma ZgG (P Q η:ℝ):mrtResolution P Q η 1 = Zae P Q η:=by
  simp [mrtResolution]
lemma Zcz (P Q η:ℝ) {j:ℕ} (hj:1 ≤ j) :
    0 < mrtResolution P Q η j:=by
  have hj0:(0:ℝ) < j:=by exact_mod_cast (show 0 < j by omega)
  exact mul_pos (sq_pos_of_pos hj0) (Zbj P Q η)
lemma ZgH {P Q η:ℝ} (hP:1 ≤ P)
    (hQ:1 ≤ Real.log Q) (hη:0 ≤ η):Zae P Q η ≤ P:=by
  have hp0:0 < P:=by linarith
  have hlp:=Real.log_nonneg hP
  have hlq:=Real.log_nonneg hQ
  have he:(1/6 - η)*Real.log P - (1/3)*Real.log (Real.log Q) ≤
      Real.log P:=by nlinarith [mul_nonneg hη hlp]
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hp0)
lemma ZcA {P Q η:ℝ} (hP:1 ≤ P)
    (hQ:1 ≤ Real.log Q) (hη:0 ≤ η) (j:ℕ) :
    mrtResolution P Q η j ≤ (j:ℝ)^2*P:=
  mul_le_mul_of_nonneg_left (ZgH hP hQ hη) (sq_nonneg _)
lemma ZgI (P Q η:ℝ) (hQ:1 < Q) :
    Zae P Q η^3*Real.log Q *
        Real.exp (-2*Zab η 0*Real.log P) = 1:=by
  have hq:0 < Real.log Q:=Real.log_pos hQ
  unfold Zae
  rw [← Real.exp_nat_mul]
  have he:(3:ℝ)*((1/6 - η)*Real.log P -
      (1/3)*Real.log (Real.log Q))+Real.log (Real.log Q) +
      (-2*Zab η 0*Real.log P) = 0:=by
    rw [ZbE]
    ring
  calc
    _ = Real.exp (3*((1/6 - η)*Real.log P -
          (1/3)*Real.log (Real.log Q)))*Real.exp (Real.log (Real.log Q)) *
        Real.exp (-2*Zab η 0*Real.log P):=by
      rw [Real.exp_log hq]
      norm_num
    _ = Real.exp (3*((1/6 - η)*Real.log P -
          (1/3)*Real.log (Real.log Q))+Real.log (Real.log Q) +
          (-2*Zab η 0*Real.log P)):=by
      rw [Real.exp_add,Real.exp_add]
    _ = 1:=by rw [he,Real.exp_zero]
lemma ZgJ (P Q η:ℝ) (hQ:1 < Q) :
    Zae P Q η^2*Real.log Q *
        Real.exp (-2*Zab η 0*Real.log P) =
      (Zae P Q η)⁻¹:=by
  have hh:=ZgI P Q η hQ
  have hH:=Zbj P Q η
  rw [← one_div]
  apply (eq_div_iff hH.ne').mpr
  convert! hh using 1
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
theorem ZgK {η P Q N T:ℝ}
    (hη:0 ≤ η) (hη' : η ≤ 1/12) (hP:1 ≤ P) (hQ0:0 < Q) (hQ:1 ≤ Real.log Q)
    (hH:2 ≤ Zae P Q η) (hN:0 < N) (hT:0 ≤ T) :
    64*Real.exp 1*((mrtLogBins (Zae P Q η) P Q).card:ℝ) *
        ∑ k ∈ mrtLogBins (Zae P Q η) P Q,
          (Real.exp (-Zab η 0 *
              Real.log (Zak (Zae P Q η) k)))^2 *
            (T*Zak (Zae P Q η) k/N+1) ≤
      1024*Real.exp 2*(T*Q/N+1)*(Zae P Q η)⁻¹:=by
  let H:=Zae P Q η
  let β:=2*Zab η 0
  have hβ:1/4 ≤ β:=by
    dsimp [β]
    rw [ZbE]
    linarith
  have hβ' : β ≤ 1/2:=by
    dsimp [β]
    rw [ZbE]
    linarith
  have hH0:0 < H:=Zbj P Q η
  have hQ1:1 < Q:=by
    have hh:1 < Real.exp (Real.log Q):=Real.one_lt_exp_iff.mpr (by linarith)
    simpa only [Real.exp_log hQ0] using hh
  have he (k:ℕ) :
      (Real.exp (-Zab η 0*Real.log (Zak H k)))^2 =
        Real.exp (-β*(k:ℝ)/H):=by
    rw [← Real.exp_nat_mul]
    simp only [Zak,Real.log_exp]
    dsimp [β]
    congr 1
    ring
  dsimp only [H] at he
  simp_rw [he]
  have hs:=ZgC (by linarith:0 < β) hH0
    (by dsimp [H]; linarith:β ≤ H) hP hQ1.le hN hT
  have hc:=ZbH (P:=P) hH0.le hQ1.le
  have hc' : ((mrtLogBins H P Q).card:ℝ) ≤ 2*H*Real.log Q:=by
    have hh:1 ≤ H*Real.log Q:=by dsimp [H]; nlinarith
    change ((Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊).card:ℝ) ≤ _
    linarith
  have hi:1/β ≤ 4:=(div_le_iff₀ (by linarith:0 < β)).mpr (by linarith)
  have hbalance:H^2*Real.log Q*P^(-β) = H⁻¹:=by
    rw [Real.rpow_def_of_pos (by linarith:0 < P)]
    dsimp [β,H]
    rw [show Real.log P * -(2*Zab η 0) =
      -2*Zab η 0*Real.log P by ring]
    exact ZgJ P Q η hQ1
  calc
    _ ≤ 64*Real.exp 1*(2*H*Real.log Q) *
        (((2*Real.exp 1*H/β)*P^(-β))*(T*Q/N+1)):=by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hc' (by positivity)
      · exact hs
      · exact sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le
          (by unfold Zak; positivity))
      · positivity
    _ = 256*Real.exp 2*(T*Q/N+1) *
        (H^2*Real.log Q*P^(-β))*(1/β):=by
      rw [show Real.exp 2 = Real.exp 1*Real.exp 1 by rw [← Real.exp_add]; norm_num]
      ring
    _ ≤ 256*Real.exp 2*(T*Q/N+1)*H⁻¹*4:=by
      rw [hbalance]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _:=by dsimp [H]; ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma ZgL (P Q:ℝ) (k:ℕ) (hk:2 ≤ k)
    (hP:0 ≤ Real.log P) (hQ:1 ≤ Real.log Q) :
    (k:ℝ)^8*Real.log Q*Real.log P ≤
      Real.log (mrtBandLower P Q k):=by
  have hk1:(1:ℝ) ≤ k:=by exact_mod_cast (show 1 ≤ k by omega)
  have hpow:(k:ℝ)^8 ≤ (k:ℝ)^(4*k):=
    pow_le_pow_right₀ hk1 (by omega)
  have hq:Real.log Q ≤ Real.log Q^(k - 1):=by
    simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ k - 1 by omega)
  simp only [mrtBandLower,Real.log_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hpow hq (by linarith) (by positivity)) hP
theorem ZgM {η P Q:ℝ} (hη:0 ≤ η)
    (k:ℕ) (hk:2 ≤ k) (hP:0 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:8192 ≤ η*Real.log Q) :
    2048*(k:ℝ)^6*Real.log P ≤
      η*Real.log (mrtBandLower P Q k)/(4*(k:ℝ)^2):=by
  have hk0:(0:ℝ) < k:=by exact_mod_cast (show 0 < k by omega)
  have h1:=mul_le_mul_of_nonneg_left (ZgL P Q k hk hP hQ) hη
  have h2:=mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ (k:ℝ)^8*Real.log P by positivity)
  apply (le_div_iff₀ (by positivity:0 < 4*(k:ℝ)^2)).mpr
  have he:(2048*(k:ℝ)^6*Real.log P)*(4*(k:ℝ)^2) =
      8192*(k:ℝ)^8*Real.log P:=by ring
  rw [he]
  nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma ZcB {Q:ℝ} (hQ:1 ≤ Real.log Q)
    {i k:ℕ} (hi:1 ≤ i) (hik:i ≤ k) :
    Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q k):=by
  have hi0:(0:ℝ) ≤ i:=Nat.cast_nonneg _
  have hk1:(1:ℝ) ≤ k:=by exact_mod_cast (hi.trans hik)
  have hik' : (i:ℝ) ≤ k:=by exact_mod_cast hik
  simp only [mrtBandUpper,Real.log_exp]
  apply mul_le_mul
  · exact (pow_le_pow_left₀ hi0 hik' _).trans
      (pow_le_pow_right₀ hk1 (by omega))
  · exact pow_le_pow_right₀ hQ hik
  · positivity
  · positivity
lemma ZgN {P L η k:ℝ}
    (hk:2 ≤ k) (hP0:0 < P) (hP:2 ≤ Real.log P) (hL:1 ≤ L) (hη:0 < η)
    (hlogL:Real.log L ≤ 8*k^2*Real.log P)
    (hinv:η⁻¹ ≤ Real.log P) :
    512*Real.exp 11*k^8*P^3*L^2/η ≤
      Real.exp (1024*k^2*Real.log P):=by
  have hk0:0 ≤ k:=by linarith
  have hc:(512:ℝ) ≤ Real.exp 512:=by
    linarith [Real.add_one_le_exp (512:ℝ)]
  have hkexp:k^8 ≤ Real.exp (8*k):=by
    have hh:k ≤ Real.exp k:=by linarith [Real.add_one_le_exp k]
    exact (pow_le_pow_left₀ hk0 hh 8).trans_eq (Real.exp_nat_mul k 8).symm
  have hpexp:P^3 = Real.exp (3*Real.log P):=by
    rw [show Real.exp (3*Real.log P) = (Real.exp (Real.log P))^3 by
      simpa using Real.exp_nat_mul (Real.log P) 3,Real.exp_log hP0]
  have hLexp:L^2 ≤ Real.exp (16*k^2*Real.log P):=by
    calc
      L^2 = Real.exp (2*Real.log L):=by
        rw [show Real.exp (2*Real.log L) = (Real.exp (Real.log L))^2 by
          simpa using Real.exp_nat_mul (Real.log L) 2,Real.exp_log (by linarith:0 < L)]
      _ ≤ _:=Real.exp_le_exp.mpr (by nlinarith)
  have hPexp:=hpexp.le
  have hηexp:η⁻¹ ≤ Real.exp (Real.log P):=
    hinv.trans (by linarith [Real.add_one_le_exp (Real.log P)])
  have hk2:k ≤ k^2:=by nlinarith
  have hk2p:k ≤ k^2*Real.log P:=by nlinarith
  have hpp:Real.log P ≤ k^2*Real.log P:=by
    nlinarith [mul_nonneg (show 0 ≤ k^2 - 1 by nlinarith) (by linarith:0 ≤ Real.log P)]
  have hbase:8 ≤ k^2*Real.log P:=by
    nlinarith [mul_nonneg (show 0 ≤ k^2 - 4 by nlinarith) (by linarith:0 ≤ Real.log P - 2)]
  calc
    _ = 512*Real.exp 11*k^8*P^3*L^2*η⁻¹:=by ring
    _ ≤ Real.exp 512*Real.exp 11*Real.exp (8*k) *
        Real.exp (3*Real.log P)*Real.exp (16*k^2*Real.log P) *
        Real.exp (Real.log P):=by gcongr
    _ = Real.exp (523+8*k+4*Real.log P+16*k^2*Real.log P):=by
      simp only [← Real.exp_add]
      congr 1
      ring
    _ ≤ _:=Real.exp_le_exp.mpr (by nlinarith)
theorem ZgO {η P Q:ℝ} (hη:0 < η) (hη' : η ≤ 1/6)
    (k:ℕ) (hk:2 ≤ k) (hP0:0 < P) (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P) :
    64*Real.exp 11 *
        (mrtResolution P Q η (k - 1)*Real.log (mrtBandUpper Q (k - 1))+1) *
        (mrtResolution P Q η k*Real.log (mrtBandUpper Q k)+1) *
        (mrtResolution P Q η k/(η/(2*(k:ℝ)^2))) ≤
      Real.exp (1024*(k:ℝ)^2*Real.log P):=by
  have hk1:(2:ℝ) ≤ k:=by exact_mod_cast hk
  have hP1:1 ≤ P:=(Real.one_lt_exp_iff.mpr (by linarith:0 < Real.log P)).le.trans_eq
    (Real.exp_log hP0)
  have hy:1 ≤ Real.log (Real.log Q)+1:=by linarith [Real.log_nonneg hQ]
  have hpη:1 ≤ η*Real.log P:=by nlinarith
  have hinv:η⁻¹ ≤ Real.log P:=by
    rw [← one_div,div_le_iff₀ hη]
    nlinarith
  have hyP:Real.log (Real.log Q)+1 ≤ Real.log P:=by
    nlinarith [mul_le_mul_of_nonneg_right hη' (by linarith:0 ≤ Real.log P)]
  have hL:1 ≤ Real.log (mrtBandUpper Q k):=
    (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)).trans
      (Zbi Q k (by omega) hQ)
  have hlogL:Real.log (Real.log (mrtBandUpper Q k)) ≤
      8*(k:ℝ)^2*Real.log P:=by
    have hh:=Zcu Q k (by omega) hQ
    have hh':=mul_le_mul_of_nonneg_left hyP (show 0 ≤ 8*(k:ℝ)^2 by positivity)
    linarith
  have hH₁:=ZcA hP1 hQ hη.le k
  have hH₀:mrtResolution P Q η (k - 1) ≤ (k:ℝ)^2*P:=by
    apply (ZcA hP1 hQ hη.le (k - 1)).trans
    gcongr
    exact_mod_cast Nat.sub_le k 1
  have hU:=ZcB hQ (show 1 ≤ k - 1 by omega) (Nat.sub_le k 1)
  have hH₀0:0 ≤ mrtResolution P Q η (k - 1):=(Zcz P Q η (by omega)).le
  have hH₁0:0 ≤ mrtResolution P Q η k:=(Zcz P Q η (by omega)).le
  have hU₀0:0 ≤ Real.log (mrtBandUpper Q (k - 1)):=by
    have hh:=Zbi Q (k - 1) (by omega) hQ
    exact (Nat.cast_nonneg _).trans hh
  have hB:1 ≤ (k:ℝ)^2*P*Real.log (mrtBandUpper Q k):=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hP1) hL
  have hF₀:mrtResolution P Q η (k - 1)*Real.log (mrtBandUpper Q (k - 1))+1 ≤
      2*(k:ℝ)^2*P*Real.log (mrtBandUpper Q k):=by
    have hh:=mul_le_mul hH₀ hU hU₀0 (by positivity:0 ≤ (k:ℝ)^2*P)
    nlinarith
  have hF₁:mrtResolution P Q η k*Real.log (mrtBandUpper Q k)+1 ≤
      2*(k:ℝ)^2*P*Real.log (mrtBandUpper Q k):=by
    have hh:=mul_le_mul_of_nonneg_right hH₁ (by linarith:0 ≤ Real.log (mrtBandUpper Q k))
    nlinarith
  calc
    _ ≤ 64*Real.exp 11 *
        (2*(k:ℝ)^2*P*Real.log (mrtBandUpper Q k)) *
        (2*(k:ℝ)^2*P*Real.log (mrtBandUpper Q k)) *
        (((k:ℝ)^2*P)/(η/(2*(k:ℝ)^2))):=by gcongr
    _ = 512*Real.exp 11*(k:ℝ)^8*P^3 *
        Real.log (mrtBandUpper Q k)^2/η:=by field_simp; ring
    _ ≤ _:=ZgN hk1 hP0 hP hL hη hlogL hinv
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
lemma ZgP {η P Q:ℝ} (hη:0 < η) (hη' : η ≤ 1/6)
    (k:ℕ) (hk:2 ≤ k) (hP0:0 < P) (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hPQ:Real.log P ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P) :
    (64*Real.exp 11 *
        (mrtResolution P Q η (k - 1)*Real.log (mrtBandUpper Q (k - 1))+1) *
        (mrtResolution P Q η k*Real.log (mrtBandUpper Q k)+1) *
        (mrtResolution P Q η k/(η/(2*(k:ℝ)^2)))) *
        (mrtBandLower P Q k)^(-(η/(2*(k:ℝ)^2))) ≤
      P⁻¹*((k:ℝ)^2)⁻¹:=by
  have hk0:(0:ℝ) < k:=by exact_mod_cast (show 0 < k by omega)
  have hk1:(1:ℝ) ≤ k:=by exact_mod_cast (show 1 ≤ k by omega)
  have hy:1 ≤ Real.log (Real.log Q)+1:=by linarith [Real.log_nonneg hQ]
  have hηQ:8192 ≤ η*Real.log Q:=by
    have hh:=mul_le_mul_of_nonneg_left hPQ hη.le
    nlinarith
  have hlarge:=ZgM (P:=P) (Q:=Q) hη.le k hk
    (by linarith) hQ hηQ
  have hkpow:(k:ℝ)^2 ≤ (k:ℝ)^6:=pow_le_pow_right₀ hk1 (by norm_num)
  have hkp:(k:ℝ) ≤ (k:ℝ)^2*Real.log P:=by
    have hh:(k:ℝ) ≤ (k:ℝ)^2:=by nlinarith
    nlinarith
  have hpp:Real.log P ≤ (k:ℝ)^2*Real.log P:=by
    have hh:1 ≤ (k:ℝ)^2:=one_le_pow₀ hk1
    nlinarith
  have hlogk:Real.log (k:ℝ) ≤ k:=
    (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hsave:1024*(k:ℝ)^2*Real.log P+Real.log P+2*Real.log (k:ℝ) ≤
      η*Real.log (mrtBandLower P Q k)/(2*(k:ℝ)^2):=by
    have hh:=mul_le_mul_of_nonneg_right hkpow (by linarith:0 ≤ Real.log P)
    have he:η*Real.log (mrtBandLower P Q k)/(2*(k:ℝ)^2) =
        2*(η*Real.log (mrtBandLower P Q k)/(4*(k:ℝ)^2)):=by ring
    rw [he]
    nlinarith
  have hL0:0 < mrtBandLower P Q k:=Real.exp_pos _
  calc
    _ ≤ Real.exp (1024*(k:ℝ)^2*Real.log P) *
        (mrtBandLower P Q k)^(-(η/(2*(k:ℝ)^2))):=
      mul_le_mul_of_nonneg_right (ZgO hη hη' k hk hP0 hP hQ hbudget)
        (Real.rpow_nonneg hL0.le _)
    _ = Real.exp (1024*(k:ℝ)^2*Real.log P -
        η*Real.log (mrtBandLower P Q k)/(2*(k:ℝ)^2)):=by
      rw [Real.rpow_def_of_pos hL0,← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-Real.log P - 2*Real.log (k:ℝ)):=
      Real.exp_le_exp.mpr (by linarith)
    _ = P⁻¹*((k:ℝ)^2)⁻¹:=by
      rw [Real.exp_sub,Real.exp_neg,Real.exp_log hP0,
        show Real.exp (2*Real.log (k:ℝ)) = (Real.exp (Real.log (k:ℝ)))^2 by
          simpa using Real.exp_nat_mul (Real.log (k:ℝ)) 2,
        Real.exp_log hk0]
      ring
theorem ZgQ {η P Q τ:ℝ}
    (hη:0 < η) (hη' : η ≤ 1/6) (j:ℕ)
    (hP0:0 < P) (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q)
    (hPQ:Real.log P ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH:2 ≤ Zae P Q η) (hτ:0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins (mrtResolution P Q η (j+1))
        (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1)),
      ((mrtLogBins (mrtResolution P Q η (j+2))
        (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))).card:ℝ) *
      ∑ k ∈ mrtLogBins (mrtResolution P Q η (j+2))
        (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2)),
        ZaV η j τ
          (Zak (mrtResolution P Q η (j+1)) b)
          (Zak (mrtResolution P Q η (j+2)) k) ≤
      (τ+1)*P⁻¹*(((j:ℝ)+2)^2)⁻¹:=by
  have hresolution (k:ℕ) (hk:1 ≤ k):2 ≤ mrtResolution P Q η k:=by
    have hk1:(1:ℝ) ≤ k:=by exact_mod_cast hk
    have hpow:1 ≤ (k:ℝ)^2:=one_le_pow₀ hk1
    dsimp [mrtResolution]
    nlinarith [Zbj P Q η]
  have hh:=ZgF hη hη' j hP hQ hbudget
    (hresolution (j+1) (by omega)) (hresolution (j+2) (by omega)) hτ
  apply hh.trans
  have hs:=mul_le_mul_of_nonneg_left
    (ZgP hη hη' (j+2) (by omega) hP0 hP hQ hPQ hbudget)
    (show 0 ≤ τ+1 by linarith)
  have hj:j+2 - 1 = j+1:=by omega
  simp only [hj,Nat.cast_add,Nat.cast_ofNat] at hs
  convert! hs using 1 <;> ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma ZcC (P Q:ℝ) (j:ℕ) (hj:1 ≤ j)
    (hP:2 ≤ P) (hPQ:P ≤ Q) (hlogP:1 < Real.log P) :
    mrtBandUpper Q j < mrtBandLower P Q (j+1):=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  have hlogQ:0 < Real.log Q:=Real.log_pos (by linarith)
  have hpow:(j:ℝ)^(4*j+2) ≤ ((j:ℝ)+1)^(4*(j+1)):=by
    calc
      _ ≤ ((j:ℝ)+1)^(4*j+2):=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _:=pow_le_pow_right₀ (by linarith) (by omega)
  apply Real.exp_lt_exp.mpr
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have hmul:=mul_le_mul_of_nonneg_right hpow (pow_nonneg hlogQ.le j)
  have hp:0 < (j:ℝ)^(4*j+2)*Real.log Q^j:=by positivity
  nlinarith
lemma ZcD (P Q:ℝ) (i j:ℕ) (hi:1 ≤ i) (hij:i ≤ j)
    (hP:2 ≤ P) (hPQ:P ≤ Q) (hlogP:1 < Real.log P) :
    mrtBandLower P Q i ≤ mrtBandLower P Q j:=by
  have hlogQ:1 ≤ Real.log Q:=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  refine Nat.le_induction le_rfl (fun k hk ih => ?_) j hij
  exact ih.trans (((Zba P Q k (hi.trans hk) hP hPQ hlogQ).2).trans
    (ZcC P Q k (hi.trans hk) hP hPQ hlogP).le)
lemma mrt_band_gap (P Q:ℝ) (i j:ℕ) (hi:1 ≤ i) (hij:i < j)
    (hP:2 ≤ P) (hPQ:P ≤ Q) (hlogP:1 < Real.log P) :
    mrtBandUpper Q i < mrtBandLower P Q j:=
  (ZcC P Q i hi hP hPQ hlogP).trans_le
    (ZcD P Q (i+1) j (by omega) (by omega) hP hPQ hlogP)
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
noncomputable def Zaf (P Q η:ℝ):MellinPrimeBands where
  primes j:=mrtPrimeBand (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bins j:=mrtLogBins (mrtResolution P Q η (j+1))
    (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bin j:=ZaU (mrtResolution P Q η (j+1))
  lower j:=Zak (mrtResolution P Q η (j+1))
  resolution j:=Real.exp (1/mrtResolution P Q η (j+1))
  threshold j k:=Real.exp (-Zab η j *
    Real.log (Zak (mrtResolution P Q η (j+1)) k))
lemma ZcE {P Q η:ℝ}
    (hH:2 ≤ Zae P Q η) (j:ℕ) :
    2 ≤ mrtResolution P Q η (j+1):=by
  have hj:(1:ℝ) ≤ (j+1:ℕ):=by exact_mod_cast (show 1 ≤ j+1 by omega)
  have hp:=one_le_pow₀ (n:=2) hj
  unfold mrtResolution
  nlinarith [Zbj P Q η]
lemma ZgR {P Q:ℝ} (hP:2 ≤ P) (hPQ:P ≤ Q)
    (hlogP:1 < Real.log P) (j:ℕ):P ≤ mrtBandLower P Q (j+1):=by
  have hh:=ZcD P Q 1 (j+1) (by omega) (by omega) hP hPQ hlogP
  simpa only [Zcq P Q (by linarith)] using hh
theorem ZgS {P Q η:ℝ} {J N:ℕ}
    (hP:2*Real.exp 1 ≤ P) (hPQ:P ≤ Q)
    (hlogP:1 < Real.log P) (hH:2 ≤ Zae P Q η)
    (hN : ∀ j ∈ range J,2*mrtBandUpper Q (j+1) ≤ N) :
    (Zaf P Q η).Valid J N:=by
  have he:1 ≤ Real.exp 1:=Real.one_le_exp (by norm_num)
  have hP2:2 ≤ P:=by nlinarith
  have hP0:0 < P:=by linarith
  have hlogQ:1 ≤ Real.log Q:=
    hlogP.le.trans (Real.log_le_log hP0 hPQ)
  have hHj (j:ℕ):=ZcE hH j
  have hL (j:ℕ):=ZgR hP2 hPQ hlogP j
  have hU (j:ℕ):1 ≤ mrtBandUpper Q (j+1):=
    (show 1 ≤ (2:ℝ) by norm_num).trans
      ((Zba P Q (j+1) (by omega) hP2 hPQ hlogQ).1.trans
        (Zba P Q (j+1) (by omega) hP2 hPQ hlogQ).2)
  constructor
  · intro j _ p hp
    exact Zbq hp
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro p hpi hpj
    have hip:=Zbh (Real.exp_pos _).le (Real.exp_pos _).le hpi
    have hjp:=Zbh (Real.exp_pos _).le (Real.exp_pos _).le hpj
    change mrtBandLower P Q (i+1) < (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q (i+1) at hip
    change mrtBandLower P Q (j+1) < (p:ℝ) ∧ (p:ℝ) ≤ mrtBandUpper Q (j+1) at hjp
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hh:=mrt_band_gap P Q (i+1) (j+1) (by omega) (by omega) hP2 hPQ hlogP
      linarith
    · have hh:=mrt_band_gap P Q (j+1) (i+1) (by omega) (by omega) hP2 hPQ hlogP
      linarith
  · intro j _ p hp
    have hb:=Zbh (Real.exp_pos _).le (Real.exp_pos _).le hp
    exact ZgB (by linarith [hHj j]) (Real.exp_pos _) hb.1.le hb.2
  · intro j _
    exact (ZbF (hHj j)).1
  · intro j _
    exact (ZbF (hHj j)).2.1
  · intro j _ p hp
    exact ZgA (by linarith [hHj j]) (Zbq hp).one_le
  · intro j _ k hk
    have hh:=Zcx (by linarith [hHj j])
      (Real.exp_pos ((j+1:ℕ)^(4*(j+1))*Real.log Q^j*Real.log P))
      (mem_Icc.mp hk).1
    have heq:Real.exp (-1)*(2*Real.exp 1) = 2:=by
      rw [mul_left_comm,← Real.exp_add]
      norm_num
    calc
      2 = Real.exp (-1)*(2*Real.exp 1):=heq.symm
      _ ≤ Real.exp (-1)*mrtBandLower P Q (j+1):=
        mul_le_mul_of_nonneg_left (hP.trans (hL j)) (Real.exp_pos _).le
      _ ≤ _:=hh
  · intro j hj k hk
    have hh:=ZbG (by linarith [hHj j]) (hU j) (mem_Icc.mp hk).2
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (hN j hj)
  · intro j _ k _
    exact Real.exp_pos _
theorem ZgT {P Q η:ℝ} (N:ℕ) {T:ℝ}
    (hη:0 ≤ η) (hη' : η ≤ 1/12) (hP:1 ≤ P) (hQ0:0 < Q)
    (hQ:1 ≤ Real.log Q) (hH:2 ≤ Zae P Q η)
    (hN:0 < (N:ℝ)) (hT:0 ≤ T) :
    (Zaf P Q η).initialCost N T ≤
      1024*Real.exp 2*(T*Q/N+1)*(Zae P Q η)⁻¹:=by
  simpa only [MellinPrimeBands.initialCost,Zaf,
    Nat.zero_add,ZgG,Zcq P Q (by linarith),
    Zcr Q hQ0] using ZgK hη hη' hP hQ0 hQ hH hN hT
lemma ZgU (P Q η:ℝ) (j N:ℕ) (T:ℝ) :
    (Zaf P Q η).laterCost (j+1) N T =
      2 * ∑ b ∈ mrtLogBins (mrtResolution P Q η (j+1))
        (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1)),
      ((mrtLogBins (mrtResolution P Q η (j+2))
        (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))).card:ℝ) *
        ∑ k ∈ mrtLogBins (mrtResolution P Q η (j+2))
          (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2)),
        ZaV η j (T/N)
          (Zak (mrtResolution P Q η (j+1)) b)
          (Zak (mrtResolution P Q η (j+2)) k):=by
  dsimp only [MellinPrimeBands.laterCost,Zaf]
  simp only [Nat.add_sub_cancel,show j+1+1 = j+2 by omega]
  congr 1
theorem ZgV {P Q η:ℝ} (j N:ℕ) {T:ℝ}
    (hη:0 < η) (hη' : η ≤ 1/6) (hP0:0 < P) (hP:2 ≤ Real.log P)
    (hQ:1 ≤ Real.log Q) (hPQ:Real.log P ≤ Real.log Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH:2 ≤ Zae P Q η) (hT:0 ≤ T) :
    (Zaf P Q η).laterCost (j+1) N T ≤
      (T/N+1)*P⁻¹*(((j:ℝ)+2)^2)⁻¹:=by
  rw [ZgU]
  exact ZgQ hη hη' j hP0 hP hQ hPQ hbudget hH
    (div_nonneg hT (Nat.cast_nonneg N))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
lemma ZgW (f:ℕ → ℝ) (J:ℕ) :
    (∑ j ∈ range J,f (j+1)) = ∑ j ∈ Icc 1 J,f j:=by
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega,by have:=mem_range.mp hj; omega⟩
  · intro j _ k _ hjk
    omega
  · intro j hj
    refine ⟨j-1,mem_range.mpr (by have:=mem_Icc.mp hj; omega),?_⟩
    have:=mem_Icc.mp hj
    omega
  · intro j _
    rfl
lemma ZcF (J:ℕ) :
    (∑ j ∈ range J,(((j+1:ℕ):ℝ)^2)⁻¹) ≤ 2:=by
  rw [ZgW (fun j => ((j:ℝ)^2)⁻¹) J]
  have he:Icc 1 J = Ioo 0 (J+1):=by ext j; simp; omega
  rw [he]
  simpa using sum_Ioo_inv_sq_le (α:=ℝ) 0 (J+1)
lemma ZgX {L U:ℝ} (hL:2 ≤ L) (hLU:L ≤ U) :
    (∑ p ∈ mrtPrimeBand L U,1/(p:ℝ)^2) ≤ 2/L:=by
  have hL0:0 < L:=by linarith
  have hM:0 < ⌊L⌋₊:=Nat.floor_pos.mpr (by linarith)
  have hMN : ⌊L⌋₊ ≤ ⌊U⌋₊:=Nat.floor_mono hLU
  have hsub:mrtPrimeBand L U ⊆ Ioc ⌊L⌋₊ ⌊U⌋₊:=by
    intro p hp
    have hh:=Zbh hL0.le (hL0.le.trans hLU) hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hL0.le).mpr hh.1,
      (Nat.le_floor_iff (hL0.le.trans hLU)).mpr hh.2⟩
  have hs:(∑ p ∈ mrtPrimeBand L U,1/(p:ℝ)^2) ≤ (⌊L⌋₊ : ℝ)⁻¹:=by
    calc
      _ ≤ ∑ p ∈ Ioc ⌊L⌋₊ ⌊U⌋₊,1/(p:ℝ)^2:=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (⌊L⌋₊ : ℝ)⁻¹ - (⌊U⌋₊ : ℝ)⁻¹:=by
        simpa only [one_div] using sum_Ioc_inv_sq_le_sub (α:=ℝ) hM.ne' hMN
      _ ≤ _:=sub_le_self _ (by positivity)
  apply hs.trans
  rw [← one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast hM) hL0).mpr
  have hh:=Nat.lt_floor_add_one L
  nlinarith
lemma ZgY {P Q:ℝ} (hP0:0 < P) (hP:2 ≤ Real.log P)
    (hQ:1 ≤ Real.log Q) (j:ℕ) (hj:1 ≤ j) :
    P*(j:ℝ)^2 ≤ mrtBandLower P Q j:=by
  have hj1:(1:ℝ) ≤ j:=by exact_mod_cast hj
  have hj0:(0:ℝ) < j:=by linarith
  have hp:(j:ℝ)^2 ≤ (j:ℝ)^(4*j):=
    pow_le_pow_right₀ hj1 (by omega)
  have hq:1 ≤ Real.log Q^(j-1):=one_le_pow₀ hQ
  have hexp:Real.log P+2*Real.log (j:ℝ) ≤
      (j:ℝ)^(4*j)*Real.log Q^(j-1)*Real.log P:=by
    have hjlog:=Real.log_le_sub_one_of_pos hj0
    have hm:(j:ℝ)^2 ≤ (j:ℝ)^(4*j)*Real.log Q^(j-1):=by
      nlinarith [pow_nonneg hj0.le (4*j)]
    have hh:=mul_le_mul_of_nonneg_right hm (by linarith:0 ≤ Real.log P)
    have hz:0 ≤ ((j:ℝ)^2-1)*(Real.log P-2):=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [sq_nonneg ((j:ℝ)-1)]
  calc
    _ = Real.exp (Real.log P+2*Real.log (j:ℝ)):=by
      rw [Real.exp_add,Real.exp_log hP0,show Real.exp (2*Real.log (j:ℝ)) =
        (Real.exp (Real.log (j:ℝ)))^2 by simpa using Real.exp_nat_mul (Real.log (j:ℝ)) 2,
        Real.exp_log hj0]
    _ ≤ _:=Real.exp_le_exp.mpr hexp
lemma ZcG {P Q η:ℝ} (hP0:0 < P)
    (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q) (hPQ:P ≤ Q) (j:ℕ) :
    (∑ p ∈ (Zaf P Q η).primes j,1/(p:ℝ)^2) ≤
      (2/P)*(((j+1:ℕ):ℝ)^2)⁻¹:=by
  have he2:2 ≤ P:=by
    have he:=Real.add_one_le_exp (2:ℝ)
    have hh:=Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith
  have hL:=ZgY hP0 hP hQ (j+1) (by omega)
  have hl:=Zba P Q (j+1) (by omega) he2 hPQ hQ
  have hsq:(0:ℝ) < ((j+1:ℕ):ℝ)^2:=by positivity
  apply (ZgX hl.1 hl.2).trans
  calc
    _ ≤ 2/(P*((j+1:ℕ):ℝ)^2):=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hP0 hsq) hL
    _ = _:=by ring
lemma ZgZ {P Q η:ℝ} (hP0:0 < P)
    (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q) (hPQ:P ≤ Q) (j:ℕ) :
    (∑ p ∈ (Zaf P Q η).primes j,1/(p:ℝ)^2) ≤ 1:=by
  have hh:=ZcG (η:=η) hP0 hP hQ hPQ j
  have hP2:2 ≤ P:=by
    have hh:=Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith [Real.add_one_le_exp (2:ℝ)]
  have hj:(1:ℝ) ≤ ((j+1:ℕ):ℝ)^2:=by
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ j+1 by omega))
  have h1:2/P ≤ 1:=(div_le_one hP0).mpr hP2
  have h2:(((j+1:ℕ):ℝ)^2)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ hj
  exact hh.trans ((mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1))
theorem Zha {P Q η:ℝ} (J N:ℕ) {T:ℝ}
    (hP0:0 < P) (hP:2 ≤ Real.log P) (hQ:1 ≤ Real.log Q) (hPQ:P ≤ Q)
    (hH:2 ≤ Zae P Q η) (hT:0 ≤ T) :
    (∑ j ∈ range J,(Zaf P Q η).ZaZ j N T) ≤
      2816*Real.exp 1*(T/N+1)*(8/P+4/(Zae P Q η)):=by
  let D:=Zaf P Q η
  have hterm (j:ℕ):D.ZaZ j N T ≤
      (2816*Real.exp 1*(T/N+1)) *
        ((4/P+2/(Zae P Q η))*(((j+1:ℕ):ℝ)^2)⁻¹):=by
    have hm0:0 ≤ ∑ p ∈ D.primes j,1/(p:ℝ)^2:=by positivity
    have hm1:=ZgZ (η:=η) hP0 hP hQ hPQ j
    have hm:=ZcG (η:=η) hP0 hP hQ hPQ j
    have hw:=(ZbF (ZcE hH j)).2.2
    change D.resolution j - 1 ≤ 2/mrtResolution P Q η (j+1) at hw
    have he:2/mrtResolution P Q η (j+1) =
        (2/Zae P Q η)*(((j+1:ℕ):ℝ)^2)⁻¹:=by
      unfold mrtResolution
      ring
    rw [he] at hw
    unfold MellinPrimeBands.ZaZ
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 0 ≤ _ at hm0
    change _ ≤ 1 at hm1
    change _ ≤ _ at hm
    dsimp only [D] at *
    have hec:(4/P+2/(Zae P Q η))*(((j+1:ℕ):ℝ)^2)⁻¹ =
        2*((2/P)*(((j+1:ℕ):ℝ)^2)⁻¹) +
          (2/(Zae P Q η))*(((j+1:ℕ):ℝ)^2)⁻¹:=by ring
    rw [hec]
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm1)]
  calc
    _ ≤ ∑ j ∈ range J,(2816*Real.exp 1*(T/N+1)) *
        ((4/P+2/(Zae P Q η))*(((j+1:ℕ):ℝ)^2)⁻¹):=
      sum_le_sum (fun j _ => hterm j)
    _ = (2816*Real.exp 1*(T/N+1))*(4/P+2/(Zae P Q η)) *
        ∑ j ∈ range J,(((j+1:ℕ):ℝ)^2)⁻¹:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ (2816*Real.exp 1*(T/N+1))*(4/P+2/(Zae P Q η))*2:=
      mul_le_mul_of_nonneg_left (ZcF J) (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
theorem Zhb {P Q η:ℝ} (J N:ℕ) (hJ:0 < J) {T:ℝ}
    (hη:0 < η) (hη' : η ≤ 1/12) (hP0:0 < P) (hP:2 ≤ Real.log P)
    (hQ:1 ≤ Real.log Q) (hPQ:P ≤ Q)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH:2 ≤ Zae P Q η) (hN:0 < (N:ℝ)) (hT:0 ≤ T) :
    (∑ j ∈ range J,if j = 0 then (Zaf P Q η).initialCost N T
      else (Zaf P Q η).laterCost j N T) ≤
      1024*Real.exp 2*(T*Q/N+1)*(Zae P Q η)⁻¹ +
        2*(T/N+1)/P:=by
  let D:=Zaf P Q η
  let C:ℝ:=(T/N+1)*P⁻¹
  have hC:0 ≤ C:=by dsimp [C]; positivity
  have hterm (j:ℕ):(if j = 0 then D.initialCost N T else D.laterCost j N T) ≤
      (if j = 0 then D.initialCost N T else 0)+C*(((j+1:ℕ):ℝ)^2)⁻¹:=by
    by_cases hj:j = 0
    · simp only [hj,ite_true]
      exact le_add_of_nonneg_right (mul_nonneg hC (by positivity))
    · simp only [hj,ite_false,zero_add]
      have hh:=ZgV (j-1) N hη (by linarith) hP0 hP hQ
        (Real.log_le_log hP0 hPQ) hbudget hH hT
      have hn:j-1+1 = j:=by omega
      have he:((j-1:ℕ):ℝ)+2 = (j+1:ℕ):=by
        have hh:j-1+2 = j+1:=by omega
        exact_mod_cast hh
      simpa only [hn,he,C,D] using hh
  have hP1:1 ≤ P:=by
    have hh:=Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith [Real.add_one_le_exp (2:ℝ)]
  have hmain:=ZgT N hη.le hη' hP1 (hP0.trans_le hPQ)
    hQ hH hN hT
  calc
    _ ≤ ∑ j ∈ range J,((if j = 0 then D.initialCost N T else 0) +
        C*(((j+1:ℕ):ℝ)^2)⁻¹):=sum_le_sum (fun j _ => hterm j)
    _ = D.initialCost N T+C * ∑ j ∈ range J,(((j+1:ℕ):ℝ)^2)⁻¹:=by
      rw [sum_add_distrib,← mul_sum]
      simp only [sum_ite_eq',mem_range,hJ,ite_true]
    _ ≤ D.initialCost N T+C*2:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (ZcF J) hC)
    _ ≤ _:=by
      change D.initialCost N T ≤ _ at hmain
      dsimp only [C]
      linarith [show (T/N+1)*P⁻¹*2 = 2*(T/N+1)/P by ring]
theorem Zhc {P Q η:ℝ} {J N:ℕ} (hJ:0 < J)
    (hPbig:2*Real.exp 1 ≤ P) (hP:2 ≤ Real.log P) (hPQ:P ≤ Q)
    (hη:0 < η) (hη' : η ≤ 1/12)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH:2 ≤ Zae P Q η) (hN:0 < N)
    (hupper : ∀ j ∈ range J,2*mrtBandUpper Q (j+1) ≤ N)
    (f:ℕ → ℂ) (hf:Multiplicative f) (hb:OneBounded f)
    {T:ℝ} (hT:0 < T) {S:Set ℝ} (hSm:MeasurableSet S)
    (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S,‖Zag (Ioc N (2*N))
      (Zah (range J) (Zaf P Q η).primes f) t‖^2) ≤
    (∫ t in S ∩ ZaN (Zaf P Q η).bins
        ((Zaf P Q η).polynomial f) (Zaf P Q η).threshold J,
      ‖Zag (Ioc N (2*N))
        (Zah (range J) (Zaf P Q η).primes f) t‖^2) +
    2816*Real.exp 1*(T/N+1)*(8/P+4/(Zae P Q η)) +
    1024*Real.exp 2*(T*Q/N+1)*(Zae P Q η)⁻¹+2*(T/N+1)/P:=by
  have hP0:0 < P:=lt_of_lt_of_le (by positivity) hPbig
  have hQ:1 ≤ Real.log Q:=
    (show 1 ≤ Real.log P by linarith).trans (Real.log_le_log hP0 hPQ)
  have hd:=ZgS hPbig hPQ (by linarith) hH hupper
  have hh:=(Zaf P Q η).Zfm hd hN f hf hb hT hSm hS
  rw [sum_add_distrib] at hh
  have he:=Zha (η:=η) J N hP0 hP hQ hPQ hH hT.le
  have hc:=Zhb J N hJ hη hη' hP0 hP hQ hPQ hbudget hH
    (by exact_mod_cast hN) hT.le
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology
lemma Zbw (S:Finset ℕ) (a:ℕ → ℂ) :
    Continuous (Zag S a):=by
  unfold Zag
  fun_prop
end JointDickman
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
lemma Zhd (Q L:ℝ) (J:ℕ) (hL:1 ≤ L)
    (hlogQ:1 ≤ Real.log Q)
    (hmax : ∀ j ∈ Icc 1 J,mrtBandUpper Q j ≤ Real.exp (L^(99/100:ℝ))) :
    (J:ℝ) ≤ L:=by
  by_cases hJ:J = 0
  · simp [hJ,le_trans zero_le_one hL]
  have hJ1:1 ≤ J:=by omega
  calc
    (J:ℝ) ≤ Real.log (mrtBandUpper Q J):=
      Zbi Q J hJ1 hlogQ
    _ ≤ Real.log (Real.exp (L^(99/100:ℝ))):=
      Real.log_le_log (Real.exp_pos _)
        (hmax J (mem_Icc.mpr ⟨hJ1,le_rfl⟩))
    _ = L^(99/100:ℝ):=Real.log_exp _
    _ ≤ L:=Real.rpow_le_self_of_one_le hL (by norm_num)
lemma Zhe (P Q L:ℝ) (J:ℕ) (hL:1 ≤ L)
    (hP:2 ≤ P) (hQ:1 < Q) (hlogQ:Real.log Q ≤ L) (hJ:(J:ℝ) ≤ L) :
    2*J*L^(-100:ℝ) ≤ 4*Real.log P/Real.log Q:=by
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have hlP:(1/2:ℝ) ≤ Real.log P:=by
    have hh:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    have hmono:=Real.log_le_log (show (0:ℝ) < 2 by norm_num) hP
    norm_num at hh
    linarith
  have hp:L^(-100:ℝ) ≤ (L^2)⁻¹:=by
    calc
      _ ≤ L^(-2:ℝ):=Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _:=by rw [Real.rpow_neg hLp.le,Real.rpow_two]
  calc
    _ ≤ 2*L*(L^2)⁻¹:=by gcongr
    _ = 2/L:=by field_simp
    _ ≤ _:=by
      apply (div_le_div_iff₀ hLp (Real.log_pos hQ)).mpr
      nlinarith
theorem Zhf [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ L:ℝ in atTop,∀ (P Q:ℝ) (J:ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J,mrtBandUpper Q j ≤ Real.exp (L^(99/100:ℝ))) →
      ∀ (A N:ℕ) [NeZero N],
      (1/2:ℝ)*Real.exp (L^(199/200:ℝ)) ≤ N →
      (Zau (Fin N)).probability
        (fun n => ¬mrtTypical univ
          (fun j : {j:ℕ // j ∈ (Icc 1 J:Finset ℕ)} =>
            mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) (A+n.val)) ≤
        C*Real.log P/Real.log Q:=by
  obtain ⟨C,hC,hfamily⟩:=Zgd
  refine ⟨2*C+4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hfamily] with L hL hfamily
  intro P Q J hP hPQ hlogQ hmax A N _ hN
  have hQ:1 < Q:=lt_of_lt_of_le (by norm_num) (hP.trans hPQ)
  let ι:={j:ℕ // j ∈ (Icc 1 J:Finset ℕ)}
  have hh:=hfamily ι (fun j => mrtBandLower P Q j) (fun j => mrtBandUpper Q j)
    (fun j => (Zba P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).1)
    (fun j => (Zba P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).2)
    (fun j => hmax j j.property) A N hN
  have hcard:Fintype.card ι = J:=by simp [ι]
  have hsum:(∑ j:ι,Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) =
      ∑ j ∈ Icc 1 J,Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j):=by
    exact (sum_subtype (p:=fun j:ℕ => j ∈ Icc 1 J) (Icc 1 J)
      (fun _ => Iff.rfl) (fun j => Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j))).symm
  rw [hcard,hsum] at hh
  have hmain:=Zgf P Q J (by linarith) hQ
  have hcount:=Zhd Q L J hL hlogQ hmax
  by_cases hJ:J = 0
  · have hnonneg:0 ≤ (2*C+4)*Real.log P/Real.log Q:=by
      exact div_nonneg (mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith))) (Real.log_pos hQ).le
    exact hh.trans (by simpa [hJ] using hnonneg)
  have hQmax:Q ≤ Real.exp (L^(99/100:ℝ)):=by
    have hx:=hmax 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    rwa [Zcr Q (by linarith)] at hx
  have hlogmax:Real.log Q ≤ L:=by
    calc
      _ ≤ Real.log (Real.exp (L^(99/100:ℝ))):=
        Real.log_le_log (by linarith) hQmax
      _ = L^(99/100:ℝ):=Real.log_exp _
      _ ≤ L:=Real.rpow_le_self_of_one_le hL (by norm_num)
  have herr:=Zhe P Q L J hL hP hQ hlogmax hcount
  have hscaled:=mul_le_mul_of_nonneg_left hmain hC.le
  convert! hh.trans (add_le_add hscaled herr) using 1
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical
lemma Zhg (P Q η:ℝ) (J n:ℕ) :
    mrtTypical (range J) (Zaf P Q η).primes n ↔
      mrtTypical univ
        (fun j : {j:ℕ // j ∈ (Icc 1 J:Finset ℕ)} =>
          mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) n:=by
  constructor
  · intro h j _
    have hj:j.val-1 ∈ range J:=mem_range.mpr (by have:=mem_Icc.mp j.property; omega)
    have he:j.val-1+1 = j.val:=by have:=mem_Icc.mp j.property; omega
    simpa only [Zaf,he] using h (j.val-1) hj
  · intro h j hj
    have hj' : j+1 ∈ Icc 1 J:=mem_Icc.mpr ⟨by omega,by have:=mem_range.mp hj; omega⟩
    exact h ⟨j+1,hj'⟩ (mem_univ _)
lemma Zhh (N:ℕ) [NeZero N] (E:ℕ → Prop) :
    (Zau (Fin N)).probability (fun j => E j.val) =
      (((range N).filter E).card:ℝ)/N:=by
  unfold TwoPointCorrelations.FiniteLaw.probability TwoPointCorrelations.FiniteLaw.average
    Zau
  simp only [Fintype.card_fin]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun n:ℕ => if E n then (1:ℝ) else 0) N]
  rw [sum_boole]
  ring
theorem Zhi [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ L:ℝ in atTop,∀ (P Q η:ℝ) (J N:ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ range J,mrtBandUpper Q (j+1) ≤ Real.exp (L^(99/100:ℝ))) →
      0 < N → (1/2:ℝ)*Real.exp (L^(199/200:ℝ)) ≤ N →
      (((range N).filter fun n =>
          ¬mrtTypical (range J) (Zaf P Q η).primes n).card:ℝ)/N ≤
        C*Real.log P/Real.log Q:=by
  obtain ⟨C,hC,hbound⟩:=Zhf
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with L hL
  intro P Q η J N hP hPQ hQ hmax hN hsize
  let:NeZero N:=⟨hN.ne'⟩
  have hmax' : ∀ j ∈ Icc 1 J,mrtBandUpper Q j ≤ Real.exp (L^(99/100:ℝ)):=by
    intro j hj
    have hj' : j-1 ∈ range J:=mem_range.mpr (by have:=mem_Icc.mp hj; omega)
    simpa only [show j-1+1 = j by have:=mem_Icc.mp hj; omega] using hmax (j-1) hj'
  have hh:=hL P Q J hP hPQ hQ hmax' 0 N hsize
  simp only [Nat.zero_add,← Zhg P Q η J] at hh
  rw [Zhh N (fun n =>
    ¬mrtTypical (range J) (Zaf P Q η).primes n)] at hh
  convert! hh using 2
  apply congrArg (fun k:ℕ => (k:ℝ))
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]
theorem Zhj [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ L:ℝ in atTop,∀ (P Q η X:ℝ) (J:ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ X →
      (∀ j ∈ range J,mrtBandUpper Q (j+1) ≤ Real.exp (L^(99/100:ℝ))) →
      (1/2:ℝ)*Real.exp (L^(199/200:ℝ)) ≤ 3*X →
      (((range (⌊3*X⌋₊+1)).filter fun n =>
          ¬mrtTypical (range J) (Zaf P Q η).primes n).card:ℝ)/X ≤
        C*Real.log P/Real.log Q:=by
  obtain ⟨C,hC,hbound⟩:=Zhi
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hbound] with L hL
  intro P Q η X J hP hPQ hQ hX hmax hsize
  have hX0:0 < X:=by linarith
  have hfloor:=Nat.lt_floor_add_one (3*X)
  have hsize' : (1/2:ℝ)*Real.exp (L^(199/200:ℝ)) ≤ (⌊3*X⌋₊+1:ℕ):=by
    push_cast
    linarith
  have hh:=hL P Q η J (⌊3*X⌋₊+1) hP hPQ hQ hmax (by omega) hsize'
  have hmaxN:(⌊3*X⌋₊+1:ℕ) ≤ 4*X:=by
    have hf:=Nat.floor_le (by linarith:0 ≤ 3*X)
    push_cast
    linarith
  have hR:0 ≤ C*Real.log P/Real.log Q:=by
    exact div_nonneg (mul_nonneg hC.le (Real.log_nonneg (by linarith))) (by linarith)
  have hn0:(0:ℝ) < (⌊3*X⌋₊+1:ℕ):=by positivity
  apply (div_le_iff₀ hX0).mpr
  have hh':=(div_le_iff₀ hn0).mp hh
  calc
    _ ≤ (C*Real.log P/Real.log Q)*(⌊3*X⌋₊+1:ℕ):=hh'
    _ ≤ (C*Real.log P/Real.log Q)*(4*X):=mul_le_mul_of_nonneg_left hmaxN hR
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped Classical
lemma ZcH (S:Finset ℕ) (a b:ℕ → ℂ) (t:ℝ) :
    Zag S (fun n => a n-b n) t =
      Zag S a t-Zag S b t:=by
  unfold Zag
  simp_rw [sub_div,sub_mul]
  rw [Finset.sum_sub_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem ZcI (E:ℕ → Prop) (f:ℕ → ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {N:ℕ} (hN:0 < N) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖Zag (Ioc N (2*N))
      (fun n => (if E n then f n else 0)-f n) t‖^2) ≤
      8*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N:=by
  classical
  have hNr:0 < (N:ℝ):=by exact_mod_cast hN
  have hs:(∑ n ∈ Ioc N (2*N),
      ‖((if E n then f n else 0)-f n)/(n:ℂ)‖^2) ≤
      (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2:=by
    calc
      _ ≤ ∑ n ∈ Ioc N (2*N),if ¬E n then (1/(N:ℝ))^2 else 0:=by
        apply sum_le_sum
        intro n hn
        have hnr:0 < (n:ℝ):=by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
        by_cases he:E n
        · simp [he]
        · simp only [he,ite_false,not_false_eq_true,ite_true,zero_sub,norm_div,
            norm_neg,Complex.norm_natCast]
          apply pow_le_pow_left₀ (by positivity)
          exact (div_le_div_of_nonneg_right (hf n) hnr.le).trans
            (one_div_le_one_div_of_le hNr (by exact_mod_cast (mem_Ioc.mp hn).1.le))
      _ = _:=by
        rw [← sum_filter,sum_const,nsmul_eq_mul,div_pow]
        ring
  have hb:=ZaW (Ioc N (2*N)) (N:=2*N) (by
    intro n hn
    exact mem_Ioc.mpr ⟨hN.trans (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩)
    (fun n => ((if E n then f n else 0)-f n)/(n:ℂ)) hT
  change (∫ t in -T..T,‖Zag (Ioc N (2*N))
    (fun n => (if E n then f n else 0)-f n) t‖^2) ≤ _ at hb
  apply hb.trans
  calc
    _ ≤ 8*Real.exp 1*(T+((2*N:ℕ):ℝ))*
        ((((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2):=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _:=by push_cast; field_simp
theorem Zhk (E:ℕ → Prop) (f:ℕ → ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {N:ℕ} (hN:0 < N) {T:ℝ} (hT:0 < T)
    {S:Set ℝ} (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S,‖Zag (Ioc N (2*N))
      (fun n => if E n then f n else 0) t‖^2) ≤
      2*(∫ t in S,‖Zag (Ioc N (2*N)) f t‖^2)+
        16*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N:=by
  classical
  have hs:=Zbf
    (Zag (Ioc N (2*N)) (fun n => if E n then f n else 0))
    (Zag (Ioc N (2*N)) f)
    (Zbw _ _) (Zbw _ _) hT.le hS
  simp_rw [← ZcH] at hs
  have he:=ZcI E f hf hN hT
  calc
    _ ≤ _:=hs
    _ ≤ 2*(8*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N)+
        2*(∫ t in S,‖Zag (Ioc N (2*N)) f t‖^2):=by
      gcongr
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem Zhl (E:ℕ → Prop) (f:ℕ → ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {N:ℕ} (hN:0 < N) {T:ℝ} (hT:0 < T)
    {S:Set ℝ} (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S,‖Zag (Ioc N (2*N)) f t‖^2) ≤
      2*(∫ t in S,‖Zag (Ioc N (2*N))
        (fun n => if E n then f n else 0) t‖^2)+
      16*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N:=by
  classical
  have hs:=Zbf
    (Zag (Ioc N (2*N)) f)
    (Zag (Ioc N (2*N)) (fun n => if E n then f n else 0))
    (Zbw _ _) (Zbw _ _) hT.le hS
  have he:=ZcI E f hf hN hT
  simp_rw [ZcH,norm_sub_rev] at he
  calc
    _ ≤ _:=hs
    _ ≤ 2*(8*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N)+
        2*(∫ t in S,‖Zag (Ioc N (2*N))
          (fun n => if E n then f n else 0) t‖^2):=by gcongr
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem Zhm {P Q η:ℝ} {J N:ℕ} (hJ:0 < J)
    (hPbig:2*Real.exp 1 ≤ P) (hP:2 ≤ Real.log P) (hPQ:P ≤ Q)
    (hη:0 < η) (hη' : η ≤ 1/12)
    (hbudget:8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH:2 ≤ Zae P Q η) (hN:0 < N)
    (hupper : ∀ j ∈ range J,2*mrtBandUpper Q (j+1) ≤ N)
    (F:ℕ → ℂ) (hF:Multiplicative F) (hb : ∀ n,‖F n‖ ≤ 1)
    {T:ℝ} (hT:0 < T) {S:Set ℝ} (hSm:MeasurableSet S)
    (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S,‖Zag (Ioc N (2*N)) F t‖^2) ≤
      4*(∫ t in S ∩ ZaN (Zaf P Q η).bins
        ((Zaf P Q η).polynomial F) (Zaf P Q η).threshold J,
        ‖Zag (Ioc N (2*N)) F t‖^2)+
      2*(2816*Real.exp 1*(T/N+1)*(8/P+4/(Zae P Q η))+
        1024*Real.exp 2*(T*Q/N+1)*(Zae P Q η)⁻¹+2*(T/N+1)/P)+
      48*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter fun n =>
          ¬mrtTypical (range J) (Zaf P Q η).primes n).card:ℝ)/N:=by
  classical
  let E:=mrtTypical (range J) (Zaf P Q η).primes
  let R:=S ∩ ZaN (Zaf P Q η).bins
    ((Zaf P Q η).polynomial F) (Zaf P Q η).threshold J
  have hr:=Zhl E F hb hN hT hS
  have hm:=Zhk E F hb hN hT
    (Set.inter_subset_left.trans hS:R ⊆ Set.Ioc (-T) T)
  have hc:=Zhc hJ hPbig hP hPQ hη hη' hbudget hH hN hupper
    F hF (fun n _ => hb n) hT hSm hS
  change (∫ t in S,‖Zag (Ioc N (2*N)) F t‖^2) ≤
    2*(∫ t in S,‖Zag (Ioc N (2*N))
      (Zah (range J) (Zaf P Q η).primes F) t‖^2)+_ at hr
  change (∫ t in R,‖Zag (Ioc N (2*N))
    (Zah (range J) (Zaf P Q η).primes F) t‖^2) ≤ _ at hm
  dsimp only [E,R] at hr hm
  linear_combination hr+2*hm+2*hc
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
lemma ZbI (Q Y:ℝ) (hQ:1 ≤ Real.log Q) :
    ∃ j:ℕ,Y < Real.log (mrtBandUpper Q (j+1)):=by
  obtain ⟨j,hj⟩:=exists_nat_gt Y
  refine ⟨j,hj.trans_le ?_⟩
  have hjs:(j:ℝ) ≤ (j+1:ℕ):=by exact_mod_cast (show j ≤ j+1 by omega)
  exact hjs.trans (Zbi Q (j+1) (by omega) hQ)
noncomputable def ZaD (Q Y:ℝ) (hQ:1 ≤ Real.log Q):ℕ:=
  Nat.find (ZbI Q Y hQ)
lemma Zhn (Q Y:ℝ) (hQ:1 ≤ Real.log Q) :
    Y < Real.log (mrtBandUpper Q (ZaD Q Y hQ+1)):=
  Nat.find_spec (ZbI Q Y hQ)
lemma ZcJ (Q Y:ℝ) (hQ:1 ≤ Real.log Q)
    {j:ℕ} (hj:j < ZaD Q Y hQ) :
    mrtBandUpper Q (j+1) ≤ Real.exp Y:=by
  have hh : ¬Y < Real.log (mrtBandUpper Q (j+1)):=
    Nat.find_min (ZbI Q Y hQ) hj
  have hl:=le_of_not_gt hh
  have hup:0 < mrtBandUpper Q (j+1):=Real.exp_pos _
  calc
    _ = Real.exp (Real.log (mrtBandUpper Q (j+1))):=(Real.exp_log hup).symm
    _ ≤ _:=Real.exp_le_exp.mpr hl
lemma Zho (Q:ℝ) (hQ:1 ≤ Real.log Q) :
    Tendsto (fun Y => ZaD Q Y hQ) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (Real.log (mrtBandUpper Q (b+1)))] with Y hY
  by_contra hnot
  have hb:ZaD Q Y hQ+1 ≤ b+1:=by omega
  have hh:=ZcB hQ (by omega) hb
  linarith [Zhn Q Y hQ]
lemma Zhp {X:ℝ} (hX:0 < X) (hL:4 ≤ Real.log X) :
    2*Real.exp (Real.sqrt (Real.log X)) ≤ X:=by
  have hs:Real.sqrt (Real.log X) ≤ Real.log X/2:=by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith
  have h2:Real.log 2 ≤ 1:=by
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
  calc
    _ = Real.exp (Real.log 2+Real.sqrt (Real.log X)):=by
      rw [Real.exp_add,Real.exp_log (by norm_num:(0:ℝ) < 2)]
    _ ≤ Real.exp (Real.log X):=Real.exp_le_exp.mpr (by linarith)
    _ = X:=Real.exp_log hX
lemma Zhq (Q X:ℝ) (hQ:1 ≤ Real.log Q)
    (hX:0 < X) (hL:4 ≤ Real.log X) :
    ∀ j ∈ range (ZaD Q (Real.sqrt (Real.log X)) hQ),
      2*mrtBandUpper Q (j+1) ≤ X:=by
  intro j hj
  exact (mul_le_mul_of_nonneg_left
    (ZcJ Q _ hQ (mem_range.mp hj)) (by norm_num)).trans
    (Zhp hX hL)
lemma Zhr (Q X:ℝ) (hQ:1 ≤ Real.log Q)
    (hL:1 ≤ Real.log X) :
    ∀ j ∈ range (ZaD Q (Real.sqrt (Real.log X)) hQ),
      mrtBandUpper Q (j+1) ≤ Real.exp ((Real.log X)^(99/100:ℝ)):=by
  intro j hj
  apply (ZcJ Q _ hQ (mem_range.mp hj)).trans
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
theorem Zhs [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ X:ℝ in atTop,∀ P Q η:ℝ,2 ≤ P → P ≤ Q →
      ∀ hQ:1 ≤ Real.log Q,
      (((range (⌊3*X⌋₊+1)).filter fun n =>
        ¬mrtTypical (range (ZaD Q (Real.sqrt (Real.log X)) hQ))
          (Zaf P Q η).primes n).card:ℝ)/X ≤ C*Real.log P/Real.log Q:=by
  obtain ⟨C,hC,hbound⟩:=Zhj
  refine ⟨C,hC,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hbound,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop (1:ℝ)] with X hbound hL hX
  intro P Q η hP hPQ hQ
  apply hbound P Q η X _ hP hPQ hQ hX (Zhr Q X hQ (by linarith))
  have hX0:0 < X:=by linarith
  have hr:(Real.log X)^(199/200:ℝ) ≤ Real.log X:=
    Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have he:=Real.exp_le_exp.mpr hr
  rw [Real.exp_log hX0] at he
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem Zht [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ N:ℕ in atTop,∀ P Q η:ℝ,2 ≤ P → P ≤ Q →
      ∀ hQ:1 ≤ Real.log Q,
      (((Ioc N (2*N)).filter fun n =>
        ¬mrtTypical (range (ZaD Q (Real.sqrt (Real.log (N:ℝ))) hQ))
          (Zaf P Q η).primes n).card:ℝ)/N ≤ C*Real.log P/Real.log Q:=by
  obtain ⟨C,hC,hbound⟩:=Zhs
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound.filter_mono tendsto_natCast_atTop_atTop] with N hN
  intro P Q η hP hPQ hQ
  apply le_trans _ (hN P Q η hP hPQ hQ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn,hbad⟩:=mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_range.mpr ?_,hbad⟩
  have hle:(n:ℝ) ≤ 3*(N:ℝ):=by
    have hh:(n:ℝ) ≤ 2*(N:ℝ):=by exact_mod_cast (mem_Ioc.mp hn).2
    linarith [show (0:ℝ)≤ N by positivity]
  have hlt:(n:ℝ) < (⌊3*(N:ℝ)⌋₊:ℝ)+1:=
    hle.trans_lt (Nat.lt_floor_add_one (3*(N:ℝ)))
  exact_mod_cast hlt
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology
noncomputable def Zan (H:ℝ):ℝ:=(Real.log H)^(300000:ℝ)
noncomputable def Zar (H:ℝ):ℝ:=H^(1/2:ℝ)
noncomputable def ZaL (H:ℝ):ℝ:=
  Zae (Zan H) (Zar H) (1/12)
lemma ZcK:Tendsto Zan atTop atTop:=
  (tendsto_rpow_atTop (by norm_num:(0:ℝ) < 300000)).comp Real.tendsto_log_atTop
lemma Zhu:Tendsto Zar atTop atTop:=
  tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/2)
lemma Zhv :
    Tendsto (fun H => Zan H/Zar H) atTop (𝓝 0):=
  ZcN 300000 (by norm_num)
lemma Zhw :
    ∀ᶠ H:ℝ in atTop,ZaL H =
      Real.exp ((74999/3:ℝ)*Real.log (Real.log H) - (1/3:ℝ)*Real.log (1/2:ℝ)):=by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ)] with H hH hH0
  unfold ZaL Zae Zan Zar
  rw [Real.log_rpow hH,Real.log_rpow hH0,
    Real.log_mul (by norm_num:(1/2:ℝ) ≠ 0) hH.ne']
  congr 1
  ring
lemma Zhx:Tendsto ZaL atTop atTop:=by
  have hm:=(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (by norm_num:(0:ℝ) < 74999/3)
  have hl:Tendsto (fun H:ℝ => (74999/3:ℝ)*Real.log (Real.log H) -
      (1/3:ℝ)*Real.log (1/2:ℝ)) atTop atTop:=by
    simpa only [sub_eq_add_neg,Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (-((1/3:ℝ)*Real.log (1/2:ℝ))) hm
  have hh:=Real.tendsto_exp_atTop.comp hl
  exact hh.congr' (Zhw.mono fun _ h => h.symm)
theorem Zhy :
    ∀ᶠ H:ℝ in atTop,
      2*Real.exp 1 ≤ Zan H ∧
      Zan H ≤ Zar H ∧
      2 ≤ Real.log (Zan H) ∧ 1 ≤ Real.log (Zar H) ∧
      8192*(Real.log (Real.log (Zar H))+1) ≤
        (1/12:ℝ)*Real.log (Zan H) ∧
      2 ≤ ZaL H:=by
  have hPlog:=Real.tendsto_log_atTop.comp ZcK
  have hQlog:=Real.tendsto_log_atTop.comp Zhu
  filter_upwards [ZcK.eventually (eventually_ge_atTop (2*Real.exp 1)),
    Zhv.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    hPlog.eventually (eventually_ge_atTop 2),hQlog.eventually (eventually_ge_atTop 1),
    Zhx.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℝ)] with H hP hPQ hLP hLQ hR hLL hH
  have hH0:0 < H:=by linarith
  have hlogH:0 < Real.log H:=Real.log_pos hH
  refine ⟨hP,(div_le_one (Real.rpow_pos_of_pos hH0 _)).mp hPQ,hLP,hLQ,?_,hR⟩
  rw [Zan,Zar,Real.log_rpow hlogH,Real.log_rpow hH0,
    Real.log_mul (by norm_num:(1/2:ℝ) ≠ 0) hlogH.ne']
  simp only [Function.comp_apply] at hLL
  have hhalf:Real.log (1/2:ℝ) ≤ 0:=Real.log_nonpos (by norm_num) (by norm_num)
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology
noncomputable def ZcL (C H:ℝ):ℝ:=
  5632*Real.exp 1*(8/Zan H+4/ZaL H)+
    2048*Real.exp 2/ZaL H+4/Zan H+
    96*Real.exp 1*C*Real.log (Zan H)/Real.log (Zar H)
noncomputable def ZcM (C H:ℝ):ℝ:=
  5632*Real.exp 1*(8/Zan H+4/ZaL H)+
    2048*Real.exp 2*Zar H/ZaL H+4/Zan H+
    48*Real.exp 1*C*Real.log (Zan H)/Real.log (Zar H)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem Zhz [hGiven:Fact LocalBounds] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ H:ℝ in atTop,∀ hQ:1 ≤ Real.log (Zar H),
    ∀ᶠ N:ℕ in atTop,
      let B:=Zaf (Zan H) (Zar H) (1/12)
      let J:=ZaD (Zar H) (Real.sqrt (Real.log (N:ℝ))) hQ
      ∀ (F:ℕ → ℂ),Multiplicative F → (∀ n,‖F n‖ ≤ 1) →
      ∀ (S:Set ℝ) (T:ℝ),MeasurableSet S → 0 < T →
      S ⊆ Set.Ioc (-T) T →
      (∫ t in S,‖Zag (Ioc N (2*N)) F t‖^2) ≤
        4*(∫ t in S ∩ ZaN B.bins (B.polynomial F) B.threshold J,
          ‖Zag (Ioc N (2*N)) F t‖^2)+
        ZcL C H+ZcM C H*T/N:=by
  obtain ⟨C,hC,hcount⟩:=Zht
  refine ⟨C,hC,?_⟩
  filter_upwards [Zhy,eventually_ge_atTop (1:ℝ)] with H hscale hH
  intro hQ
  obtain ⟨hPbig,hPQ,hlogP,_hlogQ,hbudget,hR⟩:=hscale
  have hJ:=((Zho (Zar H) hQ).comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hcount,hJ,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4),eventually_gt_atTop (0:ℕ)] with N hcount hJ hlogN hN
  dsimp only
  intro F hF hb S T hSm hT hS
  have hn:(0:ℝ)< N:=by exact_mod_cast hN
  have hP0:0 < Zan H:=lt_of_lt_of_le (by positivity) hPbig
  have hP2:2 ≤ Zan H:=by linarith [Real.add_one_le_exp (1:ℝ)]
  have hh:=Zhm (by exact hJ) hPbig hlogP hPQ
    (by norm_num:(0:ℝ)<1/12) (by norm_num) hbudget hR hN
    (Zhq _ _ hQ hn hlogN) F hF hb hT hSm hS
  have hd:=hcount (Zan H) (Zar H) (1/12) hP2 hPQ hQ
  have hbad:=mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 48*Real.exp 1*(T/N+2) by positivity)
  have hbad' : 48*Real.exp 1*(T/N+2)*
      (((Ioc N (2*N)).filter fun n =>
        ¬mrtTypical (range (ZaD (Zar H) (Real.sqrt (Real.log (N:ℝ))) hQ))
          (Zaf (Zan H) (Zar H) (1/12)).primes n).card:ℝ)/N ≤
      48*Real.exp 1*(T/N+2)*(C*Real.log (Zan H)/Real.log (Zar H)):=by
    convert! hbad using 1; ring
  dsimp only [ZcL,ZcM,ZaL]
  linear_combination hh+hbad'
end JointDickman
end OAI

open Filter Topology Finset OAI.JointDickman OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution:OMA.R_erdos_928_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1:=by
  intro r
  letI:Fact LocalBounds:=⟨r⟩
  rw [loss.choose_spec,band.choose_spec,lastP.choose_spec,multLaw.choose_spec]
  obtain ⟨c,hc,h⟩:=Zhz
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with u hu
  intro hq
  filter_upwards [hu hq] with n hn
  intro F hf hF S T hs ht hsub
  exact sub_nonpos.mpr (hn F hf hF S T hs ht hsub)
