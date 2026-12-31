import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1
import Mathlib
noncomputable section
open scoped Classical
open Filter Finset Real NumberField EuclideanGeometry NumberField.hermiteTheorem
open scoped Pointwise ComplexConjugate nonZeroDivisors
/-! 基于 Liam Price Planar89，Apache-2.0，源版本 f5db245c234921822d8802248827f43d5d5d87d5。 -/
section
section
open Finset
namespace qa
lemma qvM {α β:Type*} [DecidableEq β] {S:Finset α} {B:Finset β}
  {f:α→β} (hf : ∀ x∈S,f x∈B) {w:α→ℝ} {v:β→ℝ}
  (h : ∀ y∈B, ∑ x∈S with f x=y,w x≤ v y) :
  ∑ x∈S,w x ≤ ∑ y∈B,v y:=by
 rw [←sum_fiberwise_of_maps_to hf w]
 exact sum_le_sum h
end qa
end
section
open Finset Real
open scoped ComplexConjugate
namespace qa.qw
variable {s:ℝ} {x y:ℂ}
namespace Beat
variable {α β:Type*} {A:Finset α} {T:Finset β}
lemma qst (A:Finset α) (f:α→ℂ) :
  ((‖∑ x∈A,f x‖^2:ℝ):ℂ) = ∑ x∈A, ∑ y∈A,f x*conj (f y):=by
 rw [Complex.sq_norm,←Complex.mul_conj,map_sum,sum_mul_sum]
lemma qpV (A:Finset α) (T:Finset β) (f:β→α→ℂ) (d:α→ℂ) :
  ((∑ i∈T, ‖∑ x∈A,d x*f i x‖^2:ℝ):ℂ) =
   ∑ x∈A, ∑ y∈A,d x*conj (d y)*(∑ i∈T,f i x*conj (f i y)):=by
 rw [Complex.ofReal_sum]
 simp_rw [qst]
 rw [sum_comm]
 refine sum_congr rfl fun x hx => ?_
 rw [sum_comm]
 exact sum_congr rfl fun y hy=>by
  rw [mul_sum]
  exact sum_congr rfl fun i hi=>by rw [map_mul]; ring
end Beat
section Image
variable {α β:Type*} [DecidableEq β] {T:Finset α} {f:α→β} {b c:ℝ}
lemma qfW (hf:((T.image f).card:ℝ)≤ b) (hc:0≤ c)
  (h : ∀ x∈T,((T.filter fun y=>f y=f x).card:ℝ)≤ c) :
  (T.card:ℝ)≤ b*c:=by
 have he:=card_eq_sum_card_fiberwise (s:=T) (t:=T.image f) (f:=f)
  (fun x hx=>mem_image_of_mem _ hx)
 rw [he,Nat.cast_sum]
 apply le_trans _ (mul_le_mul_of_nonneg_right hf hc)
 rw [←nsmul_eq_mul,←sum_const]
 exact sum_le_sum fun y hy=>by
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
  exact h x hx
end Image
end qa.qw
namespace qa.qw
variable {a:ℝ} {x y:ℂ}
variable {M:ℝ}
section Generic
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {T:Finset α} {f:α→β} {d M:ℝ}
lemma jL {I:Finset β} (h : ∀ x∈T,f x∈I) (hi:(I.card:ℝ)≤ d)
  (hm:0≤ M)
  (ht : ∀ B⊆T,(∀ x∈B, ∀ y∈B,f x=f y)→(B.card:ℝ)≤ M) :
  (T.card:ℝ)≤ d*M:=by
 have he:T.image f⊆I:=by
  intro a ha
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
  exact h x hx
 exact qfW ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
  ht _ (filter_subset ..) (fun _ ha _ hb=>(mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
lemma qcx (g:α→γ) (h:((T.image f).card:ℝ)≤ d) (hm:0≤ M)
  (ht : ∀ B⊆T,(∀ x∈B, ∀ y∈B,f x=f y)→((B.image g).card:ℝ)≤ M) :
  ((T.image g).card:ℝ)≤ d*M:=by
 obtain ⟨U,hu,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=g) (T:Set α) (T.image g)
  (fun _ h=>by simpa using h)
 rw [←he,card_image_iff.mpr hi]
 refine jL (f:=f) (fun x hx=>mem_image_of_mem _ (hu hx)) h hm fun B hb hs => ?_
 rw [←card_image_iff.mpr (hi.mono hb)]
 exact ht _ (fun _ h=>hu (hb h)) hs
end Generic
end qa.qw
end
section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace qa.qw
variable {E:Finset ℂ} {r a:ℝ} {x y:ℂ}
set_option maxHeartbeats 1800000 in
lemma qkB {α β:Type*} [DecidableEq β] {D:Finset α}
  {J:Finset β} {f:α→β} {r d:ℝ} (hf : ∀ a∈D,f a∈J)
  (hd:0 < d) (hj:(J.card:ℝ)≤ d) (hr:0≤ r) (hs:r*d≤ D.card) :
  ∃ E⊆D,r≤ E.card ∧ ∀ x∈E, ∀ y∈E,f x=f y:=by
 obtain h|⟨j,hj'⟩:=J.eq_empty_or_nonempty
 ·have he:D = ∅:=eq_empty_of_forall_notMem fun a ha=>by simpa [h] using hf a ha
  refine ⟨D,Subset.rfl,?_,?_⟩
  ·rw [he,card_empty,Nat.cast_zero] at hs ⊢
   exact nonpos_of_mul_nonpos_left hs hd
  ·simp [he]
 have he : ∑ _∈J,r ≤ ∑ j∈J,((D.filter fun x=>f x=j).card:ℝ):=by
  rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,←card_eq_sum_card_fiberwise hf,mul_comm]
  exact le_trans (by gcongr) hs
 obtain ⟨j,hj,h⟩:=exists_le_of_sum_le ⟨j,hj'⟩ he
 exact ⟨_,filter_subset ..,h,fun _ hx _ hy=>(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
end qa.qw
end
section
open Finset NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace qa
section
variable {K:Type} [Field K] [NumberField K]
lemma qdZ (R:(K →+* ℂ)→ℝ)
  (paired : ∀ σ τ,(∀ z,τ z=conj (σ z))→ R σ=R τ) :
  ∏ w:InfinitePlace K,R w.embedding^w.mult = ∏ σ,R σ:=by
 have he (σ:K →+* ℂ):R (InfinitePlace.mk σ).embedding=R σ:=by
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
    with h|h
  ·rw [h]
  ·exact paired _ _ fun z=>congrArg (fun f=>f z) h.symm
 have hm : ∀ σ∈(univ:Finset (K →+* ℂ)),InfinitePlace.mk σ∈univ:=
  fun _ _=>mem_univ _
 simpa only [prod_const,InfinitePlace.card_filter_mk_eq,he] using
  prod_fiberwise_of_maps_to' hm (fun w=>R w.embedding)
end
end qa
end
section
open Finset NumberField
namespace qa.qh
variable {K:Type} [Field K] [NumberField K]
lemma qjK (f:𝓞 K ≃+* 𝓞 K) (I:Ideal (𝓞 K)) :
  Ideal.absNorm (Ideal.map f I)=Ideal.absNorm I:=
 Nat.card_congr (Ideal.quotientEquiv I (Ideal.map f I) f rfl).symm.toEquiv
end qa.qh
open qa.qh
end
section
open Finset Real
namespace qa.jd
open scoped ComplexConjugate
variable {A:Finset ℂ}
lemma qvK {α β:Type*} {A:Finset α} {I:Finset β} (q:α→β→ Prop)
  {p:α→ℝ} (hp : ∀ a,0≤ p a) (h : ∀ a∈A, ∃ i∈I,q a i) :
  ∑ a∈A,p a ≤ ∑ i∈I, ∑ a∈A.filter (fun a=>q a i),p a:=by
 simp only [sum_filter]
 rw [sum_comm]
 refine sum_le_sum fun a ha => ?_
 obtain ⟨i,hi,he⟩:=h _ ha
 refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x=>if q a x then p a else 0) ?_ hi)
 exact fun _ _=>by split <;> simp [hp]
end qa.jd
namespace qa.jd
variable {t:ℝ} {n p:ℕ} {S:Finset ℕ}
lemma qru (h : ∀ p∈S,Nat.Prime p) (n:ℕ) :
  ∑ p∈S with p ∣ n+1,log (p:ℝ)≤ log ((n:ℝ)+1):=by
 have hs:S.filter (fun p=>p ∣ n+1)⊆(n+1).primeFactors:=by
  intro p hp
  obtain ⟨hp,hd⟩:=mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨h _ hp,hd,by omega⟩
 refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
 ·exact fun p hp _=>log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
 ·have h' : ∀ p∈(n+1).primeFactors,0 < (p:ℝ):=
   fun p hp=>by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  rw [←log_prod (fun p hp=>(h' p hp).ne')]
  apply log_le_log (prod_pos h')
  rw [←Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (n+1))
lemma qoi (h : ∀ p∈S,Nat.Prime p) (n:ℕ) :
  ∑ p∈S,(↑(n/p):ℝ)*log p≤(n:ℝ)*log n:=by
 calc
  _ = ∑ p∈S, ∑ a∈range n,if p ∣ a+1 then log p else 0:=by
   refine sum_congr rfl fun p _ => ?_
   rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  _ ≤ ∑ _∈range n,log (n:ℝ):=by
   rw [sum_comm]
   refine sum_le_sum fun a ha => ?_
   rw [←sum_filter]
   exact (qru h a).trans (log_le_log (by positivity)
    (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ha)))
  _=_:=by simp
lemma qoN (hp:0 < p) (hn:p≤ n) :
  (n:ℝ)*(p:ℝ)⁻¹≤2*(↑(n/p):ℝ):=by
 rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
 have hp':=Nat.div_pos hn hp
 have hh:n < p*(n/p)+p:=by
  have hv:=Nat.div_add_mod n p
  have:=Nat.mod_lt n hp
  omega
 have hu:p≤ p*(n/p):=Nat.le_mul_of_pos_right p hp'
 have h:n≤2*(n/p)*p:=by rw [mul_assoc,mul_comm (n/p)]; omega
 exact_mod_cast h
set_option maxHeartbeats 1800000 in
lemma qqD (h : ∀ p∈S,Nat.Prime p) (ht:1≤ t)
  (hs : ∀ p∈S,t≤(p:ℝ)∧(p:ℝ)≤ t^2) :
  ∑ p∈S,(p:ℝ)⁻¹≤4:=by
 rcases S.eq_empty_or_nonempty with h0|⟨p,hp⟩
 ·simp [h0]
 have hp':=h p hp
 have ht':1 < t:=by
  by_contra! h'
  have hh:=le_antisymm h' ht
  have hq:=(hs p hp).2
  rw [hh,one_pow] at hq
  exact hp'.one_lt.not_ge (by exact_mod_cast hq)
 let n:=⌊t^2⌋₊
 have hn (q) (hq:q∈S):q≤ n:=Nat.le_floor (hs q hq).2
 have hn':(0:ℝ) < n:=Nat.cast_pos.mpr (hp'.pos.trans_le (hn p hp))
 have hl:=Real.log_pos ht'
 apply le_of_mul_le_mul_left _ (mul_pos hn' hl)
 rw [mul_sum]
 have hu (p) (hp:p∈S) :
   n*log t*(p:ℝ)⁻¹≤2*((↑(n/p):ℝ)*log p):=by
  rw [mul_right_comm,←mul_assoc]
  exact mul_le_mul (qoN (h p hp).pos (hn _ hp))
   (log_le_log (by positivity) (hs p hp).1) hl.le (by positivity)
 refine (sum_le_sum hu).trans ?_
 rw [←mul_sum]
 have hu:=log_le_log hn' (Nat.floor_le (sq_nonneg t))
 rw [log_pow] at hu
 push_cast at hu
 linarith [qoi h n,mul_le_mul_of_nonneg_left hu hn'.le]
end qa.jd
namespace qa.jd
open scoped ComplexConjugate
variable {D:Finset ℂ}
open qa.qh
variable {x:ℂ}
variable {ι:Type} [DecidableEq ι] {I:Finset ι} {i:ι}
lemma qna {α β:Type*} {D:Finset α} {I:Finset β} (q:α→β→ Prop)
  (h : ∀ x∈D, ∃ i∈I,q x i) :
  (D.card:ℝ) ≤ ∑ i∈I,((D.filter fun x=>q x i).card:ℝ):=by
 simpa only [sum_const,nsmul_eq_mul,mul_one] using
  qvK q (p:=fun _=>1) (fun _=>zero_le_one) h
end qa.jd
namespace qa.jd
open scoped ComplexConjugate
variable {D B:Finset ℂ}
open qa.qh
variable {x y:ℂ}
lemma qfE {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {D:Finset α}
  {f:α→β} {g:α→γ} (h : ∀ x∈D, ∀ y∈D,f x=f y→ g x=g y) :
  (D.image g).card≤(D.image f).card:=by
 have hs:Set.SurjOn g ↑D ↑(D.image g):=by rw [coe_image]; exact Set.surjOn_image ..
 obtain ⟨B,hb,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn _ _ hs
 have hj:Set.InjOn f ↑B:=fun _ hx _ hy hh=>hi hx hy (h _ (hb hx) _ (hb hy) hh)
 rw [←he,card_image_of_injOn hi,←card_image_of_injOn hj]
 exact card_le_card (image_subset_image hb)
end qa.jd
end
section
open Finset Real Filter
namespace qa.qq
variable {a:ℝ}
lemma grows (ha:0 < a) (t:ℝ) :
  ∀ᶠ x in atTop,t≤ exp (a*x):=
 (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
lemma qtn (x y:ℝ) (n:ℕ):exp x^n≤ exp y ↔ (n:ℝ)*x≤ y:=by
 rw [←exp_nat_mul,exp_le_exp]
end qa.qq
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qk
variable {x p:ℂ}
lemma qeD (h:x≠0) (v:ℂ):Function.Injective (fun p=>x*p+v):=by
 exact fun _ _ he=>mul_left_cancel₀ h (add_right_cancel he)
end qa.qk
namespace qa.qe
open qk
variable {k m n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {a h:ℝ} {l:ℕ}
lemma qjs (h : ∀ n:ℕ,k^n≤ l^n*m):k≤ l:=by
 by_contra! hn
 have hk:(0:ℝ) < k:=by exact_mod_cast (Nat.zero_le _).trans_lt hn
 have hu:(l:ℝ)/k < 1:=(div_lt_one hk).mpr (by exact_mod_cast hn)
 obtain ⟨n,h₁⟩:=exists_pow_lt_of_lt_one
  (show 0 < ((m:ℝ)+1)⁻¹ by positivity) hu
 rw [div_pow,←one_div,div_lt_div_iff₀ (by positivity) (by positivity)] at h₁
 have hv:(k:ℝ)^n≤(l:ℝ)^n*m:=by exact_mod_cast h n
 nlinarith [pow_nonneg (Nat.cast_nonneg l:(0:ℝ)≤ l) n]
lemma qkY (M:ℕ) (ha:10≤ a) (hm:exp (a/4)≤ M) :
  ∃ m:ℕ,m≤ M∧exp (a/4)≤ m∧(m:ℝ)*(m+1)≤ exp a:=by
 refine ⟨⌈exp (a/4)⌉₊,Nat.ceil_le.mpr hm,Nat.le_ceil _,?_⟩
 have h:=Nat.ceil_lt_add_one (exp_pos (a/4)).le
 have h':1≤ exp (a/4):=one_le_exp_iff.mpr (by linarith)
 have hx:6≤ exp (a/2):=by linarith [add_one_le_exp (a/2)]
 calc
  _≤(2*exp (a/4))*(3*exp (a/4)):=by gcongr <;> linarith
  _=6*(exp (a/4)*exp (a/4)):=by ring
  _≤ exp (a/2)*(exp (a/4)*exp (a/4)):=by gcongr
  _=_:=by rw [←exp_add,←exp_add]; congr 1; ring
end qa.qe
namespace qa.qe
open qk
variable {x:ℂ}
variable {u:ℂ} {e h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
lemma qeq (x:𝓞 L₀):(Algebra.trace ℤ (𝓞 L₀) x:ℚ)=Algebra.trace ℚ L₀ (x:L₀):=
 (Algebra.trace_localization (Rₘ:=ℚ) (Sₘ:=L₀) ℤ ℤ⁰ x).symm
lemma qW (h : ‖u‖ = 1):u≠0:=fun e=>by simp [e] at h
end qa.qe
namespace qa.qe
open qk
variable {k n:ℕ}
variable {i:ℕ}
lemma qiM (n k:ℕ) : ∑ i∈range (k+1),n^i≤(n+1)^k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [sum_range_succ',pow_succ,mul_add]
  simp only [pow_succ,pow_zero,←sum_mul]
  nlinarith [show 0 < (n+1)^k by positivity]
end qa.qe
namespace qa.qe
open qk
variable {P U A B:Finset ℂ} {x y p t z:ℂ} {C H R J N X Y K:ℝ} {k m n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ}
variable {u v w γ:ℂ} {a b e h Z T:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace qC
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
lemma qtJ (hn:0 < n) (hh:log n≤ H) :
  (rankOfDiscrBdd n:ℝ)≤2*(H+3):=by
 have hn':(1:ℝ)≤ n:=by exact_mod_cast hn
 have hH:=(log_nonneg hn').trans hh
 have hl:(1:ℝ)/2≤ log (3*π/4):=
  (by linarith [log_two_gt_d9]:(1:ℝ)/2≤ log 2).trans
   (log_le_log (by norm_num) (by linarith [pi_gt_three]))
 have hp:0 < log (3*π/4):=by linarith
 have hq:0≤ log (9/4*(n:ℝ)):=log_nonneg (by linarith)
 rw [rankOfDiscrBdd,Nat.cast_max,Nat.cast_one]
 apply max_le (by linarith)
 refine (Nat.floor_le (div_nonneg hq hp.le)).trans ((div_le_iff₀ hp).mpr ?_)
 rw [log_mul (by norm_num) (by positivity)]
 nlinarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<9/4)]
lemma qqg (hn:0 < n) (hh:log n≤ H) :
  (boundOfDiscBdd n:ℝ)+1≤ exp (3*H+10):=by
 have hn':(1:ℝ)≤ n:=by exact_mod_cast hn
 have hH:=(log_nonneg hn').trans hh
 have he:(n:ℝ)≤ exp H:=(log_le_iff_le_exp (by positivity)).mp hh
 have hs : √(n:ℝ)≤ exp H:=le_trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) he
 have hp:(2:ℝ)^rankOfDiscrBdd n≤ exp (2*(H+3)):=by
  refine (pow_le_pow_left₀ (by norm_num)
   (by linarith [add_one_le_exp 1]:(2:ℝ)≤ exp 1) _).trans ?_
  rw [←exp_nat_mul,mul_one,exp_le_exp]
  exact qtJ hn hh
 have h:=mul_le_mul hs hp (by positivity) (exp_pos _).le
 rw [←exp_add] at h
 unfold boundOfDiscBdd
 push_cast
 rw [show 3*H+10=H+2*(H+3)+4 by ring,exp_add]
 nlinarith [add_one_le_exp 4,one_le_exp (by positivity:0≤ H+2*(H+3))]
lemma vC (K:Type) [Field K] [NumberField K] :
  0≤ log |(NumberField.discr K:ℝ)|:=by
 apply log_nonneg
 exact_mod_cast (Int.one_le_abs (discr_ne_zero K))
lemma qwz (hb:0 < b) (hy:b≤ Y) :
  √b*(1/b - 1/Y)≤2*(1/√b - 1/√Y):=by
 have hY:=hb.trans_le hy
 have h₁:=Real.sqrt_pos_of_pos hb
 have h₂:=Real.sqrt_pos_of_pos hY
 have hg : ∀ x y:ℝ,0 < x→0 < y →
   x*(1/x^2 - 1/y^2)≤2*(1/x - 1/y):=by
  intro x y hx hy
  field_simp
  nlinarith [sq_nonneg (x-y)]
 simpa only [Real.sq_sqrt hb.le,Real.sq_sqrt hY.le] using hg _ _ h₁ h₂
end qC
namespace qj
open scoped IntermediateField
section Tower
variable {k₀ L:Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L] [Algebra k₀ L] {c:𝓞 k₀} {v₁ w₁:𝓞 L}
lemma qqv (c:𝓞 k₀):((algebraMap (𝓞 k₀) (𝓞 L)) c:L)=(algebraMap k₀ L) (c:k₀):=by
 change algebraMap (𝓞 L) L ((algebraMap (𝓞 k₀) (𝓞 L)) c)=(algebraMap k₀ L) (algebraMap (𝓞 k₀) k₀ c)
 rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
lemma qwg (hc:c≠0) (h : ∀ y:𝓞 L,c ∣ (Algebra.intTrace (𝓞 k₀) (𝓞 L)) (v₁*y)) :
  (v₁:L)/(algebraMap k₀ L) (c:k₀)∈Submodule.traceDual (𝓞 k₀) k₀ (1:Submodule (𝓞 L) L):=by
 rw [Submodule.mem_traceDual]
 intro z hz
 obtain ⟨y,rfl⟩:=Submodule.mem_one.mp hz
 obtain ⟨w,hw⟩:=h y
 refine ⟨w,?_⟩
 have hn:(c:k₀)≠0:=fun he=>hc (RingOfIntegers.ext he)
 rw [Algebra.traceForm_apply,div_mul_eq_mul_div,div_eq_inv_mul,←map_inv₀,
  ←Algebra.smul_def,map_smul,smul_eq_mul,←div_eq_inv_mul,eq_div_iff hn,mul_comm]
 change _=Algebra.trace k₀ L (algebraMap (𝓞 L) L v₁*algebraMap (𝓞 L) L y)
 rw [←map_mul (algebraMap (𝓞 L) L),←Algebra.algebraMap_intTrace (A:=𝓞 k₀),hw]
 <;> rfl
lemma qwx (hc:c≠0) (h : ∀ y:𝓞 L,c ∣ (Algebra.intTrace (𝓞 k₀) (𝓞 L)) (v₁*y))
  (he:w₁∈differentIdeal (𝓞 k₀) (𝓞 L)):(algebraMap (𝓞 k₀) (𝓞 L)) c ∣ w₁*v₁:=by
 have ht:(w₁:L)∈IsLocalization.coeSubmodule L (differentIdeal (𝓞 k₀) (𝓞 L)):=
  (IsLocalization.mem_coeSubmodule _ _).mpr ⟨w₁,he,rfl⟩
 rw [coeSubmodule_differentIdeal _ k₀,Submodule.mem_div_iff_forall_mul_mem] at ht
 obtain ⟨z,hz⟩:=Submodule.mem_one.mp (ht _ (qwg hc h))
 refine ⟨z,RingOfIntegers.ext ?_⟩
 have hn:(c:k₀)≠0:=fun he=>hc (RingOfIntegers.ext he)
 rw [←mul_div_assoc,eq_div_iff ((map_ne_zero (algebraMap k₀ L)).mpr hn),mul_comm] at hz
 change algebraMap (𝓞 L) L (w₁*v₁)=algebraMap (𝓞 L) L ((algebraMap (𝓞 k₀) (𝓞 L)) c*z)
 rw [map_mul,map_mul]
 exact hz.symm.trans (congrArg (fun u=>u*algebraMap (𝓞 L) L z) (qqv c).symm)
lemma qmc {I J:Ideal (𝓞 L)} {B₀:Ideal (𝓞 k₀)}
  (h : ∀ b∈B₀, ∀ y∈I,(algebraMap (𝓞 k₀) (𝓞 L)) b*y∈J):B₀.map (algebraMap (𝓞 k₀) (𝓞 L))*I≤ J:=by
 have ht:B₀.map (algebraMap (𝓞 k₀) (𝓞 L))≤ J.colon (I:Set (𝓞 L)):=
  Ideal.map_le_iff_le_comap.mpr fun b hb=>Submodule.mem_colon.mpr (h _ hb)
 exact Ideal.mul_le.mpr fun x hx y hy=>Submodule.mem_colon.mp (ht hx) y hy
end Tower
lemma qaA {I:Ideal (𝓞 L₀)} (h:I≠0):Ideal.absNorm I≠0:=
 mt Ideal.absNorm_eq_zero_iff.mp h
end qj
namespace qj
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
lemma qss (x:L₀) (hx:x≠0) :
  ∑ w:InfinitePlace L₀,(w.mult:ℝ)*log (w x)=log (↑|(Algebra.norm ℚ) x|:ℝ):=by
 rw [←InfinitePlace.prod_eq_abs_norm,log_prod (fun w _ =>
  pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne')]
 simp only [log_pow]
end qj
namespace qj
open scoped IntermediateField
namespace qQ
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {A₀:Submodule ℤ M₀} {b₀:Module.Basis ι ℤ M₀} {v₀:ι→ M₀}
lemma coord (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀) (a:ι→ℤ) (i:ι) :
  b₀.det (Function.update v i (∑ j,a j • v j))=a i*b₀.det v:=by
 rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
  AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
 intro j _ h
 rw [AlternatingMap.map_update_smul,
  b₀.det.map_eq_zero_of_eq _ (i:=j) (j:=i) (by simp [h]) h,smul_zero]
lemma qjb (hb:b₀.det v₀≠0):LinearIndependent ℤ v₀:=by
 refine Fintype.linearIndependent_iff.mpr ?_
 intro a ha i
 have he:=coord b₀ v₀ a i
 rw [ha,AlternatingMap.map_update_zero] at he
 exact (mul_eq_zero.mp he.symm).resolve_right hb
set_option maxHeartbeats 1800000 in
lemma qom {N:Submodule ℤ M₀} (hl:N≤ A₀) (hn:N.toAddSubgroup.index≠0)
  (ha : ∀ x∈S₀,x∈A₀) (he : ∀ x∈S₀, ∀ y∈S₀,x-y∈N→ x=y) :
  S₀.card*A₀.toAddSubgroup.index≤ N.toAddSubgroup.index:=by
 let K:=A₀.toAddSubgroup
 let H:=N.toAddSubgroup
 have eq:=AddSubgroup.relIndex_mul_index (show H≤ K from hl)
 have ht:H.relIndex K≠0:=left_ne_zero_of_mul (eq.symm ▸ hn:H.relIndex K*K.index≠0)
 let:=Nat.finite_of_card_ne_zero (α:=K ⧸ H.addSubgroupOf K) ht
 let f (x:S₀):K:=⟨x.val,ha _ x.property⟩
 have hi:Function.Injective (fun x:S₀=>(↑(f x):K ⧸ H.addSubgroupOf K)):=by
  intro x y hh
  exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
 have hu:S₀.card≤ H.relIndex K:=by
  have H₁:=Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α:=S₀),Fintype.card_coe] at H₁
  exact H₁
 exact (Nat.mul_le_mul_right _ hu).trans_eq eq
lemma qjc (h:b₀.det v₀≠0) :
  (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index=(b₀.det v₀).natAbs:=by
 have he:=Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (qjb h))
 have hh:Subtype.val ∘ (Module.Basis.span (qjb h))=v₀:=by
  funext i
  rw [Function.comp_apply,Module.Basis.span_apply]
 rw [hh] at he
 exact he.symm
end qQ
namespace qQ
lemma qoI (v:ι→𝓞 L₀) :
  (Algebra.discr ℤ v:ℚ)=Algebra.discr ℚ (fun i=>(v i:L₀)):=by
 have he:(Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
   Algebra.traceMatrix ℚ (fun i=>(v i:L₀)):=by
  ext i j
  change (Algebra.trace ℤ (𝓞 L₀) (v i*v j):ℚ)=_
  rw [qeq,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  rfl
 rw [Algebra.discr,Algebra.discr,←he,←RingHom.map_det]
 rfl
end qQ
namespace qB
lemma qpT (hz:0 < Z) (k:ℕ) :
  ∑ j∈range k,exp (-Z)^j≤ exp (1/(exp Z-1)):=by
 have h₁:=sub_pos.mpr (one_lt_exp_iff.mpr hz)
 have h₂:=sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
 have h:=geom_sum_mul_neg (exp (-Z)) k
 refine le_trans ?_ (add_one_le_exp _)
 apply le_of_mul_le_mul_right _ h₂
 rw [h]
 refine (sub_le_self _ (by positivity)).trans_eq ?_
 rw [exp_neg]
 have he:=exp_pos Z
 field_simp
 <;> ring
end qB
lemma qsm (hu : ‖u‖ = 1):u*conj u=1:=by
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
 simp
end qj
namespace ql
open qa.qw
variable {ι₀:Type} {A₀:AddSubgroup ℂ} {Q₀:Finset ι₀} {W₀:ι₀→ℝ}
lemma qwH {s t u v:ℝ} (hs:0≤ s) (ht:0≤ t) :
  2*(s*u)*(t*v)≤ s*u^2*t+t*v^2*s:=by
 linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u-v))]
set_option maxHeartbeats 1800000 in
lemma quL {K:ι₀→ι₀→ℝ} (hw : ∀ i∈Q₀,0≤ W₀ i)
  (hn : ∀ i∈Q₀, ∀ j∈Q₀,0≤ K i j)
  (hs : ∀ i∈Q₀, ∀ j∈Q₀,K i j=K j i)
  (hr : ∀ i∈Q₀, ∑ j∈Q₀,W₀ j*K i j≤ C)
  (v:ι₀→ℝ) :
  ∑ i∈Q₀, ∑ j∈Q₀,(W₀ i*v i)*(W₀ j*v j)*K i j ≤
   C * ∑ i∈Q₀,W₀ i*(v i)^2:=by
 let g i j:=W₀ i*(v i)^2*(W₀ j*K i j)
 have h₀ : ∑ i∈Q₀, ∑ j∈Q₀,g i j≤ C * ∑ i∈Q₀,W₀ i*(v i)^2:=by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  unfold g
  rw [←Finset.mul_sum,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hr _ hi) (mul_nonneg (hw _ hi) (sq_nonneg _))
 have h₁:2*(∑ i∈Q₀, ∑ j∈Q₀,(W₀ i*v i)*(W₀ j*v j)*K i j) ≤
   ∑ i∈Q₀, ∑ j∈Q₀,(g i j+g j i):=by
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i hi=>sum_le_sum fun j hj => ?_
  unfold g
  rw [hs j hj i hi]
  linarith only [mul_le_mul_of_nonneg_right
   (qwH (u:=v i) (v:=v j) (hw i hi) (hw j hj)) (hn i hi j hj)]
 simp only [sum_add_distrib] at h₁
 have he:=sum_comm (s:=Q₀) (t:=Q₀) (f:=g)
 linarith only [h₀,h₁,he]
lemma qdD (hb : ∀ z∈B,z∈A₀) (hx:x∈m • B):x∈A₀:=by
 obtain ⟨t,ht⟩:=mem_nsmul.mp hx
 rw [List.sum_ofFn] at ht
 exact ht ▸ A₀.sum_mem fun i _=>hb _ (t i).property
end ql
namespace ql
open qa.qw
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ]
variable {H₀:Finset Γ}
set_option maxHeartbeats 1800000 in
lemma quH (h₀:0∈H₀) (hs : ∀ x∈H₀, -x∈H₀)
  (he:AddSubgroup.closure (H₀:Set Γ) = ⊤)
  (hn:(n+1) • H₀⊆n • H₀):n • H₀=univ:=by
 rw [succ_nsmul] at hn
 apply eq_univ_of_forall
 intro x
 have hx:x∈AddSubgroup.closure (H₀:Set Γ):=he.symm ▸ AddSubgroup.mem_top _
 have ht : ∀ y∈n • H₀,y+x∈n • H₀∧y+(-x)∈n • H₀:=by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
   exact fun y hy=>⟨hn (add_mem_add hy hx),hn (add_mem_add hy (hs x hx))⟩
  | zero=>simp
  | add a b _ _ ha hb =>
   intro y hy
   rw [←add_assoc,neg_add,←add_assoc]
   exact ⟨(hb _ (ha _ hy).1).1,(hb _ (ha _ hy).2).2⟩
  | neg a _ ha=>simp only [neg_neg]; exact fun y hy=>(ha _ hy).symm
 have hz:(0:Γ)∈n • H₀:=
  Finset.nsmul_subset_nsmul_right h₀ (Nat.zero_le n) (by simp)
 simpa using (ht _ hz).1
set_option maxHeartbeats 1800000 in
lemma qqb (h₀:0∈H₀) (hs : ∀ x∈H₀, -x∈H₀)
  (he:AddSubgroup.closure (H₀:Set Γ) = ⊤)
  (hn:(n+3) • H₀≠univ) :
  (n • H₀).card+H₀.card≤((n+3) • H₀).card:=by
 have htt : ¬ ((n+2) • H₀⊆(n+1) • H₀):=by
  intro ht
  have hu:=quH h₀ hs he ht
  apply hn
  exact eq_univ_of_forall fun x=>nsmul_subset_nsmul_right h₀
   (show n+1≤ n+3 by omega) (by rw [hu]; exact mem_univ x)
 obtain ⟨x,hx,hx'⟩:=not_subset.mp htt
 have hd:Disjoint (n • H₀) (x+ᵥ H₀):=by
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨z,hz,rfl⟩:=mem_vadd_finset.mp hy'
  apply hx'
  rw [succ_nsmul]
  simpa only [vadd_eq_add,add_neg_cancel_right] using add_mem_add hy (hs _ hz)
 rw [←card_vadd_finset x H₀,←card_union_of_disjoint hd]
 apply card_le_card
 apply union_subset (nsmul_subset_nsmul_right h₀ (by omega))
 rw [show n+3=(n+2)+1 from rfl,succ_nsmul]
 intro y hy
 obtain ⟨z,hz,rfl⟩:=mem_vadd_finset.mp hy
 exact add_mem_add hx hz
lemma grows (h₀:0∈H₀) (hs : ∀ x∈H₀, -x∈H₀)
  (he:AddSubgroup.closure (H₀:Set Γ) = ⊤)
  (hn:(3*n) • H₀≠univ) :
  n*H₀.card≤((3*n) • H₀).card:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [Nat.mul_succ] at hn ⊢
  rw [Nat.succ_mul]
  have hn':(3*n) • H₀≠univ:=by
   intro h
   exact hn (eq_univ_of_forall fun x =>
    nsmul_subset_nsmul_right h₀ (show 3*n≤3*n+3 by omega)
     (by rw [h]; exact mem_univ x))
  exact (Nat.add_le_add_right (ih hn') _).trans (qqb h₀ hs he hn)
end ql
namespace ql
open qa.qw
variable {α:Type}
open qj
open qq ql qj
namespace qt
lemma qbB {α β:Type*} {A:Finset α} {I:Finset β}
  (p:α→β→ Prop) (h : ∀ x∈A, ∃ i∈I,p x i)
  (f:β→ℝ)
  (hc : ∀ i∈I, ∀ A'⊆A,(∀ x∈A',p x i)→(A'.card:ℝ)≤ f i) :
  (A.card:ℝ) ≤ ∑ i∈I,f i:=by
 let B i:=A.filter fun x=>p x i
 have he:A⊆I.biUnion B:=by
  intro x hx
  obtain ⟨i,hi,hp⟩:=h _ hx
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hp⟩⟩
 refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
 rw [Nat.cast_sum]
 exact sum_le_sum fun i hi=>hc i hi (B i) (filter_subset ..) fun _ hx=>(mem_filter.mp hx).2
lemma qop {α β:Type*} {A:Finset α} {I:Finset β}
  (p:α→β→ Prop) (h : ∀ x∈A, ∃ i∈I,p x i)
  (hc : ∀ i∈I, ∀ A'⊆A,(∀ x∈A',p x i)→(A'.card:ℝ)≤ C) :
  (A.card:ℝ)≤ I.card*C:=by
 simpa only [sum_const,nsmul_eq_mul] using qbB p h (fun _=>C) hc
lemma qpp {α:Type} {T:Finset α} {f:α→ℝ} (hf : ∀ i∈T,0≤ f i) :
  ∏ i∈T,(1+f i)≤ exp (∑ i∈T,f i):=by
 rw [exp_sum]
 refine prod_le_prod (fun _ hi=>add_nonneg zero_le_one (hf _ hi)) fun i _ => ?_
 rw [add_comm]
 exact add_one_le_exp _
set_option maxHeartbeats 1800000 in
lemma qio {α:Type} {T:Finset α} {D:Finset (Finset α)} {f:α→ℝ}
  (hf : ∀ i∈T,0≤ f i) (h : ∀ s∈D,s⊆T∧k≤ s.card) (ha:0≤ a) :
  ∑ s∈D, ∏ i∈s,f i≤ exp (exp a*(∑ i∈T,f i) - k*a):=by
 let g i:=exp a*f i
 have hg : ∀ i∈T,0≤ g i:=fun _ hi=>mul_nonneg (exp_pos _).le (hf _ hi)
 have he:=qpp hg
 rw [prod_one_add] at he
 rw [exp_sub,le_div_iff₀ (exp_pos _),Finset.sum_mul,Finset.mul_sum]
 refine le_trans ?_ he
 have hu:D⊆T.powerset:=fun _ hs=>mem_powerset.mpr (h _ hs).1
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun s hs _ =>
  prod_nonneg fun i hi=>hg _ (mem_powerset.mp hs hi)))
 refine sum_le_sum fun s hs => ?_
 unfold g
 rw [prod_mul_distrib,prod_const,mul_comm,←exp_nat_mul]
 exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h s hs).2) ha))
  (prod_nonneg fun i hi=>hf _ ((h s hs).1 hi))
lemma qfn {α:Type*} {D:Finset α} (p q:α→ Prop)
  (hp : ∀ A⊆D,(∀ x∈A,p x)→(A.card:ℝ)≤ C)
  (hq : ∀ A⊆D,(∀ x∈A,q x)→(A.card:ℝ)≤ H)
  (he : ∀ x∈D,p x ∨ q x):(D.card:ℝ)≤ C+H:=by
 have hh:=card_filter_add_card_filter_not (s:=D) p
 rw [←hh,Nat.cast_add]
 exact add_le_add (hp _ (filter_subset ..) fun _ h=>(mem_filter.mp h).2)
  (hq _ (filter_subset ..) fun _ h =>
   (he _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)
lemma qvN {α β:Type*} [DecidableEq β] {A:Finset α} {f:α→β} {g:α→ℝ}
  (ha:((A.image f).card:ℝ)≤ C) (hb:0≤ R)
  (h : ∀ y∈A.image f, ∀ B⊆A,(∀ x∈B,f x=y) → ∑ x∈B,g x≤ R) :
  ∑ x∈A,g x≤ C*R:=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
 rw [←nsmul_eq_mul,←sum_fiberwise_of_maps_to (fun _ h=>mem_image_of_mem f h)]
 exact Finset.sum_le_card_nsmul _ _ _ fun _ hy =>
  h _ hy _ (filter_subset ..) (fun _ hx=>(mem_filter.mp hx).2)
end qt
end ql
namespace ql
open qa.qw
variable {α:Type}
open qj
namespace Wide
open qq qt
lemma qpJ (q:ℚ) : ‖(q:ℂ) - ↑⌊q⌋‖ ≤ 1:=by
 rw [show (q:ℂ) - ↑⌊q⌋ = ↑(q - ↑⌊q⌋ : ℚ) by push_cast; rfl,Complex.norm_ratCast]
 exact_mod_cast (abs_le.mpr ⟨by linarith [Int.floor_le q],
  by linarith [Int.lt_floor_add_one q]⟩ : |q - ↑⌊q⌋| ≤ 1)
lemma far {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {f:AddChar Γ ℂ} (hf:f≠1) :
  ∃ x,1 ≤ ‖f x - 1‖:=by
 by_contra! h
 have hh:=(norm_sum_le (univ:Finset Γ) (fun x=>f x - 1)).trans_lt
  (sum_lt_sum_of_nonempty univ_nonempty (fun x _=>h x))
 simpa [sum_sub_distrib,AddChar.sum_eq_zero_of_ne_one hf] using hh
lemma qvf {a:ℝ} (ha:0 < a) (hb:a≤1/4)
  (h:((n • U).card:ℝ) < exp (n*a)) :
  ∃ k < n,2*(((k • U+U).card:ℝ) - (k • U).card)≤4*a*(k • U).card:=by
 have e:exp a≤1+2*a:=(exp_bound_div_one_sub_of_interval ha.le
  (by linarith)).trans ((div_le_iff₀ (by linarith:0 < 1-a)).mpr (by nlinarith))
 by_contra! hn
 suffices hh : ∀ i≤ n,exp (i*a)≤((i • U).card:ℝ) from (not_le.mpr h) (hh n le_rfl)
 intro i hi
 induction i with
 | zero=>simp
 | succ i ih =>
  have hi':i < n:=hi
  rw [Nat.cast_succ,add_mul,one_mul,exp_add,add_smul,one_smul]
  refine (mul_le_mul (ih hi'.le) e (exp_pos _).le (Nat.cast_nonneg _)).trans ?_
  linarith [hn i hi']
lemma qkU {ι ι':Type} (S:Finset ι) (t:ι→ Finset ι')
  (a:ι→ℝ) (b:ι'→ℝ) :
  ∑ i∈S,a i * ∑ j∈t i,b j =
  ∑ j∈S.biUnion t,(∑ i∈S with j∈t i,a i)*b j:=by
 simp only [sum_filter,mul_sum,sum_mul,ite_mul,zero_mul]
 rw [sum_comm (s:=S.biUnion t)]
 refine sum_congr rfl fun i hi => ?_
 rw [←sum_filter]
 have h:(S.biUnion t).filter (· ∈ t i)=t i:=by
  ext j
  exact mem_filter.trans ⟨And.right,fun hj=>⟨mem_biUnion.mpr ⟨i,hi,hj⟩,hj⟩⟩
 rw [h]
end Wide
namespace Wide
open qq qt
lemma qlp (m n:ℕ) : √(m:ℝ)*√(n:ℝ)≤ m+n:=by
 nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m),
  Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (√(m:ℝ)-√(n:ℝ)),
  Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
lemma qwp (hy:1000≤ Y):exp (-Y/3)≤1/100:=by
 rw [show -Y/3 = -(Y/3) by ring,exp_neg,inv_eq_one_div]
 gcongr
 linarith [add_one_le_exp (Y/3)]
namespace qF
open qB
lemma qbO (P:Finset ℂ):P.offDiag⊆P ×ˢ P:=fun _ hs =>
 mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩
lemma qoo {α β:Type} [DecidableEq α] [DecidableEq β] {A:Finset α}
  (B:Finset β) {w:α→β→ℕ} (m:ℕ) (n:ℕ)
  (hc:B.card≤ n) (hw : ∀ x∈A, ∀ y,w x y≤ m)
  (hz : ∀ x∈A, ∀ y ∉ B,w x y=0) :
  ((A.image w).card:ℝ)≤((m:ℝ)+1)^n:=by
 let f (x:α) (y:B):Fin (m+1):=⟨min (w x y.val) m,by omega⟩
 have hi:(A.image w).card≤(A.image f).card:=by
  apply jd.qfE
  intro x hx z hz' he
  funext y
  by_cases hy:y∈B
  ·have h:=congrArg Fin.val (congrFun he ⟨y,hy⟩)
   simpa only [f,min_eq_left (hw _ hx y),min_eq_left (hw _ hz' y)] using h
  rw [hz _ hx _ hy,hz _ hz' _ hy]
 refine (Nat.cast_le.mpr (hi.trans (card_le_univ _))).trans ?_
 rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
 push_cast
 exact pow_le_pow_right₀ (by simp) hc
end qF
namespace qF
open qB
lemma qjE (hx:0≤ X):log (exp X+1)≤ X+1:=by
 apply (log_le_iff_le_exp (by positivity)).mpr
 rw [exp_add]
 nlinarith [one_le_exp_iff.mpr hx,add_one_le_exp 1]
namespace qM
lemma qie {α β γ:Type*} [DecidableEq β] [DecidableEq γ]
  {U:Finset α} {f:α→β} {g:α→γ}
  (h : ∀ x∈U, ∀ y∈U,f x=f y→ g x=g y)
  (hn:((U.image f).card:ℝ)≤ N):((U.image g).card:ℝ)≤ N:=by
 rw [←mul_one N]
 refine qcx g hn zero_le_one fun B hb hh => ?_
 apply Nat.cast_le_one.mpr
 refine card_le_one.mpr ?_
 intro u hu v hv
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
 obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
 exact h _ (hb hx) _ (hb hy) (hh _ hx _ hy)
end qM
namespace Rebox
lemma qhX {α β:Type*} {A:Finset α} {I:Finset β}
  (p:α→β→ Prop) (h : ∀ x∈A, ∃ i∈I,p x i)
  (hc : ∀ i∈I, ∀ A'⊆A,(∀ x∈A',p x i)→(A'.card:ℝ)≤ C) :
  (A.card:ℝ)≤ I.card*C:=by
 simpa only [sum_const,nsmul_eq_mul] using qbB p h (fun _=>C) hc
end Rebox
end qF
end Wide
end ql
end qa.qe
end
end
end

open Filter Finset Real NumberField EuclideanGeometry NumberField.hermiteTheorem
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  let l (P:Finset ℂ)(t:ℝ):=(let Y:=exp (0.000000001*t); ∃(k r:ℕ)(β:Fin r→ℂ)(M:Fin r→ℕ)(U A:Finset ℂ)(f:ℂ→ℂ)(g:ℂ→Fin r→ℤ), let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ);let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0<k∧P.Nonempty∧((P-P).card:ℝ)≤exp k*P.card∧(k:ℝ)≤Y∧(r:ℝ)≤Y∧(∀i,0<M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧(∀p∈P,f p∈A)∧(∀p∈P,∀i,|(g p i:ℝ)|≤2*M i)∧(∀p∈P,p=f p+v (g p))∧(A.card:ℝ)≤exp Y∧(P.card:ℝ)≤exp Y*U.card∧(U.card:ℝ)≤exp Y*P.card);let L (n:ℕ):=log (2*(n:ℝ));let a (P:Finset ℂ)(K:Subfield ℂ)[NumberField K] (t:ℝ):= let d:ℝ:=Module.finrank ℚ K;let H:=exp (3*t); (∀z∈K,conj z∈K)∧(∃z∈K,conj z≠ z)∧d≤ t^3∧2≤ P.card∧exp (1000000000000*t)≤ L P.card∧(distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧log |(discr K:ℝ)|≤ H∧(∀x∈P,∃m:ℕ,0< m∧(m:ℝ)≤ exp H∧IsIntegral ℤ ((m:ℂ)*x))∧∀x∈P,∃z:K,(z:ℂ)=x∧∀σ:K→+*ℂ,‖σ z‖≤ exp (H+L P.card/d); ∀ᶠ t:ℝ in atTop,∀(P:Finset ℂ)(K:Subfield ℂ)[NumberField K],a P K t→ l P t→let X:=(1/10000:ℝ)*t;let e:=exp;let b (a:ℝ):=e (e (a*X));let n:ℝ:=P.card;let L:=log (2*n);let r:=e (-e (0.27*X));let δ:ℝ:=distinctDistances P; b 9<n∧(Module.finrank ℚ K:ℝ)≤ e (0.001*X)∧∃(w:ℝ)(D E:Finset (ℂ × ℂ))(S:Finset ((ℂ × ℂ) × (ℂ × ℂ))), 0< w∧e (0.4*X)≤ w*√L∧D⊆P ×ˢ P∧E⊆D∧(∀A⊆P,∀B⊆P,let a:ℝ:=(A.card:ℝ)*B.card;let u:=n*((A.card:ℝ)+B.card);let h:ℝ:=(D∩(A ×ˢ B)).card;h≤ w*(4*a+r*r*u)∧w*(1/4*a)≤ h+w*(r*r*u)∧h≤ w*(b 0.11*a+e (-e (20*X))*u))∧(∀c∈S,c.1∈P.offDiag∧c.2∈P.offDiag∧dist c.1.1 c.1.2=dist c.2.1 c.2.2)∧(let U:=S.image fun c=>(c.2.2-c.2.1)/(c.1.2-c.1.1);(∀u∈U,∃m:ℕ,0< m∧(m:ℝ)≤ b 2∧IsIntegral ℤ ((m:ℂ)*u)∧∃z:K,(z:ℂ)= (m:ℂ)*u∧∀σ:K→+*ℂ,‖σ z‖≤ b 2)∧((U.image fun u (p:IsDedekindDomain.HeightOneSpectrum (𝓞 K))=>let v:=p.valuation K;if (ringChar (IsLocalRing.ResidueField v.valuationSubring):ℝ)≤ b 0.012 then v (if h:u∈K then ⟨u,h⟩ else 0) else 1).card:ℝ)+1≤ b 0.11)∧(∀A⊆E,(A.card:ℝ)^2≤δ*e (0.04*X)*(((S∩(A ×ˢ A)).card:ℝ)+w*e (0.22*X)*n^3))∧(D.card:ℝ)≤ E.card+w*e (-0.04*X)*n^2

def H2 : Prop :=
  let b:=fun (P:Finset ℂ)(T d:ℝ)=> ∃(K:Subfield ℂ)(_:NumberField K),(∀z∈K,conj z∈K)∧(Module.finrank ℚ K:ℝ)≤ d∧∃(u v:ℂ)(_:u≠0)(h:∀z∈P,u*z+v∈K)(I:FractionalIdeal (𝓞 K)⁰ K)(R:(K→+*ℂ)→ℝ), I≠0∧(∀σ,0<R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧log |(discr K:ℝ)|≤ T∧(∏ σ,R σ)≤(P.card:ℝ)*exp T*(FractionalIdeal.absNorm I:ℝ)∧(∀z (hz:z∈P)(σ:K→+*ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧(∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ exp T∧(m:K)*(⟨u*z+v,h z hz⟩:K)∈I); (∃C:ℝ,1≤ C∧∀P:Finset ℂ,∀E⊆P ×ˢ P, ∀(G:Finset (ℂ × ℂ))(t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→ (∀g∈G,‖g.1‖=1)→ (∀g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→ (G.card:ℝ)*t^2≤ C*N*E.card)→ ∀ᶠ t:ℝ in atTop,∀(P:Finset ℂ)(K:Subfield ℂ)[NumberField K],(∀z∈K,conj z∈K)→(Module.finrank ℚ K:ℝ)≤(t/2)^3→2≤ P.card→(distinctDistances P:ℝ)*√(log (2*(P.card:ℝ)))/P.card≤1→∀k:ℕ,0< k→((P-P).card:ℝ)≤exp k*P.card→(k:ℝ)≤exp (0.000000001*t)→let X:=(1/10000:ℝ)*t;(let e:=exp;let b (a:ℝ):=e (e (a*X));let n:ℝ:=P.card;let L:=log (2*n);let r:=e (-e (0.27*X));let δ:ℝ:=distinctDistances P; b 9<n∧(Module.finrank ℚ K:ℝ)≤ e (0.001*X)∧∃(w:ℝ)(D E:Finset (ℂ × ℂ))(S:Finset ((ℂ × ℂ) × (ℂ × ℂ))), 0< w∧e (0.4*X)≤ w*√L∧D⊆P ×ˢ P∧E⊆D∧(∀A⊆P,∀B⊆P,let a:ℝ:=(A.card:ℝ)*B.card;let u:=n*((A.card:ℝ)+B.card);let h:ℝ:=(D∩(A ×ˢ B)).card;h≤ w*(4*a+r*r*u)∧w*(1/4*a)≤ h+w*(r*r*u)∧h≤ w*(b 0.11*a+e (-e (20*X))*u))∧(∀c∈S,c.1∈P.offDiag∧c.2∈P.offDiag∧dist c.1.1 c.1.2=dist c.2.1 c.2.2)∧(let U:=S.image fun c=>(c.2.2-c.2.1)/(c.1.2-c.1.1);(∀u∈U,∃m:ℕ,0< m∧(m:ℝ)≤ b 2∧IsIntegral ℤ ((m:ℂ)*u)∧∃z:K,(z:ℂ)= (m:ℂ)*u∧∀σ:K→+*ℂ,‖σ z‖≤ b 2)∧((U.image fun u (p:IsDedekindDomain.HeightOneSpectrum (𝓞 K))=>let v:=p.valuation K;if (ringChar (IsLocalRing.ResidueField v.valuationSubring):ℝ)≤ b 0.012 then v (if h:u∈K then ⟨u,h⟩ else 0) else 1).card:ℝ)+1≤ b 0.11)∧(∀A⊆E,(A.card:ℝ)^2≤δ*e (0.04*X)*(((S∩(A ×ˢ A)).card:ℝ)+w*e (0.22*X)*n^3))∧(D.card:ℝ)≤ E.card+w*e (-0.04*X)*n^2)→∃Q⊆P,(1-exp (-(0.000003*t)))*P.card≤(Q.card:ℝ)∧b Q (exp (t/2)) ((t/2)^3)

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1.H2 := by
  intro hseed hbox hs
  dsimp only [H1,H2] at hseed hbox
  filter_upwards [hseed,hbox hs] with t h g P K nf ha hd hl
  have hcfg := h P K ha hl
  obtain ⟨hst,_,_,hm,hw,hf,_⟩ := ha
  obtain ⟨k,_,_,_,_,_,_,_,hk,_,hΔ,hkY,_⟩ := hl
  exact g P K hst hd hm hf k hk hΔ hkY hcfg
end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1
