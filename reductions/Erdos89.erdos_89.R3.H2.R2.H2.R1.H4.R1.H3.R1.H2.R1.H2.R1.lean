import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib
noncomputable section
open scoped Classical
/- 依据 Liam Price 的 Planar89 源码改编，Apache-2.0。
 -/
open Filter Finset Real EuclideanGeometry NumberField
open scoped Topology ComplexConjugate nonZeroDivisors Pointwise
section
section
namespace qa.qc
section Sum
variable {α:Type*} {G:Finset α} {f:α→ℝ} {A l u:ℝ}
set_option maxHeartbeats 1600000 in
theorem qqO (ha:0≤ A) (hl:0 < l)
  (h : ∀ H⊆G, ∀ t,l≤ t→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (m:ℕ) (hg : ∀ g∈G,l≤ f g∧f g < l*2^m) :
  (∑ g∈G,f g^2)≤4*A*m∧(∑ g∈G,f g)*l≤4*A:=by
 induction m generalizing G l with
 | zero =>
  have:G = ∅:=eq_empty_iff_forall_notMem.mpr fun g h=>by
   have he:=hg g h
   simp only [pow_zero,mul_one] at he
   exact he.2.not_ge he.1
  simp [this,ha]
 | succ m ih =>
  let H:=G.filter fun g=>f g < l*2
  let J:=G.filter fun g => ¬f g < l*2
  have hl':l≤ l*2:=by linarith
  have hn:=h H (filter_subset _ _) l le_rfl (fun g h=>(hg g (mem_filter.mp h).1).1)
  have hm (g) (hh:g∈H):=(mem_filter.mp hh).2.le
  have hp:=sum_le_card_nsmul H (fun g=>f g^2) ((l*2)^2)
   (fun g hh=>pow_le_pow_left₀ (hl.le.trans (hg g (mem_filter.mp hh).1).1) (hm g hh) 2)
  have hq:=sum_le_card_nsmul H f (l*2) hm
  rw [nsmul_eq_mul] at hp hq
  have hsub:J⊆G:=filter_subset ..
  obtain ⟨h₁,h₂⟩:=ih (G:=J) (l:=l*2) (hl.trans_le hl')
   (fun K hK t ht=>h _ (hK.trans hsub) t (hl'.trans ht)) (by
    intro g hj
    refine ⟨le_of_not_gt (mem_filter.mp hj).2,?_⟩
    apply (hg g (hsub hj)).2.trans_eq
    rw [pow_succ]
    ring)
  have he (v:α→ℝ) : ∑ g∈G,v g = ∑ g∈H,v g + ∑ g∈J,v g:=
   (sum_filter_add_sum_filter_not ..).symm
  constructor
  ·rw [he,Nat.cast_succ]
   linarith only [hp,h₁,hn]
  ·rw [he]
   linarith only [mul_le_mul_of_nonneg_right hq hl.le,h₂,hn]
set_option maxHeartbeats 1600000 in
theorem dyadic (ha:0≤ A) (hl:0 < l) (hu:l≤ u)
  (h : ∀ H⊆G, ∀ t,l≤ t→ t≤ u→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (hg : ∀ g∈G,l≤ f g∧f g≤ u) :
  (∑ g∈G,f g^2)≤8*A*(1+Real.log u - Real.log l) ∧
  (∑ g∈G,f g)*l≤4*A:=by
 have h₂:=Real.log_two_gt_d9
 have hu':=hl.trans_le hu
 let m:=⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
 have hlog:=Real.log_le_log hl hu
 have hm:(m:ℝ)≤2*(1+Real.log u-Real.log l):=by
  have hfloor:=Nat.floor_le (show 0≤(Real.log u - Real.log l)/Real.log 2 from
   div_nonneg (sub_nonneg.mpr hlog) (by linarith))
  have he:(Real.log u - Real.log l)/Real.log 2≤2*(Real.log u-Real.log l):=by
   rw [div_le_iff₀ (by linarith:0 < Real.log 2)]
   nlinarith
  unfold m
  push_cast
  linarith
 have hmu:u < l*2^m:=by
  rw [←Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
   Real.log_pow]
  have he:(Real.log u-Real.log l)/Real.log 2 < (m:ℝ):=by
   unfold m
   push_cast
   exact Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ (by linarith:0 < Real.log 2)).mp he]
 have h' (H) (hh:H⊆G) (t) (ht:l≤ t) (ht' : ∀ g∈H,t≤ f g) :
   (H.card:ℝ)*t^2≤ A:=by
  obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
  ·simpa [he] using ha
  exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
 obtain ⟨h₁,h₂⟩:=qqO ha hl h' m
  (fun g hh=>⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
 exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity:0≤4*A)).trans_eq
  (by ring)),h₂⟩
end Sum
end qa.qc
namespace qa
open qc
theorem qtk {α β:Type*} [DecidableEq β] {S:Finset α} {B:Finset β}
  {f:α→β} (hf : ∀ x∈S,f x∈B) {w:α→ℝ} {v:β→ℝ}
  (h : ∀ y∈B, ∑ x∈S with f x=y,w x≤ v y) :
  ∑ x∈S,w x ≤ ∑ y∈B,v y:=by
 rw [←sum_fiberwise_of_maps_to hf w]
 exact sum_le_sum h
end qa
end
section
open Real
open scoped ComplexConjugate
namespace qa.qr
open qc
variable {x y:ℂ}
namespace Beat
variable {α β:Type*} {A:Finset α} {T:Finset β}
theorem qsc (A:Finset α) (f:α→ℂ) :
  ((‖∑ x∈A,f x‖^2:ℝ):ℂ) = ∑ x∈A, ∑ y∈A,f x*conj (f y):=by
 rw [Complex.sq_norm,←Complex.mul_conj,map_sum,sum_mul_sum]
theorem qhb (A:Finset α) (T:Finset β) (f:β→α→ℂ) (d:α→ℂ) :
  ((∑ i∈T, ‖∑ x∈A,d x*f i x‖^2:ℝ):ℂ) =
   ∑ x∈A, ∑ y∈A,d x*conj (d y)*(∑ i∈T,f i x*conj (f i y)):=by
 rw [Complex.ofReal_sum]
 simp_rw [qsc]
 rw [sum_comm]
 refine sum_congr rfl fun x hx => ?_
 rw [sum_comm]
 exact sum_congr rfl fun y hy=>by
  rw [mul_sum]
  exact sum_congr rfl fun i hi=>by rw [map_mul]; ring
end Beat
end qa.qr
namespace qa.qr
open qc
variable {s:ℝ} {x y:ℂ}
section Image
variable {α β:Type*} [DecidableEq β] {T:Finset α} {f:α→β} {b c:ℝ}
theorem qse (hf:((T.image f).card:ℝ)≤ b) (hc:0≤ c)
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
end qa.qr
namespace qa.qr
open qc
variable {a:ℝ} {x y:ℂ}
variable {M:ℝ}
section Generic
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {T:Finset α} {f:α→β} {d M:ℝ}
theorem jt {I:Finset β} (h : ∀ x∈T,f x∈I) (hi:(I.card:ℝ)≤ d)
  (hm:0≤ M)
  (ht : ∀ B⊆T,(∀ x∈B, ∀ y∈B,f x=f y)→(B.card:ℝ)≤ M) :
  (T.card:ℝ)≤ d*M:=by
 have he:T.image f⊆I:=by
  intro a ha
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
  exact h x hx
 exact qse ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
  ht _ (filter_subset ..) (fun _ ha _ hb=>(mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
theorem qfi (g:α→γ) (h:((T.image f).card:ℝ)≤ d) (hm:0≤ M)
  (ht : ∀ B⊆T,(∀ x∈B, ∀ y∈B,f x=f y)→((B.image g).card:ℝ)≤ M) :
  ((T.image g).card:ℝ)≤ d*M:=by
 obtain ⟨U,hu,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=g) (T:Set α) (T.image g)
  (fun _ h=>by simpa using h)
 rw [←he,card_image_iff.mpr hi]
 refine jt (f:=f) (fun x hx=>mem_image_of_mem _ (hu hx)) h hm fun B hb hs => ?_
 rw [←card_image_iff.mpr (hi.mono hb)]
 exact ht _ (fun _ h=>hu (hb h)) hs
end Generic
end qa.qr
end
section
open Cardinal
namespace qa
theorem qpe {K L:Type} [Field K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (f:K →+* ℂ) :
  ∃ g:L →+* ℂ, ∀ x,g (algebraMap K L x)=f x:=by
 let:Algebra K ℂ:=f.toAlgebra
 let g:L→ₐ[K] ℂ:=IsAlgClosed.lift
 exact ⟨g.toRingHom,fun x=>g.commutes x⟩
end qa
end
section
open Real
open scoped Pointwise Classical ComplexConjugate
namespace qa.qr
open qc
variable {E:Finset ℂ} {r a:ℝ} {x y:ℂ}
theorem qhm {α β:Type*} [DecidableEq β] {D:Finset α}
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
end qa.qr
end
section
open NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace qa
section
variable {K:Type} [Field K] [NumberField K]
theorem qmv (R:(K →+* ℂ)→ℝ)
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
open NumberField
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
theorem qlj (f:𝓞 K ≃+* 𝓞 K) (I:Ideal (𝓞 K)) :
  Ideal.absNorm (Ideal.map f I)=Ideal.absNorm I:=
 Nat.card_congr (Ideal.quotientEquiv I (Ideal.map f I) f rfl).symm.toEquiv
end qa.qe
open qa.qe
end
section
open Real
namespace qa.jn
open qc
open scoped ComplexConjugate
variable {A:Finset ℂ}
lemma qtj {α β:Type*} {A:Finset α} {I:Finset β} (q:α→β→ Prop)
  {p:α→ℝ} (hp : ∀ a,0≤ p a) (h : ∀ a∈A, ∃ i∈I,q a i) :
  ∑ a∈A,p a ≤ ∑ i∈I, ∑ a∈A.filter (fun a=>q a i),p a:=by
 simp only [sum_filter]
 rw [sum_comm]
 refine sum_le_sum fun a ha => ?_
 obtain ⟨i,hi,he⟩:=h _ ha
 refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x=>if q a x then p a else 0) ?_ hi)
 exact fun _ _=>by split <;> simp [hp]
end qa.jn
namespace qa.jn
variable {t:ℝ} {n p:ℕ} {S:Finset ℕ}
lemma qrD (h : ∀ p∈S,Nat.Prime p) (n:ℕ) :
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
lemma qqy (h : ∀ p∈S,Nat.Prime p) (n:ℕ) :
  ∑ p∈S,(↑(n/p):ℝ)*log p≤(n:ℝ)*log n:=by
 calc
  _ = ∑ p∈S, ∑ a∈range n,if p ∣ a+1 then log p else 0:=by
   refine sum_congr rfl fun p _ => ?_
   rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  _ ≤ ∑ _∈range n,log (n:ℝ):=by
   rw [sum_comm]
   refine sum_le_sum fun a ha => ?_
   rw [←sum_filter]
   exact (qrD h a).trans (log_le_log (by positivity)
    (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ha)))
  _=_:=by simp
lemma qqK (hp:0 < p) (hn:p≤ n) :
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
theorem qpn (h : ∀ p∈S,Nat.Prime p) (ht:1≤ t)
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
  exact mul_le_mul (qqK (h p hp).pos (hn _ hp))
   (log_le_log (by positivity) (hs p hp).1) hl.le (by positivity)
 refine (sum_le_sum hu).trans ?_
 rw [←mul_sum]
 have hu:=log_le_log hn' (Nat.floor_le (sq_nonneg t))
 rw [log_pow] at hu
 push_cast at hu
 linarith [qqy h n,mul_le_mul_of_nonneg_left hu hn'.le]
end qa.jn
namespace qa.jn
open qc
open scoped ComplexConjugate
variable {D:Finset ℂ}
open qa.qe
variable {x:ℂ}
variable {ι:Type} [DecidableEq ι] {I:Finset ι} {i:ι}
lemma qqj {α β:Type*} {D:Finset α} {I:Finset β} (q:α→β→ Prop)
  (h : ∀ x∈D, ∃ i∈I,q x i) :
  (D.card:ℝ) ≤ ∑ i∈I,((D.filter fun x=>q x i).card:ℝ):=by
 simpa only [sum_const,nsmul_eq_mul,mul_one] using
  qtj q (p:=fun _=>1) (fun _=>zero_le_one) h
end qa.jn
namespace qa.jn
open qc
open scoped ComplexConjugate
variable {D B:Finset ℂ}
open qa.qe
variable {x y:ℂ}
lemma qfj {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {D:Finset α}
  {f:α→β} {g:α→γ} (h : ∀ x∈D, ∀ y∈D,f x=f y→ g x=g y) :
  (D.image g).card≤(D.image f).card:=by
 have hs:Set.SurjOn g ↑D ↑(D.image g):=by rw [coe_image]; exact Set.surjOn_image ..
 obtain ⟨B,hb,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn _ _ hs
 have hj:Set.InjOn f ↑B:=fun _ hx _ hy hh=>hi hx hy (h _ (hb hx) _ (hb hy) hh)
 rw [←he,card_image_of_injOn hi,←card_image_of_injOn hj]
 exact card_le_card (image_subset_image hb)
end qa.jn
end
section
open Real Filter
namespace qa.qt
variable {a:ℝ}
theorem grows (ha:0 < a) (t:ℝ) :
  ∀ᶠ x in atTop,t≤ exp (a*x):=
 (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
end qa.qt
namespace qa.qt
theorem qpF (x y:ℝ) (n:ℕ):exp x^n≤ exp y ↔ (n:ℝ)*x≤ y:=by
 rw [←exp_nat_mul,exp_le_exp]
end qa.qt
end
section
open Filter Polynomial Real
open scoped Topology BigOperators
namespace qa.Elim
variable {ι:Type} [Fintype ι] [DecidableEq ι] {i j:ι} {B:ℝ}
theorem jP (A:Matrix ι ι ℂ) (h : ∀ i j, ‖A i j‖ ≤ B) (hb:0≤ B) :
  ‖A.det‖ ≤ ((Fintype.card ι:ℝ)*B)^(Fintype.card ι):=by
 rw [Matrix.det_apply']
 apply (norm_sum_le _ _).trans
 calc
  _ ≤ ∑ _σ:Equiv.Perm ι, ∏ _i:ι,B:=by
   apply sum_le_sum
   intro σ _
   rw [norm_mul,norm_prod]
   have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1:=by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
   rw [hs,one_mul]
   exact prod_le_prod (fun _ _=>norm_nonneg _) fun i _=>h _ _
  _≤_:=by
   simp only [prod_const,card_univ,sum_const,nsmul_eq_mul,Fintype.card_perm,mul_pow]
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)
end qa.Elim
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qi
open qc
variable {x p:ℂ}
theorem qgM (h:x≠0) (v:ℂ):Function.Injective (fun p=>x*p+v):=by
 exact fun _ _ he=>mul_left_cancel₀ h (add_right_cancel he)
end qa.qi
namespace qa.qd
open qc qi
variable {k m n:ℕ}
variable {h:ℝ} {l:ℕ}
theorem qpo (h : ∀ n:ℕ,k^n≤ l^n*m):k≤ l:=by
 by_contra! hn
 have hk:(0:ℝ) < k:=by exact_mod_cast (Nat.zero_le _).trans_lt hn
 have hu:(l:ℝ)/k < 1:=(div_lt_one hk).mpr (by exact_mod_cast hn)
 obtain ⟨n,h₁⟩:=exists_pow_lt_of_lt_one
  (show 0 < ((m:ℝ)+1)⁻¹ by positivity) hu
 rw [div_pow,←one_div,div_lt_div_iff₀ (by positivity) (by positivity)] at h₁
 have hv:(k:ℝ)^n≤(l:ℝ)^n*m:=by exact_mod_cast h n
 nlinarith [pow_nonneg (Nat.cast_nonneg l:(0:ℝ)≤ l) n]
end qa.qd
namespace qa.qd
open qc qi
variable {m:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {a h:ℝ}
theorem qpK (M:ℕ) (ha:10≤ a) (hm:exp (a/4)≤ M) :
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
end qa.qd
namespace qa.qd
open qc qi
variable {V:Finset ℂ} {x y z:ℂ} {K:ℝ} {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {w:ℂ} {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
theorem qpO (M:Submodule ℚ L₀) (x:L₀) (h : ∀ y∈M,x*y∈M) :
  ∀ y∈M,x⁻¹*y∈M:=by
 by_cases hz:x=0
 ·simp [hz]
 let f:M→ₗ[ℚ] M:=(LinearMap.mulLeft ℚ x).restrict h
 have hi:Function.Injective f:=by
  intro z w he
  exact Subtype.ext (mul_left_cancel₀ hz (congrArg Subtype.val he))
 intro y hy
 obtain ⟨z,hz'⟩:=LinearMap.surjective_of_injective hi ⟨y,hy⟩
 have hh:x*z.val=y:=congrArg Subtype.val hz'
 rw [←hh,inv_mul_cancel_left₀ hz]
 exact z.property
theorem plateau {K V:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S:ℕ→ Submodule K V) (h : ∀ n,S n≤ S (n+1)) :
  ∃ n≤ Module.finrank K V,S n=S (n+1):=by
 by_contra! hn
 have hh : ∀ n≤ Module.finrank K V+1,n≤ Module.finrank K (S n):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih =>
   intro ht
   exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (h n) (hn n (by omega)))))
 exact (Nat.lt_succ_self _).not_ge ((hh _ le_rfl).trans (Submodule.finrank_le _))
end qa.qd
namespace qa.qd
open qc qi
variable {x:ℂ} {H:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {b h T:ℝ} {i j l:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
theorem qtD {D:Matrix ι ι ℂ} (h : ∀ i j, ‖D i j‖ ≤ H)
  (hH:0≤ H) (ht:0 < T) {x:ι→ℂ} (hx : ∀ i, ‖x i‖ ≤ T*H) (j:ι) :
  ‖(D.updateCol j x).det‖ ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι:=by
 let b:ι→ℂ:=fun i=>x i/(T:ℂ)
 have he:x=(T:ℂ) • b:=by
  funext i
  exact (mul_div_cancel₀ _ (by exact_mod_cast ht.ne':(T:ℂ)≠0)).symm
 rw [he,Matrix.det_updateCol_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
 apply mul_le_mul_of_nonneg_left _ ht.le
 refine Elim.jP _ ?_ hH
 intro i l
 rw [Matrix.updateCol_apply]
 split
 ·unfold b
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ ht,mul_comm]
  exact hx i
 ·exact h _ _
theorem qpl (D:Matrix ι ι ℤ):(D.det:ℂ)=((Int.castRingHom ℂ).mapMatrix D).det:=
 RingHom.map_det (Int.castRingHom ℂ) D
theorem qpk {D:Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H) (hH:0≤ H) :
  |(D.det:ℝ)| ≤ ((Fintype.card ι:ℝ)*H)^Fintype.card ι:=by
 rw [←Complex.norm_intCast,qpl]
 refine Elim.jP _ (fun i j => ?_) hH
 simpa using h i j
theorem qpm {D:Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H)
  (hH:0≤ H) (ht:0 < T) {x:ι→ℤ} (hx : ∀ i, |(x i:ℝ)| ≤ T*H) (j:ι) :
  |((D.updateCol j x).det:ℝ)| ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι:=by
 rw [←Complex.norm_intCast,qpl]
 have he:(Int.castRingHom ℂ).mapMatrix (D.updateCol j x) =
   ((Int.castRingHom ℂ).mapMatrix D).updateCol j (fun i=>(x i:ℂ)):=by
  ext i l
  by_cases hl:l=j <;> simp [Matrix.updateCol_apply,hl]
 rw [he]
 exact qtD (fun i l=>by simpa using h i l) hH ht
  (fun i=>by simpa using hx i) j
end qa.qd
namespace qa.qd
open qc qi
variable {x:ℂ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
theorem qdB (x:𝓞 L₀):(Algebra.trace ℤ (𝓞 L₀) x:ℚ)=Algebra.trace ℚ L₀ (x:L₀):=
 (Algebra.trace_localization (Rₘ:=ℚ) (Sₘ:=L₀) ℤ ℤ⁰ x).symm
end qa.qd
namespace qa.qd
open qc qi
variable {P Q:Finset ℂ} {x p:ℂ}
variable {h:ℝ}
theorem qpP (P Q:Finset ℂ):(P-Q).card=(Q-P).card:=by
 have h:P-Q=(Q-P).image Neg.neg:=by
  ext x
  simp only [Finset.mem_sub,Finset.mem_image]
  constructor
  ·rintro ⟨p,hp,q,hq,rfl⟩
   exact ⟨_,⟨_,hq,_,hp,rfl⟩,by ring⟩
  ·rintro ⟨_,⟨q,hq,p,hp,rfl⟩,rfl⟩
   exact ⟨_,hp,_,hq,by ring⟩
 rw [h,card_image_of_injective _ neg_injective]
end qa.qd
namespace qa.qd
open qc qi
variable {P A:Finset ℂ} {x:ℂ}
variable {h:ℝ} {i:ℕ}
theorem qpR {α:Type} (A:Finset α) {f:α→ℂ}
  (h : ∀ x∈A,f x∈P) : ∑ x∈A,f x∈A.card • P:=by
 classical
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert i A hi ih =>
  rw [sum_insert hi,card_insert_of_notMem hi,succ_nsmul,add_comm _ P]
  exact mem_add.mpr ⟨_,h _ (mem_insert_self ..),_,ih (fun _ hz=>h _ (mem_insert_of_mem hz)),rfl⟩
end qa.qd
namespace qa.qd
open qc qi
variable {x y t:ℂ} {K:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {b e h T:ℝ} {i j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
set_option maxHeartbeats 1600000 in
theorem select {K:Type} [Field K] (T:Set (ι→ K)) :
  ∃ v:ι→ι→ K,LinearIndependent K v ∧
   (∀ i,v i∈T ∨ ∃ j,v i=Pi.single j 1) ∧
   T⊆(Submodule.span K (Set.range v ∩ T):Set (ι→ K)):=by
 obtain ⟨s,hs,_,hl,hi⟩:=exists_linearIndepOn_id_extension
  (linearIndepOn_empty K (id:(ι→ K)→_)) (Set.empty_subset T)
 let b:=Pi.basisFun K ι
 let t:=T ∪ Set.range b
 have ht:s⊆t:=hs.trans Set.subset_union_left
 have hu : ⊤ ≤ Submodule.span K t:=b.span_eq.ge.trans (Submodule.span_mono Set.subset_union_right)
 let c:=Module.Basis.extendLe hi ht hu
 let:=FiniteDimensional.fintypeBasisIndex c
 let e:=Fintype.equivOfCardEq ((Module.finrank_eq_card_basis c).symm.trans (Module.finrank_pi K))
 refine ⟨c.reindex e,(c.reindex e).linearIndependent,?_,?_⟩
 ·intro i
  rw [Module.Basis.reindex_apply]
  rcases Module.Basis.extendLe_subset hi ht hu (Set.mem_range_self (e.symm i)) with h | ⟨j,hj⟩
  ·exact Or.inl h
  exact Or.inr ⟨j,hj.symm.trans (Pi.basisFun_apply ..)⟩
 intro x hx
 refine (Submodule.span_mono (s:=s) ?_:Submodule.span K s≤_) (hl hx)
 intro y hy
 obtain ⟨j,rfl⟩:=Module.Basis.subset_extendLe hi ht hu hy
 exact ⟨⟨e j,by rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]⟩,hs hy⟩
end qq
end qa.qd
namespace qa.qd
open qc qi
variable {x:ℂ} {K:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {v:ℂ} {h:ℝ} {j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
theorem qpN {K:Type} [Field K] {S:Set (ι→ K)} {x:ι→ K}
  (h:x∈Submodule.span K S) :
  ∃ (τ:Type) (_:Fintype τ),Fintype.card τ≤ Fintype.card ι ∧
   ∃ (v:τ→ι→ K) (c:τ→ K),(∀ j,v j∈S) ∧ ∑ j,c j • v j=x:=by
 obtain ⟨s,hs,_,hl,hi⟩:=exists_linearIndepOn_id_extension
  (linearIndepOn_empty K (id:(ι→ K)→_)) (Set.empty_subset S)
 have hh:LinearIndependent K (Subtype.val:s→ι→ K):=hi
 let:=hh.finite
 let:=Fintype.ofFinite s
 have ht:x∈Submodule.span K (Set.range (Subtype.val:s→ι→ K)):=by
  rw [Subtype.range_val]
  exact (Submodule.span_le.mpr hl) h
 obtain ⟨c,he⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp ht
 exact ⟨s,inferInstance,by simpa using hh.fintype_card_le_finrank,Subtype.val,c,
  fun j=>hs j.property,he⟩
end qa.qd
namespace qa.qd
open qc qi
variable {A:Finset ℂ} {x y p t z:ℂ} {J:ℝ}
variable {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
theorem qpj {J I:Ideal (𝓞 L₀)} (hI:I ≠ ⊥)
  {α:Type} (A:Finset α) (rep:α→𝓞 L₀)
  (h : ∀ x∈I, ∃ y∈A,x - rep y∈J) :
  Ideal.absNorm J≤ Ideal.absNorm I*A.card:=by
 let:=Ideal.finiteQuotientOfFreeOfNeBot I hI
 choose f hf using (Ideal.Quotient.mk_surjective (I:=I))
 let g:((𝓞 L₀ ⧸ I) × A)→(𝓞 L₀ ⧸ J):=fun p=>Ideal.Quotient.mk J (f p.1+rep p.2)
 have hg:Function.Surjective g:=by
  intro z
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
  let t:=Ideal.Quotient.mk I x
  obtain ⟨y,hy,he⟩:=h _ (Ideal.Quotient.eq.mp ((hf t).symm))
  exact ⟨(t,⟨y,hy⟩),(Ideal.Quotient.eq.mpr (by rwa [←sub_sub])).symm⟩
 have hh:=Nat.card_le_card_of_surjective g hg
 rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥A),Fintype.card_coe] at hh
 exact hh
end qa.qd
namespace qa.qd
open qc qi
variable {x y p:ℂ} {k n:ℕ} {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {h:ℝ} {i j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
theorem qtc {s:Finset (ι→ Fin n)} (i:ι)
  (h : ∀ x∈s, ∀ y∈s,(∀ j,j≠i→ x j=y j)→ x=y) :
  s.card*n≤ Fintype.card (ι→ Fin n):=by
 let f:=fun p:(ι→ Fin n) × Fin n=>Function.update p.1 i p.2
 have hi:Set.InjOn f (↑(s ×ˢ (univ:Finset (Fin n))):Set ((ι→ Fin n) × Fin n)):=by
  intro p hp q hq he
  apply Prod.ext
  ·apply h p.1 (mem_product.mp hp).1 q.1 (mem_product.mp hq).1
   intro j hj
   simpa [f,hj] using congrFun he j
  ·simpa [f] using congrFun he i
 simpa using (card_image_iff.mpr hi).symm.le.trans (card_le_univ _)
theorem qoJ (bad:κ→(ι→ Fin n)→ Prop) (hn:Fintype.card κ < n)
  (h : ∀ k, ∃ i:ι, ∀ x,bad k x → ∀ y,bad k y →
   (∀ j,j≠i→ x j=y j)→ x=y) :
  ∃ x, ∀ k, ¬bad k x:=by
 classical
 by_contra! hn'
 let S:=fun k=>univ.filter (bad k)
 have he:(univ:Finset (ι→ Fin n))⊆univ.biUnion S:=by
  intro x _
  obtain ⟨k,hk⟩:=hn' x
  exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
 have hp:0 < n:=Nat.zero_lt_of_lt hn
 let:Nonempty (Fin n):=⟨⟨0,hp⟩⟩
 have hq:=Nat.mul_le_mul_right n ((card_le_card he).trans card_biUnion_le)
 rw [card_univ,sum_mul] at hq
 have ht : ∑ k,(S k).card*n ≤ ∑ _:κ,Fintype.card (ι→ Fin n):=by
  apply sum_le_sum
  intro k _
  obtain ⟨i,hi⟩:=h k
  exact qtc i (fun x hx y hy=>hi x (mem_filter.mp hx).2 y (mem_filter.mp hy).2)
 rw [sum_const,card_univ,smul_eq_mul,mul_comm] at ht
 exact (Nat.mul_lt_mul_of_pos_left hn Fintype.card_pos).not_ge (hq.trans ht)
end qq
end qa.qd
namespace qa.qd
open qc qi
variable {a:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
theorem qef (a:ℝ):exp a+exp a≤ exp (a+1):=by
 rw [exp_add, ←mul_two]
 exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
end qq
end qa.qd
namespace qa.qd
open qc qi
variable {x y z:ℂ} {m n:ℕ}
variable {a h:ℝ} {i j l:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
namespace jh
theorem qoU {G₁ G₂:Type} [AddCommGroup G₁] [AddCommGroup G₂] (f:G₁ →+ G₂)
  (hm:0 < m) (h : ∀ x,m • f x=0)
  (hh : ∀ n:ℕ,0 < n→(∀ x,n • f x=0)→ l≤ n) :
  ∃ x,Function.Injective (fun i:Fin l=>i.val • f x):=by
 have he:AddMonoid.ExponentExists f.range:=by
  refine ⟨m,hm,?_⟩
  rintro ⟨y,x,rfl⟩
  exact Subtype.ext (h x)
 obtain ⟨y,hy⟩:=AddMonoid.exists_addOrderOf_eq_exponent he
 obtain ⟨x,rfl⟩:=f.rangeRestrict_surjective y
 have hn:=he.addOrderOf_pos (f.rangeRestrict x)
 have hk:=hh _ hn (by
  intro z
  rw [hy]
  have hz:=AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp
   (dvd_refl (AddMonoid.exponent f.range)) (f.rangeRestrict z)
  exact congrArg (fun a:f.range=>a.val) hz)
 refine ⟨x,?_⟩
 intro i j hij
 exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x:=f.rangeRestrict x)
  (lt_of_lt_of_le i.isLt hk) (lt_of_lt_of_le j.isLt hk) (Subtype.ext hij))
end jh
end qq
end qa.qd
namespace qa.qd
open qc qi
variable {u:ℂ} {e h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
open qq
theorem qI (h : ‖u‖ = 1):u≠0:=fun e=>by simp [e] at h
end qa.qd
namespace qa.qd
open qc qi
variable {k n:ℕ}
variable {i:ℕ}
theorem qpg (n k:ℕ) : ∑ i∈range (k+1),n^i≤(n+1)^k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [sum_range_succ',pow_succ,mul_add]
  simp only [pow_succ,pow_zero,←sum_mul]
  nlinarith [show 0 < (n+1)^k by positivity]
end qa.qd
namespace qa.qd
open qc qi
variable {x:ℂ} {C:ℝ}
variable {b h:ℝ}
open qt qq
namespace qN
theorem decay (h:0 < C) (hb:0 < b) :
  ∀ᶠ x:ℝ in atTop,exp (-b*x)≤ C:=by
 filter_upwards [grows hb C⁻¹] with x hx
 rwa [neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) h]
end qN
end qa.qd
namespace qa.qd
open qc qi
variable {H K:ℝ} {n:ℕ}
variable {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace jq
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
theorem qsM (hn:0 < n) (hh:log n≤ H) :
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
theorem qrk (hn:0 < n) (hh:log n≤ H) :
  (boundOfDiscBdd n:ℝ)+1≤ exp (3*H+10):=by
 have hn':(1:ℝ)≤ n:=by exact_mod_cast hn
 have hH:=(log_nonneg hn').trans hh
 have he:(n:ℝ)≤ exp H:=(log_le_iff_le_exp (by positivity)).mp hh
 have hs : √(n:ℝ)≤ exp H:=le_trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) he
 have hp:(2:ℝ)^rankOfDiscrBdd n≤ exp (2*(H+3)):=by
  refine (pow_le_pow_left₀ (by norm_num)
   (by linarith [add_one_le_exp 1]:(2:ℝ)≤ exp 1) _).trans ?_
  rw [←exp_nat_mul,mul_one,exp_le_exp]
  exact qsM hn hh
 have h:=mul_le_mul hs hp (by positivity) (exp_pos _).le
 rw [←exp_add] at h
 unfold boundOfDiscBdd
 push_cast
 rw [show 3*H+10=H+2*(H+3)+4 by ring,exp_add]
 nlinarith [add_one_le_exp 4,one_le_exp (by positivity:0≤ H+2*(H+3))]
theorem qbV (K:Type) [Field K] [NumberField K] :
  0≤ log |(NumberField.discr K:ℝ)|:=by
 apply log_nonneg
 exact_mod_cast (Int.one_le_abs (discr_ne_zero K))
end jq
end qa.qd
namespace qa.qd
open qc qi
variable {x y:ℂ} {Y:ℝ}
variable {b:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace jq
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
theorem qtx (hb:0 < b) (hy:b≤ Y) :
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
end jq
end qa.qd
namespace qa.qd
open qc qi
variable {A:Finset ℂ} {y z:ℂ}
variable {u w:ℂ} {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qn
open scoped IntermediateField
section Tower
variable {k₀ L:Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L] [Algebra k₀ L] {c:𝓞 k₀} {v₁ w₁:𝓞 L}
theorem qrn (c:𝓞 k₀):((algebraMap (𝓞 k₀) (𝓞 L)) c:L)=(algebraMap k₀ L) (c:k₀):=by
 change algebraMap (𝓞 L) L ((algebraMap (𝓞 k₀) (𝓞 L)) c)=(algebraMap k₀ L) (algebraMap (𝓞 k₀) k₀ c)
 rw [←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
theorem qto (hc:c≠0) (h : ∀ y:𝓞 L,c ∣ (Algebra.intTrace (𝓞 k₀) (𝓞 L)) (v₁*y)) :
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
theorem qtu (hc:c≠0) (h : ∀ y:𝓞 L,c ∣ (Algebra.intTrace (𝓞 k₀) (𝓞 L)) (v₁*y))
  (he:w₁∈differentIdeal (𝓞 k₀) (𝓞 L)):(algebraMap (𝓞 k₀) (𝓞 L)) c ∣ w₁*v₁:=by
 have ht:(w₁:L)∈IsLocalization.coeSubmodule L (differentIdeal (𝓞 k₀) (𝓞 L)):=
  (IsLocalization.mem_coeSubmodule _ _).mpr ⟨w₁,he,rfl⟩
 rw [coeSubmodule_differentIdeal _ k₀,Submodule.mem_div_iff_forall_mul_mem] at ht
 obtain ⟨z,hz⟩:=Submodule.mem_one.mp (ht _ (qto hc h))
 refine ⟨z,RingOfIntegers.ext ?_⟩
 have hn:(c:k₀)≠0:=fun he=>hc (RingOfIntegers.ext he)
 rw [←mul_div_assoc,eq_div_iff ((map_ne_zero (algebraMap k₀ L)).mpr hn),mul_comm] at hz
 change algebraMap (𝓞 L) L (w₁*v₁)=algebraMap (𝓞 L) L ((algebraMap (𝓞 k₀) (𝓞 L)) c*z)
 rw [map_mul,map_mul]
 exact hz.symm.trans (congrArg (fun u=>u*algebraMap (𝓞 L) L z) (qrn c).symm)
end Tower
end qn
end qa.qd
namespace qa.qd
open qc qi
variable {x y:ℂ} {J:ℝ}
variable {b h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qn
open scoped IntermediateField
section Tower
variable {k₀ L:Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L] [Algebra k₀ L]
theorem qpZ {I J:Ideal (𝓞 L)} {B₀:Ideal (𝓞 k₀)}
  (h : ∀ b∈B₀, ∀ y∈I,(algebraMap (𝓞 k₀) (𝓞 L)) b*y∈J):B₀.map (algebraMap (𝓞 k₀) (𝓞 L))*I≤ J:=by
 have ht:B₀.map (algebraMap (𝓞 k₀) (𝓞 L))≤ J.colon (I:Set (𝓞 L)):=
  Ideal.map_le_iff_le_comap.mpr fun b hb=>Submodule.mem_colon.mpr (h _ hb)
 exact Ideal.mul_le.mpr fun x hx y hy=>Submodule.mem_colon.mp (ht hx) y hy
end Tower
end qn
end qa.qd
namespace qa.qd
open qc qi
variable {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace qn
open scoped IntermediateField
theorem qaZ {I:Ideal (𝓞 L₀)} (h:I≠0):Ideal.absNorm I≠0:=
 mt Ideal.absNorm_eq_zero_iff.mp h
end qn
end qa.qd
namespace qa.qd
open qc qi
variable {x:ℂ}
variable {w:ℂ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace qn
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
theorem qsb (x:L₀) (hx:x≠0) :
  ∑ w:InfinitePlace L₀,(w.mult:ℝ)*log (w x)=log (↑|(Algebra.norm ℚ) x|:ℝ):=by
 rw [←InfinitePlace.prod_eq_abs_norm,log_prod (fun w _ =>
  pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne')]
 simp only [log_pow]
end qn
end qa.qd
namespace qa.qd
open qc qi
variable {k:ℕ}
variable {h Z:ℝ} {j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qn
open scoped IntermediateField
namespace qs
theorem qpf (hz:0 < Z) (k:ℕ) :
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
end qs
end qn
end qa.qd
namespace qa.qd
open qc qi
variable {u:ℂ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qn
open scoped IntermediateField
theorem qpy (hu : ‖u‖ = 1):u*conj u=1:=by
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
 simp
end qn
end qa.qd
namespace qa.qd
open qc qi
variable {t:ℂ} {C K:ℝ}
variable {u v:ℂ} {i j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {ι₀:Type} {Q₀:Finset ι₀} {W₀:ι₀→ℝ}
theorem qtB {s t u v:ℝ} (hs:0≤ s) (ht:0≤ t) :
  2*(s*u)*(t*v)≤ s*u^2*t+t*v^2*s:=by
 linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u-v))]
set_option maxHeartbeats 1600000 in
theorem qpL {K:ι₀→ι₀→ℝ} (hw : ∀ i∈Q₀,0≤ W₀ i)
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
   (qtB (u:=v i) (v:=v j) (hw i hi) (hw j hj)) (hn i hi j hj)]
 simp only [sum_add_distrib] at h₁
 have he:=sum_comm (s:=Q₀) (t:=Q₀) (f:=g)
 linarith only [h₀,h₁,he]
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {B:Finset ℂ} {x t z:ℂ} {m:ℕ}
variable {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {A₀:AddSubgroup ℂ}
theorem qbX (hb : ∀ z∈B,z∈A₀) (hx:x∈m • B):x∈A₀:=by
 obtain ⟨t,ht⟩:=mem_nsmul.mp hx
 rw [List.sum_ofFn] at ht
 exact ht ▸ A₀.sum_mem fun i _=>hb _ (t i).property
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {x y z:ℂ} {n:ℕ}
variable {a b h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ]
variable {H₀:Finset Γ}
theorem qsX (h₀:0∈H₀) (hs : ∀ x∈H₀, -x∈H₀)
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
theorem qri (h₀:0∈H₀) (hs : ∀ x∈H₀, -x∈H₀)
  (he:AddSubgroup.closure (H₀:Set Γ) = ⊤)
  (hn:(n+3) • H₀≠univ) :
  (n • H₀).card+H₀.card≤((n+3) • H₀).card:=by
 have htt : ¬ ((n+2) • H₀⊆(n+1) • H₀):=by
  intro ht
  have hu:=qsX h₀ hs he ht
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
theorem grows (h₀:0∈H₀) (hs : ∀ x∈H₀, -x∈H₀)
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
  exact (Nat.add_le_add_right (ih hn') _).trans (qri h₀ hs he hn)
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {x y:ℂ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {ψ:AddChar Γ ℂ}
theorem qgO (ψ:AddChar Γ ℂ) (x y:Γ) :
  ‖ψ (x-y) - 1‖ = ‖ψ x - ψ y‖:=by
 rw [←one_mul ‖_‖,←ψ.norm_apply y,←norm_mul,mul_sub,
  ←AddChar.map_add_eq_mul,add_sub_cancel,mul_one]
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {V U:Finset ℂ} {x y p z:ℂ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
theorem qhl (V U:Finset ℂ) (p:ℂ→ℂ→ Prop) [DecidableRel p] :
  (((V ×ˢ U).filter fun z=>p z.1 z.2).card:ℝ) =
   ∑ y∈U,((V.filter fun x=>p x y).card:ℝ):=by
 rw [←sum_boole,sum_product,sum_comm]
 simp only [sum_boole]
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {A B:Finset ℂ} {x p:ℂ} {C:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ}
variable {h:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {α:Type}
open qn
open qt qk qn
namespace qJ
theorem qbU {α β:Type*} {A:Finset α} {I:Finset β}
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
theorem qbT {α β:Type*} {A:Finset α} {I:Finset β}
  (p:α→β→ Prop) (h : ∀ x∈A, ∃ i∈I,p x i)
  (hc : ∀ i∈I, ∀ A'⊆A,(∀ x∈A',p x i)→(A'.card:ℝ)≤ C) :
  (A.card:ℝ)≤ I.card*C:=by
 simpa only [sum_const,nsmul_eq_mul] using qbU p h (fun _=>C) hc
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {k:ℕ}
variable {a h T:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {α:Type}
open qn
open qt qk qn
namespace qJ
theorem qpd {α:Type} {T:Finset α} {f:α→ℝ} (hf : ∀ i∈T,0≤ f i) :
  ∏ i∈T,(1+f i)≤ exp (∑ i∈T,f i):=by
 rw [exp_sum]
 refine prod_le_prod (fun _ hi=>add_nonneg zero_le_one (hf _ hi)) fun i _ => ?_
 rw [add_comm]
 exact add_one_le_exp _
theorem qjx {α:Type} {T:Finset α} {D:Finset (Finset α)} {f:α→ℝ}
  (hf : ∀ i∈T,0≤ f i) (h : ∀ s∈D,s⊆T∧k≤ s.card) (ha:0≤ a) :
  ∑ s∈D, ∏ i∈s,f i≤ exp (exp a*(∑ i∈T,f i) - k*a):=by
 let g i:=exp a*f i
 have hg : ∀ i∈T,0≤ g i:=fun _ hi=>mul_nonneg (exp_pos _).le (hf _ hi)
 have he:=qpd hg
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
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {A:Finset ℂ} {x p:ℂ} {C H:ℝ}
variable {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {α:Type}
open qn
open qt qk qn
namespace qJ
theorem vs {α:Type*} {D:Finset α} (p q:α→ Prop)
  (hp : ∀ A⊆D,(∀ x∈A,p x)→(A.card:ℝ)≤ C)
  (hq : ∀ A⊆D,(∀ x∈A,q x)→(A.card:ℝ)≤ H)
  (he : ∀ x∈D,p x ∨ q x):(D.card:ℝ)≤ C+H:=by
 have hh:=card_filter_add_card_filter_not (s:=D) p
 rw [←hh,Nat.cast_add]
 exact add_le_add (hp _ (filter_subset ..) fun _ h=>(mem_filter.mp h).2)
  (hq _ (filter_subset ..) fun _ h =>
   (he _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {A B:Finset ℂ} {x y:ℂ} {C R:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ}
variable {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {α:Type}
open qn
open qt qk qn
namespace qJ
theorem qpQ {α β:Type*} [DecidableEq β] {A:Finset α} {f:α→β} {g:α→ℝ}
  (ha:((A.image f).card:ℝ)≤ C) (hb:0≤ R)
  (h : ∀ y∈A.image f, ∀ B⊆A,(∀ x∈B,f x=y) → ∑ x∈B,g x≤ R) :
  ∑ x∈A,g x≤ C*R:=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
 rw [←nsmul_eq_mul,←sum_fiberwise_of_maps_to (fun _ h=>mem_image_of_mem f h)]
 exact Finset.sum_le_card_nsmul _ _ _ fun _ hy =>
  h _ hy _ (filter_subset ..) (fun _ hx=>(mem_filter.mp hx).2)
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {C X:ℝ}
variable {a h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
open qn
open qt qk qn
namespace qJ
theorem qpM (ha:0 < a) (hc:0 < C) :
  ∀ᶠ X:ℝ in atTop,exp (-a*X)≤ C:=by
 have hh : ∀ᶠ X:ℝ in atTop,C⁻¹≤ exp (a*X):=by
  filter_upwards [eventually_ge_atTop (C⁻¹/a)] with X h
  exact ((div_le_iff₀' ha).mp h).trans (le_trans (le_add_of_nonneg_right zero_le_one)
   (add_one_le_exp _))
 filter_upwards [hh] with X h
 rw [neg_mul,exp_neg]
 exact (inv_le_comm₀ (exp_pos _) hc).mpr h
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {A B:Finset ℂ} {r:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ}
variable {h:ℝ} {i j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {α:Type}
open qn
open qt qk qn
namespace qJ
theorem qoQ {α β:Type*} {A:Finset α} {B:Finset β}
  {f:α→ℝ} {g:β→ℝ} (r:α→β→ Prop)
  (hf : ∀ i∈A,0≤ f i) (ha : ∀ i∈A, ∃ j∈B,r i j)
  (hg : ∀ j∈B, ∀ D⊆A,(∀ i∈D,r i j) → ∑ i∈D,f i≤ g j) :
  ∑ i∈A,f i ≤ ∑ j∈B,g j:=by
 have hm : ∀ i∈A,f i ≤ ∑ j∈B,if r i j then f i else 0:=by
  intro i hi
  obtain ⟨j,hj,h⟩:=ha i hi
  exact (if_pos h).symm.le.trans (single_le_sum (f:=fun j=>if r i j then f i else 0)
   (fun _ _=>ite_nonneg (hf _ hi) le_rfl) hj)
 refine (sum_le_sum hm).trans ?_
 rw [sum_comm]
 refine sum_le_sum fun j hj => ?_
 rw [←sum_filter]
 exact hg j hj _ (filter_subset ..) (fun _ h=>(mem_filter.mp h).2)
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {A B:Finset ℂ} {R N:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
open qn
open qt qk qn
namespace qJ
variable {ω ε:ℝ}
theorem qtE {A N B R:ℝ} (hA:0≤ A) (hB:0≤ B) (hN:0≤ N)
  (hω:0≤ω) (hε:0≤ε) (hr:R≤ A*B)
  (hc:R≤ A*B*ω+((ω*ε)^2*N^2+A*B*(ω/20))) :
  R≤ω*(2*A*B+ε*N*(A+B)):=by
 by_cases hh:ω*ε*N≤ A
 ·have ht:=mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hω hε) hN)
  linarith only [hc,ht,mul_nonneg (mul_nonneg hA hB) hω,
   mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hB]
 linarith only [hr,mul_le_mul_of_nonneg_right (le_of_not_ge hh) hB,
  mul_nonneg (mul_nonneg hA hB) hω,mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hA]
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {x:ℂ}
variable {h:ℝ} {j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
open qn
open qt qk qn
namespace qJ
theorem qrb (j:ℕ) (x:ℝ) :
  (1/2:ℝ)^j≤ exp (-x)^2+exp x*(0.36:ℝ)^j:=by
 have hp:0≤(1/2:ℝ)^j:=by positivity
 rcases le_total ((1/2:ℝ)^j) (exp (-x)^2) with h|h
 ·exact h.trans (le_add_of_nonneg_right (by positivity))
 refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
 rw [←div_le_iff₀' (exp_pos x),div_eq_inv_mul,←exp_neg]
 apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:2≠0)).mp
 rw [mul_pow]
 refine le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) ?_
 rw [←pow_succ',pow_right_comm,pow_right_comm 0.36]
 exact pow_le_pow_left₀ (by positivity) (by norm_num) _
end qJ
end qk
end qa.qd
namespace qa.qd
open qc qi
variable {t:ℂ} {m:ℕ}
variable {a:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
open qn
open qt qk qn
namespace qJ
theorem qrL (t m:ℝ) (ht:0≤ t) (hm:m≤ t) :
  exp (-0.24*t)*exp (-((0.14*m - 0.005*t)))^2 +
   exp ((0.14*m - 0.005*t))*(exp (-(0.64*m))+2*exp (-t)) ≤
    4*exp (-0.005*t)*exp (-(m/2)):=by
 let a:=exp ((-0.005*t) + -(m/2))
 have ha:exp (-0.24*t)*exp (-((0.14*m - 0.005*t)))^2≤ a:=by
  rw [sq,←exp_add,←exp_add]
  exact exp_le_exp.mpr (by linarith)
 have hb:exp ((0.14*m - 0.005*t))*exp (-(0.64*m))≤ a:=by
  rw [←exp_add]; exact exp_le_exp.mpr (by linarith)
 have hc:exp ((0.14*m - 0.005*t))*exp (-t)≤ a:=by
  rw [←exp_add]; exact exp_le_exp.mpr (by linarith)
 rw [mul_assoc 4,←exp_add]
 change _≤4*a
 linarith only [ha,hb,hc]
end qJ
end qk
end qa.qd
end
end
end
open Filter Finset Real EuclideanGeometry NumberField
open scoped Classical Topology Pointwise ComplexConjugate nonZeroDivisors
namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  let e:=exp; let w:=fun n:ℕ=>log (log (2*(n:ℝ))); let D:=fun K:Subfield ℂ=>Module.finrank ℚ K; let s (P:Finset ℂ) (K:Subfield ℂ)[NumberField K](b X:ℝ):=let Y:=e (0.00001*X); ∃(k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→ Fin r→ℤ),let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ e k*P.card∧(k:ℝ)≤ Y∧(r:ℝ)≤ Y∧(∀ i,0< M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧(A.card:ℝ)≤ e Y∧(P.card:ℝ)≤ e Y*U.card∧(U.card:ℝ)≤ e Y*P.card∧(D K:ℝ)≤100*(w P.card)^2∧(∀ E:Subfield ℂ,(∃ u w:ℂ,u≠0∧∀ x∈P,u*x+w∈E)→ K≤ E)∧(∀ x∈P,IsIntegral ℤ x∧∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ e (e Y))∧∃ o:Fin r,e (e (10*X))≤(M o:ℝ)∧(∀ E:Subfield ℂ,(∀ i,e (e (0.4*X))≤(M i:ℝ)→β i/β o∈E)→ K≤ E)∧(D K:ℝ)≤ Y∧w P.card=b*X∧1000< b∧1≤ X∧2≤ P.card∧(distinctDistances P:ℝ)*√(log (2*(P.card:ℝ)))/P.card≤1∧∃ z∈K,conj z≠z;let q:=fun (P:Finset ℂ) (T d:ℝ)=>∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧(D K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K) (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K→+*ℂ)→ℝ),I≠0∧(∀σ,0< R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧log |(discr K:ℝ)|≤ T∧(∏ σ,R σ)≤(P.card:ℝ)*e T*(FractionalIdeal.absNorm I:ℝ)∧(∀z (hz:z∈P) (σ:K→+*ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧(∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ e T∧(m:K)*(⟨u*z+v,h z hz⟩:K)∈I);(∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,∀(G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card)→(∀(K:Type)[Field K][NumberField K](I:Ideal (𝓞 K))(S:Finset (𝓞 K))(f:(K→+*ℂ)→ℝ)(X:ℝ),let d:ℝ:=Module.finrank ℚ K;let D:=log |(discr K:ℝ)|;I≠0→(∀x∈S,x∈I∧∀σ,‖σ (x:K)‖≤e (f σ))→(∑σ,f σ)≤log (Ideal.absNorm I)+X→d*D/2≤X→(S.card:ℝ)≤ e (X+d^2+2*d-D/2))→∀b:ℝ,1000< b→∀ᶠ X:ℝ in atTop,∀(P:Finset ℂ) (K:Subfield ℂ)[NumberField K],(∀z∈K,conj z∈K)→ s P K b X→log |(discr K:ℝ)|≤ e (0.8*X)→∃Q⊆P,(1/20:ℝ)*P.card≤ Q.card∧q Q (e (20*X)) (D K)

def H2 : Prop :=
  let e:=exp; let w:=fun n:ℕ=>log (log (2*(n:ℝ))); let D:=fun K:Subfield ℂ=>Module.finrank ℚ K; let s (P:Finset ℂ) (K:Subfield ℂ)[NumberField K](b X:ℝ):=let Y:=e (0.00001*X); ∃(k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→ Fin r→ℤ),let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ e k*P.card∧(k:ℝ)≤ Y∧(r:ℝ)≤ Y∧(∀ i,0< M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧(A.card:ℝ)≤ e Y∧(P.card:ℝ)≤ e Y*U.card∧(U.card:ℝ)≤ e Y*P.card∧(D K:ℝ)≤100*(w P.card)^2∧(∀ E:Subfield ℂ,(∃ u w:ℂ,u≠0∧∀ x∈P,u*x+w∈E)→ K≤ E)∧(∀ x∈P,IsIntegral ℤ x∧∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ e (e Y))∧∃ o:Fin r,e (e (10*X))≤(M o:ℝ)∧(∀ E:Subfield ℂ,(∀ i,e (e (0.4*X))≤(M i:ℝ)→β i/β o∈E)→ K≤ E)∧(D K:ℝ)≤ Y∧w P.card=b*X∧1000< b∧1≤ X∧2≤ P.card∧(distinctDistances P:ℝ)*√(log (2*(P.card:ℝ)))/P.card≤1∧∃ z∈K,conj z≠z;let q:=fun (P:Finset ℂ) (T d:ℝ)=>∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧(D K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K) (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K→+*ℂ)→ℝ),I≠0∧(∀σ,0< R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧log |(discr K:ℝ)|≤ T∧(∏ σ,R σ)≤(P.card:ℝ)*e T*(FractionalIdeal.absNorm I:ℝ)∧(∀z (hz:z∈P) (σ:K→+*ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧(∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ e T∧(m:K)*(⟨u*z+v,h z hz⟩:K)∈I);(∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,∀(G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card)→(∀(K:Type)[Field K][NumberField K](I:Ideal (𝓞 K))(S:Finset (𝓞 K))(f:(K→+*ℂ)→ℝ)(X:ℝ),let d:ℝ:=Module.finrank ℚ K;let D:=log |(discr K:ℝ)|;I≠0→(∀x∈S,x∈I∧∀σ,‖σ (x:K)‖≤e (f σ))→(∑σ,f σ)≤log (Ideal.absNorm I)+X→d*D/2≤X→(S.card:ℝ)≤ e (X+d^2+2*d-D/2))→∀b:ℝ,1000< b→∀ᶠ X:ℝ in atTop,∀(P:Finset ℂ) (K:Subfield ℂ)[NumberField K],(∀z∈K,conj z∈K)→ s P K b X→e (0.8*X)≤log |(discr K:ℝ)|→∃Q⊆P,(1/20:ℝ)*P.card≤ Q.card∧q Q (e (20*X)) (D K)

def H3 : Prop :=
  ∀(K:Type)[Field K][NumberField K](I:Ideal (𝓞 K))(S:Finset (𝓞 K))(f:(K→+*ℂ)→ℝ)(X:ℝ),let d:ℝ:=Module.finrank ℚ K;let D:=log |(discr K:ℝ)|;I≠0→(∀x∈S,x∈I∧∀σ,‖σ (x:K)‖≤exp (f σ))→(∑σ,f σ)≤log (Ideal.absNorm I)+X→d*D/2≤X→(S.card:ℝ)≤ exp (X+d^2+2*d-D/2)

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro hs hl hp
  dsimp only [H1,H2,OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1.H2] at hs hl ⊢
  intro hm b hb
  filter_upwards [hs hm hp b hb,hl hm hp b hb] with X hs hl
  intro P K nf hK sh
  exact (le_total (log |(discr K:ℝ)|) (exp (0.8*X))).elim
    (hs P K hK sh) (hl P K hK sh)
end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
