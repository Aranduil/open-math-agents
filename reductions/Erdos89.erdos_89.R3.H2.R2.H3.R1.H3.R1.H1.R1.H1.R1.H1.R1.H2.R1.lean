import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/- 基于 Liam Price 的 Planar89，Apache-2.0。重新整理了命题和证明。 -/
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
noncomputable section
open scoped Classical
section
section
section
open Finset
namespace qa.qb
section Sum
variable {α:Type*} {G:Finset α} {f:α→ℝ} {A l u:ℝ}
set_option maxHeartbeats 1800000 in
lemma qkI (ha:0≤ A) (hl:0 < l)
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
set_option maxHeartbeats 1800000 in
lemma dyadic (ha:0≤ A) (hl:0 < l) (hu:l≤ u)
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
  · simpa [he] using ha
  exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
 obtain ⟨h₁,h₂⟩:=qkI ha hl h' m
  (fun g hh=>⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
 exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity:0≤4*A)).trans_eq
  (by ring)),h₂⟩
end Sum
end qa.qb
end
section
open Finset Real
open scoped ComplexConjugate
namespace qa.qg
open qb
variable {s:ℝ} {x y:ℂ}
section Image
variable {α β:Type*} [DecidableEq β] {T:Finset α} {f:α→β} {b c:ℝ}
lemma qmz (hf:((T.image f).card:ℝ)≤ b) (hc:0≤ c)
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
end qa.qg
namespace qa.qg
open qb
variable {x y:ℂ}
lemma qex {α β:Type*} (A:Finset α) (B:Finset β) (f:α→β→ Prop) :
  (∑ x∈A,((B.filter fun y=>f x y).card:ℝ)) =
  ∑ y∈B,((A.filter fun x=>f x y).card:ℝ):=by
 simp only [card_filter,Nat.cast_sum]
 rw [sum_comm]
end qa.qg
namespace qa.qg
open qb
variable {C:ℝ} {x y:ℂ}
lemma qna {α β γ:Type*} [DecidableEq γ] (A:Finset α) (I:Finset β)
  (f:α→γ) (p:α→β→ Prop) (B C:ℝ)
  (hb : ∀ x∈A,B≤((I.filter (p x)).card:ℝ))
  (hc : ∀ y∈I, ∀ T⊆A,Set.InjOn f T→(∀ x∈T,p x y)→(T.card:ℝ)≤ C) :
  (A.image f).card*B≤ I.card*C:=by
 obtain ⟨D,hd,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=f) (A:Set α) (A.image f)
  (fun _ h=>by simpa using h)
 rw [←he,card_image_iff.mpr hi,←nsmul_eq_mul,←sum_const]
 apply (sum_le_sum fun _ h=>hb _ (hd h)).trans
 rw [qex,←nsmul_eq_mul,←sum_const]
 exact sum_le_sum fun y hy=>hc y hy _ (fun _ h=>hd (mem_filter.mp h).1)
  (hi.mono (filter_subset ..)) (fun _ h=>(mem_filter.mp h).2)
end qa.qg
namespace qa.qg
open qb
variable {a:ℝ} {x y:ℂ}
variable {M:ℝ}
section Generic
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {T:Finset α} {f:α→β} {d M:ℝ}
lemma jO {I:Finset β} (h : ∀ x∈T,f x∈I) (hi:(I.card:ℝ)≤ d)
  (hm:0≤ M)
  (ht : ∀ B⊆T,(∀ x∈B, ∀ y∈B,f x=f y)→(B.card:ℝ)≤ M) :
  (T.card:ℝ)≤ d*M:=by
 have he:T.image f⊆I:=by
  intro a ha
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
  exact h x hx
 exact qmz ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
  ht _ (filter_subset ..) (fun _ ha _ hb=>(mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
lemma qaP (g:α→γ) (h:((T.image f).card:ℝ)≤ d) (hm:0≤ M)
  (ht : ∀ B⊆T,(∀ x∈B, ∀ y∈B,f x=f y)→((B.image g).card:ℝ)≤ M) :
  ((T.image g).card:ℝ)≤ d*M:=by
 obtain ⟨U,hu,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=g) (T:Set α) (T.image g)
  (fun _ h=>by simpa using h)
 rw [←he,card_image_iff.mpr hi]
 refine jO (f:=f) (fun x hx=>mem_image_of_mem _ (hu hx)) h hm fun B hb hs => ?_
 rw [←card_image_iff.mpr (hi.mono hb)]
 exact ht _ (fun _ h=>hu (hb h)) hs
end Generic
end qa.qg
end
section
open Finset
open scoped Pointwise
namespace qa.qn
variable {α:Type*} [Fintype α] {f:α→ℝ} {t:ℝ}
lemma qjk {R:Type*} [CommSemiring R] (p:α→ R) (k:ℕ) :
  ∑ w:Fin k→α, ∏ i,p (w i)=(∑ a,p a)^k:=by
 simpa using (Fintype.prod_sum (κ:=fun _:Fin k=>α) (fun _ x=>p x)).symm
lemma qhY (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a,f a=0)
  (ht:0≤ t) (hu:t≤1) :
  ∑ a,Real.exp (t*f a)≤ Fintype.card α*Real.exp (t^2):=by
 have h (a:α):Real.exp (t*f a)≤ Real.exp (t^2)+t*f a:=by
  have ha : |t*f a| ≤ t:=by
   rw [abs_mul,abs_of_nonneg ht]
   exact mul_le_of_le_one_right ht (hf a)
  have hh:=le_abs_self (Real.exp (t*f a) - 1 - t*f a)
  have he:=Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
  have h₂:=pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h₂
  linarith [Real.add_one_le_exp (t^2)]
 apply (sum_le_sum (s:=univ) (fun a _=>h a)).trans_eq
 simp [sum_add_distrib,←mul_sum,hs]
end qa.qn
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {T B R:ℝ} {α:Type*} [DecidableEq α]
lemma qew {T:Finset α} {x y:α→ℝ}
  (hx : ∀ i,0≤ x i) (hy : ∀ i,0≤ y i)
  (hs : ∑ i∈T,x i≤ B) (ht : ∑ i∈T,y i≤ R) :
  ∑ i∈T, √(x i*y i) ≤ √B*√R:=by
 simp_rw [sqrt_mul (hx _)]
 exact (Real.sum_sqrt_mul_sqrt_le _ hx hy).trans (by gcongr)
end qa.Local
namespace qa.Local
open qb
variable {Z B s:ℝ} {α:Type*} [DecidableEq α]
lemma retain {β:Type*} {F:Finset β} {d:ℝ} (p:β→ Prop)
  (h : ∀ B⊆F,(∀ z∈B, ¬p z)→(B.card:ℝ)≤ d) :
  ∃ B⊆F,(∀ z∈B,p z)∧(F.card:ℝ)≤ B.card+d:=by
 refine ⟨F.filter p,filter_subset ..,fun _ hz=>(mem_filter.mp hz).2,?_⟩
 have hs:=h (F.filter fun z => ¬p z) (filter_subset ..) fun _ hz=>(mem_filter.mp hz).2
 have he:=congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_filter_add_card_filter_not (s:=F) p)
 rw [Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add le_rfl hs)
lemma qaX {β γ:Type*} [DecidableEq γ] {F:Finset β} {d:ℝ}
  {φ:β→γ} (hi:Function.Injective φ) (p:γ→ Prop)
  (h : ∀ B⊆F.image φ,(∀ z∈B, ¬p z)→(B.card:ℝ)≤ d) :
  ∃ B⊆F,(∀ z∈B,p (φ z))∧(F.card:ℝ)≤ B.card+d:=by
 apply retain
 intro B hb hp
 rw [←card_image_of_injective B hi]
 apply h _ (image_mono _ hb)
 intro z hz
 obtain ⟨y,hy,rfl⟩:=mem_image.mp hz
 exact hp _ hy
lemma qbY (hz:2≤ Z):2*Z⁻¹≤1:=by
 have:0 < Z:=by linarith
 rwa [←div_eq_mul_inv,div_le_iff₀ this,one_mul]
end qa.Local
namespace qa.Local
open qb
variable {T B:ℝ} {ι:Type*} [DecidableEq ι]
lemma qiB {β γ:Type*} {F:Finset β} {i:β→ι} {keys:β→ Finset γ}
  {J:Finset γ} (h : ∀ x∈F,keys x⊆J) (h₁ : ∀ x∈F,B≤((keys x).card:ℝ))
  (h₂ : ∀ x∈F, ∀ y∈F, ∀ k∈keys x,k∈keys y→ i x=i y) :
  ((F.image i).card:ℝ)*B≤ J.card:=by
 rw [←mul_one (J.card:ℝ)]
 let p:=fun x k=>k∈keys x
 apply qg.qna F J i p
 ·intro x hx
  refine (h₁ _ hx).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro k hk
  exact (@mem_filter _ (p x) (fun a=>Classical.propDecidable _) J k).mpr ⟨h _ hx hk,hk⟩
 ·intro k _ T ht hin ho
  exact_mod_cast card_le_one.mpr (fun x hx y hy=>hin hx hy
   (h₂ x (ht hx) y (ht hy) k (ho _ hx) (ho _ hy)))
end qa.Local
namespace qa.Local
open qb
variable {T:ℝ}
lemma qiK {β γ:Type*} [DecidableEq γ] {F:Finset β} {J:Finset γ} {d:ℝ}
  {φ:β→γ} (hi:Function.Injective φ) (hj:J⊆F.image φ)
  (hb:((F.image φ).card:ℝ)≤ J.card+d) :
  ∃ T⊆F,(∀ z∈T,φ z∈J)∧(F.card:ℝ)≤ T.card+d:=by
 refine ⟨F.filter fun x=>φ x∈J,filter_subset ..,fun _ hz=>(mem_filter.mp hz).2,?_⟩
 rw [←card_image_of_injective F hi]
 apply hb.trans
 rw [←card_image_of_injective _ hi]
 gcongr
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_image.mp (hj hy)
 exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
end qa.Local
namespace qa.Local
open qb
variable {T:ℝ} {ι:Type*} [DecidableEq ι]
variable {d:ℝ} {I:Finset ι}
lemma qbs {β:Type*} {T:Finset β}
  (p:ι→β→ Prop) (hi : ∀ x∈T, ∃ i∈I,p i x)
  (he : ∀ i∈I, ∀ E⊆T,(∀ x∈E,p i x)→(E.card:ℝ)≤ d) :
  (T.card:ℝ)≤ I.card*d:=by
 let G i:=T.filter (p i)
 have hs:T⊆I.biUnion G:=by
  intro x hx
  obtain ⟨i,hj,hk⟩:=hi x hx
  exact mem_biUnion.mpr ⟨i,hj,mem_filter.mpr ⟨hx,hk⟩⟩
 apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
 rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
 exact sum_le_sum fun i h=>he i h _ (filter_subset ..) (fun _ ht=>(mem_filter.mp ht).2)
end qa.Local
end
section
open Finset Real
open scoped Pointwise
namespace qa.qn
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E T:Finset G} {k:ℕ} {h:G→ℝ}
lemma pool {α β:Type*} [DecidableEq β] {D:Finset α} {I:Finset β}
  (f:α→β) (hi:I.Nonempty) (hf : ∀ x∈D,f x∈I) :
  ∃ F⊆D,D.card≤ F.card*I.card ∧ ∀ x∈F, ∀ y∈F,f x=f y:=by
 obtain ⟨y,_,hy⟩:=I.exists_max_image (fun y=>(D.filter fun x=>f x=y).card) hi
 exact ⟨_,filter_subset ..,card_le_mul_card_image_of_maps_to hf _ hy,
  fun _ h _ h'=>(mem_filter.mp h).2.trans (mem_filter.mp h').2.symm⟩
set_option maxHeartbeats 1800000 in
lemma qhJ (ha:A.Nonempty) (W:Finset (Fin k→ A)) :
  ∃ T⊆A,W.card*A.card≤ T.card*(A+A).card^k ∧
  ∀ x∈T, ∀ y∈T, ∃ v∈W, ∃ w∈W, ∀ i,(w i:G)=(v i:G)+(x-y):=by
 let f:=fun z:(Fin k→ A) × G=>fun i=>(z.1 i:G)+z.2
 let D:=W ×ˢ A
 let I:=Fintype.piFinset fun _:Fin k=>A+A
 have hi:I.Nonempty:=by
  obtain ⟨x,hx⟩:=ha
  exact ⟨fun _=>x+x,Fintype.mem_piFinset.mpr fun _=>add_mem_add hx hx⟩
 have hf : ∀ x∈D,f x∈I:=fun z hz=>Fintype.mem_piFinset.mpr fun i =>
  add_mem_add (z.1 i).property (mem_product.mp hz).2
 obtain ⟨F,hF,hs,he⟩:=pool f hi hf
 have hin:Set.InjOn Prod.snd (↑F:Set ((Fin k→ A) × G)):=by
  intro x hx y hy h
  refine Prod.ext ?_ h
  funext i
  apply Subtype.ext
  have hh:=congrFun (he x hx y hy) i
  simp only [f,h] at hh
  exact add_right_cancel hh
 refine ⟨F.image Prod.snd,?_,?_,?_⟩
 · exact image_subset_iff.mpr fun _ h=>(mem_product.mp (hF h)).2
 ·rw [card_image_iff.mpr hin]
  simpa [D,I,Fintype.card_piFinset] using hs
 ·intro x hx y hy
  obtain ⟨⟨v,x⟩,hv,rfl⟩:=mem_image.mp hx
  obtain ⟨⟨w,y⟩,hw,rfl⟩:=mem_image.mp hy
  refine ⟨v,(mem_product.mp (hF hv)).1,w,(mem_product.mp (hF hw)).1,?_⟩
  intro i
  have h:(w i:G)+y=(v i:G)+x:=congrFun (he _ hw _ hv) i
  change (w i:G)=(v i:G)+(x-y)
  rw [←add_sub_assoc,←h,add_sub_cancel_right]
set_option maxHeartbeats 1800000 in
lemma qhV (ha:A.Nonempty) (ht:T⊆A) (he:E⊆A) :
  ∃ D⊆T,T.card*E.card≤ D.card*(A+A-A).card ∧
  ∀ x∈D, ∀ y∈D, ∃ a∈E, ∃ b∈E,(2:ℕ) • (x-y)=a-b:=by
 let f:=fun z:G × G=>z.1+z.1-z.2
 have hf : ∀ x∈T ×ˢ E,f x∈A+A-A:=fun z hz =>
  sub_mem_sub (add_mem_add (ht (mem_product.mp hz).1) (ht (mem_product.mp hz).1))
   (he (mem_product.mp hz).2)
 obtain ⟨F,hF,hs,hq⟩:=pool f ((ha.add ha).sub ha) hf
 have hin:Set.InjOn Prod.fst (↑F:Set (G × G)):=by
  intro x hx y hy h
  refine Prod.ext h ?_
  have he:=hq _ hx _ hy
  simpa only [f,h,sub_right_inj] using he
 refine ⟨F.image Prod.fst,image_subset_iff.mpr (fun _ h=>(mem_product.mp (hF h)).1),?_,?_⟩
 ·rw [card_image_iff.mpr hin]
  rwa [card_product] at hs
 ·intro x hx y hy
  obtain ⟨⟨x,a⟩,ha,rfl⟩:=mem_image.mp hx
  obtain ⟨⟨y,b⟩,hb,rfl⟩:=mem_image.mp hy
  refine ⟨a,(mem_product.mp (hF ha)).2,b,(mem_product.mp (hF hb)).2,?_⟩
  have hh:x+x-a=y+y-b:=hq _ ha _ hb
  simp only [two_smul]
  linear_combination (norm:=abel) hh
end qa.qn
namespace qa.qn
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {A E T:Finset G} {h:G→ℝ}
lemma reps {α β:Type*} [DecidableEq α] [DecidableEq β] [Nonempty α]
  (A:Finset α) (f:α→β) :
  ∃ T⊆A,T.card=(A.image f).card∧Set.InjOn f (T:Set α):=by
 have hh : ∀ y∈A.image f, ∃ x∈A,f x=y:=fun _ h=>mem_image.mp h
 choose! g hg he using hh
 let T:=(A.image f).image g
 have eq:T.image f=A.image f:=by
  unfold T
  rw [image_image]
  exact (image_congr (g:=id) (fun y hy=>he y hy)).trans image_id
 have hc:T.card=(A.image f).card:=
  le_antisymm card_image_le (eq ▸ card_image_le (s:=T) (f:=f))
 exact ⟨T,image_subset_iff.mpr hg,hc,card_image_iff.mp (eq ▸ hc.symm)⟩
variable {L:Type*} [AddCommGroup L] [DecidableEq L]
lemma qcO (f:G →+ L) (h : ∀ x∈E, ∀ y∈E,f x=f y) :
  (A.image f).card*E.card≤(A-E).card:=by
 obtain ⟨T,ht,he,hi⟩:=reps A f
 rw [←he,←card_product]
 apply card_le_card_of_injOn (fun p=>p.1-p.2)
 ·intro p hp
  exact sub_mem_sub (ht (mem_product.mp hp).1) (mem_product.mp hp).2
 ·intro p hp q hq he
  obtain ⟨a,b⟩:=mem_product.mp hp
  obtain ⟨c,d⟩:=mem_product.mp hq
  have h₀:=congrArg f he
  simp only [map_sub,h _ b _ d,sub_left_inj] at h₀
  have h₁:=hi a c h₀
  simp only [h₁,sub_right_inj] at he
  exact Prod.ext h₁ he
end qa.qn
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {B:ℝ}
lemma overlap {B D E:Finset ℂ} (hb:B⊆E) (hd:D⊆E)
  (h:3*E.card≤4*B.card) (h':3*E.card≤4*D.card) :
  E.card≤2*(B ∩ D).card:=by
 have:=card_union_add_card_inter B D
 have:=card_le_card (union_subset hb hd)
 omega
end qa.Local
namespace qa.Local
open qb
variable {Z R:ℝ}
lemma qaK {c d a b:ℝ} {i j:ℕ}
  (hr:0 < R) (hz:0 < Z) (hc:0≤ c) (hb:0≤ b)
  (hd:R≤ Z^3*d) (ha:a≤ R*Z^i) (hb':b≤ R*Z^j) (he:c*d≤ a*b) :
  c≤ R*Z^(i+j+3):=by
 have hh:=he.trans (mul_le_mul ha hb' hb (by positivity))
 rw [pow_add,pow_add]
 exact le_of_mul_le_mul_right
  (by linarith only [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left hh (by positivity:0≤ Z^3)]) hr
end qa.Local
namespace qa.Local
open qb
variable {n:ℕ}
lemma qig (p:ℕ→ Prop) (h:p 1) (he : ∀ᶠ m:ℕ in Filter.atTop, ¬p m) :
  ∃ m:ℕ,1≤ m∧p m ∧ ¬p (m+1):=by
 obtain ⟨b,hb⟩:=Filter.eventually_atTop.mp he
 let n:=b+1
 have hn:1≤ n:=by omega
 refine ⟨Nat.findGreatest p n,Nat.le_findGreatest hn h,Nat.findGreatest_spec hn h,?_⟩
 by_cases hc:Nat.findGreatest p n+1≤ n
 · exact Nat.findGreatest_is_greatest (by omega) hc
 · exact hb _ (by omega)
end qa.Local
namespace qa.Local
open qb
variable {B R s:ℝ} {ι κ α:Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
lemma qoy {I:Finset ι} {J:Finset κ} {F:ι→ Finset κ}
  (h : ∀ i∈I,F i⊆J) :
  (∑ i∈I,((F i).card:ℝ))^2 ≤
   J.card * ∑ i∈I, ∑ j∈I,((F i ∩ F j).card:ℝ):=by
 let d (k:κ):ℝ:=∑ i∈I,if k∈F i then 1 else 0
 have hc (D:Finset κ) (hD:D⊆J) :
   (D.card:ℝ) = ∑ k∈J,if k∈D then (1:ℝ) else 0:=by
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hD]
 have h₁ : ∑ i∈I,((F i).card:ℝ) = ∑ k∈J,d k:=by
  unfold d
  rw [sum_comm (s:=J)]
  exact sum_congr rfl fun i hi=>hc _ (h i hi)
 have h₂ : ∑ i∈I, ∑ j∈I,((F i ∩ F j).card:ℝ) = ∑ k∈J,d k^2:=by
  simp only [d,sq,sum_mul_sum]
  rw [sum_comm (s:=J)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s:=J)]
  apply sum_congr rfl
  intro j _
  rw [hc _ (inter_subset_left.trans (h _ hi))]
  simp [ite_and,inter_comm,inter_assoc,inter_left_comm]
 rw [h₁,h₂]
 have hs:=sum_mul_sq_le_sq_mul_sq J d (fun _=>(1:ℝ))
 simpa [mul_comm] using hs
set_option maxHeartbeats 1800000 in
lemma qlZ {I:Finset ι} {J:Finset κ} {F:ι→ Finset κ}
  (h : ∀ i∈I,F i⊆J) (hi:I.Nonempty)
  (hr:0 < R) (hb:2≤ B)
  (h₁ : ∀ i∈I,R≤ B*(F i).card)
  (h₂:(J.card:ℝ)≤ B*R) :
  ∃ i∈I, ∃ D⊆I,(I.card:ℝ)≤ B^5*D.card ∧
   ∀ j∈D,R≤ B^4*(F i ∩ F j).card:=by
 let v (i j:ι):ℝ:=(F i ∩ F j).card
 let W i:=∑ j∈I,v i j
 obtain ⟨i,hi',he⟩:=I.exists_max_image W hi
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hi)
 have hb':0 < B:=by linarith
 have h₃:(I.card:ℝ)*R≤ B^3*W i:=by
  have hh:=sum_le_sum h₁
  rw [sum_const,nsmul_eq_mul,←mul_sum] at hh
  have hv:=pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow B] at hv
  have h₄:=sum_le_card_nsmul I W _ he
  rw [nsmul_eq_mul] at h₄
  have h₅:(∑ j∈I,((F j).card:ℝ))^2 ≤
    B*R*(I.card*W i):=
   (qoy h).trans (mul_le_mul h₂ h₄
    (sum_nonneg fun _ _=>sum_nonneg fun _ _=>Nat.cast_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos hp hr)
  linarith only [hv,mul_le_mul_of_nonneg_left h₅ (sq_nonneg B)]
 let D:=I.filter fun j=>R≤ B^4*v i j
 refine ⟨i,hi',D,filter_subset ..,?_,fun _ hj=>(mem_filter.mp hj).2⟩
 have h₄:B^4*W i≤(I.card:ℝ)*R+D.card*(B^5*R):=by
  unfold W
  rw [mul_sum,←nsmul_eq_mul,←sum_const,←nsmul_eq_mul,←sum_const]
  unfold D
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  split
  ·have hv:v i j≤ B*R:=
    (Nat.cast_le.mpr (card_le_card (inter_subset_right.trans (h _ hj)))).trans h₂
   linarith only [hr,mul_le_mul_of_nonneg_left hv (by positivity:0≤ B^4)]
  ·rw [add_zero]
   exact le_of_not_ge (by assumption)
 apply le_of_mul_le_mul_right _ hr
 linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hb'.le,
  mul_le_mul_of_nonneg_right hb (by positivity:0≤ I.card*R)]
end qa.Local
namespace qa.Local
open qb
variable {s:ℝ}
variable {r q t a b z d M:ℝ}
lemma qkh
  (hs:0 < s) (ht:0 < t) (hr:0 < r) (hq:0 < q) (hz:0 < z)
  (hm:0≤ M) (hd:0≤ d)
  (h₁:s*t^4≤ M*r*a)
  (h₂:a≤ b*M)
  (h₃:b≤ d^2*(M*s/q))
  (h₄:d*z≤ M*t^2) :
  z^2*q≤ M^5*r:=by
 have hx:s*t^4≤ M*r*(d^2*(M*s/q)*M):=
  h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
   (mul_le_mul_of_nonneg_right h₃ hm)) (by positivity))
 rw [←mul_div_assoc,div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ hq] at hx
 have hy:=pow_le_pow_left₀ (by positivity) h₄ 2
 apply le_of_mul_le_mul_left _ (by positivity:0 < s*t^4)
 linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg z),
  mul_le_mul_of_nonneg_right hy (by positivity:0≤ M^3*r*s)]
lemma qnQ (hm:1≤ M) (hq:0 < q)
  (hz:1≤ z) (h₁:z^2*q≤ M^5*r) (h₂:r≤ q*z)
  (h₃:a≤ M*z^8):q*a≤ M^46*r:=by
 have hp:0 < z:=by linarith
 have hb:0 < M:=by linarith
 have h₄:z≤ M^5:=
  le_of_mul_le_mul_left (by linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity:0≤ M^5)]) (mul_pos hp hq)
 have h₅:a≤ M^41:=h₃.trans
  ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₄ 8) hb.le).trans_eq (by ring))
 have h₆:q≤ M^5*r:=le_trans (le_mul_of_one_le_left hq.le (one_le_pow₀ hz)) h₁
 exact (mul_le_mul_of_nonneg_left h₅ hq.le).trans
  ((mul_le_mul_of_nonneg_right h₆ (by positivity:0≤ M^41)).trans_eq (by ring))
variable {β:Type*} [DecidableEq β] {L:Finset β} {value size:Finset β→ℝ}
lemma qnR (hm:1≤ M) (h₀ : ∀ I⊆L,0 < value I)
  (h₁ : ∀ I⊆L,1≤ size I)
  (h₂ : ∀ J⊆L, ∀ I⊆J,value (J \ I)*value I=value J)
  (h₃ : ∀ I⊆L,value I≤ M*(size I)^8)
  (h₄ : ∀ J⊆L, ∃ I⊆J,(size I)^2*value (J \ I)≤ M^5*size J) :
  value L≤ M^46*size L:=by
 obtain ⟨J,hJ,he⟩:=L.powerset.exists_max_image (fun I=>value I/size I) (powerset_nonempty _)
 have hj:=mem_powerset.mp hJ
 obtain ⟨I,hi,hh⟩:=h₄ _ hj
 have hs (D) (hd:D⊆L):0 < size D:=zero_lt_one.trans_le (h₁ D hd)
 have ht:=he I (mem_powerset.mpr (hi.trans hj))
 rw [div_le_div_iff₀ (hs _ (hi.trans hj)) (hs _ hj),←h₂ _ hj _ hi] at ht
 have hu:=le_of_mul_le_mul_left
  (by linarith only [ht]:value I*size J≤ value I*(value (J \ I)*size I))
  (h₀ _ (hi.trans hj))
 apply (div_le_iff₀ (hs _ Subset.rfl)).mp
 apply (he L (mem_powerset.mpr Subset.rfl)).trans
 rw [div_le_iff₀ (hs _ hj),←h₂ _ hj _ hi]
 exact qnQ hm (h₀ _ (sdiff_subset.trans hj)) (h₁ _ (hi.trans hj))
  hh hu (h₃ _ (hi.trans hj))
end qa.Local
end
section
open Finset Real
open scoped Pointwise
namespace qa.Local
open qb
lemma qpA {F:Type*} [Field F] {v w a b c f:F}
  (hne:v≠w) (h₁:a+v*b=c+v*f) (h₂:a+w*b=c+w*f) :
  a=c∧b=f:=by
 have he:(v-w)*(b-f)=0:=by linear_combination h₁-h₂
 have h:=sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
 exact ⟨add_right_cancel (h ▸ h₁:a+v*f=c+v*f),h⟩
end qa.Local
namespace qa.Local
open qb
variable {M:ℝ}
lemma qkx {s r:ℝ} (hm:1024≤ M) (hs:0≤ s)
  (h:s < M*r):M*(256*M^21*s/M^30) < r:=by
 have hp:0 < M:=by linarith
 apply lt_of_mul_lt_mul_left _ hp.le
 apply lt_of_le_of_lt _ h
 rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
 have hh:256*M^23≤ M^30:=calc
  _≤ M*M^23:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  _=M^24:=by ring
  _≤_:=pow_le_pow_right₀ (by linarith) (by decide)
 linarith only [mul_le_mul_of_nonneg_right hh hs]
lemma qjE {s r:ℝ} (hm:1024≤ M) (hs:0≤ r) (h:s < M*r) :
  256*M^21*s*M^60≤ M^200*r:=by
 have hp:0 < M:=by linarith
 calc
  _≤ M*M^21*(M*r)*M^60:=by
   apply mul_le_mul_of_nonneg_right _ (by positivity)
   exact (mul_le_mul_of_nonneg_left h.le (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
     (by positivity)) (by positivity))
  _=M^83*r:=by ring
  _≤_:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) hs
end qa.Local
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Local
open qb
variable {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {J:ℝ} {I:Finset α} {k:ℕ}
set_option maxHeartbeats 1800000 in
lemma qkE (I:Finset α) (G:α→ Finset ι) :
  ∃ D:α→ Finset ι,(I:Set α).PairwiseDisjoint D ∧
   (∀ i∈I,D i⊆G i)∧(I.biUnion D)=I.biUnion G ∧
   ∀ i∈I, ∀ j∈I,i≠j→ Disjoint (D i) (G j) ∨ Disjoint (D j) (G i):=by
 induction I using Finset.induction_on with
 | empty=>exact ⟨G,by simp,fun _ _=>Subset.rfl,rfl,by simp⟩
 | @insert i I hi ih =>
  obtain ⟨D,ho,hs,he,hp⟩:=ih
  let D':=Function.update D i (G i \ I.biUnion G)
  have h₁:D' i=G i \ I.biUnion G:=Function.update_self ..
  have h₂ {j} (hj:j∈I):D' j=D j:=
   Function.update_of_ne (show j≠i from by rintro rfl; exact hi hj) ..
  have h₃ (j) (hj:j∈I):Disjoint (D' i) (G j):=by
   rw [h₁]
   exact disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,hj,hy⟩)
  refine ⟨D',?_,?_,?_,?_⟩
  ·rw [coe_insert]
   have hd:(I:Set α).PairwiseDisjoint D':=by
    intro j hj k hk h
    change Disjoint (D' j) (D' k)
    rw [h₂ hj,h₂ hk]
    exact ho hj hk h
   apply hd.insert
   intro j hj _
   rw [h₂ hj]
   exact (h₃ _ hj).mono_right (hs _ hj)
  ·intro j hj
   rcases mem_insert.mp hj with rfl|hj
   · rw [h₁]; exact sdiff_subset
   · rw [h₂ hj]; exact hs _ hj
  ·have hh:I.biUnion D'=I.biUnion D:=biUnion_congr rfl (fun j hj=>h₂ hj)
   rw [biUnion_insert,biUnion_insert,hh,he,h₁,sdiff_union_self_eq_union]
  ·intro j hj k hk hne
   rcases mem_insert.mp hj with rfl | hj'
   · exact Or.inl (h₃ _ ((mem_insert.mp hk).resolve_left hne.symm))
   rcases mem_insert.mp hk with rfl | hk
   · exact Or.inr (h₃ _ hj')
   rw [h₂ hj',h₂ hk]
   exact hp _ hj' _ hk hne
lemma qnG (G:α→ Finset ι) (I:Finset α)
  (hc : ∀ i∈I,4*(G i).card≤(I.biUnion G).card) :
  ∃ J⊆I,(I.biUnion G).card≤4*(J.biUnion G).card ∧
   2*(J.biUnion G).card≤(I.biUnion G).card:=by
 let p:=fun J:Finset α=>(I.biUnion G).card≤4*(J.biUnion G).card
 have hh:(I.powerset.filter p).Nonempty:=
  ⟨I,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by unfold p; omega⟩⟩
 obtain ⟨J,hj,hmin⟩:=exists_min_image _ Finset.card hh
 obtain ⟨hs,hp⟩:=mem_filter.mp hj
 have he:=mem_powerset.mp hs
 refine ⟨J,he,hp,?_⟩
 rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
 · simp
 have hn : ¬p (J.erase i):=fun h=>(card_erase_lt_of_mem hi).not_ge
  (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans he),h⟩))
 have ht:(J.biUnion G).card≤(G i).card+((J.erase i).biUnion G).card:=by
  simpa only [←biUnion_insert,insert_erase hi] using card_union_le (G i) ((J.erase i).biUnion G)
 unfold p at hn
 have:=hc _ (he hi)
 omega
end qa.Local
namespace qa.Local
open qb
variable {T s:ℝ} {ι α:Type*} [DecidableEq ι] [DecidableEq α]
variable {J:ℝ} {S:Finset ℂ}
set_option maxHeartbeats 1800000 in
lemma qfy {D E:Finset ι} (f:ι→α)
  (h : ∀ i,4*(E.filter (fun x=>f x=i)).card≤ E.card) :
  ∃ S⊆D, ∃ T⊆E,D.card≤2*S.card∧E.card≤4*T.card ∧
   ∀ x∈S, ∀ y∈T,f x≠f y:=by
 let G:=fun i=>E.filter fun x=>f x=i
 have he:(E.image f).biUnion G=E:=by
  ext x
  exact ⟨fun h=>by obtain ⟨_,_,hx⟩:=mem_biUnion.mp h;exact (mem_filter.mp hx).1,
   fun hx=>mem_biUnion.mpr ⟨f x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
 obtain ⟨J,hj,h₁,h₂⟩:=qnG G (E.image f) (by
  rw [he];exact fun i _=>h i)
 rw [he] at h₁ h₂
 have h₃:J.biUnion G⊆E:=biUnion_subset.mpr fun _ _=>filter_subset _ _
 have ht : ∀ x∈J.biUnion G,f x∈J:=by
  intro x hx
  obtain ⟨i,hi,hx⟩:=mem_biUnion.mp hx
  exact (mem_filter.mp hx).2.symm ▸ hi
 have hu : ∀ y∈E \ J.biUnion G,f y ∉ J:=by
  intro y hy hi
  obtain ⟨hy,hh⟩:=mem_sdiff.mp hy
  exact hh (mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨hy,rfl⟩⟩)
 let S:=D.filter fun x=>f x∈J
 have hs:S⊆D:=filter_subset _ _
 have hd:=card_sdiff_add_card_eq_card hs
 have hv:=card_sdiff_add_card_eq_card h₃
 by_cases hl:D.card≤2*S.card
 · exact ⟨S,hs,_,sdiff_subset,hl,by omega,fun _ hx _ hy he =>
   hu _ hy (he ▸ (mem_filter.mp hx).2)⟩
 exact ⟨D \ S,sdiff_subset,_,h₃,by omega,h₁,fun _ hx _ hy he =>
  (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he.symm ▸ ht _ hy⟩)⟩
lemma qlG {D:Finset ι} (p:ι→ Prop) [DecidablePred p] :
  ∃ S⊆D,D.card≤2*S.card∧((∀ x∈S,p x) ∨ ∀ x∈S, ¬ p x):=by
 have h:=card_filter_add_card_filter_not (s:=D) p
 by_cases hc:D.card≤2*(D.filter p).card
 · exact ⟨_,filter_subset _ _,hc,Or.inl fun _ hx=>(mem_filter.mp hx).2⟩
 exact ⟨D.filter (fun x => ¬p x),filter_subset _ _,by omega,
  Or.inr fun _ hx=>(mem_filter.mp hx).2⟩
end qa.Local
namespace qa.Local
open qb
variable {P U:Finset ℂ}
variable {J:ℝ}
set_option maxHeartbeats 1800000 in
lemma qmO (hP:0 < P.card) (hu:U⊆P) (hJ:0≤ J)
  (q:Finset ℂ→ Prop) (hc : ∀ D⊆U,q D→(P.card:ℝ)≤ J*D.card) :
  ∃ L:Finset (Finset ℂ),(L.card:ℝ)≤ J ∧
   (L:Set (Finset ℂ)).PairwiseDisjoint id∧(∀ D∈L,D⊆U∧q D) ∧
   ∀ D⊆U \ L.biUnion id, ¬ q D:=by
 let p:=fun L:Finset (Finset ℂ) =>
  (L:Set (Finset ℂ)).PairwiseDisjoint id ∧ ∀ D∈L,q D
 have hn:(U.powerset.powerset.filter p).Nonempty:=
  ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [p]⟩⟩
 obtain ⟨L,hL,hmax⟩:=exists_max_image _ Finset.card hn
 obtain ⟨hs,ho,hq⟩:=mem_filter.mp hL
 have hd : ∀ D∈L,D⊆U:=fun _ h=>mem_powerset.mp (mem_powerset.mp hs h)
 have hp:0 < (P.card:ℝ):=Nat.cast_pos.mpr hP
 refine ⟨L,?_,ho,fun _ hx=>⟨hd _ hx,hq _ hx⟩,?_⟩
 ·apply le_of_mul_le_mul_right _ hp
  rw [←nsmul_eq_mul,←sum_const]
  apply le_trans (sum_le_sum (fun i (hi:i∈L)=>hc i (hd _ hi) (hq _ hi)))
  rw [←mul_sum,←Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ hJ
  apply Nat.cast_le.mpr
  rw [show (∑ i∈L,i.card)=(L.biUnion id).card from (card_biUnion ho).symm]
  exact card_le_card ((biUnion_subset.mpr hd).trans hu)
 ·intro D he h
  have he':D⊆U:=he.trans sdiff_subset
  have h₁ : ∀ E∈L,Disjoint D E:=fun _ hx=>disjoint_left.mpr fun x hm hy =>
   (mem_sdiff.mp (he hm)).2 (mem_biUnion.mpr ⟨_,hx,hy⟩)
  have h₂:D ∉ L:=by
   intro hh
   have hm:=hc _ he' h
   rw [disjoint_self.mp (h₁ _ hh),bot_eq_empty,card_empty,Nat.cast_zero,mul_zero] at hm
   exact hp.not_ge hm
  have h₃:insert D L∈U.powerset.powerset.filter p:=by
   refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr he')
    (mem_powerset.mp hs)),?_,?_⟩
   ·rw [coe_insert]
    exact ho.insert (fun _ hx _=>h₁ _ hx)
   ·intro E hE
    rcases mem_insert.mp hE with rfl|he
    · exact h
    · exact hq _ he
  have hm:=hmax _ h₃
  rw [card_insert_of_notMem h₂] at hm
  omega
end qa.Local
end
section
open Finset Real
open scoped Pointwise
namespace qa.qf
open qg
variable {G X:Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X] {g:G} {f:X→ℝ}
lemma qem (g:G) (f:X→ℝ) : ∑ x,f (g • x) = ∑ x,f x:=
 Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _=>rfl
end qa.qf
namespace qa.qf
open qg
variable {K:ℝ} {n:ℕ}
lemma qey {K:ℝ} (hk:10≤ K) {n:ℕ} (hn:n≠0):10≤ K^n:=
 hk.trans (le_self_pow₀ (by linarith) hn)
end qa.qf
namespace qa.qf
open qg
variable {F:Type*} [Field F] [DecidableEq F] {s:F}
set_option maxHeartbeats 1800000 in
lemma qki {α β:Type*} [DecidableEq α] [DecidableEq β] (U:Finset α) (w:α→β) (N:ℝ)
  (h:((U.image w).card:ℝ)≤ N) :
  (U.card:ℝ)^2≤ N*((U.card:ℝ) +
   ((U ×ˢ U).filter (fun p=>p.1≠p.2∧w p.1=w p.2)).card):=by
 let C:=fun b=>((U.filter fun a=>w a=b).card:ℝ)
 have hs (f:α→ℝ):=sum_fiberwise_of_maps_to (s:=U) (t:=U.image w)
  (g:=w) (fun a ha=>mem_image_of_mem w ha) f
 have ht : ∑ b∈U.image w,C b=(U.card:ℝ):=by
  simpa [C] using hs (fun _=>1)
 have hh:(∑ b∈U.image w,C b^2) =
   (((U ×ˢ U).filter (fun p=>w p.1=w p.2)).card:ℝ):=by
  have he:=hs (fun a=>C (w a))
  have he':(∑ b∈U.image w,C b^2) = ∑ a∈U,C (w a):=by
   rw [←he]
   refine sum_congr rfl fun b _ => ?_
   rw [sq,show C b*C b=((U.filter fun a=>w a=b).card:ℝ)*C b from rfl,
    ←nsmul_eq_mul,←sum_const]
   exact sum_congr rfl fun a ha=>by rw [(mem_filter.mp ha).2]
  rw [he',←sum_boole,sum_product]
  simp [C,eq_comm]
 have he:(((U ×ˢ U).filter (fun p=>w p.1=w p.2)).card:ℝ) ≤
   (U.card:ℝ)+((U ×ˢ U).filter (fun p=>p.1≠p.2∧w p.1=w p.2)).card:=by
  rw [←Nat.cast_add]
  apply Nat.cast_le.mpr
  rw [←diag_card U]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  obtain ⟨h₁,h₂⟩:=mem_filter.mp hp
  by_cases h:p.1=p.2
  · exact mem_union_left _ (mem_diag.mpr ⟨(mem_product.mp h₁).1,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h₁,h,h₂⟩)
 have hc:=sum_mul_sq_le_sq_mul_sq (U.image w) (fun _=>(1:ℝ)) C
 simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht,hh] at hc
 exact hc.trans (mul_le_mul h he (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) h))
end qa.qf
namespace qa.qf
open qg
lemma qbu {α β:Type*} [DecidableEq β] {A:Finset α} {B:Finset β}
  (e:α→β) (he:Set.MapsTo e ↑A ↑B) (hi:Set.InjOn e ↑A) (f:β→ℝ)
  (h : ∀ x,0≤ f x) : ∑ x∈A,f (e x) ≤ ∑ x∈B,f x:=by
 rw [←sum_image hi]
 exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he) (fun _ _ _=>h _)
end qa.qf
namespace qa.qf
open qg
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F] {x a:F}
lemma qjI (hx:x∈(⊥ : Subfield F)) : ∃ k:ℕ,(k:F)=x:=by
 let p:=ringChar F
 let:Fact (Nat.Prime p):=⟨CharP.prime_ringChar _⟩
 let:Algebra (ZMod p) F:=ZMod.algebra F p
 rw [Subfield.bot_eq_of_zMod_algebra p] at hx
 obtain ⟨a,rfl⟩:=hx
 exact ⟨a.val,by rw [←map_natCast (algebraMap (ZMod p) F),ZMod.natCast_zmod_val]⟩
end qa.qf
namespace qa.qf
open qg
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)]
lemma qaa (F:Type*) [Field F] [Fintype F]:0 < (ringChar F:ℝ):=
 Nat.cast_pos.mpr (CharP.prime_ringChar _).pos
end qa.qf
namespace qa.qf
open qg
variable {r:ℝ}
variable {A:ℝ}
lemma qfR (ha:10≤ A):A^2+1≤ A^4:=by
 nlinarith [show 2≤ A^2 by nlinarith,show A^4=(A^2)^2 by ring]
lemma qkW (ha:10≤ A) (hr:0 < r):2*(r/A^4)≤ r/A:=by
 have h:0 < A:=by linarith
 field_simp
 nlinarith [show A^2≤ A^3 from pow_le_pow_right₀ (by linarith) (by decide)]
end qa.qf
end
section
open Finset Real
namespace qa.qe
open qf
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {F:ι→ Type*} [∀ i,Field (F i)] [∀ i,DecidableEq (F i)] [∀ i,Fintype (F i)] {J:Finset ι} {i:ι}
lemma qpF (J:Finset ι):(univ:Finset J).image Subtype.val=J:=by
 ext i
 simp
lemma qkN (J:Finset ι) (i:J) :
  ((univ:Finset J).erase i).image Subtype.val=J.erase i.val:=by
 ext j
 simp only [mem_image,mem_erase,mem_univ,and_true]
 constructor
 ·rintro ⟨k,hk,rfl⟩
  exact ⟨fun e=>hk (Subtype.ext e),k.2⟩
 ·rintro ⟨h,h'⟩
  exact ⟨⟨j,h'⟩,fun e=>h (congrArg Subtype.val e),rfl⟩
end qa.qe
namespace qa.qe
open qf
variable {w:ℝ}
lemma root100 (hw:0 < w):(w^100)^((1:ℝ)/100)=w:=by
 rw [←rpow_natCast_mul hw.le]
 norm_num
end qa.qe
namespace qa.qe
open qf
open qb
open scoped ComplexConjugate
variable {A:Finset ℂ}
lemma qgX {α β:Type*} {A:Finset α} {I:Finset β} (q:α→β→ Prop)
  {p:α→ℝ} (hp : ∀ a,0≤ p a) (h : ∀ a∈A, ∃ i∈I,q a i) :
  ∑ a∈A,p a ≤ ∑ i∈I, ∑ a∈A.filter (fun a=>q a i),p a:=by
 simp only [sum_filter]
 rw [sum_comm]
 refine sum_le_sum fun a ha => ?_
 obtain ⟨i,hi,he⟩:=h _ ha
 refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x=>if q a x then p a else 0) ?_ hi)
 exact fun _ _=>by split <;> simp [hp]
end qa.qe
namespace qa.qe
open qf
open qb
open scoped ComplexConjugate
lemma qiR (p z:ℝ):z/1024*p+z/1024*p=z/512*p:=by ring
end qa.qe
namespace qa.qe
open qf
open qb
open scoped ComplexConjugate
variable {D:Finset ℂ}
variable {x:ℂ}
variable {ι:Type} [DecidableEq ι] {I:Finset ι} {i:ι}
lemma qjS {α β:Type*} {D:Finset α} {I:Finset β} (q:α→β→ Prop)
  (h : ∀ x∈D, ∃ i∈I,q x i) :
  (D.card:ℝ) ≤ ∑ i∈I,((D.filter fun x=>q x i).card:ℝ):=by
 simpa only [sum_const,nsmul_eq_mul,mul_one] using
  qgX q (p:=fun _=>1) (fun _=>zero_le_one) h
end qa.qe
namespace qa.qe
open qf
open qb
open scoped ComplexConjugate
variable {D A:Finset ℂ}
variable {x:ℂ}
variable {ι:Type} [DecidableEq ι] {I:Finset ι} {i:ι}
variable {X:ℝ}
lemma vh {α β:Type*} {D:Finset α} {I:Finset β} (q:α→β→ Prop)
  (h : ∀ x∈D, ∃ i∈I,q x i)
  (hc : ∀ i∈I, ∀ A⊆D,(∀ x∈A,q x i)→(A.card:ℝ)≤ X) :
  (D.card:ℝ)≤ I.card*X:=by
 rw [←nsmul_eq_mul,←sum_const]
 exact (qjS q h).trans (sum_le_sum fun i hi =>
  hc i hi _ (filter_subset _ _) (fun _ h'=>(mem_filter.mp h').2))
end qa.qe
namespace qa.qe
open qf
open qb
open scoped ComplexConjugate
variable {D A:Finset ℂ}
variable {x y:ℂ}
lemma qaJ {α:Type*} {D:Finset α} (p q:α→ Prop)
  (h : ∀ s∈D,p s ∨ q s) {x y:ℝ}
  (h₁ : ∀ A⊆D,(∀ s∈A,p s)→(A.card:ℝ)≤ x)
  (h₂ : ∀ A⊆D,(∀ s∈A,q s)→(A.card:ℝ)≤ y) :
  (D.card:ℝ)≤ x+y:=by
 have hh:(D.card:ℝ)=((D.filter p).card:ℝ)+(D.filter (fun s => ¬p s)).card:=by
  rw [←Nat.cast_add,card_filter_add_card_filter_not]
 rw [hh]
 exact add_le_add (h₁ _ (filter_subset ..) fun _ hs=>(mem_filter.mp hs).2)
  (h₂ _ (filter_subset ..) fun _ hs=>(h _ (mem_filter.mp hs).1).resolve_left (mem_filter.mp hs).2)
end qa.qe
namespace qa.qe
open qf
open qb
open scoped ComplexConjugate
variable {D B:Finset ℂ}
variable {x y:ℂ}
lemma qlo {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {D:Finset α}
  {f:α→β} {g:α→γ} (h : ∀ x∈D, ∀ y∈D,f x=f y→ g x=g y) :
  (D.image g).card≤(D.image f).card:=by
 have hs:Set.SurjOn g ↑D ↑(D.image g):=by rw [coe_image]; exact Set.surjOn_image ..
 obtain ⟨B,hb,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn _ _ hs
 have hj:Set.InjOn f ↑B:=fun _ hx _ hy hh=>hi hx hy (h _ (hb hx) _ (hb hy) hh)
 rw [←he,card_image_of_injOn hi,←card_image_of_injOn hj]
 exact card_le_card (image_subset_image hb)
end qa.qe
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Small
open qb Local
variable {B u:ℝ} {x:ℂ} {ι:Type} [DecidableEq ι] {I:Finset ι} {i:ι}
variable {α:Type*} {L:Finset α} {q:α→ι→ Prop}
set_option maxHeartbeats 1800000 in
lemma crowded (hu:0 < u) (hi:0 < (I.card:ℝ))
  (h : ∀ i∈I,(L.card:ℝ)≤ u*((L.filter fun x=>q x i).card:ℝ)) :
  ∃ A⊆L,(L.card:ℝ)≤2*u*A.card ∧
   ∀ x∈A,(I.card:ℝ)/(2*u)≤(I.filter (q x)).card:=by
 let B:=fun x=>(I.card:ℝ)/(2*u)≤(I.filter (q x)).card
 refine ⟨L.filter B,filter_subset ..,?_,fun _ hx=>(mem_filter.mp hx).2⟩
 have hh:=sum_le_sum h
 rw [sum_const,nsmul_eq_mul,←mul_sum,←qg.qex L I q,
  ←sum_filter_add_sum_filter_not L B] at hh
 have hh₁ : ∑ x∈L.filter B,((I.filter (q x)).card:ℝ) ≤
   ((L.filter B).card:ℝ)*I.card:=by
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ _=>Nat.cast_le.mpr (card_filter_le _ _)
 have hh₂ : ∑ x∈L.filter (fun x => ¬ B x),((I.filter (q x)).card:ℝ) ≤
   (L.card:ℝ)*(I.card/(2*u)):=by
  refine (sum_le_card_nsmul _ _ _ (fun _ hx=>le_of_not_ge (mem_filter.mp hx).2) :
   ∑ x∈L.filter (fun x => ¬ B x),((I.filter (q x)).card:ℝ) ≤
    (L.filter (fun x => ¬ B x)).card • (I.card/(2*u))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)
 have he:=hh.trans (mul_le_mul_of_nonneg_left (add_le_add hh₁ hh₂) hu.le)
 field_simp at he
 linarith
end qa.Small
namespace qa.Small
open qb Local
variable {Y Z u v:ℝ} {x:ℂ}
lemma qdd {α:Type} [DecidableEq α] {X Y Z:Finset α}
  (hx:((X \ Y).card:ℝ)≤ u) (hy:((Y \ Z).card:ℝ)≤ v) :
  ((X \ Z).card:ℝ)≤ u+v:=by
 have h:X \ Z⊆(X \ Y) ∪ (Y \ Z):=by
  intro x hx
  obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp hx
  by_cases h:x∈Y
  · exact mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h,hn⟩))
  exact mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hm,h⟩))
 exact (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _))).trans
  (by rw [Nat.cast_add]; exact add_le_add hx hy)
end qa.Small
namespace qa.Small
open qb Local
variable {a:ℕ} {ι:Type} [DecidableEq ι] {O:Finset ι} {i:ι}
lemma qfu (ho:2*a≤ O.card) (p q:ι→ Prop)
  (hc : ∀ i∈O,p i ∨ q i) :
  ∃ D∈O.powersetCard a,(∀ i∈D,p i) ∨ (∀ i∈D,q i):=by
 by_cases h:a≤(O.filter p).card
 ·obtain ⟨D,hD,hd⟩:=exists_subset_card_eq h
  exact ⟨D,mem_powersetCard.mpr ⟨hD.trans (filter_subset ..),hd⟩,
   Or.inl (fun i hi=>(mem_filter.mp (hD hi)).2)⟩
 have h':a≤(O.filter fun i => ¬p i).card:=by
  have:=card_filter_add_card_filter_not (s:=O) p
  omega
 obtain ⟨D,hD,hd⟩:=exists_subset_card_eq h'
 refine ⟨D,mem_powersetCard.mpr ⟨hD.trans (filter_subset ..),hd⟩,Or.inr ?_⟩
 intro i hi
 obtain ⟨hi,hpi⟩:=mem_filter.mp (hD hi)
 exact (hc i hi).resolve_left hpi
end qa.Small
namespace qa.Small
open qb Local
variable {n a:ℕ} {ι:Type} [DecidableEq ι] {O:Finset ι}
lemma qgW (hn:O.card≤ n) (a:ℕ) :
  ((O.powersetCard a).card:ℝ)≤(2:ℝ)^n:=by
 have he:O.powersetCard a⊆O.powerset:=
  fun _ hx=>mem_powerset.mpr (mem_powersetCard.mp hx).1
 apply (Nat.cast_le.mpr (card_le_card he)).trans
 rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
 exact pow_le_pow_right₀ (by norm_num) hn
end qa.Small
namespace qa.Small
open qb Local
variable {W:Finset ℂ} {B:ℝ} {x:ℂ} {ι:Type} [DecidableEq ι] {I:Finset ι} {i:ι}
lemma qpu {α β:Type*} [DecidableEq β] {A:Finset α} {f:α→ι→β}
  (_hb:0≤ B) (h : ∀ i∈I,((A.image fun x=>f x i).card:ℝ)≤ B) :
  ((A.image fun x=>fun i:I=>f x i).card:ℝ)≤ B^I.card:=by
 let W (i:I):=A.image (fun x=>f x i)
 have he:(A.image fun x=>fun i:I=>f x i)⊆Fintype.piFinset W:=by
  intro x hx
  obtain ⟨x,hx',rfl⟩:=mem_image.mp hx
  exact Fintype.mem_piFinset.mpr fun _=>mem_image_of_mem _ hx'
 apply (Nat.cast_le.mpr (card_le_card he)).trans
 rw [Fintype.card_piFinset,Nat.cast_prod]
 apply (prod_le_prod (s:=univ) (f:=fun i:I=>((W i).card:ℝ)) (g:=fun _=>B) (fun _ _=>Nat.cast_nonneg _) (fun i _=>h i i.property)).trans
 rw [prod_const,card_univ,Fintype.card_coe]
end qa.Small
end
section
open Finset Real Filter
namespace qa.qu
variable {a:ℝ}
lemma grows (ha:0 < a) (t:ℝ) :
  ∀ᶠ x in atTop,t≤ exp (a*x):=
 (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
lemma jQ (a x:ℝ) (n:ℕ) :
  exp (a*x)^n=exp ((n*a)*x):=by rw [mul_assoc,exp_nat_mul]
lemma qiA (x y:ℝ) (n:ℕ):exp x^n≤ exp y ↔ (n:ℝ)*x≤ y:=by
 rw [←exp_nat_mul,exp_le_exp]
end qa.qu
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qt
open qb qa.qn
variable {t:ℂ}
open NumberField
open scoped nonZeroDivisors
namespace qbj
open qa.qg
namespace Wide
open qu
namespace qbl
namespace qbf
lemma stretch:Tendsto (fun t:ℝ=>100000000*t) atTop atTop:=
 tendsto_id.const_mul_atTop (by norm_num)
end qbf
end qbl
end Wide
end qbj
end qa.qt
end
end
end
end

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ a b:ℝ,1≤ a→0< b→∃ d:ℝ,0< d∧∀ᶠ t:ℝ in atTop,let R:=ℝ;let S:=ℂ × ℂ;let D:=Finset ℂ;let T:=Finset S;let e:=exp;let x:=100000000*t;let H:=e (e (150*t));let N:=e (e (200*t));∀ (P:D) (C:R),let n:R:=P.card;1≤ C→ H≤ n→(∀ (U:D) (E:T),E⊆U ×ˢ U→∀ (G:T) (t m:R),2≤ t→ t≤ m→ U.card≤ m*t→ E.card≤ m^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=> g.1*p.1+g.2=p.2).card:R))→(G.card:R)*t^2≤ C*m*E.card)→ let q:=e (0.001*x);let f (u v:S):=let a:=(v.2-v.1)/(u.2-u.1);let c:R:=(P.filter fun z=> a*z+(v.1-a*u.1)∈P).card;‖a‖=1∧H^2≤ c∧c≤ n/H^2;(∀ E⊆P ×ˢ P,n^2≤2*q*q^2*E.card→(∀ B:T→ R→ Prop,(∀ U V:Finset ℂ,B (U ×ˢ V) 1)→ B ∅ 0→(∀ A D i j,B A i→ B D j→ Disjoint A D→ B (A∪D) (i+j))→(∀ A i j,B A i→ i≤ j→ B A j)→ B E N)→∃ A:Finset (S × S),(∀ z∈A,z.1∈E∧z.2∈E∧z.1∈P.offDiag∧z.2∈P.offDiag∧dist z.1.1 z.1.2=dist z.2.1 z.2.2∧f z.1 z.2∧f z.1 z.2.swap)∧C*log (2*n)*n^3/e (0.7*x)< A.card)→∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(∀ z∈P,z∈K)→ let L:=IsDedekindDomain.HeightOneSpectrum (𝓞 K);let p (i:L):R:=ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring);(Module.finrank ℚ K:R)≤ t^3→ let u (z:ℂ):K:=if h:z∈K then ⟨z,h⟩ else 0;let f (s:S) (i:L):=i.valuation K (u (1*s.2+0)-u (1*s.1+0));∀ E⊆P.offDiag,∀ w:R,0< w→ let g (w r:R):=∀ U⊆P,∀ A⊆E,let m:R:=U.card;(A⊆U ×ˢ U→(A.card:R)≤ w*m*(m+n/r))∧((∀ s∈A,s.1∈U∨s.2∈U)→(A.card:R)≤2*w*n*(m+n/r));g (2*w) (e (e (100*t)/3))→ g (2*e 13*e (20*t)*w) (e (e (110*t)))→∀ I:Finset L,(I.card:R)≤ e (e (200*t))→(∀ i∈I,p i≤ e (e (100*t)))→(∀ i∈I,((E.image fun s=> f s i).card:R)≤ e (120*t))→(∀ i∈I,p i≤ e (a*x))→∃ A⊆E,((E\A).card:R)≤ e (-d*t)*w*n^2∧((A.image fun s (i:I)=> f s i).card:R)≤ e (e (b*t))

def H2 : Prop :=
  ∀ ξ:ℝ,0<ξ→∀ m:ℕ,2≤ m→∃ a:ℝ,1≤ a∧∀ᶠ t:ℝ in atTop,let R:=ℝ;let S:=ℂ × ℂ;let D:=Finset ℂ;let T:=Finset S;let e:=exp;let x:=100000000*t;let H:=e (e (150*t));let N:=e (e (200*t));∀ (P:D) (C:R),let n:R:=P.card;1≤ C→ H≤ n→(∀ (U:D) (E:T),E⊆U ×ˢ U→∀ (G:T) (t m:R),2≤ t→ t≤ m→ U.card≤ m*t→ E.card≤ m^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=> g.1*p.1+g.2=p.2).card:R))→(G.card:R)*t^2≤ C*m*E.card)→ let q:=e (0.001*x);let f (u v:S):=let a:=(v.2-v.1)/(u.2-u.1);let c:R:=(P.filter fun z=> a*z+(v.1-a*u.1)∈P).card;‖a‖=1∧H^2≤ c∧c≤ n/H^2;(∀ E⊆P ×ˢ P,n^2≤2*q*q^2*E.card→(∀ B:T→ R→ Prop,(∀ U V:Finset ℂ,B (U ×ˢ V) 1)→ B ∅ 0→(∀ A D i j,B A i→ B D j→ Disjoint A D→ B (A∪D) (i+j))→(∀ A i j,B A i→ i≤ j→ B A j)→ B E N)→∃ A:Finset (S × S),(∀ z∈A,z.1∈E∧z.2∈E∧z.1∈P.offDiag∧z.2∈P.offDiag∧dist z.1.1 z.1.2=dist z.2.1 z.2.2∧f z.1 z.2∧f z.1 z.2.swap)∧C*log (2*n)*n^3/e (0.7*x)< A.card)→∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(∀ z∈P,z∈K)→ let L:=IsDedekindDomain.HeightOneSpectrum (𝓞 K);let p (i:L):R:=ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring);let V (i:L):=i.valuation K;let O (i:L):=(V i).valuationSubring;let z (i:L) (a:K):=if h:V i a≤1 then IsLocalRing.residue (O i) (⟨a,h⟩:O i) else 0;∀ I:Finset L,(I.card:R)≤ N→(∀ i∈I,e (a*x)≤ p i)→ let M:=e (e (110*t));let Z:=e (400000000*t);∃ B⊆P,((P\B).card:R)≤193*n/e (100000*t)∧∃ (g:L→ Bool→ℂ→ K) (u:L→ Bool→ℂ),(∀ i b,u i b≠0∧∀ c∈P,∀ d∈P,((g i b c-g i b d:K):ℂ)=u i b*(if b then conj (c-d) else c-d))∧(∀ i∈I,∀ c∈B,∀ b,V i (g i b c)≤1)∧let f i b c:=z i (g i b c);let h (D:Finset ℂ) i b:=∀ c∈D,∀ d∈D,f i b c=f i b d;let W:=n*Z^500;(∀ i∈I,∀ b,∀ D⊆B,h D i b→(D.card:R)*min (p i) M≤ W)∧∃ J:Finset R,(J.card:R)≤ e (ξ*t)∧let A (r:R):=I.filter fun i=> r^100≤ p i∧p i≤ r^200∧p i≤ M;(∀ r∈J,1≤ r∧(∀ U⊆A r,U.card≤ m→ Set.InjOn p ↑U→∀ D⊆B,(∀ i∈U,∃ b,h D i b)→(D.card:R)*min (∏ i∈U,p i) M≤ W)∧∀ i∈A r,∀ D⊆B,(∀ b,h D i b)→(D.card:R)*(p i*Z^2)≤ n)∧∀ i∈I,p i< M→∃ r∈J,i∈A r

def H3 : Prop :=
  ∀ b:ℝ,0< b→∃ ξ:ℝ,0<ξ∧∃ m:ℕ,2≤ m∧∀ᶠ t:ℝ in atTop,let R:=ℝ;let S:=ℂ × ℂ;let D:=Finset ℂ;let T:=Finset S;let e:=exp;∀ P:D,let n:R:=P.card;∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(∀ z∈P,z∈K)→ let L:=IsDedekindDomain.HeightOneSpectrum (𝓞 K);let p (i:L):R:=ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring);(Module.finrank ℚ K:R)≤ t^3→ let u (z:ℂ):K:=if h:z∈K then ⟨z,h⟩ else 0;let f (s:S) (i:L):=i.valuation K (u (1*s.2+0)-u (1*s.1+0));∀ E⊆P.offDiag,∀ w:R,0< w→ let g (w r:R):=∀ U⊆P,∀ A⊆E,let m:R:=U.card;(A⊆U ×ˢ U→(A.card:R)≤ w*m*(m+n/r))∧((∀ s∈A,s.1∈U∨s.2∈U)→(A.card:R)≤2*w*n*(m+n/r));g (2*w) (e (e (100*t)/3))→ g (2*e 13*e (20*t)*w) (e (e (110*t)))→∀ I:Finset L,(I.card:R)≤ e (e (200*t))→(∀ i∈I,p i≤ e (e (100*t)))→(∀ i∈I,((E.image fun s=> f s i).card:R)≤ e (120*t))→ let V (i:L):=i.valuation K;let O (i:L):=(V i).valuationSubring;let z (i:L) (a:K):=if h:V i a≤1 then IsLocalRing.residue (O i) (⟨a,h⟩:O i) else 0;let M:=e (e (110*t));let Z:=e (400000000*t);(∃ B⊆P,((P\B).card:R)≤193*n/e (100000*t)∧∃ (g:L→ Bool→ℂ→ K) (u:L→ Bool→ℂ),(∀ i b,u i b≠0∧∀ c∈P,∀ d∈P,((g i b c-g i b d:K):ℂ)=u i b*(if b then conj (c-d) else c-d))∧(∀ i∈I,∀ c∈B,∀ b,V i (g i b c)≤1)∧let f i b c:=z i (g i b c);let h (D:Finset ℂ) i b:=∀ c∈D,∀ d∈D,f i b c=f i b d;let W:=n*Z^500;(∀ i∈I,∀ b,∀ D⊆B,h D i b→(D.card:R)*min (p i) M≤ W)∧∃ J:Finset R,(J.card:R)≤ e (ξ*t)∧let A (r:R):=I.filter fun i=> r^100≤ p i∧p i≤ r^200∧p i≤ M;(∀ r∈J,1≤ r∧(∀ U⊆A r,U.card≤ m→ Set.InjOn p ↑U→∀ D⊆B,(∀ i∈U,∃ b,h D i b)→(D.card:R)*min (∏ i∈U,p i) M≤ W)∧∀ i∈A r,∀ D⊆B,(∀ b,h D i b)→(D.card:R)*(p i*Z^2)≤ n)∧∀ i∈I,p i< M→∃ r∈J,i∈A r)→∃ A⊆E,((E\A).card:R)≤ e (-100*t)*w*n^2∧∀ B⊆A,∀ x:R,(∀ s∈B,dist s.1 s.2=x)→((B.image fun s (i:I)=> f s i).card:R)≤ e (e (b*t))

def H4 : Prop :=
  ∀ a b:ℝ,0< a→0< b→∃ d:ℝ,0< d∧∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ) (E A B:Finset (ℂ × ℂ)) (w:ℝ),0< w→ A⊆E→ B⊆E→((E\A).card:ℝ)≤ exp (-a*t)*w*P.card^2→((E\B).card:ℝ)≤ exp (-100*t)*w*P.card^2→∀ (L:Type) (I J K:Finset L),I⊆J∪K→∀ f:ℂ × ℂ→ L→ WithZero (Multiplicative ℤ),let g (D:Finset (ℂ × ℂ)) (X:Finset L):ℝ:=(D.image fun s (i:X)=> f s i).card;g A J≤ exp (exp (b/2*t))→(∀ S⊆B,∀ x:ℝ,(∀ s∈S,dist s.1 s.2=x)→ g S K≤ exp (exp (b/2*t)))→((E\(A∩B)).card:ℝ)≤ exp (-d*t)*w*P.card^2∧∀ S⊆A∩B,∀ x:ℝ,(∀ s∈S,dist s.1 s.2=x)→ g S I≤ exp (exp (b*t))

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hs hc hl hj b hb
  suffices h : 0 < b/2 by
    obtain ⟨ξ,hξ,m,hm,large⟩ := hl _ h
    obtain ⟨a,ha,classes⟩ := hc _ hξ _ hm
    obtain ⟨y,hy,small⟩ := hs a _ ha h
    obtain ⟨d,hd,join⟩ := hj _ _ hy hb
    refine ⟨d,hd,?_⟩
    filter_upwards [large,classes,small,join] with t hL hC hS hJ
    dsimp only
    intro P C hc' hn hsp hr K nf hst hmem hdim E he w hw hu hv I hi hp hf
    let p (i:IsDedekindDomain.HeightOneSpectrum (𝓞 K)):ℝ :=
      ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring)
    let J := I.filter fun i => p i ≤ exp (a*(100000000*t))
    let U := I \ J
    have hji : J ⊆ I := filter_subset _ _
    have hui : U ⊆ I := sdiff_subset
    have hhi : ∀ i∈U,exp (a*(100000000*t)) ≤ p i := fun i h =>
      le_of_not_ge fun hh => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hui h,hh⟩)
    have hjc := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hji)
    have huc := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hui)
    obtain ⟨A,ha,hca,hsa⟩ := hS P C hc' hn hsp hr K hst hmem hdim E he w hw hu hv J
      (hjc.trans hi) (fun i h => hp _ (hji h)) (fun i h => hf _ (hji h)) (fun _ h => (mem_filter.mp h).2)
    have cc := hC P C hc' hn hsp hr K hst hmem U (huc.trans hi) hhi
    obtain ⟨B,hb,hcb,hsb⟩ := hL P K hst hmem hdim E he w hw hu hv U (huc.trans hi)
      (fun i h => hp _ (hui h)) (fun i h => hf _ (hui h)) cc
    let u (z:ℂ) : K := if h:z∈K then ⟨z,h⟩ else 0
    have hh := hJ P E A B w hw ha hb hca hcb _ I J U (by unfold U; grind)
      (fun s i => i.valuation K (u (1*s.2+0)-u (1*s.1+0))) hsa hsb
    exact ⟨A∩B,inter_subset_left.trans ha,hh⟩
  exact half_pos hb
end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
