import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1
import Mathlib
noncomputable section
open scoped Classical
/-! 基于 Liam Price Planar89，Apache-2.0，源版本 f5db245c234921822d8802248827f43d5d5d87d5。 -/
open Filter Finset Real NumberField EuclideanGeometry NumberField.hermiteTheorem
open scoped Pointwise ComplexConjugate nonZeroDivisors
section
variable [Fact (∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G, ‖g.1‖ = 1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card)]
section
section
open Finset
namespace qa
variable {α β:Type} [DecidableEq β]
def qU (S:Finset α) (f:α→β):Finset (α × α):=
 (S ×ˢ S).filter fun z=>f z.1=f z.2
lemma qH {S:Finset α} {f:α→β} {z:α × α} :
  z∈qU S f ↔ z.1∈S∧z.2∈S∧f z.1=f z.2:=by
 simp only [qU,mem_filter,mem_product,and_assoc]
section Distances
variable {X:Type} [MetricSpace X]
def lengthOf (p:X × X):ℝ:=dist p.1 p.2
end Distances
end qa
end
section
open Finset
open scoped ComplexConjugate
namespace qa
abbrev qf:=ℂ × ℂ
abbrev qn:=qf × qf
def vec (p:qf):ℂ:=p.2 - p.1
@[simp] theorem qbb (p:qf) : ‖vec p‖ = lengthOf p:=
 (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma qbo {P:Finset ℂ} {p:qf} (hp:p∈P.offDiag):vec p≠0:=
 sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
structure qc where
 u:ℂ
 v:ℂ
 deriving DecidableEq
namespace qc
def act (g:qc) (z:ℂ):ℂ:=g.u*z+g.v
def domain (P:Finset ℂ) (g:qc):Finset ℂ:=
 P.filter fun z=>g.act z∈P
def k (P:Finset ℂ) (g:qc):ℕ:=(domain P g).card
lemma jE {P:Finset ℂ} {g:qc} {z:ℂ} :
  z∈domain P g ↔ z∈P∧g.act z∈P:=mem_filter
lemma k_le (P:Finset ℂ) (g:qc):k P g≤ P.card:=
 card_le_card (filter_subset ..)
def ofPair (z:qn):qc:=
 ⟨vec z.2/vec z.1,z.2.1 - (vec z.2/vec z.1)*z.1.1⟩
lemma first (z:qn):(ofPair z).act z.1.1=z.2.1:=by
 unfold act ofPair
 simp
lemma second {z:qn} (h:vec z.1≠0):(ofPair z).act z.1.2=z.2.2:=by
 have he:=div_mul_cancel₀ (vec z.2) h
 change vec z.2/vec z.1*z.1.2+(z.2.1 - vec z.2/vec z.1*z.1.1)=_
 unfold vec at he ⊢
 linear_combination he
lemma unit {P:Finset ℂ} {z:qn} (h:z∈qU P.offDiag lengthOf) :
  ‖(ofPair z).u‖ = 1:=by
 obtain ⟨h₁,h₂,e⟩:=qH.mp h
 have hp:lengthOf z.1≠0:=by rw [←qbb]; exact norm_ne_zero_iff.mpr (qbo h₁)
 change ‖vec z.2/vec z.1‖ = 1
 rw [norm_div,qbb,qbb, ←e,div_self hp]
lemma qfv (P:Finset ℂ) (G:Finset qc) (u:ℂ)
  (hu : ∀ g∈G,g.u=u) : ∑ g∈G,k P g≤ P.card^2:=by
 unfold k
 rw [←card_sigma,sq, ←card_product]
 apply card_le_card_of_injOn (fun x:Σ _g:qc,ℂ=>(x.2,x.1.act x.2))
 ·intro x hx
  exact mem_product.mpr (jE.mp (mem_sigma.mp hx).2)
 ·rintro ⟨g,x⟩ hx ⟨h,y⟩ hy e
  change (x,g.act x)=(y,h.act y) at e
  obtain ⟨rfl,ev⟩:=Prod.mk.inj e
  have eu:=(hu g (mem_sigma.mp hx).1).trans (hu h (mem_sigma.mp hy).1).symm
  unfold act at ev
  rw [eu] at ev
  have egh:g=h:=by
   cases g
   cases h
   exact (qc.mk.injEq _ _ _ _).mpr ⟨eu,add_left_cancel ev⟩
  subst h
  rfl
end qc
end qa
end
section
open Finset
namespace qa.qc
def vY (E:Finset qf) (g:qc):=E.filter fun a=>g.act a.1=a.2
def pop (E:Finset qf) (g:qc):ℝ:=(vY E g).card
def mass (P:Finset ℂ) (g:qc):ℝ:=k P g
@[simp] theorem vH {E:Finset qf} {g:qc} {a:qf} :
  a∈vY E g ↔ a∈E∧g.act a.1=a.2:=mem_filter
lemma qjN (P:Finset ℂ) (g:qc):mass P g≤(P.card:ℝ):=Nat.cast_le.mpr (k_le ..)
lemma qti (P:Finset ℂ) (g:qc):pop (P ×ˢ P) g=mass P g:=by
 have he:vY (P ×ˢ P) g=(domain P g).image (fun x=>(x,g.act x)):=by
  ext a
  simp only [vH,mem_product,mem_image,jE]
  constructor
  ·rintro ⟨⟨hx,hy⟩,ha⟩
   exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  ·rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,card_image_of_injective _ (fun x y h=>congrArg Prod.fst h)]
 rfl
def vS (C:ℝ):Prop:=
 ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset qc) (t N:ℝ),
  2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.u‖ = 1)→(∀ g∈G,t≤ pop E g) →
  (G.card:ℝ)*t^2≤ C*N*E.card
lemma qvq (h :
  ∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.1‖ = 1) →
  (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ)) →
  (G.card:ℝ)*t^2≤ C*N*E.card) : ∃ C:ℝ,1≤ C∧vS C:=by
 obtain ⟨C,hC,h⟩:=h
 refine ⟨C,hC,?_⟩
 intro P E hE G t N ht hn hp he hu hg
 let f (g:qc):=(g.u,g.v)
 have inj:Function.Injective f:=by
  rintro ⟨u,v⟩ ⟨u',v'⟩ e
  cases (Prod.mk.inj e).1
  cases (Prod.mk.inj e).2
  rfl
 rw [←card_image_of_injective G inj]
 apply h P E hE _ t N ht hn hp he
 ·intro g hmem
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hmem
  exact hu a ha
 intro g hmem
 obtain ⟨a,ha,rfl⟩:=mem_image.mp hmem
 exact hg a ha
lemma qvp : ∃ C:ℝ,1≤ C∧vS C:=by
 exact qvq (Fact.out : ∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G, ‖g.1‖ = 1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card)
end qa.qc
end
section
open Filter Finset Real NumberField
open scoped ComplexConjugate nonZeroDivisors
namespace qa
def L (n:ℕ):ℝ:=Real.log (2*(n:ℝ))
def ratio (P:Finset ℂ):ℝ:=
 (distinctDistances P:ℝ)*Real.sqrt (L P.card)/P.card
structure qb where
 K:Subfield ℂ
 [nf:NumberField K]
 stable : ∀ z∈K,conj z∈K
instance (F:qb):NumberField F.K:=F.nf
def qb.degree (F:qb):ℕ:=Module.finrank ℚ F.K
structure qey (P:Finset ℂ) (F:qb) where
 u:ℂ
 v:ℂ
 hu:u≠0
 image : ∀ z∈P,u*z+v∈F.K
structure qak (P:Finset ℂ) (F:qb) (T:ℝ) extends qey P F where
 lattice:FractionalIdeal (𝓞 F.K)⁰ F.K
 nonzero:lattice≠0
 R:(F.K →+* ℂ)→ℝ
 pos : ∀ σ,0 < R σ
 paired : ∀ σ τ,(∀ z,τ z=conj (σ z))→ R σ=R τ
 discr:Real.log |(NumberField.discr F.K:ℝ)| ≤ T
 volume:(∏ σ,R σ)≤(P.card:ℝ)*Real.exp T*(FractionalIdeal.absNorm lattice:ℝ)
 bounded : ∀ z (hz:z∈P) (σ:F.K →+* ℂ), ‖σ ⟨u*z+v,image z hz⟩‖ ≤ R σ
 clears : ∀ z (hz:z∈P), ∃ m:ℕ,1≤ m∧(m:ℝ)≤ Real.exp T ∧
  (m:F.K)*(⟨u*z+v,image z hz⟩:F.K)∈lattice
def InBox (P:Finset ℂ) (T d:ℝ):Prop:=
 ∃ F:qb,(F.degree:ℝ)≤ d∧Nonempty (qak P F T)
lemma InBox.mono {P:Finset ℂ} {T T' d d':ℝ} (h:InBox P T d)
  (ht:T≤ T') (hd:d≤ d'):InBox P T' d':=by
 obtain ⟨F,hF,⟨b⟩⟩:=h
 refine ⟨F,hF.trans hd,⟨{ b with discr:=b.discr.trans ht,volume:=?_,clears:=?_ }⟩⟩
 ·apply b.volume.trans
  have hn:0≤(FractionalIdeal.absNorm b.lattice:ℝ):=by
   exact_mod_cast FractionalIdeal.absNorm_nonneg b.lattice
  exact mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Nat.cast_nonneg _)) hn
 ·intro z hz
  obtain ⟨m,hm,hmt,hz'⟩:=b.clears z hz
  exact ⟨m,hm,hmt.trans (Real.exp_le_exp.mpr ht),hz'⟩
end qa
end
section
open Finset
namespace qa.qc
section Sum
variable {α:Type} {G:Finset α} {f:α→ℝ} {A l u:ℝ}
set_option maxHeartbeats 1800000 in
lemma qoW (ha:0≤ A) (hl:0 < l)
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
  ·simpa [he] using ha
  exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
 obtain ⟨h₁,h₂⟩:=qoW ha hl h' m
  (fun g hh=>⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
 exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity:0≤4*A)).trans_eq
  (by ring)),h₂⟩
end Sum
variable {C:ℝ} {G:Finset qc} {P:Finset ℂ} {l u:ℝ}
lemma vS.qpN (hC:vS C) (hc:0≤ C)
  (hu : ∀ g∈G, ‖g.u‖ = 1) (hl:2≤ l) (hlu:l≤ u)
  (hg : ∀ g∈G,l≤ mass P g∧mass P g≤ u) :
  (∑ g∈G,mass P g^2)≤8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
   (∑ g∈G,mass P g)*l≤4*(C*P.card^3):=by
 apply dyadic (by positivity) (by linarith:0 < l) hlu _ hg
 intro H hH t ht _ hG
 obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
 ·simp only [he,card_empty,Nat.cast_zero,zero_mul]
  positivity
 have ht':1≤ t:=by linarith
 have hh:=hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
  ((hG g hg').trans (qjN ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
  (by rw [card_product,Nat.cast_mul,sq]) (fun _ h=>hu _ (hH h))
  (fun g h=>(hG g h).trans_eq (qti P g).symm)
 rw [card_product,Nat.cast_mul] at hh
 exact hh.trans_eq (by ring)
abbrev all (P:Finset ℂ):=qU P.offDiag lengthOf
def left (z:qn):=(z.1.1,z.2.1)
def right (z:qn):=(z.1.2,z.2.2)
variable {P:Finset ℂ}
lemma qfJ {z:qn} (h:z∈all P) :
  left z∈vY (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qH.mp h
 exact vH.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩
lemma qgx {z:qn} (h:z∈all P) :
  right z∈vY (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qH.mp h
 exact vH.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
  second (qbo h₁)⟩
end qa.qc
end
section
open Real
namespace qa
structure Cap (x a:ℝ):Prop where
 nonneg:0≤ x
 le:x≤ exp a
namespace Cap
variable {x y a b:ℝ}
lemma mono (h:Cap x a) (ha:a≤ b):Cap x b:=⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
abbrev _root_.pCa:=@qa.Cap.mono
lemma lt (h:Cap x a) (ha:a < b):x < exp b:=h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:=@qa.Cap.lt
lemma out (h:Cap x a) (ha:a≤ b):x≤ exp b:=(h.mono ha).le
abbrev _root_.pCb:=@qa.Cap.out
lemma unit (x:ℝ):Cap (exp x) x:=⟨(exp_pos x).le,le_rfl⟩
abbrev _root_.pCe:=@qa.Cap.unit
lemma one:Cap 1 0:=⟨zero_le_one,by simp⟩
abbrev _root_.pCd:=@qa.Cap.one
lemma small (hx:0≤ x) (hx':x≤10^24):Cap x 100:=by
 refine ⟨hx,hx'.trans ?_⟩
 calc
  (10:ℝ)^24≤2^100:=by norm_num
  _≤ exp 1^100:=pow_le_pow_left₀ (by norm_num)
   (by linarith [Real.exp_one_gt_d9]) _
  _=exp 100:=by rw [←Real.exp_nat_mul];norm_num
abbrev _root_.pCm:=@qa.Cap.small
lemma mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b):=
 ⟨mul_nonneg hx.nonneg hy.nonneg,(mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
  (exp_add _ _).symm⟩
abbrev _root_.pCj:=@qa.Cap.mul
lemma pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a):=
 ⟨pow_nonneg hx.nonneg _,(pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi:=@qa.Cap.pow
lemma neg (a:ℝ):Cap (exp a)⁻¹ (-a):=by rw [←exp_neg];exact unit _
abbrev _root_.pCf:=@qa.Cap.neg
lemma div (hx:Cap x a) (b:ℝ):Cap (x/exp b) (a-b):=by
 rw [div_eq_mul_inv,sub_eq_add_neg]
 exact hx.mul (neg b)
abbrev _root_.pCg:=@qa.Cap.div
lemma vV (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [←Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:=@qa.Cap.vV
lemma sqrt (hx:Cap x a):Cap (√x) (a/2):=
 ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:=@qa.Cap.sqrt
lemma add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):=by
 refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
 apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
 rw [←mul_two,Real.exp_add]
 exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
abbrev _root_.pCl:=@qa.Cap.add
lemma ceil (hx:Cap x a) (ha:0≤ a):Cap (⌈x⌉₊:ℝ) (a+1):=by
 have h:=hx.add one
 rw [max_eq_left ha] at h
 exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end Cap
end qa
end
section
open Finset
open scoped Pointwise
namespace qa.qg
open Module MeasureTheory Metric
variable {α V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S:Finset α} {f:α→ V} {R r:ℝ}
set_option maxHeartbeats 1800000 in
lemma packing (hr:0 < r) (hrR:r≤ R)
  (hf : ∀ i∈S, ‖f i‖ ≤ R)
  (hs:(↑S:Set α).Pairwise (fun i j=>r≤ dist (f i) (f j))) :
  (S.card:ℝ)≤(6*R/r)^finrank ℝ V:=by
 let:=FiniteDimensional.proper ℝ V
 let:MeasurableSpace V:=borel V
 let:BorelSpace V:=⟨rfl⟩
 let μ:Measure V:=Measure.addHaar
 let B:=fun i=>closedBall (f i) (r/3)
 have hd:(↑S:Set α).PairwiseDisjoint B:=by
  intro i hi j hj hn
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  have h₃:=mem_closedBall.mp h₁
  have h₄:=mem_closedBall.mp h₂
  linarith [dist_triangle_left (f i) (f j) x,dist_comm x (f i),dist_comm x (f j),
   hs hi hj hn]
 have hc:(⋃ i∈S,B i)⊆closedBall 0 (2*R):=by
  apply Set.iUnion₂_subset
  intro i hi
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  linarith [hf i hi]
 have h:=measureReal_mono (μ:=μ) hc (isCompact_closedBall _ _).measure_lt_top.ne
 rw [measureReal_biUnion_finset hd (fun _ _=>measurableSet_closedBall)
   (fun _ _=>(isCompact_closedBall _ _).measure_lt_top.ne)] at h
 have hR:=hr.trans_le hrR
 simp only [B,Measure.addHaar_real_closedBall μ _ (show 0≤ r/3 by positivity),
  Measure.addHaar_real_closedBall μ _ (show 0≤2*R by positivity),sum_const,nsmul_eq_mul] at h
 have hp:0 < μ.real (ball 0 1):=by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne'
   ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
 rw [←mul_assoc] at h
 have ht:=le_of_mul_le_mul_right h hp
 rw [show 6*R/r=2*R/(r/3) by ring,div_pow,le_div_iff₀ (by positivity)]
 exact ht
set_option maxHeartbeats 1800000 in
lemma qpE [DecidableEq α] {X:Type} [PseudoMetricSpace X] (S:Finset α)
  (f:α→ X) (hr:0 < r) :
  ∃ B⊆S,(↑B:Set α).Pairwise (fun i j=>r≤ dist (f i) (f j)) ∧
   ∀ i∈S, ∃ j∈B,dist (f i) (f j) < r:=by
 let D:=fun i j=>r≤ dist (f i) (f j)
 let E:=S.powerset.filter fun B:Finset α=>(↑B:Set α).Pairwise D
 have h₀:E.Nonempty:=⟨∅,by simp [E]⟩
 obtain ⟨B,hB,hmax⟩:=exists_max_image E card h₀
 obtain ⟨hB,hD⟩:=mem_filter.mp hB
 have hb:=mem_powerset.mp hB
 refine ⟨B,hb,hD,?_⟩
 intro i hi
 by_contra! hn
 have he:i ∉ B:=fun h=>hr.not_ge ((hn i h).trans_eq (dist_self _))
 have hi':insert i B∈E:=by
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (insert_subset hi hb),?_⟩
  have:Std.Symm D:=⟨fun a b ha=>by unfold D at ha ⊢; rwa [dist_comm]⟩
  rw [coe_insert,Set.pairwise_insert_of_symm]
  exact ⟨hD,fun j hj _=>hn j hj⟩
 have hlt:=hmax _ hi'
 rw [card_insert_of_notMem he] at hlt
 omega
lemma qew [DecidableEq α] (S:Finset α) (f:α→ V) {m:ℕ}
  (hr:0 < r) (hrR:r≤ R) (hf : ∀ i∈S, ‖f i‖ ≤ R)
  (hm : ∀ j∈S,(S.filter fun i=>dist (f i) (f j) < r).card≤ m) :
  (S.card:ℝ)≤(6*R/r)^finrank ℝ V*m:=by
 obtain ⟨B,hb,hsep,hcov⟩:=qpE S f hr
 let F:=fun j=>S.filter fun i=>dist (f i) (f j) < r
 have hs:S⊆B.biUnion F:=by
  intro i hi
  obtain ⟨j,hj,h⟩:=hcov i hi
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩
 have h₀:=(card_le_card hs).trans (card_biUnion_le_card_mul B F m (fun j h=>hm j (hb h)))
 have h₁:=Nat.cast_le (α:=ℝ) |>.mpr h₀
 rw [Nat.cast_mul] at h₁
 exact h₁.trans (mul_le_mul_of_nonneg_right
  (packing hr hrR (fun i h=>hf i (hb h)) hsep) (Nat.cast_nonneg _))
end qa.qg
namespace qa.qg
open Module
variable {G V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A:Finset G} {f:G→ V}
def space (f:G→ V) (A:Finset G):=
 Submodule.span ℝ (f '' (↑A:Set G))
omit [FiniteDimensional ℝ V] in
lemma qcH (f:G→ V) {a:G} (ha:a∈A):f a∈space f A:=
 Submodule.subset_span ⟨a,ha,rfl⟩
omit [FiniteDimensional ℝ V] in
lemma qgL (f:G→ V) {B:Finset G} (h:A⊆B) :
  space f A≤ space f B:=
 Submodule.span_mono (Set.image_mono h)
omit [FiniteDimensional ℝ V] in
lemma qbg {W:Submodule ℝ V} (h : ∀ a∈A,f a∈W):space f A≤ W:=
 Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩; exact h _ ha)
variable [DecidableEq G]
omit [FiniteDimensional ℝ V] in
lemma qlk (f:G→ V) (A:Finset G) (a:G) :
  space f (insert a A)=space f A ⊔ ℝ ∙ f a:=by
 unfold space
 rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
set_option maxHeartbeats 1800000 in
lemma qvz (h:0 < finrank ℝ (space f A)) :
  ∃ v∈A, ∃ B⊆A,f v ∉ space f B ∧
   finrank ℝ (space f B)+1=finrank ℝ (space f A) ∧
   (∀ a∈B, ‖f a‖ ≤ ‖f v‖) ∧
   ∀ x∈A, ‖f x‖ < ‖f v‖ → f x∈space f B:=by
 let E:=A.powerset.filter fun B=>space f B=space f A
 let g:=fun x=>1 + ‖f x‖
 obtain ⟨S,hS,hmin⟩:=exists_min_image E (fun B => ∑ a∈B,g a)
  (show E.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩)
 obtain ⟨hs,he⟩:=mem_filter.mp hS
 have hs':=mem_powerset.mp hs
 have hn:S.Nonempty:=by
  by_contra! h'
  rw [←he,h'] at h
  rw [space,Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot] at h
  omega
 obtain ⟨v,hv,hmax⟩:=exists_max_image S (fun a => ‖f a‖) hn
 let B:=S.erase v
 have hb:B⊆A:=(erase_subset _ _).trans hs'
 have hS:space f B ⊔ ℝ ∙ f v=space f A:=by
  rw [←qlk,show insert v B=S from insert_erase hv,he]
 have hsum : ∑ i∈S,g i=g v + ∑ i∈B,g i:=(add_sum_erase _ _ hv).symm
 have hv':f v ∉ space f B:=by
  intro ht
  rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)] at hS
  have e:=hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb,hS⟩)
  rw [hsum] at e
  have hg:0 < g v:=by unfold g; positivity
  linarith
 have hr:finrank ℝ (space f B)+1=finrank ℝ (space f A):=by
  rw [←hS,Submodule.finrank_sup_span_singleton hv']
 refine ⟨v,hs' hv,B,hb,hv',hr,fun a ha=>hmax _ (mem_erase.mp ha).2,?_⟩
 intro x hx hlt
 by_contra ht
 have hxb:x ∉ B:=fun hx=>ht (qcH f hx)
 have hx':insert x B⊆A:=insert_subset hx hb
 have he':space f (insert x B)=space f A:=by
  apply Submodule.eq_of_le_of_finrank_le (qgL f hx')
  rw [qlk,Submodule.finrank_sup_span_singleton ht,hr]
 have hcmp:=hmin (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr hx',he'⟩)
 rw [hsum,sum_insert hxb] at hcmp
 unfold g at hcmp
 linarith
end qa.qg
namespace qa.qg
open Module
variable {G V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A:Finset G} {f:G→ V}
variable [AddCommGroup G] [DecidableEq G] {R r:ℝ}
structure Phase (f:G→ V):Prop where
 zero:f 0=0
 norm : ∀ x, ‖f x‖ ≤ 4
 add : ∀ a b, ‖f a+f b‖ ≤ 1→ f (a+b)=f a+f b
 sub : ∀ a b, ‖f a - f b‖ ≤ 1→ f (a-b)=f a - f b
lemma cluster (hr:0 < r) (hrR:r≤ R)
  (hA : ∀ i∈A, ‖f i‖ ≤ R) {B:Finset G}
  (hB : ∀ a b,a∈A→ b∈A → ‖f a - f b‖ < r→ a-b∈B) :
  (A.card:ℝ)≤(6*R/r)^finrank ℝ (space f A)*B.card:=by
 let F:G→ space f A:=fun a=>if h:a∈A then ⟨f a,qcH f h⟩ else 0
 have he (a) (h:a∈A):(F a:V)=f a:=by simp [F,h]
 apply qew A F hr hrR
 ·intro a ha
  change ‖(F a:V)‖ ≤ R
  rw [he a ha]
  exact hA a ha
 intro b hb
 apply card_le_card_of_injOn (fun a=>a-b)
 ·intro a ha
  obtain ⟨ha',hd⟩:=mem_filter.mp ha
  have heq : ‖f a - f b‖ < r:=by
   rw [←he a ha',←he b hb,←dist_eq_norm]
   exact hd
  exact hB a b ha' hb heq
 exact fun _ _ _ _ e=>sub_left_inj.mp e
variable [Fintype G]
def qgK (f:G→ V) (r:ℝ):Finset G:=univ.filter fun x => ‖f x‖ ≤ r
lemma Phase.first (hf:Phase f) :
  (Fintype.card G:ℝ)≤24^finrank ℝ V*(qgK f 1).card:=by
 have h:(Fintype.card G:ℝ)≤(6*4/1:ℝ)^finrank ℝ V*(qgK f 1).card:=by
  rw [←card_univ]
  apply qew univ f (by norm_num) (by norm_num) (fun a _=>hf.norm a)
  intro b _
  apply card_le_card_of_injOn (fun a=>a-b)
  ·intro a ha
   have he:=(mem_filter.mp ha).2
   rw [dist_eq_norm] at he
   exact mem_filter.mpr ⟨mem_univ _,by rw [hf.sub a b he.le]; exact he.le⟩
  exact fun _ _ _ _ e=>sub_left_inj.mp e
 norm_num at h
 exact h
omit [Fintype G] in
set_option maxHeartbeats 1800000 in
lemma Phase.step (hf:Phase f) (h:0 < finrank ℝ (space f A)) (hR:R≤1)
  (hA : ∀ i∈A, ‖f i‖ ≤ R)
  (hc : ∀ a b,a∈A→ b∈A → ‖f a - f b‖ < R→ a-b∈A) :
  ∃ v∈A, ∃ B⊆A,0 < ‖f v‖ ∧ f v ∉ space f B ∧
   finrank ℝ (space f B)+1=finrank ℝ (space f A) ∧
   (∀ a∈B, ‖f a‖ ≤ ‖f v‖) ∧
   (∀ a b,a∈B→ b∈B → ‖f a - f b‖ < ‖f v‖ → a-b∈B) ∧
   (A.card:ℝ)≤(6*R/‖f v‖)^finrank ℝ (space f A)*B.card:=by
 obtain ⟨v,hv,S,hs,hn,he,hm,hh⟩:=qvz h
 have hp:=norm_pos_iff.mpr (show f v≠0 from fun h=>hn (h.symm ▸ (space f S).zero_mem))
 have hr:=hA v hv
 let B:=A.filter fun i => ‖f i‖ ≤ ‖f v‖ ∧ f i∈space f S
 have hb:B⊆A:=filter_subset _ _
 have hsp:space f B=space f S:=by
  apply le_antisymm
  ·exact qbg (fun a ha=>(mem_filter.mp ha).2.2)
  apply qgL
  exact fun i hi=>mem_filter.mpr ⟨hs hi,hm _ hi,qcH f hi⟩
 have hmem (a b) (ha:a∈A) (hd:b∈A) (hab : ‖f a - f b‖ < ‖f v‖) :
   a-b∈B:=by
  have hx:=hc a b ha hd (hab.trans_le hr)
  have hy : ‖f (a-b)‖ < ‖f v‖:=by
   rw [hf.sub _ _ (hab.le.trans (hr.trans hR))]
   exact hab
  exact mem_filter.mpr ⟨hx,hy.le,hh _ hx hy⟩
 refine ⟨v,hv,B,hb,hp,by rw [hsp]; exact hn,by rw [hsp]; exact he,
  fun _ ha=>(mem_filter.mp ha).2.1,fun a b ha hb'=>hmem a b (hb ha) (hb hb'),?_⟩
 exact cluster hp hr hA hmem
end qa.qg
namespace qa.qg
open Module
variable {G V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f:G→ V}
variable [AddCommGroup G] [DecidableEq G]
def interval (m:ℕ):=Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem qjh (m:ℕ):(interval m).card=2*m+1:=by
 rw [interval,Int.card_Icc]
 omega
lemma qfH {m:ℕ} {i:ℤ} (hi:i∈interval m) : |(i:ℝ)| ≤ m:=by
 have h:=mem_Icc.mp hi
 exact_mod_cast (abs_le.mpr h : |i| ≤ (m:ℤ))
def extend (B:Finset G) (v:G) (m:ℕ):=
 (interval m ×ˢ B).image fun p=>p.1 • v+p.2
lemma vG {B:Finset G} {v x:G} {m:ℕ} :
  x∈extend B v m ↔ ∃ i∈interval m, ∃ b∈B,i • v+b=x:=by
 simp only [extend,mem_image,Prod.exists,mem_product]
 grind
inductive Boxed:ℕ→ Finset G→ Prop where
 | base {B:Finset G} (h₀:0∈B) (hB : ∀ a∈B, ∀ b∈B,a-b∈B):Boxed 0 B
 | step {k:ℕ} {B:Finset G} (v:G) (m:ℕ) (h:Boxed k B)
   (he:(extend B v m).card=(2*m+1)*B.card):Boxed (k+1) (extend B v m)
lemma Boxed.jo {B:Finset G} {k:ℕ} (h:Boxed k B):0∈B:=by
 induction h with
 | base h _=>exact h
 | step v m _ _ ih=>exact vG.mpr ⟨0,by simp [interval],0,ih,by simp⟩
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DecidableEq G] in
lemma Phase.nat (hf:Phase f) (v:G) (n:ℕ) (h:(n:ℝ)*‖f v‖ ≤ 1) :
  f (n • v)=n • f v:=by
 induction n with
 | zero=>simp [hf.zero]
 | succ n ih =>
  have h':(n:ℝ) * ‖f v‖ ≤ 1:=
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (norm_nonneg _)).trans h
  rw [succ_nsmul,hf.add,ih h',succ_nsmul]
  rw [ih h',←succ_nsmul]
  exact norm_nsmul_le.trans h
omit [FiniteDimensional ℝ V] [DecidableEq G] in
lemma Phase.int (hf:Phase f) (v:G) (n:ℤ) (h : |(n:ℝ)| *‖f v‖ ≤ 1) :
  f (n • v)=(n:ℝ) • f v:=by
 rw [Int.cast_smul_eq_zsmul]
 obtain ⟨k,rfl|rfl⟩:=Int.eq_nat_or_neg n
 ·rw [natCast_zsmul,natCast_zsmul]
  exact hf.nat v _ (by simpa using h)
 have h':(k:ℝ)*‖f v‖ ≤ 1:=by simpa using h
 rw [neg_smul,natCast_zsmul,neg_smul,natCast_zsmul,←zero_sub,hf.sub]
 ·rw [hf.zero,hf.nat v _ h',zero_sub]
 rw [hf.zero,hf.nat v _ h',zero_sub,norm_neg]
 exact norm_nsmul_le.trans h'
omit [FiniteDimensional ℝ V] [DecidableEq G] in
lemma Phase.inject {v:G} {W:Submodule ℝ V} (hn:f v ∉ W)
  {a b:G} (ha:f a∈W) (hb:f b∈W)
  {i j:ℤ} (h:i • v+a=j • v+b)
  (he:(i:ℝ) • f v+f a=(j:ℝ) • f v+f b):(i,a)=(j,b):=by
 have he':(i:ℝ)=j:=by
  by_contra hi
  have hu:((i:ℝ) - (j:ℝ)) • f v=f b - f a:=by
   rw [sub_smul,sub_eq_sub_iff_add_eq_add]
   simpa only [add_comm] using he
  exact hn ((W.smul_mem_iff (sub_ne_zero.mpr hi)).mp (hu.symm ▸ W.sub_mem hb ha))
 have hi:i=j:=by exact_mod_cast he'
 subst i
 rw [add_left_cancel h]
omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 1800000 in
lemma Phase.qpu (hf:Phase f) {B:Finset G} {W:Submodule ℝ V}
  {v:G} {δ:ℝ} {m k:ℕ} (hn:f v ∉ W)
  (hp:(k+1:ℝ)*δ≤1) (hδ:0≤δ) (hm:m*‖f v‖ ≤ δ)
  (hb : ∀ b∈B,f b∈W ∧ ‖f b‖ ≤ k*δ) :
  (extend B v m).card=(2*m+1)*B.card ∧
   ∀ z∈extend B v m, ‖f z‖ ≤ (k+1:ℝ)*δ∧f z∈W ⊔ ℝ ∙ f v:=by
 have he {i:ℤ} {b:G} (hi:i∈interval m) (hx:b∈B) :
   f (i • v+b)=(i:ℝ) • f v+f b ∧ ‖(i:ℝ) • f v+f b‖ ≤ (k+1:ℝ)*δ:=by
  have h₁:=(mul_le_mul_of_nonneg_right (qfH hi) (norm_nonneg _)).trans hm
  have h₂ : ‖(i:ℝ) • f v+f b‖ ≤ (k+1:ℝ)*δ:=by
   apply (norm_add_le _ _).trans
   rw [norm_smul,Real.norm_eq_abs]
   linarith [(hb b hx).2]
  have h₃:=hf.int v i (h₁.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]))
  exact ⟨(hf.add _ _ (by rw [h₃]; exact h₂.trans hp)).trans (by rw [h₃]),h₂⟩
 constructor
 ·unfold extend
  rw [←qjh,←card_product,card_image_iff]
  rintro ⟨i,a⟩ ha ⟨j,b⟩ hb' e
  obtain ⟨hi,hx⟩:=mem_product.mp ha
  obtain ⟨hj,hy⟩:=mem_product.mp hb'
  exact Phase.inject hn (hb a hx).1 (hb b hy).1 e
   ((he hi hx).1.symm.trans ((congrArg f e).trans (he hj hy).1))
 intro z hz
 obtain ⟨i,hi,b,hx,rfl⟩:=vG.mp hz
 rw [(he hi hx).1]
 refine ⟨(he hi hx).2,Submodule.mem_sup.mpr ⟨f b,(hb b hx).1,_,?_,add_comm _ _⟩⟩
 exact Submodule.smul_mem _ (i:ℝ) (Submodule.mem_span_singleton_self (f v))
end qa.qg
namespace qa.qg
open Module
variable {G V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A:Finset G} {f:G→ V}
variable [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {δ R:ℝ}
lemma qdZ {s q:ℝ} (hs:0 < s) (hR:0 < R) (hd:0 < δ)
  (hq:δ/s≤ q) (k:ℕ) :
  (6*R/s)^(k+1)*(6^(k^2)*(s/δ)^k) ≤
   (6:ℝ)^((k+1)^2)*(R/δ)^(k+1)*q:=by
 have hh:(6:ℝ)^(k+1+k^2)≤6^((k+1)^2):=
  pow_le_pow_right₀ (by norm_num) (by nlinarith)
 calc
  _=6^(k+1+k^2)*(R/δ)^(k+1)*(δ/s):=by
   rw [pow_add _ (k+1),div_pow,mul_pow,div_pow,div_pow]
   simp only [pow_succ]
   field_simp
  _≤_:=by gcongr
set_option maxHeartbeats 1800000 in
lemma Phase.qmL (hf:Phase f) (hd:0 < δ)
  (hR:0 < R) (hu:R≤1)
  (hA : ∀ i∈A, ‖f i‖ ≤ R)
  (hc : ∀ a b,a∈A→ b∈A → ‖f a - f b‖ < R→ a-b∈A)
  (k:ℕ) (hr:finrank ℝ (space f A)=k) (hk:(k:ℝ)*δ≤1) :
  ∃ B:Finset G,Boxed k B ∧
   (∀ b∈B,f b∈space f A ∧ ‖f b‖ ≤ (k:ℝ)*δ) ∧
   (A.card:ℝ)≤6^(k^2)*(R/δ)^k*B.card:=by
 induction k generalizing A R with
 | zero =>
  let B:=univ.filter fun x=>f x=0
  have hb:Boxed 0 B:=by
   refine .base (mem_filter.mpr ⟨mem_univ _,hf.zero⟩) ?_
   intro x hx y hy
   have h₀:=(mem_filter.mp hx).2
   have h₁:=(mem_filter.mp hy).2
   apply mem_filter.mpr
   exact ⟨mem_univ _,by rw [hf.sub,h₀,h₁,sub_zero]; simp [h₀,h₁]⟩
  have hs:A⊆B:=by
   intro a ha
   have h:=qcH f ha
   rw [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] at h
   exact mem_filter.mpr ⟨mem_univ _,h⟩
  refine ⟨B,hb,?_,?_⟩
  ·intro b hb
   simp [(mem_filter.mp hb).2]
  simpa using (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs))
 | succ k ih =>
  obtain ⟨v,hv,S,hs,hp,hn,he,hs',hc',hm⟩:=
   hf.step (by rw [hr]; omega) hu hA hc
  have hs'':finrank ℝ (space f S)=k:=by omega
  rw [Nat.cast_succ] at hk
  obtain ⟨B,hB,hb,hl⟩:=ih hp ((hA v hv).trans hu) hs' hc' hs'' (by linarith)
  let m:=⌊δ / ‖f v‖⌋₊
  have hm':(m:ℝ) * ‖f v‖ ≤ δ:=(le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  obtain ⟨he',hx⟩:=hf.qpu hn hk hd.le hm' hb
  refine ⟨extend B v m,.step v m hB he',?_,?_⟩
  ·intro z hz
   rw [Nat.cast_succ]
   refine ⟨?_,(hx _ hz).1⟩
   have hh:space f S ⊔ ℝ ∙ f v≤ space f A:=
    sup_le (qgL f hs) ((Submodule.span_singleton_le_iff_mem _ _).mpr (qcH f hv))
   exact hh (hx z hz).2
  rw [hr] at hm
  apply hm.trans
  rw [he',Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left hl (by positivity:0≤(6*R/‖f v‖)^(k+1))).trans
  have hh:δ/‖f v‖ ≤ 2*(m:ℝ)+1:=by
   have hi:δ/‖f v‖ < m+1:=Nat.lt_floor_add_one _
   linarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith [mul_le_mul_of_nonneg_right (qdZ hp hR hd hh k) (Nat.cast_nonneg B.card)]
end qa.qg
namespace qa.qg
variable {α:Type} [Fintype α] {f:α→ℝ} {t:ℝ}
lemma qlU {R:Type} [CommSemiring R] (p:α→ R) (k:ℕ) :
  ∑ w:Fin k→α, ∏ i,p (w i)=(∑ a,p a)^k:=by
 simpa using (Fintype.prod_sum (κ:=fun _:Fin k=>α) (fun _ x=>p x)).symm
lemma qpo (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a,f a=0)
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
def qcv (f:α→ℝ) (k:ℕ) (t:ℝ):=
 univ.filter fun w:Fin k→α=>(k:ℝ)*t ≤ ∑ i,f (w i)
set_option maxHeartbeats 1800000 in
lemma qiU (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a,f a=0)
  (ht:0≤ t) (hu:t≤1) (k:ℕ) :
  ((qcv f k t).card:ℝ)≤(Fintype.card α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4):=by
 let u:=t/2
 have h₀:0≤ u:=by unfold u; positivity
 have hm:=qpo hf hs h₀ (by unfold u; linarith)
 have h₁ (w:Fin k→α) (hw:w∈qcv f k t) :
   Real.exp (u*(k*t)) ≤ ∏ i,Real.exp (u*f (w i)):=by
  rw [←Real.exp_sum,←mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2 h₀)
 apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(k*t)))
 rw [←nsmul_eq_mul,←sum_const]
 apply (sum_le_sum h₁).trans
 apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _=>prod_nonneg
  (fun _ _=>(Real.exp_pos _).le))).trans
 rw [qlU (fun a=>Real.exp (u*f a))]
 apply (pow_le_pow_left₀ (sum_nonneg fun _ _=>(Real.exp_pos _).le) hm k).trans_eq
 rw [mul_pow,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
 unfold u
 ring_nf
def outliers (f:α→ℝ) (k:ℕ) (t:ℝ):=
 univ.filter fun w:Fin k→α=>(k:ℝ)*t < |∑ i,f (w i)|
lemma qsK (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a,f a=0)
  (ht:0≤ t) (hu:t≤1) (k:ℕ) :
  ((outliers f k t).card:ℝ)≤2*((Fintype.card α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4)):=by
 have h:outliers f k t⊆qcv f k t ∪ qcv (-f) k t:=by
  intro w hw
  have hh:=(mem_filter.mp hw).2
  simp only [mem_union,qcv,mem_filter,mem_univ,true_and,Pi.neg_apply,sum_neg_distrib]
  rcases lt_abs.mp hh with h|h
  ·exact Or.inl h.le
  exact Or.inr (by linarith)
 have he:=Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans (card_union_le _ _))
 rw [Nat.cast_add] at he
 apply he.trans
 rw [two_mul]
 exact add_le_add (qiU hf hs ht hu k)
  (qiU (by simpa) (by simp [hs]) ht hu k)
end qa.qg
namespace qa.qg
variable {α β:Type} [Fintype α] [Fintype β] {t m:ℝ} {k:ℕ}
def err (f:β→α→ℝ) (w:Fin k→α) (x:β):ℝ:=∑ i,f x (w i)
def badArgs (f:β→α→ℝ) (t:ℝ) (w:Fin k→α):Finset β:=
 univ.filter fun x=>k*t < |err f w x|
def accurate (f:β→α→ℝ) (k:ℕ) (t m:ℝ):Finset (Fin k→α):=
 univ.filter fun w=>((badArgs f t w).card:ℝ)≤ t*m
variable {f:β→α→ℝ}
lemma qmy (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a,f x a=0)
  (ht:0≤ t) (hu:t≤1) (k:ℕ) :
  ∑ w:Fin k→α,((badArgs f t w).card:ℝ) ≤
   Fintype.card β*(2*((Fintype.card α:ℝ)^k*Real.exp (-(k:ℝ)*t^2/4))):=by
 unfold badArgs
 simp_rw [←sum_boole]
 rw [sum_comm]
 conv_rhs=>rw [←card_univ,←nsmul_eq_mul,←sum_const]
 apply sum_le_sum
 intro x _
 rw [sum_boole]
 exact qsK (hf x) (hs x) ht hu k
set_option maxHeartbeats 1800000 in
lemma qmg (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a,f x a=0)
  (ht:0 < t) (hu:t≤1) (hm:0 < m)
  (h:4*Fintype.card β*Real.exp (-(k:ℝ)*t^2/4)≤ t*m) :
  Fintype.card α^k≤2*(accurate f k t m).card:=by
 let S:=univ \ accurate f k t m
 have h₁:(S.card:ℝ)*(t*m) ≤ ∑ w:Fin k→α,((badArgs f t w).card:ℝ):=by
  rw [←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>Nat.cast_nonneg _))
  apply sum_le_sum
  intro w hw
  exact le_of_not_ge fun h'=>(mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
 have he:=h₁.trans (qmy hf hs ht.le hu k)
 have hp:=mul_le_mul_of_nonneg_right h (show 0≤(Fintype.card α:ℝ)^k by positivity)
 have h₂:2*S.card≤ Fintype.card α^k:=by
  suffices (2:ℝ)*S.card≤(Fintype.card α:ℝ)^k by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show 0 < t*m by positivity)
  linarith
 have h₃:S.card+(accurate f k t m).card=Fintype.card α^k:=by
  rw [show S=univ \ accurate f k t m by rfl,
   card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin]
 omega
set_option maxHeartbeats 1800000 in
lemma qmh (hf : ∀ x a, |f x a| ≤ 1) (ht:0≤ t)
  {w:Fin k→α} (hw:w∈accurate f k t m)
  {S:Finset β} (hS:(S.card:ℝ)=m) :
  |∑ x∈S,err f w x| ≤ 2*k*t*m:=by
 have hba:=(mem_filter.mp hw).2
 have he (x:β) : |err f w x| ≤ (k:ℝ)*t+(if x∈badArgs f t w then (k:ℝ) else 0):=by
  split
  ·apply le_add_of_nonneg_of_le (by positivity)
   apply (abs_sum_le_sum_abs _ _).trans
   simpa using sum_le_card_nsmul univ (fun i => |f x (w i)|) 1 (fun _ _=>hf _ _)
  ·rename_i h
   rw [add_zero]
   exact le_of_not_gt fun hx=>h (mem_filter.mpr ⟨mem_univ _,hx⟩)
 apply (abs_sum_le_sum_abs _ _).trans
 apply (sum_le_sum (fun x _=>he x)).trans
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,←sum_filter,sum_const,nsmul_eq_mul]
 have hle:S.filter (fun x=>x∈badArgs f t w)⊆badArgs f t w:=fun _ h=>(mem_filter.mp h).2
 linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hba)
  (Nat.cast_nonneg k)]
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k:ℕ} {t:ℝ}
lemma qjm {α β:Type} [Fintype β] [DecidableEq β] [Nonempty β]
  (S:Finset α) (f:α→β) :
  ∃ y,S.card≤(S.filter (fun x=>f x=y)).card*Fintype.card β:=by
 obtain ⟨y,_,hy⟩:=exists_max_image univ (fun y=>(S.filter fun x=>f x=y).card) univ_nonempty
 refine ⟨y,?_⟩
 rw [←card_univ]
 exact card_le_mul_card_image_of_maps_to (f:=f) (fun _ _=>mem_univ _) _ hy
set_option maxHeartbeats 1800000 in
lemma quS (W:Finset (Fin k→ A)) (hW:W.Nonempty) :
  ∃ (v:Fin k→ A) (_:v∈W) (T:Finset G),
   W.card*Fintype.card G≤ T.card*Fintype.card G^k ∧
   ∀ u∈T, ∃ w∈W, ∀ i,(w i:G)=(v i:G)+u:=by
 let f:=fun z:(Fin k→ A) × G=>fun i=>(z.1 i:G)+z.2
 let S:=W ×ˢ (univ:Finset G)
 obtain ⟨y,hy⟩:=qjm S f
 let B:=S.filter fun z=>f z=y
 have he:W.card*Fintype.card G≤ B.card*Fintype.card G^k:=by
  simpa only [B,S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hy
 have hp:=card_pos.mpr hW
 obtain ⟨⟨v,t⟩,hv⟩:=card_pos.mp
  (Nat.pos_of_mul_pos_right ((show 0 < W.card*Fintype.card G by positivity).trans_le he))
 obtain ⟨hv,ht⟩:=mem_filter.mp hv
 let d:=fun z:(Fin k→ A) × G=>t - z.2
 have hinj:Set.InjOn d (↑B:Set ((Fin k→ A) × G)):=by
  rintro ⟨w,u⟩ hw ⟨w',u'⟩ hw' h
  have heq:u=u':=sub_right_inj.mp h
  subst u'
  refine Prod.ext ?_ rfl
  change w=w'
  funext i
  apply Subtype.ext
  have e:=(mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
  exact add_right_cancel (congrFun e i)
 refine ⟨v,(mem_product.mp hv).1,B.image d,by rw [card_image_iff.mpr hinj]; exact he,?_⟩
 intro u hu
 obtain ⟨⟨w,s⟩,hw,rfl⟩:=mem_image.mp hu
 obtain ⟨hw,hs⟩:=mem_filter.mp hw
 refine ⟨w,(mem_product.mp hw).1,?_⟩
 intro i
 have h:(w i:G)+s=(v i:G)+t:=congrFun (hs.trans ht.symm) i
 change (w i:G)=(v i:G)+(t-s)
 rw [←add_sub_assoc,←h,add_sub_cancel_right]
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k:ℕ} {t:ℝ}
variable {h:G→ℝ}
def qV (A:Finset G) (h:G→ℝ) (x:G):=
 ∑ a∈A, ∑ b∈A,h (x+a-b)
def centered (A:Finset G) (h:G→ℝ) (x:G) (a:A):=
 h (x-(a:G)) - (∑ b∈A,h (x-b))/A.card
omit [DecidableEq G] [Fintype G] in
lemma qng (ha:A.Nonempty) (h:G→ℝ) (x:G) :
  ∑ a,centered A h x a=0:=by
 have hp:(A.card:ℝ)≠0:=(Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
 simp only [centered,sum_sub_distrib,sum_coe_sort A (fun a=>h (x-a)),sum_const,card_univ,
  Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]
omit [DecidableEq G] [Fintype G] in
lemma qhC (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1) (x:G) (a:A) :
  |centered A h x a| ≤ 1:=by
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
 have h₀:(0:ℝ) ≤ ∑ b∈A,h (x-b):=sum_nonneg (fun _ _=>(hh _).1)
 have h₁:(∑ b∈A,h (x-b))/A.card≤1:=by
  rw [div_le_iff₀ hp,one_mul]
  simpa using sum_le_card_nsmul A (fun b=>h (x-b)) 1 (fun _ _=>(hh _).2)
 rw [centered,abs_le]
 constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,div_nonneg h₀ hp.le]
def probeSum (h:G→ℝ) (w:Fin k→ A) (x:G):=
 ∑ a∈A, ∑ i,h (x+a-(w i:G))
omit [DecidableEq G] [Fintype G] in
lemma qvL (A:Finset G) (w:Fin k→ A) (h:G→ℝ) (x:G) :
  (∑ a∈A,err (centered A h) w (x+a)) =
   probeSum h w x - k*qV A h x/A.card:=by
 simp only [err,centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  probeSum,qV,←mul_sum,←sum_div,mul_div_assoc]
lemma qkF (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1) (ht:0 < t)
  {w:Fin k→ A} (hw:w∈accurate (centered A h) k t A.card) (x:G) :
  |probeSum h w x - k*qV A h x/A.card| ≤ 2*k*t*A.card:=by
 let f:=fun a=>x+a
 have hi:Function.Injective f:=fun _ _ e=>add_left_cancel e
 have hc:((A.image f).card:ℝ)=A.card:=by rw [card_image_of_injective _ hi]
 have h':=qmh (qhC ha hh) ht.le hw hc
 rw [sum_image hi.injOn] at h'
 rw [←qvL]
 exact h'
set_option maxHeartbeats 1800000 in
lemma quR (ha:A.Nonempty) (hh : ∀ x,0≤ h x∧h x≤1)
  (hk:0 < k) (ht:0 < t) {v w:Fin k→ A}
  (hv:v∈accurate (centered A h) k t A.card)
  (hw:w∈accurate (centered A h) k t A.card)
  {u:G} (hu : ∀ i,(w i:G)=(v i:G)+u) (x:G) :
  qV A h x≤ qV A h (x+u)+4*t*A.card^2:=by
 have h₀:=qkF ha hh ht hv x
 have h₁:=qkF ha hh ht hw (x+u)
 have h₂:probeSum h w (x+u)=probeSum h v x:=by
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
 rw [h₂] at h₁
 have hp:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
 have hk':=Nat.cast_pos (α:=ℝ) |>.mpr hk
 have he:(k:ℝ)*qV A h x/A.card - k*qV A h (x+u)/A.card ≤
   4*k*t*A.card:=by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
 rw [←sub_div,div_le_iff₀ hp] at he
 apply le_of_mul_le_mul_left _ hk'
 linarith
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t:ℝ}
def Dense (A:Finset G) (l:ℕ):Prop:=
 (Fintype.card G:ℝ)≤ Real.exp ((l:ℝ)/8)*A.card
omit [DecidableEq G] in
lemma Dense.nonempty (h:Dense A l):A.Nonempty:=by
 by_contra! e
 have ha:A.card=0:=card_eq_zero.mpr e
 unfold Dense at h
 rw [ha,Nat.cast_zero,mul_zero] at h
 exact (Nat.cast_pos (α:=ℝ) |>.mpr Fintype.card_pos).not_ge h
omit [DecidableEq G] in
set_option maxHeartbeats 1800000 in
lemma Dense.qsQ (h:Dense A l) (hl:64≤ l) :
  4*Fintype.card G*Real.exp (-((↑(1024*l^3:ℕ)):ℝ)*(1/(8*(l:ℝ)))^2/4) ≤
   1/(8*(l:ℝ))*A.card:=by
 have hl':(64:ℝ)≤ l:=by exact_mod_cast hl
 have hp:0 < (l:ℝ):=by linarith
 push_cast
 rw [show -(1024*(l:ℝ)^3)*(1/(8*(l:ℝ)))^2/4 = -(4*(l:ℝ)) by field_simp; ring,
  Real.exp_neg,←div_eq_mul_inv,one_div,inv_mul_eq_div,div_le_div_iff₀
   (Real.exp_pos _) (by positivity)]
 have hq:32*l≤ Real.exp (3*(l:ℝ)):=by
  have hh:Real.exp (3*(l:ℝ))=Real.exp (l:ℝ)^3:=by
   simpa using Real.exp_nat_mul (l:ℝ) 3
  rw [hh]
  have hu:(l:ℝ)≤ Real.exp l:=by linarith [Real.add_one_le_exp (l:ℝ)]
  apply le_trans _ (pow_le_pow_left₀ hp.le hu 3)
  have hx:(32:ℝ)≤(l:ℝ)^2:=by nlinarith
  linarith [mul_le_mul_of_nonneg_right hx hp.le]
 calc
  _=(32*(l:ℝ))*Fintype.card G:=by ring
  _≤ Real.exp (3*(l:ℝ))*(Real.exp ((l:ℝ)/8)*A.card):=
   mul_le_mul hq h (by positivity) (Real.exp_pos _).le
  _≤_:=by
   rw [←mul_assoc, ←Real.exp_add,mul_comm]
   gcongr
   linarith
omit [DecidableEq G] in
set_option maxHeartbeats 1800000 in
lemma Dense.transfer (h:Dense A l) (hl:64≤ l) {w:ℕ} {T:Finset G}
  (hw:A.card^(1024*l^3)≤2*w)
  (ht:w*Fintype.card G≤ T.card*Fintype.card G^(1024*l^3)) :
  (Fintype.card G:ℝ)≤ Real.exp (1024*(l:ℝ)^4)*T.card:=by
 let k:=1024*l^3
 have hc:(A.card:ℝ)^k≤2*(w:ℝ):=by unfold k; exact_mod_cast hw
 have ht':(w:ℝ)*Fintype.card G≤ T.card*(Fintype.card G:ℝ)^k:=by
  unfold k
  exact_mod_cast ht
 have ha:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr h.nonempty)
 have hl':(64:ℝ)≤ l:=by exact_mod_cast hl
 have hl₄:(l:ℝ)≤(l:ℝ)^4:=by
  exact le_self_pow₀ (by linarith) (by decide)
 have he:2*Real.exp ((l:ℝ)/8)^k≤ Real.exp (1024*(l:ℝ)^4):=by
  rw [←Real.exp_nat_mul]
  have he₀:(2:ℝ)≤ Real.exp 1:=by linarith [Real.exp_one_gt_d9]
  apply (mul_le_mul_of_nonneg_right he₀ (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  unfold k
  push_cast
  linarith
 apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^k by positivity)
 calc
  _≤ Fintype.card G*(2*(w:ℝ)):=mul_le_mul_of_nonneg_left hc (by positivity)
  _=2*((w:ℝ)*Fintype.card G):=by ring
  _≤2*(T.card*(Real.exp ((l:ℝ)/8)*A.card)^k):=by
   apply mul_le_mul_of_nonneg_left _ (by norm_num)
   exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
    (by positivity))
  _=2*Real.exp ((l:ℝ)/8)^k*T.card*(A.card:ℝ)^k:=by rw [mul_pow]; ring
  _≤_:=by gcongr
set_option maxHeartbeats 1800000 in
lemma Dense.walk (h:Dense A l) (hl:64≤ l) {p:G→ℝ}
  (hp : ∀ x,0≤ p x∧p x≤1) :
  ∃ T:Finset G,(Fintype.card G:ℝ)≤ Real.exp (1024*(l:ℝ)^4)*T.card ∧
   ∀ w:Fin l→ T,qV A p 0≤ qV A p (∑ i,(w i:G))+(A.card:ℝ)^2/2:=by
 let t:ℝ:=1/(8*(l:ℝ))
 let k:=1024*l^3
 let W:=accurate (centered A p) k t A.card
 have hl':(64:ℝ)≤ l:=by exact_mod_cast hl
 have hl₀:0 < l:=by omega
 have ht:0 < t:=by unfold t; positivity
 have hu:t≤1:=by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
 have hk:0 < k:=by unfold k; positivity
 have ha:=card_pos.mpr h.nonempty
 have hw:A.card^k≤2*W.card:=by
  rw [←Fintype.card_coe]
  exact qmg (qhC h.nonempty hp) (qng h.nonempty p)
   ht hu (by positivity) (h.qsQ hl)
 have hw':0 < W.card:=Nat.pos_of_mul_pos_left ((by positivity:0 < A.card^k).trans_le hw)
 obtain ⟨v,hv,T,hT,hsh⟩:=quS W (card_pos.mp hw')
 refine ⟨T,h.transfer hl hw hT,?_⟩
 intro w
 have he (s:Finset (Fin l)):qV A p 0 ≤
   qV A p (∑ i∈s,(w i:G))+s.card*(4*t*A.card^2):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
   obtain ⟨u,hu',he⟩:=hsh (w i) (w i).property
   have hh:=quR h.nonempty hp hk ht hv hu' he (∑ j∈s,(w j:G))
   rw [sum_insert hi,add_comm (w i:G),card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
   linarith
 have e:=he univ
 rw [card_univ,Fintype.card_fin] at e
 apply e.trans_eq
 congr 1
 unfold t
 field_simp
 ring
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {l:ℕ}
open scoped ComplexConjugate
variable {T D:Finset G}
def charSum (A:Finset G) (χ:AddChar G ℂ):=∑ a∈A,χ a
omit [DecidableEq G] in
lemma qeQ (A:Finset G) (χ:AddChar G ℂ) : ‖charSum A χ‖ ≤ A.card:=by
 apply (norm_sum_le _ _).trans
 simp [AddChar.norm_apply]
omit [DecidableEq G] in
lemma qhE (A:Finset G) (χ:AddChar G ℂ) :
  (↑(‖charSum A χ‖ ^ 2):ℂ) = ∑ a∈A, ∑ b∈A,χ (a-b):=by
 rw [←Complex.normSq_eq_norm_sq, ←Complex.mul_conj]
 simp only [charSum,map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,
  AddChar.map_neg_eq_conj]
 rw [sum_comm]
lemma qni (A:Finset G) :
  ∑ χ:AddChar G ℂ, ‖charSum A χ‖ ^ 2=Fintype.card G*(A.card:ℝ):=by
 apply Complex.ofReal_injective
 rw [Complex.ofReal_sum]
 simp_rw [qhE]
 rw [sum_comm]
 have h (a:G) (ha:a∈A) :
   (∑ χ:AddChar G ℂ, ∑ b∈A,χ (a-b))=(Fintype.card G:ℂ):=by
  rw [sum_comm]
  simp [AddChar.sum_apply_eq_ite,sub_eq_zero,ha]
 rw [sum_congr rfl h]
 simp [mul_comm]
def test (D:Finset G) (x:G):ℝ:=if x∈D then 1 else 0
omit [Fintype G] in
lemma qep (A:Finset G):qV A (test (A-A)) 0=(A.card:ℝ)^2:=by
 unfold qV
 have h (a:G) (ha:a∈A):(∑ b∈A,test (A-A) (0+a-b))=A.card:=by
  have he (b:G) (hb:b∈A):test (A-A) (0+a-b)=1:=by
   rw [test,zero_add,if_pos (mem_sub.mpr ⟨a,ha,b,hb,rfl⟩)]
  rw [sum_congr rfl he]
  simp
 rw [sum_congr rfl h]
 simp [sq]
lemma qwi (D:Finset G) (x:G) :
  (Fintype.card G:ℂ)*test D x =
   ∑ χ:AddChar G ℂ,χ x*conj (charSum D χ):=by
 simp only [charSum,map_sum,mul_sum,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,
  ←sub_eq_add_neg]
 rw [sum_comm]
 by_cases hx:x∈D <;> simp [AddChar.sum_apply_eq_ite,sub_eq_zero,test,hx]
def coeff (A D:Finset G) (χ:AddChar G ℂ):ℂ:=
 (‖charSum A χ‖ ^ 2:ℝ)*conj (charSum D χ)
lemma qoe (A D:Finset G) (x:G) :
  (Fintype.card G:ℂ)*qV A (test D) x =
   ∑ χ:AddChar G ℂ,χ x*coeff A D χ:=by
 simp only [qV,Complex.ofReal_sum,mul_sum,qwi,coeff,qhE,sum_mul]
 conv_rhs=>rw [sum_comm]
 apply sum_congr rfl
 intro a _
 conv_rhs=>rw [sum_comm]
 apply sum_congr rfl
 intro b _
 apply sum_congr rfl
 intro χ _
 rw [add_sub_assoc,AddChar.map_add_eq_mul,mul_assoc]
lemma qnG (A D:Finset G) :
  ∑ χ:AddChar G ℂ, ‖coeff A D χ‖ ≤
   (Fintype.card G:ℝ)*A.card*Fintype.card G:=by
 rw [←qni,sum_mul]
 apply sum_le_sum
 intro χ _
 rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
  Complex.norm_conj]
 exact mul_le_mul_of_nonneg_left ((qeQ D χ).trans
  (Nat.cast_le.mpr (card_le_univ _))) (sq_nonneg _)
def walkSum (w:Fin l→ T):G:=∑ i,(w i:G)
omit [Fintype G] [DecidableEq G] in
lemma qmp {ι:Type} (s:Finset ι) (w:ι→ G) (χ:AddChar G ℂ) :
  χ (∑ i∈s,w i) = ∏ i∈s,χ (w i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih =>
  rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
omit [Fintype G] [DecidableEq G] in
lemma qwX (T:Finset G) (l:ℕ) (χ:AddChar G ℂ) :
  (∑ w:Fin l→ T,χ (walkSum w))=charSum T χ^l:=by
 simp only [walkSum,qmp]
 rw [qlU (fun a:T=>χ (a:G)),sum_coe_sort]
 rfl
def spec (T:Finset G):Finset (AddChar G ℂ):=
 univ.filter fun χ=>(T.card:ℝ)≤2 * ‖charSum T χ‖
omit [DecidableEq G] in
set_option maxHeartbeats 1800000 in
lemma qxa (hl:64≤ l) {x:G}
  (hx : ∀ χ∈spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4))
  (χ:AddChar G ℂ) :
  ‖(χ x - 1)*charSum T χ^l‖ ≤ Real.exp (-(l:ℝ)/4)*(T.card:ℝ)^l:=by
 rw [norm_mul,norm_pow]
 by_cases h:χ∈spec T
 ·exact mul_le_mul (hx χ h) (pow_le_pow_left₀ (norm_nonneg _) (qeQ T χ) _)
   (by positivity) (by positivity)
 have hh : ‖charSum T χ‖ ≤ (T.card:ℝ)/2:=by
  simp only [spec,mem_filter,mem_univ,true_and,not_le] at h
  linarith
 have h₂ : ‖χ x - 1‖ ≤ 2:=(norm_sub_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)
 apply (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hh l)
  (by positivity) (by positivity)).trans
 rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹),mul_pow,←mul_assoc]
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 have h':(2:ℝ)⁻¹≤ Real.exp (-(1/2:ℝ)):=by
  rw [Real.exp_neg,←one_div,←one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos (1/2)) (b:=(2:ℝ))
  ·
   apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide:(2:ℕ)≠0)).mp
   rw [sq,←Real.exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
   linarith [Real.exp_one_lt_d9]
 have h₁:(2:ℝ)≤ Real.exp 1:=by linarith [Real.exp_one_gt_d9]
 apply (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h' l)
  (by positivity) (by positivity)).trans
 rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
 linarith [show (64:ℝ)≤ l by exact_mod_cast hl]
def walkDiff (A D T:Finset G) (l:ℕ) (x:G):ℝ:=
 ∑ w:Fin l→ T,(qV A (test D) (x+walkSum w) - qV A (test D) (walkSum w))
lemma qwZ (A D T:Finset G) (l:ℕ) (x:G) :
  (Fintype.card G:ℂ)*walkDiff A D T l x =
  ∑ χ:AddChar G ℂ,(χ x-1)*charSum T χ^l*coeff A D χ:=by
 simp only [walkDiff,Complex.ofReal_sum,Complex.ofReal_sub,mul_sum,mul_sub,
  qoe,←sum_sub_distrib]
 rw [sum_comm]
 apply sum_congr rfl
 intro χ _
 rw [←qwX]
 simp only [mul_sum,sum_mul,AddChar.map_add_eq_mul]
 apply sum_congr rfl
 intro w _
 ring
set_option maxHeartbeats 1800000 in
lemma qwW (h:Dense A l) (hl:64≤ l) {x:G}
  (hx : ∀ χ∈spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) (D:Finset G) :
  |walkDiff A D T l x| ≤ (T.card:ℝ)^l*((A.card:ℝ)^2/4):=by
 have h₀ : ‖(Fintype.card G:ℂ)*walkDiff A D T l x‖ ≤
   Real.exp (-(l:ℝ)/4)*(T.card:ℝ)^l*((Fintype.card G:ℝ)*A.card*Fintype.card G):=by
  rw [qwZ]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (qnG A D) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (qxa hl hx χ) (norm_nonneg _)
 have h₁:Real.exp (-(l:ℝ)/4)*Fintype.card G≤(A.card:ℝ)/4:=by
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [←mul_assoc, ←Real.exp_add,show -(l:ℝ)/4+l/8 = -((l:ℝ)/8) by ring,Real.exp_neg,
   inv_mul_eq_div]
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
  linarith [Real.add_one_le_exp ((l:ℝ)/8),show (64:ℝ)≤ l by exact_mod_cast hl]
 rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h₀
 apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
 linarith [mul_le_mul_of_nonneg_left h₁
  (show 0≤(Fintype.card G:ℝ)*A.card*(T.card:ℝ)^l by positivity)]
lemma qkC {ι:Type} {S:Finset ι} {f:ι→ℝ}
  (h:0 < ∑ i∈S,f i) : ∃ i∈S,0 < f i:=by
 by_contra! h'
 exact h.not_ge (sum_nonpos h')
omit [Fintype G] in
lemma qhU {x:G} (h:0 < qV A (test (A-A)) x) :
  x∈2 • A - 2 • A:=by
 obtain ⟨a,ha,h⟩:=qkC h
 obtain ⟨b,hb,h⟩:=qkC h
 have hx:x+a - b∈A-A:=by
  by_contra hn
  simp [test,hn] at h
 obtain ⟨c,hc,d,hd,e⟩:=mem_sub.mp hx
 rw [two_nsmul]
 exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
  mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a)=(c-d)+b-a by abel,e]; abel⟩
omit [Fintype G] in
lemma qmV {x u:G} (h:0 < qV A (test (A-A)) u)
  (h':0 < qV A (test (A-A)) (x+u)) :
  x∈4 • A - 4 • A:=by
 obtain ⟨a,ha,b,hb,he⟩:=mem_sub.mp (qhU h)
 obtain ⟨c,hc,d,hd,hf⟩:=mem_sub.mp (qhU h')
 rw [show 4 • A=2 • A+2 • A by rw [←add_nsmul]]
 exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
  mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a)=(c-d)-(a-b) by abel,hf,he]; abel⟩
set_option maxHeartbeats 1800000 in
lemma Dense.spectrum (h:Dense A l) (hl:64≤ l) :
  ∃ T:Finset G,(Fintype.card G:ℝ)≤ Real.exp (1024*(l:ℝ)^4)*T.card ∧
   ∀ x,(∀ χ∈spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4))→ x∈4 • A - 4 • A:=by
 have ha:(0:ℝ) < A.card:=Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
 obtain ⟨T,hT,hw⟩:=h.walk hl (p:=test (A-A)) (by intro x; unfold test; split <;> norm_num)
 have ht:(0:ℝ) < T.card:=pos_of_mul_pos_right
  ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
 refine ⟨T,hT,?_⟩
 intro x hx
 by_contra he
 have h₀:=(abs_le.mp (qwW h hl hx (A-A))).1
 have h₁ (w:Fin l→ T) :
   qV A (test (A-A)) (x+walkSum w) - qV A (test (A-A)) (walkSum w) ≤
    -((A.card:ℝ)^2/2):=by
  have hu:=hw w
  rw [qep] at hu
  have hp:(A.card:ℝ)^2≤ qV A (test (A-A)) (walkSum w)+(A.card:ℝ)^2/2:=hu
  have hq:qV A (test (A-A)) (x+walkSum w)≤0:=
   le_of_not_gt fun hz=>he (qmV (by nlinarith) hz)
  linarith
 have h₂:=sum_le_sum (s:=univ) (fun w _=>h₁ w)
 rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
  Fintype.card_coe,Nat.cast_pow] at h₂
 unfold walkDiff at h₀
 linarith [show 0 < (T.card:ℝ)^l*(A.card:ℝ)^2 by positivity]
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {t:ℝ}
open scoped ComplexConjugate
omit [DecidableEq G] in
set_option maxHeartbeats 1800000 in
lemma qpj {ι:Type} (s:Finset ι) (f:ι→ AddChar G ℂ) (z:ι→ℂ)
  (hf:Set.InjOn f (↑s:Set ι)) :
  (∑ x, ‖∑ i∈s,z i*f i x‖^2)=(Fintype.card G:ℝ) * ∑ i∈s, ‖z i‖^2:=by
 have hh (i:ι) (hi:i∈s) :
   (∑ j∈s, ∑ x,z i*f i x*conj (z j*f j x)) =
    (Fintype.card G:ℂ)*(‖z i‖^2:ℝ):=by
  rw [sum_eq_single_of_mem i hi]
  ·have he (x:G):z i*f i x*conj (z i*f i x)=(↑(‖z i‖^2):ℂ):=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,AddChar.norm_apply,mul_one]
   rw [sum_congr rfl (fun x _=>he x),sum_const,card_univ,nsmul_eq_mul]
  ·intro j hj hji
   have hz:f i/f j≠1:=div_ne_one.mpr fun e=>hji (hf hj hi e.symm)
   have he (x:G) :
     z i*f i x*conj (z j*f j x)=(z i*conj (z j))*(f i/f j) x:=by
    rw [map_mul,AddChar.div_apply,AddChar.map_neg_eq_conj]
    ring
   rw [sum_congr rfl (fun x _=>he x),←mul_sum,AddChar.sum_eq_zero_of_ne_one hz,mul_zero]
 apply Complex.ofReal_injective
 rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
 conv_lhs =>
  arg 2
  ext x
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro i hi
 rw [sum_comm,hh i hi]
def riesz (S:Finset (AddChar G ℂ)) (z:AddChar G ℂ→ℂ) (x:G):=
 ∏ χ∈S,(1+z χ*χ x)
omit [DecidableEq G] in
lemma quq {S:Finset (AddChar G ℂ)} (z:AddChar G ℂ→ℂ)
  (hs:MulDissociated (↑S:Set (AddChar G ℂ))) :
  ∑ x, ‖riesz S z x‖^2=(Fintype.card G:ℝ) * ∏ χ∈S,(1+‖z χ‖^2):=by
 have h:Set.InjOn (fun t:Finset (AddChar G ℂ) => ∏ χ∈t,χ) (↑S.powerset):=by
  intro x hx y hy he
  exact hs (show (↑x:Set (AddChar G ℂ))⊆S from mem_powerset.mp hx)
   (show (↑y:Set (AddChar G ℂ))⊆S from mem_powerset.mp hy) he
 have e:=qpj S.powerset _ (fun t => ∏ χ∈t,z χ) h
 simp only [riesz,prod_one_add,prod_mul_distrib]
 simpa only [AddChar.prod_apply,norm_prod,prod_pow] using e
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
open scoped ComplexConjugate
variable {T:Finset G}
def tilt (T:Finset G) (χ:AddChar G ℂ):=
 conj (charSum T χ)/(32*(T.card:ℂ))
omit [DecidableEq G] in
lemma qlA (hT:T.Nonempty) (χ:AddChar G ℂ) : ‖tilt T χ‖ ≤ 1/32:=by
 have ht:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
 rw [tilt,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
 norm_num
 rw [div_le_iff₀ (by positivity)]
 linarith [qeQ T χ]
def slope (T:Finset G) (χ:AddChar G ℂ) (x:G):=
 2*(tilt T χ*χ x).re - 1/128
omit [DecidableEq G] in
lemma qwo (hT:T.Nonempty) {χ:AddChar G ℂ} (hχ:χ∈spec T) :
  (T.card:ℝ)/128 ≤ ∑ x∈T,slope T χ x:=by
 have ht:=Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
 have h₁:(T.card:ℝ)≤2 * ‖charSum T χ‖:=(mem_filter.mp hχ).2
 have h₂:=pow_le_pow_left₀ ht.le h₁ 2
 have h₃:(T.card:ℝ)/128≤(tilt T χ*charSum T χ).re:=by
  rw [tilt,div_mul_eq_mul_div,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h₀:(32:ℂ)*T.card = ↑((32:ℝ)*T.card):=by push_cast; rfl
  rw [h₀,←Complex.ofReal_div,Complex.ofReal_re,le_div_iff₀ (by positivity)]
  linarith
 unfold slope
 rw [sum_sub_distrib,←mul_sum,←Complex.re_sum,←mul_sum,sum_const,nsmul_eq_mul]
 unfold charSum at h₃
 linarith
lemma qwn {z:ℂ} (h : ‖z‖ ≤ 1/32) :
  Real.exp (2*z.re-1/128) ≤ ‖1+z‖^2:=by
 have hh:=(Complex.abs_re_le_norm z).trans h
 let x:=2*z.re-1/128
 have h' : |x| ≤ 9/128:=by
  unfold x
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
 have hs:=pow_le_pow_left₀ (abs_nonneg x) h' 2
 rw [sq_abs] at hs
 have he:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans (by norm_num)))).2
 change Real.exp x≤_
 rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
  Complex.one_im]
 unfold x at *
 nlinarith [sq_nonneg z.im]
lemma qpq {ι:Type} (S:Finset ι) (f:ι→ℝ) (c:ℝ)
  (h:S.card*c ≤ ∑ i∈S,f i) :
  S.card*Real.exp c ≤ ∑ i∈S,Real.exp (f i):=by
 have h₀ (i:ι):Real.exp c*((f i - c)+1)≤ Real.exp (f i):=by
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos c).le).trans_eq
  rw [←Real.exp_add,add_sub_cancel]
 apply le_trans _ (sum_le_sum fun i _=>h₀ i)
 rw [←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
 linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c).le]
omit [DecidableEq G] in
lemma qur (hT:T.Nonempty) {S:Finset (AddChar G ℂ)} (hs:S⊆spec T) :
  T.card*Real.exp ((S.card:ℝ)/128) ≤ ∑ x∈T, ‖riesz S (tilt T) x‖^2:=by
 apply le_trans (b:=∑ x∈T,Real.exp (∑ χ∈S,slope T χ x))
 ·apply qpq
  rw [sum_comm]
  apply le_trans _ (sum_le_sum (s:=S) (fun χ h=>qwo hT (hs h)))
  rw [sum_const,nsmul_eq_mul]
  ring_nf
  exact le_rfl
 apply sum_le_sum
 intro x _
 rw [Real.exp_sum,riesz,norm_prod,←prod_pow]
 apply prod_le_prod (fun _ _=>(Real.exp_pos _).le)
 intro χ _
 exact qwn (by rw [norm_mul,AddChar.norm_apply,mul_one]; exact qlA hT χ)
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {l:ℕ}
open scoped ComplexConjugate
variable {T:Finset G}
omit [DecidableEq G] in
lemma qoL {S:Finset (AddChar G ℂ)} (hT:T.Nonempty) (hs:S⊆spec T)
  (h:MulDissociated (↑S:Set (AddChar G ℂ))) :
  T.card*Real.exp ((S.card:ℝ)/128) ≤
   Fintype.card G*Real.exp ((S.card:ℝ)/1024):=by
 apply (qur hT hs).trans
 apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)).trans
 rw [quq _ h]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply (Real.prod_one_add_le_exp_sum S (fun _=>sq_nonneg _)).trans
 apply Real.exp_le_exp.mpr
 apply le_trans (b:=∑ _∈S,(1:ℝ)/1024)
 ·exact sum_le_sum fun χ _=>(pow_le_pow_left₀ (norm_nonneg _) (qlA hT χ) 2).trans_eq
   (by norm_num)
 rw [sum_const,nsmul_eq_mul]
 exact le_of_eq (by ring)
omit [DecidableEq G] in
set_option maxHeartbeats 1800000 in
lemma chang (hT:(Fintype.card G:ℝ)≤ Real.exp (1024*(l:ℝ)^4)*T.card) :
  ∃ S:Finset (AddChar G ℂ),S.card≤262144*l^4∧spec T⊆S.mulSpan:=by
 have ht:(0:ℝ) < T.card:=pos_of_mul_pos_right
  ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
 have h (S:Finset (AddChar G ℂ)) (hS:S⊆spec T) (hs:MulDissociated (↑S:Set (AddChar G ℂ))) :
   S.card≤262144*l^4:=by
  have ha:=qoL (card_pos.mp (Nat.cast_pos.mp ht)) hS hs
  have hb:=ha.trans (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le)
  rw [mul_comm _ (T.card:ℝ),mul_assoc,←Real.exp_add] at hb
  have he:=Real.exp_le_exp.mp (le_of_mul_le_mul_left hb ht)
  have hh:(S.card:ℝ)≤262144*(l:ℝ)^4:=by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  exact_mod_cast hh
 obtain ⟨S,_,hs,hh⟩:=exists_subset_mulSpan_card_le_of_forall_mulDissociated h
 exact ⟨S,hs,hh⟩
omit [DecidableEq G] in
lemma qtw {ι:Type} (s:Finset ι) (f:ι→ AddChar G ℂ) (x:G) :
  ‖(∏ i∈s,f i) x - 1‖ ≤ ∑ i∈s, ‖f i x - 1‖:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih =>
  rw [prod_insert hi,sum_insert hi,AddChar.mul_apply]
  let y:=(∏ j∈s,f j) x
  have he:f i x*y - 1=(f i x-1)*y+(y-1):=by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,show ‖y‖ = 1 from AddChar.norm_apply ..,mul_one]
  exact add_le_add le_rfl ih
omit [DecidableEq G] in
lemma qvn {S:Finset (AddChar G ℂ)} {χ:AddChar G ℂ} (h:χ∈S.mulSpan) (x:G) :
  ‖χ x - 1‖ ≤ ∑ γ∈S, ‖γ x - 1‖:=by
 obtain ⟨ε,hε,rfl⟩:=mem_mulSpan.mp h
 apply (qtw S (fun i=>i^ε i) x).trans
 apply sum_le_sum
 intro i _
 rw [AddChar.zpow_apply]
 rcases hε i with hh | hh | hh
 ·rw [hh,zpow_neg_one,AddChar.inv_apply_eq_conj,←Complex.norm_conj (i x-1),map_sub,map_one]
 ·rw [hh,zpow_zero,sub_self,norm_zero]
  exact norm_nonneg _
 rw [hh,zpow_one]
lemma Dense.bohr (h:Dense A l) (hl:64≤ l) :
  ∃ S:Finset (AddChar G ℂ),S.card≤262144*l^4 ∧
   ∀ x,(∑ χ∈S, ‖χ x-1‖)≤ Real.exp (-(l:ℝ)/4)→ x∈4 • A - 4 • A:=by
 obtain ⟨T,hT,hx⟩:=h.spectrum hl
 obtain ⟨S,hs,he⟩:=chang hT
 exact ⟨S,hs,fun x h=>hx x (fun _ hχ=>(qvn (he hχ) x).trans h)⟩
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {l:ℕ}
open scoped ComplexConjugate
open Module
def args (S:Finset (AddChar G ℂ)) (x:G):S→ℝ:=
 fun χ=>Complex.arg (χ.val x)
omit [DecidableEq G] in
lemma qfr (χ:AddChar G ℂ) (x:G) :
  Complex.exp (↑(Complex.arg (χ x))*Complex.I)=χ x:=by
 simpa only [AddChar.norm_apply,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (χ x)
lemma qhp {x:ℝ} (h : ‖x‖ ≤ 1) :
  (Complex.exp (x*Complex.I)).arg=x:=by
 rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
 rw [Real.norm_eq_abs,abs_le] at h
 constructor <;> linarith [Real.pi_gt_three]
omit [DecidableEq G] in
lemma qmr (S:Finset (AddChar G ℂ)):Phase (args S):=by
 constructor
 ·funext χ
  simp [args]
 ·intro x
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  exact fun χ=>(Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
 ·intro a b h
  funext χ
  have h':=qhp ((norm_le_pi_norm _ χ).trans h)
  simp only [Pi.add_apply,args,Complex.ofReal_add,add_mul,Complex.exp_add,qfr] at h'
  simp only [Pi.add_apply,args,AddChar.map_add_eq_mul]
  exact h'
 ·intro a b h
  funext χ
  have h':=qhp ((norm_le_pi_norm _ χ).trans h)
  simp only [Pi.sub_apply,args,Complex.ofReal_sub,sub_mul,Complex.exp_sub,qfr] at h'
  simp only [Pi.sub_apply,args,AddChar.map_sub_eq_div]
  exact h'
omit [DecidableEq G] in
lemma qmq (S:Finset (AddChar G ℂ)) (x:G) :
  (∑ χ∈S, ‖χ x-1‖)≤ S.card * ‖args S x‖:=by
 rw [←nsmul_eq_mul,←sum_const]
 apply sum_le_sum
 intro χ hχ
 apply le_trans _ (norm_le_pi_norm (args S x) (⟨χ,hχ⟩:S))
 have he:=Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg (χ x))
 rw [mul_comm Complex.I,qfr] at he
 rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
 change _ ≤ |Complex.arg (χ x)|
 exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num:(0:ℝ)≤2)).trans_eq
  (by rw [abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]; ring)
private theorem costs {d L:ℝ} (hd:1≤ d) (hL:L≤ d) :
  d^2*Real.exp (-(3*d))≤ Real.exp (-L/4)∧d*Real.exp (-(3*d))≤1:=by
 have h₀:0 < d:=by linarith
 have h₁:d≤ Real.exp d:=by linarith [Real.add_one_le_exp d]
 constructor
 ·apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ 2) (Real.exp_pos _).le).trans
  rw [sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith
 apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
 rw [←Real.exp_add,Real.exp_le_one_iff]
 linarith
private theorem volume_cost {r m d:ℕ} (hd:1≤ d) (hr:r≤ m) (hm:m≤ d) :
  24^m*((6:ℝ)^(r^2)*(1/Real.exp (-(3*(d:ℝ))))^r)≤ Real.exp (32*(d:ℝ)^2):=by
 have h₁:(24:ℝ)≤ Real.exp 24:=by linarith [Real.add_one_le_exp 24]
 have h₂:(6:ℝ)≤ Real.exp 5:=by linarith [Real.add_one_le_exp 5]
 rw [Real.exp_neg,one_div,inv_inv]
 have h₃:(1:ℝ)≤ d:=by exact_mod_cast hd
 apply le_trans (b:=Real.exp 24^d*(Real.exp 5^(d^2)*Real.exp (3*d)^d))
 ·have h₄:1≤ Real.exp (3*(d:ℝ)):=Real.one_le_exp_iff.mpr (by positivity)
  have hr':=hr.trans hm
  have ha:=(pow_le_pow_right₀ (by norm_num:(1:ℝ)≤24) hm).trans
   (pow_le_pow_left₀ (by norm_num) h₁ d)
  have hb:=(pow_le_pow_right₀ (by norm_num:(1:ℝ)≤6) (Nat.pow_le_pow_left hr' 2)).trans
   (pow_le_pow_left₀ (by norm_num) h₂ (d^2))
  have he:=pow_le_pow_right₀ h₄ hr'
  exact mul_le_mul ha (mul_le_mul hb he (by positivity) (by positivity)) (by positivity) (by positivity)
 rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,
  Real.exp_le_exp,Nat.cast_pow]
 nlinarith
set_option maxHeartbeats 1800000 in
lemma qmN {d:ℕ} (hd:1≤ d) (hl:l≤ d) {S:Finset (AddChar G ℂ)}
  (hs:S.card≤ d) (h : ∀ x,(∑ χ∈S, ‖χ x-1‖)≤ Real.exp (-(l:ℝ)/4)→ x∈A) :
  ∃ r≤ d, ∃ B⊆A,Boxed r B ∧
   (Fintype.card G:ℝ)≤ Real.exp (32*(d:ℝ)^2)*B.card:=by
 let f:=args S
 let δ:=Real.exp (-(3*(d:ℝ)))
 let X:=qgK f 1
 let r:=finrank ℝ (space f X)
 have hf:Phase f:=qmr S
 have hfr:finrank ℝ (S→ℝ)=S.card:=by rw [finrank_pi,Fintype.card_coe]
 have hr:r≤ S.card:=(Submodule.finrank_le (space f X)).trans_eq hfr
 have hc:=costs (by exact_mod_cast hd:(1:ℝ)≤ d) (by exact_mod_cast hl:(l:ℝ)≤ d)
 have hp:0 < δ:=Real.exp_pos _
 have hδ:(r:ℝ)*δ≤1:=(mul_le_mul_of_nonneg_right
  (Nat.cast_le.mpr (hr.trans hs)) hp.le).trans hc.2
 have hX : ∀ a b,a∈X→ b∈X → ‖f a - f b‖ < 1→ a-b∈X:=by
  intro a b _ _ hab
  exact mem_filter.mpr ⟨mem_univ _,(hf.sub _ _ hab.le).symm ▸ hab.le⟩
 obtain ⟨B,hb,hB,he⟩:=hf.qmL hp zero_lt_one le_rfl
  (fun _ hx=>(mem_filter.mp hx).2) hX r rfl hδ
 refine ⟨r,hr.trans hs,B,?_,hb,?_⟩
 ·intro b hbb
  apply h
  apply (qmq S b).trans
  apply le_trans _ hc.1
  rw [sq,mul_assoc]
  exact mul_le_mul (Nat.cast_le.mpr hs) ((hB b hbb).2.trans
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.trans hs)) hp.le))
   (norm_nonneg _) (Nat.cast_nonneg _)
 have h₀:=hf.first
 rw [hfr] at h₀
 apply h₀.trans
 apply (mul_le_mul_of_nonneg_left he (by positivity:0≤(24:ℝ)^S.card)).trans
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_right (volume_cost hd hr hs) (Nat.cast_nonneg _)
lemma Dense.qgo (h:Dense A l) (hl:64≤ l) :
  ∃ r≤262144*l^4, ∃ B⊆4 • A - 4 • A,Boxed r B ∧
   (Fintype.card G:ℝ)≤ Real.exp (32*(262144*(l:ℝ)^4)^2)*B.card:=by
 obtain ⟨S,hs,he⟩:=h.bohr hl
 have hd:l≤262144*l^4:=
  (Nat.le_self_pow (by decide:(4:ℕ)≠0) l).trans (Nat.le_mul_of_pos_left _ (by decide))
 have hp:1≤262144*l^4:=by omega
 simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using qmN hp hd hs he
end qa.qg
namespace qa.qg
variable {G H:Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H] {A:Finset G} {M m n:ℕ}
set_option maxHeartbeats 1800000 in
lemma qmv {ι:Type} [DecidableEq ι] [Fintype ι]
  (hm:Fintype.card ι < m)
  (P:ι→(ι→ Fin m)→ Prop)
  (h : ∀ i v w,P i v→ P i w→(∀ j,j≠i→ v j=w j)→ v i=w i) :
  ∃ w, ∀ i, ¬P i w:=by
 have hm':0 < m:=by omega
 have:NeZero m:=⟨hm'.ne'⟩
 let W:=(univ:Finset (ι→ Fin m))
 let E:=fun i=>W.filter (P i)
 have he (i):(E i).card*m≤ W.card:=by
  have hh:(E i).card*(univ:Finset (Fin m)).card≤ W.card:=by
   rw [←card_product]
   apply card_le_card_of_injOn (fun p=>Function.update p.1 i p.2)
   ·exact fun _ _=>mem_univ _
   rintro ⟨v,a⟩ hv ⟨w,b⟩ hw e
   have hx : ∀ j,j≠i→ v j=w j:=by
    intro j hj
    simpa only [Function.update_of_ne hj] using congrFun e j
   refine Prod.ext (funext fun j => ?_) ?_
   ·by_cases hj:j=i
    ·subst j
     exact h i v w (mem_filter.mp (mem_product.mp hv).1).2
      (mem_filter.mp (mem_product.mp hw).1).2 hx
    exact hx j hj
   simpa using congrFun e i
  simpa using hh
 by_contra! hh
 have hS:W⊆univ.biUnion E:=by
  intro w hw
  obtain ⟨i,hi⟩:=hh w
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
 have h₁:=Nat.mul_le_mul_right m ((card_le_card hS).trans card_biUnion_le)
 rw [sum_mul] at h₁
 have h₂:=h₁.trans (sum_le_sum (fun i _=>he i))
 rw [sum_const,smul_eq_mul,card_univ,mul_comm] at h₂
 exact (Nat.mul_lt_mul_of_pos_right hm (card_pos.mpr (show W.Nonempty from univ_nonempty))).not_ge h₂
lemma qmw {x:ℝ} {i j:Fin m} {a b:ℤ} (hm:3*m≤ M)
  (ha : |x+(i.val:ℝ)*3 - (M:ℝ)*a| ≤ 1)
  (hb : |x+(j.val:ℝ)*3 - (M:ℝ)*b| ≤ 1):i=j:=by
 have h₁:(i.val:ℤ)*3 - j.val*3 - (M:ℤ)*(a-b)≤2:=by
  suffices (i.val:ℝ)*3 - j.val*3 - (M:ℝ)*((a:ℝ)-(b:ℝ))≤2 by exact_mod_cast this
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
 have h₂:(j.val:ℤ)*3 - i.val*3+(M:ℤ)*(a-b)≤2:=by
  suffices (j.val:ℝ)*3 - i.val*3+(M:ℝ)*((a:ℝ)-(b:ℝ))≤2 by exact_mod_cast this
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
 apply Fin.ext
 rcases lt_trichotomy a b with h|rfl|h
 ·have h':=mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega) (Int.ofNat_nonneg M)
  omega
 ·simp only [sub_self,mul_zero] at h₁ h₂
  omega
 ·have h':=mul_le_mul_of_nonneg_left (show 1≤ a-b by omega) (Int.ofNat_nonneg M)
  omega
def jy (G:Type) [AddCommGroup G]:Prop:=
 ∀ x:G,x≠0 → ∃ f:G →+ ℝ,f x=3
omit [DecidableEq G] in
set_option maxHeartbeats 1800000 in
lemma jy.avoid (hg:jy G) (D:Finset G)
  (hm:3*(D.card+1)≤ M) :
  ∃ u:G →+ ℝ, ∀ x∈D,x≠0 → ∀ a:ℤ,1 < |u x - M*(a:ℝ)|:=by
 choose! F hF using hg
 let U:=fun w:D→ Fin (D.card+1)=>fun x => ∑ i:D,((w i).val:ℝ)*F i x
 let P:=fun i:D=>fun w=>(i:G)≠0 ∧ ∃ a:ℤ, |U w i - M*(a:ℝ)| ≤ 1
 have h : ∀ i v w,P i v→ P i w→(∀ j,j≠i→ v j=w j)→ v i=w i:=by
  intro i v w hv hw he
  obtain ⟨hn,a,ha⟩:=hv
  obtain ⟨_,b,hb⟩:=hw
  unfold U at ha hb
  rw [←sum_erase_add _ _ (mem_univ i),hF _ hn] at ha hb
  have hs:(∑ j∈univ.erase i,((v j).val:ℝ)*F j i) =
    ∑ j∈univ.erase i,((w j).val:ℝ)*F j i:=
   sum_congr rfl fun j hj=>by rw [he j (mem_erase.mp hj).1]
  rw [hs] at ha
  exact qmw hm ha hb
 obtain ⟨w,hw⟩:=qmv (by simp:Fintype.card D < D.card+1) P h
 have hadd : ∀ a b,U w (a+b)=U w a+U w b:=by
  intro a b
  simp only [U,map_add,mul_add,sum_add_distrib]
 refine ⟨AddMonoidHom.mk' _ hadd,?_⟩
 intro x hx hn a
 exact lt_of_not_ge fun h=>hw ⟨x,hx⟩ ⟨hn,a,h⟩
def bucket (x:ℝ):Fin 64:=
 ⟨⌊64*Int.fract x⌋₊,(Nat.floor_lt (by positivity)).mpr
  (by have:=Int.fract_lt_one x; push_cast; linarith)⟩
lemma qmQ {x:ℝ} {i:Fin 64} (hi:bucket x=i) :
  |64*(x-⌊x⌋) - i.val| ≤ 1:=by
 subst i
 change |64*Int.fract x - (⌊64*Int.fract x⌋₊:ℝ)| ≤ 1
 have ht:0≤64*Int.fract x:=by positivity
 rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
 linarith [Nat.lt_floor_add_one (64*Int.fract x)]
lemma qux (A:Finset G) (u:G →+ ℝ) (M:ℕ) :
  ∃ C:Finset (G × ZMod M),C.image Prod.fst⊆A ∧
   A.card≤(C.image Prod.fst).card*64 ∧
   ∃ y:ℝ, ∀ z∈C, ∃ k:ℤ,(k:ZMod M)=z.2 ∧
    |64*(u z.1-k)-y| ≤ 1:=by
 classical
 obtain ⟨i,hi⟩:=qjm A (fun x=>bucket (u x))
 let B:=A.filter (fun x=>bucket (u x)=i)
 let C:=B.image (fun x=>(x,(⌊u x⌋:ZMod M)))
 have he:C.image Prod.fst=B:=by simp [C,image_image,Function.comp_def]
 refine ⟨C,he ▸ ?_,?_,i.val,?_⟩
 ·exact filter_subset _ _
 ·rw [he]
  simpa [B] using hi
 intro z hz
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
 exact ⟨⌊u x⌋,rfl,qmQ (mem_filter.mp hx).2⟩
lemma qkV {C:Finset (G × ZMod M)} {u:G →+ ℝ} {y:ℝ}
  (h : ∀ z∈C, ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
  (n:ℕ) (z:G × ZMod M) (hz:z∈n • C) :
  ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |64*(u z.1-k)-n*y| ≤ n:=by
 induction n generalizing z with
 | zero =>
  rw [zero_smul,Finset.mem_zero] at hz
  subst z
  exact ⟨0,by simp⟩
 | succ n ih =>
  rw [succ_nsmul] at hz
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hz
  obtain ⟨k,hk,he⟩:=ih _ ha
  obtain ⟨l,hl,hf⟩:=h _ hb
  refine ⟨k+l,by simp [hk,hl],?_⟩
  rw [Prod.fst_add,map_add,Int.cast_add,Nat.cast_succ,abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
lemma quz {C:Finset (G × ZMod M)} {u:G →+ ℝ} {y:ℝ}
  (h : ∀ z∈C, ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
  (z:G × ZMod M) (hz:z∈12 • C - 12 • C) :
  ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |u z.1-k| < 1:=by
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
 obtain ⟨k,hk,he⟩:=qkV h 12 _ ha
 obtain ⟨l,hl,hf⟩:=qkV h 12 _ hb
 refine ⟨k-l,by simp [hk,hl],?_⟩
 push_cast at he hf
 rw [Prod.fst_sub,map_sub,Int.cast_sub,abs_lt]
 constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
lemma qco (A B:Finset G) (n:ℕ):n • (A-B)=n • A - n • B:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [succ_nsmul,ih,succ_nsmul,succ_nsmul]
  ext x
  constructor
  ·intro hx
   obtain ⟨_,ha₀,_,hb₀,rfl⟩:=mem_add.mp hx
   obtain ⟨a,ha,b,hb',rfl⟩:=mem_sub.mp ha₀
   obtain ⟨c,hc,d,hd,rfl⟩:=mem_sub.mp hb₀
   exact mem_sub.mpr ⟨_,add_mem_add ha hc,_,add_mem_add hb' hd,by abel⟩
  intro hx
  obtain ⟨_,ha₀,_,hb₀,rfl⟩:=mem_sub.mp hx
  obtain ⟨a,ha,c,hc,rfl⟩:=mem_add.mp ha₀
  obtain ⟨b,hb,d,hd,rfl⟩:=mem_add.mp hb₀
  exact mem_add.mpr ⟨_,sub_mem_sub ha hb,_,sub_mem_sub hc hd,by abel⟩
lemma qfD (f:G →+ H) (A:Finset G):(A-A).image f=A.image f - A.image f:=by
 ext x
 constructor
 ·intro hx
  obtain ⟨_,ha₀,rfl⟩:=mem_image.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp ha₀
  rw [map_sub]
  exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
 intro hx
 obtain ⟨_,ha₀,_,hb₀,rfl⟩:=mem_sub.mp hx
 obtain ⟨a,ha,rfl⟩:=mem_image.mp ha₀
 obtain ⟨b,hb,rfl⟩:=mem_image.mp hb₀
 exact mem_image.mpr ⟨_,sub_mem_sub ha hb,map_sub f _ _⟩
lemma qlV (ha:A.Nonempty):0∈A-A:=by
 obtain ⟨a,ha⟩:=ha
 simpa using sub_mem_sub ha ha
lemma qoB {a b c:G} (ha:a∈n • (A-A)) (hb:b∈m • (A-A))
  (hc:c∈M • (A-A)):a+b-c∈(n+m+M) • (A-A):=by
 rw [add_nsmul,add_nsmul,sub_eq_add_neg (a+b)]
 refine add_mem_add (add_mem_add ha hb) ?_
 rw [qco] at hc ⊢
 obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hc
 rw [neg_sub]
 exact sub_mem_sub hy hx
set_option maxHeartbeats 1800000 in
lemma jy.quy (hg:jy G) (A:Finset G)
  (hm:3*((12 • (A-A)).card+1)≤ M) :
  ∃ C:Finset (G × ZMod M),C.image Prod.fst⊆A ∧
   A.card≤(C.image Prod.fst).card*64 ∧
   ∀ z∈12 • (C-C),z.1=0 ↔ z.2=0:=by
 obtain ⟨u,hu⟩:=hg.avoid _ hm
 obtain ⟨C,hc,hs,y,hy⟩:=qux A u M
 refine ⟨C,hc,hs,?_⟩
 intro z hz
 have hz₁:z.1∈12 • (A-A):=by
  have h₁:=mem_image_of_mem (AddMonoidHom.fst G (ZMod M)) hz
  rw [image_nsmul,qfD] at h₁
  exact nsmul_subset_nsmul_left (sub_subset_sub hc hc) h₁
 rw [qco] at hz
 obtain ⟨k,hk,he⟩:=quz hy z hz
 constructor
 ·intro e
  rw [e,map_zero,zero_sub,abs_neg] at he
  have hh : |k| < (1:ℤ):=by exact_mod_cast he
  have hk':k=0:=by have:=abs_lt.mp hh; omega
  rw [←hk,hk',Int.cast_zero]
 intro e
 rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
 obtain ⟨a,rfl⟩:=hk
 push_cast at he
 by_contra hn
 exact he.asymm (hu _ hz₁ hn a)
structure jW (f:G→ H) (A:Finset G):Prop where
 zero:f 0=0
 inj:Set.InjOn f A
 add : ∀ a∈A, ∀ b∈A,a+b∈A→ f (a+b)=f a+f b
lemma jW.mono {f:G→ H} {B:Finset G} (h:jW f A)
  (hb:B⊆A):jW f B:=
 ⟨h.zero,h.inj.mono (show (B:Set G)⊆A from hb),
  fun a ha b hb' hab=>h.add a (hb ha) b (hb hb') (hb hab)⟩
lemma qpZ {R:Finset (G × H)} (h₀:0∈R)
  (h : ∀ a∈R, ∀ b∈R, ∀ c∈R,a.1+b.1=c.1 ↔ a.2+b.2=c.2) :
  ∃ f:H→ G,jW f (R.image Prod.snd)∧(R.image Prod.snd).image f⊆R.image Prod.fst:=by
 have hs : ∀ y∈R.image Prod.snd, ∃ x,(x,y)∈R:=by
  intro y hy
  obtain ⟨⟨x,z⟩,hx,rfl⟩:=mem_image.mp hy
  exact ⟨x,hx⟩
 choose! f hf using hs
 have hz:(0:H)∈R.image Prod.snd:=mem_image_of_mem _ h₀
 refine ⟨f,⟨?_,?_,?_⟩,?_⟩
 ·have he:f 0+0=0:=(h _ (hf _ hz) _ h₀ _ h₀).mpr (add_zero _)
  simpa using he
 ·intro x hx y hy e
  have he:x+0=y:=(h _ (hf _ hx) _ h₀ _ (hf _ hy)).mp ((add_zero _).trans e)
  simpa using he
 ·intro a ha b hb hab
  exact ((h _ (hf _ ha) _ (hf _ hb) _ (hf _ hab)).mpr rfl).symm
 intro z hz
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
 exact mem_image_of_mem _ (hf _ hx)
set_option maxHeartbeats 1800000 in
lemma jy.model (hg:jy G) (ha:A.Nonempty)
  (hm:3*((12 • (A-A)).card+1)≤ M) :
  ∃ B:Finset (ZMod M),A.card≤ B.card*64 ∧
   ∃ f:ZMod M→ G,jW f (4 • B - 4 • B) ∧
    (4 • B - 4 • B).image f⊆4 • A - 4 • A:=by
 obtain ⟨C,hc,hs,hk⟩:=hg.quy A hm
 have hn:C.Nonempty:=by
  apply nonempty_iff_ne_empty.mpr
  intro e
  rw [e] at hs
  simp at hs
  exact ha.ne_empty hs
 let R:=4 • (C-C)
 have hz:(0:G × ZMod M)∈R:=by simpa [R] using nsmul_mem_nsmul (n:=4) (qlV hn)
 have hr : ∀ a∈R, ∀ b∈R, ∀ c∈R,a.1+b.1=c.1 ↔ a.2+b.2=c.2:=by
  intro a ha b hb c hc
  simpa only [Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,sub_eq_zero] using
   hk _ (qoB ha hb hc)
 obtain ⟨f,hf,he⟩:=qpZ hz hr
 let B:=C.image Prod.snd
 have hb:R.image Prod.snd=4 • B - 4 • B:=by
  change R.image (AddMonoidHom.snd G (ZMod M))=_
  unfold R
  rw [image_nsmul,qfD,qco]
  rfl
 have ha':R.image Prod.fst⊆4 • A - 4 • A:=by
  change (4 • (C-C)).image (AddMonoidHom.fst G (ZMod M))⊆_
  rw [image_nsmul,qfD,qco]
  exact sub_subset_sub (nsmul_subset_nsmul_left hc) (nsmul_subset_nsmul_left hc)
 rw [hb] at hf he
 refine ⟨B,?_,f,hf,he.trans ha'⟩
 have hinj:Set.InjOn Prod.snd (C:Set (G × ZMod M)):=by
  intro x hx y hy e
  have hv:x-y∈12 • (C-C):=by
   apply nsmul_subset_nsmul_right (qlV hn) (show 1≤12 by decide)
   rw [one_smul]
   exact sub_mem_sub hx hy
  have hv':=(hk _ hv).mpr (sub_eq_zero.mpr e)
  exact Prod.ext (sub_eq_zero.mp hv') e
 exact hs.trans (Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_image_iff.mpr hinj).symm))
end qa.qg
namespace qa.qg
variable {G H:Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H] {A:Finset G} {m n:ℕ}
variable {f:G→ H} {v:G}
lemma qgP (A:Finset G) (v:G) (m:ℕ):A⊆extend A v m:=
 fun b hb=>vG.mpr ⟨0,by simp [interval],b,hb,by simp⟩
lemma jW.nat (h:jW f A) (hn : ∀ i:ℕ,i≤ n→ i • v∈A) :
  f (n • v)=n • f v:=by
 induction n with
 | zero=>simp [h.zero]
 | succ n ih =>
  have hv:v∈A:=by simpa using hn 1 (by omega)
  rw [succ_nsmul,h.add _ (hn _ (by omega)) _ hv,ih (fun i hi=>hn _ (by omega)),succ_nsmul]
  simpa [←succ_nsmul] using hn (n+1) le_rfl
lemma jW.int (h:jW f A) {i:ℤ} (hi:i∈interval m)
  (hv : ∀ j∈interval m,j • v∈A):f (i • v)=i • f v:=by
 obtain ⟨n,rfl|rfl⟩:=Int.eq_nat_or_neg i
 ·rw [natCast_zsmul,natCast_zsmul]
  apply h.nat
  intro j hj
  rw [←natCast_zsmul]
  apply hv
  simp only [interval,mem_Icc] at hi ⊢
  omega
 have hz:(0:G)∈A:=by simpa using hv 0 (by simp [interval])
 have hi' : ∀ j:ℕ,j≤ n→ j • v∈A:=by
  intro j hj
  rw [←natCast_zsmul]
  apply hv
  simp only [interval,mem_Icc] at hi ⊢
  omega
 have hm:=hv _ hi
 rw [neg_smul,natCast_zsmul] at hm
 rw [neg_smul,neg_smul,natCast_zsmul,natCast_zsmul,←h.nat hi']
 apply eq_neg_of_add_eq_zero_left
 rw [←h.add _ hm _ (hi' _ le_rfl) (by simpa),neg_add_cancel,h.zero]
lemma jW.qiy (h:jW f (extend A v m)) (ha:0∈A) :
  (extend A v m).image f=extend (A.image f) (f v) m:=by
 have hv : ∀ j∈interval m,j • v∈extend A v m:=
  fun j hj=>vG.mpr ⟨j,hj,0,ha,add_zero _⟩
 have he (i) (hi:i∈interval m) (a) (hx:a∈A) :
   f (i • v+a)=i • f v+f a:=by
  rw [h.add _ (hv _ hi) _ (qgP _ _ _ hx)
   (vG.mpr ⟨i,hi,a,hx,rfl⟩),h.int hi hv]
 ext x
 constructor
 ·intro hx
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
  obtain ⟨i,hi,a,ha,rfl⟩:=vG.mp hz
  exact vG.mpr ⟨i,hi,f a,mem_image_of_mem _ ha,(he i hi a ha).symm⟩
 intro hx
 obtain ⟨i,hi,b,hb,rfl⟩:=vG.mp hx
 obtain ⟨a,ha,rfl⟩:=mem_image.mp hb
 exact mem_image.mpr ⟨_,vG.mpr ⟨i,hi,a,ha,rfl⟩,he i hi a ha⟩
lemma Boxed.qwA (hb:Boxed n A) (hf:jW f A) :
  Boxed n (A.image f):=by
 induction hb with
 | @base B hz h =>
  refine .base (by simpa [hf.zero] using mem_image_of_mem f hz) ?_
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hb
  refine mem_image.mpr ⟨x-y,h x hx y hy,eq_sub_iff_add_eq.mpr ?_⟩
  rw [←hf.add _ (h x hx y hy) _ hy (by simpa),sub_add_cancel]
 | @step k B v m h he ih =>
  have hm:=hf.mono (qgP _ _ _)
  rw [hf.qiy h.jo]
  refine .step _ _ (ih hm) ?_
  rw [←hf.qiy h.jo,card_image_iff.mpr hf.inj,card_image_iff.mpr hm.inj,he]
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] {A:Finset G} {M m n:ℕ}
open Real
structure Small (A:Finset G) (k:ℕ):Prop where
 pos:0 < k
 nonempty:A.Nonempty
 diff:((A-A).card:ℝ)≤ exp k*A.card
variable {k:ℕ}
lemma Small.growth (h:Small A k) (m n:ℕ) :
  ((m • A - n • A).card:ℝ)≤ exp (((m:ℝ)+n)*k)*A.card:=by
 have ha:(0:ℝ) < A.card:=by exact_mod_cast card_pos.mpr h.nonempty
 have hh:=(NNRat.cast_le (K:=ℝ)).mpr
  (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
 push_cast at hh
 apply hh.trans
 rw [←Nat.cast_add,Real.exp_nat_mul]
 exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
  ((div_le_iff₀ ha).mpr h.diff) _) ha.le
set_option maxHeartbeats 1800000 in
lemma Small.model (h:Small A k) (hg:jy G) :
  ∃ M:ℕ, ∃ _:NeZero M, ∃ B:Finset (ZMod M),Dense B (512*k) ∧
   A.card≤ B.card*64 ∧ ∃ f:ZMod M→ G,jW f (4 • B - 4 • B) ∧
    (4 • B - 4 • B).image f⊆4 • A - 4 • A:=by
 let D:=12 • (A-A)
 let M:=3*(D.card+1)
 have hM:NeZero M:=⟨by unfold M; omega⟩
 obtain ⟨B,hb,hf⟩:=hg.model h.nonempty (le_refl M)
 refine ⟨M,hM,B,?_,hb,hf⟩
 have hd:(D.card:ℝ)≤ exp (24*k)*A.card:=by
  simpa only [D,qco,Nat.cast_ofNat,show (12:ℝ)+12=24 by norm_num]
   using h.growth 12 12
 have hh:(1:ℝ)≤ D.card:=by
  exact_mod_cast card_pos.mpr (show D.Nonempty from (h.nonempty.sub h.nonempty).nsmul)
 have hk:(1:ℝ)≤ k:=by exact_mod_cast h.pos
 have hc:(384:ℝ)≤ exp (40*k):=by
  have he:(41:ℝ)≤ exp (20*k)*2:=by linarith [add_one_le_exp (20*k)]
  rw [show 40*(k:ℝ)=20*k+20*k by ring,Real.exp_add]
  nlinarith
 unfold Dense
 rw [ZMod.card]
 calc
  (M:ℝ)≤6*D.card:=by unfold M; push_cast; linarith
  _≤6*(exp (24*k)*(B.card*64)):=by
   gcongr
   exact hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (exp_pos _).le)
  _=384*exp (24*k)*B.card:=by ring
  _≤ exp (40*k)*exp (24*k)*B.card:=by gcongr
  _=exp (((512*k:ℕ):ℝ)/8)*B.card:=by
   rw [←Real.exp_add]
   push_cast
   ring_nf
def js (k:ℕ):ℕ:=262144*(512*k)^4
def loss (k:ℕ):ℝ:=64*(js k:ℝ)^2
lemma qtI (k:ℕ):k≤ js k:=by
 unfold js
 exact (Nat.le_mul_of_pos_left _ (by decide:0 < 512)).trans
  ((Nat.le_self_pow (by decide:(4:ℕ)≠0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
set_option maxHeartbeats 1800000 in
lemma Small.qgo (h:Small A k) (hg:jy G) :
  ∃ r≤ js k, ∃ U⊆4 • A - 4 • A,Boxed r U ∧
   (A.card:ℝ)≤ exp (loss k)*U.card:=by
 obtain ⟨M,i,B,hd,hb,f,hf,he⟩:=h.model hg
 have hp:=h.pos
 obtain ⟨r,hr,T,ht,hT,hc⟩:=hd.qgo (by omega)
 have h₁:=hf.mono ht
 refine ⟨r,hr,T.image f,(image_mono f ht).trans he,hT.qwA h₁,?_⟩
 rw [card_image_iff.mpr h₁.inj]
 have h₂:(A.card:ℝ)≤(Fintype.card (ZMod M):ℝ)*64:=by
  exact_mod_cast hb.trans (Nat.mul_le_mul_right _ (card_le_univ B))
 have h₃:(64:ℝ)≤ exp (32*(js k:ℝ)^2):=by
  have ht:(1:ℝ)≤ js k:=by exact_mod_cast hp.trans_le (qtI k)
  rw [show 32*(js k:ℝ)^2=16*(js k:ℝ)^2+16*(js k:ℝ)^2 by ring,
   Real.exp_add]
  have hu:=add_one_le_exp (16*(js k:ℝ)^2)
  have:8≤ exp (16*(js k:ℝ)^2):=by nlinarith
  nlinarith
 apply h₂.trans
 apply (mul_le_mul hc h₃ (by norm_num) (by positivity)).trans
 rw [mul_right_comm,←Real.exp_add]
 unfold loss js
 push_cast
 ring_nf
 exact le_rfl
end qa.qg
namespace qa.qg
variable {G:Type} [AddCommGroup G] [DecidableEq G] {A:Finset G}
open Real
variable {k:ℕ}
omit [DecidableEq G] in
lemma jy.qsz (h : ∀ x:G,x≠0 → ∃ f:G →+ ℝ,f x≠0) :
  jy G:=by
 intro x hx
 obtain ⟨f,hf⟩:=h x hx
 refine ⟨(3/f x) • f,?_⟩
 rw [AddMonoidHom.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf]
lemma jy.singleton (hg:jy G) (hz:0∈A)
  (hs : ∀ a∈A, ∀ b∈A,a-b∈A):A = {0}:=by
 apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
 intro x hx
 apply mem_singleton.mpr
 by_contra he
 obtain ⟨f,hf⟩:=hg _ he
 obtain ⟨y,hy,hm⟩:=exists_max_image A f ⟨0,hz⟩
 have hl:=hm _ (hs _ hy _ (hs _ hz _ hx))
 rw [map_sub,map_sub,map_zero,hf] at hl
 linarith
set_option maxHeartbeats 1800000 in
lemma Small.cover (hg:jy G) (h:Small A k) :
  ∃ r≤ js k, ∃ U⊆4 • A - 4 • A,Boxed r U ∧
   (A.card:ℝ)≤ exp (loss k)*U.card ∧
   ∃ F⊆A,(F.card:ℝ)≤ exp (9*k+loss k)∧A⊆F+(U-U):=by
 obtain ⟨r,hr,U,hu,hU,hc⟩:=h.qgo hg
 refine ⟨r,hr,U,hu,hU,hc,ruzsa_covering_add ⟨0,hU.jo⟩ ?_⟩
 have hs:A+U⊆5 • A - 4 • A:=by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
  obtain ⟨c,hc',d,hd,rfl⟩:=mem_sub.mp (hu hb)
  rw [←add_sub_assoc]
  apply sub_mem_sub _ hd
  rw [show 5=4+1 by decide,succ_nsmul,add_comm]
  exact add_mem_add ha hc'
 have hv:((5 • A - 4 • A).card:ℝ)≤ exp (9*k)*A.card:=by
  simpa only [Nat.cast_ofNat,show (5:ℝ)+4=9 by norm_num] using h.growth 5 4
 rw [Real.exp_add,mul_assoc]
 exact ((Nat.cast_le.mpr (card_le_card hs)).trans hv).trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
end qa.qg
end
section
open Finset
open scoped ComplexConjugate
namespace qa
def qma (E:Subfield ℂ):Prop:=∀ z∈E,conj z∈E
end qa
end
section
open Finset
namespace qa.qc
open scoped ComplexConjugate
lemma qvy {S:Set ℂ} (hs : ∀ u∈S, ‖u‖ = 1) :
  qma (Subfield.closure S):=by
 have h:Subfield.closure S≤(Subfield.closure S).comap (starRingEnd ℂ):=by
  apply Subfield.closure_le.mpr
  intro z hz
  rw [SetLike.mem_coe,Subfield.mem_comap, ←Complex.inv_eq_conj (hs z hz)]
  exact (Subfield.closure S).inv_mem (Subfield.subset_closure hz)
 exact fun _ hz=>h hz
end qa.qc
end
section
open Cardinal
namespace qa
lemma qpv {K L:Type} [Field K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (f:K →+* ℂ) :
  ∃ g:L →+* ℂ, ∀ x,g (algebraMap K L x)=f x:=by
 let:Algebra K ℂ:=f.toAlgebra
 let g:L→ₐ[K] ℂ:=IsAlgClosed.lift
 exact ⟨g.toRingHom,fun x=>g.commutes x⟩
end qa
end
section
open Finset qa.qg Real
namespace qa.Scale
open qc
variable {κ:Type} [Fintype κ]
def corner (κ:Type):(κ→ℤ) →+ (κ→ℝ):=
 AddMonoidHom.mk' (fun x i=>(x i:ℝ)) (by simp [funext_iff])
end qa.Scale
end
section
open Finset NumberField
namespace qa.qh
variable {K:Type} [Field K] [NumberField K]
def emb (σ:K →+* ℂ):𝓞 K →+* ℂ:=σ.comp (algebraMap (𝓞 K) K)
lemma qfs (K:Type) [Field K] [NumberField K] (R:ℝ) :
  {x:𝓞 K | ∀ σ:K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite:=by
 refine Set.Finite.of_injOn (f:=algebraMap (𝓞 K) K) ?_
  RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
 exact fun x hx=>⟨RingOfIntegers.isIntegral_coe x,hx⟩
def box (K:Type) [Field K] [NumberField K] (R:ℝ):Finset (𝓞 K):=
 (qfs K R).toFinset
@[simp] theorem qy {R:ℝ} {x:𝓞 K} :
  x∈box K R ↔ ∀ σ:K →+* ℂ, ‖emb σ x‖ ≤ R:=
 Set.Finite.mem_toFinset _
lemma qgO {x y:𝓞 K} {R S:ℝ} (hx:x∈box K R) (hy:y∈box K S) :
  x-y∈box K (R+S):=by
 refine qy.mpr fun σ => ?_
 rw [map_sub]
 exact (norm_sub_le ..).trans (add_le_add (qy.mp hx σ) (qy.mp hy σ))
lemma qgt {A:Finset (𝓞 K)} {R:ℝ} (h:A⊆box K R)
  {m:ℕ} (hm:2*R < (m:ℝ)) :
  Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m:𝓞 K)})) (A:Set (𝓞 K)):=by
 intro x hx y hy e
 obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
 by_cases h0:v=0
 ·exact sub_eq_zero.mp (by simpa [h0] using hv)
 obtain ⟨σ,hσ⟩ : ∃ σ:K →+* ℂ,1 ≤ ‖emb σ v‖:=exists_conjugate_one_le_norm h0
 have hxy:=qy.mp (qgO (h hx) (h hy)) σ
 rw [hv,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hxy
 have:=le_mul_of_one_le_right (Nat.cast_nonneg m:(0:ℝ)≤ m) hσ
 linarith
lemma qeM {R:ℝ} (K:Type) [Field K] [NumberField K]
  {m:ℕ} (hm:2*R < (m:ℝ)) (hpos:m≠0) :
  (box K R).card≤ m^Module.finrank ℚ K:=by
 let I:Ideal (𝓞 K):=Ideal.span {(m:𝓞 K)}
 have hc:Nat.card (𝓞 K ⧸ I)=m^Module.finrank ℚ K:=by
  change Ideal.absNorm I=_
  unfold I
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
 have:Finite (𝓞 K ⧸ I):=Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hpos)
 have hi:=qgt (K:=K) (A:=box K R) (Subset.refl _) hm
 have hcard:=Nat.card_le_card_of_injective
  (fun x : ↥(box K R)=>Ideal.Quotient.mk I x) (fun x y he =>
   Subtype.ext (hi x.property y.property he))
 rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
 exact hcard
lemma qcg (K:Type) [Field K] [NumberField K] {R:ℝ} (hr:0≤ R) :
  ((box K R).card:ℝ)≤(2*R+1)^Module.finrank ℚ K:=by
 have hm:2*R < (↑(⌊2*R⌋₊ + 1):ℝ):=by push_cast; exact Nat.lt_floor_add_one _
 apply le_trans (Nat.cast_le.mpr (qeM K hm (Nat.succ_ne_zero _)))
 push_cast
 exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0≤2*R by positivity)]) _
end qa.qh
end
section
open Finset NumberField IsDedekindDomain
namespace qa.qh
variable {K:Type} [Field K] [NumberField K]
abbrev Place (K:Type) [Field K] [NumberField K]:=HeightOneSpectrum (𝓞 K)
end qa.qh
end
section
open Finset NumberField IsDedekindDomain Filter
open scoped nonZeroDivisors Topology
namespace qa.qh
abbrev NZ (K:Type) [Field K] [NumberField K]:=↥(Ideal (𝓞 K))⁰
variable {K:Type} [Field K] [NumberField K]
def sizeI (I:NZ K):ℝ:=Ideal.absNorm (I:Ideal (𝓞 K))
lemma qft (K:Type) [Field K] [NumberField K] (X:ℝ) :
  {I:NZ K | sizeI I≤ X}.Finite:=by
 apply (Ideal.finite_setOfPred_absNorm_le₀ (S:=𝓞 K) ⌈X⌉₊).subset
 intro I hI
 exact Nat.cast_le (α:=ℝ) |>.mp ((show sizeI I≤ X from hI).trans (Nat.le_ceil _))
def qd (p:Place K):ℝ:=Ideal.absNorm p.asIdeal
lemma qab (p:Place K):1 < qd p:=by
 unfold qd
 exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
lemma qcX (p:Place K):2≤ qd p:=by
 unfold qd
 exact_mod_cast (show 2≤ Ideal.absNorm p.asIdeal from
  NumberField.HeightOneSpectrum.one_lt_absNorm p)
lemma qO (p:Place K):0 < qd p:=one_pos.trans (qab p)
def primeNZ (p:Place K):NZ K:=⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩
end qa.qh
end
section
open Finset NumberField
namespace qa.qh
variable {K:Type} [Field K] [NumberField K]
lemma qgn:Function.Injective (@primeNZ K _ _):=by
 intro p q h
 exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
lemma qfu (K:Type) [Field K] [NumberField K] (X:ℝ) :
  {p:Place K | qd p≤ X}.Finite:=
 (qft K X).preimage qgn.injOn
def places (K:Type) [Field K] [NumberField K] (X:ℝ):=(qfu K X).toFinset
@[simp] theorem qaZ {X:ℝ} {p:Place K} : p∈places K X ↔ qd p≤ X:=
 Set.Finite.mem_toFinset _
end qa.qh
namespace qa.qh
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
def qi (v:𝓞 K):Ideal (𝓞 K):=Ideal.span {v}
omit [NumberField K] in
@[simp] theorem qY {v:𝓞 K} : qi v≠0 ↔ v≠0:=
 not_congr Ideal.span_singleton_eq_bot
lemma qaw (v:𝓞 K) :
  (Ideal.absNorm (qi v):ℝ) = ∏ σ:K →+* ℂ, ‖emb σ v‖:=by
 have he:(Algebra.norm ℚ) (v:K)=algebraMap ℤ ℚ ((Algebra.norm ℤ) v):=
  Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ ℤ⁰ v
 rw [qi,Ideal.absNorm_span_singleton,←qdZ]
 ·have h : ∀ w:InfinitePlace K, ‖emb w.embedding v‖ = w v:=
   fun w=>InfinitePlace.norm_embedding_eq w _
  simp_rw [h]
  rw [InfinitePlace.prod_eq_abs_norm,he]
  simp
 ·intro σ τ h
  change ‖σ v‖ = ‖τ v‖
  rw [h]
  simp
lemma qcP {R:ℝ} {v:𝓞 K} (h:v∈box K R) :
  (Ideal.absNorm (qi v):ℝ)≤ R^Module.finrank ℚ K:=by
 rw [qaw]
 apply (prod_le_prod (fun σ _=>norm_nonneg _) (fun σ _=>qy.mp h σ)).trans_eq
 rw [prod_const,card_univ,Embeddings.card]
end qa.qh
end
section
open Finset NumberField
open qa.qh
namespace qa.qb
variable (F:qb)
def conjHom:F.K →+* F.K:=(starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
 (fun z=>F.stable z z.property)
lemma qeV:Function.Involutive F.conjHom:=by
 intro z
 exact Subtype.ext (Complex.conj_conj (z:ℂ))
end qa.qb
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qr
open qa.qh qc
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x:𝕜}
abbrev val (v:Place 𝕜):=v.valuation 𝕜
abbrev O (v:Place 𝕜):=(val v).valuationSubring
abbrev Res (v:Place 𝕜):=IsLocalRing.ResidueField (O v)
lemma integer (v:Place 𝕜) (x:𝓞 𝕜):val v (algebraMap _ 𝕜 x)≤1:=
 (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v:Place 𝕜):𝓞 𝕜 →+* O v:=
 (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x=>integer v x)
lemma qgv {a b:O v} :
  IsLocalRing.residue _ a=IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1:=by
 rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,
  Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
 rfl
def reduce (v:Place 𝕜):(𝓞 𝕜 ⧸ v.asIdeal) →+* Res v:=
 Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
  intro a ha
  rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
   Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  exact (v.valuation_lt_one_iff_mem a).mpr ha)
lemma onto (v:Place 𝕜):Function.Surjective (reduce v):=by
 intro r
 obtain ⟨a,rfl⟩:=IsLocalRing.residue_surjective r
 have ha:val v a≤1:=a.property
 obtain ⟨x,hx⟩:=v.exists_valuation_sub_lt_of_integer ha 1
 refine ⟨Ideal.Quotient.mk _ x, ?_⟩
 change IsLocalRing.residue _ (inc v x)=IsLocalRing.residue _ a
 rw [qgv]
 exact hx
lemma qch (v:Place 𝕜):Nat.card (Res v)=Ideal.absNorm v.asIdeal:=by
 let _:v.asIdeal.IsMaximal:=v.isMaximal
 let _:=Ideal.Quotient.field v.asIdeal
 exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective,onto v⟩).symm
instance resFinite (v:Place 𝕜):Finite (Res v):=
 Nat.finite_of_card_ne_zero (by rw [qch]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v:Place 𝕜):=ringChar (Res v)
lemma natPrime (v:Place 𝕜):Nat.Prime (prime v):=
 CharP.char_is_prime (Res v) _
end qa.qr
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.va
open qa.qh qc qr
variable {p:qf}
open NumberField IsDedekindDomain
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜]
lemma qdX (p:Place 𝕜):prime p≤ Ideal.absNorm p.asIdeal:=by
 let _:Fact (prime p).Prime:=⟨natPrime p⟩
 let f:=ZMod.castHom (dvd_refl (prime p)) (Res p)
 have h:=Nat.card_le_card_of_injective f f.injective
 rwa [qr.qch,Nat.card_eq_fintype_card,ZMod.card] at h
end qa.va
end
section
open Finset Real Filter
namespace qa.qq
variable {f g:ℝ→ℝ} {a b c:ℝ}
def Rate (f:ℝ→ℝ) (a:ℝ):=
 ∀ b:ℝ,a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
lemma Rate.lt (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x < exp (b*x):=by
 obtain ⟨c,ha,hc⟩:=exists_between hb
 filter_upwards [h c ha,eventually_gt_atTop 0] with x hx hx'
 exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb:=@qa.qq.Rate.lt
lemma Rate.le (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x≤ exp (b*x):=(h.lt hb).mono fun _ h=>h.le
abbrev _root_.pRa:=@qa.qq.Rate.le
lemma Rate.const (t:ℝ):Rate (fun _=>t) 0:=fun _ h=>grows h |t|
abbrev _root_.pRc:=@qa.qq.Rate.const
lemma Rate.self:Rate (fun x=>x) 0:=by
 intro b hb
 filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
 rw [abs_of_nonneg hx',show b*x=b/2*x+b/2*x by ring,exp_add]
 have ht:b/2*x≤ exp (b/2*x):=by linarith [add_one_le_exp (b/2*x)]
 exact le_trans (le_of_eq (show x=2/b*(b/2*x) by field_simp))
  (mul_le_mul hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd:=@qa.qq.Rate.self
lemma Rate.power (a:ℝ):Rate (fun x=>exp (a*x)) a:=by
 intro b hb
 filter_upwards [eventually_ge_atTop 0] with x hx
 rw [abs_of_pos (exp_pos _)]
 exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
abbrev _root_.pRe:=@qa.qq.Rate.power
lemma Rate.mul (h:Rate f a) (k:Rate g b):Rate (fun x=>f x*g x) (a+b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between (show a < c-b by linarith)
 filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
 rw [abs_mul,show c*x=u*x+(c-u)*x by ring,exp_add]
 exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh:=@qa.qq.Rate.mul
lemma Rate.div (h:Rate f a) (b:ℝ):Rate (fun x=>f x/exp (b*x)) (a-b):=by
 simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
abbrev _root_.pRg:=@qa.qq.Rate.div
lemma Rate.pow (h:Rate f a) (n:ℕ):Rate (fun x=>f x^n) (n*a):=by
 induction n with
 | zero=>simpa using Rate.const 1
 | succ n ih =>
  simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf:=@qa.qq.Rate.pow
lemma Rate.add (h:Rate f a) (k:Rate g b):Rate (fun x=>f x+g x) (max a b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between hc
 filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
  grows (sub_pos.mpr hv) 2] with x hx hy hz
 calc
  _ ≤ |f x| + |g x|:=abs_add_le _ _
  _≤ exp (u*x)+exp (u*x):=add_le_add hx hy
  _≤ exp (c*x):=by
   rw [←two_mul,show c*x=(c-u)*x+u*x by ring,exp_add]
   exact mul_le_mul_of_nonneg_right hz (exp_pos _).le
abbrev _root_.pRi:=@qa.qq.Rate.add
lemma Rate.mono (h:Rate f a) (hb:a≤ b):Rate f b:=
 fun c hc=>h c (hb.trans_lt hc)
lemma Rate.ceil (h:Rate f 0):Rate (fun x=>(⌈f x⌉₊ : ℝ)) 0:=by
 intro c hc
 filter_upwards [h c hc,(Rate.const 2 |>.mul h).le (b:=c) (by simpa),
  grows hc 2] with x hx hy hz
 rw [abs_of_nonneg (by positivity)]
 by_cases hf:f x≤0
 ·simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
 ·linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
lemma Rate.small (h:Rate f a) (ha:a < 0) (ht:0 < b) :
  ∀ᶠ x in atTop,f x≤ b:=by
 obtain ⟨c,ha,hc⟩:=exists_between ha
 filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
 rw [neg_mul,exp_neg,inv_le_inv₀ ht (exp_pos _)] at hy
 exact hx.trans hy
lemma Rate.subpower (h:Rate f a) (hb:0 < b) :
  ∀ᶠ x in atTop,f x≤ exp (exp (b*x)):=by
 filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b:=b) (by simpa)]
  with x hx hy
 exact hx.trans (exp_le_exp.mpr hy)
end qa.qq
namespace qa.qq
variable {a:ℝ}
open qa.qh qr qc NumberField
variable {x C δ:ℝ}
def big (δ x:ℝ):=exp (exp (δ*x))
lemma qaN (hd:0 < δ) (C:ℝ) : ∀ᶠ x in atTop,C≤ big δ x:=
 (Rate.const C).subpower hd
lemma qdl (a x:ℝ):1≤ big a x:=one_le_exp_iff.mpr (exp_pos _).le
end qa.qq
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qk
open qc qa.qg
variable {P U A B:Finset ℂ} {x y p t:ℂ} {H:ℝ} {k m r:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
lemma detects:jy ℂ:=by
 apply jy.qsz
 intro x hx
 by_cases h:x.re=0
 ·exact ⟨Complex.imAddGroupHom,fun he=>hx (Complex.ext h he)⟩
 ·exact ⟨Complex.reAddGroupHom,h⟩
def sides (M:ι→ℕ):Finset (ι→ℤ):=Fintype.piFinset fun i=>interval (M i)
def form (β:ι→ℂ) (u:ι→ℤ):ℂ:=∑ i,(u i:ℂ)*β i
@[simp] theorem jb {u:ι→ℤ} : u∈sides M ↔ ∀ i,u i∈interval (M i):=
 Fintype.mem_piFinset
lemma jZ (M:ι→ℕ):(sides M).card = ∏ i,(2*M i+1):=by
 simp [sides,Fintype.card_piFinset]
@[simp] theorem qex (M:ι→ℕ):0∈sides M:=by simp [interval]
lemma qat (β:ι→ℂ) (u v:ι→ℤ) :
  form β (u-v)=form β u - form β v:=by
 simp [form,sub_mul,sum_sub_distrib]
lemma qdz (β:ι→ℂ) (u v:ι→ℤ) :
  form β (u+v)=form β u+form β v:=by
 simp [form,add_mul,sum_add_distrib]
structure qA (B:Finset ℂ) (β:ι→ℂ) (M:ι→ℕ):Prop where
 positive : ∀ i,0 < M i
 image:(sides M).image (form β)=B
 size:(sides M).card=B.card
lemma qA.inj (h:qA B β M):Set.InjOn (form β) (sides M:Set (ι→ℤ)):=
 card_image_iff.mp (h.image ▸ h.size.symm:((sides M).image (form β)).card=_)
lemma qA.base :
  qA {0} (fun _:Fin 0=>(0:ℂ)) (fun _=>0):=by
 refine ⟨fun i=>Fin.elim0 i,?_,?_⟩
 ·ext x
  simp [form,eq_comm]
 ·simp [jZ]
set_option maxHeartbeats 1800000 in
lemma qA.step {β:Fin r→ℂ} {M:Fin r→ℕ} (h:qA B β M) (v:ℂ)
  (hm:0 < m) (he:(extend B v m).card=(2*m+1)*B.card) :
  qA (extend B v m) (Fin.cons (α:=fun _=>ℂ) v β)
   (Fin.cons (α:=fun _=>ℕ) m M):=by
 refine ⟨?_,?_,?_⟩
 ·intro i
  cases i using Fin.cases with
  | zero=>exact hm
  | succ i=>simpa using h.positive i
 ·rw [←h.image]
  ext x
  simp only [mem_image,vG,form,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  constructor
  ·rintro ⟨u,hu,rfl⟩
   rw [jb] at hu
   exact ⟨u 0,hu 0,_,⟨fun i=>u i.succ,jb.mpr fun i =>
    by simpa using hu i.succ,rfl⟩,by simp [zsmul_eq_mul]⟩
  ·rintro ⟨j,hj,_,⟨u,hu,rfl⟩,rfl⟩
   refine ⟨Fin.cons (α:=fun _=>ℤ) j u,jb.mpr ?_,by simp [zsmul_eq_mul]⟩
   intro i
   cases i using Fin.cases with
   | zero=>exact hj
   | succ i=>simpa using jb.mp hu i
 ·rw [jZ,Fin.prod_univ_succ,he,←h.size,jZ]
  simp
lemma unpack (h:Boxed k B) :
  ∃ r≤ k, ∃ (β:Fin r→ℂ) (M:Fin r→ℕ),qA B β M:=by
 induction h with
 | base h₀ hB =>
  rw [detects.singleton h₀ hB]
  exact ⟨0,le_rfl,_,_,qA.base⟩
 | @step k B v m hB he ih =>
  obtain ⟨r,hr,β,M,h⟩:=ih
  by_cases hm:m=0
  ·have h':=qgP B v m
   have:B=extend B v m:=eq_of_subset_of_card_le h' (by rw [he,hm];simp)
   rw [←this]
   exact ⟨r,by omega,β,M,h⟩
  ·exact ⟨r+1,by omega,_,_,h.step v (Nat.pos_of_ne_zero hm) he⟩
lemma qas (β:ι→ℂ) (i:ι) (t:ℤ) :
  form β (Pi.single i t)=(t:ℂ)*β i:=by
 simp [form,Pi.single_apply,ite_mul]
lemma qA.qer (h:qA B β M) (i:ι):Pi.single i (1:ℤ)∈sides M:=by
 rw [jb]
 intro j
 have:=h.positive j
 rw [interval,mem_Icc,Pi.single_apply]
 split <;> omega
lemma qA.nonzero (h:qA B β M) (i:ι):β i≠0:=by
 intro he
 have H:=h.inj (h.qer i) (qex M)
  (show form β _=form β 0 by rw [qas,he]; simp [form])
 simpa using congrFun H i
structure Chart (P:Finset ℂ) (ι:Type) [Fintype ι] [DecidableEq ι] where
 β:ι→ℂ
 M:ι→ℕ
 U:Finset ℂ
 A:Finset ℂ
 proper:qA U β M
 inside:U⊆4 • P - 4 • P
 offsets:A⊆P
 label:ℂ→ℂ
 coeff:ℂ→ι→ℤ
 mem : ∀ p∈P,label p∈A
 bound : ∀ p∈P, ∀ i, |(coeff p i:ℝ)| ≤ 2*M i
 value : ∀ p∈P,p=label p+form β (coeff p)
lemma chart (hp:qA U β M) (hi:U⊆4 • P - 4 • P)
  (ha:A⊆P) (hc:P⊆A+(U - U)) :
  ∃ a:Chart P ι,a.U=U∧a.A=A:=by
 have h (p:ℂ) (h:p∈P) : ∃ (x:ℂ) (u:ι→ℤ),
   x∈A∧(∀ i, |(u i:ℝ)| ≤ 2*M i)∧p=x+form β u:=by
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_add.mp (hc h)
  obtain ⟨v,hv,w,hw,rfl⟩:=mem_sub.mp hy
  rw [←hp.image] at hv hw
  obtain ⟨v,hv',rfl⟩:=mem_image.mp hv
  obtain ⟨w,hw',rfl⟩:=mem_image.mp hw
  refine ⟨x,v-w,hx,?_,by rw [qat]⟩
  intro i
  rw [Pi.sub_apply,Int.cast_sub]
  exact (abs_sub _ _).trans (by linarith [qfH (jb.mp hv' i),qfH (jb.mp hw' i)])
 choose! x u hx hu he using h
 exact ⟨⟨β,M,U,A,hp,hi,ha,x,u,hx,hu,he⟩,rfl,rfl⟩
lemma qtB (h:qg.Small P k) :
  ∃ r≤ js k, ∃ a:Chart P (Fin r),(P.card:ℝ)≤ exp (qg.loss k)*a.U.card ∧
   (a.A.card:ℝ)≤ exp (9*k+qg.loss k):=by
 obtain ⟨m,hm,U,hU,hp,hs,A,ha,hb,hc⟩:=h.cover detects
 obtain ⟨r,hr,β,M,h⟩:=unpack hp
 obtain ⟨a,h₁,h₂⟩:=chart h hU ha hc
 exact ⟨r,hr.trans hm,a,h₁.symm ▸ hs,h₂.symm ▸ hb⟩
end qa.qk
end
section
open Finset Real
namespace qa
variable {Ω α:Type}
structure Law (Ω:Type) where
 space:Finset Ω
 wt:Ω→ℝ
 pos : ∀ x∈space,0 < wt x
 total : ∑ x∈space,wt x=1
namespace Law
variable (p:Law Ω) {x:Ω} {r:ℝ}
def branches (r:Ω→ Law α) (x:Ω):=(r x).space.image (Prod.mk x)
@[simp] theorem mem_branches {r : Ω → Law α} {z : Ω × α} :
    z ∈ branches r x ↔ z.1 = x ∧ z.2 ∈ (r x).space := by
  obtain ⟨y,a⟩ := z
  simp [branches,eq_comm,and_comm]

lemma branches_sum (r : Ω → Law α) (f : Ω × α → ℝ) :
    ∑ z ∈ p.space.biUnion (branches r), f z =
      ∑ x ∈ p.space, ∑ a ∈ (r x).space, f (x,a) := by
  have hd : (p.space : Set Ω).PairwiseDisjoint (branches r) := by
    intro x _ y _ h
    apply disjoint_left.mpr
    exact fun z hx hy => h ((mem_branches.mp hx).1.symm.trans (mem_branches.mp hy).1)
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro x _
  exact sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)

def extend (r:Ω→ Law α):Law (Ω × α) where
 space:=p.space.biUnion (branches r)
 wt z:=p.wt z.1*(r z.1).wt z.2
 pos z h:=by
  obtain ⟨x,hx,hz⟩:=mem_biUnion.mp h
  obtain ⟨rfl,h⟩:=mem_branches.mp hz
  exact mul_pos (p.pos _ hx) ((r _).pos _ h)
 total:=by
  rw [branches_sum]
  simp only [←mul_sum,total,mul_one]
end Law
end qa
end
section
open Finset Filter Polynomial Real
open scoped Topology BigOperators
namespace qa.Elim
variable {ι:Type} [Fintype ι] [DecidableEq ι] {i j:ι} {B:ℝ}
lemma vp (A:Matrix ι ι ℂ) (h : ∀ i j, ‖A i j‖ ≤ B) (hb:0≤ B) :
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
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qk
open qc qa.qg
variable {x z:ℂ} {H J K:ℝ} {n:ℕ} {F:qb}
open Elim Polynomial
def qu (F:qb) (x:ℂ) (H:ℝ):=
 ∃ z:F.K,(z:ℂ)=x ∧ ∀ σ:F.K →+* ℂ, ‖σ z‖ ≤ H
lemma qu.bound (h:qu F x H) (hx:x∈F.K) (σ:F.K →+* ℂ) :
  ‖σ ⟨x,hx⟩‖ ≤ H:=by
 obtain ⟨z,rfl,h⟩:=h
 exact h σ
lemma qu.mem (h:qu F x H):x∈F.K:=by
 obtain ⟨z,rfl,_⟩:=h
 exact z.property
lemma qu.scale (h:qu F x H) (n:ℕ) :
  qu F ((n:ℂ)*x) (n*H):=by
 obtain ⟨z,rfl,hz⟩:=h
 refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
 rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
 exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)
lemma qu.mono (h:qu F x H) (he:H≤ J):qu F x J:=by
 obtain ⟨z,rfl,hz⟩:=h
 exact ⟨_,rfl,fun σ=>(hz σ).trans he⟩
end qa.qk
namespace qa.qk
open qc qa.qg
variable {x y:ℂ} {H J K:ℝ} {k:ℕ} {F:qb}
lemma qu.nonneg (h:qu F x H):0≤ H:=
 (norm_nonneg _).trans (h.bound h.mem F.K.subtype)
lemma qu.sub (h:qu F x H) (k:qu F y J):qu F (x-y) (H+J):=by
 obtain ⟨a,rfl,ha⟩:=h
 obtain ⟨b,rfl,hb⟩:=k
 refine ⟨a-b,rfl,fun σ => ?_⟩
 rw [map_sub]
 exact (norm_sub_le _ _).trans (add_le_add (ha σ) (hb σ))
lemma qu.mul (h:qu F x H) (k:qu F y J):qu F (x*y) (H*J):=by
 have hp:=h.nonneg
 obtain ⟨a,rfl,ha⟩:=h
 obtain ⟨b,rfl,hb⟩:=k
 refine ⟨a*b,rfl,fun σ => ?_⟩
 rw [map_mul,norm_mul]
 exact mul_le_mul (ha σ) (hb σ) (norm_nonneg _) hp
def Whole (F:qb) (x:ℂ) (H:ℝ):Prop:=
 IsIntegral ℤ x∧qu F x H
lemma Whole.mul (h:Whole F x H) (k:Whole F y J):Whole F (x*y) (H*J):=
 ⟨h.1.mul k.1,h.2.mul k.2⟩
lemma Whole.sub (h:Whole F x H) (k:Whole F y J):Whole F (x-y) (H+J):=
 ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Whole.mono (h:Whole F x H) (he:H≤ J):Whole F x J:=
 ⟨h.1,h.2.mono he⟩
end qa.qk
namespace qa.qk
open qc qa.qg
variable {P U A:Finset ℂ} {x y:ℂ} {c:qn} {X Y:ℝ} {k n r:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open qq
variable {a b c W₀ Z:ℝ}
lemma qdi (hx:0≤ X) (hx':X≤ Z):Cap X Z:=
 ⟨hx,hx'.trans (by linarith [add_one_le_exp Z])⟩
def qbh (b x:ℝ):=⌈exp (b*x)+2⌉₊
lemma qvv (b x:ℝ):0 < qbh b x:=Nat.ceil_pos.mpr (by positivity)
lemma qvu (b x:ℝ):2*big b x≤ exp (qbh b x):=by
 rw [big,mul_comm]
 exact (mul_le_mul_of_nonneg_left (show 2≤ exp 2 by linarith [add_one_le_exp 2])
  (exp_pos _).le).trans ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))
lemma qlo (hb:0 < b):Rate (fun x=>(qbh b x:ℝ)) b:=by
 intro c hc
 have hx : ∀ᶠ x in atTop,exp (b*x)+2+1≤ exp (c*x):=by
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  all_goals simp [hc,hb.trans hc]
 filter_upwards [hx] with x hx
 rw [abs_of_nonneg (by positivity)]
 exact (Nat.ceil_lt_add_one (by positivity)).le.trans hx
lemma qkJ (hb:0 < b) :
  Rate (fun x=>(js (qbh b x):ℝ)) (4*b):=by
 unfold js
 push_cast
 apply Rate.mono
 ·exact (Rate.const _).mul (((Rate.const _).mul (qlo hb)).pow 4)
 simp
lemma qrx (hb:0 < b) :
  Rate (fun x=>9*qbh b x+qg.loss (qbh b x)) (8*b):=by
 unfold qg.loss
 apply Rate.mono
 ·exact ((Rate.const _).mul (qlo hb)).add ((Rate.const _).mul ((qkJ hb).pow 2))
 push_cast
 exact max_le (by linarith) (by linarith)
lemma qvw (h:0 < P.card) (hn:n≤2*P.card)
  (hp:((P-P).card:ℝ)≤ n*big b W₀) :
  qg.Small P (qbh b W₀):=by
 refine ⟨qvv .., card_pos.mp h,hp.trans ?_⟩
 have ht:(n:ℝ)≤2*P.card:=by exact_mod_cast hn
 calc
  _≤2*P.card*big b W₀:=mul_le_mul_of_nonneg_right ht (exp_pos _).le
  _=2*big b W₀*P.card:=by ring
  _≤_:=mul_le_mul_of_nonneg_right (qvu ..) (by positivity)
structure jJ (P:Finset ℂ) (Y:ℝ) where
 k:ℕ
 r:ℕ
 chart:Chart P (Fin r)
 small:qg.Small P k
 doubling:(k:ℝ)≤ Y
 rank:(r:ℝ)≤ Y
 cover:(chart.A.card:ℝ)≤ exp Y
 size:(P.card:ℝ)≤ exp Y*chart.U.card
 upper:(chart.U.card:ℝ)≤ exp Y*P.card
lemma layout (h:qg.Small P k) (hs:9*k+qg.loss k≤ Y)
  (hr:(js k:ℝ)≤ Y):Nonempty (jJ P Y):=by
 obtain ⟨r,hr',a,ht,ha⟩:=qtB h
 have hh:0≤ qg.loss k:=by unfold qg.loss; positivity
 refine ⟨k,r,a,h,by linarith [(Nat.cast_nonneg k:(0:ℝ)≤ k)],
  (Nat.cast_le.mpr hr').trans hr,ha.trans (exp_le_exp.mpr hs),
  ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith
   [(Nat.cast_nonneg k:(0:ℝ)≤ k)])) (by positivity)),?_⟩
 refine (Nat.cast_le.mpr (card_le_card a.inside)).trans ((h.growth 4 4).trans ?_)
 gcongr
 push_cast
 linarith [(Nat.cast_nonneg k:(0:ℝ)≤ k)]
def copy (P:Finset ℂ) (u v:ℂ):=P.image fun x=>u*x+v
lemma qeX (P:Finset ℂ) (hu:x≠0) (y:ℂ):(copy P x y).card=P.card:=
 card_image_of_injective _ (qeD hu y)
namespace Chart
variable (a:Chart P ι)
lemma wide (hZ:0≤ Z) (h:(5*exp Z)^Fintype.card ι < (a.U.card:ℝ)) :
  ∃ i,exp Z≤(a.M i:ℝ):=by
 by_contra! hn
 apply h.not_ge
 rw [←a.proper.size,jZ,Nat.cast_prod,←card_univ,←prod_const]
 refine prod_le_prod (fun _ _=>by positivity) ?_
 intro i _
 push_cast
 linarith [hn i,one_le_exp_iff.mpr hZ]
end Chart
namespace jJ
variable (a:jJ P Y)
lemma wide (hy:0≤ Y) (hz:0≤ Z) (h:exp (Y*(101+Z)) < P.card) :
  ∃ i,exp Z≤(a.chart.M i:ℝ):=by
 apply a.chart.wide hz
 apply lt_of_mul_lt_mul_left _ (exp_pos Y).le
 refine lt_of_le_of_lt ?_ (h.trans_le a.size)
 rw [Fintype.card_fin]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 nlinarith [a.rank,mul_le_mul_of_nonneg_right a.rank hz]
end jJ
end qa.qk
namespace qa.qe
open qc qk qa.qg
variable {p z:ℂ} {H X K:ℝ} {k m n:ℕ} {F:qb}
variable {u v:ℂ} {a b h:ℝ} {i:ℕ}
def qm (F:qb) (u:ℂ) (a:ℝ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a∧Whole F ((m:ℂ)*u) (exp a)
lemma qm.mono (h:qm F u a) (he:a≤ b):qm F u b:=by
 obtain ⟨m,hm,hb,hc⟩:=h
 exact ⟨m,hm,hb.trans (exp_le_exp.mpr he),hc.mono (exp_le_exp.mpr he)⟩
lemma qm.mul (h:qm F u a) (k:qm F v b):qm F (u*v) (a+b):=by
 obtain ⟨m,hm,hb,hc⟩:=h
 obtain ⟨n,hn,ht,hd⟩:=k
 refine ⟨m*n,by positivity,?_,?_⟩
 ·rw [Nat.cast_mul,exp_add]
  exact mul_le_mul hb ht (by positivity) (by positivity)
 rw [Nat.cast_mul,mul_mul_mul_comm,exp_add]
 exact hc.mul hd
lemma qm.one:qm F 1 0:=
 ⟨1,by exact one_pos,by simp,by simpa [Whole] using
  (show Whole F 1 1 from ⟨isIntegral_one,1,by simp,fun σ=>by simp⟩)⟩
lemma qm.mem (h:qm F u a):u∈F.K:=by
 obtain ⟨m,hm,_,_,hk⟩:=h
 simpa [hm.ne'] using F.K.div_mem hk.mem (show (m:ℂ)∈F.K by simpa using F.K.intCast_mem (m:ℤ))
open Polynomial
set_option maxHeartbeats 1800000 in
lemma qfO (hu:u∈F.K) {p:ℤ[X]} (hp:p≠0)
  (hz:p.eval₂ (Int.castRingHom ℂ) u=0) (hh : ∀ k, |(p.coeff k:ℝ)| ≤ H)
  (ht:H*(H+1)≤ exp a):qm F u a:=by
 have hs : ∃ m:ℕ,0 < m∧(m:ℝ)≤ H∧IsIntegral ℤ ((m:ℂ)*u):=by
  refine ⟨p.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
  ·rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
   exact hh _
  have hu:aeval u p=0:=hz
  have hi:=isIntegral_leadingCoeff_smul _ _ hu
  rw [zsmul_eq_mul] at hi
  rcases Int.natAbs_eq p.leadingCoeff with h | h
  ·rwa [h,Int.cast_natCast] at hi
  ·rwa [h,Int.cast_neg,Int.cast_natCast,neg_mul,IsIntegral.neg_iff] at hi
 obtain ⟨m,hm,hb,hi⟩:=hs
 have hh₀:=(abs_nonneg _).trans (hh 0)
 refine ⟨m,hm,hb.trans ((by nlinarith:H≤ H*(H+1)).trans ht),hi,?_⟩
 suffices hc:qu F u (H+1) from
  (hc.scale m).mono ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ht)
 refine ⟨⟨u,hu⟩,rfl,fun τ => ?_⟩
 let z:F.K:=⟨u,hu⟩
 let q:=p.map (Int.castRingHom ℂ)
 have hinj:Function.Injective (Int.castRingHom ℂ):=Int.cast_injective
 have hq:q≠0:=(Polynomial.map_ne_zero_iff hinj).mpr hp
 have hr:q.IsRoot (τ z):=by
  unfold q
  rw [IsRoot,eval_map]
  have he:p.eval₂ (Int.castRingHom F.K) (⟨u,hu⟩:F.K)=0:=by
   apply F.K.subtype.injective
   rw [hom_eval₂,map_zero]
   convert hz using 2
   ·exact Subsingleton.elim _ _
   rfl
  have hy:=congrArg τ he
  rw [hom_eval₂,map_zero] at hy
  convert hy using 2
  exact Subsingleton.elim _ _
 have hx:=hr.norm_lt_cauchyBound hq
 have h₁:(1:ℝ) ≤ ‖q.leadingCoeff‖:=by
  unfold q
  rw [leadingCoeff_map_of_injective hinj,
   Int.coe_castRingHom,Complex.norm_intCast,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
 have h₂:(↑((range q.natDegree).sup fun i => ‖q.coeff i‖₊):ℝ)≤ H:=by
  have hh₀:=(abs_nonneg _).trans (hh 0)
  rw [←Real.coe_toNNReal H hh₀,NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  unfold q
  rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ hh₀,coe_nnnorm,coeff_map,Int.coe_castRingHom,
   Complex.norm_intCast]
  exact hh _
 refine (NNReal.coe_le_coe.mpr hx.le).trans ?_
 rw [cauchyBound,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,coe_nnnorm]
 exact add_le_add_left ((div_le_self (by positivity) h₁).trans h₂) _
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {g:qc} {p:ℂ} {X K:ℝ} {k n:ℕ} {F:qb}
variable {u:ℂ} {a h:ℝ} {i j:ℕ}
open Polynomial
def digits (f:Fin n→ Fin k):ℤ[X]:=
 ∑ i:Fin n,Polynomial.monomial i ((f i).val:ℤ)
def series (u:ℂ) (f:Fin n→ Fin k):=
 ∑ i,(↑(f i).val:ℂ)*u^(i:ℕ)
lemma qaS (f:Fin n→ Fin k) (i:Fin n) :
  (digits f).coeff i = ↑(f i).val:=by
 rw [digits,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
 ·simp
 intro j hj h
 simp [coeff_monomial,show j.val≠i.val from fun he=>h (Fin.ext he)]
lemma qcw (f:Fin n→ Fin k) (h:n≤ j):(digits f).coeff j=0:=by
 rw [digits,finsetSum_coeff]
 apply sum_eq_zero
 intro i _
 simp [coeff_monomial,ne_of_lt (i.isLt.trans_le h)]
lemma qcp (f:Fin n→ Fin k) (u:ℂ) :
  (digits f).eval₂ (Int.castRingHom ℂ) u=series u f:=by
 simp [series,digits,eval₂_finsetSum,eval₂_monomial]
lemma qgD (f:Fin (n+1)→ Fin k) (u:ℂ) :
  series u f = ↑(f 0).val+u*series u (fun i=>f i.succ):=by
 rw [series,Fin.sum_univ_succ,series,mul_sum]
 simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
 congr 1
 apply sum_congr rfl
 intros
 ring
lemma qgC (hu:u∈F.K) (ht:(k:ℝ)*(k+1)≤ exp a)
  (hx : ¬qm F u a) (n:ℕ):Function.Injective (series (n:=n) (k:=k) u):=by
 intro f g he
 by_contra h
 apply hx
 apply qfO hu (p:=digits f - digits g) _ _ _ ht
 ·intro h'
  apply h
  funext i
  have hb:=congrArg (fun p:ℤ[X]=>p.coeff i) (sub_eq_zero.mp h')
  simp only [qaS,Int.natCast_inj] at hb
  exact Fin.ext hb
 ·rw [eval₂_sub,qcp,qcp,he,sub_self]
 intro j
 rw [coeff_sub]
 by_cases hj:j < n
 ·let i:Fin n:=⟨j,hj⟩
  change |(↑((digits f).coeff i - (digits g).coeff i):ℝ)| ≤ k
  rw [qaS,qaS]
  push_cast
  apply abs_sub_le_iff.mpr
  constructor <;> refine (sub_le_self _ (by positivity)).trans ?_ <;> exact_mod_cast (Fin.isLt _).le
 ·rw [qcw _ (le_of_not_gt hj),qcw _ (le_of_not_gt hj)]
  simp
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P Q V U A B:Finset ℂ} {D:Finset qf} {x y p t z:ℂ} {s:qf} {c:qn} {K:ℝ} {k m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v γ:ℂ} {a b d e h:ℝ} {i j l:ℕ}
def Run (P:Finset ℂ) (k:ℕ):=∃ γ:ℂ,γ≠0 ∧ ∀ i:Fin k,(i.val:ℂ)*γ∈P
lemma Run.mono (h:Run P k) (hk:m≤ k) (hp:P⊆Q):Run Q m:=by
 obtain ⟨γ,hγ,ht⟩:=h
 exact ⟨γ,hγ,fun i=>hp (ht (i.castLE hk))⟩
set_option maxHeartbeats 1800000 in
lemma qgB (h : ∀ i:Fin k,(i.val:ℂ)*γ∈B)
  (hs:B+u • U⊆A+U) (h₀:0∈U) (n:ℕ) :
  ∃ D:Finset ℂ,D.card≤ A.card^n ∧
   ∀ f:Fin n→ Fin k,series u f*γ∈D+U:=by
 induction n with
 | zero =>
  refine ⟨{0},by simp,fun f => ?_⟩
  exact mem_add.mpr ⟨0,by simp,0,h₀,by simp [series]⟩
 | succ n ih =>
  obtain ⟨D,hD,hd⟩:=ih
  refine ⟨A+u • D,?_,fun f => ?_⟩
  ·rw [pow_succ']
   exact card_add_le.trans (Nat.mul_le_mul_left _ (card_smul_finset_le.trans hD))
  obtain ⟨a,ha,b,hb,he⟩:=mem_add.mp (hd fun i=>f i.succ)
  obtain ⟨d,h₁,e,h₂,h₃⟩:=mem_add.mp (hs (mem_add.mpr
   ⟨_,h (f 0),_,mem_smul_finset.mpr ⟨_,hb,rfl⟩,rfl⟩))
  refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,h₁,_,mem_smul_finset.mpr ⟨_,ha,rfl⟩,rfl⟩,_,h₂,?_⟩
  simp only [smul_eq_mul] at h₃ ⊢
  rw [qgD,add_mul,mul_assoc,←he]
  linear_combination h₃
lemma Run.qfA (h:Run B k) (hs:B+u • U⊆A+U) (h₀:0∈U)
  (hu:u∈F.K) (ht:(k:ℝ)*(k+1)≤ exp a) (hx : ¬qm F u a):k≤ A.card:=by
 obtain ⟨γ,hγ,h⟩:=h
 apply qjs (m:=U.card)
 intro n
 obtain ⟨D,hD,hh⟩:=qgB h hs h₀ n
 have hi:Function.Injective (fun f:Fin n→ Fin k=>series u f*γ):=
  fun _ _ he=>qgC hu ht hx n (mul_right_cancel₀ hγ he)
 have hq:=card_le_card_of_injOn (s:=univ) _ (fun f _=>hh f) hi.injOn
 simpa [Fintype.card_fun] using hq.trans (card_add_le.trans (Nat.mul_le_mul_right _ hD))
def region (P:Finset ℂ) (j:ℕ):=j • P - j • P
lemma qfI (ht:V⊆P) (hb:B⊆region P j) :
  (V - (B+P)).card≤(region P (j+1)).card:=by
 apply card_le_card
 intro z hz
 obtain ⟨v,hv,_,hu,rfl⟩:=mem_sub.mp hz
 obtain ⟨b,hb',p,hp,rfl⟩:=mem_add.mp hu
 obtain ⟨a,ha,b',hb'',rfl⟩:=mem_sub.mp (hb hb')
 rw [region,succ_nsmul]
 exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hb'',_,ht hv,rfl⟩,
  _,mem_add.mpr ⟨_,ha,_,hp,rfl⟩,by ring⟩
lemma qgw (ht:V⊆copy P u v) :
  (V+u • (P-P)).card≤(2 • P-P).card:=by
 apply le_trans _ (card_image_le (s:=2 • P-P) (f:=fun x=>u*x+v))
 apply card_le_card
 intro z hz
 obtain ⟨a,ha,_,hb,rfl⟩:=mem_add.mp hz
 obtain ⟨p,hp,rfl⟩:=mem_image.mp (ht ha)
 obtain ⟨x,hx,rfl⟩:=mem_smul_finset.mp hb
 obtain ⟨b,hb',c,hc,rfl⟩:=mem_sub.mp hx
 rw [two_smul]
 refine mem_image.mpr ⟨_,mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hp,_,hb',rfl⟩,_,hc,rfl⟩,?_⟩
 simp only [smul_eq_mul]
 ring
lemma qgy (hp:qg.Small P k) (hb:B⊆region P j)
  (hs:V⊆P) (ht:V⊆copy P u v) :
  (V.card:ℝ)*((B+u • (P-P)+P).card:ℝ)≤ exp ((2*j+5)*k)*P.card^2:=by
 have h₁:=(Nat.cast_le (α:=ℝ) |>.mpr (qfI hs hb)).trans (hp.growth _ _)
 have hh:=hp.growth 2 1
 rw [one_smul] at hh
 have h₂:=(Nat.cast_le (α:=ℝ) |>.mpr (qgw ht)).trans hh
 have h₃:=(Nat.cast_le (α:=ℝ)).mpr (ruzsa_triangle_inequality_add_sub_add
  (B+P) V (u • (P-P)))
 rw [Nat.cast_mul,Nat.cast_mul] at h₃
 rw [add_right_comm]
 refine h₃.trans ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_)
 rw [mul_mul_mul_comm,←exp_add,sq]
 push_cast
 congr 2 <;> ring
set_option maxHeartbeats 1800000 in
lemma Run.qfS (hp:qg.Small P k) (h:Run (region P j) m)
  (hs:V⊆P) (ht:V⊆copy P u v) (hu:u∈F.K)
  (he:(m:ℝ)*(m+1)≤ exp a) (hx : ¬qm F u a) :
  (V.card:ℝ)*m≤ exp ((2*j+5)*k)*P.card:=by
 by_cases hv:V.Nonempty
 ·have hz:0∈P-P:=by
   obtain ⟨p,h⟩:=hp.nonempty
   exact mem_sub.mpr ⟨p,h,p,h,sub_self _⟩
  have hv':(0:ℝ) < V.card:=by exact_mod_cast card_pos.mpr hv
  have hc:((region P j+u • (P-P)+P).card:ℝ) ≤
    (exp ((2*j+5)*k)*P.card/V.card)*P.card:=by
   rw [div_mul_eq_mul_div,le_div_iff₀ hv',mul_comm _ (V.card:ℝ),mul_assoc,←sq]
   exact qgy hp (Subset.refl _) hs ht
  obtain ⟨A,_,ha,hb⟩:=ruzsa_covering_add hp.nonempty hc
  have hd:=(Nat.cast_le.mpr (h.qfA hb hz hu he hx)).trans ha
  rw [mul_comm]
  exact (le_div_iff₀ hv').mp hd
 ·rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
  positivity
lemma qeY (hu:u≠0) (V:Finset ℂ) (v:ℂ) (h:V⊆P)
  (he : ∀ x∈V,u*x+v∈P) :
  copy V u v⊆P∧copy V u v⊆copy P u v∧(copy V u v).card=V.card:=by
 refine ⟨?_,image_mono _ h,qeX _ hu _⟩
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
 exact he x hx
lemma overlap (hp:qg.Small P k) (h:Run (region P j) m)
  (hs:V⊆P) (ht : ∀ x∈V,u*x+v∈P) (hu:u∈F.K) (hu':u≠0)
  (ha:10≤ a) (hm:exp (a/4)≤ m) (hx : ¬qm F u a) :
  (V.card:ℝ)≤ exp ((2*j+5)*k - a/4)*P.card:=by
 obtain ⟨l,hl,hl',hl''⟩:=qkY _ ha hm
 obtain ⟨h₁,h₂,h₃⟩:=qeY hu' _ _ hs ht
 have ht₀:=(h.mono hl (Subset.refl _)).qfS hp h₁ h₂ hu hl'' hx
 rw [h₃] at ht₀
 rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
 exact (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)).trans ht₀
lemma qeR (p:Chart P ι) (i:ι):Run (region P 4) (p.M i):=by
 refine ⟨p.β i,p.proper.nonzero i,fun t=>p.inside ?_⟩
 rw [←p.proper.image,←Int.cast_natCast,←qas]
 apply mem_image_of_mem
 apply Fintype.mem_piFinset.mpr
 intro l
 by_cases he:l=i
 ·subst l
  simp [interval,t.isLt.le]
 ·simp [Pi.single_eq_of_ne he,interval]
lemma qae (P:Finset ℂ) (m:ℕ):region P m=m • (P-P):=by
 induction m with
 | zero =>
  ext z
  simp [region,Finset.mem_sub]
 | succ m ih =>
  rw [region,succ_nsmul,succ_nsmul,←ih,region]
  ext z
  constructor
  ·intro hz
   obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
   obtain ⟨c,hc,x,hx,rfl⟩:=mem_add.mp ha
   obtain ⟨d,hd,y,hy,rfl⟩:=mem_add.mp hb
   exact mem_add.mpr ⟨_,mem_sub.mpr ⟨_,hc,_,hd,rfl⟩,_,mem_sub.mpr ⟨_,hx,_,hy,rfl⟩,by ring⟩
  ·intro hz
   obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hz
   obtain ⟨c,hc,d,hd,rfl⟩:=mem_sub.mp ha
   obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hb
   exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hc,_,hx,rfl⟩,_,mem_add.mpr ⟨_,hd,_,hy,rfl⟩,by ring⟩
lemma qfh (P:Finset ℂ):(P-P)-(P-P)=region P 2:=by
 rw [qae,two_smul]
 ext z
 constructor
 ·intro hz
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hb
  exact mem_add.mpr ⟨a,ha,_,mem_sub.mpr ⟨_,hy,_,hx,rfl⟩,by ring⟩
 ·intro hz
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hb
  exact mem_sub.mpr ⟨a,ha,_,mem_sub.mpr ⟨_,hy,_,hx,rfl⟩,by ring⟩
lemma qfi (hp:qg.Small P k):qg.Small (P-P) (4*k):=by
 refine ⟨Nat.mul_pos (by decide) hp.pos,hp.nonempty.sub hp.nonempty,?_⟩
 rw [qfh]
 apply (hp.growth 2 2).trans
 push_cast
 have hs:=card_le_card_sub_right (s:=P) hp.nonempty
 rw [show (2:ℝ)+2=4 by norm_num]
 gcongr
lemma qfg (hp:P.Nonempty) (j:ℕ):region P j⊆region (P-P) j:=by
 have hz:0∈P-P:=by
  obtain ⟨x,hx⟩:=hp
  exact mem_sub.mpr ⟨_,hx,_,hx,sub_self _⟩
 have hs:P-P⊆(P-P)-(P-P):=fun x hx =>
  mem_sub.mpr ⟨x,hx,_,hz,sub_zero _⟩
 rw [qae,qae]
 exact nsmul_subset_nsmul hs (hs hz) le_rfl
lemma qff (hp:qg.Small P k) (h:Run (region P 4) m)
  (hs:V⊆P-P) (ht : ∀ x∈V,u*x+v∈P-P) (hu:u∈F.K) (hu':u≠0)
  (ha:10≤ a) (hm:exp (a/4)≤ m) (hx : ¬qm F u a) :
  (V.card:ℝ)≤ exp (53*k - a/4)*P.card:=by
 have hb:=overlap (qfi hp) (h.mono le_rfl (qfg hp.nonempty 4)) hs ht
  hu hu' ha hm hx
 refine hb.trans ((mul_le_mul_of_nonneg_left hp.diff (exp_pos _).le).trans_eq ?_)
 rw [←mul_assoc,←exp_add]
 push_cast
 congr 2
 ring
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {U B:Finset ℂ} {x y z:ℂ} {H K:ℝ} {m n:ℕ} {F:qb}
variable {u v:ℂ} {a h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
def inc (F:qb):𝓞 F.K →+* ℂ:=F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma qdE (F:qb):Function.Injective (inc F):=by
 intro x y he
 apply Subtype.ext
 exact F.K.subtype.injective he
lemma qaH (F:qb) (u:ℂ) (H:ℝ) :
  Whole F u H ↔ ∃ v∈qh.box F.K H,inc F v=u:=by
 have he (x:F.K):IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x:=
  isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
 constructor
 ·rintro ⟨hi,x,rfl,hx⟩
  exact ⟨⟨x,(he x).mp hi⟩,qh.qy.mpr hx,rfl⟩
 ·rintro ⟨v,hv,rfl⟩
  exact ⟨(he _).mpr v.property,v,rfl,qh.qy.mp hv⟩
def pick (F:qb) (x:ℂ):F.K:=if hx:x∈F.K then ⟨x,hx⟩ else 0
lemma qD (hx:x∈F.K):(pick F x:ℂ)=x:=by simp [pick,hx]
@[simp] theorem qsZ (x:F.K):pick F (x:ℂ)=x:=by simp [pick,x.property]
lemma jM (hx:x∈F.K) (hz:x≠0):pick F x≠0:=by
 intro he
 exact hz ((qD hx).symm.trans (by rw [he]; rfl))
lemma picked (h:qu F x H) (σ:F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H:=by
 obtain ⟨z,rfl,hz⟩:=h
 simpa using hz σ
lemma qnH {x:𝓞 L₀} (hx:x∈qh.box L₀ H) (hH:1≤ H)
  (σ:L₀ →+* ℂ) :
  (Ideal.absNorm (qi x):ℝ)≤ H^Module.finrank ℚ L₀ * ‖emb σ x‖:=by
 rw [qaw,←prod_erase_mul univ _ (mem_univ σ)]
 refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
 calc
  _ ≤ ∏ _∈univ.erase σ,H:=
   prod_le_prod (fun _ _=>norm_nonneg _) fun τ _=>qh.qy.mp hx τ
  _≤_:=by
   rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Embeddings.card]
   exact pow_le_pow_right₀ hH (Nat.sub_le _ _)
lemma qbN {x:𝓞 L₀} (hx:x≠0):0 < Ideal.absNorm (qi x):=
 Nat.pos_of_ne_zero fun h=>(qY.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
lemma cofactor {x:𝓞 L₀} (hx:x∈qh.box L₀ H) (hH:1≤ H) (hz:x≠0) :
  ∃ z∈qh.box L₀ (H^Module.finrank ℚ L₀),
   x*z=(Ideal.absNorm (qi x):𝓞 L₀):=by
 obtain ⟨z,he⟩:=Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (qi x))
 refine ⟨z,qh.qy.mpr fun σ => ?_,he.symm⟩
 have hp:0 < ‖emb σ x‖:=norm_pos_iff.mpr (by
  change σ (x:L₀)≠0
  exact (map_ne_zero σ).mpr (fun h=>hz (Subtype.ext h)))
 have ht:=qnH hx hH σ
 have hu:=congrArg (fun y => ‖emb σ y‖) he
 simp only [map_natCast,Complex.norm_natCast,map_mul,norm_mul] at hu
 rw [hu,mul_comm] at ht
 exact le_of_mul_le_mul_right ht hp
lemma qxi (h:Whole F x H) (hz:x≠0) (hH:1≤ H) :
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ H^F.degree∧Whole F ((m:ℂ)*x⁻¹) (H^F.degree):=by
 obtain ⟨v,hv,rfl⟩:=(qaH F x H).mp h
 have h₀:v≠0:=fun h=>hz (by rw [h,map_zero])
 obtain ⟨z,ht,he⟩:=cofactor hv hH h₀
 refine ⟨_,qbN h₀,qcP hv,(qaH ..).mpr ⟨z,ht,?_⟩⟩
 rw [←div_eq_mul_inv,eq_div_iff hz,mul_comm,←map_mul,he,map_natCast]
lemma qaI (F:qb) (m:ℕ):Whole F (m:ℂ) m:=
 ⟨isIntegral_natCast _,(m:F.K),by simp,fun σ=>by simp⟩
lemma qhh (h:Whole F x H) (m:ℕ):Whole F ((m:ℂ)*x) (m*H):=
 (qaI ..).mul h
lemma qdG (h:qm F u a):0≤ a:=by
 obtain ⟨m,hm,h₁,_⟩:=h
 exact one_le_exp_iff.mp ((by exact_mod_cast hm:(1:ℝ)≤ m).trans h₁)
lemma qjy (h:qm F u a) (hu:u≠0) :
  qm F u⁻¹ ((F.degree+1)*a):=by
 have ha:=qdG h
 obtain ⟨m,hm,h₁,h₂⟩:=h
 obtain ⟨n,hn,h₃,h₄⟩:=qxi h₂ (mul_ne_zero (by exact_mod_cast hm.ne') hu)
  (one_le_exp_iff.mpr ha)
 rw [qm,add_mul,one_mul,exp_add,exp_nat_mul]
 refine ⟨n,hn,h₃.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr ha)),?_⟩
 have ht:=qhh h₄ m
 have h₀:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 rw [show (m:ℂ)*(n*((m:ℂ)*u)⁻¹)=n*u⁻¹ by field_simp] at ht
 rw [mul_comm _ (exp a)]
 exact ht.mono (mul_le_mul_of_nonneg_right h₁ (by positivity))
def qhV (F:qb) (a:ℝ):=exp a*(2*exp a+1)^F.degree
lemma qoh (h : ∀ u∈U,qm F u a):(U.card:ℝ)≤ qhV F a:=by
 let I:=Icc 1 ⌊exp a⌋₊
 let B:=qh.box F.K (exp a)
 have hs:U⊆(I ×ˢ B).image fun z=>inc F z.2/z.1:=by
  intro u hu
  obtain ⟨m,hm,hh,ht⟩:=h _ hu
  obtain ⟨x,hx,he⟩:=(qaH ..).mp ht
  have hz:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  exact mem_image.mpr ⟨(m,x),mem_product.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor hh⟩,hx⟩,
   by simp only [he,mul_div_cancel_left₀ _ hz]⟩
 refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
 rw [card_product,Nat.cast_mul]
 have hh:(I.card:ℝ)≤ exp a:=by
  simpa [I] using Nat.floor_le (exp_pos a).le
 exact mul_le_mul hh (qh.qcg F.K (exp_pos _).le) (by positivity) (exp_pos _).le
lemma qhW (h : ∀ u∈U,qm F u a) (ha:0≤ a) :
  (U.card:ℝ)≤ exp ((F.degree+1)*(a+101)):=by
 apply (qoh h).trans
 unfold qhV
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith:0≤100+a)]
 nlinarith
lemma qjw (h:qm F u a):qu F u (exp a):=by
 have hu:=h.mem
 obtain ⟨m,hm,hb,_,hc⟩:=h
 refine ⟨⟨u,hu⟩,rfl,fun σ => ?_⟩
 have he:(↑((m:F.K)*(⟨u,hu⟩:F.K)):ℂ)=m*u:=by simp
 rw [←he] at hc
 obtain ⟨z,hz,hz'⟩:=hc
 have hh:z=(m:F.K)*⟨u,hu⟩:=Subtype.ext hz
 have ht:=hz' σ
 rw [hh,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
 exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ)≤ m by exact_mod_cast hm)).trans ht
lemma qre (h:qm F u a) (hu:u≠0) (σ:F.K →+* ℂ) :
  |log ‖σ (pick F u)‖| ≤ (F.degree+1)*a:=by
 have hz:0 < ‖σ (pick F u)‖:=norm_pos_iff.mpr ((map_ne_zero σ).mpr (jM h.mem hu))
 have ht:=log_le_log hz (picked (qjw h) σ)
 rw [log_exp] at ht
 have he:pick F u⁻¹=(pick F u)⁻¹:=by
  apply Subtype.ext
  rw [qD (F.K.inv_mem h.mem),Subfield.coe_inv,qD h.mem]
 have hh:=picked (qjw (qjy h hu)) σ
 rw [he,map_inv₀,norm_inv] at hh
 have hl:=log_le_log (inv_pos.mpr hz) hh
 rw [log_inv,log_exp] at hl
 exact abs_le.mpr ⟨by linarith,ht.trans (le_mul_of_one_le_left (qdG h) (by simp))⟩
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {U:Finset ℂ} {x p:ℂ} {R K:ℝ} {F:qb}
variable {u v:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {σ:F.K →+* ℂ}
open IsDedekindDomain qr
def rates (F:qb) (x:ℂ) (p:Place F.K):=val p (pick F x)
def logs (F:qb) (x:ℂ) (σ:F.K →+* ℂ):=log ‖σ (pick F x)‖
def flags (F:qb) (x:ℂ) (σ:F.K →+* ℂ):=⌊logs F x σ⌋
lemma qfQ (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0)
  (he:flags F u=flags F v) (σ:F.K →+* ℂ) :
  ‖σ (pick F u/pick F v)‖ ≤ exp 1:=by
 have ht:=congrFun he σ
 have h:logs F u σ≤1+logs F v σ:=by
  unfold flags at ht
  linarith [Int.floor_le (logs F v σ),Int.lt_floor_add_one (logs F u σ),congrArg (Int.cast (R:=ℝ)) ht]
 have hp:0 < ‖σ (pick F u)‖:=norm_pos_iff.mpr ((map_ne_zero σ).mpr (jM hu hu'))
 have hq:0 < ‖σ (pick F v)‖:=norm_pos_iff.mpr ((map_ne_zero σ).mpr (jM hv hv'))
 rw [map_div₀,norm_div,div_le_iff₀ hq,←log_le_log_iff hp (by positivity),log_mul (by positivity) hq.ne',log_exp]
 exact h
set_option maxHeartbeats 1800000 in
lemma qcL (hh : ∀ u∈U,u∈F.K∧u≠0)
  (hr : ∀ u∈U, ∀ v∈U,rates F u=rates F v)
  (hf : ∀ u∈U, ∀ v∈U,flags F u=flags F v) :
  (U.card:ℝ)≤(2*exp 1+1)^F.degree:=by
 obtain rfl|⟨v,hv⟩:=U.eq_empty_or_nonempty
 ·simp only [card_empty,Nat.cast_zero]
  positivity
 obtain ⟨hm,hz⟩:=hh _ hv
 have hs:U⊆(qh.box F.K (exp 1)).image (fun x=>inc F x*v):=by
  intro u hu
  obtain ⟨hn,hq⟩:=hh _ hu
  have ht (p:Place F.K):val p (pick F u/pick F v)≤1:=by
   have he:val p (pick F u)=val p (pick F v):=congrFun (hr _ hu _ hv) p
   rw [map_div₀,he,div_self (show val p (pick F v)≠0 by
    exact (map_ne_zero _).mpr (jM hm hz))]
  obtain ⟨x,hx⟩:=HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) _ _ ht
  refine mem_image.mpr ⟨x,qh.qy.mpr fun σ => ?_,?_⟩
  ·change ‖σ (algebraMap _ F.K x)‖ ≤ _
   rw [hx]
   exact qfQ hn hm hq hz (hf _ hu _ hv) σ
  change (↑(algebraMap _ F.K x):ℂ)*v=u
  rw [hx,Subfield.coe_div,qD hn,qD hm,div_mul_cancel₀ _ hz]
 exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (qh.qcg _ (exp_pos _).le)
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {V U A B:Finset ℂ} {D E:Finset qf} {S:Finset qn} {g:qc} {x y t z:ℂ} {s:qf} {H K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u v w:ℂ} {a b e h T:ℝ} {i j l:ℕ} {G:qb}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
def qiE (F:qb) (a:ℝ):=⌈(F.degree+1)*a+1⌉₊
set_option maxHeartbeats 1800000 in
lemma qpG (ha:0≤ a) (h : ∀ u∈U,u≠0∧qm F u a) :
  ((U.image (flags F)).card:ℝ)≤(2*((F.degree+1)*a+2)+1)^F.degree:=by
 let m:=qiE F a
 have hs:U.image (flags F)⊆sides (fun _=>m):=by
  intro v hv
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
  apply Fintype.mem_piFinset.mpr
  intro σ
  apply mem_Icc.mpr
  have hb:(F.degree+1)*a+1≤(m:ℝ):=Nat.le_ceil _
  have hx : |logs F u σ| ≤ (F.degree+1)*a:=qre (h _ hu).2 (h _ hu).1 σ
  unfold flags
  have he:=abs_le.mp hx
  have hh:=Int.lt_floor_add_one (logs F u σ)
  have hl:=Int.floor_le (logs F u σ)
  exact_mod_cast (show -(m:ℝ)≤(⌊logs F u σ⌋:ℝ)∧(⌊logs F u σ⌋:ℝ)≤ m from ⟨by linarith,by linarith⟩)
 apply (Nat.cast_le.mpr (card_le_card hs)).trans
 rw [jZ,prod_const,card_univ,NumberField.Embeddings.card]
 push_cast
 have ht:(m:ℝ)≤(F.degree+1)*a+2:=by
  unfold m qiE
  linarith [Nat.ceil_lt_add_one (show 0≤(F.degree+1)*a+1 by positivity)]
 unfold qb.degree at *
 gcongr
def qdP (F:qb) (a:ℝ):=
 (2*((F.degree+1)*a+2)+1)^F.degree*(2*exp 1+1)^F.degree
lemma qsJ (ha:0≤ a) (h : ∀ u∈U,u≠0∧qm F u a)
  (hr : ∀ u∈U, ∀ v∈U,rates F u=rates F v) :
  (U.card:ℝ)≤ qdP F a:=by
 refine qw.jL (fun x hx=>mem_image_of_mem (flags F) hx) (qpG ha h)
  (by positivity) ?_
 intro B hb ht
 exact qcL (fun u hu=>⟨(h _ (hb hu)).2.mem,(h _ (hb hu)).1⟩)
  (fun u hu v hv=>hr _ (hb hu) _ (hb hv)) ht
lemma qvx (M:Submodule ℚ L₀) (x:L₀) (h : ∀ y∈M,x*y∈M) :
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
def scalars (M:Submodule ℚ L₀):Subfield L₀ where
 carrier:={x | ∀ y∈M,x*y∈M}
 add_mem' {x y} hx hy:=fun z hz=>by rw [add_mul]; exact M.add_mem (hx z hz) (hy z hz)
 mul_mem' {x y} hx hy:=fun z hz=>by rw [mul_assoc]; exact hx _ (hy z hz)
 neg_mem' {x} hx:=fun z hz=>by rw [neg_mul]; exact M.neg_mem (hx z hz)
 inv_mem' {x} hx:=qvx M x hx
 zero_mem':=by simp
 one_mem':=by simp
lemma plateau {K V:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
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
def block (F:qb) (U:Finset ℂ) (n:ℕ):Submodule ℚ F.K:=
 Submodule.span ℚ {z:F.K | (z:ℂ)∈U^n}
lemma qhv (F:qb) (h₁:1∈U) (h:n≤ m) :
  block F U n≤ block F U m:=
 Submodule.span_mono fun _ hz=>pow_subset_pow (Subset.refl _) h₁ h hz
lemma qmI (h:block F U n=block F U (n+1))
  {z:F.K} (hz:(z:ℂ)∈U):z∈scalars (block F U n):=by
 change ∀ x∈block F U n,z*x∈block F U n
 have ht:block F U n≤(block F U (n+1)).comap (LinearMap.mulLeft ℚ z):=by
  apply Submodule.span_le.mpr
  intro y hy
  apply Submodule.subset_span
  change ↑z*(y:ℂ)∈U^(n+1)
  rw [pow_succ']
  exact mem_mul.mpr ⟨_,hz,_,hy,rfl⟩
 exact fun _ hy=>h.symm ▸ (show z*_∈block F U (n+1) from ht hy)
def qam (F:qb) (U:Finset ℂ):Prop:=
 (∀ u∈U,u∈F.K) ∧ ∀ E:Subfield ℂ,(∀ u∈U,u∈E)→ F.K≤ E
lemma qam.full (h:qam F U) (h₁:1∈U) : ⊤ ≤ block F U F.degree:=by
 obtain ⟨n,hn,he⟩:=plateau (block F U) fun n=>qhv _ h₁ (Nat.le_succ n)
 have hs:F.K≤(scalars (block F U n)).map F.K.subtype:=by
  apply h.2
  intro u hu
  exact Subfield.mem_map.mpr ⟨⟨_,h.1 _ hu⟩,qmI he hu,rfl⟩
 have hi:(1:F.K)∈block F U n:=by
  apply Submodule.subset_span
  change (1:ℂ)∈U^n
  exact pow_subset_pow (Subset.refl _) h₁ (Nat.zero_le n) (by simp)
 intro x _
 obtain ⟨y,hy,hy'⟩:=Subfield.mem_map.mp (hs x.property)
 have hx:y=x:=Subtype.ext hy'
 subst y
 have h₀:x*1∈block F U n:=hy 1 hi
 rw [mul_one] at h₀
 exact qhv _ h₁ hn h₀
lemma qam.basis (h:qam F U) (h₁:1∈U) :
  ∃ B:Module.Basis (Fin F.degree) ℚ F.K, ∀ i,(B i:ℂ)∈U^F.degree:=by
 let e:=Module.Basis.ofSpan (h.full h₁)
 let:=FiniteDimensional.fintypeBasisIndex e
 let t:=Fintype.equivFinOfCardEq (show _=F.degree from (Module.finrank_eq_card_basis e).symm)
 refine ⟨e.reindex t,fun i => ?_⟩
 rw [Module.Basis.reindex_apply]
 exact Module.Basis.ofSpan_subset (h.full h₁) ⟨_,rfl⟩
lemma qto (h : ∀ u∈U,qm F u b) (hu:u∈U^n) :
  qm F u (n*b):=by
 induction n generalizing u with
 | zero =>
  rw [pow_zero,Finset.mem_one] at hu
  rw [hu,Nat.cast_zero,zero_mul]
  exact qm.one
 | succ n ih =>
  rw [pow_succ] at hu
  obtain ⟨v,hv,w,hw,rfl⟩:=mem_mul.mp hu
  rw [Nat.cast_succ,add_mul,one_mul]
  exact (ih hv).mul (h _ hw)
abbrev Idx (F:qb):=Fin F.degree
structure Frame (F:qb) (a:ℝ) where
 v:Idx F→𝓞 F.K
 basis:Module.Basis (Idx F) ℚ F.K
 agrees : ∀ i,(v i:F.K)=basis i
 size : ∀ i,v i∈qh.box F.K (exp a)
lemma qam.frame (h:qam F U) (h₁:1∈U) (ht : ∀ u∈U,qm F u a) :
  ∃ (B:Frame F (F.degree*a)) (m:Idx F→ℕ), ∀ i,0 < m i∧(m i:ℝ)≤ exp (F.degree*a) ∧
   ∃ u∈U^F.degree,inc F (B.v i)=(m i:ℂ)*u:=by
 obtain ⟨B,hB⟩:=h.basis h₁
 choose m hm hm' hv using fun i=>qto ht (hB i)
 choose v hv he using fun i=>(qaH ..).mp (hv i)
 have hi (i):IsUnit (m i:ℚ):=isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hm _).ne')
 have hn (i):(v i:F.K)=B.isUnitSMul hi i:=by
  rw [Module.Basis.isUnitSMul,Module.Basis.unitsSMul_apply]
  apply Subtype.ext
  change inc F (v i) = ↑((m i:ℚ) • B i)
  rw [he,Algebra.smul_def]
  simp
 exact ⟨⟨v,B.isUnitSMul hi,hn,hv⟩,m,fun i=>⟨hm i,hm' i,_,hB i,he i⟩⟩
lemma qwK {D:Matrix ι ι ℂ} (h : ∀ i j, ‖D i j‖ ≤ H)
  (hH:0≤ H) (ht:0 < T) {x:ι→ℂ} (hx : ∀ i, ‖x i‖ ≤ T*H) (j:ι) :
  ‖(D.updateCol j x).det‖ ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι:=by
 let b:ι→ℂ:=fun i=>x i/(T:ℂ)
 have he:x=(T:ℂ) • b:=by
  funext i
  exact (mul_div_cancel₀ _ (by exact_mod_cast ht.ne':(T:ℂ)≠0)).symm
 rw [he,Matrix.det_updateCol_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
 apply mul_le_mul_of_nonneg_left _ ht.le
 refine Elim.vp _ ?_ hH
 intro i l
 rw [Matrix.updateCol_apply]
 split
 ·unfold b
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ ht,mul_comm]
  exact hx i
 ·exact h _ _
lemma qjf (D:Matrix ι ι ℤ):(D.det:ℂ)=((Int.castRingHom ℂ).mapMatrix D).det:=
 RingHom.map_det (Int.castRingHom ℂ) D
lemma qqw {D:Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H) (hH:0≤ H) :
  |(D.det:ℝ)| ≤ ((Fintype.card ι:ℝ)*H)^Fintype.card ι:=by
 rw [←Complex.norm_intCast,qjf]
 refine Elim.vp _ (fun i j => ?_) hH
 simpa using h i j
lemma qqx {D:Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H)
  (hH:0≤ H) (ht:0 < T) {x:ι→ℤ} (hx : ∀ i, |(x i:ℝ)| ≤ T*H) (j:ι) :
  |((D.updateCol j x).det:ℝ)| ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι:=by
 rw [←Complex.norm_intCast,qjf]
 have he:(Int.castRingHom ℂ).mapMatrix (D.updateCol j x) =
   ((Int.castRingHom ℂ).mapMatrix D).updateCol j (fun i=>(x i:ℂ)):=by
  ext i l
  by_cases hl:l=j <;> simp [Matrix.updateCol_apply,hl]
 rw [he]
 exact qwK (fun i l=>by simpa using h i l) hH ht
  (fun i=>by simpa using hx i) j
lemma qww {x:𝓞 L₀} (hx : ∀ σ, ‖emb σ x‖ ≤ H) :
  |(Algebra.trace ℤ (𝓞 L₀) x:ℝ)| ≤ Module.finrank ℚ L₀*H:=by
 have he:(Algebra.trace ℤ (𝓞 L₀) x:ℂ) = ∑ σ:L₀→ₐ[ℚ] ℂ,σ (x:L₀):=by
  rw [←trace_eq_sum_embeddings,←qeq]
  simp
 rw [←Complex.norm_intCast,he]
 refine (norm_sum_le _ _).trans ?_
 simpa [AlgHom.card] using (sum_le_sum (s:=univ) (f:=fun σ:L₀→ₐ[ℚ] ℂ => ‖σ (x:L₀)‖)
  (g:=fun _=>H) (fun σ _=>hx σ.toRingHom))
lemma qlF {x y:𝓞 L₀} (hx:x∈qh.box L₀ H) (hy:y∈qh.box L₀ T) :
  |(Algebra.trace ℤ (𝓞 L₀) (x*y):ℝ)| ≤ Module.finrank ℚ L₀*(H*T):=by
 apply qww
 intro σ
 rw [map_mul,norm_mul]
 exact mul_le_mul (qy.mp hx σ) (qy.mp hy σ) (norm_nonneg _)
  ((norm_nonneg _).trans (qy.mp hx σ))
namespace Frame
variable (B₀:Frame F a)
def mat:=Algebra.traceMatrix ℤ B₀.v
lemma qrZ (i j:Idx F):B₀.mat i j=Algebra.trace ℤ (𝓞 F.K) (B₀.v i*B₀.v j):=rfl
lemma qcE:(Int.castRingHom ℚ).mapMatrix B₀.mat=Algebra.traceMatrix ℚ B₀.basis:=by
 ext i j
 change ((B₀.mat i j):ℚ)=_
 rw [B₀.qrZ,qeq,Algebra.traceMatrix_apply,Algebra.traceForm_apply,←B₀.agrees,←B₀.agrees]
 rfl
lemma qjO:B₀.mat.det≠0:=by
 have ht:=Algebra.discr_not_zero_of_basis ℚ B₀.basis
 rw [Algebra.discr,←B₀.qcE,←RingHom.map_det] at ht
 exact fun h=>ht (by rw [h,map_zero])
lemma divides:NumberField.discr F.K ∣ B₀.mat.det:=by
 let b:=(RingOfIntegers.basis F.K).reindex (Fintype.equivOfCardEq
  (show _=Fintype.card (Idx F) by
   rw [Fintype.card_fin]
   exact (Module.finrank_eq_card_basis (NumberField.integralBasis F.K)).symm))
 have he:=Algebra.discr_of_matrix_vecMul b (b.toMatrix B₀.v)
 rw [b.toMatrix_map_vecMul,NumberField.discr_eq_discr] at he
 change _ ∣ Algebra.discr ℤ B₀.v
 rw [he]
 exact dvd_mul_left _ _
def dual (x:𝓞 F.K) (i:Idx F):=Algebra.trace ℤ (𝓞 F.K) (B₀.v i*x)
def rep (x:𝓞 F.K) (i:Idx F):ℤ:=(B₀.mat.updateCol i (B₀.dual x)).det
lemma qoU (x:𝓞 F.K) (j:Idx F) :
  (B₀.dual x j:ℚ) = ∑ i,B₀.basis.repr (x:F.K) i • Algebra.traceMatrix ℚ B₀.basis j i:=by
 simp only [dual,qeq,Algebra.traceMatrix_apply,←map_smul,←map_sum,Module.Basis.sum_repr]
 rw [Algebra.traceForm_apply,←B₀.agrees]
 rfl
lemma qud (x:𝓞 F.K) (i:Idx F) :
  (B₀.rep x i:ℚ)=B₀.basis.repr (x:F.K) i*B₀.mat.det:=by
 have ht (A:Matrix (Idx F) (Idx F) ℤ) :
   (A.det:ℚ)=((Int.castRingHom ℚ).mapMatrix A).det:=RingHom.map_det (Int.castRingHom ℚ) A
 have he:(Int.castRingHom ℚ).mapMatrix (B₀.mat.updateCol i (B₀.dual x)) =
   (Algebra.traceMatrix ℚ B₀.basis).updateCol i
    (fun j => ∑ l,B₀.basis.repr (x:F.K) l • Algebra.traceMatrix ℚ B₀.basis j l):=by
  rw [←B₀.qcE]
  change (B₀.mat.updateCol i (B₀.dual x)).map (Int.castRingHom ℚ)=_
  rw [Matrix.map_updateCol,B₀.qcE]
  congr 1
  ·exact B₀.qcE
  exact funext (B₀.qoU x)
 rw [rep,ht,ht,he,B₀.qcE,Matrix.det_updateCol_sum,smul_eq_mul]
lemma qpr (x:𝓞 F.K) :
  (B₀.mat.det:ℂ)*inc F x = ∑ i,(B₀.rep x i:ℂ)*inc F (B₀.v i):=by
 have he:((B₀.mat.det:ℚ) • (x:F.K)) =
   ∑ i,(B₀.rep x i:ℚ) • (B₀.v i:F.K):=by
  simp_rw [B₀.qud,B₀.agrees,mul_comm _ (B₀.mat.det:ℚ),mul_smul,←Finset.smul_sum,
   Module.Basis.sum_repr]
 have hh:=congrArg F.K.subtype he
 simp only [Algebra.smul_def,map_sum,map_mul,map_intCast] at hh
 simpa using! hh
end Frame
def jD (F:qb) (a:ℝ):=2*F.degree*(F.degree+a)
namespace Frame
variable (B₀:Frame F a)
lemma qcD (i j:Idx F) :
  |(B₀.mat i j:ℝ)| ≤ F.degree*(exp a*exp a):=
 qlF (B₀.size i) (B₀.size j)
lemma qic (F:qb) (a:ℝ) :
  ((Fintype.card (Idx F):ℝ)*(F.degree*(exp a*exp a)))^Fintype.card (Idx F)
   ≤ exp (jD F a):=by
 rw [Fintype.card_fin]
 have hc:Cap (F.degree:ℝ) F.degree:=qdi (by positivity) le_rfl
 unfold jD
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 exact le_of_eq (by ring)
lemma vp : |(B₀.mat.det:ℝ)| ≤ exp (jD F a):=
 (qqw B₀.qcD (by positivity)).trans (qic F a)
include B₀ in
lemma qoG : |(NumberField.discr F.K:ℝ)| ≤ exp (jD F a):=by
 apply le_trans _ B₀.vp
 rw [←Int.cast_abs,←Int.cast_abs]
 exact_mod_cast Int.le_of_dvd (abs_pos.mpr B₀.qjO) (by simpa [abs_dvd,dvd_abs] using B₀.divides)
include B₀ in
lemma qoH:log |(NumberField.discr F.K:ℝ)| ≤ jD F a:=by
 have hn:=NumberField.discr_ne_zero F.K
 simpa using log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) B₀.qoG
lemma quc (ha:0≤ a) (hH:0 < H) {x:𝓞 F.K}
  (hx:x∈qh.box F.K H) (j:Idx F) :
  |(B₀.rep x j:ℝ)| ≤ H*exp (jD F a):=by
 have hv (i) : |(B₀.dual x i:ℝ)| ≤ H*(F.degree*(exp a*exp a)):=by
  apply (qlF (B₀.size i) hx).trans
  change F.degree*(exp a*H)≤_
  rw [mul_comm (exp a) H,←mul_assoc,mul_comm (F.degree:ℝ) H,mul_assoc]
  gcongr
  exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp_iff.mpr ha)
 exact (qqx B₀.qcD (by positivity) hH hv j).trans
  (mul_le_mul_of_nonneg_left (qic F a) hH.le)
end Frame
lemma qow (h:G.K≤ F.K):G.degree≤ F.degree:=by
 let f:G.K→ₗ[ℚ] F.K:=(Subfield.inclusion h).toRatAlgHom.toLinearMap
 have hi:Function.Injective f:=(Subfield.inclusion h).injective
 exact LinearMap.finrank_le_finrank_of_injective hi
lemma generate (hh : ∀ u∈U,u∈F.K) (h : ∀ u∈U, ‖u‖ = 1) :
  ∃ G:qb,G.K≤ F.K∧G.degree≤ F.degree∧qam G U:=by
 let E:=Subfield.closure (U:Set ℂ)
 have hs:E≤ F.K:=Subfield.closure_le.mpr fun _ hu=>hh _ hu
 let f:E→ₗ[ℚ] F.K:=(Subfield.inclusion hs).toRatAlgHom.toLinearMap
 have hi:Function.Injective f:=(Subfield.inclusion hs).injective
 let:FiniteDimensional ℚ E:=FiniteDimensional.of_injective f hi
 let:NumberField E:={}
 let G:qb:=⟨E,qvy h⟩
 exact ⟨G,hs,qow (G:=G) hs,fun _ hu=>Subfield.subset_closure hu,
  fun _ ht=>Subfield.closure_le.mpr fun _ hu=>ht _ hu⟩
lemma qmZ (h:G.K≤ F.K) (hx:x∈G.K) (hc:qu F x H):qu G x H:=by
 let:Algebra G.K F.K:=(Subfield.inclusion h).toAlgebra
 let:Algebra.IsAlgebraic G.K F.K:=Algebra.IsAlgebraic.tower_top (K:=ℚ) G.K
 refine ⟨⟨x,hx⟩,rfl,fun σ => ?_⟩
 obtain ⟨τ,hτ⟩:=qpv (L:=F.K) σ
 rw [←hτ]
 exact hc.bound (h hx) τ
lemma qrd (h:G.K≤ F.K) (hx:x∈G.K) (hc:qm F x a):qm G x a:=by
 obtain ⟨m,hm,hb,hi,ht⟩:=hc
 exact ⟨m,hm,hb,hi,qmZ h (G.K.mul_mem (by simp) hx) ht⟩
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P Q V U A:Finset ℂ} {x y p t z:ℂ} {s:qf} {k m n r:ℕ} {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β:ι→ℂ} {M:ι→ℕ}
variable {u v w:ℂ} {a b d h:ℝ} {i j l:ℕ}
def Hit (P:Finset ℂ) (u:ℂ) (a:ℝ):=
 ∃ v:ℂ, ∃ V⊆P,V⊆copy P u v∧(P.card:ℝ)≤ exp a*V.card
def Close (P:Finset ℂ) (u:ℂ) (a:ℝ):=((u • P-P).card:ℝ)≤ exp a*P.card
lemma qnY (h:V⊆copy P u v):(u • P - V).card≤(P-P).card:=by
 apply le_trans _ (card_image_le (s:=P-P) (f:=fun x=>u*x-v))
 apply card_le_card
 intro x hx
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hx
 obtain ⟨p,hp,rfl⟩:=mem_smul_finset.mp ha
 obtain ⟨q,hq,rfl⟩:=mem_image.mp (h hb)
 exact mem_image.mpr ⟨_,mem_sub.mpr ⟨_,hp,_,hq,rfl⟩,by simp only [smul_eq_mul]; ring⟩
lemma Hit.close (h:Hit P u a) (hp:qg.Small P k):Close P u (a+2*k):=by
 obtain ⟨v,V,hv,ht,he⟩:=h
 have hn:(0:ℝ) < P.card:=by exact_mod_cast card_pos.mpr hp.nonempty
 have hb:=(ruzsa_triangle_inequality_sub_sub_sub (u • P) V P).trans
  (Nat.mul_le_mul (qnY ht) (card_le_card (sub_subset_sub (Subset.refl _) hv)))
 have hl:((u • P-P).card:ℝ)*V.card≤((P-P).card:ℝ)^2:=by rw [sq]; exact_mod_cast hb
 apply le_of_mul_le_mul_right _ hn
 calc
  _≤((u • P-P).card:ℝ)*(exp a*V.card):=by gcongr
  _=exp a*(((u • P-P).card:ℝ)*V.card):=by ring
  _≤ exp a*(exp k*P.card)^2:=
   mul_le_mul_of_nonneg_left (hl.trans (pow_le_pow_left₀ (by positivity) hp.diff _)) (exp_pos _).le
  _=_:=by rw [exp_add,two_mul,exp_add]; ring
lemma qvH (P Q:Finset ℂ):(P-Q).card=(Q-P).card:=by
 have h:P-Q=(Q-P).image Neg.neg:=by
  ext x
  simp only [Finset.mem_sub,Finset.mem_image]
  constructor
  ·rintro ⟨p,hp,q,hq,rfl⟩
   exact ⟨_,⟨_,hq,_,hp,rfl⟩,by ring⟩
  ·rintro ⟨_,⟨q,hq,p,hp,rfl⟩,rfl⟩
   exact ⟨_,hp,_,hq,by ring⟩
 rw [h,card_image_of_injective _ neg_injective]
set_option maxHeartbeats 1800000 in
lemma Close.mul (h:Close P u a) (h':Close P v b) (hn:0 < P.card) (hu:u≠0) :
  Close P (u*v) (a+b):=by
 have h₀:((u*v) • P-u • P).card≤(v • P-P).card:=by
  refine le_trans (b:=(u • (v • P-P)).card) (card_le_card ?_) card_smul_finset_le
  intro x hx
  obtain ⟨p,hp,q,hq,rfl⟩:=mem_sub.mp hx
  obtain ⟨z,hz,rfl⟩:=mem_smul_finset.mp hp
  obtain ⟨y,hy,rfl⟩:=mem_smul_finset.mp hq
  exact mem_smul_finset.mpr ⟨_,mem_sub.mpr ⟨_,mem_smul_finset.mpr ⟨_,hz,rfl⟩,_,hy,rfl⟩,
   by simp only [smul_eq_mul]; ring⟩
 have hh:=ruzsa_triangle_inequality_sub_sub_sub ((u*v) • P) (u • P) P
 rw [card_smul_finset₀ hu P,qvH P] at hh
 have ht:=(Nat.cast_le (α:=ℝ)).mpr (hh.trans (Nat.mul_le_mul_right _ h₀))
 rw [Nat.cast_mul,Nat.cast_mul] at ht
 apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
 refine ht.trans ((mul_le_mul h' h (by positivity) (by positivity)).trans_eq ?_)
 rw [exp_add]
 ring
lemma Close.pair (h:Close P u a) (h':Close P v b) (hn:0 < P.card) :
  ((u • P-v • P).card:ℝ)≤ exp (a+b)*P.card:=by
 have ht:=(Nat.cast_le (α:=ℝ)).mpr (ruzsa_triangle_inequality_sub_sub_sub
  (u • P) P (v • P))
 rw [Nat.cast_mul,Nat.cast_mul] at ht
 apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
 refine ht.trans ((mul_le_mul h h' (by positivity) (by positivity)).trans_eq ?_)
 rw [exp_add]
 ring
lemma Hit.unit (P:Finset ℂ) (ha:0≤ a):Hit P 1 a:=by
 refine ⟨0,P,Subset.refl _,?_,le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr ha)⟩
 intro x hx
 exact mem_image.mpr ⟨x,hx,by simp⟩
lemma qny (hp:qg.Small P k)
  (hs : ∀ u∈U,u≠0∧Hit P u a) (hu:u∈U^n) :
  u≠0∧Close P u (k+n*(a+2*k)):=by
 induction n generalizing u with
 | zero =>
  rw [pow_zero,Finset.mem_one] at hu
  rw [hu]
  exact ⟨one_ne_zero,by simpa [Close] using hp.diff⟩
 | succ n ih =>
  rw [pow_succ'] at hu
  obtain ⟨v,hv,w,hw,rfl⟩:=mem_mul.mp hu
  obtain ⟨h₁,h₂⟩:=ih hw
  obtain ⟨hv',ht⟩:=hs v hv
  refine ⟨mul_ne_zero hv' h₁,?_⟩
  rw [Nat.cast_succ,show (k:ℝ)+(n+1)*(a+2*k)=(a+2*k)+(k+n*(a+2*k)) by ring]
  exact (ht.close hp).mul h₂ (card_pos.mpr hp.nonempty) hv'
def cloud (P U:Finset ℂ):=U.biUnion fun u=>u • P
lemma qhN (hu:u∈U):u • P⊆cloud P U:=
 subset_biUnion_of_mem (fun u=>u • P) hu
lemma qnz (hc : ∀ u∈U,Close P u a) (hn:0 < P.card) :
  ((cloud P U - cloud P U).card:ℝ)≤(U.card:ℝ)^2*(exp (a+a)*P.card):=by
 let f:=fun t:ℂ × ℂ=>t.1 • P - t.2 • P
 have ht:cloud P U - cloud P U⊆(U ×ˢ U).biUnion f:=by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hz
  obtain ⟨u,hu,hx⟩:=mem_biUnion.mp hx
  obtain ⟨v,hv,hy⟩:=mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,mem_sub.mpr ⟨_,hx,_,hy,rfl⟩⟩
 apply (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans
 rw [Nat.cast_sum]
 have hh : ∑ t∈U ×ˢ U,((f t).card:ℝ) ≤ ∑ _∈U ×ˢ U,exp (a+a)*P.card:=
  sum_le_sum fun _ ht=>(hc _ (mem_product.mp ht).1).pair (hc _ (mem_product.mp ht).2) hn
 simpa [sq] using hh
lemma qnA (h:(U.card:ℝ)≤ exp d):((cloud P U).card:ℝ)≤ exp d*P.card:=by
 have hh:=card_biUnion_le_card_mul U (fun u=>u • P) P.card fun _ _=>card_smul_finset_le
 rw [cloud]
 exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; gcongr)
lemma qnB (h:(U.card:ℝ)≤ exp d) (h₁:1∈U) (hn:0 < P.card)
  (hc : ∀ u∈U,Close P u a) (ha:0≤ a) (hd:0≤ d) :
  qg.Small (cloud P U) ⌈2*(a+d)+1⌉₊:=by
 have ht:P⊆cloud P U:=by simpa using (qhN (P:=P) h₁)
 refine ⟨Nat.ceil_pos.mpr (by positivity),(card_pos.mp hn).mono ht,(qnz hc hn).trans ?_⟩
 calc
  _≤(exp d)^2*(exp (a+a)*P.card):=by gcongr
  _=exp (2*(a+d))*P.card:=by rw [sq,←exp_add,←mul_assoc,←exp_add]; congr 2;ring
  _≤_:=mul_le_mul (exp_le_exp.mpr ((le_add_of_nonneg_right zero_le_one).trans
   (Nat.le_ceil _))) (Nat.cast_le.mpr (card_le_card ht)) (by positivity) (by positivity)
lemma qvO {α:Type} (A:Finset α) {f:α→ℂ}
  (h : ∀ x∈A,f x∈P) : ∑ x∈A,f x∈A.card • P:=by
 classical
 induction A using Finset.induction_on with
 | empty=>simp
 | @insert i A hi ih =>
  rw [sum_insert hi,card_insert_of_notMem hi,succ_nsmul,add_comm _ P]
  exact mem_add.mpr ⟨_,h _ (mem_insert_self ..),_,ih (fun _ hz=>h _ (mem_insert_of_mem hz)),rfl⟩
lemma qsn (hu:u∈U) (hp:x∈region P j):u*x∈region (cloud P U) j:=by
 have ht : ∀ j:ℕ, ∀ x∈j • P,u*x∈j • cloud P U:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih =>
   intro y hy
   rw [succ_nsmul] at hy ⊢
   obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hy
   exact mem_add.mpr ⟨_,ih _ ha,_,qhN hu (mem_smul_finset.mpr ⟨_,hb,rfl⟩),
    by rw [mul_add];rfl⟩
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hp
 exact mem_sub.mpr ⟨_,ht _ _ ha,_,ht _ _ hb,(mul_sub ..).symm⟩
lemma qvP {f:ι→ℂ} (h : ∀ i,f i∈region P j) :
  ∑ i,f i∈region P (Fintype.card ι*j):=by
 rw [qae,mul_smul,←card_univ]
 exact qvO _ (fun i _=>(qae _ _) ▸ h i)
def qbl (r k:ℕ) (a:ℝ):=k+r*(a+2*k)
def qcZ (r k:ℕ) (a:ℝ):=8*r*(2*(qbl r k a+r+1)+2)+(r+1)
def wordSet (P:Finset ℂ) (w:ι→ℂ):=
 region (cloud P (insert 1 (univ.image w))) (Fintype.card ι*4)
lemma qxk (hp:qg.Small P k) (ha:0≤ a)
  (h₁:1∈U) (ht:(U.card:ℝ)≤ exp (r+1))
  (hc : ∀ u∈U,Close P u (qbl r k a)) :
  ((region (cloud P U) (r*4)).card:ℝ)≤ exp (qcZ r k a)*P.card:=by
 have hz:0≤ qbl r k a:=by unfold qbl; positivity
 have hh:=qnB ht h₁ (card_pos.mpr hp.nonempty) hc hz (by positivity)
 have he:=Nat.ceil_lt_add_one
  (show 0≤2*(qbl r k a+(r+1))+1 by positivity)
 refine (hh.growth (r*4) (r*4)).trans ?_
 refine (mul_le_mul_of_nonneg_left (qnA ht) (exp_pos _).le).trans ?_
 rw [←mul_assoc,←exp_add]
 apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
 unfold qcZ
 push_cast
 nlinarith [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg r)]
lemma qxj (hp:qg.Small P k) (ha:0≤ a)
  (hs : ∀ u∈U,u≠0∧Hit P u a) {w:ι→ℂ} (hw : ∀ i,w i∈U^Fintype.card ι) :
  ((wordSet P w).card:ℝ)≤ exp (qcZ (Fintype.card ι) k a)*P.card:=by
 apply qxk hp ha (mem_insert_self ..)
 ·have ht:=(card_insert_le 1 (univ.image w)).trans (Nat.add_le_add_right card_image_le 1)
  rw [card_univ] at ht
  exact (Nat.cast_le.mpr ht).trans (by push_cast; linarith [add_one_le_exp (Fintype.card ι+1)])
 intro x hx
 rcases mem_insert.mp hx with rfl|h
 ·unfold Close
  rw [one_smul]
  apply hp.diff.trans
  unfold qbl
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))) (by positivity)
 obtain ⟨i,_,rfl⟩:=mem_image.mp h
 exact (qny hp hs (hw i)).2
lemma qxl (p:Chart P ι) (w:κ→ℂ) (f:κ→ι→ℤ)
  (h : ∀ i,f i∈sides p.M) :
  ∑ i,w i*form p.β (f i)∈wordSet P w:=by
 apply qvP
 intro i
 apply qsn (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
 apply p.inside
 rw [←p.proper.image]
 exact mem_image_of_mem _ (h i)
def breadth (a:ℝ):=⌈exp a+1⌉₊
set_option maxHeartbeats 1800000 in
lemma qvs (hm:0 < m) {z:ℤ} (hz : |(z:ℝ)| ≤ exp a*m) :
  ∃ q∈interval (breadth a), ∃ y∈interval m,q*m+y=z:=by
 let q:=z/(m:ℤ)
 let y:=z % (m:ℤ)
 have hl:0≤ y:=Int.emod_nonneg _ (by exact_mod_cast hm.ne')
 have hu:y < m:=Int.emod_lt_of_pos _ (by exact_mod_cast hm)
 have he:q*m+y=z:=Int.ediv_mul_add_emod ..
 refine ⟨q,mem_Icc.mpr ?_,y,mem_Icc.mpr ⟨by omega,hu.le⟩,he⟩
 have ht:(q:ℝ)*m+y=z:=by exact_mod_cast he
 have hm':(0:ℝ) < m:=by positivity
 have hr:=mul_le_mul_of_nonneg_right (show exp a+1≤(breadth a:ℝ) from Nat.le_ceil _) hm'.le
 have hl':(0:ℝ)≤ y:=by exact_mod_cast hl
 have hu':(y:ℝ) < m:=by exact_mod_cast hu
 have hh:=abs_le.mp hz
 have hk : -(breadth a:ℝ)≤ q∧(q:ℝ)≤ breadth a:=
  ⟨le_of_mul_le_mul_right (by linarith) hm',le_of_mul_le_mul_right (by linarith) hm'⟩
 exact_mod_cast hk
def offset (p:Chart P ι) (w:κ→ℂ) (q:κ × ι→ℤ):=
 ∑ i,w i*form p.β (fun j=>q (i,j)*p.M j)
def larger (p:Chart P ι) (w:κ→ℂ) (a:ℝ):=
 (sides (fun _=>breadth a)).image (offset p w)+wordSet P w
lemma qqR (p:Chart P ι) (w:κ→ℂ) (f:κ→ι→ℤ)
  (h : ∀ i j, |(f i j:ℝ)| ≤ exp a*p.M j) :
  ∑ i,w i*form p.β (f i)∈larger p w a:=by
 choose q hq y hy he using fun i j=>qvs (p.proper.positive j) (h i j)
 let q':κ × ι→ℤ:=fun t=>q t.1 t.2
 have hq':q'∈sides (fun _=>breadth a):=Fintype.mem_piFinset.mpr fun t=>hq _ _
 have hy' : ∀ i,y i∈sides p.M:=fun _=>Fintype.mem_piFinset.mpr fun _=>hy _ _
 refine mem_add.mpr ⟨_,mem_image_of_mem _ hq',_,qxl p w y hy',?_⟩
 rw [offset,←sum_add_distrib]
 apply sum_congr rfl
 intro i _
 rw [←mul_add,←qdz]
 exact congrArg (fun l=>w i*form p.β l) (funext (he i))
lemma qmP (ha:0≤ a):2*(breadth a:ℝ)+1≤ exp (a+3):=by
 have hn:=Nat.ceil_lt_add_one (show 0≤ exp a+1 by positivity)
 rw [show a+3=a+1+1+1 by ring,exp_add,exp_add,exp_add]
 have ht (x:ℝ) (hx:0≤ x):2*x≤ x*exp 1:=
  by nlinarith [add_one_le_exp 1]
 unfold breadth
 linarith [ht (exp a) (by positivity),ht (exp a*exp 1) (by positivity),
  ht (exp a*exp 1*exp 1) (by positivity),one_le_exp_iff.mpr ha]
lemma qqQ (p:Chart P ι) (w:κ→ℂ) (ha:0≤ a) :
  ((larger p w a).card:ℝ)≤ exp (Fintype.card κ*(Fintype.card ι:ℝ)*(a+3)) *
   (wordSet P w).card:=by
 refine (Nat.cast_le.mpr (card_add_le.trans (Nat.mul_le_mul_right _ card_image_le))).trans ?_
 rw [Nat.cast_mul,jZ,prod_const,card_univ,Fintype.card_prod,Nat.cast_pow]
 push_cast
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 refine (pow_le_pow_left₀ (by positivity) (qmP ha) _).trans_eq ?_
 rw [←exp_nat_mul,Nat.cast_mul]
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P Q V U A B:Finset ℂ} {D E:Finset qf} {S:Finset qn} {g:qc} {x y p t z:ℂ} {s:qf} {c:qn} {C H R J K:ℝ} {k m n r:ℕ} {F:qb} {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β:ι→ℂ} {M:ι→ℕ}
variable {u v w:ℂ} {a b d e h Z T:ℝ} {i j l:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
def lin (F:qb) (β:ι→ℂ):(ι→ F.K)→ₗ[F.K] ℂ where
 toFun x:=∑ i,(x i:ℂ)*β i
 map_add' x y:=by simp [add_mul,sum_add_distrib]
 map_smul' c x:=by
  simp [Algebra.smul_def,mul_sum,mul_assoc]
  rfl
def cast (F:qb) (x:ι→𝓞 F.K):ι→ F.K:=fun i=>x i
def value (F:qb) (β:ι→ℂ) (x:ι→𝓞 F.K):=lin F β (cast F x)
def sized (F:qb) (M:ι→ℕ) (a:ℝ):=
 Fintype.piFinset fun i=>qh.box F.K (exp a*M i)
def values (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ):=
 (sized F M a).image (value F β)
lemma qbm (F:qb) (β:ι→ℂ) (x:ι→𝓞 F.K) :
  value F β x = ∑ i,inc F (x i)*β i:=rfl
lemma jh {x:ι→𝓞 F.K} :
  x∈sized F M a ↔ ∀ i σ, ‖emb σ (x i)‖ ≤ exp a*M i:=by
 simp [sized,qy]
namespace Frame
variable (B₀:Frame F a) {w:Idx F→ℂ} {L:Idx F→ℕ}
def entry (L:Idx F→ℕ) (x:ι→𝓞 F.K) (j:Idx F) (i:ι):=
 (L j:ℤ)*B₀.rep (x i) j
lemma qpK (hw : ∀ i,inc F (B₀.v i)=(L i:ℂ)*w i) (β:ι→ℂ)
  (x:ι→𝓞 F.K) :
  (B₀.mat.det:ℂ)*value F β x = ∑ i,w i*form β (B₀.entry L x i):=by
 rw [qbm,mul_sum]
 simp only [form,mul_sum]
 rw [sum_comm (f:=fun j i=>w j*((B₀.entry L x j i:ℂ)*β i))]
 apply sum_congr rfl
 intro i _
 rw [←mul_assoc,B₀.qpr,sum_mul]
 apply sum_congr rfl
 intro j _
 rw [hw,entry,Int.cast_mul,Int.cast_natCast]
 ring
lemma qpd (ha:0≤ a) (hl : ∀ i,(L i:ℝ)≤ exp a) (hm : ∀ i,0 < M i)
  {x:ι→𝓞 F.K} (hx:x∈sized F M b) (j:Idx F) (i:ι) :
  |(B₀.entry L x j i:ℝ)| ≤ exp (a+b+jD F a)*M i:=by
 rw [entry,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
 have he:=B₀.quc ha (by have:=hm i; positivity)
  (Fintype.mem_piFinset.mp hx i) j
 refine (mul_le_mul (hl j) he (by positivity) (by positivity)).trans_eq ?_
 rw [exp_add,exp_add]; ring
end Frame
def qcq (F:qb) (a t:ℝ):=a+t+jD F a
lemma Frame.qhd (p:Chart P ι) (B₀:Frame F a)
  {w:Idx F→ℂ} {L:Idx F→ℕ} (hw : ∀ i,inc F (B₀.v i)=(L i:ℂ)*w i)
  (ha:0≤ a) (hl : ∀ i,(L i:ℝ)≤ exp a) (t:ℝ) :
  (values F p.β p.M t).card≤(larger p w (qcq F a t)).card:=by
 have hd:(B₀.mat.det:ℂ)≠0:=Int.cast_ne_zero.mpr B₀.qjO
 refine card_le_card_of_injOn (fun x=>(B₀.mat.det:ℂ)*x) ?_
  (fun _ _ _ _ he=>mul_left_cancel₀ hd he)
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
 change (B₀.mat.det:ℂ)*value F p.β x∈_
 rw [B₀.qpK hw]
 exact qqR _ _ _ (B₀.qpd ha hl p.proper.positive hx)
structure vx (P U:Finset ℂ) (F:qb) (a b:ℝ):Prop where
 generates:qam F U
 unit:1∈U
 nonzero : ∀ u∈U,u≠0
 height : ∀ u∈U,qm F u a
 hit : ∀ u∈U,Hit P u b
def qhg (F:qb) (r k:ℕ) (a b t:ℝ):=
 F.degree*(r:ℝ)*(qcq F (F.degree*a) t+3)+qcZ F.degree k b
lemma vx.qhd (h:vx P U F a b) (p:Chart P ι) (hp:qg.Small P k)
  (ha:0≤ a) (hb:0≤ b) (ht:0≤ T) :
  ((values F p.β p.M T).card:ℝ)≤ exp (qhg F (Fintype.card ι) k a b T)*P.card:=by
 obtain ⟨B,m,hm⟩:=h.generates.frame h.unit h.height
 choose w hw he using fun i=>(hm i).2.2
 have hv:=B.qhd p he (by positivity) (fun i=>(hm i).2.1) T
 have hn:0≤ qcq F (F.degree*a) T:=by unfold qcq jD; positivity
 have hl:=(Nat.cast_le.mpr hv).trans (qqQ p w hn)
 have hw' : ∀ i,w i∈U^Fintype.card (Idx F):=by rwa [Fintype.card_fin]
 have hs:=qxj hp hb (fun u hu=>⟨h.nonzero u hu,h.hit u hu⟩) hw'
 refine hl.trans ((mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans_eq ?_)
 rw [←mul_assoc,←exp_add,Fintype.card_fin]
 rfl
lemma vx.discr (h:vx P U F a b) :
  log |(NumberField.discr F.K:ℝ)| ≤ jD F (F.degree*a):=by
 obtain ⟨B,_,_⟩:=h.generates.frame h.unit h.height
 exact B.qoH
namespace qx
variable {𝕜 𝕃:Type} [CommRing 𝕜] [CommRing 𝕃] {I:Finset ι}
set_option maxHeartbeats 1800000 in
lemma select {K:Type} [Field K] (T:Set (ι→ K)) :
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
def mask (𝕜:Type) [CommRing 𝕜] (I:Finset ι):(ι→𝕜)→ₗ[𝕜] (ι→𝕜) where
 toFun x i:=if i∈I then x i else 0
 map_add' x y:=by ext i; simp; split <;> simp_all
 map_smul' c x:=by ext i; simp
@[simp] theorem qrV (x:ι→𝕜) (i:ι) :
  mask 𝕜 I x i=if i∈I then x i else 0:=rfl
@[simp] theorem qrW (x:ι→𝕜):mask 𝕜 I (mask 𝕜 I x)=mask 𝕜 I x:=by
 ext i
 by_cases hi:i∈I <;> simp [hi]
lemma jq (x:ι→𝕜):mask 𝕜 I x=0 ↔ ∀ i∈I,x i=0:=by
 simp [funext_iff]
def qcW (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) :
  (ι→𝕜)→ₗ[𝕜] (ι→𝕜):=
 ∑ i,((LinearMap.proj i).comp A.cramer).smulRight (r i)
lemma qem (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (x:ι→𝕜) :
  qcW A r x = ∑ i,(A.cramer x i) • (r i):=by
 simp [qcW,LinearMap.sum_apply]
lemma qvJ (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (i:ι) :
  qcW A r (A.col i)=A.det • r i:=by
 rw [qem,sum_eq_single_of_mem i (mem_univ _)]
 ·rw [Matrix.cramer_apply,show A.col i=fun j=>A j i from rfl,Matrix.updateCol_eq_self]
 intro j _ h
 rw [Matrix.cramer_apply,show A.col i=fun j=>A j i from rfl,Matrix.det_updateCol_eq_zero h.symm,zero_smul]
def lift (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (I:Finset ι) :
  (ι→𝕜)→ₗ[𝕜] (ι→𝕜):=
 A.det • LinearMap.id - (qcW A r).comp (mask 𝕜 I)
lemma qbK (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (I:Finset ι) (x:ι→𝕜) :
  lift A r I x=A.det • x - qcW A r (mask 𝕜 I x):=by
 simp [lift]
lemma qqW (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) {x:ι→𝕜} (hx:mask 𝕜 I x=0) :
  lift A r I x=A.det • x:=by rw [qbK,hx,map_zero,sub_zero]
lemma qrP (f:𝕜 →+* 𝕃) (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜)
  (I:Finset ι) (x:ι→𝕜) :
  f ∘ lift A r I x=lift (A.map f) (fun i=>f ∘ r i) I (f ∘ x):=by
 have ht:f ∘ mask 𝕜 I x=mask 𝕃 I (f ∘ x):=by
  ext i; by_cases hi:i∈I <;> simp [hi]
 have he (j):f (A.cramer (mask 𝕜 I x) j)=(A.map f).cramer (mask 𝕃 I (f ∘ x)) j:=by
  rw [Matrix.cramer_apply,Matrix.cramer_apply,f.map_det,←ht]
  exact congrArg Matrix.det (Matrix.map_updateCol f)
 funext i
 simp only [qbK,qem,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,
  Finset.sum_apply,map_sub,map_sum,smul_eq_mul,map_mul,he]
 rw [f.map_det]
 rfl
end qx
namespace qx
variable {I:Finset ι}
variable {D₁:Set (ι→𝓞 F.K)}
def matrix (F:qb) (A:Matrix ι ι (𝓞 F.K)):Matrix ι ι F.K:=
 A.map (algebraMap (𝓞 F.K) F.K)
def colset (F:qb) (I:Finset ι) (D:Set (ι→𝓞 F.K)):=
 (fun v=>mask F.K I (cast F v)) '' D
lemma qhM (F:qb) (I:Finset ι) (x:ι→𝓞 F.K) :
  cast F (mask (𝓞 F.K) I x)=mask F.K I (cast F x):=by
 funext i
 by_cases hi:i∈I <;> simp [cast,hi]
structure Pivot (F:qb) (I:Finset ι) (D:Set (ι→𝓞 F.K)) where
 A:Matrix ι ι (𝓞 F.K)
 r:ι→ι→𝓞 F.K
 nz:A.det≠0
 inside : ∀ i,r i∈D
 shape : ∀ i,A.col i=mask (𝓞 F.K) I (r i) ∨ ∃ j,A.col i=Pi.single j 1
 span:colset F I D⊆(Submodule.span F.K (Set.range (matrix F A).col ∩ colset F I D) :
  Set (ι→ F.K))
 match_col : ∀ i,(matrix F A).col i∈colset F I D →
  (matrix F A).col i=mask F.K I (cast F (r i))
set_option maxHeartbeats 1800000 in
lemma pivot (I:Finset ι) (h₀:0∈D₁):Nonempty (Pivot F I D₁):=by
 obtain ⟨v,hi,hv,hs⟩:=select (colset F I D₁)
 have he (i) : ∃ r∈D₁, ∃ z:ι→𝓞 F.K,cast F z=v i ∧
   (z=mask (𝓞 F.K) I r ∨ ∃ j,z=Pi.single j 1) ∧
   (v i∈colset F I D₁→ v i=mask F.K I (cast F r)):=by
  by_cases h:v i∈colset F I D₁
  ·obtain ⟨r,hr,hv'⟩:=h
   exact ⟨r,hr,_,(qhM ..).trans hv',Or.inl rfl,fun _=>hv'.symm⟩
  obtain ⟨j,hj⟩:=(hv i).resolve_left h
  refine ⟨0,h₀,Pi.single j 1,?_,Or.inr ⟨j,rfl⟩,fun h'=>(h h').elim⟩
  rw [hj]
  funext l
  by_cases hl:l=j <;> simp [cast,Pi.single_apply,hl]
 choose r hr z hz hx hm using he
 let A:Matrix ι ι (𝓞 F.K):=Matrix.of fun i j=>z j i
 have ha:(matrix F A).col=v:=funext hz
 have hn:A.det≠0:=by
  rw [←ha] at hi
  have ht:=((matrix F A).isUnit_iff_isUnit_det.mp
   (Matrix.linearIndependent_cols_iff_isUnit.mp hi)).ne_zero
  have hh:(algebraMap (𝓞 F.K) F.K) A.det≠0:=by rw [RingHom.map_det]; exact ht
  exact fun h=>hh (by rw [h,map_zero])
 exact ⟨A,r,hn,hr,hx,by rwa [ha],by rw [ha];exact hm⟩
end qx
namespace qx
variable {I:Finset ι}
variable {D₁:Set (ι→𝓞 F.K)} {x₀:ι→ F.K}
namespace Pivot
variable (p₀:Pivot F I D₁)
def space (F:qb) (D:Set (ι→𝓞 F.K)):=
 Submodule.span F.K (cast F '' D)
def factor:=(p₀.A.det:F.K)
def reduce:=lift (matrix F p₀.A) (fun i=>cast F (p₀.r i)) I
def project:=(mask F.K I).comp p₀.reduce
def liftInt:=lift p₀.A p₀.r I
lemma qcn:(matrix F p₀.A).det=p₀.factor:=
 (RingHom.map_det (algebraMap (𝓞 F.K) F.K) p₀.A).symm
lemma nonzero:p₀.factor≠0:=fun h=>p₀.nz (Subtype.ext h)
lemma qbJ (x:ι→𝓞 F.K):cast F (p₀.liftInt x)=p₀.reduce (cast F x):=
 qrP (algebraMap (𝓞 F.K) F.K) _ _ _ _
lemma long (h:mask F.K I x₀=0):p₀.reduce x₀=p₀.factor • x₀:=
 (qqW _ _ h).trans (by rw [p₀.qcn])
lemma qkG (h:mask F.K I x₀=0):p₀.project x₀=0:=by
 rw [project,LinearMap.comp_apply,p₀.long h,map_smul,h,smul_zero]
lemma qgp (x:ι→ F.K) :
  p₀.project (mask F.K I x)=p₀.project x:=by
 simp only [project,reduce,LinearMap.comp_apply,qbK,qrW,map_sub,map_smul]
lemma qtz (i) (h:(matrix F p₀.A).col i∈colset F I D₁) :
  p₀.project ((matrix F p₀.A).col i)=0:=by
 rw [p₀.match_col i h,p₀.qgp,project,LinearMap.comp_apply,reduce,qbK,
  ←p₀.match_col i h,qvJ,sub_self,map_zero]
lemma vanish:space F D₁≤ LinearMap.ker p₀.project:=by
 have ht:Submodule.span F.K (Set.range (matrix F p₀.A).col ∩ colset F I D₁) ≤
   LinearMap.ker p₀.project:=by
  apply Submodule.span_le.mpr
  rintro x ⟨⟨i,rfl⟩,h⟩
  exact p₀.qtz i h
 apply Submodule.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 rw [SetLike.mem_coe,LinearMap.mem_ker,←p₀.qgp]
 exact ht (p₀.span (Set.mem_image_of_mem _ hx))
lemma same (x:ι→ F.K):p₀.factor • x - p₀.reduce x∈space F D₁:=by
 rw [reduce,qbK,p₀.qcn,sub_sub_cancel,qem]
 apply Submodule.sum_mem
 intro i _
 exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ (p₀.inside i)))
lemma maps (hx:x₀∈space F D₁):p₀.reduce x₀∈space F D₁:=by
 have h:=(space F D₁).sub_mem ((space F D₁).smul_mem p₀.factor hx) (p₀.same x₀)
 rwa [sub_sub_cancel] at h
end Pivot
end qx
namespace qx
def short (M:ι→ℕ) (Z:ℝ):=univ.filter fun i=>(M i:ℝ) < exp Z
lemma qdM {i:ι} : i∈short M Z ↔ (M i:ℝ) < exp Z:=by simp [short]
def rels (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ):=
 {x:ι→𝓞 F.K | x∈sized F M a∧value F β x=0}
abbrev Model (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ):=
 Pivot F (short M Z) (rels F β M a)
def space (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ):=
 Pivot.space F (rels F β M a)
lemma model (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ) :
  Nonempty (Model F β M a Z):=by
 apply pivot
 refine ⟨jh.mpr ?_,?_⟩
 ·intro i σ
  simp only [Pi.zero_apply,map_zero,norm_zero]
  positivity
 rw [qbm]
 simp
lemma qeb {x:ι→𝓞 F.K} (hx:x∈rels F β M a):cast F x∈space F β M a:=
 Submodule.subset_span (Set.mem_image_of_mem _ hx)
lemma qbg (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ) :
  space F β M a≤ LinearMap.ker (lin F β):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 exact hx.2
def jN (r:ℕ) (a Z:ℝ):=r*((r:ℝ)+(a+Z))
def qX (r:ℕ) (a Z:ℝ):=jN r a Z+a+(r+1)
lemma qgE {x:ι→𝓞 F.K} (hx:x∈sized F M a) (σ:F.K →+* ℂ) (i:ι) :
  ‖emb σ (mask (𝓞 F.K) (short M Z) x i)‖ ≤ exp (a+Z):=by
 rw [qrV,exp_add]
 split
 next h =>
  exact (jh.mp hx _ _).trans
   (mul_le_mul_of_nonneg_left (qdM.mp h).le (exp_pos _).le)
 ·rw [map_zero,norm_zero];positivity
lemma qid {A:Matrix ι ι (𝓞 F.K)} (h : ∀ i j, ‖emb σ (A i j)‖ ≤ exp (a+Z)) :
  ‖emb σ A.det‖ ≤ exp (jN (Fintype.card ι) a Z):=by
 rw [RingHom.map_det]
 refine (Elim.vp _ h (exp_pos _).le).trans ?_
 have hc:=qdi (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) le_rfl
 unfold jN
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 exact le_rfl
namespace Pivot
variable (p₀:qx.Model F β M a Z) {x₀:ι→𝓞 F.K}
lemma qcD (ha:0≤ a) (hZ:0≤ Z) (σ:F.K →+* ℂ) (i j:ι) :
  ‖emb σ (p₀.A i j)‖ ≤ exp (a+Z):=by
 rw [←Matrix.col_apply p₀.A j i]
 rcases p₀.shape j with he | ⟨l,he⟩
 ·rw [he]
  exact qgE (p₀.inside j).1 _ _
 rw [he,Pi.single_apply]
 split
 ·rw [map_one,norm_one]
  exact one_le_exp_iff.mpr (by positivity)
 ·rw [map_zero,norm_zero];positivity
lemma vp (ha:0≤ a) (hZ:0≤ Z) :
  p₀.A.det∈qh.box F.K (exp (jN (Fintype.card ι) a Z)):=
 qy.mpr fun σ=>qid (p₀.qcD ha hZ σ)
lemma qoq (ha:0≤ a) (hZ:0≤ Z) (hx:x₀∈sized F M a)
  (σ:F.K →+* ℂ) (i:ι) :
  ‖emb σ (p₀.A.cramer (mask (𝓞 F.K) (short M Z) x₀) i)‖ ≤
   exp (jN (Fintype.card ι) a Z):=by
 rw [Matrix.cramer_apply]
 apply qid
 intro j k
 rw [Matrix.updateCol_apply]
 split
 ·exact qgE hx _ _
 exact p₀.qcD ha hZ _ _ _
set_option maxHeartbeats 1800000 in
lemma qfM (ha:0≤ a) (hZ:0≤ Z) (hx:x₀∈sized F M a) :
  p₀.liftInt x₀∈sized F M (qX (Fintype.card ι) a Z):=by
 apply jh.mpr
 intro i σ
 let r:=Fintype.card ι
 let K:=exp (jN r a Z)*(exp a*M i)
 have ht : ‖emb σ p₀.A.det*emb σ (x₀ i)‖ ≤ K:=by
  rw [norm_mul]
  exact mul_le_mul (qy.mp (p₀.vp ha hZ) σ) (jh.mp hx i σ)
   (norm_nonneg _) (exp_pos _).le
 let c:=p₀.A.cramer (mask (𝓞 F.K) (short M Z) x₀)
 have hs : ‖∑ j,emb σ (c j)*emb σ (p₀.r j i)‖ ≤ r*K:=by
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _:ι,K)
  ·apply sum_le_sum
   intro j _
   rw [norm_mul]
   exact mul_le_mul (p₀.qoq ha hZ hx σ j) (jh.mp (p₀.inside j).1 i σ)
    (norm_nonneg _) (exp_pos _).le
  ·rw [sum_const,nsmul_eq_mul,card_univ]
 simp only [liftInt,qbK,qem,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
  smul_eq_mul,map_sub,map_sum,map_mul]
 refine (norm_sub_le_of_le ht hs).trans ?_
 rw [qX,exp_add,exp_add]
 have hp:1+(r:ℝ)≤ exp (r+1):=by linarith [add_one_le_exp (r+1)]
 exact (le_of_eq (show K+r*K=(1+r)*K by ring)).trans
  ((mul_le_mul_of_nonneg_right hp (by unfold K;positivity)).trans_eq (by unfold K r;ring))
lemma move (x:ι→ F.K) :
  lin F β (p₀.reduce x)=p₀.factor • lin F β x:=by
 have h:=(qbg F β M a) (p₀.same x)
 rwa [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero,eq_comm] at h
end Pivot
end qx
set_option maxHeartbeats 1800000 in
lemma Frame.round (B₀:Frame F a) (x:F.K) :
  ∃ y:𝓞 F.K, ∀ σ:F.K →+* ℂ, ‖σ (x-y)‖ ≤ F.degree*exp a:=by
 let q:=fun i=>B₀.basis.repr x i
 let n:=fun i => ⌊q i⌋
 let y:=∑ i,(n i:𝓞 F.K)*B₀.v i
 refine ⟨y,fun σ => ?_⟩
 have he:x = ∑ i,(q i:F.K)*B₀.basis i:=by
  simpa [Algebra.smul_def,q] using (B₀.basis.sum_repr x).symm
 have hy:(y:F.K) = ∑ i,(n i:F.K)*B₀.basis i:=by
  change (algebraMap (𝓞 F.K) F.K) (∑ i,(n i:𝓞 F.K)*B₀.v i)=_
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_intCast,←B₀.agrees]
 have hd (i) : ‖(q i:ℂ)-(n i:ℂ)‖ ≤ 1:=by
  rw [←Rat.cast_intCast,←Rat.cast_sub,Complex.norm_ratCast]
  have h₁:(n i:ℝ)≤ q i:=by exact_mod_cast Int.floor_le (q i)
  have h₂:(q i:ℝ) < (n i:ℝ)+1:=by exact_mod_cast Int.lt_floor_add_one (q i)
  push_cast
  exact abs_le.mpr ⟨by linarith,by linarith⟩
 rw [hy,he,←sum_sub_distrib,map_sum]
 apply (norm_sum_le ..).trans
 apply le_trans (b:=∑ _:Idx F,exp a)
 ·apply sum_le_sum
  intro i _
  rw [←sub_mul,map_mul,map_sub,map_ratCast,map_intCast,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hd i)).trans
  rw [←B₀.agrees]
  exact qy.mp (B₀.size i) σ
 ·rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
lemma qvo {K:Type} [Field K] {S:Set (ι→ K)} {x:ι→ K}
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
def rounding (F:qb) (r:ℕ) (a b:ℝ):=r+(F.degree+a)+b
set_option maxHeartbeats 1800000 in
lemma qpL (B₀:Frame F a) {D:Set (ι→𝓞 F.K)} {x:ι→𝓞 F.K}
  (hs : ∀ z∈D,z∈sized F M b)
  (hx:cast F x∈Submodule.span F.K (cast F '' D)) :
  ∃ y∈sized F M (rounding F (Fintype.card ι) a b),x-y∈Submodule.span (𝓞 F.K) D:=by
 obtain ⟨τ,fτ,hτ,v,c,hv,he⟩:=qvo hx
 choose w hw hw' using hv
 choose m hm using fun j=>B₀.round (c j)
 let y:=x - ∑ j,m j • w j
 refine ⟨y,?_,?_⟩
 ·have hl (i):(y i:F.K) = ∑ j,(c j-m j)*(w j i:F.K):=by
   have hu:=congrFun he i
   simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←hw'] at hu
   change (algebraMap (𝓞 F.K) F.K) (x i - (∑ j,m j • w j) i)=_
   simp only [Finset.sum_apply,map_sub,map_sum,Pi.smul_apply,smul_eq_mul,map_mul,
    sub_mul,sum_sub_distrib]
   exact congrArg (· - ∑ j,(m j:F.K)*(w j i:F.K)) hu.symm
  apply jh.mpr
  intro i σ
  change ‖σ (y i:F.K)‖ ≤ _
  rw [hl,map_sum]
  refine (norm_sum_le ..).trans ?_
  calc
   _ ≤ ∑ _:τ,(F.degree*exp a)*(exp b*M i):=by
    apply sum_le_sum
    intro j _
    rw [map_mul,norm_mul]
    exact mul_le_mul (hm j σ) (jh.mp (hs _ (hw j)) i σ) (norm_nonneg _) (by positivity)
   _≤_:=by
    rw [sum_const,nsmul_eq_mul,card_univ,←mul_assoc,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hr:=qdi (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hτ)
    have hd:=qdi (Nat.cast_nonneg (α:=ℝ) F.degree) le_rfl
    unfold rounding
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith
 ·unfold y
  rw [sub_sub_cancel]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hw i))
namespace qx
variable {𝕜:Type} [CommRing 𝕜]
def Long (M:ι→ℕ) (Z:ℝ) (x:ι→𝕜):=mask 𝕜 (short M Z) x=0
def single (F:qb) (i:ι):ι→ F.K:=Pi.single i 1
@[simp] theorem qjz (F:qb) (β:ι→ℂ) (i:ι) :
  lin F β (single F i)=β i:=by
 change ∑ j,((single F i j):ℂ)*β j=β i
 rw [sum_eq_single_of_mem i (mem_univ _)]
 ·simp [single]
 intro j _ h
 simp [single,Pi.single_eq_of_ne h]
lemma quW {i:ι} (F:qb) (hi:i ∉ short M Z) :
  Long M Z (single F i):=by
 apply (jq _).mpr
 intro j hj
 exact Pi.single_eq_of_ne (by rintro rfl; contradiction) _
lemma qcC (F:qb) (x:ι→𝓞 F.K) :
  Long M Z (cast F x) ↔ Long M Z x:=by
 simp only [Long,jq,cast]
 exact forall_congr' fun _=>forall_congr' fun _=>⟨fun h=>Subtype.ext h,fun h=>by rw [h];rfl⟩
lemma qrw {x:ι→ F.K} (hx:Long M Z x) {W:Submodule F.K (ι→ F.K)}
  (h : ∀ i,i ∉ short M Z→ single F i∈W):x∈W:=by
 rw [←(Pi.basisFun F.K ι).sum_repr x]
 refine Submodule.sum_mem _ fun i _ => ?_
 rw [Pi.basisFun_repr,Pi.basisFun_apply]
 by_cases hi:i∈short M Z
 ·rw [(jq x).mp hx i hi,zero_smul]
  exact W.zero_mem
 exact W.smul_mem _ (h _ hi)
def Ray (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ) (i:ι):=
 ∀ j,j ∉ short M Z →
  single F j∈space F β M a ⊔ Submodule.span F.K {single F i}
variable {o:ι}
lemma Ray.write (h:Ray F β M a Z o) {x:ι→ F.K} (hx:Long M Z x) :
  ∃ c:F.K,x - c • single F o∈space F β M a:=by
 obtain ⟨w,hw,z,hz,he⟩:=Submodule.mem_sup.mp (qrw hx h)
 obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hz
 exact ⟨c,by rwa [←he,add_sub_cancel_right]⟩
lemma Ray.ratio (h:Ray F β M a Z o) (hn:β o≠0) (i:ι) (hi:i ∉ short M Z) :
  β i/β o∈F.K:=by
 obtain ⟨c,hc⟩:=h.write (quW F hi)
 have he:=qbg F β M a hc
 rw [LinearMap.mem_ker,map_sub,map_smul,qjz,qjz,sub_eq_zero] at he
 change β i=(c:ℂ)*β o at he
 rw [he,mul_div_cancel_right₀ _ hn]
 exact c.property
lemma Ray.span (h:Ray F β M a Z o) {v x:ι→ F.K} (hv:Long M Z v)
  (hn:lin F β v≠0) (hx:Long M Z x) :
  ∃ t:F.K,x - t • v∈space F β M a:=by
 obtain ⟨c,hc⟩:=h.write hx
 obtain ⟨d,hd⟩:=h.write hv
 have hd':d≠0:=by
  intro he
  rw [he,zero_smul,sub_zero] at hd
  exact hn (qbg F β M a hd)
 refine ⟨c/d,?_⟩
 have ht:=(space F β M a).sub_mem hc ((space F β M a).smul_mem (c/d) hd)
 rwa [smul_sub,smul_smul,div_mul_cancel₀ _ hd',sub_sub_sub_cancel_right] at ht
namespace Pivot
variable (p₀:qx.Model F β M a Z) {x₀:ι→𝓞 F.K}
def stock (v:ι→𝓞 F.K):=
 insert v (p₀.liftInt '' rels F β M a)
lemma qvC (ha:0≤ a) (hZ:0≤ Z)
  (hv:x₀∈sized F M (qX (Fintype.card ι) a Z)) :
  ∀ v∈p₀.stock x₀,v∈sized F M (qX (Fintype.card ι) a Z):=by
 rintro _ (rfl|⟨w,hw,rfl⟩)
 ·exact hv
 exact p₀.qfM ha hZ hw.1
lemma qqX {x:ι→𝓞 F.K} (h:x∈rels F β M a) :
  Long M Z (p₀.liftInt x)∧value F β (p₀.liftInt x)=0:=by
 rw [←qcC F,value,p₀.qbJ]
 exact ⟨p₀.vanish (qeb h),qbg F β M a (p₀.maps (qeb h))⟩
lemma qtV (v:ι→𝓞 F.K) :
  qx.space F β M a≤(Submodule.span F.K (cast F '' p₀.stock v)).comap p₀.reduce:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 change p₀.reduce (cast F x)∈Submodule.span F.K (cast F '' p₀.stock v)
 rw [←p₀.qbJ]
 exact Submodule.subset_span (Set.mem_image_of_mem _ (Or.inr ⟨x,hx,rfl⟩))
lemma cover {o:ι} (h:Ray F β M a Z o) {v x:ι→𝓞 F.K} (hv:Long M Z v)
  (hn:value F β v≠0) (hx:Long M Z x) :
  cast F x∈Submodule.span F.K (cast F '' p₀.stock v):=by
 let W:=Submodule.span F.K (cast F '' p₀.stock v)
 have hv':=(qcC F _).mpr hv
 have hx':=(qcC F _).mpr hx
 obtain ⟨t,ht⟩:=h.span hv' hn hx'
 have hr:p₀.reduce (cast F x - t • cast F v)∈W:=p₀.qtV v ht
 rw [map_sub,map_smul,p₀.long hx',p₀.long hv'] at hr
 have h₀:cast F v∈W:=Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_insert ..))
 have he:=W.smul_mem p₀.factor⁻¹
  (W.add_mem hr (W.smul_mem t (W.smul_mem p₀.factor h₀)))
 rwa [sub_add_cancel,inv_smul_smul₀ p₀.nonzero] at he
lemma round {o:ι} (h:Ray F β M a Z o) {v x:ι→𝓞 F.K} (hv:Long M Z v)
  (hn:value F β v≠0) (hx:Long M Z x) (ha:0≤ a) (hZ:0≤ Z)
  (hs:v∈sized F M (qX (Fintype.card ι) a Z))
  (B₀:Frame F b) :
  ∃ y∈sized F M (rounding F (Fintype.card ι) b (qX (Fintype.card ι) a Z)),
   x-y∈Submodule.span (𝓞 F.K) (p₀.stock v):=
 qpL B₀ (p₀.qvC ha hZ hs) (p₀.cover h hv hn hx)
end Pivot
end qx
lemma qqq {J I:Ideal (𝓞 L₀)} (hI:I ≠ ⊥)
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
lemma qhc (F:qb) (β:ι→ℂ) (x y:ι→𝓞 F.K) :
  value F β (x+y)=value F β x+value F β y:=by
 simp [qbm,add_mul,sum_add_distrib]
lemma qeu (F:qb) (β:ι→ℂ) (x y:ι→𝓞 F.K) :
  value F β (x-y)=value F β x - value F β y:=by
 simp [qbm,sub_mul,sum_sub_distrib]
lemma qaj (F:qb) (β:ι→ℂ) (c:𝓞 F.K) (x:ι→𝓞 F.K) :
  value F β (c • x)=inc F c*value F β x:=by
 simp [qbm,mul_sum,mul_assoc]
lemma value_zero (F:qb) (β:ι→ℂ):value F β 0=0:=by simp [qbm]
def qui (β:ι→ℂ) (u:ℂ) (J:Ideal (𝓞 F.K)) :
  Submodule (𝓞 F.K) (ι→𝓞 F.K) where
 carrier:={x | ∃ z∈J,inc F z=u*value F β x}
 zero_mem':=⟨0,J.zero_mem,by rw [map_zero,value_zero,mul_zero]⟩
 add_mem':=by
  rintro x y ⟨z,hz,he⟩ ⟨w,hw,hf⟩
  exact ⟨z+w,J.add_mem hz hw,by rw [map_add,he,hf,qhc,mul_add]⟩
 smul_mem':=by
  rintro c x ⟨z,hz,he⟩
  exact ⟨c*z,J.mul_mem_left c hz,by rw [map_mul,he,qaj,mul_left_comm]⟩
namespace qx
def lattice (F:qb) (β:ι→ℂ) (M:ι→ℕ) (Z:ℝ) (u:ℂ) :
  Ideal (𝓞 F.K) where
 carrier:={z | ∃ x:ι→𝓞 F.K,Long M Z x∧inc F z=u*value F β x}
 zero_mem':=⟨0,map_zero _,by rw [map_zero,value_zero,mul_zero]⟩
 add_mem':=by
  rintro z w ⟨x,hx,he⟩ ⟨y,hy,hf⟩
  exact ⟨x+y,by unfold Long at *; rw [map_add,hx,hy,zero_add],
   by rw [map_add,he,hf,qhc,mul_add]⟩
 smul_mem':=by
  rintro c z ⟨x,hx,he⟩
  exact ⟨c • x,by unfold Long at *; rw [map_smul,hx,smul_zero],
   by rw [smul_eq_mul,map_mul,he,qaj,mul_left_comm]⟩
lemma qjq {v:ι→𝓞 F.K} (hv:Long M Z v) {x:𝓞 F.K}
  (he:inc F x=u*value F β v):x∈lattice F β M Z u:=⟨v,hv,he⟩
lemma qjr {x:𝓞 F.K} (h:x∈lattice F β M Z u) (hx:x≠0) :
  lattice F β M Z u ≠ ⊥:=by
 exact fun he=>hx (by rwa [he,Submodule.mem_bot] at h)
namespace Pivot
variable (p₀:qx.Model F β M a Z)
lemma qvD {v:ι→𝓞 F.K} {x:𝓞 F.K} (he:inc F x=u*value F β v) :
  Submodule.span (𝓞 F.K) (p₀.stock v)≤ qui β u (F:=F) (qi x):=by
 apply Submodule.span_le.mpr
 rintro _ (rfl|⟨y,hy,rfl⟩)
 ·exact ⟨x,Ideal.subset_span (by simp),he⟩
 exact ⟨0,Ideal.zero_mem _,by rw [map_zero,(p₀.qqX hy).2,mul_zero]⟩
include p₀ in
set_option maxHeartbeats 1800000 in
lemma index {o:ι} (h:Ray F β M a Z o) {v:ι→𝓞 F.K} (hv:Long M Z v)
  {x:𝓞 F.K} (he:inc F x=u*value F β v) (hn:x≠0) (ha:0≤ a) (hZ:0≤ Z)
  (hs:v∈sized F M (qX (Fintype.card ι) a Z)) (B₀:Frame F b) :
  Ideal.absNorm (qi x)≤ Ideal.absNorm (lattice F β M Z u) *
   (values F β M (rounding F (Fintype.card ι) b (qX (Fintype.card ι) a Z))).card:=by
 let f:=Function.invFun (inc F)
 have hz:value F β v≠0:=by
  intro h
  rw [h,mul_zero,←map_zero (inc F)] at he
  exact hn (qdE F he)
 refine qqq (qjr (qjq hv he) hn) _ (fun y=>f (u*y)) ?_
 rintro z ⟨s,ht,hu⟩
 obtain ⟨y,hy,hk⟩:=p₀.round h hv hz ht ha hZ hs B₀
 obtain ⟨w,hw,he'⟩:=p₀.qvD he hk
 refine ⟨value F β y,mem_image_of_mem _ hy,?_⟩
 rw [qeu,mul_sub,←hu] at he'
 have h₁:u*value F β y=inc F (z-w):=by rw [map_sub,he',sub_sub_cancel]
 rw [h₁,show f (inc F (z-w))=z-w from Function.leftInverse_invFun (qdE F) _,sub_sub_cancel]
 exact hw
end Pivot
structure Steps (F:qb) (β:ι→ℂ) (M:ι→ℕ) (Z:ℝ) where
 u:ℂ
 nz:u≠0
 coeff:ι→𝓞 F.K
 value : ∀ i,i ∉ short M Z→ inc F (coeff i)=u*β i
 zero : ∀ i,i∈short M Z→ coeff i=0
lemma Ray.steps {o:ι} (h:Ray F β M a Z o) (hn:β o≠0) :
  Nonempty (Steps F β M Z):=by
 let c:=fun i=>if i∈short M Z then (0:F.K) else pick F (β i/β o)
 obtain ⟨b,hb⟩:=IsLocalization.exist_integer_multiples_of_finite (𝓞 F.K)⁰ c
 choose y hy using hb
 have hb':b.val≠0:=mem_nonZeroDivisors_iff_ne_zero.mp b.property
 have ht:inc F b.val≠0:=fun h=>hb' (qdE F (h.trans (map_zero _).symm))
 have he (i):inc F (y i)=inc F b.val*(c i:ℂ):=by
  have hx:=hy i
  rw [Algebra.smul_def] at hx
  exact congrArg F.K.subtype hx
 refine ⟨inc F b.val/β o,div_ne_zero ht hn,y,?_,?_⟩
 ·intro i hi
  rw [he,show c i=_ from if_neg hi,qD (h.ratio hn i hi)]
  ring
 ·intro i hi
  apply qdE F
  simp [he,c,hi]
namespace Steps
variable (s₀:Steps F β M Z)
def eval (x:ι→𝓞 F.K):=∑ i,x i*s₀.coeff i
lemma qfp {x:ι→𝓞 F.K} (h:Long M Z x):inc F (s₀.eval x)=s₀.u*qe.value F β x:=by
 rw [qbm,eval,map_sum,mul_sum]
 apply sum_congr rfl
 intro i _
 by_cases hi:i∈short M Z
 ·simp [(jq x).mp h i hi]
 rw [map_mul,s₀.value i hi,mul_left_comm]
lemma qiv {x:ι→𝓞 F.K} (h:Long M Z x):s₀.eval x∈lattice F β M Z s₀.u:=
 qjq h (s₀.qfp h)
end Steps
lemma qve {s:Finset (ι→ Fin n)} (i:ι)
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
set_option maxHeartbeats 1800000 in
lemma qmt (bad:κ→(ι→ Fin n)→ Prop) (hn:Fintype.card κ < n)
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
  exact qve i (fun x hx y hy=>hi x (mem_filter.mp hx).2 y (mem_filter.mp hy).2)
 rw [sum_const,card_univ,smul_eq_mul,mul_comm] at ht
 exact (Nat.mul_lt_mul_of_pos_left hn Fintype.card_pos).not_ge (hq.trans ht)
def digitSum (c:ι→κ→ℂ) (f:ι→ Fin n) (j:κ):=
 ∑ i,(↑(f i).val:ℂ)*c i j
lemma qoF {i:ι} (c:ι→κ→ℂ) {f g:ι→ Fin n}
  (h : ∀ j,j≠i→ f j=g j) (hh:f i≠g i) (j:κ) :
  ‖c i j‖ ≤ ‖digitSum c f j - digitSum c g j‖:=by
 rw [digitSum,digitSum,←sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
 ·rw [←sub_mul,norm_mul,←Int.cast_natCast (f i).val,←Int.cast_natCast (g i).val,←Int.cast_sub,Complex.norm_intCast]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  have hn:(↑(f i).val:ℤ) - (g i).val≠0:=sub_ne_zero.mpr
   fun he=>hh (Fin.ext (Int.natCast_inj.mp he))
  exact_mod_cast Int.natAbs_pos.mpr hn
 intro l _ hl
 rw [h _ hl,sub_self]
lemma qvF (c:ι→κ→ℂ) (hn:Fintype.card ι*Fintype.card κ < n) :
  ∃ f:ι→ Fin n, ∀ i j, ‖c i j‖ ≤ 2*‖digitSum c f j‖:=by
 let bad:=fun t:ι × κ=>fun f:ι→ Fin n=>2*‖digitSum c f t.2‖ < ‖c t.1 t.2‖
 have h (t) : ∃ i:ι, ∀ x,bad t x → ∀ y,bad t y →
   (∀ j,j≠i→ x j=y j)→ x=y:=by
  refine ⟨t.1,?_⟩
  intro x hx y hy he
  ext l
  by_cases hl:l=t.1
  ·subst l
   suffices hh:x t.1=y t.1 by rw [hh]
   by_contra hn'
   have ht:=(qoF c he hn' t.2).trans (norm_sub_le _ _)
   unfold bad at hx hy
   linarith
  ·rw [he _ hl]
 obtain ⟨f,hf⟩:=qmt bad (by rwa [Fintype.card_prod]) h
 exact ⟨f,fun i j=>le_of_not_gt (hf (i,j))⟩
namespace Steps
variable (s₀:Steps F β M Z) {o:ι}
def qby (F:qb) (M:ι→ℕ) (Z:ℝ) (f:ι→ Fin n) (i:ι):𝓞 F.K:=
 if i∈short M Z then 0 else (f i).val*(M i:𝓞 F.K)
lemma qmX (f:ι→ Fin n):Long M Z (qby F M Z f):=
 (jq _).mpr fun _ h=>if_pos h
lemma qmY (f:ι→ Fin n) (ht:(n:ℝ)≤ exp a) :
  qby F M Z f∈sized F M a:=by
 apply jh.mpr
 intro i σ
 unfold qby
 split
 ·rw [map_zero,norm_zero];positivity
 rw [map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
 exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (f i).isLt.le).trans ht) (Nat.cast_nonneg _)
def samples (i:ι) (σ:F.K →+* ℂ):ℂ:=M i*emb σ (s₀.coeff i)
lemma qmW (f:ι→ Fin n) (σ:F.K →+* ℂ) :
  emb σ (s₀.eval (qby F M Z f))=digitSum s₀.samples f σ:=by
 rw [eval,map_sum,digitSum]
 apply sum_congr rfl
 intro i _
 rw [samples,map_mul,qby]
 split
 ·next hi=>simp [s₀.zero i hi]
 ·rw [map_mul,map_natCast,map_natCast,mul_assoc]
def Fits (x:𝓞 F.K):=∀ i σ,(M i:ℝ) * ‖emb σ (s₀.coeff i)‖ ≤ 2 * ‖emb σ x‖
lemma Fits.nz {s₀:Steps F β M Z} {x:𝓞 F.K} (h:s₀.Fits x)
  (ho:o ∉ short M Z) (hp:0 < M o) (hn:β o≠0):x≠0:=by
 have ht:=h o F.K.subtype
 change M o * ‖inc F (s₀.coeff o)‖ ≤ 2 * ‖inc F x‖ at ht
 intro he
 rw [s₀.value o ho,he,map_zero,norm_zero,mul_zero] at ht
 exact (mul_pos (by positivity) (norm_pos_iff.mpr (mul_ne_zero s₀.nz hn))).not_ge ht
lemma qnm (ht:((Fintype.card ι:ℝ)*F.degree+1)≤ exp a) :
  ∃ v∈sized F M a,Long M Z v∧s₀.Fits (s₀.eval v):=by
 let n:=Fintype.card ι*F.degree+1
 obtain ⟨f,hf⟩:=qvF s₀.samples (n:=n) (by
  rw [Embeddings.card]; exact Nat.lt_succ_self _)
 refine ⟨qby F M Z f,qmY f (by unfold n; push_cast;exact ht),qmX _,?_⟩
 intro i σ
 simpa only [qmW,samples,norm_mul,Complex.norm_natCast] using hf i σ
lemma bound {x:𝓞 F.K} (hx:s₀.Fits x)
  {y:ι→𝓞 F.K} (hy:y∈sized F M a) (σ:F.K →+* ℂ) :
  ‖emb σ (s₀.eval y)‖ ≤ exp (2*(Fintype.card ι:ℝ)+a) * ‖emb σ x‖:=by
 rw [eval,map_sum]
 calc
  _ ≤ ∑ _:ι,exp a*(2 * ‖emb σ x‖):=by
   refine (norm_sum_le _ _).trans (sum_le_sum ?_)
   intro i _
   rw [map_mul,norm_mul]
   exact (mul_le_mul_of_nonneg_right (jh.mp hy i σ) (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hx i σ) (exp_pos _).le)
  _=2*(Fintype.card ι:ℝ)*exp a * ‖emb σ x‖:=by
   rw [sum_const,card_univ,nsmul_eq_mul]
   ring
  _≤_:=by
   rw [exp_add]
   gcongr
   exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
def radius (x:𝓞 F.K) (a:ℝ) (σ:F.K →+* ℂ):=exp a * ‖emb σ x‖
lemma qtE {x:𝓞 F.K} (hx:x≠0) (a:ℝ) (σ:F.K →+* ℂ) :
  0 < radius x a σ:=by
 have hn:emb σ x≠0:=by
  intro he
  have h:=σ.injective (show σ (x:F.K)=σ 0 by rw [map_zero]; exact he)
  exact hx (Subtype.ext h)
 exact mul_pos (exp_pos _) (norm_pos_iff.mpr hn)
lemma qtD (x:𝓞 F.K) (a:ℝ)
  (h : ∀ z,τ z=conj (σ z)):radius x a σ=radius x a τ:=by
 simp [radius,emb,h]
lemma qtF (x:𝓞 F.K) (a:ℝ) :
  ∏ σ,radius x a σ=exp (F.degree*a)*(Ideal.absNorm (qi x):ℝ):=by
 simp only [radius,prod_mul_distrib,prod_const,card_univ,Embeddings.card, ←exp_nat_mul,
  qb.degree,qaw]
end Steps
end qx
def vQ (F:qb) (I:Ideal (𝓞 F.K)) (T:ℝ)
  (R₀:(F.K →+* ℂ)→ℝ) (v:ℂ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp T ∧ ∃ x∈I,
  inc F x=m*v ∧ ∀ σ, ‖emb σ x‖ ≤ R₀ σ
variable {I₀:Ideal (𝓞 F.K)} {R₀:(F.K →+* ℂ)→ℝ}
lemma vQ.mem (h:vQ F I₀ T R₀ v):v∈F.K:=by
 obtain ⟨m,hm,_,x,_,hx,_⟩:=h
 have hn:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 rw [show v=inc F x/m by rw [hx]; exact (mul_div_cancel_left₀ v hn).symm]
 exact F.K.div_mem (show inc F x∈F.K from (x:F.K).property) (natCast_mem F.K m)
lemma vQ.bound (h:vQ F I₀ T R₀ v) (hv:v∈F.K) (σ:F.K →+* ℂ) :
  ‖σ ⟨v,hv⟩‖ ≤ R₀ σ:=by
 obtain ⟨m,hm,_,x,_,hx,hb⟩:=h
 have he:(x:F.K)=m*(⟨v,hv⟩:F.K):=by
  apply Subtype.ext
  simp; exact hx
 have h1:(1:ℝ)≤ m:=by exact_mod_cast hm
 specialize hb σ
 change ‖σ (x:F.K)‖ ≤ _ at hb
 rw [he,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hb
 exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans hb
lemma vQ.clear (h:vQ F I₀ T R₀ v) (hv:v∈F.K) :
  ∃ m:ℕ,1≤ m∧(m:ℝ)≤ exp T ∧
   m*(⟨v,hv⟩:F.K)∈(I₀:FractionalIdeal (𝓞 F.K)⁰ F.K):=by
 obtain ⟨m,hm,hu,x,hi,hx,_⟩:=h
 refine ⟨m,hm,hu,(FractionalIdeal.mem_coeIdeal _).mpr ⟨x,hi,?_⟩⟩
 apply Subtype.ext
 simp; exact hx
lemma qqB (hn:I₀ ≠ ⊥) (hp : ∀ σ,0 < R₀ σ)
  (hr : ∀ σ τ,(∀ z,τ z=conj (σ z))→ R₀ σ=R₀ τ)
  (hd:log |(NumberField.discr F.K:ℝ)| ≤ T)
  (hv : ∏ σ,R₀ σ≤(P.card:ℝ)*exp T*Ideal.absNorm I₀)
  (hu:u≠0) (h : ∀ z∈P,vQ F I₀ T R₀ (u*(z-t))) :
  Nonempty (qak P F T):=by
 have hx : ∀ z∈P,vQ F I₀ T R₀ (u*z + -(u*t)):=by
  intro z hz; rw [←sub_eq_add_neg, ←mul_sub]; exact h z hz
 refine ⟨⟨⟨u, -(u*t),hu,fun z hz=>(hx z hz).mem⟩,I₀,FractionalIdeal.coeIdeal_ne_zero.mpr hn,
  R₀,hp,hr,hd, ?_,fun z hz=>(hx z hz).bound _,fun z hz=>(hx z hz).clear _⟩⟩
 rw [FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast]
 exact hv
namespace qx
namespace Pivot
variable (p₀:qx.Model F β M a Z) {x₀:ι→𝓞 F.K}
def Good (x:ℂ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a ∧
  ∃ y∈sized F M a,value F β y=m*x∧p₀.project (cast F y)=0
lemma qlC (hy:p₀.project (cast F x₀)=0) :
  Long M Z (p₀.liftInt x₀):=by
 rw [←qcC F,qbJ]
 exact hy
lemma qwS (y:ι→𝓞 F.K) :
  value F β (p₀.liftInt y)=(p₀.factor:ℂ)*value F β y:=by
 unfold value
 rw [qbJ,move]
 rfl
def amp (s₀:Steps F β M Z):=s₀.u*(p₀.factor:ℂ)
lemma qmo (s₀:Steps F β M Z):p₀.amp s₀≠0:=
 mul_ne_zero s₀.nz (fun h=>p₀.nonzero (Subtype.ext h))
lemma qpU (s₀:Steps F β M Z)
  {δ₀:𝓞 F.K} (hf:s₀.Fits δ₀) (ha:0≤ a) (hZ:0≤ Z)
  (hT:a≤ T) (h:p₀.Good x) :
  vQ F (lattice F β M Z s₀.u) T
   (Steps.radius δ₀ (2*(Fintype.card ι:ℝ)+qX (Fintype.card ι) a Z))
   (p₀.amp s₀*x):=by
 obtain ⟨m,hm,hu,y,hy,hv,hp⟩:=h
 have hl:=p₀.qlC hp
 refine ⟨m,hm,hu.trans (exp_le_exp.mpr hT),_,s₀.qiv hl,?_,
  s₀.bound hf (p₀.qfM ha hZ hy)⟩
 rw [s₀.qfp hl,qwS,hv,amp]
 ring
end Pivot
def rayInput (F:qb) (r:ℕ) (H a Z:ℝ):=
 rounding F r (F.degree*H) (qX r a Z)
def rayPrice (F:qb) (r k:ℕ) (H b a Z:ℝ):=
 F.degree*(2*r+qX r a Z)+qhg F r k H b (rayInput F r H a Z)
set_option maxHeartbeats 1800000 in
lemma qtP {o:ι} (p:Chart P ι) (p₀:qx.Model F p.β p.M a Z)
  (s₀:Steps F p.β p.M Z) (h:Ray F p.β p.M a Z o) (ho:o ∉ short p.M Z)
  (hs:vx P U F H b) (hp:qg.Small P k)
  (hH:0≤ H) (hb:0≤ b) (ha:0≤ a) (hZ:0≤ Z)
  (ht:(Fintype.card ι:ℝ)*F.degree+1≤ exp (qX (Fintype.card ι) a Z)) :
  ∃ x:𝓞 F.K,s₀.Fits x∧x≠0∧lattice F p.β p.M Z s₀.u ≠ ⊥ ∧
   ∏ σ,Steps.radius x (2*(Fintype.card ι:ℝ)+qX (Fintype.card ι) a Z) σ ≤
    exp (rayPrice F (Fintype.card ι) k H b a Z)*P.card *
     Ideal.absNorm (lattice F p.β p.M Z s₀.u):=by
 obtain ⟨x,hx,hl,hf⟩:=s₀.qnm ht
 have hn:=hf.nz ho (p.proper.positive o) (p.proper.nonzero o)
 refine ⟨_,hf,hn,qjr (s₀.qiv hl) hn,?_⟩
 obtain ⟨B₀,_⟩:=hs.generates.frame hs.unit hs.height
 have hi:=p₀.index h hl (s₀.qfp hl) hn ha hZ hx B₀
 have hi':(Ideal.absNorm (qi (s₀.eval x)):ℝ) ≤
   (Ideal.absNorm (lattice F p.β p.M Z s₀.u):ℝ) *
    (values F p.β p.M (rayInput F (Fintype.card ι) H a Z)).card:=by
  unfold rayInput; exact_mod_cast hi
 have hn':0≤ rayInput F (Fintype.card ι) H a Z:=by
  unfold rayInput rounding qX jN
  positivity
 rw [Steps.qtF,rayPrice,exp_add]
 refine (mul_le_mul_of_nonneg_left (hi'.trans
  (mul_le_mul_of_nonneg_left (hs.qhd p hp hH hb hn') (by positivity))) (exp_pos _).le).trans ?_
 exact le_of_eq (by ring)
lemma qtO {o:ι} (p:Chart P ι) (p₀:qx.Model F p.β p.M a Z)
  (h:Ray F p.β p.M a Z o) (ho:o ∉ short p.M Z)
  (hs:vx P U F H b) (hp:qg.Small P k)
  (hH:0≤ H) (hb:0≤ b) (ha:0≤ a) (hZ:0≤ Z)
  (ht:(Fintype.card ι:ℝ)*F.degree+1≤ exp (qX (Fintype.card ι) a Z))
  (hd:jD F (F.degree*H)≤ T) (hT:a≤ T)
  (hq:exp (rayPrice F (Fintype.card ι) k H b a Z)*P.card≤ Q.card*exp T)
  (hg : ∀ z∈Q,p₀.Good (z-t)) :
  Nonempty (qak Q F T):=by
 obtain ⟨s₀⟩:=h.steps (p.proper.nonzero o)
 obtain ⟨x,hf,hx,hn,hv⟩:=qtP p p₀ s₀ h ho hs hp hH hb ha hZ ht
 exact qqB hn (Steps.qtE hx _) (fun _ _=>Steps.qtD x _)
  (hs.discr.trans hd) (hv.trans (mul_le_mul_of_nonneg_right hq (by positivity)))
  (p₀.qmo s₀) (fun z hz=>p₀.qpU s₀ hf ha hZ hT (hg z hz))
def integer (F:qb) (x:ι→ℤ):ι→𝓞 F.K:=fun i=>x i
def ints (F:qb) (x:ι→ℤ):ι→ F.K:=fun i=>x i
lemma qci (F:qb) (x:ι→ℤ):cast F (integer F x)=ints F x:=by
 ext i
 simp [cast,integer,ints]
lemma qbI (F:qb) (β:ι→ℂ) (x:ι→ℤ) :
  value F β (integer F x)=form β x:=by
 simp [qbm,form,integer]
lemma qbH {x:ι→ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i) (ht:H≤ exp a) :
  integer F x∈sized F M a:=by
 apply jh.mpr
 intro i σ
 simpa [integer] using (h i).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
lemma qE (F:qb) (x y:ι→𝓞 F.K):cast F (x+y)=cast F x+cast F y:=by
 ext i; simp [cast]
lemma jK (F:qb) (x y:ι→𝓞 F.K):cast F (x-y)=cast F x - cast F y:=by
 ext i; simp [cast]
lemma qp (F:qb) (c:𝓞 F.K) (x:ι→𝓞 F.K) :
  cast F (c • x)=(c:F.K) • cast F x:=by
 ext i; simp [cast]
lemma qeO (F:qb) (m:ℕ) (x:ι→𝓞 F.K) :
  cast F ((m:𝓞 F.K) • x)=(m:F.K) • cast F x:=by
 rw [qp]; simp
lemma qbU {x:ι→𝓞 F.K} (h:x∈sized F M a) (he:a≤ b):x∈sized F M b:=
 jh.mpr fun i σ=>(jh.mp h i σ).trans
  (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (Nat.cast_nonneg _))
lemma qgI {x:ι→𝓞 F.K} {c:𝓞 F.K}
  (hc:c∈qh.box F.K (exp a)) (h:x∈sized F M b) :
  c • x∈sized F M (a+b):=by
 apply jh.mpr
 intro i σ
 rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul,exp_add,mul_assoc]
 exact mul_le_mul (qy.mp hc σ) (jh.mp h i σ) (norm_nonneg _) (exp_pos _).le
lemma qcU {x:ι→𝓞 F.K}
  (hm:(m:ℝ)≤ exp a) (h:x∈sized F M b) :
  (m:𝓞 F.K) • x∈sized F M (a+b):=
 qgI (qy.mpr fun σ=>by simpa using hm) h
lemma qgX (a:ℝ):exp a+exp a≤ exp (a+1):=by
 rw [exp_add, ←mul_two]
 exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
lemma qvb {x y:ι→𝓞 F.K} (hx:x∈sized F M a) (hy:y∈sized F M a) :
  x+y∈sized F M (a+1):=by
 apply jh.mpr
 intro i σ
 rw [Pi.add_apply,map_add]
 refine (norm_add_le _ _).trans ((add_le_add (jh.mp hx i σ) (jh.mp hy i σ)).trans ?_)
 rw [←add_mul]; exact mul_le_mul_of_nonneg_right (qgX _) (Nat.cast_nonneg _)
lemma qgJ {x y:ι→𝓞 F.K} (hx:x∈sized F M a) (hy:y∈sized F M a) :
  x-y∈sized F M (a+1):=by
 apply jh.mpr
 intro i σ
 rw [Pi.sub_apply,map_sub]
 refine (norm_sub_le _ _).trans ((add_le_add (jh.mp hx i σ) (jh.mp hy i σ)).trans ?_)
 rw [←add_mul]; exact mul_le_mul_of_nonneg_right (qgX _) (Nat.cast_nonneg _)
def je (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ) (s:ℂ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a ∧ ∃ x∈sized F M a,value F β x=m*s
lemma qrf (hu:qm F u a) (hv:qm F v b) :
  qm F (u-v) (a+b+1):=by
 obtain ⟨m,hm,hM,hu⟩:=hu
 obtain ⟨n,hn,hN,hv⟩:=hv
 have he:(m*n:ℝ)≤ exp (a+b):=by rw [exp_add]; gcongr
 refine ⟨m*n,mul_pos hm hn,?_,?_⟩
 ·rw [Nat.cast_mul]
  exact he.trans (exp_le_exp.mpr (by linarith))
 ·rw [Nat.cast_mul,show (m:ℂ)*n*(u-v)=n*(m*u)-m*(n*v) by ring]
  refine ((qhh hu n).sub (qhh hv m)).mono (le_trans ?_ (qgX _))
  rw [exp_add,mul_comm (n:ℝ)]
  gcongr
lemma qjx (h:qm F u a) :
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a ∧
   ∃ c∈qh.box F.K (exp a),inc F c=m*u:=by
 obtain ⟨m,hm,hM,hu⟩:=h
 exact ⟨m,hm,hM,(qaH ..).mp hu⟩
lemma je.mono (h:je F β M a v) (he:a≤ b):je F β M b v:=by
 obtain ⟨m,hm,hM,x,hx,h⟩:=h
 exact ⟨m,hm,hM.trans (exp_le_exp.mpr he),_,qbU hx he,h⟩
lemma je.mul (hu:qm F u a) (h:je F β M b v) :
  je F β M (a+b) (u*v):=by
 obtain ⟨m,hm,hM,c,hc,he⟩:=qjx hu
 obtain ⟨n,hn,hN,x,hx,h⟩:=h
 refine ⟨m*n,mul_pos hm hn,by rw [Nat.cast_mul,exp_add]; gcongr,_,qgI hc hx,?_⟩
 rw [qaj,he,h,Nat.cast_mul]; ring
lemma je.sub (h:je F β M a u) (h':je F β M b v) :
  je F β M (a+b+1) (u-v):=by
 obtain ⟨m,hm,hM,x,hx,h⟩:=h
 obtain ⟨n,hn,hN,y,hy,h'⟩:=h'
 have he:(m*n:ℝ)≤ exp (a+b):=by rw [exp_add]; gcongr
 have hx':=qcU hN hx
 rw [add_comm] at hx'
 refine ⟨m*n,mul_pos hm hn,?_,_,qgJ hx' (qcU hM hy),?_⟩
 ·rw [Nat.cast_mul]
  exact he.trans (exp_le_exp.mpr (by linarith))
 rw [qeu,qaj,qaj,h,h',map_natCast,map_natCast,Nat.cast_mul]
 ring
lemma qix {x:ι→ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i)
  (ht:H≤ exp a) (ha:0≤ a):je F β M a (form β x):=by
 refine ⟨1,one_pos,by simpa using one_le_exp ha,_,qbH h ht,?_⟩
 rw [qbI,Nat.cast_one,one_mul]
def Rep (β:ι→ℂ) (M:ι→ℕ) (s v:ℂ):=
 ∃ x:ι→ℤ,(∀ i, |(x i:ℝ)| ≤ 4*M i)∧v=s+form β x
def qce (F:qb) (β:ι→ℂ) (M:ι→ℕ) (H:ℝ) (s t u:ℂ):=
 qm F u H ∧ ∃ v,Rep β M s v∧Rep β M t (u*v)
def Twin (F:qb) (β:ι→ℂ) (M:ι→ℕ) (H:ℝ) (s t:ℂ):=
 ∃ u w,u≠w∧qce F β M H s t u∧qce F β M H s t w
lemma qce.offset (h:qce F β M H z t u) :
  je F β M (H+9) (u*z-t):=by
 obtain ⟨hu,v,⟨x,hx,hv⟩,y,hy,he⟩:=h
 have h4:(4:ℝ)≤ exp 4:=by linarith [add_one_le_exp 4]
 have ex:je F β M 4 (form β x):=qix hx h4 (by norm_num)
 have ey:je F β M 4 (form β y):=qix hy h4 (by norm_num)
 have hn:=ey.sub (ex.mul hu)
 rw [show u*z-t=form β y-u*form β x by rw [hv,mul_add] at he; linear_combination he]
 exact hn.mono (by linarith)
def qdF (F:qb) (H:ℝ):=
 (F.degree+1)*(H+H+1)+(H+9+(H+9)+1)
def jP (F:qb) (H:ℝ):=
 H+qdF F H+(H+9)+1
lemma Twin.solve (h:Twin F β M H z t) :
  je F β M (jP F H) z∧je F β M (jP F H) t:=by
 obtain ⟨u,w,hn,hu,hw⟩:=h
 have he:je F β M (qdF F H) z:=by
  have he:=(hu.offset.sub hw.offset).mul
   (qjy (qrf hu.1 hw.1) (sub_ne_zero.mpr hn))
  rw [show u*z-t-(w*z-t)=(u-w)*z by ring,inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)] at he
  exact he
 have hp:=qdG hu.1
 refine ⟨he.mono (by unfold jP; linarith),?_⟩
 have ht:=(he.mul hu.1).sub hu.offset
 rwa [sub_sub_cancel] at ht
structure Shift (F:qb) (β:ι→ℂ) (M:ι→ℕ) (h:ℝ) (z:ℂ) where
 m:ℕ
 pos:0 < m
 small:(m:ℝ)≤ exp h
 vec:ι→𝓞 F.K
 size:vec∈sized F M h
 eqn:value F β vec=m*z
def je.shift (h₀:je F β M h z):Shift F β M h z:=Classical.choice (by
 obtain ⟨m,hm,hM,x,hx,he⟩:=h₀
 exact ⟨⟨m,hm,hM,x,hx,he⟩⟩)
namespace Shift
variable (q:Shift F β M h z) {x₀:ι→ℤ}
def plus (x:ι→ℤ):=q.vec+(q.m:𝓞 F.K) • integer F x
lemma qlN (x:ι→ℤ):value F β (q.plus x)=q.m*(z+form β x):=by
 rw [plus,qhc,qaj,q.eqn,map_natCast,qbI,mul_add]
lemma qlh (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i):q.plus x₀∈sized F M (h+5):=by
 have hx':integer F x₀∈sized F M 4:=
  qbH hx (by linarith [add_one_le_exp 4])
 rw [show h+5=h+4+1 by ring]
 exact qvb (qbU q.size (by linarith)) (qcU q.small hx')
lemma qnd (x:ι→ℤ) :
  cast F (q.plus x)=cast F q.vec+(q.m:F.K) • ints F x:=by
 rw [plus,qE,qeO,qci]
lemma nz:(q.m:F.K)≠0:=Nat.cast_ne_zero.mpr q.pos.ne'
def center (p₀:Model F β M a Z):=
 (q.m:F.K)⁻¹ • p₀.project (cast F q.vec)
lemma qkH (p₀:Model F β M a Z) (x:ι→ℤ) :
  p₀.project (cast F (q.plus x)) =
   (q.m:F.K) • (q.center p₀+p₀.project (ints F x)):=by
 rw [qnd,map_add,map_smul,smul_add,center,smul_inv_smul₀ q.nz]
lemma good (p₀:Model F β M a Z) (ha:h+5≤ a)
  (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i)
  (he:q.center p₀+p₀.project (ints F x₀)=0):p₀.Good (z+form β x₀):=by
 refine ⟨q.m,q.pos,q.small.trans (exp_le_exp.mpr (by linarith)),_,
  qbU (q.qlh hx) ha,q.qlN _,?_⟩
 rw [q.qkH,he,smul_zero]
end Shift
lemma qjv {x y:ι→𝓞 F.K}
  (hu:qm F u H) (hx:x∈sized F M b) (hy:y∈sized F M b)
  (ha:H+b+1≤ a) (he:value F β y=u*value F β x) :
  cast F y - pick F u • cast F x∈space F β M a:=by
 obtain ⟨m,hm,hM,c,hc,ec⟩:=qjx hu
 have hh:(m:𝓞 F.K) • y - c • x∈rels F β M a:=by
  refine ⟨qbU (qgJ (qcU hM hy) (qgI hc hx)) ha,?_⟩
  rw [qeu,qaj,qaj,map_natCast,ec,he,mul_assoc,sub_self]
 have hn:=qeb hh
 have hc':(c:F.K)=(m:F.K)*pick F u:=by
  apply Subtype.ext
  rw [Subfield.coe_mul,qD hu.mem]
  simpa using (show ((c:F.K):ℂ)=m*u from ec)
 rw [jK,qeO,qp,hc',mul_smul, ←smul_sub] at hn
 exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hm.ne':(m:F.K)≠0)).mp hn
namespace Pivot
variable (p₀:qx.Model F β M a Z) {x₀ y₀:ι→𝓞 F.K}
lemma qpe (hx:x₀∈sized F M b) (hy:y₀∈sized F M b)
  (ha:b+1≤ a) (he:value F β y₀=value F β x₀) :
  p₀.project (cast F y₀)=p₀.project (cast F x₀):=by
 have hh:y₀ - x₀∈rels F β M a:=
  ⟨qbU (qgJ hy hx) ha,by rw [qeu,he,sub_self]⟩
 have hn:=LinearMap.mem_ker.mp (p₀.vanish (qeb hh))
 rwa [jK,map_sub,sub_eq_zero] at hn
lemma qtA (hu:qm F u H) (hx:x₀∈sized F M b) (hy:y₀∈sized F M b)
  (ha:H+b+1≤ a) (he:value F β y₀=u*value F β x₀) :
  p₀.project (cast F y₀)=pick F u • p₀.project (cast F x₀):=by
 have hn:=LinearMap.mem_ker.mp (p₀.vanish (qjv hu hx hy ha he))
 rwa [map_sub,map_smul,sub_eq_zero] at hn
end Pivot
namespace Shift
variable (q:Shift F β M h z) (q':Shift F β M h t) (p₀:Model F β M a Z) {x₀ y₀:ι→ℤ}
def point (x:ι→ℤ):=q.center p₀+p₀.project (ints F x)
def both (x:ι→ℤ):=(q'.m:𝓞 F.K) • q.plus x
lemma qeK (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) :
  q.both q' x₀∈sized F M (h+(h+5)):=qcU q'.small (q.qlh hx)
lemma qdm (x:ι→ℤ) :
  p₀.project (cast F (q.both q' x))=(q'.m*q.m:F.K) • q.point p₀ x:=by
 rw [both,qeO,map_smul,q.qkH,mul_smul]
 rfl
lemma qhx (x:ι→ℤ) :
  value F β (q.both q' x)=(q'.m*q.m:ℂ)*(z+form β x):=by
 rw [both,qaj,map_natCast,q.qlN,mul_assoc]
lemma qpg (hu:qm F u H) (ha:H+(h+(h+5))+1≤ a)
  (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) (hy : ∀ i, |(y₀ i:ℝ)| ≤ 4*M i)
  (he:u*(z+form β x₀)=t+form β y₀) :
  q'.point p₀ y₀=pick F u • q.point p₀ x₀:=by
 have hv:value F β (q'.both q y₀)=u*value F β (q.both q' x₀):=by
  rw [qhx,qhx, ←he]; ring
 have hp:=p₀.qtA hu (q.qeK q' hx) (q'.qeK q hy) ha hv
 rw [qdm,qdm,mul_comm (q.m:F.K),smul_comm (pick F u)] at hp
 exact (smul_right_inj (mul_ne_zero q'.nz q.nz)).mp hp
end Shift
def qbS (F:qb) (r:ℕ) (a Z:ℝ):=
 F.degree*(qX r a Z+Z)
def jT (F:qb) (n:ℕ) (u:ℂ):=
 ∃ x:𝓞 F.K,(x:F.K)=n*pick F u
namespace Pivot
variable (p₀:qx.Model F β M a Z) {x₀:ι→𝓞 F.K}
def coord (x:ι→𝓞 F.K):=mask (𝓞 F.K) (short M Z) (p₀.liftInt x)
lemma qeW (x:ι→𝓞 F.K) (i:ι) :
  (p₀.coord x i:F.K)=p₀.project (cast F x) i:=by
 change cast F (p₀.coord x) i=_
 rw [coord,qhM,qbJ]
 rfl
lemma qnX (ha:0≤ a) (hZ:0≤ Z)
  (hx:x₀∈sized F M a) (i:ι) :
  p₀.coord x₀ i∈qh.box F.K (exp (qX (Fintype.card ι) a Z+Z)):=
 qy.mpr fun σ=>qgE (p₀.qfM ha hZ hx) σ i
set_option maxHeartbeats 1800000 in
lemma qnr (ha:0≤ a) (hZ:0≤ Z) (hx:x₀∈sized F M a)
  {v₀:ι→ F.K} (hv:p₀.project (cast F x₀)=v₀) (hn:v₀≠0) :
  ∃ n:ℕ,0 < n∧(n:ℝ)≤ exp (qbS F (Fintype.card ι) a Z) ∧
   ∀ (u:ℂ) (y:ι→𝓞 F.K),p₀.project (cast F y)=pick F u • v₀→ jT F n u:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hn
 have hne:p₀.coord x₀ i≠0:=by
  intro h
  apply hi
  rw [←hv, ←qeW,h]
  rfl
 have hh:=p₀.qnX ha hZ hx i
 have h1:1≤ exp (qX (Fintype.card ι) a Z+Z):=by
  apply one_le_exp
  unfold qX jN; positivity
 obtain ⟨c,_,hc⟩:=cofactor hh h1 hne
 refine ⟨_,qbN hne,?_,?_⟩
 ·rw [qbS,exp_nat_mul]
  exact qcP hh
 intro u y hy
 refine ⟨p₀.coord y i*c,?_⟩
 have he:(p₀.coord y i:F.K)=pick F u*(p₀.coord x₀ i:F.K):=by
  rw [qeW,hy,qeW,hv]
  rfl
 have hc':=congrArg (fun x:𝓞 F.K=>(x:F.K)) hc
 simp at hc' he ⊢
 have he':algebraMap (𝓞 F.K) F.K (p₀.coord y i) =
   pick F u*algebraMap (𝓞 F.K) F.K (p₀.coord x₀ i):=he
 rw [he',mul_assoc,hc',mul_comm]
end Pivot
namespace Shift
variable (q:Shift F β M h z) (q':Shift F β M h t) (p₀:Model F β M a Z) {v₀:ι→ F.K}
def Has (v₀:ι→ F.K) (v:ℂ):=
 ∃ x:ι→ℤ,(∀ i, |(x i:ℝ)| ≤ 4*M i) ∧
  v=z+form β x∧q.point p₀ x=v₀
lemma partners (hu:qm F u H) (ha:H+(h+(h+5))+1≤ a)
  (hv:q.Has p₀ v₀ v) (ht:Rep β M t (u*v)) :
  q'.Has p₀ (pick F u • v₀) (u*v):=by
 obtain ⟨x,hx,rfl,rfl⟩:=hv
 obtain ⟨y,hy,he⟩:=ht
 exact ⟨y,hy,he,q.qpg q' p₀ hu ha hx hy he⟩
lemma qnP (ha:0≤ a) (hZ:0≤ Z) (hh:h+(h+5)≤ a)
  (hn:v₀≠0) (hv:q.Has p₀ v₀ v) :
  ∃ n:ℕ,0 < n∧(n:ℝ)≤ exp (qbS F (Fintype.card ι) a Z) ∧
   ∀ u w,q'.Has p₀ (pick F u • v₀) w→ jT F n u:=by
 obtain ⟨x,hx,_,rfl⟩:=hv
 obtain ⟨n,hp,hN,he⟩:=p₀.qnr ha hZ
  (qbU (q.qeK q' hx) hh) (q.qdm q' p₀ x)
  (smul_ne_zero (mul_ne_zero q'.nz q.nz) hn)
 refine ⟨n,hp,hN,?_⟩
 rintro u _ ⟨y,_,_,hy⟩
 apply he u (q'.both q y)
 rw [qdm,hy,mul_comm (q.m:F.K),smul_comm (pick F u)]
end Shift
def rect (M:ι→ℕ) (j:ℕ):=sides (fun i=>j*M i)
lemma jO {f:ι→ℤ} :
  f∈rect M j ↔ ∀ i, |(f i:ℝ)| ≤ (j:ℝ)*M i:=by
 rw [rect,jb]
 simp only [interval,mem_Icc, ←abs_le]
 exact forall_congr' fun i=>by norm_cast
lemma qea {f g:ι→ℤ} (hf:f∈rect M i) (hg:g∈rect M j) :
  f-g∈rect M (i+j):=by
 apply jO.mpr
 intro l
 rw [Pi.sub_apply,Int.cast_sub,Nat.cast_add,add_mul]
 exact (abs_sub _ _).trans (add_le_add (jO.mp hf l) (jO.mp hg l))
lemma qkN {f g:ι→ℤ} (hf:f∈rect M i) (hg:g∈rect M j) :
  f+g∈rect M (i+j):=by
 apply jO.mpr
 intro l
 rw [Pi.add_apply,Int.cast_add,Nat.cast_add,add_mul]
 exact (abs_add_le _ _).trans (add_le_add (jO.mp hf l) (jO.mp hg l))
lemma qkP (h:i≤ j):rect M i⊆rect M j:=
 fun _ hx=>jO.mpr fun l=>(jO.mp hx l).trans (by gcongr)
lemma vh {f:ι→ℤ} : f∈rect M 4 ↔ ∀ i, |(f i:ℝ)| ≤ 4*M i:=by
 simpa using (jO (f:=f) (M:=M) (j:=4))
lemma qtU (h:0 < j) :
  (rect M j).card≤ j^Fintype.card ι*(sides M).card:=by
 rw [rect,jZ,jZ, ←card_univ, ←prod_const, ←prod_mul_distrib]
 refine prod_le_prod' fun i _ => ?_
 rw [mul_add,mul_one,mul_left_comm j 2]
 exact Nat.add_le_add_left h _
lemma qkO (h:qA B β M) (hj:0 < j) :
  ((rect M j).card:ℝ)≤ exp ((j:ℝ)*Fintype.card ι)*B.card:=by
 have he:=qtU (M:=M) hj
 rw [h.size] at he
 apply (Nat.cast_le.mpr he:((rect M j).card:ℝ) ≤ ↑(j^Fintype.card ι*B.card)).trans
 rw [Nat.cast_mul,Nat.cast_pow,mul_comm (j:ℝ),exp_nat_mul]
 gcongr
 exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
lemma qqE (F:qb) (x y:ι→ℤ) :
  ints F (x-y)=ints F x - ints F y:=by ext i; simp [ints]
lemma qji (F:qb) (x y:ι→ℤ) :
  ints F (x+y)=ints F x+ints F y:=by ext i; simp [ints]
namespace Pivot
variable (p₀:qx.Model F β M a Z)
def tag (x:ι→ℤ):=p₀.project (ints F x)
def tags:=(rect M 4).image p₀.tag
def pieces:=((rect M 8).filter (fun x=>p₀.tag x=0)).image (form β)
lemma qgS (x y:ι→ℤ):p₀.tag (x-y)=p₀.tag x - p₀.tag y:=by
 rw [tag,qqE,map_sub]; rfl
lemma qvZ (x y:ι→ℤ):p₀.tag (x+y)=p₀.tag x+p₀.tag y:=by
 rw [tag,qji,map_add]; rfl
lemma qwb (ha:21≤ a) {x y:ι→ℤ}
  (hx:x∈rect M 20) (hy:y∈rect M 20) (he:form β x=form β y) :
  p₀.tag x=p₀.tag y:=by
 have ht:((20:ℕ):ℝ)≤ exp 20:=by norm_num; linarith [add_one_le_exp 20]
 have hh:=p₀.qpe (qbH (jO.mp hy) ht)
  (qbH (jO.mp hx) ht) (by linarith) (by rw [qbI,qbI,he])
 rwa [qci,qci] at hh
lemma qgT {x:ι→ℤ} (hx:x∈rect M 4) :
  p₀.tag x∈p₀.tags:=mem_image_of_mem _ hx
lemma qkS :
  ∃ f:(ι→ F.K)→(ι→ℤ), ∀ z∈p₀.tags,f z∈rect M 4∧p₀.tag (f z)=z:=by
 have h : ∀ z∈p₀.tags, ∃ x∈rect M 4,p₀.tag x=z:=fun z hz=>mem_image.mp hz
 choose! f hf using h
 exact ⟨f,hf⟩
lemma qgk {x y:ι→ℤ} (hx:x∈rect M 4) (hy:y∈rect M 4)
  (he:p₀.tag x=p₀.tag y) :
  form β x - form β y∈p₀.pieces:=by
 rw [←qat]
 have hx':x-y∈rect M 8:=by simpa only [Nat.reduceAdd] using qea hx hy
 unfold pieces
 apply mem_image_of_mem
 exact mem_filter.mpr ⟨hx',by rw [qgS,he,sub_self]⟩
lemma qkw:0∈p₀.pieces:=by
 have hx:(0:ι→ℤ)∈rect M 4:=vh.mpr fun i=>by simp
 simpa using p₀.qgk hx hx rfl
lemma qtb (hv:v∈p₀.pieces - p₀.pieces) :
  ∃ x∈rect M 16,p₀.tag x=0∧form β x=v:=by
 obtain ⟨u,hu,w,hw,rfl⟩:=mem_sub.mp hv
 unfold pieces at hu hw
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
 obtain ⟨y,hy,rfl⟩:=mem_image.mp hw
 obtain ⟨hx,he⟩:=mem_filter.mp hx
 obtain ⟨hy,hf⟩:=mem_filter.mp hy
 have hx':x-y∈rect M 16:=by simpa only [Nat.reduceAdd] using qea hx hy
 exact ⟨x-y,hx',by rw [qgS,he,hf,sub_self],qat β x y⟩
lemma qtc (hp:qA B β M) :
  B.card≤ p₀.tags.card*p₀.pieces.card:=by
 obtain ⟨f,hf⟩:=p₀.qkS
 rw [←card_product]
 apply card_le_card_of_surjOn (fun d:(ι→ F.K) × ℂ=>form β (f d.1)+d.2)
 intro b hb
 have hb':b∈(sides M).image (form β):=by rw [hp.image]; exact hb
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hb'
 have hx':x∈rect M 4:=qkP (i:=1) (by decide) (by simpa [rect] using hx)
 have ht:=p₀.qgT hx'
 obtain ⟨he,hs⟩:=hf _ ht
 exact ⟨(p₀.tag x,form β x-form β (f (p₀.tag x))),
  mem_product.mpr ⟨ht,p₀.qgk hx' he hs.symm⟩,add_sub_cancel ..⟩
set_option maxHeartbeats 1800000 in
lemma qtf (ha:21≤ a) :
  p₀.tags.card*(p₀.pieces-p₀.pieces).card≤(rect M 20).card:=by
 obtain ⟨f,hf⟩:=p₀.qkS
 let g:(ι→ F.K) × ℂ→ℂ:=fun x=>form β (f x.1)+x.2
 let S:=p₀.tags ×ˢ (p₀.pieces-p₀.pieces)
 have he : ∀ x∈S, ∃ y∈rect M 20,p₀.tag y=x.1∧form β y=g x:=by
  intro x hx
  obtain ⟨hx,hy⟩:=mem_product.mp hx
  obtain ⟨hx,ht⟩:=hf _ hx
  obtain ⟨y,hy,hu,hv⟩:=p₀.qtb hy
  refine ⟨f x.1+y,by simpa only [Nat.reduceAdd] using qkN hx hy,?_,?_⟩
  ·rw [qvZ,ht,hu,add_zero]
  ·rw [qdz,hv]
 rw [←card_product]
 refine (card_le_card_of_injOn (s:=S) (t:=(rect M 20).image (form β)) g ?_ ?_).trans card_image_le
 ·intro x hx
  obtain ⟨y,hy,_,he⟩:=he x hx
  exact mem_image.mpr ⟨y,hy,he⟩
 intro x hx y hy hxy
 obtain ⟨l,hl,ht,hu⟩:=he x hx
 obtain ⟨r,hr,ht',hv⟩:=he y hy
 have h:x.1=y.1:=ht.symm.trans
  ((p₀.qwb ha hl hr (hu.trans (hxy.trans hv.symm))).trans ht')
 unfold g at hxy
 rw [h] at hxy
 exact Prod.ext h (add_left_cancel hxy)
lemma qkx :
  p₀.pieces⊆p₀.pieces-p₀.pieces:=by
 intro x hx
 exact mem_sub.mpr ⟨_,hx,0,p₀.qkw,sub_zero x⟩
lemma qkv (ha:21≤ a) (hp:qA B β M) :
  (p₀.tags.card:ℝ)*(p₀.pieces-p₀.pieces).card ≤
   exp (20*(Fintype.card ι:ℝ))*B.card:=by
 have hi:(p₀.tags.card:ℝ)*(p₀.pieces-p₀.pieces).card≤(rect M 20).card:=
  by exact_mod_cast p₀.qtf ha
 exact hi.trans (by simpa using qkO hp (show 0 < 20 by decide))
lemma qte (ha:21≤ a) (hp:qA B β M) :
  qg.Small p₀.pieces (20*Fintype.card ι+1):=by
 refine ⟨by omega,⟨_,p₀.qkw⟩,?_⟩
 have hn:(0:ℝ) < p₀.tags.card:=by
  have ht:(0:ι→ℤ)∈rect M 4:=vh.mpr fun i=>by simp
  exact_mod_cast card_pos.mpr ⟨_,p₀.qgT ht⟩
 have hl:(B.card:ℝ)≤ p₀.tags.card*(p₀.pieces.card:ℝ):=by
  exact_mod_cast p₀.qtc hp
 apply le_of_mul_le_mul_left _ hn
 refine (p₀.qkv ha hp).trans ?_
 rw [mul_left_comm (p₀.tags.card:ℝ)]
 push_cast
 gcongr
 linarith
lemma qtd {o:ι} (ho:o ∉ short M Z) (hp:qA B β M) :
  Run (region p₀.pieces 1) (M o):=by
 refine ⟨β o,hp.nonzero o,?_⟩
 intro i
 rw [region,one_nsmul]
 apply p₀.qkx
 let x:ι→ℤ:=Pi.single o (i.val:ℤ)
 have hx:x∈rect M 8:=by
  apply qkP (i:=1) (by decide)
  rw [rect,jb]
  intro j
  simp only [interval,mem_Icc,x,Pi.single_apply,one_mul]
  split
  ·subst j; omega
  ·omega
 have hz:p₀.tag x=0:=by
  apply p₀.qkG
  apply (jq _).mpr
  intro j hj
  have hne:j≠o:=by rintro rfl; contradiction
  simp [ints,x,hne]
 exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,by simp [x,qas]⟩
end Pivot
namespace Shift
variable (q:Shift F β M h z) (p₀:Model F β M a Z) {v₀:ι→ F.K}
lemma qls (hu:q.Has p₀ v₀ u) (hv:q.Has p₀ v₀ v):u-v∈p₀.pieces:=by
 obtain ⟨x,hx,rfl,h⟩:=hu
 obtain ⟨y,hy,rfl,h'⟩:=hv
 rw [add_sub_add_left_eq_sub]
 exact p₀.qgk (vh.mpr hx) (vh.mpr hy)
  (add_left_cancel (h.trans h'.symm))
set_option maxHeartbeats 1800000 in
lemma overlap {o:ι} (ho:o ∉ short M Z) (hp:qA B β M)
  (ha:21≤ a) (hl:h+(h+5)+H+1≤ a)
  (hu:qm F u H) (hn:u≠0)
  (hc:10≤ C) (hm:exp (C/4)≤ M o) (hs : ¬qm F u C)
  (hv : ∀ v∈V,q.Has p₀ v₀ v∧Rep β M t (u*v))
  (ht:Shift F β M h t) :
  (V.card:ℝ)≤ exp (7*(20*(Fintype.card ι:ℝ)+1)-C/4)*p₀.pieces.card:=by
 rcases V.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
 ·simp; positivity
 have hy : ∀ v∈V,ht.Has p₀ (pick F u • v₀) (u*v):=fun v h =>
  q.partners ht p₀ hu (by linarith) (hv v h).1 (hv v h).2
 let f:=fun v:ℂ=>v-x
 have h1:V.image f⊆p₀.pieces:=by
  intro y h
  obtain ⟨v,hv',rfl⟩:=mem_image.mp h
  exact q.qls p₀ (hv v hv').1 (hv _ hx).1
 have h2 : ∀ y∈V.image f,u*y+0∈p₀.pieces:=by
  intro y h
  obtain ⟨v,hv',rfl⟩:=mem_image.mp h
  rw [add_zero,show f v=v-x from rfl,mul_sub]
  exact ht.qls p₀ (hy v hv') (hy x hx)
 have hh:=qe.overlap (p₀.qte ha hp) (p₀.qtd ho hp)
  h1 h2 hu.mem hn hc hm hs
 have hf:Function.Injective f:=fun _ _ e=>sub_left_inj.mp e
 rw [card_image_of_injective _ hf] at hh
 norm_num at hh
 exact hh
end Shift
structure vk (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ) where
 f:(ι→ F.K)→ₗ[F.K] F.K
 kill:space F β M a≤ LinearMap.ker f
 sees : ∃ i,i ∉ short M Z∧f (single F i)≠0
lemma quX (F:qb) {o:ι} (hn:β o≠0) :
  single F o ∉ space F β M a:=by
 intro h
 apply hn
 have he:=LinearMap.mem_ker.mp (qbg _ _ _ _ h)
 simpa [lin,single,Pi.single_apply,apply_ite,ite_mul] using he
set_option maxHeartbeats 1800000 in
lemma separate {o:ι} (ho:o ∉ short M Z) (hn:β o≠0)
  (hr : ¬Ray F β M a Z o) (w:ι→ F.K) :
  ∃ D:vk F β M a Z,D.f w=0:=by
 let S:=space F β M a
 let T:=S ⊔ Submodule.span F.K {w}
 have hex : ∃ i,i ∉ short M Z∧single F i ∉ T:=by
  by_contra! hh
  apply hr
  obtain ⟨s,hs,y,hy,he⟩:=Submodule.mem_sup.mp (hh o ho)
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hy
  have hc:c≠0:=by
   rintro rfl
   rw [zero_smul,add_zero] at he
   exact quX F hn (he ▸ hs:single F o∈S)
  let W:=S ⊔ Submodule.span F.K {single F o}
  have hs':s∈W:=(show S≤ W from le_sup_left) hs
  have hw:w∈W:=by
   rw [←W.smul_mem_iff hc,eq_sub_of_add_eq' he]
   exact W.sub_mem ((show Submodule.span F.K {single F o} ≤ W from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _))) hs'
  have ht:T≤ W:=sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
  exact fun i hi=>ht (hh i hi)
 obtain ⟨i,hi,hi'⟩:=hex
 obtain ⟨f,hf,hk⟩:=Submodule.exists_le_ker_of_notMem hi'
 exact ⟨⟨f,le_trans le_sup_left hk,i,hi,hf⟩,
  LinearMap.mem_ker.mp ((le_trans le_sup_right hk) (Submodule.subset_span (Set.mem_singleton w)))⟩
namespace vk
variable (D₁:vk F β M a Z) {c:F.K} {x₁ y₁:ι→ℤ}
def gens:=(fun i=>D₁.f (single F i)) '' {i | i ∉ short M Z}
def grid:=Submodule.span (𝓞 F.K) D₁.gens
lemma basic {i:ι} (h:i ∉ short M Z):D₁.f (single F i)∈D₁.grid:=
 Submodule.subset_span ⟨i,h,rfl⟩
lemma fg:D₁.grid.FG:=
 Submodule.fg_span ((Set.toFinite _).image _)
lemma nz:D₁.grid ≠ ⊥:=by
 intro he
 obtain ⟨i,hi,h⟩:=D₁.sees
 exact h (by simpa [he] using D₁.basic hi)
lemma integral (h : ∀ i ∉ short M Z,c*D₁.f (single F i)∈D₁.grid) :
  ∃ r:𝓞 F.K,(r:F.K)=c:=by
 apply (IsIntegrallyClosed.isIntegral_iff (R:=𝓞 F.K)).mp
 apply isIntegral_of_smul_mem_submodule D₁.grid D₁.nz D₁.fg c
 intro x hx
 induction hx using Submodule.span_induction with
 | mem x hx =>
  obtain ⟨i,hi,rfl⟩:=hx
  exact h i hi
 | zero=>rw [smul_zero]; exact D₁.grid.zero_mem
 | add x y _ _ hx hy=>rw [smul_add]; exact D₁.grid.add_mem hx hy
 | smul r x _ hx =>
  rw [smul_comm]
  exact D₁.grid.smul_mem r hx
lemma qiB {x:ι→𝓞 F.K} (hx:Long M Z x):D₁.f (cast F x)∈D₁.grid:=by
 rw [←(Pi.basisFun F.K ι).sum_repr (cast F x),map_sum]
 refine Submodule.sum_mem _ fun i _ => ?_
 rw [Pi.basisFun_repr,Pi.basisFun_apply,map_smul]
 by_cases hi:i∈short M Z
 ·rw [(jq _).mp ((qcC F _).mpr hx) i hi,zero_smul]
  exact D₁.grid.zero_mem
 exact D₁.grid.smul_mem (x i) (D₁.basic hi)
lemma f_int {x:ι→ℤ} (hx:Long M Z x):D₁.f (ints F x)∈D₁.grid:=by
 rw [←qci]
 apply D₁.qiB
 apply (jq _).mpr
 intro i hi
 simp [integer,(jq _).mp hx i hi]
abbrev Input (M:ι→ℕ) (Z:ℝ):=LinearMap.ker (mask ℤ (short M Z))
def action (c:F.K):Input M Z →+ (F.K ⧸ D₁.grid) where
 toFun x:=D₁.grid.mkQ (c*D₁.f (ints F x.val))
 map_zero':=by
  change D₁.grid.mkQ (c*D₁.f (ints F (0:ι→ℤ)))=0
  simp [show ints F (0:ι→ℤ)=0 by ext i; simp [ints]]
 map_add' x y:=by
  change D₁.grid.mkQ (c*D₁.f (ints F (x.val+y.val)))=_
  rw [qji,map_add,mul_add,map_add]
lemma qlW {x:Input M Z} :
  D₁.action c x=0 ↔ c*D₁.f (ints F x.val)∈D₁.grid:=
 Submodule.Quotient.mk_eq_zero _
lemma qgi :
  (∀ x:Input M Z,n • D₁.action c x=0) ↔
   ∃ r:𝓞 F.K,(r:F.K)=n*c:=by
 have he : ∀ x:Input M Z,n • D₁.action c x =
   D₁.grid.mkQ (n*c*D₁.f (ints F x.val)):=by
  intro x
  change n • D₁.grid.mkQ (c*D₁.f (ints F x.val))=_
  rw [←map_nsmul,nsmul_eq_mul,mul_assoc]
 simp only [he,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
 constructor
 ·intro h
  apply D₁.integral
  intro i hi
  have hz:Long M Z (Pi.single i (1:ℤ)):=by
   apply (jq _).mpr
   intro j hj
   simp [show j≠i by rintro rfl; contradiction]
  have hh:=h ⟨Pi.single i 1,hz⟩
  have hi':ints F (Pi.single i 1)=single F i:=by
   ext j
   simp [ints,single,Pi.single_apply,apply_ite]
  simpa only [hi'] using hh
 ·rintro ⟨r,hr⟩ x
  rw [←hr]
  exact D₁.grid.smul_mem r (D₁.f_int x.property)
set_option maxHeartbeats 1800000 in
lemma qos {G₁ G₂:Type} [AddCommGroup G₁] [AddCommGroup G₂] (f:G₁ →+ G₂)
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
def vP (c:F.K) (m:ℕ):=∃ r:𝓞 F.K,(r:F.K)=m*c
lemma sequence (hm:0 < m) (hc:vP c m)
  (hh : ∀ n,0 < n→ vP c n→ l≤ n) :
  ∃ x,Function.Injective (fun i:Fin l=>i.val • D₁.action c x):=
 qos (D₁.action c) hm (D₁.qgi.mpr hc)
  fun n hn h=>hh n hn (D₁.qgi.mp h)
lemma qoS {o:ι} (ho:o ∉ short M Z) (hn:β o≠0)
  (hr : ¬Ray F β M a Z o) (hm:0 < m) (hc:vP c m)
  (hh : ∀ n,0 < n→ vP c n→ l≤ n) :
  ∃ v:Fin l × Fin l→ Input M Z, ∀ i j,
   (∀ D:vk F β M a Z,D.action c (v i)=D.action c (v j))→ i=j:=by
 obtain ⟨D,_⟩:=separate ho hn hr 0
 obtain ⟨x,hx⟩:=D.sequence hm hc hh
 obtain ⟨E,he⟩:=separate ho hn hr (ints F x.val)
 obtain ⟨y,hy⟩:=E.sequence hm hc hh
 have hz:E.action c x=0:=E.qlW.mpr (by rw [he,mul_zero]; exact E.grid.zero_mem)
 refine ⟨fun i=>i.1.val • x+i.2.val • y,?_⟩
 rintro ⟨i,j⟩ ⟨k,l⟩ h
 have h1:=h E
 simp only [map_add,map_nsmul,hz,smul_zero,zero_add] at h1
 have hj:=hy h1
 subst l
 have h2:=h D
 simp only [map_add,map_nsmul,add_left_inj] at h2
 exact Prod.ext (hx h2) rfl
set_option maxHeartbeats 1800000 in
lemma residue (x:Input M Z) (hm:0 < m)
  (hw : ∀ i ∉ short M Z,m≤ M i) :
  ∃ y:Input M Z,y.val∈rect M 1 ∧ ∃ z:Input M Z,x=y+m • z:=by
 let r:ι→ℤ:=fun i=>x.val i % m
 let d:ι→ℤ:=fun i=>x.val i/m
 have hr:r∈Input M Z:=by
  apply (jq _).mpr
  intro i hi
  simp [r,(jq _).mp x.property i hi]
 have hd:d∈Input M Z:=by
  apply (jq _).mpr
  intro i hi
  simp [d,(jq _).mp x.property i hi]
 refine ⟨⟨r,hr⟩,?_,⟨d,hd⟩,?_⟩
 ·apply jO.mpr
  intro i
  change |(r i:ℝ)| ≤ _
  rw [Nat.cast_one,one_mul]
  by_cases hi:i∈short M Z
  ·simp [(jq _).mp hr i hi]
  rw [←Int.cast_abs]
  exact_mod_cast (show |r i| ≤ (M i:ℤ) by
   rw [abs_of_nonneg (Int.emod_nonneg _ (by omega:(m:ℤ)≠0))]
   exact (Int.emod_lt_of_pos _ (by omega:(0:ℤ) < m)).le.trans (by exact_mod_cast hw i hi))
 ·apply Subtype.ext
  change x.val=r+m • d
  ext i
  simp only [Pi.add_apply,nsmul_eq_mul,r,d]
  exact (Int.emod_add_mul_ediv _ _).symm
lemma shifts {o:ι} (ho:o ∉ short M Z) (hn:β o≠0)
  (hr : ¬Ray F β M a Z o) (hm:0 < m) (hc:vP c m)
  (hw : ∀ i ∉ short M Z,m≤ M i) (hh : ∀ n,0 < n→ vP c n→ l≤ n) :
  ∃ v:Fin l × Fin l→ Input M Z,(∀ i,(v i).val∈rect M 1) ∧
   ∀ i j,(∀ D:vk F β M a Z,D.action c (v i)=D.action c (v j))→ i=j:=by
 obtain ⟨w,hw'⟩:=qoS ho hn hr hm hc hh
 choose v hv z hz using fun i=>residue (w i) hm hw
 have he (D:vk F β M a Z) (i):D.action c (w i)=D.action c (v i):=by
  rw [hz i,map_add,map_nsmul,D.qgi.mpr hc,add_zero]
 exact ⟨v,hv,fun i j h=>hw' i j (fun D=>by rw [he,he,h D])⟩
lemma qqY (p₀:Model F β M a Z)
  {x:Input M Z} {y:ι→𝓞 F.K}
  (h:cast F y - pick F u • ints F x.val∈space F β M a) :
  D₁.action (p₀.factor*pick F u) x=0:=by
 have hp:p₀.project (ints F x.val)=0:=by
  apply p₀.qkG
  apply (jq _).mpr
  intro i hi
  simp [ints,(jq _).mp x.property i hi]
 have hy:=LinearMap.mem_ker.mp (p₀.vanish h)
 rw [map_sub,map_smul,hp,smul_zero,sub_zero] at hy
 have hf:=D₁.qiB (p₀.qlC hy)
 have he:=LinearMap.mem_ker.mp (D₁.kill h)
 rw [map_sub,map_smul,sub_eq_zero] at he
 have hl:=LinearMap.mem_ker.mp (D₁.kill (p₀.same (cast F y)))
 rw [map_sub,map_smul,he,sub_eq_zero,smul_eq_mul,smul_eq_mul,←mul_assoc] at hl
 rw [D₁.qlW,hl]
 rwa [Pivot.qbJ] at hf
lemma blocked (p₀:Model F β M a Z) (hu:qm F u H) (ha:H+9≤ a)
  {x:Input M Z} {y:ι→ℤ} (hx:x.val∈rect M 8) (hy:y∈rect M 8)
  (he:form β y=u*form β x.val) :
  D₁.action (p₀.factor*pick F u) x=0:=by
 have ht:((8:ℕ):ℝ)≤ exp 8:=by norm_num; linarith [add_one_le_exp 8]
 have hh:=qjv (β:=β) hu (qbH (jO.mp hx) ht)
  (qbH (jO.mp hy) ht) (show H+8+1≤ a by linarith)
  (by rw [qbI,qbI,he])
 rw [qci F x.val] at hh
 exact D₁.qqY p₀ hh
lemma same (p₀:Model F β M a Z) (hu:qm F u H) (ha:H+9≤ a)
  {x y:Input M Z} (hx:x₁∈rect M 4) (hy:y₁∈rect M 4)
  (hx':Rep β M t (u*(z+form β x₁))) (hy':Rep β M t (u*(z+form β y₁)))
  (he:x₁+x.val=y₁+y.val) :
  D₁.action (p₀.factor*pick F u) x=D₁.action (p₀.factor*pick F u) y:=by
 obtain ⟨v,hv,hv'⟩:=hx'
 obtain ⟨w,hw,hw'⟩:=hy'
 have hxy:(x-y).val=y₁-x₁:=by
  change x.val-y.val=y₁-x₁
  rw [sub_eq_sub_iff_add_eq_add]
  simpa [add_comm] using he
 rw [←sub_eq_zero, ←map_sub]
 refine D₁.blocked (y:=w-v) p₀ hu ha ?_ ?_ ?_
 ·rw [hxy]
  simpa only [Nat.reduceAdd] using qea hy hx
 ·simpa only [Nat.reduceAdd] using qea (vh.mpr hw) (vh.mpr hv)
 ·rw [hxy,qat,qat]
  linear_combination hv' - hw'
end vk
namespace Pivot
variable (p₀:qx.Model F β M a Z)
lemma qnt (hc:jT F m u) :
  vk.vP (p₀.factor*pick F u) m:=by
 obtain ⟨c,hc⟩:=hc
 refine ⟨c*p₀.A.det,?_⟩
 change (c:F.K)*p₀.factor=_
 rw [hc]; ring
set_option maxHeartbeats 1800000 in
lemma packing {o:ι} (ho:o ∉ short M Z) (hn:β o≠0)
  (hr : ¬Ray F β M a Z o) (hu:qm F u H) (ha:H+9≤ a)
  (hm:0 < m) (hc:jT F m u) (hw : ∀ i ∉ short M Z,m≤ M i)
  (hh : ∀ n,0 < n→ vk.vP (p₀.factor*pick F u) n→ l≤ n)
  (hv : ∀ v∈V,Rep β M z v∧Rep β M t (u*v)) :
  V.card*l^2≤(rect M 5).card:=by
 obtain ⟨w,hw',hi⟩:=vk.shifts ho hn hr hm (p₀.qnt hc) hw hh
 choose! f hf he using fun v h=>(hv v h).1
 have hsize : ∀ v∈V,f v∈rect M 4:=fun v h=>vh.mpr (hf v h)
 have ht : ∀ v∈V,Rep β M t (u*(z+form β (f v))):=
  fun v h=>by rw [←he v h]; exact (hv v h).2
 have eq:V.card*l^2=(V ×ˢ (univ:Finset (Fin l × Fin l))).card:=by
  simp [sq]
 rw [eq]
 refine card_le_card_of_injOn (fun x=>f x.1+(w x.2).val) ?_ ?_
 ·intro x hx
  obtain ⟨hx,_⟩:=mem_product.mp hx
  simpa only [Nat.reduceAdd,Finset.mem_coe] using qkN (hsize x.1 hx) (hw' x.2)
 intro x hx y hy heq
 obtain ⟨hx,_⟩:=mem_product.mp hx
 obtain ⟨hy,_⟩:=mem_product.mp hy
 have hj:=hi x.2 y.2 fun D =>
  D.same p₀ hu ha (hsize _ hx) (hsize _ hy) (ht _ hx) (ht _ hy) heq
 change f x.1+(w x.2).val=f y.1+(w y.2).val at heq
 rw [hj] at heq
 have he':=add_right_cancel heq
 exact Prod.ext ((he x.1 hx).trans (by rw [he']; exact (he y.1 hy).symm)) hj
end Pivot
end qx
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {A:Finset ℂ} {x:ℂ} {c:qn} {H K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a h Z:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace qx
lemma qdp (h:u∈F.K):jT F m u ↔ IsIntegral ℤ ((m:ℂ)*u):=by
 have he (x:F.K):IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x:=
  isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
 have hh:(((m:F.K)*pick F u:F.K):ℂ)=m*u:=by rw [Subfield.coe_mul,qD h]; simp
 rw [←hh,he]
 constructor
 ·rintro ⟨x,hx⟩
  rw [←hx]
  exact x.property
 exact fun h=>⟨⟨_,h⟩,rfl⟩
def den (u:ℂ):ℕ:=
 if h : ∃ m:ℕ,0 < m∧IsIntegral ℤ ((m:ℂ)*u) then Nat.find h else 1
lemma ju (u:ℂ):0 < den u:=by
 unfold den
 split
 ·rename_i h; exact (Nat.find_spec h).1
 ·exact one_pos
lemma qcm (h:qm F u H) :
  IsIntegral ℤ ((den u:ℂ)*u)∧(den u:ℝ)≤ exp H:=by
 obtain ⟨m,hm,hu,hx,_⟩:=h
 have he : ∃ m:ℕ,0 < m∧IsIntegral ℤ ((m:ℂ)*u):=⟨m,hm,hx⟩
 rw [den,dif_pos he]
 exact ⟨(Nat.find_spec he).2,(Nat.cast_le.mpr (Nat.find_min' he ⟨hm,hx⟩)).trans hu⟩
lemma qds (h:qm F u H):jT F (den u) u:=
 (qdp h.mem).mpr (qcm h).1
lemma qox (h:qm F u H) (he:IsIntegral ℤ ((n:ℂ)*u)):den u ∣ n:=by
 have hx:=(qcm h).1
 have hr:IsIntegral ℤ (((n % den u:ℕ):ℂ)*u):=by
  have hh:=he.sub (hx.nsmul (n/den u))
  rw [nsmul_eq_mul, ←mul_assoc, ←sub_mul] at hh
  rw [Nat.mod_eq_sub_mul_div,
   Nat.cast_sub (Nat.mul_div_le _ _),Nat.cast_mul,mul_comm (den u:ℂ)]
  exact hh
 apply Nat.dvd_of_mod_eq_zero
 by_contra hn
 have h₀ : ∃ m:ℕ,0 < m∧IsIntegral ℤ ((m:ℂ)*u):=⟨den u,ju u,hx⟩
 have hmin:den u≤ n % den u:=by
  conv=>lhs; rw [den,dif_pos h₀]
  exact Nat.find_min' h₀ ⟨Nat.pos_of_ne_zero hn,hr⟩
 exact (Nat.mod_lt _ (ju u)).not_ge hmin
lemma qib (h:qm F u H) (hc:jT F n u):den u ∣ n:=
 qox h ((qdp h.mem).mp hc)
def rest (m:ℕ) (u:ℂ):=den u/(den u).gcd m
lemma qkT (m:ℕ) (u:ℂ):0 < rest m u:=
 Nat.div_pos (Nat.le_of_dvd (ju u) (Nat.gcd_dvd_left ..))
  (Nat.gcd_pos_of_pos_left _ (ju u))
lemma qum (m:ℕ) (u:ℂ):rest m u≤ den u:=Nat.div_le_self ..
lemma qun (h:den u ∣ m):rest m u=1:=by
 rw [rest,Nat.gcd_eq_left h,Nat.div_self (ju u)]
lemma qoy (m:ℕ) (u:ℂ):den u ∣ m*rest m u:=by
 have hh:=(Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left (den u) m)
  (Nat.gcd_pos_of_pos_left m (ju u))).mp (dvd_refl (rest m u))
 exact hh.trans (mul_dvd_mul (Nat.gcd_dvd_right ..) (dvd_refl _))
lemma qul (h:den u ∣ m*n):rest m u ∣ n:=by
 have hg:=Nat.gcd_pos_of_pos_left m (ju u)
 apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
 rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg, ←mul_assoc,
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
 exact h
namespace Pivot
variable (p₀:qx.Model F β M a Z)
def qao:=Ideal.absNorm (qi p₀.A.det)
lemma qmA:0 < p₀.qao:=qbN p₀.nz
lemma qmz (ha:0≤ a) (hZ:0≤ Z) :
  (p₀.qao:ℝ)≤ exp (F.degree*jN (Fintype.card ι) a Z):=by
 rw [exp_nat_mul]
 exact qcP (p₀.vp ha hZ)
lemma vo (hu:qm F u H) (hn:0 < n)
  (hc:vk.vP (p₀.factor*pick F u) n) :
  rest p₀.qao u≤ n:=by
 obtain ⟨c,hc⟩:=hc
 have h:(p₀.qao:𝓞 F.K)∈Ideal.span {p₀.A.det}:=Ideal.absNorm_mem _
 obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp h
 apply Nat.le_of_dvd hn
 apply qul
 apply qib hu
 refine ⟨v*c,?_⟩
 have he:(p₀.qao:F.K)=p₀.factor*(v:F.K):=by
  change (p₀.qao:F.K)=((p₀.A.det*v:𝓞 F.K):F.K)
  rw [←hv]; simp
 change (v:F.K)*(c:F.K)=_
 rw [hc,Nat.cast_mul,he]
 ring
end Pivot
end qx
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {p:ℂ} {k m n:ℕ}
variable {b h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
open qa.qr
namespace jX
variable {p₀:Place L₀} {I₀:Finset (Place L₀)}
lemma qfG (p:Place L₀) (n:ℕ):val p (n:L₀)≤1:=by
 rw [←map_natCast (algebraMap (𝓞 L₀) L₀)]
 exact qr.integer p _
lemma qjg (p:Place L₀) (n:ℕ) :
  val p (n:L₀)=p.intValuation (n:𝓞 L₀):=by
 rw [←map_natCast (algebraMap (𝓞 L₀) L₀)]
 exact p.valuation_of_algebraMap _
lemma qlM (p:Place L₀) (n:ℕ) :
  val p (n:L₀) < 1 ↔ p.asIdeal ∣ qi (n:𝓞 L₀):=by
 rw [qjg]
 exact p.intValuation_lt_one_iff_dvd _
lemma qcj (L₀:Type) [Field L₀] [NumberField L₀] (n:ℕ) :
  Ideal.absNorm (qi (n:𝓞 L₀))=n^Module.finrank ℚ L₀:=by
 rw [qh.qi,Ideal.absNorm_span_natCast,RingOfIntegers.rank]
lemma qen {I:Ideal (𝓞 L₀)}
  (h : ∀ p∈I₀,p.asIdeal ∣ I) :
  ∏ p∈I₀,Ideal.absNorm p.asIdeal ∣ Ideal.absNorm I:=by
 rw [←map_prod]
 apply map_dvd
 exact prod_dvd_of_coprime (fun p _ q _ he=>p.isCoprime_of_ne q he) h
lemma qfc {I:Ideal (𝓞 L₀)} (hn:0 < Ideal.absNorm I)
  (h : ∀ p∈I₀,p.asIdeal ∣ I) (hb : ∀ p∈I₀,exp b≤ qd p) :
  (I₀.card:ℝ)*b≤ log (Ideal.absNorm I):=by
 have he : ∏ p∈I₀,qd p≤(Ideal.absNorm I:ℝ):=by
  unfold qd
  exact_mod_cast Nat.le_of_dvd hn (qen h)
 rw [←exp_le_exp,exp_nat_mul,exp_log (by exact_mod_cast hn), ←prod_const]
 exact (prod_le_prod (fun _ _=>(exp_pos _).le) hb).trans he
lemma qje (hn:0 < n)
  (h : ∀ p∈I₀,val p (n:L₀) < 1) (hb : ∀ p∈I₀,exp b≤ qd p) :
  (I₀.card:ℝ)*b≤(Module.finrank ℚ L₀:ℝ)*log n:=by
 have he:=qfc (I:=qi (n:𝓞 L₀))
  (by rw [qcj]; positivity) (fun p hp=>(qlM ..).mp (h p hp)) hb
 rwa [qcj,Nat.cast_pow,log_pow] at he
def pool (L₀:Type) [Field L₀] [NumberField L₀] (n:ℕ):=
 (places L₀ ((n:ℝ)^Module.finrank ℚ L₀)).filter fun p=>val p (n:L₀) < 1
lemma qkA (hn:0 < n):p₀∈pool L₀ n ↔ val p₀ (n:L₀) < 1:=by
 rw [pool,mem_filter,qaZ,and_iff_right_iff_imp]
 intro h
 have hd:=map_dvd Ideal.absNorm ((qlM ..).mp h)
 rw [qcj] at hd
 unfold qd
 exact_mod_cast Nat.le_of_dvd (pow_pos hn _) hd
lemma qth (L₀:Type) [Field L₀] [NumberField L₀] (hn:0 < n) :
  ((pool L₀ n).card:ℝ)≤2*Module.finrank ℚ L₀*log n:=by
 have ht (p:Place L₀):exp (1/2)≤ qd p:=
  (by rw [←le_log_iff_exp_le (by norm_num:(0:ℝ) < 2)]; linarith [log_two_gt_d9] :
   exp (1/2)≤2).trans (qcX p)
 have he:=qje (I₀:=pool L₀ n) hn
  (fun _ h=>(qkA hn).mp h) (fun p _=>ht p)
 linarith
lemma qwQ (h:m ∣ n) (p:Place L₀):val p (n:L₀)≤ val p (m:L₀):=by
 obtain ⟨k,rfl⟩:=h
 rw [Nat.cast_mul,map_mul]
 exact mul_le_of_le_one_right zero_le (qfG p _)
lemma qrp {I:Ideal (𝓞 L₀)} (hn:0 < Ideal.absNorm I)
  (h:p₀.asIdeal^m ∣ I) :
  (m:ℝ)≤2*log (Ideal.absNorm I):=by
 have hd:=map_dvd Ideal.absNorm h
 rw [map_pow] at hd
 have he:qd p₀^m≤(Ideal.absNorm I:ℝ):=by
  unfold qd
  exact_mod_cast Nat.le_of_dvd hn hd
 have hb:=log_le_log (pow_pos (qO p₀) m) he
 rw [log_pow] at hb
 have hh:1/2≤ log (qd p₀):=by
  exact (by linarith [log_two_gt_d9]:(1:ℝ)/2≤ log 2).trans
   (log_le_log (by norm_num) (qcX p₀))
 linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)]
lemma qwR (hn:0 < n) (p:Place L₀) :
  -(2*Module.finrank ℚ L₀*log n)≤((val p (n:L₀)).log:ℝ):=by
 have hn':val p (n:L₀)≠0:=(val p).ne_zero_iff.mpr (by exact_mod_cast hn.ne')
 have h0:(val p (n:L₀)).log≤0:=by
  rw [←WithZero.log_one,WithZero.log_le_log hn' one_ne_zero]
  exact qfG p n
 set m:=(-(val p (n:L₀)).log).toNat
 have hm : -(m:ℤ)=(val p (n:L₀)).log:=by dsimp [m]; omega
 have hd:p.asIdeal^m ∣ qi (n:𝓞 L₀):=by
  rw [qh.qi, ←p.intValuation_le_pow_iff_dvd, ←qjg,hm,
   WithZero.exp_log hn']
 have he:=qrp (by rw [qcj]; positivity) hd
 rw [qcj,Nat.cast_pow,log_pow] at he
 rw [←hm,Int.cast_neg,Int.cast_natCast]; linarith
end jX
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {x p:ℂ} {K:ℝ} {m:ℕ} {F:qb}
variable {u:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
open qx qa.qr jX
variable {p₀:Place F.K}
lemma vM (h:u∈F.K) (hu:u≠0) (p:Place F.K) :
  rates F u p≠0:=(val p).ne_zero_iff.mpr (jM h hu)
lemma qkL (h:u∈F.K) (p:Place F.K) :
  rates F u⁻¹ p=(rates F u p)⁻¹:=by
 have he:pick F u⁻¹=(pick F u)⁻¹:=by
  apply Subtype.ext
  rw [qD (F.K.inv_mem h),Subfield.coe_inv,qD h]
 simp [rates,he]
lemma qjj (h:jT F m u) (hu:u∈F.K) (hn : ‖u‖ = 1) :
  jT F m u⁻¹:=by
 apply (qdp (F.K.inv_mem hu)).mpr
 have he:=((qdp hu).mp h).map (RingHom.toIntAlgHom (conj:ℂ →+* ℂ))
 rw [Complex.inv_eq_conj hn]
 simpa using he
lemma qeT (h:jT F m u) (p:Place F.K) :
  val p (m:F.K)*rates F u p≤1:=by
 obtain ⟨x,hx⟩:=h
 rw [rates, ←map_mul, ←hx]
 exact qr.integer p x
lemma qhL (h:jT F m u) (hm:0 < m) (hu:u∈F.K) (hn:u≠0)
  (p:Place F.K) :
  ((rates F u p).log:ℝ)≤2*F.degree*log m:=by
 have h1:val p (m:F.K)≠0:=(val p).ne_zero_iff.mpr (by exact_mod_cast hm.ne')
 have h2:=vM hu hn p
 have he:=(WithZero.log_le_log (mul_ne_zero h1 h2) one_ne_zero).mpr (qeT h p)
 rw [WithZero.log_mul h1 h2,WithZero.log_one] at he
 have he':((val p (m:F.K)).log:ℝ)+((rates F u p).log:ℝ)≤0:=by exact_mod_cast he
 unfold qb.degree
 linarith [qwR hm p]
lemma qns (h:jT F m u) (hm:0 < m) (hu:u∈F.K) (hn : ‖u‖ = 1)
  (p:Place F.K) :
  |((rates F u p).log:ℝ)| ≤ 2*F.degree*log m:=by
 have he:=qhL (qjj h hu hn) hm (F.K.inv_mem hu) (inv_ne_zero (qW hn)) p
 rw [qkL hu,WithZero.log_inv,Int.cast_neg] at he
 exact abs_le.mpr ⟨neg_le.mp he,qhL h hm hu (qW hn) p⟩
lemma qkK (h:jT F m u) (hu:u∈F.K) (hn : ‖u‖ = 1)
  (hp:rates F u p₀≠1):val p₀ (m:F.K) < 1:=by
 have he:=qeT h p₀
 have hi:=qeT (qjj h hu hn) p₀
 rw [qkL hu] at hi
 refine lt_of_le_of_ne (qfG _ _) ?_
 intro hh
 rw [hh,one_mul] at he hi
 exact hp (le_antisymm he ((inv_le_one₀
  (lt_of_le_of_ne zero_le (vM hu (qW hn) p₀).symm)).mp hi))
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {A:Finset ℂ} {X:ℝ} {k:ℕ}
variable {a h:ℝ} {i:ℕ}
def lists {α:Type} (A:Finset α) (k:ℕ):=
 (range (k+1)).biUnion fun i=>A.powersetCard i
lemma qdI {α:Type} {A X:Finset α} (h:X⊆A) (h':X.card≤ k) :
  X∈lists A k:=
 mem_biUnion.mpr ⟨X.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩
lemma qdH {α:Type} (A:Finset α) (k:ℕ) :
  (lists A k).card≤(A.card+1)^k:=by
 refine card_biUnion_le.trans (le_trans (sum_le_sum ?_) (qiM _ k))
 intro i _
 rw [card_powersetCard]; exact Nat.choose_le_pow ..
lemma qrj {α:Type} (A:Finset α) (h:(A.card:ℝ)+1≤ exp a)
  (hx:0≤ X) (ha:0≤ a) :
  ((lists A ⌊X⌋₊).card:ℝ)≤ exp (X*a):=by
 calc
  _≤((A.card:ℝ)+1)^⌊X⌋₊:=by exact_mod_cast qdH A ⌊X⌋₊
  _≤(exp a)^⌊X⌋₊:=by gcongr
  _≤_:=by rw [←exp_nat_mul]; gcongr; exact Nat.floor_le hx
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {U:Finset ℂ} {x p z:ℂ} {H J X Y K:ℝ} {k m:ℕ} {F:qb}
variable {u v:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
open qx qa.qr jX
variable {p₀:Place F.K}
def early (F:qb) (J:ℝ) (u:ℂ) (p:Place F.K):=
 if (qa.qr.prime p:ℝ)≤ exp J then rates F u p else 1
def support (F:qb) (J:ℝ) (m:ℕ) (u:ℂ):=
 (pool F.K m).filter fun p=>exp J < (qa.qr.prime p:ℝ)∧rates F u p≠1
def late (F:qb) (J:ℝ) (m:ℕ) (u:ℂ):=
 (support F J m u).image fun p=>(p,(rates F u p).log)
lemma qlv (hu:qm F u H) (hn : ‖u‖ = 1) (hm:0 < m)
  (hd:den u ∣ m) :
  p₀∈support F J m u ↔ exp J < (qa.qr.prime p₀:ℝ)∧rates F u p₀≠1:=by
 rw [support,mem_filter,and_iff_right_iff_imp]
 intro h
 exact (qkA hm).mpr ((qwQ hd p₀).trans_lt
  (qkK (qds hu) hu.mem hn h.2))
lemma qjp (he:late F J m u=late F J m v) (hp:p₀∈support F J m u)
  (hu:u∈F.K) (hv:v∈F.K) (hn:u≠0) (hn':v≠0) :
  rates F u p₀=rates F v p₀:=by
 have hh:(p₀,(rates F u p₀).log)∈late F J m v:=he ▸ mem_image_of_mem _ hp
 obtain ⟨p,_,he⟩:=mem_image.mp hh
 obtain ⟨rfl,he⟩:=Prod.mk.inj he
 exact (WithZero.exp_log (vM hu hn _)).symm.trans
  ((congrArg WithZero.exp he.symm).trans (WithZero.exp_log (vM hv hn' _)))
lemma recorded (hu:qm F u H) (hv:qm F v H) (hn : ‖u‖ = 1) (hn' : ‖v‖ = 1)
  (hm:0 < m) (hd:den u ∣ m) (hd':den v ∣ m)
  (he:early F J u=early F J v) (hl:late F J m u=late F J m v) :
  rates F u=rates F v:=by
 funext p
 by_cases hp:(qa.qr.prime p:ℝ)≤ exp J
 ·simpa [early,hp] using congrFun he p
 by_cases hi:rates F u p=1
 ·by_cases hi':rates F v p=1
  ·exact hi.trans hi'.symm
  exact (qjp hl.symm ((qlv hv hn' hm hd').mpr ⟨not_le.mp hp,hi'⟩)
   hv.mem hu.mem (qW hn') (qW hn)).symm
 exact qjp hl ((qlv hu hn hm hd).mpr ⟨not_le.mp hp,hi⟩)
  hu.mem hv.mem (qW hn) (qW hn')
lemma qvU (hu:qm F u H) (hn : ‖u‖ = 1) (hJ:0 < J)
  (m:ℕ) :
  ((late F J m u).card:ℝ)≤(F.degree:ℝ)*log (den u)/J:=by
 refine (Nat.cast_le.mpr (card_image_le ..)).trans ((le_div_iff₀ hJ).mpr ?_)
 apply qje (ju u)
 ·intro p hp
  exact qkK (qds hu) hu.mem hn (mem_filter.mp hp).2.2
 ·intro p hp
  exact (mem_filter.mp hp).2.1.le.trans (by
   unfold qd
   exact_mod_cast va.qdX p)
def alphabet (F:qb) (m:ℕ) (H:ℝ):=
 (pool F.K m) ×ˢ interval ⌈2*F.degree*H⌉₊
def qaL (F:qb) (Y H:ℝ):=
 2*F.degree*Y*(2*(2*F.degree*H+1)+1)+1
lemma qcy (k:ℕ):(interval k).card=2*k+1:=by
 rw [interval,Int.card_Icc]; omega
lemma qcz {z:ℤ} (h : |(z:ℝ)| ≤ H):z∈interval ⌈H⌉₊:=by
 rw [interval,mem_Icc,←abs_le]
 exact_mod_cast h.trans (Nat.le_ceil _)
lemma qqT (hu:qm F u H) (hn : ‖u‖ = 1) :
  late F J m u⊆alphabet F m H:=by
 intro x hx
 obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
 refine mem_product.mpr ⟨(mem_filter.mp hp).1,qcz ?_⟩
 have ht:log (den u)≤ H:=
  (log_le_iff_le_exp (by exact_mod_cast ju u)).mpr (qcm hu).2
 exact (qns (qds hu) (ju u) hu.mem hn p).trans (by gcongr)
lemma qmm (F:qb) (hm:0 < m) (hy:log m≤ Y) (hH:0≤ H) :
  ((alphabet F m H).card:ℝ)+1≤ qaL F Y H:=by
 rw [alphabet,card_product,qcy,qaL]
 push_cast
 have he:=qth F.K hm
 change ((pool F.K m).card:ℝ)≤2*F.degree*log m at he
 have hy':=he.trans (mul_le_mul_of_nonneg_left hy (by positivity))
 have hce:=Nat.ceil_lt_add_one (by positivity:0≤2*(F.degree:ℝ)*H)
 gcongr
 exact (Nat.cast_nonneg _).trans hy'
lemma qqS (hU : ∀ u∈U,qm F u H ∧ ‖u‖ = 1∧log (den u)≤ X)
  (hm:0 < m) (hy:log m≤ Y) (hH:0≤ H) (hX:0≤ X)
  (hJ:0 < J) (hh:0≤ h) (hl:qaL F Y H≤ exp h)
  (hc:(F.degree:ℝ)*h*128≤ J) :
  ((U.image (late F J m)).card:ℝ)≤ exp (X/128):=by
 have hs:U.image (late F J m)⊆lists (alphabet F m H) ⌊(F.degree:ℝ)*X/J⌋₊:=by
  intro x hx
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
  obtain ⟨hu,hn,hx⟩:=hU _ hu
  refine qdI (qqT hu hn) (Nat.le_floor ?_)
  exact (qvU hu hn hJ _).trans (by gcongr)
 refine (Nat.cast_le.mpr (card_le_card hs)).trans ((qrj _
  ((qmm F hm hy hH).trans hl) (by positivity) hh).trans (exp_le_exp.mpr ?_))
 rw [div_mul_eq_mul_div,div_le_div_iff₀ hJ (by norm_num)]
 nlinarith [mul_le_mul_of_nonneg_right hc hX]
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U A B:Finset ℂ} {H J Y K:ℝ} {m n:ℕ} {F:qb}
variable {u v w:ℂ} {h:ℝ} {i l:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
open qx qa.qr jX
def weight (n:ℕ):=(n:ℝ)^(-(3/2):ℝ)
def qgW:=∑' n,weight n
lemma qbq (n:ℕ):0≤ weight n:=by unfold weight; positivity
lemma qxf (I:Finset ℕ) : ∑ n∈I,weight n≤ qgW:=
 Summable.sum_le_tsum I (fun n _=>qbq n)
  (summable_nat_rpow.mpr (by norm_num))
structure vw (F:qb) (U:Finset ℂ) (H J K Y:ℝ):Prop where
 height : ∀ u∈U,qm F u H
 unit : ∀ u∈U, ‖u‖ = 1
 Hpos:0≤ H
 Jpos:0 < J
 Kpos:0≤ K
 first:((U.image (early F J)).card:ℝ)≤ exp K
 last : ∃ h,0≤ h∧qaL F (Y+H) H≤ exp h∧(F.degree:ℝ)*h*128≤ J
 orders:qdP F H≤ exp K
 series:(H+1)*qgW≤ exp K
def bin (u:ℂ):=⌊log (den u)⌋₊
lemma qrn (u:ℂ):0≤ log (den u):=
 log_nonneg (by exact_mod_cast ju u)
lemma qdJ (h:qm F u H):log (den u)≤ H:=
 (log_le_iff_le_exp (by exact_mod_cast ju u)).mpr (qcm h).2
lemma qeJ (u:ℂ):(bin u:ℝ)≤ log (den u):=Nat.floor_le (qrn u)
namespace vw
variable (r₀:vw F U H J K Y)
include r₀
set_option maxHeartbeats 1800000 in
lemma counted (hv:V⊆U) (hm:0 < m) (hy:log m≤ Y)
  (hr : ∀ u∈V,rest m u=l) (hb : ∀ u∈V,bin u=i) :
  (V.card:ℝ)≤ exp (2*K+((i:ℝ)+1)/128):=by
 rcases V.eq_empty_or_nonempty with rfl | ⟨v,hv'⟩
 ·simp; positivity
 have hl:=hr v hv'
 have hp:0 < l:=hl ▸ qkT m v
 have hd : ∀ u∈V,den u ∣ m*l:=fun u h=>(hr u h) ▸ qoy m u
 have he:log ((m*l:ℕ):ℝ)≤ Y+H:=by
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  refine add_le_add hy (le_trans ?_ (qdJ (r₀.height v (hv hv'))))
  exact log_le_log (by positivity) (by exact_mod_cast hl ▸ qum m v)
 obtain ⟨h,hh,ha,hj⟩:=r₀.last
 have ht:((V.image (late F J (m*l))).card:ℝ)≤ exp (((i:ℝ)+1)/128):=by
  refine qqS ?_ (mul_pos hm hp) he r₀.Hpos (by positivity) r₀.Jpos hh ha hj
  intro u hu
  refine ⟨r₀.height _ (hv hu),r₀.unit _ (hv hu),?_⟩
  rw [←hb _ hu]
  exact (Nat.lt_floor_add_one _).le
 have hm':(V.card:ℝ)≤ exp K*(exp (((i:ℝ)+1)/128)*exp K):=by
  refine qw.jL (f:=early F J) (fun u hu=>mem_image_of_mem _ (hv hu))
   r₀.first (by positivity) ?_
  intro B hB hf
  refine qw.jL (f:=late F J (m*l)) (fun u hu=>mem_image_of_mem _ (hB hu))
   ht (exp_pos _).le ?_
  intro A hA hg
  have hu:=Subset.trans hA (Subset.trans hB hv)
  apply le_trans _ r₀.orders
  apply qsJ r₀.Hpos (fun u h=>⟨qW (r₀.unit u (hu h)),r₀.height u (hu h)⟩)
  intro u h₁ w h₂
  exact recorded (r₀.height _ (hu h₁)) (r₀.height _ (hu h₂))
   (r₀.unit _ (hu h₁)) (r₀.unit _ (hu h₂)) (mul_pos hm hp)
   (hd _ (hB (hA h₁))) (hd _ (hB (hA h₂))) (hf u (hA h₁) w (hA h₂)) (hg u h₁ w h₂)
 exact hm'.trans (by rw [←exp_add, ←exp_add]; exact le_of_eq (congrArg exp (by ring)))
end vw
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U:Finset ℂ} {g:qc} {H J Y K:ℝ} {m:ℕ} {F:qb}
variable {u:ℂ} {h:ℝ} {i l:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
open qx qa.qr jX
def fee (m:ℕ) (u:ℂ):=exp (-(bin u:ℝ)/64)*weight (rest m u)
lemma qiC (m:ℕ) (u:ℂ):0≤ fee m u:=
 mul_nonneg (exp_pos _).le (qbq _)
namespace vw
variable (r₀:vw F U H J K Y)
include r₀
lemma qmH (hv:V⊆U) (hm:0 < m) (hy:log m≤ Y)
  (hr : ∀ u∈V,rest m u=l) (hb : ∀ u∈V,bin u=i) :
  ∑ u∈V,fee m u≤ exp (2*K+1)*weight l:=by
 calc
  _ = ∑ _∈V,exp (-(i:ℝ)/64)*weight l:=
   sum_congr rfl fun u hu=>by rw [fee,hr u hu,hb u hu]
  _=V.card*exp (-(i:ℝ)/64)*weight l:=by rw [sum_const,nsmul_eq_mul,mul_assoc]
  _≤_:=by
   apply mul_le_mul_of_nonneg_right _ (qbq _)
   refine (mul_le_mul_of_nonneg_right (r₀.counted hv hm hy hr hb) (exp_pos _).le).trans ?_
   rw [←exp_add,exp_le_exp]
   linarith [Nat.cast_nonneg (α:=ℝ) i]
lemma quo (hv:V⊆U) (hm:0 < m) (hy:log m≤ Y)
  (hr : ∀ u∈V,rest m u=l) :
  ∑ u∈V,fee m u≤(H+1)*exp (2*K+1)*weight l:=by
 have hg : ∀ u∈V,bin u∈range (⌊H⌋₊+1):=
  fun u hu=>mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
   ((qeJ u).trans (qdJ (r₀.height _ (hv hu))))))
 rw [←sum_fiberwise_of_maps_to hg]
 refine (sum_le_sum (g:=fun _=>exp (2*K+1)*weight l) ?_).trans ?_
 ·intro i _
  exact r₀.qmH ((filter_subset _ V).trans hv) hm hy
   (fun u h=>hr u (mem_filter.mp h).1) (fun u h=>(mem_filter.mp h).2)
 rw [sum_const,card_range,nsmul_eq_mul, ←mul_assoc,Nat.cast_add,Nat.cast_one]
 have:=qbq l
 gcongr
 exact Nat.floor_le r₀.Hpos
lemma qpC (hm:0 < m) (hy:log m≤ Y) :
  ∑ u∈U,fee m u≤ exp (3*K+1):=by
 have hg : ∀ u∈U,rest m u∈U.image (rest m):=fun u h=>mem_image_of_mem _ h
 rw [←sum_fiberwise_of_maps_to hg]
 refine (sum_le_sum (g:=fun l=>(H+1)*exp (2*K+1)*weight l) ?_).trans ?_
 ·intro l _
  exact r₀.quo (filter_subset _ U) hm hy fun u h=>(mem_filter.mp h).2
 rw [←mul_sum]
 have:=r₀.Hpos
 refine (mul_le_mul_of_nonneg_left (qxf _) (by positivity)).trans ?_
 rw [mul_right_comm]
 refine (mul_le_mul_of_nonneg_right r₀.series (exp_pos _).le).trans ?_
 rw [←exp_add]
 exact le_of_eq (congrArg exp (by ring))
end vw
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U:Finset ℂ} {x y t:ℂ} {H J Y K:ℝ} {m:ℕ} {F:qb}
variable {u v:ℂ} {d h:ℝ} {G:qb}
open NumberField qa.qh
open scoped nonZeroDivisors
open qx qa.qr jX
set_option maxHeartbeats 1800000 in
lemma vw.pay (r₀:vw F U H J K Y)
  (hm:0 < m) (hy:log m≤ Y) (hd:0≤ d)
  {A₀:Finset (ℂ × ℂ)} (ha : ∀ x∈A₀,x.1∈U)
  (h : ∀ u∈U, ∀ V:Finset ℂ,V.Nonempty→(∀ v∈V,(u,v)∈A₀) →
   (V.card:ℝ)≤ d*fee m u) :
  (A₀.card:ℝ)≤ d*exp (3*K+1):=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (r₀.qpC hm hy) hd)
 rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=U) (show Set.MapsTo Prod.fst ↑A₀ ↑U from
  fun ⦃x⦄ hx=>ha x hx),Nat.cast_sum,mul_sum]
 refine sum_le_sum fun u hu => ?_
 let G:=A₀.filter fun x=>x.1=u
 have hi:Set.InjOn Prod.snd (G:Set (ℂ × ℂ)):=by
  intro x hx y hy he
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
 change (G.card:ℝ)≤_
 rw [←card_image_of_injOn hi]
 rcases (G.image Prod.snd).eq_empty_or_nonempty with h0|hp
 ·rw [h0,card_empty,Nat.cast_zero]; exact mul_nonneg hd (qiC ..)
 apply h u hu _ hp
 intro v hv
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
 obtain ⟨hx,he⟩:=mem_filter.mp hx
 rwa [←he,Prod.mk.eta]
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {H N X:ℝ} {m:ℕ} {F:qb}
variable {u:ℂ} {b d h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
open qx qa.qr jX
def qah (u:ℂ) (b:ℝ):=max b ((bin u:ℝ)/2)
lemma qwk (hu:qm F u H) (hb:b≤ H):qah u b≤ H:=
 max_le hb (by linarith [qeJ u,qdJ hu,qdG hu])
lemma qlx (hb:10≤ b) (hs : ¬qm F u b) :
  ¬qm F u (qah u b):=by
 intro he
 by_cases h:(bin u:ℝ)/2≤ b
 ·rw [qah,max_eq_left h] at he
  exact hs he
 rw [qah,max_eq_right (le_of_not_ge h)] at he
 linarith [qeJ u,qdJ he]
lemma qly (u:ℂ) (b:ℝ) :
  b/8+(bin u:ℝ)/16≤ qah u b/4:=by
 unfold qah
 linarith [le_max_left b ((bin u:ℝ)/2),le_max_right b ((bin u:ℝ)/2)]
lemma qsj (hz:0≤ X) (hp:0≤ N)
  (hx:X≤ exp (d-b/8-(bin u:ℝ)/16)*N)
  (hc:X*(rest m u:ℝ)^2≤ exp d*N) :
  X≤ exp (d-b/32)*N*fee m u:=by
 have hn:(0:ℝ) < rest m u:=by exact_mod_cast qkT ..
 have he:weight (rest m u)^4=(((rest m u:ℝ)^2)^3)⁻¹:=by
  rw [weight,←Real.rpow_mul_natCast hn.le,←pow_mul]
  norm_num
 apply le_of_pow_le_pow_left₀ (show (4:ℕ)≠0 by decide)
  (mul_nonneg (mul_nonneg (exp_pos _).le hp) (qiC ..))
 rw [fee,mul_pow,mul_pow,mul_pow,he,←mul_assoc]
 rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
 calc
  _=X*(X*(rest m u:ℝ)^2)^3:=by ring
  _≤(exp (d-b/8-(bin u:ℝ)/16)*N)*(exp d*N)^3:=by gcongr
  _=_:=by
   rw [mul_pow,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul]
   rw [mul_mul_mul_comm,mul_right_comm (exp _) (N^4), ←exp_add, ←exp_add]
   congr 1 <;> ring_nf
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P U A:Finset ℂ} {x y t z:ℂ} {H J Y K:ℝ} {k:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a b d h Z:ℝ} {i:ℕ} {G:qb}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace qx
structure Setup (P U:Finset ℂ) (F:qb) (ι:Type) [Fintype ι] [DecidableEq ι]
  (H K a Z b:ℝ) where
 chart:Chart P ι
 pivot:qx.Model F chart.β chart.M a Z
 o:ι
 long:o ∉ short chart.M Z
 k:ℕ
 small:qg.Small P k
 doubling:(k:ℝ)≤ K
 rank:(Fintype.card ι:ℝ)≤ K
 offsets:(chart.A.card:ℝ)≤ exp K
 size:(chart.U.card:ℝ)≤ exp K*P.card
 G:qb
 J:ℝ
 Y:ℝ
 roster:vw G U H J K Y
 height : ∀ u∈U,qm F u H
 level:10≤ b
 cut:b≤ H
 wide:H≤ Z
 enough:21≤ a
 enough':H+9≤ a
 solving:H+(jP F H+(jP F H+5))+1≤ a
 factor:F.degree*jN (Fintype.card ι) a Z≤ Y
 price:qbS F (Fintype.card ι) a Z≤ Y
namespace Setup
variable (q:Setup P U F ι H K a Z b)
def line:=Ray F q.chart.β q.chart.M a Z q.o
def label (x:ℂ):=(q.chart.label x,q.pivot.tag (q.chart.coeff x))
def accepts (d:ℂ × (ι→ F.K)):=
 q.line ∧ ∃ h:je F q.chart.β q.chart.M (jP F H) d.1,
  h.shift.center q.pivot+d.2=0
def paired (x y:ℂ):=q.accepts (q.label x - q.label y)
def fails (z v:ℂ):=
 ∃ x∈rect q.chart.M 4,v=z+form q.chart.β x ∧ ¬q.accepts (z,q.pivot.tag x)
structure vl (z t u v:ℂ):Prop where
 rot:u∈U
 high : ¬qm F u b
 source:v∈P-P
 target:u*v∈P-P
 excluded:q.fails z v
 partner:Rep q.chart.β q.chart.M t (u*v)
lemma vl.rep {q:Setup P U F ι H K a Z b} (h:q.vl z t u v) :
  Rep q.chart.β q.chart.M z v:=by
 obtain ⟨x,hx,he,_⟩:=h.excluded
 exact ⟨x,vh.mp hx,he⟩
include q
lemma K_one:1≤ K:=by
 exact le_trans (by exact_mod_cast q.small.pos:(1:ℝ)≤ q.k) q.doubling
lemma qbW:0≤ H:=q.roster.Hpos
lemma qdd:0≤ Z:=q.qbW.trans q.wide
lemma qeB:0≤ a:=(by norm_num:(0:ℝ)≤21).trans q.enough
lemma quP:jP F H+5≤ a:=by
 have:=q.qbW
 have hs:0≤ jP F H:=by unfold jP qdF; positivity
 linarith [q.solving]
lemma qlS {i:ι} (hi:i ∉ short q.chart.M Z):exp H≤ q.chart.M i:=
 (exp_le_exp.mpr q.wide).trans (le_of_not_gt (mt qdM.mpr hi))
lemma qlz (h:u∈U):exp (qah u b/4)≤ q.chart.M q.o:=by
 refine (exp_le_exp.mpr ?_).trans (q.qlS q.long)
 linarith [qwk (q.height _ h) q.cut,q.qbW]
end Setup
end qx
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P V U A B:Finset ℂ} {g:qc} {x y t z:ℂ} {s:qf} {H K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a b e h Z:ℝ} {i:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace qx
namespace Setup
variable (q:Setup P U F ι H K a Z b) {A₀:Finset (ℂ × ℂ)} {v₀:ι→ F.K}
lemma fixed (hu:u∈U) (hh : ¬qm F u b)
  (hv : ∀ v∈V,q.vl z t u v) :
  (V.card:ℝ)≤ exp (53*K-b/8-(bin u:ℝ)/16)*P.card:=by
 have he:=qff q.small (qeR q.chart q.o)
  (V:=V) (v:=0) (fun v h=>(hv v h).source)
  (fun v h=>by rw [add_zero]; exact (hv v h).target)
  (q.height _ hu).mem (qW (q.roster.unit _ hu))
  (q.level.trans (le_max_left ..)) (q.qlz hu) (qlx q.level hh)
 refine he.trans ?_
 gcongr exp ?_*_
 have hs:=qly u b
 unfold qah at hs
 linarith [q.doubling]
lemma qsA (hr : ¬q.line) (hu:u∈U) (hv : ∀ v∈V,q.vl z t u v) :
  (V.card:ℝ)*(rest q.pivot.qao u:ℝ)^2≤ exp (53*K)*P.card:=by
 have hh:=q.height u hu
 have hw : ∀ i ∉ short q.chart.M Z,den u≤ q.chart.M i:=by
  intro i hi
  exact_mod_cast (qcm hh).2.trans (q.qlS hi)
 have he:=q.pivot.packing q.long (q.chart.proper.nonzero q.o) hr hh q.enough'
  (ju u) (qds hh) hw (fun n=>q.pivot.vo hh)
  (fun v h=>⟨(hv v h).rep,(hv v h).partner⟩ : ∀ v∈V,
   Rep q.chart.β q.chart.M z v∧Rep q.chart.β q.chart.M t (u*v))
 have hs:=qkO q.chart.proper (by decide:0 < 5)
 have he':(V.card:ℝ)*(rest q.pivot.qao u:ℝ)^2≤(rect q.chart.M 5).card:=
  by exact_mod_cast he
 refine he'.trans (hs.trans ((mul_le_mul_of_nonneg_left q.size (exp_pos _).le).trans ?_))
 rw [←mul_assoc,←exp_add]
 gcongr
 norm_num; linarith [q.rank,q.K_one]
lemma qrK (hr : ¬q.line)
  (ha : ∀ x∈A₀,q.vl z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 have hm:=q.pivot.qmA
 have hy:=(log_le_iff_le_exp (by exact_mod_cast hm)).mpr
  ((q.pivot.qmz q.qeB q.qdd).trans (exp_le_exp.mpr q.factor))
 refine (q.roster.pay hm hy (by positivity:0≤ exp (53*K-b/32)*P.card)
  (fun x h=>(ha x h).rot) ?_).trans ?_
 ·intro u hu V hn hv
  obtain ⟨v,hv'⟩:=hn
  exact qsj (Nat.cast_nonneg _) (Nat.cast_nonneg _)
   (q.fixed hu (ha _ (hv _ hv')).high (fun v h=>ha _ (hv _ h)))
   (q.qsA hr hu (fun v h=>ha _ (hv _ h)))
 rw [mul_right_comm,←exp_add]
 gcongr
 linarith [q.K_one]
set_option maxHeartbeats 1800000 in
lemma qua
  (s₀:Shift F q.chart.β q.chart.M (jP F H) z)
  (t₀:Shift F q.chart.β q.chart.M (jP F H) t)
  (hn:v₀≠0)
  (ha : ∀ x∈A₀,q.vl z t x.1 x.2∧s₀.Has q.pivot v₀ x.2) :
  (A₀.card:ℝ)≤ exp (160*K-b/32)*q.pivot.pieces.card:=by
 rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
 ·simp; positivity
 obtain ⟨m,hm,hM,hc⟩:=s₀.qnP t₀ q.pivot q.qeB q.qdd
  (by linarith [q.solving,q.qbW]) hn (ha x hx).2
 have hy:=(log_le_iff_le_exp (by exact_mod_cast hm)).mpr
  (hM.trans (exp_le_exp.mpr q.price))
 refine (q.roster.pay hm hy (by positivity:0≤ exp (150*K-b/32)*q.pivot.pieces.card)
  (fun x h=>(ha x h).1.rot) ?_).trans ?_
 ·intro u hu V hv hg
  obtain ⟨v,hv⟩:=hv
  obtain ⟨he,hf⟩:=ha (u,v) (hg v hv)
  have hl:=q.height u hu
  have h₁:=hc u _ (s₀.partners t₀ q.pivot hl q.solving hf he.partner)
  have h₂:=qun (qib hl h₁)
  rw [fee,h₂,weight,Nat.cast_one,Real.one_rpow,mul_one,mul_right_comm,←exp_add]
  have hh:=s₀.overlap q.pivot q.long q.chart.proper q.enough
   (by linarith [q.solving]) hl (qW (q.roster.unit _ hu))
   (q.level.trans (le_max_left ..)) (q.qlz hu) (qlx q.level he.high)
   (fun v h=>⟨(ha (u,v) (hg v h)).2,(ha (u,v) (hg v h)).1.partner⟩) t₀
  refine hh.trans ?_
  gcongr exp ?_*_
  have hs:=qly u b
  unfold qah at hs
  linarith [q.rank,q.K_one,q.level,Nat.cast_nonneg (α:=ℝ) (bin u)]
 rw [mul_right_comm,←exp_add]
 gcongr
 linarith [q.K_one]
set_option maxHeartbeats 1800000 in
lemma qub (hl:q.line)
  (ht:Twin F q.chart.β q.chart.M H z t)
  (ha : ∀ x∈A₀,q.vl z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 obtain ⟨hz,ht⟩:=ht.solve
 let s₀:=hz.shift
 let t₀:=ht.shift
 choose! f hf hv he using fun x h=>(ha x h).excluded
 have h1 : ∀ x∈A₀,q.pivot.tag (f x)∈q.pivot.tags:=
  fun x h=>q.pivot.qgT (hf x h)
 refine (qw.jL (f:=fun x=>q.pivot.tag (f x)) h1 le_rfl
  (by positivity:0≤ exp (160*K-b/32)*q.pivot.pieces.card) ?_).trans ?_
 ·intro A hA hh
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  ·simp; positivity
  have hn:s₀.point q.pivot (f x)≠0:=
   fun e=>he x (hA hx) ⟨hl,hz,e⟩
  apply q.qua s₀ t₀ hn
  intro y hy
  exact ⟨ha y (hA hy),f y,vh.mp (hf y (hA hy)),hv y (hA hy),
   congrArg (s₀.center q.pivot + ·) (hh y hy x hx)⟩
 rw [mul_left_comm]
 have h2:=(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card q.pivot.qkx))
  (Nat.cast_nonneg (α:=ℝ) q.pivot.tags.card)).trans (q.pivot.qkv q.enough q.chart.proper)
 refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left q.size
  (exp_pos _).le)) (exp_pos _).le).trans ?_
 rw [←mul_assoc,←mul_assoc,←exp_add,←exp_add]
 gcongr
 linarith [q.rank,q.K_one]
set_option maxHeartbeats 1800000 in
lemma quZ (ht : ¬Twin F q.chart.β q.chart.M H z t)
  (ha : ∀ x∈A₀,q.vl z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
 ·simp; positivity
 have hw : ∀ y∈A₀,qce F q.chart.β q.chart.M H z t y.1:=
  fun y hy=>⟨q.height _ (ha y hy).rot,y.2,(ha y hy).rep,(ha y hy).partner⟩
 have he : ∀ y∈A₀,y.1=x.1:=
  fun y hy=>Classical.byContradiction fun h=>ht ⟨y.1,x.1,h,hw y hy,hw x hx⟩
 have hi:Set.InjOn Prod.snd (A₀:Set (ℂ × ℂ)):=
  fun y hy v hv h=>Prod.ext ((he y hy).trans (he v hv).symm) h
 rw [←card_image_of_injOn hi]
 refine (q.fixed (ha _ hx).rot (ha _ hx).high (z:=z) (t:=t) ?_).trans ?_
 ·intro v hv
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
  rw [←he y hy]
  exact ha y hy
 gcongr exp ?_*_
 linarith [q.K_one,q.level,Nat.cast_nonneg (α:=ℝ) (bin x.1)]
lemma rejected (ha : ∀ x∈A₀,q.vl z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 by_cases hl:q.line
 ·by_cases ht:Twin F q.chart.β q.chart.M H z t
  ·exact q.qub hl ht ha
  exact q.quZ ht ha
 exact q.qrK hl ha
def change (s:qf):=q.chart.label s.2-q.chart.label s.1
def diff (s:qf):=q.chart.coeff s.2-q.chart.coeff s.1
lemma qkf (h:s∈P ×ˢ P):q.change s∈q.chart.A-q.chart.A:=
 mem_sub.mpr ⟨_,q.chart.mem _ (mem_product.mp h).2,_,q.chart.mem _ (mem_product.mp h).1,rfl⟩
lemma qke:((q.chart.A-q.chart.A).card:ℝ)≤ exp (2*K):=by
 rw [two_mul,exp_add]
 have hh:((q.chart.A-q.chart.A).card:ℝ)≤(q.chart.A.card:ℝ)*q.chart.A.card:=
  by exact_mod_cast card_sub_le
 exact hh.trans (mul_self_le_mul_self (Nat.cast_nonneg _) q.offsets)
lemma qfe (h:s∈P ×ˢ P):q.diff s∈rect q.chart.M 4:=by
 apply vh.mpr
 intro i
 rw [diff,Pi.sub_apply,Int.cast_sub]
 refine (abs_sub _ _).trans ?_
 linarith [q.chart.bound _ (mem_product.mp h).1 i,q.chart.bound _ (mem_product.mp h).2 i]
lemma qeP (h:s∈P ×ˢ P) :
  vec s=q.change s+form q.chart.β (q.diff s):=by
 rw [change,diff,qat,vec]
 linear_combination q.chart.value _ (mem_product.mp h).2 - q.chart.value _ (mem_product.mp h).1
lemma labels (s:qf) :
  q.label s.2 - q.label s.1=(q.change s,q.pivot.tag (q.diff s)):=by
 rw [diff,Pivot.qgS]
 rfl
lemma qsP (h:s∈P ×ˢ P) (hp:q.paired s.2 s.1):q.pivot.Good (vec s):=by
 rw [paired,q.labels] at hp
 obtain ⟨hl,he,he'⟩:=hp
 rw [q.qeP h]
 exact he.shift.good q.pivot q.quP (vh.mp (q.qfe h)) he'
lemma qsu (h:s∈P ×ˢ P) (hp : ¬q.paired s.2 s.1) :
  q.fails (q.change s) (vec s):=by
 rw [paired,q.labels] at hp
 exact ⟨_,q.qfe h,q.qeP h,hp⟩
def counted (u v:ℂ):=∃ z∈q.chart.A-q.chart.A, ∃ t∈q.chart.A-q.chart.A,q.vl z t u v
lemma qpm (h : ∀ x∈A₀,q.counted x.1 x.2) :
  (A₀.card:ℝ)≤ exp (204*K-b/32)*P.card:=by
 choose! f hf g hg he using show ∀ x∈A₀,
  ∃ z∈q.chart.A-q.chart.A, ∃ t∈q.chart.A-q.chart.A,q.vl z t x.1 x.2 from h
 refine (qw.jL hf q.qke
  (by positivity:0≤ exp (2*K)*(exp (200*K-b/32)*P.card)) ?_).trans ?_
 ·intro B hB hh
  refine qw.jL (f:=g) (fun x hx=>hg x (hB hx)) q.qke (by positivity) ?_
  intro A hA hi
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  ·simp; positivity
  apply q.rejected (z:=f x) (t:=g x)
  intro y hy
  rw [hh _ (hA hx) _ (hA hy),hi _ hx _ hy]
  exact he y (hB (hA hy))
 rw [←mul_assoc,←mul_assoc,←exp_add,←exp_add]
 exact le_of_eq (by ring_nf)
lemma register {s':qf} (hs:s∈P ×ˢ P) (ht:s'∈P ×ˢ P)
  (hu:u∈U) (hh : ¬qm F u b) (he:u*vec s=vec s')
  (hp : ¬q.paired s.2 s.1):q.counted u (vec s):=by
 refine ⟨_,q.qkf hs,_,q.qkf ht,hu,hh,?_,?_,q.qsu hs hp,?_⟩
 ·exact mem_sub.mpr ⟨_,(mem_product.mp hs).2,_,(mem_product.mp hs).1,rfl⟩
 ·rw [he]
  exact mem_sub.mpr ⟨_,(mem_product.mp ht).2,_,(mem_product.mp ht).1,rfl⟩
 rw [he]
 exact ⟨_,vh.mp (q.qfe ht),q.qeP ht⟩
end Setup
end qx
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P Q A B:Finset ℂ} {D E:Finset qf} {x y t:ℂ} {s:qf} {c:qn} {C X:ℝ}
variable {h δ:ℝ} {i:ℕ}
namespace qz
variable {ω ε:ℝ} {α:Type} [DecidableEq α] {f:ℂ→α} {R₀:α→ℂ→ Prop} {I₀:Finset α}
variable {S₁ S₂:Finset qf}
def hits (D E:Finset qf):ℝ:=(D ∩ E).card
def Upper (P:Finset ℂ) (D:Finset qf) (ω C ε:ℝ):=
 ∀ A⊆P, ∀ B⊆P,
  hits D (A ×ˢ B)≤ω*(C*A.card*B.card+ε*P.card*(A.card+B.card))
def Lower (P:Finset ℂ) (D:Finset qf) (ω c ε:ℝ):=
 ∀ A⊆P, ∀ B⊆P,
  ω*(c*A.card*B.card)≤ hits D (A ×ˢ B)+ω*(ε*P.card*(A.card+B.card))
lemma qiW (D:Finset qf) (h:S₁⊆S₂):hits D S₁≤ hits D S₂:=
 Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) h))
lemma qqj (h:D⊆E):hits D E=D.card:=by rw [hits,inter_eq_left.mpr h]
def block (A:Finset ℂ) (f:ℂ→α) (i:α):=A.filter fun x=>f x=i
def target (B:Finset ℂ) (R₀:α→ℂ→ Prop) (i:α):=B.filter (R₀ i)
def graph (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop):=
 (A ×ˢ B).filter fun s=>R₀ (f s.1) s.2
lemma vE:s∈graph A B f R₀ ↔ (s.1∈A∧s.2∈B)∧R₀ (f s.1) s.2:=
 mem_filter.trans (and_congr_left' mem_product)
lemma qhw (A:Finset ℂ) (f:ℂ→α) (i:α):block A f i⊆A:=filter_subset ..
lemma qlw (B:Finset ℂ) (R₀:α→ℂ→ Prop) (i:α):target B R₀ i⊆B:=filter_subset ..
lemma qiO (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) (i:α) :
  (graph A B f R₀).filter (fun s=>f s.1=i)=block A f i ×ˢ target B R₀ i:=by
 ext s
 simp only [mem_filter,vE,mem_product,block,target]
 grind
lemma qgQ (h : ∀ x∈A,f x∈I₀) :
  ∑ i∈I₀,((block A f i).card:ℝ)=A.card:=by
 unfold block
 exact_mod_cast (card_eq_sum_card_fiberwise (f:=f) (t:=I₀)
  (show Set.MapsTo f ↑A ↑I₀ from fun _ hx=>h _ hx)).symm
lemma qfy (h : ∀ x∈A,f x∈I₀) (B:Finset ℂ) (R₀:α→ℂ→ Prop) :
  ((graph A B f R₀).card:ℝ) =
   ∑ i∈I₀,((block A f i).card:ℝ)*(target B R₀ i).card:=by
 have he:Set.MapsTo (fun s:qf=>f s.1) ↑(graph A B f R₀) ↑I₀:=
  fun _ hs=>h _ (vE.mp hs).1.1
 rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
 exact sum_congr rfl fun i _=>by rw [qiO,card_product,Nat.cast_mul]
lemma qiP (h : ∀ x∈A,f x∈I₀) (D:Finset qf) (B:Finset ℂ)
  (R₀:α→ℂ→ Prop) :
  hits D (graph A B f R₀) =
   ∑ i∈I₀,hits D (block A f i ×ˢ target B R₀ i):=by
 have he:Set.MapsTo (fun s:qf=>f s.1) ↑(D ∩ graph A B f R₀) ↑I₀:=
  fun _ hs=>h _ (vE.mp (mem_inter.mp hs).2).1.1
 rw [hits,card_eq_sum_card_fiberwise he,Nat.cast_sum]
 refine sum_congr rfl fun i _ => ?_
 rw [hits,←qiO]
 congr 2
 ext s; simp; tauto
end qz
namespace qz
variable {ω ε:ℝ} {α:Type} [DecidableEq α] {f:ℂ→α} {R₀:α→ℂ→ Prop} {I₀:Finset α}
def rows (B:Finset ℂ) (I₀:Finset α) (R₀:α→ℂ→ Prop):=
 ∑ i∈I₀,((target B R₀ i).card:ℝ)
lemma qkW (h : ∀ y∈B,((I₀.filter (fun i=>R₀ i y)).card:ℝ)≤ X) :
  rows B I₀ R₀≤ X*B.card:=by
 have he:rows B I₀ R₀ = ∑ y∈B,((I₀.filter (fun i=>R₀ i y)).card:ℝ):=by
  simp only [rows,target,←sum_boole]
  rw [sum_comm]
 rw [he]
 refine (sum_le_sum h).trans ?_
 rw [sum_const,nsmul_eq_mul,mul_comm]
lemma qkX (B:Finset ℂ) (I₀:Finset α) (R₀:α→ℂ→ Prop) :
  rows B I₀ R₀≤ I₀.card*(B.card:ℝ):=
 qkW fun _ _=>Nat.cast_le.mpr (card_filter_le ..)
lemma Upper.qdA (hu:Upper P D ω C ε)
  (ha:A⊆P) (hb:B⊆P) (h : ∀ x∈A,f x∈I₀) (R₀:α→ℂ→ Prop) :
  hits D (graph A B f R₀)≤ω*(C*(graph A B f R₀).card +
   ε*P.card*(A.card+rows B I₀ R₀)):=by
 rw [qiP h]
 refine (sum_le_sum (fun i _=>hu _ ((qhw A f i).trans ha)
  _ ((qlw B R₀ i).trans hb))).trans ?_
 simp only [←mul_sum,sum_add_distrib,mul_assoc C]
 rw [qgQ h,qfy h]
 exact le_rfl
lemma Lower.qdA (hu:Lower P D ω C ε)
  (ha:A⊆P) (hb:B⊆P) (h : ∀ x∈A,f x∈I₀) (R₀:α→ℂ→ Prop) :
  ω*(C*(graph A B f R₀).card)≤ hits D (graph A B f R₀) +
   ω*(ε*P.card*(A.card+rows B I₀ R₀)):=by
 have he:=sum_le_sum (s:=I₀) (fun i _=>hu _ ((qhw A f i).trans ha)
  _ ((qlw B R₀ i).trans hb))
 simp only [←mul_sum,sum_add_distrib,mul_assoc C] at he
 rw [qgQ h] at he
 rw [qfy h,qiP h]
 exact he
end qz
namespace qz
variable {α:Type} [DecidableEq α] {f:ℂ→α} {R₀:α→ℂ→ Prop} {I₀:Finset α}
variable {i₀:α}
def light (P:Finset ℂ) (f:ℂ→α) (δ:ℝ):=
 P.filter fun x=>((block P f (f x)).card:ℝ)≤δ*P.card
lemma qcA (P:Finset ℂ) (f:ℂ→α) (δ:ℝ):light P f δ⊆P:=filter_subset ..
lemma qrb (hδ:0≤δ) (P:Finset ℂ) (f:ℂ→α) (i:α) :
  ((block (light P f δ) f i).card:ℝ)≤δ*P.card:=by
 rcases (block (light P f δ) f i).eq_empty_or_nonempty with he|⟨x,hx⟩
 ·rw [he,card_empty,Nat.cast_zero]; positivity
 obtain ⟨hx',rfl⟩:=mem_filter.mp hx
 exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (qcA ..)))).trans
  (mem_filter.mp hx').2
lemma qqZ (hδ:0≤δ) (P:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  ((graph (light P f δ) P f R₀).card:ℝ)≤δ*P.card*rows P (P.image f) R₀:=by
 rw [qfy (I₀:=P.image f) (fun x h=>mem_image_of_mem _ (qcA _ _ _ h)),rows,mul_sum]
 exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (qrb hδ ..) (Nat.cast_nonneg _)
lemma qqd (hi:i₀∈(P \ light P f δ).image f) :
  δ*P.card≤((block (P \ light P f δ) f i₀).card:ℝ):=by
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
 obtain ⟨hx,hn⟩:=mem_sdiff.mp hx
 have hh : ¬ ((block P f (f x)).card:ℝ)≤δ*P.card:=fun h=>hn (mem_filter.mpr ⟨hx,h⟩)
 refine (le_of_not_ge hh).trans (Nat.cast_le.mpr (card_le_card ?_))
 intro y hy
 obtain ⟨hy,he⟩:=mem_filter.mp hy
 refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,?_⟩,he⟩
 intro h
 exact hh (by simpa [he] using (mem_filter.mp h).2)
lemma qqe (hδ:0≤δ) (P:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  δ*(((P \ light P f δ).card:ℝ)+rows P ((P \ light P f δ).image f) R₀) ≤
   (δ+1)*P.card:=by
 let A:=P \ light P f δ
 have he:(((A.image f).card:ℝ))*(δ*P.card)≤ A.card:=by
  have hf:=qgQ (A:=A) (f:=f) (I₀:=A.image f)
   (fun x hx=>mem_image_of_mem _ hx)
  have hg:=sum_le_sum (s:=A.image f) (fun i hi=>qqd hi)
  rwa [sum_const,nsmul_eq_mul,hf] at hg
 have ha:(A.card:ℝ)≤ P.card:=Nat.cast_le.mpr (card_le_card sdiff_subset)
 have hr:=mul_le_mul_of_nonneg_left (qkX P (A.image f) R₀) hδ
 change δ*((A.card:ℝ)+_)≤_
 nlinarith [mul_le_mul_of_nonneg_left ha hδ]
end qz
namespace qz
variable {ω ε c₀:ℝ} {α:Type} [DecidableEq α] {f:ℂ→α} {R₀:α→ℂ→ Prop} {I₀:Finset α}
def jB (R₀:α→ℂ→ Prop) (i:α) (y:ℂ):=¬R₀ i y
lemma qfz (ha:A⊆P) (hb:B⊆Q) :
  graph A B f R₀⊆graph P Q f R₀:=by
 intro s hs
 obtain ⟨⟨hx,hy⟩,he⟩:=vE.mp hs
 exact vE.mpr ⟨⟨ha hx,hb hy⟩,he⟩
lemma qiQ (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  graph A B f (jB R₀)=(A ×ˢ B) \ graph A B f R₀:=by
 ext s
 simp only [Finset.mem_sdiff,mem_product,vE,jB]; tauto
lemma qpW (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  ((graph A B f R₀).card:ℝ)+(graph A B f (jB R₀)).card=A.card*(B.card:ℝ):=by
 have hh:graph A B f R₀⊆A ×ˢ B:=filter_subset ..
 rw [qiQ, ←Nat.cast_add,Nat.add_comm,card_sdiff_add_card_eq_card hh,card_product,Nat.cast_mul]
lemma qiX (D:Finset qf) (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  hits D (A ×ˢ B)=hits D (graph A B f R₀)+hits D (graph A B f (jB R₀)):=by
 have hh:D ∩ graph A B f R₀⊆D ∩ (A ×ˢ B):=
  inter_subset_inter (Subset.refl _) (filter_subset ..)
 have he:D ∩ graph A B f (jB R₀)=(D ∩ (A ×ˢ B)) \ (D ∩ graph A B f R₀):=by
  ext s; rw [qiQ]; simp only [Finset.mem_sdiff,mem_inter]; tauto
 unfold hits
 rw [he, ←Nat.cast_add,Nat.add_comm,card_sdiff_add_card_eq_card hh]
lemma qqa (ha:A⊆P) (B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  ((graph P B f R₀).card:ℝ)=(graph A B f R₀).card+((graph (P \ A) B f R₀).card:ℝ):=by
 have he:graph (P \ A) B f R₀=graph P B f R₀ \ graph A B f R₀:=by
  ext s; simp only [vE,Finset.mem_sdiff]; tauto
 rw [he,←Nat.cast_add,Nat.add_comm,card_sdiff_add_card_eq_card
  (qfz ha (Subset.refl _))]
lemma qpX (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  ((graph A B f R₀).card:ℝ)≤ A.card*(B.card:ℝ):=by
 rw [←Nat.cast_mul,←card_product]
 exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
lemma Upper.subgraph (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε)
  (ha:A⊆P) (hr:rows P (P.image f) R₀≤ X*P.card) :
  hits D (graph A P f R₀)≤ω*(C*(graph A P f R₀).card+ε*(1+X)*(P.card:ℝ)^2):=by
 refine (hu.qdA ha (Subset.refl P) (fun x hx=>mem_image_of_mem f (ha hx)) R₀).trans ?_
 have he:=add_le_add (Nat.cast_le.mpr (card_le_card ha):(A.card:ℝ)≤ P.card) hr
 apply mul_le_mul_of_nonneg_left _ hω
 apply add_le_add le_rfl
 exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))
lemma Upper.light (hu:Upper P D ω C (δ*δ)) (hω:0≤ω)
  (hc:0≤ C) (hδ:0≤δ) (hd:δ≤1) (hx:0≤ X)
  (hr:rows P (P.image f) R₀≤ X*P.card) :
  hits D (graph (light P f δ) P f R₀)≤ω*(δ*(C*X+(1+X))*(P.card:ℝ)^2):=by
 have he:=(qqZ hδ P f R₀).trans (mul_le_mul_of_nonneg_left hr (by positivity))
 refine (hu.subgraph hω (by positivity) (qcA ..) hr).trans ?_
 apply mul_le_mul_of_nonneg_left _ hω
 refine (add_le_add (mul_le_mul_of_nonneg_left he hc)
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (mul_le_of_le_one_right hδ hd) (by positivity:0≤1+X))
    (sq_nonneg (P.card:ℝ)))).trans ?_
 exact le_of_eq (by ring)
set_option maxHeartbeats 1800000 in
lemma qfN (hu:Upper P D ω C (δ*δ)) (hl:Lower P D ω c₀ (δ*δ))
  (hω:0≤ω) (hc:0≤ C) (hc₀:0≤ c₀) (hδ:0≤δ) (hd:δ≤1)
  (hx:0≤ X) (hr:rows P (P.image f) R₀≤ X*P.card) :
  ω*(c₀*(graph (light P f δ) P f (jB R₀)).card) ≤
   hits D (graph P P f (jB R₀))+ω*(δ*(C*X+(1+X)+2)*(P.card:ℝ)^2):=by
 have ha:=qcA P f δ
 have hp:=hl _ ha P (Subset.refl _)
 rw [qiX _ _ _ f R₀] at hp
 have h1:=hu.light hω hc hδ hd hx hr
 have h2:=qiW D (qfz (f:=f) (R₀:=jB R₀) ha (Subset.refl P))
 have h3:ω*(δ*δ*P.card*((light P f δ).card+(P.card:ℝ))) ≤
   ω*(δ*P.card*((P.card:ℝ)+P.card)):=by
  have hδ':=mul_le_of_le_one_right hδ hd
  have ha':((light P f δ).card:ℝ)≤ P.card:=Nat.cast_le.mpr (card_le_card ha)
  gcongr
 have h4:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (qpX (light P f δ) P f (jB R₀)) hc₀) hω
 linarith only [hp,h1,h2,h3,h4]
lemma Lower.heavy (hl:Lower P D ω c₀ (δ*δ))
  (hω:0≤ω) (hδ:0≤δ) (hd:δ≤1) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  ω*(c₀*(graph (P \ light P f δ) P f R₀).card) ≤
   hits D (graph P P f R₀)+ω*(δ*2*(P.card:ℝ)^2):=by
 let A:=P \ light P f δ
 have ha:A⊆P:=sdiff_subset
 have he:=hl.qdA ha (Subset.refl _) (I₀:=A.image f)
  (fun x hx=>mem_image_of_mem _ hx) R₀
 refine he.trans (add_le_add (qiW _ (qfz ha (Subset.refl _))) ?_)
 apply mul_le_mul_of_nonneg_left _ hω
 have hh:(δ+1)*(P.card:ℝ)≤2*P.card:=by gcongr; linarith
 have h:=mul_le_mul_of_nonneg_left ((qqe hδ P f R₀).trans hh)
  (by positivity:0≤δ*P.card)
 unfold A
 linarith only [h]
lemma qpY (hu:Upper P D ω C (δ*δ)) (hl:Lower P D ω c₀ (δ*δ))
  (hω:0≤ω) (hc:0≤ C) (hc₀:0≤ c₀) (hδ:0≤δ) (hd:δ≤1)
  (hx:0≤ X) (hr:rows P (P.image f) R₀≤ X*P.card) :
  ω*(c₀*(graph P P f (jB R₀)).card) ≤
   2*hits D (graph P P f (jB R₀))+ω*(δ*(C*X+X+5)*(P.card:ℝ)^2):=by
 have h1:=qfN hu hl hω hc hc₀ hδ hd hx hr
 have h2:=hl.heavy hω hδ hd f (jB R₀)
 rw [qqa (qcA P f δ)]
 linarith only [h1,h2]
lemma Upper.fine (hu:Upper P D ω C ε)
  (hω:0≤ω) (hε:0≤ε) (ha:A⊆P) (R₀:α→ℂ→ Prop)
  (hf:((P.image f).card:ℝ)≤ X) :
  hits D (graph A A f R₀)≤ω*(C*(graph A A f R₀).card +
   ε*(1+X)*P.card*A.card):=by
 refine (hu.qdA ha ha (fun x hx=>mem_image_of_mem f (ha hx)) R₀).trans ?_
 apply mul_le_mul_of_nonneg_left _ hω
 apply add_le_add le_rfl
 have he:=(qkX A (P.image f) R₀).trans
  (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))
 refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)).trans ?_
 exact le_of_eq (by ring)
end qz
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P Q U A:Finset ℂ} {D E:Finset qf} {x y t z:ℂ} {s:qf} {C H X K:ℝ} {k:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u v w:ℂ} {a b h δ ρ Z T:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace qx
namespace Setup
variable (q:Setup P U F ι H K a Z b)
open qz
variable {ω ε c₀:ℝ}
def connect (i:ℂ × (ι→ F.K)) (y:ℂ):=q.accepts (q.label y-i)
def links:=graph P P q.label q.connect
def holes:=graph P P q.label (jB q.connect)
def missing (A:Finset ℂ):=graph A A q.label (jB q.connect)
lemma qdL:s∈q.links ↔ (s.1∈P∧s.2∈P)∧q.paired s.2 s.1:=vE
lemma qfT:s∈q.missing A ↔ (s.1∈A∧s.2∈A) ∧ ¬q.paired s.2 s.1:=vE
lemma qsd:s∈q.holes ↔ (s.1∈P∧s.2∈P) ∧ ¬q.paired s.2 s.1:=vE
lemma qrg:(q.links.card:ℝ)+q.holes.card=(P.card:ℝ)^2:=by
 rw [sq]; exact qpW ..
lemma qiV (h:D⊆P ×ˢ P):hits D q.links+hits D q.holes=D.card:=
 (qiX D P P q.label q.connect).symm.trans (qqj h)
lemma qmf {i j:ℂ × (ι→ F.K)} (hi:q.accepts i) (hj:q.accepts j)
  (he:i.1=j.1):i=j:=by
 rcases i with ⟨u,v⟩; rcases j with ⟨w,x⟩
 change u=w at he; subst w
 obtain ⟨_,hi,he⟩:=hi
 obtain ⟨_,hj,he'⟩:=hj
 have hh:v=x:=add_left_cancel (he.trans he'.symm)
 exact Prod.ext rfl hh
lemma quA:rows P (P.image q.label) q.connect≤ exp K*P.card:=by
 refine qkW fun y _=>le_trans (Nat.cast_le.mpr ?_) q.offsets
 refine card_le_card_of_injOn Prod.fst ?_ ?_
 ·intro i hi
  obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_filter.mp hi).1
  exact q.chart.mem _ hx
 intro i hi j hj he
 have h:q.label y-i=q.label y-j:=q.qmf
  (mem_filter.mp hi).2 (mem_filter.mp hj).2 (by simp [he])
 exact sub_right_inj.mp h
lemma qog (hu:Upper P D ω C (δ*δ)) (hl:Lower P D ω c₀ (δ*δ))
  (hω:0≤ω) (hc:0≤ C) (hc₀:0≤ c₀) (hδ:0≤δ) (hd:δ≤1) :
  ω*(c₀*q.holes.card)≤2*hits D q.holes+ω*(δ*(C*exp K+exp K+5)*(P.card:ℝ)^2):=
 qpY hu hl hω hc hc₀ hδ hd (exp_pos _).le q.quA
def vF (K Z:ℝ):=K+K*(Z+7)
def codes (ι:Type) [Fintype ι] [DecidableEq ι] (Z:ℝ):=
 Fintype.piFinset (fun _:ι=>interval ⌈2*exp Z⌉₊)
lemma quT (hx:x∈P) :
  q.pivot.tag (q.chart.coeff x)∈(codes ι Z).image q.pivot.tag:=by
 let y:=mask ℤ (short q.chart.M Z) (q.chart.coeff x)
 have he:ints F y=mask F.K (short q.chart.M Z) (ints F (q.chart.coeff x)):=by
  ext i
  by_cases hi:i∈short q.chart.M Z <;> simp [y,mask,ints,hi]
 refine mem_image.mpr ⟨y,?_,by rw [Pivot.tag,he,Pivot.qgp]; rfl⟩
 apply Fintype.mem_piFinset.mpr
 intro i
 apply qcz
 by_cases hi:i∈short q.chart.M Z
 ·simpa [y,mask,hi] using (q.chart.bound _ hx i).trans
   (mul_le_mul_of_nonneg_left (qdM.mp hi).le (by norm_num:(0:ℝ)≤2))
 simp [y,mask,hi]; positivity
lemma qqL:((P.image q.label).card:ℝ)≤ exp (vF K Z):=by
 have h:P.image q.label⊆q.chart.A ×ˢ (codes ι Z).image q.pivot.tag:=by
  intro i hi
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
  exact mem_product.mpr ⟨q.chart.mem _ hx,q.quT hx⟩
 refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
 rw [card_product,Nat.cast_mul,vF,exp_add]
 apply mul_le_mul q.offsets _ (Nat.cast_nonneg _) (exp_pos _).le
 apply (Nat.cast_le.mpr card_image_le).trans
 rw [codes,Fintype.card_piFinset,prod_const,card_univ,qcy,Nat.cast_pow]
 push_cast
 have hz:=q.qdd
 have hi:2*(⌈2*exp Z⌉₊:ℝ)+1≤ exp (Z+7):=by
  rw [exp_add]
  have he:=Nat.ceil_lt_add_one (by positivity:0≤2*exp Z)
  nlinarith [one_le_exp hz,add_one_le_exp 7]
 refine (pow_le_pow_left₀ (by positivity) hi _).trans ?_
 rw [←exp_nat_mul]
 gcongr
 exact q.rank
lemma qoj (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (ha:A⊆P) :
  hits D (q.missing A)≤ω*(C*(q.missing A).card +
   ε*(1+exp (vF K Z))*P.card*A.card):=
 hu.fine hω hε ha (jB q.connect) q.qqL
set_option maxHeartbeats 1800000 in
lemma qrL (hρ:0 < ρ) (hl:ρ*(P.card:ℝ)^2≤ q.links.card) :
  q.line ∧ ∃ Q⊆P,ρ*P.card≤ Q.card ∧ ∃ t, ∀ z∈Q,q.pivot.Good (z-t):=by
 have hn:(0:ℝ) < P.card:=by exact_mod_cast q.small.nonempty.card_pos
 have he : ∀ s∈q.links,s.1∈P:=fun _ hs=>(q.qdL.mp hs).1.1
 obtain ⟨E,hE,hc,hf⟩:=qw.qkB (f:=Prod.fst) he hn le_rfl
  (mul_pos hρ hn).le (by rw [mul_assoc, ←sq]; exact hl)
 have h0:(0:ℝ) < E.card:=lt_of_lt_of_le (mul_pos hρ hn) hc
 obtain ⟨s,hs⟩:=card_pos.mp (by exact_mod_cast h0:0 < E.card)
 have hi:Set.InjOn Prod.snd (E:Set qf):=
  fun _ h _ h' h''=>Prod.ext (hf _ h _ h') h''
 refine ⟨(q.qdL.mp (hE hs)).2.1,E.image Prod.snd,?_,?_,s.1,?_⟩
 ·intro y hy
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
  exact (q.qdL.mp (hE hx)).1.2
 ·rwa [card_image_of_injOn hi]
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
 obtain ⟨hm,hp⟩:=q.qdL.mp (hE hx)
 rw [hf s hs x hx]
 exact q.qsP (mem_product.mpr hm) hp
lemma box (hρ:0 < ρ) (hl:ρ*(P.card:ℝ)^2≤ q.links.card)
  (hs:vx P U F H X) (hx:0≤ X)
  (ht:(Fintype.card ι:ℝ)*F.degree+1≤ exp (qX (Fintype.card ι) a Z))
  (hd:jD F (F.degree*H)≤ T) (hT:a≤ T)
  (hq:exp (rayPrice F (Fintype.card ι) q.k H X a Z)≤ρ*exp T) :
  ∃ Q⊆P,ρ*P.card≤ Q.card∧Nonempty (qak Q F T):=by
 obtain ⟨hr,Q,hQ,hc,t,hw⟩:=q.qrL hρ hl
 refine ⟨Q,hQ,hc,qtO q.chart q.pivot hr q.long hs q.small q.qbW hx q.qeB
  q.qdd ht hd hT ?_ hw⟩
 exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans
  (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc (exp_pos _).le)
end Setup
end qx
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P U:Finset ℂ} {D:Finset qf} {S:Finset qn} {g:qc} {x y t z:ℂ} {s:qf} {c:qn} {N:ℝ} {k:ℕ}
variable {u v w:ℂ} {a d h T:ℝ}
open qz
variable {Γ:Finset qc} {V₀:qc→ Finset qf}
abbrev qaK:=(_:qc) × qf
def feature (x:qaK):=(x.1.u,vec x.2)
def matched (x:qaK):=(x.2.1,x.1.act x.2.1)
lemma identify (x y:qaK) (he:feature x=feature y) (hm:matched x=matched y) :
  x=y:=by
 rcases x with ⟨⟨u,v⟩,x,y₁⟩
 rcases y with ⟨⟨w,t⟩,z,a⟩
 simp only [feature,matched,act,vec,Prod.mk.injEq] at he hm
 obtain ⟨rfl,he⟩:=he
 obtain ⟨rfl,hm⟩:=hm
 rw [add_right_inj] at hm
 rw [sub_left_inj] at he
 subst a; subst t; rfl
lemma qfk (hs : ∀ g∈Γ, ∀ s∈V₀ g,s.1∈domain P g)
  (hh:(((Γ.sigma V₀).image feature).card:ℝ)≤ N) :
  ∑ g∈Γ,((V₀ g).card:ℝ)≤ N*(P.card:ℝ)^2:=by
 let T:=Γ.sigma V₀
 have he:T.card≤((T.image feature) ×ˢ (P ×ˢ P)).card:=by
  refine card_le_card_of_injOn (fun x=>(feature x,matched x)) ?_ ?_
  ·intro x hx
   obtain ⟨hg,hs'⟩:=mem_sigma.mp hx
   exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_product.mpr
    (jE.mp (hs x.1 hg x.2 hs'))⟩
  intro x _ y _ h
  exact identify x y (Prod.mk.inj h).1 (Prod.mk.inj h).2
 rw [card_product,card_product,←sq] at he
 rw [←Nat.cast_sum, ←card_sigma]
 exact (Nat.cast_le.mpr he).trans (by
  rw [Nat.cast_mul,Nat.cast_pow]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))
lemma qcB (P:Finset ℂ) (hh : ∀ g∈Γ,g.u∈U) :
  ∑ g∈Γ,mass P g≤(U.card:ℝ)*(P.card:ℝ)^2:=by
 have he : ∑ g∈Γ,qc.k P g≤ U.card*P.card^2:=by
  rw [←sum_fiberwise_of_maps_to (g:=qc.u) hh]
  refine (sum_le_sum (g:=fun _=>P.card^2) ?_).trans ?_
  ·intro u _
   exact qfv _ _ u fun g h=>(mem_filter.mp h).2
  rw [sum_const,smul_eq_mul]
 unfold mass
 exact_mod_cast he
lemma qrY (P:Finset ℂ) (g:qc):0≤ mass P g:=Nat.cast_nonneg _
lemma qbC (P:Finset ℂ) (g:qc):domain P g⊆P:=filter_subset ..
lemma vz (h:c∈qc.all P):c.1.1∈domain P (ofPair c) ∧
  (ofPair c).act c.1.1=c.2.1:=by
 obtain ⟨he,hh⟩:=vH.mp (qfJ h)
 obtain ⟨hl,hr⟩:=mem_product.mp he
 exact ⟨jE.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
lemma vA (h:c∈qc.all P):c.1.2∈domain P (ofPair c) ∧
  (ofPair c).act c.1.2=c.2.2:=by
 obtain ⟨he,hh⟩:=vH.mp (qgx h)
 obtain ⟨hl,hr⟩:=mem_product.mp he
 exact ⟨jE.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
lemma qfR (h:c∈qc.all P):2≤ mass P (ofPair c):=by
 have hn:=(mem_offDiag.mp (qH.mp h).1).2.2
 have hh : {c.1.1,c.1.2} ⊆ domain P (ofPair c):=
  insert_subset (vz h).1 (singleton_subset_iff.mpr (vA h).1)
 have he:=card_le_card hh
 rw [card_pair hn] at he
 unfold mass qc.k
 exact_mod_cast he
lemma qgA {d:qn} (h:c∈qc.all P) (h':d∈qc.all P)
  (he:ofPair c=ofPair d) (hs:c.1=d.1):c=d:=by
 refine Prod.ext hs (Prod.ext ?_ ?_)
 ·rw [←(vz h).2,he,hs,(vz h').2]
 ·rw [←(vA h).2,he,hs,(vA h').2]
lemma qdq (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hh : ∀ c∈S,c.1∈V₀ (ofPair c)) :
  (S.card:ℝ) ≤ ∑ g∈S.image ofPair,hits D (V₀ g):=by
 have he:Set.MapsTo ofPair ↑S ↑(S.image ofPair):=
  fun _ h=>mem_image_of_mem _ h
 rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
 apply sum_le_sum
 intro g _
 refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
 ·intro c h
  obtain ⟨hc,rfl⟩:=mem_filter.mp h
  exact mem_inter.mpr ⟨hd c hc,hh c hc⟩
 intro c hc d h' he'
 obtain ⟨hc,hec⟩:=mem_filter.mp hc
 obtain ⟨hd,hed⟩:=mem_filter.mp h'
 exact qgA (hs hc) (hs hd) (hec.trans hed.symm) he'
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P U:Finset ℂ} {D:Finset qf} {S:Finset qn} {g:qc} {x:ℂ} {s:qf} {c:qn} {C H K:ℝ} {k:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {u:ℂ} {a b h Z:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace qx
namespace Setup
variable (q:Setup P U F ι H K a Z b)
open qz
variable {ω ε:ℝ}
lemma qof {Γ:Finset qc}
  (hg : ∀ g∈Γ,g.u∈U ∧ ¬qm F g.u b) :
  ∑ g∈Γ,((q.missing (domain P g)).card:ℝ)≤ exp (204*K-b/32)*(P.card:ℝ)^3:=by
 let V₀:=fun g=>q.missing (domain P g)
 have hs : ∀ g∈Γ, ∀ s∈V₀ g,s.1∈domain P g:=
  fun _ _ _ h=>(q.qfT.mp h).1.1
 have he : ∀ x∈(Γ.sigma V₀).image feature,q.counted x.1 x.2:=by
  intro x hx
  obtain ⟨⟨g,s⟩,hy,rfl⟩:=mem_image.mp hx
  obtain ⟨hg',h⟩:=mem_sigma.mp hy
  obtain ⟨⟨hp,ht⟩,hn⟩:=q.qfT.mp h
  obtain ⟨hp,hp'⟩:=jE.mp hp
  obtain ⟨ht,ht'⟩:=jE.mp ht
  have ha:(g.act s.1,g.act s.2)∈P ×ˢ P:=mem_product.mpr ⟨hp',ht'⟩
  exact q.register (s:=s) (mem_product.mpr ⟨hp,ht⟩) ha (hg g hg').1 (hg g hg').2
   (by simp [feature,vec,act,mul_sub]) hn
 refine (qfk hs (q.qpm he)).trans ?_
 exact le_of_eq (by ring)
set_option maxHeartbeats 1800000 in
lemma qse (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hh : ∀ c∈S,(ofPair c).u∈U ∧ ¬qm F (ofPair c).u b ∧ ¬q.paired c.1.2 c.1.1) :
  (S.card:ℝ)≤ω*(C*exp (204*K-b/32)+ε*(1+exp (vF K Z))*U.card)*(P.card:ℝ)^3:=by
 let Γ:=S.image ofPair
 have hg : ∀ g∈Γ,g.u∈U ∧ ¬qm F g.u b:=by
  intro g h
  obtain ⟨c,hc,rfl⟩:=mem_image.mp h
  exact ⟨(hh _ hc).1,(hh _ hc).2.1⟩
 have h1:=q.qof hg
 have h2:=qcB P (Γ:=Γ) (U:=U) fun g h=>(hg g h).1
 have he:=qdq (V₀:=fun g=>q.missing (domain P g)) hs hd fun c h =>
  q.qfT.mpr ⟨⟨(vz (hs h)).1,(vA (hs h)).1⟩,(hh c h).2.2⟩
 have h3:=sum_le_sum (s:=Γ) (fun g _=>q.qoj hu hω hε (qbC P g))
 simp only [←mul_sum,sum_add_distrib] at h3
 refine (he.trans h3).trans ?_
 have h4:=mul_le_mul_of_nonneg_left h2
  (by positivity:0≤ε*(1+exp (vF K Z))*P.card)
 unfold mass qc.k at h4
 refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hc) h4) hω).trans ?_
 exact le_of_eq (by ring)
end Setup
end qx
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P U:Finset ℂ} {D:Finset qf} {S:Finset qn} {g:qc} {x y:ℂ} {c:qn} {C H J X K:ℝ} {k:ℕ} {F:qb}
variable {u v:ℂ} {b d h:ℝ} {G:qb}
open qz
variable {ω ε C₀:ℝ} {Γ:Finset qc} {V₀:qc→ Finset qf}
lemma qoQ (hu:Upper P D ω C ε) (hs:S⊆qc.all P)
  (hd : ∀ c∈S,c.1∈D) :
  (S.card:ℝ)≤ω*(C*(∑ g∈S.image ofPair,mass P g^2) +
   2*ε*P.card*(∑ g∈S.image ofPair,mass P g)):=by
 have he:=qdq (V₀:=fun g=>domain P g ×ˢ domain P g)
  hs hd (fun c h=>mem_product.mpr ⟨(vz (hs h)).1,(vA (hs h)).1⟩)
 have hf (g:qc):hits D (domain P g ×ˢ domain P g) ≤
   ω*(C*mass P g^2+2*ε*P.card*mass P g):=by
  refine (hu _ (qbC P g) _ (qbC P g)).trans ?_
  unfold mass qc.k
  exact le_of_eq (by ring)
 refine he.trans ((sum_le_sum fun g _=>hf g).trans ?_)
 simp only [←mul_sum,sum_add_distrib]; exact le_rfl
lemma qqf (hh : ∀ g∈Γ,qm F g.u H) (hH:0≤ H) :
  ((Γ.image qc.u).card:ℝ)≤ exp ((F.degree+1)*(H+101)):=by
 apply qhW _ hH
 intro u hu
 obtain ⟨g,hg,rfl⟩:=mem_image.mp hu
 exact hh _ hg
lemma qiD (hm : ∀ g∈Γ,mass P g≤ exp (-X)*P.card)
  (hr : ∀ g∈Γ,g.u∈U) :
  ∑ g∈Γ,mass P g^2≤ exp (-X)*U.card*(P.card:ℝ)^3:=by
 have hh:=qcB P hr
 calc
  _ ≤ ∑ g∈Γ,exp (-X)*P.card*mass P g:=sum_le_sum fun g hg=>by
   rw [sq]; exact mul_le_mul_of_nonneg_right (hm g hg) (qrY ..)
  _≤_:=by
   rw [←mul_sum]
   exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring))
lemma qrM (hC:vS C) (hc:0≤ C) (hn:2≤ P.card)
  (hx:0≤ X) (hu : ∀ g∈Γ, ‖g.u‖ = 1)
  (hm : ∀ g∈Γ,2≤ mass P g∧exp (-X)*P.card≤ mass P g) :
  ∑ g∈Γ,mass P g^2≤8*C*(1+X)*(P.card:ℝ)^3:=by
 let v:=max 2 (exp (-X)*P.card)
 have hn':(2:ℝ)≤ P.card:=by exact_mod_cast hn
 have hv:v≤ P.card:=max_le hn'
  (mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith)))
 have he:=(hC.qpN hc hu (le_max_left ..) hv (fun g h=>⟨max_le (hm g h).1
  (hm g h).2,qjN _ _⟩)).1
 have hpos:(0:ℝ) < P.card:=by linarith
 have ht:=log_le_log (by positivity:0 < exp (-X)*P.card) (le_max_right 2 _)
 rw [log_mul (exp_pos _).ne' hpos.ne',log_exp] at ht
 have hl:1+log P.card-log v≤1+X:=by unfold v; linarith
 exact he.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_of_eq (by ring)))
lemma qjU (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hr : ∀ g∈S.image ofPair,g.u∈U)
  (hh : ∑ g∈S.image ofPair,mass P g^2≤ d*(P.card:ℝ)^3) :
  (S.card:ℝ)≤ω*(C*d+2*ε*U.card)*(P.card:ℝ)^3:=by
 have he:=mul_le_mul_of_nonneg_left (qcB P hr) (by positivity:0≤2*ε*P.card)
 exact (qoQ hu hs hd).trans ((mul_le_mul_of_nonneg_left
  (add_le_add (mul_le_mul_of_nonneg_left hh hc) he) hω).trans (le_of_eq (by ring)))
def tailCost (C ε X H:ℝ):=(C*exp (-X)+2*ε)*exp H
lemma qnT (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hr : ∀ c∈S,(ofPair c).u∈U)
  (hm : ∀ c∈S,mass P (ofPair c)≤ exp (-X)*P.card)
  (hh:(U.card:ℝ)≤ exp H) :
  (S.card:ℝ)≤ω*tailCost C ε X H*(P.card:ℝ)^3:=by
 have hr' : ∀ g∈S.image ofPair,g.u∈U:=by
  rintro g h; obtain ⟨c,hc,rfl⟩:=mem_image.mp h; exact hr c hc
 refine (qjU hu hω hε hc hs hd hr' (qiD (X:=X) ?_ hr')).trans ?_
 ·rintro g h; obtain ⟨c,hc,rfl⟩:=mem_image.mp h; exact hm c hc
 rw [←mul_assoc C,←add_mul]
 unfold tailCost
 gcongr
set_option maxHeartbeats 1800000 in
lemma qnV (hC:vS C₀) (hc₀:0≤ C₀) (hn:2≤ P.card)
  (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hx:0≤ X) (hb:0≤ b) (hr : ∀ c∈S,qm F (ofPair c).u b) :
  (S.card:ℝ)≤ω*(8*C*C₀*(1+X)+tailCost C ε X ((F.degree+1)*(b+101)))*(P.card:ℝ)^3:=by
 let Γ:=S.image ofPair
 let U:=Γ.image qc.u
 have ht : ∀ g∈Γ, ‖g.u‖ = 1∧2≤ mass P g∧qm F g.u b:=by
  intro g h
  obtain ⟨c,hc,rfl⟩:=mem_image.mp h
  exact ⟨qc.unit (hs hc),qfR (hs hc),hr c hc⟩
 have hh:=qqf (Γ:=Γ) (fun g h=>(ht g h).2.2) hb
 let small:=fun g=>mass P g≤ exp (-X)*P.card
 have he : ∀ g∈Γ,g.u∈U:=fun g hg=>mem_image_of_mem _ hg
 have h1:=qiD (Γ:=Γ.filter small)
  (P:=P) (X:=X) (fun g h=>(mem_filter.mp h).2) (fun g h=>he g (mem_filter.mp h).1)
 have h2:=qrM (Γ:=Γ.filter (fun g => ¬small g)) hC hc₀ hn hx
  (fun g h=>(ht g (mem_filter.mp h).1).1)
  (fun g h=>⟨(ht g (mem_filter.mp h).1).2.1,le_of_not_ge (mem_filter.mp h).2⟩)
 have h3:=add_le_add h1 h2
 rw [sum_filter_add_sum_filter_not, ←add_mul] at h3
 refine (qjU hu hω hε hc hs hd he h3).trans ?_
 have h4:(U.card:ℝ)≤ exp ((F.degree+1)*(b+101)):=hh
 have h5:=mul_le_mul_of_nonneg_left h4 (by positivity:0≤ C*exp (-X)+2*ε)
 refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω) (by positivity)
 unfold tailCost
 linarith only [h5]
def rotation (c:qn):=(ofPair c).u
def used (P:Finset ℂ) (S:Finset qn) (X:ℝ):=
 insert 1 ((S.filter fun c=>exp (-X)*P.card≤ mass P (ofPair c)).image rotation)
lemma qwP (h:c∈S) (hx:rotation c ∉ used P S X) :
  mass P (ofPair c)≤ exp (-X)*P.card:=by
 by_contra! ht
 exact hx (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨h,ht.le⟩)))
lemma qes (h:u∈used P S X) :
  u=1 ∨ ∃ c∈S,exp (-X)*P.card≤ mass P (ofPair c)∧rotation c=u:=by
 rw [used,mem_insert,mem_image] at h
 exact h.imp_right fun ⟨c,hc,he⟩=>⟨c,(mem_filter.mp hc).1,(mem_filter.mp hc).2,he⟩
lemma qhb (hh : ∀ c∈S,qm G (rotation c) H) (hH:0≤ H)
  (h:u∈used P S X):qm G u H:=by
 rcases qes h with rfl|⟨c,hc,_,rfl⟩
 ·exact qm.one.mono hH
 exact hh _ hc
lemma qet (hs:S⊆qc.all P) (h:u∈used P S X) : ‖u‖ = 1:=by
 rcases qes h with rfl|⟨c,hc,_,rfl⟩
 ·simp
 exact qc.unit (hs hc)
lemma qwM (P:Finset ℂ) (S:Finset qn) (G:qb) (J X:ℝ) :
  (((used P S X).image (early G J)).card:ℝ) ≤
   ((S.image (early G J ∘ rotation)).card:ℝ)+1:=by
 have he:(used P S X).image (early G J)⊆insert (early G J 1)
   (S.image (early G J ∘ rotation)):=by
  intro x hx
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
  rcases qes hu with rfl|⟨c,hc,_,rfl⟩
  ·exact mem_insert_self ..
  ·exact mem_insert_of_mem (mem_image_of_mem (early G J ∘ rotation) hc)
 exact_mod_cast (card_le_card he).trans (card_insert_le ..)
lemma qwO (hs:S⊆qc.all P) (hx:0≤ X)
  (h:u∈used P S X):Hit P u X:=by
 have hu:=qW (qet hs h)
 rcases qes h with rfl|⟨c,hc,hh,rfl⟩
 ·exact Hit.unit _ hx
 let g:=ofPair c
 have he:Function.Injective g.act:=qeD hu _
 refine ⟨g.v,(domain P g).image g.act,?_,?_,?_⟩
 ·intro y hy
  obtain ⟨x,hx',rfl⟩:=mem_image.mp hy
  exact (jE.mp hx').2
 ·exact image_subset_image (f:=g.act) (qbC P g)
 rw [card_image_of_injective _ he]
 have hm:=mul_le_mul_of_nonneg_left hh (exp_pos X).le
 rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul] at hm
 exact hm
lemma qwN (hs:S⊆qc.all P) (hx:0≤ X)
  (hh : ∀ c∈S,qm G (rotation c) H) (hH:0≤ H) :
  ∃ F,F.K≤ G.K∧F.degree≤ G.degree∧vx P (used P S X) F H X:=by
 have hl : ∀ u∈used P S X,qm G u H:=fun _ h=>qhb hh hH h
 obtain ⟨F,hf,hd,hg⟩:=generate (fun u h=>(hl u h).mem) (fun _ h=>qet hs h)
 exact ⟨F,hf,hd,hg,mem_insert_self ..,fun _ h=>qW (qet hs h),
  fun u h=>qrd hf (hg.1 u h) (hl u h),fun _ h=>qwO hs hx h⟩
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {x:ℂ} {c:qn}
variable {a b h:ℝ} {i j:ℕ}
open qq
set_option maxHeartbeats 1800000 in
lemma qcY {α:Type} {P₀:ℝ→α→ Prop}
  (size:α→ℝ) (hsize : ∀ i,0≤ size i) (ha:0 < a)
  (h : ∀ f:ℝ→α,Rate (fun x=>size (f x)) a → ∀ᶠ x in atTop,P₀ x (f x)) :
  ∀ᶠ x in atTop, ∀ i,size i≤ exp (a*x)→ P₀ x i:=by
 rcases isEmpty_or_nonempty α with he|hc
 ·exact Eventually.of_forall fun _ i=>isEmptyElim i
 let c:=Classical.choice hc
 have ht (x:ℝ) : ∃ i,(size i≤ exp (a*x) ∨ i=c) ∧
   (P₀ x i → ∀ j,size j≤ exp (a*x)→ P₀ x j):=by
  by_cases hc : ∀ j,size j≤ exp (a*x)→ P₀ x j
  ·exact ⟨c,Or.inr rfl,fun _=>hc⟩
  push Not at hc
  obtain ⟨j,hj,hk⟩:=hc
  exact ⟨j,Or.inl hj,fun h=>(hk h).elim⟩
 choose f hf hg using ht
 have hr:Rate (fun x=>size (f x)) a:=by
  intro b hb
  filter_upwards [grows (ha.trans hb) (size c),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg (hsize _)]
  rcases hf x with h|h
  ·exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx'))
  ·rwa [h]
 exact (h f hr).mono fun x hx=>hg x hx
lemma qaG {P₀:ℝ→ qb→ Prop} (ha:0 < a)
  (h : ∀ f:ℝ→ qb,Rate (fun x=>((f x).degree:ℝ)) a → ∀ᶠ x in atTop,P₀ x (f x)) :
  ∀ᶠ x in atTop, ∀ i:qb,(i.degree:ℝ)≤ exp (a*x)→ P₀ x i:=
 qcY _ (fun _=>Nat.cast_nonneg _) ha h
lemma qai {P₀:ℝ→ℕ→ Prop} (ha:0 < a)
  (h : ∀ f:ℝ→ℕ,Rate (fun x=>(f x:ℝ)) a → ∀ᶠ x in atTop,P₀ x (f x)) :
  ∀ᶠ x in atTop, ∀ i:ℕ,(i:ℝ)≤ exp (a*x)→ P₀ x i:=
 qcY _ (fun _=>Nat.cast_nonneg _) ha h
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P Q U A B:Finset ℂ} {D E:Finset qf} {S:Finset qn} {x p:ℂ} {s:qf} {c:qn} {C H N X Y K:ℝ} {k n r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u:ℂ} {a b d h δ ρ Z:ℝ} {l:ℕ} {G:qb}
open qq qx qz
namespace qK
variable {ω C₀:ℝ}
set_option maxHeartbeats 1800000 in
lemma qlj :
  ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
   ∀ r:ℕ,(r:ℝ)≤ exp (0.11*x) →
   let H:=exp (2*x)
   let a:=exp (5*x)
   let Z:=exp (8*x)
   H+(jP F H+(jP F H+5))+1≤ a ∧
   F.degree*jN r a Z≤ exp (12*x) ∧
   qbS F r a Z≤ exp (12*x) ∧
   (r:ℝ)*F.degree+1≤ a ∧
   jD F (F.degree*H)≤ exp (20*x):=by
 apply qaG (by norm_num)
 intro F hf
 apply qai (by norm_num)
 intro r hr
 dsimp
 unfold jP qdF qbS qX jN jD
 simp only [eventually_and]
 constructor
 ·((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 constructor
 ·((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 constructor
 ·((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 constructor <;> ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
lemma qew :
  ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
   ∀ r:ℕ,(r:ℝ)≤ exp (0.11*x) → ∀ k:ℕ,(k:ℝ)≤ exp (0.11*x) →
   rayPrice F r k (exp (2*x)) (exp (4*x)) (exp (5*x)) (exp (8*x))+exp (0.11*x)
    ≤ exp (20*x):=by
 apply qaG (by norm_num)
 intro F hf
 apply qai (by norm_num)
 intro r hr
 apply qai (by norm_num)
 intro k hk
 unfold rayPrice qhg rayInput qcq rounding qX jN jD
  qcZ qbl
 ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
set_option maxHeartbeats 1800000 in
lemma qga :
  ∀ᶠ x:ℝ in atTop, ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
   qdP G (exp (2*x))≤ big 0.11 x ∧
   qaL G (exp (12*x)+exp (2*x)) (exp (2*x))≤ exp (20*x) ∧
   (G.degree:ℝ)*(20*x)*128≤ exp (0.012*x):=by
 apply qaG (by norm_num)
 intro G hg
 have h1 : ∀ᶠ x in atTop,
   (2*(((G x).degree+1)*exp (2*x)+2)+1)*(2*exp 1+1)≤ exp (3*x):=by ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h2 : ∀ᶠ x in atTop,((G x).degree:ℝ)*(3*x)≤ exp (0.11*x):=by ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h3 : ∀ᶠ x in atTop,qaL (G x) (exp (12*x)+exp (2*x)) (exp (2*x))≤ exp (20*x):=by
  unfold qaL
  ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h4 : ∀ᶠ x in atTop,((G x).degree:ℝ)*(20*x)*128≤ exp (0.012*x):=by ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [h1,h2,h3,h4] with x h1 h2 h3 h4
 refine ⟨?_,h3,h4⟩
 rw [qdP, ←mul_pow]
 exact (pow_le_pow_left₀ (by positivity) h1 _).trans
  (by rw [←exp_nat_mul]; exact exp_le_exp.mpr h2)
lemma qut :
  ∀ᶠ x:ℝ in atTop, ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
   ∀ U:Finset ℂ,(∀ u∈U,qm G u (exp (2*x)))→(∀ u∈U, ‖u‖ = 1) →
   ((U.image (early G (exp (0.012*x)))).card:ℝ)≤ big 0.11 x →
   vw G U (exp (2*x)) (exp (0.012*x)) (exp (0.11*x)) (exp (12*x)):=by
 have he : ∀ᶠ x:ℝ in atTop,(exp (2*x)+1)*qgW≤ big 0.11 x:=by
  unfold big
  apply Rate.subpower _ (by norm_num:(0:ℝ) < 0.11)
  (repeat' first|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi)
 filter_upwards [qga,he,eventually_ge_atTop 0] with x hx he hx' G hG U hu hv hh
 obtain ⟨h₁,h₂,h₃⟩:=hx G hG
 exact ⟨hu,hv,(exp_pos _).le,exp_pos _,(exp_pos _).le,hh,
  ⟨20*x,by positivity,h₂,h₃⟩,h₁,he⟩
abbrev qbt (P U:Finset ℂ) (F:qb) (ι:Type) [Fintype ι] [DecidableEq ι] (X:ℝ):=
 qx.Setup P U F ι (exp (2*X)) (exp (0.11*X)) (exp (5*X)) (exp (8*X)) (exp (0.2*X))
abbrev vO (P:Finset ℂ) (S:Finset qn) (X:ℝ):=used P S (exp (4*X))
structure jV (P:Finset ℂ) (S:Finset qn) (G:qb) (X:ℝ):Prop where
 degree:(G.degree:ℝ)≤ exp (0.001*X)
 sub:S⊆qc.all P
 height : ∀ c∈S,qm G (rotation c) (exp (2*X))
 early_bound:((S.image (early G (exp (0.012*X)) ∘ rotation)).card:ℝ)+1≤ big 0.11 X
set_option maxHeartbeats 1800000 in
lemma qmS :
  ∀ᶠ x:ℝ in atTop, ∀ (P:Finset ℂ) (S:Finset qn) (G:qb) (Y:ℝ),
   jV P S G x→ Y≤ exp (0.11*x)→ big 9 x < P.card → ∀ l:jJ P Y,
   ∃ F,F.K≤ G.K∧F.degree≤ G.degree ∧
    vx P (vO P S x) F (exp (2*x)) (exp (4*x)) ∧
    Nonempty (qbt P (vO P S x) F (Fin l.r) x):=by
 have ha : ∀ᶠ x:ℝ in atTop,exp (2*x)+9≤ exp (5*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hh : ∀ᶠ x:ℝ in atTop,exp (0.11*x)*(101+exp (8*x))≤ exp (9*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [qlj,qut,grows (by norm_num:(0:ℝ)<0.2) 10,
  grows (by norm_num:(0:ℝ)<5) 21,ha,hh,eventually_ge_atTop (0:ℝ)]
  with x h1 h2 h3 h4 h5 h6 hx P S G Y info hy hp l
 obtain ⟨F,hF,hd,hs⟩:=qwN info.sub (exp_pos (4*x)).le info.height (exp_pos _).le
 have hG:=(Nat.cast_le.mpr hd).trans info.degree
 have hn:0≤ Y:=(Nat.cast_nonneg _).trans l.rank
 obtain ⟨o,ho⟩:=l.wide hn (exp_pos (8*x)).le (lt_of_le_of_lt
  (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hy (by positivity)).trans h6)) hp)
 obtain ⟨p₀⟩:=qx.model F l.chart.β l.chart.M (exp (5*x)) (exp (8*x))
 have hr:=l.rank.trans hy
 obtain ⟨h7,h8,h9,_⟩:=h1 F hG l.r hr
 have ht:=h2 G info.degree _ (fun u h=>qhb info.height (exp_pos _).le h)
  (fun _ h=>qet info.sub h) ((qwM P S G _ (exp (4*x))).trans info.early_bound)
 refine ⟨F,hF,hd,hs,⟨⟨l.chart,p₀,o,mt qdM.mp (not_lt.mpr ho),l.k,l.small,
  l.doubling.trans hy,?_,l.cover.trans (exp_le_exp.mpr hy),
  l.upper.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) (Nat.cast_nonneg _)),
  G,_,_,ht,hs.height,h3,?_,?_,h4,h5,h7,?_,?_⟩⟩⟩
 ·rwa [Fintype.card_fin]
 ·gcongr; norm_num
 ·gcongr; norm_num
 ·rwa [Fintype.card_fin]
 ·rwa [Fintype.card_fin]
def qlX (X:ℝ):=∀ (P U:Finset ℂ) (F:qb) (ι:Type)
   [Fintype ι] [DecidableEq ι] (q:qbt P U F ι X),(F.degree:ℝ)≤ exp (0.001*X) →
   vx P U F (exp (2*X)) (exp (4*X)) → ∀ ρ:ℝ,exp (-exp (0.11*X))≤ρ →
   ρ*(P.card:ℝ)^2≤ q.links.card →
   ∃ Q⊆P,ρ*P.card≤ Q.card∧Nonempty (qak Q F (exp (20*X)))
lemma qmO : ∀ᶠ x:ℝ in atTop,qlX x:=by
 filter_upwards [qlj,qew,eventually_ge_atTop (0:ℝ)] with x h1 h2 hx
 intro P U F ι _ _ q hd hs ρ hr hp
 obtain ⟨_,_,_,ht,hf⟩:=h1 F hd _ q.rank
 have hv:=h2 F hd _ q.rank _ q.doubling
 refine q.box ((exp_pos _).trans_le hr) hp hs (exp_pos _).le ?_ hf ?_ ?_
 ·refine ht.trans ?_
  refine le_trans ?_ (add_one_le_exp _)
  unfold qX jN
  have:0≤(Fintype.card ι:ℝ)*(Fintype.card ι+(exp (5*x)+exp (8*x))):=by positivity
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
 ·gcongr; norm_num
 ·refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (exp_pos _).le)
  rw [←exp_add,exp_le_exp]
  linarith
def error (x:ℝ):=exp (-exp (0.27*x))
def coarse (P:Finset ℂ) (D:Finset qf) (ω C x:ℝ):=
 Upper P D ω C (error x*error x)
def fine (P:Finset ℂ) (D:Finset qf) (ω x:ℝ):=
 Upper P D ω (big 0.11 x) (exp (-exp (20*x)))
def qdN (x:ℝ):=
 big 0.11 x*exp (204*exp (0.11*x)-exp (0.2*x)/32) +
  exp (-exp (20*x))*(1+exp (Setup.vF (exp (0.11*x)) (exp (8*x))))*big 3 x
set_option maxHeartbeats 1800000 in
lemma qsf : ∀ᶠ x:ℝ in atTop,qdN x≤3:=by
 have h1 : ∀ᶠ x:ℝ in atTop,6560*exp (0.11*x)≤ exp (0.2*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h2 : ∀ᶠ x:ℝ in atTop,Setup.vF (exp (0.11*x)) (exp (8*x)) +
   exp (3*x)≤ exp (20*x):=by unfold Setup.vF; ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h1,h2] with x h1 h2
 have hh:0≤ Setup.vF (exp (0.11*x)) (exp (8*x)):=
  by unfold Setup.vF; positivity
 unfold qdN big
 rw [mul_add,mul_one,add_mul,←exp_add,←exp_add,←exp_add,←exp_add]
 exact (add_le_add (exp_le_one_iff.mpr (by linarith))
  (add_le_add (exp_le_one_iff.mpr (by linarith))
   (exp_le_one_iff.mpr (by linarith)))).trans (by norm_num)
set_option maxHeartbeats 1800000 in
lemma qvi (hc:0≤ C) :
  ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
   tailCost C (error x*error x) (exp (0.22*x))
    ((F.degree+1)*(exp (0.2*x)+101))≤ C+2:=by
 have h1 : ∀ᶠ x:ℝ in atTop,
   (exp (0.001*x)+1)*(exp (0.2*x)+101)≤ exp (0.22*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h1,eventually_ge_atTop (0:ℝ)] with x h1 hx F hF
 have hh:(F.degree+1)*(exp (0.2*x)+101)≤ exp (0.22*x):=by
  apply le_trans _ h1; gcongr
 have he:exp (0.22*x)≤ exp (0.27*x):=by gcongr; norm_num
 unfold tailCost error
 rw [add_mul,mul_assoc,←exp_add,mul_assoc 2,←exp_add,←exp_add]
 exact add_le_add (mul_le_of_le_one_right hc (exp_le_one_iff.mpr (by linarith)))
  (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith [exp_pos (0.27*x)])))
set_option maxHeartbeats 1800000 in
lemma quU :
  ∀ᶠ x:ℝ in atTop,tailCost (big 0.11 x) (exp (-exp (20*x))) (exp (4*x))
   (exp (3*x))≤3:=by
 have h1 : ∀ᶠ x:ℝ in atTop,exp (0.11*x)+exp (3*x)≤ exp (4*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h2 : ∀ᶠ x:ℝ in atTop,exp (3*x)≤ exp (20*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h1,h2] with x h1 h2
 unfold tailCost big
 rw [add_mul,←exp_add,←exp_add,mul_assoc 2,←exp_add]
 exact (add_le_add (exp_le_one_iff.mpr (by linarith))
  (mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith)))).trans
  (by norm_num)
lemma quu : ∀ᶠ x:ℝ in atTop, ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
  ∀ U:Finset ℂ,(∀ u∈U,qm G u (exp (2*x)))→(U.card:ℝ)≤ big 3 x:=by
 have h1 : ∀ᶠ x:ℝ in atTop,(exp (0.001*x)+1)*(exp (2*x)+101)≤ exp (3*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h1] with x h G hd U hu
 refine (qhW hu (exp_pos _).le).trans (exp_le_exp.mpr ?_)
 apply le_trans _ h
 gcongr
structure Terms (C C₀ x:ℝ):Prop where
 count : ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
  ∀ U:Finset ℂ,(∀ u∈U,qm G u (exp (2*x)))→(U.card:ℝ)≤ big 3 x
 many : ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
   tailCost C (error x*error x) (exp (0.22*x))
    ((F.degree+1)*(exp (0.2*x)+101))≤ C+2
 few:tailCost (big 0.11 x) (exp (-exp (20*x))) (exp (4*x)) (exp (3*x))≤3
 med:qdN x≤3
 total:8*C*C₀*(1+exp (0.22*x))+(C+2)+3+3+exp (0.22*x)≤ exp (0.24*x)
lemma terms (hc:0≤ C) (C₀:ℝ) : ∀ᶠ x:ℝ in atTop,Terms C C₀ x:=by
 have h1 : ∀ᶠ x:ℝ in atTop,8*C*C₀*(1+exp (0.22*x))+(C+2)+3+3+exp (0.22*x)≤ exp (0.24*x):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [quu,qvi hc,quU,qsf,h1] with x ha hb hd he hf
 exact ⟨ha,hb,hd,he,hf⟩
end qK
namespace qK
variable {ω C₀:ℝ}
variable {A₀:Finset qn}
lemma qwJ (term:Terms C C₀ X) (info:jV P S G X)
  (hu:fine P D ω X) (hω:0≤ω)
  (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hh : ∀ c∈A₀,rotation c ∉ vO P S X) :
  (A₀.card:ℝ)≤ω*3*(P.card:ℝ)^3:=by
 have he:=term.count G info.degree (S.image rotation) (by
  intro u h; obtain ⟨c,hc,rfl⟩:=mem_image.mp h; exact info.height _ hc)
 have ht:=qnT hu hω (exp_pos _).le (exp_pos _).le (hs.trans info.sub) hd
  (fun c h=>mem_image_of_mem rotation (hs h)) (fun c h=>qwP (hs h) (hh c h)) he
 exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left term.few hω) (by positivity))
lemma qsa (term:Terms C C₀ X) (info:jV P S G X)
  (q:qbt P (vO P S X) F ι X)
  (hu:fine P D ω X) (hω:0≤ω)
  (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hh : ∀ c∈A₀,rotation c∈vO P S X ∧
   ¬qm F (rotation c) (exp (0.2*X)) ∧ ¬q.paired c.1.2 c.1.1) :
  (A₀.card:ℝ)≤ω*3*(P.card:ℝ)^3:=by
 have he:=term.count G info.degree (vO P S X)
  (fun _ h=>qhb info.height (exp_pos _).le h)
 have ht:=q.qse hu hω (exp_pos _).le (exp_pos _).le (hs.trans info.sub) hd hh
 refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω) (by positivity))
 apply le_trans _ term.med
 unfold qdN
 gcongr
lemma qrA (term:Terms C C₀ X) (info:jV P S G X)
  (hh:vS C₀) (hc₀:0≤ C₀) (hn:2≤ P.card) (hf:(F.degree:ℝ)≤ exp (0.001*X))
  (hu:coarse P D ω C X) (hω:0≤ω) (hc:0≤ C)
  (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hl : ∀ c∈A₀,qm F (rotation c) (exp (0.2*X))) :
  (A₀.card:ℝ)≤ω*(8*C*C₀*(1+exp (0.22*X))+(C+2))*(P.card:ℝ)^3:=by
 refine (qnV hh hc₀ hn hu hω (mul_self_nonneg _) hc
  (hs.trans info.sub) hd (exp_pos (0.22*X)).le (exp_pos _).le hl).trans ?_
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
  (add_le_add le_rfl (term.many _ hf)) hω) (by positivity)
end qK
namespace qK
variable {ω C₀ c₀ ξ:ℝ}
lemma qln {A₀:Finset qn} (p:qn→ Prop)
  (h : ∀ B⊆A₀,(∀ c∈B,p c)→(B.card:ℝ)≤ C)
  (h' : ∀ B⊆A₀,(∀ c∈B, ¬p c)→(B.card:ℝ)≤ H) :
  (A₀.card:ℝ)≤ C+H:=by
 rw [←card_filter_add_card_filter_not (s:=A₀) p,Nat.cast_add]
 exact add_le_add (h _ (filter_subset ..) (fun _ h=>(mem_filter.mp h).2))
  (h' _ (filter_subset ..) (fun _ h=>(mem_filter.mp h).2))
set_option maxHeartbeats 1800000 in
lemma qnO (term:Terms C C₀ X) (info:jV P S G X)
  (q:qbt P (vO P S X) F ι X) (hf:(F.degree:ℝ)≤ exp (0.001*X))
  (hh:vS C₀) (hc₀:0≤ C₀) (hn:2≤ P.card)
  (hu:coarse P D ω C X) (hv:fine P D ω X) (hω:0≤ω) (hc:0≤ C)
  {A₀:Finset qn} (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hp : ∀ c∈A₀, ¬q.paired c.1.2 c.1.1) :
  (A₀.card:ℝ)+ω*exp (0.22*X)*(P.card:ℝ)^3≤ω*exp (0.24*X)*(P.card:ℝ)^3:=by
 have h:(A₀.card:ℝ)≤ω*(8*C*C₀*(1+exp (0.22*X))+(C+2))*(P.card:ℝ)^3 +
   (ω*3*(P.card:ℝ)^3+ω*3*(P.card:ℝ)^3):=by
  apply qln (fun c=>qm F (rotation c) (exp (0.2*X)))
  ·intro B hb
   exact qrA term info hh hc₀ hn hf hu hω hc (hb.trans hs) (fun _ h=>hd _ (hb h))
  intro B hb hf'
  apply qln (fun c=>rotation c∈vO P S X)
  ·intro A ha hh'
   exact qsa term info q hv hω (ha.trans (hb.trans hs)) (fun _ h=>hd _ (hb (ha h)))
    (fun c h=>⟨hh' c h,hf' c (ha h),hp c (hb (ha h))⟩)
  intro A ha
  exact qwJ term info hv hω (ha.trans (hb.trans hs)) (fun _ h=>hd _ (hb (ha h)))
 have ht:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left term.total hω)
  (by positivity:0≤(P.card:ℝ)^3)
 linarith only [ht,h]
def qaJ (P:Finset ℂ) (S:Finset qn) (E:Finset qf) (ω X:ℝ):=
 ∀ A⊆E,(A.card:ℝ)^2≤(distinctDistances P:ℝ)*exp (0.04*X) *
  (((S ∩ (A ×ˢ A)).card:ℝ)+ω*exp (0.22*X)*(P.card:ℝ)^3)
lemma qoM (hp:ratio P≤1) (hn:2≤ P.card) (hω:0≤ω)
  (hw:exp (0.4*X)≤ω*√(L P.card)) :
  (distinctDistances P:ℝ)*exp (0.4*X)≤ P.card*ω:=by
 have hn':(0:ℝ) < P.card:=by exact_mod_cast (show 0 < P.card by omega)
 rw [ratio,div_le_iff₀ hn',one_mul] at hp
 refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
 rw [mul_left_comm,mul_comm ω]
 exact mul_le_mul_of_nonneg_right hp hω
lemma qrX (hd:(distinctDistances P:ℝ)*exp (0.4*X)≤ P.card*ω) (hω:0≤ω)
  (hc:(E.card:ℝ)^2≤(distinctDistances P:ℝ)*exp (0.04*X)*Y)
  (hy:Y≤ω*exp (0.24*X)*(P.card:ℝ)^3) :
  (E.card:ℝ)≤ω*exp (-0.06*X)*(P.card:ℝ)^2:=by
 apply le_of_sq_le_sq _ (by positivity)
 calc
  _≤(distinctDistances P:ℝ)*exp (0.04*X)*(ω*exp (0.24*X)*(P.card:ℝ)^3):=
   hc.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  _=(distinctDistances P:ℝ)*exp (0.4*X)*(ω*exp (-0.06*X)^2*(P.card:ℝ)^3):=by
   have hh:exp (0.04*X)*exp (0.24*X)=exp (0.4*X)*exp (-0.06*X)^2:=by
    rw [←exp_nat_mul,←exp_add,←exp_add]; congr 1; ring
   linear_combination (distinctDistances P:ℝ)*ω*(P.card:ℝ)^3*hh
  _≤_:=by
   exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (le_of_eq (by ring))
lemma loss (term:Terms C C₀ X) (info:jV P S G X)
  (q:qbt P (vO P S X) F ι X) (hf:(F.degree:ℝ)≤ exp (0.001*X))
  (hh:vS C₀) (hc₀:0≤ C₀) (hn:2≤ P.card)
  (hu:coarse P D ω C X) (hv:fine P D ω X) (hω:0≤ω) (hc:0≤ C)
  (hE:E⊆D) (hp:ratio P≤1) (hw:exp (0.4*X)≤ω*√(L P.card))
  (he:qaJ P S E ω X) :
  hits E q.holes≤ω*exp (-0.06*X)*(P.card:ℝ)^2:=by
 refine qrX (qoM hp hn hω hw) hω (he (E ∩ q.holes) inter_subset_left) ?_
 apply qnO term info q hf hh hc₀ hn hu hv hω hc inter_subset_left
 ·intro c h
  exact hE (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).1
 intro c h
 exact (q.qsd.mp (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).2).2
lemma qrz {q:Setup P U F ι H K a Z b} (hd:D⊆P ×ˢ P) (he:E⊆D)
  (hn:(D.card:ℝ)≤ E.card+ω*N*(P.card:ℝ)^2)
  (hl:hits E q.holes≤ω*ξ*(P.card:ℝ)^2) :
  hits D q.holes≤ω*(N+ξ)*(P.card:ℝ)^2:=by
 have hg:hits E q.links≤ hits D q.links:=Nat.cast_le.mpr
  (card_le_card (inter_subset_inter he (Subset.refl _)))
 linarith only [hg,hn,hl,q.qiV hd,q.qiV (he.trans hd)]
lemma qtW {q:Setup P U F ι H K a Z b}
  (hd:D⊆P ×ˢ P) (he:E⊆D) (hω:0 < ω) (hc:0≤ C) (hc₀:0 < c₀)
  (hu:Upper P D ω C (δ*δ)) (hv:Lower P D ω c₀ (δ*δ)) (hδ:0≤δ) (hd':δ≤1)
  (hn:(D.card:ℝ)≤ E.card+ω*N*(P.card:ℝ)^2)
  (hl:hits E q.holes≤ω*ξ*(P.card:ℝ)^2)
  (ht:2*(N+ξ)+δ*(C*exp K+exp K+5)≤ c₀*d) :
  (1-d)*(P.card:ℝ)^2≤ q.links.card:=by
 have h1:=q.qog hu hv hω.le hc hc₀.le hδ hd'
 have h2:=qrz hd he hn hl
 have h3:=mul_le_mul_of_nonneg_right ht (by positivity:0≤ω*(P.card:ℝ)^2)
 have h4:(q.holes.card:ℝ)≤ d*(P.card:ℝ)^2:=by
  apply le_of_mul_le_mul_left _ (mul_pos hω hc₀)
  linarith only [h1,h2,h3]
 linarith only [h4,q.qrg]
lemma qiu (x:ℝ):0 < error x:=exp_pos _
lemma qph (x:ℝ):error x≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)
lemma qpi (C:ℝ) :
  ∀ᶠ x:ℝ in atTop,error x*(C*big 0.11 x+big 0.11 x+5)≤ exp (-0.04*x):=by
 have ht : ∀ᶠ x:ℝ in atTop,2*exp (0.11*x)+0.04*x≤ exp (0.27*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [ht,qaN (by norm_num:(0:ℝ)<0.11) (C+6)] with x hx hc
 have h:=qdl 0.11 x
 have hb:C*big 0.11 x+big 0.11 x+5≤ big 0.11 x*big 0.11 x:=by nlinarith
 refine (mul_le_mul_of_nonneg_left hb (qiu x).le).trans ?_
 rw [error,big,←exp_add,←exp_add,exp_le_exp]
 linarith only [hx]
lemma decay (h:0 < C) (hb:0 < b) :
  ∀ᶠ x:ℝ in atTop,exp (-b*x)≤ C:=by
 filter_upwards [grows hb C⁻¹] with x hx
 rwa [neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) h]
lemma qvG (C:ℝ) (hd:0 < c₀) :
  ∀ᶠ x:ℝ in atTop,
   2*(exp (-0.04*x)+exp (-0.06*x)) +
    error x*(C*big 0.11 x+big 0.11 x+5)≤ c₀*exp (-0.03*x) ∧
   exp (-exp (0.11*x))≤1-exp (-0.03*x):=by
 filter_upwards [decay (by positivity:0 < c₀/5) (by norm_num:(0:ℝ)<0.01),
  decay (by norm_num:(0:ℝ)<1/2) (by norm_num:(0:ℝ)<0.03),
  qpi C,qaN (by norm_num:(0:ℝ)<0.11) 2,eventually_ge_atTop 0]
  with x h1 h2 h3 h4 hx
 constructor
 ·have he:=mul_le_mul_of_nonneg_right h1 (exp_pos (-0.03*x)).le
  rw [←exp_add,show -0.01*x + -0.03*x = -0.04*x by ring] at he
  have hh:exp (-0.06*x)≤ exp (-0.04*x):=exp_le_exp.mpr (by linarith)
  linarith
 rw [exp_neg]
 have he:=one_div_le_one_div_of_le (by norm_num) h4
 rw [one_div,big,one_div] at he
 linarith
structure Data (P:Finset ℂ) (G:qb) (X ω C:ℝ) (D E:Finset qf)
  (S:Finset qn):Prop where
 n:2≤ P.card
 few:ratio P≤1
 large:big 9 X < P.card
 layout : ∃ Y,Y≤ exp (0.11*X)∧Nonempty (jJ P Y)
 pos:0 < ω
 passing:exp (0.4*X)≤ω*√(L P.card)
 pairs:D⊆P ×ˢ P
 retain:E⊆D
 basic:coarse P D ω C X
 soft:fine P D ω X
 orders:jV P S G X
 colors:qaJ P S E ω X
def qeA (P:Finset ℂ) (G:qb) (X ρ:ℝ):=
 ∃ Q⊆P,ρ*P.card≤ Q.card ∧
  ∃ F,F.K≤ G.K∧F.degree≤ G.degree∧Nonempty (qak Q F (exp (20*X)))
def qmb (C X:ℝ):=∀ (P:Finset ℂ) (G:qb) (ω:ℝ) (D E:Finset qf)
  (S:Finset qn),Data P G X ω C D E S →
  ∃ r:ℕ, ∃ F:qb, ∃ q:qbt P (vO P S X) F (Fin r) X,
   hits E q.holes≤ω*exp (-0.06*X)*(P.card:ℝ)^2 ∧
   ∀ ρ:ℝ,exp (-exp (0.11*X))≤ρ→ρ*(P.card:ℝ)^2≤ q.links.card→ qeA P G X ρ
lemma transfer (hc:0≤ C) : ∀ᶠ x in atTop,qmb C x:=by
 obtain ⟨C₀,hc₀,hh⟩:=qc.qvp
 filter_upwards [qmO,qmS,terms hc C₀] with x h1 h2 h3
 intro P G ω D E S data
 obtain ⟨Y,hY,⟨l⟩⟩:=data.layout
 obtain ⟨F,hf,hd,hs,⟨q⟩⟩:=h2 P S G Y data.orders hY data.large l
 have he:=(Nat.cast_le.mpr hd).trans data.orders.degree
 refine ⟨l.r,F,q,loss h3 data.orders q he hh (by linarith) data.n data.basic data.soft
  data.pos.le hc data.retain data.few data.passing data.colors,?_⟩
 intro ρ hr hp
 obtain ⟨Q,hQ,hc,hQ'⟩:=h1 P _ F (Fin l.r) q he hs ρ hr hp
 exact ⟨Q,hQ,hc,F,hf,hd,hQ'⟩
lemma improve (hc:0 < C) (hd:0 < c₀) :
  ∀ᶠ x in atTop, ∀ (P:Finset ℂ) (G:qb) (ω:ℝ) (D E:Finset qf)
   (S:Finset qn),Data P G x ω C D E S →
   Lower P D ω c₀ (error x*error x) →
   (D.card:ℝ)≤ E.card+ω*exp (-0.04*x)*(P.card:ℝ)^2 →
   qeA P G x (1-exp (-0.03*x)):=by
 filter_upwards [transfer hc.le,qvG C hd] with x ht hr P G ω D E S data hv hn
 obtain ⟨_,_,q,hl,hq⟩:=ht P G ω D E S data
 exact hq _ hr.2 (qtW data.pairs data.retain data.pos hc.le hd data.basic hv
  (qiu x).le (qph x) hn hl hr.1)
end qK
end qa.qe
end
section
open Finset Real Filter NumberField
open scoped Pointwise ComplexConjugate nonZeroDivisors
namespace qa.qe.ql.Wide.qF.Rebox
open qa.qk qq
variable {V:Finset ℂ} {t:ℝ}
def ja (t:ℝ):=(1/10000)*t
lemma qfF:Tendsto ja atTop atTop:=
 Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
lemma qqU :
  ∀ᶠ t:ℝ in atTop, ∀ (V:Finset ℂ) (n:ℕ),0 < V.card→ n≤2*V.card →
   ((V-V).card:ℝ)≤ n*big 0.00000000001 t →
   Nonempty (jJ V (exp (0.00001*ja t))):=by
 have hb:(0:ℝ) < 0.00000000001:=by norm_num
 filter_upwards [(qrx hb).le (b:=0.000000001) (by norm_num),
  (qkJ hb).le (b:=0.000000001) (by norm_num)] with t hs hr V n hv hn hd
 rw [ja,←mul_assoc,show (0.00001:ℝ)*(1/10000)=0.000000001 by norm_num]
 exact layout (qvw hv hn hd) hs hr
end qa.qe.ql.Wide.qF.Rebox
end
end
end
open qa qa.qk qa.qg qa.qq qa.qe
open qa.qe.ql.Wide.qF.Rebox
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1.H2:=by
 dsimp only [OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1.H2]
 intro hs
 letI:Fact (∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G, ‖g.1‖ = 1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card):=⟨hs⟩
 have htop:Tendsto (fun t:ℝ=>100*t) atTop atTop:=
  Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
 filter_upwards [htop.eventually qqU,qfF.eventually
  (qK.improve (by norm_num:(0:ℝ)<4) (by norm_num:(0:ℝ)<1/4)),eventually_ge_atTop 0]
  with t hl hr ht V K nf hst hdeg hm hf k hk hd hk' h
 let F:qb:={K:=K,nf:=nf,stable:=hst}
 have hc:((V-V).card:ℝ)≤ V.card*big 0.00000000001 (100*t):=by
  refine hd.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
   rw [show 0.00000000001*(100*t)=0.000000001*t by ring]
   exact hk')) (Nat.cast_nonneg _)
 obtain ⟨l⟩:=hl V V.card (by omega) (by omega) hc
 obtain ⟨hbig,hdegree,w,D,E,S,hw,ha,hD,hE,hB,hS,⟨hu,hj⟩,hc',hloss⟩:=h
 have info:qK.jV V S F (ja t):=by
  refine ⟨hdegree,fun c h=>qH.mpr (hS c h),?_,?_⟩
  ·exact fun c h=>hu _ (mem_image_of_mem _ h)
  ·rw [image_image] at hj
   exact hj
 have he:exp (0.00001*ja (100*t))≤ exp (0.11*ja t):=by
  rw [exp_le_exp]; unfold ja; linarith
 obtain ⟨Q,hq,hsize,G,hsub,hG,⟨b⟩⟩:=hr V F w D E S
  ⟨hm,hf,hbig,⟨_,he,⟨l⟩⟩,hw,ha,hD,hE,
   fun A hA B hB'=>by simpa only [qz.hits,mul_assoc,ja,qK.error,qa.qq.big] using (hB A hA B hB').1,
   fun A hA B hB'=>by simpa only [qz.hits,mul_assoc,ja,qK.error,qa.qq.big] using (hB A hA B hB').2.2,
   info,hc'⟩ (fun A hA B hB'=>by simpa only [qz.hits,mul_assoc,ja,qK.error,qa.qq.big] using (hB A hA B hB').2.1) hloss
 have hdim:(G.degree:ℝ)≤(t/2)^3:=(Nat.cast_le.mpr hG).trans hdeg
 have hb:InBox Q (exp (t/2)) ((t/2)^3):=
  (show InBox Q (exp (20*ja t)) ((t/2)^3) from ⟨G,hdim,⟨b⟩⟩).mono
   (exp_le_exp.mpr (by unfold ja; linarith)) le_rfl
 obtain ⟨E,hE,⟨b'⟩⟩:=hb
 refine ⟨Q,hq,?_,E.K,E.nf,E.stable,hE,b'.u,b'.v,b'.hu,b'.image,b'.lattice,b'.R,
  b'.nonzero,b'.pos,b'.paired,b'.discr,b'.volume,b'.bounded,b'.clears⟩
 have he : -0.03*ja t = -(0.000003*t):=by unfold ja; ring
 simpa only [he] using hsize
end
