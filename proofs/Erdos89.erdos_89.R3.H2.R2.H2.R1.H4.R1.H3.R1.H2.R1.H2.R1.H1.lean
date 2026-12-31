import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib
noncomputable section
open scoped Classical
/- 依据 Liam Price 的 Planar89 源码改编，Apache-2.0。
 -/
open Filter Finset Real EuclideanGeometry NumberField
open scoped Topology ComplexConjugate nonZeroDivisors Pointwise
def qcp:Prop:=
∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.1‖ = 1) →
  (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ)) →
  (G.card:ℝ)*t^2≤ C*N*E.card
def qco:Prop:=∀(K:Type)[Field K][NumberField K](I:Ideal (𝓞 K))(S:Finset (𝓞 K))(f:(K→+*ℂ)→ℝ)(X:ℝ),let d:ℝ:=Module.finrank ℚ K;let D:=log |(discr K:ℝ)|;I≠0→(∀x∈S,x∈I∧∀σ,‖σ (x:K)‖≤exp (f σ))→(∑σ,f σ)≤log (Ideal.absNorm I)+X→d*D/2≤X→(S.card:ℝ)≤ exp (X+d^2+2*d-D/2)
section
variable [Fact qcp] [Fact qco]
section
section
namespace qa
variable {α β:Type} [DecidableEq β]
def qx (S:Finset α) (f:α→β):Finset (α × α):=
 (S ×ˢ S).filter fun z=>f z.1=f z.2
lemma qz {S:Finset α} {f:α→β} {z:α × α} :
  z∈qx S f ↔ z.1∈S∧z.2∈S∧f z.1=f z.2:=by
 simp only [qx,mem_filter,mem_product,and_assoc]
lemma qdL {S T:Finset α} (h:S⊆T) (f:α→β) :
  qx S f⊆qx T f:=by
 intro z hz
 obtain ⟨hx,hy,e⟩:=qz.mp hz
 exact qz.mpr ⟨h hx,h hy,e⟩
lemma qiH (S:Finset α) (f:α→β) (b:β) :
  ((qx S f).filter fun z=>f z.1=b) =
    (S.filter (fun x=>f x=b)) ×ˢ (S.filter (fun x=>f x=b)):=by
 ext z
 simp only [mem_filter,qz,mem_product]
 exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩=>⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
  fun ⟨⟨hx,h⟩,hy,h'⟩=>⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
lemma qiF {S:Finset α} {f:α→β} {B:Finset β}
  (h : ∀ x∈S,f x∈B) :
  (qx S f).card = ∑ b∈B,(S.filter fun x=>f x=b).card^2:=by
 rw [card_eq_sum_card_fiberwise (f:=fun z=>f z.1) (t:=B)
  (s:=qx S f) (fun z hz=>h z.1 (qz.mp hz).1)]
 exact sum_congr rfl fun b _=>by rw [qiH,card_product,sq]
lemma qcC {S:Finset α} {f:α→β} {B:Finset β}
  (h : ∀ x∈S,f x∈B) :
  S.card^2≤ B.card*(qx S f).card:=by
 rw [qiF h,card_eq_sum_card_fiberwise (f:=f) (s:=S) (t:=B) h]
 exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X:Type} [MetricSpace X]
def lengthOf (p:X × X):ℝ:=dist p.1 p.2
end Distances
end qa
end
section
open scoped ComplexConjugate
namespace qa
abbrev qf:=ℂ × ℂ
abbrev qj:=qf × qf
def vec (p:qf):ℂ:=p.2 - p.1
@[simp] theorem qda (p:qf) : ‖vec p‖ = lengthOf p:=
 (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma jw {P:Finset ℂ} {p:qf} (hp:p∈P.offDiag):vec p≠0:=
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
lemma qU {P:Finset ℂ} {g:qc} {z:ℂ} :
  z∈domain P g ↔ z∈P∧g.act z∈P:=mem_filter
lemma k_le (P:Finset ℂ) (g:qc):k P g≤ P.card:=
 card_le_card (filter_subset ..)
def ofPair (z:qj):qc:=
 ⟨vec z.2/vec z.1,z.2.1 - (vec z.2/vec z.1)*z.1.1⟩
lemma first (z:qj):(ofPair z).act z.1.1=z.2.1:=by
 unfold act ofPair
 simp
lemma second {z:qj} (h:vec z.1≠0):(ofPair z).act z.1.2=z.2.2:=by
 have he:=div_mul_cancel₀ (vec z.2) h
 change vec z.2/vec z.1*z.1.2+(z.2.1 - vec z.2/vec z.1*z.1.1)=_
 unfold vec at he ⊢
 linear_combination he
lemma unit {P:Finset ℂ} {z:qj} (h:z∈qx P.offDiag lengthOf) :
  ‖(ofPair z).u‖ = 1:=by
 obtain ⟨h₁,h₂,e⟩:=qz.mp h
 have hp:lengthOf z.1≠0:=by rw [←qda]; exact norm_ne_zero_iff.mpr (jw h₁)
 change ‖vec z.2/vec z.1‖ = 1
 rw [norm_div,qda,qda, ←e,div_self hp]
lemma qnC {P:Finset ℂ} {z:qj}
  (h:z∈qx P.offDiag lengthOf) :
  z.1∈(domain P (ofPair z)).offDiag:=by
 obtain ⟨h₁,h₂,_⟩:=qz.mp h
 obtain ⟨hx,hy,hne⟩:=mem_offDiag.mp h₁
 obtain ⟨hx',hy',_⟩:=mem_offDiag.mp h₂
 rw [mem_offDiag,qU,qU,first,second (jw h₁)]
 exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
lemma qkA {P:Finset ℂ} {z:qj} (h:z∈qx P.offDiag lengthOf) :
  2≤ k P (ofPair z):=by
 obtain ⟨hx,hy,hne⟩:=mem_offDiag.mp (qnC h)
 exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
lemma qjN (P:Finset ℂ) (G:Finset qc) (u:ℂ)
  (hu : ∀ g∈G,g.u=u) : ∑ g∈G,k P g≤ P.card^2:=by
 unfold k
 rw [←card_sigma,sq, ←card_product]
 apply card_le_card_of_injOn (fun x:Σ _g:qc,ℂ=>(x.2,x.1.act x.2))
 ·intro x hx
  exact mem_product.mpr (qU.mp (mem_sigma.mp hx).2)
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
namespace qa.qc
def qaG (E:Finset qf) (g:qc):=E.filter fun a=>g.act a.1=a.2
def pop (E:Finset qf) (g:qc):ℝ:=(qaG E g).card
def mass (P:Finset ℂ) (g:qc):ℝ:=k P g
@[simp] theorem ju {E:Finset qf} {g:qc} {a:qf} :
  a∈qaG E g ↔ a∈E∧g.act a.1=a.2:=mem_filter
lemma qfB (P:Finset ℂ) (g:qc):mass P g≤(P.card:ℝ):=Nat.cast_le.mpr (k_le ..)
lemma qfY (P:Finset ℂ) (g:qc):pop (P ×ˢ P) g=mass P g:=by
 have he:qaG (P ×ˢ P) g=(domain P g).image (fun x=>(x,g.act x)):=by
  ext a
  simp only [ju,mem_product,mem_image,qU]
  constructor
  · rintro ⟨⟨hx,hy⟩,ha⟩
    exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨hx,hy⟩,rfl⟩
 unfold pop
 rw [he,card_image_of_injective _ (fun x y h=>congrArg Prod.fst h)]
 rfl
def jk (C:ℝ):Prop:=
 ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P, ∀ (G:Finset qc) (t N:ℝ),
  2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.u‖ = 1)→(∀ g∈G,t≤ pop E g) →
  (G.card:ℝ)*t^2≤ C*N*E.card
lemma qnD (h :
  ∃ C:ℝ,1≤ C ∧ ∀ P:Finset ℂ, ∀ E⊆P ×ˢ P,
  ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2 →
  (∀ g∈G, ‖g.1‖ = 1) →
  (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ)) →
  (G.card:ℝ)*t^2≤ C*N*E.card) : ∃ C:ℝ,1≤ C∧jk C:=by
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
lemma qgs : ∃ C:ℝ,1≤ C∧jk C:=by
 exact qnD (Fact.out:qcp)
end qa.qc
end
section
open Filter Real NumberField
open scoped ComplexConjugate nonZeroDivisors
namespace qa
def L (n:ℕ):ℝ:=Real.log (2*(n:ℝ))
def W (n:ℕ):ℝ:=Real.log (L n)
def ratio (P:Finset ℂ):ℝ:=
 (distinctDistances P:ℝ)*Real.sqrt (L P.card)/P.card
structure qb where
 K:Subfield ℂ
 [nf:NumberField K]
 stable : ∀ z∈K,conj z∈K
instance (F:qb):NumberField F.K:=F.nf
def qb.degree (F:qb):ℕ:=Module.finrank ℚ F.K
structure qhE (P:Finset ℂ) (F:qb) where
 u:ℂ
 v:ℂ
 hu:u≠0
 image : ∀ z∈P,u*z+v∈F.K
structure qaj (P:Finset ℂ) (F:qb) (T:ℝ) extends qhE P F where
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
end qa
end
section
namespace qa.qc
variable {C:ℝ} {G:Finset qc} {P:Finset ℂ} {l u:ℝ}
lemma jk.qfb (hC:jk C) (hc:0≤ C)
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
  ((hG g hg').trans (qfB ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
  (by rw [card_product,Nat.cast_mul,sq]) (fun _ h=>hu _ (hH h))
  (fun g h=>(hG g h).trans_eq (qfY P g).symm)
 rw [card_product,Nat.cast_mul] at hh
 exact hh.trans_eq (by ring)
end qa.qc
namespace qa.qc
abbrev all (P:Finset ℂ):=qx P.offDiag lengthOf
def left (z:qj):=(z.1.1,z.2.1)
def right (z:qj):=(z.1.2,z.2.2)
variable {P:Finset ℂ} {S:Finset qj} {G:Finset qc} {C:ℝ}
lemma qcT {z:qj} (h:z∈all P) :
  left z∈qaG (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qz.mp h
 exact ju.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩
lemma qdn {z:qj} (h:z∈all P) :
  right z∈qaG (P ×ˢ P) (ofPair z):=by
 obtain ⟨h₁,h₂,-⟩:=qz.mp h
 exact ju.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
  second (jw h₁)⟩
lemma qly (hs:S⊆all P) (hg : ∀ z∈S,ofPair z∈G)
  (E F:qc→ Finset qf) (he : ∀ z∈S,left z∈E (ofPair z))
  (hf : ∀ z∈S,right z∈F (ofPair z)) :
  (S.card:ℝ) ≤ ∑ g∈G,pop (E g) g*pop (F g) g:=by
 rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
 apply sum_le_sum
 intro g _
 unfold pop
 rw [←Nat.cast_mul,←card_product]
 apply Nat.cast_le.mpr
 apply card_le_card_of_injOn (fun z=>(left z,right z))
 ·intro z hz
  obtain ⟨hz',rfl⟩:=mem_filter.mp hz
  have hz:z∈S:=hz'
  exact mem_product.mpr ⟨ju.mpr ⟨he z hz,(ju.mp (qcT (hs hz))).2⟩,
    ju.mpr ⟨hf z hz,(ju.mp (qdn (hs hz))).2⟩⟩
 ·intro z _ w _ h
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj h
  obtain ⟨ha,hb⟩:=Prod.mk.inj h₁
  obtain ⟨hc,hd⟩:=Prod.mk.inj h₂
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
lemma qiY (hs:S⊆all P) :
  (S.card:ℝ) ≤ ∑ g∈S.image ofPair,mass P g^2:=by
 have h:=qly hs (G:=S.image ofPair) (fun _ hz=>mem_image_of_mem _ hz)
  (fun _=>P ×ˢ P) (fun _=>P ×ˢ P)
  (fun _ hz=>(ju.mp (qcT (hs hz))).1)
  (fun _ hz=>(ju.mp (qdn (hs hz))).1)
 simpa only [qfY,sq] using h
lemma qkm (hs:S⊆all P) (g) (hg:g∈S.image ofPair) :
  ‖g.u‖ = 1∧2≤ mass P g:=by
 obtain ⟨z,hz,rfl⟩:=mem_image.mp hg
 exact ⟨unit (hs hz),by unfold mass; exact_mod_cast qkA (hs hz)⟩
lemma jk.qiT (hC:jk C) (hc:0≤ C)
  (hs:S⊆all P) {l u:ℝ} (hl:2≤ l) (hu:l≤ u)
  (hg : ∀ z∈S,l≤ mass P (ofPair z)∧mass P (ofPair z)≤ u) :
  (S.card:ℝ)≤8*(C*P.card^3)*(1+Real.log u-Real.log l):=by
 apply (qiY hs).trans
 apply (hC.qfb hc (fun g h=>(qkm hs g h).1) hl hu _).1
 intro g h
 obtain ⟨z,hz,rfl⟩:=mem_image.mp h
 exact hg z hz
end qa.qc
end
section
open Filter Asymptotics
open scoped Topology Classical
namespace qa
lemma L_pos {n:ℕ} (hn:1≤ n):0 < L n:=by
 apply Real.log_pos
 have:1≤(n:ℝ):=by exact_mod_cast hn
 linarith
lemma qsP {P:Finset ℂ} (hp:1≤ P.card) (b:ℝ) :
  ratio P≤ b ↔ (distinctDistances P:ℝ)≤ b*P.card/Real.sqrt (L P.card):=by
 unfold ratio
 rw [div_le_iff₀ (by positivity),le_div_iff₀ (Real.sqrt_pos.2 (L_pos hp))]
end qa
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
lemma qaU (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x/exp b^n) (a-n*b):=by
 rw [←Real.exp_nat_mul]
 exact hx.div _
abbrev _root_.pCh:=@qa.Cap.qaU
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
open scoped Pointwise
namespace qa.ql
open Module
def interval (m:ℕ):=Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem qro (m:ℕ):(interval m).card=2*m+1:=by
 rw [interval,Int.card_Icc]
 omega
end qa.ql
namespace qa.ql
variable {G:Type} [AddCommGroup G] [DecidableEq G] {A:Finset G} {m n:ℕ}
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
end qa.ql
end
section
open scoped ComplexConjugate
namespace qa
def qhF (E:Subfield ℂ):Prop:=∀ z∈E,conj z∈E
def Over (P:Finset ℂ) (E:Subfield ℂ):Prop:=
 ∃ u v:ℂ,u≠0 ∧ ∀ x∈P,u*x+v∈E
end qa
end
section
namespace qa.qc
open scoped ComplexConjugate
lemma qnJ {S:Set ℂ} (hs : ∀ u∈S, ‖u‖ = 1) :
  qhF (Subfield.closure S):=by
 have h:Subfield.closure S≤(Subfield.closure S).comap (starRingEnd ℂ):=by
  apply Subfield.closure_le.mpr
  intro z hz
  rw [SetLike.mem_coe,Subfield.mem_comap, ←Complex.inv_eq_conj (hs z hz)]
  exact (Subfield.closure S).inv_mem (Subfield.subset_closure hz)
 exact fun _ hz=>h hz
end qa.qc
end
section
open qa.ql Real
namespace qa.Scale
open qc
variable {κ:Type} [Fintype κ]
def corner (κ:Type):(κ→ℤ) →+ (κ→ℝ):=
 AddMonoidHom.mk' (fun x i=>(x i:ℝ)) (by simp [funext_iff])
end qa.Scale
end
section
open NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace qa
lemma qb.qdM (F:qb):0 < F.degree:=Module.finrank_pos
end qa
end
section
open Filter NumberField
open scoped nonZeroDivisors
namespace qa
def qb.evalC (F:qb):𝓞 F.K →+* ℂ:=
 F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma qb.qax (F:qb):Function.Injective F.evalC:=
 F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective
end qa
end
section
open NumberField
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
def emb (σ:K →+* ℂ):𝓞 K →+* ℂ:=σ.comp (algebraMap (𝓞 K) K)
lemma qjK (K:Type) [Field K] [NumberField K] (R:ℝ) :
  {x:𝓞 K | ∀ σ:K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite:=by
 refine Set.Finite.of_injOn (f:=algebraMap (𝓞 K) K) ?_
  RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
 exact fun x hx=>⟨RingOfIntegers.isIntegral_coe x,hx⟩
def box (K:Type) [Field K] [NumberField K] (R:ℝ):Finset (𝓞 K):=
 (qjK K R).toFinset
@[simp] theorem qA {R:ℝ} {x:𝓞 K} :
  x∈box K R ↔ ∀ σ:K →+* ℂ, ‖emb σ x‖ ≤ R:=
 Set.Finite.mem_toFinset _
lemma qnP {x y:𝓞 K} {R S:ℝ} (hx:x∈box K R) (hy:y∈box K S) :
  x-y∈box K (R+S):=by
 refine qA.mpr fun σ => ?_
 rw [map_sub]
 exact (norm_sub_le ..).trans (add_le_add (qA.mp hx σ) (qA.mp hy σ))
lemma qmG {A:Finset (𝓞 K)} {R:ℝ} (h:A⊆box K R)
  {m:ℕ} (hm:2*R < (m:ℝ)) :
  Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m:𝓞 K)})) (A:Set (𝓞 K)):=by
 intro x hx y hy e
 obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
 by_cases h0:v=0
 ·exact sub_eq_zero.mp (by simpa [h0] using hv)
 obtain ⟨σ,hσ⟩ : ∃ σ:K →+* ℂ,1 ≤ ‖emb σ v‖:=exists_conjugate_one_le_norm h0
 have hxy:=qA.mp (qnP (h hx) (h hy)) σ
 rw [hv,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hxy
 have:=le_mul_of_one_le_right (Nat.cast_nonneg m:(0:ℝ)≤ m) hσ
 linarith
lemma qij {R:ℝ} (K:Type) [Field K] [NumberField K]
  {m:ℕ} (hm:2*R < (m:ℝ)) (hpos:m≠0) :
  (box K R).card≤ m^Module.finrank ℚ K:=by
 let I:Ideal (𝓞 K):=Ideal.span {(m:𝓞 K)}
 have hc:Nat.card (𝓞 K ⧸ I)=m^Module.finrank ℚ K:=by
  change Ideal.absNorm I=_
  unfold I
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
 have:Finite (𝓞 K ⧸ I):=Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hpos)
 have hi:=qmG (K:=K) (A:=box K R) (Subset.refl _) hm
 have hcard:=Nat.card_le_card_of_injective
  (fun x : ↥(box K R)=>Ideal.Quotient.mk I x) (fun x y he =>
    Subtype.ext (hi x.property y.property he))
 rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
 exact hcard
lemma qes (K:Type) [Field K] [NumberField K] {R:ℝ} (hr:0≤ R) :
  ((box K R).card:ℝ)≤(2*R+1)^Module.finrank ℚ K:=by
 have hm:2*R < (↑(⌊2*R⌋₊ + 1):ℝ):=by push_cast; exact Nat.lt_floor_add_one _
 apply le_trans (Nat.cast_le.mpr (qij K hm (Nat.succ_ne_zero _)))
 push_cast
 exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0≤2*R by positivity)]) _
end qa.qe
end
section
open NumberField IsDedekindDomain
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
abbrev Place (K:Type) [Field K] [NumberField K]:=HeightOneSpectrum (𝓞 K)
end qa.qe
end
section
open NumberField IsDedekindDomain Filter
open scoped nonZeroDivisors Topology
namespace qa.qe
abbrev NZ (K:Type) [Field K] [NumberField K]:=↥(Ideal (𝓞 K))⁰
variable {K:Type} [Field K] [NumberField K]
def sizeI (I:NZ K):ℝ:=Ideal.absNorm (I:Ideal (𝓞 K))
lemma qlL (I:NZ K):1≤ sizeI I:=by
 unfold sizeI
 exact_mod_cast (show 1≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)
lemma qnz (I:NZ K):0 < sizeI I:=one_pos.trans_le (qlL I)
lemma qjL (K:Type) [Field K] [NumberField K] (X:ℝ) :
  {I:NZ K | sizeI I≤ X}.Finite:=by
 apply (Ideal.finite_setOfPred_absNorm_le₀ (S:=𝓞 K) ⌈X⌉₊).subset
 intro I hI
 exact Nat.cast_le (α:=ℝ) |>.mp ((show sizeI I≤ X from hI).trans (Nat.le_ceil _))
def qm (p:Place K):ℝ:=Ideal.absNorm p.asIdeal
lemma qag (p:Place K):1 < qm p:=by
 unfold qm
 exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
lemma qbM (p:Place K):2≤ qm p:=by
 unfold qm
 exact_mod_cast (show 2≤ Ideal.absNorm p.asIdeal from
  NumberField.HeightOneSpectrum.one_lt_absNorm p)
lemma jb (p:Place K):0 < qm p:=one_pos.trans (qag p)
def primeNZ (p:Place K):NZ K:=⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩
end qa.qe
end
section
open NumberField
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
lemma qmn:Function.Injective (@primeNZ K _ _):=by
 intro p q h
 exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
lemma qjM (K:Type) [Field K] [NumberField K] (X:ℝ) :
  {p:Place K | qm p≤ X}.Finite:=
 (qjL K X).preimage qmn.injOn
def places (K:Type) [Field K] [NumberField K] (X:ℝ):=(qjM K X).toFinset
@[simp] theorem qaH {X:ℝ} {p:Place K} : p∈places K X ↔ qm p≤ X:=
 Set.Finite.mem_toFinset _
structure qhC (K:Type) [Field K] [NumberField K] where
 act:Place K→ Place K
 inv:Function.Involutive act
 size : ∀ p,qm (act p)=qm p
open Filter
end qa.qe
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
def qh (v:𝓞 K):Ideal (𝓞 K):=Ideal.span {v}
omit [NumberField K] in
@[simp] theorem qH {v:𝓞 K} : qh v≠0 ↔ v≠0:=
 not_congr Ideal.span_singleton_eq_bot
lemma qae (v:𝓞 K) :
  (Ideal.absNorm (qh v):ℝ) = ∏ σ:K →+* ℂ, ‖emb σ v‖:=by
 have he:(Algebra.norm ℚ) (v:K)=algebraMap ℤ ℚ ((Algebra.norm ℤ) v):=
  Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ ℤ⁰ v
 rw [qh,Ideal.absNorm_span_singleton,←qmv]
 ·have h : ∀ w:InfinitePlace K, ‖emb w.embedding v‖ = w v:=
    fun w=>InfinitePlace.norm_embedding_eq w _
  simp_rw [h]
  rw [InfinitePlace.prod_eq_abs_norm,he]
  simp
 ·intro σ τ h
  change ‖σ v‖ = ‖τ v‖
  rw [h]
  simp
lemma qcg {R:ℝ} {v:𝓞 K} (h:v∈box K R) :
  (Ideal.absNorm (qh v):ℝ)≤ R^Module.finrank ℚ K:=by
 rw [qae]
 apply (prod_le_prod (fun σ _=>norm_nonneg _) (fun σ _=>qA.mp h σ)).trans_eq
 rw [prod_const,card_univ,Embeddings.card]
end qa.qe
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
def mapped (f:𝓞 K ≃+* 𝓞 K) (p:Place K):Place K where
 asIdeal:=Ideal.map f p.asIdeal
 isPrime:=by
  have:=p.isPrime
  exact Ideal.map_isPrime_of_equiv f
 ne_bot:=fun h=>p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)
lemma qfA {f:𝓞 K ≃+* 𝓞 K} (hf:Function.Involutive f) :
  Function.Involutive (mapped f):=by
 have h:f.toRingHom.comp f.toRingHom=RingHom.id _:=RingHom.ext fun x=>hf x
 intro p
 apply IsDedekindDomain.HeightOneSpectrum.ext
 change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal)=_
 rw [Ideal.map_map,h,Ideal.map_id]
def ord (p:Place K) (I:Ideal (𝓞 K)):=multiplicity p.asIdeal I
lemma jR (p:Place K) {I:Ideal (𝓞 K)} (hi:I≠0) {m:ℕ} :
  m≤ ord p I ↔ p.asIdeal^m ∣ I:=
 (FiniteMultiplicity.of_prime_left p.prime hi).pow_dvd_iff_le_multiplicity.symm
lemma vu (p:Place K) {I J:Ideal (𝓞 K)} (hi:I≠0) (hj:J≠0) :
  ord p (I*J)=ord p I+ord p J:=
 multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime (mul_ne_zero hi hj))
lemma qlQ (f:𝓞 K ≃+* 𝓞 K) (p:Place K) {v:𝓞 K} (hv:v≠0) :
  ord (mapped f p) (qh (f v))=ord p (qh v):=by
 have hfv:=f.map_ne_zero_iff.mpr hv
 have h (m:ℕ):m≤ ord (mapped f p) (qh (f v)) ↔ m≤ ord p (qh v):=by
  rw [jR _ (qH.mpr hfv),jR _ (qH.mpr hv),
    qh,qh,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
  change f v∈Ideal.map f p.asIdeal^m ↔ _
  rw [←Ideal.map_pow,Ideal.mem_map_iff_of_surjective f f.surjective]
  simp only [f.injective.eq_iff,exists_eq_right]
 exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
end qa.qe
open qa.qe
namespace qa.qb
variable (F:qb)
def conjHom:F.K →+* F.K:=(starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
 (fun z=>F.stable z z.property)
lemma conjHom_inv:Function.Involutive F.conjHom:=by
 intro z
 exact Subtype.ext (Complex.conj_conj (z:ℂ))
def flip:𝓞 F.K ≃+* 𝓞 F.K:=RingOfIntegers.mapRingEquiv
 (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective)
@[simp] theorem qbs (v:𝓞 F.K):F.evalC (F.flip v)=starRingEnd ℂ (F.evalC v):=rfl
lemma qbW:Function.Involutive F.flip:=by
 intro v
 apply F.qax
 rw [qbs,qbs,Complex.conj_conj]
def mirror:qhC F.K where
 act:=mapped F.flip
 inv:=qfA F.qbW
 size p:=congrArg Nat.cast (qlj F.flip p.asIdeal)
end qa.qb
end
section
open Real NumberField IsDedekindDomain
open scoped Pointwise ComplexConjugate
namespace qa.qu
open qa.qe qc
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜] {v:Place 𝕜} {x:𝕜}
abbrev val (v:Place 𝕜):=v.valuation 𝕜
abbrev O (v:Place 𝕜):=(val v).valuationSubring
abbrev Res (v:Place 𝕜):=IsLocalRing.ResidueField (O v)
lemma integer (v:Place 𝕜) (x:𝓞 𝕜):val v (algebraMap _ 𝕜 x)≤1:=
 (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v:Place 𝕜):𝓞 𝕜 →+* O v:=
 (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x=>integer v x)
lemma qmQ {a b:O v} :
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
 rw [qmQ]
 exact hx
lemma qeu (v:Place 𝕜):Nat.card (Res v)=Ideal.absNorm v.asIdeal:=by
 let _:v.asIdeal.IsMaximal:=v.isMaximal
 let _:=Ideal.Quotient.field v.asIdeal
 exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective,onto v⟩).symm
instance resFinite (v:Place 𝕜):Finite (Res v):=
 Nat.finite_of_card_ne_zero (by rw [qeu]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v:Place 𝕜):=ringChar (Res v)
lemma natPrime (v:Place 𝕜):Nat.Prime (prime v):=
 CharP.char_is_prime (Res v) _
end qa.qu
end
section
open Real
namespace qa.jn
variable {d t:ℝ} {p:ℕ}
variable {ι:Type} [DecidableEq ι] {I:Finset ι} {f:ι→ℕ}
def qbf (I:Finset ι) (f:ι→ℕ) (d:ℝ):=
 ∀ p,((I.filter fun i=>f i=p).card:ℝ)≤ d
lemma qbf.weight (hm:qbf I f d) (hd:0≤ d)
  (ht:1≤ t) (hf : ∀ i∈I,Nat.Prime (f i))
  (h : ∀ i∈I,t≤(f i:ℝ)∧(f i:ℝ)≤ t^2) :
  ∑ i∈I,(f i:ℝ)⁻¹≤4*d:=by
 have hq : ∑ p∈I.image f,(p:ℝ)⁻¹≤4:=by
  apply qpn _ ht
  · rintro p hp
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
    exact h i hi
  · rintro p hp
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
    exact hf i hi
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hd)
 rw [←sum_fiberwise_of_maps_to (fun i hi=>mem_image_of_mem f hi),sum_mul]
 refine sum_le_sum fun p _ => ?_
 calc
  _=(I.filter fun i=>f i=p).card*(p:ℝ)⁻¹:=by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun i hi=>by rw [(mem_filter.mp hi).2]
  _≤_:=by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm p) (by positivity)
end qa.jn
namespace qa.jn
variable {α β:Type} [DecidableEq α] [DecidableEq β]
def misses (D:Finset α) (f:α→β) (p:α × α→ Prop) (x:α):=
 D.filter fun y=>f y=f x ∧ ¬ p (x,y)
lemma qrO {D:Finset α} {f:α→β} {p:α × α→ Prop} {x y:α} :
  y∈misses D f p x ↔ y∈D∧f y=f x ∧ ¬p (x,y):=mem_filter
def failures (D:Finset α) (f:α→β) (p:α × α→ Prop):=
 (qx D f).filter fun z => ¬ p z
lemma qpw (D:Finset α) (f:α→β) (p:α × α→ Prop) :
  (failures D f p).card = ∑ x∈D,(misses D f p x).card:=by
 rw [card_eq_sum_card_fiberwise (s:=failures D f p) (f:=Prod.fst) (t:=D)
  (fun z hz=>(qz.mp (mem_filter.mp hz).1).1)]
 refine sum_congr rfl fun x hx => ?_
 have he:((failures D f p).filter fun z=>z.1=x) =
    (misses D f p x).image (Prod.mk x):=by
  ext ⟨a,b⟩
  simp only [failures,misses,mem_filter,qz,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨_,hb,he⟩,hp⟩,rfl⟩
    exact ⟨b,⟨hb,he.symm,hp⟩,rfl,rfl⟩
  · rintro ⟨b,⟨hb,he,hp⟩,rfl,rfl⟩
    exact ⟨⟨⟨hx,hb,he.symm⟩,hp⟩,rfl⟩
 rw [he,card_image_of_injective _ (fun _ _ he=>(Prod.mk.inj he).2)]
lemma qsQ [Nonempty α] (D:Finset α) (f:α→β) (p:α × α→ Prop) :
  ∃ r:β→α, ∀ x∈D,r (f x)∈D∧f (r (f x))=f x ∧
    (misses D f p (r (f x))).card≤(misses D f p x).card:=by
 have hh (y:β) : ∃ r:α, ∀ x∈D,f x=y→ r∈D∧f r=y ∧
    (misses D f p r).card≤(misses D f p x).card:=by
  rcases (D.filter fun x=>f x=y).eq_empty_or_nonempty with he|he
  · obtain ⟨a⟩:=‹Nonempty α›
    refine ⟨a,fun x hx hx' => ?_⟩
    have:x∈D.filter (fun x=>f x=y):=mem_filter.mpr ⟨hx,hx'⟩
    rw [he] at this
    contradiction
  obtain ⟨r,hr,hm⟩:=exists_min_image _ (fun x=>(misses D f p x).card) he
  exact ⟨r,fun _ hx hx'=>⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2,
    hm _ (mem_filter.mpr ⟨hx,hx'⟩)⟩⟩
 choose r hr using hh
 exact ⟨r,fun x hx=>hr _ _ hx rfl⟩
set_option maxHeartbeats 1600000 in
lemma qsS [Nonempty α] (D:Finset α) (f:α→β)
  (p:α × α→ Prop) (I:Finset β) (hi : ∀ x∈D,f x∈I) :
  ∃ (r:β→α) (B:Finset α),B⊆D ∧
    (B.card:ℝ)^2≤ I.card*((failures D f p).card:ℝ) ∧
    ∀ x∈D,x ∉ B→(r (f x),x)∈qx D f∧p (r (f x),x):=by
 obtain ⟨r,hr⟩:=qsQ D f p
 let B:=D.filter fun x => ¬ p (r (f x),x)
 have hb:B⊆D:=filter_subset ..
 refine ⟨r,B,hb,?_,?_⟩
 ·have hh:(qx B f).card≤(failures D f p).card:=by
    have he:qx B f=failures B f (fun _=>False):=by simp [failures]
    rw [he,qpw,qpw]
    refine le_trans ?_ (sum_le_sum_of_subset hb)
    refine sum_le_sum fun x hx=>le_trans (card_le_card ?_) (hr x (hb hx)).2.2
    intro y hy
    obtain ⟨hy,he,_⟩:=qrO.mp hy
    have h':=(mem_filter.mp hy).2
    rw [he] at h'
    exact mem_filter.mpr ⟨hb hy,he.trans (hr x (hb hx)).2.1.symm,h'⟩
  exact_mod_cast (qcC (fun x hx=>hi x (hb hx))).trans (Nat.mul_le_mul_left _ hh)
 ·exact fun x hx hx'=>⟨qz.mpr ⟨(hr x hx).1,hx,(hr x hx).2.1⟩,
    Classical.byContradiction fun hn=>hx' (mem_filter.mpr ⟨hx,hn⟩)⟩
end qa.jn
end
section
open Real
open scoped ComplexConjugate Pointwise
namespace qa.jx
open qa.qe qc qu
variable {p:qf} {r:ℤ} {ι:Type} [DecidableEq ι] {I O:Finset ι}
open NumberField IsDedekindDomain
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜]
lemma qbF (p:Place 𝕜):prime p≤ Ideal.absNorm p.asIdeal:=by
 let _:Fact (prime p).Prime:=⟨natPrime p⟩
 let f:=ZMod.castHom (dvd_refl (prime p)) (Res p)
 have h:=Nat.card_le_card_of_injective f f.injective
 rwa [qu.qeu,Nat.card_eq_fintype_card,ZMod.card] at h
lemma qcL (p:Place 𝕜) :
  p.asIdeal ∣ Ideal.span {(prime p:𝓞 𝕜)}:=by
 let _:p.asIdeal.IsMaximal:=p.isMaximal
 let _:=Ideal.Quotient.field p.asIdeal
 rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem, ←Ideal.Quotient.eq_zero_iff_mem]
 apply (reduce p).injective
 rw [map_natCast,map_natCast,map_zero,CharP.cast_eq_zero (Res p)]
lemma qlD (p:Place 𝕜) :
  Ideal.absNorm p.asIdeal≤ prime p^Module.finrank ℚ 𝕜:=by
 have h:=map_dvd Ideal.absNorm (qcL p)
 rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
 exact Nat.le_of_dvd (pow_pos (natPrime p).pos _) h
lemma qaf (I:Finset (Place 𝕜)) :
  jn.qbf I prime (Module.finrank ℚ 𝕜):=by
 intro l
 let O:=I.filter fun p=>prime p=l
 change (O.card:ℝ)≤_
 rw [Nat.cast_le]
 by_cases h:O.Nonempty
 ·obtain ⟨p,hp⟩:=h
  have hl:Nat.Prime l:=(mem_filter.mp hp).2 ▸ natPrime p
  have hd:(∏ q∈O,q.asIdeal) ∣ Ideal.span {(l:𝓞 𝕜)}:=
    prod_dvd_of_coprime (fun q _ r _ hqr=>q.isCoprime_of_ne r hqr)
      (fun q hq=>by rw [←(mem_filter.mp hq).2]; exact qcL q)
  have he:=map_dvd Ideal.absNorm hd
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at he
  apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
  apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
  rw [←prod_const]
  exact prod_le_prod' fun q hq=>(mem_filter.mp hq).2 ▸ qbF q
 ·simp [not_nonempty_iff_eq_empty.mp h]
end qa.jx
end
section
open Real Filter
namespace qa.qt
variable {f g:ℝ→ℝ} {a b c:ℝ}
def Rate (f:ℝ→ℝ) (a:ℝ):=
 ∀ b:ℝ,a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
lemma Rate.lt (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x < exp (b*x):=by
 obtain ⟨c,ha,hc⟩:=exists_between hb
 filter_upwards [h c ha,eventually_gt_atTop 0] with x hx hx'
 exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb:=@qa.qt.Rate.lt
lemma Rate.le (h:Rate f a) (hb:a < b) :
  ∀ᶠ x in atTop,f x≤ exp (b*x):=(h.lt hb).mono fun _ h=>h.le
abbrev _root_.pRa:=@qa.qt.Rate.le
lemma Rate.const (t:ℝ):Rate (fun _=>t) 0:=fun _ h=>grows h |t|
abbrev _root_.pRc:=@qa.qt.Rate.const
lemma Rate.self:Rate (fun x=>x) 0:=by
 intro b hb
 filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
 rw [abs_of_nonneg hx',show b*x=b/2*x+b/2*x by ring,exp_add]
 have ht:b/2*x≤ exp (b/2*x):=by linarith [add_one_le_exp (b/2*x)]
 exact le_trans (le_of_eq (show x=2/b*(b/2*x) by field_simp))
  (mul_le_mul hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd:=@qa.qt.Rate.self
lemma Rate.power (a:ℝ):Rate (fun x=>exp (a*x)) a:=by
 intro b hb
 filter_upwards [eventually_ge_atTop 0] with x hx
 rw [abs_of_pos (exp_pos _)]
 exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
abbrev _root_.pRe:=@qa.qt.Rate.power
lemma Rate.mul (h:Rate f a) (k:Rate g b):Rate (fun x=>f x*g x) (a+b):=by
 intro c hc
 obtain ⟨u,hu,hv⟩:=exists_between (show a < c-b by linarith)
 filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
 rw [abs_mul,show c*x=u*x+(c-u)*x by ring,exp_add]
 exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh:=@qa.qt.Rate.mul
lemma Rate.div (h:Rate f a) (b:ℝ):Rate (fun x=>f x/exp (b*x)) (a-b):=by
 simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
abbrev _root_.pRg:=@qa.qt.Rate.div
lemma Rate.pow (h:Rate f a) (n:ℕ):Rate (fun x=>f x^n) (n*a):=by
 induction n with
 | zero=>simpa using Rate.const 1
 | succ n ih =>
  simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf:=@qa.qt.Rate.pow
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
abbrev _root_.pRi:=@qa.qt.Rate.add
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
lemma double (ha:a < b) (n:ℕ) :
  ∀ᶠ x in atTop,exp (exp (a*x))^n≤ exp (exp (b*x)):=by
 simp_rw [qpF]
 exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)
end qa.qt
namespace qa.qt
variable {a b:ℝ}
open qa.qe qu qc NumberField
variable {x C δ:ℝ} {n:ℕ}
def big (δ x:ℝ):=exp (exp (δ*x))
lemma qaS (hd:0 < δ) (C:ℝ) : ∀ᶠ x in atTop,C≤ big δ x:=
 (Rate.const C).subpower hd
lemma qeo (ha:0 < δ) (b:ℝ) :
  ∀ᶠ x in atTop,exp (b*x)≤ big δ x:=(Rate.power b).subpower ha
lemma qaT (ha:a < b) (n:ℕ) :
  ∀ᶠ x in atTop,big a x^n≤ big b x:=double ha n
lemma qbl (hx:0≤ x) (ha:a≤ b):big a x≤ big b x:=
 exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))
lemma qep (a x:ℝ):1≤ big a x:=one_le_exp_iff.mpr (exp_pos _).le
end qa.qt
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qi
open qc qa.ql
variable {P U A B:Finset ℂ} {p t:ℂ} {H:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
def sides (M:ι→ℕ):Finset (ι→ℤ):=Fintype.piFinset fun i=>interval (M i)
def form (β:ι→ℂ) (u:ι→ℤ):ℂ:=∑ i,(u i:ℂ)*β i
@[simp] theorem qV {u:ι→ℤ} : u∈sides M ↔ ∀ i,u i∈interval (M i):=
 Fintype.mem_piFinset
lemma vo (M:ι→ℕ):(sides M).card = ∏ i,(2*M i+1):=by
 simp [sides,Fintype.card_piFinset]
@[simp] theorem qgJ (M:ι→ℕ):0∈sides M:=by simp [interval]
lemma vM (β:ι→ℂ) (u v:ι→ℤ) :
  form β (u-v)=form β u - form β v:=by
 simp [form,sub_mul,sum_sub_distrib]
lemma qcP (β:ι→ℂ) (u v:ι→ℤ) :
  form β (u+v)=form β u+form β v:=by
 simp [form,add_mul,sum_add_distrib]
structure qL (B:Finset ℂ) (β:ι→ℂ) (M:ι→ℕ):Prop where
 positive : ∀ i,0 < M i
 image:(sides M).image (form β)=B
 size:(sides M).card=B.card
lemma qL.inj (h:qL B β M):Set.InjOn (form β) (sides M:Set (ι→ℤ)):=
 card_image_iff.mp (h.image ▸ h.size.symm:((sides M).image (form β)).card=_)
lemma vL (β:ι→ℂ) (i:ι) (t:ℤ) :
  form β (Pi.single i t)=(t:ℂ)*β i:=by
 simp [form,Pi.single_apply,ite_mul]
lemma qL.qgE (h:qL B β M) (i:ι):Pi.single i (1:ℤ)∈sides M:=by
 rw [qV]
 intro j
 have:=h.positive j
 rw [interval,mem_Icc,Pi.single_apply]
 split <;> omega
lemma qL.mem (h:qL B β M) (i:ι):β i∈B:=by
 rw [←h.image]
 exact mem_image.mpr ⟨_,h.qgE i,by simp [vL]⟩
lemma qL.nonzero (h:qL B β M) (i:ι):β i≠0:=by
 intro he
 have H:=h.inj (h.qgE i) (qgJ M)
  (show form β _=form β 0 by rw [vL,he]; simp [form])
 simpa using congrFun H i
structure Chart (P:Finset ℂ) (ι:Type) [Fintype ι] [DecidableEq ι] where
 β:ι→ℂ
 M:ι→ℕ
 U:Finset ℂ
 A:Finset ℂ
 proper:qL U β M
 inside:U⊆4 • P - 4 • P
 offsets:A⊆P
 label:ℂ→ℂ
 coeff:ℂ→ι→ℤ
 mem : ∀ p∈P,label p∈A
 bound : ∀ p∈P, ∀ i, |(coeff p i:ℝ)| ≤ 2*M i
 value : ∀ p∈P,p=label p+form β (coeff p)
end qa.qi
end
section
open Real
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
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qi
open qc qa.ql
variable {x z:ℂ} {H J K:ℝ} {n:ℕ} {F:qb}
open Elim Polynomial
def qw (F:qb) (x:ℂ) (H:ℝ):=
 ∃ z:F.K,(z:ℂ)=x ∧ ∀ σ:F.K →+* ℂ, ‖σ z‖ ≤ H
lemma qw.bound (h:qw F x H) (hx:x∈F.K) (σ:F.K →+* ℂ) :
  ‖σ ⟨x,hx⟩‖ ≤ H:=by
 obtain ⟨z,rfl,h⟩:=h
 exact h σ
lemma qw.mem (h:qw F x H):x∈F.K:=by
 obtain ⟨z,rfl,_⟩:=h
 exact z.property
lemma qw.scale (h:qw F x H) (n:ℕ) :
  qw F ((n:ℂ)*x) (n*H):=by
 obtain ⟨z,rfl,hz⟩:=h
 refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
 rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
 exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)
lemma qw.mono (h:qw F x H) (he:H≤ J):qw F x J:=by
 obtain ⟨z,rfl,hz⟩:=h
 exact ⟨_,rfl,fun σ=>(hz σ).trans he⟩
end qa.qi
namespace qa.qi
open qc qa.ql
variable {P:Finset ℂ} {E:Finset qf} {x y:ℂ} {H J K:ℝ} {k:ℕ} {F:qb}
lemma qw.nonneg (h:qw F x H):0≤ H:=
 (norm_nonneg _).trans (h.bound h.mem F.K.subtype)
lemma qw.add (h:qw F x H) (k:qw F y J):qw F (x+y) (H+J):=by
 obtain ⟨a,rfl,ha⟩:=h
 obtain ⟨b,rfl,hb⟩:=k
 refine ⟨a+b,rfl,fun σ => ?_⟩
 rw [map_add]
 exact (norm_add_le _ _).trans (add_le_add (ha σ) (hb σ))
lemma qw.sub (h:qw F x H) (k:qw F y J):qw F (x-y) (H+J):=by
 obtain ⟨a,rfl,ha⟩:=h
 obtain ⟨b,rfl,hb⟩:=k
 refine ⟨a-b,rfl,fun σ => ?_⟩
 rw [map_sub]
 exact (norm_sub_le _ _).trans (add_le_add (ha σ) (hb σ))
lemma qw.mul (h:qw F x H) (k:qw F y J):qw F (x*y) (H*J):=by
 have hp:=h.nonneg
 obtain ⟨a,rfl,ha⟩:=h
 obtain ⟨b,rfl,hb⟩:=k
 refine ⟨a*b,rfl,fun σ => ?_⟩
 rw [map_mul,norm_mul]
 exact mul_le_mul (ha σ) (hb σ) (norm_nonneg _) hp
def Whole (F:qb) (x:ℂ) (H:ℝ):Prop:=
 IsIntegral ℤ x∧qw F x H
lemma Whole.mul (h:Whole F x H) (k:Whole F y J):Whole F (x*y) (H*J):=
 ⟨h.1.mul k.1,h.2.mul k.2⟩
lemma Whole.sub (h:Whole F x H) (k:Whole F y J):Whole F (x-y) (H+J):=
 ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Whole.mono (h:Whole F x H) (he:H≤ J):Whole F x J:=
 ⟨h.1,h.2.mono he⟩
def qhD (P:Finset ℂ) (F:qb):Prop:=
 ∀ E:Subfield ℂ,Over P E→ F.K≤ E
end qa.qi
namespace qa.qi
open qc qa.ql
variable {P U A:Finset ℂ} {x y:ℂ} {H J X Y:ℝ} {k n r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ}
open qt
variable {a b Z:ℝ}
lemma qbk (hx:0≤ X) (hx':X≤ Z):Cap X Z:=
 ⟨hx,hx'.trans (by linarith [add_one_le_exp Z])⟩
structure vi (P:Finset ℂ) (Y:ℝ) where
 k:ℕ
 r:ℕ
 chart:Chart P (Fin r)
 small:ql.Small P k
 doubling:(k:ℝ)≤ Y
 rank:(r:ℝ)≤ Y
 cover:(chart.A.card:ℝ)≤ exp Y
 size:(P.card:ℝ)≤ exp Y*chart.U.card
 upper:(chart.U.card:ℝ)≤ exp Y*P.card
lemma Whole.add (h:Whole F x H) (h':Whole F y J):Whole F (x+y) (H+J):=
 ⟨h.1.add h'.1,h.2.add h'.2⟩
lemma Whole.nsmul (h : ∀ x∈P,Whole F x H) (hy:y∈n • P) :
  Whole F y (n*H):=by
 induction n generalizing y with
 | zero =>
  rw [zero_smul,Finset.mem_zero] at hy
  subst y
  exact ⟨isIntegral_zero,0,by simp,fun σ=>by simp⟩
 | succ n ih =>
  rw [succ_nsmul] at hy
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hy
  rw [Nat.cast_succ,add_mul,one_mul]
  exact (ih ha).add (h b hb)
lemma Chart.whole (a:Chart P ι) (h : ∀ x∈P,Whole F x H) (hy:y∈a.U) :
  Whole F y (8*H):=by
 obtain ⟨u,hu,v,hv,rfl⟩:=mem_sub.mp (a.inside hy)
 convert (Whole.nsmul h hu).sub (Whole.nsmul h hv) using 1
 push_cast
 ring
lemma Chart.qbp (a:Chart P ι) (h : ∀ x∈P,Whole F x H) (i:ι) :
  Whole F (a.β i) (8*H):=a.whole h (a.proper.mem i)
structure qcq (P:Finset ℂ) (F:qb) (Y:ℝ) extends vi P Y where
 degree:(F.degree:ℝ)≤100*W P.card^2
 minimal:qhD P F
 whole : ∀ x∈P,Whole F x (exp (exp Y))
def copy (P:Finset ℂ) (u v:ℂ):=P.image fun x=>u*x+v
lemma qiL (P:Finset ℂ) (hu:x≠0) (y:ℂ):(copy P x y).card=P.card:=
 card_image_of_injective _ (qgM hu y)
end qa.qi
namespace qa.qi
open qc qa.ql
variable {P:Finset ℂ} {x:ℂ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open qt
variable {a Z:ℝ}
namespace Chart
variable (a:Chart P ι)
def frozen (Z:ℝ) (i:ι):ℕ:=if (a.M i:ℝ) < exp Z then 2*a.M i else 0
def lowPart (Z:ℝ) (x:ℂ) (i:ι):ℤ:=
 if (a.M i:ℝ) < exp Z then a.coeff x i else 0
lemma qlb (Z:ℝ) (hx:x∈P):a.lowPart Z x∈sides (a.frozen Z):=by
 apply Fintype.mem_piFinset.mpr
 intro i
 unfold lowPart frozen
 split
 ·apply mem_Icc.mpr
  exact_mod_cast abs_le.mp (a.bound _ hx i)
 ·simp [interval]
lemma qlc (hZ:0≤ Z):((sides (a.frozen Z)).card:ℝ)≤(5*exp Z)^Fintype.card ι:=by
 rw [vo,Nat.cast_prod]
 have ht:=one_le_exp_iff.mpr hZ
 rw [←card_univ,←prod_const]
 apply prod_le_prod (fun _ _=>by positivity)
 intro i _
 unfold frozen
 split <;> push_cast <;> linarith
end Chart
end qa.qi
namespace qa.qi
open qc qa.ql
variable {P U:Finset ℂ} {Y:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open qt
variable {a Z:ℝ}
namespace Chart
variable (a:Chart P ι)
lemma wide (hZ:0≤ Z) (h:(5*exp Z)^Fintype.card ι < (a.U.card:ℝ)) :
  ∃ i,exp Z≤(a.M i:ℝ):=by
 by_contra! hn
 apply h.not_ge
 rw [←a.proper.size,vo,Nat.cast_prod,←card_univ,←prod_const]
 refine prod_le_prod (fun _ _=>by positivity) ?_
 intro i _
 push_cast
 linarith [hn i,one_le_exp_iff.mpr hZ]
end Chart
namespace vi
variable (a:vi P Y)
lemma wide (hy:0≤ Y) (hz:0≤ Z) (h:exp (Y*(101+Z)) < P.card) :
  ∃ i,exp Z≤(a.chart.M i:ℝ):=by
 apply a.chart.wide hz
 apply lt_of_mul_lt_mul_left _ (exp_pos Y).le
 refine lt_of_le_of_lt ?_ (h.trans_le a.size)
 rw [Fintype.card_fin]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 nlinarith [a.rank,mul_le_mul_of_nonneg_right a.rank hz]
end vi
end qa.qi
namespace qa.qd
open qc qi qa.ql
variable {p z:ℂ} {H X K:ℝ} {k m n:ℕ} {F:qb}
variable {u v:ℂ} {a b h:ℝ} {i:ℕ}
def qg (F:qb) (u:ℂ) (a:ℝ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a∧Whole F ((m:ℂ)*u) (exp a)
lemma qg.mono (h:qg F u a) (he:a≤ b):qg F u b:=by
 obtain ⟨m,hm,hb,hc⟩:=h
 exact ⟨m,hm,hb.trans (exp_le_exp.mpr he),hc.mono (exp_le_exp.mpr he)⟩
lemma qg.mul (h:qg F u a) (k:qg F v b):qg F (u*v) (a+b):=by
 obtain ⟨m,hm,hb,hc⟩:=h
 obtain ⟨n,hn,ht,hd⟩:=k
 refine ⟨m*n,by positivity,?_,?_⟩
 ·rw [Nat.cast_mul,exp_add]
  exact mul_le_mul hb ht (by positivity) (by positivity)
 rw [Nat.cast_mul,mul_mul_mul_comm,exp_add]
 exact hc.mul hd
lemma qg.one:qg F 1 0:=
 ⟨1,by exact one_pos,by simp,by simpa [Whole] using
  (show Whole F 1 1 from ⟨isIntegral_one,1,by simp,fun σ=>by simp⟩)⟩
lemma qg.mem (h:qg F u a):u∈F.K:=by
 obtain ⟨m,hm,_,_,hk⟩:=h
 simpa [hm.ne'] using F.K.div_mem hk.mem (show (m:ℂ)∈F.K by simpa using F.K.intCast_mem (m:ℤ))
open Polynomial
set_option maxHeartbeats 1600000 in
lemma qkP (hu:u∈F.K) {p:ℤ[X]} (hp:p≠0)
  (hz:p.eval₂ (Int.castRingHom ℂ) u=0) (hh : ∀ k, |(p.coeff k:ℝ)| ≤ H)
  (ht:H*(H+1)≤ exp a):qg F u a:=by
 have hs : ∃ m:ℕ,0 < m∧(m:ℝ)≤ H∧IsIntegral ℤ ((m:ℂ)*u):=by
  refine ⟨p.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
  · rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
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
 suffices hc:qw F u (H+1) from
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
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {g:qc} {p:ℂ} {X K:ℝ} {k n:ℕ} {F:qb}
variable {u:ℂ} {a h:ℝ} {i j:ℕ}
open Polynomial
def digits (f:Fin n→ Fin k):ℤ[X]:=
 ∑ i:Fin n,Polynomial.monomial i ((f i).val:ℤ)
def series (u:ℂ) (f:Fin n→ Fin k):=
 ∑ i,(↑(f i).val:ℂ)*u^(i:ℕ)
lemma qcJ (f:Fin n→ Fin k) (i:Fin n) :
  (digits f).coeff i = ↑(f i).val:=by
 rw [digits,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
 ·simp
 intro j hj h
 simp [coeff_monomial,show j.val≠i.val from fun he=>h (Fin.ext he)]
lemma qfg (f:Fin n→ Fin k) (h:n≤ j):(digits f).coeff j=0:=by
 rw [digits,finsetSum_coeff]
 apply sum_eq_zero
 intro i _
 simp [coeff_monomial,ne_of_lt (i.isLt.trans_le h)]
lemma qeK (f:Fin n→ Fin k) (u:ℂ) :
  (digits f).eval₂ (Int.castRingHom ℂ) u=series u f:=by
 simp [series,digits,eval₂_finsetSum,eval₂_monomial]
lemma qnp (f:Fin (n+1)→ Fin k) (u:ℂ) :
  series u f = ↑(f 0).val+u*series u (fun i=>f i.succ):=by
 rw [series,Fin.sum_univ_succ,series,mul_sum]
 simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
 congr 1
 apply sum_congr rfl
 intros
 ring
lemma qno (hu:u∈F.K) (ht:(k:ℝ)*(k+1)≤ exp a)
  (hx : ¬qg F u a) (n:ℕ):Function.Injective (series (n:=n) (k:=k) u):=by
 intro f g he
 by_contra h
 apply hx
 apply qkP hu (p:=digits f - digits g) _ _ _ ht
 ·intro h'
  apply h
  funext i
  have hb:=congrArg (fun p:ℤ[X]=>p.coeff i) (sub_eq_zero.mp h')
  simp only [qcJ,Int.natCast_inj] at hb
  exact Fin.ext hb
 ·rw [eval₂_sub,qeK,qeK,he,sub_self]
 intro j
 rw [coeff_sub]
 by_cases hj:j < n
 ·let i:Fin n:=⟨j,hj⟩
  change |(↑((digits f).coeff i - (digits g).coeff i):ℝ)| ≤ k
  rw [qcJ,qcJ]
  push_cast
  apply abs_sub_le_iff.mpr
  constructor <;> refine (sub_le_self _ (by positivity)).trans ?_ <;> exact_mod_cast (Fin.isLt _).le
 ·rw [qfg _ (le_of_not_gt hj),qfg _ (le_of_not_gt hj)]
  simp
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P Q V U A B:Finset ℂ} {D:Finset qf} {x y p t z:ℂ} {s:qf} {c:qj} {K:ℝ} {k m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v γ:ℂ} {a b d e h:ℝ} {i j l:ℕ}
def Run (P:Finset ℂ) (k:ℕ):=∃ γ:ℂ,γ≠0 ∧ ∀ i:Fin k,(i.val:ℂ)*γ∈P
lemma Run.mono (h:Run P k) (hk:m≤ k) (hp:P⊆Q):Run Q m:=by
 obtain ⟨γ,hγ,ht⟩:=h
 exact ⟨γ,hγ,fun i=>hp (ht (i.castLE hk))⟩
lemma qnn (h : ∀ i:Fin k,(i.val:ℂ)*γ∈B)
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
  · rw [pow_succ']
    exact card_add_le.trans (Nat.mul_le_mul_left _ (card_smul_finset_le.trans hD))
  obtain ⟨a,ha,b,hb,he⟩:=mem_add.mp (hd fun i=>f i.succ)
  obtain ⟨d,h₁,e,h₂,h₃⟩:=mem_add.mp (hs (mem_add.mpr
    ⟨_,h (f 0),_,mem_smul_finset.mpr ⟨_,hb,rfl⟩,rfl⟩))
  refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,h₁,_,mem_smul_finset.mpr ⟨_,ha,rfl⟩,rfl⟩,_,h₂,?_⟩
  simp only [smul_eq_mul] at h₃ ⊢
  rw [qnp,add_mul,mul_assoc,←he]
  linear_combination h₃
lemma Run.qke (h:Run B k) (hs:B+u • U⊆A+U) (h₀:0∈U)
  (hu:u∈F.K) (ht:(k:ℝ)*(k+1)≤ exp a) (hx : ¬qg F u a):k≤ A.card:=by
 obtain ⟨γ,hγ,h⟩:=h
 apply qpo (m:=U.card)
 intro n
 obtain ⟨D,hD,hh⟩:=qnn h hs h₀ n
 have hi:Function.Injective (fun f:Fin n→ Fin k=>series u f*γ):=
  fun _ _ he=>qno hu ht hx n (mul_right_cancel₀ hγ he)
 have hq:=card_le_card_of_injOn (s:=univ) _ (fun f _=>hh f) hi.injOn
 simpa [Fintype.card_fun] using hq.trans (card_add_le.trans (Nat.mul_le_mul_right _ hD))
def region (P:Finset ℂ) (j:ℕ):=j • P - j • P
lemma qkI (ht:V⊆P) (hb:B⊆region P j) :
  (V - (B+P)).card≤(region P (j+1)).card:=by
 apply card_le_card
 intro z hz
 obtain ⟨v,hv,_,hu,rfl⟩:=mem_sub.mp hz
 obtain ⟨b,hb',p,hp,rfl⟩:=mem_add.mp hu
 obtain ⟨a,ha,b',hb'',rfl⟩:=mem_sub.mp (hb hb')
 rw [region,succ_nsmul]
 exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hb'',_,ht hv,rfl⟩,
  _,mem_add.mpr ⟨_,ha,_,hp,rfl⟩,by ring⟩
lemma qmW (ht:V⊆copy P u v) :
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
lemma qnb (hp:ql.Small P k) (hb:B⊆region P j)
  (hs:V⊆P) (ht:V⊆copy P u v) :
  (V.card:ℝ)*((B+u • (P-P)+P).card:ℝ)≤ exp ((2*j+5)*k)*P.card^2:=by
 have h₁:=(Nat.cast_le (α:=ℝ) |>.mpr (qkI hs hb)).trans (hp.growth _ _)
 have hh:=hp.growth 2 1
 rw [one_smul] at hh
 have h₂:=(Nat.cast_le (α:=ℝ) |>.mpr (qmW ht)).trans hh
 have h₃:=(Nat.cast_le (α:=ℝ)).mpr (ruzsa_triangle_inequality_add_sub_add
  (B+P) V (u • (P-P)))
 rw [Nat.cast_mul,Nat.cast_mul] at h₃
 rw [add_right_comm]
 refine h₃.trans ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_)
 rw [mul_mul_mul_comm,←exp_add,sq]
 push_cast
 congr 2 <;> ring
lemma Run.qlr (hp:ql.Small P k) (h:Run (region P j) m)
  (hs:V⊆P) (ht:V⊆copy P u v) (hu:u∈F.K)
  (he:(m:ℝ)*(m+1)≤ exp a) (hx : ¬qg F u a) :
  (V.card:ℝ)*m≤ exp ((2*j+5)*k)*P.card:=by
 by_cases hv:V.Nonempty
 ·have hz:0∈P-P:=by
    obtain ⟨p,h⟩:=hp.nonempty
    exact mem_sub.mpr ⟨p,h,p,h,sub_self _⟩
  have hv':(0:ℝ) < V.card:=by exact_mod_cast card_pos.mpr hv
  have hc:((region P j+u • (P-P)+P).card:ℝ) ≤
      (exp ((2*j+5)*k)*P.card/V.card)*P.card:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ hv',mul_comm _ (V.card:ℝ),mul_assoc,←sq]
    exact qnb hp (Subset.refl _) hs ht
  obtain ⟨A,_,ha,hb⟩:=ruzsa_covering_add hp.nonempty hc
  have hd:=(Nat.cast_le.mpr (h.qke hb hz hu he hx)).trans ha
  rw [mul_comm]
  exact (le_div_iff₀ hv').mp hd
 ·rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
  positivity
lemma qiM (hu:u≠0) (V:Finset ℂ) (v:ℂ) (h:V⊆P)
  (he : ∀ x∈V,u*x+v∈P) :
  copy V u v⊆P∧copy V u v⊆copy P u v∧(copy V u v).card=V.card:=by
 refine ⟨?_,image_mono _ h,qiL _ hu _⟩
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
 exact he x hx
lemma overlap (hp:ql.Small P k) (h:Run (region P j) m)
  (hs:V⊆P) (ht : ∀ x∈V,u*x+v∈P) (hu:u∈F.K) (hu':u≠0)
  (ha:10≤ a) (hm:exp (a/4)≤ m) (hx : ¬qg F u a) :
  (V.card:ℝ)≤ exp ((2*j+5)*k - a/4)*P.card:=by
 obtain ⟨l,hl,hl',hl''⟩:=qpK _ ha hm
 obtain ⟨h₁,h₂,h₃⟩:=qiM hu' _ _ hs ht
 have ht₀:=(h.mono hl (Subset.refl _)).qlr hp h₁ h₂ hu hl'' hx
 rw [h₃] at ht₀
 rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
 exact (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)).trans ht₀
lemma qew (p:Chart P ι) (i:ι):Run (region P 4) (p.M i):=by
 refine ⟨p.β i,p.proper.nonzero i,fun t=>p.inside ?_⟩
 rw [←p.proper.image,←Int.cast_natCast,←vL]
 apply mem_image_of_mem
 apply Fintype.mem_piFinset.mpr
 intro l
 by_cases he:l=i
 ·subst l
  simp [interval,t.isLt.le]
 ·simp [Pi.single_eq_of_ne he,interval]
lemma qaL (P:Finset ℂ) (m:ℕ):region P m=m • (P-P):=by
 induction m with
 | zero =>
  ext z
  simp [region,Finset.mem_sub]
 | succ m ih =>
  rw [region,succ_nsmul,succ_nsmul,←ih,region]
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
    obtain ⟨c,hc,x,hx,rfl⟩:=mem_add.mp ha
    obtain ⟨d,hd,y,hy,rfl⟩:=mem_add.mp hb
    exact mem_add.mpr ⟨_,mem_sub.mpr ⟨_,hc,_,hd,rfl⟩,_,mem_sub.mpr ⟨_,hx,_,hy,rfl⟩,by ring⟩
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hz
    obtain ⟨c,hc,d,hd,rfl⟩:=mem_sub.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hb
    exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hc,_,hx,rfl⟩,_,mem_add.mpr ⟨_,hd,_,hy,rfl⟩,by ring⟩
lemma qjl (P:Finset ℂ):(P-P)-(P-P)=region P 2:=by
 rw [qaL,two_smul]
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
lemma qjm (hp:ql.Small P k):ql.Small (P-P) (4*k):=by
 refine ⟨Nat.mul_pos (by decide) hp.pos,hp.nonempty.sub hp.nonempty,?_⟩
 rw [qjl]
 apply (hp.growth 2 2).trans
 push_cast
 have hs:=card_le_card_sub_right (s:=P) hp.nonempty
 rw [show (2:ℝ)+2=4 by norm_num]
 gcongr
lemma qjk (hp:P.Nonempty) (j:ℕ):region P j⊆region (P-P) j:=by
 have hz:0∈P-P:=by
  obtain ⟨x,hx⟩:=hp
  exact mem_sub.mpr ⟨_,hx,_,hx,sub_self _⟩
 have hs:P-P⊆(P-P)-(P-P):=fun x hx =>
  mem_sub.mpr ⟨x,hx,_,hz,sub_zero _⟩
 rw [qaL,qaL]
 exact nsmul_subset_nsmul hs (hs hz) le_rfl
lemma qeJ (hp:ql.Small P k) (h:Run (region P 4) m)
  (hs:V⊆P-P) (ht : ∀ x∈V,u*x+v∈P-P) (hu:u∈F.K) (hu':u≠0)
  (ha:10≤ a) (hm:exp (a/4)≤ m) (hx : ¬qg F u a) :
  (V.card:ℝ)≤ exp (53*k - a/4)*P.card:=by
 have hb:=overlap (qjm hp) (h.mono le_rfl (qjk hp.nonempty 4)) hs ht
  hu hu' ha hm hx
 refine hb.trans ((mul_le_mul_of_nonneg_left hp.diff (exp_pos _).le).trans_eq ?_)
 rw [←mul_assoc,←exp_add]
 push_cast
 congr 2
 ring
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {U B:Finset ℂ} {x y z:ℂ} {H K:ℝ} {m n:ℕ} {F:qb}
variable {u v:ℂ} {a h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
def inc (F:qb):𝓞 F.K →+* ℂ:=F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma qaA (F:qb):Function.Injective (inc F):=by
 intro x y he
 apply Subtype.ext
 exact F.K.subtype.injective he
lemma vA (F:qb) (u:ℂ) (H:ℝ) :
  Whole F u H ↔ ∃ v∈qe.box F.K H,inc F v=u:=by
 have he (x:F.K):IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x:=
  isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
 constructor
 ·rintro ⟨hi,x,rfl,hx⟩
  exact ⟨⟨x,(he x).mp hi⟩,qe.qA.mpr hx,rfl⟩
 ·rintro ⟨v,hv,rfl⟩
  exact ⟨(he _).mpr v.property,v,rfl,qe.qA.mp hv⟩
def pick (F:qb) (x:ℂ):F.K:=if hx:x∈F.K then ⟨x,hx⟩ else 0
lemma qD (hx:x∈F.K):(pick F x:ℂ)=x:=by simp [pick,hx]
lemma pick_add (hx:x∈F.K) (hy:y∈F.K):pick F (x+y)=pick F x+pick F y:=by
 apply Subtype.ext
 rw [qD (F.K.add_mem hx hy),Subfield.coe_add,qD hx,qD hy]
@[simp] theorem qsC (x:F.K):pick F (x:ℂ)=x:=by simp [pick,x.property]
lemma qfS (hx:x∈F.K) (hy:y∈F.K):pick F (x-y)=pick F x - pick F y:=by
 apply Subtype.ext
 rw [qD (F.K.sub_mem hx hy),Subfield.coe_sub,qD hx,qD hy]
lemma qbb (hx:x∈F.K) (hy:y∈F.K):pick F (x*y)=pick F x*pick F y:=by
 apply Subtype.ext
 rw [qD (F.K.mul_mem hx hy),Subfield.coe_mul,qD hx,qD hy]
lemma vD (hx:x∈F.K) (hz:x≠0):pick F x≠0:=by
 intro he
 exact hz ((qD hx).symm.trans (by rw [he]; rfl))
lemma picked (h:qw F x H) (σ:F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H:=by
 obtain ⟨z,rfl,hz⟩:=h
 simpa using hz σ
lemma qiA {x:𝓞 L₀} (hx:x∈qe.box L₀ H) (hH:1≤ H)
  (σ:L₀ →+* ℂ) :
  (Ideal.absNorm (qh x):ℝ)≤ H^Module.finrank ℚ L₀ * ‖emb σ x‖:=by
 rw [qae,←prod_erase_mul univ _ (mem_univ σ)]
 refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
 calc
  _ ≤ ∏ _∈univ.erase σ,H:=
    prod_le_prod (fun _ _=>norm_nonneg _) fun τ _=>qe.qA.mp hx τ
  _≤_:=by
    rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Embeddings.card]
    exact pow_le_pow_right₀ hH (Nat.sub_le _ _)
lemma qba {x:𝓞 L₀} (hx:x≠0):0 < Ideal.absNorm (qh x):=
 Nat.pos_of_ne_zero fun h=>(qH.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
lemma cofactor {x:𝓞 L₀} (hx:x∈qe.box L₀ H) (hH:1≤ H) (hz:x≠0) :
  ∃ z∈qe.box L₀ (H^Module.finrank ℚ L₀),
    x*z=(Ideal.absNorm (qh x):𝓞 L₀):=by
 obtain ⟨z,he⟩:=Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (qh x))
 refine ⟨z,qe.qA.mpr fun σ => ?_,he.symm⟩
 have hp:0 < ‖emb σ x‖:=norm_pos_iff.mpr (by
  change σ (x:L₀)≠0
  exact (map_ne_zero σ).mpr (fun h=>hz (Subtype.ext h)))
 have ht:=qiA hx hH σ
 have hu:=congrArg (fun y => ‖emb σ y‖) he
 simp only [map_natCast,Complex.norm_natCast,map_mul,norm_mul] at hu
 rw [hu,mul_comm] at ht
 exact le_of_mul_le_mul_right ht hp
lemma qgG (h:Whole F x H) (hz:x≠0) (hH:1≤ H) :
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ H^F.degree∧Whole F ((m:ℂ)*x⁻¹) (H^F.degree):=by
 obtain ⟨v,hv,rfl⟩:=(vA F x H).mp h
 have h₀:v≠0:=fun h=>hz (by rw [h,map_zero])
 obtain ⟨z,ht,he⟩:=cofactor hv hH h₀
 refine ⟨_,qba h₀,qcg hv,(vA ..).mpr ⟨z,ht,?_⟩⟩
 rw [←div_eq_mul_inv,eq_div_iff hz,mul_comm,←map_mul,he,map_natCast]
lemma vB (F:qb) (m:ℕ):Whole F (m:ℂ) m:=
 ⟨isIntegral_natCast _,(m:F.K),by simp,fun σ=>by simp⟩
lemma qdH (h:Whole F x H) (m:ℕ):Whole F ((m:ℂ)*x) (m*H):=
 (vB ..).mul h
lemma qbx (h:qg F u a):0≤ a:=by
 obtain ⟨m,hm,h₁,_⟩:=h
 exact one_le_exp_iff.mp ((by exact_mod_cast hm:(1:ℝ)≤ m).trans h₁)
lemma qbw (h:qg F u a) (hu:u≠0) :
  qg F u⁻¹ ((F.degree+1)*a):=by
 have ha:=qbx h
 obtain ⟨m,hm,h₁,h₂⟩:=h
 obtain ⟨n,hn,h₃,h₄⟩:=qgG h₂ (mul_ne_zero (by exact_mod_cast hm.ne') hu)
  (one_le_exp_iff.mpr ha)
 rw [qg,add_mul,one_mul,exp_add,exp_nat_mul]
 refine ⟨n,hn,h₃.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr ha)),?_⟩
 have ht:=qdH h₄ m
 have h₀:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 rw [show (m:ℂ)*(n*((m:ℂ)*u)⁻¹)=n*u⁻¹ by field_simp] at ht
 rw [mul_comm _ (exp a)]
 exact ht.mono (mul_le_mul_of_nonneg_right h₁ (by positivity))
def qeC (F:qb) (a:ℝ):=exp a*(2*exp a+1)^F.degree
lemma qiV (h : ∀ u∈U,qg F u a):(U.card:ℝ)≤ qeC F a:=by
 let I:=Icc 1 ⌊exp a⌋₊
 let B:=qe.box F.K (exp a)
 have hs:U⊆(I ×ˢ B).image fun z=>inc F z.2/z.1:=by
  intro u hu
  obtain ⟨m,hm,hh,ht⟩:=h _ hu
  obtain ⟨x,hx,he⟩:=(vA ..).mp ht
  have hz:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  exact mem_image.mpr ⟨(m,x),mem_product.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor hh⟩,hx⟩,
    by simp only [he,mul_div_cancel_left₀ _ hz]⟩
 refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
 rw [card_product,Nat.cast_mul]
 have hh:(I.card:ℝ)≤ exp a:=by
  simpa [I] using Nat.floor_le (exp_pos a).le
 exact mul_le_mul hh (qe.qes F.K (exp_pos _).le) (by positivity) (exp_pos _).le
lemma qeD (h : ∀ u∈U,qg F u a) (ha:0≤ a) :
  (U.card:ℝ)≤ exp ((F.degree+1)*(a+101)):=by
 apply (qiV h).trans
 unfold qeC
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [max_eq_left (by linarith:0≤100+a)]
 nlinarith
lemma qft (h:qg F u a):qw F u (exp a):=by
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
lemma qkO (h:qg F u a) (hu:u≠0) (σ:F.K →+* ℂ) :
  |log ‖σ (pick F u)‖| ≤ (F.degree+1)*a:=by
 have hz:0 < ‖σ (pick F u)‖:=norm_pos_iff.mpr ((map_ne_zero σ).mpr (vD h.mem hu))
 have ht:=log_le_log hz (picked (qft h) σ)
 rw [log_exp] at ht
 have he:pick F u⁻¹=(pick F u)⁻¹:=by
  apply Subtype.ext
  rw [qD (F.K.inv_mem h.mem),Subfield.coe_inv,qD h.mem]
 have hh:=picked (qft (qbw h hu)) σ
 rw [he,map_inv₀,norm_inv] at hh
 have hl:=log_le_log (inv_pos.mpr hz) hh
 rw [log_inv,log_exp] at hl
 exact abs_le.mpr ⟨by linarith,ht.trans (le_mul_of_one_le_left (qbx h) (by simp))⟩
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {U:Finset ℂ} {x p:ℂ} {R K:ℝ} {F:qb}
variable {u v:ℂ} {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {σ:F.K →+* ℂ}
open IsDedekindDomain qu
def rates (F:qb) (x:ℂ) (p:Place F.K):=val p (pick F x)
def logs (F:qb) (x:ℂ) (σ:F.K →+* ℂ):=log ‖σ (pick F x)‖
def flags (F:qb) (x:ℂ) (σ:F.K →+* ℂ):=⌊logs F x σ⌋
lemma qkY (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0)
  (he:flags F u=flags F v) (σ:F.K →+* ℂ) :
  ‖σ (pick F u/pick F v)‖ ≤ exp 1:=by
 have ht:=congrFun he σ
 have h:logs F u σ≤1+logs F v σ:=by
  unfold flags at ht
  linarith [Int.floor_le (logs F v σ),Int.lt_floor_add_one (logs F u σ),congrArg (Int.cast (R:=ℝ)) ht]
 have hp:0 < ‖σ (pick F u)‖:=norm_pos_iff.mpr ((map_ne_zero σ).mpr (vD hu hu'))
 have hq:0 < ‖σ (pick F v)‖:=norm_pos_iff.mpr ((map_ne_zero σ).mpr (vD hv hv'))
 rw [map_div₀,norm_div,div_le_iff₀ hq,←log_le_log_iff hp (by positivity),log_mul (by positivity) hq.ne',log_exp]
 exact h
set_option maxHeartbeats 1600000 in
lemma qhh (hh : ∀ u∈U,u∈F.K∧u≠0)
  (hr : ∀ u∈U, ∀ v∈U,rates F u=rates F v)
  (hf : ∀ u∈U, ∀ v∈U,flags F u=flags F v) :
  (U.card:ℝ)≤(2*exp 1+1)^F.degree:=by
 obtain rfl|⟨v,hv⟩:=U.eq_empty_or_nonempty
 ·simp only [card_empty,Nat.cast_zero]
  positivity
 obtain ⟨hm,hz⟩:=hh _ hv
 have hs:U⊆(qe.box F.K (exp 1)).image (fun x=>inc F x*v):=by
  intro u hu
  obtain ⟨hn,hq⟩:=hh _ hu
  have ht (p:Place F.K):val p (pick F u/pick F v)≤1:=by
    have he:val p (pick F u)=val p (pick F v):=congrFun (hr _ hu _ hv) p
    rw [map_div₀,he,div_self (show val p (pick F v)≠0 by
      exact (map_ne_zero _).mpr (vD hm hz))]
  obtain ⟨x,hx⟩:=HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) _ _ ht
  refine mem_image.mpr ⟨x,qe.qA.mpr fun σ => ?_,?_⟩
  · change ‖σ (algebraMap _ F.K x)‖ ≤ _
    rw [hx]
    exact qkY hn hm hq hz (hf _ hu _ hv) σ
  change (↑(algebraMap _ F.K x):ℂ)*v=u
  rw [hx,Subfield.coe_div,qD hn,qD hm,div_mul_cancel₀ _ hz]
 exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (qe.qes _ (exp_pos _).le)
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P U A B:Finset ℂ} {E:Finset qf} {g:qc} {x y p t z:ℂ} {s:qf} {H Y K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u v w:ℂ} {a b e h T:ℝ} {i j l:ℕ} {G:qb}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
def qeX (F:qb) (a:ℝ):=⌈(F.degree+1)*a+1⌉₊
lemma qgY (ha:0≤ a) (h : ∀ u∈U,u≠0∧qg F u a) :
  ((U.image (flags F)).card:ℝ)≤(2*((F.degree+1)*a+2)+1)^F.degree:=by
 let m:=qeX F a
 have hs:U.image (flags F)⊆sides (fun _=>m):=by
  intro v hv
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
  apply Fintype.mem_piFinset.mpr
  intro σ
  apply mem_Icc.mpr
  have hb:(F.degree+1)*a+1≤(m:ℝ):=Nat.le_ceil _
  have hx : |logs F u σ| ≤ (F.degree+1)*a:=qkO (h _ hu).2 (h _ hu).1 σ
  unfold flags
  have he:=abs_le.mp hx
  have hh:=Int.lt_floor_add_one (logs F u σ)
  have hl:=Int.floor_le (logs F u σ)
  exact_mod_cast (show -(m:ℝ)≤(⌊logs F u σ⌋:ℝ)∧(⌊logs F u σ⌋:ℝ)≤ m from ⟨by linarith,by linarith⟩)
 apply (Nat.cast_le.mpr (card_le_card hs)).trans
 rw [vo,prod_const,card_univ,NumberField.Embeddings.card]
 push_cast
 have ht:(m:ℝ)≤(F.degree+1)*a+2:=by
  unfold m qeX
  linarith [Nat.ceil_lt_add_one (show 0≤(F.degree+1)*a+1 by positivity)]
 unfold qb.degree at *
 gcongr
def vV (F:qb) (a:ℝ):=
 (2*((F.degree+1)*a+2)+1)^F.degree*(2*exp 1+1)^F.degree
lemma qfM (ha:0≤ a) (h : ∀ u∈U,u≠0∧qg F u a)
  (hr : ∀ u∈U, ∀ v∈U,rates F u=rates F v) :
  (U.card:ℝ)≤ vV F a:=by
 refine qr.jt (fun x hx=>mem_image_of_mem (flags F) hx) (qgY ha h)
  (by positivity) ?_
 intro B hb ht
 exact qhh (fun u hu=>⟨(h _ (hb hu)).2.mem,(h _ (hb hu)).1⟩)
  (fun u hu v hv=>hr _ (hb hu) _ (hb hv)) ht
def scalars (M:Submodule ℚ L₀):Subfield L₀ where
 carrier:={x | ∀ y∈M,x*y∈M}
 add_mem' {x y} hx hy:=fun z hz=>by rw [add_mul]; exact M.add_mem (hx z hz) (hy z hz)
 mul_mem' {x y} hx hy:=fun z hz=>by rw [mul_assoc]; exact hx _ (hy z hz)
 neg_mem' {x} hx:=fun z hz=>by rw [neg_mul]; exact M.neg_mem (hx z hz)
 inv_mem' {x} hx:=qpO M x hx
 zero_mem':=by simp
 one_mem':=by simp
def block (F:qb) (U:Finset ℂ) (n:ℕ):Submodule ℚ F.K:=
 Submodule.span ℚ {z:F.K | (z:ℂ)∈U^n}
lemma qeq (F:qb) (h₁:1∈U) (h:n≤ m) :
  block F U n≤ block F U m:=
 Submodule.span_mono fun _ hz=>pow_subset_pow (Subset.refl _) h₁ h hz
lemma qhZ (h:block F U n=block F U (n+1))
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
def jJ (F:qb) (U:Finset ℂ):Prop:=
 (∀ u∈U,u∈F.K) ∧ ∀ E:Subfield ℂ,(∀ u∈U,u∈E)→ F.K≤ E
lemma jJ.full (h:jJ F U) (h₁:1∈U) : ⊤ ≤ block F U F.degree:=by
 obtain ⟨n,hn,he⟩:=plateau (block F U) fun n=>qeq _ h₁ (Nat.le_succ n)
 have hs:F.K≤(scalars (block F U n)).map F.K.subtype:=by
  apply h.2
  intro u hu
  exact Subfield.mem_map.mpr ⟨⟨_,h.1 _ hu⟩,qhZ he hu,rfl⟩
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
 exact qeq _ h₁ hn h₀
lemma jJ.basis (h:jJ F U) (h₁:1∈U) :
  ∃ B:Module.Basis (Fin F.degree) ℚ F.K, ∀ i,(B i:ℂ)∈U^F.degree:=by
 let e:=Module.Basis.ofSpan (h.full h₁)
 let:=FiniteDimensional.fintypeBasisIndex e
 let t:=Fintype.equivFinOfCardEq (show _=F.degree from (Module.finrank_eq_card_basis e).symm)
 refine ⟨e.reindex t,fun i => ?_⟩
 rw [Module.Basis.reindex_apply]
 exact Module.Basis.ofSpan_subset (h.full h₁) ⟨_,rfl⟩
lemma qmm (h : ∀ u∈U,qg F u b) (hu:u∈U^n) :
  qg F u (n*b):=by
 induction n generalizing u with
 | zero =>
  rw [pow_zero,Finset.mem_one] at hu
  rw [hu,Nat.cast_zero,zero_mul]
  exact qg.one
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
 size : ∀ i,v i∈qe.box F.K (exp a)
lemma jJ.frame (h:jJ F U) (h₁:1∈U) (ht : ∀ u∈U,qg F u a) :
  ∃ (B:Frame F (F.degree*a)) (m:Idx F→ℕ), ∀ i,0 < m i∧(m i:ℝ)≤ exp (F.degree*a) ∧
    ∃ u∈U^F.degree,inc F (B.v i)=(m i:ℂ)*u:=by
 obtain ⟨B,hB⟩:=h.basis h₁
 choose m hm hm' hv using fun i=>qmm ht (hB i)
 choose v hv he using fun i=>(vA ..).mp (hv i)
 have hi (i):IsUnit (m i:ℚ):=isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hm _).ne')
 have hn (i):(v i:F.K)=B.isUnitSMul hi i:=by
  rw [Module.Basis.isUnitSMul,Module.Basis.unitsSMul_apply]
  apply Subtype.ext
  change inc F (v i) = ↑((m i:ℚ) • B i)
  rw [he,Algebra.smul_def]
  simp
 exact ⟨⟨v,B.isUnitSMul hi,hn,hv⟩,m,fun i=>⟨hm i,hm' i,_,hB i,he i⟩⟩
lemma qof {x:𝓞 L₀} (hx : ∀ σ, ‖emb σ x‖ ≤ H) :
  |(Algebra.trace ℤ (𝓞 L₀) x:ℝ)| ≤ Module.finrank ℚ L₀*H:=by
 have he:(Algebra.trace ℤ (𝓞 L₀) x:ℂ) = ∑ σ:L₀→ₐ[ℚ] ℂ,σ (x:L₀):=by
  rw [←trace_eq_sum_embeddings,←qdB]
  simp
 rw [←Complex.norm_intCast,he]
 refine (norm_sum_le _ _).trans ?_
 simpa [AlgHom.card] using (sum_le_sum (s:=univ) (f:=fun σ:L₀→ₐ[ℚ] ℂ => ‖σ (x:L₀)‖)
  (g:=fun _=>H) (fun σ _=>hx σ.toRingHom))
lemma qgB {x y:𝓞 L₀} (hx:x∈qe.box L₀ H) (hy:y∈qe.box L₀ T) :
  |(Algebra.trace ℤ (𝓞 L₀) (x*y):ℝ)| ≤ Module.finrank ℚ L₀*(H*T):=by
 apply qof
 intro σ
 rw [map_mul,norm_mul]
 exact mul_le_mul (qA.mp hx σ) (qA.mp hy σ) (norm_nonneg _)
  ((norm_nonneg _).trans (qA.mp hx σ))
namespace Frame
variable (B₀:Frame F a)
def mat:=Algebra.traceMatrix ℤ B₀.v
lemma qlq (i j:Idx F):B₀.mat i j=Algebra.trace ℤ (𝓞 F.K) (B₀.v i*B₀.v j):=rfl
lemma qaF:(Int.castRingHom ℚ).mapMatrix B₀.mat=Algebra.traceMatrix ℚ B₀.basis:=by
 ext i j
 change ((B₀.mat i j):ℚ)=_
 rw [B₀.qlq,qdB,Algebra.traceMatrix_apply,Algebra.traceForm_apply,←B₀.agrees,←B₀.agrees]
 rfl
lemma qbA:B₀.mat.det≠0:=by
 have ht:=Algebra.discr_not_zero_of_basis ℚ B₀.basis
 rw [Algebra.discr,←B₀.qaF,←RingHom.map_det] at ht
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
lemma qjv (x:𝓞 F.K) (j:Idx F) :
  (B₀.dual x j:ℚ) = ∑ i,B₀.basis.repr (x:F.K) i • Algebra.traceMatrix ℚ B₀.basis j i:=by
 simp only [dual,qdB,Algebra.traceMatrix_apply,←map_smul,←map_sum,Module.Basis.sum_repr]
 rw [Algebra.traceForm_apply,←B₀.agrees]
 rfl
lemma qmM (x:𝓞 F.K) (i:Idx F) :
  (B₀.rep x i:ℚ)=B₀.basis.repr (x:F.K) i*B₀.mat.det:=by
 have ht (A:Matrix (Idx F) (Idx F) ℤ) :
    (A.det:ℚ)=((Int.castRingHom ℚ).mapMatrix A).det:=RingHom.map_det (Int.castRingHom ℚ) A
 have he:(Int.castRingHom ℚ).mapMatrix (B₀.mat.updateCol i (B₀.dual x)) =
    (Algebra.traceMatrix ℚ B₀.basis).updateCol i
      (fun j => ∑ l,B₀.basis.repr (x:F.K) l • Algebra.traceMatrix ℚ B₀.basis j l):=by
  rw [←B₀.qaF]
  change (B₀.mat.updateCol i (B₀.dual x)).map (Int.castRingHom ℚ)=_
  rw [Matrix.map_updateCol,B₀.qaF]
  congr 1
  ·exact B₀.qaF
  exact funext (B₀.qjv x)
 rw [rep,ht,ht,he,B₀.qaF,Matrix.det_updateCol_sum,smul_eq_mul]
lemma qeP (x:𝓞 F.K) :
  (B₀.mat.det:ℂ)*inc F x = ∑ i,(B₀.rep x i:ℂ)*inc F (B₀.v i):=by
 have he:((B₀.mat.det:ℚ) • (x:F.K)) =
    ∑ i,(B₀.rep x i:ℚ) • (B₀.v i:F.K):=by
  simp_rw [B₀.qmM,B₀.agrees,mul_comm _ (B₀.mat.det:ℚ),mul_smul,←Finset.smul_sum,
    Module.Basis.sum_repr]
 have hh:=congrArg F.K.subtype he
 simp only [Algebra.smul_def,map_sum,map_mul,map_intCast] at hh
 simpa using! hh
end Frame
def qG (F:qb) (a:ℝ):=2*F.degree*(F.degree+a)
namespace Frame
variable (B₀:Frame F a)
lemma qaE (i j:Idx F) :
  |(B₀.mat i j:ℝ)| ≤ F.degree*(exp a*exp a):=
 qgB (B₀.size i) (B₀.size j)
lemma qeH (F:qb) (a:ℝ) :
  ((Fintype.card (Idx F):ℝ)*(F.degree*(exp a*exp a)))^Fintype.card (Idx F)
    ≤ exp (qG F a):=by
 rw [Fintype.card_fin]
 have hc:Cap (F.degree:ℝ) F.degree:=qbk (by positivity) le_rfl
 unfold qG
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 exact le_of_eq (by ring)
lemma jP : |(B₀.mat.det:ℝ)| ≤ exp (qG F a):=
 (qpk B₀.qaE (by positivity)).trans (qeH F a)
include B₀ in
lemma qjo : |(NumberField.discr F.K:ℝ)| ≤ exp (qG F a):=by
 apply le_trans _ B₀.jP
 rw [←Int.cast_abs,←Int.cast_abs]
 exact_mod_cast Int.le_of_dvd (abs_pos.mpr B₀.qbA) (by simpa [abs_dvd,dvd_abs] using B₀.divides)
include B₀ in
lemma qeL:log |(NumberField.discr F.K:ℝ)| ≤ qG F a:=by
 have hn:=NumberField.discr_ne_zero F.K
 simpa using log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) B₀.qjo
lemma qmL (ha:0≤ a) (hH:0 < H) {x:𝓞 F.K}
  (hx:x∈qe.box F.K H) (j:Idx F) :
  |(B₀.rep x j:ℝ)| ≤ H*exp (qG F a):=by
 have hv (i) : |(B₀.dual x i:ℝ)| ≤ H*(F.degree*(exp a*exp a)):=by
  apply (qgB (B₀.size i) hx).trans
  change F.degree*(exp a*H)≤_
  rw [mul_comm (exp a) H,←mul_assoc,mul_comm (F.degree:ℝ) H,mul_assoc]
  gcongr
  exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp_iff.mpr ha)
 exact (qpm B₀.qaE (by positivity) hH hv j).trans
  (mul_le_mul_of_nonneg_left (qeH F a) hH.le)
end Frame
lemma qje (h:G.K≤ F.K):G.degree≤ F.degree:=by
 let f:G.K→ₗ[ℚ] F.K:=(Subfield.inclusion h).toRatAlgHom.toLinearMap
 have hi:Function.Injective f:=(Subfield.inclusion h).injective
 exact LinearMap.finrank_le_finrank_of_injective hi
lemma generate (hh : ∀ u∈U,u∈F.K) (h : ∀ u∈U, ‖u‖ = 1) :
  ∃ G:qb,G.K≤ F.K∧G.degree≤ F.degree∧jJ G U:=by
 let E:=Subfield.closure (U:Set ℂ)
 have hs:E≤ F.K:=Subfield.closure_le.mpr fun _ hu=>hh _ hu
 let f:E→ₗ[ℚ] F.K:=(Subfield.inclusion hs).toRatAlgHom.toLinearMap
 have hi:Function.Injective f:=(Subfield.inclusion hs).injective
 let:FiniteDimensional ℚ E:=FiniteDimensional.of_injective f hi
 let:NumberField E:={}
 let G:qb:=⟨E,qnJ h⟩
 exact ⟨G,hs,qje (G:=G) hs,fun _ hu=>Subfield.subset_closure hu,
  fun _ ht=>Subfield.closure_le.mpr fun _ hu=>ht _ hu⟩
lemma qii (h:G.K≤ F.K) (hx:x∈G.K) (hc:qw F x H):qw G x H:=by
 let:Algebra G.K F.K:=(Subfield.inclusion h).toAlgebra
 let:Algebra.IsAlgebraic G.K F.K:=Algebra.IsAlgebraic.tower_top (K:=ℚ) G.K
 refine ⟨⟨x,hx⟩,rfl,fun σ => ?_⟩
 obtain ⟨τ,hτ⟩:=qpe (L:=F.K) σ
 rw [←hτ]
 exact hc.bound (h hx) τ
lemma qkN (h:G.K≤ F.K) (hx:x∈G.K) (hc:qg F x a):qg G x a:=by
 obtain ⟨m,hm,hb,hi,ht⟩:=hc
 exact ⟨m,hm,hb,hi,qii h (G.K.mul_mem (by simp) hx) ht⟩
lemma qoE (h:Whole F x (exp a)) (ha:0≤ a):qg F x a:=
 ⟨1,one_pos,by simpa using one_le_exp_iff.mpr ha,by simpa⟩
lemma qhn (p:qcq P F Y) :
  log |(NumberField.discr F.K:ℝ)| ≤ qG F (F.degree*exp Y):=by
 have hh : ∀ x∈insert 1 P,qg F x (exp Y):=by
  intro x hx
  obtain rfl|hx:=mem_insert.mp hx
  ·exact qg.one.mono (exp_pos _).le
  exact qoE (p.whole _ hx) (exp_pos _).le
 have hg:jJ F (insert 1 P):=by
  refine ⟨fun _ hx=>(hh _ hx).mem,fun E he=>p.minimal E ⟨1,0,one_ne_zero,fun x hx => ?_⟩⟩
  simpa using he x (mem_insert_of_mem hx)
 obtain ⟨B,_,_⟩:=hg.frame (mem_insert_self ..) hh
 exact B.qeL
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P V U:Finset ℂ} {x y p t z:ℂ} {s:qf} {k m n r:ℕ} {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β:ι→ℂ} {M:ι→ℕ}
variable {u v w:ℂ} {a b d h:ℝ} {i j l:ℕ}
def Hit (P:Finset ℂ) (u:ℂ) (a:ℝ):=
 ∃ v:ℂ, ∃ V⊆P,V⊆copy P u v∧(P.card:ℝ)≤ exp a*V.card
def Close (P:Finset ℂ) (u:ℂ) (a:ℝ):=((u • P-P).card:ℝ)≤ exp a*P.card
lemma qiN (h:V⊆copy P u v):(u • P - V).card≤(P-P).card:=by
 apply le_trans _ (card_image_le (s:=P-P) (f:=fun x=>u*x-v))
 apply card_le_card
 intro x hx
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hx
 obtain ⟨p,hp,rfl⟩:=mem_smul_finset.mp ha
 obtain ⟨q,hq,rfl⟩:=mem_image.mp (h hb)
 exact mem_image.mpr ⟨_,mem_sub.mpr ⟨_,hp,_,hq,rfl⟩,by simp only [smul_eq_mul]; ring⟩
lemma Hit.close (h:Hit P u a) (hp:ql.Small P k):Close P u (a+2*k):=by
 obtain ⟨v,V,hv,ht,he⟩:=h
 have hn:(0:ℝ) < P.card:=by exact_mod_cast card_pos.mpr hp.nonempty
 have hb:=(ruzsa_triangle_inequality_sub_sub_sub (u • P) V P).trans
  (Nat.mul_le_mul (qiN ht) (card_le_card (sub_subset_sub (Subset.refl _) hv)))
 have hl:((u • P-P).card:ℝ)*V.card≤((P-P).card:ℝ)^2:=by rw [sq]; exact_mod_cast hb
 apply le_of_mul_le_mul_right _ hn
 calc
  _≤((u • P-P).card:ℝ)*(exp a*V.card):=by gcongr
  _=exp a*(((u • P-P).card:ℝ)*V.card):=by ring
  _≤ exp a*(exp k*P.card)^2:=
    mul_le_mul_of_nonneg_left (hl.trans (pow_le_pow_left₀ (by positivity) hp.diff _)) (exp_pos _).le
  _=_:=by rw [exp_add,two_mul,exp_add]; ring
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
 rw [card_smul_finset₀ hu P,qpP P] at hh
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
lemma qiv (hp:ql.Small P k)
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
lemma qez (hu:u∈U):u • P⊆cloud P U:=
 subset_biUnion_of_mem (fun u=>u • P) hu
lemma qiw (hc : ∀ u∈U,Close P u a) (hn:0 < P.card) :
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
lemma qix (h:(U.card:ℝ)≤ exp d):((cloud P U).card:ℝ)≤ exp d*P.card:=by
 have hh:=card_biUnion_le_card_mul U (fun u=>u • P) P.card fun _ _=>card_smul_finset_le
 rw [cloud]
 exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; gcongr)
lemma qiy (h:(U.card:ℝ)≤ exp d) (h₁:1∈U) (hn:0 < P.card)
  (hc : ∀ u∈U,Close P u a) (ha:0≤ a) (hd:0≤ d) :
  ql.Small (cloud P U) ⌈2*(a+d)+1⌉₊:=by
 have ht:P⊆cloud P U:=by simpa using (qez (P:=P) h₁)
 refine ⟨Nat.ceil_pos.mpr (by positivity),(card_pos.mp hn).mono ht,(qiw hc hn).trans ?_⟩
 calc
  _≤(exp d)^2*(exp (a+a)*P.card):=by gcongr
  _=exp (2*(a+d))*P.card:=by rw [sq,←exp_add,←mul_assoc,←exp_add]; congr 2;ring
  _≤_:=mul_le_mul (exp_le_exp.mpr ((le_add_of_nonneg_right zero_le_one).trans
    (Nat.le_ceil _))) (Nat.cast_le.mpr (card_le_card ht)) (by positivity) (by positivity)
lemma qlz (hu:u∈U) (hp:x∈region P j):u*x∈region (cloud P U) j:=by
 have ht : ∀ j:ℕ, ∀ x∈j • P,u*x∈j • cloud P U:=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih =>
    intro y hy
    rw [succ_nsmul] at hy ⊢
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hy
    exact mem_add.mpr ⟨_,ih _ ha,_,qez hu (mem_smul_finset.mpr ⟨_,hb,rfl⟩),
      by rw [mul_add];rfl⟩
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hp
 exact mem_sub.mpr ⟨_,ht _ _ ha,_,ht _ _ hb,(mul_sub ..).symm⟩
lemma qnT {f:ι→ℂ} (h : ∀ i,f i∈region P j) :
  ∑ i,f i∈region P (Fintype.card ι*j):=by
 rw [qaL,mul_smul,←card_univ]
 exact qpR _ (fun i _=>(qaL _ _) ▸ h i)
def vy (r k:ℕ) (a:ℝ):=k+r*(a+2*k)
def qaR (r k:ℕ) (a:ℝ):=8*r*(2*(vy r k a+r+1)+2)+(r+1)
def wordSet (P:Finset ℂ) (w:ι→ℂ):=
 region (cloud P (insert 1 (univ.image w))) (Fintype.card ι*4)
lemma qoG (hp:ql.Small P k) (ha:0≤ a)
  (h₁:1∈U) (ht:(U.card:ℝ)≤ exp (r+1))
  (hc : ∀ u∈U,Close P u (vy r k a)) :
  ((region (cloud P U) (r*4)).card:ℝ)≤ exp (qaR r k a)*P.card:=by
 have hz:0≤ vy r k a:=by unfold vy; positivity
 have hh:=qiy ht h₁ (card_pos.mpr hp.nonempty) hc hz (by positivity)
 have he:=Nat.ceil_lt_add_one
  (show 0≤2*(vy r k a+(r+1))+1 by positivity)
 refine (hh.growth (r*4) (r*4)).trans ?_
 refine (mul_le_mul_of_nonneg_left (qix ht) (exp_pos _).le).trans ?_
 rw [←mul_assoc,←exp_add]
 apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
 unfold qaR
 push_cast
 nlinarith [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg r)]
lemma qoF (hp:ql.Small P k) (ha:0≤ a)
  (hs : ∀ u∈U,u≠0∧Hit P u a) {w:ι→ℂ} (hw : ∀ i,w i∈U^Fintype.card ι) :
  ((wordSet P w).card:ℝ)≤ exp (qaR (Fintype.card ι) k a)*P.card:=by
 apply qoG hp ha (mem_insert_self ..)
 ·have ht:=(card_insert_le 1 (univ.image w)).trans (Nat.add_le_add_right card_image_le 1)
  rw [card_univ] at ht
  exact (Nat.cast_le.mpr ht).trans (by push_cast; linarith [add_one_le_exp (Fintype.card ι+1)])
 intro x hx
 rcases mem_insert.mp hx with rfl|h
 ·unfold Close
  rw [one_smul]
  apply hp.diff.trans
  unfold vy
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))) (by positivity)
 obtain ⟨i,_,rfl⟩:=mem_image.mp h
 exact (qiv hp hs (hw i)).2
lemma qoH (p:Chart P ι) (w:κ→ℂ) (f:κ→ι→ℤ)
  (h : ∀ i,f i∈sides p.M) :
  ∑ i,w i*form p.β (f i)∈wordSet P w:=by
 apply qnT
 intro i
 apply qlz (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
 apply p.inside
 rw [←p.proper.image]
 exact mem_image_of_mem _ (h i)
def breadth (a:ℝ):=⌈exp a+1⌉₊
lemma qnE (hm:0 < m) {z:ℤ} (hz : |(z:ℝ)| ≤ exp a*m) :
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
lemma qkF (p:Chart P ι) (w:κ→ℂ) (f:κ→ι→ℤ)
  (h : ∀ i j, |(f i j:ℝ)| ≤ exp a*p.M j) :
  ∑ i,w i*form p.β (f i)∈larger p w a:=by
 choose q hq y hy he using fun i j=>qnE (p.proper.positive j) (h i j)
 let q':κ × ι→ℤ:=fun t=>q t.1 t.2
 have hq':q'∈sides (fun _=>breadth a):=Fintype.mem_piFinset.mpr fun t=>hq _ _
 have hy' : ∀ i,y i∈sides p.M:=fun _=>Fintype.mem_piFinset.mpr fun _=>hy _ _
 refine mem_add.mpr ⟨_,mem_image_of_mem _ hq',_,qoH p w y hy',?_⟩
 rw [offset,←sum_add_distrib]
 apply sum_congr rfl
 intro i _
 rw [←mul_add,←qcP]
 exact congrArg (fun l=>w i*form p.β l) (funext (he i))
lemma qic (ha:0≤ a):2*(breadth a:ℝ)+1≤ exp (a+3):=by
 have hn:=Nat.ceil_lt_add_one (show 0≤ exp a+1 by positivity)
 rw [show a+3=a+1+1+1 by ring,exp_add,exp_add,exp_add]
 have ht (x:ℝ) (hx:0≤ x):2*x≤ x*exp 1:=
  by nlinarith [add_one_le_exp 1]
 unfold breadth
 linarith [ht (exp a) (by positivity),ht (exp a*exp 1) (by positivity),
  ht (exp a*exp 1*exp 1) (by positivity),one_le_exp_iff.mpr ha]
lemma qkE (p:Chart P ι) (w:κ→ℂ) (ha:0≤ a) :
  ((larger p w a).card:ℝ)≤ exp (Fintype.card κ*(Fintype.card ι:ℝ)*(a+3)) *
    (wordSet P w).card:=by
 refine (Nat.cast_le.mpr (card_add_le.trans (Nat.mul_le_mul_right _ card_image_le))).trans ?_
 rw [Nat.cast_mul,vo,prod_const,card_univ,Fintype.card_prod,Nat.cast_pow]
 push_cast
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 refine (pow_le_pow_left₀ (by positivity) (qic ha) _).trans_eq ?_
 rw [←exp_nat_mul,Nat.cast_mul]
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P Q V U A B:Finset ℂ} {D E:Finset qf} {S:Finset qj} {g:qc} {x y p t z:ℂ} {s:qf} {c:qj} {C H R J K:ℝ} {k m n r:ℕ} {F:qb} {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {β:ι→ℂ} {M:ι→ℕ}
variable {u v w:ℂ} {a b d e h Z T:ℝ} {i j l:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {σ τ:F.K →+* ℂ}
def lin (F:qb) (β:ι→ℂ):(ι→ F.K)→ₗ[F.K] ℂ where
 toFun x:=∑ i,(x i:ℂ)*β i
 map_add' x y:=by simp [add_mul,sum_add_distrib]
 map_smul' c x:=by
  simp [Algebra.smul_def,mul_sum,mul_assoc]
  rfl
def cast (F:qb) (x:ι→𝓞 F.K):ι→ F.K:=fun i=>x i
def value (F:qb) (β:ι→ℂ) (x:ι→𝓞 F.K):=lin F β (cast F x)
def sized (F:qb) (M:ι→ℕ) (a:ℝ):=
 Fintype.piFinset fun i=>qe.box F.K (exp a*M i)
def values (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ):=
 (sized F M a).image (value F β)
lemma vz (F:qb) (β:ι→ℂ) (x:ι→𝓞 F.K) :
  value F β x = ∑ i,inc F (x i)*β i:=rfl
lemma qM {x:ι→𝓞 F.K} :
  x∈sized F M a ↔ ∀ i σ, ‖emb σ (x i)‖ ≤ exp a*M i:=by
 simp [sized,qA]
namespace Frame
variable (B₀:Frame F a) {w:Idx F→ℂ} {L:Idx F→ℕ}
def entry (L:Idx F→ℕ) (x:ι→𝓞 F.K) (j:Idx F) (i:ι):=
 (L j:ℤ)*B₀.rep (x i) j
lemma qjO (hw : ∀ i,inc F (B₀.v i)=(L i:ℂ)*w i) (β:ι→ℂ)
  (x:ι→𝓞 F.K) :
  (B₀.mat.det:ℂ)*value F β x = ∑ i,w i*form β (B₀.entry L x i):=by
 rw [vz,mul_sum]
 simp only [form,mul_sum]
 rw [sum_comm (f:=fun j i=>w j*((B₀.entry L x j i:ℂ)*β i))]
 apply sum_congr rfl
 intro i _
 rw [←mul_assoc,B₀.qeP,sum_mul]
 apply sum_congr rfl
 intro j _
 rw [hw,entry,Int.cast_mul,Int.cast_natCast]
 ring
lemma qjy (ha:0≤ a) (hl : ∀ i,(L i:ℝ)≤ exp a) (hm : ∀ i,0 < M i)
  {x:ι→𝓞 F.K} (hx:x∈sized F M b) (j:Idx F) (i:ι) :
  |(B₀.entry L x j i:ℝ)| ≤ exp (a+b+qG F a)*M i:=by
 rw [entry,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
 have he:=B₀.qmL ha (by have:=hm i; positivity)
  (Fintype.mem_piFinset.mp hx i) j
 refine (mul_le_mul (hl j) he (by positivity) (by positivity)).trans_eq ?_
 rw [exp_add,exp_add]; ring
end Frame
def qaw (F:qb) (a t:ℝ):=a+t+qG F a
lemma Frame.qdF (p:Chart P ι) (B₀:Frame F a)
  {w:Idx F→ℂ} {L:Idx F→ℕ} (hw : ∀ i,inc F (B₀.v i)=(L i:ℂ)*w i)
  (ha:0≤ a) (hl : ∀ i,(L i:ℝ)≤ exp a) (t:ℝ) :
  (values F p.β p.M t).card≤(larger p w (qaw F a t)).card:=by
 have hd:(B₀.mat.det:ℂ)≠0:=Int.cast_ne_zero.mpr B₀.qbA
 refine card_le_card_of_injOn (fun x=>(B₀.mat.det:ℂ)*x) ?_
  (fun _ _ _ _ he=>mul_left_cancel₀ hd he)
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
 change (B₀.mat.det:ℂ)*value F p.β x∈_
 rw [B₀.qjO hw]
 exact qkF _ _ _ (B₀.qjy ha hl p.proper.positive hx)
structure jB (P U:Finset ℂ) (F:qb) (a b:ℝ):Prop where
 generates:jJ F U
 unit:1∈U
 nonzero : ∀ u∈U,u≠0
 height : ∀ u∈U,qg F u a
 hit : ∀ u∈U,Hit P u b
def qdG (F:qb) (r k:ℕ) (a b t:ℝ):=
 F.degree*(r:ℝ)*(qaw F (F.degree*a) t+3)+qaR F.degree k b
lemma jB.qdF (h:jB P U F a b) (p:Chart P ι) (hp:ql.Small P k)
  (ha:0≤ a) (hb:0≤ b) (ht:0≤ T) :
  ((values F p.β p.M T).card:ℝ)≤ exp (qdG F (Fintype.card ι) k a b T)*P.card:=by
 obtain ⟨B,m,hm⟩:=h.generates.frame h.unit h.height
 choose w hw he using fun i=>(hm i).2.2
 have hv:=B.qdF p he (by positivity) (fun i=>(hm i).2.1) T
 have hn:0≤ qaw F (F.degree*a) T:=by unfold qaw qG; positivity
 have hl:=(Nat.cast_le.mpr hv).trans (qkE p w hn)
 have hw' : ∀ i,w i∈U^Fintype.card (Idx F):=by rwa [Fintype.card_fin]
 have hs:=qoF hp hb (fun u hu=>⟨h.nonzero u hu,h.hit u hu⟩) hw'
 refine hl.trans ((mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans_eq ?_)
 rw [←mul_assoc,←exp_add,Fintype.card_fin]
 rfl
lemma jB.discr (h:jB P U F a b) :
  log |(NumberField.discr F.K:ℝ)| ≤ qG F (F.degree*a):=by
 obtain ⟨B,_,_⟩:=h.generates.frame h.unit h.height
 exact B.qeL
namespace qq
variable {𝕜 𝕃:Type} [CommRing 𝕜] [CommRing 𝕃] {I:Finset ι}
def mask (𝕜:Type) [CommRing 𝕜] (I:Finset ι):(ι→𝕜)→ₗ[𝕜] (ι→𝕜) where
 toFun x i:=if i∈I then x i else 0
 map_add' x y:=by ext i; simp; split <;> simp_all
 map_smul' c x:=by ext i; simp
@[simp] theorem qlm (x:ι→𝕜) (i:ι) :
  mask 𝕜 I x i=if i∈I then x i else 0:=rfl
@[simp] theorem qln (x:ι→𝕜):mask 𝕜 I (mask 𝕜 I x)=mask 𝕜 I x:=by
 ext i
 by_cases hi:i∈I <;> simp [hi]
lemma qO (x:ι→𝕜):mask 𝕜 I x=0 ↔ ∀ i∈I,x i=0:=by
 simp [funext_iff]
def qaP (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) :
  (ι→𝕜)→ₗ[𝕜] (ι→𝕜):=
 ∑ i,((LinearMap.proj i).comp A.cramer).smulRight (r i)
lemma qbK (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (x:ι→𝕜) :
  qaP A r x = ∑ i,(A.cramer x i) • (r i):=by
 simp [qaP,LinearMap.sum_apply]
lemma qnQ (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (i:ι) :
  qaP A r (A.col i)=A.det • r i:=by
 rw [qbK,sum_eq_single_of_mem i (mem_univ _)]
 ·rw [Matrix.cramer_apply,show A.col i=fun j=>A j i from rfl,Matrix.updateCol_eq_self]
 intro j _ h
 rw [Matrix.cramer_apply,show A.col i=fun j=>A j i from rfl,Matrix.det_updateCol_eq_zero h.symm,zero_smul]
def lift (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (I:Finset ι) :
  (ι→𝕜)→ₗ[𝕜] (ι→𝕜):=
 A.det • LinearMap.id - (qaP A r).comp (mask 𝕜 I)
lemma vT (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) (I:Finset ι) (x:ι→𝕜) :
  lift A r I x=A.det • x - qaP A r (mask 𝕜 I x):=by
 simp [lift]
lemma qkK (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜) {x:ι→𝕜} (hx:mask 𝕜 I x=0) :
  lift A r I x=A.det • x:=by rw [vT,hx,map_zero,sub_zero]
lemma qli (f:𝕜 →+* 𝕃) (A:Matrix ι ι 𝕜) (r:ι→ι→𝕜)
  (I:Finset ι) (x:ι→𝕜) :
  f ∘ lift A r I x=lift (A.map f) (fun i=>f ∘ r i) I (f ∘ x):=by
 have ht:f ∘ mask 𝕜 I x=mask 𝕃 I (f ∘ x):=by
  ext i; by_cases hi:i∈I <;> simp [hi]
 have he (j):f (A.cramer (mask 𝕜 I x) j)=(A.map f).cramer (mask 𝕃 I (f ∘ x)) j:=by
  rw [Matrix.cramer_apply,Matrix.cramer_apply,f.map_det,←ht]
  exact congrArg Matrix.det (Matrix.map_updateCol f)
 funext i
 simp only [vT,qbK,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,
  Finset.sum_apply,map_sub,map_sum,smul_eq_mul,map_mul,he]
 rw [f.map_det]
 rfl
end qq
namespace qq
variable {I:Finset ι}
variable {D₁:Set (ι→𝓞 F.K)}
def matrix (F:qb) (A:Matrix ι ι (𝓞 F.K)):Matrix ι ι F.K:=
 A.map (algebraMap (𝓞 F.K) F.K)
def colset (F:qb) (I:Finset ι) (D:Set (ι→𝓞 F.K)):=
 (fun v=>mask F.K I (cast F v)) '' D
lemma qey (F:qb) (I:Finset ι) (x:ι→𝓞 F.K) :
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
set_option maxHeartbeats 1600000 in
lemma pivot (I:Finset ι) (h₀:0∈D₁):Nonempty (Pivot F I D₁):=by
 obtain ⟨v,hi,hv,hs⟩:=select (colset F I D₁)
 have he (i) : ∃ r∈D₁, ∃ z:ι→𝓞 F.K,cast F z=v i ∧
    (z=mask (𝓞 F.K) I r ∨ ∃ j,z=Pi.single j 1) ∧
    (v i∈colset F I D₁→ v i=mask F.K I (cast F r)):=by
  by_cases h:v i∈colset F I D₁
  · obtain ⟨r,hr,hv'⟩:=h
    exact ⟨r,hr,_,(qey ..).trans hv',Or.inl rfl,fun _=>hv'.symm⟩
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
end qq
namespace qq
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
lemma qcH:(matrix F p₀.A).det=p₀.factor:=
 (RingHom.map_det (algebraMap (𝓞 F.K) F.K) p₀.A).symm
lemma nonzero:p₀.factor≠0:=fun h=>p₀.nz (Subtype.ext h)
lemma vS (x:ι→𝓞 F.K):cast F (p₀.liftInt x)=p₀.reduce (cast F x):=
 qli (algebraMap (𝓞 F.K) F.K) _ _ _ _
lemma long (h:mask F.K I x₀=0):p₀.reduce x₀=p₀.factor • x₀:=
 (qkK _ _ h).trans (by rw [p₀.qcH])
lemma qga (h:mask F.K I x₀=0):p₀.project x₀=0:=by
 rw [project,LinearMap.comp_apply,p₀.long h,map_smul,h,smul_zero]
lemma qdi (x:ι→ F.K) :
  p₀.project (mask F.K I x)=p₀.project x:=by
 simp only [project,reduce,LinearMap.comp_apply,vT,qln,map_sub,map_smul]
lemma qmq (i) (h:(matrix F p₀.A).col i∈colset F I D₁) :
  p₀.project ((matrix F p₀.A).col i)=0:=by
 rw [p₀.match_col i h,p₀.qdi,project,LinearMap.comp_apply,reduce,vT,
  ←p₀.match_col i h,qnQ,sub_self,map_zero]
lemma vanish:space F D₁≤ LinearMap.ker p₀.project:=by
 have ht:Submodule.span F.K (Set.range (matrix F p₀.A).col ∩ colset F I D₁) ≤
    LinearMap.ker p₀.project:=by
  apply Submodule.span_le.mpr
  rintro x ⟨⟨i,rfl⟩,h⟩
  exact p₀.qmq i h
 apply Submodule.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 rw [SetLike.mem_coe,LinearMap.mem_ker,←p₀.qdi]
 exact ht (p₀.span (Set.mem_image_of_mem _ hx))
lemma same (x:ι→ F.K):p₀.factor • x - p₀.reduce x∈space F D₁:=by
 rw [reduce,vT,p₀.qcH,sub_sub_cancel,qbK]
 apply Submodule.sum_mem
 intro i _
 exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ (p₀.inside i)))
lemma maps (hx:x₀∈space F D₁):p₀.reduce x₀∈space F D₁:=by
 have h:=(space F D₁).sub_mem ((space F D₁).smul_mem p₀.factor hx) (p₀.same x₀)
 rwa [sub_sub_cancel] at h
end Pivot
end qq
namespace qq
def short (M:ι→ℕ) (Z:ℝ):=univ.filter fun i=>(M i:ℝ) < exp Z
lemma qbC {i:ι} : i∈short M Z ↔ (M i:ℝ) < exp Z:=by simp [short]
def rels (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ):=
 {x:ι→𝓞 F.K | x∈sized F M a∧value F β x=0}
abbrev Model (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ):=
 Pivot F (short M Z) (rels F β M a)
def space (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ):=
 Pivot.space F (rels F β M a)
lemma model (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ) :
  Nonempty (Model F β M a Z):=by
 apply pivot
 refine ⟨qM.mpr ?_,?_⟩
 ·intro i σ
  simp only [Pi.zero_apply,map_zero,norm_zero]
  positivity
 rw [vz]
 simp
lemma qbI {x:ι→𝓞 F.K} (hx:x∈rels F β M a):cast F x∈space F β M a:=
 Submodule.subset_span (Set.mem_image_of_mem _ hx)
lemma qaO (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ) :
  space F β M a≤ LinearMap.ker (lin F β):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 exact hx.2
def qW (r:ℕ) (a Z:ℝ):=r*((r:ℝ)+(a+Z))
def qF (r:ℕ) (a Z:ℝ):=qW r a Z+a+(r+1)
lemma qdp {x:ι→𝓞 F.K} (hx:x∈sized F M a) (σ:F.K →+* ℂ) (i:ι) :
  ‖emb σ (mask (𝓞 F.K) (short M Z) x i)‖ ≤ exp (a+Z):=by
 rw [qlm,exp_add]
 split
 next h =>
  exact (qM.mp hx _ _).trans
    (mul_le_mul_of_nonneg_left (qbC.mp h).le (exp_pos _).le)
 ·rw [map_zero,norm_zero];positivity
lemma qeI {A:Matrix ι ι (𝓞 F.K)} (h : ∀ i j, ‖emb σ (A i j)‖ ≤ exp (a+Z)) :
  ‖emb σ A.det‖ ≤ exp (qW (Fintype.card ι) a Z):=by
 rw [RingHom.map_det]
 refine (Elim.jP _ h (exp_pos _).le).trans ?_
 have hc:=qbk (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) le_rfl
 unfold qW
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 exact le_rfl
namespace Pivot
variable (p₀:qq.Model F β M a Z) {x₀:ι→𝓞 F.K}
lemma qaE (ha:0≤ a) (hZ:0≤ Z) (σ:F.K →+* ℂ) (i j:ι) :
  ‖emb σ (p₀.A i j)‖ ≤ exp (a+Z):=by
 rw [←Matrix.col_apply p₀.A j i]
 rcases p₀.shape j with he | ⟨l,he⟩
 ·rw [he]
  exact qdp (p₀.inside j).1 _ _
 rw [he,Pi.single_apply]
 split
 ·rw [map_one,norm_one]
  exact one_le_exp_iff.mpr (by positivity)
 ·rw [map_zero,norm_zero];positivity
lemma jP (ha:0≤ a) (hZ:0≤ Z) :
  p₀.A.det∈qe.box F.K (exp (qW (Fintype.card ι) a Z)):=
 qA.mpr fun σ=>qeI (p₀.qaE ha hZ σ)
lemma qja (ha:0≤ a) (hZ:0≤ Z) (hx:x₀∈sized F M a)
  (σ:F.K →+* ℂ) (i:ι) :
  ‖emb σ (p₀.A.cramer (mask (𝓞 F.K) (short M Z) x₀) i)‖ ≤
    exp (qW (Fintype.card ι) a Z):=by
 rw [Matrix.cramer_apply]
 apply qeI
 intro j k
 rw [Matrix.updateCol_apply]
 split
 ·exact qdp hx _ _
 exact p₀.qaE ha hZ _ _ _
set_option maxHeartbeats 1600000 in
lemma qcU (ha:0≤ a) (hZ:0≤ Z) (hx:x₀∈sized F M a) :
  p₀.liftInt x₀∈sized F M (qF (Fintype.card ι) a Z):=by
 apply qM.mpr
 intro i σ
 let r:=Fintype.card ι
 let K:=exp (qW r a Z)*(exp a*M i)
 have ht : ‖emb σ p₀.A.det*emb σ (x₀ i)‖ ≤ K:=by
  rw [norm_mul]
  exact mul_le_mul (qA.mp (p₀.jP ha hZ) σ) (qM.mp hx i σ)
    (norm_nonneg _) (exp_pos _).le
 let c:=p₀.A.cramer (mask (𝓞 F.K) (short M Z) x₀)
 have hs : ‖∑ j,emb σ (c j)*emb σ (p₀.r j i)‖ ≤ r*K:=by
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _:ι,K)
  · apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul (p₀.qja ha hZ hx σ j) (qM.mp (p₀.inside j).1 i σ)
      (norm_nonneg _) (exp_pos _).le
  ·rw [sum_const,nsmul_eq_mul,card_univ]
 simp only [liftInt,vT,qbK,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
  smul_eq_mul,map_sub,map_sum,map_mul]
 refine (norm_sub_le_of_le ht hs).trans ?_
 rw [qF,exp_add,exp_add]
 have hp:1+(r:ℝ)≤ exp (r+1):=by linarith [add_one_le_exp (r+1)]
 exact (le_of_eq (show K+r*K=(1+r)*K by ring)).trans
  ((mul_le_mul_of_nonneg_right hp (by unfold K;positivity)).trans_eq (by unfold K r;ring))
lemma move (x:ι→ F.K) :
  lin F β (p₀.reduce x)=p₀.factor • lin F β x:=by
 have h:=(qaO F β M a) (p₀.same x)
 rwa [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero,eq_comm] at h
end Pivot
end qq
set_option maxHeartbeats 1600000 in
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
  exact qA.mp (B₀.size i) σ
 ·rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
def rounding (F:qb) (r:ℕ) (a b:ℝ):=r+(F.degree+a)+b
set_option maxHeartbeats 1600000 in
lemma qjR (B₀:Frame F a) {D:Set (ι→𝓞 F.K)} {x:ι→𝓞 F.K}
  (hs : ∀ z∈D,z∈sized F M b)
  (hx:cast F x∈Submodule.span F.K (cast F '' D)) :
  ∃ y∈sized F M (rounding F (Fintype.card ι) a b),x-y∈Submodule.span (𝓞 F.K) D:=by
 obtain ⟨τ,fτ,hτ,v,c,hv,he⟩:=qpN hx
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
  apply qM.mpr
  intro i σ
  change ‖σ (y i:F.K)‖ ≤ _
  rw [hl,map_sum]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _:τ,(F.degree*exp a)*(exp b*M i):=by
      apply sum_le_sum
      intro j _
      rw [map_mul,norm_mul]
      exact mul_le_mul (hm j σ) (qM.mp (hs _ (hw j)) i σ) (norm_nonneg _) (by positivity)
    _≤_:=by
      rw [sum_const,nsmul_eq_mul,card_univ,←mul_assoc,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hr:=qbk (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hτ)
      have hd:=qbk (Nat.cast_nonneg (α:=ℝ) F.degree) le_rfl
      unfold rounding
      ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
      linarith
 ·unfold y
  rw [sub_sub_cancel]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hw i))
namespace qq
variable {𝕜:Type} [CommRing 𝕜]
def Long (M:ι→ℕ) (Z:ℝ) (x:ι→𝕜):=mask 𝕜 (short M Z) x=0
def single (F:qb) (i:ι):ι→ F.K:=Pi.single i 1
@[simp] theorem qfv (F:qb) (β:ι→ℂ) (i:ι) :
  lin F β (single F i)=β i:=by
 change ∑ j,((single F i j):ℂ)*β j=β i
 rw [sum_eq_single_of_mem i (mem_univ _)]
 ·simp [single]
 intro j _ h
 simp [single,Pi.single_eq_of_ne h]
lemma qnw {i:ι} (F:qb) (hi:i ∉ short M Z) :
  Long M Z (single F i):=by
 apply (qO _).mpr
 intro j hj
 exact Pi.single_eq_of_ne (by rintro rfl; contradiction) _
lemma qaD (F:qb) (x:ι→𝓞 F.K) :
  Long M Z (cast F x) ↔ Long M Z x:=by
 simp only [Long,qO,cast]
 exact forall_congr' fun _=>forall_congr' fun _=>⟨fun h=>Subtype.ext h,fun h=>by rw [h];rfl⟩
lemma qkZ {x:ι→ F.K} (hx:Long M Z x) {W:Submodule F.K (ι→ F.K)}
  (h : ∀ i,i ∉ short M Z→ single F i∈W):x∈W:=by
 rw [←(Pi.basisFun F.K ι).sum_repr x]
 refine Submodule.sum_mem _ fun i _ => ?_
 rw [Pi.basisFun_repr,Pi.basisFun_apply]
 by_cases hi:i∈short M Z
 ·rw [(qO x).mp hx i hi,zero_smul]
  exact W.zero_mem
 exact W.smul_mem _ (h _ hi)
def Ray (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ) (i:ι):=
 ∀ j,j ∉ short M Z →
  single F j∈space F β M a ⊔ Submodule.span F.K {single F i}
variable {o:ι}
lemma Ray.write (h:Ray F β M a Z o) {x:ι→ F.K} (hx:Long M Z x) :
  ∃ c:F.K,x - c • single F o∈space F β M a:=by
 obtain ⟨w,hw,z,hz,he⟩:=Submodule.mem_sup.mp (qkZ hx h)
 obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hz
 exact ⟨c,by rwa [←he,add_sub_cancel_right]⟩
lemma Ray.ratio (h:Ray F β M a Z o) (hn:β o≠0) (i:ι) (hi:i ∉ short M Z) :
  β i/β o∈F.K:=by
 obtain ⟨c,hc⟩:=h.write (qnw F hi)
 have he:=qaO F β M a hc
 rw [LinearMap.mem_ker,map_sub,map_smul,qfv,qfv,sub_eq_zero] at he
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
  exact hn (qaO F β M a hd)
 refine ⟨c/d,?_⟩
 have ht:=(space F β M a).sub_mem hc ((space F β M a).smul_mem (c/d) hd)
 rwa [smul_sub,smul_smul,div_mul_cancel₀ _ hd',sub_sub_sub_cancel_right] at ht
namespace Pivot
variable (p₀:qq.Model F β M a Z) {x₀:ι→𝓞 F.K}
def stock (v:ι→𝓞 F.K):=
 insert v (p₀.liftInt '' rels F β M a)
lemma qnM (ha:0≤ a) (hZ:0≤ Z)
  (hv:x₀∈sized F M (qF (Fintype.card ι) a Z)) :
  ∀ v∈p₀.stock x₀,v∈sized F M (qF (Fintype.card ι) a Z):=by
 rintro _ (rfl|⟨w,hw,rfl⟩)
 ·exact hv
 exact p₀.qcU ha hZ hw.1
lemma qkL {x:ι→𝓞 F.K} (h:x∈rels F β M a) :
  Long M Z (p₀.liftInt x)∧value F β (p₀.liftInt x)=0:=by
 rw [←qaD F,value,p₀.vS]
 exact ⟨p₀.vanish (qbI h),qaO F β M a (p₀.maps (qbI h))⟩
lemma qmE (v:ι→𝓞 F.K) :
  qq.space F β M a≤(Submodule.span F.K (cast F '' p₀.stock v)).comap p₀.reduce:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨x,hx,rfl⟩
 change p₀.reduce (cast F x)∈Submodule.span F.K (cast F '' p₀.stock v)
 rw [←p₀.vS]
 exact Submodule.subset_span (Set.mem_image_of_mem _ (Or.inr ⟨x,hx,rfl⟩))
lemma cover {o:ι} (h:Ray F β M a Z o) {v x:ι→𝓞 F.K} (hv:Long M Z v)
  (hn:value F β v≠0) (hx:Long M Z x) :
  cast F x∈Submodule.span F.K (cast F '' p₀.stock v):=by
 let W:=Submodule.span F.K (cast F '' p₀.stock v)
 have hv':=(qaD F _).mpr hv
 have hx':=(qaD F _).mpr hx
 obtain ⟨t,ht⟩:=h.span hv' hn hx'
 have hr:p₀.reduce (cast F x - t • cast F v)∈W:=p₀.qmE v ht
 rw [map_sub,map_smul,p₀.long hx',p₀.long hv'] at hr
 have h₀:cast F v∈W:=Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_insert ..))
 have he:=W.smul_mem p₀.factor⁻¹
  (W.add_mem hr (W.smul_mem t (W.smul_mem p₀.factor h₀)))
 rwa [sub_add_cancel,inv_smul_smul₀ p₀.nonzero] at he
lemma round {o:ι} (h:Ray F β M a Z o) {v x:ι→𝓞 F.K} (hv:Long M Z v)
  (hn:value F β v≠0) (hx:Long M Z x) (ha:0≤ a) (hZ:0≤ Z)
  (hs:v∈sized F M (qF (Fintype.card ι) a Z))
  (B₀:Frame F b) :
  ∃ y∈sized F M (rounding F (Fintype.card ι) b (qF (Fintype.card ι) a Z)),
    x-y∈Submodule.span (𝓞 F.K) (p₀.stock v):=
 qjR B₀ (p₀.qnM ha hZ hs) (p₀.cover h hv hn hx)
end Pivot
end qq
lemma qdE (F:qb) (β:ι→ℂ) (x y:ι→𝓞 F.K) :
  value F β (x+y)=value F β x+value F β y:=by
 simp [vz,add_mul,sum_add_distrib]
lemma qbP (F:qb) (β:ι→ℂ) (x y:ι→𝓞 F.K) :
  value F β (x-y)=value F β x - value F β y:=by
 simp [vz,sub_mul,sum_sub_distrib]
lemma jO (F:qb) (β:ι→ℂ) (c:𝓞 F.K) (x:ι→𝓞 F.K) :
  value F β (c • x)=inc F c*value F β x:=by
 simp [vz,mul_sum,mul_assoc]
lemma value_zero (F:qb) (β:ι→ℂ):value F β 0=0:=by simp [vz]
def qmP (β:ι→ℂ) (u:ℂ) (J:Ideal (𝓞 F.K)) :
  Submodule (𝓞 F.K) (ι→𝓞 F.K) where
 carrier:={x | ∃ z∈J,inc F z=u*value F β x}
 zero_mem':=⟨0,J.zero_mem,by rw [map_zero,value_zero,mul_zero]⟩
 add_mem':=by
  rintro x y ⟨z,hz,he⟩ ⟨w,hw,hf⟩
  exact ⟨z+w,J.add_mem hz hw,by rw [map_add,he,hf,qdE,mul_add]⟩
 smul_mem':=by
  rintro c x ⟨z,hz,he⟩
  exact ⟨c*z,J.mul_mem_left c hz,by rw [map_mul,he,jO,mul_left_comm]⟩
namespace qq
def lattice (F:qb) (β:ι→ℂ) (M:ι→ℕ) (Z:ℝ) (u:ℂ) :
  Ideal (𝓞 F.K) where
 carrier:={z | ∃ x:ι→𝓞 F.K,Long M Z x∧inc F z=u*value F β x}
 zero_mem':=⟨0,map_zero _,by rw [map_zero,value_zero,mul_zero]⟩
 add_mem':=by
  rintro z w ⟨x,hx,he⟩ ⟨y,hy,hf⟩
  exact ⟨x+y,by unfold Long at *; rw [map_add,hx,hy,zero_add],
    by rw [map_add,he,hf,qdE,mul_add]⟩
 smul_mem':=by
  rintro c z ⟨x,hx,he⟩
  exact ⟨c • x,by unfold Long at *; rw [map_smul,hx,smul_zero],
    by rw [smul_eq_mul,map_mul,he,jO,mul_left_comm]⟩
lemma qfp {v:ι→𝓞 F.K} (hv:Long M Z v) {x:𝓞 F.K}
  (he:inc F x=u*value F β v):x∈lattice F β M Z u:=⟨v,hv,he⟩
lemma qfq {x:𝓞 F.K} (h:x∈lattice F β M Z u) (hx:x≠0) :
  lattice F β M Z u ≠ ⊥:=by
 exact fun he=>hx (by rwa [he,Submodule.mem_bot] at h)
namespace Pivot
variable (p₀:qq.Model F β M a Z)
lemma qnN {v:ι→𝓞 F.K} {x:𝓞 F.K} (he:inc F x=u*value F β v) :
  Submodule.span (𝓞 F.K) (p₀.stock v)≤ qmP β u (F:=F) (qh x):=by
 apply Submodule.span_le.mpr
 rintro _ (rfl|⟨y,hy,rfl⟩)
 ·exact ⟨x,Ideal.subset_span (by simp),he⟩
 exact ⟨0,Ideal.zero_mem _,by rw [map_zero,(p₀.qkL hy).2,mul_zero]⟩
include p₀ in
lemma index {o:ι} (h:Ray F β M a Z o) {v:ι→𝓞 F.K} (hv:Long M Z v)
  {x:𝓞 F.K} (he:inc F x=u*value F β v) (hn:x≠0) (ha:0≤ a) (hZ:0≤ Z)
  (hs:v∈sized F M (qF (Fintype.card ι) a Z)) (B₀:Frame F b) :
  Ideal.absNorm (qh x)≤ Ideal.absNorm (lattice F β M Z u) *
    (values F β M (rounding F (Fintype.card ι) b (qF (Fintype.card ι) a Z))).card:=by
 let f:=Function.invFun (inc F)
 have hz:value F β v≠0:=by
  intro h
  rw [h,mul_zero,←map_zero (inc F)] at he
  exact hn (qaA F he)
 refine qpj (qfq (qfp hv he) hn) _ (fun y=>f (u*y)) ?_
 rintro z ⟨s,ht,hu⟩
 obtain ⟨y,hy,hk⟩:=p₀.round h hv hz ht ha hZ hs B₀
 obtain ⟨w,hw,he'⟩:=p₀.qnN he hk
 refine ⟨value F β y,mem_image_of_mem _ hy,?_⟩
 rw [qbP,mul_sub,←hu] at he'
 have h₁:u*value F β y=inc F (z-w):=by rw [map_sub,he',sub_sub_cancel]
 rw [h₁,show f (inc F (z-w))=z-w from Function.leftInverse_invFun (qaA F) _,sub_sub_cancel]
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
 have ht:inc F b.val≠0:=fun h=>hb' (qaA F (h.trans (map_zero _).symm))
 have he (i):inc F (y i)=inc F b.val*(c i:ℂ):=by
  have hx:=hy i
  rw [Algebra.smul_def] at hx
  exact congrArg F.K.subtype hx
 refine ⟨inc F b.val/β o,div_ne_zero ht hn,y,?_,?_⟩
 ·intro i hi
  rw [he,show c i=_ from if_neg hi,qD (h.ratio hn i hi)]
  ring
 ·intro i hi
  apply qaA F
  simp [he,c,hi]
namespace Steps
variable (s₀:Steps F β M Z)
def eval (x:ι→𝓞 F.K):=∑ i,x i*s₀.coeff i
lemma qcN {x:ι→𝓞 F.K} (h:Long M Z x):inc F (s₀.eval x)=s₀.u*qd.value F β x:=by
 rw [vz,eval,map_sum,mul_sum]
 apply sum_congr rfl
 intro i _
 by_cases hi:i∈short M Z
 ·simp [(qO x).mp h i hi]
 rw [map_mul,s₀.value i hi,mul_left_comm]
lemma qeN {x:ι→𝓞 F.K} (h:Long M Z x):s₀.eval x∈lattice F β M Z s₀.u:=
 qfp h (s₀.qcN h)
end Steps
def digitSum (c:ι→κ→ℂ) (f:ι→ Fin n) (j:κ):=
 ∑ i,(↑(f i).val:ℂ)*c i j
lemma qjn {i:ι} (c:ι→κ→ℂ) {f g:ι→ Fin n}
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
lemma qnO (c:ι→κ→ℂ) (hn:Fintype.card ι*Fintype.card κ < n) :
  ∃ f:ι→ Fin n, ∀ i j, ‖c i j‖ ≤ 2*‖digitSum c f j‖:=by
 let bad:=fun t:ι × κ=>fun f:ι→ Fin n=>2*‖digitSum c f t.2‖ < ‖c t.1 t.2‖
 have h (t) : ∃ i:ι, ∀ x,bad t x → ∀ y,bad t y →
    (∀ j,j≠i→ x j=y j)→ x=y:=by
  refine ⟨t.1,?_⟩
  intro x hx y hy he
  ext l
  by_cases hl:l=t.1
  · subst l
    suffices hh:x t.1=y t.1 by rw [hh]
    by_contra hn'
    have ht:=(qjn c he hn' t.2).trans (norm_sub_le _ _)
    unfold bad at hx hy
    linarith
  ·rw [he _ hl]
 obtain ⟨f,hf⟩:=qoJ bad (by rwa [Fintype.card_prod]) h
 exact ⟨f,fun i j=>le_of_not_gt (hf (i,j))⟩
namespace Steps
variable (s₀:Steps F β M Z) {o:ι}
def vJ (F:qb) (M:ι→ℕ) (Z:ℝ) (f:ι→ Fin n) (i:ι):𝓞 F.K:=
 if i∈short M Z then 0 else (f i).val*(M i:𝓞 F.K)
lemma qig (f:ι→ Fin n):Long M Z (vJ F M Z f):=
 (qO _).mpr fun _ h=>if_pos h
lemma qih (f:ι→ Fin n) (ht:(n:ℝ)≤ exp a) :
  vJ F M Z f∈sized F M a:=by
 apply qM.mpr
 intro i σ
 unfold vJ
 split
 ·rw [map_zero,norm_zero];positivity
 rw [map_mul,map_natCast,map_natCast,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
 exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (f i).isLt.le).trans ht) (Nat.cast_nonneg _)
def samples (i:ι) (σ:F.K →+* ℂ):ℂ:=M i*emb σ (s₀.coeff i)
lemma qif (f:ι→ Fin n) (σ:F.K →+* ℂ) :
  emb σ (s₀.eval (vJ F M Z f))=digitSum s₀.samples f σ:=by
 rw [eval,map_sum,digitSum]
 apply sum_congr rfl
 intro i _
 rw [samples,map_mul,vJ]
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
lemma qin (ht:((Fintype.card ι:ℝ)*F.degree+1)≤ exp a) :
  ∃ v∈sized F M a,Long M Z v∧s₀.Fits (s₀.eval v):=by
 let n:=Fintype.card ι*F.degree+1
 obtain ⟨f,hf⟩:=qnO s₀.samples (n:=n) (by
  rw [Embeddings.card]; exact Nat.lt_succ_self _)
 refine ⟨vJ F M Z f,qih f (by unfold n; push_cast;exact ht),qig _,?_⟩
 intro i σ
 simpa only [qif,samples,norm_mul,Complex.norm_natCast] using hf i σ
lemma bound {x:𝓞 F.K} (hx:s₀.Fits x)
  {y:ι→𝓞 F.K} (hy:y∈sized F M a) (σ:F.K →+* ℂ) :
  ‖emb σ (s₀.eval y)‖ ≤ exp (2*(Fintype.card ι:ℝ)+a) * ‖emb σ x‖:=by
 rw [eval,map_sum]
 calc
  _ ≤ ∑ _:ι,exp a*(2 * ‖emb σ x‖):=by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i _
    rw [map_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_right (qM.mp hy i σ) (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hx i σ) (exp_pos _).le)
  _=2*(Fintype.card ι:ℝ)*exp a * ‖emb σ x‖:=by
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  _≤_:=by
    rw [exp_add]
    gcongr
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
def radius (x:𝓞 F.K) (a:ℝ) (σ:F.K →+* ℂ):=exp a * ‖emb σ x‖
lemma qmt {x:𝓞 F.K} (hx:x≠0) (a:ℝ) (σ:F.K →+* ℂ) :
  0 < radius x a σ:=by
 have hn:emb σ x≠0:=by
  intro he
  have h:=σ.injective (show σ (x:F.K)=σ 0 by rw [map_zero]; exact he)
  exact hx (Subtype.ext h)
 exact mul_pos (exp_pos _) (norm_pos_iff.mpr hn)
lemma qms (x:𝓞 F.K) (a:ℝ)
  (h : ∀ z,τ z=conj (σ z)):radius x a σ=radius x a τ:=by
 simp [radius,emb,h]
lemma qmu (x:𝓞 F.K) (a:ℝ) :
  ∏ σ,radius x a σ=exp (F.degree*a)*(Ideal.absNorm (qh x):ℝ):=by
 simp only [radius,prod_mul_distrib,prod_const,card_univ,Embeddings.card, ←exp_nat_mul,
  qb.degree,qae]
end Steps
end qq
def jK (F:qb) (I:Ideal (𝓞 F.K)) (T:ℝ)
  (R₀:(F.K →+* ℂ)→ℝ) (v:ℂ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp T ∧ ∃ x∈I,
  inc F x=m*v ∧ ∀ σ, ‖emb σ x‖ ≤ R₀ σ
variable {I₀:Ideal (𝓞 F.K)} {R₀:(F.K →+* ℂ)→ℝ}
lemma jK.mem (h:jK F I₀ T R₀ v):v∈F.K:=by
 obtain ⟨m,hm,_,x,_,hx,_⟩:=h
 have hn:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 rw [show v=inc F x/m by rw [hx]; exact (mul_div_cancel_left₀ v hn).symm]
 exact F.K.div_mem (show inc F x∈F.K from (x:F.K).property) (natCast_mem F.K m)
lemma jK.bound (h:jK F I₀ T R₀ v) (hv:v∈F.K) (σ:F.K →+* ℂ) :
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
lemma jK.clear (h:jK F I₀ T R₀ v) (hv:v∈F.K) :
  ∃ m:ℕ,1≤ m∧(m:ℝ)≤ exp T ∧
    m*(⟨v,hv⟩:F.K)∈(I₀:FractionalIdeal (𝓞 F.K)⁰ F.K):=by
 obtain ⟨m,hm,hu,x,hi,hx,_⟩:=h
 refine ⟨m,hm,hu,(FractionalIdeal.mem_coeIdeal _).mpr ⟨x,hi,?_⟩⟩
 apply Subtype.ext
 simp; exact hx
lemma qkv (hn:I₀ ≠ ⊥) (hp : ∀ σ,0 < R₀ σ)
  (hr : ∀ σ τ,(∀ z,τ z=conj (σ z))→ R₀ σ=R₀ τ)
  (hd:log |(NumberField.discr F.K:ℝ)| ≤ T)
  (hv : ∏ σ,R₀ σ≤(P.card:ℝ)*exp T*Ideal.absNorm I₀)
  (hu:u≠0) (h : ∀ z∈P,jK F I₀ T R₀ (u*(z-t))) :
  Nonempty (qaj P F T):=by
 have hx : ∀ z∈P,jK F I₀ T R₀ (u*z + -(u*t)):=by
  intro z hz; rw [←sub_eq_add_neg, ←mul_sub]; exact h z hz
 refine ⟨⟨⟨u, -(u*t),hu,fun z hz=>(hx z hz).mem⟩,I₀,FractionalIdeal.coeIdeal_ne_zero.mpr hn,
  R₀,hp,hr,hd, ?_,fun z hz=>(hx z hz).bound _,fun z hz=>(hx z hz).clear _⟩⟩
 rw [FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast]
 exact hv
namespace qq
namespace Pivot
variable (p₀:qq.Model F β M a Z) {x₀:ι→𝓞 F.K}
def Good (x:ℂ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a ∧
  ∃ y∈sized F M a,value F β y=m*x∧p₀.project (cast F y)=0
lemma qgA (hy:p₀.project (cast F x₀)=0) :
  Long M Z (p₀.liftInt x₀):=by
 rw [←qaD F,vS]
 exact hy
lemma qot (y:ι→𝓞 F.K) :
  value F β (p₀.liftInt y)=(p₀.factor:ℂ)*value F β y:=by
 unfold value
 rw [vS,move]
 rfl
def amp (s₀:Steps F β M Z):=s₀.u*(p₀.factor:ℂ)
lemma qhJ (s₀:Steps F β M Z):p₀.amp s₀≠0:=
 mul_ne_zero s₀.nz (fun h=>p₀.nonzero (Subtype.ext h))
lemma qjX (s₀:Steps F β M Z)
  {δ₀:𝓞 F.K} (hf:s₀.Fits δ₀) (ha:0≤ a) (hZ:0≤ Z)
  (hT:a≤ T) (h:p₀.Good x) :
  jK F (lattice F β M Z s₀.u) T
    (Steps.radius δ₀ (2*(Fintype.card ι:ℝ)+qF (Fintype.card ι) a Z))
    (p₀.amp s₀*x):=by
 obtain ⟨m,hm,hu,y,hy,hv,hp⟩:=h
 have hl:=p₀.qgA hp
 refine ⟨m,hm,hu.trans (exp_le_exp.mpr hT),_,s₀.qeN hl,?_,
  s₀.bound hf (p₀.qcU ha hZ hy)⟩
 rw [s₀.qcN hl,qot,hv,amp]
 ring
end Pivot
def rayInput (F:qb) (r:ℕ) (H a Z:ℝ):=
 rounding F r (F.degree*H) (qF r a Z)
def rayPrice (F:qb) (r k:ℕ) (H b a Z:ℝ):=
 F.degree*(2*r+qF r a Z)+qdG F r k H b (rayInput F r H a Z)
set_option maxHeartbeats 1600000 in
lemma qmz {o:ι} (p:Chart P ι) (p₀:qq.Model F p.β p.M a Z)
  (s₀:Steps F p.β p.M Z) (h:Ray F p.β p.M a Z o) (ho:o ∉ short p.M Z)
  (hs:jB P U F H b) (hp:ql.Small P k)
  (hH:0≤ H) (hb:0≤ b) (ha:0≤ a) (hZ:0≤ Z)
  (ht:(Fintype.card ι:ℝ)*F.degree+1≤ exp (qF (Fintype.card ι) a Z)) :
  ∃ x:𝓞 F.K,s₀.Fits x∧x≠0∧lattice F p.β p.M Z s₀.u ≠ ⊥ ∧
    ∏ σ,Steps.radius x (2*(Fintype.card ι:ℝ)+qF (Fintype.card ι) a Z) σ ≤
      exp (rayPrice F (Fintype.card ι) k H b a Z)*P.card *
       Ideal.absNorm (lattice F p.β p.M Z s₀.u):=by
 obtain ⟨x,hx,hl,hf⟩:=s₀.qin ht
 have hn:=hf.nz ho (p.proper.positive o) (p.proper.nonzero o)
 refine ⟨_,hf,hn,qfq (s₀.qeN hl) hn,?_⟩
 obtain ⟨B₀,_⟩:=hs.generates.frame hs.unit hs.height
 have hi:=p₀.index h hl (s₀.qcN hl) hn ha hZ hx B₀
 have hi':(Ideal.absNorm (qh (s₀.eval x)):ℝ) ≤
    (Ideal.absNorm (lattice F p.β p.M Z s₀.u):ℝ) *
      (values F p.β p.M (rayInput F (Fintype.card ι) H a Z)).card:=by
  unfold rayInput; exact_mod_cast hi
 have hn':0≤ rayInput F (Fintype.card ι) H a Z:=by
  unfold rayInput rounding qF qW
  positivity
 rw [Steps.qmu,rayPrice,exp_add]
 refine (mul_le_mul_of_nonneg_left (hi'.trans
  (mul_le_mul_of_nonneg_left (hs.qdF p hp hH hb hn') (by positivity))) (exp_pos _).le).trans ?_
 exact le_of_eq (by ring)
lemma qmy {o:ι} (p:Chart P ι) (p₀:qq.Model F p.β p.M a Z)
  (h:Ray F p.β p.M a Z o) (ho:o ∉ short p.M Z)
  (hs:jB P U F H b) (hp:ql.Small P k)
  (hH:0≤ H) (hb:0≤ b) (ha:0≤ a) (hZ:0≤ Z)
  (ht:(Fintype.card ι:ℝ)*F.degree+1≤ exp (qF (Fintype.card ι) a Z))
  (hd:qG F (F.degree*H)≤ T) (hT:a≤ T)
  (hq:exp (rayPrice F (Fintype.card ι) k H b a Z)*P.card≤ Q.card*exp T)
  (hg : ∀ z∈Q,p₀.Good (z-t)) :
  Nonempty (qaj Q F T):=by
 obtain ⟨s₀⟩:=h.steps (p.proper.nonzero o)
 obtain ⟨x,hf,hx,hn,hv⟩:=qmz p p₀ s₀ h ho hs hp hH hb ha hZ ht
 exact qkv hn (Steps.qmt hx _) (fun _ _=>Steps.qms x _)
  (hs.discr.trans hd) (hv.trans (mul_le_mul_of_nonneg_right hq (by positivity)))
  (p₀.qhJ s₀) (fun z hz=>p₀.qjX s₀ hf ha hZ hT (hg z hz))
def integer (F:qb) (x:ι→ℤ):ι→𝓞 F.K:=fun i=>x i
def ints (F:qb) (x:ι→ℤ):ι→ F.K:=fun i=>x i
lemma qas (F:qb) (x:ι→ℤ):cast F (integer F x)=ints F x:=by
 ext i
 simp [cast,integer,ints]
lemma vR (F:qb) (β:ι→ℂ) (x:ι→ℤ) :
  value F β (integer F x)=form β x:=by
 simp [vz,form,integer]
lemma vQ {x:ι→ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i) (ht:H≤ exp a) :
  integer F x∈sized F M a:=by
 apply qM.mpr
 intro i σ
 simpa [integer] using (h i).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
lemma qC (F:qb) (x y:ι→𝓞 F.K):cast F (x+y)=cast F x+cast F y:=by
 ext i; simp [cast]
lemma jm (F:qb) (x y:ι→𝓞 F.K):cast F (x-y)=cast F x - cast F y:=by
 ext i; simp [cast]
lemma qo (F:qb) (c:𝓞 F.K) (x:ι→𝓞 F.K) :
  cast F (c • x)=(c:F.K) • cast F x:=by
 ext i; simp [cast]
lemma qcz (F:qb) (m:ℕ) (x:ι→𝓞 F.K) :
  cast F ((m:𝓞 F.K) • x)=(m:F.K) • cast F x:=by
 rw [qo]; simp
lemma vZ {x:ι→𝓞 F.K} (h:x∈sized F M a) (he:a≤ b):x∈sized F M b:=
 qM.mpr fun i σ=>(qM.mp h i σ).trans
  (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (Nat.cast_nonneg _))
lemma qds {x:ι→𝓞 F.K} {c:𝓞 F.K}
  (hc:c∈qe.box F.K (exp a)) (h:x∈sized F M b) :
  c • x∈sized F M (a+b):=by
 apply qM.mpr
 intro i σ
 rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul,exp_add,mul_assoc]
 exact mul_le_mul (qA.mp hc σ) (qM.mp h i σ) (norm_nonneg _) (exp_pos _).le
lemma qaN {x:ι→𝓞 F.K}
  (hm:(m:ℝ)≤ exp a) (h:x∈sized F M b) :
  (m:𝓞 F.K) • x∈sized F M (a+b):=
 qds (qA.mpr fun σ=>by simpa using hm) h
lemma qnA {x y:ι→𝓞 F.K} (hx:x∈sized F M a) (hy:y∈sized F M a) :
  x+y∈sized F M (a+1):=by
 apply qM.mpr
 intro i σ
 rw [Pi.add_apply,map_add]
 refine (norm_add_le _ _).trans ((add_le_add (qM.mp hx i σ) (qM.mp hy i σ)).trans ?_)
 rw [←add_mul]; exact mul_le_mul_of_nonneg_right (qef _) (Nat.cast_nonneg _)
lemma qdt {x y:ι→𝓞 F.K} (hx:x∈sized F M a) (hy:y∈sized F M a) :
  x-y∈sized F M (a+1):=by
 apply qM.mpr
 intro i σ
 rw [Pi.sub_apply,map_sub]
 refine (norm_sub_le _ _).trans ((add_le_add (qM.mp hx i σ) (qM.mp hy i σ)).trans ?_)
 rw [←add_mul]; exact mul_le_mul_of_nonneg_right (qef _) (Nat.cast_nonneg _)
def qK (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a:ℝ) (s:ℂ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a ∧ ∃ x∈sized F M a,value F β x=m*s
lemma qkQ (hu:qg F u a) (hv:qg F v b) :
  qg F (u-v) (a+b+1):=by
 obtain ⟨m,hm,hM,hu⟩:=hu
 obtain ⟨n,hn,hN,hv⟩:=hv
 have he:(m*n:ℝ)≤ exp (a+b):=by rw [exp_add]; gcongr
 refine ⟨m*n,mul_pos hm hn,?_,?_⟩
 ·rw [Nat.cast_mul]
  exact he.trans (exp_le_exp.mpr (by linarith))
 ·rw [Nat.cast_mul,show (m:ℂ)*n*(u-v)=n*(m*u)-m*(n*v) by ring]
  refine ((qdH hu n).sub (qdH hv m)).mono (le_trans ?_ (qef _))
  rw [exp_add,mul_comm (n:ℝ)]
  gcongr
lemma qfu (h:qg F u a) :
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a ∧
    ∃ c∈qe.box F.K (exp a),inc F c=m*u:=by
 obtain ⟨m,hm,hM,hu⟩:=h
 exact ⟨m,hm,hM,(vA ..).mp hu⟩
lemma qK.mono (h:qK F β M a v) (he:a≤ b):qK F β M b v:=by
 obtain ⟨m,hm,hM,x,hx,h⟩:=h
 exact ⟨m,hm,hM.trans (exp_le_exp.mpr he),_,vZ hx he,h⟩
lemma qK.mul (hu:qg F u a) (h:qK F β M b v) :
  qK F β M (a+b) (u*v):=by
 obtain ⟨m,hm,hM,c,hc,he⟩:=qfu hu
 obtain ⟨n,hn,hN,x,hx,h⟩:=h
 refine ⟨m*n,mul_pos hm hn,by rw [Nat.cast_mul,exp_add]; gcongr,_,qds hc hx,?_⟩
 rw [jO,he,h,Nat.cast_mul]; ring
lemma qK.sub (h:qK F β M a u) (h':qK F β M b v) :
  qK F β M (a+b+1) (u-v):=by
 obtain ⟨m,hm,hM,x,hx,h⟩:=h
 obtain ⟨n,hn,hN,y,hy,h'⟩:=h'
 have he:(m*n:ℝ)≤ exp (a+b):=by rw [exp_add]; gcongr
 have hx':=qaN hN hx
 rw [add_comm] at hx'
 refine ⟨m*n,mul_pos hm hn,?_,_,qdt hx' (qaN hM hy),?_⟩
 ·rw [Nat.cast_mul]
  exact he.trans (exp_le_exp.mpr (by linarith))
 rw [qbP,jO,jO,h,h',map_natCast,map_natCast,Nat.cast_mul]
 ring
lemma qeQ {x:ι→ℤ} (h : ∀ i, |(x i:ℝ)| ≤ H*M i)
  (ht:H≤ exp a) (ha:0≤ a):qK F β M a (form β x):=by
 refine ⟨1,one_pos,by simpa using one_le_exp ha,_,vQ h ht,?_⟩
 rw [vR,Nat.cast_one,one_mul]
def Rep (β:ι→ℂ) (M:ι→ℕ) (s v:ℂ):=
 ∃ x:ι→ℤ,(∀ i, |(x i:ℝ)| ≤ 4*M i)∧v=s+form β x
def qao (F:qb) (β:ι→ℂ) (M:ι→ℕ) (H:ℝ) (s t u:ℂ):=
 qg F u H ∧ ∃ v,Rep β M s v∧Rep β M t (u*v)
def Twin (F:qb) (β:ι→ℂ) (M:ι→ℕ) (H:ℝ) (s t:ℂ):=
 ∃ u w,u≠w∧qao F β M H s t u∧qao F β M H s t w
lemma qao.offset (h:qao F β M H z t u) :
  qK F β M (H+9) (u*z-t):=by
 obtain ⟨hu,v,⟨x,hx,hv⟩,y,hy,he⟩:=h
 have h4:(4:ℝ)≤ exp 4:=by linarith [add_one_le_exp 4]
 have ex:qK F β M 4 (form β x):=qeQ hx h4 (by norm_num)
 have ey:qK F β M 4 (form β y):=qeQ hy h4 (by norm_num)
 have hn:=ey.sub (ex.mul hu)
 rw [show u*z-t=form β y-u*form β x by rw [hv,mul_add] at he; linear_combination he]
 exact hn.mono (by linarith)
def qbv (F:qb) (H:ℝ):=
 (F.degree+1)*(H+H+1)+(H+9+(H+9)+1)
def qY (F:qb) (H:ℝ):=
 H+qbv F H+(H+9)+1
lemma Twin.solve (h:Twin F β M H z t) :
  qK F β M (qY F H) z∧qK F β M (qY F H) t:=by
 obtain ⟨u,w,hn,hu,hw⟩:=h
 have he:qK F β M (qbv F H) z:=by
  have he:=(hu.offset.sub hw.offset).mul
    (qbw (qkQ hu.1 hw.1) (sub_ne_zero.mpr hn))
  rw [show u*z-t-(w*z-t)=(u-w)*z by ring,inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)] at he
  exact he
 have hp:=qbx hu.1
 refine ⟨he.mono (by unfold qY; linarith),?_⟩
 have ht:=(he.mul hu.1).sub hu.offset
 rwa [sub_sub_cancel] at ht
structure Shift (F:qb) (β:ι→ℂ) (M:ι→ℕ) (h:ℝ) (z:ℂ) where
 m:ℕ
 pos:0 < m
 small:(m:ℝ)≤ exp h
 vec:ι→𝓞 F.K
 size:vec∈sized F M h
 eqn:value F β vec=m*z
def qK.shift (h₀:qK F β M h z):Shift F β M h z:=Classical.choice (by
 obtain ⟨m,hm,hM,x,hx,he⟩:=h₀
 exact ⟨⟨m,hm,hM,x,hx,he⟩⟩)
namespace Shift
variable (q:Shift F β M h z) {x₀:ι→ℤ}
def plus (x:ι→ℤ):=q.vec+(q.m:𝓞 F.K) • integer F x
lemma qgF (x:ι→ℤ):value F β (q.plus x)=q.m*(z+form β x):=by
 rw [plus,qdE,jO,q.eqn,map_natCast,vR,mul_add]
lemma qgp (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i):q.plus x₀∈sized F M (h+5):=by
 have hx':integer F x₀∈sized F M 4:=
  vQ hx (by linarith [add_one_le_exp 4])
 rw [show h+5=h+4+1 by ring]
 exact qnA (vZ q.size (by linarith)) (qaN q.small hx')
lemma qil (x:ι→ℤ) :
  cast F (q.plus x)=cast F q.vec+(q.m:F.K) • ints F x:=by
 rw [plus,qC,qcz,qas]
lemma nz:(q.m:F.K)≠0:=Nat.cast_ne_zero.mpr q.pos.ne'
def center (p₀:Model F β M a Z):=
 (q.m:F.K)⁻¹ • p₀.project (cast F q.vec)
lemma qgb (p₀:Model F β M a Z) (x:ι→ℤ) :
  p₀.project (cast F (q.plus x)) =
    (q.m:F.K) • (q.center p₀+p₀.project (ints F x)):=by
 rw [qil,map_add,map_smul,smul_add,center,smul_inv_smul₀ q.nz]
lemma good (p₀:Model F β M a Z) (ha:h+5≤ a)
  (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i)
  (he:q.center p₀+p₀.project (ints F x₀)=0):p₀.Good (z+form β x₀):=by
 refine ⟨q.m,q.pos,q.small.trans (exp_le_exp.mpr (by linarith)),_,
  vZ (q.qgp hx) ha,q.qgF _,?_⟩
 rw [q.qgb,he,smul_zero]
end Shift
lemma qfs {x y:ι→𝓞 F.K}
  (hu:qg F u H) (hx:x∈sized F M b) (hy:y∈sized F M b)
  (ha:H+b+1≤ a) (he:value F β y=u*value F β x) :
  cast F y - pick F u • cast F x∈space F β M a:=by
 obtain ⟨m,hm,hM,c,hc,ec⟩:=qfu hu
 have hh:(m:𝓞 F.K) • y - c • x∈rels F β M a:=by
  refine ⟨vZ (qdt (qaN hM hy) (qds hc hx)) ha,?_⟩
  rw [qbP,jO,jO,map_natCast,ec,he,mul_assoc,sub_self]
 have hn:=qbI hh
 have hc':(c:F.K)=(m:F.K)*pick F u:=by
  apply Subtype.ext
  rw [Subfield.coe_mul,qD hu.mem]
  simpa using (show ((c:F.K):ℂ)=m*u from ec)
 rw [jm,qcz,qo,hc',mul_smul, ←smul_sub] at hn
 exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hm.ne':(m:F.K)≠0)).mp hn
namespace Pivot
variable (p₀:qq.Model F β M a Z) {x₀ y₀:ι→𝓞 F.K}
lemma qjz (hx:x₀∈sized F M b) (hy:y₀∈sized F M b)
  (ha:b+1≤ a) (he:value F β y₀=value F β x₀) :
  p₀.project (cast F y₀)=p₀.project (cast F x₀):=by
 have hh:y₀ - x₀∈rels F β M a:=
  ⟨vZ (qdt hy hx) ha,by rw [qbP,he,sub_self]⟩
 have hn:=LinearMap.mem_ker.mp (p₀.vanish (qbI hh))
 rwa [jm,map_sub,sub_eq_zero] at hn
lemma qmr (hu:qg F u H) (hx:x₀∈sized F M b) (hy:y₀∈sized F M b)
  (ha:H+b+1≤ a) (he:value F β y₀=u*value F β x₀) :
  p₀.project (cast F y₀)=pick F u • p₀.project (cast F x₀):=by
 have hn:=LinearMap.mem_ker.mp (p₀.vanish (qfs hu hx hy ha he))
 rwa [map_sub,map_smul,sub_eq_zero] at hn
end Pivot
namespace Shift
variable (q:Shift F β M h z) (q':Shift F β M h t) (p₀:Model F β M a Z) {x₀ y₀:ι→ℤ}
def point (x:ι→ℤ):=q.center p₀+p₀.project (ints F x)
def both (x:ι→ℤ):=(q'.m:𝓞 F.K) • q.plus x
lemma qcx (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) :
  q.both q' x₀∈sized F M (h+(h+5)):=qaN q'.small (q.qgp hx)
lemma qbm (x:ι→ℤ) :
  p₀.project (cast F (q.both q' x))=(q'.m*q.m:F.K) • q.point p₀ x:=by
 rw [both,qcz,map_smul,q.qgb,mul_smul]
 rfl
lemma qer (x:ι→ℤ) :
  value F β (q.both q' x)=(q'.m*q.m:ℂ)*(z+form β x):=by
 rw [both,jO,map_natCast,q.qgF,mul_assoc]
lemma qjA (hu:qg F u H) (ha:H+(h+(h+5))+1≤ a)
  (hx : ∀ i, |(x₀ i:ℝ)| ≤ 4*M i) (hy : ∀ i, |(y₀ i:ℝ)| ≤ 4*M i)
  (he:u*(z+form β x₀)=t+form β y₀) :
  q'.point p₀ y₀=pick F u • q.point p₀ x₀:=by
 have hv:value F β (q'.both q y₀)=u*value F β (q.both q' x₀):=by
  rw [qer,qer, ←he]; ring
 have hp:=p₀.qmr hu (q.qcx q' hx) (q'.qcx q hy) ha hv
 rw [qbm,qbm,mul_comm (q.m:F.K),smul_comm (pick F u)] at hp
 exact (smul_right_inj (mul_ne_zero q'.nz q.nz)).mp hp
end Shift
def vW (F:qb) (r:ℕ) (a Z:ℝ):=
 F.degree*(qF r a Z+Z)
def jd (F:qb) (n:ℕ) (u:ℂ):=
 ∃ x:𝓞 F.K,(x:F.K)=n*pick F u
namespace Pivot
variable (p₀:qq.Model F β M a Z) {x₀:ι→𝓞 F.K}
def coord (x:ι→𝓞 F.K):=mask (𝓞 F.K) (short M Z) (p₀.liftInt x)
lemma qcD (x:ι→𝓞 F.K) (i:ι) :
  (p₀.coord x i:F.K)=p₀.project (cast F x) i:=by
 change cast F (p₀.coord x) i=_
 rw [coord,qey,vS]
 rfl
lemma qiK (ha:0≤ a) (hZ:0≤ Z)
  (hx:x₀∈sized F M a) (i:ι) :
  p₀.coord x₀ i∈qe.box F.K (exp (qF (Fintype.card ι) a Z+Z)):=
 qA.mpr fun σ=>qdp (p₀.qcU ha hZ hx) σ i
lemma qiq (ha:0≤ a) (hZ:0≤ Z) (hx:x₀∈sized F M a)
  {v₀:ι→ F.K} (hv:p₀.project (cast F x₀)=v₀) (hn:v₀≠0) :
  ∃ n:ℕ,0 < n∧(n:ℝ)≤ exp (vW F (Fintype.card ι) a Z) ∧
    ∀ (u:ℂ) (y:ι→𝓞 F.K),p₀.project (cast F y)=pick F u • v₀→ jd F n u:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hn
 have hne:p₀.coord x₀ i≠0:=by
  intro h
  apply hi
  rw [←hv, ←qcD,h]
  rfl
 have hh:=p₀.qiK ha hZ hx i
 have h1:1≤ exp (qF (Fintype.card ι) a Z+Z):=by
  apply one_le_exp
  unfold qF qW; positivity
 obtain ⟨c,_,hc⟩:=cofactor hh h1 hne
 refine ⟨_,qba hne,?_,?_⟩
 ·rw [vW,exp_nat_mul]
  exact qcg hh
 intro u y hy
 refine ⟨p₀.coord y i*c,?_⟩
 have he:(p₀.coord y i:F.K)=pick F u*(p₀.coord x₀ i:F.K):=by
  rw [qcD,hy,qcD,hv]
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
lemma partners (hu:qg F u H) (ha:H+(h+(h+5))+1≤ a)
  (hv:q.Has p₀ v₀ v) (ht:Rep β M t (u*v)) :
  q'.Has p₀ (pick F u • v₀) (u*v):=by
 obtain ⟨x,hx,rfl,rfl⟩:=hv
 obtain ⟨y,hy,he⟩:=ht
 exact ⟨y,hy,he,q.qjA q' p₀ hu ha hx hy he⟩
lemma qiD (ha:0≤ a) (hZ:0≤ Z) (hh:h+(h+5)≤ a)
  (hn:v₀≠0) (hv:q.Has p₀ v₀ v) :
  ∃ n:ℕ,0 < n∧(n:ℝ)≤ exp (vW F (Fintype.card ι) a Z) ∧
    ∀ u w,q'.Has p₀ (pick F u • v₀) w→ jd F n u:=by
 obtain ⟨x,hx,_,rfl⟩:=hv
 obtain ⟨n,hp,hN,he⟩:=p₀.qiq ha hZ
  (vZ (q.qcx q' hx) hh) (q.qbm q' p₀ x)
  (smul_ne_zero (mul_ne_zero q'.nz q.nz) hn)
 refine ⟨n,hp,hN,?_⟩
 rintro u _ ⟨y,_,_,hy⟩
 apply he u (q'.both q y)
 rw [qbm,hy,mul_comm (q.m:F.K),smul_comm (pick F u)]
end Shift
def rect (M:ι→ℕ) (j:ℕ):=sides (fun i=>j*M i)
lemma qX {f:ι→ℤ} :
  f∈rect M j ↔ ∀ i, |(f i:ℝ)| ≤ (j:ℝ)*M i:=by
 rw [rect,qV]
 simp only [interval,mem_Icc, ←abs_le]
 exact forall_congr' fun i=>by norm_cast
lemma qbH {f g:ι→ℤ} (hf:f∈rect M i) (hg:g∈rect M j) :
  f-g∈rect M (i+j):=by
 apply qX.mpr
 intro l
 rw [Pi.sub_apply,Int.cast_sub,Nat.cast_add,add_mul]
 exact (abs_sub _ _).trans (add_le_add (qX.mp hf l) (qX.mp hg l))
lemma qge {f g:ι→ℤ} (hf:f∈rect M i) (hg:g∈rect M j) :
  f+g∈rect M (i+j):=by
 apply qX.mpr
 intro l
 rw [Pi.add_apply,Int.cast_add,Nat.cast_add,add_mul]
 exact (abs_add_le _ _).trans (add_le_add (qX.mp hf l) (qX.mp hg l))
lemma qgg (h:i≤ j):rect M i⊆rect M j:=
 fun _ hx=>qX.mpr fun l=>(qX.mp hx l).trans (by gcongr)
lemma jl {f:ι→ℤ} : f∈rect M 4 ↔ ∀ i, |(f i:ℝ)| ≤ 4*M i:=by
 simpa using (qX (f:=f) (M:=M) (j:=4))
lemma qmD (h:0 < j) :
  (rect M j).card≤ j^Fintype.card ι*(sides M).card:=by
 rw [rect,vo,vo, ←card_univ, ←prod_const, ←prod_mul_distrib]
 refine prod_le_prod' fun i _ => ?_
 rw [mul_add,mul_one,mul_left_comm j 2]
 exact Nat.add_le_add_left h _
lemma qgf (h:qL B β M) (hj:0 < j) :
  ((rect M j).card:ℝ)≤ exp ((j:ℝ)*Fintype.card ι)*B.card:=by
 have he:=qmD (M:=M) hj
 rw [h.size] at he
 apply (Nat.cast_le.mpr he:((rect M j).card:ℝ) ≤ ↑(j^Fintype.card ι*B.card)).trans
 rw [Nat.cast_mul,Nat.cast_pow,mul_comm (j:ℝ),exp_nat_mul]
 gcongr
 exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
lemma qky (F:qb) (x y:ι→ℤ) :
  ints F (x-y)=ints F x - ints F y:=by ext i; simp [ints]
lemma qfm (F:qb) (x y:ι→ℤ) :
  ints F (x+y)=ints F x+ints F y:=by ext i; simp [ints]
namespace Pivot
variable (p₀:qq.Model F β M a Z)
def tag (x:ι→ℤ):=p₀.project (ints F x)
def tags:=(rect M 4).image p₀.tag
def pieces:=((rect M 8).filter (fun x=>p₀.tag x=0)).image (form β)
lemma qdy (x y:ι→ℤ):p₀.tag (x-y)=p₀.tag x - p₀.tag y:=by
 rw [tag,qky,map_sub]; rfl
lemma qnW (x y:ι→ℤ):p₀.tag (x+y)=p₀.tag x+p₀.tag y:=by
 rw [tag,qfm,map_add]; rfl
lemma qnX (ha:21≤ a) {x y:ι→ℤ}
  (hx:x∈rect M 20) (hy:y∈rect M 20) (he:form β x=form β y) :
  p₀.tag x=p₀.tag y:=by
 have ht:((20:ℕ):ℝ)≤ exp 20:=by norm_num; linarith [add_one_le_exp 20]
 have hh:=p₀.qjz (vQ (qX.mp hy) ht)
  (vQ (qX.mp hx) ht) (by linarith) (by rw [vR,vR,he])
 rwa [qas,qas] at hh
lemma qdz {x:ι→ℤ} (hx:x∈rect M 4) :
  p₀.tag x∈p₀.tags:=mem_image_of_mem _ hx
lemma qgj :
  ∃ f:(ι→ F.K)→(ι→ℤ), ∀ z∈p₀.tags,f z∈rect M 4∧p₀.tag (f z)=z:=by
 have h : ∀ z∈p₀.tags, ∃ x∈rect M 4,p₀.tag x=z:=fun z hz=>mem_image.mp hz
 choose! f hf using h
 exact ⟨f,hf⟩
lemma qdd {x y:ι→ℤ} (hx:x∈rect M 4) (hy:y∈rect M 4)
  (he:p₀.tag x=p₀.tag y) :
  form β x - form β y∈p₀.pieces:=by
 rw [←vM]
 have hx':x-y∈rect M 8:=by simpa only [Nat.reduceAdd] using qbH hx hy
 unfold pieces
 apply mem_image_of_mem
 exact mem_filter.mpr ⟨hx',by rw [qdy,he,sub_self]⟩
lemma qfU:0∈p₀.pieces:=by
 have hx:(0:ι→ℤ)∈rect M 4:=jl.mpr fun i=>by simp
 simpa using p₀.qdd hx hx rfl
lemma qmd (hv:v∈p₀.pieces - p₀.pieces) :
  ∃ x∈rect M 16,p₀.tag x=0∧form β x=v:=by
 obtain ⟨u,hu,w,hw,rfl⟩:=mem_sub.mp hv
 unfold pieces at hu hw
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
 obtain ⟨y,hy,rfl⟩:=mem_image.mp hw
 obtain ⟨hx,he⟩:=mem_filter.mp hx
 obtain ⟨hy,hf⟩:=mem_filter.mp hy
 have hx':x-y∈rect M 16:=by simpa only [Nat.reduceAdd] using qbH hx hy
 exact ⟨x-y,hx',by rw [qdy,he,hf,sub_self],vM β x y⟩
lemma qme (hp:qL B β M) :
  B.card≤ p₀.tags.card*p₀.pieces.card:=by
 obtain ⟨f,hf⟩:=p₀.qgj
 rw [←card_product]
 apply card_le_card_of_surjOn (fun d:(ι→ F.K) × ℂ=>form β (f d.1)+d.2)
 intro b hb
 have hb':b∈(sides M).image (form β):=by rw [hp.image]; exact hb
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hb'
 have hx':x∈rect M 4:=qgg (i:=1) (by decide) (by simpa [rect] using hx)
 have ht:=p₀.qdz hx'
 obtain ⟨he,hs⟩:=hf _ ht
 exact ⟨(p₀.tag x,form β x-form β (f (p₀.tag x))),
  mem_product.mpr ⟨ht,p₀.qdd hx' he hs.symm⟩,add_sub_cancel ..⟩
lemma qmh (ha:21≤ a) :
  p₀.tags.card*(p₀.pieces-p₀.pieces).card≤(rect M 20).card:=by
 obtain ⟨f,hf⟩:=p₀.qgj
 let g:(ι→ F.K) × ℂ→ℂ:=fun x=>form β (f x.1)+x.2
 let S:=p₀.tags ×ˢ (p₀.pieces-p₀.pieces)
 have he : ∀ x∈S, ∃ y∈rect M 20,p₀.tag y=x.1∧form β y=g x:=by
  intro x hx
  obtain ⟨hx,hy⟩:=mem_product.mp hx
  obtain ⟨hx,ht⟩:=hf _ hx
  obtain ⟨y,hy,hu,hv⟩:=p₀.qmd hy
  refine ⟨f x.1+y,by simpa only [Nat.reduceAdd] using qge hx hy,?_,?_⟩
  ·rw [qnW,ht,hu,add_zero]
  ·rw [qcP,hv]
 rw [←card_product]
 refine (card_le_card_of_injOn (s:=S) (t:=(rect M 20).image (form β)) g ?_ ?_).trans card_image_le
 ·intro x hx
  obtain ⟨y,hy,_,he⟩:=he x hx
  exact mem_image.mpr ⟨y,hy,he⟩
 intro x hx y hy hxy
 obtain ⟨l,hl,ht,hu⟩:=he x hx
 obtain ⟨r,hr,ht',hv⟩:=he y hy
 have h:x.1=y.1:=ht.symm.trans
  ((p₀.qnX ha hl hr (hu.trans (hxy.trans hv.symm))).trans ht')
 unfold g at hxy
 rw [h] at hxy
 exact Prod.ext h (add_left_cancel hxy)
lemma qfV :
  p₀.pieces⊆p₀.pieces-p₀.pieces:=by
 intro x hx
 exact mem_sub.mpr ⟨_,hx,0,p₀.qfU,sub_zero x⟩
lemma qfT (ha:21≤ a) (hp:qL B β M) :
  (p₀.tags.card:ℝ)*(p₀.pieces-p₀.pieces).card ≤
    exp (20*(Fintype.card ι:ℝ))*B.card:=by
 have hi:(p₀.tags.card:ℝ)*(p₀.pieces-p₀.pieces).card≤(rect M 20).card:=
  by exact_mod_cast p₀.qmh ha
 exact hi.trans (by simpa using qgf hp (show 0 < 20 by decide))
lemma qmg (ha:21≤ a) (hp:qL B β M) :
  ql.Small p₀.pieces (20*Fintype.card ι+1):=by
 refine ⟨by omega,⟨_,p₀.qfU⟩,?_⟩
 have hn:(0:ℝ) < p₀.tags.card:=by
  have ht:(0:ι→ℤ)∈rect M 4:=jl.mpr fun i=>by simp
  exact_mod_cast card_pos.mpr ⟨_,p₀.qdz ht⟩
 have hl:(B.card:ℝ)≤ p₀.tags.card*(p₀.pieces.card:ℝ):=by
  exact_mod_cast p₀.qme hp
 apply le_of_mul_le_mul_left _ hn
 refine (p₀.qfT ha hp).trans ?_
 rw [mul_left_comm (p₀.tags.card:ℝ)]
 push_cast
 gcongr
 linarith
lemma qmf {o:ι} (ho:o ∉ short M Z) (hp:qL B β M) :
  Run (region p₀.pieces 1) (M o):=by
 refine ⟨β o,hp.nonzero o,?_⟩
 intro i
 rw [region,one_nsmul]
 apply p₀.qfV
 let x:ι→ℤ:=Pi.single o (i.val:ℤ)
 have hx:x∈rect M 8:=by
  apply qgg (i:=1) (by decide)
  rw [rect,qV]
  intro j
  simp only [interval,mem_Icc,x,Pi.single_apply,one_mul]
  split
  ·subst j; omega
  ·omega
 have hz:p₀.tag x=0:=by
  apply p₀.qga
  apply (qO _).mpr
  intro j hj
  have hne:j≠o:=by rintro rfl; contradiction
  simp [ints,x,hne]
 exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,by simp [x,vL]⟩
end Pivot
namespace Shift
variable (q:Shift F β M h z) (p₀:Model F β M a Z) {v₀:ι→ F.K}
lemma qgu (hu:q.Has p₀ v₀ u) (hv:q.Has p₀ v₀ v):u-v∈p₀.pieces:=by
 obtain ⟨x,hx,rfl,h⟩:=hu
 obtain ⟨y,hy,rfl,h'⟩:=hv
 rw [add_sub_add_left_eq_sub]
 exact p₀.qdd (jl.mpr hx) (jl.mpr hy)
  (add_left_cancel (h.trans h'.symm))
set_option maxHeartbeats 1600000 in
lemma overlap {o:ι} (ho:o ∉ short M Z) (hp:qL B β M)
  (ha:21≤ a) (hl:h+(h+5)+H+1≤ a)
  (hu:qg F u H) (hn:u≠0)
  (hc:10≤ C) (hm:exp (C/4)≤ M o) (hs : ¬qg F u C)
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
  exact q.qgu p₀ (hv v hv').1 (hv _ hx).1
 have h2 : ∀ y∈V.image f,u*y+0∈p₀.pieces:=by
  intro y h
  obtain ⟨v,hv',rfl⟩:=mem_image.mp h
  rw [add_zero,show f v=v-x from rfl,mul_sub]
  exact ht.qgu p₀ (hy v hv') (hy x hx)
 have hh:=qd.overlap (p₀.qmg ha hp) (p₀.qmf ho hp)
  h1 h2 hu.mem hn hc hm hs
 have hf:Function.Injective f:=fun _ _ e=>sub_left_inj.mp e
 rw [card_image_of_injective _ hf] at hh
 norm_num at hh
 exact hh
end Shift
structure jh (F:qb) (β:ι→ℂ) (M:ι→ℕ) (a Z:ℝ) where
 f:(ι→ F.K)→ₗ[F.K] F.K
 kill:space F β M a≤ LinearMap.ker f
 sees : ∃ i,i ∉ short M Z∧f (single F i)≠0
lemma qnx (F:qb) {o:ι} (hn:β o≠0) :
  single F o ∉ space F β M a:=by
 intro h
 apply hn
 have he:=LinearMap.mem_ker.mp (qaO _ _ _ _ h)
 simpa [lin,single,Pi.single_apply,apply_ite,ite_mul] using he
set_option maxHeartbeats 1600000 in
lemma separate {o:ι} (ho:o ∉ short M Z) (hn:β o≠0)
  (hr : ¬Ray F β M a Z o) (w:ι→ F.K) :
  ∃ D:jh F β M a Z,D.f w=0:=by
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
    exact qnx F hn (he ▸ hs:single F o∈S)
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
namespace jh
variable (D₁:jh F β M a Z) {c:F.K} {x₁ y₁:ι→ℤ}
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
lemma qeT {x:ι→𝓞 F.K} (hx:Long M Z x):D₁.f (cast F x)∈D₁.grid:=by
 rw [←(Pi.basisFun F.K ι).sum_repr (cast F x),map_sum]
 refine Submodule.sum_mem _ fun i _ => ?_
 rw [Pi.basisFun_repr,Pi.basisFun_apply,map_smul]
 by_cases hi:i∈short M Z
 ·rw [(qO _).mp ((qaD F _).mpr hx) i hi,zero_smul]
  exact D₁.grid.zero_mem
 exact D₁.grid.smul_mem (x i) (D₁.basic hi)
lemma f_int {x:ι→ℤ} (hx:Long M Z x):D₁.f (ints F x)∈D₁.grid:=by
 rw [←qas]
 apply D₁.qeT
 apply (qO _).mpr
 intro i hi
 simp [integer,(qO _).mp hx i hi]
abbrev Input (M:ι→ℕ) (Z:ℝ):=LinearMap.ker (mask ℤ (short M Z))
def action (c:F.K):Input M Z →+ (F.K ⧸ D₁.grid) where
 toFun x:=D₁.grid.mkQ (c*D₁.f (ints F x.val))
 map_zero':=by
  change D₁.grid.mkQ (c*D₁.f (ints F (0:ι→ℤ)))=0
  simp [show ints F (0:ι→ℤ)=0 by ext i; simp [ints]]
 map_add' x y:=by
  change D₁.grid.mkQ (c*D₁.f (ints F (x.val+y.val)))=_
  rw [qfm,map_add,mul_add,map_add]
lemma qgI {x:Input M Z} :
  D₁.action c x=0 ↔ c*D₁.f (ints F x.val)∈D₁.grid:=
 Submodule.Quotient.mk_eq_zero _
lemma qdc :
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
    apply (qO _).mpr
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
def jI (c:F.K) (m:ℕ):=∃ r:𝓞 F.K,(r:F.K)=m*c
lemma sequence (hm:0 < m) (hc:jI c m)
  (hh : ∀ n,0 < n→ jI c n→ l≤ n) :
  ∃ x,Function.Injective (fun i:Fin l=>i.val • D₁.action c x):=
 qoU (D₁.action c) hm (D₁.qdc.mpr hc)
  fun n hn h=>hh n hn (D₁.qdc.mp h)
lemma qjt {o:ι} (ho:o ∉ short M Z) (hn:β o≠0)
  (hr : ¬Ray F β M a Z o) (hm:0 < m) (hc:jI c m)
  (hh : ∀ n,0 < n→ jI c n→ l≤ n) :
  ∃ v:Fin l × Fin l→ Input M Z, ∀ i j,
    (∀ D:jh F β M a Z,D.action c (v i)=D.action c (v j))→ i=j:=by
 obtain ⟨D,_⟩:=separate ho hn hr 0
 obtain ⟨x,hx⟩:=D.sequence hm hc hh
 obtain ⟨E,he⟩:=separate ho hn hr (ints F x.val)
 obtain ⟨y,hy⟩:=E.sequence hm hc hh
 have hz:E.action c x=0:=E.qgI.mpr (by rw [he,mul_zero]; exact E.grid.zero_mem)
 refine ⟨fun i=>i.1.val • x+i.2.val • y,?_⟩
 rintro ⟨i,j⟩ ⟨k,l⟩ h
 have h1:=h E
 simp only [map_add,map_nsmul,hz,smul_zero,zero_add] at h1
 have hj:=hy h1
 subst l
 have h2:=h D
 simp only [map_add,map_nsmul,add_left_inj] at h2
 exact Prod.ext (hx h2) rfl
lemma residue (x:Input M Z) (hm:0 < m)
  (hw : ∀ i ∉ short M Z,m≤ M i) :
  ∃ y:Input M Z,y.val∈rect M 1 ∧ ∃ z:Input M Z,x=y+m • z:=by
 let r:ι→ℤ:=fun i=>x.val i % m
 let d:ι→ℤ:=fun i=>x.val i/m
 have hr:r∈Input M Z:=by
  apply (qO _).mpr
  intro i hi
  simp [r,(qO _).mp x.property i hi]
 have hd:d∈Input M Z:=by
  apply (qO _).mpr
  intro i hi
  simp [d,(qO _).mp x.property i hi]
 refine ⟨⟨r,hr⟩,?_,⟨d,hd⟩,?_⟩
 ·apply qX.mpr
  intro i
  change |(r i:ℝ)| ≤ _
  rw [Nat.cast_one,one_mul]
  by_cases hi:i∈short M Z
  ·simp [(qO _).mp hr i hi]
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
  (hr : ¬Ray F β M a Z o) (hm:0 < m) (hc:jI c m)
  (hw : ∀ i ∉ short M Z,m≤ M i) (hh : ∀ n,0 < n→ jI c n→ l≤ n) :
  ∃ v:Fin l × Fin l→ Input M Z,(∀ i,(v i).val∈rect M 1) ∧
    ∀ i j,(∀ D:jh F β M a Z,D.action c (v i)=D.action c (v j))→ i=j:=by
 obtain ⟨w,hw'⟩:=qjt ho hn hr hm hc hh
 choose v hv z hz using fun i=>residue (w i) hm hw
 have he (D:jh F β M a Z) (i):D.action c (w i)=D.action c (v i):=by
  rw [hz i,map_add,map_nsmul,D.qdc.mpr hc,add_zero]
 exact ⟨v,hv,fun i j h=>hw' i j (fun D=>by rw [he,he,h D])⟩
lemma qkM (p₀:Model F β M a Z)
  {x:Input M Z} {y:ι→𝓞 F.K}
  (h:cast F y - pick F u • ints F x.val∈space F β M a) :
  D₁.action (p₀.factor*pick F u) x=0:=by
 have hp:p₀.project (ints F x.val)=0:=by
  apply p₀.qga
  apply (qO _).mpr
  intro i hi
  simp [ints,(qO _).mp x.property i hi]
 have hy:=LinearMap.mem_ker.mp (p₀.vanish h)
 rw [map_sub,map_smul,hp,smul_zero,sub_zero] at hy
 have hf:=D₁.qeT (p₀.qgA hy)
 have he:=LinearMap.mem_ker.mp (D₁.kill h)
 rw [map_sub,map_smul,sub_eq_zero] at he
 have hl:=LinearMap.mem_ker.mp (D₁.kill (p₀.same (cast F y)))
 rw [map_sub,map_smul,he,sub_eq_zero,smul_eq_mul,smul_eq_mul,←mul_assoc] at hl
 rw [D₁.qgI,hl]
 rwa [Pivot.vS] at hf
lemma blocked (p₀:Model F β M a Z) (hu:qg F u H) (ha:H+9≤ a)
  {x:Input M Z} {y:ι→ℤ} (hx:x.val∈rect M 8) (hy:y∈rect M 8)
  (he:form β y=u*form β x.val) :
  D₁.action (p₀.factor*pick F u) x=0:=by
 have ht:((8:ℕ):ℝ)≤ exp 8:=by norm_num; linarith [add_one_le_exp 8]
 have hh:=qfs (β:=β) hu (vQ (qX.mp hx) ht)
  (vQ (qX.mp hy) ht) (show H+8+1≤ a by linarith)
  (by rw [vR,vR,he])
 rw [qas F x.val] at hh
 exact D₁.qkM p₀ hh
lemma same (p₀:Model F β M a Z) (hu:qg F u H) (ha:H+9≤ a)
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
  simpa only [Nat.reduceAdd] using qbH hy hx
 ·simpa only [Nat.reduceAdd] using qbH (jl.mpr hw) (jl.mpr hv)
 ·rw [hxy,vM,vM]
  linear_combination hv' - hw'
end jh
namespace Pivot
variable (p₀:qq.Model F β M a Z)
lemma qis (hc:jd F m u) :
  jh.jI (p₀.factor*pick F u) m:=by
 obtain ⟨c,hc⟩:=hc
 refine ⟨c*p₀.A.det,?_⟩
 change (c:F.K)*p₀.factor=_
 rw [hc]; ring
set_option maxHeartbeats 1600000 in
lemma packing {o:ι} (ho:o ∉ short M Z) (hn:β o≠0)
  (hr : ¬Ray F β M a Z o) (hu:qg F u H) (ha:H+9≤ a)
  (hm:0 < m) (hc:jd F m u) (hw : ∀ i ∉ short M Z,m≤ M i)
  (hh : ∀ n,0 < n→ jh.jI (p₀.factor*pick F u) n→ l≤ n)
  (hv : ∀ v∈V,Rep β M z v∧Rep β M t (u*v)) :
  V.card*l^2≤(rect M 5).card:=by
 obtain ⟨w,hw',hi⟩:=jh.shifts ho hn hr hm (p₀.qis hc) hw hh
 choose! f hf he using fun v h=>(hv v h).1
 have hsize : ∀ v∈V,f v∈rect M 4:=fun v h=>jl.mpr (hf v h)
 have ht : ∀ v∈V,Rep β M t (u*(z+form β (f v))):=
  fun v h=>by rw [←he v h]; exact (hv v h).2
 have eq:V.card*l^2=(V ×ˢ (univ:Finset (Fin l × Fin l))).card:=by
  simp [sq]
 rw [eq]
 refine card_le_card_of_injOn (fun x=>f x.1+(w x.2).val) ?_ ?_
 ·intro x hx
  obtain ⟨hx,_⟩:=mem_product.mp hx
  simpa only [Nat.reduceAdd,Finset.mem_coe] using qge (hsize x.1 hx) (hw' x.2)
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
end qq
end qa.qd
end
end
section
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {A:Finset ℂ} {x:ℂ} {c:qj} {H K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a h Z:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
lemma qbo (h:u∈F.K):jd F m u ↔ IsIntegral ℤ ((m:ℂ)*u):=by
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
lemma jg (u:ℂ):0 < den u:=by
 unfold den
 split
 ·rename_i h; exact (Nat.find_spec h).1
 ·exact one_pos
lemma qau (h:qg F u H) :
  IsIntegral ℤ ((den u:ℂ)*u)∧(den u:ℝ)≤ exp H:=by
 obtain ⟨m,hm,hu,hx,_⟩:=h
 have he : ∃ m:ℕ,0 < m∧IsIntegral ℤ ((m:ℂ)*u):=⟨m,hm,hx⟩
 rw [den,dif_pos he]
 exact ⟨(Nat.find_spec he).2,(Nat.cast_le.mpr (Nat.find_min' he ⟨hm,hx⟩)).trans hu⟩
lemma qbr (h:qg F u H):jd F (den u) u:=
 (qbo h.mem).mpr (qau h).1
lemma qjf (h:qg F u H) (he:IsIntegral ℤ ((n:ℂ)*u)):den u ∣ n:=by
 have hx:=(qau h).1
 have hr:IsIntegral ℤ (((n % den u:ℕ):ℂ)*u):=by
  have hh:=he.sub (hx.nsmul (n/den u))
  rw [nsmul_eq_mul, ←mul_assoc, ←sub_mul] at hh
  rw [Nat.mod_eq_sub_mul_div,
    Nat.cast_sub (Nat.mul_div_le _ _),Nat.cast_mul,mul_comm (den u:ℂ)]
  exact hh
 apply Nat.dvd_of_mod_eq_zero
 by_contra hn
 have h₀ : ∃ m:ℕ,0 < m∧IsIntegral ℤ ((m:ℂ)*u):=⟨den u,jg u,hx⟩
 have hmin:den u≤ n % den u:=by
  conv=>lhs; rw [den,dif_pos h₀]
  exact Nat.find_min' h₀ ⟨Nat.pos_of_ne_zero hn,hr⟩
 exact (Nat.mod_lt _ (jg u)).not_ge hmin
lemma qeF (h:qg F u H) (hc:jd F n u):den u ∣ n:=
 qjf h ((qbo h.mem).mp hc)
def rest (m:ℕ) (u:ℂ):=den u/(den u).gcd m
lemma qgk (m:ℕ) (u:ℂ):0 < rest m u:=
 Nat.div_pos (Nat.le_of_dvd (jg u) (Nat.gcd_dvd_left ..))
  (Nat.gcd_pos_of_pos_left _ (jg u))
lemma qmT (m:ℕ) (u:ℂ):rest m u≤ den u:=Nat.div_le_self ..
lemma qmU (h:den u ∣ m):rest m u=1:=by
 rw [rest,Nat.gcd_eq_left h,Nat.div_self (jg u)]
lemma qjg (m:ℕ) (u:ℂ):den u ∣ m*rest m u:=by
 have hh:=(Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left (den u) m)
  (Nat.gcd_pos_of_pos_left m (jg u))).mp (dvd_refl (rest m u))
 exact hh.trans (mul_dvd_mul (Nat.gcd_dvd_right ..) (dvd_refl _))
lemma qmS (h:den u ∣ m*n):rest m u ∣ n:=by
 have hg:=Nat.gcd_pos_of_pos_left m (jg u)
 apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
 rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg, ←mul_assoc,
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
 exact h
namespace Pivot
variable (p₀:qq.Model F β M a Z)
def jX:=Ideal.absNorm (qh p₀.A.det)
lemma qhS:0 < p₀.jX:=qba p₀.nz
lemma qhQ (ha:0≤ a) (hZ:0≤ Z) :
  (p₀.jX:ℝ)≤ exp (F.degree*qW (Fintype.card ι) a Z):=by
 rw [exp_nat_mul]
 exact qcg (p₀.jP ha hZ)
lemma qjh (hu:qg F u H) (hn:0 < n)
  (hc:jh.jI (p₀.factor*pick F u) n) :
  rest p₀.jX u≤ n:=by
 obtain ⟨c,hc⟩:=hc
 have h:(p₀.jX:𝓞 F.K)∈Ideal.span {p₀.A.det}:=Ideal.absNorm_mem _
 obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp h
 apply Nat.le_of_dvd hn
 apply qmS
 apply qeF hu
 refine ⟨v*c,?_⟩
 have he:(p₀.jX:F.K)=p₀.factor*(v:F.K):=by
  change (p₀.jX:F.K)=((p₀.A.det*v:𝓞 F.K):F.K)
  rw [←hv]; simp
 change (v:F.K)*(c:F.K)=_
 rw [hc,Nat.cast_mul,he]
 ring
end Pivot
end qq
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {p:ℂ} {k m n:ℕ}
variable {b h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
open qa.qu
namespace qP
variable {p₀:Place L₀} {I₀:Finset (Place L₀)}
lemma qcR (p:Place L₀) (n:ℕ):val p (n:L₀)≤1:=by
 rw [←map_natCast (algebraMap (𝓞 L₀) L₀)]
 exact qu.integer p _
lemma qfl (p:Place L₀) (n:ℕ) :
  val p (n:L₀)=p.intValuation (n:𝓞 L₀):=by
 rw [←map_natCast (algebraMap (𝓞 L₀) L₀)]
 exact p.valuation_of_algebraMap _
lemma qdD (p:Place L₀) (n:ℕ) :
  val p (n:L₀) < 1 ↔ p.asIdeal ∣ qh (n:𝓞 L₀):=by
 rw [qfl]
 exact p.intValuation_lt_one_iff_dvd _
lemma qat (L₀:Type) [Field L₀] [NumberField L₀] (n:ℕ) :
  Ideal.absNorm (qh (n:𝓞 L₀))=n^Module.finrank ℚ L₀:=by
 rw [qe.qh,Ideal.absNorm_span_natCast,RingOfIntegers.rank]
lemma qhv {I:Ideal (𝓞 L₀)}
  (h : ∀ p∈I₀,p.asIdeal ∣ I) :
  ∏ p∈I₀,Ideal.absNorm p.asIdeal ∣ Ideal.absNorm I:=by
 rw [←map_prod]
 apply map_dvd
 exact prod_dvd_of_coprime (fun p _ q _ he=>p.isCoprime_of_ne q he) h
lemma qeE {I:Ideal (𝓞 L₀)} (hn:0 < Ideal.absNorm I)
  (h : ∀ p∈I₀,p.asIdeal ∣ I) (hb : ∀ p∈I₀,exp b≤ qm p) :
  (I₀.card:ℝ)*b≤ log (Ideal.absNorm I):=by
 have he : ∏ p∈I₀,qm p≤(Ideal.absNorm I:ℝ):=by
  unfold qm
  exact_mod_cast Nat.le_of_dvd hn (qhv h)
 rw [←exp_le_exp,exp_nat_mul,exp_log (by exact_mod_cast hn), ←prod_const]
 exact (prod_le_prod (fun _ _=>(exp_pos _).le) hb).trans he
lemma qfk (hn:0 < n)
  (h : ∀ p∈I₀,val p (n:L₀) < 1) (hb : ∀ p∈I₀,exp b≤ qm p) :
  (I₀.card:ℝ)*b≤(Module.finrank ℚ L₀:ℝ)*log n:=by
 have he:=qeE (I:=qh (n:𝓞 L₀))
  (by rw [qat]; positivity) (fun p hp=>(qdD ..).mp (h p hp)) hb
 rwa [qat,Nat.cast_pow,log_pow] at he
def pool (L₀:Type) [Field L₀] [NumberField L₀] (n:ℕ):=
 (places L₀ ((n:ℝ)^Module.finrank ℚ L₀)).filter fun p=>val p (n:L₀) < 1
lemma qde (hn:0 < n):p₀∈pool L₀ n ↔ val p₀ (n:L₀) < 1:=by
 rw [pool,mem_filter,qaH,and_iff_right_iff_imp]
 intro h
 have hd:=map_dvd Ideal.absNorm ((qdD ..).mp h)
 rw [qat] at hd
 unfold qm
 exact_mod_cast Nat.le_of_dvd (pow_pos hn _) hd
lemma qfX (L₀:Type) [Field L₀] [NumberField L₀] (hn:0 < n) :
  ((pool L₀ n).card:ℝ)≤2*Module.finrank ℚ L₀*log n:=by
 have ht (p:Place L₀):exp (1/2)≤ qm p:=
  (by rw [←le_log_iff_exp_le (by norm_num:(0:ℝ) < 2)]; linarith [log_two_gt_d9] :
    exp (1/2)≤2).trans (qbM p)
 have he:=qfk (I₀:=pool L₀ n) hn
  (fun _ h=>(qde hn).mp h) (fun p _=>ht p)
 linarith
lemma qor (h:m ∣ n) (p:Place L₀):val p (n:L₀)≤ val p (m:L₀):=by
 obtain ⟨k,rfl⟩:=h
 rw [Nat.cast_mul,map_mul]
 exact mul_le_of_le_one_right zero_le (qcR p _)
lemma qkX {I:Ideal (𝓞 L₀)} (hn:0 < Ideal.absNorm I)
  (h:p₀.asIdeal^m ∣ I) :
  (m:ℝ)≤2*log (Ideal.absNorm I):=by
 have hd:=map_dvd Ideal.absNorm h
 rw [map_pow] at hd
 have he:qm p₀^m≤(Ideal.absNorm I:ℝ):=by
  unfold qm
  exact_mod_cast Nat.le_of_dvd hn hd
 have hb:=log_le_log (pow_pos (jb p₀) m) he
 rw [log_pow] at hb
 have hh:1/2≤ log (qm p₀):=by
  exact (by linarith [log_two_gt_d9]:(1:ℝ)/2≤ log 2).trans
    (log_le_log (by norm_num) (qbM p₀))
 linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)]
lemma qos (hn:0 < n) (p:Place L₀) :
  -(2*Module.finrank ℚ L₀*log n)≤((val p (n:L₀)).log:ℝ):=by
 have hn':val p (n:L₀)≠0:=(val p).ne_zero_iff.mpr (by exact_mod_cast hn.ne')
 have h0:(val p (n:L₀)).log≤0:=by
  rw [←WithZero.log_one,WithZero.log_le_log hn' one_ne_zero]
  exact qcR p n
 set m:=(-(val p (n:L₀)).log).toNat
 have hm : -(m:ℤ)=(val p (n:L₀)).log:=by dsimp [m]; omega
 have hd:p.asIdeal^m ∣ qh (n:𝓞 L₀):=by
  rw [qe.qh, ←p.intValuation_le_pow_iff_dvd, ←qfl,hm,
    WithZero.exp_log hn']
 have he:=qkX (by rw [qat]; positivity) hd
 rw [qat,Nat.cast_pow,log_pow] at he
 rw [←hm,Int.cast_neg,Int.cast_natCast]; linarith
end qP
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {x p:ℂ} {K:ℝ} {m:ℕ} {F:qb}
variable {u:ℂ} {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
open qq qa.qu qP
variable {p₀:Place F.K}
lemma jE (h:u∈F.K) (hu:u≠0) (p:Place F.K) :
  rates F u p≠0:=(val p).ne_zero_iff.mpr (vD h hu)
lemma qdk (h:u∈F.K) (p:Place F.K) :
  rates F u⁻¹ p=(rates F u p)⁻¹:=by
 have he:pick F u⁻¹=(pick F u)⁻¹:=by
  apply Subtype.ext
  rw [qD (F.K.inv_mem h),Subfield.coe_inv,qD h]
 simp [rates,he]
lemma qfn (h:jd F m u) (hu:u∈F.K) (hn : ‖u‖ = 1) :
  jd F m u⁻¹:=by
 apply (qbo (F.K.inv_mem hu)).mpr
 have he:=((qbo hu).mp h).map (RingHom.toIntAlgHom (conj:ℂ →+* ℂ))
 rw [Complex.inv_eq_conj hn]
 simpa using he
lemma qcB (h:jd F m u) (p:Place F.K) :
  val p (m:F.K)*rates F u p≤1:=by
 obtain ⟨x,hx⟩:=h
 rw [rates, ←map_mul, ←hx]
 exact qu.integer p x
lemma qex (h:jd F m u) (hm:0 < m) (hu:u∈F.K) (hn:u≠0)
  (p:Place F.K) :
  ((rates F u p).log:ℝ)≤2*F.degree*log m:=by
 have h1:val p (m:F.K)≠0:=(val p).ne_zero_iff.mpr (by exact_mod_cast hm.ne')
 have h2:=jE hu hn p
 have he:=(WithZero.log_le_log (mul_ne_zero h1 h2) one_ne_zero).mpr (qcB h p)
 rw [WithZero.log_mul h1 h2,WithZero.log_one] at he
 have he':((val p (m:F.K)).log:ℝ)+((rates F u p).log:ℝ)≤0:=by exact_mod_cast he
 unfold qb.degree
 linarith [qos hm p]
lemma qir (h:jd F m u) (hm:0 < m) (hu:u∈F.K) (hn : ‖u‖ = 1)
  (p:Place F.K) :
  |((rates F u p).log:ℝ)| ≤ 2*F.degree*log m:=by
 have he:=qex (qfn h hu hn) hm (F.K.inv_mem hu) (inv_ne_zero (qI hn)) p
 rw [qdk hu,WithZero.log_inv,Int.cast_neg] at he
 exact abs_le.mpr ⟨neg_le.mp he,qex h hm hu (qI hn) p⟩
lemma qgc (h:jd F m u) (hu:u∈F.K) (hn : ‖u‖ = 1)
  (hp:rates F u p₀≠1):val p₀ (m:F.K) < 1:=by
 have he:=qcB h p₀
 have hi:=qcB (qfn h hu hn) p₀
 rw [qdk hu] at hi
 refine lt_of_le_of_ne (qcR _ _) ?_
 intro hh
 rw [hh,one_mul] at he hi
 exact hp (le_antisymm he ((inv_le_one₀
  (lt_of_le_of_ne zero_le (jE hu (qI hn) p₀).symm)).mp hi))
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {A:Finset ℂ} {X:ℝ} {k:ℕ}
variable {a h:ℝ} {i:ℕ}
def lists {α:Type} (A:Finset α) (k:ℕ):=
 (range (k+1)).biUnion fun i=>A.powersetCard i
lemma qby {α:Type} {A X:Finset α} (h:X⊆A) (h':X.card≤ k) :
  X∈lists A k:=
 mem_biUnion.mpr ⟨X.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩
lemma qcW {α:Type} (A:Finset α) (k:ℕ) :
  (lists A k).card≤(A.card+1)^k:=by
 refine card_biUnion_le.trans (le_trans (sum_le_sum ?_) (qpg _ k))
 intro i _
 rw [card_powersetCard]; exact Nat.choose_le_pow ..
lemma qfy {α:Type} (A:Finset α) (h:(A.card:ℝ)+1≤ exp a)
  (hx:0≤ X) (ha:0≤ a) :
  ((lists A ⌊X⌋₊).card:ℝ)≤ exp (X*a):=by
 calc
  _≤((A.card:ℝ)+1)^⌊X⌋₊:=by exact_mod_cast qcW A ⌊X⌋₊
  _≤(exp a)^⌊X⌋₊:=by gcongr
  _≤_:=by rw [←exp_nat_mul]; gcongr; exact Nat.floor_le hx
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {U:Finset ℂ} {x p z:ℂ} {H J X Y K:ℝ} {k m:ℕ} {F:qb}
variable {u v:ℂ} {h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
open qq qa.qu qP
variable {p₀:Place F.K}
def early (F:qb) (J:ℝ) (u:ℂ) (p:Place F.K):=
 if (qa.qu.prime p:ℝ)≤ exp J then rates F u p else 1
def support (F:qb) (J:ℝ) (m:ℕ) (u:ℂ):=
 (pool F.K m).filter fun p=>exp J < (qa.qu.prime p:ℝ)∧rates F u p≠1
def late (F:qb) (J:ℝ) (m:ℕ) (u:ℂ):=
 (support F J m u).image fun p=>(p,(rates F u p).log)
lemma qgw (hu:qg F u H) (hn : ‖u‖ = 1) (hm:0 < m)
  (hd:den u ∣ m) :
  p₀∈support F J m u ↔ exp J < (qa.qu.prime p₀:ℝ)∧rates F u p₀≠1:=by
 rw [support,mem_filter,and_iff_right_iff_imp]
 intro h
 exact (qde hm).mpr ((qor hd p₀).trans_lt
  (qgc (qbr hu) hu.mem hn h.2))
lemma qfo (he:late F J m u=late F J m v) (hp:p₀∈support F J m u)
  (hu:u∈F.K) (hv:v∈F.K) (hn:u≠0) (hn':v≠0) :
  rates F u p₀=rates F v p₀:=by
 have hh:(p₀,(rates F u p₀).log)∈late F J m v:=he ▸ mem_image_of_mem _ hp
 obtain ⟨p,_,he⟩:=mem_image.mp hh
 obtain ⟨rfl,he⟩:=Prod.mk.inj he
 exact (WithZero.exp_log (jE hu hn _)).symm.trans
  ((congrArg WithZero.exp he.symm).trans (WithZero.exp_log (jE hv hn' _)))
lemma recorded (hu:qg F u H) (hv:qg F v H) (hn : ‖u‖ = 1) (hn' : ‖v‖ = 1)
  (hm:0 < m) (hd:den u ∣ m) (hd':den v ∣ m)
  (he:early F J u=early F J v) (hl:late F J m u=late F J m v) :
  rates F u=rates F v:=by
 funext p
 by_cases hp:(qa.qu.prime p:ℝ)≤ exp J
 ·simpa [early,hp] using congrFun he p
 by_cases hi:rates F u p=1
 ·by_cases hi':rates F v p=1
  ·exact hi.trans hi'.symm
  exact (qfo hl.symm ((qgw hv hn' hm hd').mpr ⟨not_le.mp hp,hi'⟩)
    hv.mem hu.mem (qI hn') (qI hn)).symm
 exact qfo hl ((qgw hu hn hm hd).mpr ⟨not_le.mp hp,hi⟩)
  hu.mem hv.mem (qI hn) (qI hn')
lemma qnU (hu:qg F u H) (hn : ‖u‖ = 1) (hJ:0 < J)
  (m:ℕ) :
  ((late F J m u).card:ℝ)≤(F.degree:ℝ)*log (den u)/J:=by
 refine (Nat.cast_le.mpr (card_image_le ..)).trans ((le_div_iff₀ hJ).mpr ?_)
 apply qfk (jg u)
 ·intro p hp
  exact qgc (qbr hu) hu.mem hn (mem_filter.mp hp).2.2
 ·intro p hp
  exact (mem_filter.mp hp).2.1.le.trans (by
    unfold qm
    exact_mod_cast jx.qbF p)
def alphabet (F:qb) (m:ℕ) (H:ℝ):=
 (pool F.K m) ×ˢ interval ⌈2*F.degree*H⌉₊
def vl (F:qb) (Y H:ℝ):=
 2*F.degree*Y*(2*(2*F.degree*H+1)+1)+1
lemma qbY (k:ℕ):(interval k).card=2*k+1:=by
 rw [interval,Int.card_Icc]; omega
lemma qbZ {z:ℤ} (h : |(z:ℝ)| ≤ H):z∈interval ⌈H⌉₊:=by
 rw [interval,mem_Icc,←abs_le]
 exact_mod_cast h.trans (Nat.le_ceil _)
lemma qkH (hu:qg F u H) (hn : ‖u‖ = 1) :
  late F J m u⊆alphabet F m H:=by
 intro x hx
 obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
 refine mem_product.mpr ⟨(mem_filter.mp hp).1,qbZ ?_⟩
 have ht:log (den u)≤ H:=
  (log_le_iff_le_exp (by exact_mod_cast jg u)).mpr (qau hu).2
 exact (qir (qbr hu) (jg u) hu.mem hn p).trans (by gcongr)
lemma qhI (F:qb) (hm:0 < m) (hy:log m≤ Y) (hH:0≤ H) :
  ((alphabet F m H).card:ℝ)+1≤ vl F Y H:=by
 rw [alphabet,card_product,qbY,vl]
 push_cast
 have he:=qfX F.K hm
 change ((pool F.K m).card:ℝ)≤2*F.degree*log m at he
 have hy':=he.trans (mul_le_mul_of_nonneg_left hy (by positivity))
 have hce:=Nat.ceil_lt_add_one (by positivity:0≤2*(F.degree:ℝ)*H)
 gcongr
 exact (Nat.cast_nonneg _).trans hy'
lemma qkG (hU : ∀ u∈U,qg F u H ∧ ‖u‖ = 1∧log (den u)≤ X)
  (hm:0 < m) (hy:log m≤ Y) (hH:0≤ H) (hX:0≤ X)
  (hJ:0 < J) (hh:0≤ h) (hl:vl F Y H≤ exp h)
  (hc:(F.degree:ℝ)*h*128≤ J) :
  ((U.image (late F J m)).card:ℝ)≤ exp (X/128):=by
 have hs:U.image (late F J m)⊆lists (alphabet F m H) ⌊(F.degree:ℝ)*X/J⌋₊:=by
  intro x hx
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
  obtain ⟨hu,hn,hx⟩:=hU _ hu
  refine qby (qkH hu hn) (Nat.le_floor ?_)
  exact (qnU hu hn hJ _).trans (by gcongr)
 refine (Nat.cast_le.mpr (card_le_card hs)).trans ((qfy _
  ((qhI F hm hy hH).trans hl) (by positivity) hh).trans (exp_le_exp.mpr ?_))
 rw [div_mul_eq_mul_div,div_le_div_iff₀ hJ (by norm_num)]
 nlinarith [mul_le_mul_of_nonneg_right hc hX]
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {V U A B:Finset ℂ} {H J Y K:ℝ} {m n:ℕ} {F:qb}
variable {u v w:ℂ} {h:ℝ} {i l:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
open qq qa.qu qP
def weight (n:ℕ):=(n:ℝ)^(-(3/2):ℝ)
def ve:=∑' n,weight n
lemma vb (n:ℕ):0≤ weight n:=by unfold weight; positivity
lemma qoD (I:Finset ℕ) : ∑ n∈I,weight n≤ ve:=
 Summable.sum_le_tsum I (fun n _=>vb n)
  (summable_nat_rpow.mpr (by norm_num))
structure jA (F:qb) (U:Finset ℂ) (H J K Y:ℝ):Prop where
 height : ∀ u∈U,qg F u H
 unit : ∀ u∈U, ‖u‖ = 1
 Hpos:0≤ H
 Jpos:0 < J
 Kpos:0≤ K
 first:((U.image (early F J)).card:ℝ)≤ exp K
 last : ∃ h,0≤ h∧vl F (Y+H) H≤ exp h∧(F.degree:ℝ)*h*128≤ J
 orders:vV F H≤ exp K
 series:(H+1)*ve≤ exp K
def bin (u:ℂ):=⌊log (den u)⌋₊
lemma qkW (u:ℂ):0≤ log (den u):=
 log_nonneg (by exact_mod_cast jg u)
lemma qbz (h:qg F u H):log (den u)≤ H:=
 (log_le_iff_le_exp (by exact_mod_cast jg u)).mpr (qau h).2
lemma qcw (u:ℂ):(bin u:ℝ)≤ log (den u):=Nat.floor_le (qkW u)
namespace jA
variable (r₀:jA F U H J K Y)
include r₀
set_option maxHeartbeats 1600000 in
lemma counted (hv:V⊆U) (hm:0 < m) (hy:log m≤ Y)
  (hr : ∀ u∈V,rest m u=l) (hb : ∀ u∈V,bin u=i) :
  (V.card:ℝ)≤ exp (2*K+((i:ℝ)+1)/128):=by
 rcases V.eq_empty_or_nonempty with rfl | ⟨v,hv'⟩
 ·simp; positivity
 have hl:=hr v hv'
 have hp:0 < l:=hl ▸ qgk m v
 have hd : ∀ u∈V,den u ∣ m*l:=fun u h=>(hr u h) ▸ qjg m u
 have he:log ((m*l:ℕ):ℝ)≤ Y+H:=by
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  refine add_le_add hy (le_trans ?_ (qbz (r₀.height v (hv hv'))))
  exact log_le_log (by positivity) (by exact_mod_cast hl ▸ qmT m v)
 obtain ⟨h,hh,ha,hj⟩:=r₀.last
 have ht:((V.image (late F J (m*l))).card:ℝ)≤ exp (((i:ℝ)+1)/128):=by
  refine qkG ?_ (mul_pos hm hp) he r₀.Hpos (by positivity) r₀.Jpos hh ha hj
  intro u hu
  refine ⟨r₀.height _ (hv hu),r₀.unit _ (hv hu),?_⟩
  rw [←hb _ hu]
  exact (Nat.lt_floor_add_one _).le
 have hm':(V.card:ℝ)≤ exp K*(exp (((i:ℝ)+1)/128)*exp K):=by
  refine qr.jt (f:=early F J) (fun u hu=>mem_image_of_mem _ (hv hu))
    r₀.first (by positivity) ?_
  intro B hB hf
  refine qr.jt (f:=late F J (m*l)) (fun u hu=>mem_image_of_mem _ (hB hu))
    ht (exp_pos _).le ?_
  intro A hA hg
  have hu:=Subset.trans hA (Subset.trans hB hv)
  apply le_trans _ r₀.orders
  apply qfM r₀.Hpos (fun u h=>⟨qI (r₀.unit u (hu h)),r₀.height u (hu h)⟩)
  intro u h₁ w h₂
  exact recorded (r₀.height _ (hu h₁)) (r₀.height _ (hu h₂))
    (r₀.unit _ (hu h₁)) (r₀.unit _ (hu h₂)) (mul_pos hm hp)
    (hd _ (hB (hA h₁))) (hd _ (hB (hA h₂))) (hf u (hA h₁) w (hA h₂)) (hg u h₁ w h₂)
 exact hm'.trans (by rw [←exp_add, ←exp_add]; exact le_of_eq (congrArg exp (by ring)))
end jA
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {V U:Finset ℂ} {g:qc} {H J Y K:ℝ} {m:ℕ} {F:qb}
variable {u:ℂ} {h:ℝ} {i l:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
open qq qa.qu qP
def fee (m:ℕ) (u:ℂ):=exp (-(bin u:ℝ)/64)*weight (rest m u)
lemma qeV (m:ℕ) (u:ℂ):0≤ fee m u:=
 mul_nonneg (exp_pos _).le (vb _)
namespace jA
variable (r₀:jA F U H J K Y)
include r₀
lemma qhY (hv:V⊆U) (hm:0 < m) (hy:log m≤ Y)
  (hr : ∀ u∈V,rest m u=l) (hb : ∀ u∈V,bin u=i) :
  ∑ u∈V,fee m u≤ exp (2*K+1)*weight l:=by
 calc
  _ = ∑ _∈V,exp (-(i:ℝ)/64)*weight l:=
    sum_congr rfl fun u hu=>by rw [fee,hr u hu,hb u hu]
  _=V.card*exp (-(i:ℝ)/64)*weight l:=by rw [sum_const,nsmul_eq_mul,mul_assoc]
  _≤_:=by
    apply mul_le_mul_of_nonneg_right _ (vb _)
    refine (mul_le_mul_of_nonneg_right (r₀.counted hv hm hy hr hb) (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
lemma qmV (hv:V⊆U) (hm:0 < m) (hy:log m≤ Y)
  (hr : ∀ u∈V,rest m u=l) :
  ∑ u∈V,fee m u≤(H+1)*exp (2*K+1)*weight l:=by
 have hg : ∀ u∈V,bin u∈range (⌊H⌋₊+1):=
  fun u hu=>mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    ((qcw u).trans (qbz (r₀.height _ (hv hu))))))
 rw [←sum_fiberwise_of_maps_to hg]
 refine (sum_le_sum (g:=fun _=>exp (2*K+1)*weight l) ?_).trans ?_
 ·intro i _
  exact r₀.qhY ((filter_subset _ V).trans hv) hm hy
    (fun u h=>hr u (mem_filter.mp h).1) (fun u h=>(mem_filter.mp h).2)
 rw [sum_const,card_range,nsmul_eq_mul, ←mul_assoc,Nat.cast_add,Nat.cast_one]
 have:=vb l
 gcongr
 exact Nat.floor_le r₀.Hpos
lemma qjJ (hm:0 < m) (hy:log m≤ Y) :
  ∑ u∈U,fee m u≤ exp (3*K+1):=by
 have hg : ∀ u∈U,rest m u∈U.image (rest m):=fun u h=>mem_image_of_mem _ h
 rw [←sum_fiberwise_of_maps_to hg]
 refine (sum_le_sum (g:=fun l=>(H+1)*exp (2*K+1)*weight l) ?_).trans ?_
 ·intro l _
  exact r₀.qmV (filter_subset _ U) hm hy fun u h=>(mem_filter.mp h).2
 rw [←mul_sum]
 have:=r₀.Hpos
 refine (mul_le_mul_of_nonneg_left (qoD _) (by positivity)).trans ?_
 rw [mul_right_comm]
 refine (mul_le_mul_of_nonneg_right r₀.series (exp_pos _).le).trans ?_
 rw [←exp_add]
 exact le_of_eq (congrArg exp (by ring))
end jA
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {V U:Finset ℂ} {x y t:ℂ} {H J Y K:ℝ} {m:ℕ} {F:qb}
variable {u v:ℂ} {d h:ℝ} {G:qb}
open NumberField qa.qe
open scoped nonZeroDivisors
open qq qa.qu qP
lemma jA.pay (r₀:jA F U H J K Y)
  (hm:0 < m) (hy:log m≤ Y) (hd:0≤ d)
  {A₀:Finset (ℂ × ℂ)} (ha : ∀ x∈A₀,x.1∈U)
  (h : ∀ u∈U, ∀ V:Finset ℂ,V.Nonempty→(∀ v∈V,(u,v)∈A₀) →
    (V.card:ℝ)≤ d*fee m u) :
  (A₀.card:ℝ)≤ d*exp (3*K+1):=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (r₀.qjJ hm hy) hd)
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
 ·rw [h0,card_empty,Nat.cast_zero]; exact mul_nonneg hd (qeV ..)
 apply h u hu _ hp
 intro v hv
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
 obtain ⟨hx,he⟩:=mem_filter.mp hx
 rwa [←he,Prod.mk.eta]
end qa.qd
end
end
section
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {H N X:ℝ} {m:ℕ} {F:qb}
variable {u:ℂ} {b d h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
open qq qa.qu qP
def jN (u:ℂ) (b:ℝ):=max b ((bin u:ℝ)/2)
lemma qob (hu:qg F u H) (hb:b≤ H):jN u b≤ H:=
 max_le hb (by linarith [qcw u,qbz hu,qbx hu])
lemma qgx (hb:10≤ b) (hs : ¬qg F u b) :
  ¬qg F u (jN u b):=by
 intro he
 by_cases h:(bin u:ℝ)/2≤ b
 ·rw [jN,max_eq_left h] at he
  exact hs he
 rw [jN,max_eq_right (le_of_not_ge h)] at he
 linarith [qcw u,qbz he]
lemma qgy (u:ℂ) (b:ℝ) :
  b/8+(bin u:ℝ)/16≤ jN u b/4:=by
 unfold jN
 linarith [le_max_left b ((bin u:ℝ)/2),le_max_right b ((bin u:ℝ)/2)]
lemma qlx (hz:0≤ X) (hp:0≤ N)
  (hx:X≤ exp (d-b/8-(bin u:ℝ)/16)*N)
  (hc:X*(rest m u:ℝ)^2≤ exp d*N) :
  X≤ exp (d-b/32)*N*fee m u:=by
 have hn:(0:ℝ) < rest m u:=by exact_mod_cast qgk ..
 have he:weight (rest m u)^4=(((rest m u:ℝ)^2)^3)⁻¹:=by
  rw [weight,←Real.rpow_mul_natCast hn.le,←pow_mul]
  norm_num
 apply le_of_pow_le_pow_left₀ (show (4:ℕ)≠0 by decide)
  (mul_nonneg (mul_nonneg (exp_pos _).le hp) (qeV ..))
 rw [fee,mul_pow,mul_pow,mul_pow,he,←mul_assoc]
 rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
 calc
  _=X*(X*(rest m u:ℝ)^2)^3:=by ring
  _≤(exp (d-b/8-(bin u:ℝ)/16)*N)*(exp d*N)^3:=by gcongr
  _=_:=by
    rw [mul_pow,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul]
    rw [mul_mul_mul_comm,mul_right_comm (exp _) (N^4), ←exp_add, ←exp_add]
    congr 1 <;> ring_nf
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P U A:Finset ℂ} {x y t z:ℂ} {H J Y K:ℝ} {k:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a b d h Z:ℝ} {i:ℕ} {G:qb}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
structure Setup (P U:Finset ℂ) (F:qb) (ι:Type) [Fintype ι] [DecidableEq ι]
  (H K a Z b:ℝ) where
 chart:Chart P ι
 pivot:qq.Model F chart.β chart.M a Z
 o:ι
 long:o ∉ short chart.M Z
 k:ℕ
 small:ql.Small P k
 doubling:(k:ℝ)≤ K
 rank:(Fintype.card ι:ℝ)≤ K
 offsets:(chart.A.card:ℝ)≤ exp K
 size:(chart.U.card:ℝ)≤ exp K*P.card
 G:qb
 J:ℝ
 Y:ℝ
 roster:jA G U H J K Y
 height : ∀ u∈U,qg F u H
 level:10≤ b
 cut:b≤ H
 wide:H≤ Z
 enough:21≤ a
 enough':H+9≤ a
 solving:H+(qY F H+(qY F H+5))+1≤ a
 factor:F.degree*qW (Fintype.card ι) a Z≤ Y
 price:vW F (Fintype.card ι) a Z≤ Y
namespace Setup
variable (q:Setup P U F ι H K a Z b)
def line:=Ray F q.chart.β q.chart.M a Z q.o
def label (x:ℂ):=(q.chart.label x,q.pivot.tag (q.chart.coeff x))
def accepts (d:ℂ × (ι→ F.K)):=
 q.line ∧ ∃ h:qK F q.chart.β q.chart.M (qY F H) d.1,
  h.shift.center q.pivot+d.2=0
def paired (x y:ℂ):=q.accepts (q.label x - q.label y)
def fails (z v:ℂ):=
 ∃ x∈rect q.chart.M 4,v=z+form q.chart.β x ∧ ¬q.accepts (z,q.pivot.tag x)
structure jo (z t u v:ℂ):Prop where
 rot:u∈U
 high : ¬qg F u b
 source:v∈P-P
 target:u*v∈P-P
 excluded:q.fails z v
 partner:Rep q.chart.β q.chart.M t (u*v)
lemma jo.rep {q:Setup P U F ι H K a Z b} (h:q.jo z t u v) :
  Rep q.chart.β q.chart.M z v:=by
 obtain ⟨x,hx,he,_⟩:=h.excluded
 exact ⟨x,jl.mp hx,he⟩
include q
lemma K_one:1≤ K:=by
 exact le_trans (by exact_mod_cast q.small.pos:(1:ℝ)≤ q.k) q.doubling
lemma qal:0≤ H:=q.roster.Hpos
lemma qbi:0≤ Z:=q.qal.trans q.wide
lemma qct:0≤ a:=(by norm_num:(0:ℝ)≤21).trans q.enough
lemma qnq:qY F H+5≤ a:=by
 have:=q.qal
 have hs:0≤ qY F H:=by unfold qY qbv; positivity
 linarith [q.solving]
lemma qgH {i:ι} (hi:i ∉ short q.chart.M Z):exp H≤ q.chart.M i:=
 (exp_le_exp.mpr q.wide).trans (le_of_not_gt (mt qbC.mpr hi))
lemma qgz (h:u∈U):exp (jN u b/4)≤ q.chart.M q.o:=by
 refine (exp_le_exp.mpr ?_).trans (q.qgH q.long)
 linarith [qob (q.height _ h) q.cut,q.qal]
end Setup
end qq
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P V U A B:Finset ℂ} {g:qc} {x y t z:ℂ} {s:qf} {H K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a b e h Z:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
namespace Setup
variable (q:Setup P U F ι H K a Z b) {A₀:Finset (ℂ × ℂ)} {v₀:ι→ F.K}
lemma fixed (hu:u∈U) (hh : ¬qg F u b)
  (hv : ∀ v∈V,q.jo z t u v) :
  (V.card:ℝ)≤ exp (53*K-b/8-(bin u:ℝ)/16)*P.card:=by
 have he:=qeJ q.small (qew q.chart q.o)
  (V:=V) (v:=0) (fun v h=>(hv v h).source)
  (fun v h=>by rw [add_zero]; exact (hv v h).target)
  (q.height _ hu).mem (qI (q.roster.unit _ hu))
  (q.level.trans (le_max_left ..)) (q.qgz hu) (qgx q.level hh)
 refine he.trans ?_
 gcongr exp ?_*_
 have hs:=qgy u b
 unfold jN at hs
 linarith [q.doubling]
lemma qlI (hr : ¬q.line) (hu:u∈U) (hv : ∀ v∈V,q.jo z t u v) :
  (V.card:ℝ)*(rest q.pivot.jX u:ℝ)^2≤ exp (53*K)*P.card:=by
 have hh:=q.height u hu
 have hw : ∀ i ∉ short q.chart.M Z,den u≤ q.chart.M i:=by
  intro i hi
  exact_mod_cast (qau hh).2.trans (q.qgH hi)
 have he:=q.pivot.packing q.long (q.chart.proper.nonzero q.o) hr hh q.enough'
  (jg u) (qbr hh) hw (fun n=>q.pivot.qjh hh)
  (fun v h=>⟨(hv v h).rep,(hv v h).partner⟩ : ∀ v∈V,
    Rep q.chart.β q.chart.M z v∧Rep q.chart.β q.chart.M t (u*v))
 have hs:=qgf q.chart.proper (by decide:0 < 5)
 have he':(V.card:ℝ)*(rest q.pivot.jX u:ℝ)^2≤(rect q.chart.M 5).card:=
  by exact_mod_cast he
 refine he'.trans (hs.trans ((mul_le_mul_of_nonneg_left q.size (exp_pos _).le).trans ?_))
 rw [←mul_assoc,←exp_add]
 gcongr
 norm_num; linarith [q.rank,q.K_one]
lemma qle (hr : ¬q.line)
  (ha : ∀ x∈A₀,q.jo z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 have hm:=q.pivot.qhS
 have hy:=(log_le_iff_le_exp (by exact_mod_cast hm)).mpr
  ((q.pivot.qhQ q.qct q.qbi).trans (exp_le_exp.mpr q.factor))
 refine (q.roster.pay hm hy (by positivity:0≤ exp (53*K-b/32)*P.card)
  (fun x h=>(ha x h).rot) ?_).trans ?_
 ·intro u hu V hn hv
  obtain ⟨v,hv'⟩:=hn
  exact qlx (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (q.fixed hu (ha _ (hv _ hv')).high (fun v h=>ha _ (hv _ h)))
    (q.qlI hr hu (fun v h=>ha _ (hv _ h)))
 rw [mul_right_comm,←exp_add]
 gcongr
 linarith [q.K_one]
set_option maxHeartbeats 1600000 in
lemma qmJ
  (s₀:Shift F q.chart.β q.chart.M (qY F H) z)
  (t₀:Shift F q.chart.β q.chart.M (qY F H) t)
  (hn:v₀≠0)
  (ha : ∀ x∈A₀,q.jo z t x.1 x.2∧s₀.Has q.pivot v₀ x.2) :
  (A₀.card:ℝ)≤ exp (160*K-b/32)*q.pivot.pieces.card:=by
 rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
 ·simp; positivity
 obtain ⟨m,hm,hM,hc⟩:=s₀.qiD t₀ q.pivot q.qct q.qbi
  (by linarith [q.solving,q.qal]) hn (ha x hx).2
 have hy:=(log_le_iff_le_exp (by exact_mod_cast hm)).mpr
  (hM.trans (exp_le_exp.mpr q.price))
 refine (q.roster.pay hm hy (by positivity:0≤ exp (150*K-b/32)*q.pivot.pieces.card)
  (fun x h=>(ha x h).1.rot) ?_).trans ?_
 ·intro u hu V hv hg
  obtain ⟨v,hv⟩:=hv
  obtain ⟨he,hf⟩:=ha (u,v) (hg v hv)
  have hl:=q.height u hu
  have h₁:=hc u _ (s₀.partners t₀ q.pivot hl q.solving hf he.partner)
  have h₂:=qmU (qeF hl h₁)
  rw [fee,h₂,weight,Nat.cast_one,Real.one_rpow,mul_one,mul_right_comm,←exp_add]
  have hh:=s₀.overlap q.pivot q.long q.chart.proper q.enough
    (by linarith [q.solving]) hl (qI (q.roster.unit _ hu))
    (q.level.trans (le_max_left ..)) (q.qgz hu) (qgx q.level he.high)
    (fun v h=>⟨(ha (u,v) (hg v h)).2,(ha (u,v) (hg v h)).1.partner⟩) t₀
  refine hh.trans ?_
  gcongr exp ?_*_
  have hs:=qgy u b
  unfold jN at hs
  linarith [q.rank,q.K_one,q.level,Nat.cast_nonneg (α:=ℝ) (bin u)]
 rw [mul_right_comm,←exp_add]
 gcongr
 linarith [q.K_one]
set_option maxHeartbeats 1600000 in
lemma qmK (hl:q.line)
  (ht:Twin F q.chart.β q.chart.M H z t)
  (ha : ∀ x∈A₀,q.jo z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 obtain ⟨hz,ht⟩:=ht.solve
 let s₀:=hz.shift
 let t₀:=ht.shift
 choose! f hf hv he using fun x h=>(ha x h).excluded
 have h1 : ∀ x∈A₀,q.pivot.tag (f x)∈q.pivot.tags:=
  fun x h=>q.pivot.qdz (hf x h)
 refine (qr.jt (f:=fun x=>q.pivot.tag (f x)) h1 le_rfl
  (by positivity:0≤ exp (160*K-b/32)*q.pivot.pieces.card) ?_).trans ?_
 ·intro A hA hh
  rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  ·simp; positivity
  have hn:s₀.point q.pivot (f x)≠0:=
    fun e=>he x (hA hx) ⟨hl,hz,e⟩
  apply q.qmJ s₀ t₀ hn
  intro y hy
  exact ⟨ha y (hA hy),f y,jl.mp (hf y (hA hy)),hv y (hA hy),
    congrArg (s₀.center q.pivot + ·) (hh y hy x hx)⟩
 rw [mul_left_comm]
 have h2:=(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card q.pivot.qfV))
  (Nat.cast_nonneg (α:=ℝ) q.pivot.tags.card)).trans (q.pivot.qfT q.enough q.chart.proper)
 refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left q.size
  (exp_pos _).le)) (exp_pos _).le).trans ?_
 rw [←mul_assoc,←mul_assoc,←exp_add,←exp_add]
 gcongr
 linarith [q.rank,q.K_one]
lemma qny (ht : ¬Twin F q.chart.β q.chart.M H z t)
  (ha : ∀ x∈A₀,q.jo z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 rcases A₀.eq_empty_or_nonempty with rfl|⟨x,hx⟩
 ·simp; positivity
 have hw : ∀ y∈A₀,qao F q.chart.β q.chart.M H z t y.1:=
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
lemma rejected (ha : ∀ x∈A₀,q.jo z t x.1 x.2) :
  (A₀.card:ℝ)≤ exp (200*K-b/32)*P.card:=by
 by_cases hl:q.line
 ·by_cases ht:Twin F q.chart.β q.chart.M H z t
  ·exact q.qmK hl ht ha
  exact q.qny ht ha
 exact q.qle hl ha
def change (s:qf):=q.chart.label s.2-q.chart.label s.1
def diff (s:qf):=q.chart.coeff s.2-q.chart.coeff s.1
lemma qfI (h:s∈P ×ˢ P):q.change s∈q.chart.A-q.chart.A:=
 mem_sub.mpr ⟨_,q.chart.mem _ (mem_product.mp h).2,_,q.chart.mem _ (mem_product.mp h).1,rfl⟩
lemma qfH:((q.chart.A-q.chart.A).card:ℝ)≤ exp (2*K):=by
 rw [two_mul,exp_add]
 have hh:((q.chart.A-q.chart.A).card:ℝ)≤(q.chart.A.card:ℝ)*q.chart.A.card:=
  by exact_mod_cast card_sub_le
 exact hh.trans (mul_self_le_mul_self (Nat.cast_nonneg _) q.offsets)
lemma qcI (h:s∈P ×ˢ P):q.diff s∈rect q.chart.M 4:=by
 apply jl.mpr
 intro i
 rw [diff,Pi.sub_apply,Int.cast_sub]
 refine (abs_sub _ _).trans ?_
 linarith [q.chart.bound _ (mem_product.mp h).1 i,q.chart.bound _ (mem_product.mp h).2 i]
lemma qcA (h:s∈P ×ˢ P) :
  vec s=q.change s+form q.chart.β (q.diff s):=by
 rw [change,diff,vM,vec]
 linear_combination q.chart.value _ (mem_product.mp h).2 - q.chart.value _ (mem_product.mp h).1
lemma labels (s:qf) :
  q.label s.2 - q.label s.1=(q.change s,q.pivot.tag (q.diff s)):=by
 rw [diff,Pivot.qdy]
 rfl
lemma qlZ (h:s∈P ×ˢ P) (hp:q.paired s.2 s.1):q.pivot.Good (vec s):=by
 rw [paired,q.labels] at hp
 obtain ⟨hl,he,he'⟩:=hp
 rw [q.qcA h]
 exact he.shift.good q.pivot q.qnq (jl.mp (q.qcI h)) he'
lemma qlF (h:s∈P ×ˢ P) (hp : ¬q.paired s.2 s.1) :
  q.fails (q.change s) (vec s):=by
 rw [paired,q.labels] at hp
 exact ⟨_,q.qcI h,q.qcA h,hp⟩
def counted (u v:ℂ):=∃ z∈q.chart.A-q.chart.A, ∃ t∈q.chart.A-q.chart.A,q.jo z t u v
lemma qjD (h : ∀ x∈A₀,q.counted x.1 x.2) :
  (A₀.card:ℝ)≤ exp (204*K-b/32)*P.card:=by
 choose! f hf g hg he using show ∀ x∈A₀,
  ∃ z∈q.chart.A-q.chart.A, ∃ t∈q.chart.A-q.chart.A,q.jo z t x.1 x.2 from h
 refine (qr.jt hf q.qfH
  (by positivity:0≤ exp (2*K)*(exp (200*K-b/32)*P.card)) ?_).trans ?_
 ·intro B hB hh
  refine qr.jt (f:=g) (fun x hx=>hg x (hB hx)) q.qfH (by positivity) ?_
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
  (hu:u∈U) (hh : ¬qg F u b) (he:u*vec s=vec s')
  (hp : ¬q.paired s.2 s.1):q.counted u (vec s):=by
 refine ⟨_,q.qfI hs,_,q.qfI ht,hu,hh,?_,?_,q.qlF hs hp,?_⟩
 ·exact mem_sub.mpr ⟨_,(mem_product.mp hs).2,_,(mem_product.mp hs).1,rfl⟩
 ·rw [he]
  exact mem_sub.mpr ⟨_,(mem_product.mp ht).2,_,(mem_product.mp ht).1,rfl⟩
 rw [he]
 exact ⟨_,jl.mp (q.qcI ht),q.qcA ht⟩
end Setup
end qq
end qa.qd
end
end
section
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P A B:Finset ℂ} {D E:Finset qf} {x y t:ℂ} {s:qf} {C X:ℝ}
variable {h:ℝ} {i:ℕ}
namespace jp
variable {ω ε:ℝ} {α:Type} [DecidableEq α] {f:ℂ→α} {R₀:α→ℂ→ Prop} {I₀:Finset α}
def hits (D E:Finset qf):ℝ:=(D ∩ E).card
def Upper (P:Finset ℂ) (D:Finset qf) (ω C ε:ℝ):=
 ∀ A⊆P, ∀ B⊆P,
  hits D (A ×ˢ B)≤ω*(C*A.card*B.card+ε*P.card*(A.card+B.card))
lemma qkh (h:D⊆E):hits D E=D.card:=by rw [hits,inter_eq_left.mpr h]
def block (A:Finset ℂ) (f:ℂ→α) (i:α):=A.filter fun x=>f x=i
def target (B:Finset ℂ) (R₀:α→ℂ→ Prop) (i:α):=B.filter (R₀ i)
def graph (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop):=
 (A ×ˢ B).filter fun s=>R₀ (f s.1) s.2
lemma vt:s∈graph A B f R₀ ↔ (s.1∈A∧s.2∈B)∧R₀ (f s.1) s.2:=
 mem_filter.trans (and_congr_left' mem_product)
lemma qia (A:Finset ℂ) (f:ℂ→α) (i:α):block A f i⊆A:=filter_subset ..
lemma qoa (B:Finset ℂ) (R₀:α→ℂ→ Prop) (i:α):target B R₀ i⊆B:=filter_subset ..
lemma qfd (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) (i:α) :
  (graph A B f R₀).filter (fun s=>f s.1=i)=block A f i ×ˢ target B R₀ i:=by
 ext s
 simp only [mem_filter,vt,mem_product,block,target]
 grind
lemma qnR (h : ∀ x∈A,f x∈I₀) :
  ∑ i∈I₀,((block A f i).card:ℝ)=A.card:=by
 unfold block
 exact_mod_cast (card_eq_sum_card_fiberwise (f:=f) (t:=I₀)
  (show Set.MapsTo f ↑A ↑I₀ from fun _ hx=>h _ hx)).symm
lemma qka (h : ∀ x∈A,f x∈I₀) (B:Finset ℂ) (R₀:α→ℂ→ Prop) :
  ((graph A B f R₀).card:ℝ) =
    ∑ i∈I₀,((block A f i).card:ℝ)*(target B R₀ i).card:=by
 have he:Set.MapsTo (fun s:qf=>f s.1) ↑(graph A B f R₀) ↑I₀:=
  fun _ hs=>h _ (vt.mp hs).1.1
 rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
 exact sum_congr rfl fun i _=>by rw [qfd,card_product,Nat.cast_mul]
lemma qjY (h : ∀ x∈A,f x∈I₀) (D:Finset qf) (B:Finset ℂ)
  (R₀:α→ℂ→ Prop) :
  hits D (graph A B f R₀) =
    ∑ i∈I₀,hits D (block A f i ×ˢ target B R₀ i):=by
 have he:Set.MapsTo (fun s:qf=>f s.1) ↑(D ∩ graph A B f R₀) ↑I₀:=
  fun _ hs=>h _ (vt.mp (mem_inter.mp hs).2).1.1
 rw [hits,card_eq_sum_card_fiberwise he,Nat.cast_sum]
 refine sum_congr rfl fun i _ => ?_
 rw [hits,←qfd]
 congr 2
 ext s; simp; tauto
end jp
namespace jp
variable {ω ε:ℝ} {α:Type} [DecidableEq α] {f:ℂ→α} {R₀:α→ℂ→ Prop} {I₀:Finset α}
def rows (B:Finset ℂ) (I₀:Finset α) (R₀:α→ℂ→ Prop):=
 ∑ i∈I₀,((target B R₀ i).card:ℝ)
lemma qgl (h : ∀ y∈B,((I₀.filter (fun i=>R₀ i y)).card:ℝ)≤ X) :
  rows B I₀ R₀≤ X*B.card:=by
 have he:rows B I₀ R₀ = ∑ y∈B,((I₀.filter (fun i=>R₀ i y)).card:ℝ):=by
  simp only [rows,target,←sum_boole]
  rw [sum_comm]
 rw [he]
 refine (sum_le_sum h).trans ?_
 rw [sum_const,nsmul_eq_mul,mul_comm]
lemma qnd (B:Finset ℂ) (I₀:Finset α) (R₀:α→ℂ→ Prop) :
  rows B I₀ R₀≤ I₀.card*(B.card:ℝ):=
 qgl fun _ _=>Nat.cast_le.mpr (card_filter_le ..)
lemma Upper.qfe (hu:Upper P D ω C ε)
  (ha:A⊆P) (hb:B⊆P) (h : ∀ x∈A,f x∈I₀) (R₀:α→ℂ→ Prop) :
  hits D (graph A B f R₀)≤ω*(C*(graph A B f R₀).card +
    ε*P.card*(A.card+rows B I₀ R₀)):=by
 rw [qjY h]
 refine (sum_le_sum (fun i _=>hu _ ((qia A f i).trans ha)
  _ ((qoa B R₀ i).trans hb))).trans ?_
 simp only [←mul_sum,sum_add_distrib,mul_assoc C]
 rw [qnR h,qka h]
 exact le_rfl
def vq (R₀:α→ℂ→ Prop) (i:α) (y:ℂ):=¬R₀ i y
lemma qjZ (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  graph A B f (vq R₀)=(A ×ˢ B) \ graph A B f R₀:=by
 ext s
 simp only [Finset.mem_sdiff,mem_product,vt,vq]; tauto
lemma qki (D:Finset qf) (A B:Finset ℂ) (f:ℂ→α) (R₀:α→ℂ→ Prop) :
  hits D (A ×ˢ B)=hits D (graph A B f R₀)+hits D (graph A B f (vq R₀)):=by
 have hh:D ∩ graph A B f R₀⊆D ∩ (A ×ˢ B):=
  inter_subset_inter (Subset.refl _) (filter_subset ..)
 have he:D ∩ graph A B f (vq R₀)=(D ∩ (A ×ˢ B)) \ (D ∩ graph A B f R₀):=by
  ext s; rw [qjZ]; simp only [Finset.mem_sdiff,mem_inter]; tauto
 unfold hits
 rw [he, ←Nat.cast_add,Nat.add_comm,card_sdiff_add_card_eq_card hh]
lemma Upper.subgraph (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε)
  (ha:A⊆P) (hr:rows P (P.image f) R₀≤ X*P.card) :
  hits D (graph A P f R₀)≤ω*(C*(graph A P f R₀).card+ε*(1+X)*(P.card:ℝ)^2):=by
 refine (hu.qfe ha (Subset.refl P) (fun x hx=>mem_image_of_mem f (ha hx)) R₀).trans ?_
 have he:=add_le_add (Nat.cast_le.mpr (card_le_card ha):(A.card:ℝ)≤ P.card) hr
 apply mul_le_mul_of_nonneg_left _ hω
 apply add_le_add le_rfl
 exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))
lemma Upper.fine (hu:Upper P D ω C ε)
  (hω:0≤ω) (hε:0≤ε) (ha:A⊆P) (R₀:α→ℂ→ Prop)
  (hf:((P.image f).card:ℝ)≤ X) :
  hits D (graph A A f R₀)≤ω*(C*(graph A A f R₀).card +
    ε*(1+X)*P.card*A.card):=by
 refine (hu.qfe ha ha (fun x hx=>mem_image_of_mem f (ha hx)) R₀).trans ?_
 apply mul_le_mul_of_nonneg_left _ hω
 apply add_le_add le_rfl
 have he:=(qnd A (P.image f) R₀).trans
  (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))
 refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)).trans ?_
 exact le_of_eq (by ring)
end jp
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P Q U A:Finset ℂ} {D E:Finset qf} {x y t z:ℂ} {s:qf} {C H X K:ℝ} {k:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u v w:ℂ} {a b h ρ Z T:ℝ} {i j:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
namespace Setup
variable (q:Setup P U F ι H K a Z b)
open jp
variable {ω ε:ℝ}
def connect (i:ℂ × (ι→ F.K)) (y:ℂ):=q.accepts (q.label y-i)
def links:=graph P P q.label q.connect
def holes:=graph P P q.label (vq q.connect)
def missing (A:Finset ℂ):=graph A A q.label (vq q.connect)
lemma qbB:s∈q.links ↔ (s.1∈P∧s.2∈P)∧q.paired s.2 s.1:=vt
lemma qcZ:s∈q.missing A ↔ (s.1∈A∧s.2∈A) ∧ ¬q.paired s.2 s.1:=vt
lemma qlt:s∈q.holes ↔ (s.1∈P∧s.2∈P) ∧ ¬q.paired s.2 s.1:=vt
lemma qkf (h:D⊆P ×ˢ P):hits D q.links+hits D q.holes=D.card:=
 (qki D P P q.label q.connect).symm.trans (qkh h)
lemma qhH {i j:ℂ × (ι→ F.K)} (hi:q.accepts i) (hj:q.accepts j)
  (he:i.1=j.1):i=j:=by
 rcases i with ⟨u,v⟩; rcases j with ⟨w,x⟩
 change u=w at he; subst w
 obtain ⟨_,hi,he⟩:=hi
 obtain ⟨_,hj,he'⟩:=hj
 have hh:v=x:=add_left_cancel (he.trans he'.symm)
 exact Prod.ext rfl hh
lemma qnc:rows P (P.image q.label) q.connect≤ exp K*P.card:=by
 refine qgl fun y _=>le_trans (Nat.cast_le.mpr ?_) q.offsets
 refine card_le_card_of_injOn Prod.fst ?_ ?_
 ·intro i hi
  obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_filter.mp hi).1
  exact q.chart.mem _ hx
 intro i hi j hj he
 have h:q.label y-i=q.label y-j:=q.qhH
  (mem_filter.mp hi).2 (mem_filter.mp hj).2 (by simp [he])
 exact sub_right_inj.mp h
lemma qiW (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) :
  hits D q.links≤ω*(C*q.links.card+ε*(1+exp K)*(P.card:ℝ)^2):=
 hu.subgraph hω hε (Subset.refl _) q.qnc
def jC (K Z:ℝ):=K+K*(Z+7)
def codes (ι:Type) [Fintype ι] [DecidableEq ι] (Z:ℝ):=
 Fintype.piFinset (fun _:ι=>interval ⌈2*exp Z⌉₊)
lemma qnu (hx:x∈P) :
  q.pivot.tag (q.chart.coeff x)∈(codes ι Z).image q.pivot.tag:=by
 let y:=mask ℤ (short q.chart.M Z) (q.chart.coeff x)
 have he:ints F y=mask F.K (short q.chart.M Z) (ints F (q.chart.coeff x)):=by
  ext i
  by_cases hi:i∈short q.chart.M Z <;> simp [y,mask,ints,hi]
 refine mem_image.mpr ⟨y,?_,by rw [Pivot.tag,he,Pivot.qdi]; rfl⟩
 apply Fintype.mem_piFinset.mpr
 intro i
 apply qbZ
 by_cases hi:i∈short q.chart.M Z
 ·simpa [y,mask,hi] using (q.chart.bound _ hx i).trans
    (mul_le_mul_of_nonneg_left (qbC.mp hi).le (by norm_num:(0:ℝ)≤2))
 simp [y,mask,hi]; positivity
lemma qkB:((P.image q.label).card:ℝ)≤ exp (jC K Z):=by
 have h:P.image q.label⊆q.chart.A ×ˢ (codes ι Z).image q.pivot.tag:=by
  intro i hi
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
  exact mem_product.mpr ⟨q.chart.mem _ hx,q.qnu hx⟩
 refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
 rw [card_product,Nat.cast_mul,jC,exp_add]
 apply mul_le_mul q.offsets _ (Nat.cast_nonneg _) (exp_pos _).le
 apply (Nat.cast_le.mpr card_image_le).trans
 rw [codes,Fintype.card_piFinset,prod_const,card_univ,qbY,Nat.cast_pow]
 push_cast
 have hz:=q.qbi
 have hi:2*(⌈2*exp Z⌉₊:ℝ)+1≤ exp (Z+7):=by
  rw [exp_add]
  have he:=Nat.ceil_lt_add_one (by positivity:0≤2*exp Z)
  nlinarith [one_le_exp hz,add_one_le_exp 7]
 refine (pow_le_pow_left₀ (by positivity) hi _).trans ?_
 rw [←exp_nat_mul]
 gcongr
 exact q.rank
lemma qiX (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (ha:A⊆P) :
  hits D (q.missing A)≤ω*(C*(q.missing A).card +
    ε*(1+exp (jC K Z))*P.card*A.card):=
 hu.fine hω hε ha (vq q.connect) q.qkB
lemma qlg (hρ:0 < ρ) (hl:ρ*(P.card:ℝ)^2≤ q.links.card) :
  q.line ∧ ∃ Q⊆P,ρ*P.card≤ Q.card ∧ ∃ t, ∀ z∈Q,q.pivot.Good (z-t):=by
 have hn:(0:ℝ) < P.card:=by exact_mod_cast q.small.nonempty.card_pos
 have he : ∀ s∈q.links,s.1∈P:=fun _ hs=>(q.qbB.mp hs).1.1
 obtain ⟨E,hE,hc,hf⟩:=qr.qhm (f:=Prod.fst) he hn le_rfl
  (mul_pos hρ hn).le (by rw [mul_assoc, ←sq]; exact hl)
 have h0:(0:ℝ) < E.card:=lt_of_lt_of_le (mul_pos hρ hn) hc
 obtain ⟨s,hs⟩:=card_pos.mp (by exact_mod_cast h0:0 < E.card)
 have hi:Set.InjOn Prod.snd (E:Set qf):=
  fun _ h _ h' h''=>Prod.ext (hf _ h _ h') h''
 refine ⟨(q.qbB.mp (hE hs)).2.1,E.image Prod.snd,?_,?_,s.1,?_⟩
 ·intro y hy
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
  exact (q.qbB.mp (hE hx)).1.2
 ·rwa [card_image_of_injOn hi]
 intro y hy
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
 obtain ⟨hm,hp⟩:=q.qbB.mp (hE hx)
 rw [hf s hs x hx]
 exact q.qlZ (mem_product.mpr hm) hp
lemma box (hρ:0 < ρ) (hl:ρ*(P.card:ℝ)^2≤ q.links.card)
  (hs:jB P U F H X) (hx:0≤ X)
  (ht:(Fintype.card ι:ℝ)*F.degree+1≤ exp (qF (Fintype.card ι) a Z))
  (hd:qG F (F.degree*H)≤ T) (hT:a≤ T)
  (hq:exp (rayPrice F (Fintype.card ι) q.k H X a Z)≤ρ*exp T) :
  ∃ Q⊆P,ρ*P.card≤ Q.card∧Nonempty (qaj Q F T):=by
 obtain ⟨hr,Q,hQ,hc,t,hw⟩:=q.qlg hρ hl
 refine ⟨Q,hQ,hc,qmy q.chart q.pivot hr q.long hs q.small q.qal hx q.qct
  q.qbi ht hd hT ?_ hw⟩
 exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans
  (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc (exp_pos _).le)
end Setup
end qq
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P U:Finset ℂ} {D:Finset qf} {S:Finset qj} {g:qc} {x y t z:ℂ} {s:qf} {c:qj} {N:ℝ} {k:ℕ}
variable {u v w:ℂ} {a d h T:ℝ}
open jp
variable {Γ:Finset qc} {V₀:qc→ Finset qf}
abbrev qcr:=(_:qc) × qf
def feature (x:qcr):=(x.1.u,vec x.2)
def matched (x:qcr):=(x.2.1,x.1.act x.2.1)
lemma identify (x y:qcr) (he:feature x=feature y) (hm:matched x=matched y) :
  x=y:=by
 rcases x with ⟨⟨u,v⟩,x,y₁⟩
 rcases y with ⟨⟨w,t⟩,z,a⟩
 simp only [feature,matched,act,vec,Prod.mk.injEq] at he hm
 obtain ⟨rfl,he⟩:=he
 obtain ⟨rfl,hm⟩:=hm
 rw [add_right_inj] at hm
 rw [sub_left_inj] at he
 subst a; subst t; rfl
lemma qjr (hs : ∀ g∈Γ, ∀ s∈V₀ g,s.1∈domain P g)
  (hh:(((Γ.sigma V₀).image feature).card:ℝ)≤ N) :
  ∑ g∈Γ,((V₀ g).card:ℝ)≤ N*(P.card:ℝ)^2:=by
 let T:=Γ.sigma V₀
 have he:T.card≤((T.image feature) ×ˢ (P ×ˢ P)).card:=by
  refine card_le_card_of_injOn (fun x=>(feature x,matched x)) ?_ ?_
  · intro x hx
    obtain ⟨hg,hs'⟩:=mem_sigma.mp hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_product.mpr
      (qU.mp (hs x.1 hg x.2 hs'))⟩
  intro x _ y _ h
  exact identify x y (Prod.mk.inj h).1 (Prod.mk.inj h).2
 rw [card_product,card_product,←sq] at he
 rw [←Nat.cast_sum, ←card_sigma]
 exact (Nat.cast_le.mpr he).trans (by
  rw [Nat.cast_mul,Nat.cast_pow]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))
lemma qcV (P:Finset ℂ) (hh : ∀ g∈Γ,g.u∈U) :
  ∑ g∈Γ,mass P g≤(U.card:ℝ)*(P.card:ℝ)^2:=by
 have he : ∑ g∈Γ,qc.k P g≤ U.card*P.card^2:=by
  rw [←sum_fiberwise_of_maps_to (g:=qc.u) hh]
  refine (sum_le_sum (g:=fun _=>P.card^2) ?_).trans ?_
  · intro u _
    exact qjN _ _ u fun g h=>(mem_filter.mp h).2
  rw [sum_const,smul_eq_mul]
 unfold mass
 exact_mod_cast he
lemma qlp (P:Finset ℂ) (g:qc):0≤ mass P g:=Nat.cast_nonneg _
lemma qav (P:Finset ℂ) (g:qc):domain P g⊆P:=filter_subset ..
lemma qap (h:c∈qc.all P):c.1.1∈domain P (ofPair c) ∧
  (ofPair c).act c.1.1=c.2.1:=by
 obtain ⟨he,hh⟩:=ju.mp (qcT h)
 obtain ⟨hl,hr⟩:=mem_product.mp he
 exact ⟨qU.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
lemma qaq (h:c∈qc.all P):c.1.2∈domain P (ofPair c) ∧
  (ofPair c).act c.1.2=c.2.2:=by
 obtain ⟨he,hh⟩:=ju.mp (qdn h)
 obtain ⟨hl,hr⟩:=mem_product.mp he
 exact ⟨qU.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
lemma qfC (h:c∈qc.all P):2≤ mass P (ofPair c):=by
 have hn:=(mem_offDiag.mp (qz.mp h).1).2.2
 have hh : {c.1.1,c.1.2} ⊆ domain P (ofPair c):=
  insert_subset (qap h).1 (singleton_subset_iff.mpr (qaq h).1)
 have he:=card_le_card hh
 rw [card_pair hn] at he
 unfold mass qc.k
 exact_mod_cast he
lemma qnf {d:qj} (h:c∈qc.all P) (h':d∈qc.all P)
  (he:ofPair c=ofPair d) (hs:c.1=d.1):c=d:=by
 refine Prod.ext hs (Prod.ext ?_ ?_)
 ·rw [←(qap h).2,he,hs,(qap h').2]
 ·rw [←(qaq h).2,he,hs,(qaq h').2]
lemma qeA (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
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
 exact qnf (hs hc) (hs hd) (hec.trans hed.symm) he'
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P U:Finset ℂ} {D:Finset qf} {S:Finset qj} {g:qc} {x:ℂ} {s:qf} {c:qj} {C H K:ℝ} {k:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {u:ℂ} {a b h Z:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qq
namespace Setup
variable (q:Setup P U F ι H K a Z b)
open jp
variable {ω ε:ℝ}
lemma qiU {Γ:Finset qc}
  (hg : ∀ g∈Γ,g.u∈U ∧ ¬qg F g.u b) :
  ∑ g∈Γ,((q.missing (domain P g)).card:ℝ)≤ exp (204*K-b/32)*(P.card:ℝ)^3:=by
 let V₀:=fun g=>q.missing (domain P g)
 have hs : ∀ g∈Γ, ∀ s∈V₀ g,s.1∈domain P g:=
  fun _ _ _ h=>(q.qcZ.mp h).1.1
 have he : ∀ x∈(Γ.sigma V₀).image feature,q.counted x.1 x.2:=by
  intro x hx
  obtain ⟨⟨g,s⟩,hy,rfl⟩:=mem_image.mp hx
  obtain ⟨hg',h⟩:=mem_sigma.mp hy
  obtain ⟨⟨hp,ht⟩,hn⟩:=q.qcZ.mp h
  obtain ⟨hp,hp'⟩:=qU.mp hp
  obtain ⟨ht,ht'⟩:=qU.mp ht
  have ha:(g.act s.1,g.act s.2)∈P ×ˢ P:=mem_product.mpr ⟨hp',ht'⟩
  exact q.register (s:=s) (mem_product.mpr ⟨hp,ht⟩) ha (hg g hg').1 (hg g hg').2
    (by simp [feature,vec,act,mul_sub]) hn
 refine (qjr hs (q.qjD he)).trans ?_
 exact le_of_eq (by ring)
lemma qlv (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hh : ∀ c∈S,(ofPair c).u∈U ∧ ¬qg F (ofPair c).u b ∧ ¬q.paired c.1.2 c.1.1) :
  (S.card:ℝ)≤ω*(C*exp (204*K-b/32)+ε*(1+exp (jC K Z))*U.card)*(P.card:ℝ)^3:=by
 let Γ:=S.image ofPair
 have hg : ∀ g∈Γ,g.u∈U ∧ ¬qg F g.u b:=by
  intro g h
  obtain ⟨c,hc,rfl⟩:=mem_image.mp h
  exact ⟨(hh _ hc).1,(hh _ hc).2.1⟩
 have h1:=q.qiU hg
 have h2:=qcV P (Γ:=Γ) (U:=U) fun g h=>(hg g h).1
 have he:=qeA (V₀:=fun g=>q.missing (domain P g)) hs hd fun c h =>
  q.qcZ.mpr ⟨⟨(qap (hs h)).1,(qaq (hs h)).1⟩,(hh c h).2.2⟩
 have h3:=sum_le_sum (s:=Γ) (fun g _=>q.qiX hu hω hε (qav P g))
 simp only [←mul_sum,sum_add_distrib] at h3
 refine (he.trans h3).trans ?_
 have h4:=mul_le_mul_of_nonneg_left h2
  (by positivity:0≤ε*(1+exp (jC K Z))*P.card)
 unfold mass qc.k at h4
 refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hc) h4) hω).trans ?_
 exact le_of_eq (by ring)
end Setup
end qq
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P U:Finset ℂ} {D:Finset qf} {S:Finset qj} {g:qc} {x y:ℂ} {c:qj} {C H J X K:ℝ} {k:ℕ} {F:qb}
variable {u v:ℂ} {b d h:ℝ} {G:qb}
open jp
variable {ω ε C₀:ℝ} {Γ:Finset qc} {V₀:qc→ Finset qf}
lemma qjs (hu:Upper P D ω C ε) (hs:S⊆qc.all P)
  (hd : ∀ c∈S,c.1∈D) :
  (S.card:ℝ)≤ω*(C*(∑ g∈S.image ofPair,mass P g^2) +
    2*ε*P.card*(∑ g∈S.image ofPair,mass P g)):=by
 have he:=qeA (V₀:=fun g=>domain P g ×ˢ domain P g)
  hs hd (fun c h=>mem_product.mpr ⟨(qap (hs h)).1,(qaq (hs h)).1⟩)
 have hf (g:qc):hits D (domain P g ×ˢ domain P g) ≤
    ω*(C*mass P g^2+2*ε*P.card*mass P g):=by
  refine (hu _ (qav P g) _ (qav P g)).trans ?_
  unfold mass qc.k
  exact le_of_eq (by ring)
 refine he.trans ((sum_le_sum fun g _=>hf g).trans ?_)
 simp only [←mul_sum,sum_add_distrib]; exact le_rfl
lemma qkc (hh : ∀ g∈Γ,qg F g.u H) (hH:0≤ H) :
  ((Γ.image qc.u).card:ℝ)≤ exp ((F.degree+1)*(H+101)):=by
 apply qeD _ hH
 intro u hu
 obtain ⟨g,hg,rfl⟩:=mem_image.mp hu
 exact hh _ hg
lemma qeW (hm : ∀ g∈Γ,mass P g≤ exp (-X)*P.card)
  (hr : ∀ g∈Γ,g.u∈U) :
  ∑ g∈Γ,mass P g^2≤ exp (-X)*U.card*(P.card:ℝ)^3:=by
 have hh:=qcV P hr
 calc
  _ ≤ ∑ g∈Γ,exp (-X)*P.card*mass P g:=sum_le_sum fun g hg=>by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hm g hg) (qlp ..)
  _≤_:=by
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring))
lemma qlh (hC:jk C) (hc:0≤ C) (hn:2≤ P.card)
  (hx:0≤ X) (hu : ∀ g∈Γ, ‖g.u‖ = 1)
  (hm : ∀ g∈Γ,2≤ mass P g∧exp (-X)*P.card≤ mass P g) :
  ∑ g∈Γ,mass P g^2≤8*C*(1+X)*(P.card:ℝ)^3:=by
 let v:=max 2 (exp (-X)*P.card)
 have hn':(2:ℝ)≤ P.card:=by exact_mod_cast hn
 have hv:v≤ P.card:=max_le hn'
  (mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith)))
 have he:=(hC.qfb hc hu (le_max_left ..) hv (fun g h=>⟨max_le (hm g h).1
  (hm g h).2,qfB _ _⟩)).1
 have hpos:(0:ℝ) < P.card:=by linarith
 have ht:=log_le_log (by positivity:0 < exp (-X)*P.card) (le_max_right 2 _)
 rw [log_mul (exp_pos _).ne' hpos.ne',log_exp] at ht
 have hl:1+log P.card-log v≤1+X:=by unfold v; linarith
 exact he.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_of_eq (by ring)))
lemma qfE (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hr : ∀ g∈S.image ofPair,g.u∈U)
  (hh : ∑ g∈S.image ofPair,mass P g^2≤ d*(P.card:ℝ)^3) :
  (S.card:ℝ)≤ω*(C*d+2*ε*U.card)*(P.card:ℝ)^3:=by
 have he:=mul_le_mul_of_nonneg_left (qcV P hr) (by positivity:0≤2*ε*P.card)
 exact (qjs hu hs hd).trans ((mul_le_mul_of_nonneg_left
  (add_le_add (mul_le_mul_of_nonneg_left hh hc) he) hω).trans (le_of_eq (by ring)))
def tailCost (C ε X H:ℝ):=(C*exp (-X)+2*ε)*exp H
lemma qiG (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hr : ∀ c∈S,(ofPair c).u∈U)
  (hm : ∀ c∈S,mass P (ofPair c)≤ exp (-X)*P.card)
  (hh:(U.card:ℝ)≤ exp H) :
  (S.card:ℝ)≤ω*tailCost C ε X H*(P.card:ℝ)^3:=by
 have hr' : ∀ g∈S.image ofPair,g.u∈U:=by
  rintro g h; obtain ⟨c,hc,rfl⟩:=mem_image.mp h; exact hr c hc
 refine (qfE hu hω hε hc hs hd hr' (qeW (X:=X) ?_ hr')).trans ?_
 ·rintro g h; obtain ⟨c,hc,rfl⟩:=mem_image.mp h; exact hm c hc
 rw [←mul_assoc C,←add_mul]
 unfold tailCost
 gcongr
set_option maxHeartbeats 1600000 in
lemma qiI (hC:jk C₀) (hc₀:0≤ C₀) (hn:2≤ P.card)
  (hu:Upper P D ω C ε) (hω:0≤ω) (hε:0≤ε) (hc:0≤ C)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D)
  (hx:0≤ X) (hb:0≤ b) (hr : ∀ c∈S,qg F (ofPair c).u b) :
  (S.card:ℝ)≤ω*(8*C*C₀*(1+X)+tailCost C ε X ((F.degree+1)*(b+101)))*(P.card:ℝ)^3:=by
 let Γ:=S.image ofPair
 let U:=Γ.image qc.u
 have ht : ∀ g∈Γ, ‖g.u‖ = 1∧2≤ mass P g∧qg F g.u b:=by
  intro g h
  obtain ⟨c,hc,rfl⟩:=mem_image.mp h
  exact ⟨qc.unit (hs hc),qfC (hs hc),hr c hc⟩
 have hh:=qkc (Γ:=Γ) (fun g h=>(ht g h).2.2) hb
 let small:=fun g=>mass P g≤ exp (-X)*P.card
 have he : ∀ g∈Γ,g.u∈U:=fun g hg=>mem_image_of_mem _ hg
 have h1:=qeW (Γ:=Γ.filter small)
  (P:=P) (X:=X) (fun g h=>(mem_filter.mp h).2) (fun g h=>he g (mem_filter.mp h).1)
 have h2:=qlh (Γ:=Γ.filter (fun g => ¬small g)) hC hc₀ hn hx
  (fun g h=>(ht g (mem_filter.mp h).1).1)
  (fun g h=>⟨(ht g (mem_filter.mp h).1).2.1,le_of_not_ge (mem_filter.mp h).2⟩)
 have h3:=add_le_add h1 h2
 rw [sum_filter_add_sum_filter_not, ←add_mul] at h3
 refine (qfE hu hω hε hc hs hd he h3).trans ?_
 have h4:(U.card:ℝ)≤ exp ((F.degree+1)*(b+101)):=hh
 have h5:=mul_le_mul_of_nonneg_left h4 (by positivity:0≤ C*exp (-X)+2*ε)
 refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω) (by positivity)
 unfold tailCost
 linarith only [h5]
def rotation (c:qj):=(ofPair c).u
def used (P:Finset ℂ) (S:Finset qj) (X:ℝ):=
 insert 1 ((S.filter fun c=>exp (-X)*P.card≤ mass P (ofPair c)).image rotation)
lemma qoq (h:c∈S) (hx:rotation c ∉ used P S X) :
  mass P (ofPair c)≤ exp (-X)*P.card:=by
 by_contra! ht
 exact hx (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨h,ht.le⟩)))
lemma qbN (h:u∈used P S X) :
  u=1 ∨ ∃ c∈S,exp (-X)*P.card≤ mass P (ofPair c)∧rotation c=u:=by
 rw [used,mem_insert,mem_image] at h
 exact h.imp_right fun ⟨c,hc,he⟩=>⟨c,(mem_filter.mp hc).1,(mem_filter.mp hc).2,he⟩
lemma qdC (hh : ∀ c∈S,qg G (rotation c) H) (hH:0≤ H)
  (h:u∈used P S X):qg G u H:=by
 rcases qbN h with rfl|⟨c,hc,_,rfl⟩
 ·exact qg.one.mono hH
 exact hh _ hc
lemma qbO (hs:S⊆qc.all P) (h:u∈used P S X) : ‖u‖ = 1:=by
 rcases qbN h with rfl|⟨c,hc,_,rfl⟩
 ·simp
 exact qc.unit (hs hc)
lemma qon (P:Finset ℂ) (S:Finset qj) (G:qb) (J X:ℝ) :
  (((used P S X).image (early G J)).card:ℝ) ≤
    ((S.image (early G J ∘ rotation)).card:ℝ)+1:=by
 have he:(used P S X).image (early G J)⊆insert (early G J 1)
    (S.image (early G J ∘ rotation)):=by
  intro x hx
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
  rcases qbN hu with rfl|⟨c,hc,_,rfl⟩
  ·exact mem_insert_self ..
  ·exact mem_insert_of_mem (mem_image_of_mem (early G J ∘ rotation) hc)
 exact_mod_cast (card_le_card he).trans (card_insert_le ..)
lemma qop (hs:S⊆qc.all P) (hx:0≤ X)
  (h:u∈used P S X):Hit P u X:=by
 have hu:=qI (qbO hs h)
 rcases qbN h with rfl|⟨c,hc,hh,rfl⟩
 ·exact Hit.unit _ hx
 let g:=ofPair c
 have he:Function.Injective g.act:=qgM hu _
 refine ⟨g.v,(domain P g).image g.act,?_,?_,?_⟩
 ·intro y hy
  obtain ⟨x,hx',rfl⟩:=mem_image.mp hy
  exact (qU.mp hx').2
 ·exact image_subset_image (f:=g.act) (qav P g)
 rw [card_image_of_injective _ he]
 have hm:=mul_le_mul_of_nonneg_left hh (exp_pos X).le
 rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul] at hm
 exact hm
lemma qoo (hs:S⊆qc.all P) (hx:0≤ X)
  (hh : ∀ c∈S,qg G (rotation c) H) (hH:0≤ H) :
  ∃ F,F.K≤ G.K∧F.degree≤ G.degree∧jB P (used P S X) F H X:=by
 have hl : ∀ u∈used P S X,qg G u H:=fun _ h=>qdC hh hH h
 obtain ⟨F,hf,hd,hg⟩:=generate (fun u h=>(hl u h).mem) (fun _ h=>qbO hs h)
 exact ⟨F,hf,hd,hg,mem_insert_self ..,fun _ h=>qI (qbO hs h),
  fun u h=>qkN hf (hg.1 u h) (hl u h),fun _ h=>qop hs hx h⟩
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {x:ℂ} {c:qj}
variable {a b h:ℝ} {i j:ℕ}
open qt
lemma qgD {α:Type} {P₀:ℝ→α→ Prop}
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
lemma jS {P₀:ℝ→ qb→ Prop} (ha:0 < a)
  (h : ∀ f:ℝ→ qb,Rate (fun x=>((f x).degree:ℝ)) a → ∀ᶠ x in atTop,P₀ x (f x)) :
  ∀ᶠ x in atTop, ∀ i:qb,(i.degree:ℝ)≤ exp (a*x)→ P₀ x i:=
 qgD _ (fun _=>Nat.cast_nonneg _) ha h
lemma vx {P₀:ℝ→ℕ→ Prop} (ha:0 < a)
  (h : ∀ f:ℝ→ℕ,Rate (fun x=>(f x:ℝ)) a → ∀ᶠ x in atTop,P₀ x (f x)) :
  ∀ᶠ x in atTop, ∀ i:ℕ,(i:ℝ)≤ exp (a*x)→ P₀ x i:=
 qgD _ (fun _=>Nat.cast_nonneg _) ha h
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {P Q U A B:Finset ℂ} {D E:Finset qf} {S:Finset qj} {x p:ℂ} {s:qf} {c:qj} {C H X Y K:ℝ} {k n r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u:ℂ} {a b h ρ Z:ℝ} {l:ℕ} {G:qb}
open qt qq jp
namespace qN
variable {ω C₀:ℝ}
set_option maxHeartbeats 1600000 in
lemma qgq :
  ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
    ∀ r:ℕ,(r:ℝ)≤ exp (0.11*x) →
    let H:=exp (2*x)
    let a:=exp (5*x)
    let Z:=exp (8*x)
    H+(qY F H+(qY F H+5))+1≤ a ∧
    F.degree*qW r a Z≤ exp (12*x) ∧
    vW F r a Z≤ exp (12*x) ∧
    (r:ℝ)*F.degree+1≤ a ∧
    qG F (F.degree*H)≤ exp (20*x):=by
 apply jS (by norm_num)
 intro F hf
 apply vx (by norm_num)
 intro r hr
 dsimp
 unfold qY qbv vW qF qW qG
 simp only [eventually_and]
 constructor
 ·((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 constructor
 ·((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 constructor
 ·((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 constructor <;> ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
lemma qow :
  ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
    ∀ r:ℕ,(r:ℝ)≤ exp (0.11*x) → ∀ k:ℕ,(k:ℝ)≤ exp (0.11*x) →
    rayPrice F r k (exp (2*x)) (exp (4*x)) (exp (5*x)) (exp (8*x))+exp (0.11*x)
      ≤ exp (20*x):=by
 apply jS (by norm_num)
 intro F hf
 apply vx (by norm_num)
 intro r hr
 apply vx (by norm_num)
 intro k hk
 unfold rayPrice qdG rayInput qaw rounding qF qW qG
  qaR vy
 ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
set_option maxHeartbeats 1600000 in
lemma qlR :
  ∀ᶠ x:ℝ in atTop, ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
    vV G (exp (2*x))≤ big 0.11 x ∧
    vl G (exp (12*x)+exp (2*x)) (exp (2*x))≤ exp (20*x) ∧
    (G.degree:ℝ)*(20*x)*128≤ exp (0.012*x):=by
 apply jS (by norm_num)
 intro G hg
 have h1 : ∀ᶠ x in atTop,
    (2*(((G x).degree+1)*exp (2*x)+2)+1)*(2*exp 1+1)≤ exp (3*x):=by ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h2 : ∀ᶠ x in atTop,((G x).degree:ℝ)*(3*x)≤ exp (0.11*x):=by ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h3 : ∀ᶠ x in atTop,vl (G x) (exp (12*x)+exp (2*x)) (exp (2*x))≤ exp (20*x):=by
  unfold vl
  ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h4 : ∀ᶠ x in atTop,((G x).degree:ℝ)*(20*x)*128≤ exp (0.012*x):=by ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [h1,h2,h3,h4] with x h1 h2 h3 h4
 refine ⟨?_,h3,h4⟩
 rw [vV, ←mul_pow]
 exact (pow_le_pow_left₀ (by positivity) h1 _).trans
  (by rw [←exp_nat_mul]; exact exp_le_exp.mpr h2)
lemma qmZ :
  ∀ᶠ x:ℝ in atTop, ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
    ∀ U:Finset ℂ,(∀ u∈U,qg G u (exp (2*x)))→(∀ u∈U, ‖u‖ = 1) →
    ((U.image (early G (exp (0.012*x)))).card:ℝ)≤ big 0.11 x →
    jA G U (exp (2*x)) (exp (0.012*x)) (exp (0.11*x)) (exp (12*x)):=by
 have he : ∀ᶠ x:ℝ in atTop,(exp (2*x)+1)*ve≤ big 0.11 x:=by
  unfold big
  apply Rate.subpower _ (by norm_num:(0:ℝ) < 0.11)
  (repeat' first|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi)
 filter_upwards [qlR,he,eventually_ge_atTop 0] with x hx he hx' G hG U hu hv hh
 obtain ⟨h₁,h₂,h₃⟩:=hx G hG
 exact ⟨hu,hv,(exp_pos _).le,exp_pos _,(exp_pos _).le,hh,
  ⟨20*x,by positivity,h₂,h₃⟩,h₁,he⟩
abbrev vG (P U:Finset ℂ) (F:qb) (ι:Type) [Fintype ι] [DecidableEq ι] (X:ℝ):=
 qq.Setup P U F ι (exp (2*X)) (exp (0.11*X)) (exp (5*X)) (exp (8*X)) (exp (0.2*X))
abbrev jF (P:Finset ℂ) (S:Finset qj) (X:ℝ):=used P S (exp (4*X))
structure jT (P:Finset ℂ) (S:Finset qj) (G:qb) (X:ℝ):Prop where
 degree:(G.degree:ℝ)≤ exp (0.001*X)
 sub:S⊆qc.all P
 height : ∀ c∈S,qg G (rotation c) (exp (2*X))
 early_bound:((S.image (early G (exp (0.012*X)) ∘ rotation)).card:ℝ)+1≤ big 0.11 X
set_option maxHeartbeats 1600000 in
lemma qid :
  ∀ᶠ x:ℝ in atTop, ∀ (P:Finset ℂ) (S:Finset qj) (G:qb) (Y:ℝ),
    jT P S G x→ Y≤ exp (0.11*x)→ big 9 x < P.card → ∀ l:vi P Y,
    ∃ F,F.K≤ G.K∧F.degree≤ G.degree ∧
      jB P (jF P S x) F (exp (2*x)) (exp (4*x)) ∧
      Nonempty (vG P (jF P S x) F (Fin l.r) x):=by
 have ha : ∀ᶠ x:ℝ in atTop,exp (2*x)+9≤ exp (5*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hh : ∀ᶠ x:ℝ in atTop,exp (0.11*x)*(101+exp (8*x))≤ exp (9*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [qgq,qmZ,grows (by norm_num:(0:ℝ)<0.2) 10,
  grows (by norm_num:(0:ℝ)<5) 21,ha,hh,eventually_ge_atTop (0:ℝ)]
  with x h1 h2 h3 h4 h5 h6 hx P S G Y info hy hp l
 obtain ⟨F,hF,hd,hs⟩:=qoo info.sub (exp_pos (4*x)).le info.height (exp_pos _).le
 have hG:=(Nat.cast_le.mpr hd).trans info.degree
 have hn:0≤ Y:=(Nat.cast_nonneg _).trans l.rank
 obtain ⟨o,ho⟩:=l.wide hn (exp_pos (8*x)).le (lt_of_le_of_lt
  (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hy (by positivity)).trans h6)) hp)
 obtain ⟨p₀⟩:=qq.model F l.chart.β l.chart.M (exp (5*x)) (exp (8*x))
 have hr:=l.rank.trans hy
 obtain ⟨h7,h8,h9,_⟩:=h1 F hG l.r hr
 have ht:=h2 G info.degree _ (fun u h=>qdC info.height (exp_pos _).le h)
  (fun _ h=>qbO info.sub h) ((qon P S G _ (exp (4*x))).trans info.early_bound)
 refine ⟨F,hF,hd,hs,⟨⟨l.chart,p₀,o,mt qbC.mp (not_lt.mpr ho),l.k,l.small,
  l.doubling.trans hy,?_,l.cover.trans (exp_le_exp.mpr hy),
  l.upper.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) (Nat.cast_nonneg _)),
  G,_,_,ht,hs.height,h3,?_,?_,h4,h5,h7,?_,?_⟩⟩⟩
 ·rwa [Fintype.card_fin]
 ·gcongr; norm_num
 ·gcongr; norm_num
 ·rwa [Fintype.card_fin]
 ·rwa [Fintype.card_fin]
def qhA (X:ℝ):=∀ (P U:Finset ℂ) (F:qb) (ι:Type)
    [Fintype ι] [DecidableEq ι] (q:vG P U F ι X),(F.degree:ℝ)≤ exp (0.001*X) →
    jB P U F (exp (2*X)) (exp (4*X)) → ∀ ρ:ℝ,exp (-exp (0.11*X))≤ρ →
    ρ*(P.card:ℝ)^2≤ q.links.card →
    ∃ Q⊆P,ρ*P.card≤ Q.card∧Nonempty (qaj Q F (exp (20*X)))
lemma qib : ∀ᶠ x:ℝ in atTop,qhA x:=by
 filter_upwards [qgq,qow,eventually_ge_atTop (0:ℝ)] with x h1 h2 hx
 intro P U F ι _ _ q hd hs ρ hr hp
 obtain ⟨_,_,_,ht,hf⟩:=h1 F hd _ q.rank
 have hv:=h2 F hd _ q.rank _ q.doubling
 refine q.box ((exp_pos _).trans_le hr) hp hs (exp_pos _).le ?_ hf ?_ ?_
 ·refine ht.trans ?_
  refine le_trans ?_ (add_one_le_exp _)
  unfold qF qW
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
def qbD (x:ℝ):=
 big 0.11 x*exp (204*exp (0.11*x)-exp (0.2*x)/32) +
  exp (-exp (20*x))*(1+exp (Setup.jC (exp (0.11*x)) (exp (8*x))))*big 3 x
lemma qlw : ∀ᶠ x:ℝ in atTop,qbD x≤3:=by
 have h1 : ∀ᶠ x:ℝ in atTop,6560*exp (0.11*x)≤ exp (0.2*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h2 : ∀ᶠ x:ℝ in atTop,Setup.jC (exp (0.11*x)) (exp (8*x)) +
    exp (3*x)≤ exp (20*x):=by unfold Setup.jC; ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h1,h2] with x h1 h2
 have hh:0≤ Setup.jC (exp (0.11*x)) (exp (8*x)):=
  by unfold Setup.jC; positivity
 unfold qbD big
 rw [mul_add,mul_one,add_mul,←exp_add,←exp_add,←exp_add,←exp_add]
 exact (add_le_add (exp_le_one_iff.mpr (by linarith))
  (add_le_add (exp_le_one_iff.mpr (by linarith))
    (exp_le_one_iff.mpr (by linarith)))).trans (by norm_num)
lemma qnB (hc:0≤ C) :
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
lemma qnv :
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
lemma qna : ∀ᶠ x:ℝ in atTop, ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
  ∀ U:Finset ℂ,(∀ u∈U,qg G u (exp (2*x)))→(U.card:ℝ)≤ big 3 x:=by
 have h1 : ∀ᶠ x:ℝ in atTop,(exp (0.001*x)+1)*(exp (2*x)+101)≤ exp (3*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h1] with x h G hd U hu
 refine (qeD hu (exp_pos _).le).trans (exp_le_exp.mpr ?_)
 apply le_trans _ h
 gcongr
structure Terms (C C₀ x:ℝ):Prop where
 count : ∀ G:qb,(G.degree:ℝ)≤ exp (0.001*x) →
  ∀ U:Finset ℂ,(∀ u∈U,qg G u (exp (2*x)))→(U.card:ℝ)≤ big 3 x
 many : ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
    tailCost C (error x*error x) (exp (0.22*x))
      ((F.degree+1)*(exp (0.2*x)+101))≤ C+2
 few:tailCost (big 0.11 x) (exp (-exp (20*x))) (exp (4*x)) (exp (3*x))≤3
 med:qbD x≤3
 total:8*C*C₀*(1+exp (0.22*x))+(C+2)+3+3+exp (0.22*x)≤ exp (0.24*x)
lemma terms (hc:0≤ C) (C₀:ℝ) : ∀ᶠ x:ℝ in atTop,Terms C C₀ x:=by
 have h1 : ∀ᶠ x:ℝ in atTop,8*C*C₀*(1+exp (0.22*x))+(C+2)+3+3+exp (0.22*x)≤ exp (0.24*x):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [qna,qnB hc,qnv,qlw,h1] with x ha hb hd he hf
 exact ⟨ha,hb,hd,he,hf⟩
end qN
namespace qN
variable {ω C₀:ℝ}
variable {A₀:Finset qj}
lemma qol (term:Terms C C₀ X) (info:jT P S G X)
  (hu:fine P D ω X) (hω:0≤ω)
  (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hh : ∀ c∈A₀,rotation c ∉ jF P S X) :
  (A₀.card:ℝ)≤ω*3*(P.card:ℝ)^3:=by
 have he:=term.count G info.degree (S.image rotation) (by
  intro u h; obtain ⟨c,hc,rfl⟩:=mem_image.mp h; exact info.height _ hc)
 have ht:=qiG hu hω (exp_pos _).le (exp_pos _).le (hs.trans info.sub) hd
  (fun c h=>mem_image_of_mem rotation (hs h)) (fun c h=>qoq (hs h) (hh c h)) he
 exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left term.few hω) (by positivity))
lemma qls (term:Terms C C₀ X) (info:jT P S G X)
  (q:vG P (jF P S X) F ι X)
  (hu:fine P D ω X) (hω:0≤ω)
  (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hh : ∀ c∈A₀,rotation c∈jF P S X ∧
    ¬qg F (rotation c) (exp (0.2*X)) ∧ ¬q.paired c.1.2 c.1.1) :
  (A₀.card:ℝ)≤ω*3*(P.card:ℝ)^3:=by
 have he:=term.count G info.degree (jF P S X)
  (fun _ h=>qdC info.height (exp_pos _).le h)
 have ht:=q.qlv hu hω (exp_pos _).le (exp_pos _).le (hs.trans info.sub) hd hh
 refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω) (by positivity))
 apply le_trans _ term.med
 unfold qbD
 gcongr
lemma qla (term:Terms C C₀ X) (info:jT P S G X)
  (hh:jk C₀) (hc₀:0≤ C₀) (hn:2≤ P.card) (hf:(F.degree:ℝ)≤ exp (0.001*X))
  (hu:coarse P D ω C X) (hω:0≤ω) (hc:0≤ C)
  (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hl : ∀ c∈A₀,qg F (rotation c) (exp (0.2*X))) :
  (A₀.card:ℝ)≤ω*(8*C*C₀*(1+exp (0.22*X))+(C+2))*(P.card:ℝ)^3:=by
 refine (qiI hh hc₀ hn hu hω (mul_self_nonneg _) hc
  (hs.trans info.sub) hd (exp_pos (0.22*X)).le (exp_pos _).le hl).trans ?_
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
  (add_le_add le_rfl (term.many _ hf)) hω) (by positivity)
end qN
namespace qN
variable {ω ε C₀ c₀ ξ:ℝ}
lemma qgt {A₀:Finset qj} (p:qj→ Prop)
  (h : ∀ B⊆A₀,(∀ c∈B,p c)→(B.card:ℝ)≤ C)
  (h' : ∀ B⊆A₀,(∀ c∈B, ¬p c)→(B.card:ℝ)≤ H) :
  (A₀.card:ℝ)≤ C+H:=by
 rw [←card_filter_add_card_filter_not (s:=A₀) p,Nat.cast_add]
 exact add_le_add (h _ (filter_subset ..) (fun _ h=>(mem_filter.mp h).2))
  (h' _ (filter_subset ..) (fun _ h=>(mem_filter.mp h).2))
set_option maxHeartbeats 1600000 in
lemma qiC (term:Terms C C₀ X) (info:jT P S G X)
  (q:vG P (jF P S X) F ι X) (hf:(F.degree:ℝ)≤ exp (0.001*X))
  (hh:jk C₀) (hc₀:0≤ C₀) (hn:2≤ P.card)
  (hu:coarse P D ω C X) (hv:fine P D ω X) (hω:0≤ω) (hc:0≤ C)
  {A₀:Finset qj} (hs:A₀⊆S) (hd : ∀ c∈A₀,c.1∈D)
  (hp : ∀ c∈A₀, ¬q.paired c.1.2 c.1.1) :
  (A₀.card:ℝ)+ω*exp (0.22*X)*(P.card:ℝ)^3≤ω*exp (0.24*X)*(P.card:ℝ)^3:=by
 have h:(A₀.card:ℝ)≤ω*(8*C*C₀*(1+exp (0.22*X))+(C+2))*(P.card:ℝ)^3 +
    (ω*3*(P.card:ℝ)^3+ω*3*(P.card:ℝ)^3):=by
  apply qgt (fun c=>qg F (rotation c) (exp (0.2*X)))
  · intro B hb
    exact qla term info hh hc₀ hn hf hu hω hc (hb.trans hs) (fun _ h=>hd _ (hb h))
  intro B hb hf'
  apply qgt (fun c=>rotation c∈jF P S X)
  · intro A ha hh'
    exact qls term info q hv hω (ha.trans (hb.trans hs)) (fun _ h=>hd _ (hb (ha h)))
      (fun c h=>⟨hh' c h,hf' c (ha h),hp c (hb (ha h))⟩)
  intro A ha
  exact qol term info hv hω (ha.trans (hb.trans hs)) (fun _ h=>hd _ (hb (ha h)))
 have ht:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left term.total hω)
  (by positivity:0≤(P.card:ℝ)^3)
 linarith only [ht,h]
def qcm (P:Finset ℂ) (S:Finset qj) (E:Finset qf) (ω X:ℝ):=
 ∀ A⊆E,(A.card:ℝ)^2≤(distinctDistances P:ℝ)*exp (0.04*X) *
  (((S ∩ (A ×ˢ A)).card:ℝ)+ω*exp (0.22*X)*(P.card:ℝ)^3)
lemma qjp (hp:ratio P≤1) (hn:2≤ P.card) (hω:0≤ω)
  (hw:exp (0.4*X)≤ω*√(L P.card)) :
  (distinctDistances P:ℝ)*exp (0.4*X)≤ P.card*ω:=by
 have hn':(0:ℝ) < P.card:=by exact_mod_cast (show 0 < P.card by omega)
 rw [ratio,div_le_iff₀ hn',one_mul] at hp
 refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
 rw [mul_left_comm,mul_comm ω]
 exact mul_le_mul_of_nonneg_right hp hω
lemma qlo (hd:(distinctDistances P:ℝ)*exp (0.4*X)≤ P.card*ω) (hω:0≤ω)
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
lemma loss (term:Terms C C₀ X) (info:jT P S G X)
  (q:vG P (jF P S X) F ι X) (hf:(F.degree:ℝ)≤ exp (0.001*X))
  (hh:jk C₀) (hc₀:0≤ C₀) (hn:2≤ P.card)
  (hu:coarse P D ω C X) (hv:fine P D ω X) (hω:0≤ω) (hc:0≤ C)
  (hE:E⊆D) (hp:ratio P≤1) (hw:exp (0.4*X)≤ω*√(L P.card))
  (he:qcm P S E ω X) :
  hits E q.holes≤ω*exp (-0.06*X)*(P.card:ℝ)^2:=by
 refine qlo (qjp hp hn hω hw) hω (he (E ∩ q.holes) inter_subset_left) ?_
 apply qiC term info q hf hh hc₀ hn hu hv hω hc inter_subset_left
 ·intro c h
  exact hE (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).1
 intro c h
 exact (q.qlt.mp (mem_inter.mp (mem_product.mp (mem_inter.mp h).2).1).2).2
lemma qmF {q:Setup P U F ι H K a Z b}
  (hd:D⊆P ×ˢ P) (he:E⊆D) (hω:0 < ω) (hc:0 < C)
  (hu:Upper P D ω C ε) (hε:0≤ε)
  (hn:ω*c₀*(P.card:ℝ)^2≤ E.card) (hl:hits E q.holes≤ω*ξ*(P.card:ℝ)^2)
  (ht:ξ+ε*(1+exp K)≤ c₀/2) :
  c₀/(2*C)*(P.card:ℝ)^2≤ q.links.card:=by
 have hg:hits E q.links≤ hits D q.links:=Nat.cast_le.mpr
  (card_le_card (inter_subset_inter he (Subset.refl _)))
 rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 apply le_of_mul_le_mul_left _ hω
 have h1:=q.qkf (he.trans hd)
 have h2:=q.qiW hu hω.le hε
 have h3:=mul_le_mul_of_nonneg_right ht (by positivity:0≤ω*(P.card:ℝ)^2)
 linarith only [hn,h1,h2,h3,hg,hl]
lemma qcM (x:ℝ):0 < error x:=exp_pos _
lemma qjB (x:ℝ):error x≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)
lemma qjC (C:ℝ) :
  ∀ᶠ x:ℝ in atTop,error x*(C*big 0.11 x+big 0.11 x+5)≤ exp (-0.04*x):=by
 have ht : ∀ᶠ x:ℝ in atTop,2*exp (0.11*x)+0.04*x≤ exp (0.27*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [ht,qaS (by norm_num:(0:ℝ)<0.11) (C+6)] with x hx hc
 have h:=qep 0.11 x
 have hb:C*big 0.11 x+big 0.11 x+5≤ big 0.11 x*big 0.11 x:=by nlinarith
 refine (mul_le_mul_of_nonneg_left hb (qcM x).le).trans ?_
 rw [error,big,←exp_add,←exp_add,exp_le_exp]
 linarith only [hx]
lemma qoB (hc:0 < C) (hd:0 < c₀) :
  ∀ᶠ x:ℝ in atTop,
    exp (-0.06*x)+error x*error x*(1+big 0.11 x)≤ c₀/2 ∧
    exp (-exp (0.11*x))≤ c₀/(2*C):=by
 filter_upwards [decay (by positivity:0 < c₀/4) (by norm_num:(0:ℝ)<0.04),
  decay (by positivity:0 < c₀/4) (by norm_num:(0:ℝ)<0.06),
  qjC 0,qaS (by norm_num:(0:ℝ)<0.11) (c₀/(2*C))⁻¹] with x h1 h2 h3 h4
 constructor
 ·have he:error x*error x*(1+big 0.11 x)≤ exp (-0.04*x):=by
    apply le_trans _ h3
    exact mul_le_mul (mul_le_of_le_one_right (qcM x).le (qjB x))
      (by linarith) (by unfold big; positivity) (qcM x).le
  linarith
 rwa [exp_neg,inv_le_comm₀ (exp_pos _) (by positivity)]
structure Data (P:Finset ℂ) (G:qb) (X ω C:ℝ) (D E:Finset qf)
  (S:Finset qj):Prop where
 n:2≤ P.card
 few:ratio P≤1
 large:big 9 X < P.card
 layout : ∃ Y,Y≤ exp (0.11*X)∧Nonempty (vi P Y)
 pos:0 < ω
 passing:exp (0.4*X)≤ω*√(L P.card)
 pairs:D⊆P ×ˢ P
 retain:E⊆D
 basic:coarse P D ω C X
 soft:fine P D ω X
 orders:jT P S G X
 colors:qcm P S E ω X
def qbh (P:Finset ℂ) (G:qb) (X ρ:ℝ):=
 ∃ Q⊆P,ρ*P.card≤ Q.card ∧
  ∃ F,F.K≤ G.K∧F.degree≤ G.degree∧Nonempty (qaj Q F (exp (20*X)))
def qhG (C X:ℝ):=∀ (P:Finset ℂ) (G:qb) (ω:ℝ) (D E:Finset qf)
  (S:Finset qj),Data P G X ω C D E S →
  ∃ r:ℕ, ∃ F:qb, ∃ q:vG P (jF P S X) F (Fin r) X,
    hits E q.holes≤ω*exp (-0.06*X)*(P.card:ℝ)^2 ∧
    ∀ ρ:ℝ,exp (-exp (0.11*X))≤ρ→ρ*(P.card:ℝ)^2≤ q.links.card→ qbh P G X ρ
lemma transfer (hc:0≤ C) : ∀ᶠ x in atTop,qhG C x:=by
 obtain ⟨C₀,hc₀,hh⟩:=qc.qgs
 filter_upwards [qib,qid,terms hc C₀] with x h1 h2 h3
 intro P G ω D E S data
 obtain ⟨Y,hY,⟨l⟩⟩:=data.layout
 obtain ⟨F,hf,hd,hs,⟨q⟩⟩:=h2 P S G Y data.orders hY data.large l
 have he:=(Nat.cast_le.mpr hd).trans data.orders.degree
 refine ⟨l.r,F,q,loss h3 data.orders q he hh (by linarith) data.n data.basic data.soft
  data.pos.le hc data.retain data.few data.passing data.colors,?_⟩
 intro ρ hr hp
 obtain ⟨Q,hQ,hc,hQ'⟩:=h1 P _ F (Fin l.r) q he hs ρ hr hp
 exact ⟨Q,hQ,hc,F,hf,hd,hQ'⟩
lemma first (hc:0 < C) (hd:0 < c₀) :
  ∀ᶠ x in atTop, ∀ (P:Finset ℂ) (G:qb) (ω:ℝ) (D E:Finset qf)
    (S:Finset qj),Data P G x ω C D E S →
    ω*c₀*(P.card:ℝ)^2≤ E.card→ qbh P G x (c₀/(2*C)):=by
 filter_upwards [transfer hc.le,qoB hc hd] with x ht hr P G ω D E S data hn
 obtain ⟨_,_,q,hl,hq⟩:=ht P G ω D E S data
 exact hq _ hr.2 (qmF data.pairs data.retain data.pos hc data.basic
  (mul_self_nonneg _) hn hl hr.1)
end qN
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {B:Finset ℂ} {S:Finset qj} {g:qc} {x y p t z:ℂ} {H R X Y K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u v:ℂ} {a b e h Z T:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace jq
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
lemma qrg (F:qb) {B:ℝ≥0} (hB:minkowskiBound F.K 1 < B) :
  ∃ v:𝓞 F.K,ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ (B:ℝ)+1:=by
 rcases (InfinitePlace.mk F.K.subtype).isReal_or_isComplex with hr|hc
 ·have hl:(1:ℝ≥0∞)≤ convexBodyLTFactor F.K:=
    by exact_mod_cast one_le_convexBodyLTFactor F.K
  obtain ⟨v,hv,he⟩:=exists_primitive_element_lt_of_isReal F.K hr (B:=B)
    (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
  refine ⟨v,hv,?_⟩
  intro σ
  refine (he (InfinitePlace.mk σ)).le.trans ?_
  push_cast
  exact max_le (by linarith) (by simp)
 have hl:(1:ℝ≥0∞)≤ convexBodyLT'Factor F.K:=
  by exact_mod_cast one_le_convexBodyLT'Factor F.K
 obtain ⟨v,hv,he⟩:=exists_primitive_element_lt_of_isComplex F.K hc (B:=B)
  (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
 refine ⟨v,hv,?_⟩
 intro σ
 exact (he (InfinitePlace.mk σ)).le.trans
  (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [B.coe_nonneg]⟩)
lemma qrh (h:log |(NumberField.discr F.K:ℝ)| ≤ H) :
  ∃ v:𝓞 F.K,ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ exp (3*H+10):=by
 let n:=(NumberField.discr F.K).natAbs
 have hn:0 < n:=Int.natAbs_pos.mpr (discr_ne_zero _)
 have he:(n:ℝ) = |(NumberField.discr F.K:ℝ)|:=by
  rw [←Int.cast_natCast,show (n:ℤ) = |NumberField.discr F.K| by exact Int.natCast_natAbs _,Int.cast_abs]
 have hh : |NumberField.discr F.K| ≤ (n:ℤ):=by rw [Int.natCast_natAbs]
 obtain ⟨v,hv,hg⟩:=qrg F (minkowskiBound_lt_boundOfDiscBdd hh)
 exact ⟨v,hv,fun σ=>(hg σ).trans (qrk hn (he.symm ▸ h))⟩
def height (F:qb) (H:ℝ):=F.degree*(3*H+10)
lemma frame (h:log |(NumberField.discr F.K:ℝ)| ≤ H) :
  Nonempty (Frame F (height F H)):=by
 obtain ⟨v,hv,hg⟩:=qrh h
 have hi:IsIntegral ℚ (v:F.K):=Algebra.IsIntegral.isIntegral _
 have he:Algebra.adjoin ℚ {(v:F.K)} = ⊤:=by
  rw [←IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    hv,IntermediateField.top_toSubalgebra]
 let p:=PowerBasis.ofAdjoinEqTop hi he
 let e:Fin p.dim ≃ Idx F:=finCongr p.finrank.symm
 have hH:=(qbV _).trans h
 refine ⟨⟨fun i=>v^(e.symm i).val,p.basis.reindex e,?_,?_⟩⟩
 ·intro i
  rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen=(v:F.K) from
    PowerBasis.ofAdjoinEqTop_gen hi he]
  simp
 intro i
 apply qA.mpr
 intro σ
 rw [map_pow,norm_pow]
 refine (pow_le_pow_left₀ (norm_nonneg _) (hg σ) _).trans ?_
 rw [←exp_nat_mul,height,exp_le_exp]
 have ht:(e.symm i).val≤ F.degree:=(e.symm i).isLt.le.trans_eq p.finrank.symm
 gcongr
variable (B₀:Frame F a)
def sumDigit (f:Idx F→ Fin m):𝓞 F.K:=
 ∑ i,((f i).val:𝓞 F.K)*B₀.v i
lemma qoW (f:Idx F→ Fin m) :
  (sumDigit B₀ f:F.K) = ∑ i,((f i).val:ℚ) • B₀.basis i:=by
 have he (i):(algebraMap (𝓞 F.K) F.K) (B₀.v i)=B₀.basis i:=B₀.agrees _
 change algebraMap (𝓞 F.K) F.K (∑ i,_)=_
 rw [map_sum]
 refine sum_congr rfl fun i _ => ?_
 rw [map_mul,map_natCast,he,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
lemma qqE (m:ℕ):Function.Injective (sumDigit B₀ (m:=m)):=by
 intro f g h
 have he:=congrArg (fun x:𝓞 F.K=>(x:F.K)) h
 change (sumDigit B₀ f:F.K)=sumDigit B₀ g at he
 rw [qoW,qoW] at he
 have hi:=Fintype.linearIndependent_iffₛ.mp B₀.basis.linearIndependent _ _ he
 ext i
 exact_mod_cast hi i
end jq
namespace jq
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {v₀:𝓞 F.K}
variable (B₀:Frame F a)
def cube (m:ℕ):=(univ:Finset (Idx F→ Fin m)).image (sumDigit B₀)
lemma qqk (m:ℕ):(cube B₀ m).card=m^F.degree:=by
 rw [cube,card_image_of_injective _ (qqE B₀ m),card_univ,Fintype.card_fun]
 simp [Idx]
lemma qoR (hx:v₀∈cube B₀ m) :
  v₀∈qe.box F.K (F.degree*m*exp a):=by
 obtain ⟨f,_,rfl⟩:=mem_image.mp hx
 apply qA.mpr
 intro σ
 rw [sumDigit,map_sum]
 refine (norm_sum_le _ _).trans ?_
 calc
  _ ≤ ∑ _:Idx F,(m:ℝ)*exp a:=by
    refine sum_le_sum fun i _ => ?_
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr (f i).isLt.le) (qA.mp (B₀.size i) σ)
      (norm_nonneg _) (Nat.cast_nonneg _)
  _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]; simp [Idx,mul_assoc]
def qcu (F:qb) (a:ℝ):=F.degree*(F.degree+2+a)
set_option maxHeartbeats 1600000 in
lemma qqA {x y:𝓞 F.K} (hx:x∈cube B₀ m) (hy:y∈cube B₀ m)
  (hm:(m:ℝ)≤ exp (X/F.degree)+1) (hX:0≤ X) :
  (Ideal.absNorm (qh (x-y)):ℝ)≤ exp (X+qcu F a):=by
 have he:1≤ exp (X/F.degree):=one_le_exp (by positivity)
 have hf:(F.degree:ℝ)≤ exp (F.degree:ℝ):=by linarith [add_one_le_exp (F.degree:ℝ)]
 have hn:2*F.degree*m≤ exp (F.degree:ℝ)*exp 2*exp (X/F.degree):=by
  calc
    _≤2*exp (F.degree:ℝ)*(2*exp (X/F.degree)):=by gcongr; linarith
    _=exp (F.degree:ℝ)*(2*2)*exp (X/F.degree):=by ring
    _≤_:=by gcongr; rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
 have ht:x-y∈qe.box F.K (exp (X/F.degree+(F.degree+2+a))):=by
  apply qA.mpr
  intro σ
  rw [map_sub]
  have hb:=(norm_sub_le (emb σ x) (emb σ y)).trans
    (add_le_add (qA.mp (qoR B₀ hx) σ) (qA.mp (qoR B₀ hy) σ))
  simp only [exp_add]
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hn (exp_pos a).le])
 have hp:(F.degree:ℝ)≠0:=by exact_mod_cast F.qdM.ne'
 have h:=qcg ht
 rw [←exp_nat_mul, ←qb.degree,mul_add,mul_div_cancel₀ _ hp] at h
 exact h
end jq
namespace jq
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)} {p₀:Place F.K}
variable {S₀:Finset (𝓞 F.K)}
def hits (S₀:Finset (𝓞 F.K)) (p:Place F.K):=
 S₀.offDiag.filter fun t=>t.1 - t.2∈p.asIdeal
lemma qrE (S₀:Finset (𝓞 F.K)) (p:Place F.K) :
  S₀.card^2≤ Ideal.absNorm p.asIdeal*((hits S₀ p).card+S₀.card):=by
 let:=Fintype.ofFinite (𝓞 F.K ⧸ p.asIdeal)
 let f:=Ideal.Quotient.mk p.asIdeal
 have h:=qcC (S:=S₀) (f:=f) (B:=univ) (fun x _=>mem_univ _)
 rw [card_univ, ←Nat.card_eq_fintype_card] at h
 rw [Ideal.absNorm_apply]
 refine h.trans (Nat.mul_le_mul_left _ ?_)
 have he:qx S₀ f⊆hits S₀ p ∪ S₀.diag:=by
  intro t ht
  obtain ⟨ht,he⟩:=mem_filter.mp ht
  obtain ⟨h₁,h₂⟩:=mem_product.mp ht
  by_cases h:t.1=t.2
  ·exact mem_union_right _ (mem_diag.mpr ⟨h₁,h⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₁,h₂,h⟩,Ideal.Quotient.eq.mp he⟩)
 simpa only [diag_card] using (card_le_card he).trans (card_union_le _ _)
lemma qtt (S₀:Finset (𝓞 F.K)) (I₀:Finset (Place F.K))
  (hs : ∀ x∈S₀, ∀ y∈S₀,(Ideal.absNorm (qh (x-y)):ℝ)≤ exp X)
  (hp:0≤ X) :
  ∑ p∈I₀,log (qm p)*(hits S₀ p).card≤ X*S₀.card^2:=by
 simp only [hits, ←nsmul_eq_mul', ←sum_const,sum_filter]
 rw [sum_comm]
 calc
  _ ≤ ∑ _∈S₀.offDiag,X:=by
    refine sum_le_sum fun t ht => ?_
    rw [←sum_filter,←log_prod (fun p _=>(jb p).ne')]
    apply (log_le_iff_le_exp (prod_pos fun p _=>jb p)).mpr
    obtain ⟨h₁,h₂,hne⟩:=mem_offDiag.mp ht
    refine le_trans ?_ (hs _ h₁ _ h₂)
    simp only [qm, ←Nat.cast_prod]
    apply Nat.cast_le.mpr
    apply Nat.le_of_dvd (qba (sub_ne_zero.mpr hne))
    exact qP.qhv fun p h =>
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp h).2)
  _≤_:=by
    rw [sum_const,nsmul_eq_mul,mul_comm X]
    gcongr
    rw [offDiag_card]
    rw [sq]
    exact_mod_cast (Nat.sub_le (S₀.card*S₀.card) S₀.card)
lemma qqt (h:qm p₀*(1+T)≤ S₀.card) (hT:0≤ T) :
  (log (qm p₀)/qm p₀)*(S₀.card^2*T) ≤
    log (qm p₀)*(hits S₀ p₀).card*(1+T):=by
 have hs:(S₀.card:ℝ)^2≤ qm p₀*((hits S₀ p₀).card+S₀.card):=by
  unfold qm
  exact_mod_cast qrE S₀ p₀
 rw [div_mul_eq_mul_div,div_le_iff₀ (jb _)]
 have hl:=Real.log_pos (qag p₀)
 have hd:(S₀.card:ℝ)^2*T≤(hits S₀ p₀).card*(1+T)*qm p₀:=by
  linarith only [mul_le_mul_of_nonneg_right hs (show 0≤1+T by positivity),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) S₀.card)]
 simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left hd hl.le
def logs (I₀:Finset (Place F.K)):=∑ p∈I₀,log (qm p)/qm p
set_option maxHeartbeats 1600000 in
lemma weighted (B₀:Frame F a) (hY:1≤ Y) (ha:0≤ a)
  (h : ∀ p∈I₀,log (qm p)≤ Y) :
  logs I₀ * √Y≤(Y+√Y+qcu F a)*(1+√Y):=by
 let X:=Y + √Y
 have hX:0≤ X:=by unfold X; positivity
 let m:=⌈exp (X/F.degree)⌉₊
 let S₀:=cube B₀ m
 have hn:exp X≤ S₀.card:=by
  dsimp [S₀]
  rw [qqk,Nat.cast_pow]
  have hd:(F.degree:ℝ)≠0:=by exact_mod_cast F.qdM.ne'
  have hb:=pow_le_pow_left₀ (exp_pos (X/F.degree)).le
    (Nat.le_ceil (exp (X/F.degree))) F.degree
  rwa [←exp_nat_mul,mul_div_cancel₀ _ hd] at hb
 have hl:0 < (S₀.card:ℝ):=(exp_pos _).trans_le hn
 have hm:(m:ℝ)≤ exp (X/F.degree)+1:=(Nat.ceil_lt_add_one (exp_pos _).le).le
 have he:=qtt S₀ I₀ (fun x hx y hy=>qqA B₀ hx hy hm hX)
  (by unfold qcu; positivity)
 apply le_of_mul_le_mul_right _ (pow_pos hl 2)
 rw [mul_right_comm (logs _),mul_assoc (logs _),mul_right_comm _ (1+√Y)]
 unfold logs
 rw [sum_mul]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity:0≤1+√Y))
 rw [sum_mul]
 refine sum_le_sum fun p hp=>qqt (le_trans ?_ hn) (sqrt_nonneg _)
 rw [show X=Y+√Y from rfl,exp_add]
 exact mul_le_mul ((log_le_iff_le_exp (jb _)).mp (h _ hp))
  (by linarith [add_one_le_exp (√Y)]) (by positivity) (exp_pos _).le
end jq
namespace jq
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)}
lemma qpt (B₀:Frame F a) (ha:0≤ a) (hZ:1≤ Z) (hz:qcu F a≤ Z)
  (hY:Z≤ Y) (h : ∀ p∈I₀,log (qm p)≤ Y) :
  logs I₀≤ Y+2*√Y+3*Z:=by
 have hy:=hZ.trans hY
 have hs:=Real.le_sqrt_of_sq_le (show (1:ℝ)^2≤ Y by simpa)
 have he:=weighted B₀ hy ha h
 apply le_of_mul_le_mul_right _ (show 0 < √Y by positivity)
 linarith only [he,mul_le_mul_of_nonneg_right hz (show 0≤1+√Y by positivity),
  mul_le_mul_of_nonneg_left hs (show 0≤ Z by positivity),
  mul_le_mul_of_nonneg_right hZ (Real.sqrt_nonneg Y),Real.sq_sqrt (show 0≤ Y by positivity)]
def gain (Z Y:ℝ):=
 log (Y/Z)+4*(1/√Z - 1/√Y)+3*Z*(1/Z - 1/Y)
lemma transfer (hZ:0 < Z) (hb:Z≤ b) (hy:b≤ Y)
  (hK:K≤ b+2*√b+3*Z):K/b+gain Z b≤ K/Y+gain Z Y:=by
 have hp:=hZ.trans_le hb
 have hY:=hp.trans_le hy
 have he:b*(1/b - 1/Y)≤ log Y - log b:=by
  have ht:=log_le_sub_one_of_pos (div_pos hp hY)
  rw [log_div hp.ne' hY.ne'] at ht
  rw [mul_sub,mul_one_div_cancel hp.ne',mul_one_div]
  linarith only [ht]
 have hg:=mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr (one_div_le_one_div_of_le hp hy))
 unfold gain
 rw [log_div hp.ne' hZ.ne',log_div hY.ne' hZ.ne',div_eq_mul_one_div K,
  div_eq_mul_one_div K Y]
 linarith only [hg,qtx hp hy,he]
set_option maxHeartbeats 1600000 in
lemma qst (B₀:Frame F a) (ha:0≤ a) (hZ:1≤ Z) (hz:qcu F a≤ Z)
  (hY:Z≤ Y) (h : ∀ p∈I₀,Z≤ log (qm p)∧log (qm p)≤ Y) :
  ∑ p∈I₀,1/qm p≤ logs I₀/Y+gain Z Y:=by
 have h₀:0 < Z:=by positivity
 induction I₀ using Finset.strongInductionOn generalizing Y with
 | _ S ih =>
  by_cases he:S.Nonempty
  · obtain ⟨p,hp,hm⟩:=exists_max_image S (fun p=>log (qm p)) he
    obtain ⟨hl,hu⟩:=h p hp
    have hi:=ih _ (erase_ssubset hp) hl (fun q hq=>by
      have hq':=(mem_erase.mp hq).2
      exact ⟨(h _ hq').1,hm _ hq'⟩)
    refine le_trans ?_ (transfer h₀ hl hu (qpt B₀ ha hZ hz hl hm))
    have hd:logs S=logs (S.erase p)+log (qm p)/qm p:=
      (sum_erase_add S (fun q=>log (qm q)/qm q) hp).symm
    rw [←sum_erase_add S _ hp,hd,add_div,div_right_comm _ (qm p),
      div_self (h₀.trans_le hl).ne']
    linarith
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,logs,sum_empty,zero_div,zero_add,
    ←show gain Z Z=0 by simp [gain,h₀.ne']]
  simpa only [zero_div,zero_add] using
    transfer h₀ (le_refl Z) hY (K:=0) (by positivity)
def qhw (F:qb) (H:ℝ):=qcu F (height F H)
lemma mertens (hd:log |(NumberField.discr F.K:ℝ)| ≤ H)
  (hZ:1≤ Z) (hz:qhw F H≤ Z) (hY:Z≤ Y)
  (h : ∀ p∈I₀,Z≤ log (qm p)∧log (qm p)≤ Y) :
  ∑ p∈I₀,1/qm p≤ log (Y/Z)+13:=by
 obtain ⟨B₀⟩:=frame hd
 have hH:=(qbV _).trans hd
 have ha:0≤ height F H:=by unfold height; positivity
 refine (qst B₀ ha hZ hz hY h).trans ?_
 have h₁:0 < Z:=by positivity
 have h₂:=h₁.trans_le hY
 have hs:=Real.le_sqrt_of_sq_le (show (1:ℝ)^2≤ Z by simpa)
 have he:logs I₀/Y≤6:=by
  rw [div_le_iff₀ h₂]
  have ht:=qpt B₀ ha hZ hz hY (fun p hp=>(h _ hp).2)
  have hg:=hs.trans (Real.sqrt_le_sqrt hY)
  nlinarith only [ht,hY,hg,Real.sq_sqrt h₂.le]
 have hf:1 / √Z≤1:=(div_le_iff₀ (by positivity:0 < √Z)).mpr (by simpa)
 unfold gain
 rw [mul_sub (3*Z),mul_assoc (3:ℝ),mul_one_div_cancel h₁.ne']
 linarith only [he,hf,show 0≤3*Z*(1/Y) by positivity,show 0≤1/√Y by positivity]
end jq
namespace qn
open scoped IntermediateField
variable (F)
def bar:F.K ≃ₐ[ℚ] F.K:=
 (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective).toRatAlgEquiv
def qB:=bar F≠1
end qn
namespace qn
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I:Ideal (𝓞 L₀)}
def logN (I:Ideal (𝓞 L₀)):=log (Ideal.absNorm I)
def delta (K:Type) [Field K] [NumberField K]:=log |(NumberField.discr K:ℝ)|
def deg (K:Type) [Field K] [NumberField K]:ℝ:=Module.finrank ℚ K
lemma jY (K:Type) [Field K] [NumberField K]:0 < deg K:=by
 unfold deg
 exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
end qn
namespace qn
open scoped IntermediateField
variable {v₀:𝓞 F.K}
lemma qad (hz:v₀≠0):F.flip v₀≠0:=F.flip.map_ne_zero_iff.mpr hz
def Spins (z:𝓞 F.K) (u:ℂ):Prop:=F.evalC z=u*F.evalC (F.flip z)
namespace vc
abbrev Id (K:Type) [Field K]:=K →+* ℂ
end vc
namespace vc
variable {S₀:Finset (𝓞 L₀)} {I:Ideal (𝓞 L₀)} {f:Id L₀→ℝ}
def qbR (I:Ideal (𝓞 L₀)) (S₀:Finset (𝓞 L₀)) (f:Id L₀→ℝ):=
 ∀ x∈S₀,x∈I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)
lemma qgS (hi:I≠0) (hs:qbR I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (hl:deg L₀*delta L₀/2≤ X) :
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):=by
 exact (Fact.out:qco) L₀ I S₀ f X hi hs hx hl
end vc
end qn
end qa.qd
end
section
open NumberField
namespace qa.qe
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
lemma qea {J:NZ K} {I:Ideal (𝓞 K)} (hd:I ∣ J.val) :
  (Ideal.absNorm I:ℝ)≤ sizeI J:=
 Nat.cast_le.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
  (map_dvd Ideal.absNorm hd))
lemma qlN (J:NZ K) (p:Place K) :
  (ord p J.val:ℝ)*Real.log (qm p)≤ Real.log (sizeI J):=by
 have hh:=qea (J:=J) (pow_multiplicity_dvd p.asIdeal J.val)
 rw [map_pow,Nat.cast_pow] at hh
 rw [←Real.log_pow]
 exact Real.log_le_log (pow_pos (jb _) _) hh
def large (J:NZ K) (Y:ℝ):=(places K (sizeI J)).filter
 (fun p=>Y < Real.log (qm p)∧p.asIdeal ∣ J.val)
lemma qcY {p:Place K} {J:NZ K} {Y:ℝ} :
  p∈large J Y ↔ Y < Real.log (qm p)∧p.asIdeal ∣ J.val:=by
 rw [large,mem_filter,qaH]
 exact ⟨And.right,fun h=>⟨qea h.2,h⟩⟩
end qa.qe
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P Q V U A B:Finset ℂ} {D E:Finset qf} {S:Finset qj} {g:qc} {x y p t z:ℂ} {s:qf} {c:qj} {C H J X Y K:ℝ} {k m n r:ℕ} {F:qb}
variable {u v:ℂ} {a b d e h δ T:ℝ} {i j:ℕ} {G:qb}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace qn
open scoped IntermediateField
namespace qs
variable {P₀:Finset (Place L₀)} {p₀:Place L₀} {A₀:Finset (Ideal (𝓞 L₀))} {I J':Ideal (𝓞 L₀)}
def ja (P₀:Finset (Place L₀)) (I:Ideal (𝓞 L₀)):Prop:=
 I≠0 ∧ ∀ p:Place L₀,p.asIdeal ∣ I→ p∈P₀
lemma ja.vanish (hi:ja P₀ I) (hp:p₀ ∉ P₀) :
  ord p₀ I=0:=multiplicity_eq_zero.mpr (mt (hi.2 _) hp)
lemma ja.fact (hi:ja P₀ I) : ∏ p∈P₀,p.asIdeal^ord p I=I:=by
 refine Eq.trans (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi.1)
 intro p hp
 by_contra hn
 exact hp (by simp only [hi.vanish hn,pow_zero])
lemma ja.cost (hi:ja P₀ I) :
  logN I = ∑ p∈P₀,(ord p I:ℝ)*log (qm p):=by
 have he:=congrArg (fun J:Ideal (𝓞 L₀)=>(Ideal.absNorm J:ℝ)) hi.fact
 simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
 rw [logN,←he,log_prod]
 ·simp only [log_pow,qm]
 exact fun p _=>pow_ne_zero _ (jb p).ne'
lemma ja.restr (hi:ja P₀ I) (hj:ja P₀ J')
  (he : ∀ p∈P₀,ord p I=ord p J'):I=J':=by
 rw [←hi.fact,←hj.fact]
 exact prod_congr rfl fun p hp=>by rw [he p hp]
set_option maxHeartbeats 1600000 in
lemma euler (h : ∀ I∈A₀,ja P₀ I) (f:Place L₀→ℕ→ℝ)
  (hf : ∀ p i,0≤ f p i) (g:Place L₀→ℝ) (hg : ∀ p∈P₀,
    ∀ k, ∑ i∈range k,f p i≤ g p) :
  ∑ I∈A₀, ∏ p∈P₀,f p (ord p I) ≤ ∏ p∈P₀,g p:=by
 let K:=A₀.sup fun I=>P₀.sup fun p=>ord p I
 let tag (I:Ideal (𝓞 L₀)) (p:P₀):=ord p.val I
 have ht:Set.InjOn tag A₀:=by
  intro I hi J hj e
  exact (h I hi).restr (h J hj) fun p hp=>congrFun e ⟨p,hp⟩
 let weight (c:P₀→ℕ):=∏ p,f p.val (c p)
 have he : ∑ I∈A₀, ∏ p∈P₀,f p (ord p I) = ∑ c∈A₀.image tag,weight c:=by
  rw [sum_image ht]
  exact sum_congr rfl fun I _=>prod_attach P₀ (fun p=>f p (ord p I)) |>.symm
 rw [he, ←prod_attach P₀ g]
 have hs:A₀.image tag⊆Fintype.piFinset (fun _:P₀=>range (K+1)):=by
  intro c hc
  obtain ⟨I,hi,rfl⟩:=mem_image.mp hc
  apply Fintype.mem_piFinset.mpr
  intro p
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((Finset.le_sup (f:=fun q=>ord q I) p.property).trans (Finset.le_sup (f:=fun J=>P₀.sup fun q=>ord q J) hi)))
 refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>prod_nonneg fun _ _=>hf _ _)).trans ?_
 have hprod:=prod_univ_sum (fun _:P₀=>range (K+1)) (fun p i=>f p.val i)
 rw [←hprod]
 exact prod_le_prod (fun _ _=>sum_nonneg fun _ _=>hf _ _) (fun p _=>hg _ p.property _)
def debt (a:ℝ) (p:Place L₀):=1/(exp (a*log (qm p))-1)
lemma qaC (p:Place L₀):1/2≤ log (qm p):=
 (show 1/2≤ log (2:ℝ) by linarith [log_two_gt_d9]).trans
  (log_le_log (by norm_num) (qbM p))
lemma qkb (hs : ∀ I∈A₀,ja P₀ I) (ha:0 < a) :
  ∑ I∈A₀,exp (-a*logN I)≤ exp (∑ p∈P₀,debt a p):=by
 let f (p:Place L₀) (j:ℕ):=exp (-(a*log (qm p)))^j
 have hg : ∀ p∈P₀, ∀ k, ∑ i∈range k,f p i≤ exp (debt a p):=
  fun p _ k=>qpf (mul_pos ha (Real.log_pos (qag p))) k
 rw [exp_sum]
 refine le_trans ?_ (euler hs f (fun _ _=>pow_nonneg (exp_pos _).le _) _ hg)
 refine sum_le_sum fun I hI=>le_of_eq ?_
 rw [(hs I hI).cost,Finset.mul_sum,exp_sum]
 exact prod_congr rfl fun p _=>by unfold f; rw [←exp_nat_mul]; congr 1; ring
lemma qhx (hs : ∀ I∈A₀,ja P₀ I) (ha:0 < a)
  (hx : ∀ I∈A₀,logN I≤ X) :
  (A₀.card:ℝ)≤ exp (a*X + ∑ p∈P₀,debt a p):=by
 rw [exp_add]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (qkb hs ha) (exp_pos _).le)
 rw [Finset.mul_sum]
 calc
  _ = ∑ _∈A₀,(1:ℝ):=by simp
  _≤_:=sum_le_sum fun I hi=>by
    rw [←exp_add]
    exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (hx I hi) ha.le])
end qs
namespace qs
variable {P₀:Finset (Place L₀)} {A₀:Finset (Ideal (𝓞 L₀))} {I:Ideal (𝓞 L₀)}
open qa.qu
lemma qkx (h : ∀ p∈P₀,Y≤ log (prime p)∧log (prime p)≤2*Y)
  (hy:0≤ Y) : ∑ p∈P₀,(prime p:ℝ)⁻¹≤4*deg L₀:=by
 refine (jx.qaf P₀).weight (jY L₀).le (one_le_exp hy)
  (fun p _=>natPrime p) fun p hp => ?_
 have h0:(0:ℝ) < prime p:=by exact_mod_cast (natPrime p).pos
 rw [sq,←exp_add,←two_mul]
 exact ⟨(le_log_iff_exp_le h0).mp (h p hp).1,(log_le_iff_le_exp h0).mp (h p hp).2⟩
lemma qnF (n:ℕ) (h : ∀ p∈P₀,log (prime p)≤(1/2)*2^n) :
  ∑ p∈P₀,(prime p:ℝ)⁻¹≤ n*(4*deg L₀):=by
 induction n generalizing P₀ with
 | zero =>
  have he:P₀ = ∅:=eq_empty_of_forall_notMem (fun p hp=>by
    have ht:=log_le_log (show (0:ℝ) < 2 by norm_num)
      (show (2:ℝ)≤ prime p by exact_mod_cast (natPrime p).two_le)
    linarith [h p hp,log_two_gt_d9])
  simp [he]
 | succ n ih =>
  rw [←sum_filter_add_sum_filter_not P₀ (fun p=>log (prime p)≤(1/2)*2^n),
    Nat.cast_succ,add_mul,one_mul]
  refine add_le_add (ih (fun p hp=>(mem_filter.mp hp).2))
    (qkx (Y:=(1/2)*2^n) ?_ (by positivity))
  intro p hp
  obtain ⟨hp,he⟩:=mem_filter.mp hp
  refine ⟨(lt_of_not_ge he).le,?_⟩
  rw [pow_succ] at h
  linarith [h p hp]
lemma qdh (hx:0≤ X) (h : ∀ p∈P₀,log (prime p)≤ X) :
  ∑ p∈P₀,(prime p:ℝ)⁻¹≤(12+8*log (X+1))*deg L₀:=by
 have hl:0≤ log (X+1):=log_nonneg (by linarith)
 let n:=⌈2*(1+log (X+1))⌉₊
 have hn:2*(1+log (X+1))≤ n:=Nat.le_ceil _
 have hn':(n:ℝ)≤2*(1+log (X+1))+1:=(Nat.ceil_lt_add_one (by positivity)).le
 have he:X≤1/2*2^n:=by
  have ht:log 2+log (X+1)≤ n*log 2:=by
    nlinarith [log_two_gt_d9,log_two_lt_d9]
  apply_fun Real.exp at ht using exp_monotone
  rw [exp_add,exp_nat_mul,exp_log (by norm_num:(0:ℝ) < 2),exp_log (by positivity)] at ht
  linarith only [ht]
 refine (qnF n (fun p hp=>(h p hp).trans he)).trans ?_
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_right (by linarith) (jY _).le
lemma qR (p:Place L₀):(0:ℝ) < prime p:=by exact_mod_cast (natPrime p).pos
lemma qaK (p:Place L₀):(prime p:ℝ)≤ qm p:=
 Nat.cast_le.mpr (jx.qbF p)
lemma qjb (p:Place L₀):debt 1 p≤2*(prime p:ℝ)⁻¹:=by
 rw [debt,one_mul,exp_log (jb _),←div_eq_mul_inv,div_le_div_iff₀
  (sub_pos.mpr (qag _)) (qR p)]
 linarith only [qaK p,qbM p]
def bonus (K:Type) [Field K] [NumberField K] (X:ℝ):=(24+16*log (X+1))*deg K
lemma qdQ (hx:0≤ X) (h : ∀ I∈A₀,I≠0∧logN I≤ X) :
  (A₀.card:ℝ)≤ exp (X+bonus L₀ X):=by
 let B₀:=places L₀ (exp X)
 have hs (I) (hi:I∈A₀):ja B₀ I:=by
  obtain ⟨hne,ht⟩:=h I hi
  refine ⟨hne,fun p hp=>qaH.mpr ?_⟩
  rw [←log_le_iff_le_exp (jb _)]
  exact (log_le_log (jb p) (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (qaZ hne)) (map_dvd Ideal.absNorm hp)))).trans ht
 refine (qhx hs one_pos (fun I hi=>(h I hi).2)).trans (exp_le_exp.mpr ?_)
 rw [one_mul]
 apply add_le_add_right
 have ht:=qdh (P₀:=B₀) hx (fun p hp =>
  (log_le_iff_le_exp (qR p)).mpr ((qaK p).trans (qaH.mp hp)))
 refine (sum_le_sum (s:=B₀) (fun p _=>qjb p)).trans ?_
 rw [←Finset.mul_sum,bonus]
 linarith only [ht]
end qs
end qn
namespace qn
open scoped IntermediateField
variable {v₀:𝓞 F.K}
open qs
lemma qay (hv:v₀≠0):F.evalC v₀≠0:=
 fun h=>hv (F.qax (h.trans (map_zero _).symm))
end qn
namespace qn
open scoped IntermediateField
variable {v₀:𝓞 F.K}
open qa.qu
variable {p₀:Place F.K} {T₀:Finset (Place F.K)} {w₀:𝓞 F.K}
lemma nonfix (h:qB F) : ∃ z∈F.K,z≠conj z:=by
 by_contra! hf
 exact h (AlgEquiv.ext fun z=>Subtype.ext (hf z z.property).symm)
lemma hilbert (h:qB F) (hu:u∈F.K) (hn : ‖u‖ = 1) :
  ∃ z∈F.K,z≠0∧z=u*conj z:=by
 by_cases he:u = -1
 ·obtain ⟨z,hz,hz'⟩:=nonfix h
  refine ⟨z - conj z,F.K.sub_mem hz (F.stable _ hz),sub_ne_zero.mpr hz',?_⟩
  rw [he,map_sub,Complex.conj_conj]
  ring
 refine ⟨u+1,F.K.add_mem hu F.K.one_mem,fun hz=>he (eq_neg_of_add_eq_zero_left hz),?_⟩
 rw [map_add,map_one,mul_add,qpy hn,mul_one,add_comm]
lemma qku (h:z∈F.K) :
  ∃ x y:𝓞 F.K,y≠0∧F.evalC x=z*F.evalC y:=by
 obtain ⟨x,y,hy,he⟩:=IsFractionRing.div_surjective (𝓞 F.K) (pick F z)
 have hn:=mem_nonZeroDivisors_iff_ne_zero.mp hy
 refine ⟨x,y,hn,?_⟩
 have hh:F.evalC x/F.evalC y=z:=by
  change F.K.subtype ((x:F.K)/(y:F.K))=_
  rw [show (x:F.K)/(y:F.K)=pick F z from he]
  exact qD h
 exact (div_eq_iff (qay hn)).mp hh
lemma qhs (h:qB F) (hu:u∈F.K) (hn : ‖u‖ = 1) :
  ∃ z:𝓞 F.K,z≠0∧Spins z u:=by
 obtain ⟨z,hz,hz',he⟩:=hilbert h hu hn
 obtain ⟨x,y,hy,hxy⟩:=qku hz
 have hx:x≠0:=by
  rintro rfl
  exact (mul_ne_zero hz' (qay hy)) (hxy.symm.trans (map_zero _))
 refine ⟨x*F.flip y,mul_ne_zero hx (qad hy),?_⟩
 rw [Spins,map_mul F.flip,F.qbW,map_mul,map_mul,qb.qbs,
  qb.qbs,hxy,map_mul]
 calc
  _=u*conj z*F.evalC y*conj (F.evalC y):=by rw [←he]
  _=_:=by ring
def step (F:qb) (u:ℂ) (p:Place F.K):ℤ := -(rates F u p).log
lemma qci (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0) :
  step F u p₀=step F v p₀ ↔ rates F u p₀=rates F v p₀:=by
 rw [step,step,neg_inj]
 exact ⟨fun he=>by rw [←WithZero.exp_log (jE hu hu' p₀),he,WithZero.exp_log
  (jE hv hv' p₀)],fun he=>by rw [he]⟩
lemma qcj (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0) (p:Place F.K) :
  step F (u*v) p=step F u p+step F v p:=by
 have he:rates F (u*v) p=rates F u p*rates F v p:=by
  rw [rates,qbb hu hv,map_mul]; rfl
 rw [step,step,step,he,WithZero.log_mul (jE hu hu' p) (jE hv hv' p),neg_add]
lemma qdw (hz:v₀≠0) (p:Place F.K) :
  step F (F.evalC v₀) p=(ord p (qh v₀):ℤ):=by
 have he:pick F (F.evalC v₀)=(v₀:F.K):=
  Subtype.ext (qD (show F.evalC v₀∈F.K from (v₀:F.K).property))
 unfold step rates
 rw [he]
 change -(p.valuation F.K (algebraMap (𝓞 F.K) F.K v₀)).log=_
 rw [p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hz,
  WithZero.log_exp,neg_neg]; rfl
lemma qnK (hu:u∈F.K) (hu':u≠0) (hx:v₀≠0)
  (he:F.evalC w₀=u*F.evalC v₀) (p:Place F.K) :
  step F u p=(ord p (qh w₀):ℤ) - ord p (qh v₀):=by
 have hw:w₀≠0:=by
  intro h
  exact (mul_ne_zero hu' (qay hx)) (he.symm.trans (by rw [h,map_zero]))
 rw [←qdw hw,he,qcj hu (show F.evalC v₀∈F.K from (v₀:F.K).property) hu' (qay hx),qdw hx,add_sub_cancel_right]
lemma qfJ (hz:v₀≠0) (p:Place F.K) :
  ord p (qh (F.flip v₀))=ord (F.mirror.act p) (qh v₀):=by
 have ht:=qlQ F.flip (mapped F.flip p) hz
 rw [qfA F.qbW] at ht
 exact ht
lemma qec (hu:u∈F.K) (hn : ‖u‖ = 1) (hz:v₀≠0) (he:Spins v₀ u)
  (p:Place F.K) :
  step F u p=(ord p (qh v₀):ℤ) - ord (F.mirror.act p) (qh v₀):=by
 rw [qnK hu (qI hn) (qad hz) he p,qfJ hz]
lemma qbe (h:qB F) (hu:u∈F.K) (hn : ‖u‖ = 1)
  (p:Place F.K):step F u (F.mirror.act p) = -step F u p:=by
 obtain ⟨z,hz,he⟩:=qhs h hu hn
 rw [qec hu hn hz he,qec hu hn hz he,F.mirror.inv]
 ring
lemma qlO (p q:Place L₀) :
  ord p q.asIdeal=if p=q then 1 else 0:=by
 by_cases h:p=q
 ·rw [if_pos h,h,ord,multiplicity_self]
 rw [if_neg h,ord,multiplicity_eq_zero]
 exact fun hd=>p.prime.not_isUnit ((p.isCoprime_of_ne q h).isUnit_of_dvd hd)
lemma qfK (p:Place L₀):ord p 1=0:=
 multiplicity_eq_zero.mpr fun h=>p.prime.not_isUnit (isUnit_of_dvd_one h)
lemma qfL {I:Ideal (𝓞 L₀)} (hi:I≠0) (p:Place L₀) (n:ℕ) :
  ord p (I ^ n)=n*ord p I:=by
 induction n with
 | zero=>rw [pow_zero,qfK,zero_mul]
 | succ n ih =>
  rw [pow_succ,vu _ (pow_ne_zero n hi) hi,ih,Nat.succ_mul]
lemma qlP {α:Type} {A₀:Finset α} {f:α→ Ideal (𝓞 L₀)}
  (hf : ∀ i∈A₀,f i≠0) (p:Place L₀) :
  ord p (∏ i∈A₀,f i) = ∑ i∈A₀,ord p (f i):=by
 induction A₀ using Finset.induction_on with
 | empty=>rw [prod_empty,qfK,sum_empty]
 | @insert a s ha ih =>
  rw [forall_mem_insert] at hf
  rw [prod_insert ha,sum_insert ha,vu _ hf.1 (prod_ne_zero_iff.mpr hf.2),ih hf.2]
lemma qhe (p:Place L₀) (A₀:Finset (Place L₀)) (f:Place L₀→ℕ) :
  ord p (∏ q∈A₀,q.asIdeal^f q)=if p∈A₀ then f p else 0:=by
 rw [qlP (fun q _=>pow_ne_zero _ q.prime.ne_zero)]
 simp only [qfL (IsDedekindDomain.HeightOneSpectrum.prime _).ne_zero,qlO,
  mul_ite,mul_one,mul_zero,sum_ite_eq]
def factors (S:Finset (Place L₀)):=∏ p∈S,p.asIdeal
def price (S:Finset (Place L₀)):=∑ p∈S,log (qm p)
lemma qaX (S:Finset (Place L₀)):factors S≠0:=
 prod_ne_zero_iff.mpr fun p _=>p.prime.ne_zero
lemma qdW (S:Finset (Place L₀)):logN (factors S)=price S:=by
 rw [logN,factors,map_prod,Nat.cast_prod]
 exact log_prod fun p _=>(jb p).ne'
def barred (F:qb) (S:Finset (Place F.K)):=S ∪ S.image F.mirror.act
lemma qgQ (S:Finset (Place F.K)):(barred F S).card≤2*S.card:=
 (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl card_image_le)
lemma qoK (h:p₀∈barred F T₀):F.mirror.act p₀∈barred F T₀:=by
 rcases mem_union.mp h with h|h
 ·exact mem_union_right _ (mem_image_of_mem _ h)
 obtain ⟨q,hq,rfl⟩:=mem_image.mp h
 rw [F.mirror.inv]; exact mem_union_left _ hq
end qn
namespace qn
open scoped IntermediateField
open qa.qu
variable {T₀:Finset (Place F.K)}
lemma qdX (T₀:Finset (Place L₀)):0≤ price T₀:=
 sum_nonneg fun p _=>(Real.log_pos (qag p)).le
end qn
namespace qk
open qa.qr
variable {α ι₀:Type} {A₀:AddSubgroup ℂ} {Q₀:Finset ι₀} {Ξ Ψ:ℂ→ℂ} {W₀:ι₀→ℝ} {f₀:ι₀→ℂ→ℂ}
structure Phase (A:AddSubgroup ℂ) (φ:ℂ→ℂ):Prop where
 unit : ∀ z, ‖φ z‖ = 1
 add : ∀ x∈A, ∀ y∈A,φ (x+y)=φ x*φ y
def corr {α:Type} (G:Finset α) (f g:α→ℂ):=
 ∑ x∈G,f x*conj (g x)
lemma qiS {f g:α→ℂ} (G:Finset α) :
  ‖corr G f g‖ = ‖corr G g f‖:=by
 rw [←Complex.norm_conj (corr G f g)]
 simp only [corr,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
def ji (Q:Finset ι₀) (W:ι₀→ℝ) (a:ι₀→ℂ):=
 ∑ i∈Q,W i * ‖a i‖^2
def blend (Q:Finset ι₀) (W:ι₀→ℝ) (a:ι₀→ℂ) (f:ι₀→α→ℂ) (x:α):=
 ∑ i∈Q,W i*a i*f i x
lemma schur {T:Finset α} {f:ι₀→α→ℂ} (hw : ∀ i∈Q₀,0≤ W₀ i)
  (hr : ∀ i∈Q₀, ∑ j∈Q₀,W₀ j * ‖corr T (f i) (f j)‖ ≤ C) (a:ι₀→ℂ) :
  ∑ x∈T, ‖blend Q₀ W₀ a f x‖^2≤ C*ji Q₀ W₀ a:=by
 have he:=Beat.qhb Q₀ T (fun x i=>f i x) (fun i=>(W₀ i:ℂ)*a i)
 unfold blend
 rw [←abs_of_nonneg (by positivity:0 ≤ ∑ x∈T, ‖∑ i∈Q₀,(W₀ i:ℂ)*a i*f i x‖^2),
  ←Real.norm_eq_abs,←Complex.norm_real,he]
 refine (norm_sum_le ..).trans (le_trans ?_ (qpL (K:=fun i j => ‖corr T (f i) (f j)‖)
  hw (fun _ _ _ _=>norm_nonneg _) (fun _ _ _ _=>qiS _) hr (fun i => ‖a i‖)))
 refine sum_le_sum fun i hi=>(norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
 simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (hw i hi),
  Real.norm_of_nonneg (hw j hj)]
 exact le_rfl
lemma Phase.zero (h:Phase A₀ Ξ):Ξ 0=1:=by
 have ht:=h.add _ A₀.zero_mem _ A₀.zero_mem
 rw [zero_add] at ht
 exact (mul_left_cancel₀ (show Ξ 0≠0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
  (ht.symm.trans (mul_one _).symm))
lemma Phase.pairs (h:Phase A₀ Ξ) (h':Phase A₀ Ψ) :
  Phase A₀ (fun z=>Ξ z*conj (Ψ z)):=
 ⟨fun z=>by simp only [norm_mul,Complex.norm_conj,h.unit,h'.unit,one_mul],
  fun x hx y hy=>by rw [h.add x hx y hy,h'.add x hx y hy,map_mul]; ring⟩
def walk (t:Fin m→ B):=∑ i,(t i).val
lemma qoz (t:Fin m→ B):walk t∈m • B:=
 mem_nsmul.mpr ⟨t,List.sum_ofFn⟩
lemma qoy (hb : ∀ z∈B,z∈A₀) (t:Fin m→ B) :
  walk t∈A₀:=A₀.sum_mem fun i _=>hb _ (t i).property
lemma Phase.sum (h:Phase A₀ Ξ) {T:Finset α} {f:α→ℂ}
  (hf : ∀ i∈T,f i∈A₀) :
  Ξ (∑ i∈T,f i) = ∏ i∈T,Ξ (f i):=by
 induction T using Finset.induction_on with
 | empty=>simp [h.zero]
 | @insert i s hi ih =>
  rw [forall_mem_insert] at hf
  rw [sum_insert hi,prod_insert hi,h.add _ hf.1 _ (A₀.sum_mem hf.2),ih hf.2]
lemma qoA (m:ℕ) (h:Phase A₀ Ξ) (hb : ∀ z∈B,z∈A₀) (hy:y∈A₀) :
  ∑ t:Fin m→ B,Ξ (y+walk t)=Ξ y*(∑ z∈B,Ξ z)^m:=by
 have he (t:Fin m→ B):Ξ (y+walk t)=Ξ y * ∏ i,Ξ (t i).val:=by
  rw [h.add _ hy _ (qoy hb t),walk,h.sum (fun i _=>hb _ (t i).property)]
 simp_rw [he]
 rw [←Finset.mul_sum,←Fintype.prod_sum (fun _:Fin m=>fun t:B=>Ξ t.val),
  prod_const,card_univ,Fintype.card_fin,sum_coe_sort]
lemma qox (m:ℕ) (h:Phase A₀ Ξ) (h':Phase A₀ Ψ)
  (hb : ∀ z∈B,z∈A₀) (hy:y∈A₀) :
  ‖corr (univ:Finset (Fin m→ B)) (fun t=>Ξ (y+walk t)) (fun t=>Ψ (y+walk t))‖ =
    ‖corr B Ξ Ψ‖^m:=by
 have he:=qoA m (h.pairs h') hb hy
 simp only [corr,he,norm_mul,norm_pow,Complex.norm_conj,h.unit,h'.unit,one_mul]
def qam (P:Finset ℂ) (Q₀:Finset ι₀) (W₀:ι₀→ℝ)
  (f:ι₀→ℂ→ℂ) (C:ℝ):=
 ∀ a, ∑ x∈P, ‖blend Q₀ W₀ a f x‖^2≤ C*ji Q₀ W₀ a
def qcs (B:Finset ℂ) (Q₀:Finset ι₀) (W₀:ι₀→ℝ) (f:ι₀→ℂ→ℂ)
  (m:ℕ) (C:ℝ):=
 ∀ i∈Q₀, ∑ j∈Q₀,W₀ j*(‖corr B (f i) (f j)‖ / B.card)^m≤ C
lemma qjV (t:Fin m→ B) (f:ℂ→ℝ) (hf : ∀ x,0≤ f x) (P:Finset ℂ) :
  ∑ x∈P,f x ≤ ∑ y∈P - m • B,f (y+walk t):=by
 let g (x:ℂ):=x - walk t
 have h:P.image g⊆P - m • B:=by
  exact image_subset_iff.mpr (fun x hx=>sub_mem_sub hx (qoz t))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _=>hf _))
 rw [sum_image (show Set.InjOn g ↑P from fun _ _ _ _ h=>sub_left_inj.mp h)]
 simp [g]
set_option maxHeartbeats 1600000 in
lemma qcs.lift (h:qcs B Q₀ W₀ f₀ m C)
  (hw : ∀ i∈Q₀,0≤ W₀ i) (he : ∀ i∈Q₀,Phase A₀ (f₀ i))
  (hn:B.Nonempty) (hb : ∀ z∈B,z∈A₀) (hp : ∀ z∈P,z∈A₀) :
  qam P Q₀ W₀ f₀ ((P - m • B).card*C):=by
 have ht:(0:ℝ) < B.card:=by exact_mod_cast card_pos.mpr hn
 intro a
 let T:=(univ:Finset (Fin m→ B))
 let D:=P - m • B
 let g x:=‖blend Q₀ W₀ a f₀ x‖^2
 have hg : ∀ x,0≤ g x:=fun _=>sq_nonneg _
 have hc (y) (hy:y∈D) :
    ∑ t∈T,g (y+walk t)≤(C*(B.card:ℝ)^m)*ji Q₀ W₀ a:=by
  obtain ⟨x,hx,z,hz,rfl⟩:=mem_sub.mp hy
  have hs:=A₀.sub_mem (hp _ hx) (qbX hb hz)
  refine schur (f:=fun i t=>f₀ i (x-z+walk t)) hw ?_ a
  intro i hi
  have hmul:=mul_le_mul_of_nonneg_right (h i hi) (pow_nonneg ht.le m)
  rw [Finset.sum_mul] at hmul
  refine le_trans ?_ hmul
  refine sum_le_sum fun j hj => ?_
  rw [qox m (he _ hi) (he _ hj) hb hs,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
 apply le_of_mul_le_mul_left _ (pow_pos ht m)
 change (B.card:ℝ)^m*(∑ x∈P,g x)≤_
 calc
  _ = ∑ _∈T, ∑ x∈P,g x:=by
    simp [T,nsmul_eq_mul]
  _ ≤ ∑ t∈T, ∑ y∈D,g (y+walk t):=sum_le_sum fun t _=>qjV t g hg P
  _≤_:=by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ hc).trans_eq ?_
    rw [nsmul_eq_mul]; unfold D; ring
lemma ji.nonneg (hw : ∀ i∈Q₀,0≤ W₀ i) (a:ι₀→ℂ) :
  0≤ ji Q₀ W₀ a:=
 sum_nonneg fun i hi=>mul_nonneg (hw i hi) (sq_nonneg _)
lemma pairing {d:ℂ→ℂ}
  (a:ι₀→ℂ) (ha : ∀ i,a i=conj (∑ x∈V,d x*f₀ i x)) :
  ∑ x∈V,d x*blend Q₀ W₀ a f₀ x=(ji Q₀ W₀ a:ℂ):=by
 simp only [blend,Finset.mul_sum,ji,Complex.ofReal_sum]
 rw [sum_comm]
 refine sum_congr rfl fun i _ => ?_
 simp_rw [mul_left_comm (d _) ((W₀ i:ℂ)*a i)]
 rw [←Finset.mul_sum,ha,mul_assoc,mul_comm (conj _),Complex.mul_conj,
  Complex.normSq_eq_norm_sq,Complex.norm_conj,Complex.ofReal_mul]
set_option maxHeartbeats 1600000 in
lemma qam.dual (h:qam P Q₀ W₀ f₀ C)
  (hw : ∀ i∈Q₀,0≤ W₀ i) (hc:0≤ C) (hv:V⊆P) (d:ℂ→ℂ) :
  ∑ i∈Q₀,W₀ i * ‖∑ x∈V,d x*f₀ i x‖^2≤ C * ∑ x∈V, ‖d x‖^2:=by
 let a i:=conj (∑ x∈V,d x*f₀ i x)
 have hp:=pairing (V:=V) (W₀:=W₀) (Q₀:=Q₀) (f₀:=f₀) (d:=d) a (fun i=>rfl)
 have he:ji Q₀ W₀ a = ∑ i∈Q₀,W₀ i * ‖∑ x∈V,d x*f₀ i x‖^2:=by
  simp only [ji,a,Complex.norm_conj]
 have hn:=ji.nonneg hw a
 have hl:ji Q₀ W₀ a ≤ ∑ x∈V, ‖d x‖ * ‖blend Q₀ W₀ a f₀ x‖:=by
  rw [←Real.norm_of_nonneg hn,←Complex.norm_real,←hp]
  simpa only [norm_mul] using norm_sum_le V (fun x=>d x*blend Q₀ W₀ a f₀ x)
 rw [←he]
 by_cases hz:ji Q₀ W₀ a=0
 ·rw [hz]; positivity
 apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
 rw [←sq]
 refine (pow_le_pow_left₀ hn hl _).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
 rw [mul_comm C,mul_assoc]
 exact mul_le_mul_of_nonneg_left
  ((sum_le_sum_of_subset_of_nonneg hv (fun x _ _=>sq_nonneg _)).trans (h a))
  (sum_nonneg fun x _=>sq_nonneg _)
end qk
namespace qk
open qa.qr
variable {α:Type} {A₀:AddSubgroup ℂ} {Ξ Ψ:ℂ→ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ} {ψ:AddChar Γ ℂ}
def hits {α:Type} (r:ℂ→α) (V U:Finset ℂ):=
 (V ×ˢ U).filter fun z=>r z.1=r z.2
def q (Γ:Type) [Fintype Γ]:ℝ:=Fintype.card Γ
lemma qp (Γ:Type) [AddCommGroup Γ] [Fintype Γ]:0 < q Γ:=
 Nat.cast_pos.mpr Fintype.card_pos
def active (Γ:Type) [AddCommGroup Γ] [Fintype Γ]:=
 (univ:Finset (AddChar Γ ℂ)).erase 1
lemma qfc (x y:Γ) :
  ∑ ψ:AddChar Γ ℂ,ψ x*conj (ψ y)=if x=y then (q Γ:ℂ) else 0:=by
 simp_rw [←AddChar.map_neg_eq_conj, ←AddChar.map_add_eq_mul, ←sub_eq_add_neg]
 rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
 simp [q]
def coef (r:ℂ→Γ) (V:Finset ℂ) (ψ:AddChar Γ ℂ):=∑ x∈V,ψ (r x)
lemma qkj (r:ℂ→Γ) (V U:Finset ℂ) :
  ∑ ψ,coef r V ψ*conj (coef r U ψ)=((hits r V U).card:ℂ)*q Γ:=by
 simp only [coef,map_sum,Finset.sum_mul,Finset.mul_sum]
 rw [sum_comm]
 rw [hits,←sum_boole,Finset.sum_mul,sum_product]
 rw [sum_comm (s:=V) (t:=U)]
 refine sum_congr rfl fun y _ => ?_
 rw [sum_comm]
 simp_rw [qfc]
 simp
lemma qkg (r:ℂ→Γ) (V U:Finset ℂ) :
  |((hits r V U).card:ℝ) - V.card*U.card/q Γ| ≤
    ∑ ψ∈active Γ,(q Γ)⁻¹*((‖coef r V ψ‖^2 + ‖coef r U ψ‖^2)/2):=by
 have he:=qkj r V U
 rw [←sum_erase_add _ _ (mem_univ 1)] at he
 have h₁ (V):coef r V 1=(V.card:ℂ):=by simp [coef]
 rw [h₁,h₁,map_natCast] at he
 have hp:=qp Γ
 rw [←Finset.mul_sum,←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,
  Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
  Complex.ofReal_natCast]
 rw [←mul_div_cancel_right₀ ((hits r V U).card:ℂ) (Complex.ofReal_ne_zero.mpr hp.ne'),
  ←sub_div,←eq_sub_of_add_eq he,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
  div_eq_inv_mul]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 refine (norm_sum_le ..).trans (sum_le_sum fun ψ hψ => ?_)
 rw [norm_mul,Complex.norm_conj]
 linarith only [sq_nonneg (‖coef r V ψ‖ - ‖coef r U ψ‖)]
def tone (r:ℂ→Γ) (ψ:AddChar Γ ℂ) (x:ℂ):=ψ (r x)
def qv (A:AddSubgroup ℂ) (r:ℂ→Γ):Prop:=
 ∀ x∈A, ∀ y∈A,r (x+y)=r x+r y
lemma qv.phase (ha:qv A₀ r₀) (ψ:AddChar Γ ℂ):Phase A₀ (tone r₀ ψ):=
 ⟨fun _=>ψ.norm_apply _,fun x hx y hy=>by simp only [tone,ha _ hx _ hy,AddChar.map_add_eq_mul]⟩
lemma qjT (h:Phase A₀ Ξ) (r:ℂ→Γ) (B:Finset ℂ) :
  ∑ ψ, ‖corr B Ξ (tone r ψ)‖^2≤((hits r B B).card:ℝ)*q Γ:=by
 have he:=Beat.qhb B (univ:Finset (AddChar Γ ℂ)) (fun ψ x=>conj (ψ (r x))) Ξ
 simp only [starRingEnd_self_apply] at he
 rw [←abs_of_nonneg (by positivity:0 ≤ ∑ ψ, ‖corr B Ξ (tone r ψ)‖^2),←Real.norm_eq_abs,
  ←Complex.norm_real]
 unfold corr tone
 rw [he]
 refine (norm_sum_le ..).trans ?_
 rw [hits,←sum_boole,Finset.sum_mul,sum_product]
 refine sum_le_sum fun x _=>(norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
 simp only [show ∀ ψ:AddChar Γ ℂ,conj (ψ (r x))*ψ (r y)=ψ (r y)*conj (ψ (r x)) from fun _=>mul_comm _ _,qfc,norm_mul,Complex.norm_conj,h.unit,
  one_mul]
 by_cases hs:r x=r y <;> simp [hs,Ne.symm,Complex.norm_real,abs_of_pos (qp Γ)]
def overlap (B:Finset ℂ) (Ξ Ψ:ℂ→ℂ):=‖corr B Ξ Ψ‖ / B.card
lemma qfN (h:Phase A₀ Ξ) (h':Phase A₀ Ψ) (B:Finset ℂ) :
  overlap B Ξ Ψ≤1:=by
 apply div_le_one_of_le₀ _ (by positivity)
 refine (norm_sum_le ..).trans_eq ?_
 simp [h.unit,h'.unit]
lemma qdb (B:Finset ℂ) (Ξ Ψ:ℂ→ℂ):0≤ overlap B Ξ Ψ:=by
 unfold overlap; positivity
lemma qlT (h:Phase A₀ Ξ) (r:ℂ→Γ) (B:Finset ℂ) :
  ∑ ψ∈active Γ,(q Γ)⁻¹*overlap B Ξ (tone r ψ)^2 ≤
    ((hits r B B).card:ℝ)/(B.card:ℝ)^2:=by
 have hp:=qp Γ
 simp only [overlap,div_pow,←Finset.mul_sum,←Finset.sum_div]
 rw [←mul_div_assoc]
 refine div_le_div_of_nonneg_right ?_ (by positivity)
 rw [inv_mul_le_iff₀ hp,mul_comm (q Γ)]
 exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>sq_nonneg _)).trans
  (qjT h r B)
end qk
namespace qk
open qa.qr
variable {ι₀:Type} {A₀:AddSubgroup ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {ψ:AddChar Γ ℂ}
variable {Δ:ι₀→ Type} [∀ i,AddCommGroup (Δ i)] [∀ i,Fintype (Δ i)] {res: ∀ i,ℂ→Δ i} {I:Finset ι₀}
def vh (Δ:ι₀→ Type) [∀ i,AddCommGroup (Δ i)] [∀ i,Fintype (Δ i)] (I:Finset ι₀):=
 I.sigma fun i=>active (Δ i)
def weight (z:Σ i,AddChar (Δ i) ℂ):=(q (Δ z.1))⁻¹
def sound (r : ∀ i,ℂ→Δ i) (z:Σ i,AddChar (Δ i) ℂ):=tone (r z.1) z.2
lemma vb (z:Σ i,AddChar (Δ i) ℂ):0≤ weight z:=
 inv_nonneg.mpr (qp _).le
lemma qdv (ha : ∀ i∈I,qv A₀ (res i)) {z} (hz:z∈vh Δ I) :
  Phase A₀ (sound res z):=(ha _ (mem_sigma.mp hz).1).phase _
lemma qeU (hs:qam P (vh Δ I) weight (sound res) C)
  (hc:0≤ C) (hv:V⊆P) :
  ∑ i∈I, ∑ ψ∈active (Δ i),(q (Δ i))⁻¹ * ‖coef (res i) V ψ‖^2≤ C*V.card:=by
 have hh:=hs.dual (fun _ _=>vb _) hc hv (fun _=>1)
 simp only [vh,sum_sigma,weight,sound,tone,one_mul,norm_one,one_pow,sum_const,nsmul_one] at hh
 exact hh
def jZ (r:ℂ→Γ) (V U:Finset ℂ):ℝ:=
 |((hits r V U).card:ℝ) - V.card*U.card/q Γ|
lemma qjI (hs:qam P (vh Δ I) weight (sound res) C)
  (hc:0≤ C) (hv:V⊆P) (hu:U⊆P) :
  ∑ i∈I,jZ (res i) V U≤ C*P.card:=by
 refine (sum_le_sum fun i _=>qkg (res i) V U).trans ?_
 simp only [←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib]
 have hv':=(qeU hs hc hv).trans
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv)) hc)
 have hu':=(qeU hs hc hu).trans
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) hc)
 linarith only [hv',hu']
end qk
namespace qk
open qa.qr
variable {α:Type} {A₀:AddSubgroup ℂ} {Ξ:ℂ→ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ} {ψ:AddChar Γ ℂ}
def Rough (Γ:Type) [Fintype Γ] (n:ℕ):=
 ∀ m:ℕ,m ∣ Fintype.card Γ→1 < m→ n≤ m
lemma Rough.small (hr:Rough Γ n) {H:Finset Γ}
  (he:AddSubgroup.closure (H:Set Γ) ≠ ⊤):n*H.card≤ Fintype.card Γ:=by
 let L:=AddSubgroup.closure (H:Set Γ)
 have hd:L.index ∣ Fintype.card Γ:=by simpa using L.index_dvd_card
 have hn:=hr _ hd (Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  ⟨(Nat.pos_of_dvd_of_pos hd Fintype.card_pos).ne',mt AddSubgroup.index_eq_one.mp he⟩)
 let f : ↥H→ L:=fun x=>⟨x.val,AddSubgroup.subset_closure x.property⟩
 have hi:H.card≤ Nat.card L:=by
  have h:=Nat.card_le_card_of_injective f
    (fun a b h'=>Subtype.ext (congrArg (fun x:L=>x.val) h'))
  simpa using h
 have hm:=L.index_mul_card
 rw [Nat.card_eq_fintype_card (α:=Γ)] at hm
 exact (Nat.mul_le_mul hn hi).trans_eq hm
def arc (ψ:AddChar Γ ℂ) (δ:ℝ):=univ.filter fun x => ‖ψ x - 1‖ ≤ δ
lemma qbj {x:Γ} : x∈arc ψ δ ↔ ‖ψ x - 1‖ ≤ δ:=by simp [arc]
lemma qhP (ψ:AddChar Γ ℂ) (hd:0≤δ):(0:Γ)∈arc ψ δ:=by
 simpa [arc,AddChar.map_zero_eq_one]
lemma qhL (ψ:AddChar Γ ℂ) (δ:ℝ) : ∀ x∈arc ψ δ, -x∈arc ψ δ:=by
 intro x hx
 rw [qbj,AddChar.map_neg_eq_conj,←map_one (conj:ℂ →+* ℂ),←map_sub,Complex.norm_conj]
 exact qbj.mp hx
lemma qhO (ψ:AddChar Γ ℂ) (δ:ℝ) (m:ℕ) :
  ∀ x∈m • arc ψ δ, ‖ψ x-1‖ ≤ m*δ:=by
 induction m with
 | zero=>simp [AddChar.map_zero_eq_one]
 | succ m ih =>
  rw [succ_nsmul]
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ψ b) _).trans ?_
  rw [←qgO,add_sub_cancel_right,Nat.cast_succ,add_mul,one_mul]
  exact add_le_add (ih a ha) (qbj.mp hb)
lemma qhM (hp:ψ≠1) (hm:m*δ < 1):m • arc ψ δ≠univ:=by
 intro he
 have ho:=AddChar.sum_eq_zero_of_ne_one hp
 have hl:=qhO ψ δ m
 rw [he] at hl
 have hs:=(norm_sum_le univ (fun x=>ψ x - 1)).trans (sum_le_card_nsmul _ _ _ hl)
 simp [sum_sub_distrib,ho,nsmul_eq_mul] at hs
 exact (not_lt_of_ge hs) (mul_lt_of_lt_one_right (by positivity) hm)
lemma qhN (hr:Rough Γ n) (hp:ψ≠1) (hd:0≤δ) (hm:3*n*δ < 1) :
  n*(arc ψ δ).card≤ Fintype.card Γ:=by
 by_cases he:AddSubgroup.closure (arc ψ δ:Set Γ) = ⊤
 ·exact (grows (qhP _ hd) (qhL _ _) he
    (qhM hp (by push_cast; exact hm))).trans (card_le_univ _)
 exact hr.small he
def pop {α:Type} (r:ℂ→α) (V:Finset ℂ):ℝ:=(V.image r).card
lemma qbE (r:ℂ→α) (V:Finset ℂ):0≤ pop r V:=Nat.cast_nonneg _
lemma vw (r:ℂ→α) (hv:V.Nonempty):0 < pop r V:=
 Nat.cast_pos.mpr (card_pos.mpr (hv.image _))
lemma qdf (r:ℂ→Γ) (V:Finset ℂ):pop r V≤ q Γ:=
 Nat.cast_le.mpr (card_le_univ _)
lemma qdg (hs:V.image r₀=univ):pop r₀ V=q Γ:=by
 simp only [pop,hs,card_univ,q]
lemma qmi (r:ℂ→α) (hs:U⊆V):pop r U≤ pop r V:=
 Nat.cast_le.mpr (card_le_card (image_mono _ hs))
lemma qbc (ha:qv A₀ r₀) (hu : ∀ x∈U,x∈A₀)
  (hv : ∀ x∈V,x∈A₀) (hs:B⊆U) (he : ∀ x∈B, ∀ y∈B,r₀ x=r₀ y) :
  (B.card:ℝ)*pop r₀ V≤(U+V).card:=by
 obtain ⟨W,hw,hi,hf⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=r₀) (V:Set ℂ) (V.image r₀)
  (by rw [coe_image]; exact Set.surjOn_image ..)
 have hj:(B+W).card=B.card*W.card:=by
  apply card_add_iff.mpr
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨z,t⟩ ⟨hz,ht⟩ (h:x+y=z+t)
  have hl:r₀ x+r₀ y=r₀ z+r₀ t:=by
    rw [←ha _ (hu _ (hs hx)) _ (hv _ (hw hy)),h,
      ha _ (hu _ (hs hz)) _ (hv _ (hw ht))]
  rw [he _ hx _ hz] at hl
  have hy':=hi hy ht (add_left_cancel hl)
  exact Prod.ext (add_right_cancel (h.trans (congrArg (z+·) hy'.symm))) hy'
 unfold pop
 rw [←hf,card_image_of_injOn hi,←Nat.cast_mul,←hj]
 exact Nat.cast_le.mpr (card_le_card (add_subset_add hs hw))
lemma qmj (ha:qv A₀ r₀) (hu : ∀ x∈U,x∈A₀)
  (hv : ∀ x∈V,x∈A₀) (hn:U.Nonempty)
  (hc:((U+V).card:ℝ)≤ C*U.card) :
  pop r₀ V≤ C*pop r₀ U:=by
 have hp:=vw r₀ hn
 obtain ⟨B,hb,hh,he⟩:=qhm (f:=r₀) (J:=U.image r₀)
  (fun x hx=>mem_image_of_mem _ hx) hp le_rfl
  (by positivity:(0:ℝ)≤ U.card/pop r₀ U) (div_mul_cancel₀ _ hp.ne').le
 have hw:=(mul_le_mul_of_nonneg_right hh (qbE r₀ V)).trans
  ((qbc ha hu hv hb he).trans hc)
 rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hw
 apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hn):(0:ℝ) < U.card)
 exact hw.trans_eq (by ring)
lemma qfh (ha:qv A₀ r₀) (hu : ∀ x∈U,x∈A₀)
  (hv : ∀ x∈V,x∈A₀) (hs:B⊆U) (P:Finset ℂ) :
  ((hits r₀ B P).card:ℝ)*pop r₀ V≤ P.card*((U+V).card:ℝ):=by
 unfold hits
 rw [qhl B P (fun x y=>r₀ x=r₀ y),Finset.sum_mul,←nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun y _=>qbc ha hu hv ((filter_subset _ B).trans hs) ?_
 exact fun _ hx _ hy=>(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
def near (Ξ:ℂ→ℂ) (B:Finset ℂ) (δ:ℝ):=
 (B ×ˢ B).filter fun z => ‖Ξ z.1 - Ξ z.2‖ ≤ δ
lemma qhK (ha:qv A₀ r₀) (hb : ∀ x∈B,x∈A₀)
  (he:B.image r₀=univ) (hr:Rough Γ n)
  (hp:ψ≠1) (hd:0≤δ) (hm:3*n*δ < 1) (y:ℂ) :
  (n:ℝ)*(B.filter fun x => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ).card ≤
    (B+B).card:=by
 let L:=B.filter fun x => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ
 have hq:=qp Γ
 have h:(L.card:ℝ)≤((arc ψ δ).card:ℝ)*((B+B).card/q Γ):=by
  refine jt (f:=fun x=>r₀ x - r₀ y) (I:=arc ψ δ) ?_ le_rfl (by positivity) ?_
  · intro x hx
    rw [qbj,qgO]
    exact (mem_filter.mp hx).2
  intro U hu hi
  rw [le_div_iff₀ hq,←qdg he]
  exact qbc ha hb hb (hu.trans (filter_subset ..))
    fun x hx z hz=>sub_left_inj.mp (hi _ hx _ hz)
 have ht:(n:ℝ)*(arc ψ δ).card≤ q Γ:=by
  unfold q; exact_mod_cast qhN hr hp hd hm
 refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans ?_
 rw [←mul_assoc]
 exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (mul_div_cancel₀ _ hq.ne')
lemma qlA (ha:qv A₀ r₀) (hb : ∀ x∈B,x∈A₀)
  (he:B.image r₀=univ) (hr:Rough Γ n)
  (hp:ψ≠1) (hd:0≤δ) (hm:3*n*δ < 1) :
  (n:ℝ)*(near (tone r₀ ψ) B δ).card≤ B.card*((B+B).card:ℝ):=by
 unfold near
 rw [qhl B B (fun x y => ‖tone r₀ ψ x - tone r₀ ψ y‖ ≤ δ),Finset.mul_sum,
  ←nsmul_eq_mul,←sum_const]
 exact sum_le_sum fun y _=>qhK ha hb he hr hp hd hm y
end qk
namespace qk
open qa.qr
variable {α:Type} {A₀:AddSubgroup ℂ} {Ξ Ψ:ℂ→ℂ}
lemma qgv (h:Phase A₀ Ξ) (hu:U⊆V) :
  ‖(∑ x∈V,Ξ x) - ∑ x∈U,Ξ x‖ ≤ (V.card:ℝ) - U.card:=by
 rw [←eq_sub_of_add_eq (sum_sdiff (f:=Ξ) hu)]
 refine (norm_sum_le ..).trans_eq ?_
 simp [h.unit,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
lemma qmb (h:Phase A₀ Ξ) (hb : ∀ x∈B,x∈A₀) (hu:0∈U)
  (hy:y∈U) (hy':y∈A₀) :
  ‖Ξ y - 1‖ * ‖∑ x∈B,Ξ x‖ ≤ 2*(((B+U).card:ℝ) - B.card):=by
 have h₀:B⊆B+U:=fun x hx=>by simpa using add_mem_add hx hu
 let T:=B.image (fun x=>y+x)
 have hi:Set.InjOn (fun x=>y+x) (B:Set ℂ):=fun _ _ _ _ h=>add_left_cancel h
 have ht:T⊆B+U:=
  image_subset_iff.mpr fun x hx=>by rw [add_comm B]; exact Finset.add_mem_add hy hx
 have hm:Ξ y*(∑ x∈B,Ξ x) = ∑ x∈T,Ξ x:=by
  rw [Finset.mul_sum,sum_image hi]
  exact sum_congr rfl fun x hx=>(h.add y hy' x (hb x hx)).symm
 rw [←norm_mul,sub_mul,hm,one_mul,two_mul]
 refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x∈B+U,Ξ x) _).trans ?_
 rw [norm_sub_rev (∑ x∈T,_)]
 refine add_le_add ?_ (qgv h h₀)
 simpa only [T,card_image_of_injOn hi] using qgv h ht
lemma qit (h:Phase A₀ Ξ) (h':Phase A₀ Ψ)
  (hb : ∀ x∈B,x∈A₀) (hu:0∈U) (hy:y∈U) (hy':y∈A₀) :
  ‖Ξ y - Ψ y‖ * ‖corr B Ξ Ψ‖ ≤ 2*(((B+U).card:ℝ) - B.card):=by
 have he : ‖Ξ y - Ψ y‖ = ‖Ξ y*conj (Ψ y) - 1‖:=by
  rw [←mul_one ‖_‖,←h'.unit y,←Complex.norm_conj (Ψ y),←norm_mul,sub_mul,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,h'.unit,one_pow,Complex.ofReal_one]
 rw [he]
 exact qmb (h.pairs h') hb hu hy hy'
def jf (B U:Finset ℂ) (n:ℕ):=
 16*(n:ℝ)^2*(((B+U).card:ℝ) - B.card)≤ B.card
lemma jf.compare (hs:jf B U n) (hn:1≤(n:ℝ)) :
  ((B+U).card:ℝ)≤2*B.card:=by
 unfold jf at hs
 by_cases hh:(B.card:ℝ)≤(B+U).card
 ·have h:(1:ℝ)≤16*(n:ℝ)^2:=by nlinarith
  linarith only [hs,le_mul_of_one_le_left (sub_nonneg.mpr hh) h]
 linarith only [hh,Nat.cast_nonneg (α:=ℝ) B.card]
lemma qiu (hs:jf B U n) (hn:1≤(n:ℝ))
  (hb : ∀ x∈B,x∈A₀) (hb':B.Nonempty)
  (hu:0∈U) (hu' : ∀ x∈U,x∈A₀)
  (h:Phase A₀ Ξ) (h':Phase A₀ Ψ)
  (hc:1≤ n*overlap B Ξ Ψ) (hy:y∈U) :
  ‖Ξ y - Ψ y‖ ≤ 1/(8*n):=by
 have hp:(0:ℝ) < B.card:=Nat.cast_pos.mpr (card_pos.mpr hb')
 have ht:(0:ℝ) < n:=by linarith
 unfold overlap at hc
 rw [←mul_div_assoc,le_div_iff₀ hp,one_mul] at hc
 rw [le_div_iff₀ (by positivity)]
 apply le_of_mul_le_mul_right _ hp
 unfold jf at hs
 linarith only [hs,mul_le_mul_of_nonneg_left
  (qit h h' hb hu hy (hu' _ hy)) (by positivity:(0:ℝ)≤8*(n:ℝ)^2),
  mul_le_mul_of_nonneg_left hc (by positivity:(0:ℝ) ≤ ‖Ξ y - Ψ y‖ * (8*n))]
end qk
namespace qk
open qa.qr
variable {α ι₀:Type}
variable {Δ:ι₀→ Type} [∀ i,AddCommGroup (Δ i)] [∀ i,Fintype (Δ i)] {res: ∀ i,ℂ→Δ i} {I:Finset ι₀}
def off {α:Type} (r:ℂ→α) (U:Finset ℂ):=
 (hits r U U).filter fun z=>z.1≠z.2
def Chips (r : ∀ i,ℂ→Δ i) (I:Finset ι₀) (U:Finset ℂ) (d:ℝ):=
 ∀ x∈U, ∀ y∈U,x≠y→((I.filter fun i=>r i x=r i y).card:ℝ)≤ d
lemma Chips.mono (h:Chips res I U d) {I':Finset ι₀} (hi:I'⊆I)
  (hv:V⊆U):Chips res I' V d:=by
 intro x hx y hy he
 exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))).trans
  (h _ (hv hx) _ (hv hy) he)
lemma qlH (r:ℂ→α) (U:Finset ℂ) :
  ((hits r U U).card:ℝ)=(off r U).card+(U.card:ℝ):=by
 have he:((hits r U U).filter fun z=>z.1=z.2)=U.diag:=by
  ext ⟨x,y⟩
  simp only [hits,mem_filter,mem_product,mem_diag]
  grind
 have h:=card_filter_add_card_filter_not (s:=hits r U U) (fun z=>z.1=z.2)
 rw [he,diag_card,add_comm] at h
 exact_mod_cast h.symm
lemma qma (r:ℂ→α) (hu:U.Nonempty)
  (hp:2*pop r U≤ U.card) :
  (pop r U)⁻¹≤2*(off r U).card/(U.card:ℝ)^2:=by
 have hm:(U.card:ℝ)^2≤ pop r U*(hits r U U).card:=by
  unfold pop hits
  exact_mod_cast qcC (S:=U) (B:=U.image r) (f:=r)
    (fun _ h=>mem_image_of_mem _ h)
 rw [qlH] at hm
 rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hu)) _),inv_mul_le_iff₀ (vw r hu)]
 linarith only [hm,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg U.card)]
lemma Chips.total (h:Chips res I U d) (hd:0≤ d)
  (he : ∀ i∈I,off (res i) U⊆E) :
  ∑ i∈I,((off (res i) U).card:ℝ)≤ E.card*d:=by
 have hb : ∀ i∈I,off (res i) U=E.filter fun z=>z∈off (res i) U:=by
  exact fun i hi=>(filter_mem_eq_inter ..).trans (inter_eq_right.mpr (he _ hi)) |>.symm
 rw [sum_congr rfl (fun i hi=>congrArg (fun W:Finset qf=>(W.card:ℝ)) (hb i hi)),←nsmul_eq_mul,←sum_const]
 simp_rw [←sum_boole (fun z=>z∈off _ U) E]
 rw [sum_comm]
 simp_rw [sum_boole]
 refine sum_le_sum fun z _ => ?_
 by_cases hh:z.1∈U∧z.2∈U∧z.1≠z.2
 ·refine (Nat.cast_le.mpr (card_le_card ?_)).trans (h _ hh.1 _ hh.2.1 hh.2.2)
  simp only [off,hits,subset_iff,mem_filter,mem_product]; tauto
 have hz:(I.filter fun i=>z∈off (res i) U) = ∅:=by
  ext i; simp only [off,hits,mem_filter,mem_product,notMem_empty]; tauto
 simpa [hz] using hd
lemma Chips.pay (h:Chips res I U d) (hd:0≤ d) (hu:U.Nonempty)
  (hp : ∀ i∈I,2*pop (res i) U≤ U.card)
  (he : ∀ i∈I,off (res i) U⊆E) :
  ∑ i∈I,(pop (res i) U)⁻¹≤2*(E.card:ℝ)*d/(U.card:ℝ)^2:=by
 refine (sum_le_sum fun i hi=>qma _ hu (hp _ hi)).trans ?_
 rw [←Finset.sum_div,←Finset.mul_sum,mul_assoc]
 exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.total hd he) (by norm_num))
  (by positivity)
lemma Chips.fee (h:Chips res I U d) (hd:0≤ d) (hu:U.Nonempty)
  (hp : ∀ i∈I,2*pop (res i) U≤ U.card) :
  ∑ i∈I,(pop (res i) U)⁻¹≤2*d:=by
 refine (h.pay hd hu hp (E:=U ×ˢ U) fun i _ =>
  (filter_subset ..).trans (filter_subset ..)).trans ?_
 rw [card_product,Nat.cast_mul]
 apply div_le_of_le_mul₀ (by positivity) (by positivity)
 exact le_of_eq (by ring)
end qk
namespace qk
open qa.qr
variable {A₀:AddSubgroup ℂ} {Ξ:ℂ→ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ} {ψ:AddChar Γ ℂ}
def qak (r:ℂ→Γ) (B:Finset ℂ) (Ξ:ℂ→ℂ):=
 ∑ ψ∈active Γ,(q Γ)⁻¹*overlap B Ξ (tone r ψ)^4
def Close (r:ℂ→Γ) (B:Finset ℂ) (Ξ:ℂ→ℂ) (n:ℕ):=
 ∃ ψ∈active Γ,1≤ n*overlap B Ξ (tone r ψ)
lemma qgm (h:Phase A₀ Ξ) (ha:qv A₀ r₀)
  (hb : ∀ x∈B,x∈A₀) (hu : ∀ x∈U,x∈A₀)
  (he:U.image r₀=univ) (hs:jf B U n) (hn:1≤(n:ℝ)) :
  ∑ ψ∈active Γ,(q Γ)⁻¹*overlap B Ξ (tone r₀ ψ)^2 ≤
    2*(pop r₀ U)⁻¹:=by
 have ht:=qfh ha hb hu (show B⊆B from Subset.rfl) B
 have hp:0 < pop r₀ U:=(qdg he).symm ▸ qp Γ
 refine (qlT h _ _).trans (div_le_of_le_mul₀ (by positivity) (by positivity) ?_)
 apply le_of_mul_le_mul_right _ hp
 refine ht.trans ((mul_le_mul_of_nonneg_left (hs.compare hn) (Nat.cast_nonneg B.card)).trans_eq ?_)
 field_simp
lemma qjQ (h:Phase A₀ Ξ) (ha:qv A₀ r₀)
  (hb : ∀ x∈B,x∈A₀) (hu : ∀ x∈U,x∈A₀)
  (he:U.image r₀=univ) (hs:jf B U n) (hn:1≤(n:ℝ)) :
  qak r₀ B Ξ≤2*(pop r₀ U)⁻¹:=by
 refine le_trans ?_ (qgm h ha hb hu he hs hn)
 exact sum_le_sum fun ψ _=>mul_le_mul_of_nonneg_left
  (pow_le_pow_of_le_one (qdb ..) (qfN h (ha.phase ψ) B) (by norm_num))
  (inv_nonneg.mpr (qp _).le)
lemma qjP (h:Phase A₀ Ξ) (ha:qv A₀ r₀)
  (hb : ∀ x∈B,x∈A₀) (hu : ∀ x∈U,x∈A₀)
  (he:U.image r₀=univ) (hs:jf B U n) (hn:1≤(n:ℝ))
  (hf : ¬ Close r₀ B Ξ n) :
  (n:ℝ)*qak r₀ B Ξ≤2*(pop r₀ U)⁻¹:=by
 refine le_trans ?_ (qgm h ha hb hu he hs hn)
 unfold qak
 rw [Finset.mul_sum]
 refine sum_le_sum fun ψ hψ => ?_
 rw [mul_left_comm]
 apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (qp _).le)
 have hh:(n:ℝ)*overlap B Ξ (tone r₀ ψ)≤1:=le_of_not_ge (fun t=>hf ⟨ψ,hψ,t⟩)
 rw [show (4:ℕ)=1+3 from rfl,pow_add,pow_one,←mul_assoc]
 exact (mul_le_of_le_one_left (pow_nonneg (qdb ..) _) hh).trans
  (pow_le_pow_of_le_one (qdb ..) (qfN h (ha.phase ψ) B) (by norm_num))
lemma Close.qlJ (h:Phase A₀ Ξ) (ha:qv A₀ r₀)
  (hb : ∀ x∈B,x∈A₀) (hb':B.Nonempty)
  (hz:0∈U) (hu : ∀ x∈U,x∈A₀)
  (hs:jf B U n) (hn:1≤(n:ℝ)) (hc:Close r₀ B Ξ n) :
  off r₀ U⊆near Ξ U (1/(4*n)):=by
 obtain ⟨ψ,_,hψ⟩:=hc
 rintro ⟨x,y⟩ hxy
 obtain ⟨hh,hxy'⟩:=mem_filter.mp (mem_filter.mp hxy).1
 obtain ⟨hx,hy⟩:=mem_product.mp hh
 refine mem_filter.mpr ⟨hh,?_⟩
 have hc' {z} (hz':z∈U):=qiu hs hn hb hb' hz hu h (ha.phase ψ) hψ hz'
 change x∈U at hx
 change y∈U at hy
 change ‖Ξ x - Ξ y‖ ≤ _
 refine (norm_sub_le_norm_sub_add_norm_sub _ (tone r₀ ψ x) _).trans ?_
 have he:tone r₀ ψ x=tone r₀ ψ y:=congrArg ψ hxy'
 rw [norm_sub_rev (tone _ _ x)]
 have ht:=hc' hy
 rw [←he] at ht
 exact (add_le_add (hc' hx) ht).trans_eq (by ring)
end qk
namespace qk
open qa.qr
variable {ι₀:Type} {A₀:AddSubgroup ℂ}
variable {Δ:ι₀→ Type} [∀ i,AddCommGroup (Δ i)] [∀ i,Fintype (Δ i)] {res: ∀ i,ℂ→Δ i} {I:Finset ι₀}
structure Good (A:AddSubgroup ℂ) (r : ∀ i,ℂ→Δ i) (I:Finset ι₀)
  (B U:Finset ℂ) (n:ℕ) (K d:ℝ):Prop where
 adm : ∀ i∈I,qv A (r i)
 rough : ∀ i∈I,Rough (Δ i) n
 large:1≤(n:ℝ)
 pos:0≤ d
 full : ∀ i∈I,U.image (r i)=univ
 many : ∀ i∈I,2*pop (r i) U≤ U.card
 pay:Chips r I U d
 zero:0∈U
 inU : ∀ x∈U,x∈A
 inB : ∀ x∈B,x∈A
 ne:B.Nonempty
 smooth:jf B U n
 small:((U+U).card:ℝ)≤ K*U.card
variable {z₀:Σ i,AddChar (Δ i) ℂ}
set_option maxHeartbeats 1600000 in
lemma Good.close (h:Good A₀ res I B U n K d)
  (hz:z₀∈vh Δ I) {J:Finset ι₀} (hj:J⊆I)
  (hc : ∀ i∈J,Close (res i) B (sound res z₀) n) :
  (n:ℝ)*(∑ i∈J,qak (res i) B (sound res z₀))≤4*K*d:=by
 have hφ:=qdv h.adm hz
 have hu:U.Nonempty:=⟨0,h.zero⟩
 have hn:(0:ℝ) < n:=lt_of_lt_of_le zero_lt_one h.large
 let E:=near (sound res z₀) U (1/(4*n))
 have hp:=(h.pay.mono hj (Subset.refl U)).pay h.pos hu (fun _ hi=>h.many _ (hj hi))
  (E:=E) fun i hi=>Close.qlJ hφ (h.adm i (hj hi)) h.inB h.ne h.zero h.inU
    h.smooth h.large (hc i hi)
 obtain ⟨hi,hψ⟩:=mem_sigma.mp hz
 have he:(n:ℝ)*E.card≤ U.card*((U+U).card:ℝ):=
  qlA (h.adm _ hi) h.inU (h.full _ hi) (h.rough _ hi) (mem_erase.mp hψ).1
    (by positivity) (by rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith)
 have he':(n:ℝ)*E.card≤ K*(U.card:ℝ)^2:=
  (he.trans (mul_le_mul_of_nonneg_left h.small (Nat.cast_nonneg U.card))).trans_eq (by ring)
 refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
  qjQ hφ (h.adm i (hj hi)) h.inB h.inU (h.full _ (hj hi)) h.smooth h.large) hn.le).trans ?_
 rw [←Finset.mul_sum]
 refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num:(0:ℝ)≤2))
  hn.le).trans ?_
 rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hu)) _)]
 linarith only [mul_le_mul_of_nonneg_right he' h.pos]
set_option maxHeartbeats 1600000 in
lemma Good.tested (h:Good A₀ res I B U n K d) :
  qcs B (vh Δ I) weight (sound res) 4 (4*(K+1)*d/n):=by
 intro z hz
 have hn:=lt_of_lt_of_le zero_lt_one h.large
 have hφ:=qdv h.adm hz
 have hfee:=h.pay.fee h.pos ⟨0,h.zero⟩ h.many
 let f i:=qak (res i) B (sound res z)
 let p i:=Close (res i) B (sound res z) n
 have hfar:(n:ℝ)*(∑ i∈I with ¬ p i,f i)≤4*d:=by
  rw [Finset.mul_sum]
  refine (sum_le_sum fun i hi=>qjP hφ (h.adm _ (mem_filter.mp hi).1) h.inB h.inU
    (h.full _ (mem_filter.mp hi).1) h.smooth h.large (mem_filter.mp hi).2).trans ?_
  rw [←Finset.mul_sum]
  have hle:=sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => ¬p i) I)
    (f:=fun i=>(pop (res i) U)⁻¹) (fun _ _ _=>inv_nonneg.mpr (qbE ..))
  linarith only [hle.trans hfee]
 have hclose:=h.close hz (filter_subset p I) (fun _ hi=>(mem_filter.mp hi).2)
 unfold vh
 rw [sum_sigma]
 change ∑ i∈I,f i≤_
 rw [le_div_iff₀ hn,mul_comm,←sum_filter_add_sum_filter_not I p,mul_add]
 linarith only [hfar,show (n:ℝ)*(∑ i∈I with p i,f i)≤4*K*d from hclose]
end qk
end qa.qd
end
end
section
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {V U:Finset ℂ} {x y t:ℂ} {m n:ℕ}
variable {u v:ℂ} {e h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {A₀:AddSubgroup ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ}
lemma qv.zero (ha:qv A₀ r₀):r₀ 0=0:=by
 have h:=ha _ A₀.zero_mem _ A₀.zero_mem
 rw [add_zero] at h
 exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma qv.neg (ha:qv A₀ r₀) (hx:x∈A₀):r₀ (-x) = -r₀ x:=by
 symm
 apply neg_eq_of_add_eq_zero_left
 rw [←ha _ (A₀.neg_mem hx) _ hx,neg_add_cancel,ha.zero]
lemma qv.sub (ha:qv A₀ r₀) (hx:x∈A₀) (hy:y∈A₀) :
  r₀ (x-y)=r₀ x - r₀ y:=by
 rw [sub_eq_add_neg,ha _ hx _ (A₀.neg_mem hy),ha.neg hy,sub_eq_add_neg]
lemma qv.sums (ha:qv A₀ r₀) (hv : ∀ x∈V,x∈A₀) (m:ℕ) :
  m • V.image r₀⊆(m • V).image r₀:=by
 induction m with
 | zero=>rw [zero_smul,zero_smul]; change ({0} : Finset Γ)⊆({0} : Finset ℂ).image r₀; simp [ha.zero]
 | succ m ih =>
  rw [succ_nsmul,succ_nsmul]
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_add.mp ht
  obtain ⟨u,hu,rfl⟩:=mem_image.mp (ih hx)
  obtain ⟨v,hv',rfl⟩:=mem_image.mp hy
  exact mem_image.mpr ⟨u+v,add_mem_add hu hv',ha _ (qbX hv hu) _ (hv _ hv')⟩
lemma missed (ha:qv A₀ r₀) (hv : ∀ x∈V,x∈A₀) (hz:0∈V)
  (hs : ∀ x∈V, -x∈V) (hg:AddSubgroup.closure (V.image r₀:Set Γ) = ⊤)
  (hm:(3*n) • V⊆U) (hu:U.image r₀≠univ) :
  (n:ℝ)*pop r₀ V≤ pop r₀ U:=by
 have h₀:(0:Γ)∈V.image r₀:=mem_image.mpr ⟨0,hz,ha.zero⟩
 have h₁ : ∀ x∈V.image r₀, -x∈V.image r₀:=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
  exact mem_image.mpr ⟨-y,hs _ hy,ha.neg (hv _ hy)⟩
 have h₂:=(ha.sums hv (3*n)).trans (image_mono r₀ hm)
 have hh:(3*n) • V.image r₀≠univ:=fun e =>
  hu (eq_univ_of_forall fun x=>h₂ (by rw [e]; exact mem_univ x))
 unfold pop
 exact_mod_cast (grows h₀ h₁ hg hh).trans (card_le_card h₂)
end qk
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P V U A B:Finset ℂ} {x y:ℂ} {Y K:ℝ} {n:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {A₀:AddSubgroup ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ}
variable {V' U':Finset ℂ}
structure jr (A:AddSubgroup ℂ) (P B U V:Finset ℂ) (n:ℕ) (K Y:ℝ):Prop where
 large:1≤(n:ℝ)
 cost:1≤ K
 inP : ∀ x∈P,x∈A
 inB : ∀ x∈B,x∈A
 nonempty:P.Nonempty
 zero:0∈V
 symm : ∀ x∈V, -x∈V
 sub:V⊆U
 sub':U⊆B
 add:(3*n) • V⊆U
 size:2*K*Y≤ V.card
 smooth:jf B U n
 small:((U+U).card:ℝ)≤ K*U.card
 double:((P+P).card:ℝ)≤ K*P.card
 triple:((P-P+P).card:ℝ)≤ K*P.card
 mixed:((P+U).card:ℝ)≤ K*P.card
 sumset:((P - 4 • B).card:ℝ)≤ K*P.card
namespace jr
variable (h₀:jr A₀ P B U V n K Y)
include h₀
lemma pos:0 < K:=zero_lt_one.trans_le h₀.cost
lemma np:(0:ℝ) < n:=zero_lt_one.trans_le h₀.large
lemma inU : ∀ x∈U,x∈A₀:=fun _ hx=>h₀.inB _ (h₀.sub' hx)
lemma inV : ∀ x∈V,x∈A₀:=fun _ hx=>h₀.inU _ (h₀.sub hx)
lemma qdu (ha:qv A₀ r₀):pop r₀ U≤ K*pop r₀ P:=
 qmj ha h₀.inP h₀.inU h₀.nonempty h₀.mixed
lemma qha (ha:qv A₀ r₀) (he:U.image r₀=univ):q Γ≤ K*pop r₀ P:=
 (qdg he).symm.le.trans (h₀.qdu ha)
lemma classes (ha:qv A₀ r₀)
  (hs:U'⊆P) (he : ∀ x∈U', ∀ y∈U',r₀ x=r₀ y) :
  (U'.card:ℝ)*pop r₀ P≤ K*P.card:=
 (qbc ha h₀.inP h₀.inP hs he).trans h₀.double
lemma hits (ha:qv A₀ r₀) (hu:U'⊆P) (hv:V'⊆P) :
  ((qk.hits r₀ U' V').card:ℝ)≤(K*(P.card:ℝ)^2)*(pop r₀ P)⁻¹:=by
 rw [←div_eq_mul_inv,le_div_iff₀ (vw r₀ h₀.nonempty)]
 refine (qfh ha h₀.inP h₀.inP hu V').trans ?_
 exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hv)) h₀.double (Nat.cast_nonneg _)
  (Nat.cast_nonneg _)).trans_eq (by ring)
lemma errors (ha:qv A₀ r₀) (hu:U'⊆P) (hv:V'⊆P) :
  jZ r₀ U' V'≤(K*(P.card:ℝ)^2)*(pop r₀ P)⁻¹:=by
 have h₁:=h₀.hits ha hu hv
 have h₂:(U'.card:ℝ)*V'.card/q Γ≤ K*(P.card:ℝ)^2*(pop r₀ P)⁻¹:=by
  rw [←div_eq_mul_inv]
  refine div_le_div₀ (mul_nonneg h₀.pos.le (sq_nonneg _)) ?_ (vw _ h₀.nonempty) (qdf _ _)
  refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) h₀.cost)
  rw [sq]
  exact mul_le_mul (Nat.cast_le.mpr (card_le_card hu)) (Nat.cast_le.mpr (card_le_card hv))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have hp:=qp Γ
 exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans h₁,
  (sub_le_self _ (Nat.cast_nonneg _)).trans h₂⟩
end jr
end qk
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P V U A B:Finset ℂ} {J Y K:ℝ} {n:ℕ}
variable {d h:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {ι₀:Type} {A₀:AddSubgroup ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ}
variable {Δ:ι₀→ Type} [∀ i,AddCommGroup (Δ i)] [∀ i,Fintype (Δ i)] {res: ∀ i,ℂ→Δ i} {I:Finset ι₀}
variable (h₀:jr A₀ P B U V n K Y)
structure js (A:AddSubgroup ℂ) (res : ∀ i,ℂ→Δ i) (I:Finset ι₀)
  (U V:Finset ℂ) (n:ℕ) (d:ℝ):Prop where
 adm : ∀ i∈I,qv A (res i)
 rough : ∀ i∈I,Rough (Δ i) n
 pos:0≤ d
 pay:Chips res I U d
 gen : ∀ i∈I,AddSubgroup.closure (V.image (res i):Set (Δ i)) = ⊤
lemma js.subset (h:js A₀ res I U V n d) {J:Finset ι₀} (hj:J⊆I) :
  js A₀ res J U V n d:=
 ⟨fun _ hi=>h.adm _ (hj hi),fun _ hi=>h.rough _ (hj hi),h.pos,
  h.pay.mono hj (Subset.refl U),fun _ hi=>h.gen _ (hj hi)⟩
namespace jr
include h₀
lemma inverse (ha:qv A₀ r₀)
  (hg:AddSubgroup.closure (V.image r₀:Set Γ) = ⊤)
  (he:U.image r₀≠univ) :
  (n:ℝ)*(pop r₀ P)⁻¹≤ K*(pop r₀ V)⁻¹:=by
 rw [←div_eq_mul_inv,←div_eq_mul_inv,
  div_le_div_iff₀ (vw r₀ h₀.nonempty) (vw r₀ ⟨0,h₀.zero⟩)]
 exact (missed ha h₀.inV h₀.zero h₀.symm hg h₀.add he).trans (h₀.qdu ha)
lemma qkz (h:js A₀ res I U V n d) (he : ∀ i∈I,U.image (res i)≠univ)
  (hp : ∀ i∈I,pop (res i) P≤ Y) :
  ∑ i∈I,(pop (res i) P)⁻¹≤ K*(2*d)/n:=by
 have hh : ∀ i∈I,2*pop (res i) V≤ V.card:=by
  intro i hi
  have hb:=((qmi (res i) h₀.sub).trans (h₀.qdu (h.adm _ hi))).trans
    (mul_le_mul_of_nonneg_left (hp i hi) h₀.pos.le)
  exact (mul_le_mul_of_nonneg_left hb (by norm_num:(0:ℝ)≤2)).trans
    (by rw [←mul_assoc]; exact h₀.size)
 have ht:=(h.pay.mono (Subset.refl I) h₀.sub).fee h.pos ⟨0,h₀.zero⟩ hh
 rw [le_div_iff₀ h₀.np,mul_comm,Finset.mul_sum]
 refine (sum_le_sum fun i hi=>h₀.inverse (h.adm i hi) (h.gen i hi) (he i hi)).trans ?_
 rw [←Finset.mul_sum]
 exact mul_le_mul_of_nonneg_left ht h₀.pos.le
lemma qen (h:js A₀ res I U V n d) (he : ∀ i∈I,U.image (res i)≠univ)
  (hp : ∀ i∈I,pop (res i) P≤ Y) (f:ι₀→ℝ)
  (hf : ∀ i∈I,f i≤ K*(P.card:ℝ)^2*(pop (res i) P)⁻¹) :
  ∑ i∈I,f i≤2*K^2*d/n*(P.card:ℝ)^2:=by
 refine (sum_le_sum hf).trans ?_
 rw [←Finset.mul_sum]
 exact (mul_le_mul_of_nonneg_left (h₀.qkz h he hp)
  (mul_nonneg h₀.pos.le (sq_nonneg _))).trans_eq (by ring)
lemma qhR (h:js A₀ res I U V n d) (he : ∀ i∈I,U.image (res i)≠univ)
  (hp : ∀ i∈I,pop (res i) P≤ Y) :
  ∑ i∈I,((qk.hits (res i) P P).card:ℝ)≤2*K^2*d/n*(P.card:ℝ)^2:=
 h₀.qen h he hp _ fun _ hi=>h₀.hits (h.adm _ hi) Subset.rfl Subset.rfl
end jr
end qk
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P V U B:Finset ℂ} {p:ℂ} {Y K:ℝ} {n:ℕ}
variable {d h:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
variable {ι₀:Type} {A₀:AddSubgroup ℂ}
variable {Δ:ι₀→ Type} [∀ i,AddCommGroup (Δ i)] [∀ i,Fintype (Δ i)] {res: ∀ i,ℂ→Δ i} {I:Finset ι₀}
variable {V' U':Finset ℂ}
variable (h₀:jr A₀ P B U V n K Y)
namespace jr
include h₀
lemma covered (h:js A₀ res I U V n d) (he : ∀ i∈I,U.image (res i)=univ)
  (hp : ∀ i∈I,q (Δ i)≤ Y):Good A₀ res I B U n K d:=by
 refine ⟨h.adm,h.rough,h₀.large,h.pos,he,?_,h.pay,h₀.sub h₀.zero,h₀.inU,h₀.inB,
  ⟨0,h₀.sub' (h₀.sub h₀.zero)⟩,h₀.smooth,h₀.small⟩
 intro i hi
 have hq:=qp (Δ i)
 have hc:=hq.le.trans (hp i hi)
 refine (mul_le_mul_of_nonneg_left ((qdf _ _).trans (hp i hi)) (by norm_num:(0:ℝ)≤2)).trans ?_
 have hh:=h₀.size.trans (Nat.cast_le.mpr (card_le_card h₀.sub))
 linarith only [hh,le_mul_of_one_le_left hc h₀.cost]
lemma qjW (h:js A₀ res I U V n d) (he : ∀ i∈I,U.image (res i)=univ)
  (hp : ∀ i∈I,q (Δ i)≤ Y) (hu:U'⊆P) (hv:V'⊆P) :
  ∑ i∈I,jZ (res i) U' V'≤8*K^2*d/n*(P.card:ℝ)^2:=by
 have hg:=h₀.covered h he hp
 have hk:=h₀.pos
 have hd:=h.pos
 have hs:=hg.tested.lift (fun _ _=>vb _) (fun _ hi=>qdv h.adm hi)
  hg.ne hg.inB h₀.inP
 refine (qjI hs (by positivity) hu hv).trans ?_
 have hsum:=h₀.sumset
 refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum
  (by positivity:(0:ℝ)≤4*(K+1)*d/n)) (Nat.cast_nonneg P.card)).trans ?_
 have ha:K+1≤2*K:=by linarith only [h₀.cost]
 refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by norm_num:(0:ℝ)≤4)) hd)
      (Nat.cast_nonneg n)) (by positivity:(0:ℝ)≤ K*P.card)) (Nat.cast_nonneg P.card)) ?_
 exact le_of_eq (by ring)
lemma qiJ (h:js A₀ res I U V n d)
  (hp : ∀ i∈I,q (Δ i)≤ Y) (hu:U'⊆P) (hv:V'⊆P) :
  ∑ i∈I,jZ (res i) U' V'≤10*K^2*d/n*(P.card:ℝ)^2:=by
 let p i:=U.image (res i)=univ
 have hl:=h₀.qjW (h.subset (filter_subset p I))
  (fun _ hi=>(mem_filter.mp hi).2) (fun _ hi=>hp _ (mem_filter.mp hi).1) hu hv
 have hr:=h₀.qen (h.subset (filter_subset (fun i => ¬p i) I))
  (fun _ hi=>(mem_filter.mp hi).2)
  (fun _ hi=>(qdf _ P).trans (hp _ (mem_filter.mp hi).1))
  (fun i=>jZ (res i) U' V')
  (fun _ hi=>h₀.errors (h.adm _ (mem_filter.mp hi).1) hu hv)
 rw [←sum_filter_add_sum_filter_not I p]
 exact (add_le_add hl hr).trans_eq (by ring)
end jr
end qk
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P U B:Finset ℂ} {x y t z:ℂ} {s:qf} {X Y:ℝ} {k m n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a h:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
def core (β:ι→ℂ) (M:ι→ℕ):=(sides M).image (form β)
def trim (M:ι→ℕ) (m:ℕ) (i:ι):=M i/m
variable {M':ι→ℕ}
lemma qbq (β:ι→ℂ) (h:M'≤ M):core β M'⊆core β M:=by
 refine image_mono _ (show sides M'⊆sides M from ?_)
 intro x hx
 refine qV.mpr fun i => ?_
 have hi:=qV.mp hx i
 have hm:M' i≤ M i:=h i
 rw [interval,mem_Icc] at hi ⊢
 omega
lemma qeB (β:ι→ℂ) (M:ι→ℕ):0∈core β M:=
 mem_image.mpr ⟨0,qgJ _,by simp [form]⟩
lemma qiO (β:ι→ℂ) (M:ι→ℕ) : ∀ x∈core β M, -x∈core β M:=by
 intro x hx
 obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
 refine mem_image.mpr ⟨-u,qV.mpr fun i => ?_,by simp [form]⟩
 have hi:=qV.mp hu i
 simp only [interval,mem_Icc,Pi.neg_apply] at hi ⊢; omega
lemma qiP (β:ι→ℂ) {o:ι} (h:1≤ M o):β o∈core β M:=by
 refine mem_image.mpr ⟨Pi.single o (1:ℤ),qV.mpr fun i => ?_,by simp [vL]⟩
 rw [interval,mem_Icc,Pi.single_apply]
 split <;> subst_vars <;> omega
lemma qcF (β:ι→ℂ) (M M':ι→ℕ) :
  core β M+core β M'⊆core β (M+M'):=by
 intro x hx
 obtain ⟨y,hy,z,hz,rfl⟩:=mem_add.mp hx
 obtain ⟨u,hu,rfl⟩:=mem_image.mp hy
 obtain ⟨v,hv,rfl⟩:=mem_image.mp hz
 refine mem_image.mpr ⟨u+v,qV.mpr fun i => ?_,qcP ..⟩
 have hi:=qV.mp hu i
 have hj:=qV.mp hv i
 simp only [interval,mem_Icc,Pi.add_apply] at hi hj ⊢; omega
lemma qiQ (β:ι→ℂ) (M:ι→ℕ) (n:ℕ) :
  n • core β M⊆core β (n • M):=by
 induction n with
 | zero =>
  rw [zero_smul,zero_smul]
  change ({0}:Finset ℂ)⊆_
  exact singleton_subset_iff.mpr (qeB ..)
 | succ n ih =>
  rw [succ_nsmul,succ_nsmul]
  exact (add_subset_add_right ih).trans (qcF ..)
lemma qaa (M:ι→ℕ) (m:ℕ):trim M m≤ M:=fun _=>Nat.div_le_self _ _
lemma qiR (β:ι→ℂ) (M:ι→ℕ) (m:ℕ) (hn:n≤ m) :
  n • core β (trim M m)⊆core β M:=by
 refine (qiQ ..).trans (qbq _ fun i => ?_)
 simp only [Pi.smul_apply,smul_eq_mul,trim]
 exact (Nat.mul_le_mul_right _ hn).trans (Nat.mul_div_le _ _)
lemma qet (hp:qL B β M) (hm:M'≤ M) :
  (core β M').card=(sides M').card:=by
 apply card_image_of_injOn
 apply hp.inj.mono
 intro x hx
 refine qV.mpr fun i => ?_
 have hi:=qV.mp (show x∈sides M' from hx) i
 have h:M' i≤ M i:=hm i
 rw [interval,mem_Icc] at hi ⊢
 omega
end qk
namespace qk
open qa.qr
variable {α:Type}
variable {M':ι→ℕ}
lemma qgn (M:ι→ℕ):((sides M).card:ℝ) = ∏ i,(2*(M i:ℝ)+1):=by
 rw [vo]; push_cast; rfl
lemma qdq (h : ∀ i,2*(M i:ℝ)+1≤ X*(2*(M' i:ℝ)+1)) :
  ((sides M).card:ℝ)≤ X^Fintype.card ι*((sides M').card:ℝ):=by
 rw [qgn,qgn]
 exact (prod_le_prod (s:=univ) (fun _ _=>by positivity)
  (fun i _=>h i)).trans_eq (by rw [prod_mul_distrib,prod_const,card_univ])
lemma qgC (M:ι→ℕ) (hm:0 < m) :
  ((sides M).card:ℝ)≤(2*(m:ℝ))^Fintype.card ι*((sides (trim M m)).card:ℝ):=by
 refine qdq fun i => ?_
 have ht:M i < m*(trim M m i+1):=by
  unfold trim
  rw [mul_comm m,←Nat.div_lt_iff_lt_mul hm]
  exact Nat.lt_succ_self _
 have hh:(M i:ℝ)+1≤(m:ℝ)*((trim M m i:ℝ)+1):=by exact_mod_cast ht
 linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (trim M m i))]
lemma qoh (hp:qL B β M) (hm:M'≤ M) :
  ((core β M'+core β M').card:ℝ)≤(2:ℝ)^Fintype.card ι*(core β M').card:=by
 rw [qet hp hm]
 refine (Nat.cast_le.mpr (card_le_card (qcF β M' M'))).trans ?_
 refine (Nat.cast_le.mpr card_image_le).trans (qdq ?_)
 intro i
 simp only [Pi.add_apply,Nat.cast_add]
 linarith
lemma qoi (hp:qL B β M) (hm:0 < m) :
  ((B+core β (trim M m)).card:ℝ)≤ exp (Fintype.card ι/(m:ℝ))*B.card:=by
 have hd:B+core β (trim M m)⊆core β (M+trim M m):=by
  rw [←hp.image]
  exact qcF ..
 refine (Nat.cast_le.mpr (card_le_card hd)).trans ((Nat.cast_le.mpr card_image_le).trans ?_)
 rw [←hp.size,div_eq_mul_inv,exp_nat_mul]
 refine qdq fun i => ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
 have h:0 < (m:ℝ):=by exact_mod_cast hm
 have hh:(m:ℝ)*trim M m i≤ M i:=by exact_mod_cast Nat.mul_div_le (M i) m
 simp only [Pi.add_apply,Nat.cast_add]
 field_simp
 linarith only [hh]
lemma qok (hp:qL B β M) (hm:0 < m) (hn:1≤(n:ℝ))
  (hc:32*(n:ℝ)^2*Fintype.card ι≤ m) :
  jf B (core β (trim M m)) n:=by
 have hmp:(0:ℝ) < m:=by exact_mod_cast hm
 let t:=(Fintype.card ι:ℝ)/m
 have ht:32*(n:ℝ)^2*t≤1:=by
  unfold t
  rw [←mul_div_assoc,div_le_iff₀ hmp,one_mul]
  exact hc
 have hp':0≤ t:=by unfold t; positivity
 have hs:t≤1/2:=by
  linarith only [ht,mul_le_mul_of_nonneg_right (by nlinarith:(1:ℝ)≤(n:ℝ)^2) hp']
 have he:exp t≤1+2*t:=by
  refine (exp_bound_div_one_sub_of_interval hp' (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith
 have hd:=(qoi hp hm).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg B.card))
 unfold jf
 linarith only [mul_le_mul_of_nonneg_left hd (by positivity:(0:ℝ)≤16*(n:ℝ)^2),
  mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg B.card)]
end qk
namespace qk
open qa.qr
variable {A₀:AddSubgroup ℂ}
def window (β:ι→ℂ) (M:ι→ℕ) (m:ℕ):=core β (trim M m)
def inner (β:ι→ℂ) (M:ι→ℕ) (m:ℕ):=window β (trim M m) m
lemma qkq {o:ι} (β:ι→ℂ) (hm:0 < m) (ho:m^2≤ M o) :
  β o∈inner β M m:=by
 apply qiP
 simp only [trim,Nat.le_div_iff_mul_le hm,one_mul]
 exact (sq _).symm.le.trans ho
lemma qkp (hp:qL B β M) (hm:0 < m) :
  (B.card:ℝ)≤(2*(m:ℝ))^(2*Fintype.card ι)*(inner β M m).card:=by
 unfold inner window
 rw [qet hp ((qaa _ _).trans (qaa _ _)),←hp.size]
 refine (qgC M hm).trans ?_
 refine (mul_le_mul_of_nonneg_left (qgC (trim M m) hm) (by positivity)).trans_eq ?_
 rw [two_mul (Fintype.card ι),pow_add,mul_assoc]
lemma qaz (hs:Small P k) (hk:(k:ℝ)≤ X) (h:m+n≤33) :
  ((m • P - n • P).card:ℝ)≤ exp (33*X)*P.card:=by
 refine (hs.growth m n).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
 exact mul_le_mul (by exact_mod_cast h) hk (by positivity) (by norm_num)
set_option maxHeartbeats 1600000 in
lemma qoj (a:Chart P ι) (hs:Small P k)
  (hk:(k:ℝ)≤ X) (hr:(Fintype.card ι:ℝ)≤ X) (ha : ∀ t∈P,t∈A₀)
  (hm:0 < m) (hn:1≤(n:ℝ)) (hnm:3*n≤ m)
  (hc:32*(n:ℝ)^2*Fintype.card ι≤ m)
  (hy:(2*(m:ℝ))^(2*Fintype.card ι)*(2*exp (33*X)*Y)≤ a.U.card) :
  jr A₀ P a.U (window a.β a.M m) (inner a.β a.M m) n (exp (33*X)) Y:=by
 have hx:=(Nat.cast_nonneg _).trans hk
 have h₀:window a.β a.M m⊆a.U:=(qbq _ (qaa _ _)).trans a.proper.image.subset
 have h₁:=a.inside
 refine ⟨hn,one_le_exp_iff.mpr (by positivity),ha,?_,hs.nonempty,qeB ..,qiO _ _,
  qbq _ (qaa _ _),h₀,qiR _ _ m hnm,?_,qok a.proper hm hn hc,
  ?_,?_,?_,?_,?_⟩
 ·intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp (h₁ ht)
  exact A₀.sub_mem (qbX ha hx) (qbX ha hy)
 ·exact le_of_mul_le_mul_left (hy.trans (qkp a.proper hm)) (by positivity)
 ·refine (qoh a.proper (qaa _ m)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have he:(2:ℝ)≤ exp 1:=by linarith only [add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  linarith only [hx,hr]
 ·simpa only [two_smul,zero_smul,sub_zero] using qaz hs hk (m:=2) (n:=0) (by decide)
 ·rw [sub_add_eq_add_sub]
  simpa only [two_smul,one_smul] using qaz hs hk (m:=2) (n:=1) (by decide)
 ·refine (Nat.cast_le.mpr (card_le_card (add_subset_add_left (s:=P) (h₀.trans h₁)))).trans ?_
  rw [←add_sub_assoc,←succ_nsmul']
  exact qaz hs hk (by decide)
 ·refine (Nat.cast_le.mpr (card_le_card (sub_subset_sub_left (s:=P)
    (nsmul_subset_nsmul_left (n:=4) h₁)))).trans ?_
  rw [nsmul_sub,←mul_nsmul,sub_sub_eq_add_sub,←succ_nsmul']
  exact qaz hs hk (by decide)
end qk
end qa.qd
end
end
section
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {V U:Finset ℂ} {x y p t z:ℂ} {H K:ℝ} {k m n r:ℕ} {F:qb}
variable {v:ℂ} {a e h T:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qk
open qa.qr
variable {ι₀:Type}
variable {I:Finset ι₀}
open qn qa.qu
variable {p₀:Place F.K} {T₀:Finset (Place F.K)}
abbrev integral (F:qb):AddSubgroup ℂ:=F.evalC.range.toAddSubgroup
lemma qy (hx:Whole F x H):x∈integral F:=by
 obtain ⟨v,_,he⟩:=(vA ..).mp hx
 exact ⟨v,he⟩
def reprZ (F:qb):=Function.invFun F.evalC
lemma qdl (F:qb) (z:𝓞 F.K):reprZ F (F.evalC z)=z:=
 Function.leftInverse_invFun F.qax _
lemma jL (hx:x∈integral F):F.evalC (reprZ F x)=x:=by
 obtain ⟨z,rfl⟩:=hx
 rw [qdl]
lemma in_K (hx:x∈integral F):x∈F.K:=by
 obtain ⟨z,rfl⟩:=hx
 exact (algebraMap (𝓞 F.K) F.K z).property
lemma qgi (hx:Whole F x H):reprZ F x∈qe.box F.K H:=by
 obtain ⟨v,hv,he⟩:=(vA ..).mp hx
 change F.evalC v=x at he
 rw [←he,qdl]
 exact hv
lemma vX (hx:x∈integral F) (hn:x≠0):reprZ F x≠0:=
 fun he=>hn ((jL hx).symm.trans (by rw [he,map_zero]))
lemma vY (hx:x∈integral F) (hn:x≠0) (p:Place F.K) :
  step F x p=(ord p (qh (reprZ F x)):ℤ):=
 (congrArg (fun z=>step F z p) (jL hx).symm).trans (qdw (vX hx hn) _)
lemma qgh (hx:x∈integral F) (hy:y∈integral F) :
  reprZ F (x+y)=reprZ F x+reprZ F y:=by
 apply F.qax
 rw [jL ((integral F).add_mem hx hy),map_add,jL hx,jL hy]
lemma qmN (hx:x∈integral F) (hy:y∈integral F) :
  reprZ F (x*y)=reprZ F x*reprZ F y:=by
 apply F.qax
 rw [jL (show x*y∈integral F from F.evalC.range.mul_mem hx hy),
  map_mul,jL hx,jL hy]
abbrev jz (I:NZ L₀):=(𝓞 L₀) ⧸ I.val
noncomputable instance resFintype (I:NZ L₀):Fintype (jz I):=
 @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot I.val
  (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
lemma qdm (I:NZ L₀):Fintype.card (jz I)=Ideal.absNorm I.val:=by
 rw [←Nat.card_eq_fintype_card,Ideal.absNorm_apply]
 rfl
lemma res_q (I:NZ L₀):q (jz I)=sizeI I:=by rw [q,qdm,sizeI]
def residue (F:qb) (I:NZ F.K) (x:ℂ):jz I:=
 Ideal.Quotient.mk I.val (reprZ F x)
lemma vI (I:NZ F.K):qv (integral F) (residue F I):=
 fun _ hx _ hy=>by simp only [residue,qgh hx hy,map_add]
lemma qmR (I:NZ F.K) (x:ℂ) :
  residue F I x=0 ↔ I.val ∣ qh (reprZ F x):=by
 rw [residue,Ideal.Quotient.eq_zero_iff_mem,Ideal.dvd_iff_le,qe.qh,
  Ideal.span_singleton_le_iff_mem]
lemma lives (p:Place L₀) :
  p.asIdeal.LiesOver (Ideal.span {(prime p:ℤ)}):=by
 have hp:=jx.qcL p
 rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] at hp
 rw [Ideal.liesOver_span_iff p.isPrime.ne_top (Nat.prime_iff_prime_int.mp (natPrime p)),
  map_natCast]
 exact hp
lemma qfF (p:Place L₀) (n:ℕ) :
  (n:𝓞 L₀)∈p.asIdeal ↔ prime p ∣ n:=by
 rw [←Int.natCast_dvd_natCast,←Ideal.mem_span_singleton,
  (lives p).over,Ideal.mem_under,map_natCast]
lemma qH {v:𝓞 L₀} (hv:v≠0):qh v≠0:=by
 rw [qe.qh,Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
 exact hv
lemma qmx (p:Place L₀) (hd : ¬(prime p:ℤ) ∣ NumberField.discr L₀) :
  ord p (qh (prime p:𝓞 L₀))=1:=by
 have hu:=(NumberField.not_dvd_discr_iff_isUnramifiedIn L₀ (𝓞 L₀)
  (Nat.prime_iff_prime_int.mp (natPrime p))).mp hd
 have hl:=lives p
 have ht:=hu.ramificationIdx_eq_one hl
 have hm:Ideal.map (algebraMap ℤ (𝓞 L₀)) (Ideal.span {(prime p:ℤ)}) =
    qh (prime p:𝓞 L₀):=by
  simp [Ideal.map_span,qe.qh]
 have hn:=qH (L₀:=L₀) (v:=(prime p:𝓞 L₀)) (Nat.cast_ne_zero.mpr (natPrime p).ne_zero)
 rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ (by rw [hm,←Ideal.zero_eq_bot]; exact hn),
  hm] at ht
 exact ht
lemma qfG (p:Place L₀) (hn:n≠0) :
  1≤ ord p (qh (n:𝓞 L₀)) ↔ prime p ∣ n:=by
 rw [jR _ (qH (Nat.cast_ne_zero.mpr hn)),pow_one,Ideal.dvd_iff_le,
  qe.qh,Ideal.span_singleton_le_iff_mem,qfF]
lemma qkt (p:Place L₀) (hd : ¬(prime p:ℤ) ∣ NumberField.discr L₀)
  (hn:n≠0) (ho:m≤ ord p (qh (n:𝓞 L₀))):prime p^m ∣ n:=by
 induction m generalizing n with
 | zero=>simp
 | succ m ih =>
  obtain ⟨k,hk⟩:=(qfG p hn).mp (le_trans (by omega) ho)
  subst n
  have hp:=left_ne_zero_of_mul hn
  have hk:=right_ne_zero_of_mul hn
  rw [Nat.cast_mul,qe.qh,←Ideal.span_singleton_mul_span_singleton,
    ←qe.qh,←qe.qh,vu _
      (qH (Nat.cast_ne_zero.mpr hp)) (qH (Nat.cast_ne_zero.mpr hk)),
    qmx p hd] at ho
  rw [pow_succ']
  exact mul_dvd_mul_left _ (ih hk (by omega))
def packet (T:Finset (Place L₀)) (m:ℕ):NZ L₀:=
 ⟨factors T^m,mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (qaX _))⟩
lemma qaI (T:Finset (Place L₀)) (m:ℕ) :
  (packet T m).val = ∏ p∈T,p.asIdeal^m:=(prod_pow _ _ _).symm
lemma qdT (T:Finset (Place L₀)) (m:ℕ) (p:Place L₀) :
  ord p (packet T m).val=if p∈T then m else 0:=by
 rw [qaI,qhe]
lemma qfP (T:Finset (Place L₀)) (m:ℕ)
  (h : ∀ p∈T,Ideal.absNorm p.asIdeal=prime p) :
  Fintype.card (jz (packet T m)) = ∏ p∈T,prime p^m:=by
 rw [qdm,qaI,map_prod]
 exact prod_congr rfl fun p hp=>by rw [map_pow,h p hp]
lemma qce (T:Finset (Place L₀)) (m:ℕ) :
  sizeI (packet T m)=exp (m*price T):=by
 unfold sizeI packet
 simp only [map_pow,Nat.cast_pow,Real.exp_nat_mul]
 have hp:0 < Ideal.absNorm (factors T):=
  Ideal.absNorm_pos_of_nonZeroDivisors (⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr (qaX T)⟩:NZ L₀)
 rw [←qdW,logN,Real.exp_log (Nat.cast_pos.mpr hp)]
lemma qlW (T:Finset (Place L₀)) (m:ℕ)
  (h : ∀ p∈T,Ideal.absNorm p.asIdeal=prime p) (hh : ∀ p∈T,n≤ prime p) :
  Rough (jz (packet T m)) n:=by
 intro k hk hk'
 rw [qfP _ _ h] at hk
 obtain ⟨t,ht,hk''⟩:=Nat.exists_prime_and_dvd hk'.ne'
 obtain ⟨p,hp,hd⟩:=(ht.prime.dvd_finsetProd_iff _).mp (hk''.trans hk)
 have he:=(Nat.Prime.dvd_iff_eq (natPrime p) ht.ne_one).mp (ht.dvd_of_dvd_pow hd)
 exact (hh _ hp).trans (he.symm ▸ Nat.le_of_dvd (by omega) hk'')
lemma qfQ (T:Finset (Place L₀)) (m:ℕ) {p:Place L₀} (hp:p∈T) :
  p.asIdeal^m ∣ (packet T m).val:=by
 rw [qaI]
 exact dvd_prod_of_mem _ hp
lemma qlU (T:Finset (Place L₀)) (m:ℕ) (h:Set.InjOn prime (T:Set (Place L₀)))
  (hd : ∀ p∈T, ¬(prime p:ℤ) ∣ NumberField.discr L₀)
  {v:𝓞 L₀} (hv:v≠0) (hz : ∀ p∈T,ord p (qh v)=0)
  (hn:n≠0) (he:(packet T m).val ∣ qh ((n:𝓞 L₀)*v)) :
  ∏ p∈T,prime p^m ∣ n:=by
 apply prod_dvd_of_isRelPrime
 ·intro p hp q hq hpq
  exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow _ _
    ((Nat.coprime_primes (natPrime p) (natPrime q)).mpr (fun e=>hpq (h hp hq e))))
 intro p hp
 have hh:=(jR p (qH (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hv))).mpr
  ((qfQ T m hp).trans he)
 rw [qe.qh,←Ideal.span_singleton_mul_span_singleton,←qe.qh,
  ←qe.qh,vu _ (qH (Nat.cast_ne_zero.mpr hn)) (qH hv),
  hz _ hp,add_zero] at hh
 exact qkt _ (hd _ hp) hn hh
structure vf (F:qb) (z:ℂ) (n:ℕ) (p:Place F.K):Prop where
 degree:Ideal.absNorm p.asIdeal=prime p
 disc : ¬(prime p:ℤ) ∣ NumberField.discr F.K
 long:step F z p=0
 lower:n≤ prime p
def qS (T:Finset (Place L₀)):=Set.InjOn prime (T:Set (Place L₀))
def label (F:qb) (m:ℕ) (T:Finset (Place F.K)):=residue F (packet T m)
lemma qjU (he : ∀ p∈T₀,vf F z n p) (ht:qS T₀)
  (hz:z∈integral F) (hz':z≠0) (m:ℕ) :
  Fintype.card (jz (packet T₀ m))≤ addOrderOf (label F m T₀ z):=by
 let r:=addOrderOf (label F m T₀ z)
 have hr:0 < r:=addOrderOf_pos _
 have h₀:Ideal.Quotient.mk (packet T₀ m).val ((r:𝓞 F.K)*reprZ F z)=0:=by
  rw [map_mul,map_natCast,←nsmul_eq_mul]
  exact addOrderOf_nsmul_eq_zero _
 rw [Ideal.Quotient.eq_zero_iff_mem, ←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le] at h₀
 rw [qfP _ _ (fun p hp=>(he _ hp).degree)]
 refine Nat.le_of_dvd hr (qlU T₀ m ht (fun _ hp=>(he _ hp).disc)
  (vX hz hz') ?_ hr.ne' h₀)
 intro p hp
 have ho:=(he _ hp).long
 rw [vY hz hz'] at ho
 exact_mod_cast ho
lemma vC (he : ∀ p∈T₀,vf F z n p) (ht:qS T₀)
  (hz:z∈integral F) (hz':z≠0) (hv:z∈V) (m:ℕ) :
  AddSubgroup.closure (V.image (label F m T₀):Set (jz (packet T₀ m))) = ⊤:=by
 let L:=AddSubgroup.closure (V.image (label F m T₀):Set (jz (packet T₀ m)))
 apply L.eq_top_of_card_eq
 refine le_antisymm L.card_le_card_addGroup ?_
 rw [Nat.card_eq_fintype_card]
 exact (qjU he ht hz hz' m).trans
  (L.addOrderOf_le_card (Set.toFinite _) (AddSubgroup.subset_closure (mem_image_of_mem _ hv)))
lemma qlV {T:Finset (Place L₀)} {I:Ideal (𝓞 L₀)} :
  (packet T m).val ∣ I ↔ ∀ p∈T,p.asIdeal^m ∣ I:=by
 refine ⟨fun h _ hp=>(qfQ T m hp).trans h,fun h => ?_⟩
 rw [qaI]
 refine prod_dvd_of_isRelPrime ?_ h
 intro p _ q _ hpq
 exact (Ideal.isCoprime_of_isMaximal (show p.asIdeal≠q.asIdeal from
  fun e=>hpq (IsDedekindDomain.HeightOneSpectrum.ext e))).isRelPrime.pow
lemma qhc (hx:x∈integral F) (hn:x≠0) :
  label F m T₀ x=0 ↔ ∀ p∈T₀,(m:ℤ)≤ step F x p:=by
 rw [label,qmR,qlV]
 have hv:=qH (vX hx hn)
 refine forall_congr' fun p=>forall_congr' fun _ => ?_
 rw [vY hx hn,←jR p hv]
 exact_mod_cast Iff.rfl
lemma qca (hx:x∈integral F) (hy:y∈integral F) (hn:x≠y) :
  label F m T₀ x=label F m T₀ y ↔ ∀ p∈T₀,(m:ℤ)≤ step F (x-y) p:=by
 rw [←qhc ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn),label,
  (vI _).sub hx hy,sub_eq_zero]
def carrierI (F:qb) (x:ℂ):NZ F.K:=
 if h:reprZ F x≠0 then
  ⟨qh (reprZ F x),mem_nonZeroDivisors_iff_ne_zero.mpr (qH h)⟩
 else 1
lemma qcy (hx:x∈integral F) (hn:x≠0) :
  (carrierI F x).val=qh (reprZ F x):=by simp [carrierI,vX hx hn]
def supp (F:qb) (x:ℂ):=qe.large (carrierI F x) (1/4)
lemma jH (hx:x∈integral F) (hn:x≠0) :
  p₀∈supp F x ↔ 1≤ step F x p₀:=by
 have hh:1/4 < log (qm p₀):=by linarith only [qs.qaC p₀]
 rw [supp,qe.qcY,and_iff_right hh,qcy hx hn,vY hx hn]
 have he:=jR p₀ (m:=1) (qH (vX hx hn))
 rw [pow_one] at he
 exact_mod_cast he.symm
lemma vF (hx:x∈integral F) (hn:x≠0) (p:Place F.K) :
  0≤ step F x p:=by rw [vY hx hn]; exact Int.natCast_nonneg _
lemma qev (hx:Whole F x H) (hn:x≠0) :
  log (sizeI (carrierI F x))≤ F.degree*log H:=by
 have he:sizeI (carrierI F x)≤ H^F.degree:=by
  rw [sizeI,qcy (qy hx) hn,qae]
  refine (prod_le_prod (fun _ _=>norm_nonneg _) (fun σ _=>qe.qA.mp (qgi hx) σ)).trans_eq ?_
  rw [prod_const,card_univ,Embeddings.card,qb.degree]
 exact (Real.log_le_log (qnz _) he).trans_eq (Real.log_pow _ _)
lemma qnL (hx:Whole F x H) (hn:x≠0) (p:Place F.K) :
  (step F x p:ℝ)≤2*F.degree*log H:=by
 have ht:=(qlN (carrierI F x) p).trans (qev hx hn)
 rw [qcy (qy hx) hn] at ht
 rw [vY (qy hx) hn,Int.cast_natCast]
 linarith only [ht,mul_le_mul_of_nonneg_left (qs.qaC p)
  (Nat.cast_nonneg (ord p (qh (reprZ F x))))]
lemma qed (hx:Whole F x H) (hn:x≠0) :
  ((supp F x).card:ℝ)≤2*F.degree*log H:=by
 have hh : ∀ p∈supp F x,exp (1/2)≤ qm p:=
  fun p _=>(exp_le_exp.mpr (qs.qaC p)).trans_eq (exp_log (jb p))
 have ht:=qP.qeE (Ideal.absNorm_pos_of_nonZeroDivisors (carrierI F x))
  (fun _ hp=>(qe.qcY.mp hp).2) hh
 have hu:=ht.trans (qev hx hn)
 unfold supp
 linarith only [hu]
lemma qkD (hx:x∈integral F) (hy:y∈integral F) (hn:x≠y)
  (hm:0 < m) (he:label F m T₀ x=label F m T₀ y):T₀⊆supp F (x-y):=by
 intro p hp
 rw [jH ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn)]
 exact le_trans (by omega) ((qca hx hy hn).mp he _ hp)
end qk
namespace qk
open qa.qr
open qn qa.qu
variable {T₀:Finset (Place F.K)}
variable {𝒯:Finset (Finset (Place F.K))}
lemma qkC (hu : ∀ x∈U,Whole F x H)
  (hh:2*F.degree*log (H+H)+1≤ exp a)
  (ha:0≤ a) (hk : ∀ T∈𝒯,T.card≤ k) (hm:0 < m) :
  Chips (label F m) 𝒯 U (exp (k*a)):=by
 intro x hx y hy hxy
 have hf:=qed ((hu _ hx).sub (hu _ hy)) (sub_ne_zero.mpr hxy)
 have ht:=qfy (supp F (x-y)) ((add_le_add_left hf 1).trans hh) (Nat.cast_nonneg k) ha
 rw [Nat.floor_natCast] at ht
 refine (Nat.cast_le.mpr (card_le_card ?_)).trans ht
 intro T hT
 obtain ⟨ht,he⟩:=mem_filter.mp hT
 exact qby (qkD (qy (hu _ hx)) (qy (hu _ hy)) hxy hm he) (hk _ ht)
structure qck (F:qb) (z:ℂ) (n k:ℕ) (T:Finset (Place F.K)):Prop where
 few:T.card≤ k
 inj:qS T
 valid : ∀ p∈T,vf F z n p
lemma qlX (hu : ∀ x∈U,Whole F x H)
  (hh:2*F.degree*log (H+H)+1≤ exp a)
  (ha:0≤ a) (he : ∀ T∈𝒯,qck F z n k T)
  (hz:z∈integral F) (hz':z≠0) (hv:z∈V) (hm:0 < m) :
  js (integral F) (label F m) 𝒯 U V n (exp (k*a)):=
 ⟨fun _ _=>vI _,fun T hT=>qlW T m
  (fun _ hp=>((he _ hT).valid _ hp).degree) (fun _ hp=>((he _ hT).valid _ hp).lower),
  (exp_pos _).le,qkC hu hh ha (fun _ hT=>(he _ hT).few) hm,
  fun _ hT=>vC (he _ hT).valid (he _ hT).inj hz hz' hv _⟩
lemma qrq (hx:x∈integral F) (hy:y∈integral F) :
  label F m T₀ x=label F m T₀ y ↔ ∀ p∈T₀,label F m {p} x=label F m {p} y:=by
 by_cases he:x=y
 ·simp [he]
 simp [qca hx hy he]
lemma qik (T:Finset (Place L₀)) :
  q (jz (packet T 1)) = ∏ p∈T,qm p:=by
 rw [res_q,sizeI,qaI,map_prod,Nat.cast_prod]
 simp [qm]
lemma qhj (F:qb) (T:Finset (Place F.K)) (U V:Finset ℂ) :
  jZ (label F 1 T) U V =
    |((hits (label F 1 T) U V).card:ℝ) - U.card*(V.card:ℝ) * ∏ p∈T,(qm p)⁻¹|:=by
 rw [jZ,qik,div_eq_mul_inv,prod_inv_distrib]
end qk
end qa.qd
end
end
section
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {x:ℂ} {c:qj} {n:ℕ}
variable {a b d e h:ℝ}
open qt
variable {f g₀:ℝ→ℝ} {j₀:ℝ→ℕ}
def High (f:ℝ→ℝ) (a:ℝ):=0≤ a ∧ ∀ b,a < b → ∀ᶠ x in atTop, |f x| ≤ big b x
def dust (a x:ℝ):=exp (-exp (a*x))
lemma jQ (a x:ℝ):0 < dust a x:=exp_pos _
lemma vd (a x:ℝ):dust a x=(big a x)⁻¹:=exp_neg _
lemma qE (a x:ℝ):0 < big a x:=exp_pos _
lemma qgR (a x:ℝ):1≤ big a x:=one_le_exp_iff.mpr (exp_pos _).le
lemma qaV {x:ℝ} (hx:0≤ x) (hab:a≤ b):dust b x≤ dust a x:=by
 rw [vd,vd]
 simpa only [one_div] using one_div_le_one_div_of_le (qE ..) (qbl hx hab)
namespace High
lemma simple (hf:Rate f a):High f 0:=by
 refine ⟨le_rfl,fun b hb => ?_⟩
 filter_upwards [hf (a+1) (by linarith),qeo hb (a+1)] with x hx he using hx.trans he
lemma grow (a:ℝ):High (big a) (max 0 a):=by
 refine ⟨le_max_left ..,fun b hb => ?_⟩
 filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
 rw [abs_of_pos (qE ..)]
 exact qbl hx ((le_max_right ..).trans hb.le)
lemma le (hf:High f a) (hab:a < b) : ∀ᶠ x in atTop,f x≤ big b x:=
 (hf.2 _ hab).mono fun _ h=>(le_abs_self _).trans h
lemma exp' (hf:Rate f a):High (fun x=>exp (f x)) (max 0 a):=by
 refine ⟨le_max_left ..,fun b hb => ?_⟩
 filter_upwards [hf.le ((le_max_right ..).trans_lt hb)] with x hx
 rw [abs_of_pos (exp_pos _)]
 exact exp_le_exp.mpr hx
lemma add (hf:High f a) (hg:High g₀ b):High (fun x=>f x+g₀ x) (max a b):=by
 refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
 obtain ⟨d,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁),hg.2 d ((le_max_right ..).trans_lt h₁),
  qaT h₂ 2,qaS (hf.1.trans_lt ((le_max_left ..).trans_lt h₁)) 2] with x hx hy hp hd
 exact (abs_add_le ..).trans ((add_le_add hx hy).trans ((by nlinarith:big d x+big d x ≤
  big d x^2).trans hp))
lemma mul (hf:High f a) (hg:High g₀ b):High (fun x=>f x*g₀ x) (max a b):=by
 refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
 obtain ⟨d,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁),hg.2 d ((le_max_right ..).trans_lt h₁),
  qaT h₂ 2] with x hx hy hp
 rw [abs_mul]
 rw [sq] at hp
 exact (mul_le_mul hx hy (abs_nonneg _) (qE ..).le).trans hp
lemma pow (hf:High f a) (n:ℕ):High (fun x=>f x^n) a:=by
 refine ⟨hf.1,fun c hc => ?_⟩
 obtain ⟨b,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 b h₁,qaT h₂ n] with x hx hp
 rw [abs_pow]
 exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans hp
lemma npow (hf:High f a) (hg:Rate (fun x=>(j₀ x:ℝ)) b) :
  High (fun x=>f x^j₀ x) (max 0 (a+b)):=by
 refine ⟨le_max_left ..,fun c hc => ?_⟩
 obtain ⟨d,h₁,h₂⟩:=exists_between (show a < c-b by linarith [le_max_right 0 (a+b)])
 filter_upwards [hf.2 d h₁,(hg.mul (Rate.power d)).le (show b+d < c by linarith)]
  with x hx hy
 rw [abs_pow]
 refine (pow_le_pow_left₀ (abs_nonneg _) hx _).trans ?_
 rw [big,←exp_nat_mul]
 exact exp_le_exp.mpr hy
lemma ceil (hf:High f a):High (fun x=>(⌈f x⌉₊:ℝ)) a:=by
 refine ⟨hf.1,fun b hb => ?_⟩
 have hs:=hf.add (simple (Rate.const 1))
 filter_upwards [hs.le (show max a 0 < b by rw [max_eq_left hf.1]; exact hb)] with x hx
 rw [abs_of_nonneg (Nat.cast_nonneg _)]
 by_cases hn:0≤ f x
 ·exact (Nat.ceil_lt_add_one hn).le.trans hx
 rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hn),Nat.cast_zero]
 exact (qE ..).le
end High
lemma high_use (hf:High f a):High f a:=hf
lemma rate_use (hf:Rate f a):Rate f a:=hf
lemma High.division (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x/big b x≤ dust e x:=by
 have ht:=(hf.mul (High.grow e)).le (b:=b) (by
  exact max_lt hba (max_lt (hf.1.trans_lt hba) hbc))
 filter_upwards [ht] with x hx
 rw [vd,div_le_iff₀ (qE ..),le_inv_mul_iff₀ (qE ..),mul_comm]
 exact hx
lemma High.times (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x*dust b x≤ dust e x:=by
 simpa only [vd,←div_eq_mul_inv] using hf.division hba hbc
lemma High.qqJ (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x/(⌈big b x⌉₊:ℝ)≤ dust e x:=by
 filter_upwards [hf.division hba hbc] with x hx
 have hp:=qE b x
 have hc:=Nat.le_ceil (big b x)
 rw [div_le_iff₀ (hp.trans_le hc)]
 exact ((div_le_iff₀ hp).mp hx).trans (mul_le_mul_of_nonneg_left hc (jQ ..).le)
lemma qsO (hf:Rate f a):Rate f a:=hf
end qa.qd
namespace qa.qd
open qc qi qa.ql
variable {X:ℝ} {n r:ℕ}
variable {a h:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
open qn qa.qu
open qt qk qn qa.qu
namespace qJ
def amp (a X:ℝ):=⌈big a X⌉₊
def mesh (a X:ℝ):=⌈big (a+0.002) X⌉₊
def cutoff (a X:ℝ) (n:ℕ):=n*dust (a+0.008) X
def budget (X:ℝ):=exp (33*exp (0.00001*X))
def expLen (X:ℝ):=⌊exp (0.004*X)⌋₊
def tariff (X:ℝ):=exp (expLen X*exp (0.001*X))
lemma qfr (X:ℝ):(expLen X:ℝ)≤ exp (0.004*X):=Nat.floor_le (exp_pos _).le
lemma qek (a X:ℝ):1≤(amp a X:ℝ):=(qgR _ _).trans (Nat.le_ceil _)
lemma qfD (a X:ℝ):0 < mesh a X:=Nat.ceil_pos.mpr (qE ..)
lemma qjw (ha:0.07≤ a) :
  ∀ᶠ X in atTop,10*(budget X)^2*tariff X/amp a X≤ dust (a-0.01) X:=by
 have hr : ∀ᶠ X in atTop,10*(budget X)^2*exp (exp (0.004*X)*exp (0.001*X)) /
    amp a X≤ dust (a-0.01) X:=by
  unfold amp budget
  ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff]);all_goals (try simp (disch:=linarith) only [max_eq_left,max_eq_right]);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [hr] with X hX
 refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
  (Nat.cast_nonneg _)) hX
 exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (qfr X) (exp_pos _).le)
lemma qog (ha:0.07≤ a) :
  ∀ᶠ X in atTop, ∀ r:ℕ,(r:ℝ)≤ exp (0.00001*X) →
    (2*(mesh a X:ℝ))^(2*r)*(2*budget X)*big 0.00001 X≤ big (a+0.008) X:=by
 apply vx (by norm_num)
 intro r hr
 unfold mesh budget
 ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff]);all_goals (try simp (disch:=linarith) only [max_eq_left,max_eq_right]);all_goals (try linarith))
 rw [max_eq_right (by linarith:0≤ a+1/500)]
 constructor <;> linarith
set_option maxHeartbeats 1600000 in
lemma qlu (ha:0.07≤ a) (hb:a≤0.5) :
  ∀ᶠ X in atTop,3*amp a X≤ mesh a X ∧
    32*(amp a X:ℝ)^2*exp (0.00001*X)≤ mesh a X∧(mesh a X:ℝ)^2≤ big 10 X:=by
 have h1 : ∀ᶠ X in atTop,3*(amp a X:ℝ)≤ big (a+0.002) X:=by unfold amp; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff]);all_goals (try simp (disch:=linarith) only [max_eq_left,max_eq_right]);all_goals (try (repeat' apply And.intro) <;> linarith))
 have h2 : ∀ᶠ X in atTop,32*(amp a X:ℝ)^2*exp (0.00001*X)≤ big (a+0.002) X:=
  by unfold amp; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff]);all_goals (try simp (disch:=linarith) only [max_eq_left,max_eq_right]);all_goals (try (repeat' apply And.intro) <;> linarith))
 have h3 : ∀ᶠ X in atTop,(mesh a X:ℝ)^2≤ big 10 X:=by unfold mesh; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff]);all_goals (try simp (disch:=linarith) only [max_eq_left,max_eq_right]);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h1,h2,h3] with X h h' h''
 exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _),h'.trans (Nat.le_ceil _),h''⟩
end qJ
end qk
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P U:Finset ℂ} {E:Finset qf} {x:ℂ} {X K:ℝ} {m r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {v w:ℂ} {a b h T:ℝ} {i:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
open qn qa.qu
open qt qk qn qa.qu
namespace qJ
structure Scene (P:Finset ℂ) (F:qb) (b X:ℝ)
  extends qcq P F (exp (0.00001*X)) where
 o:Fin r
 long:big 10 X≤ chart.M o
 generate : ∀ E:Subfield ℂ,(∀ i,big 0.4 X≤ chart.M i→ chart.β i/chart.β o∈E)→ F.K≤ E
 deg:(F.degree:ℝ)≤ exp (0.00001*X)
 scale:W P.card=b*X
 large:1000 < b
 pos:1≤ X
 card:2≤ P.card
 few:ratio P≤1
 nonreal:qB F
namespace Scene
variable (s₀:Scene P F b X)
def axis:=s₀.chart.β s₀.o
def part (a:ℝ):=window s₀.chart.β s₀.chart.M (mesh a X)
def seed (a:ℝ):=inner s₀.chart.β s₀.chart.M (mesh a X)
lemma jW:s₀.axis≠0:=s₀.chart.proper.nonzero _
lemma vm:s₀.axis∈integral F:=
 qy (s₀.chart.qbp s₀.whole _)
include s₀
lemma inP : ∀ x∈P,x∈integral F:=fun _ hx=>qy (s₀.whole _ hx)
lemma xp:0≤ X:=zero_le_one.trans s₀.pos
lemma qcX:L P.card=exp (b*X):=by
 rw [←s₀.scale,W,exp_log]
 unfold L
 apply Real.log_pos
 have hp:=s₀.card
 have h:2≤(P.card:ℝ):=by exact_mod_cast hp
 linarith
lemma total:2*(P.card:ℝ)=big b X:=by
 rw [big,←s₀.qcX,L,exp_log]
 have:=s₀.card
 have h:0 < P.card:=by omega
 positivity
lemma qlB (hx:x∈s₀.part a) :
  Whole F x (8*exp (big 0.00001 X)):=
 s₀.chart.whole s₀.whole ((qbq _ (qaa _ _)).trans s₀.chart.proper.image.subset hx)
lemma jc (hx:x∈P-P) :
  Whole F x (exp (big 0.00001 X)+exp (big 0.00001 X)):=by
 obtain ⟨v,hv,w,hw,rfl⟩:=mem_sub.mp hx
 exact (s₀.whole _ hv).sub (s₀.whole _ hw)
end Scene
structure qT (s₀:Scene P F b X) (a:ℝ):Prop where
 reg:jr (integral F) P s₀.chart.U (s₀.part a) (s₀.seed a) (amp a X) (budget X)
  (cutoff a X P.card)
 trials : ∀ (𝒯:Finset (Finset (Place F.K))),(∀ T∈𝒯,
  qck F s₀.axis (amp a X) (expLen X) T) → ∀ m,0 < m →
    js (integral F) (label F m) 𝒯 (s₀.part a) (s₀.seed a) (amp a X) (tariff X)
 price:10*(budget X)^2*tariff X/amp a X≤ dust (a-0.01) X
end qJ
end qk
end qa.qd
end
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P V U:Finset ℂ} {x y p:ℂ} {s:qf} {X K:ℝ} {m r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {a b h T:ℝ}
open NumberField qa.qe
open scoped nonZeroDivisors
namespace qk
open qa.qr
open qn qa.qu
variable {T₀:Finset (Place F.K)}
open qt qk qn qa.qu
namespace qJ
variable {𝒯:Finset (Finset (Place F.K))} {s₀:Scene P F b X}
lemma qnV :
  ∀ᶠ X in atTop,2*exp (0.00001*X)*(Real.log 16+big 0.00001 X)+1≤ big 0.001 X:=by
 ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff]);all_goals (try simp (disch:=linarith) only [max_eq_left,max_eq_right]);all_goals (try (repeat' apply And.intro) <;> linarith))
set_option maxHeartbeats 1600000 in
lemma qbG (ha:0.07≤ a) (hb:a≤0.5) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (s₀:Scene P F b X),qT s₀ a:=by
 filter_upwards [qjw ha,qlu ha hb,qog ha,qnV] with X he hm ht hc
 intro P F b s
 have hu:(Fintype.card (Fin s.r):ℝ)≤ exp (0.00001*X):=by
  rw [Fintype.card_fin]; exact s.rank
 have hy:(2*(mesh a X:ℝ))^(2*s.r)*(2*budget X*cutoff a X P.card)≤ s.chart.U.card:=by
  have h₁:(P.card:ℝ)≤ big 0.00001 X*s.chart.U.card:=s.size
  unfold cutoff
  rw [vd]
  calc
    _=((2*(mesh a X:ℝ))^(2*s.r)*(2*budget X))*P.card/big (a+0.008) X:=by ring
    _≤_:=by
      rw [div_le_iff₀ (qE ..)]
      have hb₀:0≤ budget X:=(exp_pos _).le
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
      rw [←mul_assoc,mul_comm (s.chart.U.card:ℝ)]
      exact mul_le_mul_of_nonneg_right (ht s.r s.rank) (Nat.cast_nonneg _)
 have hmesh:mesh a X^2≤ s.chart.M s.o:=by exact_mod_cast hm.2.2.trans s.long
 refine ⟨qoj s.chart s.small s.doubling hu s.inP (qfD _ _) (qek ..) hm.1
  ((mul_le_mul_of_nonneg_left hu (by positivity)).trans hm.2.1)
  (by rw [Fintype.card_fin]; exact hy),?_,he⟩
 intro 𝒯 h𝒯 m hm
 refine qlX (fun x hx=>s.qlB hx) ?_ (exp_pos _).le h𝒯
  s.vm s.jW (qkq _ (qfD _ _) hmesh) hm
 rw [show 8*exp (big 0.00001 X)+8*exp (big 0.00001 X)=16*exp (big 0.00001 X) by ring,
  Real.log_mul (by norm_num) (exp_pos _).ne',log_exp]
 have h₀:0≤ log 16:=Real.log_nonneg (by norm_num)
 have h₁:=qE 0.00001 X
 exact (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.deg
  (by norm_num:(0:ℝ)≤2)) (by positivity)) 1).trans hc
def eligible (s₀:Scene P F b X) (a:ℝ) (T:Finset (Place F.K)):=
 qck F s₀.axis (amp a X) (expLen X) T
def fills (s₀:Scene P F b X) (a:ℝ) (m:ℕ) (T:Finset (Place F.K)):=
 (s₀.part a).image (label F m T)=univ
def cost (F:qb) (T:Finset (Place F.K)) (U V:Finset ℂ):=
 jZ (label F 1 T) U V
lemma qT.error (h:qT s₀ a) (he : ∀ T∈𝒯,eligible s₀ a T)
  (hq : ∀ T∈𝒯,exp (qn.price T)≤ cutoff a X P.card) (hu:U⊆P) (hv:V⊆P) :
  ∑ T∈𝒯,cost F T U V≤ dust (a-0.01) X*(P.card:ℝ)^2:=by
 have hg:=h.trials 𝒯 he 1 (by decide)
 refine (h.reg.qiJ hg ?_ hu hv).trans (mul_le_mul_of_nonneg_right h.price (sq_nonneg _))
 exact fun T hT=>by rw [res_q,qce,Nat.cast_one,one_mul]; exact hq T hT
lemma qT.bad (h:qT s₀ a) (he : ∀ T∈𝒯,eligible s₀ a T)
  (hm:0 < m) (hf : ∀ T∈𝒯, ¬ fills s₀ a m T)
  (hc : ∀ T∈𝒯,pop (label F m T) P≤ cutoff a X P.card) :
  ∑ T∈𝒯,((hits (label F m T) P P).card:ℝ)≤ dust (a-0.01) X*(P.card:ℝ)^2:=by
 refine (h.reg.qhR (h.trials 𝒯 he m hm) hf hc).trans
  (mul_le_mul_of_nonneg_right (le_trans ?_ h.price) (sq_nonneg _))
 exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  (exp_pos _).le) (Nat.cast_nonneg _)
lemma qT.rich (h:qT s₀ a) (he:fills s₀ a m T₀) :
  exp (m*qn.price T₀)≤ budget X*pop (label F m T₀) P:=by
 rw [←qce,←res_q]
 exact h.reg.qha (vI _) he
lemma qT.classes (h:qT s₀ a) (hv:V⊆P)
  (hc : ∀ x∈V, ∀ y∈V,x≠y → ∀ p∈T₀,(m:ℤ)≤ step F (x-y) p) :
  (V.card:ℝ)*pop (label F m T₀) P≤ budget X*P.card:=by
 refine h.reg.classes (vI _) hv ?_
 intro x hx y hy
 by_cases he:x=y
 ·rw [he]
 exact (qca (s₀.inP _ (hv hx)) (s₀.inP _ (hv hy)) he).mpr (hc _ hx _ hy he)
end qJ
end qk
end qa.qd
end
end
section
section
open Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qd
open qc qi qa.ql
variable {P V U A B:Finset ℂ} {D E:Finset qf} {S:Finset qj} {g:qc} {x y p t z:ℂ} {s:qf} {c:qj} {C H R J N X Y K:ℝ} {k m n r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v w:ℂ} {a b d e h Z T:ℝ} {i j l:ℕ}
open NumberField qa.qe
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
namespace qk
open qa.qr
variable {α:Type} {c₀:ℂ}
open qn qa.qu
variable {p₀ q₀:Place F.K} {v₀:𝓞 F.K} {T₀ S₀:Finset (Place F.K)}
open qt qk qn qa.qu
namespace qJ
variable {ω ε:ℝ}
variable {s₀:Scene P F b X}
def jU (F:qb) (z:ℂ):=
 Function.Injective fun σ:F.K →+* ℂ=>σ (pick F z)
lemma qmc (F:qb) (v:𝓞 F.K) :
  pick F (F.evalC v)=(v:F.K):=by
 apply Subtype.ext
 exact qD (show F.evalC v∈F.K from (v:F.K).property)
lemma qml (hs:jU F (F.evalC v₀)) :
  LinearIndependent ℚ (fun i:Idx F=>(v₀:F.K)^i.val):=by
 let e:Idx F ≃ (F.K →+* ℂ):=
  Fintype.equivOfCardEq (by rw [Embeddings.card]; exact Fintype.card_fin _)
 let z i:=e i (v₀:F.K)
 have hz:Function.Injective z:=by
  intro i j he
  apply e.injective
  apply hs
  rw [qmc]
  exact he
 rw [Fintype.linearIndependent_iff]
 intro g hg i
 have he:(Matrix.vandermonde z).mulVec (fun j=>(g j:ℂ))=0:=by
  ext j:1
  have hh:=congrArg (e j) hg
  simp only [map_sum,Rat.smul_def,map_mul,map_ratCast,map_pow,map_zero] at hh
  simp only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,z,Pi.zero_apply]
  simpa only [mul_comm] using hh
 have hh:=Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hz) he
 exact Rat.cast_eq_zero.mp (show (g i:ℂ)=0 from congrFun hh i)
lemma qmk (ha:0≤ a) (hs:jU F (F.evalC v₀))
  (hv:v₀∈qe.box F.K (exp a)) :
  ∃ B:Frame F (F.degree*a), ∀ i,B.v i=v₀^(i:ℕ):=by
 have:NeZero F.degree:=⟨F.qdM.ne'⟩
 have hh:Fintype.card (Idx F)=Module.finrank ℚ F.K:=Fintype.card_fin _
 let B:=basisOfLinearIndependentOfCardEqFinrank (qml hs) hh
 refine ⟨⟨fun i=>v₀^(i:ℕ),B,?_,?_⟩,fun _=>rfl⟩
 ·intro i
  unfold B
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  simp
 intro i
 apply qe.qA.mpr
 intro τ
 rw [map_pow,norm_pow,exp_nat_mul]
 exact (pow_le_pow_left₀ (norm_nonneg _) (qe.qA.mp hv τ) _).trans
  (pow_le_pow_right₀ (one_le_exp_iff.mpr ha) i.isLt.le)
lemma qkw (B:Frame F a) (z:𝓞 F.K) :
  (B.mat.det:𝓞 F.K)*z = ∑ i,(B.rep z i:𝓞 F.K)*B.v i:=by
 apply qaA F
 simp only [map_mul,map_intCast,map_sum]
 exact B.qeP z
abbrev proj (p:Place L₀):=Ideal.Quotient.mk p.asIdeal
lemma qcS (p:Place L₀) (k:ℤ) :
  (k:𝓞 L₀)∈p.asIdeal ↔ (prime p:ℤ) ∣ k:=by
 rw [←Ideal.mem_span_singleton,(lives p).over,Ideal.mem_under,algebraMap_int_eq]
 rfl
lemma qaB (p:Place L₀) (k:ℤ) :
  proj p (k:𝓞 L₀)=0 ↔ (prime p:ℤ) ∣ k:=by
 rw [proj,Ideal.Quotient.eq_zero_iff_mem,qcS]
lemma qks (p:Place L₀) (k:ℤ) :
  ∃ i∈range (prime p),proj p (k:𝓞 L₀)=proj p (i:𝓞 L₀):=by
 have hp:(0:ℤ) < prime p:=by exact_mod_cast (natPrime p).pos
 have hz:=Int.emod_nonneg k hp.ne'
 have hl:=Int.emod_lt_of_pos k hp
 refine ⟨(k % (prime p:ℤ)).toNat,mem_range.mpr (by omega),?_⟩
 rw [←Int.cast_natCast,Int.toNat_of_nonneg hz,proj,Ideal.Quotient.eq,
  ←Int.cast_sub,qcS,Int.dvd_iff_emod_eq_zero,Int.sub_emod]
 simp
lemma qnh (p:Place L₀) {k:ℤ} (hk : ¬ (prime p:ℤ) ∣ k)
  (hs : ∀ v:𝓞 L₀, ∃ i:ℤ,proj p ((k:𝓞 L₀)*v)=proj p (i:𝓞 L₀)) :
  Ideal.absNorm p.asIdeal=prime p:=by
 apply Nat.le_antisymm _ (jx.qbF _)
 let:Fintype ((𝓞 L₀) ⧸ p.asIdeal):=resFintype (primeNZ p)
 let f (x:(𝓞 L₀) ⧸ p.asIdeal):=proj p (k:𝓞 L₀)*x
 let g (i:ℕ):=proj p (i:𝓞 L₀)
 have hn:proj p (k:𝓞 L₀)≠0:=mt (qaB _ _).mp hk
 have hi:Function.Injective f:=fun _ _ e=>mul_left_cancel₀ hn e
 have he:univ.image f⊆(range (prime p)).image g:=by
  refine image_subset_iff.mpr fun y _ => ?_
  obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective (I:=p.asIdeal) y
  obtain ⟨k',hk'⟩:=hs v
  obtain ⟨j,hj,he⟩:=qks p k'
  rw [map_mul] at hk'
  exact mem_image.mpr ⟨j,hj,(hk'.trans he).symm⟩
 have ht:=(card_le_card he).trans card_image_le
 rw [card_image_of_injective _ hi,card_range,card_univ] at ht
 exact (qdm (primeNZ p)).symm.le.trans ht
lemma qni {p q:Place L₀} {k:ℤ} (hk : ¬ (prime p:ℤ) ∣ k)
  (he:prime p=prime q)
  (hs : ∀ v:𝓞 L₀, ∃ i:ℤ,proj p ((k:𝓞 L₀)*v)=proj p (i:𝓞 L₀) ∧
    proj q ((k:𝓞 L₀)*v)=proj q (i:𝓞 L₀)):p=q:=by
 apply IsDedekindDomain.HeightOneSpectrum.ext
 ext v
 obtain ⟨i,hp,hq⟩:=hs v
 have hn:proj p (k:𝓞 L₀)≠0:=mt (qaB _ _).mp hk
 have hn':proj q (k:𝓞 L₀)≠0:=mt (qaB _ _).mp (by rwa [←he])
 have hf:proj p ((k:𝓞 L₀)*v)=0 ↔ proj q ((k:𝓞 L₀)*v)=0:=by
  rw [hp,hq,qaB,qaB,he]
 rw [map_mul,map_mul,mul_eq_zero,mul_eq_zero,or_iff_right hn,or_iff_right hn',
  proj,proj,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem] at hf
 exact hf
def qcn (F:qb) (v:ℂ) (p:Place F.K):Prop:=
 p∈supp F v∧(Ideal.absNorm p.asIdeal≠prime p ∨
  ∃ q∈supp F v,prime p=prime q∧p≠q)
lemma qcQ (B:Frame F a) (hv : ∀ i,B.v i=v₀^(i:ℕ))
  {t:ℤ} (he:proj p₀ v₀=proj p₀ (t:𝓞 F.K)) (w:𝓞 F.K) :
  proj p₀ ((B.mat.det:𝓞 F.K)*w) =
    proj p₀ ((∑ i,B.rep w i*t^(i:ℕ):ℤ):𝓞 F.K):=by
 rw [qkw]
 simp only [hv,map_sum,map_pow,map_mul,Int.cast_sum,Int.cast_mul,Int.cast_pow,he]
lemma qjj (B:Frame F a) (hv : ∀ i,B.v i=v₀^(i:ℕ))
  (hd:qcn F v p₀) {t:ℤ}
  (he : ∀ p∈supp F v,proj p v₀=proj p (t:𝓞 F.K)) :
  (prime p₀:ℤ) ∣ B.mat.det:=by
 by_contra hn
 obtain ⟨hp,hp'⟩:=hd
 rcases hp' with h|⟨q,hq,hq',hn'⟩
 ·exact h (qnh p₀ hn fun w=>⟨_,qcQ B hv (he _ hp) w⟩)
 exact hn' (qni hn hq' fun w =>
  ⟨_,qcQ B hv (he _ hp) w,qcQ B hv (he _ hq) w⟩)
lemma qmp (hx:x∈integral F) (hn:x≠0) (hp:p₀∈supp F x) :
  proj p₀ (reprZ F x)=0:=by
 have hh:=(jH hx hn).mp hp
 rw [vY hx hn] at hh
 have ho:=(jR p₀ (m:=1) (qH (vX hx hn))).mp (by omega)
 rw [pow_one,Ideal.dvd_iff_le,qe.qh,Ideal.span_singleton_le_iff_mem] at ho
 exact Ideal.Quotient.eq_zero_iff_mem.mpr ho
lemma qmO (F:qb) (n:ℕ):reprZ F (n:ℂ)=n:=by
 rw [←map_natCast F.evalC,qdl]
lemma qns (hv:v∈integral F) (hn:v≠0)
  (hz':z≠0) (hw:m*z⁻¹∈integral F)
  (hp:p₀∈supp F v) (n:ℕ) :
  proj p₀ (reprZ F ((v+n*z)*(m*z⁻¹)))=proj p₀ (((n:ℤ)*m:ℤ):𝓞 F.K):=by
 have he:(v+n*z)*(m*z⁻¹)=v*(m*z⁻¹)+((n:ℕ)*m:ℕ):=by push_cast; field_simp
 rw [he,qgh (show v*(m*z⁻¹)∈integral F from F.evalC.range.mul_mem hv hw)
  (qy (vB F _)),qmN hv hw,qmO,map_add,map_mul,
  qmp hv hn hp,zero_mul,zero_add]
 push_cast; rfl
def road (A:Finset ℂ) (z w:ℂ) (n:ℕ):=
 (range n).filter fun i:ℕ=>w-(i:ℂ)*z∈A
lemma qmX (hs : ∀ x∈A, ∀ i < n,x+(i:ℂ)*z∈B)
  (hc : ∀ w∈B,((road A z w n).card:ℝ)≤ C) :
  (A.card:ℝ)*n≤ B.card*C:=by
 have he:(A.card:ℝ)*n = ∑ i∈range n,((B.filter fun w=>w - (i:ℂ)*z∈A).card:ℝ):=by
  rw [mul_comm,←nsmul_eq_mul,←card_range n,←sum_const,card_range]
  apply sum_congr rfl
  intro i hi
  have ht:B.filter (fun w=>w - (i:ℂ)*z∈A)=A.image (fun x=>x+(i:ℂ)*z):=by
    ext w
    rw [mem_filter,mem_image]
    exact ⟨fun h=>⟨_,h.2,sub_add_cancel ..⟩,by
      rintro ⟨x,hx,rfl⟩; exact ⟨hs _ hx _ (mem_range.mp hi),by simpa using hx⟩⟩
  rw [ht,card_image_of_injective _ (add_left_injective _)]
 rw [he,←nsmul_eq_mul,←sum_const]
 simp_rw [←sum_boole (fun w=>w - (_:ℂ)*z∈A) B]
 rw [sum_comm]
 simp_rw [sum_boole]
 exact sum_le_sum hc
def region (s₀:Scene P F b X):=P-P+s₀.chart.U
lemma qmI (s:Scene P F b X) :
  ((region s).card:ℝ)≤ budget X*P.card:=by
 refine (Nat.cast_le.mpr (card_le_card (add_subset_add_left (s:=P-P)
  s.chart.inside))).trans ?_
 rw [sub_add_eq_add_sub,←add_sub_assoc,sub_sub,←succ_nsmul',←succ_nsmul]
 exact qaz s.small s.doubling (by decide)
lemma qkn (s:Scene P F b X) (hu:v∈P-P) (i:Fin s.r) (hn:n≤ s.chart.M i) :
  v+(n:ℂ)*s.chart.β i∈region s:=by
 apply Finset.add_mem_add hu
 rw [←s.chart.proper.image]
 refine mem_image.mpr ⟨Pi.single i (n:ℤ),qV.mpr fun j => ?_,by simp [vL]⟩
 rw [interval,mem_Icc,Pi.single_apply]
 split <;> subst_vars <;> omega
lemma qbn (s:Scene P F b X) (hA:A⊆P-P) (i:Fin s.r)
  (hn:0 < n) (hm:n≤ s.chart.M i) (hC:0≤ C)
  (hc : ∀ w∈region s,((road A (s.chart.β i) w n).card:ℝ)≤ C) :
  (A.card:ℝ)≤ budget X*P.card*C/n:=by
 rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
 exact (qmX (fun _ hx _ hi=>qkn s (hA hx) _ (hi.le.trans hm)) hc).trans
  (mul_le_mul_of_nonneg_right (qmI s) hC)
lemma qaM (s:Scene P F b X) (hw:w∈region s) :
  Whole F w (10*exp (big 0.00001 X)):=by
 obtain ⟨v,hv,x,hx,rfl⟩:=mem_add.mp hw
 exact ((s.jc hv).add (s.chart.whole s.whole hx)).mono (le_of_eq (by unfold big; ring))
def coord (F:qb) (σ:F.K →+* ℂ) (z x:ℂ):=σ (pick F (x/z))
lemma Scene.qaQ (s:Scene P F b X) (i:Fin s.r):s.chart.β i∈integral F:=
 qy (s.chart.qbp s.whole _)
lemma Scene.qjq (s:Scene P F b X) (hh:σ≠τ) :
  ∃ i:Fin s.r,big 0.4 X≤ s.chart.M i ∧
    coord F σ s.axis (s.chart.β i)≠coord F τ s.axis (s.chart.β i):=by
 by_contra! h
 have hc:=s.generate ((σ.eqLocusField τ).map F.K.subtype) (by
  intro i hi
  have hu:=F.K.div_mem (in_K (s.qaQ i)) (in_K s.vm)
  exact Subfield.mem_map.mpr ⟨_,RingHom.mem_eqLocusField.mpr (h i hi),qD hu⟩)
 apply hh
 ext x
 obtain ⟨y,hy,he⟩:=Subfield.mem_map.mp (hc x.property)
 have ht:y=x:=Subtype.ext he
 exact ht ▸ RingHom.mem_eqLocusField.mp hy
lemma qaJ (F:qb) (n:ℕ):pick F (n:ℂ)=n:=by
 apply Subtype.ext
 rw [qD (in_K (qy (vB F _)))]
 simp
lemma qcE (σ:F.K →+* ℂ) (hz:z∈F.K) (hw:w∈F.K) (hv:v∈F.K)
  (n:ℕ) :
  coord F σ z (w - n*v)=coord F σ z w - n*coord F σ z v:=by
 unfold coord
 rw [sub_div,mul_div_assoc,qfS (F.K.div_mem hw hz)
  (F.K.mul_mem (in_K (qy (vB F _))) (F.K.div_mem hv hz)),
  qbb (in_K (qy (vB F _))) (F.K.div_mem hv hz),qaJ,map_sub,map_mul,map_natCast]
lemma qnl (s:Scene P F b X) (hw:w∈region s)
  (he : ∀ x∈A,coord F σ s.axis x=coord F τ s.axis x)
  {i:Fin s.r} (hd:coord F σ s.axis (s.chart.β i)≠coord F τ s.axis (s.chart.β i)) :
  (road A (s.chart.β i) w n).card≤1:=by
 have hr (j:ℕ) (hj:j∈road A (s.chart.β i) w n) :
    (j:ℂ)*(coord F σ s.axis (s.chart.β i) - coord F τ s.axis (s.chart.β i)) =
      coord F σ s.axis w - coord F τ s.axis w:=by
  have hb:=he _ (mem_filter.mp hj).2
  simp only [qcE _ (in_K s.vm) (in_K (qy (qaM s hw)))
    (in_K (s.qaQ _))] at hb
  rw [mul_sub]
  linear_combination -hb
 apply card_le_one.mpr
 intro j hj k hk
 exact Nat.cast_injective (R:=ℂ) (mul_right_cancel₀ (sub_ne_zero.mpr hd)
  ((hr _ hj).trans (hr _ hk).symm))
set_option maxHeartbeats 1600000 in
lemma qnm (s:Scene P F b X) (hA:A⊆P-P)
  (he : ∀ x∈A, ¬ jU F (x/s.axis)) :
  (A.card:ℝ)≤(F.degree:ℝ)^2*(budget X*P.card/big 0.4 X):=by
 let R:Finset ((F.K →+* ℂ) × (F.K →+* ℂ)):=univ
 have hr:(R.card:ℝ)=(F.degree:ℝ)^2:=by
  rw [show R=univ from rfl,card_univ,Fintype.card_prod,Embeddings.card]
  simp [qb.degree,sq]
 rw [←hr]
 refine qbT (I:=R) (fun x u=>u.1≠u.2∧coord F u.1 s.axis x=coord F u.2 s.axis x)
  ?_ ?_
 ·intro x hx
  have hh:=he x hx
  unfold jU Function.Injective at hh
  push Not at hh
  obtain ⟨σ,τ,hh,hn⟩:=hh
  exact ⟨(σ,τ),mem_univ _,hn,hh⟩
 rintro ⟨σ,τ⟩ _ A' hh hf
 have hb:0 < budget X:=exp_pos _
 have hp:=qE 0.4 X
 rcases A'.eq_empty_or_nonempty with he|⟨z,hz⟩
 ·rw [he,card_empty,Nat.cast_zero]
  positivity
 obtain ⟨i,hi,hd⟩:=s.qjq (hf _ hz).1
 have hn:=Nat.cast_pos.mp (hp.trans_le hi)
 refine (qbn s (hh.trans hA) i hn le_rfl (by norm_num:(0:ℝ)≤1) ?_).trans ?_
 ·intro w hw
  exact_mod_cast qnl s hw (fun _ h=>(hf _ h).2) hd
 rw [mul_one]
 exact div_le_div_of_nonneg_left (by positivity) hp hi
def Extra (F:qb) (z v:ℂ) (p:Place F.K):Prop:=rates F v p < rates F z p
lemma qjF (hz:z∈F.K) (hv:v∈F.K) (hz':z≠0) (hv':v≠0) :
  Extra F z v p₀ ↔ step F z p₀ < step F v p₀:=by
 rw [Extra,qn.step,qn.step,neg_lt_neg_iff,
  WithZero.log_lt_log (jE hv hv' _) (jE hz hz' _)]
lemma qkr (p:Place L₀) (t:ℤ) :
  val p (t:L₀) < 1 ↔ (prime p:ℤ) ∣ t:=by
 rw [←qcS,←p.valuation_lt_one_iff_mem (K:=L₀)]
 change _ ↔ val p (algebraMap (𝓞 L₀) L₀ (t:𝓞 L₀)) < 1
 rw [map_intCast (algebraMap (𝓞 L₀) L₀)]
lemma qeR (hw:w∈F.K) (hz:z∈F.K)
  (hi:Extra F z (w-i*z) p₀) (hj:Extra F z (w-j*z) p₀) :
  i ≡ j [MOD prime p₀]:=by
 have hh (t:ℕ):pick F (w-t*z)=pick F w - (t:F.K)*pick F z:=by
  have hn:=in_K (qy (vB F t))
  rw [qfS hw (F.K.mul_mem hn hz),qbb hn hz,qaJ]
 have he:=((val p₀).map_sub (pick F (w-i*z)) (pick F (w-j*z))).trans_lt (max_lt hi hj)
 rw [hh,hh,sub_sub_sub_cancel_left,←sub_mul,map_mul] at he
 rw [Nat.modEq_iff_dvd,←qkr,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
 by_contra! ht
 exact he.not_ge (le_mul_of_one_le_left zero_le ht)
lemma qeS (hw:w∈F.K) (hz:z∈F.K) (hn:n≤ prime p₀)
  {J:Finset ℕ} (hj:J⊆range n) (h : ∀ i∈J,Extra F z (w-i*z) p₀) :
  J.card≤1:=by
 refine card_le_one.mpr fun i hi j hj'=>(qeR hw hz (h i hi) (h j hj')).eq_of_lt_of_lt
  ((mem_range.mp (hj hi)).trans_le hn) ((mem_range.mp (hj hj')).trans_le hn)
lemma qfz (p:Place L₀) {k:ℤ} (hk:k≠0) :
  p∈qP.pool L₀ k.natAbs ↔ (prime p:ℤ) ∣ k:=by
 rw [qP.qde (Int.natAbs_pos.mpr hk),qP.qdD,Ideal.dvd_iff_le,
  qe.qh,Ideal.span_singleton_le_iff_mem,qfF,Int.ofNat_dvd_left]
lemma qfW (K:Type) [Field K] [NumberField K] {k:ℤ} (hk:k≠0)
  (hb : |(k:ℝ)| ≤ exp a) :
  ((qP.pool K k.natAbs).card:ℝ)≤2*Module.finrank ℚ K*a:=by
 refine (qP.qfX K (Int.natAbs_pos.mpr hk)).trans
  (mul_le_mul_of_nonneg_left ?_ (by positivity))
 rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
 exact (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) hb).trans_eq (Real.log_exp _)
lemma qnj (hz:z∈F.K) (hz':z≠0)
  (hw:w∈F.K) (hm:0 < m) (i:ℕ)
  (hs:jU F ((w-i*z)/z)):jU F (w*(m*z⁻¹)):=by
 intro σ τ he
 change σ (pick F (w*(m*z⁻¹)))=τ (pick F (w*(m*z⁻¹))) at he
 rw [show w*(m*z⁻¹)=(m:ℂ)*(w/z) by rw [div_eq_mul_inv]; ring,
  qbb (in_K (qy (vB F _))) (F.K.div_mem hw hz),qaJ,map_mul,map_mul,
  map_natCast,map_natCast] at he
 have hn:=mul_left_cancel₀ (show (m:ℂ)≠0 by exact_mod_cast hm.ne') he
 apply hs
 change coord F σ z _=coord F τ z _
 rw [qcE _ hz hw hz,qcE _ hz hw hz]
 unfold coord
 rw [hn,div_self hz',show pick F 1=1 by simpa using qaJ F 1,map_one,map_one]
def vN (F:qb) (X:ℝ):=
 (F.degree+1)*(10+big 0.00001 X)
def detCost (F:qb) (X:ℝ):=2*F.degree*qG F (F.degree*vN F X)
lemma qeY (F:qb) (X:ℝ):0 < vN F X:=by
 unfold vN; have:=qE 0.00001 X; positivity
lemma qeG (F:qb) (X:ℝ):0≤ detCost F X:=by
 have:=qeY F X
 unfold detCost qG; positivity
lemma qnr (s:Scene P F b X) (hw:w∈region s) :
  ∃ m:ℕ,0 < m∧(m:ℂ)*s.axis⁻¹∈integral F ∧
    Whole F (w*(m*s.axis⁻¹)) (exp (vN F X)):=by
 let H:=exp (10+big 0.00001 X)
 have hb:10*exp (big 0.00001 X)≤ H:=by
  unfold H
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10]) (exp_pos _).le
 have ha:Whole F s.axis H:=by
  refine (s.chart.qbp s.whole s.o).mono (le_trans ?_ hb)
  change 8*exp (big 0.00001 X)≤_
  exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
 have hp:1≤ H:=by unfold H; apply one_le_exp_iff.mpr; have:=qE 0.00001 X; positivity
 obtain ⟨m,hm,_,hi⟩:=qgG ha s.jW hp
 refine ⟨m,hm,qy hi,((qaM s hw).mono hb |>.mul hi).mono ?_⟩
 rw [vN,add_mul,one_mul,exp_add,exp_nat_mul,mul_comm]
def jV (s:Scene P F b X) (n:ℕ) (v:ℂ):=
 ∃ p:Place F.K,n≤ prime p∧Extra F s.axis v p∧qcn F v p
set_option maxHeartbeats 1600000 in
lemma qjd (s:Scene P F b X) (hw:w∈region s) (ha:A⊆P-P)
  (he : ∀ v∈A,v≠0∧jV s n v∧jU F (v/s.axis)) :
  ((road A s.axis w n).card:ℝ)≤ detCost F X:=by
 have hw':=in_K (qy (qaM s hw))
 have hz:=in_K s.vm
 obtain ⟨m,hm,ht,hr⟩:=qnr s hw
 let Z:=road A s.axis w n
 rcases Z.eq_empty_or_nonempty with hn|⟨i,hi⟩
 ·rw [show road A s.axis w n = ∅ from hn,card_empty,Nat.cast_zero]
  exact qeG _ _
 have hs:=qnj hz s.jW hw' hm i (he _ (mem_filter.mp hi).2).2.2
 rw [←jL (qy hr)] at hs
 obtain ⟨B,hb⟩:=qmk (qeY F X).le hs (qgi hr)
 let I:=qP.pool F.K B.mat.det.natAbs
 have hk:(I.card:ℝ)≤ detCost F X:=qfW F.K B.qbA B.jP
 have hl : ∀ j∈Z, ∃ p∈I,n≤ prime p∧Extra F s.axis (w-j*s.axis) p:=by
  intro j hj
  have hh:=(mem_filter.mp hj).2
  obtain ⟨hn,⟨p,hp,he',hd⟩,_⟩:=he _ hh
  refine ⟨p,(qfz _ B.qbA).mpr ?_,hp,he'⟩
  apply qjj B hb hd (t:=(j:ℤ)*m)
  intro q hq
  simpa only [sub_add_cancel] using qns (qy (s.jc (ha hh))) hn
    s.jW ht hq j
 refine (qbT _ hl (C:=1) ?_).trans (by rw [mul_one]; exact hk)
 intro p hp J hj hi
 rcases J.eq_empty_or_nonempty with hn|⟨j,hj'⟩
 ·simp [hn]
 exact_mod_cast qeS hw' hz (hi _ hj').1 (hj.trans (filter_subset ..))
  (fun _ h=>(hi _ h).2)
lemma qjc (s:Scene P F b X) (ha:A⊆P-P) (hn:0 < n) (hl:n≤ s.chart.M s.o)
  (he : ∀ v∈A,v≠0∧jV s n v) :
  (A.card:ℝ)≤((F.degree:ℝ)^2*budget X/big 0.4 X +
    budget X*detCost F X/n)*P.card:=by
 let f v:=jU F (v/s.axis)
 have hu:=qnm s ((filter_subset (fun v => ¬ f v) A).trans ha)
  (fun _ h=>(mem_filter.mp h).2)
 have ht:=qbn s ((filter_subset f A).trans ha) s.o hn hl (qeG _ _)
  (fun _ hw=>qjd s hw ((filter_subset f A).trans ha)
    (fun v hv=>⟨(he _ (mem_filter.mp hv).1).1,(he _ (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩))
 have h₀:=card_filter_add_card_filter_not (s:=A) f
 rw [←h₀,Nat.cast_add]
 exact (add_le_add ht hu).trans_eq (by ring)
def baseprod (T:Finset (Place L₀)):=∏ p∈T,prime p
lemma qhV (T:Finset (Place L₀)):0 < baseprod T:=
 prod_pos fun _ _=>(natPrime _).pos
lemma qhT (T:Finset (Place L₀)) :
  (baseprod T:ℝ)⁻¹ = ∏ p∈T,(prime p:ℝ)⁻¹:=by
 rw [baseprod,Nat.cast_prod,prod_inv_distrib]
lemma qhU (h : ∀ p∈T₀,log (prime p)≤ Z) :
  (baseprod T₀:ℝ)≤ exp (T₀.card*Z):=by
 rw [baseprod,Nat.cast_prod,exp_nat_mul,←prod_const]
 exact prod_le_prod (fun _ _=>by positivity) fun p hp=>by
  simpa only [exp_log (qs.qR p)] using exp_le_exp.mpr (h _ hp)
lemma qiE (ht:qS T₀)
  (h : ∀ p∈T₀,i ≡ j [MOD prime p]):i ≡ j [MOD baseprod T₀]:=by
 rw [Nat.modEq_iff_dvd,Int.ofNat_dvd_left]
 apply prod_dvd_of_isRelPrime
 ·intro p hp q hq he
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (natPrime _) (natPrime _)).mpr
    (fun hh=>he (ht hp hq hh)))
 exact fun p hp=>Int.ofNat_dvd_left.mp (Nat.modEq_iff_dvd.mp (h _ hp))
lemma qmY (s:Scene P F b X) {i:Fin s.r}
  (ha:A⊆P-P) (ht:qS T₀) (hl:baseprod T₀≤ s.chart.M i)
  (he : ∀ v∈A, ∀ p∈T₀,Extra F (s.chart.β i) v p) :
  (A.card:ℝ)≤ budget X*P.card * ∏ p∈T₀,(prime p:ℝ)⁻¹:=by
 rw [←qhT,←div_eq_mul_inv,←mul_one (budget X*P.card)]
 refine qbn s ha _ (qhV _) hl zero_le_one ?_
 intro w hw
 suffices (road A (s.chart.β i) w (baseprod T₀)).card≤1 by exact_mod_cast this
 apply card_le_one.mpr
 intro u hu t ht'
 obtain ⟨hu,hu'⟩:=mem_filter.mp hu
 obtain ⟨hv,hv'⟩:=mem_filter.mp ht'
 exact (qiE ht (fun _ hp=>qeR (in_K (qy (qaM s hw)))
  (in_K (s.qaQ _)) (he _ hu' _ hp) (he _ hv' _ hp))).eq_of_lt_of_lt
    (mem_range.mp hu) (mem_range.mp hv)
def belowLog (L₀:Type) [Field L₀] [NumberField L₀] (Z:ℝ):=
 (places L₀ (exp (Module.finrank ℚ L₀*Z))).filter fun p=>log (prime p)≤ Z
lemma vn:p₀∈belowLog F.K Z ↔ log (prime p₀)≤ Z:=by
 rw [belowLog,mem_filter,qaH,and_iff_right_of_imp]
 intro h
 rw [exp_nat_mul]
 have h₁:(prime p₀:ℝ)≤ exp Z:=
  (exp_log (qs.qR _)).symm.le.trans (exp_le_exp.mpr h)
 refine le_trans ?_ (pow_le_pow_left₀ (qs.qR _).le h₁ _)
 unfold qm
 exact_mod_cast jx.qlD p₀
def excesses (F:qb) (Z:ℝ) (z x:ℂ):=
 (belowLog F.K Z).filter fun p=>Extra F z x p
lemma vU:p₀∈excesses F Z z x ↔ log (prime p₀)≤ Z∧Extra F z x p₀:=by
 rw [excesses,mem_filter,vn]
lemma qim (ht:F.degree*k < T₀.card) :
  ∃ S⊆T₀,S.card=k∧qS S:=by
 have ht':T₀.card≤ F.degree*(T₀.image prime).card:=by
  apply card_le_mul_card_image_of_maps_to (fun _ h=>mem_image_of_mem _ h)
  exact fun n _=>Nat.cast_le (α:=ℝ) |>.mp (jx.qaf T₀ n)
 have hm:k≤(T₀.image prime).card:=
  le_of_not_ge fun h=>ht.not_ge (ht'.trans (Nat.mul_le_mul_left _ h))
 obtain ⟨U,hu,hc⟩:=exists_subset_card_eq hm
 obtain ⟨S,hs,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=prime)
  (T₀:Set (Place F.K)) U (by rw [Set.SurjOn,←coe_image]; exact hu)
 exact ⟨S,hs,(card_image_of_injOn hi).symm.trans (by rw [he,hc]),hi⟩
set_option maxHeartbeats 1600000 in
lemma qlf (s:Scene P F b X) (ha:A⊆P-P) {i:Fin s.r}
  (hz:0≤ Z) (hi:exp (k*Z)≤ s.chart.M i)
  (he : ∀ v∈A,F.degree*k < (excesses F Z (s.chart.β i) v).card) :
  (A.card:ℝ)≤ budget X*P.card *
    exp (exp 1*((12+8*log (Z+1))*F.degree) - k):=by
 let I:=belowLog F.K Z
 let J:=(I.powersetCard k).filter qS
 let f (p:Place F.K):=(prime p:ℝ)⁻¹
 have hj (T) (ht:T∈J):T⊆I∧T.card=k∧qS T:=by
  have h:=mem_filter.mp ht
  exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,h.2⟩
 have hn:=qjx (T:=I) (D:=J) (f:=f)
  (fun _ _=>by unfold f; positivity) (fun _ ht=>⟨(hj _ ht).1,(hj _ ht).2.1.ge⟩)
  (show (0:ℝ)≤1 by norm_num)
 have hh : ∑ p∈I,f p≤(12+8*log (Z+1))*F.degree:=
  qs.qdh hz fun _ hp=>vn.mp hp
 rw [mul_one] at hn
 have hp:0≤ budget X:=(exp_pos _).le
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn.trans (exp_le_exp.mpr
  (sub_le_sub (mul_le_mul_of_nonneg_left hh (exp_pos _).le) le_rfl)))
  (mul_nonneg hp (Nat.cast_nonneg P.card)))
 rw [Finset.mul_sum]
 refine qbU (I:=J) (fun v T => ∀ p∈T,Extra F (s.chart.β i) v p) ?_ _ ?_
 ·intro v hv
  obtain ⟨T,ht,hk,hd⟩:=qim (he _ hv)
  exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans (filter_subset ..),hk⟩,hd⟩,
    fun p hp=>(mem_filter.mp (ht hp)).2⟩
 intro T ht B hb he
 obtain ⟨hu,hk,hd⟩:=hj _ ht
 refine qmY s (hb.trans ha) hd ?_ he
 exact Nat.cast_le.mp ((qhU (fun _ hp=>vn.mp (hu hp))).trans
  (by rw [hk]; exact hi))
lemma qcc (F:qb) (p:Place F.K) :
  prime (F.mirror.act p)=prime p:=by
 symm
 apply (Nat.Prime.dvd_iff_eq (natPrime p) (natPrime _).ne_one).mp
 rw [←qfG _ (natPrime p).ne_zero,←qfJ (Nat.cast_ne_zero.mpr (natPrime p).ne_zero),
  map_natCast,qfG _ (natPrime p).ne_zero]
def excluded (s:Scene P F b X):=barred F
 (supp F s.axis ∪ qP.pool F.K (NumberField.discr F.K).natAbs)
lemma qqS (s:Scene P F b X):F.mirror.act p₀∈excluded s ↔ p₀∈excluded s:=
 ⟨fun h=>(F.mirror.inv p₀) ▸ qoK h,fun h=>qoK h⟩
lemma outside (s:Scene P F b X) (h:p₀ ∉ excluded s) :
  step F s.axis p₀=0 ∧ ¬(prime p₀:ℤ) ∣ NumberField.discr F.K:=by
 have hd:p₀ ∉ (supp F s.axis ∪ qP.pool F.K (NumberField.discr F.K).natAbs):=
  fun e=>h (mem_union_left _ e)
 simp only [mem_union,jH s.vm s.jW,qfz _ (discr_ne_zero _)] at hd
 exact ⟨by have:=vF s.vm s.jW p₀; omega,fun e=>hd (Or.inr e)⟩
lemma qdO (s:Scene P F b X) (h:p₀ ∉ excluded s)
  (hv:v∈integral F) (hn:v≠0) :
  p₀∈supp F v ↔ Extra F s.axis v p₀:=by
 rw [qjF (in_K s.vm) (in_K hv) s.jW hn,(outside s h).1,jH hv hn]
 omega
def qbt (F:qb) (X:ℝ):=
 2*(2*F.degree*(log 8+big 0.00001 X) +
  2*F.degree*qG F (F.degree*big 0.00001 X))
lemma qjE (s:Scene P F b X) :
  ((excluded s).card:ℝ)≤ qbt F X:=by
 have hs:=qed (s.chart.qbp s.whole s.o) s.jW
 rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hs
 have hd:=qhn s.toqcq
 have hp:=qfW F.K (discr_ne_zero F.K)
  (by rw [←Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))]
      exact hd :
    |(NumberField.discr F.K:ℝ)| ≤ exp (qG F (F.degree*big 0.00001 X)))
 unfold excluded qbt
 refine (Nat.cast_le.mpr (qgQ _)).trans ?_
 rw [Nat.cast_mul,Nat.cast_ofNat]
 exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_union_le _ _)).trans
  (by rw [Nat.cast_add]; exact add_le_add hs hp)) (by norm_num)
def freeze (s:Scene P F b X) (x:ℂ):=
 (s.chart.label x,s.chart.lowPart (exp (0.05*X)) x)
def wide (s:Scene P F b X):=(univ:Finset (Fin s.r)).filter
 fun i=>big 0.05 X≤ s.chart.M i
lemma qdI (s:Scene P F b X) {i:Fin s.r} :
  i∈wide s ↔ big 0.05 X≤ s.chart.M i:=by simp [wide]
lemma qeZ (s:Scene P F b X) {H:AddSubgroup ℂ}
  (h : ∀ i∈wide s,s.chart.β i∈H)
  (hx:x∈P) (hy:y∈P) (he:freeze s x=freeze s y) :
  x-y∈H:=by
 obtain ⟨hl,hu⟩:=Prod.mk.inj he
 have hd:x-y=form s.chart.β (s.chart.coeff x - s.chart.coeff y):=by
  rw [vM]
  exact (congrArg₂ (· - ·) (s.chart.value _ hx) (s.chart.value _ hy)).trans
    (by rw [hl,add_sub_add_left_eq_sub])
 rw [hd,form]
 apply H.sum_mem
 intro i _
 by_cases hi:i∈wide s
 ·rw [←zsmul_eq_mul]
  exact H.zsmul_mem (h _ hi) _
 have he:(s.chart.M i:ℝ) < big 0.05 X:=lt_of_not_ge (mt (qdI _).mpr hi)
 have hh:=congrFun hu i
 simp only [Chart.lowPart,←show big 0.05 X=exp (exp (0.05*X)) by rfl,he,if_true] at hh
 simp [hh]
def qkU (F:qb) (p:Place F.K) (v:ℂ):AddSubgroup ℂ where
 carrier:={z | z∈F.K∧rates F z p≤ rates F v p}
 zero_mem':=⟨F.K.zero_mem,by rw [rates,show pick F 0=0 by simpa using qaJ F 0,Valuation.map_zero]; exact zero_le⟩
 add_mem':=by
  rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
  refine ⟨F.K.add_mem hx hy,?_⟩
  unfold rates
  rw [pick_add hx hy]
  exact ((val p).map_add ..).trans (max_le hx' hy')
 neg_mem':=by
  rintro x ⟨hx,hx'⟩
  have hh:pick F (-x) = -pick F x:=by
    apply Subtype.ext
    rw [qD (F.K.neg_mem hx),Subfield.coe_neg,qD hx]
  refine ⟨F.K.neg_mem hx,?_⟩
  unfold rates
  rw [hh,Valuation.map_neg]
  exact hx'
def sameIce (s₀:Scene P F b X) (s:qf):=(freeze s₀ s.1,freeze s₀ s.2)
lemma qfa (sh:Scene P F b X) {q:qf} (hs:s∈P ×ˢ P) (hq:q∈P ×ˢ P)
  (he:sameIce sh s=sameIce sh q)
  (h : ∀ i∈wide sh, ¬ Extra F (sh.chart.β i) (vec s) p₀) :
  rates F (vec q) p₀≤ rates F (vec s) p₀:=by
 let H:=qkU F p₀ (vec s)
 have hb : ∀ i∈wide sh,sh.chart.β i∈H:=
  fun _ hi=>⟨in_K (sh.qaQ _),le_of_not_gt (h _ hi)⟩
 obtain ⟨hs₁,hs₂⟩:=mem_product.mp hs
 obtain ⟨hq₁,hq₂⟩:=mem_product.mp hq
 obtain ⟨h₁,h₂⟩:=Prod.mk.inj he
 have hx:=H.sub_mem (qeZ sh hb hs₂ hq₂ h₂) (qeZ sh hb hs₁ hq₁ h₁)
 have hy:vec s∈H:=⟨F.K.sub_mem (in_K (sh.inP _ hs₂)) (in_K (sh.inP _ hs₁)),le_rfl⟩
 have hz:=H.sub_mem hy hx
 rw [show vec s - (s.2 - q.2 - (s.1 - q.1))=vec q by unfold vec; ring] at hz
 exact hz.2
def quota (X:ℝ):=⌈exp (0.01*X)⌉₊
def vg (s:Scene P F b X) (i:Fin s.r) (v:ℂ):=
 ∃ p∈excluded s,exp (0.025*X) < log (prime p)∧Extra F (s.chart.β i) v p
structure Clean (s:Scene P F b X) (v:ℂ):Prop where
 used:v∈P-P
 nz:v≠0
 few:(excesses F (exp X) s.axis v).card≤ F.degree*quota X
 special : ∀ i∈wide s,(excesses F (exp (0.025*X)) (s.chart.β i) v).card≤ F.degree*quota X
 low : ∀ i∈wide s, ¬ vg s i v
 proper : ¬ jV s (amp 0.1 X) v
def jj (s:Scene P F b X) (Z:ℝ) (p:Place F.K):=
 p∈excluded s ∨ log (prime p)≤ Z
def listed (s:Scene P F b X) (Z:ℝ) (v:ℂ):=
 excesses F Z s.axis v ∪ (wide s).biUnion fun i=>excesses F (exp (0.025*X)) (s.chart.β i) v
def marks (s:Scene P F b X) (Z:ℝ) (v:ℂ):=
 (listed s Z v).image fun p=>(p,step F v p)
def digits (s:Scene P F b X):=(s.r+1)*(F.degree*quota X)
lemma qkS (h:Clean s₀ v) (hz:Z≤ exp X):(listed s₀ Z v).card≤ digits s₀:=by
 have hi:excesses F Z s₀.axis v⊆excesses F (exp X) s₀.axis v:=by
  intro p hp
  obtain ⟨ht,hh⟩:=vU.mp hp
  exact vU.mpr ⟨ht.trans hz,hh⟩
 have hw:(wide s₀).card≤ s₀.r:=by
  simpa using card_le_univ (wide s₀)
 unfold listed digits
 rw [add_mul,one_mul,add_comm (s₀.r*_)]
 refine (card_union_le ..).trans (Nat.add_le_add ((card_le_card hi).trans h.few) ?_)
 refine card_biUnion_le.trans ?_
 refine (sum_le_sum (fun _ hi=>h.special _ hi)).trans ?_
 rw [sum_const,smul_eq_mul]
 exact Nat.mul_le_mul_right _ hw
lemma qkT (hz:exp (0.025*X)≤ Z) (hp:p₀∈listed s₀ Z v) :
  log (prime p₀)≤ Z:=by
 rcases mem_union.mp hp with h|h
 ·exact (vU.mp h).1
 obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
 exact (vU.mp hi).1.trans hz
lemma qfw (h:Clean s₀ v) (hp:p₀∈excluded s₀) (he:p₀ ∉ listed s₀ Z v) :
  ∀ i∈wide s₀, ¬ Extra F (s₀.chart.β i) v p₀:=by
 intro i hi ht
 have hz:log (prime p₀)≤ exp (0.025*X):=
  le_of_not_gt fun hh=>h.low i hi ⟨p₀,hp,hh,ht⟩
 exact he (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,vU.mpr ⟨hz,ht⟩⟩))
lemma qfx (h:Clean s₀ v) (hp:p₀ ∉ excluded s₀) (hz:log (prime p₀)≤ Z)
  (he:p₀ ∉ listed s₀ Z v):step F v p₀=0:=by
 have hv:=qy (s₀.jc h.used)
 have ht:=vF hv h.nz p₀
 by_contra hh
 have hs:p₀∈supp F v:=(jH hv h.nz).mpr (by omega)
 exact he (mem_union_left _ (vU.mpr ⟨hz,(qdO _ hp hv h.nz).mp hs⟩))
lemma Clean.integral (h:Clean s₀ v):v∈integral F:=qy (s₀.jc h.used)
def record (s₀:Scene P F b X) (Z:ℝ) (s:qf):=(sameIce s₀ s,marks s₀ Z (vec s))
lemma qgd {q:qf} (hs:s∈P ×ˢ P) (hq:q∈P ×ˢ P)
  (h:Clean s₀ (vec s)) (h':Clean s₀ (vec q))
  (he:record s₀ Z s=record s₀ Z q) (hp:jj s₀ Z p₀) :
  step F (vec s) p₀=step F (vec q) p₀:=by
 obtain ⟨hi,hm⟩:=Prod.mk.inj he
 have hh {v w:ℂ} (h:marks s₀ Z v=marks s₀ Z w) (hp:p₀∈listed s₀ Z v) :
    step F v p₀=step F w p₀:=by
  have ht:(p₀,step F v p₀)∈marks s₀ Z v:=mem_image.mpr ⟨_,hp,rfl⟩
  rw [h] at ht
  obtain ⟨t,_,he⟩:=mem_image.mp ht
  obtain ⟨rfl,hs⟩:=Prod.mk.inj he
  exact hs.symm
 by_cases hu:p₀∈listed s₀ Z (vec s)
 ·exact hh hm hu
 by_cases hv:p₀∈listed s₀ Z (vec q)
 ·exact (hh hm.symm hv).symm
 by_cases hx:p₀∈excluded s₀
 ·rw [qci (in_K h.integral) (in_K h'.integral) h.nz h'.nz]
  exact le_antisymm (qfa s₀ hq hs hi.symm (qfw h' hx hv))
    (qfa s₀ hs hq hi (qfw h hx hu))
 have hz:=Or.resolve_left hp hx
 rw [qfx h hx hz hu,qfx h' hx hz hv]
def iceCost (s:Scene P F b X):=big 0.00001 X*(5*big 0.05 X)^s.r
lemma qkk (s:Scene P F b X):((P.image (freeze s)).card:ℝ)≤ iceCost s:=by
 have hh:P.image (freeze s)⊆s.chart.A ×ˢ sides (s.chart.frozen (exp (0.05*X))):=
  image_subset_iff.mpr fun x hx=>mem_product.mpr ⟨s.chart.mem _ hx,s.chart.qlb _ hx⟩
 refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
 rw [card_product,Nat.cast_mul]
 have hs:=s.chart.qlc (exp_pos (0.05*X)).le
 rw [Fintype.card_fin] at hs
 exact mul_le_mul s.cover hs (Nat.cast_nonneg _) (exp_pos _).le
def jD (F:qb) (X:ℝ):=2*F.degree*(log 2+big 0.00001 X)
lemma Clean.height (h:Clean s₀ v) (p:Place F.K) :
  |(step F v p:ℝ)| ≤ jD F X:=by
 have ht:=qnL (s₀.jc h.used) h.nz p
 rw [←two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
 rw [abs_of_nonneg (by exact_mod_cast vF h.integral h.nz p:(0:ℝ)≤(step F v p:ℝ))]
 exact ht
def codes (F:qb) (Z X:ℝ):=
 belowLog F.K Z ×ˢ qa.ql.interval ⌈jD F X⌉₊
lemma qll (h:Clean s₀ v) (hz:exp (0.025*X)≤ Z) (hz':Z≤ exp X) :
  marks s₀ Z v∈lists (codes F Z X) (digits s₀):=by
 refine qby (image_subset_iff.mpr fun p hp=>mem_product.mpr
  ⟨vn.mpr (qkT hz hp),qbZ (h.height _)⟩)
  (card_image_le.trans (qkS h hz'))
lemma qmC (h : ∀ t∈D,Clean s₀ (vec t)) (hd:D⊆P ×ˢ P)
  (hz:exp (0.025*X)≤ Z) (hz':Z≤ exp X) :
  ((D.image (record s₀ Z)).card:ℝ) ≤
    (iceCost s₀)^2*(((codes F Z X).card:ℝ)+1)^digits s₀:=by
 let R:=P.image (freeze s₀)
 have hh:D.image (record s₀ Z)⊆(R ×ˢ R) ×ˢ lists (codes F Z X) (digits s₀):=by
  refine image_subset_iff.mpr fun p hp => ?_
  obtain ⟨hl,hr⟩:=mem_product.mp (hd hp)
  exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hl,mem_image_of_mem _ hr⟩,
    qll (h _ hp) hz hz'⟩
 refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
 rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,←sq]
 exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (qkk s₀) _)
  (by exact_mod_cast qcW _ _) (Nat.cast_nonneg _) (sq_nonneg _)
lemma qhW (L₀:Type) [Field L₀] [NumberField L₀] (Z:ℝ) :
  ((belowLog L₀ Z).card:ℝ)≤ Module.finrank ℚ L₀*(exp Z+1):=by
 let I:=belowLog L₀ Z
 have hh : ∀ p∈I,prime p∈range (⌊exp Z⌋₊ + 1):=by
  intro p hp
  rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos _).le]
  exact (exp_log (qs.qR _)).symm.le.trans (exp_le_exp.mpr (mem_filter.mp hp).2)
 have ht:=card_le_mul_card_image_of_maps_to hh (Module.finrank ℚ L₀)
  (fun n _=>Nat.cast_le (α:=ℝ) |>.mp (jx.qaf I n))
 rw [card_range] at ht
 refine (Nat.cast_le.mpr ht).trans ?_
 rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
 exact mul_le_mul_of_nonneg_left (by gcongr; exact Nat.floor_le (exp_pos _).le) (by positivity)
def codeCost (F:qb) (Z X:ℝ):=
 F.degree*(exp Z+1)*(2*(⌈jD F X⌉₊ : ℝ)+1)+1
lemma qiz (F:qb) (Z X:ℝ) :
  ((codes F Z X).card:ℝ)+1≤ codeCost F Z X:=by
 unfold codes codeCost
 rw [card_product,Nat.cast_mul,qbY,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 exact add_le_add_left (mul_le_mul_of_nonneg_right (qhW _ Z) (by positivity)) _
lemma qdj:Rate (fun x=>(quota x:ℝ)) 0.01:=by
 intro a ha
 have ht:=((Rate.power 0.01).add (Rate.const 1)).le (show max 0.01 0 < a by exact max_lt ha (by linarith))
 filter_upwards [ht] with x hx
 rw [abs_of_nonneg (Nat.cast_nonneg _)]
 exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans hx
set_option maxHeartbeats 1600000 in
lemma qlk (a:ℝ) (ha:0.025≤ a) :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    ∀ r:ℕ,(r:ℝ)≤ exp (0.00001*X) →
      codeCost F (exp (a*X)) X^((r+1)*(F.degree*quota X))≤ big (a+0.012) X:=by
 apply jS (by norm_num)
 intro F hF
 apply vx (by norm_num)
 intro r hr
 have hq:=qdj
 have hu:=((hr.add (Rate.const 1)).mul (hF.mul hq))
 have ht:Rate (fun X=>(((r X+1)*((F X).degree*quota X):ℕ):ℝ)) 0.01002:=by
  push_cast
  exact hu.mono (by norm_num)
 have hb:High (fun X=>jD (F X) X) 0.00001:=by
  have hg:=((High.simple ((Rate.const 2).mul hF)).mul
    ((High.simple (Rate.const (log 2))).add (High.grow 0.00001)))
  unfold jD
  norm_num at hg ⊢
  exact hg
 have hp:High (fun X=>codeCost (F X) (exp (a*X)) X) a:=by
  have h1:=High.simple (Rate.const 1)
  have hg:=(((High.simple hF).mul ((High.grow a).add h1)).mul
    (((High.simple (Rate.const 2)).mul hb.ceil).add h1)).add h1
  rw [max_eq_right (show (0:ℝ)≤ a by linarith),
    max_eq_left (show (0:ℝ)≤ a by linarith),max_eq_right (show (0:ℝ)≤ a by linarith),
    max_eq_right (show (0:ℝ)≤0.00001 by norm_num),max_eq_left (show (0:ℝ)≤0.00001 by norm_num),
    max_eq_left (show (0.00001:ℝ)≤ a by linarith),max_eq_left (show (0:ℝ)≤ a by linarith)] at hg
  exact hg
 exact (hp.npow ht).le (max_lt (by linarith) (by linarith))
lemma qkl :
  ∀ᶠ X in atTop, ∀ r:ℕ,(r:ℝ)≤ exp (0.00001*X) →
    (big 0.00001 X*(5*big 0.05 X)^r)^2≤ big 0.051 X:=by
 apply vx (by norm_num)
 intro r hr
 ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
set_option maxHeartbeats 1600000 in
lemma qmB (ha:0.025≤ a) (hu:a≤1) (hc:0.051 < d) (hd:a+0.012 < d) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (D:Finset qf),D⊆P ×ˢ P→(∀ t∈D,Clean sh (vec t)) →
    ((D.image (record sh (exp (a*X)))).card:ℝ)≤ big d X:=by
 have ht : ∀ᶠ X in atTop,big 0.051 X*big (a+0.012) X≤ big d X:=
  by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith));exact ⟨by linarith,by linarith,by linarith⟩
 filter_upwards [qlk a ha,qkl,ht] with X hm hi he
 intro P F b s D hD hf
 have h₁:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha s.xp)
 have h₂:=exp_le_exp.mpr (mul_le_of_le_one_left s.xp hu)
 refine (qmC hf hD h₁ h₂).trans ((mul_le_mul (hi s.r s.rank) ?_ (by positivity)
  (qE ..).le).trans he)
 exact (pow_le_pow_left₀ (by positivity) (qiz ..) _).trans (hm F s.deg s.r s.rank)
lemma qdo :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    detCost F X≤ big 0.001 X∧qbt F X≤ big 0.001 X ∧
    jD F X≤ big 0.001 X ∧
    qG F (F.degree*big 0.00001 X)≤ big 0.001 X:=by
 apply jS (by norm_num)
 intro F hf
 unfold detCost vN qbt qG jD
 simp only [eventually_and]
 refine ⟨?_,?_,?_,?_⟩ <;> ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
set_option maxHeartbeats 1600000 in
lemma qgW (ha:a≤10) (hd:d < a) (hc:d < 0.4) (hd':0.001 < d) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (s:Scene P F b X)
    (A:Finset ℂ),A⊆P-P→(∀ v∈A,v≠0∧jV s (amp a X) v) →
    (A.card:ℝ)≤ dust d X*P.card:=by
 have h1 : ∀ᶠ X in atTop,(2*exp (0.00001*X)^2*budget X)/big 0.4 X≤ dust d X:=by
  unfold budget; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith));linarith
 have h2 : ∀ᶠ X in atTop,(2*budget X*big 0.001 X)/amp a X≤ dust d X:=by
  unfold budget amp; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith)) <;> linarith
 filter_upwards [h1,h2,qdo] with X h1 h2 h3
 intro P F b s A hA he
 have ht:=Nat.ceil_le.mpr ((qbl s.xp ha).trans s.long)
 refine (qjc s hA (Nat.cast_pos.mp (zero_lt_one.trans_le (qek ..))) ht he).trans
  (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
 have hb:0 < budget X:=exp_pos _
 have h₁:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) s.deg 2)
    (by norm_num:(0:ℝ)≤2)) hb.le) (qE ..).le).trans h1
 have h₂:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h3 F s.deg).1
  (by positivity:(0:ℝ)≤2*budget X)) (Nat.cast_nonneg _)).trans h2
 simp only [div_eq_mul_inv] at h₁ h₂ ⊢
 linarith only [h₁,h₂]
lemma qjH (s:Scene P F b X) (ha:A⊆P-P) {i:Fin s.r}
  (hi:i∈wide s) (he : ∀ x∈A,vg s i x) :
  (A.card:ℝ)≤ budget X*P.card*(excluded s).card/amp 0.025 X:=by
 have hh:amp 0.025 X≤ s.chart.M i:=
  Nat.ceil_le.mpr ((qbl s.xp (by norm_num:(0.025:ℝ)≤0.05)).trans ((qdI s).mp hi))
 refine qbn s ha i (Nat.ceil_pos.mpr (qE ..)) hh (Nat.cast_nonneg _) ?_
 intro w hw
 refine le_trans ?_ (mul_one ((excluded s).card:ℝ)).le
 refine qbT (fun j p=>amp 0.025 X≤ prime p∧Extra F (s.chart.β i) (w-j*s.chart.β i) p) ?_ ?_
 ·intro j hj
  obtain ⟨p,hp,hh,ht⟩:=he _ (mem_filter.mp hj).2
  exact ⟨p,hp,Nat.ceil_le.mpr ((exp_lt_exp.mpr hh).le.trans_eq (exp_log (qs.qR _))),ht⟩
 intro p hp J hJ hj
 rcases J.eq_empty_or_nonempty with he|⟨j,h⟩
 ·simp [he]
 exact_mod_cast qeS (in_K (qy (qaM s hw))) (in_K (s.qaQ _))
  (hj _ h).1 (hJ.trans (filter_subset ..)) (fun _ h=>(hj _ h).2)
set_option maxHeartbeats 1600000 in
lemma qmo :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    ∀ Z,0≤ Z→ Z≤ exp X →
    budget X*exp (exp 1*((12+8*log (Z+1))*F.degree) - quota X)≤ dust 0.009 X:=by
 apply jS (by norm_num)
 intro F hf
 have hs : ∀ᶠ X in atTop,33*exp (0.00001*X) +
    exp 1*((12+8*(X+1))*(F X).degree)+exp (0.009*X)≤ exp (0.01*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [hs,eventually_ge_atTop 0] with X hx hx'
 intro Z hz hh
 have hl:log (Z+1)≤ X+1:=by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  linarith only [hh,one_le_exp_iff.mpr hx',mul_le_mul_of_nonneg_left (add_one_le_exp 1)
    (exp_pos X).le]
 have hc:=Nat.le_ceil (exp (0.01*X))
 rw [budget,dust,←exp_add,exp_le_exp]
 unfold quota
 linarith only [hx,hc,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
  (Nat.cast_nonneg (F X).degree)) (exp_pos 1).le]
set_option maxHeartbeats 1600000 in
lemma qmw :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (A:Finset ℂ),A⊆P-P →
    (∀ i∈wide sh,(∀ v∈A,vg sh i v) →
       (A.card:ℝ)≤ dust 0.009 X*P.card) ∧
    (∀ i∈wide sh,(∀ v∈A,
      F.degree*quota X < (excesses F (exp (0.025*X)) (sh.chart.β i) v).card) →
       (A.card:ℝ)≤ dust 0.009 X*P.card) ∧
    ((∀ v∈A,F.degree*quota X < (excesses F (exp X) sh.axis v).card) →
       (A.card:ℝ)≤ dust 0.009 X*P.card):=by
 have he : ∀ᶠ X in atTop,budget X*big 0.001 X/amp 0.025 X≤ dust 0.009 X:=by
  unfold budget amp; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have hh:=(qdj.mul (Rate.power 0.025)).le (b:=0.05) (by norm_num)
 have ht:=(qdj.mul (Rate.power 1)).le (b:=10) (by norm_num)
 filter_upwards [qdo,qmo,he,hh,ht] with X hs hp he hh ht
 intro P F b sh A hA
 have hu:exp (0.025*X)≤ exp X:=
  exp_le_exp.mpr (mul_le_of_le_one_left sh.xp (by norm_num))
 have hl (Z:ℝ) (hz:0≤ Z) (hh:Z≤ exp X) (i:Fin sh.r)
    (hi:exp (quota X*Z)≤ sh.chart.M i) (hf : ∀ v∈A,
      F.degree*quota X < (excesses F Z (sh.chart.β i) v).card) :
    (A.card:ℝ)≤ dust 0.009 X*P.card:=by
  refine (qlf sh hA hz hi hf).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hp F sh.deg _ hz hh) (Nat.cast_nonneg _)
 refine ⟨?_,fun i hi=>hl _ (exp_pos _).le hu i ((exp_le_exp.mpr hh).trans
  ((qdI sh).mp hi)),hl _ (exp_pos _).le le_rfl sh.o ?_⟩
 ·intro i hi h
  have hb:=(qjE sh).trans (hs F sh.deg).2.1
  have hc:=(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (show 0≤ budget X from (exp_pos _).le)) (Nat.cast_nonneg _)).trans he
  exact (qjH sh hA hi h).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
 ·rw [one_mul] at ht
  exact (exp_le_exp.mpr ht).trans sh.long
lemma qlE (h:v∈P-P) (hn:v≠0) (he : ¬ Clean s₀ v) :
  jV s₀ (amp 0.1 X) v ∨
  F.degree*quota X < (excesses F (exp X) s₀.axis v).card ∨
  ∃ i∈wide s₀,vg s₀ i v ∨
    F.degree*quota X < (excesses F (exp (0.025*X)) (s₀.chart.β i) v).card:=by
 by_contra! hh
 exact he ⟨h,hn,hh.2.1,fun _ hi=>(hh.2.2 _ hi).2,fun _ hi=>(hh.2.2 _ hi).1,hh.1⟩
set_option maxHeartbeats 1600000 in
lemma qio :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (A:Finset ℂ),A⊆P-P→(∀ v∈A,v≠0 ∧ ¬ Clean sh v) →
      (A.card:ℝ)≤ dust 0.008 X*P.card:=by
 have ht : ∀ᶠ X in atTop,(2+2*exp (0.00001*X))*dust 0.009 X≤ dust 0.008 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qmw,ht,qgW (a:=0.1) (d:=0.009)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with X hr ht hd
 intro P F b sh A hA he
 let e:=dust 0.009 X*P.card
 let Z (v:ℂ):=F.degree*quota X < (excesses F (exp X) sh.axis v).card
 let f (v:ℂ) (i:Fin sh.r):=F.degree*quota X <
  (excesses F (exp (0.025*X)) (sh.chart.β i) v).card
 have hw:((wide sh).card:ℝ)≤ exp (0.00001*X):=
  (Nat.cast_le.mpr (card_le_univ _)).trans (by rw [Fintype.card_fin]; exact sh.rank)
 have hw':0≤ e:=mul_nonneg (jQ ..).le (Nat.cast_nonneg _)
 refine le_trans (b:=e+(e+(wide sh).card*(e+e))) ?_ ?_
 ·refine vs (jV sh (amp 0.1 X))
    (fun v=>Z v ∨ ∃ i∈wide sh,vg sh i v ∨ f v i)
    (fun B hb h=>hd P F b sh _ (hb.trans hA) fun _ hi=>⟨(he _ (hb hi)).1,h _ hi⟩)
    ?_ (fun v hv=>qlE (hA hv) (he _ hv).1 (he _ hv).2)
  intro B hb hh
  refine vs Z (fun v => ∃ i∈wide sh,vg sh i v ∨ f v i)
    (fun V hv h=>(hr P F b sh _ (hv.trans (hb.trans hA))).2.2 h) ?_ hh
  intro V hv hf
  refine qbT _ hf ?_
  intro i hi U hu hg
  have hs:=hu.trans (hv.trans (hb.trans hA))
  exact vs (vg sh i) (fun v=>f v i)
    (fun C hc=>(hr P F b sh _ (hc.trans hs)).1 i hi)
    (fun C hc=>(hr P F b sh _ (hc.trans hs)).2.1 i hi) hg
 ·refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  have hh:=mul_le_mul_of_nonneg_right hw hw'
  unfold e at *
  linarith only [hh]
lemma qov (hs:s∈P ×ˢ P):vec s∈P-P:=
 sub_mem_sub (mem_product.mp hs).2 (mem_product.mp hs).1
lemma vO (hs:s∈P.offDiag):s∈P ×ˢ P:=
 mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩
lemma qbd:P.offDiag⊆P ×ˢ P:=fun _ h=>vO h
lemma qab (s:qf):s.1+vec s=s.2:=by rw [vec,add_sub_cancel]
lemma jv (hs:s∈P.offDiag):vec s∈P-P:=qov (vO hs)
lemma qou (h:D⊆P ×ˢ P) (ha : ∀ s∈D,vec s∈A) :
  (D.card:ℝ)≤ P.card*(A.card:ℝ):=by
 have hi:Set.InjOn (fun s:qf=>(s.1,vec s)) (D:Set qf):=by
  intro s _ t _ he
  obtain ⟨h₁,h₂⟩:=Prod.mk.inj he
  exact Prod.ext h₁ (by rw [←qab s,←qab t,h₁,h₂])
 have hm:Set.MapsTo (fun s:qf=>(s.1,vec s)) (D:Set qf)
    (P ×ˢ A:Finset qf):=fun s hs=>mem_product.mpr ⟨(mem_product.mp (h hs)).1,ha _ hs⟩
 exact_mod_cast (card_le_card_of_injOn _ hm hi).trans_eq (card_product P A)
lemma qhy (h:D⊆P.offDiag) (p:ℂ→ Prop) (hp : ∀ s∈D,p (vec s))
  (hb : ∀ A⊆P-P,(∀ v∈A,v≠0∧p v)→(A.card:ℝ)≤ C*P.card) :
  (D.card:ℝ)≤ C*(P.card:ℝ)^2:=by
 have hs:D.image vec⊆P-P:=image_subset_iff.mpr fun _ hs=>jv (h hs)
 have hh:=hb _ hs (by
  intro v hv
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hv
  exact ⟨jw (h ht),hp _ ht⟩)
 exact ((qou (h.trans qbd) (fun _ ht=>mem_image_of_mem vec ht)).trans
  (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans_eq (by ring)
lemma qip :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (D:Finset qf),D⊆P.offDiag→(∀ s∈D, ¬ Clean sh (vec s)) →
      (D.card:ℝ)≤ dust 0.008 X*(P.card:ℝ)^2:=by
 filter_upwards [qio] with X h
 exact fun P F b sh D hd he=>qhy hd _ he (h _ _ _ sh)
lemma qqC :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (D:Finset qf),D⊆P.offDiag→(∀ s∈D,jV sh (amp 1 X) (vec s)) →
      (D.card:ℝ)≤ dust 0.38 X*(P.card:ℝ)^2:=by
 filter_upwards [qgW (a:=1) (d:=0.38)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with X h
 exact fun P F b sh D hd he=>qhy hd _ he (h _ _ _ sh)
def jy (sh:Scene P F b X) (m:ℕ) (s:qf):=
 ∃ T:Finset (Place F.K),eligible sh 0.07 T ∧ ¬fills sh 0.07 m T ∧
  pop (label F m T) P≤ cutoff 0.07 X P.card∧label F m T s.1=label F m T s.2
def vH (sh:Scene P F b X) (s:qf):=
 ∃ p:Place F.K,eligible sh 0.07 {p} ∧ fills sh 0.07 2 {p} ∧
  exp (2*price {p})≤ cutoff 0.07 X P.card∧label F 2 {p} s.1=label F 2 {p} s.2
lemma qem (h:qT s₀ 0.07) (hm:0 < m) (hd:D⊆P ×ˢ P)
  (he : ∀ s∈D,jy s₀ m s) :
  (D.card:ℝ)≤ dust 0.06 X*(P.card:ℝ)^2:=by
 unfold jy at he
 choose! f hf hh hk hs using he
 let I:=D.image f
 have ht : ∀ T∈I,eligible s₀ 0.07 T ∧ ¬fills s₀ 0.07 m T ∧
    pop (label F m T) P≤ cutoff 0.07 X P.card:=by
  intro T hT
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hT
  exact ⟨hf _ ht,hh _ ht,hk _ ht⟩
 have hp:=h.bad (fun _ hi=>(ht _ hi).1) hm (fun _ hi=>(ht _ hi).2.1)
  (fun _ hi=>(ht _ hi).2.2)
 rw [show (0.07:ℝ) - 0.01=0.06 by norm_num] at hp
 refine le_trans ?_ hp
 refine qbU (fun s T=>label F m T s.1=label F m T s.2)
  (fun s hh=>⟨_,mem_image_of_mem f hh,hs s hh⟩) _ ?_
 exact fun _ _ _ hu hh=>Nat.cast_le.mpr (card_le_card
  fun _ h=>mem_filter.mpr ⟨hd (hu h),hh _ h⟩)
lemma qcG (a X:ℝ) (n:ℕ):cutoff a X n≤ n:=
 mul_le_of_le_one_right (Nat.cast_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
lemma qdr (p:Place F.K):price {p} = log (qm p):=sum_singleton ..
lemma qnH (h:qT s₀ 0.07) (hf:fills s₀ 0.07 2 {p₀}) :
  ((hits (label F 2 {p₀}) P P).card:ℝ) ≤
    budget X^2*(P.card:ℝ)^2*((prime p₀:ℝ)⁻¹)^2:=by
 let f:=label F 2 {p₀}
 have hb:=h.reg.hits (vI _) (show P⊆P from Subset.rfl)
  (show P⊆P from Subset.rfl) (r₀:=f)
 have ht:=h.rich hf
 rw [qdr,Nat.cast_ofNat,show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,exp_nat_mul,
  exp_log (jb _)] at ht
 have hl:=(pow_le_pow_left₀ (qs.qR p₀).le (qs.qaK _) 2).trans ht
 have hu:=vw f s₀.small.nonempty
 have hp:=qs.qR p₀
 rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
 refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_
 change ((hits f P P).card:ℝ)*(budget X*pop f P)≤_
 have hh:=h.reg.pos
 have he:=mul_le_mul_of_nonneg_right hb (by positivity:0≤ budget X*pop f P)
 exact he.trans_eq (by field_simp)
lemma qnk (s:Scene P F b X) (hh:exp (2*price {p₀})≤ cutoff a X P.card) :
  log (prime p₀)≤ exp (b*X):=by
 have hp:=qs.qR p₀
 rw [qdr] at hh
 have ht:exp (2*log (qm p₀))≤ big b X:=
  (hh.trans (qcG ..)).trans (le_trans
    (by linarith [Nat.cast_nonneg (α:=ℝ) P.card]) s.total.le)
 exact (log_le_log hp (qs.qaK _)).trans (by
  linarith only [qs.qaC p₀,exp_le_exp.mp ht])
lemma qld (s:Scene P F b X) (he:eligible s a {p₀}) :
  big a X≤ prime p₀:=
 (Nat.le_ceil _).trans (Nat.cast_le.mpr ((he.valid p₀ (mem_singleton_self _)).lower))
lemma qfZ (s:Scene P F b X) (hh : ∀ p∈S₀,log (prime p)≤ exp (b*X)) :
  ∑ p∈S₀,(prime p:ℝ)⁻¹≤(12+8*(b*X+1))*exp (0.00001*X):=by
 refine (qs.qdh (exp_pos _).le hh).trans ?_
 have hx:=mul_nonneg (show 0≤ b by linarith [s.large]) s.xp
 have hl:log (exp (b*X)+1)≤ b*X+1:=by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  linarith only [one_le_exp_iff.mpr hx,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (b*X)).le]
 exact mul_le_mul (by linarith) s.deg (Nat.cast_nonneg _) (by positivity)
lemma qnI (s:Scene P F b X)
  (he : ∀ p∈S₀,eligible s 0.07 {p}) (hh : ∀ p∈S₀,log (prime p)≤ exp (b*X)) :
  ∑ p∈S₀,((prime p:ℝ)⁻¹)^2≤(12+8*(b*X+1))*exp (0.00001*X)*dust 0.07 X:=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (qfZ s hh) (jQ ..).le)
 rw [Finset.sum_mul]
 refine sum_le_sum fun p hp => ?_
 rw [sq,vd]
 exact mul_le_mul_of_nonneg_left (inv_anti₀ (qE ..) (qld _ (he p hp))) (by positivity)
set_option maxHeartbeats 1600000 in
lemma qnG (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (D:Finset qf),D⊆P ×ˢ P→(∀ s∈D,vH sh s) →
      (D.card:ℝ)≤ dust 0.06 X*(P.card:ℝ)^2:=by
 have h : ∀ᶠ X in atTop,(budget X^2*((12+8*(b*X+1))*exp (0.00001*X))) *
    dust 0.07 X≤ dust 0.06 X:=by unfold budget; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h,qbG (a:=0.07) le_rfl (by norm_num)] with X hx hR
 intro P F sh D hd he
 rcases D.eq_empty_or_nonempty with he'|⟨s,hs⟩
 ·rw [he',card_empty,Nat.cast_zero]; exact mul_nonneg (jQ ..).le (sq_nonneg _)
 have:Nonempty (Place F.K):=⟨(he _ hs).choose⟩
 unfold vH at he
 choose! f hf hh hk hs using he
 let I:=D.image f
 have ht : ∀ p∈I,eligible sh 0.07 {p} ∧ fills sh 0.07 2 {p} ∧ log (prime p)≤ exp (b*X):=by
  intro p hp
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hp
  exact ⟨hf _ ht,hh _ ht,qnk sh (hk _ ht)⟩
 have hu:=qnI sh (fun _ h=>(ht _ h).1) (fun _ h=>(ht _ h).2.2)
 have hl:=mul_le_mul_of_nonneg_right hx (sq_nonneg (P.card:ℝ))
 refine le_trans ?_ hl
 have hj:=mul_le_mul_of_nonneg_left hu (by positivity:0≤ budget X^2*(P.card:ℝ)^2)
 refine le_trans ?_ (hj.trans_eq (by ring))
 rw [Finset.mul_sum]
 refine qbU (fun s p=>label F 2 {p} s.1=label F 2 {p} s.2)
  (fun s hh=>⟨_,mem_image_of_mem f hh,hs s hh⟩) _ ?_
 intro p hp V hv hv'
 refine (Nat.cast_le.mpr (card_le_card ?_)).trans (qnH (hR P F b sh) (ht _ hp).2.1)
 exact fun _ h=>mem_filter.mpr ⟨hd (hv h),hv' _ h⟩
structure Safe (sh:Scene P F b X) (s:qf):Prop where
 off:s∈P.offDiag
 clean:Clean sh (vec s)
 first : ¬ jy sh 1 s
 second : ¬ jy sh 2 s
 square : ¬ vH sh s
set_option maxHeartbeats 1600000 in
lemma qne (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (D:Finset qf),D⊆P.offDiag→(∀ s∈D, ¬ Safe sh s) →
      (D.card:ℝ)≤ dust 0.007 X*(P.card:ℝ)^2:=by
 have h₁ : ∀ᶠ X in atTop,4*dust 0.008 X≤ dust 0.007 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h₁,qnG b,qip,qbG (a:=0.07) le_rfl (by norm_num)]
  with X h₁ hs hc hh
 intro P F sh D hd he
 let r:=dust 0.008 X*(P.card:ℝ)^2
 let t:=dust 0.06 X*(P.card:ℝ)^2
 have hp:=hd.trans qbd
 refine le_trans (b:=r+(t+(t+t))) ?_ ?_
 ·refine vs (fun s => ¬ Clean sh (vec s))
    (fun s=>jy sh 1 s ∨ jy sh 2 s ∨ vH sh s)
    (fun A ha=>hc P F b sh _ (ha.trans hd)) ?_ ?_
  · intro A ha ht
    refine vs (jy sh 1) (fun s=>jy sh 2 s ∨ vH sh s)
      (fun B hb=>qem (hh P F b sh) (by decide) (hb.trans (ha.trans hp))) ?_ ht
    exact fun B hb=>vs (jy sh 2) (vH sh)
      (fun C hc=>qem (hh P F b sh) (by decide) (hc.trans (hb.trans (ha.trans hp))))
      (fun C hc=>hs P F sh _ (hc.trans (hb.trans (ha.trans hp))))
  intro p h
  by_contra! ht
  exact he _ h ⟨hd h,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2⟩
 ·have ht:t≤ r:=mul_le_mul_of_nonneg_right
    (qaV sh.xp (by norm_num)) (sq_nonneg _)
  have hp:4*r≤ dust 0.007 X*(P.card:ℝ)^2:=
    (mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  linarith only [ht,hp]
lemma qdx (sh:Scene P F b X) (hs:s∈P.offDiag) :
  label F m T₀ s.1=label F m T₀ s.2 ↔ ∀ p∈T₀,(m:ℤ)≤ step F (vec s) p:=by
 obtain ⟨hl,hr,hn⟩:=mem_offDiag.mp hs
 rw [eq_comm,qca (sh.inP _ hr) (sh.inP _ hl) hn.symm]
 rfl
lemma Safe.paid (h:Safe s₀ s) (hm:m=1 ∨ m=2)
  (he:eligible s₀ 0.07 T₀) (hd : ∀ p∈T₀,(m:ℤ)≤ step F (vec s) p)
  (hl:pop (label F m T₀) P≤ cutoff 0.07 X P.card):fills s₀ 0.07 m T₀:=by
 by_contra hh
 have ho:jy s₀ m s:=⟨_,he,hh,hl,(qdx s₀ h.off).mpr hd⟩
 rcases hm with rfl|rfl
 ·exact h.first ho
 exact h.second ho
lemma Safe.singular (h:Safe s₀ s) (he:eligible s₀ 0.07 {p₀})
  (hd:2≤ step F (vec s) p₀) (hf:fills s₀ 0.07 2 {p₀}) :
  cutoff 0.07 X P.card < exp (2*price {p₀}):=by
 apply lt_of_not_ge
 exact fun hq=>h.square ⟨_,he,hf,hq,(qdx s₀ h.off).mpr (by simpa)⟩
lemma jM (sh:Scene P F b X) (hc:c∈qc.all P):rotation c∈F.K:=by
 obtain ⟨hl,hr,_⟩:=qz.mp hc
 exact F.K.div_mem (in_K (qy (sh.jc (jv hr))))
  (in_K (qy (sh.jc (jv hl))))
lemma qbJ (hc:c∈qc.all P):rotation c*vec c.1=vec c.2:=
 div_mul_cancel₀ _ (jw (qz.mp hc).1)
lemma vE (sh:Scene P F b X) (hc:c∈qc.all P) (p:Place F.K) :
  step F (rotation c) p=step F (vec c.2) p - step F (vec c.1) p:=by
 have hl:=(qz.mp hc).1
 rw [eq_sub_iff_add_eq,←qcj (jM sh hc)
  (in_K (qy (sh.jc (jv hl)))) (qI (qc.unit hc))
  (jw hl),qbJ hc]
lemma qlC (sh:Scene P F b X) (hc:c∈qc.all P)
  (hx:x∈domain P (ofPair c)) (hy:y∈domain P (ofPair c)) (he:x≠y)
  (p:Place F.K) : -step F (rotation c) p≤ step F (x-y) p:=by
 have hh:rotation c*(x-y)∈P-P:=by
  rw [show rotation c*(x-y)=(ofPair c).act x - (ofPair c).act y by
    rw [rotation,act,act];ring]
  exact sub_mem_sub (qU.mp hx).2 (qU.mp hy).2
 have hf:=qy (sh.jc hh)
 have ht:=qI (qc.unit hc)
 have hz:=sub_ne_zero.mpr he
 have h:=vF hf (mul_ne_zero ht hz) p
 rw [qcj (jM sh hc) (F.K.sub_mem (in_K (sh.inP _ (qU.mp hx).1))
  (in_K (sh.inP _ (qU.mp hy).1))) ht hz] at h
 omega
structure Heavy (sh:Scene P F b X) (c:qj):Prop where
 pair:c∈qc.all P
 source:Safe sh c.1
 many:big 0.09 X≤ mass P (ofPair c)
structure vj (s:Scene P F b X):Prop where
 screen:qT s 0.07
 margin:budget X^2/big 0.09 X≤ dust (0.07+0.008) X
lemma qdZ : ∀ᶠ X in atTop,
  ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X),vj sh:=by
 have hh : ∀ᶠ X in atTop,budget X^2/big 0.09 X≤ dust (0.07+0.008) X:=by
  unfold budget; ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qbG (a:=0.07) le_rfl (by norm_num),hh] with X h h' P F b sh
 exact ⟨h P F b sh,h'⟩
lemma Heavy.ratio (h:Heavy s₀ c) (p:Place F.K) :
  -step F (rotation c) p≤ step F (vec c.1) p:=by
 have ht:=s₀.jc (jv (qz.mp h.pair).2.1)
 have hn:=jw (qz.mp h.pair).2.1
 rw [vE s₀ h.pair]
 have:=vF (qy ht) hn p
 omega
lemma Heavy.bound (h:Heavy s₀ c) (sc:vj s₀)
  (hd : ∀ p∈T₀,(m:ℤ) ≤ -step F (rotation c) p) :
  budget X*pop (label F m T₀) P≤ cutoff 0.07 X P.card:=by
 have hh:=sc.screen.classes (qav P (ofPair c))
  (fun _ hx _ hy he p hp=>(hd p hp).trans (qlC s₀ h.pair hx hy he p))
 have hw:=(mul_le_mul_of_nonneg_right h.many (qbE _ _)).trans hh
 unfold cutoff
 refine le_trans ?_ (mul_le_mul_of_nonneg_left sc.margin (Nat.cast_nonneg _))
 rw [←mul_div_assoc,le_div_iff₀ (qE ..)]
 linarith only [mul_le_mul_of_nonneg_left hw sc.screen.reg.pos.le]
lemma Heavy.packet (h:Heavy s₀ c) (sc:vj s₀) (hm:m=1 ∨ m=2)
  (he:eligible s₀ 0.07 T₀) (hd : ∀ p∈T₀,(m:ℤ) ≤ -step F (rotation c) p) :
  fills s₀ 0.07 m T₀∧exp (m*price T₀)≤ cutoff 0.07 X P.card:=by
 have ht:=h.bound sc hd
 have hf:=h.source.paid hm he (fun _ hp=>(hd _ hp).trans (h.ratio _))
  ((le_mul_of_one_le_left (qbE ..) sc.screen.reg.cost).trans ht)
 exact ⟨hf,(sc.screen.rich hf).trans ht⟩
lemma qnt (hC:jk C) (hc:0≤ C) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (S:Finset qj),S⊆qc.all P →
    (∀ c∈S,mass P (ofPair c)≤ big 0.09 X) →
    (S.card:ℝ)≤ exp (0.10*X)*(P.card:ℝ)^3:=by
 have hh : ∀ᶠ X:ℝ in atTop,8*C*(1+exp (0.09*X))≤ exp (0.10*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [hh,eventually_ge_atTop 0] with X hh hx P S hs hm
 have hp:2≤ big 0.09 X:=by
  unfold big; linarith only [add_one_le_exp (exp (0.09*X)),
    one_le_exp_iff.mpr (by positivity:0≤0.09*X)]
 have ht:=hC.qiT hc hs le_rfl hp (fun _ h=>⟨qfC (hs h),hm _ h⟩)
 unfold big at ht; rw [log_exp] at ht
 refine ht.trans ?_
 linarith only [mul_le_mul_of_nonneg_right hh (by positivity:0≤(P.card:ℝ)^3),
  (by positivity:0≤8*C*(P.card:ℝ)^3*log 2)]
lemma qmA (sh:Scene P F b X) :
  jj sh Z (F.mirror.act p₀) ↔ jj sh Z p₀:=by
 rw [jj,jj,qqS,qcc]
lemma qho (sh:Scene P F b X) (hz:Z≤ T) (h:jj sh Z p₀) :
  jj sh T p₀:=h.imp_right fun hh=>hh.trans hz
lemma qgN (h:exp (a*X)≤ log (prime p₀)):amp a X≤ prime p₀:=
 Nat.ceil_le.mpr ((exp_le_exp.mpr h).trans_eq (exp_log (qs.qR _)))
lemma qej (hx:0≤ X) (ha:a≤ d):amp a X≤ amp d X:=
 Nat.ceil_mono (exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx)))
def Outer (sh:Scene P F b X) (p:Place F.K):=¬ jj sh (exp (0.1*X)) p
lemma Outer.large (h:Outer s₀ p₀):amp 0.1 X≤ prime p₀:=
 qgN (le_of_not_ge fun hh=>h (.inr hh))
lemma Outer.plain (h:Outer s₀ p₀):p₀ ∉ excluded s₀:=fun hh=>h (.inl hh)
lemma Outer.proper (h:Outer s₀ p₀) (hv:Clean s₀ v) (hp:p₀∈supp F v) :
  ¬ qcn F v p₀:=fun hd=>hv.proper
    ⟨_,h.large,(qdO _ h.plain hv.integral hv.nz).mp hp,hd⟩
lemma Outer.unique (h:Outer s₀ p₀) (hv:Clean s₀ v) (hp:p₀∈supp F v)
  (hq:q₀∈supp F v) (he:prime p₀=prime q₀):p₀=q₀:=by
 by_contra ht
 exact h.proper hv hp ⟨hp,.inr ⟨_,hq,he,ht⟩⟩
lemma Outer.good (h:Outer s₀ p₀) (hv:Clean s₀ v) (hp:p₀∈supp F v) :
  vf F s₀.axis (amp 0.07 X) p₀:=by
 have ho:=outside _ h.plain
 exact ⟨by_contra fun he=>h.proper hv hp ⟨hp,.inl he⟩,
  ho.2,ho.1,(qej s₀.xp (by norm_num)).trans h.large⟩
lemma qkJ (hx:0≤ X):1≤ expLen X:=
 Nat.le_floor (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by positivity))
lemma qgo (h:vf F s₀.axis (amp a X) p₀) :
  eligible s₀ a {p₀}:=by
 refine ⟨by simpa using qkJ s₀.xp,?_,by simpa⟩
 unfold qS; rw [coe_singleton]; exact Set.injOn_singleton _ _
lemma qdY (h:Ideal.absNorm p₀.asIdeal=prime p₀) :
  price {p₀} = log (prime p₀):=by rw [qdr,qm,h]
lemma Heavy.qgr (h:Heavy s₀ c) (hn:step F (rotation c) p₀ < 0) :
  p₀∈supp F (vec c.1):=by
 have hv:=h.source.clean
 exact (jH hv.integral hv.nz).mpr ((by omega:1 ≤ -step F (rotation c) p₀).trans
  (h.ratio _))
lemma Heavy.qel (h:Heavy s₀ c) (sc:vj s₀) (ho:Outer s₀ p₀)
  (hn:step F (rotation c) p₀ < 0) :
  step F (rotation c) p₀ = -1∧(prime p₀:ℝ)≤ cutoff 0.07 X P.card:=by
 have hg:=ho.good h.source.clean (h.qgr hn)
 have he:=qgo hg
 constructor
 ·by_contra hh
  have hd:2 ≤ -step F (rotation c) p₀:=by omega
  have ht:=h.packet sc (m:=2) (.inr rfl) he (by simpa)
  exact (h.source.singular he (hd.trans (h.ratio _)) ht.1).not_ge (by simpa using ht.2)
 ·have hd:1 ≤ -step F (rotation c) p₀:=by omega
  have ht:=h.packet sc (m:=1) (.inl rfl) he (by simpa)
  simpa only [Nat.cast_one,one_mul,qdY hg.degree,exp_log (qs.qR _)] using ht.2
lemma Heavy.beyond (h:Heavy s₀ c) (sc:vj s₀) (ho:Outer s₀ p₀)
  (hp:cutoff 0.07 X P.card < prime p₀):step F (rotation c) p₀=0:=by
 rcases lt_trichotomy (step F (rotation c) p₀) 0 with hy|hy|hy
 ·exact False.elim (hp.not_ge (h.qel sc ho hy).2)
 ·exact hy
 have hn:step F (rotation c) (F.mirror.act p₀) < 0:=by
  rw [qbe s₀.nonreal (jM s₀ h.pair) (qc.unit h.pair)]
  exact neg_neg_of_pos hy
 have ho':Outer s₀ (F.mirror.act p₀):=fun hf=>ho ((qmA _).mp hf)
 have ht:=(h.qel sc ho' hn).2
 rw [qcc] at ht
 exact False.elim (hp.not_ge ht)
def agrees (F:qb) (s:qf) (p:Place F.K):=
 label F 1 {p} s.1=label F 1 {p} s.2
def markedAt (F:qb) (U:Finset (Place F.K)) (s:qf):=
 U.filter (agrees F s)
lemma qar (sh:Scene P F b X) (hs:s∈P.offDiag) :
  agrees F s p₀ ↔ p₀∈supp F (vec s):=by
 have hw:=qy (sh.jc (jv hs))
 rw [agrees,qdx sh hs,jH hw (jw hs)]
 simp
lemma qrp (sh:Scene P F b X) (hs:s∈P ×ˢ P) :
  label F 1 T₀ s.1=label F 1 T₀ s.2 ↔ ∀ p∈T₀,agrees F s p:=by
 exact qrq (sh.inP _ (mem_product.mp hs).1) (sh.inP _ (mem_product.mp hs).2)
lemma qnS (hd:D⊆P ×ˢ P) (F:qb) (I:Finset (Place F.K)) :
  ∑ s∈D,((markedAt F I s).card:ℝ) ≤ ∑ p∈I,((qk.hits (label F 1 {p}) P P).card:ℝ):=by
 unfold markedAt
 simp_rw [←Finset.sum_boole]
 rw [sum_comm]
 refine sum_le_sum fun p _ => ?_
 rw [Finset.sum_boole]
 exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hd))
set_option maxHeartbeats 1600000 in
lemma qlG (h:qT s₀ a)
  (he : ∀ p∈T₀,vf F s₀.axis (amp a X) p)
  (hh : ∀ p∈T₀,(prime p:ℝ)≤ cutoff a X P.card) :
  ∑ p∈T₀,((qk.hits (label F 1 {p}) P P).card:ℝ) ≤
    ((∑ p∈T₀,(prime p:ℝ)⁻¹)+dust (a-0.01) X)*(P.card:ℝ)^2:=by
 let f:=fun p:Place F.K=>({p} : Finset (Place F.K))
 have hl : ∀ T∈T₀.image f,eligible s₀ a T:=by
  intro T ht
  obtain ⟨p,hp,rfl⟩:=mem_image.mp ht
  exact qgo (he p hp)
 have ht : ∀ T∈T₀.image f,exp (price T)≤ cutoff a X P.card:=by
  intro T hj
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hj
  rw [show f p = {p} by rfl,qdY (he _ hp).degree,exp_log (qs.qR _)]
  exact hh _ hp
 have hb:=h.error hl ht (U:=P) (V:=P) Subset.rfl Subset.rfl
 rw [sum_image (by intro u _ v _; simp [f])] at hb
 rw [add_mul,Finset.sum_mul]
 refine le_trans ?_ (add_le_add_right hb _)
 rw [←sum_add_distrib]
 refine sum_le_sum fun p hp => ?_
 rw [cost,qhj,show f p = {p} by rfl,prod_singleton,qm,(he p hp).degree]
 linarith only [le_abs_self (((qk.hits (label F 1 {p}) P P).card:ℝ) -
  (P.card:ℝ)*P.card*(prime p:ℝ)⁻¹)]
def back (c:qj):=(rotation c)⁻¹
lemma qcv (hc:c∈qc.all P) : ‖back c‖ = 1:=by
 rw [back,norm_inv,rotation,qc.unit hc,inv_one]
lemma qgP (sh:Scene P F b X) (hc:c∈qc.all P):back c∈F.K:=
 F.K.inv_mem (jM sh hc)
lemma qbS (sh:Scene P F b X) (hc:c∈qc.all P) (p:Place F.K) :
  step F (back c) p = -step F (rotation c) p:=by
 rw [back,qn.step,qn.step,qdk (jM sh hc),WithZero.log_inv]
def vp (F:qb) (X:ℝ):=
 (big 0.00001 X+1)+(F.degree+1)*(big 0.00001 X+1)
lemma qgU (F:qb) (X:ℝ):0≤ vp F X:=by
 unfold vp big; positivity
lemma qeM (sh:Scene P F b X) (hx:x∈P-P) :
  qg F x (big 0.00001 X+1):=by
 have hh:=qE 0.00001 X
 refine ⟨1,one_pos,by rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by positivity),?_⟩
 rw [Nat.cast_one,one_mul,exp_add]
 exact (sh.jc hx).mono (by
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (big 0.00001 X)).le])
lemma qhp (sh:Scene P F b X) (hc:c∈qc.all P) :
  qg F (rotation c) (vp F X)∧qg F (back c) (vp F X):=by
 obtain ⟨h₁,h₂,_⟩:=qz.mp hc
 have hl:=qeM sh (jv h₁)
 have hr:=qeM sh (jv h₂)
 change qg F (vec c.2/vec c.1) _∧qg F (vec c.2/vec c.1)⁻¹ _
 rw [inv_div,div_eq_mul_inv,div_eq_mul_inv (vec c.1)]
 exact ⟨hr.mul (qbw hl (jw h₁)),hl.mul (qbw hr (jw h₂))⟩
lemma qhf :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    vV F (vp F X)≤ big 0.001 X ∧
    (2*((F.degree+1)*vp F X+2)+1)^F.degree≤ big 0.001 X:=by
 apply jS (by norm_num)
 intro F hf
 unfold vV vp
 rw [eventually_and]; constructor <;> ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
structure qZ (sh:Scene P F b X) (c:qj):Prop where
 pair:c∈qc.all P
 src:Clean sh (vec c.1)
 dst:Clean sh (vec c.2)
def vr (sh:Scene P F b X) (Z:ℝ) (c:qj):=
 (record sh Z c.1,record sh Z c.2)
lemma qdK {c':qj} (hc:qZ s₀ c) (hc':qZ s₀ c')
  (he:vr s₀ Z c=vr s₀ Z c') (hp:jj s₀ Z p₀) :
  step F (rotation c) p₀=step F (rotation c') p₀:=by
 obtain ⟨hl,hr,_⟩:=qz.mp hc.pair
 obtain ⟨hl',hr',_⟩:=qz.mp hc'.pair
 rw [vE s₀ hc.pair,vE s₀ hc'.pair]
 exact congrArg₂ (·-·)
  (qgd (vO hr) (vO hr') hc.dst hc'.dst (congrArg Prod.snd he) hp)
  (qgd (vO hl) (vO hl') hc.src hc'.src (congrArg Prod.fst he) hp)
lemma qdN (ha:0.025≤ a) (hu:a≤1) (hc:0.051 < d) (hd:a+0.012 < d) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (S:Finset qj),(∀ c∈S,qZ sh c) →
      ((S.image (vr sh (exp (a*X)))).card:ℝ)≤(big d X)^2:=by
 filter_upwards [qmB ha hu hc hd] with X hx P F b sh S h
 let I:=P.offDiag.filter (fun t=>Clean sh (vec t))
 let A:=I.image (record sh (exp (a*X)))
 have hh:(A.card:ℝ)≤ big d X:=
  hx P F b sh I ((filter_subset ..).trans qbd) (fun _ ht=>(mem_filter.mp ht).2)
 have hs:S.image (vr sh (exp (a*X)))⊆A ×ˢ A:=by
  intro v hv
  obtain ⟨c,hc',rfl⟩:=mem_image.mp hv
  obtain ⟨hl,hr,_⟩:=qz.mp (h c hc').pair
  exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hl,(h c hc').src⟩),
    mem_image_of_mem _ (mem_filter.mpr ⟨hr,(h c hc').dst⟩)⟩
 refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
 rw [card_product,Nat.cast_mul,←sq]
 exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _
lemma Scene.deg' (sh:Scene P F b X):(F.degree:ℝ)≤ exp (0.001*X):=
 sh.deg.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))
set_option maxHeartbeats 1600000 in
lemma qko :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (S:Finset qj),(∀ c∈S,qZ sh c) →
    (∀ c∈S,qg F (rotation c) (exp (2*X)))→ qN.jT P S F X:=by
 have hh : ∀ᶠ X in atTop,(big 0.07 X)^2+1≤ big 0.11 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qdN (a:=0.025) (d:=0.07) le_rfl (by norm_num)
  (by norm_num) (by norm_num),hh] with X hR ht P F b sh S hc hl
 refine ⟨sh.deg',fun _ h=>(hc _ h).pair,hl,le_trans (add_le_add_left
  (le_trans (Nat.cast_le.mpr (jn.qfj ?_)) (hR _ _ _ sh _ hc)) _) ht⟩
 intro c h c' h' he
 funext p
 simp only [Function.comp_apply,early]
 split
 next hh =>
  have hp:jj sh (exp (0.025*X)) p:=.inr
    (((log_le_iff_le_exp (qs.qR _)).mpr hh).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num) sh.xp)))
  have h₁:=(hc c h).pair
  have h₂:=(hc c' h').pair
  exact (qci (jM sh h₁) (jM sh h₂) (qI (qc.unit h₁))
    (qI (qc.unit h₂))).mp (qdK (hc _ h) (hc _ h') he hp)
 rfl
lemma qhk (T:Finset (Place L₀)) :
  logN (packet T 1).val=price T:=by
 change log (sizeI (packet T 1))=_
 rw [qce,log_exp,Nat.cast_one,one_mul]
set_option maxHeartbeats 1600000 in
lemma qiZ :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
   ∀ (S:Finset qj) (T:qj→ Finset (Place F.K)),
     (∀ c∈S,price (T c)≤ exp X) →
     ((S.image (fun c=>(packet (T c) 1).val)).card:ℝ)≤ big 1.01 X:=by
 have ht : ∀ᶠ X:ℝ in atTop,exp X+(24+16*(exp X+1))*exp (0.00001*X)≤ exp (1.01*X):=by
  have h : ∀ᶠ X:ℝ in atTop,exp (1*X)+(24+16*(exp (1*X)+1))*exp (0.00001*X)≤ exp (1.01*X):=by
    with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
  simpa only [one_mul] using h
 filter_upwards [ht] with X h F hd S T he
 refine le_trans (qs.qdQ (exp_pos X).le ?_) (exp_le_exp.mpr (le_trans ?_ h))
 ·intro I hi
  obtain ⟨c,hc,rfl⟩:=mem_image.mp hi
  exact ⟨nonZeroDivisors.ne_zero (packet (T c) 1).property,(qhk _).le.trans (he c hc)⟩
 unfold qs.bonus
 apply add_le_add_right
 exact mul_le_mul (by linarith [log_le_sub_one_of_pos (show 0 < exp X+1 by positivity)])
  hd (Nat.cast_nonneg _) (by positivity)
def vk (X:ℝ) (S:Finset qj):=
 ((S.image rotation).card:ℝ)≤ big 1.1 X
set_option maxHeartbeats 1600000 in
lemma qkR :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (S:Finset qj),(∀ c∈S,qZ sh c) →
    ∀ (T:qj→ Finset (Place F.K)),
    (∀ c∈S,price (T c)≤ exp X) →
    (∀ c∈S, ∀ c'∈S,vr sh (exp X) c=vr sh (exp X) c' →
      (packet (T c) 1).val=(packet (T c') 1).val →
      rates F (back c)=rates F (back c'))→ vk X S:=by
 have hh : ∀ᶠ X in atTop,big 1.02 X^2*(big 1.01 X*big 0.001 X)≤ big 1.1 X:=by
  ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qdN (a:=1) (d:=1.02) (by norm_num) le_rfl
  (by norm_num) (by norm_num),qiZ,qhf,hh] with X hR hp ho ht
 intro P F b sh S hc T he hr
 have hl:(S.image rotation).card≤(S.image back).card:=
  jn.qfj (fun _ _ _ _ h=>inv_injective h)
 have hd:=hR _ _ _ sh S hc
 rw [one_mul] at hd
 refine (Nat.cast_le.mpr hl).trans (le_trans (qfi back hd
  (mul_nonneg (qE ..).le (qE ..).le) ?_) ht)
 intro V hv hv'
 refine qfi back (hp F sh.deg V T (fun _ h=>he _ (hv h))) (qE ..).le ?_
 intro U hu hu'
 refine le_trans (qfM (qgU F X) ?_ ?_) (ho F sh.deg).1
 ·intro u h
  obtain ⟨c,hc',rfl⟩:=mem_image.mp h
  have hm:=(hc _ (hv (hu hc'))).pair
  exact ⟨qI (qcv hm),(qhp sh hm).2⟩
 ·intro u h v h'
  obtain ⟨c,hc',rfl⟩:=mem_image.mp h
  obtain ⟨q,hq,rfl⟩:=mem_image.mp h'
  exact hr _ (hv (hu hc')) _ (hv (hu hq)) (hv' _ (hu hc') _ (hu hq)) (hu' _ hc' _ hq)
lemma qra :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (S:Finset qj),(∀ c∈S,qZ sh c) →
    (∀ c∈S, ∀ p, ¬ jj sh (exp X) p→ step F (rotation c) p=0) →
    vk X S:=by
 filter_upwards [qkR] with X h P F b sh S hc hp
 refine h P F b sh S hc (fun _ => ∅) (by simp [price,(exp_pos X).le]) ?_
 intro c h₁ c' h₂ he _
 funext p
 have h₁':=(hc _ h₁).pair
 have h₂':=(hc _ h₂).pair
 apply (qci (qgP sh h₁') (qgP sh h₂')
  (qI (qcv h₁')) (qI (qcv h₂'))).mp
 rw [qbS sh h₁',qbS sh h₂']
 by_cases hh:jj sh (exp X) p
 ·exact congrArg Neg.neg (qdK (hc _ h₁) (hc _ h₂) he hh)
 rw [hp _ h₁ _ hh,hp _ h₂ _ hh]
def sources (S:Finset qj):=S.image (fun c=>vec c.1)
lemma qhr (hs:S⊆qc.all P):sources S⊆P-P:=by
 intro u hu
 obtain ⟨c,hc,rfl⟩:=mem_image.mp hu
 exact jv (qz.mp (hs hc)).1
lemma qgV (hs:S⊆qc.all P)
  (hr : ∀ c∈S, ∀ e∈S,rotation c=rotation e) :
  (S.card:ℝ)≤((sources S).card:ℝ)*(P.card:ℝ)^2:=by
 let f:=fun c:qj=>(vec c.1,c.1.1,c.2.1)
 have hm:S.image f⊆sources S ×ˢ (P ×ˢ P):=by
  intro x hx
  obtain ⟨c,hc,rfl⟩:=mem_image.mp hx
  obtain ⟨hl,hr,_⟩:=qz.mp (hs hc)
  exact mem_product.mpr ⟨mem_image_of_mem _ hc,
    mem_product.mpr ⟨(mem_offDiag.mp hl).1,(mem_offDiag.mp hr).1⟩⟩
 have hj:Set.InjOn f (S:Set qj):=by
  intro c hc d hd he
  obtain ⟨hv,h₁,h₂⟩:vec c.1=vec d.1∧c.1.1=d.1.1∧c.2.1=d.2.1:=by
    simpa only [f,Prod.mk.injEq] using he
  have ht:vec c.2=vec d.2:=by
    rw [←qbJ (hs hc),←qbJ (hs hd),hv,hr _ hc _ hd]
  exact Prod.ext (Prod.ext h₁ (by rw [←qab c.1,←qab d.1,h₁,hv]))
    (Prod.ext h₂ (by rw [←qab c.2,←qab d.2,h₂,ht]))
 rw [←card_image_of_injOn hj,sq,←Nat.cast_mul,←Nat.cast_mul,←card_product,←card_product]
 exact Nat.cast_le.mpr (card_le_card hm)
lemma qlK (sh:Scene P F b X) (hs:S⊆qc.all P)
  (hc:c∈qc.all P) (hr : ∀ d∈S,rotation d=rotation c)
  (hh : ¬ qg F (rotation c) (exp (2*X))) (hx:10≤ exp (2*X)) :
  (S.card:ℝ)≤ exp (53*exp (0.00001*X) - exp (2*X)/4)*(P.card:ℝ)^3:=by
 have hl:exp (exp (2*X)/4)≤(sh.chart.M sh.o:ℝ):=by
  refine le_trans (exp_le_exp.mpr ?_) sh.long
  exact (div_le_self (exp_pos _).le (by norm_num)).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) sh.xp))
 have ht : ∀ x∈sources S,rotation c*x+0∈P-P:=by
  intro v hv
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hv
  rw [←hr _ hd,add_zero,qbJ (hs hd)]
  exact jv (qz.mp (hs hd)).2.1
 have he:=qeJ sh.small (qew sh.chart sh.o) (qhr hs) ht
  (jM sh hc) (qI (qc.unit hc)) hx hl hh
 refine (qgV hs (fun d hd e h=>(hr _ hd).trans (hr _ h).symm)).trans
  ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_)
 rw [mul_assoc,←pow_succ']
 exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
  (by linarith only [sh.doubling])) (by positivity)
lemma vk.mono (h:vk X S) {S':Finset qj} (hs:S'⊆S) :
  vk X S':=le_trans (Nat.cast_le.mpr (card_le_card (image_mono _ hs))) h
set_option maxHeartbeats 1600000 in
lemma qkd :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (_sh:Scene P F b X)
    (S:Finset qj),S⊆qc.all P→ vk X S →
    (∀ c∈S, ¬ qg F (rotation c) (exp (2*X))) →
      (S.card:ℝ)≤ dust 1 X*(P.card:ℝ)^3:=by
 have hx : ∀ᶠ X:ℝ in atTop,10≤ exp (2*X):=by with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have ht : ∀ᶠ X:ℝ in atTop,
    4*(exp (1.1*X)+53*exp (0.00001*X)+exp (1*X))≤ exp (2*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [ht,hx] with X hh hx P F b sh S hs hn hc
 have hm:big 1.1 X*exp (53*exp (0.00001*X)-exp (2*X)/4)≤ dust 1 X:=by
  unfold big dust; rw [←exp_add,exp_le_exp]; linarith
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
 rw [mul_assoc]
 refine jt (fun _ h=>mem_image_of_mem rotation h) hn (by positivity) ?_
 intro V hv hr
 rcases V.eq_empty_or_nonempty with h|⟨c,hc'⟩
 ·rw [h,card_empty,Nat.cast_zero]; positivity
 exact qlK sh (hv.trans hs) (hs (hv hc')) (fun _ h=>hr _ h c hc') (hc _ (hv hc')) hx
lemma qie [DecidableEq α] (col:qf→α)
  (hm:((E.image col).card:ℝ)≤ distinctDistances P*exp (0.04*X))
  (hc:((qx E col \ S).card:ℝ)≤ω*exp (0.22*X)*(P.card:ℝ)^3)
  (_hw:0≤ω):qN.qcm P S E ω X:=by
 intro A ha
 have hh:=qcC (S:=A) (f:=col) (fun _ h=>mem_image_of_mem col (ha h))
 have hr:=Nat.cast_le (α:=ℝ) |>.mpr hh
 rw [Nat.cast_mul,Nat.cast_pow] at hr
 refine hr.trans ?_
 ·refine mul_le_mul hm ?_ (Nat.cast_nonneg _) (by positivity)
  have hs:qx A col \ S⊆qx E col \ S:=
    sdiff_subset_sdiff (qdL ha col) Subset.rfl
  have ht:qx A col ∩ S⊆S ∩ A ×ˢ A:=by
    intro c h
    obtain ⟨h₁,h₂⟩:=mem_inter.mp h
    obtain ⟨hl,hr,_⟩:=qz.mp h₁
    exact mem_inter.mpr ⟨h₂,mem_product.mpr ⟨hl,hr⟩⟩
  rw [←card_sdiff_add_card_inter (qx A col) S,Nat.cast_add,add_comm]
  exact add_le_add (Nat.cast_le.mpr (card_le_card ht))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hc)
structure qcl (P:Finset ℂ) (D E:Finset qf) (b X ω:ℝ):Prop where
 pos:exp (-b*X)≤ω
 passing:exp (0.4*X)≤ω * √(L P.card)
 pairs:D⊆P ×ˢ P
 retain:E⊆D
 basic:qN.coarse P D ω 2 X
 soft:qN.fine P D ω X
 kept:ω*(1/5)*(P.card:ℝ)^2≤ E.card
structure qhB [DecidableEq α] (sh:Scene P F b X) (E:Finset qf)
  (ω:ℝ) (col:qf→α) (S:Finset qj):Prop where
 count:((E.image col).card:ℝ)≤ distinctDistances P*exp (0.04*X)
 valid : ∀ c∈S,qZ sh c
 few:vk X S
 loss:((qx E col \ S).card:ℝ)≤ω*exp (0.2*X)*(P.card:ℝ)^3
lemma qcK (ha:0 < a) (b:ℝ) :
  ∀ᶠ X in atTop,dust a X≤ exp (-b*X):=by
 have hh : ∀ᶠ X:ℝ in atTop,b*X≤ exp (a*X):=by with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith); assumption
 filter_upwards [hh] with X hx
 exact exp_le_exp.mpr (by linarith)
lemma Scene.nbig :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (_:Scene P F b X),
    big 9 X < (P.card:ℝ):=by
 have hh : ∀ᶠ X in atTop,2*big 9 X+1≤ big 10 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [hh] with X hx P F b sh
 have ht:big 10 X≤ big b X:=exp_le_exp.mpr
  (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sh.large]) sh.xp))
 linarith only [hx,ht,sh.total]
set_option maxHeartbeats 1600000 in
lemma qiB (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (D E:Finset qf) (ω:ℝ),qcl P D E b X ω →
    ∀ (α:Type) (_:DecidableEq α) (col:qf→α) (S:Finset qj),
    qhB sh E ω col S→ qN.qbh P F X (1/20):=by
 have hh : ∀ᶠ X:ℝ in atTop,exp (0.2*X)+1≤ exp (0.22*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [qN.first (C:=2) (c₀:=1/5) (by norm_num) (by norm_num),
  qko,qkd,Scene.nbig,qcK (a:=1) (by norm_num) b,hh]
  with X hf hi ht hn hd hx P F sh D E ω he α i col S hc
 let S':=S.filter fun c=>qg F (rotation c) (exp (2*X))
 have hp:0 < ω:=lt_of_lt_of_le (exp_pos _) he.pos
 have hl:((S \ S').card:ℝ)≤ dust 1 X*(P.card:ℝ)^3:=by
  refine ht _ _ _ sh _ (fun _ h=>(hc.valid _ (mem_sdiff.mp h).1).pair)
    (hc.few.mono sdiff_subset) ?_
  intro c h hx
  exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hx⟩)
 have ha:((qx E col \ S').card:ℝ)≤ω*exp (0.22*X)*(P.card:ℝ)^3:=by
  have hs:qx E col \ S'⊆(qx E col \ S) ∪ (S \ S'):=by
    intro c h
    obtain ⟨hu,hv⟩:=mem_sdiff.mp h
    by_cases hy:c∈S
    ·exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hv⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hy⟩)
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))) ?_
  rw [Nat.cast_add]
  refine le_trans (add_le_add hc.loss hl) ?_
  rw [←add_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left hx hp.le)) (by positivity)
  rw [mul_add,mul_one]
  exact add_le_add le_rfl (hd.trans he.pos)
 have ho:=hi P F b sh S' (fun _ h=>hc.valid _ (mem_filter.mp h).1)
  (fun _ h=>(mem_filter.mp h).2)
 have hC:qN.Data P F X ω 2 D E S':=
  ⟨sh.card,sh.few,hn P F b sh,⟨_,exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) sh.xp),⟨sh.tovi⟩⟩,hp,he.passing,
    he.pairs,he.retain,he.basic,he.soft,ho,qie col hc.count ha hp.le⟩
 convert hf P F ω D E S' hC he.kept using 1
 norm_num
lemma qhz (P:Finset ℂ) (D:Finset qf) (hh:1≤ω*C)
  (he:0≤ε) (hw:0≤ω):jp.Upper P D ω C ε:=by
 intro A _ B _
 have ht:jp.hits D (A ×ˢ B)≤((A ×ˢ B).card:ℝ):=Nat.cast_le.mpr
  (card_le_card inter_subset_right)
 rw [card_product,Nat.cast_mul] at ht
 refine le_trans ht ?_
 rw [mul_add,←mul_assoc,←mul_assoc]
 exact le_add_of_le_of_nonneg
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hh)
    (Nat.cast_nonneg _)) (by positivity)
lemma Scene.qht (sh:Scene P F b X) : √(L P.card)=exp ((b/2)*X):=by
 rw [sh.qcX]
 have hh:exp (b*X)=(exp (b/2*X))^2:=by rw [sq,←exp_add]; ring_nf
 rw [hh,sqrt_sq (exp_pos _).le]
namespace qbQ
variable [DecidableEq α] {I J:Finset α} {f:α→ℝ} {i₀:α}
def chunks (k:ℕ) (I:Finset α):=I.powerset.filter fun S=>S.card < k
lemma qaY:J∈chunks k I ↔ J⊆I∧J.card < k:=by simp [chunks]
lemma qqr (hi:i₀ ∉ I) :
  chunks (k+1) (insert i₀ I)=chunks (k+1) I ∪ (chunks k I).image (insert i₀):=by
 unfold chunks
 rw [powerset_insert,filter_union,filter_image]
 congr 2
 exact filter_congr fun S hs=>by
  have ha:i₀ ∉ S:=fun h=>hi (mem_powerset.mp hs h)
  simp [card_insert_of_notMem ha]
def poly (D:Finset (Finset α)) (f:α→ℝ):ℝ:=∑ S∈D, ∏ p∈S,f p
lemma qpD {D E:Finset (Finset α)}
  (hi:i₀ ∉ I) (hd : ∀ S∈D,S⊆I) (he : ∀ S∈E,S⊆I) (f:α→ℝ) :
  poly (D ∪ E.image (insert i₀)) f=poly D f+f i₀*poly E f:=by
 have hn : ∀ S∈E,i₀ ∉ S:=fun S h hi'=>hi (he _ h hi')
 have hm:Disjoint D (E.image (insert i₀)):=by
  rw [Finset.disjoint_left]
  intro S hs hh
  obtain ⟨_,_,rfl⟩:=mem_image.mp hh
  exact hi (hd _ hs (mem_insert_self ..))
 have hj:Set.InjOn (insert i₀) (E:Set (Finset α)):=by
  intro S hs T ht h
  simpa only [erase_insert (hn S hs),erase_insert (hn T ht)] using congrArg (·.erase i₀) h
 rw [poly,sum_union hm,sum_image hj,poly,poly,Finset.mul_sum]
 exact congrArg (_ + ·) (sum_congr rfl fun _ h=>prod_insert (hn _ h))
def approx (k:ℕ) (I:Finset α) (f:α→ℝ):=poly (chunks k I) (-f)
def level (k:ℕ) (I:Finset α) (f:α→ℝ):=poly (I.powersetCard k) f
lemma qqc (hi:i₀ ∉ I) :
  approx (k+1) (insert i₀ I) f=approx (k+1) I f - f i₀*approx k I f:=by
 rw [approx,qqr hi,qpD hi (fun _ h=>(qaY.mp h).1)
  (fun _ h=>(qaY.mp h).1),Pi.neg_apply,neg_mul,sub_eq_add_neg]
 rfl
lemma qrt (hi:i₀ ∉ I) :
  level (k+1) (insert i₀ I) f=level (k+1) I f+f i₀*level k I f:=by
 rw [level,powersetCard_succ_insert hi]
 exact qpD hi (fun _ h=>(mem_powersetCard.mp h).1)
  (fun _ h=>(mem_powersetCard.mp h).1) _
def avoid (I:Finset α) (f:α→ℝ):=∏ p∈I,(1 - f p)
set_option maxHeartbeats 1600000 in
lemma bound (hf : ∀ p∈I,f p∈Set.Icc 0 1) (k:ℕ) :
  |avoid I f - approx k I f| ≤ level k I f:=by
 induction I using Finset.induction_on generalizing k with
 | empty =>
  cases k with
  | zero=>simp [avoid,approx,chunks,level,poly]
  | succ k =>
    have h:chunks (k+1) (∅:Finset α) = {∅}:=by ext; simp [qaY]; aesop
    have h':powersetCard (k+1) (∅:Finset α) = ∅:=by
      ext; simp [mem_powersetCard]; aesop
    simp [avoid,approx,level,h,h',poly]
 | @insert i I hi ih =>
  cases k with
  | zero =>
    have hh : ∀ p∈insert i I,0≤1-f p:=fun _ h=>sub_nonneg.mpr (hf _ h).2
    simp only [avoid,approx,chunks,level,poly,Nat.not_lt_zero,filter_false,sum_empty,
      sub_zero,powersetCard_zero,sum_singleton,prod_empty,abs_of_nonneg (prod_nonneg hh)]
    exact prod_le_one hh (fun _ h=>sub_le_self _ (hf _ h).1)
  | succ k =>
    have hi':=(hf i (mem_insert_self ..)).1
    have ha:=ih (fun _ h=>hf _ (mem_insert_of_mem h))
    have he:avoid (insert i I) f=(1-f i)*avoid I f:=prod_insert hi
    rw [he,qqc hi,qrt hi,show (1-f i)*avoid I f -
      (approx (k+1) I f - f i*approx k I f) =
      (avoid I f - approx (k+1) I f) - f i*(avoid I f - approx k I f) by ring]
    refine (abs_sub ..).trans (add_le_add (ha _) ?_)
    rw [abs_mul,abs_of_nonneg hi']
    exact mul_le_mul_of_nonneg_left (ha _) hi'
lemma qpp (hf : ∀ p∈I,0≤ f p) (ha:0≤ a) (ha':a≤1) :
  level k I (fun i=>a*f i)≤ exp (exp 1 * ∑ i∈I,f i - k*1):=by
 refine le_trans ?_ (qjx hf (fun _ h=>(mem_powersetCard.mp h).imp_right
  (fun h=>h.ge)) zero_le_one)
 refine sum_le_sum fun S hs=>prod_le_prod ?_ ?_
 ·exact fun i hi=>mul_nonneg ha (hf i ((mem_powersetCard.mp hs).1 hi))
 exact fun i hi=>mul_le_of_le_one_left (hf i ((mem_powersetCard.mp hs).1 hi)) ha'
set_option maxHeartbeats 1600000 in
lemma qqU (hf : ∀ p∈I,f p∈Set.Icc 0 1) :
  |avoid I f - exp (-(∑ p∈I,f p))| ≤ ∑ p∈I,(f p)^2:=by
 induction I using Finset.induction_on with
 | empty=>simp [avoid]
 | @insert i I hi ih =>
  have hh:=hf i (mem_insert_self ..)
  have ht : ∀ p∈I,f p∈Set.Icc 0 1:=fun _ h=>hf _ (mem_insert_of_mem h)
  have ha:=ih ht
  have hm : |1 - f i - exp (-f i)| ≤ (f i)^2:=by
    rw [abs_of_nonpos (by linarith only [add_one_le_exp (-f i)])]
    have hs:=add_one_le_exp (f i)
    have hl:exp (-f i)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr hh.1)
    have hx:=mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hh.2)
    have he:=mul_le_mul_of_nonneg_right hx (exp_pos (-f i)).le
    rw [mul_assoc (1-f i) (exp (f i)),←exp_add,add_neg_cancel,exp_zero,mul_one] at he
    nlinarith only [he,mul_le_mul_of_nonneg_right hl (sq_nonneg (f i))]
  have hb:exp (-(∑ p∈I,f p))≤1:=
    exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg (fun _ h=>(ht _ h).1)))
  rw [sum_insert hi,sum_insert hi,neg_add,exp_add,show avoid (insert i I) f =
    (1-f i)*avoid I f from prod_insert hi]
  rw [show (1-f i)*avoid I f - exp (-f i)*exp (-(∑ p∈I,f p)) =
    (1-f i-exp (-f i))*exp (-(∑ p∈I,f p)) +
    (1-f i)*(avoid I f-exp (-(∑ p∈I,f p))) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hm
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1)).trans ha
end qbQ
namespace qbQ
variable {Ω:Type} [DecidableEq α] {I:Finset α} {R₀:Finset Ω} {f g:α→ℝ}
variable {w:Ω→ℝ} {data:Ω→α→ℝ} {N₀:ℝ} {𝒟:Finset (Finset α)}
def scale (a:ℝ) (f:α→ℝ):=fun p=>a*f p
lemma qsE (w:Ω→ℝ) (data:Ω→α→ℝ) (N:ℝ) (f:α→ℝ)
  (D:Finset (Finset α)) (a:ℝ) (R:Finset Ω) :
  (∑ x∈R,w x*poly D (scale a (data x))) - N*poly D (scale a f) =
    ∑ S∈D,a^S.card*((∑ x∈R,w x * ∏ p∈S,data x p) - N * ∏ p∈S,f p):=by
 simp only [poly,scale,Finset.prod_mul_distrib,prod_const,Finset.mul_sum]
 rw [sum_comm,←sum_sub_distrib]
 refine sum_congr rfl fun S _ => ?_
 rw [mul_sub,Finset.mul_sum]
 have hh : ∑ x∈R,w x*(a^S.card * ∏ p∈S,data x p) =
  ∑ x∈R,a^S.card*(w x * ∏ p∈S,data x p):=
    sum_congr rfl fun x _=>mul_left_comm ..
 rw [hh,mul_left_comm N]
def qee (w:Ω→ℝ) (data:Ω→α→ℝ) (N:ℝ) (f:α→ℝ)
  (D:Finset (Finset α)) (R:Finset Ω):=
 ∑ S∈D, |(∑ x∈R,w x * ∏ p∈S,data x p) - N * ∏ p∈S,f p|
lemma qpE (ha : |a| ≤ 1) (hd:𝒟⊆chunks (k+1) I)
  (he:qee w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*poly 𝒟 (scale a (data x))) - N₀*poly 𝒟 (scale a f)| ≤ ε:=by
 rw [qsE]
 refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
  ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _=>abs_nonneg _)).trans he))
 intro S _
 rw [abs_mul,abs_pow]
 exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
lemma qrs (hf : ∀ p∈I,0≤ f p) (ha:0≤ a) (ha':a≤1)
  (hn:0≤ N₀) (he:qee w data N₀ f (chunks (k+1) I) R₀≤ε) :
  ∑ x∈R₀,w x*level k I (scale a (data x)) ≤
    N₀*exp (exp 1 * ∑ i∈I,f i - k)+ε:=by
 have hc:I.powersetCard k⊆chunks (k+1) I:=by
  intro S hs
  exact qaY.mpr ((mem_powersetCard.mp hs).imp_right fun h=>by omega)
 have hb:=(le_abs_self _).trans (qpE (by rwa [abs_of_nonneg ha]) hc he)
 have hl:level k I (scale a f)≤ exp (exp 1 * ∑ i∈I,f i - k):=by
  have hh:=qpp (k:=k) hf ha ha'
  rw [mul_one] at hh
  exact hh
 have ht:=mul_le_mul_of_nonneg_left hl hn
 unfold level at ht ⊢
 linarith only [ht,hb]
lemma qhq (hf : ∀ p∈I,f p∈Set.Icc 0 1) (ha:0≤ a) (ha':a≤1) :
  ∀ p∈I,scale a f p∈Set.Icc 0 1:=by
 intro p hp
 have h:=hf _ hp
 exact ⟨mul_nonneg ha h.1,mul_le_one₀ ha' h.1 h.2⟩
lemma qqb (ha:0≤ a) (ha':a≤1)
  (he:qee w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*approx k I (scale a (data x))) - N₀*approx k I (scale a f)| ≤ ε:=by
 have hc:chunks k I⊆chunks (k+1) I:=fun _ hs =>
  qaY.mpr ((qaY.mp hs).imp_right fun h=>by omega)
 have hs (g:α→ℝ) : -scale a g=scale (-a) g:=by funext p; simp [scale]
 simp only [approx,hs]
 exact qpE (by rwa [abs_neg,abs_of_nonneg ha]) hc he
set_option maxHeartbeats 1600000 in
lemma transfer (hf : ∀ p∈I,f p∈Set.Icc 0 1) (ha:0≤ a) (ha':a≤1)
  (hn:0≤ N₀) (hw : ∀ x∈R₀,0≤ w x)
  (hd : ∀ x∈R₀, ∀ p∈I,data x p∈Set.Icc 0 1)
  (he:qee w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*avoid I (scale a (data x))) - N₀*avoid I (scale a f)| ≤
    2*ε+2*N₀*exp (exp 1 * ∑ i∈I,f i - k):=by
 have h₁ : |(∑ x∈R₀,w x*avoid I (scale a (data x))) -
    (∑ x∈R₀,w x*approx k I (scale a (data x)))| ≤
    N₀*exp (exp 1 * ∑ i∈I,f i - k)+ε:=by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum ?_)
    (qrs (fun _ h=>(hf _ h).1) ha ha' hn he))
  intro x hx
  rw [←mul_sub,abs_mul,abs_of_nonneg (hw _ hx)]
  exact mul_le_mul_of_nonneg_left (bound (qhq (hd _ hx) ha ha') k) (hw _ hx)
 have h₂:=qqb ha ha' he
 have h₃ : |N₀*approx k I (scale a f) - N₀*avoid I (scale a f)| ≤
    N₀*exp (exp 1 * ∑ i∈I,f i - k):=by
  rw [←mul_sub,abs_mul,abs_of_nonneg hn,abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ hn
  have hh:=qpp (k:=k) (fun _ h=>(hf _ h).1) ha ha'
  rw [mul_one] at hh
  exact (bound (qhq hf ha ha') k).trans hh
 refine (abs_sub_le _ (∑ x∈R₀,w x*approx k I (scale a (data x))) _).trans ?_
 refine le_trans (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))) ?_
 exact le_of_eq (by ring)
lemma qqV (hf : ∀ p∈I,f p∈Set.Icc 0 1) (ha:0≤ a) (ha':a≤1)
  (hn:0≤ N₀) (hw : ∀ x∈R₀,0≤ w x)
  (hd : ∀ x∈R₀, ∀ p∈I,data x p∈Set.Icc 0 1)
  (he:qee w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*avoid I (scale a (data x))) - N₀*exp (-(a * ∑ i∈I,f i))| ≤
    2*ε+N₀*(2*exp (exp 1 * ∑ i∈I,f i - k) + ∑ p∈I,(f p)^2):=by
 have hh:=transfer hf ha ha' hn hw hd he
 have ht : |avoid I (scale a f) - exp (-(a * ∑ i∈I,f i))| ≤ ∑ p∈I,(f p)^2:=by
  rw [Finset.mul_sum]
  refine (qqU (qhq hf ha ha')).trans (sum_le_sum ?_)
  intro i hi
  exact pow_le_pow_left₀ ((qhq hf ha ha' _ hi).1)
    (mul_le_of_le_one_left (hf _ hi).1 ha') 2
 refine (abs_sub_le _ (N₀*avoid I (scale a f)) _).trans ?_
 rw [←mul_sub N₀,abs_mul,abs_of_nonneg hn]
 exact (add_le_add hh (mul_le_mul_of_nonneg_left ht hn)).trans_eq (by ring)
end qbQ
end qJ
namespace qJ
variable {ω ε:ℝ}
variable {𝒯:Finset (Finset (Place F.K))} {s₀:Scene P F b X}
open qbQ
variable {𝒜 𝓑:Finset (Finset (Place F.K))} {I J:Finset (Place F.K)}
def chance (p:Place L₀):=(qm p)⁻¹
def volume (I:Finset (Place L₀)):=∑ p∈I,chance p
lemma vK (p:Place L₀):0 < chance p:=inv_pos.mpr (jb _)
lemma qql (p:Place L₀):chance p∈Set.Icc (0:ℝ) 1:=
 ⟨(vK _).le,inv_le_one_of_one_le₀ (qag _).le⟩
def outcome (F:qb) (s:qf) (p:Place F.K):ℝ:=
 if agrees F s p then 1 else 0
lemma qlS (F:qb) (s:qf) (p:Place F.K) :
  outcome F s p∈Set.Icc (0:ℝ) 1:=by unfold outcome; split <;> simp
lemma qpI (F:qb) (s:qf) (T:Finset (Place F.K)) :
  ∏ p∈T,outcome F s p=if ∀ p∈T,agrees F s p then 1 else 0:=by
 unfold outcome; exact prod_boole
lemma thinning (F:qb) (s:qf) (T:Finset (Place F.K)) (a:ℝ) :
  qbQ.avoid T (qbQ.scale (1-a) (outcome F s))=a^(markedAt F T s).card:=by
 rw [avoid,markedAt,←prod_const,prod_filter]
 refine prod_congr rfl (fun _ _ => ?_)
 simp only [qbQ.scale,outcome]
 split <;> ring
def weight (F:qb) (𝒜:Finset (Finset (Place F.K))) (s:qf):=
 poly 𝒜 (outcome F s)
def mainTerm (𝒜:Finset (Finset (Place L₀))):=poly 𝒜 chance
lemma vb (F:qb) (𝒜:Finset (Finset (Place F.K))) (s:qf) :
  0≤ weight F 𝒜 s:=
 sum_nonneg fun _ _=>prod_nonneg fun _ _=>(qlS ..).1
lemma qrG (𝒜:Finset (Finset (Place L₀))):0≤ mainTerm 𝒜:=
 sum_nonneg fun _ _=>prod_nonneg fun _ _=>(vK _).le
lemma qqx (sh:Scene P F b X) (hu:U⊆P) (hv:V⊆P)
  (T:Finset (Place F.K)) :
  ∑ s∈U ×ˢ V, ∏ p∈T,outcome F s p =
    ((qk.hits (label F 1 T) U V).card:ℝ):=by
 rw [qk.hits,←sum_boole]
 refine sum_congr rfl fun s hs => ?_
 have ht:s∈P ×ˢ P:=product_subset_product hu hv hs
 rw [qpI]
 simp only [qrp sh ht]
lemma qoP (sh:Scene P F b X) (hu:U⊆P) (hv:V⊆P) (T:Finset (Place F.K)) :
  cost F T U V = |(∑ s∈U ×ˢ V, ∏ p∈T,outcome F s p) -
    (U.card:ℝ)*V.card * ∏ p∈T,chance p|:=by
 rw [cost,qhj,qqx sh hu hv]
 rfl
def extras (𝒜 𝓑:Finset (Finset (Place L₀))):=
 (𝒜 ×ˢ 𝓑).image (fun e=>e.1 ∪ e.2)
lemma qjG :
  T₀∈extras 𝒜 𝓑 ↔ ∃ A∈𝒜, ∃ B∈𝓑,A ∪ B=T₀:=by simp [extras]; grind
lemma qqW (h : ∀ A∈𝒜, ∀ B∈𝓑,Disjoint A B) :
  Set.InjOn (fun e:Finset (Place F.K) × Finset (Place F.K)=>e.1 ∪ e.2) ↑(𝒜 ×ˢ 𝓑):=by
 intro x hx y hy he
 obtain ⟨hx₁,hx₂⟩:=mem_product.mp hx
 obtain ⟨hy₁,hy₂⟩:=mem_product.mp hy
 have h₁:=disjoint_left.mp (h _ hx₁ _ hy₂)
 have h₂:=disjoint_left.mp (h _ hy₁ _ hx₂)
 change x.1 ∪ x.2=y.1 ∪ y.2 at he
 have hk (p):=Finset.ext_iff.mp he p
 simp only [mem_union] at hk
 apply Prod.ext <;> ext p <;> specialize hk p <;> grind
lemma qrT (sh:Scene P F b X) (hu:U⊆P) (hv:V⊆P)
  (h : ∀ A∈𝒜,Disjoint A T₀) :
  |(∑ s∈U ×ˢ V,weight F 𝒜 s * ∏ p∈T₀,outcome F s p) -
    ((U.card:ℝ)*V.card*mainTerm 𝒜) * ∏ p∈T₀,chance p| ≤
    ∑ A∈𝒜,cost F (A ∪ T₀) U V:=by
 simp only [weight,mainTerm,poly,Finset.sum_mul,Finset.mul_sum]
 rw [sum_comm,←sum_sub_distrib]
 refine (abs_sum_le_sum_abs ..).trans (le_of_eq (sum_congr rfl fun A ha => ?_))
 rw [qoP sh hu hv,prod_union (h A ha),mul_assoc]
 simp only [prod_union (h A ha)]
lemma qts (sh:Scene P F b X) (hu:U⊆P) (hv:V⊆P)
  (h : ∀ A∈𝒜, ∀ B∈𝓑,Disjoint A B) :
  qee (weight F 𝒜) (outcome F) ((U.card:ℝ)*V.card*mainTerm 𝒜) chance 𝓑 (U ×ˢ V) ≤
    ∑ S∈extras 𝒜 𝓑,cost F S U V:=by
 rw [extras,sum_image (qqW h),sum_product,sum_comm]
 exact sum_le_sum fun B hb=>qrT sh hu hv (fun _ ha=>h _ ha B hb)
lemma qqZ (h : ∀ T∈𝒜,J⊆T∧T⊆I) :
  mainTerm 𝒜≤(∏ p∈J,chance p)*exp (volume I):=by
 have hf:Set.InjOn (· \ J) (𝒜:Set (Finset (Place F.K))):=by
  intro T ht S hs he
  change T \ J=S \ J at he
  rw [←sdiff_union_of_subset (h _ ht).1,←sdiff_union_of_subset (h _ hs).1,he]
 have hd:𝒜.image (· \ J)⊆I.powerset:=by
  intro T ht
  obtain ⟨S,hs,rfl⟩:=mem_image.mp ht
  exact mem_powerset.mpr (sdiff_subset.trans (h _ hs).2)
 have hh:=qpd (T:=I) (f:=chance) (fun _ _=>(vK _).le)
 rw [prod_one_add] at hh
 have he:=(sum_le_sum_of_subset_of_nonneg (f:=fun T => ∏ p∈T,chance p) hd
  (fun _ _ _=>prod_nonneg fun _ _=>(vK _).le)).trans hh
 rw [sum_image hf] at he
 refine le_trans ?_ (mul_le_mul_of_nonneg_left he (prod_nonneg fun _ _=>(vK _).le))
 rw [mul_comm,Finset.sum_mul]
 exact le_of_eq (sum_congr rfl fun T ht=>(prod_sdiff (h _ ht).1).symm)
lemma qpA (h : ¬ qS T₀) :
  ∃ p∈T₀, ∃ q∈T₀,prime p=prime q∧p≠q:=by
 unfold qS Set.InjOn at h
 push Not at h
 exact h
set_option maxHeartbeats 1600000 in
lemma qsU (h : ∀ T∈𝒜, ¬ qS T∧T⊆I)
  (hf : ∀ p∈I,chance p≤ε) :
  mainTerm 𝒜≤ volume I*(F.degree*ε*exp (volume I)):=by
 have he : ∀ T∈𝒜, ∃ p∈I,p∈T ∧ ∃ q∈T,prime q=prime p∧p≠q:=by
  intro T ht
  obtain ⟨p,hp,q,hq,he,hne⟩:=qpA (h _ ht).1
  exact ⟨p,(h _ ht).2 hp,hp,q,hq,he.symm,hne⟩
 rw [volume,Finset.sum_mul]
 refine qoQ (fun T p=>p∈T ∧ ∃ q∈T,prime q=prime p∧p≠q)
  (fun _ _=>prod_nonneg fun _ _=>(vK _).le) he ?_
 intro p hp A ha hr
 have hh : ∀ T∈A, ∃ q∈I.filter (fun q=>prime q=prime p),p≠q∧p∈T∧q∈T:=by
  intro T ht
  obtain ⟨h₁,q,h₂,h₃,h₄⟩:=hr _ ht
  exact ⟨_,mem_filter.mpr ⟨(h _ (ha ht)).2 h₂,h₃⟩,h₄,h₁,h₂⟩
 let J:=I.filter fun q=>prime q=prime p
 have ht:(J.card:ℝ)≤ F.degree:=jx.qaf I (prime p)
 have hx:=(vK p).le.trans (hf p hp)
 refine le_trans (b:=∑ _q∈J,chance p*ε*exp (volume I)) ?_ ?_
 ·refine qoQ (fun T q=>p≠q∧p∈T∧q∈T)
    (fun _ _=>prod_nonneg fun _ _=>(vK _).le) hh ?_
  intro q hq B hb hs
  by_cases he:p=q
  · have:B = ∅:=eq_empty_iff_forall_notMem.mpr fun _ h=>(hs _ h).1 he
    rw [this,sum_empty]
    exact mul_nonneg (mul_nonneg (vK _).le hx) (exp_pos _).le
  refine le_trans (qqZ (I:=I) (J:={p,q}) ?_) ?_
  · intro T ht
    exact ⟨insert_subset (hs _ ht).2.1 (singleton_subset_iff.mpr (hs _ ht).2.2),(h _ (ha (hb ht))).2⟩
  rw [prod_pair he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf _ (mem_filter.mp hq).1) (vK _).le) (exp_pos _).le
 rw [sum_const,nsmul_eq_mul]
 exact le_trans (mul_le_mul_of_nonneg_right ht (mul_nonneg
  (mul_nonneg (vK _).le hx) (exp_pos _).le)) (le_of_eq (by unfold volume;ring))
lemma qsp (L₀:Type) [Field L₀] [NumberField L₀] :
  Function.Injective (fun T:Finset (Place L₀)=>(packet T 1).val):=by
 intro T S he
 ext p
 have h:=congrArg (ord p) he
 change ord p (packet T 1)=ord p (packet S 1) at h
 rw [qdT,qdT] at h
 split_ifs at h <;> first | omega | simp_all
lemma Scene.np (sh:Scene P F b X):(0:ℝ) < P.card:=by
 have:=sh.card
 exact_mod_cast (by omega:0 < P.card)
lemma Scene.qps (sh:Scene P F b X):log P.card≤ exp (b*X):=by
 rw [←sh.qcX,L]
 exact log_le_log sh.np (le_mul_of_one_le_left sh.np.le (by norm_num))
lemma Scene.bonus (sh:Scene P F b X) (hy:0≤ Y) (hy':Y≤ log P.card) :
  qs.bonus F.K Y≤(24+16*(b*X+1))*exp (0.00001*X):=by
 have hx:=mul_nonneg (show 0≤ b by linarith [sh.large]) sh.xp
 have hl:log (Y+1)≤ b*X+1:=by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  linarith only [one_le_exp_iff.mpr hx,hy'.trans sh.qps,
    mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (b*X)).le]
 exact mul_le_mul (by linarith) sh.deg (Nat.cast_nonneg _) (by positivity)
set_option maxHeartbeats 1600000 in
lemma qso (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (_:Scene P F b X)
    (𝒯:Finset (Finset (Place F.K))),
      (∀ T∈𝒯,exp (price T)≤ cutoff 0.5 X P.card) →
       (𝒯.card:ℝ)≤ dust 0.46 X*P.card:=by
 have hh : ∀ᶠ X:ℝ in atTop,
    (24+16*(b*X+1))*exp (0.00001*X)+exp (0.46*X)≤ exp ((0.5+0.008)*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [hh] with X hx P F sh 𝒯 h
 let Y:=log (cutoff 0.5 X P.card)
 have hp:0 < cutoff 0.5 X P.card:=mul_pos sh.np (jQ ..)
 have hl : ∀ T∈𝒯,price T≤ Y:=fun _ ht=>(le_log_iff_exp_le hp).mpr (h _ ht)
 rcases 𝒯.eq_empty_or_nonempty with ht|⟨T,ht⟩
 ·rw [ht,card_empty,Nat.cast_zero]
  exact mul_nonneg (jQ ..).le sh.np.le
 have hy:=(qdX _).trans (hl _ ht)
 rw [←card_image_of_injective 𝒯 (qsp F.K)]
 refine le_trans (qs.qdQ hy ?_) ?_
 ·intro I hi
  obtain ⟨S,hs,rfl⟩:=mem_image.mp hi
  exact ⟨nonZeroDivisors.ne_zero (packet S 1).property,(qhk _).le.trans (hl S hs)⟩
 have hz:=sh.bonus hy (log_le_log hp (qcG ..))
 have he:Y=log P.card + -exp ((0.5+0.008)*X):=by
  unfold Y cutoff dust
  rw [log_mul sh.np.ne' (exp_pos _).ne',log_exp]
 rw [dust,←exp_log sh.np,←exp_add,exp_le_exp]
 linarith
structure Late (sh:Scene P F b X) (p:Place F.K):Prop where
 away : ¬ jj sh (exp X) p
 degree:Ideal.absNorm p.asIdeal=prime p
lemma Late.outer (h:Late s₀ p₀):Outer s₀ p₀:=fun he =>
 h.away (qho s₀ (exp_le_exp.mpr (mul_le_of_le_one_left s₀.xp (by norm_num))) he)
lemma Late.lower (h:Late s₀ p₀):exp X < log (prime p₀):=
 lt_of_not_ge fun he=>h.away (.inr he)
lemma Late.amp (h:Late s₀ p₀):qJ.amp 1 X≤ prime p₀:=
 qgN (by rw [one_mul]; exact h.lower.le)
lemma Late.ready (h:Late s₀ p₀) (ha:a≤1) :
  vf F s₀.axis (qJ.amp a X) p₀:=by
 obtain ⟨h₁,h₂⟩:=outside s₀ h.outer.plain
 exact ⟨h.degree,h₂,h₁,(qej s₀.xp ha).trans h.amp⟩
lemma Late.qoM (h:Late s₀ p₀):chance p₀≤ dust 1 X:=by
 rw [vd,chance,qm,h.degree]
 exact inv_anti₀ (qE ..) ((Nat.le_ceil _).trans (Nat.cast_le.mpr h.amp))
lemma Late.qoL (h:Late s₀ p₀):chance p₀=(prime p₀:ℝ)⁻¹:=by
 rw [chance,qm,h.degree]
structure jG (sh:Scene P F b X) (I:Finset (Place F.K)):Prop where
 late : ∀ p∈I,Late sh p
 upper : ∀ p∈I,log (prime p)≤ exp (b*X)
lemma jG.mono (h:jG s₀ I) (hj:J⊆I):jG s₀ J:=
 ⟨fun _ hp=>h.late _ (hj hp),fun _ hp=>h.upper _ (hj hp)⟩
lemma jG.bound (h:jG s₀ I) :
  volume I≤(12+8*(b*X+1))*exp (0.00001*X):=
 le_trans (le_of_eq (sum_congr rfl fun p hp=>(h.late p hp).qoL)) (qfZ s₀ h.upper)
lemma qtA (h:jG s₀ I) (hs:s∈P.offDiag)
  (ht:T₀⊆I) (hd : ¬ qS T₀) (ha : ∀ p∈T₀,agrees F s p) :
  jV s₀ (amp 1 X) (vec s):=by
 obtain ⟨p,hp,q,hq,he,hn⟩:=qpA hd
 have hh:=h.late p (ht hp)
 have hl:=(qar s₀ hs).mp (ha _ hp)
 have hr:=(qar s₀ hs).mp (ha _ hq)
 exact ⟨p,hh.amp,(qdO _ hh.outer.plain
  (qy (s₀.jc (jv hs))) (jw hs)).mp hl,hl,
  .inr ⟨q,hr,he,hn⟩⟩
lemma qoC (F:qb) (𝒜:Finset (Finset (Place F.K))) (s:qf) :
  weight F 𝒜 s=((𝒜.filter (fun T => ∀ p∈T,agrees F s p)).card:ℝ):=by
 simp only [weight,poly,qpI,sum_boole]
lemma qtG (sh:Scene P F b X) (hs:s∈P.offDiag)
  (hm : ∀ T∈𝒜,T.card≤ expLen X) :
  weight F 𝒜 s≤(jD F X+1)^expLen X:=by
 have hb:((supp F (vec s)).card:ℝ)≤ jD F X:=by
  have ht:=qed (sh.jc (jv hs)) (jw hs)
  rw [←two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
  exact ht
 rw [qoC]
 have hc:𝒜.filter (fun T => ∀ p∈T,agrees F s p)⊆lists (supp F (vec s)) (expLen X):=by
  intro T ht
  obtain ⟨ha,he⟩:=mem_filter.mp ht
  exact qby (fun _ h=>(qar sh hs).mp (he _ h)) (hm _ ha)
 refine le_trans (Nat.cast_le.mpr ((card_le_card hc).trans (qcW ..))) ?_
 rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
 exact pow_le_pow_left₀ (by positivity) (add_le_add hb le_rfl) _
lemma qtJ (h:jG s₀ I) (hs:s∈P.offDiag)
  (hd : ∀ T∈𝒜, ¬ qS T∧T⊆I)
  (he : ¬ jV s₀ (amp 1 X) (vec s)) :
  weight F 𝒜 s=0:=by
 rw [qoC,filter_eq_empty_iff.mpr ?_,card_empty,Nat.cast_zero]
 exact fun T ht ha=>he (qtA h hs (hd _ ht).2 (hd _ ht).1 ha)
set_option maxHeartbeats 1600000 in
lemma qtH :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    (jD F X+1)^expLen X*dust 0.38 X≤ dust 0.37 X:=by
 have hh : ∀ᶠ X in atTop, ∀ m:ℕ,(m:ℝ)≤ exp (0.004*X) →
    (big 0.001 X+1)^m*dust 0.38 X≤ dust 0.37 X:=by
  apply vx (by norm_num)
  intro m hm
  ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [hh,qdo] with X h h' F hd
 have he:=(h' F hd).2.2.1
 refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ (add_le_add he le_rfl) _)
  (jQ ..).le) (h _ (qfr X))
 unfold jD big; positivity
lemma qsf :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (I:Finset (Place F.K)),jG sh I →
    ∀ (𝒜:Finset (Finset (Place F.K))),(∀ T∈𝒜,T.card≤ expLen X) →
      (∀ T∈𝒜, ¬ qS T∧T⊆I) →
      ∑ s∈P.offDiag,weight F 𝒜 s≤ dust 0.37 X*(P.card:ℝ)^2:=by
 filter_upwards [qtH,qqC] with X hp hd P F b sh I h 𝒜 hm he
 let E:=P.offDiag.filter fun s=>jV sh (amp 1 X) (vec s)
 have hs:E⊆P.offDiag:=filter_subset ..
 have hx:=hd P F b sh E hs (fun _ h=>(mem_filter.mp h).2)
 have hl:=hp F sh.deg
 rw [←sum_subset hs (fun s hs' ht=>qtJ h hs' he
  (fun hh=>ht (mem_filter.mpr ⟨hs',hh⟩)))]
 refine le_trans (sum_le_card_nsmul _ _ _ (fun _ ha=>qtG sh (hs ha) hm)) ?_
 rw [nsmul_eq_mul,mul_comm]
 have ht:0≤(jD F X+1)^expLen X:=by unfold jD big; positivity
 refine le_trans (mul_le_mul_of_nonneg_left hx ht) ?_
 rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
lemma qod (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),jG sh I→ volume I≤ exp (0.00002*X):=by
 have h : ∀ᶠ X:ℝ in atTop,(12+8*(b*X+1))*exp (0.00001*X)≤ exp (0.00002*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [h] with X hx P F sh I hi
 exact hi.bound.trans hx
set_option maxHeartbeats 1600000 in
lemma qqe (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),jG sh I →
    ∀ 𝒜:Finset (Finset (Place F.K)),(∀ T∈𝒜, ¬ qS T∧T⊆I) →
      mainTerm 𝒜≤ dust 0.9 X:=by
 have h : ∀ᶠ X:ℝ in atTop,
    (exp (0.00002*X)*exp (0.00001*X)*big 0.00002 X)*dust 1 X≤ dust 0.9 X:=by
  ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qod b,h] with X hx hr P F sh I hi 𝒜 he
 have ht:=hx P F sh I hi
 refine (qsU he (fun _ hp=>(hi.late _ hp).qoM)).trans ?_
 rw [show volume I*(F.degree*dust 1 X*exp (volume I)) =
    (volume I*F.degree*exp (volume I))*dust 1 X by ring]
 refine le_trans (mul_le_mul_of_nonneg_right ?_ (jQ ..).le) hr
 exact mul_le_mul (mul_le_mul ht sh.deg (Nat.cast_nonneg _) (exp_pos _).le)
  (exp_le_exp.mpr ht) (exp_pos _).le (by positivity)
lemma qti (F:qb) (P:Finset ℂ) (𝒜:Finset (Finset (Place F.K))) :
  ∑ s∈P ×ˢ P,weight F 𝒜 s ≤
    ∑ s∈P.offDiag,weight F 𝒜 s+(P.card:ℝ)*𝒜.card:=by
 have hh:P ×ˢ P=P.offDiag ∪ P.diag:=by
  ext s
  simp only [mem_product,mem_union,mem_offDiag,mem_diag]
  grind
 have hd:Disjoint P.offDiag P.diag:=by
  rw [Finset.disjoint_left]
  exact fun _ h h'=>(mem_offDiag.mp h).2.2 (mem_diag.mp h').2
 rw [hh,sum_union hd]
 refine add_le_add le_rfl ?_
 have hg : ∀ s∈P.diag,weight F 𝒜 s≤(𝒜.card:ℝ):=by
  intro s _
  rw [qoC]
  exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
 simpa only [diag_card,nsmul_eq_mul] using sum_le_card_nsmul P.diag _ _ hg
lemma qqh (sh:Scene P F b X) (hu:U⊆P) (hv:V⊆P)
  (𝒜:Finset (Finset (Place F.K))) :
  ∑ T∈𝒜,cost F T U V ≤
    (∑ s∈P ×ˢ P,weight F 𝒜 s)+(P.card:ℝ)^2*mainTerm 𝒜:=by
 simp only [weight,mainTerm,poly,Finset.mul_sum]
 rw [sum_comm (s:=P ×ˢ P),←sum_add_distrib]
 refine sum_le_sum fun T _ => ?_
 rw [qoP sh hu hv]
 refine (abs_sub ..).trans (add_le_add ?_ ?_)
 ·have hh : ∀ s,0 ≤ ∏ p∈T,outcome F s p:=
    fun _=>prod_nonneg fun _ _=>(qlS ..).1
  rw [abs_of_nonneg (sum_nonneg fun _ _=>hh _)]
  exact sum_le_sum_of_subset_of_nonneg (product_subset_product hu hv) (fun _ _ _=>hh _)
 have hp:0 ≤ ∏ p∈T,chance p:=prod_nonneg fun _ _=>(vK _).le
 rw [abs_of_nonneg (by positivity),sq]
 exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (card_le_card hu))
  (Nat.cast_le.mpr (card_le_card hv)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp
structure qoI (sh:Scene P F b X) (I:Finset (Place F.K))
  (𝒜:Finset (Finset (Place F.K))):Prop where
 range:jG sh I
 contained : ∀ T∈𝒜,T⊆I
 card : ∀ T∈𝒜,T.card≤ expLen X
 price : ∀ T∈𝒜,exp (qn.price T)≤ cutoff 0.5 X P.card
set_option maxHeartbeats 1600000 in
lemma qsG (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)) (𝒜:Finset (Finset (Place F.K))),qoI sh I 𝒜 →
    ∀ U⊆P, ∀ V⊆P, ∑ T∈𝒜,cost F T U V≤ dust 0.36 X*(P.card:ℝ)^2:=by
 have ht : ∀ᶠ X in atTop,4*dust 0.37 X≤ dust 0.36 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qsf,qqe b,qso b,qbG (a:=0.5)
  (by norm_num) le_rfl,ht] with X ha hm hd hs hx P F sh I 𝒜 he U hu V hv
 let R:=𝒜.filter (fun T => ¬ qS T)
 have hh : ∀ T∈R, ¬ qS T∧T⊆I:=fun _ h =>
  ⟨(mem_filter.mp h).2,he.contained _ (mem_filter.mp h).1⟩
 have h₁:=ha _ _ b sh I he.range R (fun _ h=>he.card _ (mem_filter.mp h).1) hh
 have h₂:=hm _ _ sh I he.range R hh
 have h₃:=hd _ _ sh R (fun _ h=>he.price _ (mem_filter.mp h).1)
 have h₄ : ∀ T∈𝒜.filter qS,eligible sh 0.5 T:=by
  intro T ht
  obtain ⟨hT,hD⟩:=mem_filter.mp ht
  exact ⟨he.card _ hT,hD,fun _ h=>(he.range.late _ (he.contained _ hT h)).ready (by norm_num)⟩
 have h₅:=(hs P F b sh).error h₄ (fun _ h=>he.price _ (mem_filter.mp h).1) hu hv
 rw [←sum_filter_add_sum_filter_not 𝒜 qS]
 refine le_trans (add_le_add h₅ (qqh sh hu hv R)) ?_
 refine le_trans (b:=4*dust 0.37 X*(P.card:ℝ)^2) ?_
  (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
 have h6:=(qti F P R).trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ sh.np.le))
 have h7:=mul_le_mul_of_nonneg_left (h₂.trans (qaV sh.xp
  (by norm_num:(0.37:ℝ)≤0.9))) (sq_nonneg (P.card:ℝ))
 have h8 (t:ℝ) (h:0.37≤ t):=mul_le_mul_of_nonneg_right (qaV sh.xp h)
  (sq_nonneg (P.card:ℝ))
 linarith only [h6,h7,h8 0.46 (by norm_num),h8 (0.5-0.01) (by norm_num)]
def depth (X:ℝ):=⌈exp (0.0001*X)⌉₊
lemma qji :
  ∀ᶠ X in atTop,depth X+1≤ expLen X∧(depth X:ℝ)≤ exp (0.0002*X):=by
 have h₁ : ∀ᶠ X:ℝ in atTop,exp (0.0001*X)+2≤ exp (0.004*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h₂ : ∀ᶠ X:ℝ in atTop,exp (0.0001*X)+1≤ exp (0.0002*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [h₁,h₂] with X ht hh
 have hd:(depth X:ℝ) < exp (0.0001*X)+1:=Nat.ceil_lt_add_one (exp_pos _).le
 exact ⟨Nat.le_floor (by push_cast;linarith),hd.le.trans hh⟩
set_option maxHeartbeats 1600000 in
lemma qtp (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),jG sh I →
    2*exp (exp 1*volume I - depth X)+(∑ p∈I,(chance p)^2)≤ dust 0.00007 X:=by
 have hr : ∀ᶠ X:ℝ in atTop,exp 1*exp (0.00002*X)+exp (0.00009*X) ≤
    exp (0.0001*X):=by with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have hs : ∀ᶠ X:ℝ in atTop,exp (0.00002*X)*dust 1 X≤ dust 0.00009 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have ht : ∀ᶠ X:ℝ in atTop,3*dust 0.00009 X≤ dust 0.00007 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qod b,hr,hs,ht] with X hv hx hy hz P F sh I hi
 have hh:=hv _ _ sh I hi
 have h₁:exp (exp 1*volume I - depth X)≤ dust 0.00009 X:=by
  apply exp_le_exp.mpr
  have hd:exp (0.0001*X)≤(depth X:ℝ):=Nat.le_ceil _
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos 1).le,hx,hd]
 have h₂:(∑ p∈I,(chance p)^2)≤ dust 0.00009 X:=by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hh (jQ ..).le).trans hy)
  rw [volume,Finset.sum_mul]
  exact sum_le_sum fun p hp=>by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hi.late p hp).qoM (vK _).le
 linarith only [h₁,h₂,hz]
structure qei (sh:Scene P F b X) (I J:Finset (Place F.K))
  (𝒜:Finset (Finset (Place F.K))):Prop where
 range:jG sh J
 base:I⊆J
 add : ∀ A∈𝒜,A⊆J
 single : ∀ A∈𝒜,A.card≤1
 separate : ∀ A∈𝒜,Disjoint A I
 cost : ∀ A∈𝒜, ∀ B⊆I,B.card≤ depth X →
    exp (price A+price B)≤ cutoff 0.5 X P.card
lemma qei.data (h:qei s₀ I J 𝒜) (hl:depth X+1≤ expLen X) :
  qoI s₀ J (extras 𝒜 (chunks (depth X+1) I)):=by
 refine ⟨h.range,?_,?_,?_⟩
 ·intro T ht
  obtain ⟨A,ha,B,hb,rfl⟩:=qjG.mp ht
  exact union_subset (h.add _ ha) ((qaY.mp hb).1.trans h.base)
 ·intro T ht
  obtain ⟨A,ha,B,hb,rfl⟩:=qjG.mp ht
  have hs:=h.single A ha
  have ht:=(qaY.mp hb).2
  exact (card_union_le ..).trans (by omega)
 intro T ht
 obtain ⟨A,ha,B,hb,rfl⟩:=qjG.mp ht
 obtain ⟨hs,ht⟩:=qaY.mp hb
 rw [price,sum_union ((h.separate A ha).mono_right hs)]
 exact h.cost A ha B hs (by omega)
def ve (F:qb) (I:Finset (Place F.K))
  (𝒜:Finset (Finset (Place F.K))) (U V:Finset ℂ) (a:ℝ):=
 ∑ s∈U ×ˢ V,weight F 𝒜 s*a^(markedAt F I s).card
set_option maxHeartbeats 1600000 in
lemma qng (b:ℝ) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I J:Finset (Place F.K)) (𝒜:Finset (Finset (Place F.K))),qei sh I J 𝒜 →
    ∀ U⊆P, ∀ V⊆P, ∀ a∈Set.Icc (0:ℝ) 1,
      |ve F I 𝒜 U V a -
       (U.card:ℝ)*V.card*mainTerm 𝒜*exp (-((1-a)*volume I))| ≤
       dust 0.35 X*(P.card:ℝ)^2+(U.card:ℝ)*V.card*mainTerm 𝒜*dust 0.00007 X:=by
 have hh : ∀ᶠ X in atTop,2*dust 0.36 X≤ dust 0.35 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qji,qsG b,qtp b,hh] with
  X hd hp hm he P F sh I J 𝒜 h U hu V hv a ha
 have ht:=hp P F sh J _ (h.data hd.1) U hu V hv
 have h₁:=(qts sh hu hv
  (fun A hA B hB=>(h.separate _ hA).mono_right (qaY.mp hB).1)).trans ht
 have hn:=mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card)
  (Nat.cast_nonneg V.card)) (qrG 𝒜)
 have h₂:=qbQ.qqV (fun p _=>qql p)
  (sub_nonneg.mpr ha.2) (sub_le_self _ ha.1) hn (fun _ _=>vb ..)
  (fun _ _ _ _=>qlS ..) h₁
 simp only [thinning] at h₂
 have h₃:=mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ))
 rw [mul_assoc] at h₃
 exact h₂.trans (add_le_add h₃ (mul_le_mul_of_nonneg_left (hm P F sh I (h.range.mono h.base)) hn))
def noExtra (K:Type) [Field K] [NumberField K]:Finset (Finset (Place K)):={∅}
lemma qpu (K:Type) [Field K] [NumberField K]:mainTerm (noExtra K)=1:=by
 simp [mainTerm,noExtra,poly]
lemma qpX (F:qb) (s:qf):weight F (noExtra F.K) s=1:=by
 simp [weight,noExtra,poly]
lemma qrH (I:Finset (Place L₀)) :
  mainTerm (I.image fun p => {p})=volume I:=by
 rw [mainTerm,poly,sum_image (by intro i _ j _; simp)]
 simp [volume]
lemma qtI (F:qb) (s:qf) (I:Finset (Place F.K)) :
  weight F (I.image fun p => {p}) s=((markedAt F I s).card:ℝ):=by
 rw [weight,poly,sum_image (by intro i _ j _; simp)]
 simp [markedAt,outcome,sum_boole]
def edge (b X:ℝ):=exp ((b-0.002)*X)
structure qan (sh:Scene P F b X) (I:Finset (Place F.K)):Prop where
 late : ∀ p∈I,Late sh p
 upper : ∀ p∈I,log (prime p)≤ edge b X
lemma qan.mono (h:qan s₀ I) (hs:J⊆I):qan s₀ J:=
 ⟨fun _ hp=>h.late _ (hs hp),fun _ hp=>h.upper _ (hs hp)⟩
lemma qan.range (h:qan s₀ I):jG s₀ I:=
 ⟨h.late,fun _ hp=>(h.upper _ hp).trans
  (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) s₀.xp))⟩
lemma qpG (sh:Scene P F b X) (hd : ∀ p∈I,Late sh p)
  (hz : ∀ p∈I,log (prime p)≤ Z):price I≤ I.card*Z:=by
 rw [price,←nsmul_eq_mul]
 exact sum_le_card_nsmul _ _ _ fun p hp=>by rw [qm,(hd p hp).degree]; exact hz _ hp
lemma Scene.qrw (sh:Scene P F b X) :
  exp (b*X)=log 2+log P.card:=by
 rw [←sh.qcX,L,log_mul (by norm_num) sh.np.ne']
lemma Scene.qoT (sh:Scene P F b X) (a:ℝ):0 < cutoff a X P.card:=
 mul_pos sh.np (jQ ..)
lemma Scene.qoS (sh:Scene P F b X) (a:ℝ) :
  log (cutoff a X P.card)=exp (b*X) - log 2 - exp ((a+0.008)*X):=by
 rw [cutoff,log_mul sh.np.ne' (jQ ..).ne',dust,log_exp,sh.qrw]
 ring
set_option maxHeartbeats 1600000 in
lemma qpY (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),qan sh I→ qei sh I I (noExtra F.K):=by
 have ht : ∀ᶠ X:ℝ in atTop,exp (0.0002*X)*edge b X+log 2 +
    exp ((0.5+0.008)*X)≤ exp (b*X):=by
  unfold edge; with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
  constructor <;> first | constructor <;> linarith | linarith
 filter_upwards [ht,qji] with X hh hd P F sh I hi
 have ha : ∀ A∈noExtra F.K,A = ∅:=fun _ h=>mem_singleton.mp h
 refine ⟨hi.range,Subset.rfl,fun _ h=>by rw [ha _ h]; exact empty_subset _,
  fun _ h=>by rw [ha _ h]; simp,fun _ h=>by rw [ha _ h]; simp,?_⟩
 intro A hA B hB h
 have he:=hi.mono hB
 have hy:=(qpG sh he.late he.upper).trans
  (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans hd.2) (exp_pos _).le)
 rw [ha _ hA,show price (∅:Finset (Place F.K))=0 from sum_empty,
  zero_add,←le_log_iff_exp_le (sh.qoT _),sh.qoS]
 linarith only [hy,hh]
structure Mild (sh:Scene P F b X):Prop where
 disc:delta F.K≤ exp (0.8*X)
 low:jq.qhw F (exp (0.8*X))≤ exp X
lemma qrP :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X),
    delta F.K≤ exp (0.8*X)→ Mild sh:=by
 have ht : ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    jq.qhw F (exp (0.8*X))≤ exp (1*X):=by
  apply jS (by norm_num)
  intro F hf
  unfold jq.qhw jq.qcu jq.height
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [ht] with X h P F b sh hd
 exact ⟨hd,by simpa only [one_mul] using h F sh.deg⟩
lemma Mild.interval (hd:Mild s₀) (h : ∀ p∈I,Late s₀ p)
  (ha:1≤ a) (he:a≤ d)
  (hv : ∀ p∈I,exp (a*X)≤ log (prime p)∧log (prime p)≤ exp (d*X)) :
  volume I≤(d-a)*X+13:=by
 have hx:=s₀.xp
 have hl:exp X≤ exp (a*X):=
  exp_le_exp.mpr (le_mul_of_one_le_left hx ha)
 have ht:exp (a*X)≤ exp (d*X):=exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hx)
 have hp : ∀ p∈I,exp (a*X)≤ log (qm p)∧log (qm p)≤ exp (d*X):=by
  intro p h'
  rw [qm,(h p h').degree]; exact hv _ h'
 have hm:=jq.mertens (F:=F) hd.disc
  ((one_le_exp_iff.mpr hx).trans hl) (hd.low.trans hl) ht hp
 rw [←exp_sub,log_exp,←sub_mul] at hm
 simpa only [volume,chance,one_div] using hm
lemma Mild.total (hd:Mild s₀) (h:jG s₀ I) :
  volume I≤(b-1)*X+13:=by
 refine hd.interval h.late le_rfl (by linarith [s₀.large]) (fun p hp => ?_)
 rw [one_mul]; exact ⟨(h.late _ hp).lower.le,h.upper _ hp⟩
def qQ (I:Finset (Place L₀)):=exp (-volume I)
lemma qcf (I:Finset (Place L₀)):0 < qQ I:=exp_pos _
lemma Late.mirror (h:Late s₀ p₀):Late s₀ (F.mirror.act p₀):=by
 refine ⟨fun he=>h.away ((qmA _).mp he),?_⟩
 have hh:=F.mirror.size p₀
 rw [qm,qm,Nat.cast_inj] at hh
 rw [hh,qcc,h.degree]
def tests (sh:Scene P F b X):=
 (belowLog F.K (edge b X)).filter fun p=>Late sh p∧F.mirror.act p≠p
lemma qdS :
  p₀∈tests s₀ ↔ log (prime p₀)≤ edge b X∧Late s₀ p₀∧F.mirror.act p₀≠p₀:=by
 rw [tests,mem_filter,vn]
lemma qdA (sh:Scene P F b X):qan sh (tests sh):=
 ⟨fun _ h=>(qdS.mp h).2.1,fun _ h=>(qdS.mp h).1⟩
structure qeg (F:qb) (I:Finset (Place F.K)):Prop where
 stable : ∀ p∈I,F.mirror.act p∈I
 moved : ∀ p∈I,F.mirror.act p≠p
lemma qtq (sh:Scene P F b X):qeg F (tests sh):=by
 refine ⟨?_,fun _ h=>(qdS.mp h).2.2⟩
 intro p hp
 obtain ⟨hl,hh,he⟩:=qdS.mp hp
 rw [qdS,qcc,F.mirror.inv]
 exact ⟨hl,hh.mirror,Ne.symm he⟩
structure Half (F:qb) (J I:Finset (Place F.K)):Prop where
 separate:Disjoint I (I.image F.mirror.act)
 full:J=I ∪ I.image F.mirror.act
lemma Half.sub (h:Half F J I):I⊆J:=h.full ▸ subset_union_left
lemma Half.other (h:Half F J I) (hp:p₀∈J) (hn:p₀ ∉ I):F.mirror.act p₀∈I:=by
 rw [h.full] at hp
 obtain ⟨p,hp,rfl⟩:=mem_image.mp ((mem_union.mp hp).resolve_left hn)
 rwa [F.mirror.inv]
lemma qtF (F:qb) (I:Finset (Place F.K)) :
  volume (I.image F.mirror.act)=volume I:=by
 rw [volume,sum_image F.mirror.inv.injective.injOn]
 exact sum_congr rfl fun _ _=>by rw [chance,F.mirror.size];rfl
lemma Half.balance (h:Half F J I):volume J=2*volume I:=by
 rw [h.full,volume,sum_union h.separate]
 change volume I+volume (I.image F.mirror.act)=_
 rw [qtF,two_mul]
lemma qff (h:Mild s₀) (ht:Half F (tests s₀) I) (hx:100≤ X) :
  exp (-(b/2)*X)≤ qQ I ∧
  exp (0.4*X)≤ qQ I * √(L P.card):=by
 have hl:=h.total (qdA s₀).range
 rw [ht.balance] at hl
 rw [s₀.qht,qQ,←exp_add,exp_le_exp,exp_le_exp]
 constructor <;> linarith
def passes (F:qb) (I:Finset (Place F.K)) (s:qf):=
 ∀ p∈I, ¬ agrees F s p
def va (F:qb) (I:Finset (Place F.K)) (D:Finset qf):=
 D.filter (passes F I)
lemma qpC:passes F I s ↔ markedAt F I s = ∅:=by
 rw [passes,markedAt,filter_eq_empty_iff]
lemma qsA (h:passes F I s) (hs:J⊆I):passes F J s:=
 fun _ hh=>h _ (hs hh)
lemma qbL:s∈va F I D ↔ s∈D∧passes F I s:=mem_filter
lemma qpB (F:qb) (I:Finset (Place F.K)) (s:qf) :
  (0:ℝ)^(markedAt F I s).card=if passes F I s then 1 else 0:=by
 by_cases h:passes F I s
 ·rw [if_pos h,qpC.mp h,card_empty,pow_zero]
 rw [if_neg h,zero_pow (fun he=>h (qpC.mpr (card_eq_zero.mp he)))]
lemma qsw (F:qb) (I:Finset (Place F.K)) (U V:Finset ℂ) :
  ve F I (noExtra F.K) U V 0=((va F I (U ×ˢ V)).card:ℝ):=by
 simp only [ve,qpX,one_mul,qpB,sum_boole,va]
lemma qtK (F:qb) (I J:Finset (Place F.K)) (U V:Finset ℂ) :
  ve F I (J.image fun p => {p}) U V 0 =
    ∑ s∈va F I (U ×ˢ V),((markedAt F J s).card:ℝ):=by
 simp only [ve,qtI,qpB,mul_ite,mul_one,mul_zero,va,sum_filter]
lemma qsx (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),qan sh I → ∀ U⊆P, ∀ V⊆P,
    |((va F I (U ×ˢ V)).card:ℝ) - (U.card:ℝ)*V.card*qQ I| ≤
      dust 0.35 X*(P.card:ℝ)^2+(U.card:ℝ)*V.card*dust 0.00007 X:=by
 filter_upwards [qng b,qpY hb] with X h hh P F sh I hi U hu V hv
 have ht:=h _ _ sh _ _ _ (hh _ _ sh I hi) U hu V hv 0 (by simp)
 rw [qsw,qpu,mul_one,sub_zero,one_mul] at ht
 exact ht
lemma qsy (F:qb) (I:Finset (Place F.K)) (hu:U⊆P) (hv:V⊆P) :
  jp.hits (va F I (P ×ˢ P)) (U ×ˢ V) =
    ((va F I (U ×ˢ V)).card:ℝ):=by
 have ht:=product_subset_product hu hv
 unfold jp.hits
 congr 2
 ext x
 simp only [mem_inter,qbL]
 exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨ht h.1,h.2⟩,h.1⟩⟩
lemma qpJ (ha:0 < a) (b:ℝ) (hc:0 < C) :
  ∀ᶠ X in atTop,dust a X≤ C*exp (-b*X):=by
 have hr : ∀ᶠ X:ℝ in atTop,(-log C)+b*X≤ exp (a*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
  all_goals exact ha
 filter_upwards [hr] with X h
 rw [←exp_log hc,←exp_add,dust,exp_le_exp]
 linarith
set_option maxHeartbeats 1600000 in
lemma qsv (b:ℝ) :
  ∀ᶠ X in atTop, ∀ ω:ℝ,exp (-(b/2)*X)≤ω →
    dust 0.35 X≤(ω*(qN.error X*qN.error X))^2 ∧
    dust 0.35 X≤ω/20∧dust 0.00007 X≤ω/20∧1≤ω*big 0.11 X:=by
 have hh : ∀ᶠ X:ℝ in atTop,b*X+4*exp (0.27*X)≤ exp (0.35*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [hh,qpJ (a:=0.00007) (C:=1/20) (by norm_num)
  (b/2) (by norm_num),eventually_ge_atTop 0] with X hx hs hX ω h
 have ht:dust 0.00007 X≤ω/20:=by linarith only [h,hs]
 refine ⟨?_,(qaV hX (by norm_num)).trans ht,ht,?_⟩
 ·have he:0≤ qN.error X:=(exp_pos _).le
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right h (mul_self_nonneg (qN.error X))) 2)
  unfold qN.error dust
  rw [sq,←exp_add,←exp_add,←exp_add,exp_le_exp]
  linarith
 have ha:dust 0.11 X≤ω:=(qaV hX (by norm_num)).trans
  (ht.trans (by linarith [exp_pos (-(b/2)*X)]))
 rw [vd] at ha
 exact (inv_le_iff_one_le_mul₀ (qE ..)).mp ha
def accepted (F:qb) (I:Finset (Place F.K)) (P:Finset ℂ):=
 va F I (P ×ˢ P)
set_option maxHeartbeats 1600000 in
lemma qsz (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),Mild sh→ Half F (tests sh) I →
     qN.coarse P (accepted F I P) (qQ I) 2 X ∧
     qN.fine P (accepted F I P) (qQ I) X ∧
     0.9*qQ I*(P.card:ℝ)^2≤(accepted F I P).card:=by
 filter_upwards [qsv b,qsx hb,eventually_ge_atTop 100]
  with X hh hs hx P F sh I hm ht
 have hp:=(qff hm ht hx).1
 obtain ⟨he,hd,hl,hg⟩:=hh _ hp
 have h:=hs P F sh I ((qdA sh).mono ht.sub)
 refine ⟨?_,qhz P _ hg (exp_pos _).le (qcf _).le,?_⟩
 ·intro U hu V hv
  rw [accepted,qsy _ _ hu hv]
  have hj:((va F I (U ×ˢ V)).card:ℝ)≤(U.card:ℝ)*V.card:=by
    rw [←Nat.cast_mul,←card_product]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  refine qtE (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (qcf _).le
    (mul_self_nonneg _) hj ?_
  have hc:=(le_abs_self _).trans (h U hu V hv)
  linarith only [hc,mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ)),
    mul_le_mul_of_nonneg_left hl (by positivity:0≤(U.card:ℝ)*V.card)]
 have hr:=(abs_sub_le_iff.mp (h P Subset.rfl P Subset.rfl)).2
 unfold accepted
 linarith only [hr,mul_le_mul_of_nonneg_right hd (sq_nonneg (P.card:ℝ)),
  mul_le_mul_of_nonneg_right hl (sq_nonneg (P.card:ℝ))]
lemma qsB (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),Mild sh→ Half F (tests sh) I →
    ∀ E⊆accepted F I P,((accepted F I P \ E).card:ℝ) ≤
      0.7*qQ I*(P.card:ℝ)^2→ qcl P (accepted F I P) E b X (qQ I):=by
 filter_upwards [qsz hb,eventually_ge_atTop 100] with X hh hx P F sh I hm ht E he hl
 obtain ⟨ha,hb',hc⟩:=hh P F sh I hm ht
 have hp:=qff hm ht hx
 refine ⟨le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) sh.xp)) hp.1,
  hp.2,filter_subset ..,he,ha,hb',?_⟩
 have hr:=congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card he)
 rw [Nat.cast_add] at hr
 linarith only [hr,hc,hl]
def alike (sh:Scene P F b X) (c:qj):=
 ∀ p,Outer sh p→ cutoff 0.07 X P.card < prime p →
  step F (vec c.1) p=step F (vec c.2) p
lemma Heavy.alike (h:Heavy s₀ c) (sc:vj s₀):alike s₀ c:=by
 intro p hp hx
 have he:=h.beyond sc hp hx
 rw [vE s₀ h.pair] at he
 exact (sub_eq_zero.mp he).symm
structure qai (sh:Scene P F b X) (D:Finset qf):Prop where
 safe : ∀ t∈D,Safe sh t
 common : ∀ c∈qx D lengthOf,alike sh c
lemma qai.mono (h:qai s₀ D) (hs:E⊆D):qai s₀ E:=
 ⟨fun _ ht=>h.safe _ (hs ht),fun _ hc=>h.common _ (qdL hs _ hc)⟩
lemma qai.off (h:qai s₀ D):D⊆P.offDiag:=fun _ ht=>(h.safe _ ht).off
lemma qai.all (h:qai s₀ D):qx D lengthOf⊆qc.all P:=
 qdL h.off _
lemma qsR (sh:Scene P F b X)
  (hm:(D.card:ℝ)^2≤ distinctDistances P*(exp (0.10*X)*(P.card:ℝ)^3)) :
  (D.card:ℝ)≤ exp ((-0.245*b)*X)*(P.card:ℝ)^2:=by
 have hp:1≤ P.card:=by linarith [sh.card]
 have hh:=(qsP hp 1).mp sh.few
 rw [one_mul,sh.qht,div_eq_mul_inv,←exp_neg] at hh
 apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide:2≠0)).mp
 refine le_trans hm ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_)
 rw [show (P.card:ℝ)*exp (-(b/2*X))*(exp (0.10*X)*(P.card:ℝ)^3) =
  exp (-(b/2*X))*exp (0.10*X)*(P.card:ℝ)^4 by ring,←exp_add,
  mul_pow,sq (exp _),←exp_add,←pow_mul]
 exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
  (by nlinarith only [mul_le_mul_of_nonneg_right sh.large.le sh.xp,sh.xp])) (by positivity)
set_option maxHeartbeats 1600000 in
lemma qsT :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (D:Finset qf),(∀ t∈D,Safe sh t) →
    ∃ E⊆D,qai sh E∧((D \ E).card:ℝ)≤ exp ((-0.245*b)*X)*(P.card:ℝ)^2:=by
 obtain ⟨C,hc,hC⟩:=qgs
 filter_upwards [qnt hC (zero_le_one.trans hc),qdZ] with X ht sc P F b sh D hd
 have hs:D⊆P.offDiag:=fun _ h=>(hd _ h).off
 obtain ⟨r,B,hb,h₁,h₂⟩:=jn.qsS D lengthOf (alike sh) (distanceSet P)
  (fun t h=>mem_image_of_mem _ (hs h))
 have hf:jn.failures D lengthOf (alike sh)⊆qc.all P:=
  (filter_subset ..).trans (qdL hs _)
 have h₃:=ht P _ hf (fun c hc=>by
  apply le_of_not_ge
  intro hm
  have hs:=(qz.mp (mem_filter.mp hc).1).1
  have hh:Heavy sh c:=⟨hf hc,hd _ hs,hm⟩
  exact (mem_filter.mp hc).2 (hh.alike (sc P F b sh)))
 have hx:=qsR sh (h₁.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)))
 refine ⟨D \ B,sdiff_subset,⟨fun _ h=>hd _ (mem_sdiff.mp h).1,?_⟩,?_⟩
 ·intro c h p hp hz
  obtain ⟨hl,hr,he⟩:=qz.mp h
  obtain ⟨hL,hL'⟩:=mem_sdiff.mp hl
  obtain ⟨hR,hR'⟩:=mem_sdiff.mp hr
  have ht:=(h₂ _ hL hL').2 p hp hz
  have hu:=(h₂ _ hR hR').2 p hp hz
  change step F (vec (r (lengthOf c.1))) p=_ at ht
  rw [he] at ht
  exact ht.symm.trans hu
 have he:D \ (D \ B)=B:=Finset.sdiff_sdiff_eq_self hb
 rw [he]; exact hx
lemma Scene.qth (sh:Scene P F b X) :
  (P.card:ℝ)≤2*dust b X*(P.card:ℝ)^2:=by
 rw [vd,←sh.total]
 have hp:=sh.np
 exact le_of_eq (by field_simp)
lemma qrM (hb:1000 < b) :
  ∀ᶠ X in atTop,2*dust b X+dust 0.007 X+exp ((-0.245*b)*X)≤ exp ((-0.24*b)*X):=by
 have hh : ∀ᶠ X:ℝ in atTop,4*exp ((-0.245*b)*X)≤ exp ((-0.24*b)*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
  linarith
 filter_upwards [hh,qcK (a:=0.007) (by norm_num) (0.245*b),eventually_ge_atTop 0]
  with X ht hs hx
 rw [neg_mul 0.245] at ht ⊢
 linarith only [ht,hs,qaV hx (show 0.007≤ b by linarith)]
set_option maxHeartbeats 1600000 in
lemma qqn (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X),
    ∃ D,qai sh D∧(((P ×ˢ P) \ D).card:ℝ)≤ exp ((-0.24*b)*X)*(P.card:ℝ)^2:=by
 filter_upwards [qrM hb,qsT,qne b] with X he h h' P F sh
 let A:=P.offDiag.filter (Safe sh)
 have hs:A⊆P.offDiag:=filter_subset ..
 have hd:=h' P F sh (P.offDiag \ A) sdiff_subset
  (fun _ h ht=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,ht⟩))
 obtain ⟨D,hu,hD,hw⟩:=h P F b sh A (fun _ h=>(mem_filter.mp h).2)
 refine ⟨D,hD,le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg _))⟩
 have hx:=congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (hD.off.trans qbd))
 have hy:=congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hu)
 have hz:=congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
 have hp:=Nat.mul_le_mul_left P.card (show 1≤ P.card by linarith [sh.card])
 rw [Nat.mul_one] at hp
 rw [Nat.cast_add,card_product,Nat.cast_mul] at hx
 rw [Nat.cast_add] at hy
 rw [Nat.cast_add,offDiag_card,Nat.cast_sub hp,Nat.cast_mul] at hz
 linarith only [hx,hy,hz,hd,hw,sh.qth]
set_option maxHeartbeats 1600000 in
lemma qeg.qnZ (h:qeg F I) (hp:p₀∈I) :
  ∃ J:Finset (Place F.K),qeg F J∧p₀ ∉ J∧F.mirror.act p₀ ∉ J ∧
     I=insert p₀ (insert (F.mirror.act p₀) J)∧J.card < I.card:=by
 let J:=I \ {p₀,F.mirror.act p₀}
 have hx : ∀ p∈J,p∈I∧p≠p₀∧p≠F.mirror.act p₀:=by
  intro p hp
  obtain ⟨ht,hn⟩:=mem_sdiff.mp hp
  exact ⟨ht,fun he=>hn (mem_insert.mpr (.inl he)),
    fun he=>hn (mem_insert.mpr (.inr (mem_singleton.mpr he)))⟩
 have hk:p₀ ∉ J:=fun h=>(hx _ h).2.1 rfl
 have hl:F.mirror.act p₀ ∉ J:=fun h=>(hx _ h).2.2 rfl
 refine ⟨J,⟨?_,fun _ ht=>h.moved _ (hx _ ht).1⟩,hk,hl,?_,?_⟩
 ·intro p ht
  obtain ⟨ht,h₁,h₂⟩:=hx _ ht
  refine mem_sdiff.mpr ⟨h.stable _ ht,fun he => ?_⟩
  rcases mem_insert.mp he with he|he
  ·exact h₂ ((F.mirror.inv p).symm.trans (congrArg _ he))
  exact h₁ (F.mirror.inv.injective (mem_singleton.mp he))
 ·have hs : {p₀,F.mirror.act p₀} ⊆ I:=
    insert_subset hp (singleton_subset_iff.mpr (h.stable _ hp))
  exact (union_sdiff_of_subset hs).symm.trans (by rw [insert_union,singleton_union])
 exact card_lt_card ⟨sdiff_subset,fun he=>hk (he hp)⟩
lemma Half.extend (h:Half F J I)
  (hn:p₀ ∉ J) (hq:F.mirror.act p₀ ∉ J) (hne:F.mirror.act p₀≠p₀) :
  Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert p₀ I):=by
 constructor
 ·have hs:I.image F.mirror.act⊆J:=h.full ▸ subset_union_right
  rw [image_insert,disjoint_insert_left,disjoint_insert_right]
  exact ⟨fun hp=>(mem_insert.mp hp).elim hne.symm (fun hh=>hn (hs hh)),
    fun hp=>hq (h.sub hp),h.separate⟩
 rw [image_insert,h.full]
 ext p
 simp only [mem_insert,mem_union]
 tauto
lemma Half.extend' (h:Half F J I)
  (hn:p₀ ∉ J) (hq:F.mirror.act p₀ ∉ J) (hne:F.mirror.act p₀≠p₀) :
  Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert (F.mirror.act p₀) I):=by
 have hh:=h.extend hq (by rwa [F.mirror.inv]) (by rw [F.mirror.inv];exact hne.symm)
 rwa [F.mirror.inv,insert_comm] at hh
def missing (F:qb) (p:Place F.K) (D:Finset qf):=
 D.filter fun s => ¬ agrees F s p
lemma qoO (F:qb) (I:Finset (Place F.K)) (p:Place F.K)
  (D:Finset qf) :
  va F (insert p I) D=va F I (missing F p D):=by
 apply Finset.ext
 intro s
 simp only [qbL,passes,forall_mem_insert,missing,mem_filter]
 tauto
def vP (F:qb) (I:Finset (Place F.K)) (s:qf):=
 (1/2:ℝ)^(markedAt F I s).card
lemma qph (h:p₀ ∉ I) :
  vP F (insert p₀ I) s =
    if agrees F s p₀ then vP F I s/2 else vP F I s:=by
 unfold vP markedAt
 rw [filter_insert]
 have hn:p₀ ∉ I.filter (agrees F s):=fun hp=>h (mem_filter.mp hp).1
 split
 ·rw [card_insert_of_notMem hn,pow_succ]; ring
 rfl
lemma qqd (hp:p₀ ∉ I) (hq:q₀ ∉ I) (hne:q₀≠p₀) (D:Finset qf) :
  (∑ s∈missing F p₀ D,vP F I s)+(∑ s∈missing F q₀ D,vP F I s) ≤
    2 * ∑ s∈D,vP F (insert p₀ (insert q₀ I)) s:=by
 have hn:p₀ ∉ insert q₀ I:=by simp [hp,hne.symm]
 rw [missing,missing,sum_filter,sum_filter,←sum_add_distrib,Finset.mul_sum]
 refine sum_le_sum fun s _ => ?_
 rw [qph hn,qph hq]
 have ht:0≤ vP F I s:=by unfold vP; positivity
 split_ifs <;> linarith
lemma qqo (h:qeg F I) (D:Finset qf) :
  ∃ J,Half F I J∧((va F J D).card:ℝ) ≤ ∑ s∈D,vP F I s:=by
 induction I using Finset.strongInductionOn generalizing D with
 | _ I ih =>
  rcases I.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  ·exact ⟨∅,⟨by simp,by simp⟩,by simp [va,vP,markedAt]; exact card_filter_le ..⟩
  obtain ⟨K,hk,hn,hq,he,hl⟩:=h.qnZ hp
  have ht:K ⊂ I:=ssubset_iff_of_subset (by rw [he]; intro x hx; simp [hx]) |>.mpr
    ⟨p,hp,hn⟩
  have hm:=qqd hn hq (h.moved _ hp) D
  rw [←he] at hm
  obtain ⟨J,hj,hj'⟩:=ih K ht hk (missing F p D)
  obtain ⟨J',ha,ha'⟩:=ih K ht hk (missing F (F.mirror.act p) D)
  rcases le_total ((va F J (missing F p D)).card:ℝ)
      (va F J' (missing F (F.mirror.act p) D)).card with hy|hy
  · refine ⟨insert p J,he.symm ▸ hj.extend hn hq (h.moved _ hp),?_⟩
    rw [qoO]; linarith only [hm,hj',ha',hy]
  refine ⟨insert (F.mirror.act p) J',he.symm ▸ ha.extend' hn hq (h.moved _ hp),?_⟩
  rw [qoO]; linarith only [hm,hj',ha',hy]
lemma qrj (F:qb) (I:Finset (Place F.K)) (hd:D⊆P ×ˢ P) (x:ℝ) :
  ∑ s∈D,vP F I s≤ D.card*exp (-x)^2 +
    exp x*ve F I (noExtra F.K) P P 0.36:=by
 simp only [ve,qpX,one_mul]
 have hm:=sum_le_sum (s:=D) (fun s _=>qrb (markedAt F I s).card x)
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,←Finset.mul_sum] at hm
 refine hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
 exact sum_le_sum_of_subset_of_nonneg hd (fun _ _ _=>by positivity)
lemma qrU (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),qan sh I →
    ve F I (noExtra F.K) P P 0.36 ≤
      (exp (-(0.64*volume I))+2*exp (-(b*X)))*(P.card:ℝ)^2:=by
 filter_upwards [qng b,qpY hb,qcK (a:=0.00007) (by norm_num) b]
  with X he hw hx P F sh I hi
 have ht:=he _ _ sh _ _ _ (hw _ _ sh _ hi) P Subset.rfl P Subset.rfl 0.36 (by
  constructor <;> norm_num)
 rw [qpu,mul_one,show (1:ℝ)-0.36=0.64 by norm_num] at ht
 rw [neg_mul] at hx
 have hh:=(qaV sh.xp (by norm_num:(0.00007:ℝ)≤0.35)).trans hx
 linarith only [(le_abs_self _).trans ht,
  mul_le_mul_of_nonneg_right hh (sq_nonneg (P.card:ℝ)),
  mul_le_mul_of_nonneg_right hx (sq_nonneg (P.card:ℝ))]
set_option maxHeartbeats 1600000 in
lemma qrK (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X),
    Mild sh → ∀ D⊆P ×ˢ P,(D.card:ℝ)≤ exp ((-0.24*b)*X)*(P.card:ℝ)^2 →
    ∑ s∈D,vP F (tests sh) s ≤
      0.1*exp (-(volume (tests sh)/2))*(P.card:ℝ)^2:=by
 filter_upwards [qrU hb,qpM (a:=0.005*b) (C:=0.025)
  (by linarith) (by norm_num),eventually_ge_atTop 13] with X ht he hx P F sh hm D hd hh
 have hy:=hm.total (qdA sh).range
 have h₁:=qrL (b*X) (volume (tests sh))
  (mul_nonneg (by linarith) sh.xp) (by linarith)
 have h₂:4*exp (-0.005*(b*X))≤0.1:=by
  rw [←mul_assoc (-0.005),neg_mul 0.005 b]
  linarith
 have h₃:=(mul_le_mul_of_nonneg_right h₁ (sq_nonneg (P.card:ℝ))).trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (sq_nonneg _))
 refine (qrj F (tests sh) hd ((0.14*volume (tests sh) - 0.005*(b*X)))).trans ?_
 rw [mul_assoc (-0.24)] at hh
 have hk:=ht P F sh _ (qdA sh)
 linarith only [h₃,mul_le_mul_of_nonneg_right hh (sq_nonneg (exp (-((0.14*volume (tests sh) - 0.005*(b*X)))))),
  mul_le_mul_of_nonneg_left hk (exp_pos ((0.14*volume (tests sh) - 0.005*(b*X)))).le]
lemma qqq (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X),
    Mild sh → ∃ (I:Finset (Place F.K)) (D:Finset qf),
      Half F (tests sh) I∧qai sh D ∧
      ((accepted F I P \ D).card:ℝ)≤0.1*qQ I*(P.card:ℝ)^2:=by
 filter_upwards [qrK hb,qqn hb] with X ht he P F sh hm
 obtain ⟨D,hd,hh⟩:=he P F sh
 have hx:=ht P F sh hm _ sdiff_subset hh
 obtain ⟨I,hi,hj⟩:=qqo (qtq sh) ((P ×ˢ P) \ D)
 have hp:accepted F I P \ D=va F I ((P ×ˢ P) \ D):=by
  apply Finset.ext
  intro s
  constructor
  · intro h
    obtain ⟨ha,hh⟩:=Finset.mem_sdiff.mp h
    obtain ⟨hu,hv⟩:=qbL.mp ha
    exact qbL.mpr ⟨Finset.mem_sdiff.mpr ⟨hu,hh⟩,hv⟩
  intro h
  obtain ⟨ha,hh⟩:=qbL.mp h
  obtain ⟨hu,hv⟩:=Finset.mem_sdiff.mp ha
  exact Finset.mem_sdiff.mpr ⟨qbL.mpr ⟨hu,hh⟩,hv⟩
 refine ⟨I,D,hi,hd,?_⟩
 rw [hp]
 rw [hi.balance,mul_div_cancel_left₀ _ (by norm_num:(2:ℝ)≠0)] at hx
 exact hj.trans hx
lemma qrC (I:Finset (Place F.K)) (h : ∀ p∈I,log (prime p)≤ Z) :
  ∑ p∈I,log (prime p)≤(F.degree:ℝ)*(log 4*exp Z):=by
 let S:=(⌊exp Z⌋₊).primesLE
 have ht : ∀ p∈I,prime p∈S:=fun p hp=>Nat.mem_primesLE.mpr
  ⟨Nat.le_floor ((log_le_iff_le_exp (qs.qR _)).mp (h _ hp)),natPrime _⟩
 have hb:=mul_le_mul_of_nonneg_left
  (Chebyshev.theta_le_log4_mul_x (exp_pos Z).le) (Nat.cast_nonneg (α:=ℝ) F.degree)
 rw [Chebyshev.theta_eq_sum_primesLE,Finset.mul_sum] at hb
 refine le_trans ?_ hb
 rw [←sum_fiberwise_of_maps_to' ht (fun p:ℕ=>log (p:ℝ))]
 refine sum_le_sum fun n hn => ?_
 rw [sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (jx.qaf I n)
  (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hn).2.one_lt.le))
lemma qsg (I:Finset (Place F.K)) (hy:0≤ Y)
  (h : ∀ p∈I,Y≤ log (prime p)∧Z-1≤ log (prime p)∧log (prime p)≤ Z) :
  ∑ p∈I,Y*chance p≤(F.degree:ℝ)*log 4*exp 1:=by
 have ht:=qrC I (fun _ hp=>(h _ hp).2.2)
 apply le_of_mul_le_mul_right _ (exp_pos (Z-1))
 rw [Finset.sum_mul,mul_assoc ((F.degree:ℝ)*log 4),←exp_add,add_sub_cancel,
  mul_assoc]
 refine le_trans (sum_le_sum ?_) ht
 intro p hp
 have hx:=(exp_le_exp.mpr (h p hp).2.1).trans_eq (exp_log (qs.qR _))
 rw [mul_assoc,chance]
 refine le_trans (mul_le_of_le_one_right hy ?_) (h _ hp).1
 exact inv_mul_le_one_of_le₀ (hx.trans (qs.qaK p)) (jb _).le
lemma qrV (I:Finset (Place F.K)) (hy:0≤ Y) (ht:0≤ T)
  (h : ∀ p∈I,Y≤ log (prime p)∧Z-T≤ log (prime p)∧log (prime p)≤ Z) :
  Y*volume I≤(T+1)*((F.degree:ℝ)*log 4*exp 1):=by
 let idx:=fun p:Place F.K => ⌊Z - log (prime p)⌋₊
 have hh:I.image idx⊆range (⌊T⌋₊+1):=by
  intro j hj
  obtain ⟨p,hp,rfl⟩:=mem_image.mp hj
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(h p hp).2.1])))
 have ha:((I.image idx).card:ℝ)≤ T+1:=by
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le ht) le_rfl
 rw [volume,Finset.mul_sum]
 refine qpQ ha (by positivity) ?_
 intro j _ J hj he
 refine qsg J (Z:=Z-j) hy ?_
 intro p hp
 obtain ⟨h₁,h₂,h₃⟩:=h _ (hj hp)
 rw [←he _ hp]
 unfold idx
 exact ⟨h₁,by linarith [Nat.lt_floor_add_one (Z - log (prime p))],
  by linarith [Nat.floor_le (sub_nonneg.mpr h₃)]⟩
def frontier (b a X:ℝ):=exp (b*X) - exp (a*X)
def highEnd (sh:Scene P F b X) (p:Place F.K):=
 Late sh p∧edge b X < log (prime p)∧(prime p:ℝ)≤ cutoff 0.07 X P.card
def fringe (sh:Scene P F b X):=
 (belowLog F.K (exp (b*X))).filter (highEnd sh)
lemma qcb :
  p₀∈fringe s₀ ↔ highEnd s₀ p₀:=by
 rw [fringe,mem_filter,vn,and_iff_right_iff_imp]
 exact fun h=>(log_le_log (qs.qR _) (h.2.2.trans (qcG ..))).trans s₀.qps
lemma qgZ (sh:Scene P F b X):jG sh (fringe sh):=
 ⟨fun _ hp=>(qcb.mp hp).1,fun _ hp=>vn.mp (mem_filter.mp hp).1⟩
set_option maxHeartbeats 1600000 in
lemma qpz (ha:0≤ a) (hl:a < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (J:Finset (Place F.K)),J⊆fringe sh →
    (∀ p∈J,frontier b a X≤ log (prime p)) →
      volume J≤ exp ((a-b+0.00005)*X):=by
 have ht : ∀ᶠ X:ℝ in atTop,2*exp (a*X)≤ exp (b*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
  all_goals exact hl
 have hh : ∀ᶠ X:ℝ in atTop,
    4*log 4*exp 1*exp (0.00001*X)≤ exp (0.00005*X):=by with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [ht,hh] with X ht hh P F sh J hj h
 have hx:=sh.xp
 have hy:exp (b*X)/2≤ frontier b a X:=by unfold frontier; linarith
 have hk:=qrV J (by positivity:0≤ exp (b*X)/2) (exp_pos (a*X)).le
  (Z:=exp (b*X)) (fun _ hp=>⟨hy.trans (h _ hp),h _ hp,(qgZ sh).upper _ (hj hp)⟩)
 apply le_of_mul_le_mul_left _ (by positivity:0 < exp (b*X)/2)
 have hl:exp (b*X)/2*exp ((a-b+0.00005)*X)=exp (a*X)*exp (0.00005*X)/2:=by
  rw [div_mul_eq_mul_div,←exp_add,←exp_add];ring_nf
 rw [hl]
 refine hk.trans ?_
 have hu:exp (a*X)+1≤2*exp (a*X):=by linarith [one_le_exp_iff.mpr (mul_nonneg ha hx)]
 have hd:=mul_le_mul hu (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right sh.deg (by positivity:0≤ log 4)) (exp_pos 1).le)
  (by positivity) (by positivity)
 exact hd.trans (by linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (a*X)).le])
def tally (F:qb) (J:Finset (Place F.K)) (D:Finset qf):=
 ∑ s∈D,((markedAt F J s).card:ℝ)
lemma qpS (h:D⊆E):tally F I D≤ tally F I E:=
 sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.cast_nonneg _)
lemma qpT (F:qb) (I:Finset (Place F.K)) (D:Finset qf)
  (p:Place F.K→ Prop) :
  tally F I D=tally F (I.filter p) D+tally F (I.filter (fun l => ¬p l)) D:=by
 unfold tally markedAt
 rw [←sum_add_distrib]
 refine sum_congr rfl fun s _ => ?_
 rw [filter_comm,filter_comm (fun l => ¬p l),←Nat.cast_add,card_filter_add_card_filter_not]
lemma jG.union (h:jG s₀ I) (g:jG s₀ J):jG s₀ (I ∪ J):=by
 refine ⟨?_,?_⟩
 ·intro p hp; exact (mem_union.mp hp).elim (h.late _) (g.late _)
 intro p hp; exact (mem_union.mp hp).elim (h.upper _) (g.upper _)
set_option maxHeartbeats 1600000 in
lemma qrS (hd:1≤ d) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (b:ℝ) (sh:Scene P F b X)
    (I J:Finset (Place F.K)),qan sh I→ J⊆fringe sh →
    (∀ p∈I,log (prime p)≤ exp (d*X)) →
    (∀ p∈J,log (prime p)≤ frontier b (d+0.0003) X) →
    qei sh I (I ∪ J) (J.image fun p => {p}):=by
 have ht : ∀ᶠ X:ℝ in atTop,exp (0.0002*X)*exp (d*X)+log 2 +
    exp ((0.5+0.008)*X)≤ exp ((d+0.0003)*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
  all_goals repeat' first | constructor | linarith
 filter_upwards [qji,ht] with X hx he P F b sh I J hi hj hu hv
 have hm : ∀ A∈J.image (fun p=>({p}:Finset (Place F.K))), ∃ p∈J, {p} = A:=fun _ h=>mem_image.mp h
 refine ⟨hi.range.union ((qgZ sh).mono hj),subset_union_left,?_,?_,?_,?_⟩
 ·intro A h
  obtain ⟨p,hp,rfl⟩:=hm _ h
  exact singleton_subset_iff.mpr (mem_union_right _ hp)
 ·intro A h
  obtain ⟨p,_,rfl⟩:=hm _ h
  exact (card_singleton _).le
 ·intro A h
  obtain ⟨p,hp,rfl⟩:=hm _ h
  exact disjoint_singleton_left.mpr fun hh =>
    (qcb.mp (hj hp)).2.1.not_ge (hi.upper _ hh)
 intro A h B hb hn
 obtain ⟨p,hp,rfl⟩:=hm _ h
 have hs:=(qpG sh (hi.mono hb).late (fun _ ht=>hu _ (hb ht))).trans
  (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans hx.2) (exp_pos _).le)
 have hl:=hv _ hp
 unfold frontier at hl
 rw [qdY (qcb.mp (hj hp)).1.degree,←le_log_iff_exp_le (sh.qoT _),
  sh.qoS]
 linarith only [hl,he,hs]
lemma qrR (b:ℝ) :
  ∀ᶠ X in atTop,dust 0.35 X+exp (0.00002*X)*dust 0.00007 X≤ exp (-(b/2)*X):=by
 have he : ∀ᶠ X in atTop,exp (0.00002*X)*dust 0.00007 X≤ dust 0.00006 X:=by ((first|apply High.le|apply High.qqJ|apply High.division|apply High.times);with_reducible ((repeat' first|(apply high_use;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply rate_use;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [he,eventually_ge_atTop 0,
  qpJ (a:=0.00006) (C:=1/2) (by norm_num) (b/2) (by norm_num)]
  with X h hx hh
 linarith only [h,hh,qaV hx (show 0.00006≤(0.35:ℝ) by norm_num)]
lemma qpx (b:ℝ) (hd:1≤ d) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I J:Finset (Place F.K)),qan sh I→ J⊆fringe sh →
    (∀ p∈I,log (prime p)≤ exp (d*X)) →
    (∀ p∈J,log (prime p)≤ frontier b (d+0.0003) X) →
    tally F J (accepted F I P) ≤
      (volume J*qQ I+exp (-(b/2)*X))*(P.card:ℝ)^2:=by
 filter_upwards [qrR b,qod b,qrS hd,qng b]
  with X he hv hs hm P F sh I J hi hj hu hw
 have ha:=hm P F sh _ _ _ (hs P F b sh I J hi hj hu hw)
  P Subset.rfl P Subset.rfl 0 (by simp)
 rw [qtK,qrH,sub_zero,one_mul] at ha
 have hc:=hv P F sh J ((qgZ sh).mono hj)
 have hl:=add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (jQ 0.00007 X).le)
  |>.trans he
 unfold tally accepted qQ
 linarith only [(le_abs_self _).trans ha,mul_le_mul_of_nonneg_right hl (sq_nonneg (P.card:ℝ))]
set_option maxHeartbeats 1600000 in
lemma qpc (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I J:Finset (Place F.K)),Mild sh→ Half F (tests sh) I→ J⊆fringe sh →
    (∀ p∈J,frontier b (0.4*b) X≤ log (prime p)) →
    tally F J (accepted F I P)≤2*qQ I*(P.card:ℝ)^2:=by
 filter_upwards [qpz (a:=0.4*b) (by linarith) (by linarith:0.4*b < b),
  qbG (a:=0.07) le_rfl (by norm_num),eventually_ge_atTop 100,
  qcK (a:=0.07-0.01) (by norm_num) (b/2)]
  with X ht hs hx hd P F sh I J hm hi hj he
 have hh:=(qff hm hi hx).1
 have hv:volume J≤ qQ I:=(ht P F sh J hj he).trans
  ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) sh.xp)).trans hh)
 have hf : ∀ p∈J,highEnd sh p:=fun _ h=>qcb.mp (hj h)
 have hg:=qlG (hs P F b sh)
  (fun _ h=>(hf _ h).1.ready (by norm_num)) (fun _ h=>(hf _ h).2.2)
 have hl : ∑ p∈J,(prime p:ℝ)⁻¹=volume J:=
  sum_congr rfl (fun p hp=>(hf p hp).1.qoL.symm)
 rw [hl] at hg
 have ho:accepted F I P⊆P ×ˢ P:=filter_subset ..
 refine (qnS ho F J).trans (hg.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
 linarith only [hv,hd,hh]
set_option maxHeartbeats 1600000 in
lemma qtw (h:Mild s₀) (hi:Half F (tests s₀) I)
  (hd:1≤ d) (hu:d≤ b) :
  qQ (I.filter (fun p=>log (prime p)≤ exp (d*X))) ≤
    qQ I*exp (((b-d)*X+13)/2):=by
 let K:=I.filter (fun p=>exp (d*X) < log (prime p))
 have ht:=(qdA s₀).range
 have hc:K ∪ K.image F.mirror.act⊆tests s₀:=by
  rw [hi.full]
  exact union_subset_union (filter_subset ..) (image_mono _ (filter_subset ..))
 have hw:=ht.mono hc
 have he : ∀ p∈K ∪ K.image F.mirror.act,exp (d*X)≤ log (prime p) ∧
    log (prime p)≤ exp (b*X):=by
  intro p hp
  refine ⟨?_,hw.upper _ hp⟩
  rcases mem_union.mp hp with hk|hk
  ·exact (mem_filter.mp hk).2.le
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hk
  rw [qcc]; exact (mem_filter.mp hq).2.le
 have hl:=h.interval hw.late hd hu he
 have hK:Half F (K ∪ K.image F.mirror.act) K:=
  ⟨hi.separate.mono (filter_subset ..) (image_mono _ (filter_subset ..)),rfl⟩
 rw [hK.balance] at hl
 have hg:volume (I.filter (fun p=>log (prime p)≤ exp (d*X)))+volume K=volume I:=by
  simpa only [volume,K,not_le] using sum_filter_add_sum_filter_not I
    (fun p=>log (prime p)≤ exp (d*X)) chance
 rw [qQ,qQ,←exp_add,exp_le_exp]
 linarith only [hl,hg]
lemma qtb (ha:a≤ b-0.001) (hx:50000≤ X)
  (hm:volume J≤ exp ((a-b+0.00005)*X))
  (hh:qQ S₀≤ qQ I*exp (((b-(a-0.0006))*X+13)/2)) :
  volume J*qQ S₀≤ qQ I:=by
 refine (mul_le_mul hm hh (qcf _).le (exp_pos _).le).trans ?_
 rw [mul_left_comm,←exp_add]
 apply mul_le_of_le_one_right (qcf _).le
 exact exp_le_one_iff.mpr (by linarith only [hx,mul_le_mul_of_nonneg_right ha (by linarith:0≤ X)])
set_option maxHeartbeats 1600000 in
lemma qqf (ha:a≤ b-0.001) (hd:1≤ a-0.0006) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I J:Finset (Place F.K)),Mild sh→ Half F (tests sh) I→ J⊆fringe sh →
    (∀ p∈J,frontier b a X≤ log (prime p)) →
    (∀ p∈J,log (prime p)≤ frontier b (a-0.0003) X) →
    tally F J (accepted F I P)≤2*qQ I*(P.card:ℝ)^2:=by
 filter_upwards [qpz (a:=a) (b:=b) (by linarith) (by linarith),qpx b hd,
  eventually_ge_atTop 50000] with X he hm hx P F sh I J h hi hj ht hu
 let K:=I.filter fun p=>log (prime p)≤ exp ((a-0.0006)*X)
 have hk:K⊆I:=filter_subset ..
 have hw:=(qdA sh).mono (hk.trans hi.sub)
 have hl:=hm P F sh K J hw hj (fun _ hp=>(mem_filter.mp hp).2)
  (by rw [show a-0.0006+0.0003=a-0.0003 by ring]; exact hu)
 have hs:accepted F I P⊆accepted F K P:=by
  intro s hs
  obtain ⟨hs,hv⟩:=qbL.mp hs
  exact qbL.mpr ⟨hs,qsA hv hk⟩
 have hh:=qtw h hi hd (by linarith)
 have hy:volume J*qQ K≤ qQ I:=
  qtb ha hx (he P F sh J hj ht) hh
 refine (qpS hs).trans (hl.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
 linarith only [hy,(qff h hi (by linarith)).1]
def qdJ (a b C:ℝ):=
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I J:Finset (Place F.K)),Mild sh→ Half F (tests sh) I→ J⊆fringe sh →
    (∀ p∈J,frontier b a X≤ log (prime p)) →
    tally F J (accepted F I P)≤ C*qQ I*(P.card:ℝ)^2
lemma qjS (hx:0≤ X) (hd:d≤ a):frontier b a X≤ frontier b d X:=
 sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hx)) _
set_option maxHeartbeats 1600000 in
lemma qrW (hb:1000 < b) (ha:a≤ b-0.001) (hn:a≤ n*0.0003) :
  ∃ C,qdJ a b C:=by
 induction n generalizing a with
 | zero =>
  refine ⟨2,?_⟩
  unfold qdJ
  filter_upwards [qpc hb] with X h P F sh I J hm ht hj he
  rw [Nat.cast_zero] at hn
  exact h P F sh I J hm ht hj (fun _ hp =>
    (qjS sh.xp (by linarith:a≤0.4*b)).trans (he _ hp))
 | succ n ih =>
  by_cases hs:a≤0.4*b
  · refine ⟨2,?_⟩
    unfold qdJ
    filter_upwards [qpc hb] with X h P F sh I J hm ht hj he
    exact h P F sh I J hm ht hj (fun _ hp=>(qjS sh.xp hs).trans (he _ hp))
  rw [Nat.cast_succ] at hn
  obtain ⟨C,hc⟩:=ih (a:=a-0.0003) (by linarith) (by linarith)
  refine ⟨2+C,?_⟩
  unfold qdJ at *
  filter_upwards [hc,qqf ha (by linarith)] with X h h' P F sh I J hm ht hj he
  let r:=fun p:Place F.K=>log (prime p)≤ frontier b (a-0.0003) X
  have hu:=h P F sh I (J.filter (fun p => ¬ r p)) hm ht ((filter_subset ..).trans hj)
    (fun _ hp=>le_of_not_ge (mem_filter.mp hp).2)
  have hv:=h' P F sh I (J.filter r) hm ht ((filter_subset ..).trans hj)
    (fun _ hp=>he _ (mem_filter.mp hp).1) (fun _ hp=>(mem_filter.mp hp).2)
  rw [qpT F J _ r,add_mul,add_mul]
  exact add_le_add hv hu
lemma qqs (hb:1000 < b) : ∃ C,qdJ (b-0.001) b C:=by
 obtain ⟨n,hn⟩:=exists_nat_ge ((b-0.001)/0.0003)
 exact qrW hb le_rfl ((div_le_iff₀ (by norm_num:(0:ℝ) < 0.0003)).mp hn)
lemma qqY (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I J:Finset (Place F.K)),Mild sh→ Half F (tests sh) I→ J⊆fringe sh →
    (∀ p∈J,log (prime p)≤ frontier b (b-0.001) X) →
    tally F J (accepted F I P)≤(0.002*X+14)*qQ I*(P.card:ℝ)^2:=by
 filter_upwards [qpx b (d:=b-0.002) (by linarith),eventually_ge_atTop 100]
  with X h hx P F sh I J hm ht hj hh
 have hi:=(qdA sh).mono ht.sub
 have hk:=(qgZ sh).mono hj
 have hv:=hm.interval (I:=J) hk.late (a:=b-0.002) (d:=b) (by linarith)
  (by linarith) (fun _ hp=>⟨(qcb.mp (hj hp)).2.1.le,hk.upper _ hp⟩)
 rw [show b-(b-0.002)=0.002 by ring] at hv
 have hf:frontier b (b-0.001) X≤ frontier b (b-0.002+0.0003) X:=
  qjS sh.xp (by linarith)
 refine (h P F sh I J hi hj hi.upper (fun _ hp=>(hh _ hp).trans hf)).trans ?_
 refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
 linarith only [(qff hm ht hx).1,mul_le_mul_of_nonneg_right hv (qcf I).le]
lemma qrf (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),Mild sh→ Half F (tests sh) I →
    tally F (fringe sh) (accepted F I P)≤0.005*X*qQ I*(P.card:ℝ)^2:=by
 obtain ⟨C,hc⟩:=qqs hb
 unfold qdJ at hc
 filter_upwards [hc,qqY hb,eventually_ge_atTop ((14+C)/0.003)]
  with X hh ht hx P F sh I hm hi
 let r:=fun p:Place F.K=>log (prime p)≤ frontier b (b-0.001) X
 have hu:=hh P F sh I ((fringe sh).filter (fun p => ¬ r p)) hm hi (filter_subset ..)
  (fun _ hp=>le_of_not_ge (mem_filter.mp hp).2)
 have hv:=ht P F sh I ((fringe sh).filter r) hm hi (filter_subset ..)
  (fun _ hp=>(mem_filter.mp hp).2)
 rw [qpT F (fringe sh) _ r]
 refine (add_le_add hv hu).trans ?_
 rw [←add_mul,←add_mul]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ (by norm_num:(0:ℝ) < 0.003)).mp hx]) (qcf _).le) (sq_nonneg _)
def qeb (sh:Scene P F b X) (s:qf):=
 ((markedAt F (fringe sh) s).card:ℝ)≤0.02*X
lemma qrd (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X)
    (I:Finset (Place F.K)),Mild sh→ Half F (tests sh) I →
    ∀ D⊆accepted F I P,(∀ s∈D, ¬ qeb sh s) →
      (D.card:ℝ)≤0.25*qQ I*(P.card:ℝ)^2:=by
 filter_upwards [qrf hb] with X ht P F sh I hm hi D hd he
 have hh:=(qpS hd).trans (ht P F sh I hm hi)
 apply le_of_mul_le_mul_right _ (mul_pos (by norm_num:(0:ℝ) < 0.02)
  (zero_lt_one.trans_le sh.pos))
 rw [←nsmul_eq_mul,←sum_const]
 refine le_trans (b:=tally F (fringe sh) D) ?_ (hh.trans_eq (by ring))
 exact sum_le_sum (fun _ h=>le_of_not_ge (he _ h))
structure qbg (sh:Scene P F b X) (I:Finset (Place F.K)) (E:Finset qf):Prop where
 side:Half F (tests sh) I
 good:qai sh E
 pass : ∀ s∈E,passes F I s
 few : ∀ s∈E,qeb sh s
set_option maxHeartbeats 1600000 in
lemma retain (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (sh:Scene P F b X),Mild sh →
    ∃ (I:Finset (Place F.K)) (E:Finset qf),qbg sh I E ∧
      qcl P (accepted F I P) E b X (qQ I):=by
 filter_upwards [qqq hb,qsB hb,qrd hb]
  with X hc hp hf P F sh h
 obtain ⟨I,D,hi,hd,hm⟩:=hc P F sh h
 let A:=accepted F I P
 let E:=(A ∩ D).filter (qeb sh)
 have hs:E⊆A:=(filter_subset ..).trans inter_subset_left
 have ht:E⊆D:=(filter_subset ..).trans inter_subset_right
 refine ⟨I,E,⟨hi,hd.mono ht,fun _ h=>(qbL.mp (hs h)).2,
  fun _ h=>(mem_filter.mp h).2⟩,hp P F sh I h hi E hs ?_⟩
 have hl:(0.1:ℝ)*qQ I*(P.card:ℝ)^2+0.25*qQ I*(P.card:ℝ)^2 ≤
    0.7*qQ I*(P.card:ℝ)^2:=by
  linarith only [mul_nonneg (qcf I).le (sq_nonneg (P.card:ℝ))]
 refine le_trans ?_ hl
 refine vs (fun s=>s ∉ D) (fun s => ¬ qeb sh s)
  ?_ (fun B hb=>hf P F sh I h hi B (hb.trans sdiff_subset)) ?_
 ·intro B hb he
  have hB:B⊆A \ D:=fun _ ht =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (hb ht)).1,he _ ht⟩
  exact (Nat.cast_le.mpr (card_le_card hB)).trans hm
 intro s h
 obtain ⟨hu,hv⟩:=mem_sdiff.mp h
 by_contra! h
 exact hv (mem_filter.mpr ⟨mem_inter.mpr ⟨hu,h.1⟩,h.2⟩)
lemma qbg.checked (h:qbg s₀ I E) (hc:c∈qx E lengthOf) :
  qZ s₀ c:=by
 obtain ⟨hl,hr,_⟩:=qz.mp hc
 exact ⟨h.good.all hc,(h.good.safe _ hl).clean,(h.good.safe _ hr).clean⟩
lemma qZ.qsr (h:qZ s₀ c) (p:Place F.K) :
  step F (vec c.1) p+step F (vec c.1) (F.mirror.act p) =
  step F (vec c.2) p+step F (vec c.2) (F.mirror.act p):=by
 have hr:=qbe s₀.nonreal (jM s₀ h.pair) (qc.unit h.pair) p
 rw [vE s₀ h.pair,vE s₀ h.pair] at hr
 omega
def tint (sh:Scene P F b X) (s:qf):=
 (lengthOf s,markedAt F (fringe sh) s)
lemma qoc :
  qx E (tint s₀)⊆qx E lengthOf:=by
 intro c hc
 obtain ⟨hl,hr,he⟩:=qz.mp hc
 exact qz.mpr ⟨hl,hr,congrArg Prod.fst he⟩
lemma qZ.down (h:qZ s₀ c)
  (hn:step F (rotation c) p₀ < 0) :
  p₀∈supp F (vec c.1)∧F.mirror.act p₀∈supp F (vec c.2)∧F.mirror.act p₀≠p₀:=by
 have hh:=qbe s₀.nonreal (jM s₀ h.pair) (qc.unit h.pair) p₀
 have he:F.mirror.act p₀≠p₀:=by
  intro hp
  rw [hp] at hh
  omega
 rw [vE s₀ h.pair] at hn
 rw [vE s₀ h.pair,vE s₀ h.pair] at hh
 have hx:=vF h.src.integral h.src.nz (F.mirror.act p₀)
 have hy:=vF h.dst.integral h.dst.nz p₀
 exact ⟨(jH h.src.integral h.src.nz).mpr (by omega),
  (jH h.dst.integral h.dst.nz).mpr (by omega),he⟩
set_option maxHeartbeats 1600000 in
lemma qbg.nonneg (h:qbg s₀ I E) (hc:c∈qx E (tint s₀))
  (hp : ¬ jj s₀ (exp X) p₀):0≤ step F (rotation c) p₀:=by
 have hl:=qoc hc
 have hh:=h.checked hl
 obtain ⟨h₁,h₂,hc'⟩:=qz.mp hc
 by_contra! hn
 obtain ⟨hs,ht,he⟩:=hh.down hn
 have ho:Outer s₀ p₀:=fun hr=>hp (qho s₀
  (exp_le_exp.mpr (mul_le_of_le_one_left s₀.xp (by norm_num))) hr)
 have ha:=(qar s₀ (h.good.off h₁)).mpr hs
 have hb:=(qar s₀ (h.good.off h₂)).mpr ht
 have hh':Late s₀ p₀:=⟨hp,(ho.good hh.src hs).degree⟩
 by_cases hq:log (prime p₀)≤ edge b X
 ·have hu:=qdS.mpr ⟨hq,hh',he⟩
  have hv:=h.side.other hu (fun hi=>h.pass _ h₁ _ hi ha)
  exact h.pass _ h₂ _ hv hb
 have hu:(prime p₀:ℝ)≤ cutoff 0.07 X P.card:=by
  by_contra! hx
  rw [vE s₀ hh.pair,h.good.common _ hl _ ho hx] at hn
  omega
 have hr:p₀∈markedAt F (fringe s₀) c.1:=
  mem_filter.mpr ⟨qcb.mpr ⟨hh',lt_of_not_ge hq,hu⟩,ha⟩
 have hk:markedAt F (fringe s₀) c.1=markedAt F (fringe s₀) c.2:=congrArg Prod.snd hc'
 rw [hk] at hr
 have hf:=(qar s₀ (h.good.off h₂)).mp (mem_filter.mp hr).2
 exact he.symm (ho.unique hh.dst hf ht (qcc F p₀).symm)
lemma qbg.fixed (h:qbg s₀ I E) (hc:c∈qx E (tint s₀))
  (hp : ¬ jj s₀ (exp X) p₀):step F (rotation c) p₀=0:=by
 have h₁:=h.nonneg hc hp
 have h₂:=h.nonneg (p₀:=F.mirror.act p₀) hc (fun he=>hp ((qmA _).mp he))
 have hr:=(h.checked (qoc hc)).pair
 rw [qbe s₀.nonreal (jM s₀ hr) (qc.unit hr)] at h₂
 omega
lemma qre (h:p₀∈fringe s₀):F.mirror.act p₀∈fringe s₀:=by
 obtain ⟨hh,hl,hu⟩:=qcb.mp h
 exact qcb.mpr ⟨hh.mirror,by rw [qcc];exact hl,by rw [qcc];exact hu⟩
def possible (sh:Scene P F b X) (s:qf):=
 markedAt F (fringe sh) s ∪ (markedAt F (fringe sh) s).image F.mirror.act
lemma qsH (h:qeb s₀ s) :
  ((possible s₀ s).powerset.card:ℝ)≤ exp (0.04*X):=by
 have hs:((possible s₀ s).card:ℝ)≤0.04*X:=by
  have ht:=card_union_le (markedAt F (fringe s₀) s) ((markedAt F (fringe s₀) s).image F.mirror.act)
  refine (Nat.cast_le.mpr (ht.trans (Nat.add_le_add_left card_image_le _))).trans ?_
  rw [Nat.cast_add]
  unfold qeb at h
  linarith only [h]
 rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
 refine le_trans (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2)
  (by linarith [add_one_le_exp 1]:(2:ℝ)≤ exp 1) _) ?_
 rw [←exp_nat_mul,mul_one]; exact exp_le_exp.mpr hs
lemma qZ.possible (h:qZ s₀ c) :
  markedAt F (fringe s₀) c.1⊆qJ.possible s₀ c.2:=by
 intro p hp
 obtain ⟨ha,hb⟩:=mem_filter.mp hp
 obtain ⟨hl,hr,_⟩:=qz.mp h.pair
 have hx:=(qar s₀ hl).mp hb
 have ht:=(jH h.src.integral h.src.nz).mp hx
 have hh:=h.qsr p
 have hs:=vF h.src.integral h.src.nz (F.mirror.act p)
 by_cases hu:1≤ step F (vec c.2) p
 ·exact mem_union_left _ (mem_filter.mpr ⟨ha,(qar s₀ hr).mpr
    ((jH h.dst.integral h.dst.nz).mpr hu)⟩)
 have hv:=(jH (p₀:=F.mirror.act p) h.dst.integral h.dst.nz).mpr (by omega)
 exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
  ⟨qre ha,(qar s₀ hr).mpr hv⟩,F.mirror.inv p⟩)
lemma qbg.colors (h:qbg s₀ I E) :
  ((E.image (tint s₀)).card:ℝ)≤ distinctDistances P*exp (0.04*X):=by
 have ht:((E.image lengthOf).card:ℝ)≤ distinctDistances P:=
  Nat.cast_le.mpr (card_le_card (image_mono _ h.good.off))
 refine qfi (tint s₀) ht (exp_pos _).le ?_
 intro D hd he
 rcases D.eq_empty_or_nonempty with hh|⟨s,hs⟩
 ·rw [hh,image_empty,card_empty,Nat.cast_zero]; exact (exp_pos _).le
 have hm:D.image (tint s₀) ⊆
    (possible s₀ s).powerset.image (fun T=>(lengthOf s,T)):=by
  intro v hv
  obtain ⟨t,hT,rfl⟩:=mem_image.mp hv
  have hc:(t,s)∈qx E lengthOf:=qz.mpr ⟨hd hT,hd hs,he _ hT _ hs⟩
  exact mem_image.mpr ⟨_,mem_powerset.mpr (h.checked hc).possible,
    Prod.ext (he _ hs _ hT) rfl⟩
 exact le_trans (Nat.cast_le.mpr ((card_le_card hm).trans card_image_le))
  (qsH (h.few _ (hd hs)))
lemma qtd (hb:1000 < b) :
  ∀ᶠ X in atTop, ∀ (P:Finset ℂ) (F:qb) (_:Scene P F b X),
    delta F.K≤ exp (0.8*X)→ qN.qbh P F X (1/20):=by
 filter_upwards [qiB b,retain hb,qrP,qra] with X hc hr hm hl P F sh hd
 obtain ⟨I,E,h,h'⟩:=hr P F sh (hm P F b sh hd)
 let col:=tint sh
 have ht : ∀ c∈qx E col,qZ sh c:=
  fun _ hh=>h.checked (qoc hh)
 have ha:=hl _ _ _ sh _ ht (fun _ hh _ hp=>h.fixed hh hp)
 refine hc P F sh _ _ _ h' _ inferInstance col (qx E col)
  ⟨h.colors,ht,ha,?_⟩
 rw [sdiff_self]
 change ((∅ : Finset qj).card:ℝ)≤_
 rw [card_empty,Nat.cast_zero]
 exact mul_nonneg (mul_nonneg (qcf _).le (exp_pos _).le) (by positivity)
end qJ
end qk
end qa.qd
end
end
end
open qa qa.qi qa.qd qa.qd.qk
open qa.qd.qk.qJ
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1:=by
 dsimp only [OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1]
 intro hs hp b hb
 letI:Fact qcp:=⟨hs⟩
 letI:Fact qco:=⟨hp⟩
 filter_upwards [qd.qk.qJ.qtd hb] with X hx
 intro P K nf hK sh hd
 let F:qb:={ K:=K,nf:=nf,stable:=hK }
 obtain ⟨k,r,β,M,U,A,f,g,hk,hp,hD,hkY,hrY,hM,himage,hcard,hU,hA,hf,hg,hv,hcover,hsize,hupper,hdeg,hmin,hwhole,o,hlong,hgen,hdegY,hscale,hlarge,hpos,hpc,hfew,z,hz,hz'⟩:=sh
 let a:qi.Chart P (Fin r):=
  ⟨β,M,U,A,⟨hM,himage,hcard⟩,hU,hA,f,g,hf,hg,hv⟩
 let l:qi.vi P (exp (0.00001*X)):=
  ⟨k,r,a,⟨hk,hp,hD⟩,hkY,hrY,hcover,hsize,hupper⟩
 let p:qi.qcq P F (exp (0.00001*X)):=⟨l,hdeg,hmin,hwhole⟩
 have hn:qn.qB F:=by
  intro he
  have hh:=congrArg (fun e:F.K ≃ₐ[ℚ] F.K=>((e ⟨z,hz⟩:F.K):ℂ)) he
  change conj z=z at hh
  exact hz' hh
 let sh:Scene P F b X:=
  ⟨p,o,hlong,hgen,hdegY,hscale,hlarge,hpos,hpc,hfew,hn⟩
 obtain ⟨Q,hQ,hsize,E,hEK,hdegree,⟨q⟩⟩:=hx P F sh hd
 exact ⟨Q,hQ,hsize,E.K,E.nf,E.stable,Nat.cast_le.mpr hdegree,q.u,q.v,q.hu,q.image,
  q.lattice,q.R,q.nonzero,q.pos,q.paired,q.discr,q.volume,q.bounded,q.clears⟩
end
