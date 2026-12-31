import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1
import Mathlib
noncomputable section
open scoped Classical
/-! 基于 Liam Price Planar89，Apache-2.0，源版本 f5db245c234921822d8802248827f43d5d5d87d5。 -/
open Filter Finset Real NumberField EuclideanGeometry NumberField.hermiteTheorem
open scoped Pointwise ComplexConjugate nonZeroDivisors
section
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
lemma qck {S T:Finset α} (h:S⊆T) (f:α→β) :
  qU S f⊆qU T f:=by
 intro z hz
 obtain ⟨hx,hy,e⟩:=qH.mp hz
 exact qH.mpr ⟨h hx,h hy,e⟩
lemma qnU (S:Finset α) (f:α→β) (b:β) :
  ((qU S f).filter fun z=>f z.1=b) =
    (S.filter (fun x=>f x=b)) ×ˢ (S.filter (fun x=>f x=b)):=by
 ext z
 simp only [mem_filter,qH,mem_product]
 exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩=>⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
  fun ⟨⟨hx,h⟩,hy,h'⟩=>⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
lemma qnS {S:Finset α} {f:α→β} {B:Finset β}
  (h : ∀ x∈S,f x∈B) :
  (qU S f).card = ∑ b∈B,(S.filter fun x=>f x=b).card^2:=by
 rw [card_eq_sum_card_fiberwise (f:=fun z=>f z.1) (t:=B)
  (s:=qU S f) (fun z hz=>h z.1 (qH.mp hz).1)]
 exact sum_congr rfl fun b _=>by rw [qnU,card_product,sq]
lemma qhQ {S:Finset α} {f:α→β} {B:Finset β}
  (h : ∀ x∈S,f x∈B) :
  S.card^2≤ B.card*(qU S f).card:=by
 rw [qnS h,card_eq_sum_card_fiberwise (f:=f) (s:=S) (t:=B) h]
 exact sq_sum_le_card_mul_sum_sq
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
def mass (P:Finset ℂ) (g:qc):ℝ:=k P g
@[simp] theorem vH {E:Finset qf} {g:qc} {a:qf} :
  a∈vY E g ↔ a∈E∧g.act a.1=a.2:=mem_filter
end qa.qc
end
section
open Filter Finset Real NumberField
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
end qa
end
section
open Finset
namespace qa.qc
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
open Filter Finset Asymptotics
open scoped Topology Classical
namespace qa
lemma L_pos {n:ℕ} (hn:1≤ n):0 < L n:=by
 apply Real.log_pos
 have:1≤(n:ℝ):=by exact_mod_cast hn
 linarith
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
open Module
def interval (m:ℕ):=Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem qjh (m:ℕ):(interval m).card=2*m+1:=by
 rw [interval,Int.card_Icc]
 omega
end qa.qg
namespace qa.qg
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
end qa.qg
end
section
open Finset NumberField NumberField.mixedEmbedding
open scoped nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace qa
lemma qb.qaR (F:qb):0 < F.degree:=Module.finrank_pos
end qa
end
section
open Finset Filter NumberField
open scoped nonZeroDivisors
namespace qa
def qb.evalC (F:qb):𝓞 F.K →+* ℂ:=
 F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma qb.qaT (F:qb):Function.Injective F.evalC:=
 F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective
end qa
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
lemma qsD (I:NZ K):1≤ sizeI I:=by
 unfold sizeI
 exact_mod_cast (show 1≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)
lemma jQ (I:NZ K):0 < sizeI I:=one_pos.trans_le (qsD I)
@[simp] theorem qgH (K:Type) [Field K] [NumberField K] :
  sizeI (1:NZ K)=1:=by simp [sizeI]
lemma qva (I J:NZ K):sizeI (I*J)=sizeI I*sizeI J:=by
 simp only [sizeI,Submonoid.coe_mul,map_mul,Nat.cast_mul]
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
lemma qlu (I:NZ K) (B:Finset (Place K)) :
  (∑ p∈B with p.asIdeal ∣ I.val,Real.log (qd p))≤ Real.log (sizeI I):=by
 let S:=B.filter (fun p=>p.asIdeal ∣ I.val)
 have hd:(∏ p∈S,p.asIdeal) ∣ I.val:=
  prod_dvd_of_coprime (fun p _ q _ hpq=>p.isCoprime_of_ne q hpq)
    (fun _ h=>(mem_filter.mp h).2)
 have he:=Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hd)
 have hh:(∏ p∈S,qd p)≤ sizeI I:=by
  rw [map_prod] at he
  unfold qd sizeI
  exact_mod_cast he
 rw [←Real.log_prod (fun p _=>(qO p).ne')]
 exact Real.log_le_log (prod_pos fun p _=>qO p) hh
structure qlY (K:Type) [Field K] [NumberField K] where
 act:Place K→ Place K
 inv:Function.Involutive act
 size : ∀ p,qd (act p)=qd p
open Filter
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
namespace qa.qh
variable {K:Type} [Field K] [NumberField K]
def mapped (f:𝓞 K ≃+* 𝓞 K) (p:Place K):Place K where
 asIdeal:=Ideal.map f p.asIdeal
 isPrime:=by
  have:=p.isPrime
  exact Ideal.map_isPrime_of_equiv f
 ne_bot:=fun h=>p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)
lemma qjL {f:𝓞 K ≃+* 𝓞 K} (hf:Function.Involutive f) :
  Function.Involutive (mapped f):=by
 have h:f.toRingHom.comp f.toRingHom=RingHom.id _:=RingHom.ext fun x=>hf x
 intro p
 apply IsDedekindDomain.HeightOneSpectrum.ext
 change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal)=_
 rw [Ideal.map_map,h,Ideal.map_id]
def ord (p:Place K) (I:Ideal (𝓞 K)):=multiplicity p.asIdeal I
lemma qac (p:Place K) {I:Ideal (𝓞 K)} (hi:I≠0) {m:ℕ} :
  m≤ ord p I ↔ p.asIdeal^m ∣ I:=
 (FiniteMultiplicity.of_prime_left p.prime hi).pow_dvd_iff_le_multiplicity.symm
lemma qaB (p:Place K) {I J:Ideal (𝓞 K)} (hi:I≠0) (hj:J≠0) :
  ord p (I*J)=ord p I+ord p J:=
 multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime (mul_ne_zero hi hj))
lemma qsI (f:𝓞 K ≃+* 𝓞 K) (p:Place K) {v:𝓞 K} (hv:v≠0) :
  ord (mapped f p) (qi (f v))=ord p (qi v):=by
 have hfv:=f.map_ne_zero_iff.mpr hv
 have h (m:ℕ):m≤ ord (mapped f p) (qi (f v)) ↔ m≤ ord p (qi v):=by
  rw [qac _ (qY.mpr hfv),qac _ (qY.mpr hv),
    qi,qi,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
  change f v∈Ideal.map f p.asIdeal^m ↔ _
  rw [←Ideal.map_pow,Ideal.mem_map_iff_of_surjective f f.surjective]
  simp only [f.injective.eq_iff,exists_eq_right]
 exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
end qa.qh
open qa.qh
namespace qa.qb
variable (F:qb)
def conjHom:F.K →+* F.K:=(starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
 (fun z=>F.stable z z.property)
lemma qeV:Function.Involutive F.conjHom:=by
 intro z
 exact Subtype.ext (Complex.conj_conj (z:ℂ))
def flip:𝓞 F.K ≃+* 𝓞 F.K:=RingOfIntegers.mapRingEquiv
 (RingEquiv.ofBijective F.conjHom F.qeV.bijective)
@[simp] theorem qdv (v:𝓞 F.K):F.evalC (F.flip v)=starRingEnd ℂ (F.evalC v):=rfl
lemma qdx:Function.Involutive F.flip:=by
 intro v
 apply F.qaT
 rw [qdv,qdv,Complex.conj_conj]
def mirror:qlY F.K where
 act:=mapped F.flip
 inv:=qjL F.qdx
 size p:=congrArg Nat.cast (qjK F.flip p.asIdeal)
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
namespace qa.jd
variable {d t:ℝ} {p:ℕ} {S:Finset ℕ}
variable {ι:Type} [DecidableEq ι] {I:Finset ι} {f:ι→ℕ}
def qbX (I:Finset ι) (f:ι→ℕ) (d:ℝ):=
 ∀ p,((I.filter fun i=>f i=p).card:ℝ)≤ d
lemma qbX.count (h:qbX I f d) (S:Finset ℕ) :
  ((I.filter fun i=>f i∈S).card:ℝ)≤ S.card*d:=by
 rw [←sum_card_fiberwise_eq_card_filter,Nat.cast_sum,←nsmul_eq_mul,←sum_const]
 exact sum_le_sum fun p _=>h p
lemma qbX.weight (hm:qbX I f d) (hd:0≤ d)
  (ht:1≤ t) (hf : ∀ i∈I,Nat.Prime (f i))
  (h : ∀ i∈I,t≤(f i:ℝ)∧(f i:ℝ)≤ t^2) :
  ∑ i∈I,(f i:ℝ)⁻¹≤4*d:=by
 have hq : ∑ p∈I.image f,(p:ℝ)⁻¹≤4:=by
  apply qqD _ ht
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
end qa.jd
end
section
open Finset Real
open scoped ComplexConjugate Pointwise
namespace qa.Small
open qa.qh qc qr
variable {P U:Finset ℂ} {R w:ℝ} {D E:Finset qf}
def qlZ (P:Finset ℂ) (E:Finset qf) (w R:ℝ):=
 ∀ U⊆P, ∀ D⊆E,D⊆U ×ˢ U →
  (D.card:ℝ)≤ w*U.card*(U.card+P.card/R)
end qa.Small
namespace qa.Small
open qa.qh qc qr
variable {P U:Finset ℂ} {w:ℝ} {D E:Finset qf} {s:qf}
variable {r:ℝ}
structure jz (P:Finset ℂ) (E:Finset qf) (w r:ℝ):Prop where
 weight:0≤ w
 positive:0 < r
 off:E⊆P.offDiag
 square:qlZ P E w r
 row : ∀ U⊆P, ∀ D⊆E,(∀ s∈D,s.1∈U ∨ s.2∈U) →
  (D.card:ℝ)≤2*w*P.card*(U.card+P.card/r)
end qa.Small
namespace qa.va
open qa.qh qc qr
variable {p:qf} {r:ℤ} {ι:Type} [DecidableEq ι] {I O:Finset ι}
open NumberField IsDedekindDomain
variable {𝕜:Type} [Field 𝕜] [NumberField 𝕜]
lemma qdX (p:Place 𝕜):prime p≤ Ideal.absNorm p.asIdeal:=by
 let _:Fact (prime p).Prime:=⟨natPrime p⟩
 let f:=ZMod.castHom (dvd_refl (prime p)) (Res p)
 have h:=Nat.card_le_card_of_injective f f.injective
 rwa [qr.qch,Nat.card_eq_fintype_card,ZMod.card] at h
lemma qfm (p:Place 𝕜) :
  p.asIdeal ∣ Ideal.span {(prime p:𝓞 𝕜)}:=by
 let _:p.asIdeal.IsMaximal:=p.isMaximal
 let _:=Ideal.Quotient.field p.asIdeal
 rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem, ←Ideal.Quotient.eq_zero_iff_mem]
 apply (reduce p).injective
 rw [map_natCast,map_natCast,map_zero,CharP.cast_eq_zero (Res p)]
lemma qkb (p:Place 𝕜) :
  Ideal.absNorm p.asIdeal≤ prime p^Module.finrank ℚ 𝕜:=by
 have h:=map_dvd Ideal.absNorm (qfm p)
 rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
 exact Nat.le_of_dvd (pow_pos (natPrime p).pos _) h
lemma qcJ (I:Finset (Place 𝕜)) :
  jd.qbX I prime (Module.finrank ℚ 𝕜):=by
 intro l
 let O:=I.filter fun p=>prime p=l
 change (O.card:ℝ)≤_
 rw [Nat.cast_le]
 by_cases h:O.Nonempty
 ·obtain ⟨p,hp⟩:=h
  have hl:Nat.Prime l:=(mem_filter.mp hp).2 ▸ natPrime p
  have hd:(∏ q∈O,q.asIdeal) ∣ Ideal.span {(l:𝓞 𝕜)}:=
    prod_dvd_of_coprime (fun q _ r _ hqr=>q.isCoprime_of_ne r hqr)
      (fun q hq=>by rw [←(mem_filter.mp hq).2]; exact qfm q)
  have he:=map_dvd Ideal.absNorm hd
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at he
  apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
  apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
  rw [←prod_const]
  exact prod_le_prod' fun q hq=>(mem_filter.mp hq).2 ▸ qdX q
 ·simp [not_nonempty_iff_eq_empty.mp h]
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
lemma double (ha:a < b) (n:ℕ) :
  ∀ᶠ x in atTop,exp (exp (a*x))^n≤ exp (exp (b*x)):=by
 simp_rw [qtn]
 exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)
end qa.qq
namespace qa.qq
variable {a b:ℝ}
open qa.qh qr qc NumberField
variable {x C δ:ℝ} {n:ℕ}
def big (δ x:ℝ):=exp (exp (δ*x))
lemma qaN (hd:0 < δ) (C:ℝ) : ∀ᶠ x in atTop,C≤ big δ x:=
 (Rate.const C).subpower hd
lemma qdj (ha:0 < δ) (b:ℝ) :
  ∀ᶠ x in atTop,exp (b*x)≤ big δ x:=(Rate.power b).subpower ha
lemma qbx (ha:a < b) (n:ℕ) :
  ∀ᶠ x in atTop,big a x^n≤ big b x:=double ha n
lemma qdk (hx:0≤ x) (ha:a≤ b):big a x≤ big b x:=
 exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))
lemma qdl (a x:ℝ):1≤ big a x:=one_le_exp_iff.mpr (exp_pos _).le
end qa.qq
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qk
open qc qa.qg
variable {P U A B:Finset ℂ} {p t:ℂ} {H:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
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
lemma qas (β:ι→ℂ) (i:ι) (t:ℤ) :
  form β (Pi.single i t)=(t:ℂ)*β i:=by
 simp [form,Pi.single_apply,ite_mul]
lemma qA.qer (h:qA B β M) (i:ι):Pi.single i (1:ℤ)∈sides M:=by
 rw [jb]
 intro j
 have:=h.positive j
 rw [interval,mem_Icc,Pi.single_apply]
 split <;> omega
lemma qA.mem (h:qA B β M) (i:ι):β i∈B:=by
 rw [←h.image]
 exact mem_image.mpr ⟨_,h.qer i,by simp [qas]⟩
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
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qk
open qc qa.qg
variable {x z:ℂ} {H J K:ℝ} {n:ℕ} {F:qb}
open Polynomial
def qu (F:qb) (x:ℂ) (H:ℝ):=
 ∃ z:F.K,(z:ℂ)=x ∧ ∀ σ:F.K →+* ℂ, ‖σ z‖ ≤ H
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
variable {x y:ℂ} {H J:ℝ} {k:ℕ} {F:qb}
lemma qu.add (h:qu F x H) (k:qu F y J):qu F (x+y) (H+J):=by
 obtain ⟨a,rfl,ha⟩:=h
 obtain ⟨b,rfl,hb⟩:=k
 refine ⟨a+b,rfl,fun σ => ?_⟩
 rw [map_add]
 exact (norm_add_le _ _).trans (add_le_add (ha σ) (hb σ))
lemma qu.sub (h:qu F x H) (k:qu F y J):qu F (x-y) (H+J):=by
 obtain ⟨a,rfl,ha⟩:=h
 obtain ⟨b,rfl,hb⟩:=k
 refine ⟨a-b,rfl,fun σ => ?_⟩
 rw [map_sub]
 exact (norm_sub_le _ _).trans (add_le_add (ha σ) (hb σ))
def Whole (F:qb) (x:ℂ) (H:ℝ):Prop:=
 IsIntegral ℤ x∧qu F x H
lemma Whole.sub (h:Whole F x H) (k:Whole F y J):Whole F (x-y) (H+J):=
 ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Whole.mono (h:Whole F x H) (he:H≤ J):Whole F x J:=
 ⟨h.1,h.2.mono he⟩
end qa.qk
namespace qa.qk
open qc qa.qg
variable {P U A:Finset ℂ} {x y:ℂ} {H J Y:ℝ} {k n r:ℕ} {F:qb}
open qq
variable {a b:ℝ}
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
def copy (P:Finset ℂ) (u v:ℂ):=P.image fun x=>u*x+v
lemma qeX (P:Finset ℂ) (hu:x≠0) (y:ℂ):(copy P x y).card=P.card:=
 card_image_of_injective _ (qeD hu y)
end qa.qk
namespace qa.qk
open qc qa.qg
variable {P:Finset ℂ} {x:ℂ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open qq
variable {a Z:ℝ}
namespace Chart
variable (a:Chart P ι)
def frozen (Z:ℝ) (i:ι):ℕ:=if (a.M i:ℝ) < exp Z then 2*a.M i else 0
def lowPart (Z:ℝ) (x:ℂ) (i:ι):ℤ:=
 if (a.M i:ℝ) < exp Z then a.coeff x i else 0
lemma qrE (Z:ℝ) (hx:x∈P):a.lowPart Z x∈sides (a.frozen Z):=by
 apply Fintype.mem_piFinset.mpr
 intro i
 unfold lowPart frozen
 split
 ·apply mem_Icc.mpr
  exact_mod_cast abs_le.mp (a.bound _ hx i)
 ·simp [interval]
lemma qrH (hZ:0≤ Z):((sides (a.frozen Z)).card:ℝ)≤(5*exp Z)^Fintype.card ι:=by
 rw [jZ,Nat.cast_prod]
 have ht:=one_le_exp_iff.mpr hZ
 rw [←card_univ,←prod_const]
 apply prod_le_prod (fun _ _=>by positivity)
 intro i _
 unfold frozen
 split <;> push_cast <;> linarith
end Chart
end qa.qk
namespace qa.qk
open qc qa.qg
variable {P U:Finset ℂ} {x:ℂ} {Y:ℝ} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
open qq
variable {a b ρ Z:ℝ}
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
lemma quV (ha:0 < a) (hb:ρ+a < b) :
  ∀ᶠ x in atTop,exp (exp (ρ*x)*(101+exp (a*x))) < big b x:=by
 unfold big
 simp_rw [exp_lt_exp]
 ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 all_goals grind
end qa.qk
namespace qa.qe
open qc qk qa.qg
variable {p z:ℂ} {H X K:ℝ} {k m:ℕ} {F:qb}
variable {u:ℂ} {a h:ℝ} {i:ℕ}
def qm (F:qb) (u:ℂ) (a:ℝ):=
 ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp a∧Whole F ((m:ℂ)*u) (exp a)
open Polynomial
set_option maxHeartbeats 1800000 in
lemma qfO (hu:u∈F.K) {p:ℤ[X]} (hp:p≠0)
  (hz:p.eval₂ (Int.castRingHom ℂ) u=0) (hh : ∀ k, |(p.coeff k:ℝ)| ≤ H)
  (ht:H*(H+1)≤ exp a):qm F u a:=by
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
  · rw [pow_succ']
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
variable {x y z:ℂ} {H K:ℝ} {m:ℕ} {F:qb}
variable {u v:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
def inc (F:qb):𝓞 F.K →+* ℂ:=F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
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
lemma pick_add (hx:x∈F.K) (hy:y∈F.K):pick F (x+y)=pick F x+pick F y:=by
 apply Subtype.ext
 rw [qD (F.K.add_mem hx hy),Subfield.coe_add,qD hx,qD hy]
@[simp] theorem qsZ (x:F.K):pick F (x:ℂ)=x:=by simp [pick,x.property]
lemma qku (hx:x∈F.K) (hy:y∈F.K):pick F (x-y)=pick F x - pick F y:=by
 apply Subtype.ext
 rw [qD (F.K.sub_mem hx hy),Subfield.coe_sub,qD hx,qD hy]
lemma qdS (hx:x∈F.K) (hy:y∈F.K):pick F (x*y)=pick F x*pick F y:=by
 apply Subtype.ext
 rw [qD (F.K.mul_mem hx hy),Subfield.coe_mul,qD hx,qD hy]
lemma qta (hx:x∈F.K) (hy:y∈F.K):pick F (x/y)=pick F x/pick F y:=by
 apply Subtype.ext
 rw [qD (F.K.div_mem hx hy),Subfield.coe_div,qD hx,qD hy]
lemma jM (hx:x∈F.K) (hz:x≠0):pick F x≠0:=by
 intro he
 exact hz ((qD hx).symm.trans (by rw [he]; rfl))
lemma picked (h:qu F x H) (σ:F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H:=by
 obtain ⟨z,rfl,hz⟩:=h
 simpa using hz σ
lemma qbN {x:𝓞 L₀} (hx:x≠0):0 < Ideal.absNorm (qi x):=
 Nat.pos_of_ne_zero fun h=>(qY.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
lemma qaI (F:qb) (m:ℕ):Whole F (m:ℂ) m:=
 ⟨isIntegral_natCast _,(m:F.K),by simp,fun σ=>by simp⟩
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
  · change ‖σ (algebraMap _ F.K x)‖ ≤ _
    rw [hx]
    exact qfQ hn hm hq hz (hf _ hu _ hv) σ
  change (↑(algebraMap _ F.K x):ℂ)*v=u
  rw [hx,Subfield.coe_div,qD hn,qD hm,div_mul_cancel₀ _ hz]
 exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (qh.qcg _ (exp_pos _).le)
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {K:ℝ} {F:qb}
variable {v:ℂ} {a:ℝ} {i:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
abbrev Idx (F:qb):=Fin F.degree
structure Frame (F:qb) (a:ℝ) where
 v:Idx F→𝓞 F.K
 basis:Module.Basis (Idx F) ℚ F.K
 agrees : ∀ i,(v i:F.K)=basis i
 size : ∀ i,v i∈qh.box F.K (exp a)
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {p:ℂ}
variable {b h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
open qa.qr
namespace jX
variable {I₀:Finset (Place L₀)}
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
end jX
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {p:ℂ} {K:ℝ} {F:qb}
variable {u:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
open qa.qr jX
lemma vM (h:u∈F.K) (hu:u≠0) (p:Place F.K) :
  rates F u p≠0:=(val p).ne_zero_iff.mpr (jM h hu)
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {A:Finset ℂ} {X:ℝ} {k:ℕ}
variable {h:ℝ} {i:ℕ}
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
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {p z:ℂ} {H J K:ℝ} {k:ℕ} {F:qb}
variable {u:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
open qa.qr jX
def early (F:qb) (J:ℝ) (u:ℂ) (p:Place F.K):=
 if (qa.qr.prime p:ℝ)≤ exp J then rates F u p else 1
lemma qcy (k:ℕ):(interval k).card=2*k+1:=by
 rw [interval,Int.card_Icc]; omega
lemma qcz {z:ℤ} (h : |(z:ℝ)| ≤ H):z∈interval ⌈H⌉₊:=by
 rw [interval,mem_Icc,←abs_le]
 exact_mod_cast h.trans (Nat.le_ceil _)
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P A B:Finset ℂ} {D E:Finset qf} {c:qn} {C:ℝ}
namespace qz
variable {ω ε:ℝ}
def hits (D E:Finset qf):ℝ:=(D ∩ E).card
def Upper (P:Finset ℂ) (D:Finset qf) (ω C ε:ℝ):=
 ∀ A⊆P, ∀ B⊆P,
  hits D (A ×ˢ B)≤ω*(C*A.card*B.card+ε*P.card*(A.card+B.card))
def Lower (P:Finset ℂ) (D:Finset qf) (ω c ε:ℝ):=
 ∀ A⊆P, ∀ B⊆P,
  ω*(c*A.card*B.card)≤ hits D (A ×ˢ B)+ω*(ε*P.card*(A.card+B.card))
end qz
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
  · intro x hx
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
  · intro u _
    exact qfv _ _ u fun g h=>(mem_filter.mp h).2
  rw [sum_const,smul_eq_mul]
 unfold mass
 exact_mod_cast he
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
def rotation (c:qn):=(ofPair c).u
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
variable {P Q A:Finset ℂ} {D E:Finset qf} {S:Finset qn} {x:ℂ} {c:qn} {C X Y K:ℝ} {n:ℕ} {F:qb}
variable {ρ:ℝ} {G:qb}
open qq qz
namespace qK
variable {ω:ℝ}
structure jV (P:Finset ℂ) (S:Finset qn) (G:qb) (X:ℝ):Prop where
 degree:(G.degree:ℝ)≤ exp (0.001*X)
 sub:S⊆qc.all P
 height : ∀ c∈S,qm G (rotation c) (exp (2*X))
 early_bound:((S.image (early G (exp (0.012*X)) ∘ rotation)).card:ℝ)+1≤ big 0.11 X
def error (x:ℝ):=exp (-exp (0.27*x))
def coarse (P:Finset ℂ) (D:Finset qf) (ω C x:ℝ):=
 Upper P D ω C (error x*error x)
def fine (P:Finset ℂ) (D:Finset qf) (ω x:ℝ):=
 Upper P D ω (big 0.11 x) (exp (-exp (20*x)))
def qaJ (P:Finset ℂ) (S:Finset qn) (E:Finset qf) (ω X:ℝ):=
 ∀ A⊆E,(A.card:ℝ)^2≤(distinctDistances P:ℝ)*exp (0.04*X) *
  (((S ∩ (A ×ˢ A)).card:ℝ)+ω*exp (0.22*X)*(P.card:ℝ)^3)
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
end qK
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {A B:Finset ℂ} {S:Finset qn} {g:qc} {x y p t z:ℂ} {s:qf} {c:qn} {H R J N X Y K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u v w γ:ℂ} {a b e h Z T:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qC
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
set_option maxHeartbeats 1800000 in
lemma qpR (F:qb) {B:ℝ≥0} (hB:minkowskiBound F.K 1 < B) :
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
lemma qpS (h:log |(NumberField.discr F.K:ℝ)| ≤ H) :
  ∃ v:𝓞 F.K,ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ exp (3*H+10):=by
 let n:=(NumberField.discr F.K).natAbs
 have hn:0 < n:=Int.natAbs_pos.mpr (discr_ne_zero _)
 have he:(n:ℝ) = |(NumberField.discr F.K:ℝ)|:=by
  rw [←Int.cast_natCast,show (n:ℤ) = |NumberField.discr F.K| by exact Int.natCast_natAbs _,Int.cast_abs]
 have hh : |NumberField.discr F.K| ≤ (n:ℤ):=by rw [Int.natCast_natAbs]
 obtain ⟨v,hv,hg⟩:=qpR F (minkowskiBound_lt_boundOfDiscBdd hh)
 exact ⟨v,hv,fun σ=>(hg σ).trans (qqg hn (he.symm ▸ h))⟩
def height (F:qb) (H:ℝ):=F.degree*(3*H+10)
set_option maxHeartbeats 1800000 in
lemma frame (h:log |(NumberField.discr F.K:ℝ)| ≤ H) :
  Nonempty (Frame F (height F H)):=by
 obtain ⟨v,hv,hg⟩:=qpS h
 have hi:IsIntegral ℚ (v:F.K):=Algebra.IsIntegral.isIntegral _
 have he:Algebra.adjoin ℚ {(v:F.K)} = ⊤:=by
  rw [←IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    hv,IntermediateField.top_toSubalgebra]
 let p:=PowerBasis.ofAdjoinEqTop hi he
 let e:Fin p.dim ≃ Idx F:=finCongr p.finrank.symm
 have hH:=(vC _).trans h
 refine ⟨⟨fun i=>v^(e.symm i).val,p.basis.reindex e,?_,?_⟩⟩
 ·intro i
  rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen=(v:F.K) from
    PowerBasis.ofAdjoinEqTop_gen hi he]
  simp
 intro i
 apply qy.mpr
 intro σ
 rw [map_pow,norm_pow]
 refine (pow_le_pow_left₀ (norm_nonneg _) (hg σ) _).trans ?_
 rw [←exp_nat_mul,height,exp_le_exp]
 have ht:(e.symm i).val≤ F.degree:=(e.symm i).isLt.le.trans_eq p.finrank.symm
 gcongr
variable (B₀:Frame F a)
def sumDigit (f:Idx F→ Fin m):𝓞 F.K:=
 ∑ i,((f i).val:𝓞 F.K)*B₀.v i
lemma qig (f:Idx F→ Fin m) :
  (sumDigit B₀ f:F.K) = ∑ i,((f i).val:ℚ) • B₀.basis i:=by
 have he (i):(algebraMap (𝓞 F.K) F.K) (B₀.v i)=B₀.basis i:=B₀.agrees _
 change algebraMap (𝓞 F.K) F.K (∑ i,_)=_
 rw [map_sum]
 refine sum_congr rfl fun i _ => ?_
 rw [map_mul,map_natCast,he,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
lemma qoE (m:ℕ):Function.Injective (sumDigit B₀ (m:=m)):=by
 intro f g h
 have he:=congrArg (fun x:𝓞 F.K=>(x:F.K)) h
 change (sumDigit B₀ f:F.K)=sumDigit B₀ g at he
 rw [qig,qig] at he
 have hi:=Fintype.linearIndependent_iffₛ.mp B₀.basis.linearIndependent _ _ he
 ext i
 exact_mod_cast hi i
end qC
namespace qC
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {v₀:𝓞 F.K}
variable (B₀:Frame F a)
def cube (m:ℕ):=(univ:Finset (Idx F→ Fin m)).image (sumDigit B₀)
lemma qnb (m:ℕ):(cube B₀ m).card=m^F.degree:=by
 rw [cube,card_image_of_injective _ (qoE B₀ m),card_univ,Fintype.card_fun]
 simp [Idx]
lemma qhZ (hx:v₀∈cube B₀ m) :
  v₀∈qh.box F.K (F.degree*m*exp a):=by
 obtain ⟨f,_,rfl⟩:=mem_image.mp hx
 apply qy.mpr
 intro σ
 rw [sumDigit,map_sum]
 refine (norm_sum_le _ _).trans ?_
 calc
  _ ≤ ∑ _:Idx F,(m:ℝ)*exp a:=by
    refine sum_le_sum fun i _ => ?_
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr (f i).isLt.le) (qy.mp (B₀.size i) σ)
      (norm_nonneg _) (Nat.cast_nonneg _)
  _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]; simp [Idx,mul_assoc]
def qZ (F:qb) (a:ℝ):=F.degree*(F.degree+2+a)
set_option maxHeartbeats 1800000 in
lemma qor {x y:𝓞 F.K} (hx:x∈cube B₀ m) (hy:y∈cube B₀ m)
  (hm:(m:ℝ)≤ exp (X/F.degree)+1) (hX:0≤ X) :
  (Ideal.absNorm (qi (x-y)):ℝ)≤ exp (X+qZ F a):=by
 have he:1≤ exp (X/F.degree):=one_le_exp (by positivity)
 have hf:(F.degree:ℝ)≤ exp (F.degree:ℝ):=by linarith [add_one_le_exp (F.degree:ℝ)]
 have hn:2*F.degree*m≤ exp (F.degree:ℝ)*exp 2*exp (X/F.degree):=by
  calc
    _≤2*exp (F.degree:ℝ)*(2*exp (X/F.degree)):=by gcongr; linarith
    _=exp (F.degree:ℝ)*(2*2)*exp (X/F.degree):=by ring
    _≤_:=by gcongr; rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
 have ht:x-y∈qh.box F.K (exp (X/F.degree+(F.degree+2+a))):=by
  apply qy.mpr
  intro σ
  rw [map_sub]
  have hb:=(norm_sub_le (emb σ x) (emb σ y)).trans
    (add_le_add (qy.mp (qhZ B₀ hx) σ) (qy.mp (qhZ B₀ hy) σ))
  simp only [exp_add]
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hn (exp_pos a).le])
 have hp:(F.degree:ℝ)≠0:=by exact_mod_cast F.qaR.ne'
 have h:=qcP ht
 rw [←exp_nat_mul, ←qb.degree,mul_add,mul_div_cancel₀ _ hp] at h
 exact h
end qC
namespace qC
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)} {p₀:Place F.K}
variable {S₀:Finset (𝓞 F.K)}
def hits (S₀:Finset (𝓞 F.K)) (p:Place F.K):=
 S₀.offDiag.filter fun t=>t.1 - t.2∈p.asIdeal
lemma qrI (S₀:Finset (𝓞 F.K)) (p:Place F.K) :
  S₀.card^2≤ Ideal.absNorm p.asIdeal*((hits S₀ p).card+S₀.card):=by
 let:=Fintype.ofFinite (𝓞 F.K ⧸ p.asIdeal)
 let f:=Ideal.Quotient.mk p.asIdeal
 have h:=qhQ (S:=S₀) (f:=f) (B:=univ) (fun x _=>mem_univ _)
 rw [card_univ, ←Nat.card_eq_fintype_card] at h
 rw [Ideal.absNorm_apply]
 refine h.trans (Nat.mul_le_mul_left _ ?_)
 have he:qU S₀ f⊆hits S₀ p ∪ S₀.diag:=by
  intro t ht
  obtain ⟨ht,he⟩:=mem_filter.mp ht
  obtain ⟨h₁,h₂⟩:=mem_product.mp ht
  by_cases h:t.1=t.2
  ·exact mem_union_right _ (mem_diag.mpr ⟨h₁,h⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₁,h₂,h⟩,Ideal.Quotient.eq.mp he⟩)
 simpa only [diag_card] using (card_le_card he).trans (card_union_le _ _)
set_option maxHeartbeats 1800000 in
lemma qwv (S₀:Finset (𝓞 F.K)) (I₀:Finset (Place F.K))
  (hs : ∀ x∈S₀, ∀ y∈S₀,(Ideal.absNorm (qi (x-y)):ℝ)≤ exp X)
  (hp:0≤ X) :
  ∑ p∈I₀,log (qd p)*(hits S₀ p).card≤ X*S₀.card^2:=by
 simp only [hits, ←nsmul_eq_mul', ←sum_const,sum_filter]
 rw [sum_comm]
 calc
  _ ≤ ∑ _∈S₀.offDiag,X:=by
    refine sum_le_sum fun t ht => ?_
    rw [←sum_filter,←log_prod (fun p _=>(qO p).ne')]
    apply (log_le_iff_le_exp (prod_pos fun p _=>qO p)).mpr
    obtain ⟨h₁,h₂,hne⟩:=mem_offDiag.mp ht
    refine le_trans ?_ (hs _ h₁ _ h₂)
    simp only [qd, ←Nat.cast_prod]
    apply Nat.cast_le.mpr
    apply Nat.le_of_dvd (qbN (sub_ne_zero.mpr hne))
    exact jX.qen fun p h =>
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp h).2)
  _≤_:=by
    rw [sum_const,nsmul_eq_mul,mul_comm X]
    gcongr
    rw [offDiag_card]
    rw [sq]
    exact_mod_cast (Nat.sub_le (S₀.card*S₀.card) S₀.card)
lemma qnJ (h:qd p₀*(1+T)≤ S₀.card) (hT:0≤ T) :
  (log (qd p₀)/qd p₀)*(S₀.card^2*T) ≤
    log (qd p₀)*(hits S₀ p₀).card*(1+T):=by
 have hs:(S₀.card:ℝ)^2≤ qd p₀*((hits S₀ p₀).card+S₀.card):=by
  unfold qd
  exact_mod_cast qrI S₀ p₀
 rw [div_mul_eq_mul_div,div_le_iff₀ (qO _)]
 have hl:=Real.log_pos (qab p₀)
 have hd:(S₀.card:ℝ)^2*T≤(hits S₀ p₀).card*(1+T)*qd p₀:=by
  linarith only [mul_le_mul_of_nonneg_right hs (show 0≤1+T by positivity),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) S₀.card)]
 simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left hd hl.le
def logs (I₀:Finset (Place F.K)):=∑ p∈I₀,log (qd p)/qd p
set_option maxHeartbeats 1800000 in
lemma weighted (B₀:Frame F a) (hY:1≤ Y) (ha:0≤ a)
  (h : ∀ p∈I₀,log (qd p)≤ Y) :
  logs I₀ * √Y≤(Y+√Y+qZ F a)*(1+√Y):=by
 let X:=Y + √Y
 have hX:0≤ X:=by unfold X; positivity
 let m:=⌈exp (X/F.degree)⌉₊
 let S₀:=cube B₀ m
 have hn:exp X≤ S₀.card:=by
  dsimp [S₀]
  rw [qnb,Nat.cast_pow]
  have hd:(F.degree:ℝ)≠0:=by exact_mod_cast F.qaR.ne'
  have hb:=pow_le_pow_left₀ (exp_pos (X/F.degree)).le
    (Nat.le_ceil (exp (X/F.degree))) F.degree
  rwa [←exp_nat_mul,mul_div_cancel₀ _ hd] at hb
 have hl:0 < (S₀.card:ℝ):=(exp_pos _).trans_le hn
 have hm:(m:ℝ)≤ exp (X/F.degree)+1:=(Nat.ceil_lt_add_one (exp_pos _).le).le
 have he:=qwv S₀ I₀ (fun x hx y hy=>qor B₀ hx hy hm hX)
  (by unfold qZ; positivity)
 apply le_of_mul_le_mul_right _ (pow_pos hl 2)
 rw [mul_right_comm (logs _),mul_assoc (logs _),mul_right_comm _ (1+√Y)]
 unfold logs
 rw [sum_mul]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity:0≤1+√Y))
 rw [sum_mul]
 refine sum_le_sum fun p hp=>qnJ (le_trans ?_ hn) (sqrt_nonneg _)
 rw [show X=Y+√Y from rfl,exp_add]
 exact mul_le_mul ((log_le_iff_le_exp (qO _)).mp (h _ hp))
  (by linarith [add_one_le_exp (√Y)]) (by positivity) (exp_pos _).le
end qC
namespace qC
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀:Finset (Place F.K)}
lemma qjH (B₀:Frame F a) (ha:0≤ a) (hZ:1≤ Z) (hz:qZ F a≤ Z)
  (hY:Z≤ Y) (h : ∀ p∈I₀,log (qd p)≤ Y) :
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
 linarith only [hg,qwz hp hy,he]
set_option maxHeartbeats 1800000 in
lemma qsS (B₀:Frame F a) (ha:0≤ a) (hZ:1≤ Z) (hz:qZ F a≤ Z)
  (hY:Z≤ Y) (h : ∀ p∈I₀,Z≤ log (qd p)∧log (qd p)≤ Y) :
  ∑ p∈I₀,1/qd p≤ logs I₀/Y+gain Z Y:=by
 have h₀:0 < Z:=by positivity
 induction I₀ using Finset.strongInductionOn generalizing Y with
 | _ S ih =>
  by_cases he:S.Nonempty
  · obtain ⟨p,hp,hm⟩:=exists_max_image S (fun p=>log (qd p)) he
    obtain ⟨hl,hu⟩:=h p hp
    have hi:=ih _ (erase_ssubset hp) hl (fun q hq=>by
      have hq':=(mem_erase.mp hq).2
      exact ⟨(h _ hq').1,hm _ hq'⟩)
    refine le_trans ?_ (transfer h₀ hl hu (qjH B₀ ha hZ hz hl hm))
    have hd:logs S=logs (S.erase p)+log (qd p)/qd p:=
      (sum_erase_add S (fun q=>log (qd q)/qd q) hp).symm
    rw [←sum_erase_add S _ hp,hd,add_div,div_right_comm _ (qd p),
      div_self (h₀.trans_le hl).ne']
    linarith
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,logs,sum_empty,zero_div,zero_add,
    ←show gain Z Z=0 by simp [gain,h₀.ne']]
  simpa only [zero_div,zero_add] using
    transfer h₀ (le_refl Z) hY (K:=0) (by positivity)
def vu (F:qb) (H:ℝ):=qZ F (height F H)
set_option maxHeartbeats 1800000 in
lemma mertens (hd:log |(NumberField.discr F.K:ℝ)| ≤ H)
  (hZ:1≤ Z) (hz:vu F H≤ Z) (hY:Z≤ Y)
  (h : ∀ p∈I₀,Z≤ log (qd p)∧log (qd p)≤ Y) :
  ∑ p∈I₀,1/qd p≤ log (Y/Z)+13:=by
 obtain ⟨B₀⟩:=frame hd
 have hH:=(vC _).trans hd
 have ha:0≤ height F H:=by unfold height; positivity
 refine (qsS B₀ ha hZ hz hY h).trans ?_
 have h₁:0 < Z:=by positivity
 have h₂:=h₁.trans_le hY
 have hs:=Real.le_sqrt_of_sq_le (show (1:ℝ)^2≤ Z by simpa)
 have he:logs I₀/Y≤6:=by
  rw [div_le_iff₀ h₂]
  have ht:=qjH B₀ ha hZ hz hY (fun p hp=>(h _ hp).2)
  have hg:=hs.trans (Real.sqrt_le_sqrt hY)
  nlinarith only [ht,hY,hg,Real.sq_sqrt h₂.le]
 have hf:1 / √Z≤1:=(div_le_iff₀ (by positivity:0 < √Z)).mpr (by simpa)
 unfold gain
 rw [mul_sub (3*Z),mul_assoc (3:ℝ),mul_one_div_cancel h₁.ne']
 linarith only [he,hf,show 0≤3*Z*(1/Y) by positivity,show 0≤1/√Y by positivity]
end qC
namespace qj
open scoped IntermediateField
variable (F)
def bar:F.K ≃ₐ[ℚ] F.K:=
 (RingEquiv.ofBijective F.conjHom F.qeV.bijective).toRatAlgEquiv
def qv:=bar F≠1
lemma bar_mul:bar F*bar F=1:=by apply AlgEquiv.ext;intro x;exact F.qeV x
def group:Subgroup (F.K ≃ₐ[ℚ] F.K) where
 carrier:={1,bar F}
 one_mem':=by simp
 mul_mem':=by
  intro a b ha hb
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [bar_mul]
 inv_mem':=by
  intro a ha
  have h:(bar F)⁻¹=bar F:=inv_eq_of_mul_eq_one_right (bar_mul F)
  rcases (show a=1 ∨ a=bar F from ha) with rfl|rfl <;> simp [h]
abbrev base:=IntermediateField.fixedField (group F)
lemma qjQ (z:F.K):z∈base F ↔ F.conjHom z=z:=by
 rw [base,IntermediateField.mem_fixedField_iff]
 constructor
 ·intro h
  exact h (bar F) (by change bar F∈({1,bar F} : Set _); simp)
 intro h f hf
 rcases (show f=1 ∨ f=bar F from hf) with rfl|rfl
 ·rfl
 exact h
variable {F}
lemma dim (h:qv F):Module.finrank (base F) F.K=2:=by
 rw [base,IntermediateField.finrank_fixedField_eq_card,Nat.card_eq_two_iff]
 refine ⟨⟨bar F,show bar F=1 ∨ bar F=bar F from Or.inr rfl⟩,1,
  fun he=>h (congrArg Subtype.val he),Set.eq_univ_of_forall ?_⟩
 intro f
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Subtype.ext_iff]
 exact (show f.val=1 ∨ f.val=bar F from f.property).symm
lemma disc (h:qv F) :
  (NumberField.discr F.K).natAbs =
    Ideal.absNorm (differentIdeal (𝓞 (base F)) (𝓞 F.K)) *
      (NumberField.discr (base F)).natAbs^2:=by
 rw [←dim h]
 exact natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow _ _ _ _
lemma qrQ (h:qv F) (I:Ideal (𝓞 (base F))) :
  Ideal.absNorm (I.map (algebraMap (𝓞 (base F)) (𝓞 F.K)))=Ideal.absNorm I^2:=by
 rw [Ideal.absNorm_algebraMap,
  ←IsFractionRing.finrank_eq (𝓞 (base F)) (base F) _ F.K,dim h]
end qj
namespace qj
open scoped IntermediateField
variable {I₀:Ideal (𝓞 F.K)} {v₀:𝓞 F.K}
abbrev Lower (F:qb):=𝓞 (base F)
abbrev up (F:qb):=algebraMap (Lower F) (𝓞 F.K)
abbrev rise (F:qb):=algebraMap (base F) F.K
def qgu (F:qb):F.K ≃ₐ[base F] F.K:=
 AlgEquiv.ofRingEquiv (f:=(bar F).toRingEquiv) fun z=>(qjQ F _).mp z.property
lemma autos (h:qv F) :
  (univ:Finset (F.K ≃ₐ[base F] F.K)) = {1,qgu F} ∧
    (1:F.K ≃ₐ[base F] F.K)≠qgu F:=by
 have hn:(1:F.K ≃ₐ[base F] F.K)≠qgu F:=by
  intro he
  apply h
  exact AlgEquiv.ext fun x=>DFunLike.congr_fun he.symm x
 let:Algebra.IsQuadraticExtension (base F) F.K:=⟨dim h⟩
 refine ⟨(Finset.eq_of_subset_of_card_le (subset_univ _) ?_).symm,hn⟩
 rw [card_univ, ←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,dim h]
 simp [hn]
lemma trace (h:qv F) (x:F.K) :
  rise F (Algebra.trace (base F) F.K x)=x+F.conjHom x:=by
 let:Algebra.IsQuadraticExtension (base F) F.K:=⟨dim h⟩
 rw [rise,trace_eq_sum_automorphisms,(autos h).1,sum_pair (autos h).2]
 rfl
lemma qgZ (x:Lower F):(up F x:F.K)=rise F (x:base F):=by
 change algebraMap (𝓞 F.K) F.K (up F x)=rise F (algebraMap (Lower F) (base F) x)
 rw [up,rise,←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
lemma qwy (h:qv F) (x:𝓞 F.K) :
  up F (Algebra.intTrace (Lower F) (𝓞 F.K) x)=x+F.flip x:=by
 apply RingOfIntegers.ext
 rw [qgZ]
 change rise F (algebraMap (Lower F) (base F) _)=_
 rw [Algebra.algebraMap_intTrace (L:=F.K),trace h]
 rfl
def below (I:Ideal (𝓞 F.K)):=I.comap (up F)
abbrev above (A:Ideal (Lower F)):=A.map (up F)
lemma qeI (hi:I₀≠0):below I₀≠0:=by
 have hn:Ideal.absNorm I₀≠0:=by rwa [Ne,Ideal.absNorm_eq_zero_iff]
 have hm:(Ideal.absNorm I₀:Lower F)∈below I₀:=by
  rw [below,Ideal.mem_comap,map_natCast]
  exact Ideal.absNorm_mem _
 intro he
 rw [he,Ideal.zero_eq_bot,Ideal.mem_bot] at hm
 exact (Nat.cast_ne_zero.mpr hn) hm
section Tower
variable {k₀ L:Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L] [Algebra k₀ L] {c:𝓞 k₀}
lemma qvm {A₀:Ideal (𝓞 k₀)} (ha:A₀≠0) :
  ∃ c:𝓞 k₀,c≠0 ∧ ∃ B₀:Ideal (𝓞 k₀),B₀≠0∧A₀*B₀=qi c:=by
 have hc:(Ideal.absNorm A₀:𝓞 k₀)≠0:=
  Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ha)
 obtain ⟨B₀,hB⟩:=Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem A₀)
 exact ⟨_,hc,B₀,right_ne_zero_of_mul (show A₀*B₀≠0 by rw [←hB]; exact qY.mpr hc),hB.symm⟩
set_option maxHeartbeats 1800000 in
lemma qoD {I:Ideal (𝓞 L)} {A₀:Ideal (𝓞 k₀)} (ha:A₀≠0)
  (ht : ∀ x∈I,(Algebra.intTrace (𝓞 k₀) (𝓞 L)) x∈A₀) :
  A₀.map (algebraMap (𝓞 k₀) (𝓞 L)) ∣ differentIdeal (𝓞 k₀) (𝓞 L)*I:=by
 obtain ⟨c,hc,B₀,hb,he⟩:=qvm ha
 have hb':B₀.map (algebraMap (𝓞 k₀) (𝓞 L))≠0:=mt
  (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp hb
 rw [←mul_dvd_mul_iff_left hb', ←Ideal.map_mul,mul_comm B₀ A₀,he,
  qh.qi,Ideal.map_span,Set.image_singleton,Ideal.dvd_iff_le,←mul_assoc,
  mul_comm (Ideal.map _ _),mul_assoc]
 apply Ideal.mul_le.mpr
 intro w hw
 have h:B₀.map (algebraMap (𝓞 k₀) (𝓞 L))*I≤(Ideal.span {(algebraMap (𝓞 k₀) (𝓞 L)) c}).colon {w}:=by
  apply qmc
  intro b hb x hx
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm,Ideal.mem_span_singleton]
  refine qwx hc ?_ hw
  intro y
  rw [mul_assoc, ←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rw [←Ideal.mem_span_singleton, ←show A₀*B₀=Ideal.span {c} from he]
  exact Ideal.mul_mem_mul (ht _ (Ideal.mul_mem_right _ _ hx)) hb
 intro y hy
 rw [mul_comm]
 exact Submodule.mem_colon_singleton.mp (h hy)
end Tower
def overlap (z:𝓞 F.K):=qi z ⊔ qi (F.flip z)
def ve (F:qb):=differentIdeal (Lower F) (𝓞 F.K)
lemma qcs (F:qb):ve F≠0:=differentIdeal_ne_bot
lemma qcM (hv:v₀≠0):overlap v₀≠0:=by
 intro h
 apply qY.mpr hv
 exact le_bot_iff.mp ((le_sup_left:qi v₀≤ overlap v₀).trans_eq h)
lemma qsM (v₀:𝓞 F.K):Ideal.map F.flip (overlap v₀)=overlap v₀:=by
 simp only [overlap,Ideal.map_sup,qh.qi,Ideal.map_span,Set.image_singleton,
  F.qdx v₀,sup_comm]
lemma qpz (h:qv F) (hv:v₀≠0) :
  ∃ J:Ideal (𝓞 F.K),J ∣ ve F∧overlap v₀*J=above (below (overlap v₀)):=by
 have hi:=qcM hv
 have hd:above (below (overlap v₀)) ∣ ve F*overlap v₀:=by
  apply qoD (qeI hi)
  intro x hx
  rw [below,Ideal.mem_comap,qwy h]
  apply Ideal.add_mem _ hx
  exact (qsM v₀) ▸ Ideal.mem_map_of_mem F.flip hx
 have hd':overlap v₀ ∣ above (below (overlap v₀)):=
  Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr le_rfl)
 obtain ⟨J,hJ⟩:=hd'
 rw [hJ,mul_comm (ve F),mul_dvd_mul_iff_left hi] at hd
 exact ⟨J,hd,hJ.symm⟩
end qj
namespace qj
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J':Ideal (𝓞 L₀)} {v₁ w₁:𝓞 L₀}
def logN (I:Ideal (𝓞 L₀)):=log (Ideal.absNorm I)
def delta (K:Type) [Field K] [NumberField K]:=log |(NumberField.discr K:ℝ)|
def deg (K:Type) [Field K] [NumberField K]:ℝ:=Module.finrank ℚ K
lemma vq (hi:I≠0):exp (logN I)=Ideal.absNorm I:=
 exp_log (by exact_mod_cast Nat.pos_of_ne_zero (qaA hi))
lemma qfP (hi:I≠0):0≤ logN I:=
 log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (qaA hi))
lemma qaX (hi:I≠0) (hj:J'≠0):logN (I*J')=logN I+logN J':=by
 apply exp_injective
 rw [vq (mul_ne_zero hi hj),exp_add,vq hi,vq hj,map_mul,Nat.cast_mul]
lemma qbE (K:Type) [Field K] [NumberField K]:exp (delta K) = |(NumberField.discr K:ℝ)|:=
 exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
lemma jC (K:Type) [Field K] [NumberField K]:0 < deg K:=by
 unfold deg
 exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
def frac (hi:I≠0):(FractionalIdeal (𝓞 L₀)⁰ L₀)ˣ:=
 Units.mk0 I (FractionalIdeal.coeIdeal_ne_zero.mpr hi)
set_option maxHeartbeats 1800000 in
lemma qsg (hi:I≠0) :
  (minkowskiBound L₀ (frac hi)).toReal < exp (logN I+delta L₀/2+2*deg L₀):=by
 have hv:=covolume_idealLattice L₀ (frac hi)
 rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice _ _),
  MeasureTheory.measureReal_def] at hv
 have hf:FractionalIdeal.absNorm (frac hi).val=(Ideal.absNorm I:ℚ):=
  FractionalIdeal.coeIdeal_absNorm _
 rw [hf,Rat.cast_natCast] at hv
 rw [minkowskiBound,ENNReal.toReal_mul,ENNReal.toReal_pow,mixedEmbedding.finrank,
  ENNReal.toReal_ofNat,hv,exp_add,exp_add,vq hi,exp_half,qbE]
 have h1:=Nat.pos_of_ne_zero (qaA hi)
 have h2:=abs_pos.mpr (Int.cast_ne_zero (α:=ℝ) |>.mpr (discr_ne_zero L₀))
 refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ?_ (by positivity) (by positivity)
 ·apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
 have hp:=jC L₀
 have he:(2:ℝ)^Module.finrank ℚ L₀≤ exp (deg L₀):=by
  refine (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1] :
    (2:ℝ)≤ exp 1) _).trans_eq ?_
  rw [←exp_nat_mul,mul_one]; rfl
 exact he.trans_lt (exp_lt_exp.mpr (by linarith))
set_option maxHeartbeats 1800000 in
lemma qli (hi:I≠0) (f:InfinitePlace L₀→ℝ)
  (hs:logN I+delta L₀/2+2*deg L₀ ≤ ∑ w,(w.mult:ℝ)*f w) :
  ∃ y∈I,y≠0 ∧ ∀ w:InfinitePlace L₀,w (y:L₀)≤ exp (f w):=by
 let g (w:InfinitePlace L₀):ℝ≥0:=⟨exp (f w),(exp_pos _).le⟩
 have hv:minkowskiBound L₀ (frac hi) < MeasureTheory.volume (convexBodyLT L₀ g):=by
  rw [convexBodyLT_volume]
  have he:(1:ℝ≥0∞)≤ convexBodyLTFactor L₀:=by
    exact_mod_cast one_le_convexBodyLTFactor L₀
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by simp) he)
  rw [←ENNReal.toReal_lt_toReal (minkowskiBound_lt_top _ _).ne ENNReal.coe_ne_top,
    ENNReal.coe_toReal,NNReal.coe_prod]
  refine (qsg hi).trans_le ((exp_le_exp.mpr hs).trans_eq ?_)
  rw [exp_sum]
  exact prod_congr rfl fun w _=>by rw [exp_nat_mul,NNReal.coe_pow]; rfl
 obtain ⟨u,hu,h₀,h⟩:=exists_ne_zero_mem_ideal_lt L₀ (frac hi) hv
 obtain ⟨y,hy,rfl⟩:=(FractionalIdeal.mem_coeIdeal (𝓞 L₀)⁰ (I:=I)).mp hu
 exact ⟨y,hy,fun e=>h₀ (by rw [e,map_zero]),fun w=>(h w).le⟩
def ell (σ:L₀ →+* ℂ) (x:𝓞 L₀):=log ‖emb σ x‖
lemma vW (σ:L₀ →+* ℂ) (hv:v₁≠0):0 < ‖emb σ v₁‖:=
 norm_pos_iff.mpr (fun e=>hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
  (e.trans (map_zero (emb σ)).symm)))
lemma qip (σ:L₀ →+* ℂ) (hv:v₁≠0) (hw:w₁≠0) :
  ell σ (v₁*w₁)=ell σ v₁+ell σ w₁:=by
 rw [ell,map_mul,norm_mul,log_mul (vW σ hv).ne' (vW σ hw).ne']
 rfl
lemma qdu (hv:v₁≠0) : ∑ σ:L₀ →+* ℂ,ell σ v₁=logN (qi v₁):=by
 rw [logN,qaw,log_prod (fun σ _=>(vW σ hv).ne')]
 rfl
set_option maxHeartbeats 1800000 in
lemma quJ (hi:I≠0) (x:L₀) (hx:x≠0)
  (hX:log (↑|(Algebra.norm ℚ) x|:ℝ)=X) :
  ∃ y∈I,y≠0 ∧ ∀ σ:L₀ →+* ℂ,
    (2*ell σ y+log ‖σ x‖)*deg L₀≤2*logN I+delta L₀+4*deg L₀+X:=by
 let R:=2*logN I+delta L₀+4*deg L₀+X
 let f (w:InfinitePlace L₀):=(R/deg L₀ - log (w x))/2
 have hd:=jC L₀
 have hsum : ∑ w:InfinitePlace L₀,(w.mult:ℝ)=deg L₀:=by
  rw [←Nat.cast_sum,InfinitePlace.sum_mult_eq]; rfl
 have hs:logN I+delta L₀/2+2*deg L₀ ≤ ∑ w,(w.mult:ℝ)*f w:=by
  simp only [f,←mul_div_assoc,mul_sub,←sum_div,sum_sub_distrib,
    ←Finset.sum_mul,hsum,qss x hx,hX,mul_div_cancel_left₀ _ hd.ne']
  dsimp [R]
  linarith
 obtain ⟨y,hy,h₀,h⟩:=qli hi f hs
 refine ⟨y,hy,h₀,fun σ => ?_⟩
 have h₁:ell σ y≤(R/deg L₀ - log ‖σ x‖)/2:=
  (log_le_iff_le_exp (vW σ h₀)).mpr (h (InfinitePlace.mk σ))
 exact (le_div_iff₀ hd).mp (by change _≤ R/deg L₀; linarith only [h₁])
end qj
namespace qj
open scoped IntermediateField
variable {I₀:Ideal (𝓞 F.K)} {v₀:𝓞 F.K}
lemma qih (h:qv F):deg (base F)*2=(F.degree:ℝ):=by
 have ht:=Module.finrank_mul_finrank ℚ (base F) F.K
 rw [dim h] at ht
 unfold deg qb.degree
 exact_mod_cast ht
lemma qrr (x:𝓞 L₀) :
  log (↑|(Algebra.norm ℚ) (x:L₀)|:ℝ)=logN (qi x):=by
 rw [←Algebra.coe_norm_int,logN,qh.qi,Ideal.absNorm_span_singleton]
 simp
lemma qsq (z:𝓞 F.K) :
  logN (qi (F.flip z))=logN (qi z):=by
 have h:qi (F.flip z)=Ideal.map F.flip (qi z):=by
  simp only [qh.qi,Ideal.map_span,Set.image_singleton]
 rw [h,logN,qjK]; rfl
lemma qrs {x y:𝓞 L₀} (hx:x≠0) (hy:y≠0) :
  logN (qi (x*y))=logN (qi x)+logN (qi y):=by
 rw [←qaX (qY.mpr hx) (qY.mpr hy)]
 simp only [qh.qi,Ideal.span_singleton_mul_span_singleton]
lemma vX (hz:v₀≠0):F.flip v₀≠0:=F.flip.map_ne_zero_iff.mpr hz
lemma qlJ (y:Lower F):F.flip (up F y)=up F y:=by
 apply RingOfIntegers.ext
 change F.conjHom (up F y:F.K)=_
 rw [qgZ]
 exact (qjQ F _).mp (y:base F).property
lemma up_nz {y:Lower F} (hy:y≠0):up F y≠0:=
 fun e=>hy (FaithfulSMul.algebraMap_injective _ _ (e.trans (map_zero (up F)).symm))
def drift (σ:F.K →+* ℂ) (z:𝓞 F.K):=
 (ell σ z+ell σ (F.flip z))*F.degree/2 - logN (qi z)
lemma qfl {x y:𝓞 F.K} (hx:x≠0) (hy:y≠0) (σ:F.K →+* ℂ) :
  drift σ (x*y)=drift σ x+drift σ y:=by
 unfold drift
 rw [qip σ hx hy,map_mul,qip σ (vX hx) (vX hy),qrs hx hy]
 ring
lemma qik (hz:v₀≠0) : ∑ σ,drift σ v₀=0:=by
 unfold drift
 rw [sum_sub_distrib,←sum_div, ←sum_mul,sum_add_distrib,qdu hz,
  qdu (vX hz),qsq,sum_const,nsmul_eq_mul,card_univ,Embeddings.card,
  ←qb.degree]
 ring
lemma qij (F:qb) (hn:n≠0) (σ:F.K →+* ℂ) :
  drift σ n=0:=by
 have hh:(n:𝓞 F.K)≠0:=Nat.cast_ne_zero.mpr hn
 rw [drift,map_natCast, ←qdu hh]
 simp only [ell,map_natCast,Complex.norm_natCast,sum_const,card_univ,Embeddings.card,
  nsmul_eq_mul,qb.degree]
 ring
lemma qrl (h:qv F) {A₀:Ideal (Lower F)} (ha:A₀≠0) :
  logN (above A₀)=2*logN A₀:=by
 rw [logN,above,up,qrQ h,Nat.cast_pow,log_pow]
 norm_num [logN]
lemma qrm (h:qv F) {y:Lower F} (hy:y≠0) :
  logN (qi (up F y))=2*logN (qi y):=by
 rw [←qrl h (qY.mpr hy)]
 simp only [above,qh.qi,Ideal.map_span,Set.image_singleton]
lemma qsp (h:qv F) (z:𝓞 F.K) :
  rise F (Algebra.norm (base F) (z:F.K))=(z:F.K)*(F.flip z:F.K):=by
 let:Algebra.IsQuadraticExtension (base F) F.K:=⟨dim h⟩
 rw [rise,Algebra.norm_eq_prod_automorphisms,(autos h).1,prod_pair (autos h).2]
 rfl
def lowerEmb (σ:F.K →+* ℂ):=σ.comp (rise F)
lemma qrt (h:qv F) (hz:v₀≠0) (σ:F.K →+* ℂ) :
  log ‖lowerEmb σ (Algebra.norm (base F) (v₀:F.K))‖ =
    ell σ v₀+ell σ (F.flip v₀):=by
 rw [lowerEmb,RingHom.comp_apply,qsp h,map_mul,norm_mul]
 exact log_mul (vW σ hz).ne' (vW σ (vX hz)).ne'
lemma qro (σ:F.K →+* ℂ) (y:Lower F) :
  ell (lowerEmb σ) y=ell σ (up F y):=by
 change log ‖σ (rise F (y:base F))‖ = log ‖σ (up F y:F.K)‖
 rw [qgZ]
lemma qnn (h:qv F) (hz:v₀≠0) {B₀:Ideal (Lower F)} (hb:B₀≠0) :
  ∃ y:Lower F,y≠0 ∧ ∃ A₀:Ideal (Lower F),A₀≠0∧qi y=B₀*A₀ ∧
    ∀ σ,drift σ v₀+drift σ (up F y)+2*logN A₀≤ delta (base F)+2*F.degree:=by
 have hn:(v₀:F.K)≠0:=fun he=>hz (RingOfIntegers.ext he)
 have hnn:=(Algebra.norm_ne_zero_iff (R:=base F)).mpr hn
 obtain ⟨y,hy,hy₀,hs⟩:=quJ hb _ hnn (X:=logN (qi v₀))
  (by rw [Algebra.norm_norm,qrr])
 obtain ⟨A₀,ha⟩:=Ideal.dvd_span_singleton.mpr hy
 change qi y=B₀*A₀ at ha
 have ha₀:=right_ne_zero_of_mul (ha ▸ qY.mpr hy₀:B₀*A₀≠0)
 refine ⟨y,hy₀,A₀,ha₀,ha,fun σ => ?_⟩
 specialize hs (lowerEmb σ)
 rw [qro,qrt h hz] at hs
 unfold drift
 rw [qlJ,qrm h hy₀,ha,qaX hb ha₀, ←qih h]
 linarith only [hs]
def pad (J:Ideal (𝓞 L₀)):=Classical.choose (Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem J))
lemma qgf (J:Ideal (𝓞 L₀)):J*pad J=qi (Ideal.absNorm J:𝓞 L₀):=
 (Classical.choose_spec (Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem J))).symm
lemma qsO {J:Ideal (𝓞 L₀)} (hj:J≠0):pad J≠0:=
 right_ne_zero_of_mul (show J*pad J≠0 by
  rw [qgf]; exact qY.mpr (Nat.cast_ne_zero.mpr (qaA hj)))
def Spins (z:𝓞 F.K) (u:ℂ):Prop:=F.evalC z=u*F.evalC (F.flip z)
lemma Spins.adjust {w:𝓞 F.K} {y:Lower F} (h:Spins v₀ u) (hn:n≠0)
  (hw:(n:𝓞 F.K)*w=v₀*up F y*m):Spins w u:=by
 unfold Spins at *
 apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn:(n:ℂ)≠0)
 rw [←map_natCast F.evalC, ←map_mul,hw,mul_left_comm,←map_mul,←map_natCast F.flip n,
  ←map_mul F.flip,hw,map_mul F.flip,map_mul F.flip,qlJ,map_natCast]
 simp only [map_mul,h,mul_assoc]
lemma qrJ {A₀:Ideal (Lower F)} :
  above A₀*above (pad A₀)=qi (Ideal.absNorm A₀:𝓞 F.K):=by
 rw [above,above,←Ideal.map_mul,qgf,qh.qi,Ideal.map_span,
  Set.image_singleton,map_natCast]
 rfl
lemma qmi {y:Lower F} {A₀:Ideal (Lower F)} {J M₀:Ideal (𝓞 F.K)}
  (hJ:overlap v₀*J=above (below (overlap v₀)))
  (hy:qi y=pad (below (overlap v₀))*A₀)
  (hv:qi v₀=overlap v₀*M₀) :
  qi (v₀*up F y*(Ideal.absNorm J:𝓞 F.K)) =
    qi (Ideal.absNorm (below (overlap v₀)):𝓞 F.K)*(M₀*above A₀*pad J):=by
 have hu:qi (up F y)=above (qi y):=by
  simp only [above,qh.qi,Ideal.map_span,Set.image_singleton]
 have hp (x y:𝓞 F.K):qi (x*y)=qi x*qi y:=
  (Ideal.span_singleton_mul_span_singleton _ _).symm
 rw [hp,hp,hv,hu,hy,←qgf,←qrJ,←hJ]
 rw [above,Ideal.map_mul]
 unfold above
 ac_rfl
lemma extract {v:𝓞 L₀} {I:Ideal (𝓞 L₀)} (hn:n≠0) (hv:v≠0)
  (he:qi v=qi (n:𝓞 L₀)*I) :
  ∃ w:𝓞 L₀,w≠0∧(n:𝓞 L₀)*w=v∧qi w=I:=by
 have h:(n:𝓞 L₀) ∣ v:=Ideal.mem_span_singleton.mp (Ideal.dvd_span_singleton.mp ⟨I,he⟩)
 obtain ⟨w,rfl⟩:=h
 refine ⟨w,right_ne_zero_of_mul hv,rfl,?_⟩
 apply mul_left_cancel₀ (qY.mpr (Nat.cast_ne_zero.mpr hn):qi (n:𝓞 L₀)≠0)
 rw [←he,qh.qi,qh.qi,Ideal.span_singleton_mul_span_singleton]
 rfl
def loss (F:qb):=delta (base F)+2*F.degree
lemma qbL (h:qv F) :
  0≤ loss F∧loss F≤ delta F.K/2+2*F.degree:=by
 have he:delta F.K=logN (ve F)+2*delta (base F):=by
  apply exp_injective
  rw [qbE,exp_add,vq (qcs F),two_mul,exp_add,qbE,←sq]
  have ht:=congrArg (Nat.cast (R:=ℝ)) (disc h)
  simpa [ve] using ht
 unfold loss
 exact ⟨add_nonneg (qC.vC _) (by positivity),
  by linarith only [he,qfP (qcs F)]⟩
set_option maxHeartbeats 1800000 in
lemma down (h:qv F) (hz:v₀≠0) (hs:Spins v₀ u)
  (hm:qi v₀=overlap v₀*I₀) :
  ∃ (J:Ideal (𝓞 F.K)) (A₀:Ideal (Lower F)) (w:𝓞 F.K),
    J ∣ ve F∧A₀≠0∧w≠0∧Spins w u ∧
    qi w=I₀*above A₀*pad J ∧
    ∀ σ,drift σ w+2*logN A₀≤ loss F:=by
 obtain ⟨J,hJ,he⟩:=qpz h hz
 have hn:=qaA (qeI (qcM hz))
 have hn':(Ideal.absNorm (below (overlap v₀)):𝓞 F.K)≠0:=Nat.cast_ne_zero.mpr hn
 have ht:=qaA (ne_zero_of_dvd_ne_zero (qcs F) hJ)
 have ht':(Ideal.absNorm J:𝓞 F.K)≠0:=Nat.cast_ne_zero.mpr ht
 obtain ⟨y,hy,A₀,ha,hy',hb⟩:=qnn h hz (qsO (qeI (qcM hz)))
 have huv:=mul_ne_zero hz (up_nz hy)
 obtain ⟨w,hw,hw',hwI⟩:=extract hn (mul_ne_zero huv ht') (qmi he hy' hm)
 refine ⟨J,A₀,w,hJ,ha,hw,hs.adjust hn hw',hwI,fun σ => ?_⟩
 have hp:=congrArg (drift σ) hw'
 rw [qfl hn' hw,qij _ hn,qfl huv ht',qfl hz (up_nz hy),
  qij _ ht,zero_add,add_zero] at hp
 rw [hp]
 exact hb σ
namespace qQ
variable {M₀:Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀:Finset M₀} {A₀:Submodule ℤ M₀} {b₀:Module.Basis ι ℤ M₀} {x₀ y₀:M₀} {v₀:ι→ M₀}
def jg (S₀:Finset M₀):=Submodule.span ℤ (S₀:Set M₀)
def qgV (S₀:Finset M₀) (x:S₀):jg S₀:=
 ⟨x.val,Submodule.subset_span x.property⟩
lemma spans (S₀:Finset M₀) :
  Submodule.span ℤ (Set.range (qgV S₀)) = ⊤:=by
 apply Submodule.map_injective_of_injective (jg S₀).subtype_injective
 rw [Submodule.map_subtype_top,Submodule.map_span,←Set.range_comp]
 change Submodule.span ℤ (Set.range (Subtype.val:S₀→ M₀))=_
 rw [Subtype.range_val]
 rfl
set_option maxHeartbeats 1800000 in
lemma qpn (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (jg S₀)=Module.finrank ℤ M₀) :
  ∃ v:ι→ S₀,b₀.det (fun i=>(v i).val)≠0:=by
 by_contra! h
 let N:=jg S₀
 have he:Module.finrank ℤ N=Fintype.card ι:=hg.trans (Module.finrank_eq_card_basis b₀)
 let bN:=(Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
 let c:=b₀.det.toMultilinearMap.compLinearMap (M₁:=fun _=>N) (fun _=>N.subtype)
 have hz:c=0:=MultilinearMap.ext_of_span_eq_top
  (γ:=fun _:ι=>S₀) (g:=fun {_} => qgV S₀) (fun _=>spans S₀) h
 have hf:=congrArg (fun f:MultilinearMap ℤ (fun _:ι=>N) ℤ=>f bN) hz
 change b₀.det (Subtype.val ∘ bN)=0 at hf
 let:=N.finiteQuotientOfFreeOfRankEq hg
 have hn:0 < Nat.card (M₀ ⧸ N):=Nat.card_pos
 rw [←Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
 exact (lt_irrefl _ hn)
lemma qjP (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (jg S₀)=Module.finrank ℤ M₀) :
  ∃ v:ι→ M₀,(∀ i,v i∈S₀)∧b₀.det v≠0 ∧
    ∀ i, ∀ x∈S₀, |b₀.det (Function.update v i x)| ≤ |b₀.det v|:=by
 obtain ⟨v,hv⟩:=qpn b₀ hg
 obtain ⟨w,_,hw⟩:=exists_max_image (univ:Finset (ι→ S₀))
  (fun v => |b₀.det (fun i=>(v i).val)|) ⟨v,mem_univ _⟩
 refine ⟨fun i=>(w i).val,fun i=>(w i).property,abs_pos.mp ?_,fun i x hx => ?_⟩
 ·exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
 have he:Function.update (fun i=>(w i).val) i x =
    fun j=>(Function.update w i ⟨x,hx⟩ j).val:=by
  ext j
  by_cases h:j=i <;> simp [h]
 rw [he]
 exact hw _ (mem_univ _)
def triple (v:ι→ M₀) (i:ι):=(3:ℤ) • v i
lemma qlH (b₀:Module.Basis ι ℤ M₀) (v:ι→ M₀) :
  b₀.det (triple v)=3^Fintype.card ι*b₀.det v:=by
 unfold triple
 rw [AlternatingMap.map_smul_univ _ (fun _=>(3:ℤ)),
  prod_const,card_univ,smul_eq_mul]
lemma quM (hb:b₀.det v₀≠0)
  (h : ∀ i, ∀ x∈S₀, |b₀.det (Function.update v₀ i x)| ≤ |b₀.det v₀|)
  (hx:x₀∈S₀) (hy:y₀∈S₀)
  (hd:x₀-y₀∈Submodule.span ℤ (Set.range (triple v₀))) :
  x₀=y₀:=by
 obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
 simp only [triple,smul_smul] at hc
 have hz (i:ι):c i=0:=by
  have he:=coord b₀ v₀ (fun j=>c j*3) i
  rw [hc,AlternatingMap.map_update_sub] at he
  have hu:=(abs_sub _ _).trans (add_le_add (h i x₀ hx) (h i y₀ hy))
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℤ)≤3)] at hu
  by_contra hn
  nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
 apply sub_eq_zero.mp
 simpa [hz] using hc.symm
lemma qkm (b₀:Module.Basis ι ℤ M₀)
  (hg:Module.finrank ℤ (jg S₀)=Module.finrank ℤ M₀)
  (ha : ∀ x∈S₀,x∈A₀) :
  ∃ v:ι→ M₀,(∀ i,v i∈S₀) ∧
    S₀.card*A₀.toAddSubgroup.index≤3^Fintype.card ι*(b₀.det v).natAbs:=by
 obtain ⟨v,hv,hb,h⟩:=qjP b₀ hg
 have:b₀.det (triple v)≠0:=by rw [qlH]; exact mul_ne_zero (by positivity) hb
 have hn:Submodule.span ℤ (Set.range (triple v))≤ A₀:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact A₀.smul_mem _ (ha _ (hv i))
 have hi:=qjc this
 have he:=qom hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
  (fun _ hx _ hy=>quM hb h hx hy)
 rw [hi,qlH,Int.natAbs_mul,Int.natAbs_pow] at he
 exact ⟨v,hv,he⟩
set_option maxHeartbeats 1800000 in
lemma qkn (hm:1≤ m) (hg:Module.finrank ℤ (jg S₀) < Module.finrank ℤ M₀)
  (ha : ∀ x∈S₀,x∈A₀)
  (he : ∀ x∈S₀, ∀ y∈S₀, ∀ z∈A₀,x-y=m • z→ x=y) :
  S₀.card≤ m^(Module.finrank ℤ M₀-1):=by
 let H:=jg S₀
 have hl:H≤ A₀:=Submodule.span_le.mpr (fun x hx=>ha _ hx)
 let K:AddSubgroup H:=(nsmulAddMonoidHom m).range
 have hk:K.index=m^Module.finrank ℤ H:=AddSubgroup.index_range_nsmul _ _
 have hn:K.index≠0:=hk.symm ▸ pow_ne_zero _ (Nat.ne_of_gt hm)
 let:=Nat.finite_of_card_ne_zero (α:=H ⧸ K) hn
 have hi:Function.Injective (fun x:S₀=>(↑(qgV S₀ x):H ⧸ K)):=by
  intro x y h
  obtain ⟨z,hz⟩:=QuotientAddGroup.eq_iff_sub_mem.mp h
  apply Subtype.ext
  apply he _ x.property _ y.property z.val (hl z.property)
  exact congrArg Subtype.val hz.symm
 have he':=Nat.card_le_card_of_injective _ hi
 rw [Nat.card_eq_fintype_card (α:=S₀),Fintype.card_coe] at he'
 exact (show S₀.card≤ K.index from he').trans (hk.le.trans
  (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))
end qQ
namespace qQ
abbrev Id (K:Type) [Field K]:=K →+* ℂ
def vD (K:Type) [Field K] [NumberField K] :
  Module.Basis (Id K) ℤ (𝓞 K):=
 (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
  rw [←Module.finrank_eq_card_basis (RingOfIntegers.basis K),
    RingOfIntegers.rank,Embeddings.card]))
def cols (v:Id L₀→𝓞 L₀):Matrix (Id L₀) (Id L₀) ℂ:=
 Matrix.of fun i σ=>emb σ (v i)
lemma qcn (v:Id L₀→𝓞 L₀) :
  ‖(cols v).det‖ = ((vD L₀).det v).natAbs*exp (delta L₀/2):=by
 have ht:=Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
  (fun i=>(v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
 have hc:=Algebra.discr_of_matrix_vecMul (vD L₀) ((vD L₀).toMatrix v)
 rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,←Module.Basis.det_apply] at hc
 rw [←qoI,hc] at ht
 have hh:(cols v).det^2=(((vD L₀).det v:ℂ)^2*(NumberField.discr L₀:ℂ)):=by
  simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
  exact ht.symm
 rw [←sq_eq_sq₀ (by positivity) (by positivity), ←norm_pow,hh,
  norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
  mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le,qbE]
 simp
end qQ
namespace qQ
variable {S₀:Finset (𝓞 L₀)} {I:Ideal (𝓞 L₀)} {f:Id L₀→ℝ}
set_option maxHeartbeats 1800000 in
lemma vp {v:Id L₀→𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
  ‖(cols v).det‖ ≤ exp (deg L₀^2 + ∑ σ,f σ):=by
 rw [Matrix.det_apply',exp_add,exp_sum]
 refine (norm_sum_le _ _).trans ?_
 calc
  _ ≤ ∑ _:Equiv.Perm (Id L₀), ∏ σ,exp (f σ):=by
    refine sum_le_sum fun σ _ => ?_
    have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1:=by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [norm_mul,hs,one_mul,norm_prod]
    exact prod_le_prod (fun _ _=>norm_nonneg _) fun i _=>h _ _
  _≤_:=by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Embeddings.card]
    gcongr
    refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
    rw [Nat.cast_pow]
    have hp:deg L₀≤ exp (deg L₀):=by linarith [add_one_le_exp (deg L₀)]
    exact (pow_le_pow_left₀ (jC L₀).le hp _).trans_eq (by rw [←exp_nat_mul,sq]; rfl)
def qbs (I:Ideal (𝓞 L₀)) (S₀:Finset (𝓞 L₀)) (f:Id L₀→ℝ):=
 ∀ x∈S₀,x∈I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)
set_option maxHeartbeats 1800000 in
lemma qmM (hi:I≠0) (hs:qbs I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (h:Module.finrank ℤ (jg S₀)=Module.finrank ℤ (𝓞 L₀)) :
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):=by
 obtain ⟨v,hv,hc⟩:=qkm (vD L₀) h (A₀:=I.restrictScalars ℤ)
  (fun x hx=>(hs _ hx).1)
 rw [Embeddings.card] at hc
 have hp:(S₀.card:ℝ)*Ideal.absNorm I ≤
    3^Module.finrank ℚ L₀*((vD L₀).det v).natAbs:=by
  rw [Ideal.absNorm_apply]
  exact_mod_cast hc
 have hb:=vp (v:=v) (fun i σ=>(hs _ (hv i)).2 σ)
 have h3:(3:ℝ)^Module.finrank ℚ L₀≤ exp (2*deg L₀):=by
  refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ)≤ exp 2 by
    linarith [add_one_le_exp 2]) _).trans_eq ?_
  rw [←exp_nat_mul,mul_comm]; rfl
 apply le_of_mul_le_mul_right _ (exp_pos (logN I))
 apply le_of_mul_le_mul_right _ (exp_pos (delta L₀/2))
 calc
  _≤3^Module.finrank ℚ L₀ * ‖(cols v).det‖:=by
    rw [qcn,←mul_assoc,vq hi]
    exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
  _≤ exp (2*deg L₀)*exp (deg L₀^2 + ∑ σ,f σ):=
    mul_le_mul h3 hb (norm_nonneg _) (exp_pos _).le
  _≤_:=by simp only [←exp_add,exp_le_exp]; linarith
lemma qsr {v:𝓞 L₀} (hv:v≠0) (hi:v∈I) :
  (Ideal.absNorm I:ℝ) ≤ ∏ σ:Id L₀, ‖emb σ v‖:=by
 rw [←qaw]
 apply Nat.cast_le.mpr
 exact Nat.le_of_dvd (qe.qbN hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))
set_option maxHeartbeats 1800000 in
lemma qla (hi:I≠0) (hs:qbs I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (hm:3*exp (X/deg L₀)≤ m) (x:𝓞 L₀) (h₁:x∈S₀) (y:𝓞 L₀) (h₂:y∈S₀)
  (z:𝓞 L₀) (hz:z∈I) (he:x-y=m • z):x=y:=by
 by_contra hne
 have hz':z≠0:=by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using he))
 have hu (σ:Id L₀):exp (X/deg L₀) * ‖emb σ z‖ < exp (f σ):=by
  have ht:=(norm_sub_le (emb σ x) (emb σ y)).trans
    (add_le_add ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
  rw [←map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hm (norm_nonneg (emb σ z)),exp_pos (f σ)]
 have ht:=prod_lt_prod_of_nonempty (s:=univ)
  (fun σ _=>mul_pos (exp_pos (X/deg L₀)) (vW σ hz')) (fun σ _=>hu σ) univ_nonempty
 rw [prod_mul_distrib,prod_const,card_univ,Embeddings.card,←exp_nat_mul,←exp_sum,
  show (Module.finrank ℚ L₀:ℝ)=deg L₀ from rfl,mul_div_cancel₀ _ (jC L₀).ne'] at ht
 have hh:=ht.trans_le (exp_le_exp.mpr hx)
 rw [exp_add,vq hi,mul_comm _ (exp X)] at hh
 exact hh.not_ge (mul_le_mul_of_nonneg_left (qsr hz' hz) (exp_pos _).le)
set_option maxHeartbeats 1800000 in
lemma qhy (hi:I≠0) (hs:qbs I S₀ f) (hx : ∑ σ,f σ≤ logN I+X)
  (hl:deg L₀*delta L₀/2≤ X) :
  (S₀.card:ℝ)≤ exp (X+deg L₀^2+2*deg L₀ - delta L₀/2):=by
 rcases (jg S₀).finrank_le.eq_or_lt with hh|hh
 ·exact qmM hi hs hx hh
 have hd:=jC L₀
 have hd':1≤ Module.finrank ℚ L₀:=Module.finrank_pos
 have hx':delta L₀/2≤ X/deg L₀:=(le_div_iff₀ hd).mpr (by linarith)
 have he:=one_le_exp (le_trans (div_nonneg (qC.vC L₀) (by norm_num)) hx')
 let m:=⌈3*exp (X/deg L₀)⌉₊
 have hm:3*exp (X/deg L₀)≤ m:=Nat.le_ceil _
 have hm':1≤ m:=by exact_mod_cast (show (1:ℝ)≤ m by linarith)
 have hk:(m:ℝ)≤ exp (2+X/deg L₀):=by
  have hu:(4:ℝ)≤ exp 2:=by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
  rw [exp_add]
  exact (Nat.ceil_lt_add_one (by positivity:0≤3*exp (X/deg L₀))).le.trans
    (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (X/deg L₀)).le])
 have hb:=qkn hm' hh (A₀:=I.restrictScalars ℤ) (fun x hx=>(hs _ hx).1)
  (qla hi hs hx hm)
 rw [RingOfIntegers.rank] at hb
 refine (Nat.cast_le.mpr hb).trans ?_
 rw [Nat.cast_pow]
 refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
 rw [←exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
 change (deg L₀-1)*(2+X/deg L₀)≤_
 linarith only [mul_div_cancel₀ X hd.ne',hx',sq_nonneg (deg L₀)]
end qQ
end qj
end qa.qe
end
section
open Finset NumberField
namespace qa.qh
variable {K:Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
lemma qgG {J:NZ K} {I:Ideal (𝓞 K)} (hd:I ∣ J.val) :
  (Ideal.absNorm I:ℝ)≤ sizeI J:=
 Nat.cast_le.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
  (map_dvd Ideal.absNorm hd))
lemma qfY (J:NZ K) (p:Place K) :
  (ord p J.val:ℝ)*Real.log (qd p)≤ Real.log (sizeI J):=by
 have hh:=qgG (J:=J) (pow_multiplicity_dvd p.asIdeal J.val)
 rw [map_pow,Nat.cast_pow] at hh
 rw [←Real.log_pow]
 exact Real.log_le_log (pow_pos (qO _) _) hh
lemma qkg {I J:Ideal (𝓞 K)} (hi:I≠0) (hj:J≠0) (h : ∀ p,ord p I=ord p J) :
  I=J:=by
 refine (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi).symm.trans
  (Eq.trans ?_ (Ideal.finprod_heightOneSpectrum_pow_multiplicity hj))
 exact finprod_congr (fun p=>congrArg (p.asIdeal ^ ·) (h p))
def large (J:NZ K) (Y:ℝ):=(places K (sizeI J)).filter
 (fun p=>Y < Real.log (qd p)∧p.asIdeal ∣ J.val)
lemma qaY {p:Place K} {J:NZ K} {Y:ℝ} :
  p∈large J Y ↔ Y < Real.log (qd p)∧p.asIdeal ∣ J.val:=by
 rw [large,mem_filter,qaZ]
 exact ⟨And.right,fun h=>⟨qgG h.2,h⟩⟩
lemma qnc {J:NZ K} {Y:ℝ} {m:ℕ} (hy:0 < Y)
  (h:Real.log (sizeI J)≤ m*Y):(large J Y).card≤ m:=by
 have hf:(large J Y).filter (fun p=>p.asIdeal ∣ J.val)=large J Y:=
  filter_true_of_mem (fun p hp=>(qaY.mp hp).2)
 have hh:=qlu J (large J Y)
 rw [hf] at hh
 have ha:=sum_le_sum (s:=large J Y) (fun p hp=>(qaY.mp hp).1.le)
 rw [sum_const,nsmul_eq_mul] at ha
 exact Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp ((ha.trans hh).trans h))
end qa.qh
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U A:Finset ℂ} {S:Finset qn} {g:qc} {x y p t z:ℂ} {s:qf} {c:qn} {C R J N X Y K:ℝ} {k n:ℕ} {F:qb}
variable {u v w:ℂ} {a b e h T:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
namespace qj
open scoped IntermediateField
variable {J₀:Ideal (𝓞 F.K)}
namespace qB
variable {P₀:Finset (Place L₀)} {p₀:Place L₀} {A₀:Finset (Ideal (𝓞 L₀))} {I J':Ideal (𝓞 L₀)}
def jj (P₀:Finset (Place L₀)) (I:Ideal (𝓞 L₀)):Prop:=
 I≠0 ∧ ∀ p:Place L₀,p.asIdeal ∣ I→ p∈P₀
lemma jj.vanish (hi:jj P₀ I) (hp:p₀ ∉ P₀) :
  ord p₀ I=0:=multiplicity_eq_zero.mpr (mt (hi.2 _) hp)
lemma jj.fact (hi:jj P₀ I) : ∏ p∈P₀,p.asIdeal^ord p I=I:=by
 refine Eq.trans (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi.1)
 intro p hp
 by_contra hn
 exact hp (by simp only [hi.vanish hn,pow_zero])
lemma jj.cost (hi:jj P₀ I) :
  logN I = ∑ p∈P₀,(ord p I:ℝ)*log (qd p):=by
 have he:=congrArg (fun J:Ideal (𝓞 L₀)=>(Ideal.absNorm J:ℝ)) hi.fact
 simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
 rw [logN,←he,log_prod]
 ·simp only [log_pow,qd]
 exact fun p _=>pow_ne_zero _ (qO p).ne'
lemma jj.restr (hi:jj P₀ I) (hj:jj P₀ J')
  (he : ∀ p∈P₀,ord p I=ord p J'):I=J':=by
 rw [←hi.fact,←hj.fact]
 exact prod_congr rfl fun p hp=>by rw [he p hp]
set_option maxHeartbeats 1800000 in
lemma euler (h : ∀ I∈A₀,jj P₀ I) (f:Place L₀→ℕ→ℝ)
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
def debt (a:ℝ) (p:Place L₀):=1/(exp (a*log (qd p))-1)
lemma qax (p:Place L₀):1/2≤ log (qd p):=
 (show 1/2≤ log (2:ℝ) by linarith [log_two_gt_d9]).trans
  (log_le_log (by norm_num) (qcX p))
lemma qiT (hs : ∀ I∈A₀,jj P₀ I) (ha:0 < a) :
  ∑ I∈A₀,exp (-a*logN I)≤ exp (∑ p∈P₀,debt a p):=by
 let f (p:Place L₀) (j:ℕ):=exp (-(a*log (qd p)))^j
 have hg : ∀ p∈P₀, ∀ k, ∑ i∈range k,f p i≤ exp (debt a p):=
  fun p _ k=>qpT (mul_pos ha (Real.log_pos (qab p))) k
 rw [exp_sum]
 refine le_trans ?_ (euler hs f (fun _ _=>pow_nonneg (exp_pos _).le _) _ hg)
 refine sum_le_sum fun I hI=>le_of_eq ?_
 rw [(hs I hI).cost,Finset.mul_sum,exp_sum]
 exact prod_congr rfl fun p _=>by unfold f; rw [←exp_nat_mul]; congr 1; ring
lemma qlE (hs : ∀ I∈A₀,jj P₀ I) (ha:0 < a)
  (hx : ∀ I∈A₀,logN I≤ X) :
  (A₀.card:ℝ)≤ exp (a*X + ∑ p∈P₀,debt a p):=by
 rw [exp_add]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (qiT hs ha) (exp_pos _).le)
 rw [Finset.mul_sum]
 calc
  _ = ∑ _∈A₀,(1:ℝ):=by simp
  _≤_:=sum_le_sum fun I hi=>by
    rw [←exp_add]
    exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (hx I hi) ha.le])
end qB
namespace qB
variable {P₀:Finset (Place L₀)} {A₀:Finset (Ideal (𝓞 L₀))} {I:Ideal (𝓞 L₀)}
open qa.qr
lemma qvj (h : ∀ p∈P₀,(prime p:ℝ)≤ X) (hx:0≤ X) :
  (P₀.card:ℝ)≤(X+2)*deg L₀:=by
 have ht:=(va.qcJ P₀).count (range (⌈X⌉₊+1))
 have he:P₀.filter (fun p=>prime p∈range (⌈X⌉₊+1))=P₀:=
  filter_true_of_mem fun p hp=>mem_range.mpr (Nat.lt_succ_of_le
    (Nat.cast_le (α:=ℝ) |>.mp ((h _ hp).trans (Nat.le_ceil X))))
 rw [he,card_range,Nat.cast_add,Nat.cast_one] at ht
 exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hx])
  (jC L₀).le)
lemma qqC (h : ∀ p∈P₀,Y≤ log (prime p)∧log (prime p)≤2*Y)
  (hy:0≤ Y) : ∑ p∈P₀,(prime p:ℝ)⁻¹≤4*deg L₀:=by
 refine (va.qcJ P₀).weight (jC L₀).le (one_le_exp hy)
  (fun p _=>natPrime p) fun p hp => ?_
 have h0:(0:ℝ) < prime p:=by exact_mod_cast (natPrime p).pos
 rw [sq,←exp_add,←two_mul]
 exact ⟨(le_log_iff_exp_le h0).mp (h p hp).1,(log_le_iff_le_exp h0).mp (h p hp).2⟩
lemma qvt (n:ℕ) (h : ∀ p∈P₀,log (prime p)≤(1/2)*2^n) :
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
    (qqC (Y:=(1/2)*2^n) ?_ (by positivity))
  intro p hp
  obtain ⟨hp,he⟩:=mem_filter.mp hp
  refine ⟨(lt_of_not_ge he).le,?_⟩
  rw [pow_succ] at h
  linarith [h p hp]
lemma qdY (hx:0≤ X) (h : ∀ p∈P₀,log (prime p)≤ X) :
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
 refine (qvt n (fun p hp=>(h p hp).trans he)).trans ?_
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_right (by linarith) (jC _).le
lemma jG (p:Place L₀):(0:ℝ) < prime p:=by exact_mod_cast (natPrime p).pos
lemma qad (p:Place L₀):(prime p:ℝ)≤ qd p:=
 Nat.cast_le.mpr (va.qdX p)
lemma qou (p:Place L₀):debt 1 p≤2*(prime p:ℝ)⁻¹:=by
 rw [debt,one_mul,exp_log (qO _),←div_eq_mul_inv,div_le_div_iff₀
  (sub_pos.mpr (qab _)) (jG p)]
 linarith only [qad p,qcX p]
def bonus (K:Type) [Field K] [NumberField K] (X:ℝ):=(24+16*log (X+1))*deg K
lemma qdB (hx:0≤ X) (h : ∀ I∈A₀,I≠0∧logN I≤ X) :
  (A₀.card:ℝ)≤ exp (X+bonus L₀ X):=by
 let B₀:=places L₀ (exp X)
 have hs (I) (hi:I∈A₀):jj B₀ I:=by
  obtain ⟨hne,ht⟩:=h I hi
  refine ⟨hne,fun p hp=>qaZ.mpr ?_⟩
  rw [←log_le_iff_le_exp (qO _)]
  exact (log_le_log (qO p) (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (qaA hne)) (map_dvd Ideal.absNorm hp)))).trans ht
 refine (qlE hs one_pos (fun I hi=>(h I hi).2)).trans (exp_le_exp.mpr ?_)
 rw [one_mul]
 apply add_le_add_right
 have ht:=qdY (P₀:=B₀) hx (fun p hp =>
  (log_le_iff_le_exp (jG p)).mpr ((qad p).trans (qaZ.mp hp)))
 refine (sum_le_sum (s:=B₀) (fun p _=>qou p)).trans ?_
 rw [←Finset.mul_sum,bonus]
 linarith only [ht]
end qB
namespace qB
variable {P₀:Finset (Place L₀)} {A₀:Finset (Ideal (𝓞 L₀))} {I:Ideal (𝓞 L₀)}
def overhead (K:Type) [Field K] [NumberField K]:=128*(exp 8192+2)*deg K
lemma qia (p:Place L₀):debt (1/64) p≤128:=by
 have ht:1/128≤ exp (1/64*log (qd p))-1:=by
  linarith only [qax p,add_one_le_exp (1/64*log (qd p))]
 rw [debt,div_le_iff₀ (by linarith only [ht]:0 < exp (1/64*log (qd p))-1)]
 linarith
lemma qoP (P₀:Finset (Place L₀)) :
  ∑ p∈P₀,debt (1/64) p≤ overhead L₀+(∑ p∈P₀,log (qd p))/64:=by
 let f (p:Place L₀):=log (qd p)≤8192
 rw [←sum_filter_add_sum_filter_not P₀ f (debt (1/64))]
 refine add_le_add ?_ ?_
 ·refine (sum_le_sum fun p _=>qia p).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht:=qvj (P₀:=P₀.filter f)
    (fun p hp=>(qad p).trans
      ((log_le_iff_le_exp (qO p)).mp (mem_filter.mp hp).2))
    (exp_pos 8192).le
  rw [overhead,mul_assoc,mul_comm _ (128:ℝ)]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)
 rw [Finset.sum_div]
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => ¬ f p) P₀)
  (fun p _ _=>by linarith [qax p]))
 refine sum_le_sum fun p hp => ?_
 have ht:8192 < log (qd p):=lt_of_not_ge (mem_filter.mp hp).2
 linarith only [ht,qia p]
lemma qoO (hi:I≠0) (h : ∀ J∈A₀,J ∣ I) :
  (A₀.card:ℝ)≤ exp (logN I/32+overhead L₀):=by
 let J₀:NZ L₀:=⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
 have hs (J) (hj:J∈A₀):jj (large J₀ 0) J:=
  ⟨ne_zero_of_dvd_ne_zero hi (h J hj),fun p hp=>qaY.mpr
    ⟨Real.log_pos (qab p),dvd_trans hp (h J hj)⟩⟩
 have hb (J) (hj:J∈A₀):logN J≤ logN I:=
  log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (qaA (hs J hj).1))
    (qgG (J:=J₀) (h J hj))
 refine (qlE hs (show (0:ℝ) < 1/64 by norm_num) hb).trans (exp_le_exp.mpr ?_)
 have ht:=qlu J₀ (large J₀ 0)
 rw [filter_true_of_mem (fun p hp=>(qaY.mp hp).2)] at ht
 change _≤ logN I at ht
 linarith only [ht,qoP (large J₀ 0)]
end qB
end qj
namespace qj
open scoped IntermediateField
variable {v₀:𝓞 F.K}
open qB
variable {A₀:Ideal (Lower F)} {B₀ C₀:Ideal (𝓞 F.K)} {w₀:𝓞 F.K}
lemma qdO (F:qb):(1:ℝ)≤ F.degree:=by exact_mod_cast F.qaR
lemma qii {t:ℝ} (hz:v₀≠0) (h : ∀ σ,drift σ v₀≤ t):0≤ t:=by
 have hh:=sum_le_sum (s:=univ) (fun σ _=>h σ)
 rw [qik hz,sum_const,nsmul_eq_mul,card_univ,Embeddings.card,←qb.degree] at hh
 exact nonneg_of_mul_nonneg_right hh (by linarith [qdO F])
lemma qoT (hz:v₀≠0) (h : ∀ σ,drift σ v₀≤ T) (σ:F.K →+* ℂ) :
  -(F.degree*T)≤ drift σ v₀:=by
 have ht:=qii hz h
 have he:=sum_le_sum (s:=univ.erase σ) (fun τ _=>h τ)
 rw [sum_const,nsmul_eq_mul] at he
 have hc:((univ.erase σ).card:ℝ)≤ F.degree:=by
  exact_mod_cast (card_le_card (erase_subset σ univ)).trans_eq
    (by rw [card_univ,Embeddings.card]; rfl)
 have hs:=sum_erase_add univ (fun τ=>drift τ v₀) (mem_univ σ)
 rw [qik hz] at hs
 linarith only [hs,he,mul_le_mul_of_nonneg_right hc ht]
lemma qbD (hv:v₀≠0):F.evalC v₀≠0:=
 fun h=>hv (F.qaT (h.trans (map_zero _).symm))
lemma Spins.inj (hv:v₀≠0) (h:Spins v₀ u) (h':Spins v₀ v):u=v:=
 mul_right_cancel₀ (qbD (vX hv)) (h.symm.trans h')
lemma Spins.raw (h:Spins v₀ u) (hu:u∈F.K) :
  (v₀:F.K)=pick F u*(F.flip v₀:F.K):=by
 apply F.K.subtype.injective
 change F.evalC v₀=_
 rw [map_mul]
 exact h.trans (by rw [show F.K.subtype (pick F u)=u from qD hu]; rfl)
lemma Spins.qjD (h:Spins v₀ u) (hv:v₀≠0) (hu:u∈F.K) (σ:F.K →+* ℂ) :
  ell σ v₀=logs F u σ+ell σ (F.flip v₀):=by
 have hn:u≠0:=by
  intro he
  exact qbD hv (h.trans (by rw [he,zero_mul]))
 change log ‖σ (v₀:F.K)‖ = _
 rw [h.raw hu,map_mul,norm_mul,log_mul
  (norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (jM hu hn))) (show ‖σ (F.flip v₀:F.K)‖ ≠ 0 from (vW σ (vX hv)).ne')]
 rfl
def qda (B₀:Ideal (𝓞 F.K)) (X b:ℝ) (u:ℂ):Prop:=
 u∈F.K ∧ ∃ (z:𝓞 F.K) (C₀:Ideal (𝓞 F.K)),
  z≠0∧Spins z u∧qi z=overlap z*(B₀*C₀)∧X-b≤ logN C₀∧logN C₀≤ X
def ambient (B₀:Ideal (𝓞 F.K)) (A₀:Ideal (Lower F)) (J:Ideal (𝓞 F.K)):=
 B₀*above A₀*pad J
structure qca (I:Ideal (𝓞 F.K)) (X b:ℝ) (u:ℂ) (w:𝓞 F.K):Prop where
 nz:w≠0
 spin:Spins w u
 field:u∈F.K
 mem:w∈I
 ne:I≠0
 upper:logN (qi w)≤ logN I+X
 lower:logN I+X - b≤ logN (qi w)
 bound : ∀ σ,drift σ w≤ loss F
set_option maxHeartbeats 1800000 in
lemma qda.reduce (hp:qda B₀ X b u) (h:qv F) :
  ∃ (J:Ideal (𝓞 F.K)) (A₀:Ideal (Lower F)) (w:𝓞 F.K),
    J ∣ ve F∧(A₀≠0∧logN A₀≤ loss F/2) ∧
      qca (ambient B₀ A₀ J) X b u w:=by
 obtain ⟨hu,z,C,hz,hs,he,hlo,hhi⟩:=hp
 obtain ⟨J,hJ,A,w,hw⟩ : ∃ J,J ∣ ve F ∧ ∃ A:Ideal (Lower F), ∃ w:𝓞 F.K,
    A≠0∧w≠0∧Spins w u∧qi w=B₀*C*above A*pad J ∧
    ∀ σ,drift σ w+2*logN A≤ loss F:=by
  obtain ⟨J,A,w,hJ,hw⟩:=down h hz hs he
  exact ⟨J,hJ,A,w,hw⟩
 obtain ⟨ha,hw,ht,hwI,hb⟩:=hw
 have hl:=qii (t:=loss F - 2*logN A) hw (fun σ=>le_sub_iff_add_le.mpr (hb σ))
 have heq:qi w=ambient B₀ A J*C:=by rw [hwI,ambient]; ac_rfl
 have hh:ambient B₀ A J*C≠0:=heq ▸ qY.mpr hw
 have hi:=left_ne_zero_of_mul hh
 have hn:logN (qi w)=logN (ambient B₀ A J)+logN C:=by
  rw [heq,qaX hi (right_ne_zero_of_mul hh)]
 exact ⟨J,A,w,hJ,⟨ha,by linarith⟩,hw,ht,hu,Ideal.dvd_span_singleton.mp ⟨C,heq⟩,hi,
  by linarith,by linarith,fun σ=>by linarith [hb σ,qfP ha]⟩
def kinds (v:𝓞 F.K) (σ:F.K →+* ℂ):=⌊drift σ v⌋
lemma qca.near (h:qca B₀ X b u v₀) (h':qca B₀ X b v w₀)
  (hk:kinds v₀=kinds w₀) (hl:logs F u σ≤ logs F v σ+b) (hb:0≤ b) :
  ell σ v₀≤ ell σ w₀+(1+2*b):=by
 have hf : ⌊drift σ v₀⌋ = ⌊drift σ w₀⌋:=congrFun hk σ
 have he:=Int.lt_floor_add_one (drift σ v₀)
 rw [hf] at he
 have hd:drift σ v₀≤ drift σ w₀+1:=by linarith [Int.floor_le (drift σ w₀)]
 unfold drift at hd
 have hn:=qdO F
 apply le_of_mul_le_mul_right _ (by linarith:0 < (F.degree:ℝ))
 linarith only [hd,hb,h.upper,h'.lower,hn,mul_le_mul_of_nonneg_right hn hb,
  congrArg (· * (F.degree:ℝ)) (h.spin.qjD h.nz h.field σ),
  congrArg (· * (F.degree:ℝ)) (h'.spin.qjD h'.nz h'.field σ),
  mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) F.degree)]
def expense (F:qb) (b:ℝ):=F.degree^2+(3+2*b)*F.degree
set_option maxHeartbeats 1800000 in
lemma slice {w:ℂ→𝓞 F.K} (hb:0≤ b) (hx:F.degree*delta F.K/2≤ X)
  (h : ∀ u∈U,qca B₀ X b u (w u))
  (hk : ∀ u∈U, ∀ v∈U,kinds (w u)=kinds (w v))
  (hl : ∀ u∈U, ∀ v∈U, ∀ σ,logs F u σ≤ logs F v σ+b) :
  (U.card:ℝ)≤ exp (X+expense F b - delta F.K/2):=by
 rcases U.eq_empty_or_nonempty with rfl|⟨v,hv⟩
 ·simp; positivity
 have hi:Set.InjOn w U:=by
  intro x hx y hy he
  exact (h x hx).spin.inj (h x hx).nz (he.symm ▸ (h y hy).spin)
 let f (σ:F.K →+* ℂ):=ell σ (w v)+(1+2*b)
 have hs:qQ.qbs B₀ (U.image w) f:=by
  intro z hz
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hz
  exact ⟨(h u hu).mem,fun σ=>(log_le_iff_le_exp (vW σ (h u hu).nz)).mp
    ((h u hu).near (h v hv) (hk _ hu _ hv) (hl _ hu _ hv σ) hb)⟩
 have he : ∑ σ,f σ≤ logN B₀+(X+F.degree*(1+2*b)):=by
  unfold f
  rw [sum_add_distrib,qdu (h v hv).nz,sum_const,nsmul_eq_mul,
    card_univ,Embeddings.card,←qb.degree]
  linarith [(h v hv).upper]
 have ho:=qQ.qhy (h v hv).ne hs he (by
  change (F.degree:ℝ)*delta F.K/2≤_
  exact hx.trans (le_add_of_nonneg_right (by positivity)))
 rw [card_image_of_injOn hi] at ho
 exact ho.trans_eq (by unfold deg expense qb.degree; congr 1; ring)
def tagCost (F:qb):=F.degree*(4+2*F.degree+log (delta F.K+1))
set_option maxHeartbeats 1800000 in
lemma qwa (h:qv F) :
  (2:ℝ)*⌈F.degree*loss F+1⌉₊+1≤ exp (4+2*F.degree+log (delta F.K+1)):=by
 obtain ⟨hl,hu⟩:=qbL h
 have hd:=qdO F
 have hh:0≤ delta F.K:=qC.vC _
 have ht:=Nat.ceil_lt_add_one (by positivity:0≤ F.degree*loss F+1)
 have he:(16:ℝ)≤ exp 4:=by
  have hf:=pow_le_pow_left₀ (by norm_num)
    (show (2:ℝ)≤ exp 1 by linarith [add_one_le_exp 1]) 4
  rw [←exp_nat_mul] at hf
  norm_num at hf
  exact hf
 have hf:(F.degree:ℝ)≤ exp F.degree:=by linarith [add_one_le_exp (F.degree:ℝ)]
 rw [exp_add,exp_log (by positivity),exp_add,two_mul (F.degree:ℝ),exp_add]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right
  (mul_le_mul he (mul_self_le_mul_self (by positivity) hf) (by positivity) (exp_pos _).le)
  (by positivity))
 have h1:(1:ℝ)≤ F.degree*F.degree:=one_le_mul_of_one_le_of_one_le hd hd
 linarith only [ht,h1,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) F.degree),
  mul_le_mul_of_nonneg_right hd (show 0≤(F.degree:ℝ)*delta F.K by positivity),
  mul_nonneg (show 0≤(F.degree:ℝ) by positivity) hh]
set_option maxHeartbeats 1800000 in
lemma tags {w:ℂ→𝓞 F.K} (h:qv F) (hw : ∀ u∈U,
  w u≠0 ∧ ∀ σ,drift σ (w u)≤ loss F) :
  ((U.image (fun u=>kinds (w u))).card:ℝ)≤ exp (tagCost F):=by
 let N:=⌈F.degree*loss F+1⌉₊
 let I:=Fintype.piFinset (fun _:F.K →+* ℂ=>interval N)
 have hi:U.image (fun u=>kinds (w u))⊆I:=by
  intro f hf
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hf
  apply Fintype.mem_piFinset.mpr
  intro σ
  obtain ⟨hne,hd⟩:=hw u hu
  apply qcz
  rw [kinds,abs_le]
  exact ⟨by linarith [qoT hne hd σ,Int.lt_floor_add_one (drift σ (w u))],
    by linarith [Int.floor_le (drift σ (w u)),hd σ,
      mul_le_mul_of_nonneg_right (qdO F) (qbL h).1]⟩
 refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
 unfold I
 rw [Fintype.card_piFinset,prod_const,card_univ,Embeddings.card,
  ←qb.degree,qcy,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
  Nat.cast_ofNat,Nat.cast_one,tagCost,exp_nat_mul]
 exact pow_le_pow_left₀ (by positivity) (qwa h) _
lemma qpk (h:qv F):logN (ve F)≤ delta F.K:=by
 have he:delta F.K=logN (ve F)+2*delta (base F):=by
  apply exp_injective
  rw [qbE,exp_add,vq (qcs F),two_mul,exp_add,qbE,←sq]
  simpa [ve] using congrArg (Nat.cast (R:=ℝ)) (disc h)
 rw [he]
 exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (qC.vC _))
def charge (F:qb) (b:ℝ):=
 overhead F.K+bonus (base F) (loss F/2)+tagCost F+expense F b+F.degree
set_option maxHeartbeats 1800000 in
lemma quw (h:qv F) (hb:0≤ b) (hx:F.degree*delta F.K/2≤ X)
  (hp : ∀ u∈U,qda B₀ X b u)
  (hl : ∀ u∈U, ∀ v∈U, ∀ σ,logs F u σ≤ logs F v σ+b) :
  (U.card:ℝ)≤ exp (X - delta F.K/5+charge F b):=by
 choose! J A w hw using fun u hu=>(hp u hu).reduce h
 have ht:=tags (w:=w) (U:=U) h
  (fun u hu=>⟨(hw u hu).2.2.nz,(hw u hu).2.2.bound⟩)
 have hj:((U.image J).card:ℝ)≤ exp (delta F.K/32+overhead F.K):=by
  refine le_trans (qoO (qcs F) ?_) (exp_le_exp.mpr ?_)
  · intro j hj
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hj
    exact (hw u hu).1
  linarith [qpk h]
 have ha:((U.image A).card:ℝ)≤ exp (loss F/2+bonus (base F) (loss F/2)):=by
  refine qdB (div_nonneg (qbL h).1 (by norm_num)) ?_
  intro a ha
  obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
  exact (hw u hu).2.1
 refine le_trans ?_ (show exp (delta F.K/32+overhead F.K) *
  (exp (loss F/2+bonus (base F) (loss F/2)) *
    (exp (tagCost F)*exp (X+expense F b - delta F.K/2)))≤_ from ?_)
 ·refine qw.jL (f:=J) (fun u hu=>mem_image_of_mem J hu) hj (by positivity) ?_
  intro T hT he
  refine qw.jL (f:=A) (fun u hu=>mem_image_of_mem A (hT hu)) ha (by positivity) ?_
  intro S hS hj
  refine qw.jL (f:=fun u=>kinds (w u))
    (fun u hu=>mem_image_of_mem (fun u=>kinds (w u)) (hT (hS hu))) ht (exp_pos _).le ?_
  intro V hV hk
  rcases V.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  ·simp; positivity
  refine slice (w:=w) (B₀:=ambient B₀ (A v) (J v)) hb hx ?_ hk
    (fun x hx y hy=>hl _ (hT (hS (hV hx))) _ (hT (hS (hV hy))))
  intro x hx
  rw [he _ (hS (hV hv)) _ (hS (hV hx)),hj _ (hV hv) _ (hV hx)]
  exact (hw _ (hT (hS (hV hx)))).2.2
 simp only [←exp_add,exp_le_exp,charge]
 linarith only [(qbL h).2,show 0≤ delta F.K from qC.vC _,
  show 0≤ deg F.K from (jC _).le]
end qj
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {S:Finset qn} {x y p z:ℂ} {s:qf} {K:ℝ} {m n:ℕ} {F:qb}
variable {u v:ℂ} {a h:ℝ} {i:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qj
open scoped IntermediateField
variable {v₀:𝓞 F.K}
open qa.qr
variable {p₀:Place F.K} {w₀:𝓞 F.K}
lemma nonfix (h:qv F) : ∃ z∈F.K,z≠conj z:=by
 by_contra! hf
 exact h (AlgEquiv.ext fun z=>Subtype.ext (hf z z.property).symm)
lemma hilbert (h:qv F) (hu:u∈F.K) (hn : ‖u‖ = 1) :
  ∃ z∈F.K,z≠0∧z=u*conj z:=by
 by_cases he:u = -1
 ·obtain ⟨z,hz,hz'⟩:=nonfix h
  refine ⟨z - conj z,F.K.sub_mem hz (F.stable _ hz),sub_ne_zero.mpr hz',?_⟩
  rw [he,map_sub,Complex.conj_conj]
  ring
 refine ⟨u+1,F.K.add_mem hu F.K.one_mem,fun hz=>he (eq_neg_of_add_eq_zero_left hz),?_⟩
 rw [map_add,map_one,mul_add,qsm hn,mul_one,add_comm]
lemma qqA (h:z∈F.K) :
  ∃ x y:𝓞 F.K,y≠0∧F.evalC x=z*F.evalC y:=by
 obtain ⟨x,y,hy,he⟩:=IsFractionRing.div_surjective (𝓞 F.K) (pick F z)
 have hn:=mem_nonZeroDivisors_iff_ne_zero.mp hy
 refine ⟨x,y,hn,?_⟩
 have hh:F.evalC x/F.evalC y=z:=by
  change F.K.subtype ((x:F.K)/(y:F.K))=_
  rw [show (x:F.K)/(y:F.K)=pick F z from he]
  exact qD h
 exact (div_eq_iff (qbD hn)).mp hh
lemma qlm (h:qv F) (hu:u∈F.K) (hn : ‖u‖ = 1) :
  ∃ z:𝓞 F.K,z≠0∧Spins z u:=by
 obtain ⟨z,hz,hz',he⟩:=hilbert h hu hn
 obtain ⟨x,y,hy,hxy⟩:=qqA hz
 have hx:x≠0:=by
  rintro rfl
  exact (mul_ne_zero hz' (qbD hy)) (hxy.symm.trans (map_zero _))
 refine ⟨x*F.flip y,mul_ne_zero hx (vX hy),?_⟩
 rw [Spins,map_mul F.flip,F.qdx,map_mul,map_mul,qb.qdv,
  qb.qdv,hxy,map_mul]
 calc
  _=u*conj z*F.evalC y*conj (F.evalC y):=by rw [←he]
  _=_:=by ring
def step (F:qb) (u:ℂ) (p:Place F.K):ℤ := -(rates F u p).log
def plus (F:qb) (u:ℂ) (p:Place F.K):ℕ:=(step F u p).toNat
lemma qcV (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0) :
  step F u p₀=step F v p₀ ↔ rates F u p₀=rates F v p₀:=by
 rw [step,step,neg_inj]
 exact ⟨fun he=>by rw [←WithZero.exp_log (vM hu hu' p₀),he,WithZero.exp_log
  (vM hv hv' p₀)],fun he=>by rw [he]⟩
lemma qaD (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0) (p:Place F.K) :
  step F (u*v) p=step F u p+step F v p:=by
 have he:rates F (u*v) p=rates F u p*rates F v p:=by
  rw [rates,qdS hu hv,map_mul]; rfl
 rw [step,step,step,he,WithZero.log_mul (vM hu hu' p) (vM hv hv' p),neg_add]
lemma qrq (hu:u∈F.K) (hv:v∈F.K) (hu':u≠0) (hv':v≠0)
  (σ:F.K →+* ℂ):logs F (u*v) σ=logs F u σ+logs F v σ:=by
 rw [logs,qdS hu hv,map_mul,norm_mul,log_mul (norm_ne_zero_iff.mpr
  ((map_ne_zero σ).mpr (jM hu hu'))) (norm_ne_zero_iff.mpr
  ((map_ne_zero σ).mpr (jM hv hv')))]
 rfl
lemma qeg (hz:v₀≠0) (p:Place F.K) :
  step F (F.evalC v₀) p=(ord p (qi v₀):ℤ):=by
 have he:pick F (F.evalC v₀)=(v₀:F.K):=
  Subtype.ext (qD (show F.evalC v₀∈F.K from (v₀:F.K).property))
 unfold step rates
 rw [he]
 change -(p.valuation F.K (algebraMap (𝓞 F.K) F.K v₀)).log=_
 rw [p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hz,
  WithZero.log_exp,neg_neg]; rfl
lemma qvA (hu:u∈F.K) (hu':u≠0) (hx:v₀≠0)
  (he:F.evalC w₀=u*F.evalC v₀) (p:Place F.K) :
  step F u p=(ord p (qi w₀):ℤ) - ord p (qi v₀):=by
 have hw:w₀≠0:=by
  intro h
  exact (mul_ne_zero hu' (qbD hx)) (he.symm.trans (by rw [h,map_zero]))
 rw [←qeg hw,he,qaD hu (show F.evalC v₀∈F.K from (v₀:F.K).property) hu' (qbD hx),qeg hx,add_sub_cancel_right]
lemma qfX (hz:v₀≠0) (p:Place F.K) :
  ord p (qi (F.flip v₀))=ord (F.mirror.act p) (qi v₀):=by
 have ht:=qsI F.flip (mapped F.flip p) hz
 rw [qjL F.qdx] at ht
 exact ht
lemma qgN (hu:u∈F.K) (hn : ‖u‖ = 1) (hz:v₀≠0) (he:Spins v₀ u)
  (p:Place F.K) :
  step F u p=(ord p (qi v₀):ℤ) - ord (F.mirror.act p) (qi v₀):=by
 rw [qvA hu (qW hn) (vX hz) he p,qfX hz]
lemma qbT (h:qv F) (hu:u∈F.K) (hn : ‖u‖ = 1)
  (p:Place F.K):step F u (F.mirror.act p) = -step F u p:=by
 obtain ⟨z,hz,he⟩:=qlm h hu hn
 rw [qgN hu hn hz he,qgN hu hn hz he,F.mirror.inv]
 ring
lemma qek (h:qv F) (hu:u∈F.K) (hn : ‖u‖ = 1)
  (p:Place F.K) :
  step F u p=(plus F u p:ℤ) - plus F u (F.mirror.act p):=by
 unfold plus
 rw [qbT h hu hn]
 omega
lemma qsF (hz:v₀≠0) (p:Place F.K) :
  ord p (overlap v₀) =
    min (ord p (qi v₀)) (ord (F.mirror.act p) (qi v₀)):=by
 rw [←qfX hz]
 have he (m:ℕ):m≤ ord p (overlap v₀) ↔
    m≤ min (ord p (qi v₀)) (ord p (qi (F.flip v₀))):=by
  rw [qac _ (qcM hz),le_min_iff,qac _ (qY.mpr hz),
    qac _ (qY.mpr (vX hz)),Ideal.dvd_iff_le,overlap,sup_le_iff,
    Ideal.dvd_iff_le,Ideal.dvd_iff_le]
 exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
lemma qsy (h:qv F) (hu:u∈F.K) (hn : ‖u‖ = 1) :
  ∃ (z:𝓞 F.K) (I:Ideal (𝓞 F.K)),z≠0∧Spins z u ∧
    qi z=overlap z*I∧I≠0 ∧ ∀ p,ord p I=plus F u p:=by
 obtain ⟨z,hz,he⟩:=qlm h hu hn
 have hd:overlap z ∣ qi z:=Ideal.dvd_iff_le.mpr le_sup_left
 obtain ⟨I,hI⟩:=hd
 have hi:=right_ne_zero_of_mul (hI ▸ qY.mpr hz:overlap z*I≠0)
 refine ⟨z,I,hz,he,hI,hi,fun p => ?_⟩
 have ht:=congrArg (ord p) hI
 rw [qaB p (qcM hz) hi,qsF hz] at ht
 rw [plus,qgN hu hn hz he]
 omega
lemma qsG (p q:Place L₀) :
  ord p q.asIdeal=if p=q then 1 else 0:=by
 by_cases h:p=q
 ·rw [if_pos h,h,ord,multiplicity_self]
 rw [if_neg h,ord,multiplicity_eq_zero]
 exact fun hd=>p.prime.not_isUnit ((p.isCoprime_of_ne q h).isUnit_of_dvd hd)
lemma qki (p:Place L₀):ord p 1=0:=
 multiplicity_eq_zero.mpr fun h=>p.prime.not_isUnit (isUnit_of_dvd_one h)
lemma qfZ {I:Ideal (𝓞 L₀)} (hi:I≠0) (p:Place L₀) (n:ℕ) :
  ord p (I ^ n)=n*ord p I:=by
 induction n with
 | zero=>rw [pow_zero,qki,zero_mul]
 | succ n ih =>
  rw [pow_succ,qaB _ (pow_ne_zero n hi) hi,ih,Nat.succ_mul]
lemma qsH {α:Type} {A₀:Finset α} {f:α→ Ideal (𝓞 L₀)}
  (hf : ∀ i∈A₀,f i≠0) (p:Place L₀) :
  ord p (∏ i∈A₀,f i) = ∑ i∈A₀,ord p (f i):=by
 induction A₀ using Finset.induction_on with
 | empty=>rw [prod_empty,qki,sum_empty]
 | @insert a s ha ih =>
  rw [forall_mem_insert] at hf
  rw [prod_insert ha,sum_insert ha,qaB _ hf.1 (prod_ne_zero_iff.mpr hf.2),ih hf.2]
lemma qkh (p:Place L₀) (A₀:Finset (Place L₀)) (f:Place L₀→ℕ) :
  ord p (∏ q∈A₀,q.asIdeal^f q)=if p∈A₀ then f p else 0:=by
 rw [qsH (fun q _=>pow_ne_zero _ q.prime.ne_zero)]
 simp only [qfZ (IsDedekindDomain.HeightOneSpectrum.prime _).ne_zero,qsG,
  mul_ite,mul_one,mul_zero,sum_ite_eq]
def factors (S:Finset (Place L₀)):=∏ p∈S,p.asIdeal
def price (S:Finset (Place L₀)):=∑ p∈S,log (qd p)
def bit (S:Finset (Place L₀)) (p:Place L₀):ℕ:=if p∈S then 1 else 0
lemma qaU (S:Finset (Place L₀)):factors S≠0:=
 prod_ne_zero_iff.mpr fun p _=>p.prime.ne_zero
lemma qdQ (p:Place L₀) (S:Finset (Place L₀)) :
  ord p (factors S)=bit S p:=by
 simpa [factors,bit] using qkh p S (fun _=>1)
lemma qdV (S:Finset (Place L₀)):logN (factors S)=price S:=by
 rw [logN,factors,map_prod,Nat.cast_prod]
 exact log_prod fun p _=>(qO p).ne'
end qj
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {B:Finset ℂ} {p z:ℂ} {X K:ℝ} {F:qb}
variable {u v:ℂ} {b T:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace qj
open scoped IntermediateField
open qa.qr
variable {T₀ S₀:Finset (Place F.K)} {B₀:Ideal (𝓞 F.K)}
structure qN (B:Ideal (𝓞 F.K)) (u:ℂ) (T:Finset (Place F.K)):Prop where
 field:u∈F.K
 unit : ‖u‖ = 1
 base:B≠0
 balance : ∀ p,plus F u p=ord p B+bit T p
namespace qN
variable (hf₀:qv F)
lemma nz (q:qN B₀ u T₀):u≠0:=qW q.unit
include hf₀
lemma qwq (q:qN B₀ u T₀) (hl:X-b≤ price T₀) (hu:price T₀≤ X) :
  qda B₀ X b u:=by
 obtain ⟨z,I,hz,hs,he,hi,hf⟩:=qsy hf₀ q.field q.unit
 have ht:I=B₀*factors T₀:=by
  refine qkg hi (mul_ne_zero q.base (qaU _)) fun p => ?_
  rw [hf,q.balance,qaB _ q.base (qaU _),qdQ]
 exact ⟨q.field,z,factors T₀,hz,hs,by rw [he,ht],by rwa [qdV],by rwa [qdV]⟩
lemma same (q:qN B₀ u T₀) (q':qN B₀ v T₀) :
  rates F u=rates F v:=by
 funext p
 apply (qcV q.field q'.field q.nz q'.nz).mp
 simp only [qek hf₀ q.field q.unit,qek hf₀ q'.field q'.unit,q.balance,q'.balance]
omit hf₀ in
lemma qpf (q:qN B₀ u T₀) (q':qN B₀ u S₀):T₀=S₀:=by
 ext p
 have he:=Nat.add_left_cancel ((q.balance p).symm.trans (q'.balance p))
 by_cases h₁:p∈S₀ <;> by_cases h₂:p∈T₀ <;> simp_all [bit]
omit hf₀ in
lemma qgU (q:qN B₀ u T₀) (hs:S₀⊆T₀) :
  qN (B₀*factors S₀) u (T₀ \ S₀):=by
 refine ⟨q.field,q.unit,mul_ne_zero q.base (qaU _),fun p => ?_⟩
 rw [q.balance,qaB p q.base (qaU _),qdQ]
 by_cases hp:p∈S₀
 ·simp [bit,hp,hs hp]
 simp [bit,hp]
end qN
end qj
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {S:Finset qn} {p:ℂ} {K:ℝ} {n:ℕ} {F:qb}
variable {u v:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace qj
open scoped IntermediateField
open qa.qr
variable {p₀:Place F.K} {T₀ S₀:Finset (Place F.K)} {B₀:Ideal (𝓞 F.K)}
def barred (F:qb) (S:Finset (Place F.K)):=S ∪ S.image F.mirror.act
lemma qhs (S:Finset (Place F.K)):(barred F S).card≤2*S.card:=
 (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl card_image_le)
set_option maxHeartbeats 1800000 in
lemma banned (h:qv F) (q:qN (B₀^n) u T₀) (q':qN B₀ v S₀)
  (hn:0 < n) (hd:Disjoint S₀ (barred F T₀))
  (hu:0 < step F u p₀) (hv:step F v p₀ < 0):False:=by
 have h₁:=q.balance p₀
 have h₂:=q'.balance p₀
 have h₃:=q.balance (F.mirror.act p₀)
 have h₄:=q'.balance (F.mirror.act p₀)
 rw [plus,qfZ q'.base] at h₁
 rw [plus] at h₂
 rw [plus,qbT h q.field q.unit,qfZ q'.base] at h₃
 rw [plus,qbT h q'.field q'.unit] at h₄
 have ha:ord p₀ B₀=0:=by omega
 have hb:ord (F.mirror.act p₀) B₀=0:=(Nat.mul_eq_zero.mp
  (show n*ord (F.mirror.act p₀) B₀=0 by omega)).resolve_left hn.ne'
 rw [ha,mul_zero,bit] at h₁
 rw [hb,bit] at h₄
 have h₅:p₀∈T₀:=by by_contra he; rw [if_neg he] at h₁; omega
 have h₆:F.mirror.act p₀∈S₀:=by by_contra he; rw [if_neg he] at h₄; omega
 exact disjoint_left.mp hd h₆ (mem_union_right _ (mem_image_of_mem _ h₅))
set_option maxHeartbeats 1800000 in
lemma qN.times (h:qv F) (q:qN (B₀^n) u T₀) (q':qN B₀ v S₀)
  (hn:0 < n) (hd:Disjoint S₀ (barred F T₀)) :
  qN (B₀^(n+1)) (u*v) (T₀ ∪ S₀):=by
 refine ⟨F.K.mul_mem q.field q'.field,by rw [norm_mul,q.unit,q'.unit,one_mul],
  pow_ne_zero _ q'.base,fun p => ?_⟩
 have he:plus F (u*v) p=plus F u p+plus F v p:=by
  have ha:=banned (p₀:=p) h q q' hn hd
  have hb:=banned (p₀:=F.mirror.act p) h q q' hn hd
  rw [qbT h q.field q.unit,qbT h q'.field q'.unit] at hb
  unfold plus
  rw [qaD q.field q'.field q.nz q'.nz]
  rcases le_total 0 (step F u p) with hu|hu <;> rcases le_total 0 (step F v p) with hv|hv
  ·omega
  · by_cases hz:step F u p=0 ∨ step F v p=0
    ·omega
    exact (ha (by omega) (by omega)).elim
  · by_cases hz:step F u p=0 ∨ step F v p=0
    ·omega
    exact (hb (by omega) (by omega)).elim
  omega
 rw [he,q.balance,q'.balance,pow_succ,qaB _ q.base q'.base]
 by_cases hp:p∈T₀
 ·have hp':p ∉ S₀:=fun h'=>disjoint_left.mp hd h' (mem_union_left _ hp)
  simp [bit,hp,hp']; omega
 simp [bit,hp,add_assoc]
end qj
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P Q V U A B:Finset ℂ} {D:Finset qf} {S:Finset qn} {g:qc} {x y p t z:ℂ} {s:qf} {C H R J X Y K:ℝ} {m n r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {M:ι→ℕ}
variable {u v:ℂ} {a b d h Z T:ℝ} {i j:ℕ} {G:qb}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace qj
open scoped IntermediateField
open qa.qr
section Common
variable {α:Type} [DecidableEq α] {R₀:ℂ→ Finset α}
def fit (R₀:ℂ→ Finset α) (U:Finset ℂ) (S:Finset α):=U.filter fun u=>S⊆R₀ u
def Rare (R₀:ℂ→ Finset α) (U:Finset ℂ) (Y:ℝ):=
 ∀ p,((U.filter fun u=>p∈R₀ u).card:ℝ)*exp Y≤ U.card
set_option maxHeartbeats 1800000 in
lemma qpM (hu:U.Nonempty) (hy:0≤ Y) (hm : ∀ u∈U,(R₀ u).card≤ m) :
  ∃ V⊆U, ∃ S:Finset α,(∀ u∈V,S⊆R₀ u) ∧
    (U.card:ℝ)≤ V.card*exp (m*Y)∧Rare (fun u=>R₀ u \ S) V Y:=by
 let B:=U.biUnion R₀
 let f (S:Finset α):=((fit R₀ U S).card:ℝ)*exp (S.card*Y)
 obtain ⟨S,hS,he⟩:=exists_max_image B.powerset f ⟨∅,mem_powerset.mpr (empty_subset _)⟩
 let V:=fit R₀ U S
 have ht:(U.card:ℝ)≤ V.card*exp (S.card*Y):=by
  have hh:=he ∅ (mem_powerset.mpr (empty_subset _))
  simpa [f,V,fit] using hh
 have hp:(0:ℝ) < U.card:=by exact_mod_cast card_pos.mpr hu
 have hn:=pos_of_mul_pos_left (hp.trans_le ht) (exp_pos _).le
 obtain ⟨x,hx⟩:=card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp hn)
 obtain ⟨hx',hs⟩:=mem_filter.mp hx
 refine ⟨V,filter_subset _ _,S,fun u hv=>(mem_filter.mp hv).2,ht.trans ?_,?_⟩
 ·have hk:=(card_le_card hs).trans (hm x hx')
  gcongr
 intro p
 rcases (V.filter fun u=>p∈R₀ u \ S).eq_empty_or_nonempty with h|⟨u,hu⟩
 ·rw [h]; simp
 obtain ⟨hv,hp⟩:=mem_filter.mp hu
 obtain ⟨hp,hnp⟩:=mem_sdiff.mp hp
 have hi:insert p S⊆B:=insert_subset
  (mem_biUnion.mpr ⟨u,(mem_filter.mp hv).1,hp⟩) (mem_powerset.mp hS)
 have hk:=he _ (mem_powerset.mpr hi)
 have hh:V.filter (fun u=>p∈R₀ u \ S)=fit R₀ U (insert p S):=by
  ext y
  simp [fit,V,insert_subset_iff,hnp,and_comm,and_left_comm,and_assoc]
 unfold f at hk
 rw [card_insert_of_notMem hnp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_comm
  (exp (S.card*Y)),←mul_assoc] at hk
 rw [hh]
 exact (mul_le_mul_iff_left₀ (exp_pos _)).mp hk
set_option maxHeartbeats 1800000 in
lemma qtL {S:Finset α} (hr:Rare R₀ V Y) (hy:2*S.card≤ exp Y) :
  (V.card:ℝ)/2≤(V.filter fun u=>Disjoint (R₀ u) S).card:=by
 let D:=V.filter fun u => ¬ Disjoint (R₀ u) S
 have he:((D.card:ℝ)*exp Y)≤ S.card*V.card:=by
  have hh:=jd.qna (D:=D) (I:=S) (fun u p=>p∈R₀ u)
    (fun u hu=>by
      obtain ⟨p,h₁,h₂⟩:=not_disjoint_iff.mp (mem_filter.mp hu).2
      exact ⟨p,h₂,h₁⟩)
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine le_trans (sum_le_sum (g:=fun _=>(V.card:ℝ)) fun p _ => ?_) (by simp)
  refine le_trans ?_ (hr p)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  simp only [D,mem_filter] at hu ⊢
  exact ⟨hu.1.1,hu.2⟩
 have ht:=congrArg (Nat.cast (R:=ℝ))
  (card_filter_add_card_filter_not (s:=V) (fun u=>Disjoint (R₀ u) S))
 rw [Nat.cast_add] at ht
 apply le_of_mul_le_mul_right _ (exp_pos Y)
 dsimp [D] at he
 linarith only [he,mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α:=ℝ) V.card),
  congrArg (·*exp Y) ht]
end Common
end qj
namespace qj
open scoped IntermediateField
open qa.qr
variable {T₀ S₀:Finset (Place F.K)} {B₀:Ideal (𝓞 F.K)}
variable {R₀ R₁:ℂ→ Finset (Place F.K)}
structure Batch (B₀:Ideal (𝓞 F.K)) (U:Finset ℂ) (R₀:ℂ→ Finset (Place F.K))
  (m:ℕ) (X b:ℝ):Prop where
 data : ∀ u∈U,qN B₀ u (R₀ u)
 count : ∀ u∈U,(R₀ u).card≤ m
 bounds : ∀ u∈U,X-b≤ price (R₀ u)∧price (R₀ u)≤ X
 close : ∀ u∈U, ∀ v∈U, ∀ σ,logs F u σ≤ logs F v σ+b
def vj (F:qb) (U:Finset ℂ):=
 ∀ u∈U, ∀ v∈U,flags F u=flags F v
lemma vj.close (h:vj F U) (hu:u∈U) (hv:v∈U) (σ:F.K →+* ℂ) :
  logs F u σ≤ logs F v σ+1:=by
 have he : ⌊logs F u σ⌋ = ⌊logs F v σ⌋:=congrFun (h u hu v hv) σ
 have hh:=Int.lt_floor_add_one (logs F u σ)
 rw [he] at hh
 linarith [Int.floor_le (logs F v σ)]
lemma qdW (T₀:Finset (Place L₀)):0≤ price T₀:=
 sum_nonneg fun p _=>(Real.log_pos (qab p)).le
lemma qtp (h:S₀⊆T₀):price (T₀ \ S₀)=price T₀ - price S₀:=
 eq_sub_of_add_eq (sum_sdiff h)
lemma qlB (h:qv F) (ha:vj F U) (hp : ∀ u∈U,qN B₀ u (R₀ u))
  (he : ∀ u∈U, ∀ v∈U,R₀ u=R₀ v) :
  (U.card:ℝ)≤ exp (4*F.degree):=by
 refine le_trans (qcL (F:=F) (fun u hu=>⟨(hp u hu).field,(hp u hu).nz⟩)
  (fun u hu v hv=>qN.same h (hp u hu) (he _ hu _ hv ▸ hp v hv)) ha) ?_
 rw [mul_comm 4,exp_nat_mul]
 apply pow_le_pow_left₀ (by positivity)
 rw [show (4:ℝ)=1+3 by norm_num,exp_add]
 nlinarith [one_le_exp (by norm_num:(0:ℝ)≤1),add_one_le_exp 3]
lemma Batch.few (q:Batch B₀ U R₀ m X b) (h:qv F) (ha:vj F U) (hx:0≤ X) :
  (U.card:ℝ)≤ exp (X+qB.bonus F.K X+4*F.degree):=by
 have he:((U.image (fun u=>factors (R₀ u))).card:ℝ)≤ exp (X+qB.bonus F.K X):=by
  apply qB.qdB hx
  intro I hi
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hi
  exact ⟨qaU _,by rw [qdV]; exact (q.bounds u hu).2⟩
 rw [exp_add]
 refine qw.jL (f:=fun u=>factors (R₀ u))
  (fun u hu=>mem_image_of_mem (fun u=>factors (R₀ u)) hu) he (exp_pos _).le ?_
 intro V hv hh
 refine qlB h (B₀:=B₀) (R₀:=R₀)
  (fun x hx y hy=>ha _ (hv hx) _ (hv hy)) (fun x hx=>q.data _ (hv hx)) ?_
 intro x hx y hy
 ext p
 have hh:=congrArg (ord p) (hh x hx y hy)
 rw [qdQ,qdQ] at hh
 by_cases hp:p∈R₀ x <;> by_cases hp':p∈R₀ y <;> simp_all [bit]
lemma Batch.restrict (q:Batch B₀ U R₀ m X b) (hv:V⊆U)
  (hs : ∀ u∈V,S₀⊆R₀ u) :
  Batch (B₀*factors S₀) V (fun u=>R₀ u \ S₀) m (X-price S₀) b:=by
 refine ⟨fun u hu=>(q.data _ (hv hu)).qgU (hs _ hu),fun u hu =>
  (card_le_card sdiff_subset).trans (q.count _ (hv hu)),?_,
  fun x hx y hy=>q.close _ (hv hx) _ (hv hy)⟩
 intro u hu
 obtain ⟨hl,hh⟩:=q.bounds _ (hv hu)
 rw [qtp (hs _ hu)]
 constructor <;> linarith
namespace Batch
def eligible (R₁ R₀:ℂ→ Finset (Place F.K)) (V U:Finset ℂ):=
 (V ×ˢ U).filter fun t=>Disjoint (R₀ t.2) (barred F (R₁ t.1))
def qay (t:ℂ × ℂ):=t.1*t.2
def products (R₁ R₀:ℂ→ Finset (Place F.K)) (V U:Finset ℂ):=
 (eligible R₁ R₀ V U).image qay
lemma qsT (hr:Rare R₀ U Y) (hc : ∀ v∈V,(R₁ v).card≤ n*m)
  (hy:4*n*m≤ exp Y) :
  V.card*((U.card:ℝ)/2)≤(eligible R₁ R₀ V U).card:=by
 have he:(eligible R₁ R₀ V U).card =
    ∑ v∈V,(U.filter (fun u=>Disjoint (R₀ u) (barred F (R₁ v)))).card:=by
  simp only [eligible,card_filter,sum_product]
 rw [he,Nat.cast_sum,←nsmul_eq_mul,←sum_const]
 refine sum_le_sum fun v hv=>qtL hr ?_
 have ht:=Nat.cast_le (α:=ℝ) |>.mpr
  ((qhs (F:=F) (R₁ v)).trans (Nat.mul_le_mul_left 2 (hc v hv)))
 push_cast at ht
 linarith
lemma qoJ (hd:Disjoint S₀ (barred F T₀)):Disjoint T₀ S₀:=
 (disjoint_of_subset_right subset_union_left hd).symm
set_option maxHeartbeats 1800000 in
lemma qtx (q:Batch B₀ U R₀ m X 1)
  (q':Batch (B₀^n) V R₁ (n*m) (n*X) n) (h:qv F) (hn:0 < n) :
  ∃ R:ℂ→ Finset (Place F.K),
    Batch (B₀^(n+1)) (products R₁ R₀ V U) R ((n+1)*m) ((n+1:ℝ)*X) (n+1):=by
 have hex (z:ℂ) (hz:z∈products R₁ R₀ V U) :
    ∃ x y,x∈V∧y∈U∧Disjoint (R₀ y) (barred F (R₁ x))∧z=x*y:=by
  obtain ⟨⟨x,y⟩,hx,rfl⟩:=mem_image.mp hz
  simp only [eligible,mem_filter,mem_product] at hx
  exact ⟨x,y,hx.1.1,hx.1.2,hx.2,rfl⟩
 choose! x y hxy using hex
 have hl (z) (hz:z∈products R₁ R₀ V U) (σ:F.K →+* ℂ) :
    logs F z σ=logs F (x z) σ+logs F (y z) σ:=by
  obtain ⟨hx,hy,_,he⟩:=hxy _ hz
  have a:=q'.data _ hx
  have b:=q.data _ hy
  exact (congrArg (fun t=>logs F t σ) he).trans
    (qrq a.field b.field a.nz b.nz _)
 refine ⟨fun z=>R₁ (x z) ∪ R₀ (y z),?_,?_,?_,?_⟩
 ·intro z hz
  obtain ⟨hx,hy,hd,he⟩:=hxy _ hz
  have ht:=qN.times h (q'.data _ hx) (q.data _ hy) hn hd
  exact (congrArg (fun u=>qN (B₀^(n+1)) u (R₁ (x z) ∪ R₀ (y z))) he).mpr ht
 ·intro z hz
  obtain ⟨hx,hy,_⟩:=hxy _ hz
  rw [Nat.succ_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (q'.count _ hx) (q.count _ hy))
 ·intro z hz
  obtain ⟨hx,hy,hd,_⟩:=hxy _ hz
  rw [price,sum_union (qoJ hd)]
  change _≤ price (R₁ (x z))+price (R₀ (y z))∧price (R₁ (x z))+price (R₀ (y z))≤_
  obtain ⟨h₁,h₂⟩:=q'.bounds _ hx
  obtain ⟨h₃,h₄⟩:=q.bounds _ hy
  constructor <;> linarith
 ·intro u hu v hv σ
  rw [hl _ hu,hl _ hv]
  linarith only [q'.close _ (hxy _ hu).1 _ (hxy _ hv).1 σ,
    q.close _ (hxy _ hu).2.1 _ (hxy _ hv).2.1 σ]
end Batch
namespace Batch
variable {M₀:Finset (ℂ × ℂ)}
set_option maxHeartbeats 1800000 in
lemma quB (q:Batch B₀ U R₀ m X 1) (ha:vj F U) (h:qv F)
  (ht:M₀⊆eligible R₁ R₀ V U)
  (hm : ∀ x∈M₀, ∀ y∈M₀,qay x=qay y)
  (he : ∀ x∈M₀, ∀ y∈M₀,R₀ x.2=R₀ y.2) :
  (M₀.card:ℝ)≤ exp (4*F.degree):=by
 have hu (t) (ht':t∈M₀):=(mem_product.mp (mem_filter.mp (ht ht')).1).2
 have hi:Set.InjOn (Prod.snd:ℂ × ℂ→ℂ) ↑M₀:=by
  intro s hs t ht he
  have hh:s.1*s.2=t.1*t.2:=hm _ hs _ ht
  rw [he] at hh
  exact Prod.ext (mul_right_cancel₀ (q.data _ (hu t ht)).nz hh) he
 have hU:M₀.image Prod.snd⊆U:=by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
  exact hu t ht
 rw [←card_image_of_injOn hi]
 refine qlB (R₀:=R₀) (B₀:=B₀) h (fun x hx y hy=>ha _ (hU hx) _ (hU hy))
  (fun x hx=>q.data _ (hU hx)) ?_
 intro x hx y hy
 obtain ⟨s,hs,rfl⟩:=mem_image.mp hx
 obtain ⟨t,ht,rfl⟩:=mem_image.mp hy
 exact he _ hs _ ht
set_option maxHeartbeats 1800000 in
lemma qnK (q:Batch B₀ U R₀ m X 1)
  (q':Batch (B₀^n) V R₁ (n*m) (n*X) n) (h:qv F) (hn:0 < n)
  (ha:vj F U) (hy:((n:ℝ)+1)*m+1≤ exp Y)
  (ht:M₀⊆eligible R₁ R₀ V U)
  (hm : ∀ x∈M₀, ∀ y∈M₀,qay x=qay y) :
  (M₀.card:ℝ)≤ exp (m*Y+4*F.degree):=by
 rcases M₀.eq_empty_or_nonempty with rfl|⟨t,ht'⟩
 ·simp; positivity
 let f (s:ℂ × ℂ):=R₁ s.1 ∪ R₀ s.2
 have hp (s) (hs:s∈M₀):qN (B₀^(n+1)) (qay s) (f s):=by
  obtain ⟨hz,hd⟩:=mem_filter.mp (ht hs)
  obtain ⟨hx,hy⟩:=mem_product.mp hz
  exact qN.times h (q'.data _ hx) (q.data _ hy) hn hd
 have hc:(f t).card≤(n+1)*m:=by
  obtain ⟨hx,hy⟩:=mem_product.mp (mem_filter.mp (ht ht')).1
  rw [Nat.succ_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (q'.count _ hx) (q.count _ hy))
 have he (s) (hs:s∈M₀):R₀ s.2∈lists (f t) m:=by
  have hf:f s=f t:=
    (hp s hs).qpf ((hm _ hs _ ht').symm ▸ hp t ht')
  rw [←hf]
  exact qdI subset_union_right (q.count _ (mem_product.mp (mem_filter.mp (ht hs)).1).2)
 rw [exp_add]
 refine qw.jL (f:=fun s=>R₀ s.2) he ?_ (exp_pos _).le
  (fun B hB=>quB q ha h (hB.trans ht) (fun x hx y hy=>hm _ (hB hx) _ (hB hy)))
 refine (Nat.cast_le.mpr (qdH _ _)).trans ?_
 rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,exp_nat_mul]
 apply pow_le_pow_left₀ (by positivity)
 refine le_trans ?_ hy
 exact_mod_cast Nat.add_le_add_right hc 1
end Batch
namespace Batch
def qbP (F:qb) (m:ℕ) (Y:ℝ):=1+m*Y+4*F.degree
set_option maxHeartbeats 1800000 in
lemma many (q:Batch B₀ U R₀ m X 1) (h:qv F) (ha:vj F U)
  (hr:Rare R₀ U Y) (hy:0≤ Y) (hl:exp (Z+qbP F m Y)≤ U.card)
  (hn:0 < n) (hk:4*n*m+1≤ exp Y) :
  ∃ V R₁,Batch (B₀^n) V R₁ (n*m) (n*X) n∧exp (n*Z)≤ V.card:=by
 induction n,hn using Nat.le_induction with
 | base =>
  refine ⟨U,R₀,by simpa,?_⟩
  rw [Nat.cast_one,one_mul]
  exact le_trans (exp_le_exp.mpr (le_add_of_nonneg_right
    (by unfold qbP; positivity))) hl
 | succ n hn ih =>
  rw [Nat.cast_succ] at hk
  have hk':4*n*m≤ exp Y:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨V,R₁,q',hc⟩:=ih (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  obtain ⟨R,hq⟩:=qtx q q' h hn
  refine ⟨products R₁ R₀ V U,R,by rw [Nat.cast_succ]; exact hq,?_⟩
  have hup:((eligible R₁ R₀ V U).card:ℝ) ≤
      (products R₁ R₀ V U).card*exp (m*Y+4*F.degree):=by
    refine qw.jL (f:=qay) (fun t ht=>mem_image_of_mem qay ht)
      le_rfl (exp_pos _).le (fun M hM=>qnK q q' h hn ha ?_ hM)
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hlow:=qsT (n:=n) hr q'.count hk'
  apply le_of_mul_le_mul_right _ (exp_pos ((m:ℝ)*Y+4*F.degree))
  rw [Nat.cast_succ,add_mul,one_mul]
  calc
    _=exp (n*Z)*exp (Z+m*Y+4*F.degree):=by simp only [←exp_add]; congr 1; ring
    _≤ V.card*((U.card:ℝ)/2):=by
      refine mul_le_mul hc ?_ (exp_pos _).le (by positivity)
      apply (le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr
      refine le_trans ?_ hl
      refine (mul_le_mul_of_nonneg_left (show (2:ℝ)≤ exp 1 by
       linarith [add_one_le_exp 1]) (exp_pos _).le).trans_eq ?_
      rw [←exp_add,qbP]; congr 1; ring
    _≤_:=hlow.trans hup
lemma upper (q:Batch B₀ U R₀ m X b) (h:qv F) (hb:0≤ b)
  (hx:F.degree*delta F.K/2≤ X) :
  (U.card:ℝ)≤ exp (X - delta F.K/5+charge F b):=
 quw (B₀:=B₀) h hb hx
  (fun u hu=>(q.data _ hu).qwq h (q.bounds _ hu).1 (q.bounds _ hu).2) q.close
def debit (F:qb) (m:ℕ) (Y Z:ℝ):=Z+m*Y+qbP F m Y
set_option maxHeartbeats 1800000 in
lemma saving (q:Batch B₀ U R₀ m X 1) (h:qv F) (ha:vj F U)
  (hy:0≤ Y) (hn:0 < n) (hk:4*n*m+1≤ exp Y)
  (hx:2*(debit F m Y Z+qB.bonus F.K X)≤ X)
  (hX:F.degree*delta F.K≤ n*X)
  (ht:n*debit F m Y Z+charge F n < delta F.K/5) :
  (U.card:ℝ)≤ exp (X-Z):=by
 by_contra! hc
 have hu:=card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ((exp_pos _).trans hc))
 obtain ⟨V,hv,S,hs,hc',hr⟩:=qpM hu hy q.count
 have hl:exp (X-(Z+m*Y))≤ V.card:=by
  apply le_of_mul_le_mul_right _ (exp_pos (m*Y))
  rw [←exp_add]
  exact le_trans (by apply exp_le_exp.mpr; linarith) (hc.le.trans hc')
 have q':=q.restrict hv hs
 have ha':vj F V:=fun u hu v h=>ha _ (hv hu) _ (hv h)
 obtain ⟨v,hv'⟩:=card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ((exp_pos _).trans_le hl))
 have hp:=(qdW _).trans (q'.bounds _ hv').2
 have he:=exp_le_exp.mp (hl.trans (q'.few h ha' hp))
 have hf:qB.bonus F.K (X-price S)≤ qB.bonus F.K X:=by
  unfold qB.bonus
  apply mul_le_mul_of_nonneg_right _ (jC _).le
  have hg:=qdW S
  gcongr <;> linarith
 have hy':X/2≤ X-price S:=by
  unfold debit qbP at hx
  linarith only [hx,hf,he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hy]
 obtain ⟨W,R,hW,hw⟩:=q'.many (Z:=X-debit F m Y Z) h ha' hr hy
  (by refine le_trans ?_ hl; unfold debit; rw [exp_le_exp]; linarith) hn hk
 have hlim:F.degree*delta F.K/2≤ n*(X-price S):=by
  linarith only [hX,mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α:=ℝ) n)]
 have hbad:=exp_le_exp.mp (hw.trans (hW.upper h (Nat.cast_nonneg _) hlim))
 linarith only [hbad,ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (qdW S)]
end Batch
end qj
namespace qj
open scoped IntermediateField
open qa.qr
open qq qB
namespace Batch
def trials (H x:ℝ):=⌈H/exp (0.78*x)⌉₊
set_option maxHeartbeats 1800000 in
lemma qwC {x:ℝ} (hx:0≤ x) (hh:exp (0.8*x)≤ H)
  (hd:(F.degree:ℝ)≤ exp (0.001*x)) (hX:exp x≤ X) :
  let n:=trials H x
  0 < n∧(n:ℝ)≤ H+1∧F.degree*H≤ n*X∧n*exp (0.78*x)≤2*H:=by
 have hp:=(exp_pos _).trans_le hh
 have h:=Nat.le_ceil (H/exp (0.78*x))
 have h':(trials H x:ℝ) < H/exp (0.78*x)+1:=Nat.ceil_lt_add_one (by positivity)
 have he:exp (0.78*x)≤ H:=(exp_le_exp.mpr (by linarith)).trans hh
 have hf:1≤ exp (0.78*x):=one_le_exp (by positivity)
 have ht:=(div_le_iff₀ (exp_pos _)).mp h
 change H≤ trials H x*_ at ht
 refine ⟨Nat.cast_pos (α:=ℝ) |>.mp ((div_pos hp (exp_pos _)).trans_le h),?_,?_,?_⟩
 ·exact h'.le.trans (add_le_add_left (div_le_self hp.le hf) 1)
 ·have hu:exp (0.001*x)*exp (0.78*x)≤ X:=by
    rw [←exp_add]
    exact (exp_le_exp.mpr (by linarith)).trans hX
  linarith only [mul_le_mul hd ht hp.le (exp_pos _).le,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (trials H x))]
 ·linarith only [he,(lt_div_iff₀ (exp_pos _)).mp (show (trials H x:ℝ)-1 < H/exp (0.78*x)
    by linarith only [h'])]
lemma qwB : ∀ᶠ x:ℝ in atTop, ∀ n m:ℕ,(n:ℝ)≤ big 0.01 x+1 →
  (m:ℝ)≤ exp (0.005*x)→4*n*m+1≤ exp (exp (0.03*x)):=by
 filter_upwards [qdj (by norm_num:(0:ℝ)<0.01) 0.005,
  qbx (by norm_num:(0.01:ℝ)<0.03) 3,qaN (by norm_num:(0:ℝ)<0.01) 10]
  with x hm he hb n m hn hk
 have ht:=hk.trans hm
 refine le_trans ?_ he
 have hu:4*n*m≤4*(big 0.01 x+1)*big 0.01 x:=by gcongr
 nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (big 0.01 x))]
lemma qot : ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
  ∀ m:ℕ,(m:ℝ)≤ exp (0.005*x) →
    debit F m (exp (0.03*x)) (exp (0.55*x))≤ exp (0.6*x):=by
 apply qaG (by norm_num)
 intro F hf
 apply qai (by norm_num)
 intro m hm
 unfold debit qbP
 ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
lemma qmK : ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
  ∀ X:ℝ,0≤ X→ X≤ big 0.02 x→ qB.bonus F.K X≤ exp (0.1*x):=by
 have ht : ∀ᶠ x:ℝ in atTop,(24+16*(1+exp (0.02*x)))*exp (0.001*x)≤ exp (0.1*x):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [ht] with x he F hd X hx hx'
 have hh:log (X+1)≤1+exp (0.02*x):=by
  rw [log_le_iff_le_exp (by positivity),exp_add]
  have hh:=qdl 0.02 x
  unfold big at hx' hh
  nlinarith [add_one_le_exp 1]
 refine le_trans ?_ he
 unfold qB.bonus deg
 change (24+16*log (X+1))*F.degree≤_
 gcongr
lemma qsL : ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
  overhead F.K+F.degree*(4+2*F.degree+(1+exp (0.01*x))) +
    (F.degree^2+(3+2*(1:ℝ))*F.degree)+F.degree≤ exp (0.1*x):=by
 apply qaG (by norm_num)
 intro F hf
 change ∀ᶠ x:ℝ in atTop,128*(exp 8192+2)*(F x).degree+_+_+_≤_
 ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
set_option maxHeartbeats 1800000 in
lemma qnj : ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
  qv F→ delta F.K≤ big 0.01 x → ∀ n:ℕ,0 < n→ charge F n≤ n*exp (0.2*x):=by
 have ht : ∀ᶠ x:ℝ in atTop,2*exp (0.1*x)≤ exp (0.2*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hbr : ∀ᶠ x:ℝ in atTop,(24+16*(1+exp (0.02*x)))*exp (0.001*x)≤ exp (0.1*x):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [ht,hbr,qsL,qdj (by norm_num:(0:ℝ) < 0.01) 0.001,
  qbx (by norm_num:(0.01:ℝ) < 0.02) 2,
  qaN (by norm_num:(0:ℝ)<0.01) 4] with x ht hbonus he hx hb hh F hd hF hH n hn
 have hp:0≤ delta F.K:=qC.vC _
 have hg:log (delta F.K+1)≤1+exp (0.01*x):=by
  rw [log_le_iff_le_exp (by positivity),exp_add]
  unfold big at hh hH
  nlinarith [add_one_le_exp 1]
 have hu:loss F/2≤ big 0.02 x:=by nlinarith [(qbL hF).2]
 have hv:deg (base F)≤ exp (0.001*x):=by linarith [qih hF,jC (base F)]
 have hl:0≤ loss F/2:=div_nonneg (qbL hF).1 (by norm_num)
 have hlog:log (loss F/2+1)≤1+exp (0.02*x):=by
  rw [log_le_iff_le_exp (by positivity),exp_add]
  have ha:=qdl 0.02 x
  unfold big at hu ha
  nlinarith [add_one_le_exp 1]
 have hc:bonus (base F) (loss F/2)≤(24+16*(1+exp (0.02*x)))*exp (0.001*x):=by
  unfold bonus
  gcongr
  exact (jC _).le
 have h₀:(1:ℝ)≤ n:=by exact_mod_cast hn
 have h₁:=he F hd
 have hs:0≤ overhead F.K:=by unfold overhead; exact mul_nonneg (by positivity) (jC _).le
 have hs':=mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) F.degree)
 unfold charge tagCost expense
 have h₂:(24+16*(1+exp (0.02*x)))*exp (0.001*x)≤ exp (0.1*x):=hbonus
 have h₃:(2:ℝ)*F.degree≤ exp (0.1*x):=by
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) F.degree)
    (show 0≤4+2*(F.degree:ℝ)+(1+exp (0.01*x)) by positivity),
    sq_nonneg (F.degree:ℝ),Nat.cast_nonneg (α:=ℝ) F.degree]
 linarith only [h₁,hs',hc,h₂,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n),
  mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₀),mul_le_mul_of_nonneg_right h₀ (exp_pos (0.1*x)).le]
end Batch
end qj
namespace qj
open scoped IntermediateField
open qa.qr
variable {B₀:Ideal (𝓞 F.K)}
variable {R₀:ℂ→ Finset (Place F.K)}
open qq
namespace Batch
set_option maxHeartbeats 1800000 in
lemma qoZ : ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
  qv F→ exp (0.8*x)≤ delta F.K→ delta F.K≤ big 0.01 x →
  ∀ m:ℕ,(m:ℝ)≤ exp (0.005*x) → ∀ X:ℝ,exp x≤ X→ X≤ big 0.02 x →
  ∀ (U:Finset ℂ) (B₀:Ideal (𝓞 F.K)) (R₀:ℂ→ Finset (Place F.K)),
    Batch B₀ U R₀ m X 1→ vj F U→(U.card:ℝ)≤ exp (X-exp (0.55*x)):=by
 have hs : ∀ᶠ x:ℝ in atTop,2*(exp (0.6*x)+exp (0.1*x))≤ exp (1*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have ht : ∀ᶠ x:ℝ in atTop,10*(exp (0.6*x)+exp (0.2*x)) < exp (0.78*x):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [eventually_ge_atTop 0,qwB,qot,qmK,qnj,hs,ht]
  with x hx hk hd hb hc hs ht F hf hn hlo hhi m hm X hX hX' U B R q ha
 let n:=trials (delta F.K) x
 obtain ⟨hn₀,hnu,hxh,hnh⟩:=qwC hx hlo hf hX
 have hv:=hd F hf m hm
 have hp:=hb F hf X ((exp_pos _).le.trans hX) hX'
 have hr:=hc F hf hn hhi n hn₀
 refine q.saving (Y:=exp (0.03*x)) hn ha (exp_pos _).le hn₀
  (hk n m (hnu.trans (by gcongr)) hm) ?_ hxh ?_
 ·rw [one_mul] at hs
  linarith only [hv,hp,hs,hX]
 have hnp:(0:ℝ) < n:=by exact_mod_cast hn₀
 change (n:ℝ)*_≤_ at hnh
 change (n:ℝ)*_+charge F n < _
 linarith only [hnh,hr,mul_lt_mul_of_pos_left ht hnp,mul_le_mul_of_nonneg_left hv hnp.le]
end Batch
set_option maxHeartbeats 1800000 in
lemma weighted : ∀ᶠ x:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.001*x) →
  qv F→ exp (0.8*x)≤ delta F.K→ delta F.K≤ big 0.01 x →
  ∀ m:ℕ,(m:ℝ)≤ exp (0.005*x) →
  ∀ (U:Finset ℂ) (B₀:Ideal (𝓞 F.K)) (R₀:ℂ→ Finset (Place F.K)),
    vj F U→(∀ u∈U,qN B₀ u (R₀ u))→(∀ u∈U,(R₀ u).card≤ m) →
    (∀ u∈U,exp x≤ price (R₀ u)∧price (R₀ u)≤ big 0.01 x) →
      ∑ u∈U,exp (-price (R₀ u))≤ exp (-exp (0.5*x)):=by
 have hrate : ∀ᶠ x:ℝ in atTop,exp (0.02*x)+1+exp (0.5*x)≤ exp (0.55*x):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [Batch.qoZ,hrate,qaN (by norm_num:(0:ℝ)<0.01) 3,
  qbx (by norm_num:(0.01:ℝ)<0.02) 2]
  with x he hr h₀ hp F hf hn hlo hhi m hm U B R ha hd hc hb
 let f (u:ℂ):=⌈price (R u)⌉₊
 let I:=range (⌈big 0.01 x⌉₊+1)
 have ht:(I.card:ℝ)≤ big 0.02 x:=by
  rw [show I=range _ from rfl,card_range,Nat.cast_add,Nat.cast_one]
  nlinarith [Nat.ceil_lt_add_one ((by norm_num:(0:ℝ)≤3).trans h₀)]
 have hs : ∀ u∈U,f u∈I:=
  fun u hu=>mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono (hb _ hu).2))
 refine (qvM hs (v:=fun _=>exp (1-exp (0.55*x))) ?_).trans ?_
 swap
 ·rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [big,←exp_add,exp_le_exp]
  linarith
 intro j hj
 let V:=U.filter (fun u=>f u=j)
 rcases V.eq_empty_or_nonempty with hh|⟨v,hv⟩
 ·change ∑ u∈V,_≤_
  rw [hh,sum_empty]
  exact (exp_pos _).le
 have hl (u) (hu:u∈V):(j:ℝ)-1≤ price (R u)∧price (R u)≤ j:=by
  have hf : ⌈price (R u)⌉₊ = j:=(mem_filter.mp hu).2
  rw [←hf]
  exact ⟨by linarith [Nat.ceil_lt_add_one (qdW (R u))],Nat.le_ceil _⟩
 have hvu:V⊆U:=filter_subset _ _
 have hX:=(hb v (hvu hv)).1.trans (hl v hv).2
 have hu:(j:ℝ)≤ big 0.02 x:=by
  refine le_trans ?_ ht
  exact Nat.cast_le.mpr ((mem_range.mp hj).le.trans_eq (card_range _).symm)
 have hcard:=he F hf hn hlo hhi m hm j hX hu V B R
  ⟨fun u h=>hd _ (hvu h),fun u h=>hc _ (hvu h),hl,
    fun u h v h'=>ha.close (hvu h) (hvu h')⟩ (fun u h v h'=>ha _ (hvu h) _ (hvu h'))
 refine (sum_le_card_nsmul V _ (exp (1-j)) fun u hu=>exp_le_exp.mpr
  (by linarith [(hl u hu).1])).trans ?_
 rw [nsmul_eq_mul]
 refine (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans_eq ?_
 rw [←exp_add]; congr 1; ring
end qj
namespace ql
open qa.qw
variable {α ι₀:Type} {A₀:AddSubgroup ℂ} {Q₀:Finset ι₀} {Ξ Ψ:ℂ→ℂ} {W₀:ι₀→ℝ} {f₀:ι₀→ℂ→ℂ}
structure Phase (A:AddSubgroup ℂ) (φ:ℂ→ℂ):Prop where
 unit : ∀ z, ‖φ z‖ = 1
 add : ∀ x∈A, ∀ y∈A,φ (x+y)=φ x*φ y
def corr {α:Type} (G:Finset α) (f g:α→ℂ):=
 ∑ x∈G,f x*conj (g x)
lemma qod {f g:α→ℂ} (G:Finset α) :
  ‖corr G f g‖ = ‖corr G g f‖:=by
 rw [←Complex.norm_conj (corr G f g)]
 simp only [corr,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
def jI (Q:Finset ι₀) (W:ι₀→ℝ) (a:ι₀→ℂ):=
 ∑ i∈Q,W i * ‖a i‖^2
def blend (Q:Finset ι₀) (W:ι₀→ℝ) (a:ι₀→ℂ) (f:ι₀→α→ℂ) (x:α):=
 ∑ i∈Q,W i*a i*f i x
set_option maxHeartbeats 1800000 in
lemma schur {T:Finset α} {f:ι₀→α→ℂ} (hw : ∀ i∈Q₀,0≤ W₀ i)
  (hr : ∀ i∈Q₀, ∑ j∈Q₀,W₀ j * ‖corr T (f i) (f j)‖ ≤ C) (a:ι₀→ℂ) :
  ∑ x∈T, ‖blend Q₀ W₀ a f x‖^2≤ C*jI Q₀ W₀ a:=by
 have he:=Beat.qpV Q₀ T (fun x i=>f i x) (fun i=>(W₀ i:ℂ)*a i)
 unfold blend
 rw [←abs_of_nonneg (by positivity:0 ≤ ∑ x∈T, ‖∑ i∈Q₀,(W₀ i:ℂ)*a i*f i x‖^2),
  ←Real.norm_eq_abs,←Complex.norm_real,he]
 refine (norm_sum_le ..).trans (le_trans ?_ (quL (K:=fun i j => ‖corr T (f i) (f j)‖)
  hw (fun _ _ _ _=>norm_nonneg _) (fun _ _ _ _=>qod _) hr (fun i => ‖a i‖)))
 refine sum_le_sum fun i hi=>(norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
 simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (hw i hi),
  Real.norm_of_nonneg (hw j hj)]
 exact le_rfl
lemma Phase.zero (h:Phase A₀ Ξ):Ξ 0=1:=by
 have ht:=h.add _ A₀.zero_mem _ A₀.zero_mem
 rw [zero_add] at ht
 exact (mul_left_cancel₀ (show Ξ 0≠0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
  (ht.symm.trans (mul_one _).symm))
lemma Phase.neg (h:Phase A₀ Ξ) (hx:x∈A₀):Ξ (-x)=conj (Ξ x):=by
 apply mul_left_cancel₀ (show Ξ x≠0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
 rw [←h.add _ hx _ (A₀.neg_mem hx),add_neg_cancel,h.zero,Complex.mul_conj,
  Complex.normSq_eq_norm_sq,h.unit]
 simp
lemma Phase.pairs (h:Phase A₀ Ξ) (h':Phase A₀ Ψ) :
  Phase A₀ (fun z=>Ξ z*conj (Ψ z)):=
 ⟨fun z=>by simp only [norm_mul,Complex.norm_conj,h.unit,h'.unit,one_mul],
  fun x hx y hy=>by rw [h.add x hx y hy,h'.add x hx y hy,map_mul]; ring⟩
def walk (t:Fin m→ B):=∑ i,(t i).val
lemma qxc (t:Fin m→ B):walk t∈m • B:=
 mem_nsmul.mpr ⟨t,List.sum_ofFn⟩
lemma qxb (hb : ∀ z∈B,z∈A₀) (t:Fin m→ B) :
  walk t∈A₀:=A₀.sum_mem fun i _=>hb _ (t i).property
lemma Phase.sum (h:Phase A₀ Ξ) {T:Finset α} {f:α→ℂ}
  (hf : ∀ i∈T,f i∈A₀) :
  Ξ (∑ i∈T,f i) = ∏ i∈T,Ξ (f i):=by
 induction T using Finset.induction_on with
 | empty=>simp [h.zero]
 | @insert i s hi ih =>
  rw [forall_mem_insert] at hf
  rw [sum_insert hi,prod_insert hi,h.add _ hf.1 _ (A₀.sum_mem hf.2),ih hf.2]
lemma qxd (m:ℕ) (h:Phase A₀ Ξ) (hb : ∀ z∈B,z∈A₀) (hy:y∈A₀) :
  ∑ t:Fin m→ B,Ξ (y+walk t)=Ξ y*(∑ z∈B,Ξ z)^m:=by
 have he (t:Fin m→ B):Ξ (y+walk t)=Ξ y * ∏ i,Ξ (t i).val:=by
  rw [h.add _ hy _ (qxb hb t),walk,h.sum (fun i _=>hb _ (t i).property)]
 simp_rw [he]
 rw [←Finset.mul_sum,←Fintype.prod_sum (fun _:Fin m=>fun t:B=>Ξ t.val),
  prod_const,card_univ,Fintype.card_fin,sum_coe_sort]
lemma qwY (m:ℕ) (h:Phase A₀ Ξ) (h':Phase A₀ Ψ)
  (hb : ∀ z∈B,z∈A₀) (hy:y∈A₀) :
  ‖corr (univ:Finset (Fin m→ B)) (fun t=>Ξ (y+walk t)) (fun t=>Ψ (y+walk t))‖ =
    ‖corr B Ξ Ψ‖^m:=by
 have he:=qxd m (h.pairs h') hb hy
 simp only [corr,he,norm_mul,norm_pow,Complex.norm_conj,h.unit,h'.unit,one_mul]
def qcd (P:Finset ℂ) (Q₀:Finset ι₀) (W₀:ι₀→ℝ)
  (f:ι₀→ℂ→ℂ) (C:ℝ):=
 ∀ a, ∑ x∈P, ‖blend Q₀ W₀ a f x‖^2≤ C*jI Q₀ W₀ a
def qdb (B:Finset ℂ) (Q₀:Finset ι₀) (W₀:ι₀→ℝ) (f:ι₀→ℂ→ℂ)
  (m:ℕ) (C:ℝ):=
 ∀ i∈Q₀, ∑ j∈Q₀,W₀ j*(‖corr B (f i) (f j)‖ / B.card)^m≤ C
lemma qpQ (t:Fin m→ B) (f:ℂ→ℝ) (hf : ∀ x,0≤ f x) (P:Finset ℂ) :
  ∑ x∈P,f x ≤ ∑ y∈P - m • B,f (y+walk t):=by
 let g (x:ℂ):=x - walk t
 have h:P.image g⊆P - m • B:=by
  exact image_subset_iff.mpr (fun x hx=>sub_mem_sub hx (qxc t))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _=>hf _))
 rw [sum_image (show Set.InjOn g ↑P from fun _ _ _ _ h=>sub_left_inj.mp h)]
 simp [g]
set_option maxHeartbeats 1800000 in
lemma qdb.lift (h:qdb B Q₀ W₀ f₀ m C)
  (hw : ∀ i∈Q₀,0≤ W₀ i) (he : ∀ i∈Q₀,Phase A₀ (f₀ i))
  (hn:B.Nonempty) (hb : ∀ z∈B,z∈A₀) (hp : ∀ z∈P,z∈A₀) :
  qcd P Q₀ W₀ f₀ ((P - m • B).card*C):=by
 have ht:(0:ℝ) < B.card:=by exact_mod_cast card_pos.mpr hn
 intro a
 let T:=(univ:Finset (Fin m→ B))
 let D:=P - m • B
 let g x:=‖blend Q₀ W₀ a f₀ x‖^2
 have hg : ∀ x,0≤ g x:=fun _=>sq_nonneg _
 have hc (y) (hy:y∈D) :
    ∑ t∈T,g (y+walk t)≤(C*(B.card:ℝ)^m)*jI Q₀ W₀ a:=by
  obtain ⟨x,hx,z,hz,rfl⟩:=mem_sub.mp hy
  have hs:=A₀.sub_mem (hp _ hx) (qdD hb hz)
  refine schur (f:=fun i t=>f₀ i (x-z+walk t)) hw ?_ a
  intro i hi
  have hmul:=mul_le_mul_of_nonneg_right (h i hi) (pow_nonneg ht.le m)
  rw [Finset.sum_mul] at hmul
  refine le_trans ?_ hmul
  refine sum_le_sum fun j hj => ?_
  rw [qwY m (he _ hi) (he _ hj) hb hs,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
 apply le_of_mul_le_mul_left _ (pow_pos ht m)
 change (B.card:ℝ)^m*(∑ x∈P,g x)≤_
 calc
  _ = ∑ _∈T, ∑ x∈P,g x:=by
    simp [T,nsmul_eq_mul]
  _ ≤ ∑ t∈T, ∑ y∈D,g (y+walk t):=sum_le_sum fun t _=>qpQ t g hg P
  _≤_:=by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ hc).trans_eq ?_
    rw [nsmul_eq_mul]; unfold D; ring
lemma jI.nonneg (hw : ∀ i∈Q₀,0≤ W₀ i) (a:ι₀→ℂ) :
  0≤ jI Q₀ W₀ a:=
 sum_nonneg fun i hi=>mul_nonneg (hw i hi) (sq_nonneg _)
lemma pairing {d:ℂ→ℂ}
  (a:ι₀→ℂ) (ha : ∀ i,a i=conj (∑ x∈V,d x*f₀ i x)) :
  ∑ x∈V,d x*blend Q₀ W₀ a f₀ x=(jI Q₀ W₀ a:ℂ):=by
 simp only [blend,Finset.mul_sum,jI,Complex.ofReal_sum]
 rw [sum_comm]
 refine sum_congr rfl fun i _ => ?_
 simp_rw [mul_left_comm (d _) ((W₀ i:ℂ)*a i)]
 rw [←Finset.mul_sum,ha,mul_assoc,mul_comm (conj _),Complex.mul_conj,
  Complex.normSq_eq_norm_sq,Complex.norm_conj,Complex.ofReal_mul]
set_option maxHeartbeats 1800000 in
lemma qcd.dual (h:qcd P Q₀ W₀ f₀ C)
  (hw : ∀ i∈Q₀,0≤ W₀ i) (hc:0≤ C) (hv:V⊆P) (d:ℂ→ℂ) :
  ∑ i∈Q₀,W₀ i * ‖∑ x∈V,d x*f₀ i x‖^2≤ C * ∑ x∈V, ‖d x‖^2:=by
 let a i:=conj (∑ x∈V,d x*f₀ i x)
 have hp:=pairing (V:=V) (W₀:=W₀) (Q₀:=Q₀) (f₀:=f₀) (d:=d) a (fun i=>rfl)
 have he:jI Q₀ W₀ a = ∑ i∈Q₀,W₀ i * ‖∑ x∈V,d x*f₀ i x‖^2:=by
  simp only [jI,a,Complex.norm_conj]
 have hn:=jI.nonneg hw a
 have hl:jI Q₀ W₀ a ≤ ∑ x∈V, ‖d x‖ * ‖blend Q₀ W₀ a f₀ x‖:=by
  rw [←Real.norm_of_nonneg hn,←Complex.norm_real,←hp]
  simpa only [norm_mul] using norm_sum_le V (fun x=>d x*blend Q₀ W₀ a f₀ x)
 rw [←he]
 by_cases hz:jI Q₀ W₀ a=0
 ·rw [hz]; positivity
 apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
 rw [←sq]
 refine (pow_le_pow_left₀ hn hl _).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
 rw [mul_comm C,mul_assoc]
 exact mul_le_mul_of_nonneg_left
  ((sum_le_sum_of_subset_of_nonneg hv (fun x _ _=>sq_nonneg _)).trans (h a))
  (sum_nonneg fun x _=>sq_nonneg _)
end ql
namespace ql
open qa.qw
variable {α:Type} {A₀:AddSubgroup ℂ} {Ξ Ψ:ℂ→ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ} {ψ:AddChar Γ ℂ}
def q (Γ:Type) [Fintype Γ]:ℝ:=Fintype.card Γ
lemma qpP (x y:Γ) :
  ∑ ψ:AddChar Γ ℂ,ψ x*conj (ψ y)=if x=y then (q Γ:ℂ) else 0:=by
 simp_rw [←AddChar.map_neg_eq_conj, ←AddChar.map_add_eq_mul, ←sub_eq_add_neg]
 rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
 simp [q]
def tone (r:ℂ→Γ) (ψ:AddChar Γ ℂ) (x:ℂ):=ψ (r x)
def ji (A:AddSubgroup ℂ) (r:ℂ→Γ):Prop:=
 ∀ x∈A, ∀ y∈A,r (x+y)=r x+r y
lemma ji.phase (ha:ji A₀ r₀) (ψ:AddChar Γ ℂ):Phase A₀ (tone r₀ ψ):=
 ⟨fun _=>ψ.norm_apply _,fun x hx y hy=>by simp only [tone,ha _ hx _ hy,AddChar.map_add_eq_mul]⟩
def overlap (B:Finset ℂ) (Ξ Ψ:ℂ→ℂ):=‖corr B Ξ Ψ‖ / B.card
lemma qkk (h:Phase A₀ Ξ) (h':Phase A₀ Ψ) (B:Finset ℂ) :
  overlap B Ξ Ψ≤1:=by
 apply div_le_one_of_le₀ _ (by positivity)
 refine (norm_sum_le ..).trans_eq ?_
 simp [h.unit,h'.unit]
lemma qkl (B:Finset ℂ) (Ξ Ψ:ℂ→ℂ):0≤ overlap B Ξ Ψ:=by
 unfold overlap; positivity
def pop {α:Type} (r:ℂ→α) (V:Finset ℂ):ℝ:=(V.image r).card
lemma qtj (r:ℂ→α) (V:Finset ℂ):0≤ pop r V:=Nat.cast_nonneg _
lemma qtk (r:ℂ→α) (hv:V.Nonempty):0 < pop r V:=
 Nat.cast_pos.mpr (card_pos.mpr (hv.image _))
lemma qtl (hs:V.image r₀=univ):pop r₀ V=q Γ:=by
 simp only [pop,hs,card_univ,q]
set_option maxHeartbeats 1800000 in
lemma qgl (ha:ji A₀ r₀) (hu : ∀ x∈U,x∈A₀)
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
lemma qtm (ha:ji A₀ r₀) (hu : ∀ x∈U,x∈A₀)
  (hv : ∀ x∈V,x∈A₀) (hn:U.Nonempty)
  (hc:((U+V).card:ℝ)≤ C*U.card) :
  pop r₀ V≤ C*pop r₀ U:=by
 have hp:=qtk r₀ hn
 obtain ⟨B,hb,hh,he⟩:=qkB (f:=r₀) (J:=U.image r₀)
  (fun x hx=>mem_image_of_mem _ hx) hp le_rfl
  (by positivity:(0:ℝ)≤ U.card/pop r₀ U) (div_mul_cancel₀ _ hp.ne').le
 have hw:=(mul_le_mul_of_nonneg_right hh (qtj r₀ V)).trans
  ((qgl ha hu hv hb he).trans hc)
 rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hw
 apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hn):(0:ℝ) < U.card)
 exact hw.trans_eq (by ring)
end ql
namespace ql
open qa.qw
variable {A₀:AddSubgroup ℂ} {Ξ Ψ:ℂ→ℂ}
lemma qlt (h:Phase A₀ Ξ) (hu:U⊆V) :
  ‖(∑ x∈V,Ξ x) - ∑ x∈U,Ξ x‖ ≤ (V.card:ℝ) - U.card:=by
 rw [←eq_sub_of_add_eq (sum_sdiff (f:=Ξ) hu)]
 refine (norm_sum_le ..).trans_eq ?_
 simp [h.unit,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
lemma qkt (h:Phase A₀ Ξ) (hb : ∀ x∈B,x∈A₀) (hu:0∈U)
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
 refine add_le_add ?_ (qlt h h₀)
 simpa only [T,card_image_of_injOn hi] using qlt h ht
lemma qnw (h:Phase A₀ Ξ) (h':Phase A₀ Ψ)
  (hb : ∀ x∈B,x∈A₀) (hu:0∈U) (hy:y∈U) (hy':y∈A₀) :
  ‖Ξ y - Ψ y‖ * ‖corr B Ξ Ψ‖ ≤ 2*(((B+U).card:ℝ) - B.card):=by
 have he : ‖Ξ y - Ψ y‖ = ‖Ξ y*conj (Ψ y) - 1‖:=by
  rw [←mul_one ‖_‖,←h'.unit y,←Complex.norm_conj (Ψ y),←norm_mul,sub_mul,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,h'.unit,one_pow,Complex.ofReal_one]
 rw [he]
 exact qkt (h.pairs h') hb hu hy hy'
def qcc (B U:Finset ℂ) (n:ℕ):=
 16*(n:ℝ)^2*(((B+U).card:ℝ) - B.card)≤ B.card
lemma qnx (hs:qcc B U n) (hn:1≤(n:ℝ))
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
 unfold qcc at hs
 linarith only [hs,mul_le_mul_of_nonneg_left
  (qnw h h' hb hu hy (hu' _ hy)) (by positivity:(0:ℝ)≤8*(n:ℝ)^2),
  mul_le_mul_of_nonneg_left hc (by positivity:(0:ℝ) ≤ ‖Ξ y - Ψ y‖ * (8*n))]
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U:Finset ℂ} {x y t:ℂ} {m n:ℕ}
variable {u v:ℂ} {e h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
variable {A₀:AddSubgroup ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ}
lemma ji.zero (ha:ji A₀ r₀):r₀ 0=0:=by
 have h:=ha _ A₀.zero_mem _ A₀.zero_mem
 rw [add_zero] at h
 exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma ji.neg (ha:ji A₀ r₀) (hx:x∈A₀):r₀ (-x) = -r₀ x:=by
 symm
 apply neg_eq_of_add_eq_zero_left
 rw [←ha _ (A₀.neg_mem hx) _ hx,neg_add_cancel,ha.zero]
lemma ji.sub (ha:ji A₀ r₀) (hx:x∈A₀) (hy:y∈A₀) :
  r₀ (x-y)=r₀ x - r₀ y:=by
 rw [sub_eq_add_neg,ha _ hx _ (A₀.neg_mem hy),ha.neg hy,sub_eq_add_neg]
lemma ji.sums (ha:ji A₀ r₀) (hv : ∀ x∈V,x∈A₀) (m:ℕ) :
  m • V.image r₀⊆(m • V).image r₀:=by
 induction m with
 | zero=>rw [zero_smul,zero_smul]; change ({0} : Finset Γ)⊆({0} : Finset ℂ).image r₀; simp [ha.zero]
 | succ m ih =>
  rw [succ_nsmul,succ_nsmul]
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_add.mp ht
  obtain ⟨u,hu,rfl⟩:=mem_image.mp (ih hx)
  obtain ⟨v,hv',rfl⟩:=mem_image.mp hy
  exact mem_image.mpr ⟨u+v,add_mem_add hu hv',ha _ (qdD hv hu) _ (hv _ hv')⟩
lemma missed (ha:ji A₀ r₀) (hv : ∀ x∈V,x∈A₀) (hz:0∈V)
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
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P V U A B:Finset ℂ} {x y z:ℂ} {Y K:ℝ} {n:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
variable {A₀:AddSubgroup ℂ}
variable {Γ:Type} [AddCommGroup Γ] [Fintype Γ] {r₀:ℂ→Γ}
variable {U':Finset ℂ}
structure qbv (A:AddSubgroup ℂ) (P B U V:Finset ℂ) (n:ℕ) (K Y:ℝ):Prop where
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
 smooth:qcc B U n
 small:((U+U).card:ℝ)≤ K*U.card
 double:((P+P).card:ℝ)≤ K*P.card
 triple:((P-P+P).card:ℝ)≤ K*P.card
 mixed:((P+U).card:ℝ)≤ K*P.card
 sumset:((P - 4 • B).card:ℝ)≤ K*P.card
namespace qbv
variable (h₀:qbv A₀ P B U V n K Y)
include h₀
lemma pos:0 < K:=zero_lt_one.trans_le h₀.cost
lemma inU : ∀ x∈U,x∈A₀:=fun _ hx=>h₀.inB _ (h₀.sub' hx)
lemma qvh (ha:ji A₀ r₀):pop r₀ U≤ K*pop r₀ P:=
 qtm ha h₀.inP h₀.inU h₀.nonempty h₀.mixed
lemma qiN (ha:ji A₀ r₀) (he:U.image r₀=univ):q Γ≤ K*pop r₀ P:=
 (qtl he).symm.le.trans (h₀.qvh ha)
lemma classes (ha:ji A₀ r₀)
  (hs:U'⊆P) (he : ∀ x∈U', ∀ y∈U',r₀ x=r₀ y) :
  (U'.card:ℝ)*pop r₀ P≤ K*P.card:=
 (qgl ha h₀.inP h₀.inP hs he).trans h₀.double
lemma qoK (ha:ji A₀ r₀) (he:U.image r₀=univ)
  (hs:U'⊆P-P) (hz : ∀ x∈U',r₀ x=0) :
  (U'.card:ℝ)*q Γ≤ K^2*P.card:=by
 have hu : ∀ x∈P-P,x∈A₀:=by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩:=mem_sub.mp hx
  exact A₀.sub_mem (h₀.inP _ hy) (h₀.inP _ hz)
 have hb:=(qgl ha hu h₀.inP hs (fun x hx y hy=>(hz _ hx).trans (hz _ hy).symm)).trans
  h₀.triple
 linarith only [mul_le_mul_of_nonneg_left (h₀.qiN ha he) (Nat.cast_nonneg U'.card),
  mul_le_mul_of_nonneg_left hb h₀.pos.le]
end qbv
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P U B:Finset ℂ} {x y t z:ℂ} {s:qf} {X Y:ℝ} {k m n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v:ℂ} {a h:ℝ} {i:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
def core (β:ι→ℂ) (M:ι→ℕ):=(sides M).image (form β)
def trim (M:ι→ℕ) (m:ℕ) (i:ι):=M i/m
variable {M':ι→ℕ}
lemma qcl (β:ι→ℂ) (h:M'≤ M):core β M'⊆core β M:=by
 refine image_mono _ (show sides M'⊆sides M from ?_)
 intro x hx
 refine jb.mpr fun i => ?_
 have hi:=jb.mp hx i
 have hm:M' i≤ M i:=h i
 rw [interval,mem_Icc] at hi ⊢
 omega
lemma qfa (β:ι→ℂ) (M:ι→ℕ):0∈core β M:=
 mem_image.mpr ⟨0,qex _,by simp [form]⟩
lemma qhS (β:ι→ℂ) (M:ι→ℕ) : ∀ x∈core β M, -x∈core β M:=by
 intro x hx
 obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
 refine mem_image.mpr ⟨-u,jb.mpr fun i => ?_,by simp [form]⟩
 have hi:=jb.mp hu i
 simp only [interval,mem_Icc,Pi.neg_apply] at hi ⊢; omega
lemma qeZ (β:ι→ℂ) (M M':ι→ℕ) :
  core β M+core β M'⊆core β (M+M'):=by
 intro x hx
 obtain ⟨y,hy,z,hz,rfl⟩:=mem_add.mp hx
 obtain ⟨u,hu,rfl⟩:=mem_image.mp hy
 obtain ⟨v,hv,rfl⟩:=mem_image.mp hz
 refine mem_image.mpr ⟨u+v,jb.mpr fun i => ?_,qdz ..⟩
 have hi:=jb.mp hu i
 have hj:=jb.mp hv i
 simp only [interval,mem_Icc,Pi.add_apply] at hi hj ⊢; omega
lemma qoc (β:ι→ℂ) (M:ι→ℕ) (n:ℕ) :
  n • core β M⊆core β (n • M):=by
 induction n with
 | zero =>
  rw [zero_smul,zero_smul]
  change ({0}:Finset ℂ)⊆_
  exact singleton_subset_iff.mpr (qfa ..)
 | succ n ih =>
  rw [succ_nsmul,succ_nsmul]
  exact (add_subset_add_right ih).trans (qeZ ..)
lemma qbk (M:ι→ℕ) (m:ℕ):trim M m≤ M:=fun _=>Nat.div_le_self _ _
lemma qhT (β:ι→ℂ) (M:ι→ℕ) (m:ℕ) (hn:n≤ m) :
  n • core β (trim M m)⊆core β M:=by
 refine (qoc ..).trans (qcl _ fun i => ?_)
 simp only [Pi.smul_apply,smul_eq_mul,trim]
 exact (Nat.mul_le_mul_right _ hn).trans (Nat.mul_div_le _ _)
lemma qhA (hp:qA B β M) (hm:M'≤ M) :
  (core β M').card=(sides M').card:=by
 apply card_image_of_injOn
 apply hp.inj.mono
 intro x hx
 refine jb.mpr fun i => ?_
 have hi:=jb.mp (show x∈sides M' from hx) i
 have h:M' i≤ M i:=hm i
 rw [interval,mem_Icc] at hi ⊢
 omega
end ql
namespace ql
open qa.qw
variable {α:Type}
variable {M':ι→ℕ}
lemma qlf (M:ι→ℕ):((sides M).card:ℝ) = ∏ i,(2*(M i:ℝ)+1):=by
 rw [jZ]; push_cast; rfl
lemma qgF (h : ∀ i,2*(M i:ℝ)+1≤ X*(2*(M' i:ℝ)+1)) :
  ((sides M).card:ℝ)≤ X^Fintype.card ι*((sides M').card:ℝ):=by
 rw [qlf,qlf]
 exact (prod_le_prod (s:=univ) (fun _ _=>by positivity)
  (fun i _=>h i)).trans_eq (by rw [prod_mul_distrib,prod_const,card_univ])
lemma qlG (M:ι→ℕ) (hm:0 < m) :
  ((sides M).card:ℝ)≤(2*(m:ℝ))^Fintype.card ι*((sides (trim M m)).card:ℝ):=by
 refine qgF fun i => ?_
 have ht:M i < m*(trim M m i+1):=by
  unfold trim
  rw [mul_comm m,←Nat.div_lt_iff_lt_mul hm]
  exact Nat.lt_succ_self _
 have hh:(M i:ℝ)+1≤(m:ℝ)*((trim M m i:ℝ)+1):=by exact_mod_cast ht
 linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (trim M m i))]
lemma qwD (hp:qA B β M) (hm:M'≤ M) :
  ((core β M'+core β M').card:ℝ)≤(2:ℝ)^Fintype.card ι*(core β M').card:=by
 rw [qhA hp hm]
 refine (Nat.cast_le.mpr (card_le_card (qeZ β M' M'))).trans ?_
 refine (Nat.cast_le.mpr card_image_le).trans (qgF ?_)
 intro i
 simp only [Pi.add_apply,Nat.cast_add]
 linarith
lemma qwE (hp:qA B β M) (hm:0 < m) :
  ((B+core β (trim M m)).card:ℝ)≤ exp (Fintype.card ι/(m:ℝ))*B.card:=by
 have hd:B+core β (trim M m)⊆core β (M+trim M m):=by
  rw [←hp.image]
  exact qeZ ..
 refine (Nat.cast_le.mpr (card_le_card hd)).trans ((Nat.cast_le.mpr card_image_le).trans ?_)
 rw [←hp.size,div_eq_mul_inv,exp_nat_mul]
 refine qgF fun i => ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
 have h:0 < (m:ℝ):=by exact_mod_cast hm
 have hh:(m:ℝ)*trim M m i≤ M i:=by exact_mod_cast Nat.mul_div_le (M i) m
 simp only [Pi.add_apply,Nat.cast_add]
 field_simp
 linarith only [hh]
lemma qwG (hp:qA B β M) (hm:0 < m) (hn:1≤(n:ℝ))
  (hc:32*(n:ℝ)^2*Fintype.card ι≤ m) :
  qcc B (core β (trim M m)) n:=by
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
 have hd:=(qwE hp hm).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg B.card))
 unfold qcc
 linarith only [mul_le_mul_of_nonneg_left hd (by positivity:(0:ℝ)≤16*(n:ℝ)^2),
  mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg B.card)]
end ql
namespace ql
open qa.qw
variable {A₀:AddSubgroup ℂ}
def window (β:ι→ℂ) (M:ι→ℕ) (m:ℕ):=core β (trim M m)
def inner (β:ι→ℂ) (M:ι→ℕ) (m:ℕ):=window β (trim M m) m
lemma qjd (hp:qA B β M) (hm:0 < m) :
  (B.card:ℝ)≤(2*(m:ℝ))^(2*Fintype.card ι)*(inner β M m).card:=by
 unfold inner window
 rw [qhA hp ((qbk _ _).trans (qbk _ _)),←hp.size]
 refine (qlG M hm).trans ?_
 refine (mul_le_mul_of_nonneg_left (qlG (trim M m) hm) (by positivity)).trans_eq ?_
 rw [two_mul (Fintype.card ι),pow_add,mul_assoc]
lemma qcu (hs:Small P k) (hk:(k:ℝ)≤ X) (h:m+n≤33) :
  ((m • P - n • P).card:ℝ)≤ exp (33*X)*P.card:=by
 refine (hs.growth m n).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
 exact mul_le_mul (by exact_mod_cast h) hk (by positivity) (by norm_num)
set_option maxHeartbeats 1800000 in
lemma qwF (a:Chart P ι) (hs:Small P k)
  (hk:(k:ℝ)≤ X) (hr:(Fintype.card ι:ℝ)≤ X) (ha : ∀ t∈P,t∈A₀)
  (hm:0 < m) (hn:1≤(n:ℝ)) (hnm:3*n≤ m)
  (hc:32*(n:ℝ)^2*Fintype.card ι≤ m)
  (hy:(2*(m:ℝ))^(2*Fintype.card ι)*(2*exp (33*X)*Y)≤ a.U.card) :
  qbv A₀ P a.U (window a.β a.M m) (inner a.β a.M m) n (exp (33*X)) Y:=by
 have hx:=(Nat.cast_nonneg _).trans hk
 have h₀:window a.β a.M m⊆a.U:=(qcl _ (qbk _ _)).trans a.proper.image.subset
 have h₁:=a.inside
 refine ⟨hn,one_le_exp_iff.mpr (by positivity),ha,?_,hs.nonempty,qfa ..,qhS _ _,
  qcl _ (qbk _ _),h₀,qhT _ _ m hnm,?_,qwG a.proper hm hn hc,
  ?_,?_,?_,?_,?_⟩
 ·intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp (h₁ ht)
  exact A₀.sub_mem (qdD ha hx) (qdD ha hy)
 ·exact le_of_mul_le_mul_left (hy.trans (qjd a.proper hm)) (by positivity)
 ·refine (qwD a.proper (qbk _ m)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have he:(2:ℝ)≤ exp 1:=by linarith only [add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) he _).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  linarith only [hx,hr]
 ·simpa only [two_smul,zero_smul,sub_zero] using qcu hs hk (m:=2) (n:=0) (by decide)
 ·rw [sub_add_eq_add_sub]
  simpa only [two_smul,one_smul] using qcu hs hk (m:=2) (n:=1) (by decide)
 ·refine (Nat.cast_le.mpr (card_le_card (add_subset_add_left (s:=P) (h₀.trans h₁)))).trans ?_
  rw [←add_sub_assoc,←succ_nsmul']
  exact qcu hs hk (by decide)
 ·refine (Nat.cast_le.mpr (card_le_card (sub_subset_sub_left (s:=P)
    (nsmul_subset_nsmul_left (n:=4) h₁)))).trans ?_
  rw [nsmul_sub,←mul_nsmul,sub_sub_eq_add_sub,←succ_nsmul']
  exact qcu hs hk (by decide)
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {x y p z:ℂ} {H K:ℝ} {m n:ℕ} {F:qb}
variable {v:ℂ} {e h T:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ:F.K →+* ℂ}
namespace ql
open qa.qw
variable {ι₀:Type}
variable {I:Finset ι₀}
open qj qa.qr
variable {p₀:Place F.K} {T₀:Finset (Place F.K)}
abbrev integral (F:qb):AddSubgroup ℂ:=F.evalC.range.toAddSubgroup
lemma jc (hx:Whole F x H):x∈integral F:=by
 obtain ⟨v,_,he⟩:=(qaH ..).mp hx
 exact ⟨v,he⟩
def reprZ (F:qb):=Function.invFun F.evalC
lemma qec (F:qb) (z:𝓞 F.K):reprZ F (F.evalC z)=z:=
 Function.leftInverse_invFun F.qaT _
lemma jv (hx:x∈integral F):F.evalC (reprZ F x)=x:=by
 obtain ⟨z,rfl⟩:=hx
 rw [qec]
lemma in_K (hx:x∈integral F):x∈F.K:=by
 obtain ⟨z,rfl⟩:=hx
 exact (algebraMap (𝓞 F.K) F.K z).property
lemma qkR (hx:Whole F x H):reprZ F x∈qh.box F.K H:=by
 obtain ⟨v,hv,he⟩:=(qaH ..).mp hx
 change F.evalC v=x at he
 rw [←he,qec]
 exact hv
lemma qed (hx:x∈integral F) (hn:x≠0):reprZ F x≠0:=
 fun he=>hn ((jv hx).symm.trans (by rw [he,map_zero]))
lemma qcR (hx:x∈integral F) (hn:x≠0) (p:Place F.K) :
  step F x p=(ord p (qi (reprZ F x)):ℤ):=
 (congrArg (fun z=>step F z p) (jv hx).symm).trans (qeg (qed hx hn) _)
lemma que (hx:x∈integral F) (hy:y∈integral F) :
  reprZ F (x+y)=reprZ F x+reprZ F y:=by
 apply F.qaT
 rw [jv ((integral F).add_mem hx hy),map_add,jv hx,jv hy]
lemma quf (hx:x∈integral F) (hy:y∈integral F) :
  reprZ F (x*y)=reprZ F x*reprZ F y:=by
 apply F.qaT
 rw [jv (show x*y∈integral F from F.evalC.range.mul_mem hx hy),
  map_mul,jv hx,jv hy]
abbrev vm (I:NZ L₀):=(𝓞 L₀) ⧸ I.val
noncomputable instance resFintype (I:NZ L₀):Fintype (vm I):=
 @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot I.val
  (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
lemma quk (I:NZ L₀):Fintype.card (vm I)=Ideal.absNorm I.val:=by
 rw [←Nat.card_eq_fintype_card,Ideal.absNorm_apply]
 rfl
lemma res_q (I:NZ L₀):q (vm I)=sizeI I:=by rw [q,quk,sizeI]
def residue (F:qb) (I:NZ F.K) (x:ℂ):vm I:=
 Ideal.Quotient.mk I.val (reprZ F x)
lemma qeC (I:NZ F.K):ji (integral F) (residue F I):=
 fun _ hx _ hy=>by simp only [residue,que hx hy,map_add]
lemma quj (I:NZ F.K) (x:ℂ) :
  residue F I x=0 ↔ I.val ∣ qi (reprZ F x):=by
 rw [residue,Ideal.Quotient.eq_zero_iff_mem,Ideal.dvd_iff_le,qh.qi,
  Ideal.span_singleton_le_iff_mem]
lemma lives (p:Place L₀) :
  p.asIdeal.LiesOver (Ideal.span {(prime p:ℤ)}):=by
 have hp:=va.qfm p
 rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] at hp
 rw [Ideal.liesOver_span_iff p.isPrime.ne_top (Nat.prime_iff_prime_int.mp (natPrime p)),
  map_natCast]
 exact hp
lemma qjX (p:Place L₀) (n:ℕ) :
  (n:𝓞 L₀)∈p.asIdeal ↔ prime p ∣ n:=by
 rw [←Int.natCast_dvd_natCast,←Ideal.mem_span_singleton,
  (lives p).over,Ideal.mem_under,map_natCast]
lemma qY {v:𝓞 L₀} (hv:v≠0):qi v≠0:=by
 rw [qh.qi,Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
 exact hv
lemma qbM (p:Place L₀) (hn:n≠0) :
  1≤ ord p (qi (n:𝓞 L₀)) ↔ prime p ∣ n:=by
 rw [qac _ (qY (Nat.cast_ne_zero.mpr hn)),pow_one,Ideal.dvd_iff_le,
  qh.qi,Ideal.span_singleton_le_iff_mem,qjX]
def packet (T:Finset (Place L₀)) (m:ℕ):NZ L₀:=
 ⟨factors T^m,mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (qaU _))⟩
lemma qbc (T:Finset (Place L₀)) (m:ℕ) :
  (packet T m).val = ∏ p∈T,p.asIdeal^m:=(prod_pow _ _ _).symm
lemma qgd (T:Finset (Place L₀)) (m:ℕ) (p:Place L₀) :
  ord p (packet T m).val=if p∈T then m else 0:=by
 rw [qbc,qkh]
lemma qcN (T:Finset (Place L₀)) (m:ℕ) :
  sizeI (packet T m)=exp (m*price T):=by
 unfold sizeI packet
 simp only [map_pow,Nat.cast_pow,Real.exp_nat_mul]
 have hp:0 < Ideal.absNorm (factors T):=
  Ideal.absNorm_pos_of_nonZeroDivisors (⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr (qaU T)⟩:NZ L₀)
 rw [←qdV,logN,Real.exp_log (Nat.cast_pos.mpr hp)]
lemma qsN (T:Finset (Place L₀)) (m:ℕ) {p:Place L₀} (hp:p∈T) :
  p.asIdeal^m ∣ (packet T m).val:=by
 rw [qbc]
 exact dvd_prod_of_mem _ hp
def qal (T:Finset (Place L₀)):=Set.InjOn prime (T:Set (Place L₀))
def label (F:qb) (m:ℕ) (T:Finset (Place F.K)):=residue F (packet T m)
lemma qko {T:Finset (Place L₀)} {I:Ideal (𝓞 L₀)} :
  (packet T m).val ∣ I ↔ ∀ p∈T,p.asIdeal^m ∣ I:=by
 refine ⟨fun h _ hp=>(qsN T m hp).trans h,fun h => ?_⟩
 rw [qbc]
 refine prod_dvd_of_isRelPrime ?_ h
 intro p _ q _ hpq
 exact (Ideal.isCoprime_of_isMaximal (show p.asIdeal≠q.asIdeal from
  fun e=>hpq (IsDedekindDomain.HeightOneSpectrum.ext e))).isRelPrime.pow
lemma qjl (hx:x∈integral F) (hn:x≠0) :
  label F m T₀ x=0 ↔ ∀ p∈T₀,(m:ℤ)≤ step F x p:=by
 rw [label,quj,qko]
 have hv:=qY (qed hx hn)
 refine forall_congr' fun p=>forall_congr' fun _ => ?_
 rw [qcR hx hn,←qac p hv]
 exact_mod_cast Iff.rfl
lemma qqN (hx:x∈integral F) (hy:y∈integral F) (hn:x≠y) :
  label F m T₀ x=label F m T₀ y ↔ ∀ p∈T₀,(m:ℤ)≤ step F (x-y) p:=by
 rw [←qjl ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn),label,
  (qeC _).sub hx hy,sub_eq_zero]
def carrierI (F:qb) (x:ℂ):NZ F.K:=
 if h:reprZ F x≠0 then
  ⟨qi (reprZ F x),mem_nonZeroDivisors_iff_ne_zero.mpr (qY h)⟩
 else 1
lemma qdn (hx:x∈integral F) (hn:x≠0) :
  (carrierI F x).val=qi (reprZ F x):=by simp [carrierI,qed hx hn]
def supp (F:qb) (x:ℂ):=qh.large (carrierI F x) (1/4)
lemma qfU (hx:x∈integral F) (hn:x≠0) :
  p₀∈supp F x ↔ 1≤ step F x p₀:=by
 have hh:1/4 < log (qd p₀):=by linarith only [qB.qax p₀]
 rw [supp,qh.qaY,and_iff_right hh,qdn hx hn,qcR hx hn]
 have he:=qac p₀ (m:=1) (qY (qed hx hn))
 rw [pow_one] at he
 exact_mod_cast he.symm
lemma qlq (hx:x∈integral F) (hn:x≠0) (p:Place F.K) :
  0≤ step F x p:=by rw [qcR hx hn]; exact Int.natCast_nonneg _
lemma qeN (hx:Whole F x H) (hn:x≠0) :
  log (sizeI (carrierI F x))≤ F.degree*log H:=by
 have he:sizeI (carrierI F x)≤ H^F.degree:=by
  rw [sizeI,qdn (jc hx) hn,qaw]
  refine (prod_le_prod (fun _ _=>norm_nonneg _) (fun σ _=>qh.qy.mp (qkR hx) σ)).trans_eq ?_
  rw [prod_const,card_univ,Embeddings.card,qb.degree]
 exact (Real.log_le_log (jQ _) he).trans_eq (Real.log_pow _ _)
lemma qvB (hx:Whole F x H) (hn:x≠0) (p:Place F.K) :
  (step F x p:ℝ)≤2*F.degree*log H:=by
 have ht:=(qfY (carrierI F x) p).trans (qeN hx hn)
 rw [qdn (jc hx) hn] at ht
 rw [qcR (jc hx) hn,Int.cast_natCast]
 linarith only [ht,mul_le_mul_of_nonneg_left (qB.qax p)
  (Nat.cast_nonneg (ord p (qi (reprZ F x))))]
lemma qvR (hx:Whole F x H) (hn:x≠0) :
  ((supp F x).card:ℝ)≤2*F.degree*log H:=by
 have hh : ∀ p∈supp F x,exp (1/2)≤ qd p:=
  fun p _=>(exp_le_exp.mpr (qB.qax p)).trans_eq (exp_log (qO p))
 have ht:=jX.qfc (Ideal.absNorm_pos_of_nonZeroDivisors (carrierI F x))
  (fun _ hp=>(qh.qaY.mp hp).2) hh
 have hu:=ht.trans (qeN hx hn)
 unfold supp
 linarith only [hu]
end ql
namespace ql
open qa.qw
open qj qa.qr
variable {p₀:Place F.K}
lemma quY (hx:x∈integral F) (hy:y∈integral F) (hn:x≠y) :
  label F 1 {p₀} x=label F 1 {p₀} y ↔ p₀∈supp F (x-y):=by
 simp [qqN hx hy hn,qfU ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn)]
end ql
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {x:ℂ} {c:qn} {n:ℕ}
variable {a b d e h:ℝ}
open qq
variable {f g₀:ℝ→ℝ} {j₀:ℝ→ℕ}
def High (f:ℝ→ℝ) (a:ℝ):=0≤ a ∧ ∀ b,a < b → ∀ᶠ x in atTop, |f x| ≤ big b x
def dust (a x:ℝ):=exp (-exp (a*x))
lemma qar (a x:ℝ):0 < dust a x:=exp_pos _
lemma qin (a x:ℝ):dust a x=(big a x)⁻¹:=exp_neg _
lemma jm (a x:ℝ):0 < big a x:=exp_pos _
lemma qmG (a x:ℝ):1≤ big a x:=one_le_exp_iff.mpr (exp_pos _).le
namespace High
lemma simple (hf:Rate f a):High f 0:=by
 refine ⟨le_rfl,fun b hb => ?_⟩
 filter_upwards [hf (a+1) (by linarith),qdj hb (a+1)] with x hx he using hx.trans he
lemma grow (a:ℝ):High (big a) (max 0 a):=by
 refine ⟨le_max_left ..,fun b hb => ?_⟩
 filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
 rw [abs_of_pos (jm ..)]
 exact qdk hx ((le_max_right ..).trans hb.le)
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
  qbx h₂ 2,qaN (hf.1.trans_lt ((le_max_left ..).trans_lt h₁)) 2] with x hx hy hp hd
 exact (abs_add_le ..).trans ((add_le_add hx hy).trans ((by nlinarith:big d x+big d x ≤
  big d x^2).trans hp))
lemma mul (hf:High f a) (hg:High g₀ b):High (fun x=>f x*g₀ x) (max a b):=by
 refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
 obtain ⟨d,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁),hg.2 d ((le_max_right ..).trans_lt h₁),
  qbx h₂ 2] with x hx hy hp
 rw [abs_mul]
 rw [sq] at hp
 exact (mul_le_mul hx hy (abs_nonneg _) (jm ..).le).trans hp
lemma pow (hf:High f a) (n:ℕ):High (fun x=>f x^n) a:=by
 refine ⟨hf.1,fun c hc => ?_⟩
 obtain ⟨b,h₁,h₂⟩:=exists_between hc
 filter_upwards [hf.2 b h₁,qbx h₂ n] with x hx hp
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
 exact (jm ..).le
end High
lemma High.division (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x/big b x≤ dust e x:=by
 have ht:=(hf.mul (High.grow e)).le (b:=b) (by
  exact max_lt hba (max_lt (hf.1.trans_lt hba) hbc))
 filter_upwards [ht] with x hx
 rw [qin,div_le_iff₀ (jm ..),le_inv_mul_iff₀ (jm ..),mul_comm]
 exact hx
lemma High.times (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x*dust b x≤ dust e x:=by
 simpa only [qin,←div_eq_mul_inv] using hf.division hba hbc
lemma High.qR (hf:High f a) (hba:a < b) (hbc:e < b) :
  ∀ᶠ x in atTop,f x/(⌈big b x⌉₊:ℝ)≤ dust e x:=by
 filter_upwards [hf.division hba hbc] with x hx
 have hp:=jm b x
 have hc:=Nat.le_ceil (big b x)
 rw [div_le_iff₀ (hp.trans_le hc)]
 exact ((div_le_iff₀ hp).mp hx).trans (mul_le_mul_of_nonneg_left hc (qar ..).le)
lemma qS (hf:High f a):High f a:=hf
lemma qT (hf:Rate f a):Rate f a:=hf
end qa.qe
namespace qa.qe
open qc qk qa.qg
variable {P U A B:Finset ℂ} {D E:Finset qf} {S:Finset qn} {g:qc} {x y p t z:ℂ} {s:qf} {c:qn} {C R J N X K:ℝ} {k n r:ℕ} {F:qb}
variable {u v w:ℂ} {a b h Z T:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace ql
open qa.qw
open qj qa.qr
open qq ql qj qa.qr
namespace qt
def amp (a X:ℝ):=⌈big a X⌉₊
def budget (X:ℝ):=exp (33*exp (0.00001*X))
def expLen (X:ℝ):=⌊exp (0.004*X)⌋₊
lemma qjt (X:ℝ):(expLen X:ℝ)≤ exp (0.004*X):=Nat.floor_le (exp_pos _).le
lemma qhm (a X:ℝ):1≤(amp a X:ℝ):=(qmG _ _).trans (Nat.le_ceil _)
end qt
end ql
namespace ql
open qa.qw
variable {α:Type}
open qj qa.qr
variable {p₀ q₀:Place F.K} {T₀ S₀:Finset (Place F.K)}
open qq ql qj qa.qr
namespace qt
variable {ω ε:ℝ}
lemma qqz (p:Place L₀) (k:ℤ) :
  (k:𝓞 L₀)∈p.asIdeal ↔ (prime p:ℤ) ∣ k:=by
 rw [←Ideal.mem_span_singleton,(lives p).over,Ideal.mem_under,algebraMap_int_eq]
 rfl
lemma qug (F:qb) (n:ℕ):reprZ F (n:ℂ)=n:=by
 rw [←map_natCast F.evalC,qec]
def road (A:Finset ℂ) (z w:ℂ) (n:ℕ):=
 (range n).filter fun i:ℕ=>w-(i:ℂ)*z∈A
lemma qus (hs : ∀ x∈A, ∀ i < n,x+(i:ℂ)*z∈B)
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
lemma qgj (F:qb) (n:ℕ):pick F (n:ℂ)=n:=by
 apply Subtype.ext
 rw [qD (in_K (jc (qaI F _)))]
 simp
def Extra (F:qb) (z v:ℂ) (p:Place F.K):Prop:=rates F v p < rates F z p
lemma qqy (p:Place L₀) (t:ℤ) :
  val p (t:L₀) < 1 ↔ (prime p:ℤ) ∣ t:=by
 rw [←qqz,←p.valuation_lt_one_iff_mem (K:=L₀)]
 change _ ↔ val p (algebraMap (𝓞 L₀) L₀ (t:𝓞 L₀)) < 1
 rw [map_intCast (algebraMap (𝓞 L₀) L₀)]
lemma qpw (hw:w∈F.K) (hz:z∈F.K)
  (hi:Extra F z (w-i*z) p₀) (hj:Extra F z (w-j*z) p₀) :
  i ≡ j [MOD prime p₀]:=by
 have hh (t:ℕ):pick F (w-t*z)=pick F w - (t:F.K)*pick F z:=by
  have hn:=in_K (jc (qaI F t))
  rw [qku hw (F.K.mul_mem hn hz),qdS hn hz,qgj]
 have he:=((val p₀).map_sub (pick F (w-i*z)) (pick F (w-j*z))).trans_lt (max_lt hi hj)
 rw [hh,hh,sub_sub_sub_cancel_left,←sub_mul,map_mul] at he
 rw [Nat.modEq_iff_dvd,←qqy,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
 by_contra! ht
 exact he.not_ge (le_mul_of_one_le_left zero_le ht)
def baseprod (T:Finset (Place L₀)):=∏ p∈T,prime p
lemma qmD (T:Finset (Place L₀)):0 < baseprod T:=
 prod_pos fun _ _=>(natPrime _).pos
lemma qht (T:Finset (Place L₀)) :
  (baseprod T:ℝ)⁻¹ = ∏ p∈T,(prime p:ℝ)⁻¹:=by
 rw [baseprod,Nat.cast_prod,prod_inv_distrib]
lemma qmC (h : ∀ p∈T₀,log (prime p)≤ Z) :
  (baseprod T₀:ℝ)≤ exp (T₀.card*Z):=by
 rw [baseprod,Nat.cast_prod,exp_nat_mul,←prod_const]
 exact prod_le_prod (fun _ _=>by positivity) fun p hp=>by
  simpa only [exp_log (qB.jG p)] using exp_le_exp.mpr (h _ hp)
lemma qnQ (ht:qal T₀)
  (h : ∀ p∈T₀,i ≡ j [MOD prime p]):i ≡ j [MOD baseprod T₀]:=by
 rw [Nat.modEq_iff_dvd,Int.ofNat_dvd_left]
 apply prod_dvd_of_isRelPrime
 ·intro p hp q hq he
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (natPrime _) (natPrime _)).mpr
    (fun hh=>he (ht hp hq hh)))
 exact fun p hp=>Int.ofNat_dvd_left.mp (Nat.modEq_iff_dvd.mp (h _ hp))
def belowLog (L₀:Type) [Field L₀] [NumberField L₀] (Z:ℝ):=
 (places L₀ (exp (Module.finrank ℚ L₀*Z))).filter fun p=>log (prime p)≤ Z
lemma qaM:p₀∈belowLog F.K Z ↔ log (prime p₀)≤ Z:=by
 rw [belowLog,mem_filter,qaZ,and_iff_right_of_imp]
 intro h
 rw [exp_nat_mul]
 have h₁:(prime p₀:ℝ)≤ exp Z:=
  (exp_log (qB.jG _)).symm.le.trans (exp_le_exp.mpr h)
 refine le_trans ?_ (pow_le_pow_left₀ (qB.jG _).le h₁ _)
 unfold qd
 exact_mod_cast va.qkb p₀
def excesses (F:qb) (Z:ℝ) (z x:ℂ):=
 (belowLog F.K Z).filter fun p=>Extra F z x p
lemma qjR:p₀∈excesses F Z z x ↔ log (prime p₀)≤ Z∧Extra F z x p₀:=by
 rw [excesses,mem_filter,qaM]
lemma qnl (ht:F.degree*k < T₀.card) :
  ∃ S⊆T₀,S.card=k∧qal S:=by
 have ht':T₀.card≤ F.degree*(T₀.image prime).card:=by
  apply card_le_mul_card_image_of_maps_to (fun _ h=>mem_image_of_mem _ h)
  exact fun n _=>Nat.cast_le (α:=ℝ) |>.mp (va.qcJ T₀ n)
 have hm:k≤(T₀.image prime).card:=
  le_of_not_ge fun h=>ht.not_ge (ht'.trans (Nat.mul_le_mul_left _ h))
 obtain ⟨U,hu,hc⟩:=exists_subset_card_eq hm
 obtain ⟨S,hs,hi,he⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=prime)
  (T₀:Set (Place F.K)) U (by rw [Set.SurjOn,←coe_image]; exact hu)
 exact ⟨S,hs,(card_image_of_injOn hi).symm.trans (by rw [he,hc]),hi⟩
lemma qsi (F:qb) (p:Place F.K) :
  prime (F.mirror.act p)=prime p:=by
 symm
 apply (Nat.Prime.dvd_iff_eq (natPrime p) (natPrime _).ne_one).mp
 rw [←qbM _ (natPrime p).ne_zero,←qfX (Nat.cast_ne_zero.mpr (natPrime p).ne_zero),
  map_natCast,qbM _ (natPrime p).ne_zero]
def qrk (F:qb) (p:Place F.K) (v:ℂ):AddSubgroup ℂ where
 carrier:={z | z∈F.K∧rates F z p≤ rates F v p}
 zero_mem':=⟨F.K.zero_mem,by rw [rates,show pick F 0=0 by simpa using qgj F 0,Valuation.map_zero]; exact zero_le⟩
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
def quota (X:ℝ):=⌈exp (0.01*X)⌉₊
def vK (F:qb) (X:ℝ):=2*F.degree*(log 2+big 0.00001 X)
def codes (F:qb) (Z X:ℝ):=
 belowLog F.K Z ×ˢ qa.qg.interval ⌈vK F X⌉₊
lemma qmF (L₀:Type) [Field L₀] [NumberField L₀] (Z:ℝ) :
  ((belowLog L₀ Z).card:ℝ)≤ Module.finrank ℚ L₀*(exp Z+1):=by
 let I:=belowLog L₀ Z
 have hh : ∀ p∈I,prime p∈range (⌊exp Z⌋₊ + 1):=by
  intro p hp
  rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos _).le]
  exact (exp_log (qB.jG _)).symm.le.trans (exp_le_exp.mpr (mem_filter.mp hp).2)
 have ht:=card_le_mul_card_image_of_maps_to hh (Module.finrank ℚ L₀)
  (fun n _=>Nat.cast_le (α:=ℝ) |>.mp (va.qcJ I n))
 rw [card_range] at ht
 refine (Nat.cast_le.mpr ht).trans ?_
 rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
 exact mul_le_mul_of_nonneg_left (by gcongr; exact Nat.floor_le (exp_pos _).le) (by positivity)
def codeCost (F:qb) (Z X:ℝ):=
 F.degree*(exp Z+1)*(2*(⌈vK F X⌉₊ : ℝ)+1)+1
lemma qnF (F:qb) (Z X:ℝ) :
  ((codes F Z X).card:ℝ)+1≤ codeCost F Z X:=by
 unfold codes codeCost
 rw [card_product,Nat.cast_mul,qcy,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
 exact add_le_add_left (mul_le_mul_of_nonneg_right (qmF _ Z) (by positivity)) _
lemma qtC:Rate (fun x=>(quota x:ℝ)) 0.01:=by
 intro a ha
 have ht:=((Rate.power 0.01).add (Rate.const 1)).le (show max 0.01 0 < a by exact max_lt ha (by linarith))
 filter_upwards [ht] with x hx
 rw [abs_of_nonneg (Nat.cast_nonneg _)]
 exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans hx
set_option maxHeartbeats 1800000 in
lemma qrT (a:ℝ) (ha:0.025≤ a) :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    ∀ r:ℕ,(r:ℝ)≤ exp (0.00001*X) →
      codeCost F (exp (a*X)) X^((r+1)*(F.degree*quota X))≤ big (a+0.012) X:=by
 apply qaG (by norm_num)
 intro F hF
 apply qai (by norm_num)
 intro r hr
 have hq:=qtC
 have hu:=((hr.add (Rate.const 1)).mul (hF.mul hq))
 have ht:Rate (fun X=>(((r X+1)*((F X).degree*quota X):ℕ):ℝ)) 0.01002:=by
  push_cast
  exact hu.mono (by norm_num)
 have hb:High (fun X=>vK (F X) X) 0.00001:=by
  have hg:=((High.simple ((Rate.const 2).mul hF)).mul
    ((High.simple (Rate.const (log 2))).add (High.grow 0.00001)))
  unfold vK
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
lemma qql :
  ∀ᶠ X in atTop, ∀ r:ℕ,(r:ℝ)≤ exp (0.00001*X) →
    (big 0.00001 X*(5*big 0.05 X)^r)^2≤ big 0.051 X:=by
 apply qai (by norm_num)
 intro r hr
 ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
lemma qev (hs:s∈P ×ˢ P):vec s∈P-P:=
 sub_mem_sub (mem_product.mp hs).2 (mem_product.mp hs).1
lemma qlg (p:Place F.K):price {p} = log (qd p):=sum_singleton ..
lemma quv (hc:c∈qc.all P):rotation c*vec c.1=vec c.2:=
 div_mul_cancel₀ _ (qbo (qH.mp hc).1)
lemma qmn (h:exp (a*X)≤ log (prime p₀)):amp a X≤ prime p₀:=
 Nat.ceil_le.mpr ((exp_le_exp.mpr h).trans_eq (exp_log (qB.jG _)))
def agrees (F:qb) (s:qf) (p:Place F.K):=
 label F 1 {p} s.1=label F 1 {p} s.2
def markedAt (F:qb) (U:Finset (Place F.K)) (s:qf):=
 U.filter (agrees F s)
def qbe (T:Finset (Place L₀)) (f:Place L₀→ℕ):NZ L₀:=
 ∏ p∈T,packet {p} (f p)
lemma qdU (T:Finset (Place L₀)) (f:Place L₀→ℕ) (p:Place L₀) :
  ord p (qbe T f)=if p∈T then f p else 0:=by
 induction T using Finset.induction_on with
 | empty =>
  have h:=qaB p (I:=1) (J:=1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  rw [qbe,prod_empty,Submonoid.coe_one,if_neg (notMem_empty p)]
  omega
 | @insert a T ha ih =>
  rw [qbe,prod_insert ha,Submonoid.coe_mul]
  change ord p ((packet {a} (f a)).val*(qbe T f).val)=_
  rw [qaB p (nonZeroDivisors.ne_zero
    (packet {a} (f a)).property) (nonZeroDivisors.ne_zero (qbe T f).property),
    qgd,ih]
  by_cases hh:p=a
  ·subst p; simp [ha]
  simp [hh]
lemma qty {B₀:Ideal (𝓞 F.K)} (h:qv F)
  (hu:qN B₀ u T₀) (hv:qN B₀ v S₀)
  (he:(packet T₀ 1).val=(packet S₀ 1).val):rates F u=rates F v:=by
 have ht:plus F u=plus F v:=by
  funext p
  rw [hu.balance,hv.balance,bit,bit,←qgd,←qgd,he]
 funext p
 apply (qcV hu.field hv.field (qW hu.unit) (qW hv.unit)).mp
 rw [qek h hu.field hu.unit,qek h hv.field hv.unit,ht]
lemma qgc (T:Finset (Place L₀)) :
  logN (packet T 1).val=price T:=by
 change log (sizeI (packet T 1))=_
 rw [qcN,log_exp,Nat.cast_one,one_mul]
set_option maxHeartbeats 1800000 in
lemma qol :
  ∀ᶠ X in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
   ∀ (S:Finset qn) (T:qn→ Finset (Place F.K)),
     (∀ c∈S,price (T c)≤ exp X) →
     ((S.image (fun c=>(packet (T c) 1).val)).card:ℝ)≤ big 1.01 X:=by
 have ht : ∀ᶠ X:ℝ in atTop,exp X+(24+16*(exp X+1))*exp (0.00001*X)≤ exp (1.01*X):=by
  have h : ∀ᶠ X:ℝ in atTop,exp (1*X)+(24+16*(exp (1*X)+1))*exp (0.00001*X)≤ exp (1.01*X):=by
    with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
  simpa only [one_mul] using h
 filter_upwards [ht] with X h F hd S T he
 refine le_trans (qB.qdB (exp_pos X).le ?_) (exp_le_exp.mpr (le_trans ?_ h))
 ·intro I hi
  obtain ⟨c,hc,rfl⟩:=mem_image.mp hi
  exact ⟨nonZeroDivisors.ne_zero (packet (T c) 1).property,(qgc _).le.trans (he c hc)⟩
 unfold qB.bonus
 apply add_le_add_right
 exact mul_le_mul (by linarith [log_le_sub_one_of_pos (show 0 < exp X+1 by positivity)])
  hd (Nat.cast_nonneg _) (by positivity)
def qbw (X:ℝ) (S:Finset qn):=
 ((S.image rotation).card:ℝ)≤ big 1.1 X
lemma qbw.mono (h:qbw X S) {S':Finset qn} (hs:S'⊆S) :
  qbw X S':=le_trans (Nat.cast_le.mpr (card_le_card (image_mono _ hs))) h
set_option maxHeartbeats 1800000 in
lemma qmT [DecidableEq α] (col:qf→α)
  (hm:((E.image col).card:ℝ)≤ distinctDistances P*exp (0.04*X))
  (hc:((qU E col \ S).card:ℝ)≤ω*exp (0.22*X)*(P.card:ℝ)^3)
  (_hw:0≤ω):qK.qaJ P S E ω X:=by
 intro A ha
 have hh:=qhQ (S:=A) (f:=col) (fun _ h=>mem_image_of_mem col (ha h))
 have hr:=Nat.cast_le (α:=ℝ) |>.mpr hh
 rw [Nat.cast_mul,Nat.cast_pow] at hr
 refine hr.trans ?_
 ·refine mul_le_mul hm ?_ (Nat.cast_nonneg _) (by positivity)
  have hs:qU A col \ S⊆qU E col \ S:=
    sdiff_subset_sdiff (qck ha col) Subset.rfl
  have ht:qU A col ∩ S⊆S ∩ A ×ˢ A:=by
    intro c h
    obtain ⟨h₁,h₂⟩:=mem_inter.mp h
    obtain ⟨hl,hr,_⟩:=qH.mp h₁
    exact mem_inter.mpr ⟨h₂,mem_product.mpr ⟨hl,hr⟩⟩
  rw [←card_sdiff_add_card_inter (qU A col) S,Nat.cast_add,add_comm]
  exact add_le_add (Nat.cast_le.mpr (card_le_card ht))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hc)
lemma qoV (ha:0 < a) (b:ℝ) :
  ∀ᶠ X in atTop,dust a X≤ exp (-b*X):=by
 have hh : ∀ᶠ X:ℝ in atTop,b*X≤ exp (a*X):=by with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith); assumption
 filter_upwards [hh] with X hx
 exact exp_le_exp.mpr (by linarith)
namespace qJ
variable [DecidableEq α] {I J:Finset α} {f:α→ℝ} {i₀:α}
def chunks (k:ℕ) (I:Finset α):=I.powerset.filter fun S=>S.card < k
lemma jw:J∈chunks k I ↔ J⊆I∧J.card < k:=by simp [chunks]
lemma qno (hi:i₀ ∉ I) :
  chunks (k+1) (insert i₀ I)=chunks (k+1) I ∪ (chunks k I).image (insert i₀):=by
 unfold chunks
 rw [powerset_insert,filter_union,filter_image]
 congr 2
 exact filter_congr fun S hs=>by
  have ha:i₀ ∉ S:=fun h=>hi (mem_powerset.mp hs h)
  simp [card_insert_of_notMem ha]
def poly (D:Finset (Finset α)) (f:α→ℝ):ℝ:=∑ S∈D, ∏ p∈S,f p
lemma qky {D E:Finset (Finset α)}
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
lemma qho (hi:i₀ ∉ I) :
  approx (k+1) (insert i₀ I) f=approx (k+1) I f - f i₀*approx k I f:=by
 rw [approx,qno hi,qky hi (fun _ h=>(jw.mp h).1)
  (fun _ h=>(jw.mp h).1),Pi.neg_apply,neg_mul,sub_eq_add_neg]
 rfl
lemma qqV (hi:i₀ ∉ I) :
  level (k+1) (insert i₀ I) f=level (k+1) I f+f i₀*level k I f:=by
 rw [level,powersetCard_succ_insert hi]
 exact qky hi (fun _ h=>(mem_powersetCard.mp h).1)
  (fun _ h=>(mem_powersetCard.mp h).1) _
def avoid (I:Finset α) (f:α→ℝ):=∏ p∈I,(1 - f p)
set_option maxHeartbeats 1800000 in
lemma bound (hf : ∀ p∈I,f p∈Set.Icc 0 1) (k:ℕ) :
  |avoid I f - approx k I f| ≤ level k I f:=by
 induction I using Finset.induction_on generalizing k with
 | empty =>
  cases k with
  | zero=>simp [avoid,approx,chunks,level,poly]
  | succ k =>
    have h:chunks (k+1) (∅:Finset α) = {∅}:=by ext; simp [jw]; aesop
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
    rw [he,qho hi,qqV hi,show (1-f i)*avoid I f -
      (approx (k+1) I f - f i*approx k I f) =
      (avoid I f - approx (k+1) I f) - f i*(avoid I f - approx k I f) by ring]
    refine (abs_sub ..).trans (add_le_add (ha _) ?_)
    rw [abs_mul,abs_of_nonneg hi']
    exact mul_le_mul_of_nonneg_left (ha _) hi'
lemma qfL (hf : ∀ p∈I,0≤ f p) (ha:0≤ a) (ha':a≤1) :
  level k I (fun i=>a*f i)≤ exp (exp 1 * ∑ i∈I,f i - k*1):=by
 refine le_trans ?_ (qio hf (fun _ h=>(mem_powersetCard.mp h).imp_right
  (fun h=>h.ge)) zero_le_one)
 refine sum_le_sum fun S hs=>prod_le_prod ?_ ?_
 ·exact fun i hi=>mul_nonneg ha (hf i ((mem_powersetCard.mp hs).1 hi))
 exact fun i hi=>mul_le_of_le_one_left (hf i ((mem_powersetCard.mp hs).1 hi)) ha'
set_option maxHeartbeats 1800000 in
lemma qiw (hf : ∀ p∈I,f p∈Set.Icc 0 1) :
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
end qJ
namespace qJ
variable {Ω:Type} [DecidableEq α] {I:Finset α} {R₀:Finset Ω} {f g:α→ℝ}
variable {w:Ω→ℝ} {data:Ω→α→ℝ} {N₀:ℝ} {𝒟:Finset (Finset α)}
def scale (a:ℝ) (f:α→ℝ):=fun p=>a*f p
lemma qtg (w:Ω→ℝ) (data:Ω→α→ℝ) (N:ℝ) (f:α→ℝ)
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
def jR (w:Ω→ℝ) (data:Ω→α→ℝ) (N:ℝ) (f:α→ℝ)
  (D:Finset (Finset α)) (R:Finset Ω):=
 ∑ S∈D, |(∑ x∈R,w x * ∏ p∈S,data x p) - N * ∏ p∈S,f p|
lemma qkz (ha : |a| ≤ 1) (hd:𝒟⊆chunks (k+1) I)
  (he:jR w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*poly 𝒟 (scale a (data x))) - N₀*poly 𝒟 (scale a f)| ≤ ε:=by
 rw [qtg]
 refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
  ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _=>abs_nonneg _)).trans he))
 intro S _
 rw [abs_mul,abs_pow]
 exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
lemma qfK (hf : ∀ p∈I,0≤ f p) (ha:0≤ a) (ha':a≤1)
  (hn:0≤ N₀) (he:jR w data N₀ f (chunks (k+1) I) R₀≤ε) :
  ∑ x∈R₀,w x*level k I (scale a (data x)) ≤
    N₀*exp (exp 1 * ∑ i∈I,f i - k)+ε:=by
 have hc:I.powersetCard k⊆chunks (k+1) I:=by
  intro S hs
  exact jw.mpr ((mem_powersetCard.mp hs).imp_right fun h=>by omega)
 have hb:=(le_abs_self _).trans (qkz (by rwa [abs_of_nonneg ha]) hc he)
 have hl:level k I (scale a f)≤ exp (exp 1 * ∑ i∈I,f i - k):=by
  have hh:=qfL (k:=k) hf ha ha'
  rw [mul_one] at hh
  exact hh
 have ht:=mul_le_mul_of_nonneg_left hl hn
 unfold level at ht ⊢
 linarith only [ht,hb]
lemma qbf (hf : ∀ p∈I,f p∈Set.Icc 0 1) (ha:0≤ a) (ha':a≤1) :
  ∀ p∈I,scale a f p∈Set.Icc 0 1:=by
 intro p hp
 have h:=hf _ hp
 exact ⟨mul_nonneg ha h.1,mul_le_one₀ ha' h.1 h.2⟩
lemma qhn (ha:0≤ a) (ha':a≤1)
  (he:jR w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*approx k I (scale a (data x))) - N₀*approx k I (scale a f)| ≤ ε:=by
 have hc:chunks k I⊆chunks (k+1) I:=fun _ hs =>
  jw.mpr ((jw.mp hs).imp_right fun h=>by omega)
 have hs (g:α→ℝ) : -scale a g=scale (-a) g:=by funext p; simp [scale]
 simp only [approx,hs]
 exact qkz (by rwa [abs_neg,abs_of_nonneg ha]) hc he
set_option maxHeartbeats 1800000 in
lemma transfer (hf : ∀ p∈I,f p∈Set.Icc 0 1) (ha:0≤ a) (ha':a≤1)
  (hn:0≤ N₀) (hw : ∀ x∈R₀,0≤ w x)
  (hd : ∀ x∈R₀, ∀ p∈I,data x p∈Set.Icc 0 1)
  (he:jR w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*avoid I (scale a (data x))) - N₀*avoid I (scale a f)| ≤
    2*ε+2*N₀*exp (exp 1 * ∑ i∈I,f i - k):=by
 have h₁ : |(∑ x∈R₀,w x*avoid I (scale a (data x))) -
    (∑ x∈R₀,w x*approx k I (scale a (data x)))| ≤
    N₀*exp (exp 1 * ∑ i∈I,f i - k)+ε:=by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum ?_)
    (qfK (fun _ h=>(hf _ h).1) ha ha' hn he))
  intro x hx
  rw [←mul_sub,abs_mul,abs_of_nonneg (hw _ hx)]
  exact mul_le_mul_of_nonneg_left (bound (qbf (hd _ hx) ha ha') k) (hw _ hx)
 have h₂:=qhn ha ha' he
 have h₃ : |N₀*approx k I (scale a f) - N₀*avoid I (scale a f)| ≤
    N₀*exp (exp 1 * ∑ i∈I,f i - k):=by
  rw [←mul_sub,abs_mul,abs_of_nonneg hn,abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ hn
  have hh:=qfL (k:=k) (fun _ h=>(hf _ h).1) ha ha'
  rw [mul_one] at hh
  exact (bound (qbf hf ha ha') k).trans hh
 refine (abs_sub_le _ (∑ x∈R₀,w x*approx k I (scale a (data x))) _).trans ?_
 refine le_trans (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃))) ?_
 exact le_of_eq (by ring)
set_option maxHeartbeats 1800000 in
lemma qps (hf : ∀ p∈I,f p∈Set.Icc 0 1) (ha:0≤ a) (ha':a≤1)
  (hn:0≤ N₀) (hw : ∀ x∈R₀,0≤ w x)
  (hd : ∀ x∈R₀, ∀ p∈I,data x p∈Set.Icc 0 1)
  (he:jR w data N₀ f (chunks (k+1) I) R₀≤ε) :
  |(∑ x∈R₀,w x*avoid I (scale a (data x))) - N₀*exp (-(a * ∑ i∈I,f i))| ≤
    2*ε+N₀*(2*exp (exp 1 * ∑ i∈I,f i - k) + ∑ p∈I,(f p)^2):=by
 have hh:=transfer hf ha ha' hn hw hd he
 have ht : |avoid I (scale a f) - exp (-(a * ∑ i∈I,f i))| ≤ ∑ p∈I,(f p)^2:=by
  rw [Finset.mul_sum]
  refine (qiw (qbf hf ha ha')).trans (sum_le_sum ?_)
  intro i hi
  exact pow_le_pow_left₀ ((qbf hf ha ha' _ hi).1)
    (mul_le_of_le_one_left (hf _ hi).1 ha') 2
 refine (abs_sub_le _ (N₀*avoid I (scale a f)) _).trans ?_
 rw [←mul_sub N₀,abs_mul,abs_of_nonneg hn]
 exact (add_le_add hh (mul_le_mul_of_nonneg_left ht hn)).trans_eq (by ring)
end qJ
end qt
namespace qt
open qJ
variable {I J:Finset (Place F.K)}
def chance (p:Place L₀):=(qd p)⁻¹
def volume (I:Finset (Place L₀)):=∑ p∈I,chance p
lemma vc (p:Place L₀):0 < chance p:=inv_pos.mpr (qO _)
lemma qhD (p:Place L₀):chance p∈Set.Icc (0:ℝ) 1:=
 ⟨(vc _).le,inv_le_one_of_one_le₀ (qab _).le⟩
lemma qbp (I:Finset (Place L₀)):0≤ volume I:=
 sum_nonneg fun _ _=>(vc _).le
def qs (I:Finset (Place L₀)):=exp (-volume I)
structure qbu (F:qb) (I:Finset (Place F.K)):Prop where
 stable : ∀ p∈I,F.mirror.act p∈I
 moved : ∀ p∈I,F.mirror.act p≠p
structure Half (F:qb) (J I:Finset (Place F.K)):Prop where
 separate:Disjoint I (I.image F.mirror.act)
 full:J=I ∪ I.image F.mirror.act
lemma Half.sub (h:Half F J I):I⊆J:=h.full ▸ subset_union_left
lemma Half.other (h:Half F J I) (hp:p₀∈J) (hn:p₀ ∉ I):F.mirror.act p₀∈I:=by
 rw [h.full] at hp
 obtain ⟨p,hp,rfl⟩:=mem_image.mp ((mem_union.mp hp).resolve_left hn)
 rwa [F.mirror.inv]
lemma qwV (F:qb) (I:Finset (Place F.K)) :
  volume (I.image F.mirror.act)=volume I:=by
 rw [volume,sum_image F.mirror.inv.injective.injOn]
 exact sum_congr rfl fun _ _=>by rw [chance,F.mirror.size];rfl
lemma Half.balance (h:Half F J I):volume J=2*volume I:=by
 rw [h.full,volume,sum_union h.separate]
 change volume I+volume (I.image F.mirror.act)=_
 rw [qwV,two_mul]
def passes (F:qb) (I:Finset (Place F.K)) (s:qf):=
 ∀ p∈I, ¬ agrees F s p
def qbi (F:qb) (I:Finset (Place F.K)) (D:Finset qf):=
 D.filter (passes F I)
lemma qvW:s∈qbi F I D ↔ s∈D∧passes F I s:=mem_filter
set_option maxHeartbeats 1800000 in
lemma qbu.qgU (h:qbu F I) (hp:p₀∈I) :
  ∃ J:Finset (Place F.K),qbu F J∧p₀ ∉ J∧F.mirror.act p₀ ∉ J ∧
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
lemma qhG (F:qb) (I:Finset (Place F.K)) (p:Place F.K)
  (D:Finset qf) :
  qbi F (insert p I) D=qbi F I (missing F p D):=by
 apply Finset.ext
 intro s
 simp only [qvW,passes,forall_mem_insert,missing,mem_filter]
 tauto
def vr (F:qb) (I:Finset (Place F.K)) (s:qf):=
 (1/2:ℝ)^(markedAt F I s).card
lemma qiS (h:p₀ ∉ I) :
  vr F (insert p₀ I) s =
    if agrees F s p₀ then vr F I s/2 else vr F I s:=by
 unfold vr markedAt
 rw [filter_insert]
 have hn:p₀ ∉ I.filter (agrees F s):=fun hp=>h (mem_filter.mp hp).1
 split
 ·rw [card_insert_of_notMem hn,pow_succ]; ring
 rfl
lemma qmu (hp:p₀ ∉ I) (hq:q₀ ∉ I) (hne:q₀≠p₀) (D:Finset qf) :
  (∑ s∈missing F p₀ D,vr F I s)+(∑ s∈missing F q₀ D,vr F I s) ≤
    2 * ∑ s∈D,vr F (insert p₀ (insert q₀ I)) s:=by
 have hn:p₀ ∉ insert q₀ I:=by simp [hp,hne.symm]
 rw [missing,missing,sum_filter,sum_filter,←sum_add_distrib,Finset.mul_sum]
 refine sum_le_sum fun s _ => ?_
 rw [qiS hn,qiS hq]
 have ht:0≤ vr F I s:=by unfold vr; positivity
 split_ifs <;> linarith
set_option maxHeartbeats 1800000 in
lemma qhF (h:qbu F I) (D:Finset qf) :
  ∃ J,Half F I J∧((qbi F J D).card:ℝ) ≤ ∑ s∈D,vr F I s:=by
 induction I using Finset.strongInductionOn generalizing D with
 | _ I ih =>
  rcases I.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  ·exact ⟨∅,⟨by simp,by simp⟩,by simp [qbi,vr,markedAt]; exact card_filter_le ..⟩
  obtain ⟨K,hk,hn,hq,he,hl⟩:=h.qgU hp
  have ht:K ⊂ I:=ssubset_iff_of_subset (by rw [he]; intro x hx; simp [hx]) |>.mpr
    ⟨p,hp,hn⟩
  have hm:=qmu hn hq (h.moved _ hp) D
  rw [←he] at hm
  obtain ⟨J,hj,hj'⟩:=ih K ht hk (missing F p D)
  obtain ⟨J',ha,ha'⟩:=ih K ht hk (missing F (F.mirror.act p) D)
  rcases le_total ((qbi F J (missing F p D)).card:ℝ)
      (qbi F J' (missing F (F.mirror.act p) D)).card with hy|hy
  · refine ⟨insert p J,he.symm ▸ hj.extend hn hq (h.moved _ hp),?_⟩
    rw [qhG]; linarith only [hm,hj',ha',hy]
  refine ⟨insert (F.mirror.act p) J',he.symm ▸ ha.extend' hn hq (h.moved _ hp),?_⟩
  rw [qhG]; linarith only [hm,hj',ha',hy]
lemma qnW (hr:bar F=1) (hx:x∈F.K):conj x=x:=
 congrArg (fun z:F.K=>(z:ℂ)) (DFunLike.congr_fun hr (⟨x,hx⟩:F.K))
end qt
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {x y:ℂ} {H K:ℝ} {F:qb}
variable {v:ℂ} {a b h:ℝ} {i:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {σ:F.K →+* ℂ}
namespace ql
open qa.qw
open qj qa.qr
variable {v₀:𝓞 F.K}
namespace Wide
open qq qt
set_option maxHeartbeats 1800000 in
lemma rounded (B₁:Frame F a) (hv:v₀≠0) (hb:v₀∈qh.box F.K H)
  (x₀:𝓞 F.K) :
  ∃ y₀∈qh.box F.K (F.degree*exp a*H),v₀ ∣ x₀ - y₀:=by
 let q:=B₁.basis.repr ((x₀:F.K)/(v₀:F.K))
 let y:=∑ i:Idx F,(⌊q i⌋ : 𝓞 F.K)*B₁.v i
 refine ⟨x₀ - v₀*y,qy.mpr fun σ => ?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
 have hn:(v₀:F.K)≠0:=RingOfIntegers.coe_ne_zero_iff.mpr hv
 have hq : ∑ i,(q i:ℂ)*emb σ (B₁.v i)=emb σ x₀/emb σ v₀:=by
  have hr (x:ℚ):σ (algebraMap ℚ F.K x) = ↑x:=by
    simpa only [Rat.cast_id,RingHom.comp_apply] using map_ratCast (σ.comp (algebraMap ℚ F.K)) x
  have h:=congrArg σ (B₁.basis.sum_repr ((x₀:F.K)/(v₀:F.K)))
  simp only [map_sum,Algebra.smul_def,map_mul,map_div₀, ←B₁.agrees,hr] at h
  exact h
 have hy:emb σ (x₀ - v₀*y) =
    (∑ i,((q i:ℂ) - ↑⌊q i⌋)*emb σ (B₁.v i))*emb σ v₀:=by
  simp only [y,map_sub,map_mul,map_sum,map_intCast,sub_mul,sum_sub_distrib,hq]
  rw [div_mul_cancel₀ _ (show emb σ v₀≠0 from (map_ne_zero σ).mpr hn)]
  ring
 rw [hy,norm_mul]
 refine mul_le_mul ?_ (qy.mp hb σ) (norm_nonneg _) (by positivity)
 refine (norm_sum_le _ _).trans ?_
 apply le_trans (b:=∑ _:Idx F,exp a)
 ·apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact (mul_le_mul (qpJ _) (qy.mp (B₁.size i) σ)
    (norm_nonneg _) zero_le_one).trans (one_mul _).le
 ·simp [Idx]
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {B:Finset ℂ} {y:ℂ} {R K:ℝ} {r:ℕ} {F:qb}
variable {v w:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {σ:F.K →+* ℂ}
namespace ql
open qa.qw
open qj qa.qr
namespace Wide
open qq qt
variable {I:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
structure Span (F:qb) (M₀ Λ:ℝ):Prop where
 min:100≤ M₀
 disc:delta F.K≤ M₀
 dim:(F.degree:ℝ)≤ M₀
 wide:10000*M₀^4≤Λ
def stretch (F:qb) (Λ:ℝ):=Λ/F.degree
def radius (F:qb) (M₀ Λ:ℝ):=exp (M₀+stretch F Λ)
def reach (F:qb) (Λ:ℝ):=exp (stretch F Λ/4)
lemma qfj (F:qb):1≤(F.degree:ℝ):=by
 exact_mod_cast (show 1≤ F.degree from F.qaR)
lemma qag (F:qb) (Λ:ℝ):stretch F Λ*F.degree=Λ:=
 div_mul_cancel₀ Λ (Nat.cast_ne_zero.mpr F.qaR.ne')
namespace Span
variable (env:Span F M₀ Λ)
include env
lemma pos:0 < M₀:=by linarith [env.min]
lemma long:10000*M₀^3≤ stretch F Λ:=by
 apply (le_div_iff₀ (Nat.cast_pos.mpr F.qaR)).mpr
 exact (mul_le_mul_of_nonneg_left env.dim (by have:=env.pos; positivity :
  0≤10000*M₀^3)).trans (by linarith only [env.wide])
lemma square:10000*M₀^2≤ stretch F Λ:=by
 nlinarith [mul_nonneg (sq_nonneg M₀) (show 0≤ M₀-1 by linarith [env.min]),env.long]
lemma enough:10000*M₀≤ stretch F Λ:=by nlinarith [env.square,env.min]
lemma covered:10000*M₀^2≤Λ:=by
 nlinarith [env.square,qag F Λ,qfj F,env.enough,env.pos]
lemma large:1000000≤Λ:=by nlinarith [env.covered,env.min]
set_option maxHeartbeats 1800000 in
lemma qvk (hi:I≠0) (hl:logN I≤Λ/8) (x₀:𝓞 F.K) :
  ∃ y₀∈qh.box F.K (reach F Λ),x₀ - y₀∈I:=by
 let r:=stretch F Λ
 have ds:deg F.K=(F.degree:ℝ):=rfl
 have hs:logN I+delta F.K/2+2*deg F.K ≤
    ∑ w:InfinitePlace F.K,(w.mult:ℝ)*(r/6):=by
  rw [←sum_mul,←Nat.cast_sum,InfinitePlace.sum_mult_eq]
  change _≤ deg F.K*(stretch F Λ/6)
  rw [ds]
  nlinarith [env.dim,env.disc,env.covered,env.min,qag F Λ]
 obtain ⟨v,hv,hv',h⟩:=qli hi _ hs
 obtain ⟨B⟩:=qC.frame env.disc
 obtain ⟨y,hy,hd⟩:=rounded B hv' ((qy (R:=exp (r/6))).mpr
  (fun σ=>h (InfinitePlace.mk σ))) x₀
 refine ⟨y,qy.mpr fun σ=>(qy.mp hy σ).trans ?_,Ideal.mem_of_dvd _ hd hv⟩
 calc
  _≤ exp M₀*exp (qC.height F M₀)*exp (r/6):=by
    gcongr
    linarith [env.dim,add_one_le_exp M₀]
  _≤ reach F Λ:=by
    rw [←exp_add,←exp_add,reach,exp_le_exp]
    unfold r qC.height
    nlinarith [env.min,env.dim,env.square]
end Span
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {g:qc} {x t z:ℂ} {s:qf} {J K:ℝ} {F:qb}
variable {v w:ℂ} {a b e h ρ:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
open qj qa.qr
variable {v₀ w₀:𝓞 F.K} {I₀:NZ F.K}
namespace Wide
open qq qt
variable {I J:Ideal (𝓞 F.K)}
abbrev qG (F:qb):=AddChar (𝓞 F.K) ℂ
def periodic (I:Ideal (𝓞 F.K)) (χ:qG F):Prop:=∀ x∈I,χ x=1
def extend (I₀:NZ F.K) (χ:AddChar (vm I₀) ℂ):qG F:=
 χ.compAddMonoidHom (Ideal.Quotient.mk I₀.val).toAddMonoidHom
def spectrum (I₀:NZ F.K):Finset (qG F):=
 univ.image (extend I₀)
def wave (χ:qG F) (z:ℂ):=χ (reprZ F z)
lemma nz (I₀:NZ F.K):I₀.val≠0:=nonZeroDivisors.ne_zero I₀.property
variable {χ:qG F}
lemma periodic.mono (h:periodic I χ) (hk:J≤ I):periodic J χ:=
 fun x hx=>h x (hk hx)
lemma periodic.sup (h:periodic I χ) (h':periodic J χ):periodic (I ⊔ J) χ:=by
 intro x hx
 obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hx
 rw [AddChar.map_add_eq_mul,h a ha,h' b hb,one_mul]
lemma periodic.eq (h:periodic I χ) (hv:v₀ - w₀∈I):χ v₀=χ w₀:=by
 calc
  _=χ (v₀ - w₀+w₀):=by rw [sub_add_cancel]
  _=_:=by rw [AddChar.map_add_eq_mul,h _ hv,one_mul]
lemma qdw (I₀:NZ F.K) (f:AddChar (vm I₀) ℂ) (v:𝓞 F.K) :
  extend I₀ f v=f (Ideal.Quotient.mk I₀.val v):=rfl
lemma qpt (I₀:NZ F.K):Function.Injective (extend I₀):=by
 intro f g h
 apply AddChar.ext
 intro x
 obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective x
 exact congrArg (fun t:qG F=>t v) h
lemma vf:χ∈spectrum I₀ ↔ periodic I₀.val χ:=by
 constructor
 ·intro h
  obtain ⟨f,_,rfl⟩:=mem_image.mp h
  intro x hx
  rw [qdw,Ideal.Quotient.eq_zero_iff_mem.mpr hx,AddChar.map_zero_eq_one]
 ·intro h
  let ρ:=Ideal.Quotient.mk I₀.val
  let s:=Function.invFun ρ
  have hs (x:vm I₀):ρ (s x)=x:=
    Function.rightInverse_invFun Ideal.Quotient.mk_surjective x
  have e (v:𝓞 F.K):χ (s (ρ v))=χ v:=
    h.eq (Ideal.Quotient.eq.mp (hs _))
  let f:AddChar (vm I₀) ℂ:=
    { toFun:=fun z=>χ (s z)
      map_zero_eq_one':=by rw [←map_zero ρ,e,AddChar.map_zero_eq_one]
      map_add_eq_mul':=by
       intro a b
       conv_lhs=>rw [←hs a,←hs b,←map_add,e,AddChar.map_add_eq_mul] }
  exact mem_image.mpr ⟨f,mem_univ _,AddChar.ext _ _ e⟩
lemma qgM (h:χ∈spectrum I₀):Phase (integral F) (wave χ):=by
 obtain ⟨f,_,rfl⟩:=mem_image.mp h
 exact (qeC I₀).phase f
lemma fourier (I₀:NZ F.K) (v w:𝓞 F.K) :
  ∑ χ∈spectrum I₀,χ v*conj (χ w) =
    if v - w∈I₀.val then (sizeI I₀:ℂ) else 0:=by
 rw [spectrum,sum_image (qpt _).injOn]
 simp only [qdw]
 rw [qpP,res_q,Ideal.Quotient.eq]
end Wide
namespace Wide
open qq qt
variable {I J:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
variable {χ ψ:qG F}
def Short (Λ:ℝ) (χ:qG F):Prop:=
 ∃ I₀:NZ F.K,logN I₀.val≤Λ/16∧χ∈spectrum I₀
lemma Short.phase (h:Short Λ χ):Phase (integral F) (wave χ):=by
 obtain ⟨_,_,hm⟩:=h
 exact qgM hm
lemma periodic.div (h:periodic I χ) (h':periodic J ψ) :
  periodic (I*J) (χ/ψ):=by
 intro x hx
 rw [AddChar.div_apply,h _ (Ideal.mul_le_left hx),
  h' _ (J.neg_mem (Ideal.mul_le_right hx)),mul_one]
lemma qeE (χ:qG F) (x:𝓞 F.K):wave χ (F.evalC x)=χ x:=by
 rw [wave,qec]
lemma qfo (F:qb) (x:𝓞 F.K):F.evalC x∈integral F:=⟨x,rfl⟩
lemma qvI (h:Phase (integral F) (wave ψ)) (χ:qG F) (x:ℂ) :
  wave (χ/ψ) x=wave χ x*conj (wave ψ x):=by
 have hm:=h.neg (qfo F (reprZ F x))
 rw [←map_neg,qeE,qeE] at hm
 exact congrArg (fun z=>χ (reprZ F x)*z) hm
lemma Short.apart (env:Span F M₀ Λ) (h:Short Λ χ) (h':Short Λ ψ) (hne:χ≠ψ) :
  Phase (integral F) (wave (χ/ψ)) ∧
  ∃ z∈qh.box F.K (reach F Λ),1 ≤ ‖wave (χ/ψ) (F.evalC z) - 1‖:=by
 obtain ⟨I,hi,hm⟩:=h
 obtain ⟨J,hj,hn⟩:=h'
 have hc:χ/ψ∈spectrum (I*J):=
  vf.mpr ((vf.mp hm).div (vf.mp hn))
 refine ⟨qgM hc,?_⟩
 obtain ⟨f,_,hf⟩:=mem_image.mp hc
 have hfn:f≠1:=by
  intro h
  apply hne
  apply div_eq_one.mp
  rw [←hf,h]
  exact AddChar.ext _ _ (fun x=>rfl)
 obtain ⟨x,hx⟩:=far hfn
 obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective x
 have hs:logN (I*J).val≤Λ/8:=by
  change logN (I.val*J.val)≤_
  rw [qaX (nz I) (nz J)]
  linarith
 obtain ⟨z,hz,hz'⟩:=env.qvk (nz (I*J)) hs v
 refine ⟨z,hz,?_⟩
 rw [qeE,←(vf.mp hc).eq hz',←hf,qdw]
 exact hx
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P U B:Finset ℂ} {x y z:ℂ} {H J K:ℝ} {n r:ℕ} {F:qb}
variable {v:ℂ} {h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
open qj qa.qr
namespace Wide
open qq qt
variable {J:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
def cube (F:qb) (H:ℝ):=(qh.box F.K H).image F.evalC
lemma vZ:x∈cube F H ↔ Whole F x H:=by
 constructor
 ·intro h
  obtain ⟨v,hv,rfl⟩:=mem_image.mp h
  exact ⟨(show IsIntegral ℤ (v:F.K) from v.property).map F.K.subtype.toIntAlgHom,v,rfl,qy.mp hv⟩
 ·intro h
  exact mem_image.mpr ⟨_,qkR h,jv (jc h)⟩
lemma qdr (F:qb) (h:0≤ H):0∈cube F H:=by
 exact mem_image.mpr ⟨0,qy.mpr (by simpa),map_zero _⟩
lemma qfd : ∀ x∈cube F H,x∈integral F:=
 fun _ hx=>jc (vZ.mp hx)
lemma qhY (F:qb) (h:0≤ H) :
  ((cube F H).card:ℝ)≤(2*H+1)^F.degree:=by
 rw [cube,card_image_of_injective _ F.qaT]
 exact qcg _ h
lemma qqn {J:ℝ} (h:U⊆cube F H) (hn:(n:ℝ)*H≤ J) :
  n • U⊆cube F J:=
 fun _ hx=>vZ.mpr ((Whole.nsmul (fun _ hu=>vZ.mp (h hu)) hx).mono hn)
namespace Span
def bill (M₀ Λ:ℝ):=exp (Λ+2*M₀^2)
variable (env:Span F M₀ Λ)
include env
lemma rpos:1000000≤ stretch F Λ:=by linarith [env.enough,env.min]
lemma qmE (h:P⊆cube F (radius F M₀ Λ)) :
  (P.card:ℝ)≤ bill M₀ Λ:=by
 have hh:0≤ radius F M₀ Λ:=(exp_pos _).le
 apply (Nat.cast_le.mpr (card_le_card h)).trans
 apply (qhY F hh).trans
 have hc:2*radius F M₀ Λ+1≤ exp (2*M₀+stretch F Λ):=by
  rw [radius,show 2*M₀+stretch F Λ=M₀+(M₀+stretch F Λ) by ring,exp_add M₀ (M₀+stretch F Λ)]
  have h1:1≤ exp (M₀+stretch F Λ):=one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
  nlinarith [add_one_le_exp M₀,env.min]
 refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
 rw [←exp_nat_mul,bill,exp_le_exp]
 nlinarith [env.dim,env.min,qag F Λ]
set_option maxHeartbeats 1800000 in
lemma quQ (h:P⊆cube F (radius F M₀ Λ)) (hb:B⊆cube F (exp (stretch F Λ))) :
  ((P - (16*F.degree) • B).card:ℝ)≤ exp (Λ+3*M₀^2):=by
 let r:=stretch F Λ
 have eh:0≤ radius F M₀ Λ:=(exp_pos _).le
 have eb:exp r*(16*(F.degree:ℝ))≤ radius F M₀ Λ:=by
  rw [radius,add_comm,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hh:=add_one_le_exp (M₀/2)
  rw [show M₀=M₀/2+M₀/2 by ring,exp_add]
  nlinarith [env.min,env.dim]
 have hi:P - (16*F.degree) • B⊆cube F (2*radius F M₀ Λ):=by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩:=mem_sub.mp hx
  apply vZ.mpr
  refine ((vZ.mp (h hy)).sub (Whole.nsmul (fun _ hx=>vZ.mp (hb hx)) hz)).mono ?_
  push_cast
  change _+16*(F.degree:ℝ)*exp r≤_
  linarith
 apply (Nat.cast_le.mpr (card_le_card hi)).trans
 apply (qhY F (show 0≤2*radius F M₀ Λ by positivity)).trans
 have hc:2*(2*radius F M₀ Λ)+1≤ exp (3*M₀+stretch F Λ):=by
  rw [radius,show 3*M₀+stretch F Λ=2*M₀+(M₀+stretch F Λ) by ring,exp_add (2*M₀)]
  have h1:1≤ exp (M₀+stretch F Λ):=one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
  nlinarith [add_one_le_exp (2*M₀),env.min]
 refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
 rw [←exp_nat_mul,exp_le_exp]
 nlinarith [env.dim,env.min,qag F Λ]
end Span
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {U B:Finset ℂ} {x:ℂ} {k n r:ℕ} {F:qb}
variable {a h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
open qj qa.qr
namespace Wide
open qq qt
variable {M₀ Λ:ℝ}
namespace Span
variable (env:Span F M₀ Λ)
include env
set_option maxHeartbeats 1800000 in
lemma cushion :
  ∃ B⊆cube F (exp (stretch F Λ)),B.Nonempty ∧
    2*(((B+cube F (reach F Λ)).card:ℝ) - B.card)≤ exp (-(stretch F Λ/8))*B.card:=by
 let r:=stretch F Λ
 let U:=cube F (reach F Λ)
 let n:=⌈16*Λ*exp (r/8)⌉₊
 let a:=exp (-(r/8))/4
 have hr:1000000≤ r:=env.rpos
 have hr':10000*(F.degree:ℝ)≤ r:=by unfold r; linarith [env.enough,env.dim]
 have hr2:r*F.degree=Λ:=qag F Λ
 have hn:(n:ℝ)*reach F Λ≤ exp r:=by
  have hl:0 < Λ:=by linarith [env.large]
  have h1:(n:ℝ)≤(16*Λ+1)*exp (r/8):=by
    exact (Nat.ceil_lt_add_one (by positivity:0≤16*Λ*exp (r/8))).le.trans
      (by linarith [add_one_le_exp (r/8)])
  have h2:16*Λ+1≤ exp (r/2):=by
    rw [show r/2=r/4+r/4 by ring,exp_add]
    nlinarith [add_one_le_exp (r/4)]
  unfold reach
  change (n:ℝ)*exp (r/4)≤_
  refine (mul_le_mul_of_nonneg_right (h1.trans
    (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)) (exp_pos _).le).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith
 have small (k:ℕ) (h:k≤ n):k • U⊆cube F (exp r):=
  qqn (Subset.refl _) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (exp_pos _).le).trans hn)
 have hh:(n:ℝ)*a≥4*Λ:=by
  calc
    _≥(16*Λ*exp (r/8))*a:=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by unfold a; positivity)
    _=4*Λ:=by rw [show a=(exp (r/8))⁻¹/4 by unfold a; rw [exp_neg]]; field_simp; ring
 have hw:((n • U).card:ℝ) < exp (n*a):=by
  have sub:n • U⊆cube F (radius F M₀ Λ):=fun x hx=>vZ.mpr
    ((vZ.mp (small n le_rfl hx)).mono (exp_le_exp.mpr (by unfold r; linarith [env.min])))
  apply (env.qmE sub).trans_lt
  rw [bill,exp_lt_exp]
  linarith [env.covered,env.large]
 have ha:0 < a:=by unfold a; positivity
 have hb:a≤1/4:=by
  unfold a
  gcongr
  exact exp_le_one_iff.mpr (by linarith)
 obtain ⟨k,hk,h⟩:=qvf ha hb hw
 exact ⟨k • U,small k hk.le,
  ⟨0,Finset.zero_mem_nsmul (qdr F (exp_pos _).le)⟩,
  by rw [show exp (-(stretch F Λ/8))=4*a by unfold a r; ring]; exact h⟩
end Span
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {U B:Finset ℂ} {x z:ℂ} {F:qb}
variable {b d h:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
variable {α:Type}
open qj qa.qr
namespace Wide
open qq qt
variable {M₀ Λ:ℝ}
variable {χ ψ:qG F} {𝒳:Finset (qG F)}
namespace Span
variable (env:Span F M₀ Λ)
include env
lemma qov (hb:B⊆cube F (exp (stretch F Λ))) (hn:B.Nonempty)
  (hm:2*(((B+cube F (reach F Λ)).card:ℝ) - B.card)≤ exp (-(stretch F Λ/8))*B.card)
  (h:Short Λ χ) (h':Short Λ ψ) (he:χ≠ψ) :
  (‖corr B (wave χ) (wave ψ)‖ / B.card)^(16*F.degree)≤ exp (-2*Λ):=by
 obtain ⟨ha,z,hz,hf⟩:=h.apart env h' he
 have ht:=qkt ha (fun x hx=>qfd x (hb hx))
  (qdr F (exp_pos _).le) (mem_image_of_mem F.evalC hz) (qfo F z)
 have hc:corr B (wave χ) (wave ψ) = ∑ x∈B,wave (χ/ψ) x:=
  sum_congr rfl (fun x _=>(qvI h'.phase χ x).symm)
 rw [hc]
 have hd:0 < (B.card:ℝ):=Nat.cast_pos.mpr hn.card_pos
 have hl:=(div_le_iff₀ hd).mpr ((le_mul_of_one_le_left (norm_nonneg _)
  hf).trans (ht.trans hm))
 apply (pow_le_pow_left₀ (by positivity) hl _).trans
 rw [←exp_nat_mul,exp_le_exp]
 push_cast
 linarith [qag F Λ]
set_option maxHeartbeats 1800000 in
lemma qwh (hs : ∀ χ∈𝒳,Short Λ χ) :
  qcd (cube F (radius F M₀ Λ)) 𝒳 (fun _=>1) wave
    (exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))):=by
 obtain ⟨B,hb,hn,hm⟩:=env.cushion
 have h:qdb B 𝒳 (fun _=>1) wave (16*F.degree) (1+𝒳.card*exp (-2*Λ)):=by
  intro χ hχ
  apply le_trans (b:=∑ ψ∈𝒳,((if χ=ψ then (1:ℝ) else 0)+exp (-2*Λ)))
  · apply sum_le_sum
    intro ψ hψ
    rw [one_mul]
    split
    ·exact (pow_le_one₀ (qkl B _ _)
       (qkk (hs χ hχ).phase (hs ψ hψ).phase B)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · rename_i he
      rw [zero_add]
      exact env.qov hb hn hm (hs χ hχ) (hs ψ hψ) he
  ·rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _=>(1:ℝ)) hχ,sum_const,nsmul_eq_mul]
 intro f
 apply (h.lift (fun _ _=>zero_le_one) (fun χ hχ=>(hs χ hχ).phase)
  hn (fun x hx=>qfd x (hb hx)) qfd f).trans
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (env.quQ (Subset.refl _) hb) (by positivity))
  (jI.nonneg (fun _ _=>zero_le_one) _)
set_option maxHeartbeats 1800000 in
lemma qvY (hs : ∀ χ∈𝒳,Short Λ χ) :
  qcd (cube F (radius F M₀ Λ)) 𝒳 (fun _=>1) wave
    (exp (Λ+4*M₀^2)):=by
 have h:=env.qwh hs
 have h0:=h.dual (fun _ _=>zero_le_one) (by positivity)
  (singleton_subset_iff.mpr (qdr F (exp_pos _).le)) (fun _=>1)
 have h1 : ∀ χ∈𝒳,wave χ 0=1:=fun χ hχ=>(hs χ hχ).phase.zero
 simp only [sum_singleton,one_mul,norm_one,one_pow,mul_one] at h0
 have hc:(𝒳.card:ℝ)≤ exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)):=by
  have h' : ∑ χ∈𝒳, ‖wave χ 0‖ ^ 2 = ∑ _∈𝒳,(1:ℝ):=
    sum_congr rfl (fun χ hχ=>by rw [h1 χ hχ,norm_one,one_pow])
  rw [h'] at h0
  simpa using h0
 have hl:exp (Λ+3*M₀^2)*exp (-2*Λ)≤1/2:=by
  rw [←exp_add,show Λ+3*M₀^2 + -2*Λ = -(Λ-3*M₀^2) by ring,exp_neg]
  rw [inv_eq_one_div]
  gcongr
  linarith [env.large,env.covered,add_one_le_exp (Λ-3*M₀^2)]
 have he:exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))≤ exp (Λ+4*M₀^2):=by
  apply le_trans (b:=exp (Λ+3*M₀^2)*2)
  ·linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) 𝒳.card)]
  · rw [show Λ+4*M₀^2=(Λ+3*M₀^2)+M₀^2 by ring,exp_add (Λ+3*M₀^2)]
    gcongr
    nlinarith [add_one_le_exp (M₀^2),env.min]
 exact fun f=>(h f).trans (mul_le_mul_of_nonneg_right he
  (jI.nonneg (fun _ _=>zero_le_one) _))
lemma qll (hs : ∀ χ∈𝒳,Short Λ χ) (hu:U⊆cube F (radius F M₀ Λ))
  (d:ℂ→ℂ) :
  ∑ χ∈𝒳, ‖∑ x∈U,d x*wave χ x‖ ^ 2≤ exp (Λ+4*M₀^2) * ∑ x∈U, ‖d x‖ ^ 2:=by
 simpa only [one_mul] using
  (env.qvY hs).dual (fun _ _=>zero_le_one) (exp_pos _).le hu d
end Span
end Wide
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U A B:Finset ℂ} {S:Finset qn} {g:qc} {x y p t z:ℂ} {C H R Y K:ℝ} {r:ℕ} {F:qb}
variable {w:ℂ} {b e h T:ℝ} {i:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace ql
open qa.qw
variable {α ι₀:Type}
open qj qa.qr
variable {p₀:Place F.K} {v₀:𝓞 F.K} {I₀:NZ F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {I:Ideal (𝓞 F.K)} {Λ:ℝ}
variable {χ:qG F} {𝒳:Finset (qG F)}
variable {𝒟:Finset (Finset (Place F.K))}
lemma qkj (h:p₀ ∉ T₀):IsCoprime p₀.asIdeal (factors T₀):=by
 apply IsCoprime.prod_right
 exact fun q hq=>Ideal.isCoprime_iff_sup_eq.mpr
  (p₀.isMaximal.coprime_of_ne q.isMaximal
    (fun e=>h (IsDedekindDomain.HeightOneSpectrum.ext e ▸ hq)))
set_option maxHeartbeats 1800000 in
lemma periodic.required (hm:periodic (I*factors S₀) χ) (h : ¬periodic I χ) :
  ∃ p∈S₀, ∀ T,periodic (I*factors T) χ→ p∈T:=by
 induction S₀ using Finset.induction_on with
 | empty=>simp [factors] at hm; exact (h hm).elim
 | @insert p A hp ih =>
  by_cases hA:periodic (I*factors A) χ
  · obtain ⟨q,hq,hq'⟩:=ih hA
    exact ⟨q,mem_insert_of_mem hq,hq'⟩
  refine ⟨p,mem_insert_self _ _,fun T ht => ?_⟩
  by_contra hpt
  have e:p.asIdeal ⊔ factors T = ⊤:=
    Ideal.isCoprime_iff_sup_eq.mp (qkj hpt)
  have h1:periodic (I*factors A*p.asIdeal) χ:=by
    rw [mul_assoc,mul_comm (factors A)]
    simpa only [factors,prod_insert hp] using hm
  have h2:periodic (I*factors A*factors T) χ:=by
    rw [mul_right_comm]
    exact ht.mono Ideal.mul_le_left
  have hh:=h1.sup h2
  rw [←Ideal.mul_sup,e,Ideal.mul_top] at hh
  exact hA hh
def attachI (I₀:NZ F.K) (T:Finset (Place F.K)):=I₀*packet T 1
lemma qdh (I₀:NZ F.K) (T:Finset (Place F.K)) :
  (attachI I₀ T).val=I₀.val*factors T:=by
 change I₀.val*(packet T 1).val=_
 simp only [qbc,pow_one,factors]
lemma qhq (I₀:NZ F.K) (T:Finset (Place F.K)) :
  logN (attachI I₀ T).val=logN I₀.val+price T:=by
 change logN (I₀.val*(packet T 1).val)=_
 rw [qaX (nz _) (nz _),qgc]
def prob (S₀:Finset (Place L₀)):=∏ p∈S₀,chance p
lemma qbR (T:Finset (Place L₀)):0 < prob T:=
 prod_pos (fun _ _=>vc _)
lemma qtu {T U:Finset (Place L₀)} (h:Disjoint T U) :
  prob (T ∪ U)=prob T*prob U:=prod_union h
lemma qtv (T:Finset (Place L₀)):prob T=exp (-price T):=by
 simp only [prob,price,chance,exp_neg,exp_sum,prod_inv_distrib,exp_log (qO _)]
lemma qkE (T:Finset (Place L₀)) :
  ∑ S∈T.powerset,prob S≤ exp (volume T):=by
 rw [volume,exp_sum]
 unfold prob
 rw [←prod_one_add]
 apply prod_le_prod (fun i _=>add_nonneg zero_le_one (vc _).le)
 exact fun i _=>by linarith [add_one_le_exp (chance i)]
lemma qhr (I₀:NZ F.K) (T:Finset (Place F.K)) :
  (sizeI (attachI I₀ T))⁻¹=(sizeI I₀)⁻¹*prob T:=by
 rw [attachI,qva,qcN,qtv,exp_neg,mul_inv,Nat.cast_one,one_mul]
def novel (I₀:NZ F.K) (T:Finset (Place F.K)):=
 spectrum (attachI I₀ T) \ spectrum I₀
lemma qsx (h:χ∈novel I₀ S₀) :
  ∃ p∈S₀, ∀ T,χ∈novel I₀ T→ p∈T:=by
 obtain ⟨hm,hn⟩:=mem_sdiff.mp h
 rw [vf,qdh] at hm
 obtain ⟨p,hp,hh⟩:=hm.required (mt vf.mpr hn)
 exact ⟨p,hp,fun T ht=>hh T (by
  rw [←qdh,←vf]; exact (mem_sdiff.mp ht).1)⟩
lemma qsw (h:χ∈novel I₀ S₀)
  (hl:logN I₀.val+price S₀≤Λ/16):Short Λ χ:=
 ⟨_,by rwa [qhq],(mem_sdiff.mp h).1⟩
lemma qgb (hp:Y≤ log (qd p₀)):chance p₀≤ exp (-Y):=by
 rw [chance,exp_neg]
 exact (inv_le_inv₀ (qO _) (exp_pos _)).mpr ((le_log_iff_exp_le (qO _)).mp hp)
lemma quh (h:𝒟⊆S₀.powerset) (hp : ∀ T∈𝒟,p₀∈T) :
  ∑ T∈𝒟,prob T≤ chance p₀*exp (volume S₀):=by
 let g:=fun T:Finset (Place F.K)=>T.erase p₀
 have h1:Set.InjOn g (𝒟:Set (Finset (Place F.K))):=by
  intro x hx y hy e
  have he:=congrArg (insert p₀) e
  simpa only [g,insert_erase (hp x hx),insert_erase (hp y hy)] using he
 have h2:𝒟.image g⊆S₀.powerset:=by
  intro _ ht
  obtain ⟨T,hT,rfl⟩:=mem_image.mp ht
  exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (h hT)))
 calc
  _=chance p₀ * ∑ T∈𝒟.image g,prob T:=by
    rw [sum_image h1,mul_sum]
    exact sum_congr rfl (fun T hT=>(mul_prod_erase T chance (hp T hT)).symm)
  _≤_:=mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg h2 (fun T _ _=>(qbR T).le)).trans
      (qkE S₀)) (vc _).le
lemma qkd (h:𝒟⊆S₀.powerset)
  (hp : ∀ p∈S₀,Y≤ log (qd p)) (hc:χ∈𝒟.biUnion (novel I₀)) :
  ∑ T∈𝒟 with χ∈novel I₀ T,prob T≤ exp (volume S₀ - Y):=by
 obtain ⟨T,hT,ht⟩:=mem_biUnion.mp hc
 obtain ⟨p,hp',hr⟩:=qsx ht
 have hy:=qgb (hp p (mem_powerset.mp (h hT) hp'))
 rw [sub_eq_neg_add,exp_add]
 exact (quh ((filter_subset _ _).trans h)
  (fun A hA=>hr A (mem_filter.mp hA).2)).trans
  (mul_le_mul_of_nonneg_right hy (exp_pos _).le)
lemma qvQ {f:qG F→ℝ} (hn : ∀ χ,0≤ f χ)
  (hf : ∀ 𝒳,(∀ χ∈𝒳,Short Λ χ) → ∑ χ∈𝒳,f χ≤ C)
  (h:𝒟⊆S₀.powerset) (hp : ∀ p∈S₀,Y≤ log (qd p))
  (hl : ∀ T∈𝒟,logN I₀.val+price T≤Λ/16) :
  ∑ T∈𝒟,prob T * ∑ χ∈novel I₀ T,f χ≤ exp (volume S₀ - Y)*C:=by
 rw [qkU]
 apply le_trans (b:=exp (volume S₀ - Y) * ∑ χ∈𝒟.biUnion (novel I₀),f χ)
 ·rw [mul_sum]
  exact sum_le_sum fun χ hχ=>mul_le_mul_of_nonneg_right (qkd h hp hχ) (hn χ)
 apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
 apply hf
 intro χ hχ
 obtain ⟨T,hT,ht⟩:=mem_biUnion.mp hχ
 exact qsw ht (hl T hT)
end Wide
namespace Wide
open qq qt
variable {I:Ideal (𝓞 F.K)} {M₀ Λ:ℝ}
variable {χ:qG F} {𝒳:Finset (qG F)}
variable {𝒟:Finset (Finset (Place F.K))}
variable {A₁:Finset α} {B₁:Finset ι₀} {r₁:α→ℂ} {r₂:ι₀→ℂ}
def massAt (A:Finset α) (r:α→ℂ) (χ:qG F):ℂ:=∑ x∈A,wave χ (r x)
def billAt (A:Finset α) (r:α→ℂ) (B:Finset ι₀) (t:ι₀→ℂ) (χ:qG F):=
 ‖massAt A r χ‖ * ‖massAt B t χ‖
def vy (F:qb) (Λ C:ℝ) (A:Finset α) (r:α→ℂ) (B:Finset ι₀)
  (t:ι₀→ℂ):=
 ∀ 𝒳:Finset (qG F),(∀ χ∈𝒳,Short Λ χ) → ∑ χ∈𝒳,billAt A r B t χ≤ C
def jd (F:qb) (Λ H:ℝ) (A:Finset α) (r:α→ℂ):=
 ∀ 𝒳:Finset (qG F),(∀ χ∈𝒳,Short Λ χ) → ∑ χ∈𝒳, ‖massAt A r χ‖^2≤ H
lemma jd.pair (ha:jd F Λ H A₁ r₁) (hb:jd F Λ K B₁ r₂) :
  vy F Λ (√H * √K) A₁ r₁ B₁ r₂:=by
 intro 𝒳 h𝒳
 apply (Real.sum_mul_le_sqrt_mul_sqrt 𝒳
  (fun χ => ‖massAt A₁ r₁ χ‖) (fun χ => ‖massAt B₁ r₂ χ‖)).trans
 exact mul_le_mul (Real.sqrt_le_sqrt (ha 𝒳 h𝒳)) (Real.sqrt_le_sqrt (hb 𝒳 h𝒳))
  (sqrt_nonneg _) (sqrt_nonneg _)
lemma Span.classes (env:Span F M₀ Λ) (h:Set.InjOn r₁ ↑A₁)
  (hs : ∀ x∈A₁,Whole F (r₁ x) (radius F M₀ Λ)) :
  jd F Λ (exp (Λ+4*M₀^2)*A₁.card) A₁ r₁:=by
 have hi:A₁.image r₁⊆cube F (radius F M₀ Λ):=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  exact vZ.mpr (hs _ hx)
 intro 𝒳 h𝒳
 simpa only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,
  card_image_of_injOn h,sum_image h,massAt] using env.qll h𝒳 hi (fun _=>1)
lemma Span.pair (env:Span F M₀ Λ) (ha:Set.InjOn r₁ ↑A₁)
  (hs : ∀ x∈A₁,Whole F (r₁ x) (radius F M₀ Λ))
  (hb:Set.InjOn r₂ ↑B₁) (ht : ∀ x∈B₁,Whole F (r₂ x) (radius F M₀ Λ)) :
  vy F Λ (exp (Λ+4*M₀^2)*(√(A₁.card:ℝ) * √(B₁.card:ℝ))) A₁ r₁ B₁ r₂:=by
 have h:=(env.classes ha hs).pair (env.classes hb ht)
 rw [Real.sqrt_mul (exp_pos _).le,Real.sqrt_mul (exp_pos _).le,mul_mul_mul_comm,
  Real.mul_self_sqrt (exp_pos _).le] at h
 exact h
def jn (I:NZ F.K) (r:α→ℂ) (t:ι₀→ℂ) (x:α × ι₀):ℝ:=
 if reprZ F (r x.1) - reprZ F (t x.2)∈I.val then 1 else 0
def sample (F:qb) (r:α→ℂ) (t:ι₀→ℂ) (x:α × ι₀) (p:Place F.K):ℝ:=
 if reprZ F (r x.1) - reprZ F (t x.2)∈p.asIdeal then 1 else 0
lemma qhP (I₀:NZ F.K) (x:α × ι₀):0≤ jn I₀ r₁ r₂ x:=by
 unfold jn; split <;> simp
lemma quF (F:qb) (x:α × ι₀) (p:Place F.K) :
  sample F r₁ r₂ x p∈Set.Icc (0:ℝ) 1:=by unfold sample; split <;> simp
lemma qeU (I₀:NZ F.K) (A₁:Finset α) (r₁:α→ℂ)
  (B₁:Finset ι₀) (r₂:ι₀→ℂ) :
  ((∑ x∈A₁ ×ˢ B₁,jn I₀ r₁ r₂ x:ℝ):ℂ) =
  (↑(sizeI I₀):ℂ)⁻¹ *
    ∑ χ∈spectrum I₀,massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ):=by
 have he (χ:qG F):massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ) =
    ∑ x∈A₁ ×ˢ B₁,wave χ (r₁ x.1)*conj (wave χ (r₂ x.2)):=by
  rw [massAt,massAt,map_sum,sum_mul_sum,sum_product]
 simp_rw [he]
 rw [sum_comm,mul_sum,Complex.ofReal_sum]
 refine sum_congr rfl fun x _ => ?_
 unfold wave
 rw [fourier,jn]
 split
 ·rw [Complex.ofReal_one,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (jQ _).ne')]
 ·rw [Complex.ofReal_zero,mul_zero]
def jk (I₀:NZ F.K) (A₁:Finset α) (r₁:α→ℂ)
  (B₁:Finset ι₀) (r₂:ι₀→ℂ):=∑ x∈A₁ ×ˢ B₁,jn I₀ r₁ r₂ x
lemma qqp (I₀:NZ F.K):0≤ jk I₀ A₁ r₁ B₁ r₂:=
 sum_nonneg (fun x _=>qhP I₀ x)
lemma qhu (χ:qG F):0≤ billAt A₁ r₁ B₁ r₂ χ:=
 mul_nonneg (norm_nonneg _) (norm_nonneg _)
lemma qka (𝒳:Finset (qG F)) :
  ‖∑ χ∈𝒳,massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ)‖ ≤
    ∑ χ∈𝒳,billAt A₁ r₁ B₁ r₂ χ:=by
 apply (norm_sum_le _ _).trans
 simp [billAt]
lemma vy.qja (hb:vy F Λ C A₁ r₁ B₁ r₂)
  (hl:logN I₀.val≤Λ/16):jk I₀ A₁ r₁ B₁ r₂≤(sizeI I₀)⁻¹*C:=by
 have hn:jk I₀ A₁ r₁ B₁ r₂ = ‖(jk I₀ A₁ r₁ B₁ r₂:ℂ)‖:=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (qqp _)]
 rw [hn,jk,qeU,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
  abs_of_pos (jQ _)]
 exact mul_le_mul_of_nonneg_left ((qka _).trans
  (hb _ (fun _ h=>⟨_,hl,h⟩))) (inv_pos.mpr (jQ _)).le
lemma qvr (I₀:NZ F.K) (T:Finset (Place F.K)) :
  spectrum I₀⊆spectrum (attachI I₀ T):=
 fun _ h=>vf.mpr ((vf.mp h).mono Ideal.mul_le_left)
set_option maxHeartbeats 1800000 in
lemma qiz (I₀:NZ F.K) (T:Finset (Place F.K)) :
  |jk (attachI I₀ T) A₁ r₁ B₁ r₂ - jk I₀ A₁ r₁ B₁ r₂*prob T| ≤
    (sizeI I₀)⁻¹*(prob T * ∑ χ∈novel I₀ T,billAt A₁ r₁ B₁ r₂ χ):=by
 let f:=fun χ:qG F=>massAt A₁ r₁ χ*conj (massAt B₁ r₂ χ)
 have he:((jk (attachI I₀ T) A₁ r₁ B₁ r₂ -
    jk I₀ A₁ r₁ B₁ r₂*prob T:ℝ):ℂ) =
    (↑((sizeI I₀)⁻¹*prob T):ℂ) * ∑ χ∈novel I₀ T,f χ:=by
  rw [Complex.ofReal_sub,Complex.ofReal_mul,jk,jk,
    qeU,qeU,novel,sum_sdiff_eq_sub (qvr _ _),
    ←Complex.ofReal_inv,qhr]
  unfold f
  push_cast
  ring
 rw [←Real.norm_eq_abs,←Complex.norm_real,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
  abs_of_pos (mul_pos (inv_pos.mpr (jQ _)) (qbR _)),←mul_assoc]
 exact mul_le_mul_of_nonneg_left (qka _) (mul_pos (inv_pos.mpr
  (jQ _)) (qbR _)).le
lemma vy.extra (hb:vy F Λ C A₁ r₁ B₁ r₂)
  (h:𝒟⊆S₀.powerset) (hp : ∀ p∈S₀,Y≤ log (qd p))
  (hl : ∀ T∈𝒟,logN I₀.val+price T≤Λ/16) :
  ∑ T∈𝒟, |jk (attachI I₀ T) A₁ r₁ B₁ r₂ - jk I₀ A₁ r₁ B₁ r₂*prob T| ≤
    ((sizeI I₀)⁻¹*C)*exp (volume S₀ - Y):=by
 apply (sum_le_sum (fun T _=>qiz (A₁:=A₁) (r₁:=r₁) (B₁:=B₁)
  (r₂:=r₂) I₀ T)).trans
 rw [←mul_sum,mul_assoc,mul_comm C]
 exact mul_le_mul_of_nonneg_left (qvQ qhu hb h hp hl)
  (inv_pos.mpr (jQ _)).le
end Wide
namespace Wide
open qq qt
variable {Λ:ℝ}
variable {𝒟:Finset (Finset (Place F.K))}
variable {A₁:Finset α} {B₁:Finset ι₀} {r₁:α→ℂ} {r₂:ι₀→ℂ}
open qJ
variable {Ω:Type} {f:Ω→ Place F.K→ℝ}
lemma qpA {T:Finset (Place F.K)} :
  v₀∈factors T ↔ ∀ p∈T,v₀∈p.asIdeal:=by
 have hv:(packet T 1).val=factors T:=by simp only [qbc,pow_one,factors]
 rw [←hv,←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le,qko]
 simp only [pow_one,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
def Free (I₀:NZ F.K) (S₀:Finset (Place F.K)):=
 ∀ p∈S₀,IsCoprime I₀.val p.asIdeal
lemma Free.mono (h:Free I₀ S₀) (ht:T₀⊆S₀):Free I₀ T₀:=
 fun _ hp=>h _ (ht hp)
lemma Free.attach (h:Free I₀ S₀) (ht:Disjoint S₀ T₀):Free (attachI I₀ T₀) S₀:=by
 intro p hp
 rw [qdh]
 exact (h _ hp).mul_left (qkj (disjoint_left.mp ht hp)).symm
lemma Free.product (h:Free I₀ S₀) (x:α × ι₀) :
  jn I₀ r₁ r₂ x * ∏ p∈S₀,sample F r₁ r₂ x p =
    jn (attachI I₀ S₀) r₁ r₂ x:=by
 have hh:IsCoprime I₀.val (factors S₀):=IsCoprime.prod_right h
 unfold sample jn
 rw [prod_boole,qdh,Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hh),
  Submodule.mem_inf,qpA]
 split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
def Flat (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (S:Finset (Place F.K))
  (K C:ℝ) (w:Ω→ℝ):Prop:=
 ∀ (U V:Finset (Place F.K)),U⊆S→ V⊆S→ Disjoint U V →
  ∀ 𝒟⊆V.powerset,(∀ T∈𝒟,price U+price T≤ K) →
  ∀ Y,(∀ p∈V,Y≤ log (qd p)) →
    jR (fun x=>w x * ∏ p∈U,f x p) f
      (∑ x∈R,w x * ∏ p∈U,f x p) chance 𝒟 R ≤
      (C*prob U)*exp (volume V - Y)
structure jA (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (S:Finset (Place F.K))
  (K C:ℝ) (w:Ω→ℝ):Prop where
 flat:Flat R f S K C w
 nonneg : ∀ x∈R,0≤ w x
 mass : ∑ x∈R,w x≤ C
 data : ∀ x∈R, ∀ p∈S,f x p∈Set.Icc 0 1
lemma vy.regular (hb:vy F Λ C A₁ r₁ B₁ r₂) (hf:Free I₀ S₀)
  (hk:0≤ K) (hl:logN I₀.val+K≤Λ/16) :
  jA (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ K ((sizeI I₀)⁻¹*C) (jn I₀ r₁ r₂):=by
 refine ⟨?_,fun x _=>qhP _ x,hb.qja (by linarith),
  fun x _ p _=>quF _ x p⟩
 intro U V hu hv hd 𝒟 h𝒟 hs y hy
 have hl' : ∀ T∈𝒟,logN (attachI I₀ U).val+price T≤Λ/16:=by
  intro T hT
  rw [qhq]
  linarith [hs T hT]
 have he:=hb.extra h𝒟 hy hl'
 have ft:=(hf.mono hv).attach hd.symm
 unfold jR
 simp_rw [(hf.mono hu).product]
 rw [qhr,mul_right_comm _ (prob U) C] at he
 refine (le_of_eq ?_).trans he
 refine sum_congr rfl fun T hT => ?_
 simp_rw [(ft.mono (mem_powerset.mp (h𝒟 hT))).product]
 rfl
end Wide
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U:Finset ℂ} {D:Finset qf} {S:Finset qn} {g:qc} {x y p t:ℂ} {s:qf} {c:qn} {C H R X K:ℝ} {k:ℕ} {F:qb}
variable {w:ℂ} {a e h T:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace ql
open qa.qw
variable {α:Type}
open qj qa.qr
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {𝒟:Finset (Finset (Place F.K))}
open qJ
variable {Ω:Type} {R₀:Finset Ω} {w₁:Ω→ℝ} {f:Ω→ Place F.K→ℝ}
def moments (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (𝒟:Finset (Finset (Place F.K)))
  (w:Ω→ℝ):=jR w f (∑ x∈R,w x) chance 𝒟 R
lemma qnN (R:Finset Ω) (f:Ω→ Place F.K→ℝ)
  (𝒟:Finset (Finset (Place F.K))) (U:Finset α) (c:α→ℝ)
  (g:α→Ω→ℝ) (hc : ∀ i∈U, |c i| ≤ 1) :
  moments R f 𝒟 (fun x => ∑ i∈U,c i*g i x) ≤
    ∑ i∈U,moments R f 𝒟 (g i):=by
 unfold moments jR
 rw [sum_comm (s:=U)]
 refine sum_le_sum fun S _ => ?_
 have he :
    (∑ x∈R,(∑ i∈U,c i*g i x) * ∏ p∈S,f x p) -
      (∑ x∈R, ∑ i∈U,c i*g i x) * ∏ p∈S,chance p =
      ∑ i∈U,c i*((∑ x∈R,g i x * ∏ p∈S,f x p) -
      (∑ x∈R,g i x) * ∏ p∈S,chance p):=by
  rw [sum_comm (s:=R) (t:=U)]
  simp only [sum_mul,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
  rw [sum_comm (s:=R)]
 rw [he]
 apply (abs_sum_le_sum_abs _ _).trans
 exact sum_le_sum fun i hi=>by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc i hi)
set_option maxHeartbeats 1800000 in
lemma Flat.weigh (h:Flat R₀ f (S₀ ∪ T₀) K C w₁) (hd:Disjoint S₀ T₀)
  (hc:0≤ C) (ha : |a| ≤ 1) (hw:𝒟⊆S₀.powerset) (hk : ∀ S∈𝒟,price S+H≤ K)
  (hb:volume S₀≤ X) :
  Flat R₀ f T₀ H (C*exp X)
    (fun x=>w₁ x*poly 𝒟 (qJ.scale a (f x))):=by
 intro U V hu hv huv 𝒜 hs ht y hy
 let g:=fun (S:Finset (Place F.K)) (x:Ω)=>w₁ x * ∏ p∈S ∪ U,f x p
 let c:=fun (S:Finset (Place F.K))=>a^S.card
 have hsu (S) (hs:S∈𝒟):=mem_powerset.mp (hw hs)
 have he:(fun x=>w₁ x*poly 𝒟 (qJ.scale a (f x)) * ∏ p∈U,f x p) =
    fun x => ∑ S∈𝒟,c S*g S x:=by
  funext x
  rw [poly,mul_sum,sum_mul]
  apply sum_congr rfl
  intro S hS
  have hd':Disjoint S U:=hd.mono (hsu S hS) hu
  unfold c g qJ.scale
  rw [prod_union hd',prod_mul_distrib,prod_const]
  ring
 have hh (S) (hS:S∈𝒟) :
    moments R₀ f 𝒜 (g S)≤ prob S*((C*prob U)*exp (volume V - y)):=by
  have hh:=hsu S hS
  have hd':Disjoint S U:=hd.mono hh hu
  have hp (D) (hD:D∈𝒜):price (S ∪ U)+price D≤ K:=by
    rw [show price (S ∪ U)=price S+price U from sum_union hd']
    linarith [hk _ hS,ht _ hD]
  have ho:=h (S ∪ U) V (union_subset_union hh hu) (hv.trans subset_union_right)
    (disjoint_union_left.mpr ⟨hd.mono hh hv,huv⟩) 𝒜 hs hp y hy
  rw [qtu hd'] at ho
  apply ho.trans
  exact le_of_eq (by ring)
 change moments R₀ f 𝒜 _≤_
 rw [he]
 refine (qnN R₀ f 𝒜 𝒟 c g (fun S _ => ?_)).trans
  ((sum_le_sum hh).trans ?_)
 ·unfold c; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
 rw [←sum_mul]
 have hl : ∑ S∈𝒟,prob S≤ exp X:=
  (sum_le_sum_of_subset_of_nonneg hw (fun S _ _=>(qbR S).le)).trans
    ((qkE _).trans (exp_le_exp.mpr hb))
 exact (mul_le_mul_of_nonneg_right hl (by have:=qbR U; positivity)).trans
  (le_of_eq (by ring))
lemma qeF {T:Finset α} {f:α→ℝ} (h : ∀ i∈T,f i∈Set.Icc 0 1) :
  0≤ avoid T f:=prod_nonneg fun i hi=>sub_nonneg.mpr (h i hi).2
lemma qmJ {T:Finset α} {f:α→ℝ} (h : ∀ i∈T,f i∈Set.Icc 0 1)
  (k:ℕ):0≤(-1:ℝ)^k*(avoid T f - approx k T f):=by
 induction T using Finset.induction_on generalizing k with
 | empty =>
  cases k <;> simp [approx,poly,chunks,avoid,filter_singleton]
 | @insert i T hi ih =>
  cases k with
  | zero =>
    have e:chunks 0 (insert i T) = ∅:=by ext; simp [chunks]
    rw [pow_zero,one_mul,approx,e,poly,sum_empty,sub_zero]
    exact qeF h
  | succ k =>
    have hn:0≤ f i:=(h i (mem_insert_self _ _)).1
    have hh : ∀ j∈T,f j∈Set.Icc 0 1:=fun _ hj=>h _ (mem_insert_of_mem hj)
    rw [qho hi,show avoid (insert i T) f=(1-f i)*avoid T f from prod_insert hi]
    have hs:=add_nonneg (ih hh (k+1)) (mul_nonneg hn (ih hh k))
    rw [pow_succ] at hs ⊢
    linarith
def order (j:ℕ):=2*j+201
def upper (j:ℕ) (a:ℝ) (T:Finset α) (f:α→ℝ):=
 approx (order j) T (qJ.scale a f)
def tail (j:ℕ) (a:ℝ) (T:Finset α) (f:α→ℝ):=
 level (order j) T (qJ.scale a f)
def survive (a:ℝ) (T:Finset α) (f:α→ℝ):=
 avoid T (qJ.scale a f)
lemma qlK (j:ℕ) (a:ℝ) (T:Finset α) (f:α→ℝ) :
  upper j a T f=poly (chunks (order j) T) (qJ.scale (-a) f):=by
 unfold upper approx qJ.scale
 simp only [Pi.neg_def,neg_mul]
lemma qha {T:Finset α} {f:α→ℝ} (h : ∀ i∈T,f i∈Set.Icc 0 1)
  (ha:0≤ a) (ha':a≤1) (j:ℕ) :
  0≤ survive a T f∧survive a T f≤ upper j a T f ∧
    upper j a T f≤ survive a T f+tail j a T f:=by
 have h':=qbf h ha ha'
 have he:=qmJ h' (order j)
 rw [order,pow_add,pow_mul] at he
 norm_num at he
 refine ⟨qeF h',?_,?_⟩
 ·exact he
 ·exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (bound h' (order j))).2
def model (a:ℝ) (S:Finset (Place L₀)):=exp (-(a*volume S))
lemma qcI (a:ℝ) (S:Finset (Place L₀)):0 < model a S:=exp_pos _
lemma qjS (ha:0≤ a) (S:Finset (Place L₀)):model a S≤1:=
 exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (qbp _)))
lemma qsk (a:ℝ) (hs:Disjoint S₀ T₀) :
  model a (S₀ ∪ T₀)=model a S₀*model a T₀:=by
 simp only [model,volume,sum_union hs,mul_add,neg_add,exp_add]
lemma qvV {T V:Finset α} (a:ℝ) (h:Disjoint T V) (f:α→ℝ) :
  survive a (T ∪ V) f=survive a T f*survive a V f:=
 prod_union h
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {p:ℂ} {C N Y K:ℝ} {k:ℕ} {F:qb}
variable {a h:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
variable {α:Type}
open qj qa.qr
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {I:Ideal (𝓞 F.K)}
open qJ
structure Block (S₀:Finset (Place F.K)) (Y:ℝ):Prop where
 start:1000≤ Y
 half : ∀ p∈S₀,Y≤ log (qd p)∧log (qd p)≤2*Y
 thin:volume S₀≤14
def slack (j:ℕ) (Y C N:ℝ):=exp (-(j:ℝ)-20)*N+exp (-3*Y/4)*C
lemma qvc (hc:0≤ C) (hn:0≤ N) (hm:N≤ C) (hy:1000≤ Y) :
  slack j Y C N≤2*C:=by
 have h:exp (-(j:ℝ)-20)≤1:=exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
 have h':exp (-3*Y/4)≤1:=exp_le_one_iff.mpr (by linarith)
 unfold slack
 nlinarith
namespace Block
variable (bl:Block S₀ Y)
include bl
lemma qtq (ht:T₀⊆S₀) (hk:T₀.card≤ k) :
  price T₀≤ k*(2*Y):=by
 unfold price
 apply (sum_le_sum (fun p hp=>(bl.half p (ht hp)).2)).trans
 rw [sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by linarith [bl.start])
lemma squares : ∑ p∈S₀,chance p^2≤ exp (14-Y):=by
 calc
  _ ≤ ∑ p∈S₀,chance p*exp (-Y):=sum_le_sum fun p hp=>by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (qgb (bl.half _ hp).1) (vc _).le
  _≤_:=by
    rw [←sum_mul,sub_eq_add_neg,exp_add]
    exact mul_le_mul_of_nonneg_right (bl.thin.trans (by linarith [add_one_le_exp 14]))
      (exp_pos _).le
set_option maxHeartbeats 1800000 in
lemma pay (ha:a≤1) (hn:0≤ N) (hm:N≤ C) (j:ℕ) :
  C*exp (volume S₀-Y)+N*(exp (exp 1*volume S₀ - order j)+exp (14-Y))
    ≤ model a S₀*slack j Y C N:=by
 have h1:a*volume S₀≤14:=(mul_le_of_le_one_left (qbp _) ha).trans bl.thin
 have hl:exp (exp 1*volume S₀ - order j)≤ model a S₀*exp (-(j:ℝ)-20):=by
  rw [model,←exp_add,exp_le_exp,order]
  push_cast
  nlinarith [exp_one_lt_three,bl.thin,qbp S₀,Nat.cast_nonneg (α:=ℝ) j]
 have hh:2*exp (14-Y)≤ model a S₀*exp (-3*Y/4):=by
  apply (mul_le_mul_of_nonneg_right
    (by linarith [add_one_le_exp 1]:2≤ exp 1) (exp_pos _).le).trans
  rw [model,←exp_add,←exp_add,exp_le_exp]
  linarith [bl.start]
 have hr:exp (volume S₀ - Y)≤ exp (14-Y):=exp_le_exp.mpr (by linarith [bl.thin])
 have hc:=hn.trans hm
 unfold slack
 linarith [mul_le_mul_of_nonneg_left hl hn,mul_le_mul_of_nonneg_left hh hc,
  mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_right hm (exp_pos (14-Y)).le]
lemma error (ha:0≤ a) (ha':a≤1) (j:ℕ) :
  |upper j a S₀ chance - model a S₀| ≤
    exp (exp 1*volume S₀ - order j)+exp (14-Y):=by
 have hf:=qbf (I:=S₀) (fun p _=>qhD p) ha ha'
 have hh:=qiw hf
 have he:(∑ i∈S₀,qJ.scale a chance i)=a*volume S₀:=by
  rw [volume,mul_sum]; rfl
 rw [he] at hh
 apply (abs_sub_le (upper j a S₀ chance) (survive a S₀ chance) (model a S₀)).trans
 apply add_le_add
 ·rw [abs_sub_comm]
  exact (bound hf (order j)).trans (by
    unfold qJ.scale
    simpa only [mul_one,volume] using qfL (I:=S₀) (k:=order j) (fun p _=>(vc p).le) ha ha')
 ·apply hh.trans
  refine (sum_le_sum ?_).trans bl.squares
  intro p _
  exact pow_le_pow_left₀ (by have:=vc p; positivity)
    (mul_le_of_le_one_left (vc p).le ha') _
end Block
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {V U:Finset ℂ} {D E:Finset qf} {S:Finset qn} {x p z:ℂ} {C H R N Y K:ℝ} {n:ℕ} {F:qb}
variable {u v w:ℂ} {a b e h:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
variable {α ι₀:Type}
open qj qa.qr
variable {I₀:NZ F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {Λ μ ω ε:ℝ}
variable {A₁:Finset α} {B₁:Finset ι₀} {r₁:α→ℂ} {r₂:ι₀→ℂ}
open qJ
variable {Ω:Type} {R₀:Finset Ω} {w₁:Ω→ℝ} {f:Ω→ Place F.K→ℝ}
lemma jA.total (h:jA R₀ f S₀ K C w₁):0 ≤ ∑ x∈R₀,w₁ x:=
 sum_nonneg h.nonneg
lemma jA.qfb (h:jA R₀ f S₀ K C w₁):0≤ C:=
 h.total.trans h.mass
def applyTop (j:ℕ) (a:ℝ) (S₀:Finset (Place F.K)) (w:Ω→ℝ)
  (f:Ω→ Place F.K→ℝ) (x:Ω):=w x*upper j a S₀ (f x)
def qde (j:ℕ) (a:ℝ) (S₀:Finset (Place F.K)) (w:Ω→ℝ)
  (f:Ω→ Place F.K→ℝ) (x:Ω):=w x*tail j a S₀ (f x)
set_option maxHeartbeats 1800000 in
lemma Block.qsE (bl:Block S₀ Y) (ha:0≤ a) (ha':a≤1)
  (h:jA R₀ f (S₀ ∪ T₀) K C w₁) (hd:Disjoint S₀ T₀)
  (hh:0≤ H) (hk:order j*(2*Y)+H≤ K) :
  let u:=applyTop j a S₀ w₁ f
  let v:=qde j a S₀ w₁ f
  let q:=model a S₀
  let n:=∑ x∈R₀,w₁ x
  |∑ x∈R₀,u x - n*q| ≤ q*slack j Y C n ∧
  ∑ x∈R₀,v x≤ q*slack j Y C n ∧
  jA R₀ f T₀ H (C*exp 14) u∧jA R₀ f T₀ H (C*exp 14) v:=by
 let n:=∑ x∈R₀,w₁ x
 let q:=model a S₀
 let u:=applyTop j a S₀ w₁ f
 let v:=qde j a S₀ w₁ f
 have hc:=h.qfb
 have hn:0≤ n:=h.total
 have hm:n≤ C:=h.mass
 have hb : ∀ D∈chunks (order j+1) S₀,price D+H≤ K:=by
  intro D hD
  obtain ⟨h1,h2⟩:=jw.mp hD
  linarith [bl.qtq h1 (Nat.le_of_lt_succ h2)]
 have he:jR w₁ f n chance (chunks (order j+1) S₀) R₀ ≤
    C*exp (volume S₀-Y):=by
  have he:=h.flat ∅ S₀ (empty_subset _) subset_union_left (disjoint_empty_left _)
    (chunks (order j+1) S₀) (filter_subset _ _)
    (fun D hD=>by rw [price,sum_empty,zero_add]; linarith [hb _ hD])
    Y (fun _ hp=>(bl.half _ hp).1)
  simpa only [prob,prod_empty,mul_one] using he
 have hu : |∑ x∈R₀,u x - n*q| ≤ q*slack j Y C n:=by
  apply (abs_sub_le _ (n*upper j a S₀ chance) _).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg hn]
  exact (add_le_add (qhn ha ha' he)
    (mul_le_mul_of_nonneg_left (bl.error ha ha' j) hn)).trans (bl.pay ha' hn hm j)
 have hv : ∑ x∈R₀,v x≤ q*slack j Y C n:=by
  apply (qfK (fun p _=>(vc p).le) ha ha' hn he).trans
  apply le_trans _ (bl.pay ha' hn hm j)
  unfold volume
  linarith [mul_nonneg hn (exp_pos (14-Y)).le]
 have hl:q*slack j Y C n≤2*C:=by
  have hs:0≤ slack j Y C n:=by unfold slack; positivity
  exact (mul_le_of_le_one_left hs (qjS ha S₀)).trans
    (qvc hc hn hm bl.start)
 have hu' : ∑ x∈R₀,u x≤ C*exp 14:=by
  have hz:n*q≤ C:=(mul_le_of_le_one_right hn (qjS ha S₀)).trans hm
  linarith [le_trans (le_abs_self _) hu,
    mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
 have hv' : ∑ x∈R₀,v x≤ C*exp 14:=by
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
 have hm' (x) (hx:x∈R₀):=qha
  (fun i hi=>h.data x hx i (mem_union_left T₀ (show i∈S₀ from hi))) ha ha' j
 have hdata : ∀ x∈R₀, ∀ p∈T₀,f x p∈Set.Icc 0 1:=
  fun x hx p hp=>h.data x hx p (mem_union_right _ hp)
 have ha0 : |a| ≤ 1:=by rwa [abs_of_nonneg ha]
 refine ⟨hu,hv,⟨?_,?_,hu',hdata⟩,⟨?_,?_,hv',hdata⟩⟩
 ·unfold applyTop
  simp only [qlK]
  exact h.flat.weigh hd hc (by rwa [abs_neg]) (filter_subset _ _)
    (fun D hD=>hb D (jw.mpr ⟨(jw.mp hD).1,
      (jw.mp hD).2.trans (Nat.lt_succ_self _)⟩)) bl.thin
 ·intro x hx
  obtain ⟨e,e',_⟩:=hm' x hx
  exact mul_nonneg (h.nonneg _ hx) (e.trans e')
 ·exact h.flat.weigh hd hc ha0 (fun _ hD=>mem_powerset.mpr (mem_powersetCard.mp hD).1)
    (fun D hD=>hb D (jw.mpr ⟨(mem_powersetCard.mp hD).1,
      by rw [(mem_powersetCard.mp hD).2]; exact Nat.lt_succ_self _⟩)) bl.thin
 ·intro x hx
  obtain ⟨_,e,e'⟩:=hm' x hx
  exact mul_nonneg (h.nonneg _ hx) (by linarith)
def margin (j:ℕ):=(1 - exp (-(j:ℝ)))/20
lemma qrS (j:ℕ):0≤ margin j:=
 div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))) (by norm_num)
lemma qjM (j:ℕ):margin j≤1/20:=by
 unfold margin
 linarith [exp_pos (-(j:ℝ))]
lemma qrR (j:ℕ):margin j+5*exp (-(j:ℝ)-20)≤ margin (j+1):=by
 have he:exp 1≥2:=by linarith [add_one_le_exp 1]
 have h1:exp (-1)≤1/2:=by rw [exp_neg,inv_eq_one_div]; gcongr
 have h2:exp (-20)≤1/200:=by
  rw [exp_neg,inv_eq_one_div]
  gcongr
  apply le_trans (b:=(2:ℝ)^20)
  ·norm_num
  simpa only [←exp_nat_mul,Nat.cast_ofNat,mul_one] using
    pow_le_pow_left₀ (by norm_num) he 20
 unfold margin
 rw [Nat.cast_succ,neg_add,exp_add,sub_eq_add_neg (-(j:ℝ)) 20,exp_add (-(j:ℝ)) (-20)]
 linarith [mul_le_mul_of_nonneg_left h1 (exp_pos (-(j:ℝ))).le,
  mul_le_mul_of_nonneg_left h2 (exp_pos (-(j:ℝ))).le]
def qZ (j:ℕ) (Y C N:ℝ):=margin j*N+exp (-Y/2)*C
set_option maxHeartbeats 1800000 in
lemma qvd (hy:1000≤ Y) (hc:0≤ C) (hn:0≤ N)
  (hq:exp (-14)≤μ) (j:ℕ) :
  margin j*(N*μ)+5*(μ*slack j Y C N)+2*(exp (-(2*Y)/2)*(C*exp 14))
    ≤ μ*qZ (j+1) Y C N:=by
 have h1:5*exp (-3*Y/4)≤(1/2)*exp (-Y/2):=by
  have h:10*exp (-3*Y/4)≤ exp (-Y/2):=by
    refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10]:10≤ exp 10)
      (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]; linarith
  linarith
 have h2:4*exp (-(2*Y)/2)*exp 14≤μ*exp (-Y/2):=by
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (exp_pos _).le)
  apply le_trans (b:=exp 4*exp (-(2*Y)/2)*exp 14)
  ·gcongr; linarith [add_one_le_exp 4]
  rw [←exp_add,←exp_add,←exp_add,exp_le_exp]; linarith
 have hm:=(exp_pos _).le.trans hq
 unfold slack qZ
 linarith [mul_le_mul_of_nonneg_right (qrR j) (mul_nonneg hn hm),
  mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hm),
  mul_le_mul_of_nonneg_right h2 hc]
set_option maxHeartbeats 1800000 in
lemma qqF {u v z r₁ r₂:ℝ}
  (hy:1000≤ Y) (hc:0≤ C) (hn:0≤ N) (hq:exp (-14)≤μ) (hw:0≤ω)
  (hu : |u-N*μ| ≤ μ*slack j Y C N) (hv:v≤μ*slack j Y C N)
  (hr : |r₁-u*ω| ≤ ω*qZ j (2*Y) (C*exp 14) u)
  (ht : |r₂-v*ω| ≤ ω*qZ j (2*Y) (C*exp 14) v)
  (hr':z≤ r₁) (ht':r₁≤ z+r₂) :
  |z-N*(μ*ω)| ≤ (μ*ω)*qZ (j+1) Y C N:=by
 have he:=qvd hy hc hn hq j
 have hz:=(abs_nonneg _).trans hu
 have hs:=qrS j
 have hs':margin j≤1:=by linarith [qjM j]
 have hb:=mul_le_mul_of_nonneg_right hs' hz
 have he':qZ j (2*Y) (C*exp 14) u+qZ j (2*Y) (C*exp 14) v +
    2*(μ*slack j Y C N)≤μ*qZ (j+1) Y C N:=by
  unfold qZ at *
  linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hu) hs,
    mul_le_mul_of_nonneg_left hv hs]
 have hep:=mul_le_mul_of_nonneg_right he' hw
 obtain ⟨hr1,hr2⟩:=abs_le.mp hr
 have ht2:=(abs_le.mp ht).2
 obtain ⟨hu1,hu2⟩:=abs_le.mp hu
 apply abs_le.mpr
 constructor
 ·linarith [mul_le_mul_of_nonneg_right hu1 hw,mul_le_mul_of_nonneg_right hv hw]
 ·linarith [mul_le_mul_of_nonneg_right hu2 hw,mul_nonneg hw hz,
    (abs_nonneg _).trans ht]
def budget (j:ℕ) (Y:ℝ):=(408*(2:ℝ)^j - (4*j+408))*Y
lemma qhz (j:ℕ) (hy:0≤ Y) :
  order j*(2*Y)+budget j (2*Y)≤ budget (j+1) Y:=by
 unfold order budget; rw [pow_succ]; push_cast
 linarith
lemma qmR (j:ℕ) (hy:0≤ Y):0≤ budget j Y:=by
 induction j generalizing Y with
 | zero=>simp [budget]
 | succ j ih =>
  exact (add_nonneg (by positivity) (ih (by positivity))).trans (qhz j hy)
def measure (R:Finset Ω) (f:Ω→ Place F.K→ℝ) (S:Finset (Place F.K))
  (a:ℝ) (w:Ω→ℝ):=
 ∑ x∈R,w x*survive a S (f x)
lemma qms (h:jA R₀ f (S₀ ∪ T₀) K C w₁) (hd:Disjoint S₀ T₀)
  (ha:0≤ a) (ha':a≤1) (j:ℕ) :
  let u:=measure R₀ f T₀ a (applyTop j a S₀ w₁ f)
  let v:=measure R₀ f T₀ a (qde j a S₀ w₁ f)
  let z:=measure R₀ f (S₀ ∪ T₀) a w₁
  z≤ u∧u≤ z+v:=by
 have ht (x) (hx:x∈R₀):0≤ w₁ x*survive a T₀ (f x):=
  mul_nonneg (h.nonneg x hx) (qeF (qbf
    (fun i hi=>h.data x hx i (mem_union_right _ hi)) ha ha'))
 have hs (x) (hx:x∈R₀):=(qha (fun i hi =>
  h.data x hx i (mem_union_left T₀ (show i∈S₀ from hi))) ha ha' j).2
 unfold measure
 simp only [applyTop,qde,qvV a hd,←sum_add_distrib]
 constructor
 ·apply sum_le_sum; intro x hx
  linarith [mul_le_mul_of_nonneg_left (hs x hx).1 (ht x hx)]
 ·apply sum_le_sum; intro x hx
  linarith [mul_le_mul_of_nonneg_left (hs x hx).2 (ht x hx)]
lemma qwT (hd:delta F.K≤ H) (hy:1≤ Y) (ht:qC.vu F H≤ Y)
  (hp : ∀ p∈S₀,Y≤ log (qd p)∧log (qd p)≤2*Y) :
  volume S₀≤14:=by
 have h:=qC.mertens hd hy ht (by linarith:Y≤2*Y) hp
 rw [mul_div_cancel_right₀ _ (show Y≠0 by linarith)] at h
 simp only [volume,chance,←one_div]
 linarith [log_two_lt_d9]
set_option maxHeartbeats 1800000 in
lemma jA.blocks (j:ℕ) (hd:delta F.K≤ H) (hy:1000≤ Y)
  (ht:qC.vu F H≤ Y) (ha:0≤ a) (ha':a≤1)
  (hp : ∀ p∈S₀,Y < log (qd p)∧log (qd p)≤2^j*Y)
  (h:jA R₀ f S₀ K C w₁) (hk:budget j Y≤ K) :
  |measure R₀ f S₀ a w₁ - (∑ x∈R₀,w₁ x)*model a S₀| ≤
    model a S₀*qZ j Y C (∑ x∈R₀,w₁ x):=by
 induction j generalizing Y S₀ K C w₁ with
 | zero =>
  have hs:S₀ = ∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h'
    have hh:=hp _ h'
    simp only [pow_zero,one_mul] at hh
    exact (not_lt.mpr hh.2) hh.1
  have hc:=h.qfb
  simp [hs,measure,survive,avoid,model,volume,qZ,margin]
  positivity
 | succ j ih =>
  let U:=S₀.filter fun p=>log (qd p)≤2*Y
  let V:=S₀.filter fun p=>2*Y < log (qd p)
  have he:S₀=U ∪ V:=by
    ext p
    simp only [U,V,mem_union,mem_filter]
    exact ⟨fun hx=>(le_or_gt (log (qd p)) (2*Y)).imp (And.intro hx)
      (And.intro hx),fun h=>h.elim And.left And.left⟩
  have ds:Disjoint U V:=
    disjoint_left.mpr (fun _ hu hv=>(not_lt.mpr (mem_filter.mp hu).2) (mem_filter.mp hv).2)
  have hv (p) (h:p∈V):2*Y < log (qd p)∧log (qd p)≤2^j*(2*Y):=by
    obtain ⟨hs,hv⟩:=mem_filter.mp h
    exact ⟨hv,by simpa only [pow_succ,mul_assoc] using (hp _ hs).2⟩
  have hu (p) (h:p∈U):Y≤ log (qd p)∧log (qd p)≤2*Y:=
    ⟨(hp p (mem_filter.mp h).1).1.le,(mem_filter.mp h).2⟩
  have bl:Block U Y:=⟨hy,hu,qwT hd (by linarith) ht hu⟩
  rw [he] at h ⊢
  obtain ⟨hu',hv',hu'',hv''⟩:=bl.qsE ha ha' h ds
    (qmR j (by linarith)) ((qhz j (by linarith)).trans hk)
  have hm:exp (-14)≤ model a U:=exp_le_exp.mpr
    (neg_le_neg ((mul_le_of_le_one_left (qbp _) ha').trans bl.thin))
  rw [qsk _ ds]
  obtain ⟨hz,hz'⟩:=qms h ds ha ha' j
  exact qqF hy h.qfb h.total hm (qcI _ _).le hu' hv'
    (ih (by linarith) (by linarith) hv hu'' le_rfl)
    (ih (by linarith) (by linarith) hv hv'' le_rfl) hz hz'
def limit (Λ:ℝ):=Λ/1000000
structure vR (S₀:Finset (Place F.K)) (Λ Y:ℝ):Prop where
 start:1000≤ Y
 good:qC.vu F (delta F.K)≤ Y
 range : ∀ p∈S₀,Y < log (qd p)∧log (qd p)≤ limit Λ
lemma vR.depth (h:vR S₀ Λ Y) (hl:0≤Λ) :
  ∃ j,budget j Y≤Λ/32 ∧
    ∀ p∈S₀,Y < log (qd p)∧log (qd p)≤2^j*Y:=by
 by_cases hr:limit Λ < Y
 ·refine ⟨0,by simp [budget]; positivity,?_⟩
  intro p hp
  exact ((not_lt.mpr (h.range p hp).2) (hr.trans (h.range p hp).1)).elim
 have hy:0 < Y:=by linarith [h.start]
 obtain ⟨j,hj,hj'⟩:=exists_nat_pow_near
  ((one_le_div hy).mpr (not_lt.mp hr)) (by norm_num:(1:ℝ)<2)
 have hb:=(le_div_iff₀ hy).mp hj
 have hb':=(div_lt_iff₀ hy).mp hj'
 refine ⟨j+1,?_,fun p hp=>⟨(h.range _ hp).1,(h.range _ hp).2.trans hb'.le⟩⟩
 unfold limit at hb
 rw [budget,pow_succ]
 push_cast
 linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hy.le]
def qP (W N μ E:ℝ):=|W - N*μ| ≤ μ*(N/20+E)
lemma qP.upper {W:ℝ} (he:qP W N μ ε) :
  W≤μ*(1.05*N+ε):=by unfold qP at he; linarith [(abs_le.mp he).2]
lemma qP.lower {W:ℝ} (he:qP W N μ ε) :
  μ*(0.95*N-ε)≤ W:=by unfold qP at he; linarith [(abs_le.mp he).1]
lemma qP.weaken {W:ℝ} (he:qP W N μ ε) (hm:0≤μ) (h:ε≤ e) :
  qP W N μ e:=
 he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hm)
lemma jA.sieve (h:jA R₀ f S₀ (Λ/32) C w₁)
  (hd:vR S₀ Λ Y) (hl:0≤Λ) (ha:0≤ a) (ha':a≤1) :
  qP (measure R₀ f S₀ a w₁) (∑ x∈R₀,w₁ x) (model a S₀) (exp (-Y/2)*C):=by
 obtain ⟨j,hk,hp⟩:=hd.depth hl
 apply (h.blocks j le_rfl hd.start hd.good ha ha' hp hk).trans
 apply mul_le_mul_of_nonneg_left _ (qcI _ _).le
 unfold qZ
 linarith [mul_le_mul_of_nonneg_right (qjM j) h.total]
lemma vy.sieve (hb:vy F Λ C A₁ r₁ B₁ r₂)
  (hd:vR S₀ Λ Y) (hf:Free I₀ S₀)
  (hi:logN I₀.val≤Λ/32) (ha:0≤ a) (ha':a≤1) :
  qP (measure (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ a (jn I₀ r₁ r₂))
    (jk I₀ A₁ r₁ B₁ r₂) (model a S₀) (exp (-Y/2)*((sizeI I₀)⁻¹*C)):=by
 have hl:0≤Λ:=by linarith [qfP (nz I₀)]
 exact (hb.regular hf (by positivity:0≤Λ/32) (by linarith)).sieve hd hl ha ha'
end Wide
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {p:ℂ} {K:ℝ} {F:qb}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
open qj qa.qr
variable {S₀:Finset (Place F.K)}
namespace Wide
open qq qt
lemma qfw (S₀:Finset (Place F.K)):Free 1 S₀:=by
 intro p _
 apply Ideal.isCoprime_iff_sup_eq.mpr
 change 1 ⊔ p.asIdeal = ⊤
 rw [Ideal.one_eq_top,top_sup_eq]
end Wide
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P:Finset ℂ} {x p:ℂ} {H Y K:ℝ} {k n:ℕ} {F:qb}
variable {h T:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
variable {α:Type}
open qj qa.qr
variable {p₀:Place F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {Λ:ℝ}
structure Room (P:Finset ℂ) (F:qb) (H:ℝ) where
 min:100≤ H
 dim:(F.degree:ℝ)≤ H
 disc:delta F.K≤ H
 den:ℂ→ℕ
 pos : ∀ x∈P,0 < den x
 vo : ∀ x∈P,(den x:ℝ)≤ exp H
 ok : ∀ x∈P,IsIntegral ℤ ((den x:ℂ)*x)
 cap : ∀ x∈P,qu F x (radius F H (L P.card))
def Ample (P:Finset ℂ) (H:ℝ):=10000000*H^4≤ L P.card
def High (H Y:ℝ):=100*H^4≤ Y
def Range (S₀:Finset (Place F.K)) (Λ Y:ℝ):=
 ∀ p∈S₀,Y < log (qd p)∧log (qd p)≤ limit Λ
lemma Range.mono (h:Range S₀ Λ Y) (hs:T₀⊆S₀):Range T₀ Λ Y:=
 fun _ hp=>h _ (hs hp)
lemma High.large (h:High H Y) (hh:100≤ H):1000000*H^2≤ Y:=by
 unfold High at h
 nlinarith [mul_le_mul_of_nonneg_right (show 10000≤ H^2 by nlinarith) (sq_nonneg H)]
lemma High.lower (h:High H Y) (hh:100≤ H):1000≤ Y:=by
 nlinarith [h.large hh]
lemma High.mono (h:High H Y) (hy:Y≤ T):High H T:=le_trans h hy
lemma qkD (p:Place F.K) :
  log (qd p)≤(F.degree:ℝ)*log (prime p):=by
 have hp:0 < (prime p:ℝ):=Nat.cast_pos.mpr (natPrime p).pos
 rw [←log_pow]
 exact log_le_log (qO _) (by unfold qd qb.degree; exact_mod_cast va.qkb p)
lemma qct (hn:0 < n):exp (L n)=2*n:=
 exp_log (by positivity)
namespace Room
variable (rm:Room P F H)
include rm
lemma field (hx:x∈P):x∈F.K:=(rm.cap x hx).mem
lemma lower:0 < H:=by linarith [rm.min]
lemma span (h:Ample P H):Span F (4*H) (L P.card):=by
 refine ⟨by linarith [rm.min],by linarith [rm.disc,rm.min],by linarith [rm.dim,rm.min],?_⟩
 unfold Ample at h
 linarith [show 0≤ H^4 from by positivity]
lemma qdT (h:Ample P H):0 < P.card:=by
 by_contra! hn
 have hl:=(rm.span h).large
 have hz:P.card=0:=by omega
 norm_num [L,hz] at hl
lemma vu (hy:High H Y):qC.vu F (delta F.K)≤ Y:=by
 apply le_trans _ hy
 unfold qC.vu qC.qZ qC.height
 have hm:=rm.min
 have hh:0≤ H:=rm.lower.le
 calc
  _≤ H*(H+2+H*(3*H+10)):=by
    refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α:=ℝ) F.degree)).trans
      (mul_le_mul_of_nonneg_right rm.dim (by positivity:0≤ H+2+H*(3*H+10)))
    · apply add_le_add (by linarith [rm.dim])
      exact (mul_le_mul_of_nonneg_left (by linarith [rm.disc]:3*delta F.K+10≤3*H+10)
       (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right rm.dim (by positivity))
  _≤_:=by
    have hl:H^3≤ H^4:=pow_le_pow_right₀ (by linarith:1≤ H) (by decide)
    have hk:H^2≤ H^3:=pow_le_pow_right₀ (by linarith:1≤ H) (by decide)
    nlinarith
lemma interval (hy:High H Y) (hr:Range S₀ Λ Y):vR S₀ Λ Y:=
 ⟨hy.lower rm.min,rm.vu hy,hr⟩
lemma qfC (hy:High H Y) (hp:Y < log (qd p₀)) :
  exp (3*H) < (prime p₀:ℝ):=by
 apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (natPrime p₀).pos)).mp
 by_contra! h
 have hb:=mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) F.degree)
 nlinarith [hy.large rm.min,rm.min,rm.dim,qkD p₀]
end Room
def dil (n:ℕ) (x:ℂ):=(n:ℂ)*x
lemma qaq (hn:0 < n):Function.Injective (dil n):=
 fun _ _ h=>mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
lemma Room.cleared (rm:Room P F H) (hx:x∈P) (hd:rm.den x ∣ n)
  (hn:(n:ℝ)≤ exp (3*H)):Whole F (dil n x) (radius F (4*H) (L P.card)):=by
 refine ⟨?_,((rm.cap _ hx).scale n).mono ?_⟩
 ·obtain ⟨k,rfl⟩:=hd
  rw [dil,Nat.cast_mul,mul_comm (rm.den x:ℂ),mul_assoc]
  exact (isIntegral_natCast k).mul (rm.ok _ hx)
 ·apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
  simp only [radius]
  rw [←exp_add,exp_le_exp]; linarith
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P V U:Finset ℂ} {D:Finset qf} {S:Finset qn} {g:qc} {x y p:ℂ} {s:qf} {H Y K:ℝ} {m n:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι]
variable {a b e h:ℝ} {i:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
namespace ql
open qa.qw
variable {α:Type}
open qj qa.qr
variable {p₀:Place F.K} {I₀:NZ F.K} {S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {I:Ideal (𝓞 F.K)} {Λ μ ε:ℝ}
variable {rm:Room P F H}
lemma qei (p:Place F.K) (hm:0 < m) :
  qj.step F (m:ℂ) p = ↑(ord p (qi (m:𝓞 F.K))):=by
 simpa only [map_natCast] using qeg (F:=F) (Nat.cast_ne_zero.mpr hm.ne' :
  (m:𝓞 F.K)≠0) p
lemma qjW (hm:0 < m) (hu:m < prime p₀):qj.step F (m:ℂ) p₀=0:=by
 rw [qei _ hm]
 have h : ¬1≤ ord p₀ (qi (m:𝓞 F.K)):=
  mt (qbM p₀ hm.ne').mp (fun h=>(not_le.mpr hu) (Nat.le_of_dvd hm h))
 omega
lemma quI (hx:x∈F.K) (hn:x≠0) (hm:0 < m) (hu:m < prime p₀) :
  qj.step F (dil m x) p₀=qj.step F x p₀:=by
 rw [dil,qaD (show (m:ℂ)∈F.K by simp) hx (Nat.cast_ne_zero.mpr hm.ne') hn,
  qjW hm hu,zero_add]
def Hit (F:qb) (s:qf) (p:Place F.K):Prop:=
 vec s=0 ∨ 1≤ qj.step F (vec s) p
def mark (F:qb) (s:qf) (p:Place F.K):ℝ:=
 if Hit F s p then 1 else 0
def value (F:qb) (a:ℝ) (S:Finset (Place F.K)) (s:qf):=
 survive a S (mark F s)
def Pass (F:qb) (S:Finset (Place F.K)) (s:qf):=
 ∀ p∈S, ¬Hit F s p
def kept (F:qb) (S:Finset (Place F.K)) (D:Finset qf):=
 D.filter (Pass F S)
def pass (F:qb) (S:Finset (Place F.K)) (P:Finset ℂ):=
 kept F S (P ×ˢ P)
lemma qhe (F:qb) (S:Finset (Place F.K)) (s:qf) :
  value F 1 S s=if Pass F S s then 1 else 0:=by
 have e (p:Place F.K):(1 - 1*mark F s p)=if ¬Hit F s p then 1 else 0:=by
  unfold mark; split <;> simp_all
 unfold value survive qJ.avoid qJ.scale
 simp_rw [e]
 rw [prod_boole]; exact if_congr Iff.rfl rfl rfl
lemma qjk (hx:x∈integral F) (hy:y∈integral F) (p:Place F.K) :
  reprZ F x - reprZ F y∈p.asIdeal ↔ Hit F (x,y) p:=by
 have e:(packet {p} 1).val=p.asIdeal:=by simp [qbc]
 rw [←e,←Ideal.Quotient.eq,eq_comm]
 change ql.label F 1 {p} y=ql.label F 1 {p} x ↔ y-x=0 ∨ 1≤ qj.step F (y-x) p
 by_cases he:y=x
 ·simp [he]
 rw [quY hy hx he,qfU ((integral F).sub_mem hy hx) (sub_ne_zero.mpr he),
  or_iff_right (sub_ne_zero.mpr he)]
lemma quG (hx:x∈F.K) (hy:y∈F.K)
  (hx':dil m x∈integral F) (hy':dil m y∈integral F)
  (hm:0 < m) (hu:m < prime p₀) :
  sample F (dil m) (dil m) (x,y) p₀=mark F (x,y) p₀:=by
 have e:Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀:=by
  unfold Hit vec
  simp only [dil,←mul_sub]
  by_cases he:y-x=0
  ·simp [he]
  have h:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  rw [or_iff_right (mul_ne_zero h he),or_iff_right he]
  rw [show (m:ℂ)*(y-x)=dil m (y-x) from rfl,quI (F.K.sub_mem hy hx) he hm hu]
 unfold sample mark
 simp only [qjk hx' hy',e]
lemma qP.collect {ι α:Type} [DecidableEq ι] {I:Finset ι} {U:Finset α}
  {g:α→ι} {f e:α→ℝ} (hg : ∀ x∈U,g x∈I)
  (h : ∀ i∈I,qP (∑ x∈U with g x=i,f x) (∑ x∈U with g x=i,e x) μ ε) :
  qP (∑ x∈U,f x) (∑ x∈U,e x) μ (I.card*ε):=by
 unfold qP at *
 rw [←sum_fiberwise_of_maps_to hg f,←sum_fiberwise_of_maps_to hg e,sum_mul,
  ←sum_sub_distrib]
 refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
 rw [←mul_sum,sum_add_distrib,←sum_div,sum_const,nsmul_eq_mul]
def names (H:ℝ):=Icc 1 ⌊exp H⌋₊
lemma qfV (H:ℝ):((names H).card:ℝ)≤ exp H:=by
 simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
 exact Nat.floor_le (exp_pos _).le
lemma jF (h:m∈names H):0 < m∧(m:ℝ)≤ exp H:=
 ⟨(mem_Icc.mp h).1,(Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩
namespace Room
variable (rm:Room P F H)
def sheet (U:Finset ℂ) (m:ℕ):=U.filter (rm.den · = m)
def tag (s:qf):=(rm.den s.1,rm.den s.2)
def common (s:qf):=rm.den s.1*rm.den s.2
def vn (s:qf):=dil (rm.common s) (vec s)
def integer (s:qf):=reprZ F (rm.vn s)
def test (I₀:NZ F.K) (s:qf):ℝ:=if rm.integer s∈I₀.val then 1 else 0
lemma qwj (I₀:NZ F.K) (s:qf):0≤ rm.test I₀ s:=by
 unfold test; split <;> simp
lemma name (hx:x∈P):rm.den x∈names H:=
 mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.vo x hx)⟩
lemma qgg (hx:s∈P ×ˢ P):rm.tag s∈names H ×ˢ names H:=
 mem_product.mpr ⟨rm.name (mem_product.mp hx).1,rm.name (mem_product.mp hx).2⟩
lemma qcQ (U:Finset ℂ) (m:ℕ):rm.sheet U m⊆U:=filter_subset _ _
lemma qgR (U V:Finset ℂ) (i:ℕ × ℕ) :
  ((U ×ˢ V).filter fun s=>rm.tag s=i)=rm.sheet U i.1 ×ˢ rm.sheet V i.2:=by
 ext s
 simp only [sheet,tag,mem_filter,mem_product,Prod.ext_iff]
 tauto
lemma qaf (hu:U⊆P) (hx:x∈rm.sheet U m) (hd:m ∣ n)
  (hn:(n:ℝ)≤ exp (3*H)) :
  Whole F (dil n x) (radius F (4*H) (L P.card)):=
 rm.cleared (hu (mem_filter.mp hx).1) (by rwa [(mem_filter.mp hx).2]) hn
lemma qbA (hs:s∈P ×ˢ P):0 < rm.common s:=
 Nat.mul_pos (rm.pos _ (mem_product.mp hs).1) (rm.pos _ (mem_product.mp hs).2)
lemma qbz (hs:s∈P ×ˢ P):(rm.common s:ℝ)≤ exp (2*H):=by
 rw [common,Nat.cast_mul,two_mul,exp_add]
 exact mul_le_mul (rm.vo _ (mem_product.mp hs).1) (rm.vo _ (mem_product.mp hs).2)
  (Nat.cast_nonneg _) (exp_pos _).le
lemma quE (hy:High H Y) (hr:Range S₀ Λ Y) (hx:x∈P) (hy':y∈P)
  (h₁:rm.den x ∣ n) (h₂:rm.den y ∣ n) (hn:0 < n) (hl:(n:ℝ)≤ exp (3*H))
  (a:ℝ) :
  survive a S₀ (sample F (dil n) (dil n) (x,y))=value F a S₀ (x,y):=by
 apply prod_congr rfl
 intro p hp
 have hs:n < prime p:=by exact_mod_cast hl.trans_lt (rm.qfC hy (hr p hp).1)
 rw [qJ.scale,qJ.scale,quG (rm.field hx) (rm.field hy')
  (jc (rm.cleared hx h₁ hl)) (jc (rm.cleared hy' h₂ hl)) hn hs]
lemma qeo (hs:s∈P ×ˢ P) (hn:rm.common s=n) (I₀:NZ F.K) :
  rm.test I₀ s=jn I₀ (dil n) (dil n) s:=by
 subst n
 obtain ⟨hx,hy⟩:=mem_product.mp hs
 have ht:(rm.common s:ℝ)≤ exp (3*H):=
  (rm.qbz hs).trans (exp_le_exp.mpr (by linarith [rm.lower]))
 have xh:=jc (rm.cleared hx (dvd_mul_right _ _) ht)
 have yh:=jc (rm.cleared hy (dvd_mul_left _ _) ht)
 change dil (rm.common s) s.1∈integral F at xh
 change dil (rm.common s) s.2∈integral F at yh
 have e:rm.integer s = -(reprZ F (dil (rm.common s) s.1) -
    reprZ F (dil (rm.common s) s.2)):=by
  apply F.qaT
  rw [integer,vn,vec,dil,mul_sub]
  rw [map_neg,map_sub,jv xh,jv yh,neg_sub]
  exact jv ((integral F).sub_mem yh xh)
 unfold test jn
 rw [e,Submodule.neg_mem_iff]
set_option maxHeartbeats 1800000 in
lemma fixed (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (ha:0≤ a) (ha':a≤1) (hf:Free I₀ S₀) (hi:logN I₀.val≤ L P.card/32)
  (hu:U⊆P) (hv:V⊆P) {i:ℕ × ℕ} (hn:i∈names H ×ˢ names H) :
  let D:=(U ×ˢ V).filter fun s=>rm.tag s=i
  qP (∑ s∈D,rm.test I₀ s*value F a S₀ s)
    (∑ s∈D,rm.test I₀ s) (model a S₀)
    (exp (-Y/2)*((sizeI I₀)⁻¹*(exp (L P.card+4*(4*H)^2) *
      (√(U.card:ℝ) * √(V.card:ℝ))))):=by
 obtain ⟨hi₁,hi₂⟩:=mem_product.mp hn
 let n:=i.1*i.2
 have hp:0 < n:=Nat.mul_pos (jF hi₁).1 (jF hi₂).1
 have hl:(n:ℝ)≤ exp (3*H):=by
  unfold n; rw [Nat.cast_mul]
  apply (mul_le_mul (jF hi₁).2 (jF hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]; linarith [rm.lower]
 have ha₁:i.1 ∣ n:=dvd_mul_right _ _
 have ha₂:i.2 ∣ n:=dvd_mul_left _ _
 have hb:=(rm.span hh).pair (qaq hp).injOn
  (fun _ hx=>rm.qaf hu hx ha₁ hl) (qaq hp).injOn
  (fun _ hx=>rm.qaf hv hx ha₂ hl)
 have hs:=hb.sieve (rm.interval hy hr) hf hi ha ha'
 let D:=rm.sheet U i.1 ×ˢ rm.sheet V i.2
 have he (s:qf) (hs:s∈D) :
    rm.test I₀ s=jn I₀ (dil n) (dil n) s ∧
    value F a S₀ s=survive a S₀ (sample F (dil n) (dil n) s):=by
  obtain ⟨h₁,h₂⟩:=mem_product.mp hs
  obtain ⟨hx,hx'⟩:=mem_filter.mp h₁
  obtain ⟨ht,ht'⟩:=mem_filter.mp h₂
  exact ⟨rm.qeo (mem_product.mpr ⟨hu hx,hv ht⟩) (by rw [common,hx',ht']) _,
    (rm.quE hy hr (hu hx) (hv ht) (by rwa [hx']) (by rwa [ht']) hp hl a).symm⟩
 have he₁:(∑ s∈D,rm.test I₀ s*value F a S₀ s) =
    measure D (sample F (dil n) (dil n)) S₀ a (jn I₀ (dil n) (dil n)):=
  sum_congr rfl fun s hs=>congrArg₂ (· * ·) (he s hs).1 (he s hs).2
 have he₂:(∑ s∈D,rm.test I₀ s) =
    ∑ s∈D,jn I₀ (dil n) (dil n) s:=
  sum_congr rfl fun s hs=>(he s hs).1
 rw [qgR]
 dsimp only
 rw [he₁,he₂]
 apply hs.weaken (qcI _ _).le
 have:=jQ I₀
 gcongr
 ·exact rm.qcQ _ _
 ·exact rm.qcQ _ _
include rm in
lemma qkq (hh:Ample P H) (hy:High H Y) :
  (((names H ×ˢ names H).card:ℝ)*exp (-Y/2))*exp (L P.card+4*(4*H)^2)
    ≤ exp (-Y/3)*P.card:=by
 have hn:=(rm.span hh).large
 rw [card_product,Nat.cast_mul,exp_add,qct (rm.qdT hh)]
 have hl:((names H).card:ℝ)*(names H).card*exp (-Y/2)*exp (4*(4*H)^2)*2 ≤
    exp (-Y/3):=by
  apply le_trans (b:=exp H*exp H*exp (-Y/2)*exp (4*(4*H)^2)*exp 1)
  ·gcongr <;> first | exact qfV _ | linarith [add_one_le_exp 1]
  simp only [←exp_add,exp_le_exp]
  nlinarith [hy.large rm.min,rm.min]
 linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) P.card)]
lemma qiA (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (ha:0≤ a) (ha':a≤1) (hf:Free I₀ S₀) (hi:logN I₀.val≤ L P.card/32)
  (hu:U⊆P) (hv:V⊆P) :
  qP (∑ s∈U ×ˢ V,rm.test I₀ s*value F a S₀ s)
    (∑ s∈U ×ˢ V,rm.test I₀ s) (model a S₀)
    (exp (-Y/3)*P.card*((sizeI I₀)⁻¹*(√(U.card:ℝ) * √(V.card:ℝ)))):=by
 apply (qP.collect (fun _ hs=>rm.qgg (product_subset_product hu hv hs))
  (fun _ h=>rm.fixed hh hy hr ha ha' hf hi hu hv h)).weaken (qcI _ _).le
 have:=jQ I₀
 exact le_trans (le_of_eq (by ring))
  (mul_le_mul_of_nonneg_right (rm.qkq hh hy) (by positivity))
lemma one (s:qf):rm.test 1 s=1:=by
 unfold test
 change (if _∈(1:Ideal (𝓞 F.K)) then _ else _)=_
 rw [Ideal.one_eq_top,if_pos Submodule.mem_top]
include rm in
lemma sieve (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (ha:0≤ a) (ha':a≤1) (hu:U⊆P) (hv:V⊆P) :
  qP (∑ s∈U ×ˢ V,value F a S₀ s) (U.card*V.card) (model a S₀)
    (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))):=by
 have hi:logN (1:NZ F.K).val≤ L P.card/32:=by
  change logN (1:Ideal (𝓞 F.K))≤_
  rw [logN,map_one,Nat.cast_one,log_one]
  linarith [(rm.span hh).large]
 simpa only [rm.one,one_mul,sum_const,nsmul_eq_mul,mul_one,qgH,inv_one,
  card_product,Nat.cast_mul] using rm.qiA hh hy hr ha ha' (qfw _) hi hu hv
end Room
end Wide
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P V U:Finset ℂ} {D E:Finset qf} {x:ℂ} {s:qf} {H Y K:ℝ} {F:qb}
variable {e h T:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace ql
open qa.qw
open qj qa.qr
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {rm:Room P F H}
lemma jl (T:Finset (Place L₀)):0 < qs T:=exp_pos _
lemma qsC (T:Finset (Place L₀)):qs T≤1:=
 exp_le_one_iff.mpr (neg_nonpos.mpr (qbp _))
lemma qcG:s∈kept F S₀ E ↔ s∈E∧Pass F S₀ s:=mem_filter
lemma vI:s∈pass F S₀ P ↔ s∈P ×ˢ P∧Pass F S₀ s:=mem_filter
lemma qsU (F:qb) (S₀:Finset (Place F.K)) (P:Finset ℂ) :
  pass F S₀ P⊆P ×ˢ P:=filter_subset _ _
lemma qqK (hs:T₀⊆S₀) (he:E⊆D) :
  kept F S₀ E⊆kept F T₀ D:=fun s h=>by
 obtain ⟨ht,hh⟩:=qcG.mp h
 exact qcG.mpr ⟨he ht,fun _ hp=>hh _ (hs hp)⟩
lemma qgh (hs:E⊆P ×ˢ P):pass F S₀ P ∩ E=kept F S₀ E:=by
 ext x
 rw [mem_inter,vI,qcG]
 exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨hs h.1,h.2⟩,h.1⟩⟩
lemma qlO (F:qb) (S₀:Finset (Place F.K)) (E:Finset qf) :
  ∑ s∈E,value F 1 S₀ s=((kept F S₀ E).card:ℝ):=by
 simp only [qhe,sum_boole,kept]
namespace Room
variable (rm:Room P F H)
include rm
lemma qgr (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hu:U⊆P) (hv:V⊆P) :
  qP ((kept F S₀ (U ×ˢ V)).card:ℝ) (U.card*V.card) (qs S₀)
    (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))):=by
 simpa only [qlO,model,one_mul,qs] using
  (sieve (rm:=rm) hh hy hr zero_le_one le_rfl hu hv)
lemma plain (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y) (hu:U⊆P) :
  qP ((pass F S₀ U).card:ℝ) (U.card^2) (qs S₀)
    (exp (-Y/3)*P.card*U.card):=by
 have h:=qgr (rm:=rm) hh hy hr hu hu
 rwa [Real.mul_self_sqrt (Nat.cast_nonneg _),←sq] at h
lemma bounds (hh:Ample P H) (hy:High H Y) (hr:Range S₀ (L P.card) Y) :
  qz.Upper P (pass F S₀ P) (qs S₀) 2 (exp (-Y/3)) ∧
  qz.Lower P (pass F S₀ P) (qs S₀) (1/2) (exp (-Y/3)):=by
 have hm:=jl S₀
 have e (U V:Finset ℂ) (hu:U⊆P) (hv:V⊆P) :
    qP (qz.hits (pass F S₀ P) (U ×ˢ V)) (U.card*V.card) (qs S₀)
      (exp (-Y/3)*P.card*(U.card+V.card)):=by
  rw [qz.hits,qgh (product_subset_product hu hv)]
  exact (qgr (rm:=rm) hh hy hr hu hv).weaken hm.le
    (mul_le_mul_of_nonneg_left (qlp _ _) (by positivity))
 constructor
 ·intro U hu V hv
  exact (e U V hu hv).upper.trans
    (by linarith [show 0≤ qs S₀*U.card*V.card by positivity])
 ·intro U hu V hv
  linarith [(e U V hu hv).lower,show 0≤ qs S₀*U.card*V.card by positivity]
end Room
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {p:ℂ} {Y K:ℝ} {F:qb}
variable {h Z:ℝ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀]
namespace ql
open qa.qw
open qj qa.qr
variable {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {Λ:ℝ}
def raiseTo (S₀:Finset (Place L₀)) (Z:ℝ):=
 S₀.filter fun p=>Z < log (qd p)
lemma qmd (h:Range S₀ Λ Y) (Z:ℝ) :
  Range (raiseTo S₀ Z) Λ Z:=
 fun _ hp=>⟨(mem_filter.mp hp).2,(h _ (mem_filter.mp hp).1).2⟩
lemma qhf (hd:qC.vu F (delta F.K)≤ Y)
  (hy:1≤ Y) (hz:Y≤ Z)
  (h : ∀ p∈S₀,Y≤ log (qd p)∧log (qd p)≤ Z) :
  volume S₀≤ log (Z/Y)+13:=by
 simpa only [volume,chance,one_div] using qC.mertens le_rfl hy hd hz h
lemma qtG (hi:vR S₀ Λ Y) (hz:Y≤ Z) :
  qs (raiseTo S₀ Z)≤ qs S₀*(exp 13*(Z/Y)):=by
 have hl:1≤ Y:=by linarith [hi.start]
 have hm : ∀ p∈S₀ \ raiseTo S₀ Z,Y≤ log (qd p)∧log (qd p)≤ Z:=by
  intro p hp
  obtain ⟨h,h'⟩:=mem_sdiff.mp hp
  exact ⟨(hi.range _ h).1.le,not_lt.mp fun he=>h' (mem_filter.mpr ⟨h,he⟩)⟩
 have hv:=qhf hi.good hl hz hm
 have he:volume (S₀ \ raiseTo S₀ Z)=volume S₀ - volume (raiseTo S₀ Z):=
  sum_sdiff_eq_sub (filter_subset _ _)
 have hp:0 < Z/Y:=div_pos (by linarith) (by linarith)
 rw [he] at hv
 unfold qs
 rw [←exp_log hp,←exp_add,←exp_add,exp_le_exp]
 linarith
lemma vR.qwU (hi:vR S₀ Λ Y) (hl:Y≤Λ) :
  volume S₀≤ log Λ - log Y+13:=by
 have hy:0 < Y:=by linarith [hi.start]
 rw [←log_div (hy.trans_le hl).ne' hy.ne']
 exact qhf hi.good (by linarith [hi.start]) hl (fun p hp =>
  ⟨(hi.range p hp).1.le,(hi.range p hp).2.trans (by unfold limit; linarith)⟩)
lemma qiR (hi:vR S₀ Λ Y) (hl:Y≤Λ) (hf:Half F S₀ T₀) :
  exp (log Y/2 - 7)≤ qs T₀ * √Λ:=by
 have hy:0 < Y:=by linarith [hi.start]
 have hp:=hy.trans_le hl
 have hm:=jl T₀
 rw [←log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul hm.ne'
  (Real.sqrt_pos.mpr hp).ne',qs,log_exp,log_sqrt hp.le]
 linarith [hi.qwU hl,hf.balance]
end Wide
end ql
end qa.qe
end
end
section
section
open Finset Real Filter
open scoped Pointwise ComplexConjugate
namespace qa.qe
open qc qk qa.qg
variable {P V U A B:Finset ℂ} {D E:Finset qf} {S:Finset qn} {g:qc} {x y p t z:ℂ} {s:qf} {c:qn} {C H R J X Y K:ℝ} {k m n r:ℕ} {F:qb} {ι:Type} [Fintype ι] [DecidableEq ι] {β:ι→ℂ} {M:ι→ℕ}
variable {u v w:ℂ} {a b d e h Z T:ℝ} {i j:ℕ}
open NumberField qa.qh
open scoped nonZeroDivisors
variable {L₀:Type} [Field L₀] [NumberField L₀] {σ τ:F.K →+* ℂ}
namespace ql
open qa.qw
variable {α:Type} {A₀:AddSubgroup ℂ}
open qj qa.qr
variable {p₀:Place F.K} {v₀:𝓞 F.K} {I₀:NZ F.K} {T₀ S₀:Finset (Place F.K)}
namespace Wide
open qq qt
variable {I J:Ideal (𝓞 F.K)} {Λ ω ε:ℝ}
variable {rm:Room P F H}
namespace qF
open qB
variable {𝒜:Finset (NZ F.K)} {s':qf} {c':qn}
def below (K:Type) [Field K] [NumberField K] (Y:ℝ):=
 places K (exp Y)
lemma vT {p:Place L₀} : p∈below L₀ Y ↔ log (qd p)≤ Y:=
 qaZ.trans (log_le_iff_le_exp (qO p)).symm
def smooth (Y:ℝ) (I:Ideal (𝓞 L₀)):=jj (below L₀ Y) I
def part (Y:ℝ) (I:Ideal (𝓞 L₀)):=qbe (below L₀ Y) (fun p=>ord p I)
lemma qdR (Y:ℝ) (I:Ideal (𝓞 L₀)) (p:Place L₀) :
  ord p (part Y I).val=if log (qd p)≤ Y then ord p I else 0:=by
 rw [part,qdU]; simp only [vT]
lemma qkr (Y:ℝ) (I:Ideal (𝓞 L₀)):smooth Y (part Y I).val:=by
 refine ⟨nonZeroDivisors.ne_zero (part Y I).property,?_⟩
 intro p hp
 by_contra h
 have hz:ord p (part Y I).val=0:=by rw [qdR,if_neg (mt vT.mpr h)]
 exact multiplicity_eq_zero.mp hz hp
lemma qhR {p q:Place L₀} (hp:p≠q):IsCoprime p.asIdeal q.asIdeal:=
 Ideal.isCoprime_iff_sup_eq.mpr (p.isMaximal.coprime_of_ne q.isMaximal
  (fun he=>hp (IsDedekindDomain.HeightOneSpectrum.ext he)))
lemma qsR (Y:ℝ) (I:Ideal (𝓞 L₀)):(part Y I).val ∣ I:=by
 rw [←(qkr Y I:jj _ _).fact]
 refine prod_dvd_of_coprime (fun _ _ _ _ he=>(qhR he).pow) ?_
 intro p hp
 rw [qdR,if_pos (vT.mp hp)]
 exact pow_multiplicity_dvd _ _
lemma smooth.sub (hs:smooth Y I) (hj:J ∣ I):smooth Y J:=
 ⟨ne_zero_of_dvd_ne_zero hs.1 hj,fun p hp=>hs.2 p (hp.trans hj)⟩
lemma smooth.free (hs:smooth Y I₀.val) (hr:Range S₀ Λ Y):Free I₀ S₀:=by
 intro p hp
 have hh:p ∉ below F.K Y:=mt vT.mp (not_le.mpr (hr p hp).1)
 rw [←(hs:jj _ _).fact]
 exact IsCoprime.prod_left fun q hq=>(qhR (by rintro rfl; contradiction)).pow_left
set_option maxHeartbeats 1800000 in
lemma smooth.divisor (hs:smooth Y I) (hy:0≤ Y) (hz:0 < Z) (hb:Z≤ logN I) :
  ∃ J₀:NZ F.K,J₀.val ∣ I∧smooth Y J₀.val∧Z≤ logN J₀.val∧logN J₀.val≤ Z+Y:=by
 induction hN:Ideal.absNorm I using Nat.strong_induction_on generalizing I with
 | h n ih =>
  by_cases ha:logN I≤ Z+Y
  ·exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hs.1⟩,dvd_refl I,hs,hb,ha⟩
  have hd : ∃ p∈below F.K Y,p.asIdeal ∣ I:=by
    by_contra! hu
    have h:logN I=0:=by
      rw [(hs:jj _ _).cost]
      exact sum_eq_zero fun p hp=>by rw [ord,multiplicity_eq_zero.mpr (hu p hp)]; simp
    linarith
  obtain ⟨p,hp,J,hj⟩:=hd
  have hdiv:J ∣ I:=hj.symm ▸ dvd_mul_left J p.asIdeal
  have ht:=hs.sub hdiv
  have hv:logN I=log (qd p)+logN J:=by
    rw [hj,qaX p.prime.ne_zero ht.1]; rfl
  have hu:Ideal.absNorm J < n:=by
    rw [←hN]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [←vq hs.1,←vq ht.1,exp_lt_exp]; linarith [qax p]
  obtain ⟨K',h₁,h₂,h₃,h₄⟩:=ih _ hu ht (by linarith [vT.mp hp]) rfl
  exact ⟨K',h₁.trans hdiv,h₂,h₃,h₄⟩
lemma qtK {p:Place L₀} (hy:2≤ Y) (hp:p∈below L₀ Y) :
  debt (1-1/Y) p≤15*(prime p:ℝ)⁻¹:=by
 let x:=(1-1/Y)*log (qd p)
 have hy':0 < Y:=by linarith
 have ha:1/2≤1-1/Y:=by linarith [one_div_le_one_div_of_le (by norm_num) hy]
 have hx:1/4≤ x:=by unfold x; nlinarith [qax p]
 have ht:5/4≤ exp x:=by linarith [add_one_le_exp x]
 have hx':log (qd p)≤1+x:=by
  unfold x
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [(div_le_one hy').mpr (vT.mp hp)]
 have hq:qd p≤3*exp x:=by
  apply le_trans ((log_le_iff_le_exp (qO _)).mp hx')
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le
 change 1/(exp x-1)≤_
 rw [←div_eq_mul_inv,(div_le_div_iff₀ (by linarith:0 < exp x - 1) (jG p))]
 linarith [qad p]
set_option maxHeartbeats 1800000 in
lemma qvl (hy:2≤ Y) (hs : ∀ I∈𝒜,smooth Y I.val)
  (hz : ∀ I∈𝒜,Z≤ logN I.val) :
  ∑ I∈𝒜,(sizeI I)⁻¹≤ exp (15*((12+8*log (Y+1))*deg F.K) - Z/Y):=by
 have hy':0 < Y:=by linarith
 have ha:0 < 1 - 1/Y:=by linarith [one_div_le_one_div_of_le (by norm_num) hy]
 have hp : ∀ p∈below F.K Y,log (prime p)≤ Y:=fun p hp =>
  (log_le_log (jG _) (qad _)).trans (vT.mp hp)
 have h1 : ∑ p∈below F.K Y,debt (1-1/Y) p≤15*((12+8*log (Y+1))*deg F.K):=by
  apply (sum_le_sum (fun p h=>qtK hy h)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (qdY hy'.le hp) (by norm_num)
 let A:=𝒜.image Subtype.val
 have hA : ∀ I∈A,jj (below F.K Y) I:=by
  intro I h
  obtain ⟨J,hJ,rfl⟩:=mem_image.mp h
  exact hs _ hJ
 have h2:=(qiT hA ha).trans (exp_le_exp.mpr h1)
 unfold A at h2
 rw [sum_image Subtype.val_injective.injOn] at h2
 rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
 apply le_trans _ h2
 refine sum_le_sum fun I hI => ?_
 have e:exp (logN I.val)=sizeI I:=vq (nz I)
 rw [←e,←exp_neg,←exp_add,exp_le_exp]
 rw [neg_mul,sub_mul,one_mul,one_div,inv_mul_eq_div]
 linarith [div_le_div_of_nonneg_right (hz I hI) hy'.le]
set_option maxHeartbeats 1800000 in
lemma qpF (rm:Room P F H) (hh:Ample P H)
  (hi:logN I₀.val≤ L P.card/32) {i:ℕ × ℕ} (hn:i∈names H ×ˢ names H) :
  ∑ s∈P ×ˢ P with rm.tag s=i,rm.test I₀ s ≤
    (sizeI I₀)⁻¹*(exp (L P.card+4*(4*H)^2)*P.card):=by
 obtain ⟨hi₁,hi₂⟩:=mem_product.mp hn
 let n:=i.1*i.2
 have hp:0 < n:=Nat.mul_pos (jF hi₁).1 (jF hi₂).1
 have hl:(n:ℝ)≤ exp (3*H):=by
  unfold n; rw [Nat.cast_mul]
  apply (mul_le_mul (jF hi₁).2 (jF hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]; linarith [rm.lower]
 have ha₁:i.1 ∣ n:=dvd_mul_right _ _
 have ha₂:i.2 ∣ n:=dvd_mul_left _ _
 have hb:=(rm.span hh).pair (qaq hp).injOn
  (fun _ hx=>rm.qaf (Subset.refl P) hx ha₁ hl) (qaq hp).injOn
  (fun _ hx=>rm.qaf (Subset.refl P) hx ha₂ hl)
 have hs:=hb.qja (I₀:=I₀) (by linarith [(rm.span hh).large])
 have ht : ∑ s∈P ×ˢ P with rm.tag s=i,rm.test I₀ s =
    jk I₀ (rm.sheet P i.1) (dil n) (rm.sheet P i.2) (dil n):=by
  rw [jk,←rm.qgR]
  refine sum_congr rfl fun s h=>rm.qeo (mem_filter.mp h).1 ?_ _
  exact congrArg (fun t=>t.1*t.2) (mem_filter.mp h).2
 rw [ht]
 apply hs.trans
 have:=jQ I₀
 have hh':(P.card:ℝ) = √(P.card:ℝ)*√(P.card:ℝ):=(Real.mul_self_sqrt (by positivity)).symm
 conv_rhs=>rw [hh']
 gcongr <;> exact rm.qcQ _ _
lemma qml (rm:Room P F H) (hh:Ample P H)
  (hi:logN I₀.val≤ L P.card/32) :
  ∑ s∈P ×ˢ P,rm.test I₀ s ≤
    exp (70*H^2)*P.card^2*(sizeI I₀)⁻¹:=by
 rw [←sum_fiberwise_of_maps_to (g:=rm.tag) (fun _ h=>rm.qgg h)]
 apply (sum_le_sum (fun i hi'=>qpF rm hh hi hi')).trans
 rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,exp_add,qct (rm.qdT hh)]
 have h:((names H).card:ℝ)*(names H).card*exp (4*(4*H)^2)*2≤ exp (70*H^2):=by
  apply le_trans (b:=exp H*exp H*exp (4*(4*H)^2)*exp 1)
  ·gcongr <;> first | exact qfV _ | linarith [add_one_le_exp 1]
  simp only [←exp_add,exp_le_exp]
  nlinarith [rm.min]
 have:=jQ I₀
 linarith [mul_le_mul_of_nonneg_right h (by positivity:0≤(P.card:ℝ)^2*(sizeI I₀)⁻¹)]
set_option maxHeartbeats 1800000 in
lemma qsV (rm:Room P F H) (hh:Ample P H)
  (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hi:logN I₀.val≤ L P.card/32) (hf:Free I₀ S₀) :
  ∑ s∈pass F S₀ P,rm.test I₀ s ≤
    (qs S₀*P.card^2)*exp (71*H^2)*(sizeI I₀)⁻¹:=by
 have hs:=(rm.qiA hh hy hr zero_le_one le_rfl hf hi
  (Subset.refl _) (Subset.refl _)).upper
 have e : ∑ s∈P ×ˢ P,rm.test I₀ s*value F 1 S₀ s =
    ∑ s∈pass F S₀ P,rm.test I₀ s:=by
  simp only [qhe,mul_ite,mul_one,mul_zero,pass,kept,sum_filter]
 rw [e,model,one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
 have hp:0≤ qs S₀:=(jl _).le
 change _≤ qs S₀*_ at hs
 apply hs.trans
 have h:1.05*exp (70*H^2)+exp (-Y/3)≤ exp (71*H^2):=by
  rw [show 71*H^2=H^2+70*H^2 by ring,exp_add]
  have he:3≤ exp (H^2):=by nlinarith [rm.min,add_one_le_exp (H^2)]
  have he':1≤ exp (70*H^2):=one_le_exp_iff.mpr (by positivity)
  nlinarith [qwp (hy.lower rm.min)]
 have:=jQ I₀
 linarith [mul_le_mul_of_nonneg_left (qml rm hh hi) hp,
  mul_le_mul_of_nonneg_right h (by positivity:0≤ qs S₀*P.card^2*(sizeI I₀)⁻¹)]
def low (rm:Room P F H) (Y:ℝ) (s:qf):=part Y (qi (rm.integer s))
set_option maxHeartbeats 1800000 in
lemma qmB (rm:Room P F H) (hh:Ample P H)
  (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hz:0 < Z) (hl:Z+Y≤ L P.card/32)
  (hs:D⊆pass F S₀ P) (hb : ∀ s∈D,Z≤ logN (low rm Y s).val) :
  (D.card:ℝ)≤ qs S₀*P.card^2 *
    exp (71*H^2+15*((12+8*log (Y+1))*deg F.K) - Z/Y):=by
 have hy':2≤ Y:=by linarith [hy.lower rm.min]
 have he (s:D):=(qkr Y (qi (rm.integer s.val))).divisor
  (by linarith) hz (hb s.val s.property)
 choose f hf using he
 let 𝒜:=D.attach.image f
 have ok (I) (hi:I∈𝒜):smooth Y I.val∧Z≤ logN I.val∧logN I.val≤ Z+Y:=by
  obtain ⟨s,_,rfl⟩:=mem_image.mp hi
  exact (hf s).2
 have all (s) (h:s∈D) : ∃ I∈𝒜,rm.test I s=1:=by
  let x:D:=⟨s,h⟩
  have hi:(f x).val ∣ qi (rm.integer s):=(hf x).1.trans (qsR Y _)
  exact ⟨f x,mem_image_of_mem f (mem_attach D x),
    if_pos (Ideal.dvd_span_singleton.mp hi)⟩
 let R:=qs S₀*P.card^2
 apply le_trans (b:=∑ I∈𝒜,R*exp (71*H^2)*(sizeI I)⁻¹)
 ·apply qbB (fun s I=>rm.test I s=1) all
  intro I hI D' hD' hd'
  obtain ⟨hi,_,hk⟩:=ok I hI
  have hd:(D'.card:ℝ) = ∑ s∈D',rm.test I s:=by
    rw [sum_congr rfl hd',sum_const,nsmul_eq_mul,mul_one]
  rw [hd]
  exact (sum_le_sum_of_subset_of_nonneg (hD'.trans hs)
    (fun s _ _=>rm.qwj I s)).trans (qsV rm hh hy hr (hk.trans hl) (hi.free hr))
 rw [←mul_sum,sub_eq_add_neg,add_assoc,exp_add (71*H^2),←mul_assoc]
 have h0:0≤ R:=mul_nonneg (jl _).le (by positivity)
 exact mul_le_mul_of_nonneg_left
  (qvl hy' (fun I hi=>(ok I hi).1) (fun I hi=>(ok I hi).2.1)) (by positivity)
lemma qvg (rm:Room P F H) (hh:Ample P H)
  (hy:High H Y) (hr:Range S₀ (L P.card) Y)
  (hz:0 < Z) (hl:Z+Y≤ L P.card/32)
  (hgain:71*H^2+15*((12+8*log (Y+1))*deg F.K)+X≤ Z/Y) :
  ((pass F S₀ P).filter (fun s=>Z < logN (low rm Y s).val)).card ≤
    qs S₀*P.card^2*exp (-X):=by
 refine (qmB rm hh hy hr hz hl (filter_subset _ _)
  (fun _ h=>(mem_filter.mp h).2.le)).trans ?_
 exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
  (mul_nonneg (jl _).le (by positivity))
def embAt (σ:F.K →+* ℂ) (z:ℂ):=σ (pick F z)
lemma qit (σ:F.K →+* ℂ) (hx:x∈F.K) (hy:y∈F.K) :
  embAt σ (x-y)=embAt σ x - embAt σ y:=by
 rw [embAt,qku hx hy,map_sub]; rfl
lemma qpb (σ:F.K →+* ℂ) (hx:x∈F.K) (hy:y∈F.K) :
  embAt σ (x*y)=embAt σ x*embAt σ y:=by
 rw [embAt,qdS hx hy,map_mul]; rfl
lemma qiq (σ:F.K →+* ℂ) (n:ℕ):embAt σ n=n:=by
 have h:pick F (n:ℂ)=n:=F.K.subtype.injective
  ((qD (by simp)).trans (map_natCast F.K.subtype n).symm)
 rw [embAt,h,map_natCast]
lemma qis (σ:F.K →+* ℂ) (z:𝓞 F.K):embAt σ (F.evalC z)=emb σ z:=by
 have h:pick F (F.evalC z)=(z:F.K):=
  F.K.subtype.injective (qD (qfo F z |> in_K))
 rw [embAt,h]; rfl
lemma qpc (σ:F.K →+* ℂ) (hx:x∈integral F) :
  emb σ (reprZ F x)=embAt σ x:=by
 rw [←qis,jv hx]
lemma qir (σ:F.K →+* ℂ) (hx:x∈F.K) (n:ℕ) :
  embAt σ (dil n x)=n*embAt σ x:=by
 rw [dil,qpb _ (by simp) hx,qiq]
def Fits (F:qb) (f:(F.K →+* ℂ)→ℝ) (U:Finset ℂ):=
 ∀ x∈U, ∀ y∈U, ∀ σ, ‖embAt σ x - embAt σ y‖ ≤ exp (f σ)
set_option maxHeartbeats 1800000 in
lemma quO (rm:Room P F H) {f:(F.K →+* ℂ)→ℝ}
  (h:Fits F f U) (hu:U⊆P) (hm:m∈names H) (hs : ∑ σ,f σ≤ X) (hx:0≤ X) :
  ((rm.sheet U m).card:ℝ)≤ exp (X+4*H^2):=by
 by_cases hn:(rm.sheet U m).Nonempty
 swap
 ·rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  exact (exp_pos _).le
 obtain ⟨y,hy⟩:=hn
 let r:=fun x=>reprZ F (dil m x - dil m y)
 have hh (x) (h:x∈rm.sheet U m):dil m x∈integral F:=
  jc (rm.qaf hu h dvd_rfl
    ((jF hm).2.trans (exp_le_exp.mpr (by linarith [rm.min]))))
 have he (x) (h:x∈rm.sheet U m):F.evalC (r x)=dil m x - dil m y:=
  jv ((integral F).sub_mem (hh x h) (hh y hy))
 have hi:Set.InjOn r ↑(rm.sheet U m):=by
  intro x hx z hz e
  have e':=congrArg F.evalC e
  rw [he x hx,he z hz] at e'
  exact qaq (jF hm).1 (sub_left_inj.mp e')
 have hb:qQ.qbs 1 ((rm.sheet U m).image r) (fun σ=>H+f σ):=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
  refine ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top,fun σ => ?_⟩
  rw [←qis,he x hx,qit _ (in_K (hh x hx)) (in_K (hh y hy)),
    qir _ (rm.field (hu (mem_filter.mp hx).1)),
    qir _ (rm.field (hu (mem_filter.mp hy).1)),←mul_sub,norm_mul,Complex.norm_natCast,exp_add]
  exact mul_le_mul (jF hm).2
    (h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 σ) (norm_nonneg _) (exp_pos _).le
 have hf : ∑ σ:F.K →+* ℂ,(H+f σ)≤ logN (1:Ideal (𝓞 F.K))+(X+2*H^2):=by
  rw [sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,logN,map_one,
    Nat.cast_one,log_one]
  change (F.degree:ℝ)*H+_≤_
  nlinarith [rm.dim,rm.min]
 have heq:deg F.K=(F.degree:ℝ):=rfl
 have hv:deg F.K*delta F.K/2≤ X+2*H^2:=by
  rw [heq]
  nlinarith [rm.dim,rm.disc,rm.min,qfj F]
 have hbound:=qQ.qhy one_ne_zero hb hf hv
 rw [card_image_of_injOn hi,heq] at hbound
 apply hbound.trans
 apply exp_le_exp.mpr
 have hp:0≤ delta F.K:=qC.vC _
 nlinarith [rm.min,rm.dim,qfj F]
lemma qfW (rm:Room P F H) {f:(F.K →+* ℂ)→ℝ}
  (h:Fits F f U) (hu:U⊆P) (hs : ∑ σ,f σ≤ X) (hx:0≤ X) :
  (U.card:ℝ)≤ exp (X+5*H^2):=by
 apply le_trans (b:=((names H).card:ℝ)*exp (X+4*H^2))
 ·rw [←nsmul_eq_mul,←sum_const,card_eq_sum_card_fiberwise
    (f:=rm.den) (t:=names H) (s:=U) (fun _ hx=>rm.name (hu hx)),Nat.cast_sum]
  exact sum_le_sum (fun _ hm=>quO rm h hu hm hs hx)
 apply (mul_le_mul_of_nonneg_right (qfV _) (exp_pos _).le).trans
 rw [←exp_add,exp_le_exp]
 nlinarith [rm.min]
abbrev Key:=ℤ × ℤ
def nbr (z:ℤ):=Icc (z-1) (z+1)
def around (z:Key):=nbr z.1 ×ˢ nbr z.2
def locate (R:ℝ) (z:ℂ):Key:=(⌊z.re/R⌋,⌊z.im/R⌋)
def patch (P:Finset ℂ) (f:ℂ→ℂ) (R:ℝ) (i:Key):=
 P.filter fun x=>i∈around (locate R (f x))
def keys (P:Finset ℂ) (f:ℂ→ℂ) (R:ℝ):=P.image (fun x=>locate R (f x))
lemma qjZ {a b:ℝ} (h : |a-b| ≤ R) (hr:0 < R) : ⌊a/R⌋ ∈ nbr ⌊b/R⌋:=by
 have h₁:a/R≤ b/R+1:=by
  rw [←sub_le_iff_le_add',←sub_div]
  exact (div_le_one hr).mpr (abs_le.mp h).2
 have h₂:b/R≤ a/R+1:=by
  rw [←sub_le_iff_le_add',←sub_div]
  exact (div_le_one hr).mpr (by linarith [(abs_le.mp h).1])
 have he:=Int.floor_mono h₁
 have he':=Int.floor_mono h₂
 rw [Int.floor_add_one] at he he'
 exact mem_Icc.mpr ⟨by omega,he⟩
lemma qjY (h : ‖x-y‖ ≤ R) (hr:0 < R) :
  locate R x∈around (locate R y):=by
 refine mem_product.mpr ⟨qjZ ?_ hr,qjZ ?_ hr⟩
 ·exact (Complex.abs_re_le_norm (x-y)).trans h
 ·exact (Complex.abs_im_le_norm (x-y)).trans h
lemma qiH {a b:ℝ} {i:ℤ} (h:i∈nbr ⌊a/R⌋) (h':i∈nbr ⌊b/R⌋)
  (hr:0 < R) : |a-b| ≤ 3*R:=by
 obtain ⟨ha,hA⟩:=mem_Icc.mp h
 obtain ⟨hb,hB⟩:=mem_Icc.mp h'
 have hl:(⌊a/R⌋:ℝ) ≤ ⌊b/R⌋+2:=by exact_mod_cast (by omega : ⌊a/R⌋ ≤ ⌊b/R⌋+2)
 have hu:(⌊b/R⌋:ℝ) ≤ ⌊a/R⌋+2:=by exact_mod_cast (by omega : ⌊b/R⌋ ≤ ⌊a/R⌋+2)
 have e₁:a/R - b/R≤3:=by linarith [Int.lt_floor_add_one (a/R),Int.floor_le (b/R)]
 have e₂:b/R - a/R≤3:=by linarith [Int.lt_floor_add_one (b/R),Int.floor_le (a/R)]
 rw [←sub_div,div_le_iff₀ hr] at e₁ e₂
 exact abs_le.mpr ⟨by linarith,e₁⟩
lemma qsX {f:ℂ→ℂ} {i:Key} (hr:0 < R)
  (hx:x∈patch P f R i) (hy:y∈patch P f R i) :
  ‖f x - f y‖ ≤ 6*R:=by
 obtain ⟨hx₁,hx₂⟩:=mem_product.mp (mem_filter.mp hx).2
 obtain ⟨hy₁,hy₂⟩:=mem_product.mp (mem_filter.mp hy).2
 exact (Complex.norm_le_abs_re_add_abs_im _).trans
  ((add_le_add (qiH hx₁ hy₁ hr) (qiH hx₂ hy₂ hr)).trans (by linarith))
lemma qsW {f:ℂ→ℂ} (hr:0 < R) (hs:s∈P ×ˢ P)
  (hn : ‖f s.1 - f s.2‖ ≤ R) :
  ∃ i∈keys P f R,s∈patch P f R i ×ˢ patch P f R i:=by
 obtain ⟨hx,hy⟩:=mem_product.mp hs
 exact ⟨locate R (f s.1),mem_image_of_mem _ hx,
  mem_product.mpr ⟨mem_filter.mpr ⟨hx,qjY (by simpa using hr.le) hr⟩,
    mem_filter.mpr ⟨hy,qjY hn hr⟩⟩⟩
lemma qsY (P:Finset ℂ) (f:ℂ→ℂ) (R:ℝ) :
  ∑ i∈keys P f R,((patch P f R i).card:ℝ)≤9*P.card:=by
 have he (z:ℤ):(nbr z).card=3:=by rw [nbr,Int.card_Icc]; omega
 have h (i:Key):((patch P f R i).card:ℝ) =
    ∑ x∈P,if i∈around (locate R (f x)) then (1:ℝ) else 0:=by
  rw [sum_boole]; rfl
 simp_rw [h]
 rw [sum_comm,mul_comm,←nsmul_eq_mul,←sum_const]
 apply sum_le_sum
 intro x _
 rw [sum_boole]
 have hlo:(keys P f R).filter (· ∈ around (locate R (f x)))⊆around (locate R (f x)):=
  fun _ hi=>(mem_filter.mp hi).2
 exact Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hlo) |>.trans (by rw [around,card_product,he,he]; norm_num)
def width (P:Finset ℂ) (F:qb) (H X:ℝ):=
 radius F H (L P.card)*exp (-X)
def Close (F:qb) (H X:ℝ) (P:Finset ℂ) (s:qf):=
 ∃ σ:F.K →+* ℂ, ‖embAt σ (vec s)‖ ≤ width P F H X
lemma qhj (P:Finset ℂ) (F:qb) (H X:ℝ):0 < width P F H X:=
 mul_pos (exp_pos _) (exp_pos _)
lemma qoA (rm:Room P F H) (hx:x∈P) (hy:y∈P)
  (σ:F.K →+* ℂ) :
  ‖embAt σ x - embAt σ y‖ ≤ 2*radius F H (L P.card):=by
 apply (norm_sub_le _ _).trans
 rw [two_mul]
 exact add_le_add (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)
lemma qkI (P:Finset ℂ) (F:qb) (H:ℝ) (a:ℝ) :
  a*radius F H (L P.card)≤ exp (H+stretch F (L P.card)+a):=by
 rw [radius,exp_add (H+stretch F _),mul_comm a]
 exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (exp_pos _).le
set_option maxHeartbeats 1800000 in
lemma qwl (rm:Room P F H) (hp:0 < P.card) (hl:X≤ L P.card)
  (σ:F.K →+* ℂ) (i:Key) :
  ((patch P (embAt σ) (width P F H X) i).card:ℝ) ≤
    P.card*exp (10*H^2 - X):=by
 let U:=patch P (embAt σ) (width P F H X) i
 let f:(F.K →+* ℂ)→ℝ:=
  fun τ=>H+stretch F (L P.card)+6 - (if τ=σ then X else 0)
 have hs:U⊆P:=filter_subset _ _
 have h:Fits F f U:=by
  intro x hx y hy τ
  unfold f
  split
  · rename_i he
    subst τ
    apply (qsX (qhj P F H X) hx hy).trans
    rw [width,←mul_assoc,sub_eq_add_neg,exp_add _ (-X)]
    exact mul_le_mul_of_nonneg_right (qkI P F H 6) (exp_pos _).le
  · rw [sub_zero]
    exact (qoA rm (hs hx) (hs hy) τ).trans
      ((qkI P F H 2).trans (exp_le_exp.mpr (by linarith)))
 have hsum : ∑ τ,f τ≤ L P.card+3*H^2-X:=by
  unfold f
  rw [sum_sub_distrib,sum_ite_eq_of_mem' _ σ (fun _=>X) (mem_univ _),
    sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
  change (F.degree:ℝ)*_ - _≤_
  nlinarith [rm.dim,rm.min,qag F (L P.card)]
 have hv:=qfW rm h hs hsum (by nlinarith)
 apply hv.trans
 calc
  _≤ exp (L P.card)*exp (10*H^2-X-1):=by
    rw [←exp_add,exp_le_exp]
    nlinarith [rm.min]
  _≤_:=by
    rw [qct hp,exp_sub]
    field_simp
    linarith [add_one_le_exp 1]
set_option maxHeartbeats 1800000 in
lemma qnu (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (hl:X≤ L P.card)
  (σ:F.K →+* ℂ) (hd:D⊆pass F S₀ P)
  (hn : ∀ s∈D, ‖embAt σ (vec s)‖ ≤ width P F H X) :
  (D.card:ℝ)≤ qs S₀*(1.05*exp (10*H^2-X)+exp (-Y/3))*P.card*(9*P.card):=by
 let U:=patch P (embAt σ) (width P F H X)
 let I:=keys P (embAt σ) (width P F H X)
 let C:=qs S₀*(1.05*exp (10*H^2-X)+exp (-Y/3))*P.card
 have hpos:0≤ C:=by unfold C; have:=jl S₀; positivity
 have hcov : ∀ s∈D, ∃ i∈I,s∈U i ×ˢ U i:=by
  intro s hs
  have ht:=(vI.mp (hd hs)).1
  apply qsW (qhj _ _ _ _) ht
  obtain ⟨ha,hb⟩:=mem_product.mp ht
  have he:=hn _ hs
  rw [vec,qit _ (rm.field hb) (rm.field ha),norm_sub_rev] at he
  exact he
 apply le_trans _ (mul_le_mul_of_nonneg_left (qsY P (embAt σ) (width P F H X)) hpos)
 rw [mul_sum]
 apply qbB (fun s i=>s∈U i ×ˢ U i) hcov
 intro i _ E he hs
 have hsub:E⊆pass F S₀ (U i):=fun s h =>
  vI.mpr ⟨hs s h,(vI.mp (hd (he h))).2⟩
 have h1:=(Room.plain (rm:=rm) hh hy hr (show U i⊆P from filter_subset _ _)).upper
 apply (Nat.cast_le.mpr (card_le_card hsub)).trans
 apply h1.trans
 have h2:((U i).card:ℝ)≤ P.card*exp (10*H^2-X):=
  qwl rm (rm.qdT hh) hl σ i
 unfold C
 linarith [mul_le_mul_of_nonneg_right h2
  (mul_nonneg (jl S₀).le (Nat.cast_nonneg (α:=ℝ) (U i).card))]
structure Scale (P:Finset ℂ) (H X Y Z:ℝ):Prop where
 ample:Ample P H
 high:High H Y
 enough:100*H^2≤ X
 span:X≤ Y
 log_cap:Y≤ limit (L P.card)
 zpos:0 < Z
 small:Z+Y≤ L P.card/32
 gain:71*H^2+15*((12+8*log (Y+1))*H)+X≤ Z/Y
 width:X≤ Z
set_option maxHeartbeats 1800000 in
lemma qnv (rm:Room P F H) (sc:Scale P H X Y Z)
  (hr:Range S₀ (L P.card) Y) (hd:D⊆pass F S₀ P)
  (hn : ∀ s∈D,Close F H X P s) :
  (D.card:ℝ)≤ qs S₀*P.card^2*exp (-X/4):=by
 have hl:X≤ L P.card:=by linarith [sc.span,sc.small,sc.zpos,sc.enough,sq_nonneg H]
 have hh:1000000≤ X:=by nlinarith [rm.min,sc.enough]
 let c:=qs S₀*(1.05*exp (10*H^2-X)+exp (-Y/3))*P.card*(9*P.card)
 have h₁:(D.card:ℝ)≤(F.degree:ℝ)*c:=by
  rw [qb.degree,←Embeddings.card F.K ℂ,←card_univ]
  apply qop (fun s σ => ‖embAt σ (vec s)‖ ≤ width P F H X)
  · intro s hs
    obtain ⟨σ,hσ⟩:=hn _ hs
    exact ⟨σ,mem_univ _,hσ⟩
  · intro σ _ A h h'
    exact qnu rm sc.ample sc.high hr hl σ (h.trans hd) h'
 have h₂:9*(F.degree:ℝ)*(1.05*exp (10*H^2-X)+exp (-Y/3))≤ exp (-X/4):=by
  have ht:1.05*exp (10*H^2-X)+exp (-Y/3)≤3*exp (-X/3):=by
    linarith [exp_le_exp.mpr (by linarith [sc.enough]:10*H^2-X ≤ -X/3),
      exp_le_exp.mpr (by linarith [sc.span] : -Y/3 ≤ -X/3),exp_pos (-X/3)]
  have hd:27*(F.degree:ℝ)≤ exp (X/12):=by
    nlinarith [rm.min,rm.dim,sc.enough,add_one_le_exp (X/12)]
  have he:exp (X/12)*exp (-X/3)=exp (-X/4):=by rw [←exp_add]; congr 1; ring
  linarith [mul_le_mul_of_nonneg_right hd (exp_pos (-X/3)).le,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) F.degree)]
 unfold c at h₁
 linarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg (jl S₀).le
  (sq_nonneg (P.card:ℝ)))]
structure Good (rm:Room P F H) (X Y Z:ℝ) (s:qf):Prop where
 mem:s∈P ×ˢ P
 spread : ¬Close F H X P s
 small:logN (low rm Y s).val≤ Z
def chosen (rm:Room P F H) (S₀:Finset (Place F.K)) (X Y Z:ℝ):=
 (pass F S₀ P).filter (Good rm X Y Z)
lemma Good.ne (h:Good rm X Y Z s):vec s≠0:=by
 intro he
 apply h.spread
 refine ⟨F.K.subtype,?_⟩
 rw [he,show embAt (F:=F) F.K.subtype 0=0 by simpa using qiq (F:=F) F.K.subtype 0]
 exact (norm_zero.trans_le (qhj _ _ _ _).le)
lemma Good.off (h:Good rm X Y Z s):s∈P.offDiag:=
 mem_offDiag.mpr ⟨(mem_product.mp h.mem).1,(mem_product.mp h.mem).2,fun e =>
  h.ne (sub_eq_zero.mpr e.symm)⟩
set_option maxHeartbeats 1800000 in
lemma cleanup (rm:Room P F H) (sc:Scale P H X Y Z) (hr:Range S₀ (L P.card) Y) :
  ((pass F S₀ P \ chosen rm S₀ X Y Z).card:ℝ) ≤
    qs S₀*P.card^2*exp (-X/5):=by
 let D:=pass F S₀ P
 let A:=D.filter (Close F H X P)
 let B:=D.filter fun s=>Z < logN (low rm Y s).val
 have hs:D \ chosen rm S₀ X Y Z⊆A ∪ B:=by
  intro s hs
  obtain ⟨h,h'⟩:=mem_sdiff.mp hs
  by_cases hc:Close F H X P s
  ·exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
  have hz:Z < logN (low rm Y s).val:=
    not_le.mp fun hh=>h' (mem_filter.mpr ⟨h,(⟨(vI.mp h).1,hc,hh⟩:Good rm X Y Z s)⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨h,hz⟩)
 have h₁:=qnv rm sc hr (show A⊆D from filter_subset _ _)
  (fun _ hs=>(mem_filter.mp hs).2)
 have hg:71*H^2+15*((12+8*log (Y+1))*deg F.K)+X≤ Z/Y:=by
  have ht:0≤ log (Y+1):=log_nonneg (by linarith [sc.high.lower rm.min])
  apply le_trans _ sc.gain
  have hd:deg F.K≤ H:=rm.dim
  gcongr
 have h₂:=qvg rm sc.ample sc.high hr sc.zpos sc.small hg
 have h₃:exp (-X/4)+exp (-X)≤ exp (-X/5):=by
  have hx:100≤ X:=by nlinarith [sc.enough,rm.min]
  have hb:2*exp (-X/4)≤ exp (-X/5):=by
    apply (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 1]:2≤ exp 1) (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith
  linarith [exp_le_exp.mpr (by linarith : -X ≤ -X/4)]
 apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
 rw [Nat.cast_add]
 exact (add_le_add h₁ h₂).trans (by
  rw [←mul_add]; exact mul_le_mul_of_nonneg_left h₃
    (mul_nonneg (jl S₀).le (sq_nonneg _)))
def swaps (F:qb) (Λ Y:ℝ):=
 (below F.K (limit Λ)).filter fun p=>Y < log (qd p)∧F.mirror.act p≠p
lemma qbj:p₀∈swaps F Λ Y ↔
  Y < log (qd p₀)∧log (qd p₀)≤ limit Λ∧F.mirror.act p₀≠p₀:=by
 rw [swaps,mem_filter,vT]
 tauto
lemma qaE (F:qb) (Λ Y:ℝ):Range (swaps F Λ Y) Λ Y:=
 fun _ hp=>⟨(qbj.mp hp).1,(qbj.mp hp).2.1⟩
lemma qvX (F:qb) (Λ Y:ℝ):qbu F (swaps F Λ Y):=by
 refine ⟨?_,fun _ hp=>(qbj.mp hp).2.2⟩
 intro p hp
 obtain ⟨h₁,h₂,h₃⟩:=qbj.mp hp
 rw [qbj,F.mirror.size,F.mirror.inv p]
 exact ⟨h₁,h₂,Ne.symm h₃⟩
lemma select (F:qb) (Λ Y:ℝ) : ∃ T,Half F (swaps F Λ Y) T:=
 (qhF (qvX F Λ Y) ∅).imp fun _ h=>h.1
lemma qbn (rm:Room P F H) (hs:s∈P ×ˢ P):vec s∈F.K:=
 F.K.sub_mem (rm.field (mem_product.mp hs).2) (rm.field (mem_product.mp hs).1)
lemma qaP (rm:Room P F H) (hc:c∈qc.all P):rotation c∈F.K:=by
 obtain ⟨hs,hs',_⟩:=qH.mp hc
 exact F.K.div_mem (qbn rm (qbO _ hs'))
  (qbn rm (qbO _ hs))
lemma vU (rm:Room P F H) (hc:c∈qc.all P) (p:Place F.K) :
  step F (rotation c) p=step F (vec c.2) p - step F (vec c.1) p:=by
 have ht:=(qH.mp hc).1
 rw [←quv hc,qaD (qaP rm hc)
  (qbn rm (qbO _ ht)) (qW (qc.unit hc)) (qbo ht),
  add_sub_cancel_right]
lemma qeL (rm:Room P F H) (h:qv F) (hc:c∈qc.all P) (p:Place F.K) :
  step F (vec c.1) p+step F (vec c.1) (F.mirror.act p) =
  step F (vec c.2) p+step F (vec c.2) (F.mirror.act p):=by
 have hr:=qbT h (qaP rm hc) (qc.unit hc) p
 rw [vU rm hc,vU rm hc] at hr
 omega
lemma qfx (hs:Good rm X Y Z s) (hs':Good rm X Y Z s')
  (he:lengthOf s=lengthOf s'):(s,s')∈qc.all P:=
 qH.mpr ⟨hs.off,hs'.off,he⟩
lemma qlR (rm:Room P F H) (hs:s∈P ×ˢ P) :
  qu F (vec s) (2*radius F H (L P.card)):=by
 rw [two_mul]
 exact (rm.cap _ (mem_product.mp hs).2).sub (rm.cap _ (mem_product.mp hs).1)
lemma qhi (rm:Room P F H) (hs:s∈P ×ˢ P) :
  Whole F (rm.vn s) (radius F (4*H) (L P.card)):=by
 obtain ⟨hx,hy⟩:=mem_product.mp hs
 have hl:(rm.common s:ℝ)≤ exp (3*H):=
  (rm.qbz hs).trans (exp_le_exp.mpr (by linarith [rm.min]))
 have h₁:=rm.cleared hx (dvd_mul_right _ _) hl
 have h₂:=rm.cleared hy (dvd_mul_left _ _) hl
 refine ⟨?_,((qlR rm hs).scale _).mono ?_⟩
 ·rw [Room.vn,dil,vec,mul_sub]
  exact h₂.1.sub h₁.1
 have ht:2≤ exp H:=by linarith [add_one_le_exp H,rm.min]
 rw [radius,radius]
 apply le_trans (b:=exp (2*H)*(exp H*exp (H+stretch F (L P.card))))
 ·exact mul_le_mul (rm.qbz hs) (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    (by positivity) (exp_pos _).le
 rw [←exp_add,←exp_add,exp_le_exp]; linarith
lemma qlT (rm:Room P F H) (hh:Ample P H) (hs:s∈P ×ˢ P) (hn:vec s≠0) :
  log (sizeI (carrierI F (rm.vn s)))≤2*L P.card:=by
 have hn':rm.vn s≠0:=
  mul_ne_zero (Nat.cast_ne_zero.mpr (rm.qbA hs).ne') hn
 apply (qeN (qhi rm hs) hn').trans
 rw [radius,log_exp]
 have hd:(F.degree:ℝ)≤ H:=rm.dim
 nlinarith [qag F (L P.card),(rm.span hh).covered,rm.min]
lemma qeh (rm:Room P F H) (hs:s∈P ×ˢ P) (hn:vec s≠0) (p:Place F.K) :
  (ord p (qi (rm.integer s)):ℤ) =
    step F (rm.common s) p+step F (vec s) p:=by
 have hm:(rm.common s:ℂ)≠0:=Nat.cast_ne_zero.mpr (rm.qbA hs).ne'
 rw [Room.integer,←qcR (jc (qhi rm hs)) (mul_ne_zero hm hn)]
 exact qaD (by simp) (qbn rm hs) hm hn _
lemma intact (rm:Room P F H) (hy:High H Y) (hs:s∈P ×ˢ P) (hn:vec s≠0)
  (hp:Y < log (qd p₀)) :
  step F (vec s) p₀ = ↑(ord p₀ (carrierI F (rm.vn s)).val):=by
 have hu:rm.common s < prime p₀:=by
  have ht:=(rm.qbz hs).trans ((exp_le_exp.mpr (by linarith [rm.min]:2*H≤3*H)))
  exact_mod_cast ht.trans_lt (rm.qfC hy hp)
 rw [qdn (jc (qhi rm hs))
  (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.qbA hs).ne') hn)]
 change _=(ord p₀ (qi (rm.integer s)):ℤ)
 rw [qeh rm hs hn,qjW (rm.qbA hs) hu,zero_add]
lemma qej (rm:Room P F H) (hy:High H Y) (hs:s∈P ×ˢ P) (hn:vec s≠0)
  (hp:Y < log (qd p₀)):0≤ step F (vec s) p₀:=by
 rw [intact rm hy hs hn hp]; omega
lemma qdy (rm:Room P F H) (hy:High H Y) (hs:s∈P ×ˢ P) (hn:vec s≠0)
  (hp:Y < log (qd p₀)) (ht:Pass F S₀ s) (hi:p₀∈S₀) :
  step F (vec s) p₀=0:=by
 have hl : ¬1≤ step F (vec s) p₀:=fun h=>ht _ hi (Or.inr h)
 have:=qej rm hy hs hn hp
 omega
def tall (P:Finset ℂ) (F:qb) (s:qf) (p:Place F.K):=
 if limit (L P.card) < log (qd p) then (step F (vec s) p).toNat else 0
def shade (P:Finset ℂ) (F:qb) (s:qf):=
 (lengthOf s,tall P F s)
lemma qwe (sc:Scale P H X Y Z) (h:Good rm X Y Z s) (p:Place F.K) :
  tall P F s p≤2000000:=by
 unfold tall
 split_ifs with hp
 ·rw [intact rm sc.high h.mem h.ne (sc.log_cap.trans_lt hp),Int.toNat_natCast]
  have hl:=(qfY (carrierI F (rm.vn s)) p).trans
    (qlT rm sc.ample h.mem h.ne)
  have hn:0 < L P.card:=L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
  change L P.card/1000000 < _ at hp
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_right _ (by linarith:0 < log (qd p))
  linarith
 exact Nat.zero_le _
def qgm (rm:Room P F H) (s:qf):=
 barred F (large (carrierI F (rm.vn s)) (limit (L P.card)))
lemma qrh (hh:Ample P H) (h:Good rm X Y Z s) :
  (qgm rm s).card≤4000000:=by
 have hn:0 < L P.card:=L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
 refine (qhs _).trans (Nat.mul_le_mul_left 2 (qnc (m:=2000000) ?_ ?_))
 ·unfold limit; positivity
 unfold limit; push_cast; linarith [qlT rm hh h.mem h.ne]
lemma qjn (hy:High H Y) (h:Good rm X Y Z s)
  (hp:Y < log (qd p₀)) (hh:limit (L P.card) < log (qd p₀))
  (hi:1≤ step F (vec s) p₀) :
  p₀∈large (carrierI F (rm.vn s)) (limit (L P.card)):=by
 rw [intact rm hy h.mem h.ne hp] at hi
 refine qaY.mpr ⟨hh,?_⟩
 simpa only [pow_one] using
  (qac p₀ (nonZeroDivisors.ne_zero (carrierI F (rm.vn s)).property) (m:=1)).mp
    (by exact_mod_cast hi)
lemma qwf (sc:Scale P H X Y Z) (hr:qv F)
  (h:Good rm X Y Z s) (h':Good rm X Y Z s') (he:lengthOf s=lengthOf s')
  (hn:p₀ ∉ qgm rm s'):tall P F s p₀=0:=by
 unfold tall
 split_ifs with hp
 ·have hv:=sc.log_cap.trans_lt hp
  have hp':limit (L P.card) < log (qd (F.mirror.act p₀)):=by
    rwa [F.mirror.size]
  have hv':=sc.log_cap.trans_lt hp'
  have ht:=qeL rm hr (qfx h h' he) p₀
  change step F (vec s) p₀+step F (vec s) (F.mirror.act p₀) =
    step F (vec s') p₀+step F (vec s') (F.mirror.act p₀) at ht
  have hm:=qej rm sc.high h.mem h.ne hv'
  by_contra hx
  apply hn
  apply mem_union.mpr
  by_cases hl:1≤ step F (vec s') p₀
  ·exact Or.inl (qjn sc.high h' hv hp hl)
  exact Or.inr (mem_image.mpr ⟨_,qjn sc.high h' hv' hp' (by omega),F.mirror.inv _⟩)
 rfl
def qee:ℝ:=(2000000+1:ℝ)^4000000
lemma qlc:0 < qee:=by unfold qee; positivity
lemma quN (sc:Scale P H X Y Z) (hr:qv F)
  (hd : ∀ s∈D,Good rm X Y Z s) :
  ((D.image (shade P F)).card:ℝ)≤ distinctDistances P*qee:=by
 refine qcx _ (f:=lengthOf) ?_ qlc.le ?_
 ·exact Nat.cast_le.mpr (card_le_card (image_mono lengthOf (show D⊆P.offDiag from fun s hs=>(hd s hs).off)))
 intro B hb he
 obtain rfl|⟨s,hs⟩:=B.eq_empty_or_nonempty
 ·simpa using qlc.le
 have hi:(B.image (shade P F)).card≤(B.image (tall P F)).card:=
  jd.qfE fun _ hx _ hy ht=>Prod.ext (he _ hx _ hy) ht
 refine (Nat.cast_le.mpr hi).trans ?_
 apply qoo (qgm rm s) 2000000 4000000 (qrh sc.ample (hd _ (hb hs)))
 ·exact fun _ h=>qwe sc (hd _ (hb h))
 exact fun _ h _ hn=>qwf sc hr (hd _ (hb h)) (hd _ (hb hs)) (he _ h _ hs) hn
lemma vd:s∈chosen rm S₀ X Y Z ↔ Good rm X Y Z s∧Pass F S₀ s:=by
 rw [chosen,pass,kept,mem_filter,mem_filter]
 exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.mem,h.2⟩,h.1⟩⟩
lemma qlb (hd : ∀ s∈D,Good rm X Y Z s) :
  qU D (shade P F)⊆qc.all P:=by
 intro c hc
 obtain ⟨h₁,h₂,h₃⟩:=qH.mp hc
 exact qfx (hd _ h₁) (hd _ h₂) (congrArg Prod.fst h₃)
set_option maxHeartbeats 1800000 in
lemma qfB (sc:Scale P H X Y Z) (hr:qv F)
  (ht:Half F (swaps F (L P.card) Y) S₀)
  (h:s∈chosen rm S₀ X Y Z) (h':s'∈chosen rm S₀ X Y Z)
  (he:shade P F s=shade P F s') (hp:Y < log (qd p₀)) :
  step F (vec s) p₀=step F (vec s') p₀:=by
 obtain ⟨h,hs⟩:=vd.mp h
 obtain ⟨h',hs'⟩:=vd.mp h'
 by_cases hb:limit (L P.card) < log (qd p₀)
 ·have hl:tall P F s p₀=tall P F s' p₀:=congrFun (congrArg Prod.snd he) _
  rw [tall,if_pos hb,tall,if_pos hb] at hl
  have ha:=qej rm sc.high h.mem h.ne hp
  have ha':=qej rm sc.high h'.mem h'.ne hp
  omega
 have hg:=qeL rm hr (qfx h h' (congrArg Prod.fst he)) p₀
 change step F (vec s) p₀+step F (vec s) (F.mirror.act p₀) =
  step F (vec s') p₀+step F (vec s') (F.mirror.act p₀) at hg
 by_cases hf:F.mirror.act p₀=p₀
 ·rw [hf] at hg
  omega
 by_cases hm:p₀∈S₀
 ·rw [qdy rm sc.high h.mem h.ne hp hs hm,qdy rm sc.high h'.mem h'.ne hp hs' hm]
 have hi:=ht.other (qbj.mpr ⟨hp,le_of_not_gt hb,hf⟩) hm
 have hv:Y < log (qd (F.mirror.act p₀)):=by rwa [F.mirror.size]
 rw [qdy rm sc.high h.mem h.ne hv hs hi,qdy rm sc.high h'.mem h'.ne hv hs' hi] at hg
 exact add_right_cancel hg
def label (rm:Room P F H) (Y:ℝ) (s:qf):=
 ((low rm Y s).val,rm.common s)
lemma qjJ (h:Good rm X Y Z s) (h':Good rm X Y Z s')
  (he:label rm Y s=label rm Y s') (hp:log (qd p₀)≤ Y) :
  step F (vec s) p₀=step F (vec s') p₀:=by
 obtain ⟨ha,hb⟩:=Prod.mk.inj he
 have hl:=congrArg (fun I=>(ord p₀ I:ℤ)) ha
 simp only [low,qdR,if_pos hp,qeh rm h.mem h.ne,qeh rm h'.mem h'.ne,hb] at hl
 exact add_left_cancel hl
lemma qqM (hz:0≤ Z) (hd : ∀ s∈D,Good rm X Y Z s) :
  ((D.image (label rm Y)).card:ℝ)≤ exp (Z+bonus F.K Z)*exp (2*H):=by
 let f (s:qf):=(low rm Y s).val
 have hf:((D.image f).card:ℝ)≤ exp (Z+bonus F.K Z):=by
  apply qdB hz
  intro I hi
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
  exact ⟨nonZeroDivisors.ne_zero (low rm Y x).property,(hd _ hx).small⟩
 have hs:D.image (label rm Y)⊆D.image f ×ˢ Icc 1 ⌊exp (2*H)⌋₊:=by
  intro u hu
  obtain ⟨s,hs,rfl⟩:=mem_image.mp hu
  exact mem_product.mpr ⟨mem_image_of_mem f hs,mem_Icc.mpr ⟨rm.qbA (hd _ hs).mem,
    Nat.le_floor (rm.qbz (hd _ hs).mem)⟩⟩
 refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
 rw [card_product,Nat.cast_mul]
 exact mul_le_mul hf (by simpa using Nat.floor_le (exp_pos (2*H)).le) (by positivity) (exp_pos _).le
set_option maxHeartbeats 1800000 in
lemma qiG (ha:0≤ a) (h : ∀ u∈U, ∀ σ, |logs F u σ - b| ≤ a) :
  ((U.image (flags F)).card:ℝ)≤(2*(a+3)+1)^F.degree:=by
 let m:=⌈a+2⌉₊
 let f (u:ℂ) (σ:F.K →+* ℂ):=flags F u σ - ⌊b⌋
 have hs:U.image f⊆sides (fun _=>m):=by
  intro v hv
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hv
  apply Fintype.mem_piFinset.mpr
  intro σ
  apply mem_Icc.mpr
  have hb:a+2≤(m:ℝ):=Nat.le_ceil _
  have he:=abs_le.mp (h _ hu σ)
  have hh:=Int.lt_floor_add_one (logs F u σ)
  have hl:=Int.floor_le (logs F u σ)
  have h₁:=Int.floor_le b
  have h₂:=Int.lt_floor_add_one b
  unfold f flags
  exact_mod_cast (show -(m:ℝ)≤(⌊logs F u σ⌋:ℝ) - ⌊b⌋ ∧
    (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ≤ m from ⟨by linarith,by linarith⟩)
 have hc:(U.image (flags F)).card≤(U.image f).card:=by
  apply jd.qfE
  intro x _ y _ he
  funext σ
  exact sub_left_inj.mp (congrFun he σ)
 apply (Nat.cast_le.mpr (hc.trans (card_le_card hs))).trans
 rw [jZ,prod_const,card_univ,NumberField.Embeddings.card]
 push_cast
 have ht:(m:ℝ)≤ a+3:=by
  unfold m
  linarith [Nat.ceil_lt_add_one (show 0≤ a+2 by positivity)]
 unfold qb.degree at *
 gcongr
lemma qjG (h:Good rm X Y Z s) (σ:F.K →+* ℂ) :
  log (radius F H (L P.card)) - X≤ logs F (vec s) σ ∧
  logs F (vec s) σ≤ log (radius F H (L P.card))+2:=by
 have hl:width P F H X < ‖σ (pick F (vec s))‖:=
  lt_of_not_ge (fun he=>h.spread ⟨σ,he⟩)
 have hu:=picked (qlR rm h.mem) σ
 have hr:0 < radius F H (L P.card):=exp_pos _
 have hp:0 < width P F H X:=mul_pos hr (exp_pos _)
 have ht:=log_le_log hp hl.le
 have hq:=log_le_log (hp.trans hl) hu
 rw [width,log_mul hr.ne' (exp_pos _).ne',log_exp] at ht
 rw [log_mul (by norm_num) hr.ne'] at hq
 unfold logs
 constructor <;> linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
lemma qjF (h:Good rm X Y Z c.1) (h':Good rm X Y Z c.2) (σ:F.K →+* ℂ) :
  |logs F (rotation c) σ| ≤ X+2:=by
 have hp (s:qf) (hs:Good rm X Y Z s) : ‖σ (pick F (vec s))‖ ≠ 0:=
  (norm_pos_iff.mpr ((map_ne_zero σ).mpr (jM (qbn rm hs.mem) hs.ne))).ne'
 change |log ‖σ (pick F (vec c.2/vec c.1))‖| ≤ X+2
 rw [qta (qbn rm h'.mem) (qbn rm h.mem),map_div₀,
  norm_div,log_div (hp _ h') (hp _ h)]
 change |logs F (vec c.2) σ - logs F (vec c.1) σ| ≤ X+2
 rw [abs_le]
 constructor <;> linarith [qjG h σ,qjG h' σ]
def tickets (rm:Room P F H) (Y:ℝ) (c:qn):=
 (label rm Y c.1,label rm Y c.2)
def matched (rm:Room P F H) (S₀:Finset (Place F.K)) (X Y Z:ℝ):=
 qU (chosen rm S₀ X Y Z) (shade P F)
lemma qcF:matched rm S₀ X Y Z⊆qc.all P:=
 qlb (fun _ h=>(vd.mp h).1)
lemma qwm (hz:0≤ Z) :
  (((matched rm S₀ X Y Z).image (tickets rm Y)).card:ℝ) ≤
    (exp (Z+bonus F.K Z)*exp (2*H))^2:=by
 let B:=(chosen rm S₀ X Y Z).image (label rm Y)
 have hb:(B.card:ℝ)≤ exp (Z+bonus F.K Z)*exp (2*H):=
  qqM hz fun _ hs=>(vd.mp hs).1
 have hs:(matched rm S₀ X Y Z).image (tickets rm Y)⊆B ×ˢ B:=by
  intro z hz
  obtain ⟨c,hc,rfl⟩:=mem_image.mp hz
  obtain ⟨h₁,h₂,_⟩:=qH.mp hc
  exact mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩
 refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
 rw [card_product,Nat.cast_mul,←sq]
 gcongr
lemma quD (sc:Scale P H X Y Z) (hr:qv F)
  (ht:Half F (swaps F (L P.card) Y) S₀)
  (hc:c∈matched rm S₀ X Y Z) (hd:c'∈matched rm S₀ X Y Z)
  (he:tickets rm Y c=tickets rm Y c') :
  rates F (rotation c)=rates F (rotation c'):=by
 have hl:=qcF hc
 have hl':=qcF hd
 obtain ⟨h₁,h₂,he₁⟩:=qH.mp hc
 obtain ⟨h₃,h₄,he₂⟩:=qH.mp hd
 obtain ⟨ha,hb⟩:=Prod.mk.inj he
 funext p
 apply (qcV (qaP rm hl) (qaP rm hl')
  (qW (qc.unit hl)) (qW (qc.unit hl'))).mp
 rw [vU rm hl,vU rm hl']
 rcases le_or_gt (log (qd p)) Y with hp|hp
 ·rw [qjJ (vd.mp h₁).1 (vd.mp h₃).1 ha hp,
    qjJ (vd.mp h₂).1 (vd.mp h₄).1 hb hp]
 rw [qfB sc hr ht h₁ h₂ he₁ hp,qfB sc hr ht h₃ h₄ he₂ hp,
  sub_self,sub_self]
def qgq (F:qb) (H X Z:ℝ):=
 (exp (Z+bonus F.K Z)*exp (2*H))^2 *
  ((2*(X+2+3)+1)^F.degree*(2*exp 1+1)^F.degree)
set_option maxHeartbeats 1800000 in
lemma qtN (sc:Scale P H X Y Z) (hr:qv F)
  (ht:Half F (swaps F (L P.card) Y) S₀) :
  (((matched rm S₀ X Y Z).image rotation).card:ℝ)≤ qgq F H X Z:=by
 have hx:0≤ X+2:=by nlinarith [sc.enough]
 refine qcx rotation (qwm sc.zpos.le) (by positivity) ?_
 intro B hb he
 have hf : ∀ u∈B.image rotation, ∀ σ, |logs F u σ - 0| ≤ X+2:=by
  intro u hu σ
  obtain ⟨c,hc,rfl⟩:=mem_image.mp hu
  obtain ⟨h₁,h₂,_⟩:=qH.mp (hb hc)
  rw [sub_zero]
  exact qjF (vd.mp h₁).1 (vd.mp h₂).1 σ
 refine jL (fun x h=>mem_image_of_mem (flags F) h)
  (qiG hx hf) (by positivity) ?_
 intro A ha he'
 refine qcL ?_ ?_ he'
 ·intro x h
  obtain ⟨c,hc,rfl⟩:=mem_image.mp (ha h)
  exact ⟨qaP rm (qcF (hb hc)),qW (qc.unit (qcF (hb hc)))⟩
 intro x h y h'
 obtain ⟨c,hc,rfl⟩:=mem_image.mp (ha h)
 obtain ⟨d,hd,rfl⟩:=mem_image.mp (ha h')
 exact quD sc hr ht (hb hc) (hb hd) (he _ hc _ hd)
lemma qbF (hr:Range S₀ Λ Y) (ht:Half F S₀ T₀):Range T₀ Λ Y:=
 hr.mono (by rw [ht.full]; exact subset_union_left)
end qF
namespace qF
open qB
variable {θ:ℝ}
structure jU (P:Finset ℂ) (F:qb) (θ:ℝ) where
 room:Room P F (exp (3*θ))
 many:2≤ P.card
 space:exp (1000000000000*θ)≤ L P.card
 few:ratio P≤1
 deg:(F.degree:ℝ)≤θ^3
 nonreal:qv F
set_option maxHeartbeats 1800000 in
lemma vN :
  ∀ᶠ t:ℝ in atTop, ∀ P:Finset ℂ,exp (1000000000000*t)≤ L P.card →
    Scale P (exp (3*t)) (exp (10*t)) (exp (100*t)) (exp (111*t)):=by
 have h₁ : ∀ᶠ t:ℝ in atTop,10000000*exp (3*t)^4≤ exp (1000000000000*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₂ : ∀ᶠ t:ℝ in atTop,100*exp (3*t)^4≤ exp (100*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₃ : ∀ᶠ t:ℝ in atTop,100*exp (3*t)^2≤ exp (10*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₄ : ∀ᶠ t:ℝ in atTop,1000000*exp (100*t)+32*(exp (111*t)+exp (100*t)) ≤
    exp (1000000000000*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₅ : ∀ᶠ t:ℝ in atTop,
    71*exp (3*t)^2+15*((12+8*(100*t+1))*exp (3*t))+exp (10*t)≤ exp (11*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h₁,h₂,h₃,h₄,h₅,eventually_ge_atTop 0] with t h₁ h₂ h₃ h₄ h₅ ht P hl
 have h₆:=exp_pos (111*t)
 have h₇:=exp_pos (100*t)
 refine ⟨h₁.trans hl,h₂,h₃,exp_le_exp.mpr (by linarith),
  by unfold limit; linarith,h₆,by linarith,?_,exp_le_exp.mpr (by linarith)⟩
 rw [←exp_sub,show 111*t-100*t=11*t by ring]
 refine le_trans ?_ h₅
 have h₈:=qjE (show 0≤100*t by positivity)
 gcongr
set_option maxHeartbeats 1800000 in
lemma qtM :
  ∀ᶠ t:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ t^3 →
    exp (18-exp (115*t)/2)*qgq F (exp (3*t)) (exp (10*t)) (exp (111*t))≤1:=by
 have hg : ∀ᶠ t:ℝ in atTop,
    36+4*(exp (111*t)+(24+16*(111*t+1))*t^3+2*exp (3*t)) +
      2*(t^3*(103+10*t)+t^3*102)≤ exp (115*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hg,eventually_ge_atTop 10] with t hg ht F hd
 unfold qgq
 rw [←exp_zero]
 ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
 rw [exp_zero,max_eq_left (by linarith:100≤10*t),max_eq_left (by linarith:100≤10*t+1),
  max_eq_left (by linarith:0≤100+(10*t+1+1)),max_eq_left (by norm_num:(0:ℝ)≤100+1)]
 have hb:bonus F.K (exp (111*t))≤(24+16*(111*t+1))*t^3:=by
  change (24+16*log (exp (111*t)+1))*(F.degree:ℝ)≤_
  exact mul_le_mul (by linarith [qjE (show 0≤111*t by linarith)]) hd
    (by positivity) (by linarith)
 linarith only [hg,hb,mul_le_mul_of_nonneg_right hd (by linarith:0≤103+10*t),hd]
end qF
namespace qF
open qB
variable {s':qf} {c':qn}
variable {θ:ℝ}
variable {ctx:jU P F θ}
def Main (P:Finset ℂ) (F:qb) (θ:ℝ):=
 swaps F (L P.card) (exp (100*θ))
lemma jU.Lpos (ctx:jU P F θ):0 < L P.card:=
 (exp_pos _).trans_le ctx.space
lemma jU.npos (ctx:jU P F θ):0 < (P.card:ℝ):=
 by exact_mod_cast lt_of_lt_of_le (by decide:0 < 2) ctx.many
def tests (P:Finset ℂ) (F:qb) (θ:ℝ):=
 swaps F (L P.card) (exp (1000*θ))
namespace qhl
structure Angle (F:qb) (u:ℂ):Prop where
 field:u∈F.K
 unit : ‖u‖ = 1
 nonreal:qv F
lemma Angle.ne (hu:Angle F u):u≠0:=qW hu.unit
end qhl
namespace qM
variable {w₁ r₁:ℝ}
set_option maxHeartbeats 1800000 in
lemma qwL (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (hd:E⊆pass F S₀ P) (ho:E⊆P.offDiag)
  (hw:2*qs S₀≤ w₁) (hr₁:0 < r₁) (he:r₁≤ exp (Y/3)) :
  Small.jz P E w₁ r₁:=by
 have hp:=jl S₀
 have hw':0≤ w₁:=by linarith
 have hi:exp (-Y/3)*P.card≤(P.card:ℝ)/r₁:=by
  rw [neg_div,exp_neg,mul_comm,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) hr₁ he
 have rect (U V:Finset ℂ) (hu:U⊆P) (hv:V⊆P) :
    ((kept F S₀ (U ×ˢ V)).card:ℝ) ≤
      w₁*(U.card*V.card+P.card*(P.card/r₁)):=by
  refine (rm.qgr hh hy hr hu hv).upper.trans ?_
  have hs : √(U.card:ℝ)*√(V.card:ℝ)≤ P.card:=by
    apply le_trans _ (Real.mul_self_sqrt (Nat.cast_nonneg P.card)).le
    gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
  have hh':=mul_le_mul hi hs (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hh' hp.le,
    show 0≤ qs S₀*U.card*V.card by positivity,
    show 0≤ qs S₀*P.card*(P.card/r₁) by positivity]
 refine ⟨hw',hr₁,ho,?_,?_⟩
 ·intro U hu D hD hu'
  have hs:D⊆pass F S₀ U:=fun _ hc =>
    vI.mpr ⟨hu' hc,(vI.mp (hd (hD hc))).2⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply (rm.plain hh hy hr hu).upper.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) (by positivity))
  have hb:=mul_le_mul_of_nonneg_right hi (mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) U.card))
  linarith [show 0≤ qs S₀*U.card^2 by positivity,
    show 0≤ qs S₀*U.card*(P.card/r₁) by positivity]
 ·intro U hu D hD hu'
  have hs:D⊆kept F S₀ (U ×ˢ P) ∪ kept F S₀ (P ×ˢ U):=by
    intro s hs
    obtain ⟨ht,hp⟩:=vI.mp (hd (hD hs))
    rcases hu' _ hs with h | h
    ·exact mem_union_left _ (qcG.mpr ⟨mem_product.mpr ⟨h,(mem_product.mp ht).2⟩,hp⟩)
    ·exact mem_union_right _ (qcG.mpr ⟨mem_product.mpr ⟨(mem_product.mp ht).1,h⟩,hp⟩)
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  linarith [rect U P hu (Subset.refl _),rect P U (Subset.refl _) hu]
lemma qju (rm:Room P F H) (hh:Ample P H) (hy:High H Y)
  (hr:Range S₀ (L P.card) Y) (hd:E⊆pass F S₀ P) (ho:E⊆P.offDiag)
  (hz:1≤ Z) (hr₁:0 < r₁) (he:r₁≤ exp (Z*Y/3)) :
  Small.jz P E (2*exp 13*Z*qs S₀) r₁:=by
 have hy':0 < Y:=by linarith [hy.lower rm.min]
 have hl:=le_mul_of_one_le_left hy'.le hz
 refine qwL rm hh (hy.mono hl) (qmd hr _)
  (hd.trans (qqK (filter_subset _ _) (Subset.refl _))) ho ?_ hr₁ he
 have hb:=qtG (rm.interval hy hr) hl
 rw [mul_div_cancel_right₀ _ hy'.ne'] at hb
 linarith
set_option maxHeartbeats 1800000 in
lemma qga (hs:Good rm X Y Z s) (hp:log (qd p₀)≤ Y) :
  -(4*H^2)≤(step F (vec s) p₀:ℝ)∧(step F (vec s) p₀:ℝ)≤2*Z:=by
 have hi:=(qfY (low rm Y s) p₀).trans hs.small
 rw [low,qdR,if_pos hp] at hi
 have hu:(ord p₀ (qi (rm.integer s)):ℝ)≤2*Z:=by
  linarith [mul_le_mul_of_nonneg_left (qax p₀)
    (Nat.cast_nonneg (α:=ℝ) (ord p₀ (qi (rm.integer s))))]
 have he:=congrArg (fun z:ℤ=>(z:ℝ)) (qeh rm hs.mem hs.ne p₀)
 push_cast at he
 have hw:=(qaI F (rm.common s)).mono (rm.qbz hs.mem)
 have hn:(rm.common s:ℂ)≠0:=Nat.cast_ne_zero.mpr (rm.qbA hs.mem).ne'
 have h₀:(0:ℝ)≤ step F (rm.common s) p₀:=by
  exact_mod_cast qlq (jc hw) hn p₀
 have hl:=qvB hw hn p₀
 rw [log_exp] at hl
 have hd:=mul_le_mul_of_nonneg_right rm.dim rm.lower.le
 constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ord p₀ (qi (rm.integer s)))]
abbrev clean (ctx:jU P F θ) (S₀:Finset (Place F.K)):=
 chosen ctx.room S₀ (exp (10*θ)) (exp (100*θ)) (exp (111*θ))
lemma qhI (ctx:jU P F θ) (S₀:Finset (Place F.K)) :
  clean ctx S₀⊆P.offDiag:=fun _ h=>(vd.mp h).1.off
lemma qeS (ctx:jU P F θ) (S₀:Finset (Place F.K)) :
  clean ctx S₀⊆pass F S₀ P:=filter_subset _ _
end qM
namespace qM
variable {w₁ r₁:ℝ}
open qa.jd
set_option maxHeartbeats 1800000 in
lemma quC {α:Type} [DecidableEq α] (f:ℂ→α)
  (hu:Small.jz P E w₁ r₁) (hb:B⊆P)
  (he:D⊆E) (hd:D⊆B ×ˢ B) (hh : ∀ s∈D,f s.1=f s.2)
  (hc : ∀ A⊆B,(∀ x∈A, ∀ y∈A,f x=f y)→(A.card:ℝ)≤ K)
  (hk:P.card/r₁≤ K) :
  (D.card:ℝ)≤2*w₁*P.card*K:=by
 have hw:=hu.weight
 have hr:=hu.positive
 have hk':0≤ K:=le_trans (by positivity) hk
 have hd':Set.MapsTo (fun s:qf=>f s.1) D (B.image f):=
  fun s hs=>mem_image_of_mem _ (mem_product.mp (hd hs)).1
 have hb':Set.MapsTo f B (B.image f):=fun x hx=>mem_image_of_mem _ hx
 have hi (i:α) :
    (((D.filter fun s=>f s.1=i).card:ℝ)) ≤
      2*w₁*((B.filter fun x=>f x=i).card:ℝ)*K:=by
  let A:=B.filter fun x=>f x=i
  have hA:=filter_subset (fun x=>f x=i) B
  have ha:(A.card:ℝ)≤ K:=hc _ hA (fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine (hu.square A (hA.trans hb) _ ((filter_subset _ _).trans he) ?_).trans ?_
  · intro s hs
    obtain ⟨h,hi'⟩:=mem_filter.mp hs
    obtain ⟨h₁,h₂⟩:=mem_product.mp (hd h)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,hi'⟩,mem_filter.mpr ⟨h₂,(hh _ h).symm.trans hi'⟩⟩
  ·linarith [mul_le_mul_of_nonneg_left (add_le_add ha hk)
      (show 0≤ w₁*A.card by positivity)]
 have hs:=sum_le_sum (s:=B.image f) (fun i _=>hi i)
 rw [←Nat.cast_sum,←card_eq_sum_card_fiberwise hd',←sum_mul,←mul_sum,
  ←Nat.cast_sum,←card_eq_sum_card_fiberwise hb'] at hs
 exact hs.trans (by gcongr)
abbrev highCost (t:ℝ):=big 110 t
abbrev fee (t:ℝ):=2*exp 13*exp (20*t)
lemma qtH :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (ctx:jU P F t)
    {S₀:Finset (Place F.K)}, Half F (Main P F t) S₀ →
    Small.jz P (clean ctx S₀) (fee t*qs S₀) (highCost t):=by
 have he : ∀ᶠ t:ℝ in atTop,3*exp (110*t)≤ exp (120*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [vN,he,eventually_ge_atTop (0:ℝ)] with t sc ht hp P F ctx S₀ hh
 have h:=sc P ctx.space
 refine qju ctx.room h.ample h.high (qbF (qaE _ _ _) hh)
  (qeS ..) (qhI ..) (one_le_exp_iff.mpr
    (by positivity:0≤20*t)) (jm ..) ?_
 rw [highCost,big,exp_le_exp,←exp_add,show 20*t+100*t=120*t by ring]
 linarith
end qM
namespace Rebox
open qQ
variable {V₀:Finset (𝓞 L₀)} {f:qQ.Id L₀→ℝ}
def idx (V₀:Finset (𝓞 L₀)):=(qQ.jg V₀).toAddSubgroup.index
lemma qqs (hg:Module.finrank ℤ (qQ.jg V₀)=Module.finrank ℤ (𝓞 L₀)) :
  0 < idx V₀:=by
 obtain ⟨v,hv,hb,-⟩:=qjP (vD L₀) hg
 have hi:Submodule.span ℤ (Set.range v)≤ qQ.jg V₀:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (hv i)
 have h:=AddSubgroup.index_dvd_of_le
  (show (Submodule.span ℤ (Set.range v)).toAddSubgroup≤(qQ.jg V₀).toAddSubgroup from hi)
 rw [qjc hb] at h
 exact Nat.pos_of_dvd_of_pos h (Int.natAbs_pos.mpr hb)
set_option maxHeartbeats 1800000 in
lemma qqu (hg:Module.finrank ℤ (qQ.jg V₀)=Module.finrank ℤ (𝓞 L₀))
  (hs : ∀ x∈V₀, ∀ σ, ‖emb σ x‖ ≤ exp (f σ)) (hx : ∑ σ,f σ≤ Y) :
  (V₀.card:ℝ)*idx V₀≤ exp (Y+deg L₀^2+2*deg L₀):=by
 obtain ⟨v,hv,hc⟩:=qkm (vD L₀) hg (A₀:=qQ.jg V₀)
  (fun _ hx=>Submodule.subset_span hx)
 rw [Embeddings.card] at hc
 have hp:(V₀.card:ℝ)*idx V₀ ≤
    3^Module.finrank ℚ L₀*((vD L₀).det v).natAbs:=by
  unfold idx; exact_mod_cast hc
 have hb:=vp (v:=v) (f:=f) (fun i σ=>hs _ (hv i) σ)
 have h3:(3:ℝ)^Module.finrank ℚ L₀≤ exp (2*deg L₀):=by
  refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ)≤ exp 2 by
    linarith [add_one_le_exp 2]) _).trans_eq ?_
  rw [←exp_nat_mul,mul_comm]; rfl
 have hv':(((vD L₀).det v).natAbs:ℝ) ≤ ‖(cols v).det‖:=by
  rw [qcn]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp
    (div_nonneg (qC.vC L₀) (by norm_num)))
 exact hp.trans ((mul_le_mul h3 (hv'.trans hb) (by positivity) (exp_pos _).le).trans
  (by rw [←exp_add,exp_le_exp]; linarith))
set_option maxHeartbeats 1800000 in
lemma qsv (hs : ∀ x∈V₀, ∀ σ, ‖emb σ x‖ ≤ exp (f σ))
  (hx : ∑ σ,f σ≤ Y) (hy:0≤ Y)
  (hl:exp (Y+2*deg L₀ - Y/deg L₀) < V₀.card) :
  Module.finrank ℤ (qQ.jg V₀)=Module.finrank ℤ (𝓞 L₀):=by
 rcases (qQ.jg V₀).finrank_le.eq_or_lt with hh|hh
 ·exact hh
 have hd:=jC L₀
 have hd':1≤ Module.finrank ℚ L₀:=Module.finrank_pos
 have he:=one_le_exp (div_nonneg hy hd.le)
 let m:=⌈3*exp (Y/deg L₀)⌉₊
 have hm:3*exp (Y/deg L₀)≤ m:=Nat.le_ceil _
 have hm':1≤ m:=by exact_mod_cast (show (1:ℝ)≤ m by linarith)
 have hk:(m:ℝ)≤ exp (2+Y/deg L₀):=by
  have hu:(4:ℝ)≤ exp 2:=by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
  rw [exp_add]
  exact (Nat.ceil_lt_add_one (by positivity:0≤3*exp (Y/deg L₀))).le.trans
    (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (Y/deg L₀)).le])
 have hI:qbs ⊤ V₀ f:=fun _ h=>⟨Submodule.mem_top,hs _ h⟩
 have hx' : ∑ σ,f σ≤ logN (⊤ : Ideal (𝓞 L₀))+Y:=by simpa [logN] using hx
 have hb:=qkn hm' hh (A₀:=(⊤ : Ideal (𝓞 L₀)).restrictScalars ℤ)
  (fun _ _=>Submodule.mem_top) (qla (show (⊤ : Ideal (𝓞 L₀))≠0 from top_ne_bot) hI hx' hm)
 rw [RingOfIntegers.rank] at hb
 exfalso
 refine hl.not_ge ((Nat.cast_le.mpr hb).trans ?_)
 rw [Nat.cast_pow]
 refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
 rw [←exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
 change (deg L₀-1)*(2+Y/deg L₀)≤_
 linarith only [mul_div_cancel₀ Y hd.ne']
end Rebox
namespace Rebox
set_option maxHeartbeats 1800000 in
lemma qqr {V₀:Finset (𝓞 F.K)} (hn:0 < n) (hh:2≤ H)
  (hd:(F.degree:ℝ)≤ H) (hl:20*H^3≤ L n)
  (hs : ∀ x∈V₀, ∀ σ, ‖emb σ x‖ ≤ radius F H (L n))
  (hc:(n:ℝ)≤ exp H*V₀.card) :
  0 < idx V₀∧(idx V₀:ℝ)≤ exp (6*H^2):=by
 have hh':0 < H:=by linarith
 have hd':deg F.K≤ H:=hd
 have hp:=jC F.K
 let Y:=L n+H^2
 let f:qQ.Id F.K→ℝ:=fun _=>H+Wide.stretch F (L n)
 have hs' : ∀ x∈V₀, ∀ σ, ‖emb σ x‖ ≤ exp (f σ):=hs
 have hx : ∑ σ,f σ≤ Y:=by
  unfold f
  rw [sum_const,nsmul_eq_mul,card_univ,Embeddings.card,
    show (Module.finrank ℚ F.K:ℝ)=F.degree from rfl,mul_add,mul_comm _ (Wide.stretch ..),
    qag]
  unfold Y
  nlinarith
 have hz:20*H^2≤ Y/deg F.K:=by
  apply (le_div_iff₀ hp).mpr
  unfold Y
  linarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg H),sq_nonneg H]
 have hy:0≤ Y:=by unfold Y; have:=L_pos hn; positivity
 have h₂:(2:ℝ)≤ exp 1:=by linarith [add_one_le_exp 1]
 have h₃:exp (L n)≤ exp 1*(exp H*V₀.card):=by
  rw [qct hn]
  exact mul_le_mul h₂ hc (by positivity) (exp_pos _).le
 rw [←mul_assoc,←exp_add] at h₃
 have h₄:exp (Y+2*deg F.K-Y/deg F.K) < (V₀.card:ℝ):=by
  apply lt_of_mul_lt_mul_left _ (exp_pos (1+H)).le
  apply lt_of_lt_of_le _ h₃
  rw [←exp_add,exp_lt_exp]
  unfold Y at *
  nlinarith
 have hg:=qsv hs' hx hy h₄
 have hi:=qqu hg hs' hx
 refine ⟨qqs hg,?_⟩
 apply le_of_mul_le_mul_left _ ((exp_pos _).trans h₄)
 apply hi.trans
 have h₅:Y+deg F.K^2+2*deg F.K≤ L n+(6*H^2-(1+H)):=by
  unfold Y
  nlinarith [pow_le_pow_left₀ hp.le hd' 2]
 calc
  _≤ exp (L n)*exp (6*H^2-(1+H)):=by rw [←exp_add]; exact exp_le_exp.mpr h₅
  _≤ exp (1+H)*V₀.card*exp (6*H^2-(1+H)):=by gcongr
  _=_:=by rw [mul_comm (exp (1+H)),mul_assoc,←exp_add,add_sub_cancel]
def qL (F:qb) (m:ℕ):AddSubgroup ℂ:=
 (integral F).comap (AddMonoidHom.mulLeft (m:ℂ))
lemma qaa:x∈qL F m ↔ dil m x∈integral F:=Iff.rfl
lemma qaz (hx:x∈qL F m) (hm:m ∣ n):x∈qL F n:=by
 obtain ⟨j,rfl⟩:=hm
 rw [qaa,dil,Nat.cast_mul,mul_comm (m:ℂ),mul_assoc,←nsmul_eq_mul]
 exact (integral F).nsmul_mem (qaa.mp hx) j
lemma qiI (h : ∀ i,β i∈A₀) (c:ι→ℤ):form β c∈A₀:=by
 refine A₀.sum_mem ?_
 intro i _
 rw [←zsmul_eq_mul]
 exact A₀.zsmul_mem (h i) _
set_option maxHeartbeats 1800000 in
lemma qhK (rm:Room P F H) (hy:y∈n • P) :
  qu F y (n*radius F H (L P.card)) ∧
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp (n*H)∧y∈qL F m:=by
 induction n generalizing y with
 | zero =>
  rw [zero_smul,Finset.mem_zero] at hy
  subst y
  exact ⟨⟨0,by simp,fun σ=>by simp⟩,1,by decide,by simp,(qL F _).zero_mem⟩
 | succ n ih =>
  rw [succ_nsmul] at hy
  obtain ⟨u,hu,x,hx,rfl⟩:=mem_add.mp hy
  obtain ⟨ha,m,hm,he,hv⟩:=ih hu
  rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,exp_add]
  refine ⟨ha.add (rm.cap _ hx),m*rm.den x,Nat.mul_pos hm (rm.pos _ hx),
    by rw [Nat.cast_mul]; exact mul_le_mul he (rm.vo _ hx) (by positivity) (by positivity),?_⟩
  have hx':x∈qL F (rm.den x):=
    jc (show qk.Whole F (dil (rm.den x) x) _ from
      ⟨rm.ok _ hx,(rm.cap _ hx).scale _⟩)
  exact (qL F _).add_mem (qaz hv (dvd_mul_right _ _))
    (qaz hx' (dvd_mul_left _ _))
lemma qhJ (rm:Room P F H) (ch:Chart P ι) (hy:y∈ch.U) :
  qu F y (8*radius F H (L P.card)) ∧
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp (8*H)∧y∈qL F m:=by
 obtain ⟨v,hv,w,hw,rfl⟩:=mem_sub.mp (ch.inside hy)
 obtain ⟨hv',m,hm,h₁,ha⟩:=qhK rm hv
 obtain ⟨hw',n,hn,h₂,hb⟩:=qhK rm hw
 refine ⟨?_,m*n,Nat.mul_pos hm hn,?_,(qL F _).sub_mem
  (qaz ha (dvd_mul_right _ _)) (qaz hb (dvd_mul_left _ _))⟩
 ·convert hv'.sub hw' using 1
  push_cast
  ring
 ·rw [Nat.cast_mul]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  rw [←exp_add,exp_le_exp]
  push_cast; linarith
lemma qnq (rm:Room P F H) (ch:Chart P ι) :
  ∃ m:ℕ,0 < m∧(m:ℝ)≤ exp (Fintype.card ι*(8*H)) ∧
    ∀ i,ch.β i∈qL F m:=by
 choose q hq hq' he using fun i=>(qhJ rm ch (ch.proper.mem i)).2
 refine ⟨∏ i,q i,Finset.prod_pos (fun _ _=>hq _),?_,
  fun i=>qaz (he i) (dvd_prod_of_mem _ (mem_univ _))⟩
 rw [Nat.cast_prod,exp_nat_mul,←card_univ,←prod_const]
 exact prod_le_prod (fun _ _=>Nat.cast_nonneg _) (fun i _=>hq' i)
abbrev old (X:ℝ):=10000*X
structure jH (P:Finset ℂ) (F:qb) (X:ℝ)
  extends jJ P (exp (0.00001*X)) where
 ctx:jU P F (old X)
 dim:(F.degree:ℝ)≤ exp (0.00001*X)
 large:1≤ X
abbrev qau (X:ℝ):=amp 2000000 X
abbrev vB (X:ℝ):=exp (2100000*X)
namespace jH
variable (q:jH P F X)
def shell:=ql.window q.chart.β q.chart.M (qau X)
def center:=ql.inner q.chart.β q.chart.M (qau X)
lemma qdo:q.center⊆q.shell:=
 qcl _ (qbk _ _)
lemma qef:q.shell⊆q.chart.U:=by
 rw [←q.chart.proper.image]
 exact qcl _ (qbk _ _)
lemma qhB:0∈q.center:=qfa _ _
lemma qne : ∀ x∈q.center, -x∈q.center:=qhS _ _
lemma qnf {n:ℕ} (hn:n≤ qau X):n • q.center⊆q.shell:=
 qhT _ _ _ hn
lemma scaled (hm : ∀ i,q.chart.β i∈qL F m) :
  ∀ x∈q.chart.U,x∈qL F m:=by
 rw [←q.chart.proper.image]
 intro x hx
 obtain ⟨u,_,rfl⟩:=mem_image.mp hx
 exact qiI hm u
def vg:=∏ x∈q.chart.A,q.ctx.room.den x
lemma ju:0 < q.vg:=
 Finset.prod_pos fun _ hx=>q.ctx.room.pos _ (q.chart.offsets hx)
lemma qoz:(q.vg:ℝ)≤ exp (big 0.00001 X*exp (3*old X)):=by
 have h:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right q.cover (exp_pos (3*old X)).le)
 apply le_trans _ h
 rw [vg,Nat.cast_prod,exp_nat_mul,←prod_const]
 exact prod_le_prod (fun _ _=>Nat.cast_nonneg _) (fun _ hx =>
  q.ctx.room.vo _ (q.chart.offsets hx))
lemma qqo (hm : ∀ i,q.chart.β i∈qL F m) :
  ∀ x∈P,x∈qL F (m*q.vg):=by
 intro x hx
 have hl:q.chart.label x∈P:=q.chart.offsets (q.chart.mem x hx)
 have he:q.chart.label x∈qL F (q.ctx.room.den (q.chart.label x)):=
  jc (show qk.Whole F (dil (q.ctx.room.den (q.chart.label x)) (q.chart.label x)) _
    from ⟨q.ctx.room.ok _ hl,(q.ctx.room.cap _ hl).scale _⟩)
 rw [q.chart.value _ hx]
 refine (qL F _).add_mem (qaz he ?_)
  (qaz (qiI hm _) (dvd_mul_right _ _))
 exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (q.chart.mem _ hx)) _
set_option maxHeartbeats 1800000 in
lemma qqc :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (q:jH P F t),
    (P.card:ℝ)≤ exp (vB t)*q.center.card:=by
 have he : ∀ᶠ t:ℝ in atTop, ∀ n:ℕ,(n:ℝ)≤ exp (0.00001*t) →
    big 0.00001 t*(2*(qau t:ℝ))^(2*n)≤ big 2100000 t:=by
  unfold qau amp
  apply qai (by norm_num)
  intro f hf
  simp_rw [pow_mul]
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [he] with t ht P F q
 have h:=qjd q.chart.proper (show 0 < qau t from Nat.ceil_pos.mpr (jm ..))
 rw [Fintype.card_fin] at h
 exact q.size.trans ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
  (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (ht _ q.rank) (by positivity)))
end jH
end Rebox
namespace Rebox
variable {q:jH P F X}
def qaO (q:jH P F X) (m:ℕ):=
 q.center.image (fun x=>reprZ F (dil m x))
lemma qoa (hm:0 < m) (hc : ∀ i,q.chart.β i∈qL F m) :
  (qaO q m).card=q.center.card:=by
 have h (x) (hx:x∈q.center):dil m x∈integral F:=
  q.scaled hc x (q.qef (q.qdo hx))
 apply card_image_iff.mpr
 intro x hx y hy he
 have hh:F.evalC (reprZ F (dil m x))=F.evalC (reprZ F (dil m y)):=
  congrArg F.evalC he
 rw [jv (h _ hx),jv (h _ hy)] at hh
 exact qaq hm hh
lemma qnZ (hc : ∀ i,q.chart.β i∈qL F m)
  (he:(m:ℝ)≤ big 50000 X)
  (hh:8+exp (50000*X)+exp (3*old X)≤ vB X)
  (hx:v₀∈qaO q m) (σ:F.K →+* ℂ) :
  ‖emb σ v₀‖ ≤ radius F (vB X) (L P.card):=by
 obtain ⟨x,hx',rfl⟩:=mem_image.mp hx
 have hu:=q.qef (q.qdo hx')
 rw [qpc (x:=dil m x) σ (qaa.mp (q.scaled hc x hu))]
 have h:=(qhJ q.ctx.room q.chart hu).1.scale m
 apply (picked h σ).trans
 have h₈:(8:ℝ)≤ exp 8:=by linarith [add_one_le_exp 8]
 apply (mul_le_mul he (mul_le_mul_of_nonneg_right h₈
  (by unfold radius; positivity:0≤ radius F (exp (3*old X)) (L P.card)))
  (by unfold radius; positivity) (exp_pos _).le).trans
 unfold radius big
 simp only [←exp_add,exp_le_exp]
 linarith
set_option maxHeartbeats 1800000 in
lemma qob :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (q:jH P F t)
    {m:ℕ}, 0 < m→(m:ℝ)≤ big 50000 t →
    (∀ i,q.chart.β i∈qL F m) →
    0 < idx (qaO q m)∧(idx (qaO q m):ℝ)≤ exp (6*vB t^2):=by
 have h : ∀ᶠ t:ℝ in atTop,8+exp (50000*t)+exp (3*old t)≤ vB t:=by
  simp only [old,show (3:ℝ)*10000=30000 by norm_num,←mul_assoc,vB]
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hl : ∀ᶠ t:ℝ in atTop,20*vB t^3≤ exp (1000000000000*old t):=by
  simp only [old,←mul_assoc,vB]
  ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [jH.qqc,h,hl,qq.grows (by norm_num:(0:ℝ)<2100000) 2]
  with t hc h hl hh P F q m hm he hv
 have hd:=q.dim.trans (exp_le_exp.mpr (show 0.00001*t≤2100000*t by linarith [q.large]))
 refine qqr (by have:=q.ctx.many; omega:0 < P.card) hh hd
  (hl.trans q.ctx.space) (fun _ hx=>qnZ hv he h hx) ?_
 rw [qoa hm hv]
 exact hc q
def qcK (q:jH P F X) (m:ℕ):=
 idx (qaO q m)*(m*q.vg)
structure jp (P:Finset ℂ) (F:qb) (X:ℝ) extends jH P F X where
 baseDen:ℕ
 base_pos:0 < baseDen
 base_clear : ∀ i,tojH.chart.β i∈qL F baseDen
 index_ne:0 < idx (qaO tojH baseDen)
 log_limit:log (qcK tojH baseDen)≤ big 0.001 X
set_option maxHeartbeats 1800000 in
lemma survey :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb},
    jH P F t→ Nonempty (jp P F t):=by
 have hm : ∀ᶠ t:ℝ in atTop,exp (0.00001*t)*(8*exp (3*old t))≤ exp (50000*t):=by
  simp only [old,←mul_assoc]; ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have he : ∀ᶠ t:ℝ in atTop,6*vB t^2 +
    (exp (50000*t)+big 0.00001 t*exp (3*old t))≤ big 0.001 t:=by
  simp only [vB,old,show ∀ t:ℝ,3*(10000*t)=30000*t by intro; ring]
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [hm,he,qob] with t hm he hi P F q
 obtain ⟨m,hp,hl,hc⟩:=qnq q.ctx.room q.chart
 rw [Fintype.card_fin] at hl
 have hl':(m:ℝ)≤ big 50000 t:=
  hl.trans (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right q.rank (by positivity)).trans hm))
 obtain ⟨hi',hn⟩:=hi q hp hl' hc
 refine ⟨q,m,hp,hc,hi',?_⟩
 have hpos:0 < (qcK q m:ℝ):=
  Nat.cast_pos.mpr (Nat.mul_pos hi' (Nat.mul_pos hp q.ju))
 rw [log_le_iff_le_exp hpos,qcK,Nat.cast_mul,Nat.cast_mul]
 refine (mul_le_mul hn (mul_le_mul hl' q.qoz (by positivity) (jm ..).le)
  (by positivity) (exp_pos _).le).trans ?_
 rw [big,←exp_add,←exp_add,exp_le_exp]
 exact he
lemma qvS (hm:0 < m) (p:Place F.K) :
  p∈supp F (m:ℂ) ↔ prime p ∣ m:=by
 rw [qfU (jc (qaI F m)) (Nat.cast_ne_zero.mpr hm.ne'),qei p hm,
    ←qbM p hm.ne']
 exact_mod_cast Iff.rfl
namespace jp
variable (a₀:jp P F X)
def mult:=a₀.baseDen*a₀.vg
def barrier:=qcK a₀.tojH a₀.baseDen
def qI:=supp F (a₀.barrier:ℂ)
lemma qba:0 < a₀.mult:=Nat.mul_pos a₀.base_pos a₀.ju
lemma qeH:0 < a₀.barrier:=Nat.mul_pos a₀.index_ne a₀.qba
lemma qjV:a₀.mult ∣ a₀.barrier:=dvd_mul_left _ _
lemma qan : ∀ x∈P,x∈qL F a₀.mult:=a₀.qqo a₀.base_clear
lemma qqm : ∀ x∈a₀.chart.U,x∈qL F a₀.mult:=
 fun _ hx=>qaz (a₀.scaled a₀.base_clear _ hx) (dvd_mul_right _ _)
lemma qcr (p:Place F.K):p∈a₀.qI ↔ prime p ∣ a₀.barrier:=
 qvS a₀.qeH p
lemma qsh (p:Place F.K) :
  F.mirror.act p∈a₀.qI ↔ p∈a₀.qI:=by
 rw [a₀.qcr,a₀.qcr,qsi]
set_option maxHeartbeats 1800000 in
lemma qpl :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₀:jp P F t),
    (a₀.qI.card:ℝ)≤ big 0.002 t:=by
 have h : ∀ᶠ t:ℝ in atTop,2*exp (0.00001*t)*big 0.001 t≤ big 0.002 t:=by
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h] with t h P F a₀
 have he:=qvR (qaI F a₀.barrier) (Nat.cast_ne_zero.mpr a₀.qeH.ne')
 have hn:0≤ log (a₀.barrier:ℝ):=log_nonneg (by exact_mod_cast a₀.qeH)
 exact he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left a₀.dim (by positivity))
  a₀.log_limit hn (by positivity)).trans h)
end jp
end Rebox
namespace Rebox
variable {a₀:jp P F X} {V₀:Finset (𝓞 F.K)}
lemma quK (hc:IsCoprime (qi (m:𝓞 F.K)) I₀.val)
  (w:vm I₀) : ∃ y:𝓞 F.K,Ideal.Quotient.mk I₀.val ((m:𝓞 F.K)*y)=w:=by
 obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective w
 obtain ⟨v,hv,u,hu,he⟩:=Ideal.isCoprime_iff_exists.mp hc
 obtain ⟨y,rfl⟩:=Ideal.mem_span_singleton.mp hv
 refine ⟨y*x,Ideal.Quotient.eq.mpr ?_⟩
 rw [show (m:𝓞 F.K)*(y*x)-x = -(u*x) by linear_combination x*he]
 exact I₀.val.neg_mem (I₀.val.mul_mem_right x hu)
def readAt (a₀:jp P F X) (I₀:NZ F.K) (x:ℂ):=
 ql.residue F I₀ (dil a₀.mult x)
lemma qcf (a₀:jp P F X) (I₀:NZ F.K) :
  ji (qL F a₀.mult) (readAt a₀ I₀):=by
 intro x hx y hy
 unfold readAt dil
 rw [mul_add]
 exact qeC I₀ _ hx _ hy
lemma qqt {L:AddSubgroup (𝓞 F.K)} (h : ∀ x∈V₀,x∈L)
  (y:𝓞 F.K):(idx V₀:𝓞 F.K)*y∈L:=by
 have hs:qQ.jg V₀≤ L.toIntSubmodule:=
  Submodule.span_le.mpr fun _ hx=>h _ hx
 rw [←nsmul_eq_mul]
 exact hs (AddSubgroup.nsmul_index_mem (qQ.jg V₀).toAddSubgroup y)
lemma qtQ (a₀:jp P F X) (I₀:NZ F.K) (hx:x∈a₀.center) :
  readAt a₀ I₀ x=Ideal.Quotient.mk I₀.val
    ((a₀.vg:𝓞 F.K)*reprZ F (dil a₀.baseDen x)):=by
 have hv:=qaa.mp (a₀.scaled a₀.base_clear x (a₀.qef (a₀.qdo hx)))
 rw [readAt,ql.residue,show dil a₀.mult x=(a₀.vg:ℂ)*dil a₀.baseDen x by
  unfold jp.mult dil; push_cast; ring]
 rw [quf (jc (qaI F _)) hv,qug]
def allowed (a₀:jp P F X) (I₀:NZ F.K):=
 IsCoprime (qi (a₀.barrier:𝓞 F.K)) I₀.val
set_option maxHeartbeats 1800000 in
lemma qtR (hc:allowed a₀ I₀) :
  AddSubgroup.closure (↑(a₀.center.image (readAt a₀ I₀)):Set (vm I₀)) = ⊤:=by
 let H:=AddSubgroup.closure (↑(a₀.center.image (readAt a₀ I₀)):Set (vm I₀))
 let g:=(Ideal.Quotient.mk I₀.val).toAddMonoidHom.comp
  (AddMonoidHom.mulLeft (a₀.vg:𝓞 F.K))
 let V:=qaO a₀.tojH a₀.baseDen
 have hV : ∀ v∈V,v∈H.comap g:=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
  change Ideal.Quotient.mk I₀.val ((a₀.vg:𝓞 F.K)*reprZ F (dil a₀.baseDen x))∈H
  rw [←qtQ a₀ I₀ hx]
  exact AddSubgroup.subset_closure (mem_image_of_mem _ hx)
 apply top_unique
 intro w _
 obtain ⟨y,hy⟩:=quK hc w
 rw [←hy]
 have hi:=qqt hV ((a₀.baseDen:𝓞 F.K)*y)
 change Ideal.Quotient.mk I₀.val ((a₀.vg:𝓞 F.K)*((idx V:𝓞 F.K)*(a₀.baseDen*y)))∈H at hi
 rw [show (a₀.barrier:𝓞 F.K)*y=(a₀.vg:𝓞 F.K)*((idx V:𝓞 F.K)*(a₀.baseDen*y)) by
  unfold jp.barrier qcK V; push_cast; ring]
 exact hi
lemma qtt (hp:p₀ ∉ a₀.qI) :
  IsCoprime (qi (a₀.barrier:𝓞 F.K)) p₀.asIdeal:=by
 rw [Ideal.isCoprime_iff_sup_eq]
 by_contra h
 have he:=p₀.isMaximal.eq_of_le h le_sup_right
 have hl:qi (a₀.barrier:𝓞 F.K)≤ p₀.asIdeal:=le_sup_left.trans_eq he.symm
 exact hp ((a₀.qcr _).mpr
  ((qjX _ _).mp ((Ideal.span_singleton_le_iff_mem _).mp hl)))
lemma qge (hs : ∀ p∈S₀,p ∉ a₀.qI) (m:ℕ) :
  allowed a₀ (packet S₀ m):=by
 unfold allowed
 rw [qbc]
 exact IsCoprime.prod_right (fun p hp=>(qtt (hs p hp)).pow_right)
lemma qtS (h:3*n≤ qau X) (hc:allowed a₀ I₀) (hs:sizeI I₀ < n) :
  a₀.shell.image (readAt a₀ I₀)=univ:=by
 by_contra hh
 have h':=missed (qcf a₀ I₀)
  (fun _ hx=>a₀.qqm _ (a₀.qef (a₀.qdo hx)))
  a₀.qhB a₀.qne (qtR hc) (a₀.qnf h) hh
 have hl:1≤ ql.pop (readAt a₀ I₀) a₀.center:=Nat.one_le_cast.mpr
  (card_pos.mpr ⟨_,mem_image_of_mem _ a₀.qhB⟩)
 have hu:ql.pop (readAt a₀ I₀) a₀.shell≤ sizeI I₀:=
  (Nat.cast_le.mpr (card_le_univ _)).trans (res_q I₀).le
 exact hs.not_ge ((le_mul_of_one_le_right (by positivity) hl).trans (h'.trans hu))
def Full (a₀:jp P F X):=
 ∀ {I₀:NZ F.K}, allowed a₀ I₀→ sizeI I₀≤ big 1400000 X →
  a₀.shell.image (readAt a₀ I₀)=univ
set_option maxHeartbeats 1800000 in
lemma qpO :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₀:jp P F t),
    Full a₀:=by
 have h : ∀ᶠ t:ℝ in atTop,3*(amp 1500000 t:ℝ)≤ big 2000000 t:=by
  unfold amp
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t h ht P F a₀ I₀ hc hs
 have hl:3*amp 1500000 t≤ qau t:=by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact h.trans (Nat.le_ceil _)
 apply qtS hl hc
 have hh:big 1400000 t < big 1500000 t:=exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith))
 exact hs.trans_lt (hh.trans_le (Nat.le_ceil _))
set_option maxHeartbeats 1800000 in
lemma qtY :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₀:jp P F t),
    qbv (qL F a₀.mult) P a₀.chart.U a₀.shell a₀.center (amp 1500000 t)
      (qt.budget t) 0:=by
 have h : ∀ᶠ t:ℝ in atTop,32*(amp 1500000 t:ℝ)^2*exp (0.00001*t)≤ big 2000000 t:=by
  unfold amp
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have h' : ∀ᶠ t:ℝ in atTop,3*(amp 1500000 t:ℝ)≤ big 2000000 t:=by
  unfold amp
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h,h'] with t h h' P F a₀
 refine qwF a₀.chart a₀.small a₀.doubling ?_ a₀.qan
  (Nat.ceil_pos.mpr (jm ..)) (qhm ..) ?_ ?_ ?_
 ·rw [Fintype.card_fin]; exact a₀.rank
 ·apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact h'.trans (Nat.le_ceil _)
 ·rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left a₀.rank (by positivity)).trans (h.trans (Nat.le_ceil _))
 ·simp
structure qo (P:Finset ℂ) (F:qb) (X:ℝ) extends jp P F X where
 full:Full tojp
 control:qbv (qL F tojp.mult) P tojp.chart.U tojp.shell
  tojp.center (amp 1500000 X) (qt.budget X) 0
 small_set:(tojp.qI.card:ℝ)≤ big 0.002 X
lemma windows :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb},
    jH P F t→ Nonempty (qo P F t):=by
 filter_upwards [survey,qpO,qtY,jp.qpl] with t hs hf hr he P F q
 obtain ⟨s⟩:=hs q
 exact ⟨s,hf s,hr s,he s⟩
namespace qo
variable (a₁:qo P F X)
include a₁ in
lemma pos:0≤ X:=zero_le_one.trans a₁.large
lemma qiY (hx:x∈P-P):x∈qL F a₁.mult:=by
 obtain ⟨u,hu,v,hv,rfl⟩:=mem_sub.mp hx
 exact (qL F _).sub_mem (a₁.qan _ hu) (a₁.qan _ hv)
include a₁ in
lemma qdt (hx:x∈P-P):x∈F.K:=by
 obtain ⟨u,hu,v,hv,rfl⟩:=mem_sub.mp hx
 exact F.K.sub_mem (a₁.ctx.room.field hu) (a₁.ctx.room.field hv)
lemma qso (hp:p₀ ∉ a₁.qI):qj.step F (a₁.mult:ℂ) p₀=0:=by
 have hh : ¬prime p₀ ∣ a₁.mult:=
  fun h=>hp ((a₁.qcr _).mpr (h.trans a₁.qjV))
 rw [qei p₀ a₁.qba]
 have he:=mt (qbM p₀ a₁.qba.ne').mp hh
 omega
lemma qif (hx:x∈P-P) (hn:x≠0) (hp:p₀ ∉ a₁.qI) :
  qj.step F (dil a₁.mult x) p₀=qj.step F x p₀:=by
 rw [dil,qaD (natCast_mem F.K _) (a₁.qdt hx)
  (Nat.cast_ne_zero.mpr a₁.qba.ne') hn,a₁.qso hp,zero_add]
lemma natural (hx:x∈P-P) (hn:x≠0) (hp:p₀ ∉ a₁.qI) :
  0≤ qj.step F x p₀:=by
 rw [←a₁.qif hx hn hp]
 exact qlq (qaa.mp (a₁.qiY hx))
  (mul_ne_zero (Nat.cast_ne_zero.mpr a₁.qba.ne') hn) _
abbrev test (I₀:NZ F.K):=readAt a₁.tojp I₀
lemma qep (hs : ∀ p∈S₀,p ∉ a₁.qI)
  (hx:x∈P-P) (hn:x≠0) :
  a₁.test (packet S₀ m) x=0 ↔ ∀ p∈S₀,(m:ℤ)≤ qj.step F x p:=by
 change ql.label F m S₀ (dil a₁.mult x)=0 ↔ _
 rw [qjl (qaa.mp (a₁.qiY hx))
  (mul_ne_zero (Nat.cast_ne_zero.mpr a₁.qba.ne') hn)]
 exact forall_congr' fun p=>forall_congr' fun hp=>by rw [a₁.qif hx hn (hs _ hp)]
lemma qeo (hs : ∀ p∈S₀,p ∉ a₁.qI)
  (ht:s∈P ×ˢ P) (hn:vec s≠0) :
  a₁.test (packet S₀ m) s.2=a₁.test (packet S₀ m) s.1 ↔
    ∀ p∈S₀,(m:ℤ)≤ qj.step F (vec s) p:=by
 obtain ⟨hx,hy⟩:=mem_product.mp ht
 rw [←sub_eq_zero,←(qcf _ _).sub (a₁.qan _ hy) (a₁.qan _ hx)]
 exact a₁.qep hs (sub_mem_sub hy hx) hn
end qo
end Rebox
namespace Rebox
variable {V₀:Finset (𝓞 F.K)}
variable {a₁:qo P F X} {w₁ r₁:ℝ}
lemma qhH {α:Type} [DecidableEq α] (f:ℂ→α)
  (hu:Small.jz P E w₁ r₁) (he:D⊆E)
  (ht:0 < T) (hr:T≤ r₁) (hk:1≤ K)
  (hh : ∀ s∈D,f s.1=f s.2)
  (hc : ∀ U⊆P,(∀ x∈U, ∀ y∈U,f x=f y)→ U.card*T≤ K*P.card) :
  (D.card:ℝ)≤2*w₁*K*P.card^2*T⁻¹:=by
 rw [←div_eq_mul_inv,show 2*w₁*K*P.card^2/T =
  2*w₁*P.card*(K*P.card/T) by ring]
 refine qM.quC f hu (Subset.refl P) he (he.trans (hu.off.trans (qbO _))) hh
  (fun U hs h=>(le_div_iff₀ ht).mpr (hc U hs h)) ?_
 exact (div_le_div_of_nonneg_left (by positivity) ht hr).trans
  (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hk) ht.le)
abbrev jx (X:ℝ):=qt.budget X^2
lemma qjI (X:ℝ):1≤ jx X:=
 one_le_pow₀ (one_le_exp_iff.mpr (by positivity))
namespace qo
variable (a₁:qo P F X)
lemma qnp (hf:allowed a₁.tojp I₀) (hs:sizeI I₀≤ big 1400000 X)
  (hu:U⊆P) (hh : ∀ x∈U, ∀ y∈U,a₁.test I₀ x=a₁.test I₀ y) :
  U.card*sizeI I₀≤ jx X*P.card:=by
 have h:=a₁.control
 have he:=h.qiN (qcf _ _) (a₁.full hf hs)
 rw [res_q] at he
 have hl:=h.classes (qcf _ _) hu hh
 have hb:=h.pos
 calc
  _≤ U.card*(qt.budget X*ql.pop (a₁.test I₀) P):=
    mul_le_mul_of_nonneg_left he (by positivity)
  _=qt.budget X*(U.card*ql.pop (a₁.test I₀) P):=by ring
  _≤ qt.budget X*(qt.budget X*P.card):=
    mul_le_mul_of_nonneg_left hl hb.le
  _=_:=by unfold jx; ring
lemma qoC (hs : ∀ p∈T₀,p ∉ a₁.qI)
  (ht:price T₀≤ exp (1400000*X))
  (hu:U⊆P-P) (hh : ∀ x∈U,x≠0 ∧ ∀ p∈T₀,1≤ qj.step F x p) :
  (U.card:ℝ)≤ jx X*P.card*exp (-price T₀):=by
 have he:sizeI (packet T₀ 1)=exp (price T₀):=by rw [qcN,Nat.cast_one,one_mul]
 have hf:=a₁.full (qge hs 1) (he.le.trans (exp_le_exp.mpr ht))
 have h:=a₁.control.qoK (qcf _ _) hf hu
  (fun x hx=>(a₁.qep hs (hu hx) (hh x hx).1).mpr (by simpa using (hh x hx).2))
 rw [res_q,he] at h
 rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
 exact h
lemma qkp (hu:Small.jz P E w₁ (big 1100000 X))
  (hs : ∀ p∈T₀,p ∉ a₁.qI) (ht:m*price T₀≤ exp (1100000*X))
  (he:D⊆E) (hh : ∀ s∈D, ∀ p∈T₀,(m:ℤ)≤ qj.step F (vec s) p) :
  (D.card:ℝ)≤2*w₁*jx X*P.card^2*exp (-(m*price T₀)):=by
 have hl:sizeI (packet T₀ m)≤ big 1100000 X:=by rw [qcN]; exact exp_le_exp.mpr ht
 rw [exp_neg,←qcN]
 refine qhH (a₁.test (packet T₀ m)) hu he (jQ _) hl (qjI _) ?_
  (fun _ h=>a₁.qnp (qge hs _) (hl.trans (qdk a₁.pos (by norm_num))) h)
 intro s h
 have ho:=hu.off (he h)
 have hn:vec s≠0:=sub_ne_zero.mpr (mem_offDiag.mp ho).2.2.symm
 exact ((a₁.qeo hs (qbO _ ho) hn).mpr (hh s h)).symm
end qo
def qel (T:Finset (Place F.K)) (hz:z∈F.K) (hn:z≠0):AddSubgroup ℂ where
 carrier:={v | v∈F.K ∧ ∀ p∈T,Extra F z v p}
 zero_mem':=by
  refine ⟨F.K.zero_mem,fun p _ => ?_⟩
  change rates F 0 p < rates F z p
  have h0:rates F 0 p=0:=by
    rw [rates,show pick F 0=0 by simpa using qgj F 0,Valuation.map_zero]
  rw [h0]
  exact lt_of_le_of_ne zero_le (vM hz hn _).symm
 add_mem':=by
  rintro x y ⟨hx,h₁⟩ ⟨hy,h₂⟩
  refine ⟨F.K.add_mem hx hy,fun p hp => ?_⟩
  unfold Extra rates
  rw [pick_add hx hy]
  exact ((val p).map_add ..).trans_lt (max_lt (h₁ p hp) (h₂ p hp))
 neg_mem':=by
  rintro x ⟨hx,h₁⟩
  have hh:pick F (-x) = -pick F x:=by
    apply Subtype.ext
    rw [qD (F.K.neg_mem hx),Subfield.coe_neg,qD hx]
  refine ⟨F.K.neg_mem hx,fun p hp => ?_⟩
  unfold Extra rates
  rw [hh,Valuation.map_neg]
  exact h₁ _ hp
namespace qo
variable (a₁:qo P F X) {o:Fin a₁.r}
lemma qaV (o:Fin a₁.r):a₁.chart.β o∈F.K:=by
 have h:=in_K (qaa.mp (a₁.base_clear o))
 have hn:(a₁.baseDen:ℂ)≠0:=Nat.cast_ne_zero.mpr a₁.base_pos.ne'
 simpa [dil,mul_div_cancel_left₀ _ hn] using F.K.div_mem h (natCast_mem F.K a₁.baseDen)
set_option maxHeartbeats 1800000 in
lemma qvE (ht:qal T₀) (hn:n≤ baseprod T₀) (hm:n≤ a₁.chart.M o)
  (hu:U⊆P) (hh : ∀ x∈U, ∀ y∈U,
    x-y∈qel T₀ (a₁.qaV o) (a₁.chart.proper.nonzero o)) :
  U.card*(n:ℝ)≤ jx X*P.card:=by
 have hv:qt.budget X≤ jx X:=le_self_pow₀ a₁.control.cost (by norm_num)
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
 have hb:=qcu a₁.small a₁.doubling (m:=5) (n:=4) (by norm_num)
 rw [←mul_one (qt.budget X*_)]
 refine le_trans (qus (z:=a₁.chart.β o) ?_ ?_) (mul_le_mul_of_nonneg_right hb zero_le_one)
 ·intro x hx j hj
  have hj':=hj.le.trans hm
  have hs:(j:ℂ)*a₁.chart.β o∈a₁.chart.U:=by
    rw [←a₁.chart.proper.image]
    refine mem_image.mpr ⟨Pi.single o (j:ℤ),jb.mpr fun u => ?_,by simp [qas]⟩
    rw [interval,mem_Icc,Pi.single_apply]
    split <;> subst_vars <;> omega
  obtain ⟨u,hu',v,hv,he⟩:=mem_sub.mp (a₁.chart.inside hs)
  rw [←he,←add_sub_assoc,show (5:ℕ)=1+4 from rfl,add_nsmul,one_smul]
  exact sub_mem_sub (add_mem_add (hu hx) hu') hv
 intro w hw
 suffices (road U (a₁.chart.β o) w n).card≤1 by exact_mod_cast this
 apply card_le_one.mpr
 intro i hi j hj
 obtain ⟨hi,hi'⟩:=mem_filter.mp hi
 obtain ⟨hj,hj'⟩:=mem_filter.mp hj
 have he:=hh _ hi' _ hj'
 rw [show w - (i:ℂ)*a₁.chart.β o - (w - (j:ℂ)*a₁.chart.β o) =
  (j:ℂ)*a₁.chart.β o - (i:ℂ)*a₁.chart.β o by ring] at he
 let hz:=qel T₀ (a₁.qaV o) (a₁.chart.proper.nonzero o)
 have hj₀:(j:ℂ)*a₁.chart.β o - (j:ℂ)*a₁.chart.β o ∈
    qel T₀ (a₁.qaV o) (a₁.chart.proper.nonzero o):=by
  rw [sub_self]; exact hz.zero_mem
 exact (qnQ ht (fun p hp=>qpw (F.K.mul_mem (natCast_mem F.K j)
  (a₁.qaV o)) (a₁.qaV o) (he.2 _ hp) (hj₀.2 _ hp))).eq_of_lt_of_lt
    ((mem_range.mp hi).trans_le hn) ((mem_range.mp hj).trans_le hn)
lemma qlr (hu:Small.jz P E w₁ (big 1100000 X))
  (ht:qal T₀) (hn:n≤ baseprod T₀) (hm:n≤ a₁.chart.M o)
  (hpos:0 < n) (hr:(n:ℝ)≤ big 1100000 X)
  (he:D⊆E) (hh : ∀ s∈D, ∀ p∈T₀,Extra F (a₁.chart.β o) (vec s) p) :
  (D.card:ℝ)≤2*w₁*jx X*P.card^2*(n:ℝ)⁻¹:=by
 let L:=qel T₀ (a₁.qaV o) (a₁.chart.proper.nonzero o)
 refine qhH (fun x=>(x:ℂ ⧸ L)) hu he (Nat.cast_pos.mpr hpos) hr (qjI _) ?_ ?_
 ·intro s hs
  have h:=mem_product.mp (qbO _ (hu.off (he hs)))
  symm
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨F.K.sub_mem (a₁.ctx.room.field h.2) (a₁.ctx.room.field h.1),hh s hs⟩
 exact fun U h₁ h₂=>a₁.qvE ht hn hm h₁
  fun x hx y hy=>QuotientAddGroup.eq_iff_sub_mem.mp (h₂ x hx y hy)
end qo
abbrev toll (w X:ℝ) (n:ℕ):=2*w*jx X*n^2
set_option maxHeartbeats 1800000 in
lemma qiK (f:qf→ Place F.K→ Prop) [∀ s,DecidablePred (f s)]
  (hz:0≤ Z) (hi : ∀ p∈S₀,log (prime p)≤ Z) (hw:0≤ w₁)
  (he : ∀ s∈D,F.degree*k < (S₀.filter (f s)).card)
  (hc : ∀ T⊆S₀,T.card=k→ qal T → ∀ B⊆D,(∀ s∈B, ∀ p∈T,f s p) →
    (B.card:ℝ)≤ w₁*(baseprod T:ℝ)⁻¹) :
  (D.card:ℝ)≤ w₁*exp (exp 1*((12+8*log (Z+1))*F.degree) - k):=by
 let J:=(S₀.powersetCard k).filter qal
 let g (p:Place F.K):=(prime p:ℝ)⁻¹
 have hj (T) (ht:T∈J):T⊆S₀∧T.card=k∧qal T:=by
  have h:=mem_filter.mp ht
  exact ⟨(mem_powersetCard.mp h.1).1,(mem_powersetCard.mp h.1).2,h.2⟩
 have hn:=qio (T:=S₀) (D:=J) (f:=g)
  (fun _ _=>by unfold g; positivity) (fun _ ht=>⟨(hj _ ht).1,(hj _ ht).2.1.ge⟩)
  (show (0:ℝ)≤1 by norm_num)
 have hh : ∑ p∈S₀,g p≤(12+8*log (Z+1))*F.degree:=qB.qdY hz hi
 rw [mul_one] at hn
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn.trans (exp_le_exp.mpr
  (sub_le_sub (mul_le_mul_of_nonneg_left hh (exp_pos _).le) le_rfl))) hw)
 rw [Finset.mul_sum]
 refine qbB (I:=J) (fun s T => ∀ p∈T,f s p) ?_ _ ?_
 ·intro s hs
  obtain ⟨T,ht,hk,hd⟩:=qnl (he _ hs)
  exact ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.trans (filter_subset ..),hk⟩,hd⟩,
    fun p hp=>(mem_filter.mp (ht hp)).2⟩
 intro T ht B hb he
 obtain ⟨hu,hk,hd⟩:=hj _ ht
 unfold g
 rw [←qht]
 exact hc T hu hk hd B hb he
lemma qkc (hs : ∀ p∈T₀,log (qd p)≤ Z) :
  price T₀≤ T₀.card*Z:=by
 exact (sum_le_sum hs).trans (by rw [sum_const,nsmul_eq_mul])
lemma qmU (T₀:Finset (Place F.K)) :
  exp (-price T₀)≤(baseprod T₀:ℝ)⁻¹:=by
 rw [qht,exp_neg,price,Real.exp_sum,←prod_inv_distrib]
 exact prod_le_prod (fun _ _=>by positivity) fun p _=>by
  rw [exp_log (qO _)]
  exact (inv_le_inv₀ (qO _) (jG _)).mpr (qad _)
lemma qaF (hw:0≤ w₁):0≤ toll w₁ X n:=by
 unfold toll jx
 positivity
abbrev highMark (X:ℝ):=exp (1000000*X)
abbrev lowMark (X:ℝ):=exp (0.025*X)
namespace qo
variable (a₁:qo P F X) {o:Fin a₁.r}
def ordinary:=(belowLog F.K (highMark X)).filter fun p =>
 p ∉ a₁.qI∧log (qd p)≤ highMark X
lemma jr:p₀∈a₁.ordinary ↔ p₀ ∉ a₁.qI∧log (qd p₀)≤ highMark X:=by
 simp only [ordinary,mem_filter,qaM,and_iff_right_of_imp
  (fun h:p₀ ∉ a₁.qI∧log (qd p₀)≤ highMark X =>
    (Real.log_le_log (jG _) (qad _)).trans h.2)]
def positive (x:ℂ):=a₁.ordinary.filter fun p=>1≤ qj.step F x p
lemma qrN (hu:Small.jz P E w₁ (big 1100000 X)) (he:D⊆E)
  (hr:(k:ℝ)*highMark X≤ exp (1100000*X))
  (hh : ∀ s∈D,F.degree*k < (a₁.positive (vec s)).card) :
  (D.card:ℝ)≤ toll w₁ X P.card*exp (exp 1*((12+8*log (highMark X+1))*F.degree) - k):=by
 refine qiK (S₀:=a₁.ordinary) (fun s p=>1≤ qj.step F (vec s) p)
  (exp_pos _).le (fun _ h=>qaM.mp (mem_filter.mp h).1)
  (qaF hu.weight) hh ?_
 intro T ht hk _ B hb h
 have hp:price T≤ exp (1100000*X):=(qkc fun _ hm=>(a₁.jr.mp (ht hm)).2).trans
  (by rw [hk]; exact hr)
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (qmU T) (qaF hu.weight))
 simpa using a₁.qkp (m:=1) hu (T₀:=T) (fun _ hm=>(a₁.jr.mp (ht hm)).1)
  (by simpa using hp) (hb.trans he) (by simpa using h)
set_option maxHeartbeats 1800000 in
lemma qrO (hu:Small.jz P E w₁ (big 1100000 X)) (he:D⊆E)
  (hm:big 0.05 X≤ a₁.chart.M o) (hr:(k:ℝ)*lowMark X≤ exp (0.05*X))
  (hh : ∀ s∈D,F.degree*k < (excesses F (lowMark X) (a₁.chart.β o) (vec s)).card) :
  (D.card:ℝ)≤ toll w₁ X P.card*exp (exp 1*((12+8*log (highMark X+1))*F.degree) - k):=by
 have hl:lowMark X≤ highMark X:=exp_le_exp.mpr
  (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos)
 refine qiK (S₀:=belowLog F.K (lowMark X)) (fun s p=>Extra F (a₁.chart.β o) (vec s) p)
  (exp_pos _).le (fun _ h=>(qaM.mp h).trans hl) (qaF hu.weight) hh ?_
 intro T ht hk hd B hb h
 have hn:(baseprod T:ℝ)≤ big 0.05 X:=
  (qmC (fun _ h=>qaM.mp (ht h))).trans (by rw [hk]; exact exp_le_exp.mpr hr)
 exact a₁.qlr hu hd le_rfl (Nat.cast_le.mp (hn.trans hm)) (qmD _)
  (hn.trans (qdk a₁.pos (by norm_num))) (hb.trans he) h
end qo
abbrev qbQ (F:qb) (X:ℝ):=
 (12+8*log (highMark X+1))*F.degree
abbrev tailCost (F:qb) (X:ℝ):=
 exp (exp 1*qbQ F X - expLen X)
namespace qo
variable (a₁:qo P F X) {o:Fin a₁.r}
def axes:=univ.filter fun i=>big 0.05 X≤ a₁.chart.M i
lemma qeG:o∈a₁.axes ↔ big 0.05 X≤ a₁.chart.M o:=by simp [axes]
lemma qmx:(a₁.axes.card:ℝ)≤ exp (0.00001*X):=by
 refine le_trans ?_ a₁.rank
 exact Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin _).le)
def outlier (o:Fin a₁.r) (v:ℂ):=
 ∃ p∈a₁.qI,lowMark X < log (prime p)∧Extra F (a₁.chart.β o) v p
set_option maxHeartbeats 1800000 in
lemma qok (hu:Small.jz P E w₁ (big 1100000 X)) (he:D⊆E)
  (ho:o∈a₁.axes) (hr:(amp 0.025 X:ℝ)≤ big 1100000 X)
  (hh : ∀ s∈D,a₁.outlier o (vec s)) :
  (D.card:ℝ)≤ toll w₁ X P.card*(big 0.002 X*dust 0.025 X):=by
 rw [mul_left_comm]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right a₁.small_set
  (mul_nonneg (qaF hu.weight) (exp_pos _).le))
 refine qhX (fun s p=>lowMark X < log (prime p)∧Extra F (a₁.chart.β o) (vec s) p) hh ?_
 intro p hp B hb h
 by_cases ht:B.Nonempty
 ·obtain ⟨s,hs⟩:=ht
  have hn:amp 0.025 X≤ baseprod {p}:=by
    simpa [baseprod] using qmn (a:=0.025) (X:=X) (h s hs).1.le
  have hm:=Nat.ceil_le.mpr ((qdk a₁.pos (show (0.025:ℝ)≤0.05 by norm_num)).trans
    (a₁.qeG.mp ho))
  have hpos:0 < amp 0.025 X:=Nat.cast_pos (α:=ℝ) |>.mp (zero_lt_one.trans_le (qhm _ _))
  refine (a₁.qlr hu (T₀:={p}) (by unfold qal; rw [coe_singleton]; exact Set.injOn_singleton _ _) hn hm hpos hr
    (hb.trans he) (by simpa using (show ∀ s∈B,Extra F (a₁.chart.β o) (vec s) p from
      fun s hs=>(h s hs).2))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (qaF hu.weight)
  rw [dust,exp_neg]
  exact (inv_le_inv₀ (Nat.cast_pos.mpr hpos) (exp_pos _)).mpr (Nat.le_ceil _)
 rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
 exact mul_nonneg (qaF hu.weight) (exp_pos _).le
def squared (v:ℂ):=∃ p∈a₁.ordinary,
 exp (0.1*X) < log (qd p)∧2≤ qj.step F v p
set_option maxHeartbeats 1800000 in
lemma qon (hu:Small.jz P E w₁ (big 1100000 X)) (he:D⊆E)
  (hr:2*highMark X≤ exp (1100000*X))
  (hh : ∀ s∈D,a₁.squared (vec s)) :
  (D.card:ℝ)≤ toll w₁ X P.card*dust 0.1 X*qbQ F X:=by
 have hs : ∑ p∈a₁.ordinary,(prime p:ℝ)⁻¹≤ qbQ F X:=
  qB.qdY (exp_pos _).le (fun _ h=>qaM.mp (mem_filter.mp h).1)
 have hw:=qaF (X:=X) (n:=P.card) hu.weight
 have hw':=mul_nonneg hw (exp_pos (-exp (0.1*X))).le
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hw')
 rw [Finset.mul_sum]
 refine qbB (fun s p=>exp (0.1*X) < log (qd p) ∧
  2≤ qj.step F (vec s) p) hh _ ?_
 intro p hp B hb h
 by_cases ht:B.Nonempty
 ·obtain ⟨s,hs⟩:=ht
  have h':=a₁.jr.mp hp
  have hi:(2:ℕ)*price {p} ≤ exp (1100000*X):=by
    rw [qlg,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left h'.2 (by norm_num:(0:ℝ)≤2)).trans hr
  refine (a₁.qkp hu (by simpa using h'.1) hi (hb.trans he)
    (by simpa using (show ∀ s∈B,2≤ qj.step F (vec s) p from fun s hs =>
      (h s hs).2))).trans ?_
  rw [mul_assoc (toll _ _ _)]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [qlg,Nat.cast_ofNat,show -(2*log (qd p)) =
    -log (qd p) + -log (qd p) by ring,exp_add]
  apply mul_le_mul (exp_le_exp.mpr (neg_le_neg (h s hs).1.le)) _ (exp_pos _).le (exp_pos _).le
  rw [exp_neg,exp_log (qO _)]
  exact (inv_le_inv₀ (qO _) (jG _)).mpr (qad _)
 rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
 exact mul_nonneg hw' (inv_pos.mpr (jG _)).le
end qo
lemma vJ:Tendsto old atTop atTop:=
 Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
set_option maxHeartbeats 1800000 in
lemma qts :
  ∀ᶠ X:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    tailCost F X≤ dust 0.0036 X ∧
    qbQ F X*dust 0.1 X≤ dust 0.0036 X:=by
 apply qaG (by norm_num)
 intro F hf
 have hs : ∀ᶠ x:ℝ in atTop,
    ((12+8*(1000000*x+1))*(F x).degree)≤ exp (0.001*x):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have hu : ∀ᶠ x:ℝ in atTop,
    exp 1*exp (0.001*x)+exp (0.0036*x)+1≤ exp (0.004*x):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have hm : ∀ᶠ x:ℝ in atTop,
    exp (0.001*x)*dust 0.1 x≤ dust 0.0036 x:=by ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [hs,hu,hm,eventually_ge_atTop 0] with X hs hu hm hx
 have hl:log (highMark X+1)≤1000000*X+1:=by
  unfold highMark
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  linarith only [one_le_exp_iff.mpr (show 0≤1000000*X by positivity),
    mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (1000000*X)).le]
 have hh:qbQ (F X) X≤ exp (0.001*X):=
  le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hl (by norm_num:(0:ℝ)≤8))) (Nat.cast_nonneg _)) hs
 refine ⟨?_,(mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans hm⟩
 rw [tailCost,dust,exp_le_exp,expLen]
 linarith only [hu,mul_le_mul_of_nonneg_left hh (exp_pos 1).le,
  Nat.lt_floor_add_one (exp (0.004*X))]
structure qhk (F:qb) (X:ℝ):Prop where
 high:(expLen X:ℝ)*highMark X≤ exp (1100000*X)
 low:(expLen X:ℝ)*lowMark X≤ exp (0.05*X)
 two:2*highMark X≤ exp (1100000*X)
 amp:(qt.amp 0.025 X:ℝ)≤ big 1100000 X
 tail:tailCost F X≤ dust 0.0036 X
 extremes:big 0.002 X*dust 0.025 X≤ dust 0.0036 X
 squares:qbQ F X*dust 0.1 X≤ dust 0.0036 X
 total:(2+2*exp (0.00001*X))*(2*qM.fee (old X)*jx X)*dust 0.0036 X≤ dust 0.003 X
set_option maxHeartbeats 1800000 in
lemma qtr :
  ∀ᶠ X:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X)→ qhk F X:=by
 have h₁ : ∀ᶠ X:ℝ in atTop,exp (0.004*X)*highMark X≤ exp (1100000*X):=by
  unfold highMark; with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h₂ : ∀ᶠ X:ℝ in atTop,exp (0.004*X)*lowMark X≤ exp (0.05*X):=by
  unfold lowMark; with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h₃ : ∀ᶠ X:ℝ in atTop,2*highMark X≤ exp (1100000*X):=by
  unfold highMark; with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have h₄ : ∀ᶠ X:ℝ in atTop,(amp 0.025 X:ℝ)≤ big 1100000 X:=by
  unfold amp; ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have h₅ : ∀ᶠ X:ℝ in atTop,big 0.002 X*dust 0.025 X≤ dust 0.0036 X:=by ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have h₆ : ∀ᶠ X:ℝ in atTop,
    (2+2*exp (0.00001*X))*(2*qM.fee (old X)*jx X)*dust 0.0036 X≤ dust 0.003 X:=by
  unfold qM.fee old jx qt.budget
  simp only [←mul_assoc (20:ℝ) 10000]
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,qts] with X h₁ h₂ h₃ h₄ h₅ h₆ h F hF
 have he:(expLen X:ℝ)≤ exp (0.004*X):=Nat.floor_le (exp_pos _).le
 exact ⟨(mul_le_mul_of_nonneg_right he (exp_pos _).le).trans h₁,
  (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans h₂,h₃,h₄,(h F hF).1,h₅,(h F hF).2,h₆⟩
namespace qo
variable (a₁:qo P F X)
def qfq (v:ℂ) (o:Fin a₁.r):=
 F.degree*expLen X < (excesses F (lowMark X) (a₁.chart.β o) v).card
structure Light (v:ℂ):Prop where
 few:(a₁.positive v).card≤ F.degree*expLen X
 low : ∀ o∈a₁.axes, ¬a₁.outlier o v
 special : ∀ o∈a₁.axes, ¬a₁.qfq v o
 squarefree : ¬a₁.squared v
lemma failed (hv : ¬a₁.Light v) :
  (F.degree*expLen X < (a₁.positive v).card ∨ a₁.squared v) ∨
  (∃ o∈a₁.axes,a₁.outlier o v ∨ a₁.qfq v o):=by
 by_contra! h
 exact hv ⟨h.1.1,fun o ho=>(h.2 o ho).1,fun o ho=>(h.2 o ho).2,h.1.2⟩
set_option maxHeartbeats 1800000 in
lemma qfN (hp:qhk F X) (hu:Small.jz P E w₁ (big 1100000 X))
  (he:D⊆E) (hh : ∀ s∈D, ¬a₁.Light (vec s)) :
  (D.card:ℝ)≤(2+2*exp (0.00001*X))*(toll w₁ X P.card*dust 0.0036 X):=by
 let C:=toll w₁ X P.card*dust 0.0036 X
 have hw:=qaF (X:=X) (n:=P.card) hu.weight
 have hc:0≤ C:=mul_nonneg hw (exp_pos _).le
 have hs:C+C+a₁.axes.card*(C+C)≤(2+2*exp (0.00001*X))*C:=by
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right a₁.qmx (add_nonneg hc hc))).trans_eq ?_
  ring
 refine le_trans ?_ hs
 refine qfn _ _ ?_ ?_ (fun s h=>a₁.failed (hh s h))
 ·intro B hb h
  refine qfn _ _ ?_ ?_ h
  · intro A ha h₀
    exact (a₁.qrN hu (ha.trans (hb.trans he)) hp.high h₀).trans
      (mul_le_mul_of_nonneg_left hp.tail hw)
  intro A ha h₀
  refine (a₁.qon hu (ha.trans (hb.trans he)) hp.two h₀).trans ?_
  rw [mul_assoc,mul_comm (dust _ _)]
  exact mul_le_mul_of_nonneg_left hp.squares hw
 intro B hb h
 refine qhX (fun s o=>a₁.outlier o (vec s) ∨ a₁.qfq (vec s) o) h ?_
 intro o ho A ha h₀
 refine qfn _ _ ?_ ?_ h₀
 ·intro V hv h₁
  exact (a₁.qok hu (hv.trans (ha.trans (hb.trans he))) ho hp.amp h₁).trans
    (mul_le_mul_of_nonneg_left hp.extremes hw)
 intro V hv h₁
 exact (a₁.qrO hu (hv.trans (ha.trans (hb.trans he))) (a₁.qeG.mp ho) hp.low h₁).trans
  (mul_le_mul_of_nonneg_left hp.tail hw)
abbrev passing (S₀:Finset (Place F.K)):=qM.clean a₁.ctx S₀
def safe (S₀:Finset (Place F.K)):=(a₁.passing S₀).filter fun s=>a₁.Light (vec s)
lemma qiZ:s∈a₁.safe S₀ ↔ s∈a₁.passing S₀∧a₁.Light (vec s):=mem_filter
lemma qcS:a₁.safe S₀⊆a₁.passing S₀:=filter_subset ..
end qo
set_option maxHeartbeats 1800000 in
lemma qra :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    ((a₁.passing S₀ \ a₁.safe S₀).card:ℝ)≤ dust 0.003 X*qs S₀*P.card^2:=by
 filter_upwards [qtr,vJ.eventually qM.qtH] with X hp hu P F a₁ S₀ hh
 have he:=hu a₁.ctx hh
 have hh':qM.highCost (old X)=big 1100000 X:=by
  unfold qM.highCost big old
  rw [show (110:ℝ)*(10000*X)=1100000*X by ring]
 change Small.jz P (a₁.passing S₀) (qM.fee (old X)*qs S₀)
  (qM.highCost (old X)) at he
 rw [hh'] at he
 have hk:=hp _ a₁.dim
 refine (a₁.qfN hk he (sdiff_subset:a₁.passing S₀ \ a₁.safe S₀⊆_) ?_).trans ?_
 ·intro s hs
  exact fun h=>(mem_sdiff.mp hs).2 (a₁.qiZ.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
 have hw:0≤ qs S₀:=(exp_pos _).le
 refine le_trans ?_ (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right hk.total hw) (sq_nonneg _))
 unfold toll old
 exact le_of_eq (by ring)
namespace qo
variable (a₁:qo P F X)
def freeze (x:ℂ):=
 (a₁.chart.label x,a₁.chart.lowPart (exp (0.05*X)) x)
lemma qiJ {H:AddSubgroup ℂ}
  (h : ∀ i∈a₁.axes,a₁.chart.β i∈H)
  (hx:x∈P) (hy:y∈P) (he:a₁.freeze x=a₁.freeze y) :
  x-y∈H:=by
 obtain ⟨hl,hu⟩:=Prod.mk.inj he
 have hd:x-y=form a₁.chart.β (a₁.chart.coeff x - a₁.chart.coeff y):=by
  rw [qat]
  exact (congrArg₂ (· - ·) (a₁.chart.value _ hx) (a₁.chart.value _ hy)).trans
    (by rw [hl,add_sub_add_left_eq_sub])
 rw [hd,form]
 apply H.sum_mem
 intro i _
 by_cases hi:i∈a₁.axes
 ·rw [←zsmul_eq_mul]
  exact H.zsmul_mem (h _ hi) _
 have he:(a₁.chart.M i:ℝ) < big 0.05 X:=lt_of_not_ge (mt a₁.qeG.mpr hi)
 have hh:=congrFun hu i
 simp only [Chart.lowPart,←show big 0.05 X=exp (exp (0.05*X)) by rfl,he,if_true] at hh
 simp [hh]
def sameIce (s:qf):=(a₁.freeze s.1,a₁.freeze s.2)
lemma qiL {q:qf} (hs:s∈P ×ˢ P) (hq:q∈P ×ˢ P)
  (he:a₁.sameIce s=a₁.sameIce q)
  (h : ∀ i∈a₁.axes, ¬ Extra F (a₁.chart.β i) (vec s) p₀) :
  rates F (vec q) p₀≤ rates F (vec s) p₀:=by
 let H:=qrk F p₀ (vec s)
 have hb : ∀ i∈a₁.axes,a₁.chart.β i∈H:=
  fun _ hi=>⟨a₁.qaV _,le_of_not_gt (h _ hi)⟩
 obtain ⟨hs₁,hs₂⟩:=mem_product.mp hs
 obtain ⟨hq₁,hq₂⟩:=mem_product.mp hq
 obtain ⟨h₁,h₂⟩:=Prod.mk.inj he
 have hx:=H.sub_mem (a₁.qiJ hb hs₂ hq₂ h₂) (a₁.qiJ hb hs₁ hq₁ h₁)
 have hy:vec s∈H:=⟨F.K.sub_mem (a₁.ctx.room.field hs₂) (a₁.ctx.room.field hs₁),le_rfl⟩
 have hz:=H.sub_mem hy hx
 rw [show vec s - (s.2 - q.2 - (s.1 - q.1))=vec q by unfold vec; ring] at hz
 exact hz.2
def iceCost:=big 0.00001 X*(5*big 0.05 X)^a₁.r
lemma qqk:((P.image (a₁.freeze)).card:ℝ)≤ a₁.iceCost:=by
 have hh:P.image (a₁.freeze)⊆a₁.chart.A ×ˢ sides (a₁.chart.frozen (exp (0.05*X))):=
  image_subset_iff.mpr fun x hx=>mem_product.mpr ⟨a₁.chart.mem _ hx,a₁.chart.qrE _ hx⟩
 refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
 rw [card_product,Nat.cast_mul]
 have hs:=a₁.chart.qrH (exp_pos (0.05*X)).le
 rw [Fintype.card_fin] at hs
 exact mul_le_mul a₁.cover hs (Nat.cast_nonneg _) (exp_pos _).le
def lowList (Z:ℝ) (v:ℂ):=
 (a₁.positive v).filter fun p=>log (qd p)≤ Z
def highList (v:ℂ):=
 (a₁.axes.biUnion fun i=>excesses F (lowMark X) (a₁.chart.β i) v).filter
  fun p=>log (qd p)≤ highMark X
def listed (Z:ℝ) (v:ℂ):=a₁.lowList Z v ∪ a₁.highList v
def marks (Z:ℝ) (v:ℂ):=(a₁.listed Z v).image fun p=>(p,qj.step F v p)
def digits:=(a₁.r+1)*(F.degree*quota X)
lemma qri (h:a₁.Light v):(a₁.listed Z v).card≤ a₁.digits:=by
 have hw:a₁.axes.card≤ a₁.r:=by simpa using card_le_univ a₁.axes
 have hl:expLen X≤ quota X:=by
  exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (exp_pos _).le).trans
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num:(0.004:ℝ)≤0.01)
      a₁.pos)).trans (Nat.le_ceil _)))
 unfold listed digits
 refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
 rw [add_mul,one_mul,add_comm (a₁.r*_)]
 refine (card_union_le ..).trans (Nat.add_le_add ((card_filter_le ..).trans h.few) ?_)
 refine (card_filter_le ..).trans (card_biUnion_le.trans ?_)
 refine (sum_le_sum (fun _ hi=>le_of_not_gt (h.special _ hi))).trans ?_
 rw [sum_const,smul_eq_mul]
 exact Nat.mul_le_mul_right _ hw
lemma qjB (hz:lowMark X≤ Z) (hp:p₀∈a₁.listed Z v) :
  log (prime p₀)≤ Z∧log (qd p₀)≤ highMark X:=by
 rcases mem_union.mp hp with h|h
 ·obtain ⟨ht,hl⟩:=mem_filter.mp h
  exact ⟨(Real.log_le_log (jG _) (qad _)).trans hl,
    (a₁.jr.mp (mem_filter.mp ht).1).2⟩
 obtain ⟨ht,hp⟩:=mem_filter.mp h
 obtain ⟨i,_,hi⟩:=mem_biUnion.mp ht
 exact ⟨(qjR.mp hi).1.trans hz,hp⟩
lemma qjA (h:a₁.Light v) (hp:p₀∈a₁.qI)
  (hu:log (qd p₀)≤ highMark X) (he:p₀ ∉ a₁.listed Z v) :
  ∀ i∈a₁.axes, ¬ Extra F (a₁.chart.β i) v p₀:=by
 intro i hi ht
 have hz:log (prime p₀)≤ lowMark X:=
  le_of_not_gt fun hh=>h.low i hi ⟨p₀,hp,hh,ht⟩
 exact he (mem_union_right _ (mem_filter.mpr
  ⟨mem_biUnion.mpr ⟨i,hi,qjR.mpr ⟨hz,ht⟩⟩,hu⟩))
lemma qjC (hv:v∈P-P) (hn:v≠0) (hp:p₀ ∉ a₁.qI)
  (hu:log (qd p₀)≤ highMark X) (hz:log (qd p₀)≤ Z)
  (he:p₀ ∉ a₁.listed Z v):qj.step F v p₀=0:=by
 have ht:=a₁.natural hv hn hp
 by_contra hh
 exact he (mem_union_left _ (mem_filter.mpr
  ⟨mem_filter.mpr ⟨a₁.jr.mpr ⟨hp,hu⟩,by omega⟩,hz⟩))
def record (Z:ℝ) (s:qf):=(a₁.sameIce s,a₁.marks Z (vec s))
def qbZ (Z:ℝ) (p:Place F.K):=p∈a₁.qI ∨ log (qd p)≤ Z
lemma good (hs:s∈a₁.safe S₀) :
  qF.Good a₁.ctx.room (exp (10*old X)) (exp (100*old X)) (exp (111*old X)) s:=
 (vd.mp (a₁.qcS hs)).1
lemma light (hs:s∈a₁.safe S₀):a₁.Light (vec s):=(a₁.qiZ.mp hs).2
set_option maxHeartbeats 1800000 in
lemma qkM (hs:s∈a₁.safe S₀) (hq:s'∈a₁.safe S₀)
  (he:a₁.record Z s=a₁.record Z s') (hu:log (qd p₀)≤ highMark X)
  (hp:a₁.qbZ Z p₀) :
  qj.step F (vec s) p₀=qj.step F (vec s') p₀:=by
 obtain ⟨hi,hm⟩:=Prod.mk.inj he
 have hh {v w:ℂ} (h:a₁.marks Z v=a₁.marks Z w) (hp:p₀∈a₁.listed Z v) :
    qj.step F v p₀=qj.step F w p₀:=by
  have ht:(p₀,qj.step F v p₀)∈a₁.marks Z v:=mem_image.mpr ⟨_,hp,rfl⟩
  rw [h] at ht
  obtain ⟨t,_,he⟩:=mem_image.mp ht
  obtain ⟨rfl,hs⟩:=Prod.mk.inj he
  exact hs.symm
 by_cases h₁:p₀∈a₁.listed Z (vec s)
 ·exact hh hm h₁
 by_cases h₂:p₀∈a₁.listed Z (vec s')
 ·exact (hh hm.symm h₂).symm
 have hx:=a₁.good hs
 have hy:=a₁.good hq
 have hx':=qev hx.mem
 have hy':=qev hy.mem
 by_cases ht:p₀∈a₁.qI
 ·rw [qcV (a₁.qdt hx') (a₁.qdt hy') hx.ne hy.ne]
  exact le_antisymm (a₁.qiL hy.mem hx.mem hi.symm (a₁.qjA (a₁.light hq) ht hu h₂))
    (a₁.qiL hx.mem hy.mem hi (a₁.qjA (a₁.light hs) ht hu h₁))
 have hz:=Or.resolve_left hp ht
 rw [a₁.qjC hx' hx.ne ht hu hz h₁,a₁.qjC hy' hy.ne ht hu hz h₂]
end qo
set_option maxHeartbeats 1800000 in
lemma qrc :
  ∀ᶠ X:ℝ in atTop, ∀ F:qb,
    4*exp (3*old X)^2+2*exp (111*old X)≤ vK F X:=by
 have he : ∀ᶠ X:ℝ in atTop,
    4*exp (3*old X)^2+2*exp (111*old X)≤ big 0.00001 X:=by
  unfold old
  simp only [←mul_assoc (3:ℝ) 10000,←mul_assoc (111:ℝ) 10000]
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [he] with X he F
 refine he.trans ?_
 have hd:(1:ℝ)≤ F.degree:=by exact_mod_cast F.qaR
 have hl:0≤ log 2:=Real.log_nonneg (by norm_num)
 unfold vK
 exact (le_add_of_nonneg_left hl).trans (le_mul_of_one_le_left
  (add_nonneg hl (jm ..).le) (by linarith))
lemma qbG (X:ℝ):exp (100*old X)=highMark X:=by
 rw [old,show (100:ℝ)*(10000*X)=1000000*X by ring]
namespace qo
variable (a₁:qo P F X)
lemma height (h:s∈a₁.safe S₀) (hp:log (qd p₀)≤ highMark X)
  (hl:4*exp (3*old X)^2+2*exp (111*old X)≤ vK F X) :
  |(qj.step F (vec s) p₀:ℝ)| ≤ vK F X:=by
 rw [←qbG] at hp
 obtain ⟨h₁,h₂⟩:=qM.qga (a₁.good h) hp
 apply abs_le.mpr
 constructor <;> linarith only [h₁,h₂,hl,exp_pos (111*old X),sq_nonneg (exp (3*old X))]
lemma qrU (h:s∈a₁.safe S₀) (hz:lowMark X≤ Z)
  (hl:4*exp (3*old X)^2+2*exp (111*old X)≤ vK F X) :
  a₁.marks Z (vec s)∈lists (qt.codes F Z X) a₁.digits:=by
 refine qdI (image_subset_iff.mpr fun p hp=>mem_product.mpr
  ⟨qaM.mpr (a₁.qjB hz hp).1,
    qcz (a₁.height h (a₁.qjB hz hp).2 hl)⟩)
  (card_image_le.trans (a₁.qri (a₁.light h)))
lemma qtT (hd:D⊆a₁.safe S₀) (hz:lowMark X≤ Z)
  (hl:4*exp (3*old X)^2+2*exp (111*old X)≤ vK F X) :
  ((D.image (a₁.record Z)).card:ℝ) ≤
    a₁.iceCost^2*(((qt.codes F Z X).card:ℝ)+1)^a₁.digits:=by
 let R:=P.image a₁.freeze
 have hh:D.image (a₁.record Z)⊆(R ×ˢ R) ×ˢ lists (qt.codes F Z X) a₁.digits:=by
  refine image_subset_iff.mpr fun p hp => ?_
  obtain ⟨hx,hy⟩:=mem_product.mp (a₁.good (hd hp)).mem
  exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,
    a₁.qrU (hd hp) hz hl⟩
 refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
 rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,←sq]
 exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) a₁.qqk _)
  (by exact_mod_cast qdH _ _) (Nat.cast_nonneg _) (sq_nonneg _)
end qo
set_option maxHeartbeats 1800000 in
lemma qkQ (ha:0.025≤ a) (hc:0.051 < d) (hd:a+0.012 < d) :
  ∀ᶠ X in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)} {D:Finset qf}, D⊆a₁.safe S₀ →
    ((D.image (a₁.record (exp (a*X)))).card:ℝ)≤ big d X:=by
 have ht : ∀ᶠ X in atTop,big 0.051 X*big (a+0.012) X≤ big d X:=
  by ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith));exact ⟨by linarith,by linarith,by linarith⟩
 filter_upwards [qrT a ha,qql,ht,qrc] with X hm hi he hl
 intro P F a₁ S₀ D hD
 have h₁:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha a₁.pos)
 refine (a₁.qtT hD h₁ (hl F)).trans ((mul_le_mul (hi a₁.r a₁.rank) ?_ (by positivity)
  (jm ..).le).trans he)
 exact (pow_le_pow_left₀ (by positivity) (qnF ..) _).trans (hm F a₁.dim a₁.r a₁.rank)
def returns (P:Finset ℂ) (u:ℂ):=(P-P).filter fun x=>x≠0∧u*x∈P-P
abbrev qaQ (P:Finset ℂ) (u:ℂ):ℝ:=(returns P u).card
lemma qpB {Γ:Finset qc} (hu : ∀ g∈Γ,g.u∈U) :
  (((Γ.sigma fun g=>(domain P g).offDiag).image feature).card:ℝ) ≤
    ∑ u∈U,qaQ P u:=by
 have h:(Γ.sigma fun g=>(domain P g).offDiag).image feature ⊆
    U.biUnion fun u=>({u}:Finset ℂ) ×ˢ returns P u:=by
  apply image_subset_iff.mpr
  rintro ⟨g,s⟩ ht
  obtain ⟨hg,hs⟩:=mem_sigma.mp ht
  obtain ⟨h₁,h₂,hn⟩:=mem_offDiag.mp hs
  obtain ⟨hx,hx'⟩:=jE.mp h₁
  obtain ⟨hy,hy'⟩:=jE.mp h₂
  refine mem_biUnion.mpr ⟨g.u,hu _ hg,mem_product.mpr ⟨mem_singleton_self _,
    mem_filter.mpr ⟨sub_mem_sub hy hx,sub_ne_zero.mpr hn.symm,?_⟩⟩⟩
  change g.u*vec s∈P-P
  rw [show g.u*vec s=g.act s.2 - g.act s.1 by unfold vec qc.act; ring]
  exact sub_mem_sub hy' hx'
 refine (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans ?_
 simp [qaQ]
lemma qoR {Γ:Finset qc} (hu : ∀ g∈Γ,g.u∈U)
  (ht : ∀ g∈Γ,2≤ qc.mass P g) :
  ∑ g∈Γ,qc.mass P g^2≤2*(∑ u∈U,qaQ P u)*(P.card:ℝ)^2:=by
 have hh:=qfk (V₀:=fun g=>(domain P g).offDiag)
  (fun _ _ _ hs=>(mem_offDiag.mp hs).1) (qpB hu)
 rw [mul_assoc 2]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hh zero_le_two)
 rw [Finset.mul_sum]
 refine sum_le_sum fun g hg => ?_
 have hm:=ht _ hg
 unfold qc.mass qc.k at hm ⊢
 have hn:2≤(domain P g).card:=by exact_mod_cast hm
 rw [offDiag_card,Nat.cast_sub (Nat.le_mul_of_pos_left _ (by omega)),Nat.cast_mul]
 nlinarith only [hm]
set_option maxHeartbeats 1800000 in
lemma qnR (hu:Small.jz P D w₁ r₁)
  (hs:S⊆qc.all P) (hd : ∀ c∈S,c.1∈D) :
  (S.card:ℝ)≤ w₁*(2*(∑ u∈S.image rotation,qaQ P u) +
    (S.image rotation).card/r₁*P.card)*(P.card:ℝ)^2:=by
 let Γ:=S.image ofPair
 have ht : ∀ g∈Γ,g.u∈S.image rotation∧2≤ qc.mass P g:=by
  intro g hg
  obtain ⟨c,hc,rfl⟩:=mem_image.mp hg
  exact ⟨mem_image_of_mem rotation hc,qfR (hs hc)⟩
 have he:=qdq (V₀:=fun g=>domain P g ×ˢ domain P g)
  hs hd (fun c h=>mem_product.mpr ⟨(vz (hs h)).1,(vA (hs h)).1⟩)
 have hf (g:qc):qz.hits D (domain P g ×ˢ domain P g) ≤
    w₁*(qc.mass P g^2+(P.card:ℝ)/r₁*qc.mass P g):=by
  refine (hu.square _ (qbC P g) _ inter_subset_left inter_subset_right).trans ?_
  unfold qc.mass qc.k
  exact le_of_eq (by ring)
 refine he.trans ((sum_le_sum fun g _=>hf g).trans ?_)
 simp only [←mul_sum,sum_add_distrib]
 have h₁:=qoR (fun g hg=>(ht g hg).1) (fun g hg=>(ht g hg).2)
 have h₂:=qcB P (fun g hg=>(ht g hg).1)
 refine (mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
  (div_nonneg (Nat.cast_nonneg _) hu.positive.le))) hu.weight).trans_eq ?_
 ring
abbrev qap (P:Finset ℂ) (F:qb) (E:Finset qf):=
 qU E (shade P F)
set_option maxHeartbeats 1800000 in
lemma qnk :
  ∀ᶠ t:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (ctx:jU P F t)
    {S₀:Finset (Place F.K)}, Half F (Main P F t) S₀ →
    Small.jz P (qM.clean ctx S₀) (qM.fee t*qs S₀) (big 116 t) ∧
    (((qap P F (qM.clean ctx S₀)).image rotation).card:ℝ)≤ big 115 t:=by
 have he : ∀ᶠ t:ℝ in atTop,3*exp (116*t)≤ exp (120*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [vN,he,qtM,eventually_ge_atTop (0:ℝ)]
  with t sc ht hc hp P F ctx S₀ hh
 have h:=sc P ctx.space
 constructor
 ·refine qM.qju ctx.room h.ample h.high (qbF (qaE _ _ _) hh)
    (qM.qeS ..) (qM.qhI ..) (one_le_exp_iff.mpr
      (by positivity:0≤20*t)) (jm ..) ?_
  rw [big,exp_le_exp,←exp_add,show 20*t+100*t=120*t by ring]
  linarith
 refine (qtN (rm:=ctx.room) h ctx.nonreal hh).trans ?_
 apply le_of_mul_le_mul_left _ (exp_pos (18-exp (115*t)/2))
 refine (hc F ctx.deg).trans ?_
 rw [big,←exp_add,one_le_exp_iff]
 linarith [exp_pos (115*t)]
def qbY (P:Finset ℂ) (X:ℝ) (S:Finset qn):=
 (∑ u∈S.image rotation,qaQ P u)≤ dust 0.15 X*P.card
set_option maxHeartbeats 1800000 in
lemma qup :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    ∀ {S:Finset qn}, S⊆qap P F (a₁.safe S₀)→ qbY P X S →
      (S.card:ℝ)≤ dust 0.1 X*qs S₀*(P.card:ℝ)^3:=by
 have hr : ∀ᶠ X:ℝ in atTop,big 115 (old X)/big 116 (old X)≤ dust 0.15 X:=by
  unfold big old
  simp only [←mul_assoc (115:ℝ) 10000,←mul_assoc (116:ℝ) 10000]
  change ∀ᶠ X:ℝ in atTop,big (115*10000) X/big (116*10000) X≤ dust 0.15 X
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have hc : ∀ᶠ X:ℝ in atTop,3*qM.fee (old X)*dust 0.15 X≤ dust 0.1 X:=by
  unfold qM.fee old
  simp only [←mul_assoc (20:ℝ) 10000]
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [vJ.eventually qnk,hr,hc] with X h hr hc P F a₁ S₀ ht S hs hn
 obtain ⟨hu,hh⟩:=h a₁.ctx ht
 have hb:=hs.trans (qck a₁.qcS (shade P F))
 have hs':S⊆qc.all P:=hb.trans qcF
 have hl:((S.image rotation).card:ℝ)/big 116 (old X)≤ dust 0.15 X:=
  (div_le_div_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (image_mono _ hb))).trans hh)
    (jm ..).le).trans hr
 have hw:0≤ qs S₀:=(exp_pos _).le
 refine (qnR hu hs' (fun c h=>(qH.mp (hb h)).1)).trans ?_
 have hm:=add_le_add (mul_le_mul_of_nonneg_left hn (show (0:ℝ)≤2 by norm_num))
  (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg P.card))
 refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hu.weight)
  (sq_nonneg (P.card:ℝ))).trans ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) (by positivity))
 exact le_of_eq (by ring)
lemma qjo :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (_a:qo P F X),
    big 9 X < (P.card:ℝ):=by
 have hg : ∀ᶠ X:ℝ in atTop,log 2+exp (9*X) < exp (10000000000000000*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [hg] with X hx P F a₁
 have he:=a₁.ctx.space
 rw [old,show (1000000000000:ℝ)*(10000*X)=10000000000000000*X by ring] at he
 have hp:=a₁.ctx.npos
 unfold L at he
 rw [log_mul (by norm_num) hp.ne'] at he
 exact (exp_lt_exp.mpr (show exp (9*X) < log P.card by linarith)).trans_eq (exp_log hp)
lemma qrv :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X),
    ∃ i,exp (exp (2*X)/4)≤(a₁.chart.M i:ℝ):=by
 filter_upwards [qjo,quV (by norm_num:(0:ℝ)<2)
  (by norm_num:(0.00001:ℝ)+2<9)] with X hn hs P F a₁
 obtain ⟨o,ho⟩:=a₁.tojJ.wide (exp_pos _).le (exp_pos _).le (hs.trans (hn a₁))
 exact ⟨o,(exp_le_exp.mpr (div_le_self (exp_pos _).le (by norm_num))).trans ho⟩
set_option maxHeartbeats 1800000 in
lemma qwd :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (_a:qo P F X)
    {S:Finset qn}, S⊆qc.all P→ qbw X S →
    (∀ c∈S, ¬qm F (rotation c) (exp (2*X)))→ qbY P X S:=by
 have he : ∀ᶠ X:ℝ in atTop,10≤ exp (2*X):=by with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 have ht : ∀ᶠ X:ℝ in atTop,
    4*(exp (1.1*X)+53*exp (0.00001*X)+exp (0.15*X))≤ exp (2*X):=by
  with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [qrv,he,ht] with X hl he ht P F a₁ S hs hn hh
 obtain ⟨o,ho⟩:=hl a₁
 have hm:big 1.1 X*exp (53*exp (0.00001*X)-exp (2*X)/4)≤ dust 0.15 X:=by
  unfold big dust; rw [←exp_add,exp_le_exp]; linarith
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg P.card))
 rw [mul_assoc]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
 rw [←nsmul_eq_mul,←sum_const]
 refine sum_le_sum ?_
 intro u hu
 obtain ⟨c,hc,rfl⟩:=mem_image.mp hu
 have hi : ∀ x∈returns P (rotation c),rotation c*x+0∈P-P:=fun x hx=>by
  rw [add_zero]; exact (mem_filter.mp hx).2.2
 have hd:=qff a₁.small (qeR a₁.chart o) (filter_subset ..) hi
  (qaP a₁.ctx.room (hs hc)) (qW (qc.unit (hs hc))) he ho (hh c hc)
 exact hd.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
  (by linarith only [a₁.doubling])) (Nat.cast_nonneg _))
namespace qo
variable (a₁:qo P F X)
abbrev pairs (S₀:Finset (Place F.K)):=qap P F (a₁.safe S₀)
lemma vL:a₁.pairs S₀⊆qc.all P:=qlb (fun _ h=>a₁.good h)
lemma qbd (hc:c∈a₁.pairs S₀):c.1∈a₁.safe S₀:=(qH.mp hc).1
lemma qaC (hc:c∈a₁.pairs S₀):c.2∈a₁.safe S₀:=(qH.mp hc).2.1
lemma qqi (h:Scale P (exp (3*old X)) (exp (10*old X)) (exp (100*old X)) (exp (111*old X))) (ht:Half F (Main P F (old X)) S₀)
  (hc:c∈a₁.pairs S₀) (hp:highMark X < log (qd p₀)) :
  qj.step F (rotation c) p₀=0:=by
 rw [vU a₁.ctx.room (a₁.vL hc)]
 rw [←qbG] at hp
 exact sub_eq_zero.mpr (qfB h a₁.ctx.nonreal ht
  (a₁.qcS (a₁.qbd hc)) (a₁.qcS (a₁.qaC hc))
  (qH.mp hc).2.2 hp).symm
def duo (Z:ℝ) (c:qn):=(a₁.record Z c.1,a₁.record Z c.2)
def tag (Z:ℝ) (c:qn):=(a₁.duo Z c,flags F (rotation c))
lemma qil (hs:S⊆a₁.pairs S₀)
  (hh:(((a₁.safe S₀).image (a₁.record Z)).card:ℝ)≤ C) :
  ((S.image (a₁.duo Z)).card:ℝ)≤ C^2:=by
 let R:=(a₁.safe S₀).image (a₁.record Z)
 have hi:S.image (a₁.duo Z)⊆R ×ˢ R:=image_subset_iff.mpr fun c hc =>
  mem_product.mpr ⟨mem_image_of_mem _ (a₁.qbd (hs hc)),mem_image_of_mem _ (a₁.qaC (hs hc))⟩
 refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
 rw [card_product,Nat.cast_mul,←sq]
 exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _
lemma qpH (hs:S⊆a₁.pairs S₀) :
  (((S.image rotation).image (flags F)).card:ℝ) ≤
    (2*(exp (10*old X)+2+3)+1)^F.degree:=by
 refine qiG (b:=0) (by positivity) ?_
 intro u hu σ
 obtain ⟨c,hc,rfl⟩:=mem_image.mp hu
 rw [sub_zero]
 exact qjF (a₁.good (a₁.qbd (hs hc))) (a₁.good (a₁.qaC (hs hc))) _
lemma qwc (hs:S⊆a₁.pairs S₀)
  (hh:(((a₁.safe S₀).image (a₁.record Z)).card:ℝ)≤ C) :
  ((S.image (a₁.tag Z)).card:ℝ)≤ C^2*(2*(exp (10*old X)+2+3)+1)^F.degree:=by
 have hi:S.image (a₁.tag Z)⊆(S.image (a₁.duo Z)) ×ˢ ((S.image rotation).image (flags F)):=
  image_subset_iff.mpr fun c hc=>mem_product.mpr ⟨mem_image_of_mem _ hc,
    mem_image_of_mem _ (mem_image_of_mem _ hc)⟩
 refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
 rw [card_product,Nat.cast_mul]
 exact mul_le_mul (a₁.qil hs hh) (a₁.qpH hs) (Nat.cast_nonneg _) (sq_nonneg _)
lemma qim (hc:c∈a₁.pairs S₀) (hc':c'∈a₁.pairs S₀)
  (he:a₁.duo Z c=a₁.duo Z c') (hu:log (qd p₀)≤ highMark X) (hp:a₁.qbZ Z p₀) :
  qj.step F (rotation c) p₀=qj.step F (rotation c') p₀:=by
 obtain ⟨hl,hr⟩:=Prod.mk.inj he
 rw [vU a₁.ctx.room (a₁.vL hc),vU a₁.ctx.room (a₁.vL hc'),
  a₁.qkM (a₁.qbd hc) (a₁.qbd hc') hl hu hp,
  a₁.qkM (a₁.qaC hc) (a₁.qaC hc') hr hu hp]
lemma angle (hc:c∈a₁.pairs S₀):qhl.Angle F (rotation c):=
 ⟨qaP a₁.ctx.room (a₁.vL hc),qc.unit (a₁.vL hc),a₁.ctx.nonreal⟩
lemma qoX (hc:c∈a₁.pairs S₀) (hc':c'∈a₁.pairs S₀)
  (he:a₁.duo (lowMark X) c=a₁.duo (lowMark X) c') :
  early F (exp (0.012*X)) (rotation c)=early F (exp (0.012*X)) (rotation c'):=by
 funext p
 unfold early
 split
 next hp =>
  have hd:log (qd p)≤ lowMark X:=by
    refine (qkD p).trans ((mul_le_mul a₁.dim
      ((log_le_iff_le_exp (jG p)).mpr hp)
      (log_nonneg (by exact_mod_cast (natPrime p).one_le:(1:ℝ)≤ prime p)) (exp_pos _).le).trans ?_)
    rw [←exp_add,lowMark,exp_le_exp]
    linarith [a₁.pos]
  exact (qcV (a₁.angle hc).field (a₁.angle hc').field (qW (a₁.angle hc).unit)
    (qW (a₁.angle hc').unit)).mp (a₁.qim hc hc' he (hd.trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos))) (Or.inr hd))
 rfl
end qo
def Short (P:Finset ℂ) (F:qb) (X:ℝ) (E:Finset qf):=
 ∃ S⊆qap P F E,qbw X S∧qbY P X (qap P F E \ S)
abbrev factor (X:ℝ):=exp (2000000*X)
set_option maxHeartbeats 1800000 in
lemma qoY :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)} {S:Finset qn}, S⊆a₁.pairs S₀ →
    (∀ c∈S,qm F (rotation c) (exp (2*X)))→ qK.jV P S F X:=by
 have he : ∀ᶠ X:ℝ in atTop,big 0.07 X^2+1≤ big 0.11 X:=by ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qkQ (a:=0.025) (d:=0.07) le_rfl (by norm_num) (by norm_num),
  he] with X hl he P F a₁ S₀ S hs hh
 have hd:=a₁.dim.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
  (by norm_num:(0.00001:ℝ)≤0.001) a₁.pos))
 refine ⟨hd,hs.trans a₁.vL,hh,le_trans (add_le_add ?_ le_rfl) he⟩
 exact qM.qie (fun _ hc _ hc' he=>a₁.qoX (hs hc) (hs hc') he)
  (a₁.qil hs (hl a₁ (Subset.refl _)))
set_option maxHeartbeats 1800000 in
lemma qnL :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    ∀ {E:Finset qf} {ω:ℝ}, E⊆a₁.safe S₀→ qs S₀≤ factor X*ω →
    Short P F X E → ∃ S,qK.jV P S F X∧qK.qaJ P S E ω X:=by
 have he : ∀ᶠ X:ℝ in atTop,2*factor X*dust 0.1 X≤1:=by
  have h : ∀ᶠ X:ℝ in atTop,2*factor X*dust 0.1 X≤ dust 0.01 X:=by
    unfold factor; ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
  exact h.mono fun _ h=>h.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
 have hc : ∀ᶠ X:ℝ in atTop,qee≤ exp (0.04*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [vJ.eventually vN,qup,qwd,qoY,he,hc]
  with X ha hr ht hi he hc P F a₁ S₀ hh E ω hE hw hs
 have hp:0 < ω:=pos_of_mul_pos_right ((jl S₀).trans_le hw) (exp_pos _).le
 obtain ⟨S,hS,hl,hn⟩:=hs
 let A:=S.filter fun c=>qm F (rotation c) (exp (2*X))
 have hA:A⊆S:=filter_subset ..
 have h₁:qap P F E⊆a₁.pairs S₀:=qck hE _
 have h₂:S⊆a₁.pairs S₀:=hS.trans h₁
 refine ⟨A,hi a₁ (hA.trans h₂) (fun _ h=>(mem_filter.mp h).2),
  qmT (shade P F) ?_ ?_ hp.le⟩
 ·exact (quN (ha P a₁.ctx.space) a₁.ctx.nonreal (fun _ h=>a₁.good (hE h))).trans
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
 have h₃:=hr a₁ hh (sdiff_subset.trans h₁) hn
 have h₄:qbY P X (S \ A):=by
  refine ht a₁ (sdiff_subset.trans (h₂.trans a₁.vL)) (hl.mono sdiff_subset) ?_
  exact fun _ h ht=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,ht⟩)
 have h₅:=hr a₁ hh (sdiff_subset.trans h₂) h₄
 have h₆:qap P F E \ A⊆(qap P F E \ S) ∪ (S \ A):=by
  intro c h
  obtain ⟨hx,hy⟩:=mem_sdiff.mp h
  by_cases hz:c∈S
  ·exact mem_union_right _ (mem_sdiff.mpr ⟨hz,hy⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hz⟩)
 refine (Nat.cast_le.mpr ((card_le_card h₆).trans (card_union_le ..))).trans ?_
 rw [Nat.cast_add]
 refine (add_le_add h₃ h₅).trans ?_
 have hv:=(mul_le_mul_of_nonneg_right he hp.le).trans
  ((one_mul ω).le.trans (le_mul_of_one_le_right hp.le (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num:(0:ℝ)≤0.22) a₁.pos))))
 have hk:=mul_le_mul_of_nonneg_left hw (exp_pos (-exp (0.1*X))).le
 rw [←two_mul,←mul_assoc 2]
 refine mul_le_mul_of_nonneg_right ?_ (by positivity)
 unfold dust at *
 linarith only [hk,hv]
def qdf (P:Finset ℂ) (D:Finset qf) (ω X:ℝ):=
 qK.coarse P D ω 4 X∧qz.Lower P D ω (1/4) (qK.error X*qK.error X)
structure qcb (a₁:qo P F X) (S₀:Finset (Place F.K))
  (D:Finset qf) (ω:ℝ):Prop where
 base:D⊆pass F S₀ P
 positive:0 < ω
 rate:qs S₀≤ factor X*ω
 ample:exp (0.4*X)≤ω * √(L P.card)
 tests:qdf P D ω X
 list:Short P F X (D ∩ a₁.safe S₀)
lemma qle (hu:qz.Upper P E w₁ C ε) (hd:D⊆E)
  (hw:0≤ω) (hc:0≤ C) (he:0≤ε) (hf:w₁≤ K*ω) (hc':K*C≤ a) (he':K*ε≤ b) :
  qz.Upper P D ω a b:=by
 intro A hA B hB
 have hh:qz.hits D (A ×ˢ B)≤ qz.hits E (A ×ˢ B):=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter hd Subset.rfl))
 refine hh.trans ((hu _ hA _ hB).trans ((mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_))
 rw [mul_comm K ω,mul_assoc ω,mul_add K]
 refine mul_le_mul_of_nonneg_left ?_ hw
 rw [←mul_assoc K,←mul_assoc K,←mul_assoc K (ε*_ ),←mul_assoc K ε]
 exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'
  (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _)) (by positivity))
set_option maxHeartbeats 1800000 in
lemma qpD :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    ∀ {D:Finset qf} {ω:ℝ}, qcb a₁ S₀ D ω→ qK.fine P D ω X:=by
 have hc : ∀ᶠ X:ℝ in atTop,factor X*2≤ big 0.11 X:=by unfold factor; ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have he : ∀ᶠ X:ℝ in atTop,
    3*(2000000*X+exp (20*X))≤ exp (1000000*X):=by with_reducible ((first|apply pRa|apply pRb|apply Rate.subpower);(repeat' first|assumption|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi);all_goals (try norm_num);all_goals try linarith)
 filter_upwards [vJ.eventually vN,hc,he] with X ha hc he P F a₁ S₀ ht D ω h
 have sc:=(ha P a₁.ctx.space)
 exact qle (Room.bounds (rm:=a₁.ctx.room) sc.ample sc.high
  (qbF (qaE _ _ _) ht)).1 h.base h.positive.le (by norm_num)
    (exp_pos _).le h.rate hc (by
      rw [qbG,highMark,factor,←exp_add,exp_le_exp]; linarith)
set_option maxHeartbeats 1800000 in
lemma qry :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    ∀ {D:Finset qf} {ω:ℝ}, qcb a₁ S₀ D ω →
      (D.card:ℝ)≤(D ∩ a₁.safe S₀).card+ω*exp (-0.04*X)*P.card^2:=by
 have he : ∀ᶠ X:ℝ in atTop,5*exp (0.003*X)≤ exp (100000*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have hf : ∀ᶠ X:ℝ in atTop,2*factor X*dust 0.003 X≤ dust 0.001 X:=by
  unfold factor; ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [vJ.eventually vN,he,hf,qoV (by norm_num :
  (0:ℝ)<0.001) 0.04,qra] with X ha he hf hd hl P F a₁ S₀ ht D ω h
 have hm:=(hf.trans hd)
 have hr:exp (-exp (10*old X)/5)≤ dust 0.003 X:=by
  rw [old,show (10:ℝ)*(10000*X)=100000*X by ring,dust,exp_le_exp]; linarith
 have hs:=(cleanup a₁.ctx.room (ha P a₁.ctx.space) (qbF (qaE _ _ _) ht)).trans
  (mul_le_mul_of_nonneg_left hr (mul_nonneg (jl _).le (sq_nonneg _)))
 have hx:=hl a₁ ht
 have hu:D \ a₁.safe S₀⊆(pass F S₀ P \ a₁.passing S₀) ∪ (a₁.passing S₀ \ a₁.safe S₀):=by
  intro s hs
  obtain ⟨h₁,h₂⟩:=mem_sdiff.mp hs
  by_cases h₃:s∈a₁.passing S₀
  ·exact mem_union_right _ (mem_sdiff.mpr ⟨h₃,h₂⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨h.base h₁,h₃⟩)
 rw [←card_sdiff_add_card_inter D (a₁.safe S₀),Nat.cast_add,add_comm]
 refine add_le_add le_rfl ((Nat.cast_le.mpr
  ((card_le_card hu).trans (card_union_le ..))).trans ?_)
 rw [Nat.cast_add]
 refine (add_le_add hs hx).trans ?_
 have hm':=mul_le_mul_of_nonneg_left hm h.positive.le
 have hr':=mul_le_mul_of_nonneg_right h.rate (show 0≤ dust 0.003 X from (exp_pos _).le)
 have hj:2*qs S₀*dust 0.003 X≤ω*exp (-0.04*X):=by linarith only [hm',hr']
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
 exact le_of_eq (by ring)
def qez (P:Finset ℂ) (F:qb) (X:ℝ):=
 big 9 X < (P.card:ℝ) ∧ ∃ (w:ℝ) (D E:Finset qf) (S:Finset qn),
 0<w∧exp (0.4*X)≤ w*√(L P.card)∧D⊆P ×ˢ P∧E⊆D ∧
 qdf P D w X∧qK.fine P D w X∧qK.jV P S F X ∧
 qK.qaJ P S E w X∧(D.card:ℝ)≤ E.card+w*exp (-0.04*X)*(P.card:ℝ)^2
lemma qjT :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    ∀ {D:Finset qf} {ω:ℝ}, qcb a₁ S₀ D ω →
      qez P F X:=by
 filter_upwards [qjo,qpD,qry,qnL]
  with X hn hf hl hc P F a₁ S₀ ht D ω h
 obtain ⟨S,hs,hs'⟩:=hc a₁ ht inter_subset_right h.rate h.list
 exact ⟨hn a₁,ω,D,D ∩ a₁.safe S₀,S,h.positive,h.ample,h.base.trans (qsU ..),
  inter_subset_left,h.tests,hf a₁ ht h,hs,hs',hl a₁ ht h⟩
set_option maxHeartbeats 1800000 in
lemma qqh :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    Short P F X (a₁.safe S₀)→ qcb a₁ S₀ (pass F S₀ P) (qs S₀):=by
 have he : ∀ᶠ X:ℝ in atTop,6*exp (0.27*X)≤ exp (1000000*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [vJ.eventually vN,he] with X ha he P F a₁ S₀ ht h
 have sc:=(ha P a₁.ctx.space)
 have hl:exp (100*old X)≤ L P.card:=
  sc.log_cap.trans (div_le_self a₁.ctx.Lpos.le (by norm_num))
 have hp:=a₁.large
 have hd:=qiR (a₁.ctx.room.interval sc.high (qaE _ _ _)) hl ht
 rw [log_exp,old] at hd
 have hw:=jl S₀
 refine ⟨Subset.rfl,hw,le_mul_of_one_le_left hw.le (one_le_exp_iff.mpr (by linarith)),
  le_trans (exp_le_exp.mpr (by linarith)) hd,?_,?_⟩
 ·have hh:=Room.bounds (rm:=a₁.ctx.room) sc.ample sc.high (qbF (qaE _ _ _) ht)
  have he':exp (-exp (100*old X)/3)≤ qK.error X*qK.error X:=by
    rw [qbG,highMark,qK.error,←exp_add,exp_le_exp]; linarith
  refine ⟨qle (K:=1) hh.1 Subset.rfl hw.le (by norm_num) (exp_pos _).le
    (by rw [one_mul]) (by norm_num) (by rw [one_mul]; exact he'),?_⟩
  intro A hA B hB
  refine le_trans ?_ ((hh.2 A hA B hB).trans ?_)
  ·gcongr; norm_num
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _)) (by positivity)) hw.le)
 rw [inter_eq_right.mpr (a₁.qcS.trans (qM.qeS ..))]
 exact h
namespace qo
variable (a₁:qo P F X)
def baseSet (Z:ℝ):=(qF.below F.K (highMark X)).filter (a₁.qbZ Z)
def jY (Z:ℝ) (u:ℂ):=qbe (a₁.baseSet Z) (plus F u)
def code (Z:ℝ) (u:ℂ):=(a₁.jY Z u,flags F u)
def jt (Z:ℝ) (u:ℂ):=
 a₁.ordinary.filter fun p=>Z < log (qd p)∧1≤ qj.step F u p
lemma qdC:p₀∈a₁.baseSet Z ↔ log (qd p₀)≤ highMark X∧a₁.qbZ Z p₀:=by
 rw [baseSet,mem_filter,qF.vT]
lemma qav:p₀∈a₁.jt Z u ↔ p₀∈a₁.ordinary ∧
  Z < log (qd p₀)∧1≤ qj.step F u p₀:=mem_filter
lemma qnE (hc:c∈a₁.pairs S₀) (hc':c'∈a₁.pairs S₀)
  (he:a₁.tag Z c=a₁.tag Z c') :
  a₁.code Z (rotation c)=a₁.code Z (rotation c'):=by
 obtain ⟨hl,hr⟩:=Prod.mk.inj he
 refine Prod.ext ?_ hr
 change a₁.jY Z (rotation c)=a₁.jY Z (rotation c')
 apply Subtype.ext
 refine qkg (nonZeroDivisors.ne_zero (a₁.jY _ _).property)
  (nonZeroDivisors.ne_zero (a₁.jY _ _).property) (fun p => ?_)
 rw [jY,jY,qdU,qdU]
 split
 next hp =>
  have h:=a₁.qdC.mp hp
  rw [plus,plus,a₁.qim hc hc' hl h.1 h.2]
 rfl
lemma qnD (hs:S⊆a₁.pairs S₀)
  (hh:(((a₁.safe S₀).image (a₁.record Z)).card:ℝ)≤ C) :
  (((S.image rotation).image (a₁.code Z)).card:ℝ)≤ C^2*(2*(exp (10*old X)+2+3)+1)^F.degree:=by
 rw [image_image]
 exact qM.qie (fun _ hc _ hc' he=>a₁.qnE (hs hc) (hs hc') he)
  (a₁.qwc hs hh)
lemma ordered (hc:c∈a₁.pairs S₀) (hp:p₀∈a₁.ordinary) :
  qj.step F (rotation c) p₀≤ qj.step F (vec c.2) p₀:=by
 have h:=a₁.good (a₁.qbd hc)
 rw [vU a₁.ctx.room (a₁.vL hc)]
 exact sub_le_self _ (a₁.natural (qev h.mem) h.ne (a₁.jr.mp hp).1)
lemma single (hc:c∈a₁.pairs S₀) (hp:p₀∈a₁.ordinary)
  (hz:exp (0.1*X) < log (qd p₀)) :
  qj.step F (rotation c) p₀≤1:=by
 refine (a₁.ordered hc hp).trans ?_
 exact Int.lt_add_one_iff.mp (lt_of_not_ge fun h =>
  (a₁.light (a₁.qaC hc)).squarefree ⟨p₀,hp,hz,h⟩)
set_option maxHeartbeats 1800000 in
lemma qgz (ha:Scale P (exp (3*old X)) (exp (10*old X)) (exp (100*old X)) (exp (111*old X))) (ht:Half F (Main P F (old X)) S₀)
  (hc:c∈a₁.pairs S₀) (hz:exp (0.1*X)≤ Z) :
  qN (a₁.jY Z (rotation c)).val (rotation c) (a₁.jt Z (rotation c)):=by
 have hu:=a₁.angle hc
 refine ⟨hu.field,hu.unit,nonZeroDivisors.ne_zero (a₁.jY _ _).property,fun p => ?_⟩
 rw [jY,qdU,bit]
 by_cases h:log (qd p)≤ highMark X
 ·by_cases he:a₁.qbZ Z p
  · have hn:p ∉ a₁.jt Z (rotation c):=by
      intro hp
      have hr:=a₁.qav.mp hp
      exact he.elim (a₁.jr.mp hr.1).1 (not_le.mpr hr.2.1)
    rw [if_pos (a₁.qdC.mpr ⟨h,he⟩),if_neg hn,add_zero]
  have h₁:=a₁.jr.mpr ⟨fun hh=>he (.inl hh),h⟩
  have h₂:Z < log (qd p):=lt_of_not_ge fun hh=>he (.inr hh)
  have hh:=a₁.single hc h₁ (hz.trans_lt h₂)
  rw [if_neg (show p ∉ a₁.baseSet Z from fun hp=>he (a₁.qdC.mp hp).2),zero_add,plus]
  simp only [a₁.qav,h₁,h₂,true_and]
  split <;> omega
 have he:=a₁.qqi ha ht hc (lt_of_not_ge h)
 rw [if_neg (show p ∉ a₁.baseSet Z from fun hp=>h (a₁.qdC.mp hp).1),
  if_neg (show p ∉ a₁.jt Z (rotation c) from fun hp =>
    h (a₁.jr.mp (a₁.qav.mp hp).1).2),plus,he]
 simp
lemma qlP (Z:ℝ) (hc:c∈a₁.pairs S₀) :
  (a₁.jt Z (rotation c)).card≤ F.degree*expLen X:=by
 refine le_trans (card_le_card ?_) (a₁.light (a₁.qaC hc)).few
 intro p hp
 obtain ⟨h,_,hl⟩:=a₁.qav.mp hp
 exact mem_filter.mpr ⟨h,hl.trans (a₁.ordered hc h)⟩
lemma qlQ (Z:ℝ) (hc:c∈a₁.pairs S₀) :
  price (a₁.jt Z (rotation c))≤ exp (0.005*X)*highMark X:=by
 refine (qkc (fun _ h=>(a₁.jr.mp (a₁.qav.mp h).1).2)).trans
  (mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (a₁.qlP _ hc)) ?_) (exp_pos _).le)
 rw [Nat.cast_mul]
 refine (mul_le_mul a₁.dim (qjt X) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
 rw [←exp_add,exp_le_exp]
 linarith [a₁.pos]
end qo
set_option maxHeartbeats 1800000 in
lemma qiF :
  ∀ᶠ X:ℝ in atTop, ∀ d:ℕ,(d:ℝ)≤ exp (0.00001*X) →
    (2*(exp (10*old X)+2+3)+1)^d≤ big 0.001 X ∧
    (2*exp 1+1)^d≤ big 0.001 X:=by
 apply qai (by norm_num)
 intro f hf
 have h : ∀ᶠ X:ℝ in atTop,(2*(exp (100000*X)+2+3)+1)^(f X)≤ big 0.001 X:=by
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [h,eventually_ge_atTop 1] with X hx ht
 rw [old,show (10:ℝ)*(10000*X)=100000*X by ring]
 refine ⟨hx,le_trans ?_ hx⟩
 apply pow_le_pow_left₀ (by positivity)
 linarith only [exp_le_exp.mpr (by linarith:(1:ℝ)≤100000*X)]
set_option maxHeartbeats 1800000 in
lemma qhO (ha:0.025≤ a) (hc:0.051 < d) (hd:a+0.012 < d) (he:d < b) :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)} {S:Finset qn}, S⊆a₁.pairs S₀ →
    (((S.image rotation).image (a₁.code (exp (a*X)))).card:ℝ)≤ big b X:=by
 have h : ∀ᶠ X:ℝ in atTop,big d X^2*big 0.001 X≤ big b X:=by
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith));exact ⟨⟨by linarith,he⟩,by linarith⟩
 filter_upwards [qkQ ha hc hd,qiF,h] with X hl hf ht P F a₁ S₀ S hs
 exact (a₁.qnD hs (hl a₁ (Subset.refl _))).trans
  ((mul_le_mul_of_nonneg_left (hf _ a₁.dim).1 (sq_nonneg _)).trans ht)
lemma qnC (ha:Scale P (exp (3*old X)) (exp (10*old X)) (exp (100*old X)) (exp (111*old X))) (ht:Half F (Main P F (old X)) S₀)
  (hc:c∈a₁.pairs S₀) (hc':c'∈a₁.pairs S₀) (hz:exp (0.1*X)≤ Z)
  (he:a₁.code Z (rotation c)=a₁.code Z (rotation c'))
  (hi:(packet (a₁.jt Z (rotation c)) 1).val =
    (packet (a₁.jt Z (rotation c')) 1).val) :
  rates F (rotation c)=rates F (rotation c'):=by
 have h:a₁.jY Z (rotation c)=a₁.jY Z (rotation c'):=
  congrArg Prod.fst he
 have hh:=a₁.qgz ha ht hc hz
 rw [h] at hh
 exact qty a₁.ctx.nonreal hh (a₁.qgz ha ht hc' hz) hi
set_option maxHeartbeats 1800000 in
lemma qld (ha:0.1≤ a) (hb:a≤1) :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    ∀ {S:Finset qn}, S⊆a₁.pairs S₀ →
    (∀ c∈S,price (a₁.jt (exp (a*X)) (rotation c))≤ exp X) →
    qbw X S:=by
 have he : ∀ᶠ X:ℝ in atTop,big 1.03 X*(big 1.01 X*big 0.001 X)≤ big 1.1 X:=by
  ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qhO (a:=a) (d:=1.02) (b:=1.03) (by linarith)
    (by norm_num) (by linarith) (by norm_num),
  vJ.eventually vN,qol,qiF,he] with X hl hab hp hf he P F a₁ S₀ ht S hs hh
 have hz:exp (0.1*X)≤ exp (a*X):=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha a₁.pos)
 have hk:=hl a₁ hs
 rw [image_image] at hk
 refine le_trans (qcx rotation hk (mul_nonneg (jm ..).le (jm ..).le) ?_) he
 intro V hv hv'
 refine qcx rotation (hp F a₁.dim V (fun c=>a₁.jt (exp (a*X)) (rotation c))
  (fun _ h=>hh _ (hv h))) (jm ..).le ?_
 intro U hu hu'
 refine le_trans (qcL (F:=F) ?_ ?_ ?_) (hf _ a₁.dim).2
 ·intro u h
  obtain ⟨c,hc,rfl⟩:=mem_image.mp h
  have hm:=a₁.angle (hs (hv (hu hc)))
  exact ⟨hm.field,hm.ne⟩
 ·intro u h v h'
  obtain ⟨c,hc,rfl⟩:=mem_image.mp h
  obtain ⟨q,hq,rfl⟩:=mem_image.mp h'
  exact qnC (hab P a₁.ctx.space) ht (hs (hv (hu hc))) (hs (hv (hu hq))) hz
    (hv' _ (hu hc) _ (hu hq)) (hu' _ hc _ hq)
 intro u h v h'
 obtain ⟨c,hc,rfl⟩:=mem_image.mp h
 obtain ⟨q,hq,rfl⟩:=mem_image.mp h'
 exact congrArg Prod.snd (hv' _ (hu hc) _ (hu hq))
abbrev midMark (X:ℝ):=exp (0.1*X)
set_option maxHeartbeats 1800000 in
lemma qxg :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    exp (0.8*X)≤ delta F.K →
    ∀ {S:Finset qn}, S⊆a₁.pairs S₀ →
    (∀ c∈S,exp X≤ price (a₁.jt (midMark X) (rotation c))) →
    (∑ u∈S.image rotation,exp (-price (a₁.jt (midMark X) u)))≤ dust 0.4 X:=by
 have he : ∀ᶠ X:ℝ in atTop,exp (0.005*X)*highMark X≤ big 0.01 X:=by
  unfold highMark; ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 have hj : ∀ᶠ X:ℝ in atTop,big 0.14 X*dust 0.5 X≤ dust 0.4 X:=by ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qj.weighted,vJ.eventually vN,qhO (a:=0.1) (d:=0.12)
  (b:=0.14) (by norm_num) (by norm_num) (by norm_num) (by norm_num),he,hj,
  qdj (by norm_num:(0:ℝ)<0.01) 30000]
  with X hw ha hc he hj hm P F a₁ S₀ ht hd S hs hh
 have h₁:(F.degree:ℝ)≤ exp (0.001*X):=
  a₁.dim.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos))
 have h₂:delta F.K≤ big 0.01 X:=a₁.ctx.room.disc.trans (by
  rw [old,show (3:ℝ)*(10000*X)=30000*X by ring]; exact hm)
 have h₃:((F.degree*expLen X:ℕ):ℝ)≤ exp (0.005*X):=by
  rw [Nat.cast_mul]
  refine (mul_le_mul a₁.dim (qjt X) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]; linarith [a₁.pos]
 refine le_trans (qvN (hc a₁ hs) (qar ..).le ?_) hj
 intro y _ V hv hy
 refine hw F h₁ a₁.ctx.nonreal hd h₂ _ h₃ V y.1.val (a₁.jt (midMark X)) ?_ ?_ ?_ ?_
 ·intro u hu v hv'
  exact congrArg Prod.snd ((hy u hu).trans (hy v hv').symm)
 ·intro u hu
  have h:a₁.jY (midMark X) u=y.1:=congrArg Prod.fst (hy u hu)
  rw [←h]
  obtain ⟨c,hc,rfl⟩:=mem_image.mp (hv hu)
  exact a₁.qgz (ha P a₁.ctx.space) ht (hs hc) le_rfl
 ·intro u hu
  obtain ⟨c,hc,rfl⟩:=mem_image.mp (hv hu)
  exact a₁.qlP _ (hs hc)
 intro u hu
 obtain ⟨c,hc,rfl⟩:=mem_image.mp (hv hu)
 exact ⟨hh _ hc,(a₁.qlQ _ (hs hc)).trans he⟩
set_option maxHeartbeats 1800000 in
lemma qo.priced (a₁:qo P F X) (hc:c∈a₁.pairs S₀) :
  qaQ P (rotation c) ≤
    jx X*P.card*exp (-price (a₁.jt Z (rotation c))):=by
 have ha:=a₁.angle hc
 have hp:price (a₁.jt Z (rotation c))≤ exp (1400000*X):=by
  refine (a₁.qlQ _ hc).trans ?_
  rw [highMark,←exp_add,exp_le_exp]; linarith [a₁.pos]
 let V:=returns P (rotation c)
 have hr:V.card=(V.image (rotation c * ·)).card:=
  (card_image_of_injective _ (mul_right_injective₀ ha.ne)).symm
 rw [qaQ,hr]
 refine a₁.qoC (fun p h=>(a₁.jr.mp (a₁.qav.mp h).1).1) hp
  (image_subset_iff.mpr fun x h=>(mem_filter.mp h).2.2) ?_
 intro v hv
 obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
 obtain ⟨hx',hn,_⟩:=mem_filter.mp hx
 refine ⟨mul_ne_zero ha.ne hn,fun p h => ?_⟩
 obtain ⟨hs,_,ho⟩:=a₁.qav.mp h
 rw [qaD ha.field (a₁.qdt hx') ha.ne hn]
 exact ho.trans (le_add_of_nonneg_right (a₁.natural hx' hn (a₁.jr.mp hs).1))
set_option maxHeartbeats 1800000 in
lemma qqP :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    exp (0.8*X)≤ delta F.K→ Short P F X (a₁.safe S₀):=by
 have h : ∀ᶠ X:ℝ in atTop,jx X*dust 0.4 X≤ dust 0.15 X:=by
  unfold jx qt.budget; ((first|apply High.le|apply High.qR|apply High.division|apply High.times);with_reducible ((repeat' first|(apply qS;assumption)|apply High.grow|apply High.pow|apply High.mul|apply High.add|apply High.ceil|apply High.npow|apply High.exp'|apply High.simple);all_goals (try push_cast);all_goals (repeat' first|(apply qT;assumption)|apply pRc|apply pRd|exact pRe _|apply pRf|apply pRg|apply pRh|apply pRi));all_goals (try norm_num);all_goals (try simp only [max_lt_iff,add_max,max_add]);all_goals (try norm_num);all_goals (try (repeat' apply And.intro) <;> linarith))
 filter_upwards [qxg,qld (a:=0.1) le_rfl (by norm_num),h]
  with X hw hs h P F a₁ S₀ ht hd
 let S:=a₁.pairs S₀
 let A:=S.filter fun c=>price (a₁.jt (midMark X) (rotation c))≤ exp X
 have ha:A⊆a₁.pairs S₀:=filter_subset ..
 refine ⟨A,ha,hs a₁ ht ha (fun _ h=>(mem_filter.mp h).2),?_⟩
 have he:=hw a₁ ht hd (sdiff_subset:S \ A⊆a₁.pairs S₀)
  (fun c hc=>le_of_not_ge fun hp =>
    (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hp⟩))
 refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
 rw [mul_right_comm]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left he
  (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
 rw [Finset.mul_sum]
 refine sum_le_sum fun u hu => ?_
 obtain ⟨c,hc,rfl⟩:=mem_image.mp hu
 exact a₁.priced (mem_sdiff.mp hc).1
lemma qqO :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (_a₁:qo P F X),
    exp (0.8*X)≤ delta F.K →
    qez P F X:=by
 filter_upwards [qqP,qqh,qjT] with X hs hh hm P F a₁ hd
 obtain ⟨T,ht⟩:=qF.select F (L P.card) (exp (100*old X))
 exact hm a₁ ht (hh a₁ ht (hs a₁ ht hd))
namespace qo
variable (a₁:qo P F X)
def vs:=a₁.ordinary.filter fun p=>exp X < log (qd p)∧F.mirror.act p≠p
lemma qaW:p₀∈a₁.vs ↔
  p₀∈a₁.ordinary∧exp X < log (qd p₀)∧F.mirror.act p₀≠p₀:=mem_filter
lemma paired:qbu F a₁.vs:=by
 refine ⟨?_,fun _ hp=>(a₁.qaW.mp hp).2.2⟩
 intro p hp
 obtain ⟨h₁,h₂,h₃⟩:=a₁.qaW.mp hp
 rw [a₁.qaW,a₁.jr,F.mirror.size,F.mirror.inv p,a₁.qsh]
 exact ⟨a₁.jr.mp h₁,h₂,h₃.symm⟩
lemma choice : ∃ T,Half F a₁.vs T:=
 (qhF a₁.paired ∅).imp fun _ h=>h.1
lemma qvT (hs:Half F (Main P F (old X)) S₀) (ht:Half F a₁.vs T₀) :
  Disjoint T₀ S₀:=by
 apply disjoint_left.mpr
 intro p hp h
 have hi:highMark X < log (qd p):=by
  rw [←qbG]
  exact (qbj.mp (hs.sub h)).1
 exact hi.not_ge (a₁.jr.mp (a₁.qaW.mp (ht.sub hp)).1).2
lemma qks (ht:Half F a₁.vs T₀) (h:s∈pass F T₀ P)
  (hn:vec s≠0) (hp:p₀∈T₀):qj.step F (vec s) p₀=0:=by
 have hu:=a₁.natural (qev (vI.mp h).1) hn
  (a₁.jr.mp (a₁.qaW.mp (ht.sub hp)).1).1
 have hl : ¬1≤ qj.step F (vec s) p₀:=
  fun hh=>(vI.mp h).2 p₀ hp (.inr hh)
 omega
lemma qpx (ht:Half F a₁.vs T₀) (hc:c∈a₁.pairs S₀)
  (h₁:c.1∈pass F T₀ P) (h₂:c.2∈pass F T₀ P) :
  a₁.jt (exp X) (rotation c) = ∅:=by
 apply eq_empty_iff_forall_notMem.mpr
 intro p h
 obtain ⟨hp,hl,hu⟩:=a₁.qav.mp h
 have he:=qeL a₁.ctx.room a₁.ctx.nonreal (a₁.vL hc) p
 rw [vU a₁.ctx.room (a₁.vL hc)] at hu
 have hh {q:Place F.K} (hq:q∈T₀) :
    qj.step F (vec c.1) q=qj.step F (vec c.2) q:=by
  rw [a₁.qks ht h₁ (a₁.good (a₁.qbd hc)).ne hq,
    a₁.qks ht h₂ (a₁.good (a₁.qaC hc)).ne hq]
 by_cases hs:F.mirror.act p=p
 ·rw [hs] at he
  omega
 by_cases hq:p∈T₀
 ·have:=hh hq
  omega
 have:=hh (ht.other (a₁.qaW.mpr ⟨hp,hl,hs⟩) hq)
 omega
end qo
abbrev joint (F:qb) (S₀ T₀:Finset (Place F.K)) (P:Finset ℂ):=
 pass F S₀ P ∩ pass F T₀ P
lemma qpy :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀ T₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    Half F a₁.vs T₀→ Short P F X (joint F S₀ T₀ P ∩ a₁.safe S₀):=by
 filter_upwards [qld (a:=1) (by norm_num) le_rfl] with X h P F a₁ S₀ T₀ hs ht
 refine ⟨_,Subset.rfl,h a₁ hs (qck inter_subset_right _) ?_,?_⟩
 ·intro c hc
  obtain ⟨h₁,h₂,he⟩:=qH.mp hc
  have hc':=(qck inter_subset_right (shade P F)) hc
  rw [one_mul,a₁.qpx ht hc' (mem_inter.mp (mem_inter.mp h₁).1).2
    (mem_inter.mp (mem_inter.mp h₂).1).2,price,sum_empty]
  exact (exp_pos _).le
 rw [sdiff_self]
 unfold qbY
 rw [show (⊥ : Finset qn) = ∅ from rfl,image_empty,sum_empty]
 exact mul_nonneg (qar ..).le (Nat.cast_nonneg _)
lemma qsl :
  ∀ᶠ X:ℝ in atTop, ∀ F:qb,(F.degree:ℝ)≤ exp (0.00001*X) →
    delta F.K≤ exp (0.8*X)→ qC.vu F (delta F.K)≤ exp X:=by
 have he : ∀ᶠ X:ℝ in atTop,exp (0.00001*X)*(exp (0.00001*X)+2+
    exp (0.00001*X)*(3*exp (0.8*X)+10))≤ exp (1*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [he] with X he F hd hh
 rw [one_mul] at he
 unfold qC.vu qC.qZ qC.height
 refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
  (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hh
    (by norm_num:(0:ℝ)≤3)) le_rfl) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) ?_
 exact le_trans (by gcongr) he
structure vb (a₁:qo P F X) (T₀:Finset (Place F.K)):Prop where
 test : ∀ p∈T₀,p ∉ a₁.qI∧exp X < log (qd p)∧log (qd p)≤ highMark X
 volume:qt.volume T₀≤(999999*X+13)/2
lemma qsb :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {T₀:Finset (Place F.K)}, Half F a₁.vs T₀ →
    delta F.K≤ exp (0.8*X)→ vb a₁ T₀:=by
 filter_upwards [qsl] with X hd P F a₁ T₀ ht hh
 have hr (p) (hp:p∈a₁.vs) :
    p ∉ a₁.qI∧exp X < log (qd p)∧log (qd p)≤ highMark X:=by
  obtain ⟨h₁,h₂,_⟩:=a₁.qaW.mp hp
  have h:=a₁.jr.mp h₁
  exact ⟨h.1,h₂,h.2⟩
 refine ⟨fun p hp=>hr _ (ht.sub hp),?_⟩
 have h₁:=one_le_exp_iff.mpr a₁.pos
 have h₂:=exp_le_exp.mpr (show X≤1000000*X by linarith [a₁.pos])
 have h₃:=qhf (hd _ a₁.dim hh) h₁ h₂ (S₀:=a₁.vs)
  (fun _ h=>⟨(hr _ h).2.1.le,(hr _ h).2.2⟩)
 rw [ht.balance,←exp_sub,log_exp] at h₃
 linarith only [h₃]
lemma vb.rate (h:vb a₁ T₀) :
  1≤ factor X*qs T₀:=by
 rw [factor,qs,←exp_add,one_le_exp_iff]
 linarith only [a₁.large,h.volume]
set_option maxHeartbeats 1800000 in
lemma qqG :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀ T₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    Half F a₁.vs T₀→ vb a₁ T₀ →
    qdf P (joint F S₀ T₀ P) (qs S₀*qs T₀) X →
      qcb a₁ S₀ (joint F S₀ T₀ P) (qs S₀*qs T₀):=by
 filter_upwards [vJ.eventually vN,qpy,eventually_ge_atTop 200]
  with X ha hu hx P F a₁ S₀ T₀ hs ht hm he
 have h:=(ha P a₁.ctx.space)
 have hl:exp (100*old X)≤ L P.card:=
  h.log_cap.trans (div_le_self a₁.ctx.Lpos.le (by norm_num))
 have h₁:=qiR (a₁.ctx.room.interval h.high (qaE _ _ _)) hl hs
 rw [log_exp,old] at h₁
 refine ⟨inter_subset_left,mul_pos (jl _) (jl _),?_,?_,he,hu a₁ hs ht⟩
 ·rw [mul_left_comm]
  exact le_mul_of_one_le_right (jl _).le hm.rate
 rw [mul_right_comm]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (jl _).le)
 rw [qs,←exp_add,exp_le_exp]
 linarith only [hm.volume,hx]
end Rebox
end qF
end Wide
end ql
end qa.qe
end
section
open Finset Real Filter NumberField
open scoped Pointwise nonZeroDivisors
namespace qa.qe.ql.Wide.qF.Rebox
open qa.qk qa.qh qa.qr qq qj qt
open qJ
variable {P U V:Finset ℂ} {X:ℝ} {F:qb} {χ ψ:qG F} {𝒳:Finset (qG F)}
namespace qo
variable (a₁:qo P F X)
def vv (χ:qG F):Prop:=
 ∃ I:NZ F.K,allowed a₁.tojp I∧logN I.val≤ exp (1100000*X) ∧
  χ∈Wide.spectrum I
def toneAt (χ:qG F) (x:ℂ):=wave χ (dil a₁.mult x)
lemma qbV (h:a₁.vv χ):Phase (qL F a₁.mult) (a₁.toneAt χ):=by
 obtain ⟨I,_,_,hi⟩:=h
 have hφ:=qgM hi
 refine ⟨fun _=>hφ.unit _,?_⟩
 intro x hx y hy
 unfold toneAt dil
 rw [mul_add]
 exact hφ.add _ hx _ hy
set_option maxHeartbeats 1800000 in
lemma qwt (h:a₁.vv χ) (h':a₁.vv ψ) (he:χ≠ψ) :
  ∃ z∈a₁.shell,1 ≤ ‖a₁.toneAt χ z - a₁.toneAt ψ z‖:=by
 have hψ:=a₁.qbV h'
 obtain ⟨I,hi,hi',hm⟩:=h
 obtain ⟨J,hj,hj',hn⟩:=h'
 have hc:χ/ψ∈Wide.spectrum (I*J):=
  vf.mpr ((vf.mp hm).div (vf.mp hn))
 obtain ⟨f,_,hf⟩:=mem_image.mp hc
 have hfn:f≠1:=by
  intro h
  apply he
  apply div_eq_one.mp
  rw [←hf,h]
  exact AddChar.ext _ _ (fun x=>rfl)
 obtain ⟨r,hr⟩:=far hfn
 have hs:sizeI (I*J)≤ big 1400000 X:=by
  rw [←log_le_log_iff (jQ _) (jm ..),big,log_exp]
  change logN (I.val*J.val)≤_
  rw [qaX (nz I) (nz J)]
  have ht:2*exp (1100000*X)≤ exp (1400000*X):=by
    rw [show 1400000*X=300000*X+1100000*X by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [a₁.large,add_one_le_exp (300000*X)])
      (exp_pos _).le
  linarith only [hi',hj',ht]
 have hall:=a₁.full (I₀:=I*J) (IsCoprime.mul_right hi hj) hs
 obtain ⟨z,hz,hz'⟩:=mem_image.mp (hall.symm ▸ mem_univ r :
  r∈a₁.shell.image (readAt a₁.tojp (I*J)))
 have ef:a₁.toneAt χ z/a₁.toneAt ψ z=f r:=by
  unfold toneAt wave
  rw [←AddChar.div_apply',←hf,qdw,←hz']
  rfl
 have hp:=hψ.unit z
 have hne:a₁.toneAt ψ z≠0:=norm_ne_zero_iff.mp (hp.symm ▸ one_ne_zero)
 refine ⟨z,hz,?_⟩
 rw [←ef,div_sub_one hne,norm_div,hp,div_one] at hr
 exact hr
lemma qwr (h:a₁.vv χ) (h':a₁.vv ψ) (he:χ≠ψ) :
  ql.overlap a₁.chart.U (a₁.toneAt χ) (a₁.toneAt ψ)≤1/(amp 1500000 X:ℝ):=by
 have r:=a₁.control
 have h0:=r.sub r.zero
 rw [le_div_iff₀' (lt_of_lt_of_le zero_lt_one r.large)]
 by_contra! hbig
 obtain ⟨z,hz,hh⟩:=a₁.qwt h h' he
 have ht:=qnx r.smooth r.large r.inB ⟨_,r.sub' h0⟩ h0
  (fun _ hm=>r.inB _ (r.sub' hm)) (a₁.qbV h) (a₁.qbV h') hbig.le hz
 exact (hh.trans ht).not_gt ((div_lt_one (by linarith [r.large])).mpr (by linarith [r.large]))
end qo
set_option maxHeartbeats 1800000 in
lemma qpa :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {𝒳:Finset (qG F)}, (∀ χ∈𝒳,a₁.vv χ) →
    (𝒳.card:ℝ)≤ amp 1500000 X:=by
 have h₁ : ∀ᶠ X:ℝ in atTop,10000*exp (30000*X)^4≤ exp (1200000*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₂ : ∀ᶠ X:ℝ in atTop,16*exp (1100000*X)≤ exp (1200000*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₃ : ∀ᶠ X:ℝ in atTop,
    exp (1200000*X)+4*exp (30000*X)^2≤ exp (1500000*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [h₁,h₂,h₃] with X hl ht hu P F a₁ 𝒳 h
 have e:3*old X=30000*X:=by unfold old; ring
 let rm:=a₁.ctx.room
 have env:Span F (exp (30000*X)) (exp (1200000*X)):=
  ⟨e ▸ rm.min,e ▸ rm.disc,e ▸ rm.dim,hl⟩
 have hh : ∀ χ∈𝒳,Wide.Short (exp (1200000*X)) χ:=by
  intro χ hχ
  obtain ⟨I,_,hi,hI⟩:=h χ hχ
  exact ⟨I,by linarith only [hi,ht],hI⟩
 have hs:=env.qll hh (singleton_subset_iff.mpr
  (qdr F (exp_pos _).le)) (fun _=>1)
 simp only [sum_singleton,one_mul,norm_one,one_pow,mul_one] at hs
 have he:(∑ χ∈𝒳, ‖wave χ 0‖^2)=(𝒳.card:ℝ):=by
  refine (sum_congr (s₂:=𝒳) rfl (g:=fun _=>(1:ℝ)) ?_).trans (by simp)
  intro χ hχ
  rw [(hh χ hχ).phase.unit,one_pow]
 rw [he] at hs
 exact hs.trans ((exp_le_exp.mpr hu).trans (Nat.le_ceil _))
namespace qo
variable (a₁:qo P F X)
set_option maxHeartbeats 1800000 in
lemma qwu (h : ∀ χ∈𝒳,a₁.vv χ) (hm:(𝒳.card:ℝ)≤ amp 1500000 X) :
  qdb a₁.chart.U 𝒳 (fun _=>1) a₁.toneAt 4 2:=by
 intro χ hχ
 let N:ℝ:=amp 1500000 X
 have hn:0 < N:=lt_of_lt_of_le zero_lt_one a₁.control.large
 apply le_trans (b:=∑ ψ∈𝒳,((if χ=ψ then (1:ℝ) else 0)+1/N))
 ·apply sum_le_sum
  intro ψ hψ
  rw [one_mul]
  have hz:=ql.qkl a₁.chart.U (a₁.toneAt χ) (a₁.toneAt ψ)
  have hl:=ql.qkk (a₁.qbV (h χ hχ)) (a₁.qbV (h ψ hψ)) a₁.chart.U
  split
  ·exact (pow_le_one₀ hz hl).trans (le_add_of_nonneg_right (by positivity))
  · rename_i he
    rw [zero_add]
    exact (pow_le_of_le_one hz hl (by decide:4≠0)).trans (a₁.qwr (h χ hχ) (h ψ hψ) he)
 rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _=>(1:ℝ)) hχ,sum_const,nsmul_eq_mul,
  ←mul_div_assoc,mul_one]
 linarith only [show (𝒳.card:ℝ)/N≤1 from (div_le_one hn).mpr hm]
def qcO (X:ℝ) (P:Finset ℂ):=2*qt.budget X*P.card
lemma qlD (h : ∀ χ∈𝒳,a₁.vv χ) (hm:(𝒳.card:ℝ)≤ amp 1500000 X)
  (hu:U⊆P) :
  ∑ χ∈𝒳, ‖massAt U (dil a₁.mult) χ‖^2≤ qcO X P*U.card:=by
 have r:=a₁.control
 have ht:=(a₁.qwu h hm).lift (fun _ _=>zero_le_one)
  (fun χ hχ=>a₁.qbV (h χ hχ)) ⟨_,r.sub' (r.sub r.zero)⟩ r.inB r.inP
 have hh:=ht.dual (fun _ _=>zero_le_one) (by positivity) hu (fun _=>1)
 simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
 apply hh.trans
 apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
 unfold qcO
 linarith only [r.sumset]
lemma qws (h : ∀ χ∈𝒳,a₁.vv χ) (hm:(𝒳.card:ℝ)≤ amp 1500000 X)
  (hu:U⊆P) (hv:V⊆P) :
  ∑ χ∈𝒳,billAt U (dil a₁.mult) V (dil a₁.mult) χ≤ qcO X P*(U.card+V.card):=by
 refine le_trans (b:=∑ χ∈𝒳,(‖massAt U (dil a₁.mult) χ‖ ^ 2 +
    ‖massAt V (dil a₁.mult) χ‖ ^ 2)) ?_ ?_
 ·apply sum_le_sum
  intro χ hχ
  unfold billAt
  nlinarith [sq_nonneg (‖massAt U (dil a₁.mult) χ‖ - ‖massAt V (dil a₁.mult) χ‖)]
 rw [sum_add_distrib,mul_add]
 exact add_le_add (a₁.qlD h hm hu) (a₁.qlD h hm hv)
end qo
end qa.qe.ql.Wide.qF.Rebox
namespace qa.qe.ql.Wide.qF.Rebox
open qa.qk qa.qh qa.qr qq qj qt
open qJ
variable {P U V:Finset ℂ} {X:ℝ} {F:qb} {p₀:Place F.K} {S₀:Finset (Place F.K)} {m:ℕ} {x y:ℂ} {s:qf}
lemma qkZ (hx:x∈F.K) (hy:y∈F.K)
  (hx':dil m x∈integral F) (hy':dil m y∈integral F)
  (hm:0 < m) (hu : ¬prime p₀ ∣ m) :
  sample F (dil m) (dil m) (x,y) p₀=mark F (x,y) p₀:=by
 have ht:qj.step F (m:ℂ) p₀=0:=by
  rw [qei p₀ hm]
  have:=mt (qbM p₀ hm.ne').mp hu
  omega
 have e:Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀:=by
  unfold Hit vec
  simp only [dil,←mul_sub]
  by_cases he:y-x=0
  ·simp [he]
  have h:(m:ℂ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  rw [or_iff_right (mul_ne_zero h he),or_iff_right he,
    qaD (natCast_mem F.K _) (F.K.sub_mem hy hx) h he,ht,zero_add]
 unfold sample mark
 simp only [qjk hx' hy',e]
lemma qgY {α β:Type} (r₁:α→ℂ) (r₂:β→ℂ) (x:α × β) :
  jn (F:=F) 1 r₁ r₂ x=1:=by
 unfold jn
 change (if _∈(1:Ideal (𝓞 F.K)) then _ else _)=_
 rw [Ideal.one_eq_top,if_pos Submodule.mem_top]
namespace qo
variable (a₁:qo P F X)
lemma qlL (hp:p₀ ∉ a₁.qI) : ¬prime p₀ ∣ a₁.mult:=
 fun h=>hp ((a₁.qcr _).mpr (h.trans a₁.qjV))
lemma qrC (hp:p₀ ∉ a₁.qI) (hs:s∈P ×ˢ P) :
  sample F (dil a₁.mult) (dil a₁.mult) s p₀=mark F s p₀:=by
 obtain ⟨hx,hy⟩:=mem_product.mp hs
 exact qkZ (a₁.ctx.room.field hx) (a₁.ctx.room.field hy)
  (qaa.mp (a₁.qan _ hx)) (qaa.mp (a₁.qan _ hy))
  a₁.qba (a₁.qlL hp)
lemma qrG (hs : ∀ p∈S₀,p ∉ a₁.qI) (hu:U⊆P) (hv:V⊆P) :
  (∑ s∈U ×ˢ V,(1:ℝ) * ∏ p∈S₀,mark F s p) =
    jk (attachI 1 S₀) U (dil a₁.mult) V (dil a₁.mult):=by
 apply sum_congr rfl
 intro s h
 rw [←(qfw S₀).product,qgY]
 exact congrArg ((1:ℝ) * ·) (prod_congr rfl fun p hp =>
  (a₁.qrC (hs _ hp) (product_subset_product hu hv h)).symm)
lemma qrB (hs : ∀ p∈S₀,p ∉ a₁.qI) (hu:U⊆P) (hv:V⊆P) :
  |(∑ s∈U ×ˢ V,(1:ℝ) * ∏ p∈S₀,mark F s p) -
      (U.card:ℝ)*V.card * ∏ p∈S₀,chance p| ≤
    Wide.prob S₀ * ∑ χ∈novel 1 S₀,billAt U (dil a₁.mult) V (dil a₁.mult) χ:=by
 rw [a₁.qrG hs hu hv]
 have he:jk (F:=F) 1 U (dil a₁.mult) V (dil a₁.mult)=(U.card:ℝ)*V.card:=by
  simp [jk,qgY,card_product]
 have h:=qiz (A₁:=U) (B₁:=V) (r₁:=dil a₁.mult) (r₂:=dil a₁.mult) 1 S₀
 rw [he,qgH,inv_one,one_mul] at h
 exact h
end qo
set_option maxHeartbeats 1800000 in
lemma qrF :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {T₀:Finset (Place F.K)} {𝒯:Finset (Finset (Place F.K))}
    {U V:Finset ℂ}, vb a₁ T₀→𝒯⊆T₀.powerset →
    (∀ T∈𝒯,price T≤ exp (1100000*X))→ U⊆P→ V⊆P →
    jR (fun _=>1) (mark F) ((U.card:ℝ)*V.card) chance 𝒯 (U ×ˢ V) ≤
      exp (volume T₀ - exp X)*(qo.qcO X P*(U.card+V.card)):=by
 filter_upwards [qpa] with X hc P F a₁ T₀ 𝒯 U V hm ht hl hu hv
 have hs : ∀ T∈𝒯, ∀ p∈T,p ∉ a₁.qI:=
  fun T hT p hp=>(hm.test _ (mem_powerset.mp (ht hT) hp)).1
 let 𝒳:=𝒯.biUnion (novel (F:=F) 1)
 have he : ∀ χ∈𝒳,a₁.vv χ:=by
  intro χ hχ
  obtain ⟨T,hT,hχ'⟩:=mem_biUnion.mp hχ
  have hh:=(mem_sdiff.mp hχ').1
  rw [attachI,one_mul] at hh
  exact ⟨_,qge (hs T hT) 1,(qgc _).le.trans (hl T hT),hh⟩
 apply (sum_le_sum fun T hT=>a₁.qrB (hs T hT) hu hv).trans
 rw [qkU]
 apply le_trans _ (mul_le_mul_of_nonneg_left (a₁.qws he (hc a₁ he) hu hv) (exp_pos _).le)
 rw [mul_sum]
 exact sum_le_sum fun χ hχ=>mul_le_mul_of_nonneg_right
  (qkd ht (fun _ h=>(hm.test _ h).2.1.le) hχ) (qhu _)
def jS (X:ℝ):=⌈exp (0.6*X)⌉₊
abbrev jf (P U V:Finset ℂ):=(P.card:ℝ)*((U.card:ℝ)+V.card)
abbrev lowCost (P U V:Finset ℂ) (X:ℝ):=dust 0.4 X*jf P U V
lemma qdg (hu:U⊆P) (V:Finset ℂ):(U.card:ℝ)*V.card≤ jf P U V:=
 mul_le_mul (Nat.cast_le.mpr (card_le_card hu)) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  (Nat.cast_nonneg _) (Nat.cast_nonneg _)
set_option maxHeartbeats 1800000 in
lemma qlI :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} {a₁:qo P F X}
    {T₀:Finset (Place F.K)}, vb a₁ T₀ →
    ∀ T∈chunks (Wide.order (jS X)+1) T₀,price T≤ exp (1100000*X):=by
 have he : ∀ᶠ X:ℝ in atTop,
    (2*(exp (0.6*X)+1)+201)*exp (1000000*X)≤ exp (1100000*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [he] with X h P F a₁ T₀ hm T hT
 obtain ⟨ht,hk⟩:=jw.mp hT
 have hc:(T.card:ℝ)≤ Wide.order (jS X):=Nat.cast_le.mpr (Nat.le_of_lt_succ hk)
 rw [Wide.order,jS] at hc
 push_cast at hc
 apply (sum_le_sum (fun p hp=>(hm.test p (ht hp)).2.2)).trans
 rw [sum_const,nsmul_eq_mul]
 apply le_trans _ h
 apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
 linarith only [hc,Nat.ceil_lt_add_one (exp_pos (0.6*X)).le]
set_option maxHeartbeats 1800000 in
lemma qsc :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} {a₁:qo P F X}
    {T₀:Finset (Place F.K)}, vb a₁ T₀ →
    exp (volume T₀ - exp X)*(2*qt.budget X)≤ dust 0.4 X ∧
    exp (exp 1*volume T₀ - Wide.order (jS X))≤ dust 0.4 X ∧
    ∑ p∈T₀,chance p^2≤ dust 0.4 X:=by
 have he : ∀ᶠ X:ℝ in atTop,
    2000000*X+1+33*exp (0.00001*X)+exp (0.4*X)≤ exp (1*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have he' : ∀ᶠ X:ℝ in atTop,6000000*X+exp (0.4*X)≤ exp (0.6*X):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [he,he'] with X h h' P F a₁ T₀ hm
 rw [one_mul] at h
 have hv:volume T₀≤2000000*X:=by linarith only [hm.volume,a₁.large]
 have h1:exp (volume T₀ - exp X)*(2*qt.budget X)≤ dust 0.4 X:=by
  apply le_trans (b:=exp (volume T₀ - exp X)*(exp 1*qt.budget X))
  · unfold qt.budget
    gcongr
    linarith [add_one_le_exp 1]
  rw [qt.budget,←exp_add,←exp_add,dust,exp_le_exp]
  linarith only [hv,h]
 refine ⟨h1,?_,?_⟩
 ·rw [Wide.order,jS,dust,exp_le_exp]
  push_cast
  have hh:=mul_le_mul_of_nonneg_right exp_one_lt_three.le (qbp T₀)
  linarith only [hh,hv,h',Nat.le_ceil (exp (0.6*X)),exp_pos (0.6*X)]
 calc
  _ ≤ ∑ p∈T₀,chance p*exp (-exp X):=sum_le_sum fun p hp=>by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (qgb (hm.test _ hp).2.1.le) (vc _).le
  _≤ exp (volume T₀)*exp (-exp X):=by
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold volume
    linarith [add_one_le_exp (∑ p∈T₀,chance p)]
  _≤ dust 0.4 X:=by
    rw [←exp_add,dust,exp_le_exp]
    linarith only [hv,h,exp_pos (0.00001*X)]
end qa.qe.ql.Wide.qF.Rebox
namespace qa.qe.ql.Wide.qF.Rebox
open qa.qk qa.qh qa.qr qq qj qt
open qJ
variable {P U V:Finset ℂ} {D:Finset qf} {X:ℝ} {F:qb} {S₀ T₀:Finset (Place F.K)} {n:ℕ} {x:ℂ} {K C H Y:ℝ} {a₁:qo P F X}
lemma gcd_clears {m : ℕ} (hx : IsIntegral ℤ ((m:ℂ)*x)) (hy : x ∈ qL F n) :
    IsIntegral ℤ (((m.gcd n):ℂ)*x) := by
  have hn : IsIntegral ℤ ((n:ℂ)*x) := by
    obtain ⟨v,hv⟩ := qaa.mp hy
    change F.evalC v = (n:ℂ)*x at hv
    rw [← hv]
    exact (RingOfIntegers.isIntegral_coe v).map (RingHom.toIntAlgHom F.K.subtype)
  have e := congrArg (fun z : ℤ => (z:ℂ)) (Nat.gcd_eq_gcd_ab m n)
  push_cast at e
  have e' : (m.gcd n:ℂ)*x =
      (m.gcdA n:ℂ)*((m:ℂ)*x) + (m.gcdB n:ℂ)*((n:ℂ)*x) := by rw [e]; ring
  rw [e']
  exact ((isIntegral_intCast _).mul hx).add ((isIntegral_intCast _).mul hn)
def qgs (a₁:qo P F X):Room P F (exp (3*old X)):=
 let r:=a₁.ctx.room
 { r with
  den:=fun x=>Nat.gcd (r.den x) a₁.mult
  pos:=fun _ hx=>Nat.gcd_pos_of_pos_left _ (r.pos _ hx)
  vo:=fun x hx =>
    (Nat.cast_le.mpr (Nat.le_of_dvd (r.pos _ hx) (Nat.gcd_dvd_left _ _))).trans (r.vo x hx)
  ok:=fun _ hx=>gcd_clears (r.ok _ hx) (a₁.qan _ hx) }
def qdc (rm:Room P F H) (S:Finset (Place F.K)):=
 ∀ x∈P, ∀ p∈S, ¬prime p ∣ rm.den x
lemma qtX (hm:vb a₁ T₀) (hy:High (exp (3*old X)) Y)
  (hs:Range S₀ (L P.card) Y) :
  qdc (qgs a₁) (T₀ ∪ S₀):=by
 intro x hx p hp
 rcases mem_union.mp hp with h|h
 ·intro hd
  exact a₁.qlL (hm.test _ h).1 (hd.trans (Nat.gcd_dvd_right _ _))
 let rm:=qgs a₁
 have hh:(rm.den x:ℝ) < (prime p:ℝ):=
  (rm.vo x hx).trans_lt ((exp_le_exp.mpr (by linarith [rm.lower])).trans_lt
    (rm.qfC hy (hs _ h).1))
 exact Nat.not_dvd_of_pos_of_lt (rm.pos x hx) (Nat.cast_lt.mp hh)
set_option maxHeartbeats 1800000 in
lemma qnh {f g:qf→ Place F.K→ℝ}
  (hf:Flat D f S₀ K C (fun _=>1)) (he : ∀ s∈D, ∀ p∈S₀,f s p=g s p)
  (hc:C≤ H) :
  Flat D g S₀ K H (fun _=>1):=by
 intro A B ha hb hd 𝒟 h𝒟 hp y hy
 have hs:=hf A B ha hb hd 𝒟 h𝒟 hp y hy
 refine le_trans (le_of_eq ?_) (hs.trans ?_)
 ·refine sum_congr rfl fun T hT => ?_
  have ht:=(mem_powerset.mp (h𝒟 hT)).trans hb
  have ha' (s) (h:s∈D):(∏ p∈A,g s p) = ∏ p∈A,f s p:=
    prod_congr rfl fun p h'=>(he s h _ (ha h')).symm
  have ht' (s) (h:s∈D):(∏ p∈T,g s p) = ∏ p∈T,f s p:=
    prod_congr rfl fun p h'=>(he s h _ (ht h')).symm
  exact congrArg abs (congrArg₂ (· - ·)
    (sum_congr rfl fun s h=>by simp only [ha' s h,ht' s h])
    (congrArg (· * _) (sum_congr rfl fun s h=>by rw [ha' s h])))
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (qbR _).le) (exp_pos _).le
set_option maxHeartbeats 1800000 in
lemma qnI {β:Type} [DecidableEq β] {tags:Finset β} {g:qf→β}
  (ht : ∀ s∈D,g s∈tags)
  (hf : ∀ i∈tags,Flat (D.filter fun s=>g s=i) (mark F) S₀ K C (fun _=>1)) :
  Flat D (mark F) S₀ K (tags.card*C) (fun _=>1):=by
 intro A B ha hb hd 𝒟 h𝒟 hp y hy
 let w (s:qf):=(1:ℝ) * ∏ p∈A,mark F s p
 let term (i:β) (T:Finset (Place F.K)):=
  (∑ s∈D with g s=i,w s * ∏ p∈T,mark F s p) -
    (∑ s∈D with g s=i,w s) * ∏ p∈T,chance p
 have hh (i) (hi:i∈tags) :
    ∑ T∈𝒟, |term i T| ≤ (C*Wide.prob A)*exp (volume B - y):=
  hf i hi A B ha hb hd 𝒟 h𝒟 hp y hy
 change jR w (mark F) (∑ s∈D,w s) chance 𝒟 D≤_
 unfold jR
 apply le_trans (b:=∑ T∈𝒟, ∑ i∈tags, |term i T|)
 ·refine sum_le_sum fun T _ => ?_
  rw [←sum_fiberwise_of_maps_to ht (fun s=>w s * ∏ p∈T,mark F s p),
    ←sum_fiberwise_of_maps_to ht w,sum_mul,←sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _
 rw [sum_comm]
 exact (sum_le_sum hh).trans (by rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring))
def qcT (H:ℝ) (P U V:Finset ℂ):=
 exp (L P.card+4*(4*H)^2)*((U.card:ℝ)+V.card)
def allCost (H:ℝ) (P U V:Finset ℂ):=
 ((names H ×ˢ names H).card:ℝ)*qcT H P U V
set_option maxHeartbeats 1800000 in
lemma qwI (rm:Room P F H) (hh:Ample P H) (ht:qdc rm S₀)
  (hu:U⊆P) (hv:V⊆P) {i:ℕ × ℕ} (hi:i∈names H ×ˢ names H) :
  Flat ((U ×ˢ V).filter fun s=>rm.tag s=i) (mark F) S₀ (L P.card/16)
    (qcT H P U V) (fun _=>1):=by
 rw [rm.qgR]
 obtain ⟨hi₁,hi₂⟩:=mem_product.mp hi
 let n:=i.1*i.2
 have hp:0 < n:=Nat.mul_pos (jF hi₁).1 (jF hi₂).1
 have hl:(n:ℝ)≤ exp (3*H):=by
  unfold n
  rw [Nat.cast_mul]
  apply (mul_le_mul (jF hi₁).2 (jF hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith [rm.lower]
 have ha₁:i.1 ∣ n:=dvd_mul_right _ _
 have ha₂:i.2 ∣ n:=dvd_mul_left _ _
 have hb:=(rm.span hh).pair (qaq hp).injOn
  (fun _ hx=>rm.qaf hu hx ha₁ hl) (qaq hp).injOn
  (fun _ hx=>rm.qaf hv hx ha₂ hl)
 have hn:0≤ L P.card/16:=by linarith [(rm.span hh).large]
 have he:logN (1:NZ F.K).val+L P.card/16≤ L P.card/16:=by
  change logN (1:Ideal (𝓞 F.K))+_≤_
  rw [logN,map_one,Nat.cast_one,log_one,zero_add]
 have hr:=(hb.regular (qfw S₀) hn he).flat
 rw [qgH,inv_one,one_mul] at hr
 have ec:jn (F:=F) 1 (dil n) (dil n)=fun _=>1:=
  funext fun x=>qgY _ _ x
 rw [ec] at hr
 apply qnh hr
 ·intro s hs p hP
  obtain ⟨hx,hy⟩:=mem_product.mp hs
  obtain ⟨hx₀,hx'⟩:=mem_filter.mp hx
  obtain ⟨hy₀,hy'⟩:=mem_filter.mp hy
  apply qkZ (rm.field (hu hx₀)) (rm.field (hv hy₀))
    (jc (rm.qaf hu hx ha₁ hl))
    (jc (rm.qaf hv hy ha₂ hl)) hp
  intro hd
  rcases (natPrime p).dvd_mul.mp hd with hd|hd
  ·exact ht _ (hu hx₀) _ hP (hx'.symm ▸ hd)
  exact ht _ (hv hy₀) _ hP (hy'.symm ▸ hd)
 ·apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (qlp _ _).trans
  exact add_le_add (Nat.cast_le.mpr (card_le_card (rm.qcQ _ _)))
    (Nat.cast_le.mpr (card_le_card (rm.qcQ _ _)))
lemma qpI (rm:Room P F H) (hh:Ample P H) (ht:qdc rm S₀)
  (hu:U⊆P) (hv:V⊆P) :
  Flat (U ×ˢ V) (mark F) S₀ (L P.card/16) (allCost H P U V) (fun _=>1):=
 qnI (fun _ hs=>rm.qgg (product_subset_product hu hv hs))
  (fun _ hi=>qwI rm hh ht hu hv hi)
lemma qmj (rm:Room P F H) (hh:Ample P H) (U V:Finset ℂ) :
  10*jf P U V≤ allCost H P U V:=by
 have h1:1≤((names H ×ˢ names H).card:ℝ):=by
  have he:1∈names H:=mem_Icc.mpr ⟨le_rfl,Nat.le_floor
    (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr rm.lower.le)⟩
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨(1,1),mem_product.mpr ⟨he,he⟩⟩)
 unfold jf allCost qcT
 apply le_trans _ (le_mul_of_one_le_left (by positivity) h1)
 rw [exp_add,qct (rm.qdT hh),←mul_assoc]
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 have h:5≤ exp (4*(4*H)^2):=by nlinarith [rm.min,add_one_le_exp (4*(4*H)^2)]
 linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) P.card)]
lemma qmk (rm:Room P F H) (hh:Ample P H) (hy:High H Y) (U V:Finset ℂ) :
  exp (-Y/2)*allCost H P U V≤ exp (-Y/3)*jf P U V:=by
 unfold allCost qcT jf
 linarith only [mul_le_mul_of_nonneg_right (rm.qkq hh hy)
  (show 0≤(U.card:ℝ)+V.card by positivity)]
end qa.qe.ql.Wide.qF.Rebox
namespace qa.qe.ql.Wide.qF.Rebox
open qa.qk qa.qh qa.qr qq qj qt
open qJ
variable {P U V:Finset ℂ} {D:Finset qf} {X:ℝ} {F:qb} {T₀:Finset (Place F.K)}
def vi (F:qb) (T:Finset (Place F.K)) (X:ℝ) (s:qf):=
 upper (jS X) 1 T (mark F s)
def vt (F:qb) (T:Finset (Place F.K)) (X:ℝ) (s:qf):=
 tail (jS X) 1 T (mark F s)
lemma qdK (F:qb) (s:qf) (p:Place F.K) :
  mark F s p∈Set.Icc (0:ℝ) 1:=by
 unfold mark
 split <;> simp
lemma qbr (F:qb) (T:Finset (Place F.K)) (X:ℝ) (s:qf) :
  0≤ value F 1 T s∧value F 1 T s≤ vi F T X s ∧
  vi F T X s≤ value F 1 T s+vt F T X s:=
 qha (fun p _=>qdK F s p) zero_le_one le_rfl _
lemma qbq (F:qb) (T:Finset (Place F.K)) (X:ℝ) (s:qf) :
  0≤ vi F T X s∧0≤ vt F T X s:=by
 obtain ⟨h₀,h₁,h₂⟩:=qbr F T X s
 exact ⟨h₀.trans h₁,by linarith only [h₁,h₂]⟩
lemma qxh (F:qb) (T:Finset (Place F.K)) (X:ℝ) (D:Finset qf) :
  (∑ s∈D,value F 1 T s) ≤ ∑ s∈D,vi F T X s ∧
  (∑ s∈D,vi F T X s) ≤
    (∑ s∈D,value F 1 T s) + ∑ s∈D,vt F T X s:=by
 rw [←sum_add_distrib]
 exact ⟨sum_le_sum fun s _=>(qbr F T X s).2.1,
  sum_le_sum fun s _=>(qbr F T X s).2.2⟩
structure Means (P U V:Finset ℂ) (F:qb) (T:Finset (Place F.K)) (X:ℝ):Prop where
 top : |(∑ s∈U ×ˢ V,vi F T X s) - (U.card:ℝ)*V.card*qs T| ≤
  7*lowCost P U V X
 tail:(∑ s∈U ×ˢ V,vt F T X s)≤2*lowCost P U V X
set_option maxHeartbeats 1800000 in
lemma qrD :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} {a₁:qo P F X}
    {T₀:Finset (Place F.K)} {U V:Finset ℂ}, vb a₁ T₀→ U⊆P→ V⊆P →
    Means P U V F T₀ X:=by
 filter_upwards [qrF,qlI,qsc]
  with X hh hp hr P F a₁ T₀ U V hm hu hv
 obtain ⟨h₁,h₂,h₃⟩:=hr hm
 have he:jR (fun _=>1) (mark F) ((U.card:ℝ)*V.card) chance
    (chunks (Wide.order (jS X)+1) T₀) (U ×ˢ V)≤ lowCost P U V X:=by
  apply (hh a₁ hm (filter_subset _ _) (hp hm) hu hv).trans
  have:=mul_le_mul_of_nonneg_right h₁ (show 0≤ jf P U V by unfold jf; positivity)
  unfold qo.qcO lowCost jf
  unfold jf at this
  linarith only [this]
 have hn:0≤(U.card:ℝ)*V.card:=by positivity
 have h₄:=mul_le_mul h₂ (qdg hu V) hn (qar 0.4 X).le
 have h₅:=mul_le_mul h₃ (qdg hu V) hn (qar 0.4 X).le
 have hl:=qfK (fun _ _=>(vc _).le) zero_le_one le_rfl hn he
 have ht:(∑ s∈U ×ˢ V,vt F T₀ X s)≤2*lowCost P U V X:=by
  apply le_trans (by simpa only [one_mul,vt,Wide.tail,volume] using hl :
    (∑ s∈U ×ˢ V,vt F T₀ X s)≤(U.card:ℝ)*V.card*
      exp (exp 1*volume T₀ - Wide.order (jS X))+lowCost P U V X)
  unfold lowCost
  linarith only [h₄]
 have ht':=qps (fun _ _=>qhD _) zero_le_one le_rfl hn
  (fun _ _=>zero_le_one) (fun s _ p _=>qdK F s p) he
 have hq : |(∑ s∈U ×ˢ V,value F 1 T₀ s) - (U.card:ℝ)*V.card*qs T₀| ≤
    5*lowCost P U V X:=by
  simp only [one_mul] at ht'
  apply ht'.trans
  unfold volume at h₄
  unfold lowCost
  linarith only [h₄,h₅]
 obtain ⟨hs,hs'⟩:=qxh F T₀ X (U ×ˢ V)
 refine ⟨abs_le.mpr ?_,ht⟩
 have hc:0≤ lowCost P U V X:=mul_nonneg (qar ..).le (hn.trans (qdg hu V))
 constructor <;> linarith only [hs,hs',ht,hc,(abs_le.mp hq).1,(abs_le.mp hq).2]
end qa.qe.ql.Wide.qF.Rebox
namespace qa.qe.ql.Wide.qF.Rebox
open qa.qk qa.qh qa.qr qq qj qt
open qJ
variable {P U V:Finset ℂ} {D:Finset qf} {X:ℝ} {F:qb} {S₀ T₀:Finset (Place F.K)} {H:ℝ} {a₁:qo P F X}
lemma Means.mass (h:Means P U V F T₀ X) (hu:U⊆P) :
  (∑ s∈U ×ˢ V,vi F T₀ X s)≤10*jf P U V ∧
  (∑ s∈U ×ˢ V,vt F T₀ X s)≤10*jf P U V:=by
 have hp:0≤(U.card:ℝ)*V.card:=by positivity
 have h₀:=qdg hu V
 have hr:=(mul_le_of_le_one_right hp (qsC T₀)).trans h₀
 have he:lowCost P U V X≤ jf P U V:=
  mul_le_of_le_one_left (hp.trans h₀) (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
 constructor <;> linarith only [h₀,hp,hr,he,(abs_le.mp h.top).2,h.tail]
set_option maxHeartbeats 1800000 in
lemma qtZ (rm:Room P F H) (hh:Ample P H)
  (ht:qdc rm (T₀ ∪ S₀)) (hd:Disjoint T₀ S₀) (hu:U⊆P) (hv:V⊆P)
  (hp : ∀ T∈chunks (Wide.order (jS X)+1) T₀,price T≤ L P.card/32)
  (hm:Means P U V F T₀ X) :
  let valid (w:qf→ℝ):=
    Wide.jA (U ×ˢ V) (mark F) S₀ (L P.card/32)
      (allCost H P U V*exp (volume T₀)) w
  valid (vi F T₀ X)∧valid (vt F T₀ X):=by
 have hf:=qpI rm hh ht hu hv
 have hc:0≤ allCost H P U V:=by unfold allCost qcT; positivity
 have he:=(qmj rm hh U V).trans
  (le_mul_of_one_le_right hc (one_le_exp_iff.mpr (qbp T₀)))
 have ht' (T) (hT:T∈chunks (Wide.order (jS X)+1) T₀) :
    price T+L P.card/32≤ L P.card/16:=by linarith only [hp _ hT]
 refine ⟨⟨?_,fun s _=>(qbq F T₀ X s).1,(hm.mass hu).1.trans he,
  fun s _ p _=>qdK _ _ _⟩,⟨?_,fun s _=>(qbq F T₀ X s).2,
  (hm.mass hu).2.trans he,fun s _ p _=>qdK _ _ _⟩⟩
 ·have h:=hf.weigh hd hc (by norm_num : |-(1:ℝ)| ≤ 1)
    (filter_subset _ _:chunks (Wide.order (jS X)) T₀⊆T₀.powerset)
    (fun T h=>ht' T (jw.mpr ⟨(jw.mp h).1,
      (jw.mp h).2.trans (Nat.lt_succ_self _)⟩)) le_rfl
  have hw:vi F T₀ X=fun s =>
      poly (chunks (Wide.order (jS X)) T₀) (qJ.scale (-1) (mark F s)):=
    funext fun s=>qlK _ _ _ _
  rw [hw]
  simp only [one_mul] at h
  exact h
 ·have h:=hf.weigh hd hc (by norm_num : |(1:ℝ)| ≤ 1)
    (𝒟:=T₀.powersetCard (Wide.order (jS X)))
    (fun _ h=>mem_powerset.mpr (mem_powersetCard.mp h).1)
    (fun T h=>ht' T (jw.mpr ⟨(mem_powersetCard.mp h).1,
      by rw [(mem_powersetCard.mp h).2]; exact Nat.lt_succ_self _⟩)) le_rfl
  simp only [one_mul] at h
  exact h
set_option maxHeartbeats 1800000 in
lemma qxe :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀ T₀:Finset (Place F.K)} {U V:Finset ℂ},
    Half F (Main P F (old X)) S₀→ vb a₁ T₀→ Disjoint T₀ S₀ →
    U⊆P→ V⊆P→ Means P U V F T₀ X →
    let estimated (w:qf→ℝ):=
      qP (∑ s∈U ×ˢ V,w s*value F 1 S₀ s)
       (∑ s∈U ×ˢ V,w s) (qs S₀) (lowCost P U V X)
    estimated (vi F T₀ X)∧estimated (vt F T₀ X):=by
 have h₁ : ∀ᶠ X:ℝ in atTop,32*exp (1100000*X)≤ exp (10000000000000000*X):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 have h₂ : ∀ᶠ X:ℝ in atTop,3*(2000000*X+exp (0.4*X))≤ exp (1000000*X):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [vJ.eventually vN,qlI,h₁,h₂]
  with X ha hp h₁ h₂ P F a₁ S₀ T₀ U V hs hm hd hu hv hl
 let rm:=qgs a₁
 let Y:=exp (100*old X)
 have sc:=(ha P a₁.ctx.space)
 have hr:=qbF (qaE _ _ _) hs
 have hl₁:exp (1100000*X)≤ L P.card/32:=by
  have h:=a₁.ctx.space
  rw [old,←mul_assoc,show (1000000000000:ℝ)*10000=10000000000000000 by norm_num] at h
  linarith only [h,h₁]
 have hh:=qtZ rm sc.ample (qtX hm sc.high hr) hd hu hv
  (fun T hT=>(hp hm _ hT).trans hl₁) hl
 have ht:exp (-Y/3)*exp (volume T₀)≤ dust 0.4 X:=by
  rw [←exp_add,dust,exp_le_exp]
  unfold Y
  rw [qbG,highMark]
  linarith only [h₂,hm.volume,a₁.large]
 have hcost:exp (-Y/2)*(allCost (exp (3*old X)) P U V*exp (volume T₀)) ≤
    lowCost P U V X:=by
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right (qmk rm sc.ample sc.high U V) (exp_pos _).le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ht (by unfold jf; positivity)
 have finish (w:qf→ℝ)
    (h:Wide.jA (U ×ˢ V) (mark F) S₀ (L P.card/32)
      (allCost (exp (3*old X)) P U V*exp (volume T₀)) w) :
    qP (∑ s∈U ×ˢ V,w s*value F 1 S₀ s)
       (∑ s∈U ×ˢ V,w s) (qs S₀) (lowCost P U V X):=by
  have h':=(h.sieve (rm.interval sc.high hr) a₁.ctx.Lpos.le zero_le_one le_rfl).weaken
    (qcI ..).le hcost
  simpa only [measure,value,model,one_mul,qs] using h'
 exact ⟨finish _ hh.1,finish _ hh.2⟩
lemma qqI (hs:D⊆P ×ˢ P) :
  qz.hits (joint F S₀ T₀ P) D =
    ∑ s∈D,value F 1 T₀ s*value F 1 S₀ s:=by
 have hk:kept F T₀ D⊆P ×ˢ P:=(filter_subset _ _).trans hs
 rw [qz.hits,joint,inter_assoc,qgh hs,qgh hk,←qlO,kept,sum_filter]
 exact sum_congr rfl fun s _=>by rw [qhe F T₀,ite_mul,one_mul,zero_mul]
lemma qqJ (hs:D⊆P ×ˢ P) (X:ℝ) :
  qz.hits (joint F S₀ T₀ P) D≤(∑ s∈D,vi F T₀ X s*value F 1 S₀ s) ∧
  (∑ s∈D,vi F T₀ X s*value F 1 S₀ s) ≤
    qz.hits (joint F S₀ T₀ P) D + ∑ s∈D,vt F T₀ X s*value F 1 S₀ s:=by
 rw [qqI hs,←sum_add_distrib]
 refine ⟨sum_le_sum fun s _ => ?_,sum_le_sum fun s _ => ?_⟩
 ·exact mul_le_mul_of_nonneg_right (qbr F T₀ X s).2.1 (qbr F S₀ X s).1
 rw [←add_mul]
 exact mul_le_mul_of_nonneg_right (qbr F T₀ X s).2.2 (qbr F S₀ X s).1
set_option maxHeartbeats 1800000 in
lemma qme :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} {a₁:qo P F X}
    {T₀:Finset (Place F.K)}, vb a₁ T₀ →
    ∀ U V:Finset ℂ,20*lowCost P U V X ≤
      qs T₀*(qK.error X*qK.error X*jf P U V):=by
 have hh : ∀ᶠ X:ℝ in atTop,20+2000000*X+2*exp (0.27*X)≤ exp (0.4*X):=
  by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
 filter_upwards [hh] with X h P F a₁ T₀ hm U V
 unfold lowCost
 rw [←mul_assoc 20,←mul_assoc (qs T₀)]
 apply mul_le_mul_of_nonneg_right _ (by unfold jf; positivity)
 apply (mul_le_mul_of_nonneg_right (show (20:ℝ)≤ exp 20 by linarith [add_one_le_exp 20])
  (qar 0.4 X).le).trans
 rw [qs,qK.error,dust,←exp_add,←exp_add,←exp_add,exp_le_exp]
 linarith only [h,hm.volume,a₁.large]
lemma qnM {n t r z q b u v j₀:ℝ}
  (h₀:0≤ n) (ht:0≤ t) (hr:0≤ r) (hz:0≤ z)
  (hc:20*z≤ t*b) (hm : |u - n*t| ≤ 7*z) (hl:v≤2*z)
  (he:qP q u r z) {w:ℝ} (he':qP w v r z)
  (hs:j₀≤ q∧q≤ j₀+w) :
  j₀≤ r*t*(4*n+b)∧r*t*(1/4*n)≤ j₀+r*t*b:=by
 have hp:=mul_nonneg h₀ ht
 constructor
 ·apply hs.1.trans (he.upper.trans _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  linarith only [hp,hz,hc,(abs_le.mp hm).2]
 ·have hh:r*t*(1/4*n)≤ r*(0.95*u-z) - r*(1.05*v+z)+r*t*b:=by
    rw [mul_assoc,mul_assoc r t b,←mul_sub,←mul_add]
    apply mul_le_mul_of_nonneg_left _ hr
    linarith only [hp,hz,hc,(abs_le.mp hm).1,hl]
  linarith only [hh,hs.2,he.lower,he'.upper]
set_option maxHeartbeats 1800000 in
lemma qqH :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (a₁:qo P F X)
    {S₀ T₀:Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
    vb a₁ T₀→ Disjoint T₀ S₀ →
    qdf P (joint F S₀ T₀ P) (qs S₀*qs T₀) X:=by
 filter_upwards [qrD,qxe,qme]
  with X hm he h P F a₁ S₀ T₀ hs ht hd
 have both (U V:Finset ℂ) (hu:U⊆P) (hv:V⊆P) :
    let r:=qs S₀*qs T₀
    let b:=qK.error X*qK.error X*jf P U V
    let n:=(U.card:ℝ)*V.card
    let j:=qz.hits (joint F S₀ T₀ P) (U ×ˢ V)
    j≤ r*(4*n+b)∧r*(1/4*n)≤ j+r*b:=by
  have hl:=hm ht hu hv
  obtain ⟨hq,hr⟩:=he a₁ hs ht hd hu hv hl
  exact qnM (by positivity:0≤(U.card:ℝ)*V.card) (jl T₀).le
    (jl S₀).le (mul_nonneg (qar ..).le (by unfold jf; positivity))
    (h ht U V) hl.top hl.tail hq hr (qqJ (product_subset_product hu hv) X)
 constructor
 ·intro U hu V hv
  simpa only [jf,mul_assoc] using (both U V hu hv).1
 ·intro U hu V hv
  simpa only [jf,mul_assoc] using (both U V hu hv).2
lemma rebox :
  ∀ᶠ X:ℝ in atTop, ∀ {P:Finset ℂ} {F:qb} (_:jH P F X),
    qez P F X:=by
 filter_upwards [windows,qqO,qsb,qqH,qqG,qjT]
  with X hw hl hm he hd ht P F q
 obtain ⟨a₁⟩:=hw q
 rcases le_total (exp (0.8*X)) (delta F.K) with h|h
 ·exact hl a₁ h
 obtain ⟨S₀,hs⟩:=qF.select F (L P.card) (exp (100*old X))
 obtain ⟨T₀,hT⟩:=a₁.choice
 have hc:=hm a₁ hT h
 exact ht a₁ hs (hd a₁ hs hT hc (he a₁ hs hc (a₁.qvT hs hT)))
end qa.qe.ql.Wide.qF.Rebox
end
section
open Finset Real Filter NumberField
open scoped Pointwise ComplexConjugate nonZeroDivisors
namespace qa.qe.ql.Wide.qF.Rebox
open qa.qk qq qj qt
variable {t:ℝ}
def ja (t:ℝ):=(1/10000)*t
lemma qfF:Tendsto ja atTop atTop:=
 Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
lemma qsB (t:ℝ):old (ja t)=t:=by unfold old ja; ring
end qa.qe.ql.Wide.qF.Rebox
end
end
end
open Filter Finset Real NumberField EuclideanGeometry NumberField.hermiteTheorem
open scoped Pointwise ComplexConjugate nonZeroDivisors
open qa qa.qk qa.qe
open qa.qe.ql.Wide qa.qe.ql.Wide.qF
open qa.qe.ql.Wide.qF.Rebox
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1.H1:=by
 dsimp only [OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1_H2_R1.H1]
 have hroom : ∀ᶠ t:ℝ in atTop,100≤ exp (3*t)∧t^3≤ exp (3*t) ∧
    t^3≤ exp (0.000000001*t):=by
  have h₁ : ∀ᶠ t:ℝ in atTop,100≤ exp (3*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ t:ℝ in atTop,t^3≤ exp (3*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have h₃ : ∀ᶠ t:ℝ in atTop,t^3≤ exp (0.000000001*t):=by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁,h₂,h₃] with t h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩
 filter_upwards [hroom,qfF.eventually rebox,
  qfF.eventually (eventually_ge_atTop 1),eventually_ge_atTop 0]
  with t ht hr hx ht₀ V K nf hready hl
 obtain ⟨hst,hnr,hdegree,hmany,hspace,hfew,hdisc,hden,hcap⟩:=hready
 let F:qb:={K:=K,nf:=nf,stable:=hst}
 choose! m hm hml hmi using hden
 let rm:Room V F (exp (3*t)):={
  min:=ht.1
  dim:=hdegree.trans ht.2.1
  disc:=hdisc
  den:=m
  pos:=hm
  vo:=hml
  ok:=hmi
  cap:=hcap }
 have hnon:qj.qv F:=by
  intro he
  obtain ⟨z,hz,hz'⟩:=hnr
  exact hz' (qa.qe.ql.qt.qnW he hz)
 let ctx:jU V F t:=⟨rm,hmany,hspace,hfew,hdegree,hnon⟩
 obtain ⟨k,r,β,M,U,A,f,g,hk,hp,hΔ,hkY,hrY,hm,hi,hsize,hU,hA,hf,hg,hv,hAc,hPc,hUc⟩:=hl
 have heY:(0.00001:ℝ)*ja t=0.000000001*t:=by unfold ja; ring
 let ch:Chart V (Fin r):={
  β:=β
  M:=M
  U:=U
  A:=A
  proper:=⟨hm,hi,hsize⟩
  inside:=hU
  offsets:=hA
  label:=f
  coeff:=g
  mem:=hf
  bound:=hg
  value:=hv }
 let l:jJ V (exp (0.00001*ja t)):={
  k:=k
  r:=r
  chart:=ch
  small:=⟨hk,hp,hΔ⟩
  doubling:=by simpa only [heY] using hkY
  rank:=by simpa only [heY] using hrY
  cover:=by simpa only [heY] using hAc
  size:=by simpa only [heY] using hPc
  upper:=by simpa only [heY] using hUc }
 have hd:(F.degree:ℝ)≤ exp (0.00001*ja t):=by
  rw [ja,←mul_assoc,show (0.00001:ℝ)*(1/10000)=0.000000001 by norm_num]
  exact hdegree.trans ht.2.2
 have ctx':jU V F (old (ja t)):=by rw [qsB]; exact ctx
 let q:jH V F (ja t):=⟨l,ctx',hd,hx⟩
 obtain ⟨hv,w,D,E,S,hw,ha,hD,hE,hg,hu,hi,hc,hd'⟩:=hr q
 refine ⟨hv,hi.degree,w,D,E,S,hw,ha,hD,hE,?_,?_,⟨?_,?_⟩,hc,hd'⟩
 ·intro A hA B hB
  exact ⟨by simpa only [qz.hits,mul_assoc,ja,qK.error,qq.big] using hg.1 A hA B hB,
    by simpa only [qz.hits,mul_assoc,ja,qK.error,qq.big] using hg.2 A hA B hB,
    by simpa only [qz.hits,mul_assoc,ja,qK.error,qq.big] using hu A hA B hB⟩
 ·exact fun _ h=>qH.mp (hi.sub h)
 ·intro u h
  obtain ⟨c,hc,rfl⟩:=mem_image.mp h
  exact hi.height c hc
 ·rw [image_image]
  exact hi.early_bound
end
