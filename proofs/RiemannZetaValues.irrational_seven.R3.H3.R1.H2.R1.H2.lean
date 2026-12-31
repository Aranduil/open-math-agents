import OMAReductions.R_RiemannZetaValues_irrational_seven_R3_H3_R1_H2_R1
import Mathlib
/-! 有限 étale 覆盖上的传递核与分圆特征。改编自 OpenAI openai/math，Apache-2.0。 -/
noncomputable section
section
section
namespace Ztv
variable {R S L M:Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
structure Sol (ι:R →+* L) (A:Type*) [CommRing A] [Algebra R A] extends A →+* L where
 commutes' (r:R):toRingHom (algebraMap R A r)= ι r
namespace Sol
variable {ι:R →+* L} {A B:Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
instance:FunLike (Sol ι A) A L where
 coe x:=x.toRingHom
 coe_injective:=by
   rintro ⟨x,hx⟩ ⟨y,hy⟩ h
   have:x= y:=DFunLike.coe_injective h
   cases this
   rfl
instance:RingHomClass (Sol ι A) A L where
 map_zero x:=map_zero x.toRingHom
 map_one x:=map_one x.toRingHom
 map_add x:=map_add x.toRingHom
 map_mul x:=map_mul x.toRingHom
@[simp] lemma commutes (x:Sol ι A) (r:R):x (algebraMap R A r)= ι r:=x.commutes' r
lemma map_smul (x:Sol ι A) (r:R) (a:A):x (r • a)= ι r* x a:=by
 rw [Algebra.smul_def,map_mul,commutes]
lemma ext {x y:Sol ι A} (h : ∀ a,x a= y a):x= y:=DFunLike.ext _ _ h
@[simp] lemma coe_toRingHom (x:Sol ι A) : ⇑x.toRingHom= x:=rfl
@[simp] lemma coe_mk (x:A →+* L) (hx) : ⇑(mk (ι:=ι) x hx)= x:=rfl
def ofEq (x:Sol ι A) {ι':R →+* L} (e:ι= ι'):Sol ι' A :=
 ⟨x.toRingHom,e ▸ x.commutes⟩
@[simp] lemma ofEq_apply (x:Sol ι A) {ι':R →+* L} (e:ι= ι') (a:A) :
   x.ofEq e a= x a:=rfl
def equivAlgHom [Algebra R L] :
   Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
 toFun x:={ x.toRingHom with commutes':=x.commutes}
 invFun f:=⟨f.toRingHom,f.commutes⟩
 left_inv _:=rfl
 right_inv _:=rfl
@[simp] lemma zGe [Algebra R L] (x:Sol (algebraMap R L) A) (a:A) :
   equivAlgHom x a= x a:=rfl
@[simp] lemma zFz [Algebra R L] (x:A →ₐ[R] L) (a:A) :
   equivAlgHom.symm x a= x a:=rfl
def map (x:Sol ι A) (σ:L →+* M):Sol (σ.comp ι) A :=
 ⟨σ.comp x.toRingHom,fun r => congrArg σ (x.commutes r)⟩
@[simp] lemma map_apply (x:Sol ι A) (σ:L →+* M) (a:A) :
   x.map σ a= σ (x a):=rfl
def comp (x:Sol ι B) (f:A →ₐ[R] B):Sol ι A :=
 ⟨x.toRingHom.comp f.toRingHom,fun r => by simp⟩
@[simp] lemma comp_apply (x:Sol ι B) (f:A →ₐ[R] B) (a:A) :
   x.comp f a= x (f a):=rfl
def restrictScalars (S:Type*) [CommRing S] [Algebra S R] [Algebra S A]
   [IsScalarTower S R A] (x:Sol ι A):Sol (ι.comp (algebraMap S R)) A :=
 ⟨x.toRingHom,fun s => by rw [IsScalarTower.algebraMap_apply S R A,x.commutes'];rfl⟩
@[simp] lemma restrictScalars_apply (S:Type*) [CommRing S] [Algebra S R] [Algebra S A]
   [IsScalarTower S R A] (x:Sol ι A) (a:A) :
   x.restrictScalars S a= x a:=rfl
section Topology
open Topology
variable [TopologicalSpace L]
instance:TopologicalSpace (Sol ι A) := .induced (fun x => (x:A→ L)) inferInstance
lemma isEmbedding:IsEmbedding fun x:Sol ι A => (x:A→ L) :=
 ⟨⟨rfl⟩,DFunLike.coe_injective⟩
instance [T2Space L]:T2Space (Sol ι A):=isEmbedding.t2Space
lemma continuous_apply (a:A):Continuous fun x:Sol ι A => x a :=
 (_root_.continuous_apply _).comp isEmbedding.continuous
lemma continuous_iff {X:Type*} [TopologicalSpace X] (f:X→ Sol ι A) :
   Continuous f↔ ∀ a,Continuous fun x => f x a :=
 isEmbedding.continuous_iff.trans continuous_pi_iff
lemma continuous_comp (f:A →ₐ[R] B) :
   Continuous fun x:Sol ι B => x.comp f :=
 (continuous_iff _).mpr fun _ => continuous_apply _
end Topology
open TensorProduct
section Tensor
variable [Algebra R S] {σ:S →+* L}
def znp (x:Sol σ (S ⊗[R] A)):Sol (σ.comp (algebraMap R S)) A :=
 (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] lemma ztL (x:Sol σ (S ⊗[R] A)) (a:A) :
   x.znp a= x (1 ⊗ₜ[R] a):=rfl
noncomputable def zod (x:Sol (σ.comp (algebraMap R S)) A):Sol σ (S ⊗[R] A):=by
 letI:=σ.toAlgebra
 letI:=(σ.comp (algebraMap R S)).toAlgebra
 letI:IsScalarTower R S L:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 exact equivAlgHom.symm <|
   Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)
@[simp] lemma zvz (x:Sol (σ.comp (algebraMap R S)) A) (s:S) (a:A) :
   x.zod (s ⊗ₜ[R] a)= σ s* x a:=by
 let:=σ.toAlgebra
 let:=(σ.comp (algebraMap R S)).toAlgebra
 let:IsScalarTower R S L:=IsScalarTower.of_algebraMap_eq fun _ => rfl
 exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a
noncomputable def tensorEquiv:Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
 toFun:=znp
 invFun:=zod
 left_inv x:=by
   apply Sol.ext;intro v
   induction v with
   | zero => simp only [map_zero]
   | add a b ha hb => rw [map_add,map_add,ha,hb]
   | tmul s a =>
     rw [zvz,ztL,← Sol.map_smul]
     rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
 right_inv x:=by apply Sol.ext;intro;simp
end Tensor
end Sol
end Ztv
end
end
section
noncomputable section
namespace Ztv.Arith
section
lemma zfO (p:Nat.Primes):Fact p.val.Prime:=⟨p.2⟩
local instance:type_of% @zfO := @zfO
abbrev qw:Option Nat.Primes→ Type
 | none => ℂ
 | some p => PadicAlgCl p.val
abbrev zct:Option Nat.Primes→ Type
 | none => ℂ
 | some p => ℂ_[p.val]
section
variable (p:Option Nat.Primes)
instance:NontriviallyNormedField (qw p):=by cases p <;> infer_instance
instance:NontriviallyNormedField (zct p):=by cases p <;> infer_instance
instance:CharZero (qw p):=by cases p <;> infer_instance
instance:CharZero (zct p):=by cases p <;> infer_instance
instance:IsAlgClosed (qw p):=by cases p <;> infer_instance
instance:IsAlgClosed (zct p):=by cases p <;> infer_instance
instance:CompleteSpace (zct p):=by cases p <;> infer_instance
instance:NormedAlgebra (qw p) (zct p):=by cases p <;> infer_instance
lemma qw.isUltrametricDist {p:Option Nat.Primes} (h:p≠ none) :
   IsUltrametricDist (qw p):=by
 cases p with
 | none => exact (h rfl).elim
 | some _ => infer_instance
end
structure Emb (K:Type*) [Field K] where
 base:Option Nat.Primes
 hom:K →+* qw base
namespace Emb
variable {K L:Type*} [Field K] [Field L] (v:Emb K)
def zrq:K →+* zct v.base :=
 (algebraMap _ _).comp v.hom
lemma zBO (x:K):v.zrq x= algebraMap _ _ (v.hom x):=rfl
def abv:AbsoluteValue K ℝ:=NumberField.place v.hom
@[simp] lemma zcO (x:K) : ‖v.hom x‖ = v.abv x:=rfl
@[simp] lemma zIP (x:K) : ‖v.zrq x‖ = v.abv x:=by
 rw [zBO,norm_algebraMap',zcO]
lemma isNonarchimedean (h:v.base≠ none):IsNonarchimedean v.abv:=by
 have:=qw.isUltrametricDist h
 intro x y
 rw [← zcO,← zcO,← zcO,map_add]
 exact IsUltrametricDist.norm_add_le_max ..
def arch (c:ℝ):ℝ:=if v.base= none then c else 0
@[simp] lemma zpF:v.arch 0= 0:=by simp [arch]
lemma zaE {c:ℝ} (h:0≤ c):0≤ v.arch c:=by
 unfold arch
 split
 · exact h
 · exact le_rfl
lemma zqi (a b:ℝ):v.arch (a+ b)= v.arch a+ v.arch b:=by
 unfold arch
 split <;> simp
def comap (f:K →+* L) (w:Emb L):Emb K:=⟨w.base,w.hom.comp f⟩
section
variable (f:K →+* L) (w:Emb L)
@[simp] lemma zBM:(w.comap f).base= w.base:=rfl
@[simp] lemma zbJ (x:K):(w.comap f).abv x= w.abv (f x):=rfl
@[simp] lemma zIk (c:ℝ):(w.comap f).arch c= w.arch c:=rfl
end
def zg (f:Emb K→ ℝ):Prop :=
 ∃ g:Option Nat.Primes→ ℝ,Summable g∧ ∀ w,|f w|≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι:Type*} (l:Filter ι) [l.NeBot]
lemma zme :
   ∃ m:(ι→ ℝ) →ₗ[ℝ] ℝ,∀ f x,Tendsto f l (𝓝 x)→ m f= x:=by
 let C:Submodule ℝ (ι→ ℝ) :=
   { carrier:={f | ∃ x,Tendsto f l (𝓝 x)}
     zero_mem':=⟨_,tendsto_const_nhds⟩
     add_mem':=by
       rintro f g ⟨x,hx⟩ ⟨y,hy⟩
       exact ⟨_,hx.add hy⟩
     smul_mem':=by
       rintro c f ⟨x,hx⟩
       exact ⟨_,hx.const_smul c⟩}
 choose m₀ hm₀ using (fun f:C ↦ show ∃ x,Tendsto f.val l (𝓝 x) from f.property)
 let m₁:C →ₗ[ℝ] ℝ :=
   { toFun:=m₀
     map_add':=fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
     map_smul':=fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c)}
 obtain ⟨m,hm⟩:=m₁.exists_extend
 refine ⟨m,fun f x h ↦ ?_⟩
 have h':f∈ C:=⟨_,h⟩
 exact (LinearMap.congr_fun hm ⟨f,h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
def zgi:(ι→ ℝ) →ₗ[ℝ] ℝ:=(zme l).choose
lemma ziF {f:ι→ ℝ} {x:ℝ} (h:Tendsto f l (𝓝 x)):zgi l f= x :=
 (zme l).choose_spec _ _ h
lemma zzm (U:Ultrafilter ι) {f:ι→ ℝ} {S:Set ℝ} (hS:IsCompact S)
   (h : ∀ i,f i∈ S):zgi (U:Filter ι) f∈ S:=by
 obtain ⟨x,hx,ht⟩:=hS.ultrafilter_le_nhds' (U.map f)
   (show ∀ᶠ i in (U:Filter ι),f i∈ S from .of_forall h)
 rw [ziF _ (x:=x) ht]
 exact hx
end
open scoped BigOperators
section
variable {E F A:Type*} [Field E] [Field F] [Field A]
lemma zih [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
   (i:E →+* F) (σ:E →+* A) : ∃ τ:F →+* A,τ.comp i= σ:=by
 let:=i.toAlgebra
 let:=σ.toAlgebra
 have:Algebra.IsAlgebraic E F:=Algebra.IsAlgebraic.tower_top (K:=ℚ) E
 let τ:F →ₐ[E] A:=IsAlgClosed.lift
 exact ⟨τ.toRingHom,τ.comp_algebraMap⟩
lemma zxg [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
   (σ:E →+* A) :
   Nat.card {τ:F →+* A // τ.comp (algebraMap E F)= σ}= Module.finrank E F:=by
 let:=σ.toAlgebra
 let e:{τ:F →+* A // τ.comp (algebraMap E F)= σ} ≃ (F →ₐ[E] A) :=
   { toFun:=fun τ ↦ { τ.val with commutes':=RingHom.congr_fun τ.property}
     invFun:=fun τ ↦ ⟨τ.toRingHom,τ.comp_algebraMap⟩
     left_inv:=fun _ ↦ rfl
     right_inv:=fun _ ↦ rfl}
 rw [Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma zBa (i:E →+* F) (f:(E →+* A)→ ℝ) :
   𝔼 τ:F →+* A,f (τ.comp i)= 𝔼 σ,f σ:=by
 classical
 let:=i.toAlgebra
 have fibers (σ:E →+* A) :
     Fintype.card {τ:F →+* A // τ.comp i= σ}= Module.finrank E F:=by
   rw [Fintype.card_eq_nat_card]
   exact zxg σ
 apply mul_left_cancel₀ (show (Fintype.card (F →+* A):ℝ)≠ 0 from by positivity)
 rw [Fintype.card_mul_expect,← Fintype.sum_fiberwise' (fun τ:F →+* A ↦ τ.comp i) f]
 simp only [Finset.sum_const,Finset.card_univ,fibers,nsmul_eq_mul]
 rw [← Finset.mul_sum,← Fintype.card_mul_expect]
 rw [NumberField.Embeddings.card,NumberField.Embeddings.card,
   ← Module.finrank_mul_finrank ℚ E F,Nat.cast_mul,
   ← mul_assoc,mul_comm (Module.finrank E F:ℝ)]
end
variable (K:Type*) [Field K] [CharZero K]
structure js where
 field:IntermediateField ℚ K
 fd:FiniteDimensional ℚ field
namespace js
variable {K}
instance (s:js K):NumberField s.field :=
 @NumberField.mk _ _ _ s.fd
instance:Nonempty (js K):=⟨⟨⊥,inferInstance⟩⟩
instance:Preorder (js K):=Preorder.lift field
instance:IsDirectedOrder (js K) :=
 ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field,inferInstance⟩,
   show s.field≤ s.field ⊔ t.field from le_sup_left,
   show t.field≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma ztV {E:Type*} [Field E] [NumberField E] (i:E →+* K) :
   ∀ᶠ s:js K in atTop,∀ x,i x∈ s.field:=by
 let j:=i.toRatAlgHom
 let s₀:js K:=⟨j.fieldRange,j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
 exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
   (show j.fieldRange≤ _ from hs) (show i x∈ j.fieldRange from ⟨x,rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s:js K) {A:Type*} [Field A] [IsAlgClosed A]
def lift (σ:s.field →+* A):K →+* A :=
 (zih (algebraMap s.field K) σ).choose
lemma lift_apply (σ:s.field →+* A) (x:s.field):s.lift σ x= σ x :=
 RingHom.congr_fun (zih (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
def approx:((K →+* A)→ ℝ) →ₗ[ℝ] ℝ where
 toFun f:=𝔼 τ,f (s.lift τ)
 map_add' f g:=Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
 map_smul' a f:=(Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma zxM {f:(K →+* A)→ ℝ} {a b:ℝ}
   (h : ∀ σ,f σ∈ Set.Icc a b):s.approx f∈ Set.Icc a b :=
 ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
  Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E:Type*} [Field E] [NumberField E] (i:E →+* K)
   (f:(E →+* A)→ ℝ) (h : ∀ x,i x∈ s.field) :
   s.approx (fun σ ↦ f (σ.comp i))= 𝔼 τ,f τ:=by
 let j:=i.codRestrict s.field h
 rw [← zBa j f]
 refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
 exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end js
variable [Algebra.IsAlgebraic ℚ K]
def zbh (p:Option Nat.Primes):((K →+* qw p)→ ℝ) →ₗ[ℝ] ℝ :=
 (zgi (Ultrafilter.of (atTop:Filter (js K)):Filter _)).comp
   (LinearMap.pi (fun s:js K ↦ s.approx))
variable {K} {p:Option Nat.Primes}
lemma zfa {f:(K →+* qw p)→ ℝ} {a b:ℝ}
   (h : ∀ σ,f σ∈ Set.Icc a b):zbh K p f∈ Set.Icc a b :=
 zzm _ isCompact_Icc (fun s:js K ↦ s.zxM h)
lemma zyk {E:Type*} [Field E] [NumberField E] (i:E →+* K)
   (f:(E →+* qw p)→ ℝ) :
   zbh K p (fun σ ↦ f (σ.comp i))= 𝔼 τ,f τ:=by
 rw [zbh,LinearMap.comp_apply]
 apply ziF
 refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
 exact (js.ztV i).mono fun s hs ↦ (s.approx_comp i f hs).symm
def zaB (p:Option Nat.Primes):(Emb K→ ℝ) →ₗ[ℝ] ℝ :=
 (zbh K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma zeQ (p:Option Nat.Primes) (f:Emb K→ ℝ) :
   zaB p f= zbh K p (fun σ ↦ f ⟨p,σ⟩):=rfl
variable (K) in
def mean:(Emb K→ ℝ) →ₗ[ℝ] ℝ :=
 (zgi atTop).comp (LinearMap.pi (fun s:Finset (Option Nat.Primes) ↦
   ∑ p∈ s,zaB p))
lemma zhC {f:Emb K→ ℝ} {x:ℝ}
   (h:HasSum (fun p ↦ zaB p f) x):mean K f= x:=by
 rw [mean,LinearMap.comp_apply]
 apply ziF
 exact (show Tendsto (fun s:Finset _ ↦ ∑ p∈ s,zaB p f) atTop (𝓝 x)
   from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end Ztv.Arith
end
end
section
section
noncomputable section
namespace Ztv.Arith.Emb
variable {K L:Type*} [Field K] [Field L]
section
variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma zxe:Function.Surjective (base (K:=L)) :=
 fun p ↦ ⟨⟨p,Classical.ofNonempty⟩,rfl⟩
instance:Nonempty (Emb L):=zxe.nonempty
end
section
variable {ι:Type*} {f g:Emb K→ ℝ}
lemma zg.mono (hg:zg g) (h : ∀ v,|f v|≤ |g v|):zg f:=by
 obtain ⟨G,hG,hb⟩:=hg
 exact ⟨G,hG,fun v ↦ (h v).trans (hb v)⟩
lemma zg.comp_base {g:Option Nat.Primes→ ℝ} (hg:Summable g) :
   zg (fun v:Emb K ↦ g v.base) :=
 ⟨_,hg.abs,fun _ ↦ le_rfl⟩
lemma zdP:zg (fun _:Emb K ↦ (0:ℝ)):=zg.comp_base summable_zero
lemma zg.add (hf:zg f) (hg:zg g):zg (fun v ↦ f v+ g v):=by
 obtain ⟨F,hF,hF'⟩:=hf
 obtain ⟨G,hG,hG'⟩:=hg
 exact ⟨_,hF.add hG,fun v ↦
   (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩
lemma zg.neg (hf:zg f):zg (fun v ↦ -f v) :=
 hf.mono fun _ ↦ (abs_neg _).le
lemma zg.sub (hf:zg f) (hg:zg g):zg (fun v ↦ f v - g v):=by
 simp only [sub_eq_add_neg]
 exact hf.add hg.neg
lemma zg.const_mul (hf:zg f) (a:ℝ):zg (fun v ↦ a* f v):=by
 obtain ⟨F,hF,hb⟩:=hf
 refine ⟨_,hF.mul_left |a|,fun v ↦ ?_⟩
 rw [abs_mul]
 gcongr
 exact hb v
lemma zgh {s:Finset ι} {f:ι→ Emb K→ ℝ} (h : ∀ i∈ s,zg (f i)) :
   zg (fun v ↦ ∑ i∈ s,f i v):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   simp only [Finset.sum_empty]
   exact zdP
 | insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))
lemma zuU (p:Option Nat.Primes) (c:ℝ) (hb : ∀ v,|f v|≤ c)
   (h : ∀ v,v.base≠ p→ f v= 0):zg f:=by
 refine ⟨(fun q ↦ if q= p then c else 0),?_,?_⟩
 · exact (hasSum_single p (fun q hq ↦ if_neg hq)).summable
 · intro v
   beta_reduce
   split
   · exact hb v
   · rename_i hv
     rw [h v hv,abs_zero]
lemma qN (c:ℝ):zg (fun v:Emb K ↦ v.arch c):=by
 refine zuU none |c| ?_ (fun _ h ↦ if_neg h)
 intro v
 unfold arch
 split
 · exact le_rfl
 · simp
lemma zg.bounded (hf:zg f) : ∃ C,∀ v,|f v|≤ C:=by
 obtain ⟨F,hF,hb⟩:=hf
 exact ⟨_,fun v ↦ (hb v).trans ((le_abs_self _).trans
   (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p:Option Nat.Primes}
section
variable {f g:(K →+* qw p)→ ℝ}
lemma zwB {b:ℝ} (h : ∀ σ,|f σ|≤ b) : |zbh K p f|≤ b :=
 abs_le.mpr (zfa (fun σ ↦ abs_le.mp (h σ)))
@[simp] lemma zxy (a:ℝ):zbh K p (fun _ ↦ a)= a :=
 let h:=zfa (p:=p) (K:=K) (f:=fun _ ↦ a) (fun _ ↦ ⟨le_rfl,le_rfl⟩)
 le_antisymm h.2 h.1
end
variable {f g:Emb K→ ℝ}
lemma zg.hasSum (hf:zg f):HasSum (fun p ↦ zaB p f) (mean K f):=by
 obtain ⟨F,hF,hb⟩:=hf
 have hs:Summable (fun p ↦ zaB p f) :=
   hF.of_norm_bounded (fun p ↦ zwB (fun σ ↦ hb ⟨p,σ⟩))
 rw [zhC hs.hasSum]
 exact hs.hasSum
lemma zlb (hf:zg f) (h : ∀ v,0≤ f v):0≤ zaB p f:=by
 obtain ⟨c,hc⟩:=hf.bounded
 rw [zeQ]
 exact (zfa (b:=c) (fun σ ↦
   ⟨h ⟨p,σ⟩,(le_abs_self _).trans (hc ⟨p,σ⟩)⟩)).1
lemma qZ (hf:zg f) (h : ∀ v,0≤ f v):0≤ mean K f :=
 hf.hasSum.nonneg (fun _ ↦ zlb hf h)
lemma zah (hf:zg f) (hg:zg g) (h : ∀ v,f v≤ g v) :
   mean K f≤ mean K g:=by
 rw [← sub_nonneg,← map_sub]
 exact qZ (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))
lemma ztu (p:Option Nat.Primes) (hf:zg f) (h : ∀ v,0≤ f v) :
   zaB p f≤ mean K f :=
 le_hasSum hf.hasSum _ (fun _ _ ↦ zlb hf h)
lemma ztK (p:Option Nat.Primes) (h : ∀ v,v.base≠ p→ f v= 0) :
   mean K f= zbh K p (fun σ ↦ f ⟨p,σ⟩):=by
 rw [← zeQ]
 refine zhC (hasSum_single p (fun q hq ↦ ?_))
 rw [zeQ,show (fun σ ↦ f ⟨q,σ⟩)= 0 from funext (fun _ ↦ h _ hq),map_zero]
@[simp] lemma zag (c:ℝ):mean K (fun v ↦ v.arch c)= c:=by
 rw [ztK (f:=fun v:Emb K ↦ v.arch c) none (fun _ h ↦ if_neg h)]
 exact zxy c
lemma jS (f g:Emb K→ ℝ) :
   mean K (fun v ↦ f v+ g v)= mean K f+ mean K g:=map_add _ f g
lemma znh (c:ℝ) (f:Emb K→ ℝ) :
   mean K (fun v ↦ c* f v)= c* mean K f:=map_smul (mean K) c f
lemma zDW {ι:Type*} (s:Finset ι) (f:ι→ Emb K→ ℝ) :
   mean K (fun v ↦ ∑ i∈ s,f i v) = ∑ i∈ s,mean K (f i):=by
 simp only [← map_sum,← Finset.sum_apply]
end
section
open scoped BigOperators
variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p:Option Nat.Primes)
end
end Ztv.Arith.Emb
end
end
end
section
section
noncomputable section
namespace Ztv.Arith
variable {K ι:Type*} [Field K] [CharZero K]
def qb (x:ι→ K):ℕ :=
 Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
open Classical in
def qj (x:ι→ K):ℝ :=
 let F:=IntermediateField.adjoin ℚ (Set.range x)
 if h:(Set.range x).Finite∧ NumberField F then
   letI:NumberField F:=h.2
   let y:ι→ F:=fun i ↦ ⟨x i,IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
   Height.logHeight y / qb x
 else 0
def zm (x:ι→ K):ℝ :=
 qj (fun i ↦ Option.elim i 1 x)
def height (x:K):ℝ:=zm (fun _:Unit ↦ x)
end Ztv.Arith
end
end
end
section
section
noncomputable section
namespace Ztv.Arith
variable {ι κ:Type*}
section
variable {α β γ:Type*} {x:ι→ α}
lemma zcl (hx:(Set.range x).Finite) (f:α→ β) :
   (Set.range (fun i ↦ f (x i))).Finite:=by
 rw [← Function.comp_def,Set.range_comp]
 exact hx.image _
lemma zli {f:α→ β} (hf:Function.Injective f) :
   (Set.range (fun i ↦ f (x i))).Finite↔ (Set.range x).Finite:=by
 refine ⟨fun h ↦ ?_,fun hx ↦ zcl hx _⟩
 rw [← Function.comp_def,Set.range_comp] at h
 exact h.of_finite_image hf.injOn
lemma zcg (hx:(Set.range x).Finite) (a:α) :
   (Set.range (fun i ↦ Option.elim i a x)).Finite:=by
 rw [Option.range_elim]
 exact hx.insert _
end
open IntermediateField
variable {K L:Type*} [Field K] [CharZero K] [Field L] [CharZero L]
 {x:ι→ K} {y:κ→ K}
def zC (x:ι→ K):IntermediateField ℚ K:=adjoin ℚ (Set.range x)
lemma zdt (x:ι→ K):qb x= Module.finrank ℚ (zC x):=rfl
lemma zni (x:ι→ K) (i:ι):x i∈ zC x :=
 subset_adjoin ℚ _ ⟨i,rfl⟩
def jE (x:ι→ K) (i:ι):zC x:=⟨x i,zni x i⟩
@[simp] lemma zHB (x:ι→ K) (i:ι):(jE x i:K)= x i:=rfl
lemma zbn (h:(Set.range x).Finite) :
   (Set.range (jE x)).Finite :=
 (zli Subtype.val_injective).mp h
lemma zww [Nonempty ι] (x:K) :
   zC (fun _:ι ↦ x)= ℚ⟮x⟯ := by
 rw [zC,Set.range_const]
lemma zrz [Nonempty ι] {x:K} (hx:IsAlgebraic ℚ x) :
   qb (fun _:ι ↦ x)= (minpoly ℚ x).natDegree:=by
 rw [zdt,zww,adjoin.finrank hx.isIntegral]
lemma zng (f:K →ₐ[ℚ] L) (x:ι→ K) :
   zC (fun i ↦ f (x i))= (zC x).map f:=by
 rw [zC,← Function.comp_def,Set.range_comp]
 exact (adjoin_map ℚ _ _).symm
lemma zmB {F:Type*} [FunLike F K L] [RingHomClass F K L]
   (f:F) (x:ι→ K) :
   qb (fun i ↦ f (x i))= qb x:=by
 let g:=(RingHomClass.toRingHom f).toRatAlgHom
 change qb (fun i ↦ g (x i))= _
 rw [zdt,zng]
 exact ((zC x).equivMap g).toLinearEquiv.finrank_eq.symm
lemma zcf:0 < qb x↔ NumberField (zC x):=by
 rw [zdt]
 refine ⟨fun h ↦ ?_,fun _ ↦ Module.finrank_pos⟩
 exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)
lemma zeN:qb x= 1↔ ∀ i,x i∈ (⊥ : IntermediateField ℚ K) :=
 finrank_adjoin_eq_one_iff.trans Set.range_subset_iff
@[simp] lemma zGF (x:ι→ ℚ):qb x= 1 :=
 zeN.mpr fun i ↦ (⊥ : IntermediateField ℚ ℚ).algebraMap_mem (x i)
@[simp] lemma zFN (x:ι→ ℚ):qb (fun i ↦ (x i:K))= 1 :=
 zeN.mpr fun i ↦ (⊥ : IntermediateField ℚ K).algebraMap_mem (x i)
@[simp] lemma zGt:qb (0:ι→ K)= 1 :=
 zeN.mpr fun _ ↦ zero_mem _
@[simp] lemma zGE:qb (1:ι→ K)= 1 :=
 zeN.mpr fun _ ↦ one_mem _
lemma zrH (hx:(Set.range x).Finite) :
   0 < qb x↔ ∀ i,IsAlgebraic ℚ (x i):=by
 rw [zcf]
 refine ⟨fun _ i ↦ ?_,fun h ↦ ?_⟩
 · exact (Algebra.IsAlgebraic.isAlgebraic (jE x i)).algHom (zC x).val
 · have:=hx.to_subtype
   exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
     rintro _ ⟨i,rfl⟩
     exact (h i).isIntegral
variable [Algebra.IsAlgebraic ℚ K]
lemma zvF [Nonempty ι] (x:K) :
   qb (fun _:ι ↦ x)= (minpoly ℚ x).natDegree :=
 zrz (Algebra.IsAlgebraic.isAlgebraic x)
lemma zhY (hx:(Set.range x).Finite):0 < qb x :=
 (zrH hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
lemma zcd (hx:(Set.range x).Finite):NumberField (zC x) :=
 zcf.mp (zhY hx)
end Ztv.Arith
end
end
end
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace Ztv.Arith
variable (K:Type*) [Field K] [NumberField K]
abbrev zl:=HeightOneSpectrum (𝓞 K)
inductive zd where
| inf (v:InfinitePlace K)
| fin (v:zl K)
variable {K}
variable {L:Type*} [Field L] [NumberField L]
namespace zl
variable (v:zl K)
def zw:Nat.Primes :=
 ⟨Ideal.absNorm (v.asIdeal.under ℤ),Nat.absNorm_under_prime _⟩
lemma zou:(v.zw.val:𝓞 K)∈ v.asIdeal:=Int.absNorm_under_mem _
lemma intCast_mem (n:ℤ):(n:𝓞 K)∈ v.asIdeal↔ (v.zw.val:ℤ) ∣ n :=
 Int.cast_mem_ideal_iff
lemma natCast_mem (n:ℕ):(n:𝓞 K)∈ v.asIdeal↔ v.zw.val ∣ n:=by
 rw [← Int.cast_natCast,v.intCast_mem,Int.natCast_dvd_natCast]
lemma znK (n:ℕ) (hn:n.Prime) :
   (n:𝓞 K)∈ v.asIdeal↔ v.zw.val= n:=by
 rw [natCast_mem,Nat.prime_dvd_prime_iff_eq v.zw.property hn]
lemma zqf:v.asIdeal.under ℤ= Ideal.span {(v.zw.val:ℤ)} :=
 (Int.ideal_span_absNorm_eq_self _).symm
abbrev place:zd K := .fin v
def e:ℕ:=v.asIdeal.ramificationIdx ℤ
def f:ℕ:=v.asIdeal.inertiaDeg ℤ
def deg:ℕ:=v.e* v.f
lemma zjU:0 < v.e:=by
 let:AddMonoid.FG (𝓞 K):=AddMonoid.fg_of_addGroup_fg
 exact Ideal.ramificationIdx_pos ..
lemma zFb:0 < v.f:=by
 let:AddMonoid.FG (𝓞 K):=AddMonoid.fg_of_addGroup_fg
 exact Ideal.inertiaDeg_pos ..
lemma deg_pos:0 < v.deg:=Nat.mul_pos v.zjU v.zFb
def mathlib:FinitePlace K:=FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq:Ideal.absNorm v.asIdeal= v.zw.val ^ v.f :=
 (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma zlN :
   IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg:ℝ)⁻¹):=by
 intro x y
 rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
 · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
 · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
def abv:AbsoluteValue K ℝ where
 toFun x:=v.mathlib.val x ^ (v.deg:ℝ)⁻¹
 map_mul' x y :=
   (congrArg (fun r:ℝ => r ^ (v.deg:ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
     (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
 nonneg' x:=Real.rpow_nonneg (v.mathlib.val.nonneg x) _
 eq_zero' x :=
   (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
     ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
       fun h => ⟨v.mathlib.val.eq_zero.mpr h,inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
 add_le' _ _:=v.zlN.add_le
   (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean:IsNonarchimedean v.abv:=v.zlN
lemma zcs (x:K):v.abv x ^ v.deg= v.mathlib x :=
 Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
def comap (g:K →+* L) (w:zl L):zl K :=
 letI:=g.toAlgebra
 HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g:K →+* L) (w:zl L) :
   (w.comap g).asIdeal= w.asIdeal.comap (RingOfIntegers.mapRingHom g):=rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma zlR (g:K →+* L) (w:zl L) (x:𝓞 K) :
   x∈ (w.comap g).asIdeal↔ RingOfIntegers.mapRingHom g x∈ w.asIdeal:=Iff.rfl
@[simp] lemma zyw (g:K →+* L) (w:zl L) :
   (w.comap g).zw= w.zw:=by
 apply Subtype.ext
 have h:=(w.comap g).zou
 rw [zlR,map_natCast,
   znK _ _ (w.comap g).zw.property] at h
 exact h.symm
end zl
abbrev zM (K:Type*) [Field K] [NumberField K] (p:ℕ) :=
 {v:zl K // v.zw.val= p}
variable {p:ℕ}
namespace zM
def place (v:zM K p):zd K := .fin v.val
def comap (g:K →+* L) (w:zM L p):zM K p :=
 ⟨w.val.comap g,by simpa using w.property⟩
end zM
namespace zd
variable (v:zd K)
def abv:AbsoluteValue K ℝ:=match v with
 | .inf w => w.val
 | .fin w => w.abv
def deg:ℕ:=match v with
 | .inf w => w.mult
 | .fin w => w.deg
def base:Option Nat.Primes:=match v with
 | .inf _ => none
 | .fin w => some w.zw
def zaS:Prop:=v.base= none
def weight:ℝ:=v.deg / (Module.finrank ℚ K:ℝ)
section
variable (w:InfinitePlace K) (z:zl K)
@[simp] lemma zJk:(inf w).abv= w.val:=rfl
@[simp] lemma zjG:(fin z).abv= z.abv:=rfl
omit [NumberField K] in
@[simp] lemma zJn:(inf w).deg= w.mult:=rfl
omit [NumberField K] in
@[simp] lemma zqK:(fin z).deg= z.deg:=rfl
@[simp] lemma zJc:(inf w).base= none:=rfl
@[simp] lemma zJb:(fin z).base= some z.zw:=rfl
@[simp] lemma zCW:(inf w).zaS:=rfl
@[simp] lemma zzu : ¬(fin z).zaS:=Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.Ztv.Arith.zl.zJe:z.place= fin z:=rfl
end
lemma deg_pos:0 < v.deg:=by
 cases v with
 | inf _ => exact InfinitePlace.mult_pos
 | fin w => exact w.deg_pos
lemma weight_pos:0 < v.weight:=by
 rw [weight]
 have:=v.deg_pos
 have:0 < Module.finrank ℚ K:=Module.finrank_pos
 positivity
lemma isNonarchimedean (h : ¬v.zaS):IsNonarchimedean v.abv:=by
 cases v with
 | inf _ => simp at h
 | fin w => exact w.isNonarchimedean
def comap (f:K →+* L) (w:zd L):zd K:=match w with
 | .inf z => .inf (z.comap f)
 | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f:K →+* L) (z:InfinitePlace L) :
   (inf z).comap f= inf (z.comap f):=rfl
omit [NumberField K] [NumberField L] in
lemma zIH (f:K →+* L) (z:zl L) :
   (fin z).comap f= fin (z.comap f):=rfl
@[simp] lemma zBM (f:K →+* L) (w:zd L) :
   (w.comap f).base= w.base:=by
 cases w <;> simp [comap]
@[simp] lemma zIc (f:K →+* L) (w:zd L) :
   (w.comap f).zaS↔ w.zaS:=by
 simp [zaS]
end zd
lemma zl.zbb (v:zl K) (x:𝓞 K) :
   v.abv (x:K) < 1↔ x∈ v.asIdeal:=by
 rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne',v.zcs,mathlib,
   FinitePlace.equivHeightOneSpectrum_symm_apply]
 exact FinitePlace.norm_lt_one_iff_mem K v x
namespace zd
variable (v:zd K)
lemma zvv : ∃ x,1 < v.abv x:=by
 cases v with
 | inf w =>
   refine ⟨((2:ℕ):K),?_⟩
   change 1 < w _
   rw [InfinitePlace.map_natCast]
   norm_num
 | fin w =>
   refine ⟨(w.zw.val:K)⁻¹,?_⟩
   have h:=(w.zbb _).mpr w.zou
   have h0:=w.zw.property.ne_zero
   rw [map_inv₀,one_lt_inv₀]
   · simpa using h
   · exact w.abv.pos (by exact_mod_cast h0)
structure Completion where
 toRaw:AbsoluteValue.Completion v.abv
def zFV:v.Completion ≃ v.abv.Completion where
 toFun:=Completion.toRaw
 invFun:=Completion.mk
 left_inv _:=rfl
 right_inv _:=rfl
section
variable {F:Type*} [NormedField F] [CompleteSpace F] (f:K →+* F)
   (hf : ∀ x,‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma zFB :
   Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
 AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
end
end zd
namespace zM
variable (v:zM K p)
@[simp] lemma zIE:v.place.abv= v.val.abv:=rfl
@[simp] lemma zII:v.place.deg= v.val.deg:=rfl
@[simp] lemma zph:v.place.base= some v.val.zw:=rfl
@[simp] lemma zIR : ¬v.place.zaS:=Option.some_ne_none _
end zM
end Ztv.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical
namespace Ztv.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p:ℕ}
namespace zl
variable (v:zl K)
def step:ℝ:=(v.zw.val:ℝ) ^ (v.e:ℝ)⁻¹
lemma ziS:1 < v.step :=
 Real.one_lt_rpow (by exact_mod_cast v.zw.property.one_lt)
   (inv_pos.mpr (by exact_mod_cast v.zjU))
lemma step_pos:0 < v.step:=zero_lt_one.trans v.ziS
lemma zpx:v.step ^ v.e= v.zw.val :=
 Real.rpow_inv_natCast_pow (by positivity) v.zjU.ne'
lemma zov:v.step ^ v.deg= v.asIdeal.absNorm:=by
 rw [deg,pow_mul,zpx,absNorm_eq,Nat.cast_pow]
lemma zil:(1:ℝ≥0) < ⟨v.step,v.step_pos.le⟩:=v.ziS
def zbO:ℤᵐ⁰→ ℝ :=
 fun z => (WithZeroMulInt.toNNReal v.zil.ne_zero z:ℝ≥0)
lemma zwZ (z):0≤ v.zbO z:=NNReal.coe_nonneg _
lemma zhm:StrictMono v.zbO :=
 fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.zil h
private lemma toNNReal_exp {b:ℝ≥0} (hb:b≠ 0) (n:ℤ) :
   (WithZeroMulInt.toNNReal hb (exp n):ℝ)= (b:ℝ) ^ n:=by
 rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp),NNReal.coe_zpow]
 simp [WithZero.exp]
@[simp] lemma zHc:v.zbO 0= 0:=rfl
@[simp] lemma zHw:v.zbO 1= 1:=by simp [zbO]
@[simp] lemma zdB (n:ℤ):v.zbO (exp n)= v.step ^ n :=
 toNNReal_exp v.zil.ne_zero n
lemma zcx (x:K):v.abv x= v.zbO (v.valuation K x):=by
 apply (pow_left_inj₀ (v.abv.nonneg _) (v.zwZ _) v.deg_pos.ne').mp
 rw [zcs,mathlib,FinitePlace.equivHeightOneSpectrum_symm_apply,
   FinitePlace.norm_embedding']
 generalize v.valuation K x= z
 by_cases hz:z= 0
 · simp [hz,zero_pow v.deg_pos.ne']
 rw [← exp_log hz,toNNReal_exp,zdB,← zpow_natCast,← zpow_mul,mul_comm,
   zpow_mul,zpow_natCast,zov,NNReal.coe_natCast]
lemma zHT {x:K} (hx:x≠ 0) :
   v.abv x= v.step ^ log (v.valuation K x):=by
 rw [zcx,← zdB,exp_log (by simpa)]
lemma zkJ (x:K) (n:ℤ) :
   v.abv x= v.step ^ n↔ v.valuation K x= exp n:=by
 rw [zcx,← zdB,v.zhm.injective.eq_iff]
lemma ztn (x:K) (n:ℤ) :
   v.abv x≤ v.step ^ n↔ v.valuation K x≤ exp n:=by
 rw [zcx,← zdB,v.zhm.le_iff_le]
lemma zFw (n:ℤ) : ∃ x,v.abv x= v.step ^ n:=by
 simp_rw [zkJ]
 exact v.valuation_surjective K _
lemma zBJ (x y:K):v.abv x≤ v.abv y↔ v.valuation K x≤ v.valuation K y:=by
 rw [zcx,zcx,v.zhm.le_iff_le]
lemma zmP (x:K):v.abv x≤ 1↔ v.valuation K x≤ 1:=by
 simpa using v.zBJ x 1
lemma zBK (x:𝓞 K):v.abv (x:K)≤ 1 :=
 (v.zmP _).mpr (v.valuation_le_one x)
lemma zmO (x:𝓞 K):v.abv (x:K)= 1↔ x ∉ v.asIdeal:=by
 rw [← zbb,not_lt,(v.zBK x).ge_iff_eq]
lemma zId (x:𝓞 K) (n:ℕ) :
   x∈ v.asIdeal ^ n↔ v.abv (x:K)≤ v.step ^ (-(n:ℤ)):=by
 rw [ztn,RingOfIntegers.coe_eq_algebraMap,
   HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_le_pow_iff_mem]
lemma zvi :
   v.valuation K v.zw.val= exp (-(v.e:ℤ)):=by
 have hp:=v.zw.property.ne_zero
 have he:v.e= multiplicity v.asIdeal (Ideal.span {(v.zw.val:𝓞 K)}):=by
   rw [e,Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
     zqf,Ideal.map_span,Set.image_singleton,map_natCast]
   apply Ideal.map_ne_bot_of_ne_bot
   rw [zqf]
   simpa
 rw [← map_natCast (algebraMap (𝓞 K) K),HeightOneSpectrum.valuation_of_algebraMap,
   v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp),he]
lemma zfA :
   v.abv v.zw.val= (v.zw.val:ℝ)⁻¹:=by
 rw [zcx,zvi,zdB,zpow_neg,zpow_natCast,zpx]
lemma zeK:v.abv v.zw.val < 1:=by
 rw [zfA]
 exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.zw.property.one_lt)
lemma isNontrivial:v.abv.IsNontrivial :=
 ⟨_,by exact_mod_cast v.zw.property.ne_zero,v.zeK.ne⟩
end zl
lemma zkm {R:Type*} [CommRing R] [Nontrivial R]
   {w:AbsoluteValue R ℝ} (hw:IsNonarchimedean w)
   {x:R} (hx:IsIntegral ℤ x):w x≤ 1:=by
 let u:Valuation R ℝ≥0 :=
   { toFun:=fun x => ⟨w x,w.nonneg x⟩
     map_zero':=Subtype.ext (map_zero w)
     map_one':=Subtype.ext (map_one w)
     map_mul':=fun x y => Subtype.ext (map_mul w x y)
     map_add_le_max':=fun x y => by
       rcases le_max_iff.mp (hw x y) with h | h
       · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
       · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h))}
 exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace zl
variable (v:zl K)
lemma zoR {w:AbsoluteValue K ℝ} (hw:IsNonarchimedean w) :
   v.abv.IsEquiv w↔ ∀ x:𝓞 K,x∈ v.asIdeal↔ w x < 1:=by
 refine ⟨fun h x => (v.zbb x).symm.trans h.lt_one_iff,?_⟩
 intro h
 refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
 intro x hx
 obtain ⟨a,b,e⟩:=v.exists_primeCompl_mul_eq_of_integer x ((v.zmP x).mp hx.le)
 change x* (b.val:K)= a at e
 have hb:b.val ∉ v.asIdeal:=b.property
 have ha:a∈ v.asIdeal:=by
   rw [← zbb,← e,map_mul,(v.zmO _).mpr hb,mul_one]
   exact hx
 have bw:w (b.val:K)= 1 :=
   (zkm hw b.val.property).antisymm
     (not_lt.mp ((h _).not.mp hb))
 have aw:=(h _).mp ha
 rw [← e,map_mul,bw,mul_one] at aw
 exact aw
lemma zoJ {v v':zl K} (h:v.abv.IsEquiv v'.abv):v= v':=by
 apply HeightOneSpectrum.ext
 exact Ideal.ext fun x =>
   (v.zbb x).symm.trans (h.lt_one_iff.trans (v'.zbb x))
lemma zdw:Function.Injective (abv (K:=K)):=fun _ _ h =>
 zoJ (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma zbB {w:AbsoluteValue K ℝ} (hw:IsNonarchimedean w) (hn:w.IsNontrivial) :
   ∃ v:zl K,v.abv.IsEquiv w:=by
 have hle (x:𝓞 K):=zkm hw x.property
 let I:Ideal (𝓞 K) :=
   { carrier:={x | w x < 1}
     zero_mem':=by simp
     add_mem':=by
       intro x y hx hy
       change w _ < 1
       exact (hw x y).trans_lt (max_lt hx hy)
     smul_mem':=by
       intro a x hx
       change w (↑a * ↑x) < 1
       rw [map_mul]
       exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx}
 have prime:I.IsPrime:=by
   constructor
   · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K):K) < 1 by simp)
   · intro x y h
     change w (↑x * ↑y) < 1 at h
     rw [map_mul] at h
     by_contra! e
     exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
 have bot:I≠ ⊥ := by
   intro he
   have aux (x:𝓞 K) (hx:x≠ 0):w x= 1:=by
     refine (hle x).antisymm (not_lt.mp ?_)
     change x ∉ I
     rwa [he,Ideal.mem_bot]
   obtain ⟨z,hz,wz⟩:=hn
   obtain ⟨x,y,hy,rfl⟩:=IsFractionRing.div_surjective (𝓞 K) z
   rw [map_div₀,← RingOfIntegers.coe_eq_algebraMap,← RingOfIntegers.coe_eq_algebraMap,
     aux,aux,div_one] at wz
   · exact wz rfl
   · rintro rfl;simp at hz
   · rintro rfl;simp at hz
 let v:zl K:=⟨I,prime,bot⟩
 exact ⟨v,(v.zoR hw).mpr fun _ => Iff.rfl⟩
lemma zmq {w:AbsoluteValue K ℝ} (h:v.abv.IsEquiv w)
   (hp:w v.zw.val= (v.zw.val:ℝ)⁻¹):v.abv= w:=by
 obtain ⟨r,_,e⟩:=AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
 have hr:r= 1:=by
   apply (Real.rpow_right_inj
     (v.abv.pos (by exact_mod_cast v.zw.property.ne_zero)) v.zeK.ne).mp
   rw [Real.rpow_one]
   exact (congrFun e _).trans (hp.trans v.zfA.symm)
 subst r
 ext x
 simpa using congrFun e x
@[simp] lemma zbJ (f:K →+* L) (w:zl L) (x:K) :
   (w.comap f).abv x= w.abv (f x):=by
 let u:=w.abv.comp f.injective
 have hu:IsNonarchimedean u:=by
   intro x y
   change w.abv (f (x+y))≤ _
   rw [map_add]
   exact w.isNonarchimedean ..
 have e:(w.comap f).abv= u:=by
   apply zmq
   · rw [zoR _ hu]
     intro y
     rw [zlR,← zbb]
     rfl
   · rw [zyw]
     change w.abv (f _)= _
     rw [map_natCast,zfA]
 rw [e]
 rfl
end zl
namespace zM
lemma zJw (v:zM K p):v.val.abv p= (p:ℝ)⁻¹:=by
 simpa only [v.property] using v.val.zfA
@[simp] lemma zbJ (f:K →+* L) (w:zM L p) (x:K) :
   (w.comap f).val.abv x= w.val.abv (f x) :=
 zl.zbJ ..
lemma zyS {w:AbsoluteValue K ℝ} (hw:IsNonarchimedean w)
   (h:p.Prime) (hp:w p= (p:ℝ)⁻¹) :
   ∃ v:zM K p,v.val.abv= w:=by
 have hl:w p < 1:=by rw [hp];exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
 obtain ⟨v,hv⟩:=zl.zbB hw ⟨p,by exact_mod_cast h.ne_zero,hl.ne⟩
 have e:v.zw.val= p:=by
   rw [← v.znK p h,← zl.zbb,hv.lt_one_iff]
   simpa
 exact ⟨⟨v,e⟩,v.zmq hv (by rwa [e])⟩
lemma zdw :
   Function.Injective (fun v:zM K p => v.val.abv) :=
 zl.zdw.comp Subtype.val_injective
end zM
lemma zl.zsV:Function.Injective (zw (K:=ℚ)):=by
 intro v w h
 apply HeightOneSpectrum.ext
 refine Ideal.ext fun x => ?_
 let n:=Rat.ringOfIntegersEquiv x
 have e:x= (n:𝓞 ℚ):=Rat.ringOfIntegersEquiv.injective (by rw [map_intCast];rfl)
 rw [e,intCast_mem,intCast_mem,h]
instance:Subsingleton (zM ℚ p) :=
 ⟨fun v w => Subtype.ext (zl.zsV
   (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace zd
variable (v:zd K)
@[simp] lemma zbJ (f:K →+* L) (w:zd L) (x:K) :
   (w.comap f).abv x= w.abv (f x):=by
 cases w with
 | inf _ => rfl
 | fin _ => exact zl.zbJ ..
lemma isNontrivial:v.abv.IsNontrivial:=by
 obtain ⟨x,hx⟩:=v.zvv
 exact ⟨x,v.abv.pos_iff.mp (zero_lt_one.trans hx),hx.ne'⟩
lemma zlo (w:zl K) (z:InfinitePlace K) :
   ¬w.abv.IsEquiv z.val:=by
 intro h
 have hp:z w.zw.val < 1:=h.lt_one_iff.mp w.zeK
 rw [InfinitePlace.map_natCast] at hp
 exact hp.not_ge (by exact_mod_cast w.zw.property.one_lt.le)
lemma zyg (w:zd K):v.abv.IsEquiv w.abv↔ v= w:=by
 refine ⟨fun h => ?_,by rintro rfl;exact AbsoluteValue.IsEquiv.rfl⟩
 cases v <;> cases w
 · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
 · exact False.elim (zlo _ _ h.symm)
 · exact False.elim (zlo _ _ h)
 · exact congrArg fin (zl.zoJ h)
lemma zdw:Function.Injective (abv (K:=K)) :=
 fun v w h => (v.zyg w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w:zd K} (h : ∀ x,v.abv x= w.abv x):v= w :=
 zdw (AbsoluteValue.ext h)
@[simp] lemma comap_id:v.comap (RingHom.id K)= v :=
 ext (by simp)
lemma comap_comp {M:Type*} [Field M] [NumberField M]
   (f:L →+* K) (g:M →+* L):v.comap (f.comp g)= (v.comap f).comap g :=
 ext (by simp)
lemma ziB:{v:zd K | v.zaS}.Finite:=by
 apply (Set.finite_range (inf (K:=K))).subset
 intro v h
 cases v
 · exact ⟨_,rfl⟩
 · exact False.elim (zzu _ h)
open Filter
lemma zFG : ∀ᶠ v:zd K in cofinite,¬v.zaS:=by
 simpa [eventually_cofinite] using ziB (K:=K)
lemma zlr {P:zd K→ Prop} :
   (∀ᶠ v in cofinite,P v)↔ ∀ᶠ w in cofinite,P (fin w):=by
 rw [eventually_cofinite,eventually_cofinite]
 refine ⟨fun h => h.preimage (f:=fin) (fun _ _ _ _ => fin.inj),fun h => ?_⟩
 apply (ziB.union (h.image fin)).subset
 intro v hv
 cases v
 · exact Or.inl (zCW _)
 · exact Or.inr ⟨_,hv,rfl⟩
lemma eventually_one {x:K} (hx:x≠ 0) :
   ∀ᶠ v:zd K in cofinite,v.abv x= 1:=by
 rw [zlr]
 have h : ∀ᶠ w:zl K in cofinite,w.mathlib x= 1:=by
   rw [eventually_cofinite]
   exact ((FinitePlace.hasFiniteMulSupport hx:{w:FinitePlace K | w x≠ 1}.Finite).preimage
     FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
 filter_upwards [h] with w hw
 apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
 rwa [zjG,w.zcs,one_pow]
lemma hasFiniteMulSupport {x:K} (hx:x≠ 0) :
   Function.HasFiniteMulSupport (fun v:zd K => v.abv x) :=
 eventually_cofinite.mp (eventually_one hx)
lemma zvu (x:K) :
   ∀ᶠ v:zd K in cofinite,v.abv x≤ 1:=by
 by_cases hx:x= 0
 · simp [hx]
 exact (eventually_one hx).mono fun _ h => h.le
lemma zxX (x:K) :
   ∀ᶠ v:zd K in cofinite,Real.log (v.abv x)= 0:=by
 by_cases hx:x= 0
 · simp [hx]
 filter_upwards [eventually_one hx] with v hv
 rw [hv,Real.log_one]
lemma ztB (x:K) :
   Function.HasFiniteSupport (fun v:zd K => Real.log (v.abv x)) :=
 eventually_cofinite.mp (zxX x)
end zd
lemma zl.zmx (K:Type*) [Field K] [NumberField K] (p:ℕ) :
   {v:zl K | v.zw.val= p}.Finite:=by
 by_cases h:p.Prime
 · have hf:=zd.zlr.mp
     (zd.eventually_one (x:=(p:K)) (by exact_mod_cast h.ne_zero))
   apply (Filter.eventually_cofinite.mp hf).subset
   rintro v rfl
   exact v.zeK.ne
 · apply Set.finite_empty.subset
   rintro v rfl
   exact (h v.zw.property).elim
instance:Fintype (zM K p) :=
 (zl.zmx K p).fintype
lemma zd.zoO (K:Type*) [Field K] [NumberField K] (b:Option Nat.Primes) :
   {v:zd K | v.base= b}.Finite:=by
 cases b with
 | none => exact ziB
 | some p =>
   apply ((zl.zmx K p.val).image fin).subset
   rintro (_ | w) h
   · cases h
   · exact ⟨w,congrArg Subtype.val (Option.some.inj h),rfl⟩
instance (b:Option Nat.Primes):Finite {v:zd K // v.base= b} :=
 (zd.zoO K b).to_subtype
instance:Countable (zd K) :=
 Countable.of_equiv _ (Equiv.sigmaFiberEquiv zd.base)
end Ztv.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical
namespace Ztv.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace zM
variable (p:ℕ) [Fact p.Prime]
variable {F:Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma zoa (σ:K →+* F) :
   ∃ v:zM K p,v.val.abv= NumberField.place σ:=by
 refine zyS ?_ Fact.out ?_
 · intro x y
   change ‖σ (x+y)‖≤ max ‖σ x‖ ‖σ y‖
   rw [map_add]
   exact IsUltrametricDist.norm_add_le_max ..
 · change ‖σ p‖ = _
   rw [map_natCast,← map_natCast (algebraMap ℚ_[p] F),norm_algebraMap',Padic.norm_p]
def ofHom (σ:K →+* F):zM K p :=
 (zoa p σ).choose
@[simp] lemma zpD (σ:K →+* F) (x) :
   (ofHom p σ).val.abv x = ‖σ x‖ := by
 change _ = NumberField.place σ x
 rw [ofHom,(zoa p σ).choose_spec]
variable {p}
lemma zos (σ:K →+* F) (v:zM K p) :
   ofHom p σ= v↔ ∀ x,‖σ x‖ = v.val.abv x:=by
 refine ⟨?_,fun h => zdw (AbsoluteValue.ext (by simpa))⟩
 rintro rfl
 simp
@[simp] lemma zHX (σ:L →+* F) (f:K →+* L) :
   (ofHom p σ).comap f= ofHom p (σ.comp f) :=
 ((zos _ _).mpr (by simp)).symm
abbrev zjW (σ:K →+* PadicAlgCl p):=ofHom p σ
instance:Nonempty (zM K p):=⟨zjW (Classical.arbitrary _)⟩
variable (v:zM K p)
end zM
namespace zl
open scoped nonZeroDivisors
lemma zrN (K:Type*) [Field K] [NumberField K] :
   ∃ n:ℕ,0 < n∧ ∀ w:zl K,∃ x:𝓞 K,Ideal.span {x}= w.asIdeal ^ n:=by
 let:Fintype (ClassGroup (𝓞 K)) :=
   ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
 let n:=Fintype.card (ClassGroup (𝓞 K))
 refine ⟨n,Fintype.card_pos,fun w => ?_⟩
 let I:(Ideal (𝓞 K))⁰:=⟨w.asIdeal,mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
 have:Submodule.IsPrincipal (w.asIdeal ^ n):=by
   apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
   change ClassGroup.mk0 (I ^ n)= 1
   rw [map_pow]
   exact pow_card_eq_one
 obtain ⟨x,h⟩:=Submodule.IsPrincipal.principal (w.asIdeal ^ n)
 exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma zhr (v:zl K) {x:𝓞 K} {n:ℕ}
   (h:Ideal.span {x}= v.asIdeal ^ n) :
   v.abv x= (v.step ^ n)⁻¹:=by
 have hx:x≠ 0 :=
   mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
 rw [← zpow_natCast,← zpow_neg,zkJ,RingOfIntegers.coe_eq_algebraMap,
   HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity hx,
   h,multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma zsZ {v w:zl K} {x:𝓞 K} {n:ℕ}
   (h:Ideal.span {x}= v.asIdeal ^ n) (hw:w≠ v) :
   w.abv x= 1:=by
 rw [zmO,← Ideal.span_singleton_le_iff_mem,h]
 exact fun hle => hw.symm (HeightOneSpectrum.ext
   (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end zl
namespace zM
variable {p:ℕ} [Fact p.Prime] (v:zM K p)
lemma jN (F:Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
   [IsUltrametricDist F] [IsAlgClosed F] :
   Nat.card {σ:K →+* F // ofHom p σ= v}= v.val.deg:=by
 have:CharZero F :=
   (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
 obtain ⟨n,hn,h⟩:=zl.zrN K
 obtain ⟨x,hx⟩:=h v.val
 have hp : ‖(p:F)‖ = (p:ℝ)⁻¹:=by
   rw [← map_natCast (algebraMap ℚ_[p] F),norm_algebraMap',Padic.norm_p]
 have hq : ‖(v.val.asIdeal.absNorm:F)‖ = (v.val.asIdeal.absNorm:ℝ)⁻¹:=by
   rw [v.val.absNorm_eq,v.property,Nat.cast_pow,Nat.cast_pow,norm_pow,hp,inv_pow]
 have hz (z:ℤ) : ‖(z:F)‖ = ‖(z.natAbs:F)‖ := by
   rcases Int.natAbs_eq z with h | h
   · exact congrArg norm (by conv => lhs;rw [h,Int.cast_natCast])
   · calc ‖(z:F)‖ = ‖-(z.natAbs:F)‖ := congrArg norm (by
             conv => lhs;rw [h,Int.cast_neg,Int.cast_natCast])
          _ = _:=norm_neg _
 rw [Nat.card_eq_fintype_card]
 refine (pow_right_strictAnti₀ (a:=v.val.abv x) ?_ ?_).injective ?_
 · rw [v.val.zhr hx]
   exact inv_pos.mpr (pow_pos v.val.step_pos n)
 · rw [v.val.zhr hx]
   exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.ziS hn.ne')
 calc
   _ = ∏ _:{σ:K →+* F // ofHom p σ= v},v.val.abv x:=by simp
   _ = ∏ σ:K →+* F,‖σ x‖ := by
     rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ= v)]
     have h1 (σ:{σ:K →+* F // ofHom p σ= v}) : ‖σ.val x‖ = v.val.abv x :=
       (zos _ _).mp σ.property x
     have h2 (σ:{σ:K →+* F // ¬ofHom p σ= v}) : ‖σ.val x‖ = 1:=by
       rw [← zpD p]
       exact zl.zsZ hx fun h => σ.property (Subtype.ext h)
     simp_rw [h1,h2,Finset.prod_const_one,mul_one]
   _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
     rw [Algebra.norm_eq_prod_embeddings,norm_prod,
       ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
     rfl
   _ = _:=by
     rw [← Algebra.coe_norm_int,map_intCast,hz,← Ideal.absNorm_span_singleton,hx,map_pow,
       Nat.cast_pow,norm_pow,hq,v.val.zhr hx,inv_pow,inv_pow,
       ← v.val.zov,← pow_mul,← pow_mul,mul_comm]
end zM
end Ztv.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace Ztv.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace zd
omit [NumberField K] in
lemma zzh:Function.Injective (inf (K:=K)):=fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective:Function.Injective (fin (K:=K)):=fun _ _ => fin.inj
lemma znA {M:Type*} [CommMonoid M] {f:zd K→ M}
   (hf:Function.HasFiniteMulSupport f) :
   ∏ᶠ v,f v= (∏ w:InfinitePlace K,f (inf w)) * ∏ᶠ w:zl K,f (fin w):=by
 have he:Set.range (inf (K:=K))∪ Set.range fin= Set.univ:=by
   apply Set.eq_univ_of_forall
   rintro (_ | _)
   · exact Or.inl ⟨_,rfl⟩
   · exact Or.inr ⟨_,rfl⟩
 have hd:Disjoint (Set.range (inf (K:=K))) (Set.range fin):=by
   rw [Set.disjoint_left]
   rintro _ ⟨w,rfl⟩ ⟨u,h⟩
   cases h
 rw [← finprod_mem_univ f,← he,finprod_mem_union' hd (hf.inter_of_right _)
   (hf.inter_of_right _),finprod_mem_range zzh,finprod_mem_range fin_injective,
   finprod_eq_prod_of_fintype]
lemma zuc {x:K} (hx:x≠ 0) :
   ∏ᶠ v:zd K,v.abv x ^ v.deg= 1:=by
 have h:Function.HasFiniteMulSupport (fun v:zd K => v.abv x ^ v.deg):=by
   refine (hasFiniteMulSupport hx).subset ?_
   exact fun v hv (e:v.abv x= 1) => hv (by change v.abv x ^ _ = _;rw [e,one_pow])
 have hf:(∏ᶠ v:zl K,v.mathlib x) = ∏ᶠ v:FinitePlace K,v x :=
   finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f:=fun v => v x)
 rw [znA h]
 simp_rw [zjG,zqK,zl.zcs]
 rw [hf]
 exact prod_abs_eq_one hx
lemma product_formula (x:K) :
   ∑ᶠ v:zd K,v.weight* Real.log (v.abv x)= 0:=by
 by_cases hx:x= 0
 · simp [hx]
 have h:=congrArg Real.log (zuc hx)
 rw [Real.log_one,Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
 calc
   _ = (∑ᶠ v:zd K,Real.log (v.abv x ^ v.deg)) *
       (Module.finrank ℚ K:ℝ)⁻¹:=by
         rw [finsum_mul]
         refine finsum_congr fun v => ?_
         rw [weight,Real.log_pow]
         ring
   _ = 0:=by rw [h,zero_mul]
end zd
open Function
section
variable {α β M:Type*} [DecidableEq β] [AddCommMonoid M]
variable (p:α→ β) {f:α→ M}
lemma zAj (hf:HasFiniteSupport f) :
   ∑ᶠ b,∑ᶠ a,(if p a= b then f a else 0) = ∑ᶠ a,f a:=by
 rw [finsum_eq_sum f hf,← finsum_sum_filter p]
 refine finsum_congr fun b => ?_
 rw [Finset.sum_filter]
 apply finsum_eq_sum_of_support_subset
 intro a h
 change (if p a= b then f a else 0)≠ 0 at h
 exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma zsN (hf:HasFiniteSupport f) :
   HasFiniteSupport fun b => ∑ᶠ a,if p a= b then f a else 0:=by
 refine (hf.image p).subset ?_
 intro b h
 by_contra! hb
 apply h
 refine finsum_eq_zero_of_forall_eq_zero ?_
 intro a
 split
 · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
 · rfl
lemma zzc [TopologicalSpace M] (hf:HasFiniteSupport f) :
   HasSum f (∑ᶠ a,f a):=by
 rw [finsum_eq_sum f hf]
 apply hasSum_sum_of_ne_finset_zero
 intro b h
 exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma zoj [TopologicalSpace M] (hf:HasFiniteSupport f) :
   HasSum (fun b => ∑ᶠ a,if p a= b then f a else 0) (∑ᶠ a,f a):=by
 rw [← zAj p hf]
 exact zzc (zsN p hf)
end
namespace Emb
local instance:type_of% @zfO := @zfO
def place:Emb K→ zd K
 | ⟨none,σ⟩ => .inf (.mk σ)
 | ⟨some _,σ⟩ => (zM.zjW σ).place
@[simp] lemma zph (σ:Emb K):σ.place.base= σ.base:=by
 rcases σ with ⟨(_ | p),σ⟩
 · rfl
 · exact congrArg some (Subtype.ext (zM.zjW σ).property)
@[simp] lemma zgl (σ:Emb K):σ.place.abv= σ.abv:=by
 rcases σ with ⟨(_ | p),σ⟩
 · rfl
 · exact AbsoluteValue.ext (zM.zpD p.val σ)
lemma zwb (v:zd K) :
   Nat.card {σ:K →+* qw v.base // place ⟨v.base,σ⟩= v}= v.deg:=by
 cases v with
 | inf w =>
   have h:Nat.card {σ:K →+* ℂ // InfinitePlace.mk σ= w}= w.mult:=by
     rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
     exact w.card_filter_mk_eq
   exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => zd.inf.injEq _ _ |>.to_iff)).trans h
 | fin w =>
   let u:zM K w.zw.val:=⟨w,rfl⟩
   refine Eq.trans ?_ (u.jN (PadicAlgCl w.zw.val))
   refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
   rw [Subtype.ext_iff]
   exact (zd.fin.injEq _ _).to_iff
lemma zoc (b:Option Nat.Primes) (f:zd K→ ℝ) :
   (𝔼 σ:K →+* qw b,f (place ⟨b,σ⟩)) =
     ∑ᶠ v:zd K,if v.base= b then v.weight* f v else 0:=by
 rw [Finset.expect_eq_sum_div_card,Finset.card_univ,NumberField.Embeddings.card,
   div_eq_mul_inv,← finsum_sum_filter (fun σ => place ⟨b,σ⟩),finsum_mul]
 refine finsum_congr fun v => ?_
 split
 · rename_i h
   subst b
   have h:=zwb v
   rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
   rw [Finset.sum_congr rfl (g:=fun _ => f v),Finset.sum_const,h,nsmul_eq_mul,
     zd.weight]
   · ring
   · intro σ hσ
     rw [(Finset.mem_filter.mp hσ).2]
 · rename_i h
   rw [Finset.sum_eq_zero,zero_mul]
   intro σ hσ
   exact (h ((congrArg zd.base (Finset.mem_filter.mp hσ).2.symm).trans
     (zph _))).elim
variable {E:Type*} [Field E]
lemma zmh (i:K →+* E) (f:zd K→ ℝ) (hf:HasFiniteSupport f) :
   zg fun σ:Emb E => f (σ.comap i).place:=by
 have h:HasFiniteSupport fun v => |f v| :=
   hf.subset fun v hv h0 => hv (by simp [h0])
 refine ⟨_,(zoj zd.base h).summable,fun σ => ?_⟩
 refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
 · simp
 · exact hf.subset fun v hv h0 => hv (by simp [h0])
 · intro v
   split <;> simp
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma zsB (i:K →+* E) (f:zd K→ ℝ) (b) :
   zaB b (fun σ => f (σ.comap i).place) =
     ∑ᶠ v:zd K,if v.base= b then v.weight* f v else 0 :=
 (zyk i (fun σ => f (place ⟨b,σ⟩))).trans (zoc b f)
lemma zmD (i:K →+* E) (f:zd K→ ℝ) (hf:HasFiniteSupport f) :
   mean E (fun σ => f (σ.comap i).place) =
     ∑ᶠ v:zd K,v.weight* f v:=by
 apply zhC
 simp_rw [zsB]
 exact zoj zd.base (hf.mul_right zd.weight)
end Emb
namespace zd
lemma zxI (K:Type*) [Field K] [NumberField K] (b:Option Nat.Primes) :
   (∑ᶠ v:zd K,if v.base= b then v.weight else 0)= 1:=by
 simpa [Finset.expect_const] using (Emb.zoc b (fun _:zd K => 1)).symm
lemma zzF (v:zd K):v.weight≤ 1:=by
 rw [← zxI K v.base]
 refine le_trans ?_ (single_le_finsum v ?_ ?_)
 · simp
 · exact (zoO K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
 · intro u
   split
   · exact u.weight_pos.le
   · exact le_rfl
lemma zxS (v:zd K):v.deg≤ Module.finrank ℚ K:=by
 have hd:0 < (Module.finrank ℚ K:ℝ):=by exact_mod_cast Module.finrank_pos
 exact_mod_cast (div_le_one hd).mp v.zzF
@[simp] lemma zJq (v:zd ℚ):v.deg= 1 :=
 Nat.le_antisymm (by simpa using v.zxS) v.deg_pos
@[simp] lemma zIx (v:zd ℚ):v.weight= 1:=by simp [weight]
end zd
end Ztv.Arith
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Emb
open Real
variable {K L ι:Type*} [Field K] [Field L] (v:Emb K)
section
variable {x y:K} {a b:ℝ}
lemma ziW (hx:v.abv x≤ exp a) (hy:v.abv y≤ exp b) :
   v.abv (x* y)≤ exp (a+ b):=by
 rw [map_mul,exp_add]
 exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le
lemma zpf (hx:v.abv x≤ exp a) (hy:v.abv y≤ exp a) :
   v.abv (x+ y)≤ exp (v.arch (log 2)+ a):=by
 unfold arch
 split
 · rw [exp_add,exp_log (by norm_num),two_mul]
   exact (v.abv.add_le ..).trans (add_le_add hx hy)
 · rename_i hv
   rw [zero_add]
   exact (v.isNonarchimedean hv x y).trans (max_le hx hy)
lemma abv_sub_le (hx:v.abv x≤ exp a) (hy:v.abv y≤ exp a) :
   v.abv (x - y)≤ exp (v.arch (log 2)+ a):=by
 rw [sub_eq_add_neg]
 exact v.zpf hx (by rwa [v.abv.map_neg])
lemma zeP {s:Finset ι} {f:ι→ K} (hb:s.card≤ exp b)
   (h : ∀ i∈ s,v.abv (f i)≤ exp a) :
   v.abv (∑ i∈ s,f i)≤ exp (v.arch b+ a):=by
 unfold arch
 split
 · rw [exp_add]
   refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
   rw [nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
 · rename_i hv
   rw [zero_add]
   rcases s.eq_empty_or_nonempty with rfl | hs
   · rw [Finset.sum_empty,map_zero]
     exact (exp_pos _).le
   · exact ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma ztP (hv:v.base= none) (z:ℤ):v.abv z = |(z:ℝ)| := by
 rcases v with ⟨_ | p,σ⟩
 · change ‖(σ z:ℂ)‖ = _
   rw [map_intCast]
   exact Complex.norm_intCast z
 · cases hv
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
private lemma zqq (a:K) :
   zg (fun v ↦ log (v.abv a))∧ mean K (fun v ↦ log (v.abv a))= 0:=by
 let x:Unit→ K:=fun _ ↦ a
 let F:=zC x
 have:NumberField F:=zcd (Set.finite_range x)
 let y:F:=jE x ()
 let i:=algebraMap F K
 have h:(fun v:Emb K ↦ log (v.abv a)) =
     (fun v ↦ log ((v.comap i).place.abv y)):=by
   funext v
   rw [zgl];rfl
 rw [h]
 have hf:=zd.ztB y
 exact ⟨zmh i _ hf,(zmD i _ hf).trans (zd.product_formula y)⟩
lemma jA (x:K):zg (fun v ↦ log (v.abv x)) :=
 (zqq x).1
lemma product_formula (x:K):mean K (fun v ↦ log (v.abv x))= 0 :=
 (zqq x).2
end
def jY (x:ι→ K):ℝ:=log (⨆ i,v.abv (x i))
def jG (x:ι→ K):ℝ:=v.jY (fun o ↦ Option.elim o 1 x)
variable {x:ι→ K}
lemma zfg (hx:(Set.range x).Finite) (i:ι) :
   v.abv (x i)≤ exp (v.jY x) :=
 (le_ciSup (zcl hx v.abv).bddAbove i).trans (le_exp_log _)
lemma zqL (hne:x≠ 0) {a:ℝ} (h : ∀ i,v.abv (x i)≤ exp a) :
   v.jY x≤ a:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
 have:Nonempty ι:=⟨i⟩
 have hbd:BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
   ⟨_,Set.forall_mem_range.mpr h⟩
 exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)
@[simp] lemma zDd:v.jY (0:ι→ K)= 0:=by
 cases isEmpty_or_nonempty ι <;> simp [jY]
lemma jL (hx:(Set.range x).Finite) (i:ι) :
   v.abv (x i)≤ exp (v.jG x) :=
 v.zfg (zcg hx 1) (some i)
lemma zbw (hx:(Set.range x).Finite):0≤ v.jG x :=
 by simpa [jG] using v.zfg (zcg hx 1) none
lemma zfW {a:ℝ} (ha:0≤ a) (h : ∀ i,v.abv (x i)≤ exp a) :
   v.jG x≤ a:=by
 refine v.zqL (Function.ne_iff.mpr ⟨none,one_ne_zero⟩) ?_
 rintro (_ | i)
 · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
 · exact h i
@[simp] lemma zAu:v.jG (0:ι→ K)= 0 :=
 le_antisymm (v.zfW le_rfl (by simp)) (v.zbw Set.finite_range_const)
lemma zCk [Nonempty ι] (a:K) :
   v.jY (fun _:ι ↦ a)= log (v.abv a):=by simp [jY]
end Ztv.Arith.Emb
end
end
end
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace Ztv.Arith
variable {K:Type*} [Field K] [NumberField K] {ι:Type*}
namespace zd
variable (v:zd K)
def zU (x:ι→ K):ℝ := ⨆ i,v.abv (x i)
@[simp] lemma zHS:v.zU (0:ι→ K)= 0:=by
 simp only [zU,Pi.zero_apply,map_zero,Real.iSup_const_zero]
variable {x:ι→ K}
lemma zcC (hx:(Set.range x).Finite) (i:ι):v.abv (x i)≤ v.zU x :=
 le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
   rw [Set.range_comp];exact (hx.image _).bddAbove)) i
lemma zpB {r:ℝ} (hr:0≤ r) (h : ∀ i,v.abv (x i)≤ r):v.zU x≤ r :=
 Real.iSup_le h hr
lemma zBH (hx:(Set.range x).Finite) (hx0:x≠ 0):0 < v.zU x:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hx0
 exact (v.abv.pos hi).trans_le (v.zcC hx i)
lemma zwl [Nonempty ι] (hx:(Set.range x).Finite) :
   ∃ i,v.abv (x i)= v.zU x:=by
 obtain ⟨_,⟨i,rfl⟩,h⟩:=Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
 exact ⟨i,(v.zcC hx i).antisymm (v.zpB (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
lemma zso (hx:(Set.range x).Finite) :
   ∀ᶠ v:zd K in cofinite,v.zU x≤ 1:=by
 have h : ∀ᶠ v:zd K in cofinite,∀ z∈ Set.range x,v.abv z≤ 1 :=
   hx.eventually_all.mpr (fun z _ => zvu z)
 exact h.mono (fun v hv => v.zpB zero_le_one (fun i => hv _ ⟨i,rfl⟩))
lemma zlJ (hx:(Set.range x).Finite) (hx0:x≠ 0) :
   ∀ᶠ v:zd K in cofinite,v.zU x= 1:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hx0
 filter_upwards [zso hx,eventually_one hi] with v hv hv'
 exact hv.antisymm (hv'.symm.le.trans (v.zcC hx i))
lemma zrV (hx:(Set.range x).Finite) (hx0:x≠ 0) :
   HasFiniteMulSupport fun v:zd K => v.zU x :=
 eventually_cofinite.mp (zlJ hx hx0)
lemma zgU (hx:(Set.range x).Finite) :
   HasFiniteSupport fun v:zd K => Real.log (v.zU x):=by
 apply (eventually_cofinite (p:=fun v:zd K => Real.log (v.zU x)= 0)).mp
 by_cases hx0:x= 0
 · simp [hx0]
 filter_upwards [zlJ hx hx0] with v hv
 rw [hv,Real.log_one]
lemma zxK [Nonempty ι] (w:zl K) (hx:(Set.range x).Finite) :
   (fin w).zU x ^ w.deg = ⨆ i,w.mathlib (x i):=by
 obtain ⟨i,hi⟩:=(fin w).zwl hx
 have h j:w.mathlib (x j)≤ (fin w).zU x ^ w.deg:=by
   rw [← w.zcs]
   exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).zcC hx j) _
 refine le_antisymm ?_ (ciSup_le h)
 rw [← hi,zjG,w.zcs]
 exact le_ciSup (f:=fun j => w.mathlib (x j))
   ⟨(fin w).zU x ^ w.deg,by rintro _ ⟨j,rfl⟩;exact h j⟩ i
lemma zrF (hx:(Set.range x).Finite) (hx0:x≠ 0) :
   HasFiniteMulSupport fun v:zd K => v.zU x ^ v.deg:=by
 refine (zrV hx hx0).subset ?_
 intro v hv (he:v.zU x= 1)
 exact hv (by simp [he])
lemma mulHeight_eq (hx:(Set.range x).Finite) (hx0:x≠ 0) :
   Height.mulHeight x = ∏ᶠ v:zd K,v.zU x ^ v.deg:=by
 have:Nonempty ι:=(Function.ne_iff.mp hx0).nonempty
 rw [znA (zrF hx hx0),NumberField.mulHeight_eq hx0]
 refine congrArg₂ _ rfl ?_
 simp_rw [zqK,zxK _ hx]
 exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
   (f:=fun w => ⨆ i,w (x i))).symm
lemma zln (hx:(Set.range x).Finite) :
   Height.logHeight x = ∑ᶠ v:zd K,v.deg* Real.log (v.zU x):=by
 by_cases hx0:x= 0
 · simp [hx0]
 rw [Height.logHeight,mulHeight_eq hx hx0,
   Real.log_finprod (fun v => pow_pos (v.zBH hx hx0) _)]
 simp_rw [Real.log_pow]
lemma zAt (x:ι→ K) (hx:(Set.range x).Finite) :
   Height.logHeight x / Module.finrank ℚ K =
     ∑ᶠ v:zd K,v.weight* Real.log (⨆ i,v.abv (x i)):=by
 rw [zln hx,div_eq_mul_inv,finsum_mul]
 refine finsum_congr fun v => ?_
 rw [weight,zU]
 ring
end zd
namespace zl
variable (w:zl K)
end zl
namespace zd
variable (v:zd K) {x:ι→ K}
lemma zsF (hx:(Set.range x).Finite)
   (h : ∀ w:zd K,1≤ w.zU x) :
   Real.log (v.zU x)≤ Height.logHeight x:=by
 rw [zln hx]
 have h' (w:zd K):=Real.log_nonneg (h w)
 refine le_trans ?_ (single_le_finsum v
   ((zgU hx).mul_right fun w => (w.deg:ℝ))
   (fun w => mul_nonneg (by positivity) (h' w)))
 exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
lemma zsz (hx:(Set.range x).Finite)
   (h : ∀ w:zd K,1≤ w.zU x) :
   v.zU x≤ Real.exp (Height.logHeight x) :=
 (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
   (v.zsF hx h)
omit [Field K] [NumberField K] in
lemma zhz (hx:(Set.range x).Finite) (a:K) :
   (Set.range fun o => Option.elim o a x).Finite:=by
 apply (hx.insert a).subset
 rintro _ ⟨(_|i),rfl⟩
 · exact Or.inl rfl
 · exact Or.inr ⟨i,rfl⟩
lemma zuZ (hx:(Set.range x).Finite) :
   1≤ v.zU fun o => Option.elim o 1 x:=by
 simpa using v.zcC (zhz hx 1) none
lemma ztm (hx:(Set.range x).Finite) (i:ι) :
   v.abv (x i)≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
 (v.zcC (zhz hx 1) (some i)).trans
   (v.zsz (zhz hx 1) (fun w => w.zuZ hx))
end zd
variable {x:ι→ K}
namespace Emb
variable {E:Type*} [Field E]
lemma zwz (i:K →+* E) (hx:(Set.range x).Finite) :
   zg fun σ => Real.log (⨆ j,σ.abv (i (x j))):=by
 simpa only [zd.zU,zgl,zbJ] using
   zmh i _ (zd.zgU hx)
lemma zhZ [CharZero E] [Algebra.IsAlgebraic ℚ E]
   (i:K →+* E) (hx:(Set.range x).Finite) :
   mean E (fun σ => Real.log (⨆ j,σ.abv (i (x j)))) =
     Height.logHeight x / Module.finrank ℚ K:=by
 rw [zd.zAt x hx]
 simpa only [zd.zU,zgl,zbJ] using
   zmD i _ (zd.zgU hx)
end Emb
lemma zd.zkk {L:Type*} [Field L] [NumberField L]
   (i:K →+* L) (hx:(Set.range x).Finite) :
   Height.logHeight (i ∘ x) / Module.finrank ℚ L =
     Height.logHeight x / Module.finrank ℚ K:=by
 rw [← Emb.zhZ i hx]
 exact (Emb.zhZ (RingHom.id L) (x:=i ∘ x)
   (by rw [Set.range_comp];exact hx.image _)).symm
end Ztv.Arith
end
end
end
section
section
noncomputable section
namespace Ztv.Arith
open Real
variable {ι K L:Type*} [Field K] [Field L]
section
variable [CharZero K] {x:ι→ K}
lemma zeF [NumberField (zC x)] (hx:(Set.range x).Finite) :
   qj x =
     Height.logHeight (jE x) / Module.finrank ℚ (zC x):=by
 have h:NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (zC x)›
 simp only [qj,dif_pos (And.intro hx h)]
 rfl
lemma zce (hx : ¬ ((Set.range x).Finite∧ 0 < qb x)) :
   qj x= 0:=by
 rw [zcf] at hx
 unfold zC at hx
 simp only [qj,dif_neg hx]
variable [CharZero L] {F:Type*} [FunLike F K L] [RingHomClass F K L]
lemma zkV (f:F) (x:ι→ K) :
   qj (fun i ↦ f (x i))= qj x:=by
 by_cases hx:(Set.range x).Finite∧ 0 < qb x
 case neg =>
   rw [zce hx,zce]
   have hf:Function.Injective f:=(RingHomClass.toRingHom f).injective
   rwa [zmB,zli hf]
 let y i:=f (x i)
 have hy:0 < qb y:=(zmB f x).symm ▸ hx.2
 have:=zcf.mp hx.2
 have:=zcf.mp hy
 let g:=(RingHomClass.toRingHom f).toRatAlgHom
 have h:(zC x).map g≤ zC y:=(zng g x).symm.le
 let i:=(IntermediateField.inclusion h).comp ((zC x).equivMap g).toAlgHom
 rw [zeF hx.1,zeF (show (Set.range y).Finite
   from zcl hx.1 f)]
 exact zd.zkk i.toRingHom (zbn hx.1)
lemma zhE (f:F) (x:ι→ K) :
   zm (fun i ↦ f (x i))= zm x:=by
 unfold zm
 rw [← zkV f]
 refine congrArg qj (funext ?_)
 rintro (_ | i)
 · exact (map_one f).symm
 · rfl
lemma height_map (f:F) (a:K):height (f a)= height a :=
 zhE f (fun _:Unit ↦ a)
end
section
variable [NumberField K] {x:ι→ K}
lemma zur (hx:(Set.range x).Finite) :
   qj x= Height.logHeight x / Module.finrank ℚ K:=by
 have:=zcd hx
 rw [zeF hx]
 exact (zd.zkk (algebraMap (zC x) K)
   (zbn hx)).symm
lemma zmr (hx:(Set.range x).Finite) :
   zm x =
     Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
 zur (zcg hx 1)
lemma zpP (a:K):height a= Height.logHeight₁ a / Module.finrank ℚ K:=by
 let e:Option Unit ≃ Fin 2 :=
   ⟨fun o ↦ o.elim 1 (fun _ ↦ 0),![some (),none],by rintro (_|_) <;> rfl,
     by intro i;fin_cases i <;> rfl⟩
 rw [height,zmr Set.finite_range_const,Height.logHeight₁_eq_logHeight,
   ← Height.logHeight_comp_equiv e]
 exact congrArg (fun x:Option Unit→ K ↦ Height.logHeight x / Module.finrank ℚ K)
   (funext (by rintro (_|_) <;> rfl))
end
variable [CharZero K]
namespace Emb
variable [Algebra.IsAlgebraic ℚ K] {x:ι→ K}
lemma zfV (hx:(Set.range x).Finite):zg (fun v ↦ v.jY x):=by
 have:=zcd hx
 rw [show x= (fun i ↦ algebraMap (zC x) K (jE x i)) from rfl]
 unfold jY
 exact zwz (algebraMap (zC x) K) (zbn hx)
lemma zft (hx:(Set.range x).Finite):zg (fun v ↦ v.jG x) :=
 zfV (zcg hx 1)
lemma zcF (hx:(Set.range x).Finite) :
   mean K (fun v ↦ v.jY x)= qj x:=by
 have:=zcd hx
 rw [zeF hx]
 conv_lhs =>
   rw [show x= (fun i ↦ algebraMap (zC x) K (jE x i)) from rfl]
   unfold jY
 exact zhZ (algebraMap (zC x) K) (zbn hx)
lemma zfE (hx:(Set.range x).Finite) :
   mean K (fun v ↦ v.jG x)= zm x :=
 zcF (zcg hx 1)
lemma zus (hx:(Set.range x).Finite) (hne:x≠ 0)
   {f:Emb K→ ℝ} (hf:zg f)
   (h : ∀ (v:Emb K) i,v.abv (x i)≤ exp (f v)) :
   qj x≤ mean K f:=by
 rw [← zcF hx]
 exact zah (zfV hx) hf fun v ↦ v.zqL hne (h v)
lemma zxc (hx:(Set.range x).Finite)
   {f:Emb K→ ℝ} (hf:zg f) (hn : ∀ v,0≤ f v)
   (h : ∀ (v:Emb K) i,v.abv (x i)≤ exp (f v)) :
   zm x≤ mean K f:=by
 rw [← zfE hx]
 exact zah (zft hx) hf fun v ↦ v.zfW (hn v) (h v)
private lemma nonneg (hx:(Set.range x).Finite):0≤ qj x:=by
 rw [← zcF hx]
 by_cases h:x= 0
 · subst x
   simp
   exact (map_zero (mean K)).ge
 · obtain ⟨i,hi⟩:=Function.ne_iff.mp h
   rw [← product_formula (x i)]
   refine zah (jA _) (zfV hx) fun v ↦ ?_
   exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.zfg hx i)
end Emb
lemma zks (x:ι→ K):0≤ qj x:=by
 by_cases hx:(Set.range x).Finite∧ 0 < qb x
 · have:=zcf.mp hx.2
   rw [show x= (fun i ↦ algebraMap (zC x) K (jE x i)) from rfl,
     zkV]
   exact Emb.nonneg (zbn hx.1)
 · exact (zce hx).ge
lemma zdh (x:ι→ K):0≤ zm x:=zks _
lemma zzd (x:K):0≤ height x:=zdh _
lemma Emb.zvY [Algebra.IsAlgebraic ℚ K] {x:ι→ K}
   {f:Emb K→ ℝ} (hf:Emb.zg f) (hn : ∀ v,0≤ f v)
   (h : ∀ (v:Emb K) i,v.abv (x i)≤ exp (f v)) :
   zm x≤ Emb.mean K f:=by
 by_cases hx:(Set.range x).Finite
 · exact Emb.zxc hx hf hn h
 · rw [zm,zce]
   · exact Emb.qZ hf hn
   · rw [Option.range_elim]
     exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))
variable [Algebra.IsAlgebraic ℚ K] {x:ι→ K}
private lemma zwL (hx:(Set.range x).Finite) [NumberField (zC x)] :
   qb x* zm x =
     Height.logHeight (fun o ↦ Option.elim o 1 (jE x)):=by
 have ha:zm x= zm (jE x) :=
   zhE (algebraMap (zC x) K) (jE x)
 rw [ha,zmr (zbn hx),zdt]
 exact mul_div_cancel₀ _ (by exact_mod_cast (zhY hx).ne')
lemma Emb.ztQ (v:Emb K) (hx:(Set.range x).Finite) (i:ι) :
   v.abv (x i)≤ exp (qb x* zm x):=by
 have:=zcd hx
 rw [zwL hx]
 have h:=(v.comap (algebraMap (zC x) K)).place.ztm
   (zbn hx) i
 rw [Emb.zgl] at h
 exact h
lemma Emb.zEM (v:Emb K) (a:K) :
   v.abv a≤ exp ((minpoly ℚ a).natDegree* height a):=by
 rw [← zvF (ι:=Unit)]
 exact v.ztQ Set.finite_range_const ()
lemma norm_map_le (f:K →+* ℂ) (a:K) :
   ‖f a‖≤ exp ((minpoly ℚ a).natDegree* height a) :=
 Emb.zEM ⟨none,f⟩ a
end Ztv.Arith
end
end
end
section
section
noncomputable section
namespace Ztv.Arith
open Real NumberField
variable {ι:Type*}
private lemma zvH {F:Type*} [Field F] [NumberField F]
   (x:ι→ ℤ) (i:ι) (hi:x i= 1) :
   Height.logHeight (fun j => (x j:F)) =
     Module.finrank ℚ F* log (⨆ j,‖x j‖):=by
 have hx:(fun j => (x j:F))≠ 0:=by intro h;simpa [hi] using congrFun h i
 have:Nonempty ι:=⟨i⟩
 have hna (v:FinitePlace F):(⨆ j,v (x j:F))= 1:=by
   have hv:IsNonarchimedean (v ·):=FinitePlace.add_le v
   have hb (j:ι):v (x j:F)≤ 1:=hv.apply_intCast_le_one
   refine le_antisymm (ciSup_le hb) ?_
   have H:BddAbove (Set.range (fun j => v (x j:F))) :=
     ⟨1,by rintro _ ⟨j,rfl⟩;exact hb j⟩
   simpa [hi] using le_ciSup H i
 rw [Height.logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hx]
 rw [finprod_eq_one_of_forall_eq_one hna,mul_one]
 simp only [InfinitePlace.map_intCast,Finset.prod_pow_eq_pow_sum,
   InfinitePlace.sum_mult_eq,Real.log_pow]
variable (K:Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x:ι→ ℤ) :
   IntermediateField.adjoin ℚ (Set.range fun j => (x j:K)) = ⊥ := by
 rw [eq_bot_iff,IntermediateField.adjoin_le_iff]
 rintro _ ⟨j,rfl⟩
 exact IntermediateField.intCast_mem _ _
lemma zll (x:ι→ ℤ):qb (fun j => (x j:K))= 1:=by
 rw [qb,adjoin_intCast,IntermediateField.finrank_bot]
lemma zrC {x:ι→ ℤ} (hx:(Set.range x).Finite)
   (i:ι) (hi:x i= 1) :
   qj (fun j => (x j:K))= log (⨆ j,‖x j‖):=by
 let F:=IntermediateField.adjoin ℚ (Set.range fun j => (x j:K))
 have fd:FiniteDimensional ℚ F:=by unfold F;rw [adjoin_intCast];infer_instance
 have:NumberField F := @NumberField.mk _ _ _ fd
 rw [qj]
 have hx':(Set.range fun j => (x j:K)).Finite:=by
   simpa [← Set.range_comp] using! hx.image (Int.cast:ℤ→ K)
 rw [dif_pos ⟨hx',this⟩,zll]
 change Height.logHeight (fun j => (x j:F)) / _ = _
 have hf:Module.finrank ℚ F= 1:=zll K x
 rw [zvH x i hi,hf,Nat.cast_one,div_one,one_mul]
lemma ztp {x:ι→ ℤ} (hx:(Set.range x).Finite) :
   zm (fun i => (x i:K))= log (max 1 (⨆ i,‖x i‖)):=by
 let y (i:Option ι):=i.elim 1 x
 have hy:(Set.range y).Finite :=
   (hx.insert 1).subset (by rintro _ ⟨(_|i),rfl⟩;exact .inl rfl;exact .inr ⟨_,rfl⟩)
 rw [zm,show (fun i:Option ι => i.elim 1 (fun j => (x j:K))) =
   (fun i => (y i:K)) by ext (_|i) <;> simp [y]]
 rw [zrC K hy none rfl]
 congr 1
 have hx':BddAbove (Set.range fun i => ‖x i‖):=by
   simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
 have hy':BddAbove (Set.range fun i => ‖y i‖):=by
   simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
 have h1:(1:ℝ)≤ ⨆ i,‖y i‖ := by simpa [y] using le_ciSup hy' none
 refine le_antisymm (ciSup_le ?_)
   (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
 rintro (_|i)
 · simp [y]
 exact (le_ciSup hx' i).trans (le_max_right ..)
lemma zne (x:ℤ) :
   height (x:K)= log (max 1 ‖x‖):=by
 simpa [height] using ztp K (Set.finite_range (fun _:Unit => x))
end Ztv.Arith
end
end
end
section
section
noncomputable section
namespace Ztv.Arith
open Real Emb
variable {K ι κ:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp] lemma zkH:qj (0:ι→ K)= 0:=by
 rw [← zcF (x:=(0:ι→ K)) Set.finite_range_const]
 simp only [zDd]
 exact map_zero (mean K)
@[simp] lemma zvk:zm (0:ι→ K)= 0:=by
 rw [← zfE (x:=(0:ι→ K)) Set.finite_range_const]
 simp only [zAu]
 exact map_zero (mean K)
@[simp] lemma zIa:height (0:K)= 0:=zvk
section zEm
variable {x:ι→ K} {y:κ→ K}
lemma zhg (hy:(Set.range y).Finite) (h:Set.range x⊆ Set.range y) :
   qj x≤ qj y:=by
 by_cases h0:x= 0
 · rw [h0,zkH]
   exact zks _
 · rw [← zcF hy]
   refine zus (hy.subset h) h0 (zfV hy) fun v i ↦ ?_
   obtain ⟨j,e⟩:=h (Set.mem_range_self i)
   rw [← e]
   exact v.zfg hy j
lemma zkB (h:Set.range x= Set.range y) :
   qj x= qj y:=by
 by_cases hx:(Set.range x).Finite
 · exact le_antisymm (zhg (h ▸ hx) h.le) (zhg hx h.ge)
 · rw [zce (fun hx' ↦ hx hx'.1),
     zce (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma zvj (hy:(Set.range y).Finite) (h:Set.range x⊆ Set.range y) :
   zm x≤ zm y:=by
 apply zhg (zcg hy 1)
 rw [Option.range_elim,Option.range_elim]
 exact Set.insert_subset_insert h
lemma zuz (h:Set.range x= Set.range y) :
   zm x= zm y:=by
 apply zkB
 rw [Option.range_elim,Option.range_elim,h]
lemma zto (hx:(Set.range x).Finite) (f:κ→ ι) :
   zm (fun i ↦ x (f i))≤ zm x :=
 zvj hx (Set.range_comp_subset_range _ _)
lemma zrJ (x:ι→ K) {f:κ→ ι} (hf:Function.Surjective f) :
   zm (fun i ↦ x (f i))= zm x:=by
 apply zuz
 rw [← Function.comp_def,Set.range_comp,hf.range_eq,Set.image_univ]
lemma zta (a:K):zm (fun _:ι ↦ a)≤ height a :=
 zto Set.finite_range_const (fun _ ↦ ())
lemma ztR (h:1∈ Set.range x) :
   zm x= qj x:=by
 apply zkB
 rw [Option.range_elim,Set.insert_eq_of_mem h]
lemma zsU (a:K):qj (fun _:ι ↦ a)= 0:=by
 cases isEmpty_or_nonempty ι with
 | inl _ =>
   rw [show (fun _:ι ↦ a)= 0 from Subsingleton.elim _ _,zkH]
 | inr _ =>
   rw [← zcF Set.finite_range_const]
   simp_rw [zCk]
   exact product_formula a
@[simp] lemma zCf:height (1:K)= 0 :=
 (ztR ⟨(),rfl⟩).trans (zsU 1)
@[simp] lemma zGn:zm (1:ι→ K)= 0 :=
 le_antisymm ((zta 1).trans_eq zCf) (zdh _)
end zEm
section zEn
variable {x:ι→ K}
end zEn
section Powers
@[simp] lemma zpp (a:K):height a⁻¹= height a:=by
 let x:Unit→ K:=fun _ ↦ a
 let b:=jE x ()
 have:=zcd (Set.finite_range x)
 rw [show a= algebraMap (zC x) K b from rfl,← map_inv₀,
   height_map,height_map,zpP,zpP,Height.logHeight₁_inv]
end Powers
namespace Emb
structure zT (f:Emb K→ ℝ) (a:ℝ):Prop where
 zg:Emb.zg f
 nonneg (v):0≤ f v
 zh:mean K f≤ a
namespace zT
variable {f g:Emb K→ ℝ} {a b:ℝ}
lemma mono (hf:zT f a) (h:a≤ b):zT f b :=
 ⟨hf.zg,hf.nonneg,hf.zh.trans h⟩
lemma add (hf:zT f a) (hg:zT g b) :
   zT (fun v ↦ f v+ g v) (a+ b) :=
 ⟨hf.zg.add hg.zg,fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
   (jS f g).trans_le (add_le_add hf.zh hg.zh)⟩
lemma mul (hf:zT f a) (hb:0≤ b) :
   zT (fun v ↦ b* f v) (b* a) :=
 ⟨hf.zg.const_mul b,fun v ↦ mul_nonneg hb (hf.nonneg v),
   (znh b f).trans_le (mul_le_mul_of_nonneg_left hf.zh hb)⟩
lemma sum {s:Finset ι} {f:ι→ Emb K→ ℝ} {a:ι→ ℝ} (hf : ∀ i∈ s,zT (f i) (a i)) :
   zT (fun v ↦ ∑ i∈ s,f i v) (∑ i∈ s,a i) :=
 ⟨zgh (fun i hi ↦ (hf i hi).zg),fun v ↦ Finset.sum_nonneg
   (fun i hi ↦ (hf i hi).nonneg v),
   (zDW s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).zh)⟩
lemma aff (hf:zT f a) {x:ι→ K}
   (h : ∀ (v:Emb K) i,v.abv (x i)≤ exp (f v)) :
   zm x≤ a :=
 (zvY hf.zg hf.nonneg h).trans hf.zh
end zT
lemma zdG {a:ℝ} (ha:0≤ a):zT (fun v:Emb K ↦ v.arch a) a :=
 ⟨qN _,fun v ↦ v.zaE ha,(zag _).le⟩
lemma zbc {x:ι→ K} (hx:(Set.range x).Finite) :
   zT (fun v ↦ v.jG x) (zm x) :=
 ⟨zft hx,fun v ↦ v.zbw hx,(zfE hx).le⟩
end Emb
section Arithmetic
variable {x y:ι→ K}
lemma zvZ (hx:(Set.range x).Finite) :
   zm (fun i ↦ -x i)= zm x:=by
 have h {z:ι→ K} (hz:(Set.range z).Finite) :
     zm (fun i ↦ -z i)≤ zm z:=by
   refine (zbc hz).aff fun v i ↦ ?_
   rw [v.abv.map_neg]
   exact v.jL hz i
 exact le_antisymm (h hx) (by simpa using h (zcl hx (- ·)))
@[simp] lemma zIr (a:K):height (-a)= height a :=
 zvZ Set.finite_range_const
lemma zrK {J:κ→ Type*} {y : ∀ j,J j→ K}
   {s:Finset κ} (hy : ∀ j∈ s,(Set.range (y j)).Finite)
   (h : ∀ i,∃ j∈ s,x i∈ Set.range (y j)) :
   zm x≤ ∑ j∈ s,zm (y j):=by
 refine (zT.sum (fun j hj ↦ zbc (hy j hj))).aff fun v i ↦ ?_
 obtain ⟨j,hj,k,hk⟩:=h i
 rw [← hk]
 exact (v.jL (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
   (f:=fun l ↦ v.jG (y l)) (fun l hl ↦ v.zbw (hy l hl)) hj))
end Arithmetic
section
variable (v:Emb K)
end
end Ztv.Arith
end
end
end
section
namespace Ztv
noncomputable abbrev zb:IntermediateField ℚ ℂ :=
 algebraicClosure ℚ ℂ
instance:IsAlgClosure ℚ zb:=algebraicClosure.isAlgClosure ℚ ℂ
instance:IsAlgClosed zb:=IsAlgClosure.isAlgClosed ℚ
end Ztv
end
section
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace Ztv
section Krull
variable {F E:Type*} [Field F] [Field E] [Algebra F E]
lemma zeD {x:E} (hx:IsAlgebraic F x)
   (g:Gal(E/F)) : ∀ᶠ h:Gal(E/F) in 𝓝 g,h x= g x:=by
 let L:=adjoin F {x}
 have:FiniteDimensional F L:=adjoin.finiteDimensional hx.isIntegral
 have ht:Tendsto (fun h => g⁻¹* h) (𝓝 g) (𝓝 1):=by
   simpa only [inv_mul_cancel] using
     (continuous_id'.const_mul g⁻¹).tendsto g
 filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
   with h hh
 have hfix:g.symm (h x)= x :=
   (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
 exact g.symm.injective (by rw [hfix,g.symm_apply_apply])
lemma zvU {X:Type*} {l:Filter X}
   {f:X→ Gal(E/F)} {g:Gal(E/F)} :
   Tendsto f l (𝓝 g) ↔
   ∀ x:E,IsAlgebraic F x → ∀ᶠ i in l,f i x= g x:=by
 refine ⟨fun h _ hx => h.eventually (zeD hx g),fun h => ?_⟩
 suffices ht:Tendsto (fun i => g⁻¹* f i) l (𝓝 1) by
   simpa using ht.const_mul g
 intro s hs
 obtain ⟨L,hL,hs⟩:=(krullTopology_mem_nhds_one_iff F E s).mp hs
 let b:=Module.finBasis F L
 have hb : ∀ᶠ i in l,∀ j,f i (b j)= g (b j):=by
   refine eventually_all.mpr fun j => h _ ?_
   exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
 change ∀ᶠ i in l,g⁻¹* f i∈ s
 filter_upwards [hb] with i hi
 apply hs
 refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
 have hfg:((f i).toAlgHom.comp L.val).toLinearMap= (g.toAlgHom.comp L.val).toLinearMap :=
   b.ext hi
 have hx':f i x= g x:=DFunLike.congr_fun hfg ⟨x,hx⟩
 change g.symm (f i x)= x
 rw [hx',g.symm_apply_apply]
lemma zkL {X:Type*} [TopologicalSpace X]
   {f:X→ Gal(E/F)} :
   Continuous f ↔
   ∀ x:E,IsAlgebraic F x → ∀ i,∀ᶠ j in 𝓝 i,f j x= f i x:=by
 rw [continuous_iff_continuousAt]
 simp only [ContinuousAt,zvU]
 exact ⟨fun h x hx i => h i x hx,fun h i x hx => h x hx i⟩
end Krull
abbrev GQ:=Gal(zb/ℚ)
def zEN:Gal(ℂ/ℚ) →* GQ :=
 AlgEquiv.restrictNormalHom zb
@[simp]
lemma zIl (g:Gal(ℂ/ℚ)) (x:zb):(zEN g x:ℂ)= g x :=
 AlgEquiv.restrictNormalHom_apply _ _ _
variable (K:IntermediateField ℚ ℂ)
def jj:IntermediateField ℚ zb:=K.comap zb.val
@[simp]
lemma zIO {x:zb}:x∈ jj K↔ (x:ℂ)∈ K:=Iff.rfl
def GK:Subgroup GQ:=(jj K).fixingSubgroup
lemma zEQ {g:GQ}:g∈ GK K↔ ∀ x:zb,(x:ℂ)∈ K→ g x= x :=
 (jj K).mem_fixingSubgroup_iff _
lemma zBk:IsClosed (GK K:Set GQ) :=
 InfiniteGalois.fixingSubgroup_isClosed (jj K)
instance zGD:CompactSpace (GK K) :=
 isCompact_iff_compactSpace.mp (zBk K).isCompact
@[simp]
lemma zHk:fixedField (GK K)= jj K :=
 InfiniteGalois.fixedField_fixingSubgroup _
@[simp]
lemma zqb (L:IntermediateField ℚ zb):jj (L.map zb.val)= L :=
 IntermediateField.comap_map ..
@[simp]
lemma zJs (L:IntermediateField ℚ zb):GK (L.map zb.val)= L.fixingSubgroup:=by
 rw [GK,zqb]
@[simp]
lemma zIU:jj ⊥ = ⊥ := by
 have h:=zqb ⊥
 erw [IntermediateField.map_bot] at h
 exact h
@[simp]
lemma zJr:GK ⊥ = ⊤ := by simp [GK]
@[simp]
lemma zIw:jj zb = ⊤ := by
 exact top_unique (fun x _ => x.prop)
@[simp]
lemma zJi:GK zb = ⊥ := by simp [GK]
section Instances
variable {L M:Type*} [Field L] [CharZero L] [Field M] [CharZero M]
 (S T:IntermediateField ℚ L) [NumberField S] [NumberField T]
instance zGG:NumberField (⊥ : IntermediateField ℚ L) :=
 NumberField.of_module_finite ℚ _
instance zGI:NumberField ↥(S ⊔ T) :=
 NumberField.of_module_finite ℚ _
instance zGH (i:L →ₐ[ℚ] M):NumberField (S.map i) :=
 NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
lemma zCl:K≤ zb:=le_algebraicClosure ℚ ℂ K
def qR:K →ₐ[ℚ] zb:=inclusion (zCl K)
@[simp]
lemma zHA (x:K):(qR K x:ℂ)= x:=rfl
lemma zuP:Function.Injective (qR K):=(qR K).injective
def zfS:K ≃ₐ[ℚ] jj K where
 __:=(qR K).codRestrict (jj K).toSubalgebra (fun x => x.prop)
 invFun x:=⟨x.1.1,x.prop⟩
 left_inv _:=rfl
 right_inv _:=rfl
@[simp]
lemma zGQ (x:K):(zfS K x:zb)= qR K x:=rfl
instance zGi:NumberField (jj K) :=
 NumberField.of_ringEquiv _ _ (zfS K).toRingEquiv
lemma zIK:IsOpen (GK K:Set GQ):=fixingSubgroup_isOpen _
lemma zDM:(GK K).index= Module.finrank ℚ K :=
 ((zfS K).toLinearEquiv.finrank_eq.trans
   (IntermediateField.finrank_eq_fixingSubgroup_index zb (jj K))).symm
instance zGU:(GK K).FiniteIndex where
 index_ne_zero:=by rw [zDM];exact Module.finrank_pos.ne'
lemma zzt:(GK K).Normal↔ IsGalois ℚ K :=
 (InfiniteGalois.normal_iff_isGalois (jj K)).trans (zfS K).transfer_galois.symm
instance zIQ [IsGalois ℚ K]:(GK K).Normal:=(zzt K).mpr inferInstance
lemma zmE {g:GQ} :
   g∈ GK K↔ ∀ x,g (qR K x)= qR K x:=by
 rw [zEQ]
 exact ⟨fun h x => h _ x.prop,fun h x hx => h ⟨x,hx⟩⟩
@[simp]
lemma zGO (g:GK K) (x:K):(g:GQ) (qR K x)= qR K x :=
 (zmE K).mp g.prop x
variable (L:IntermediateField ℚ ℂ) [NumberField L]
@[simp]
lemma zIN:(jj K).map zb.val= K:=by
 ext x
 exact ⟨by rintro ⟨y,hy,rfl⟩;exact hy,
   fun hx => ⟨qR K ⟨x,hx⟩,hx,rfl⟩⟩
end Finite
section Restrict
variable [NumberField K] [Normal ℚ K]
def zjr:GQ →* Gal(K/ℚ) :=
 letI:=(qR K).toRingHom.toAlgebra
 AlgEquiv.restrictNormalHom K
@[simp]
lemma zlv (g:GQ) (x:K) :
   qR K (zjr K g x)= g (qR K x) :=
 letI:=(qR K).toRingHom.toAlgebra
 AlgEquiv.restrictNormal_commutes g K x
@[simp]
lemma zHi (g:GQ) (x:K) :
   (zjr K g x:ℂ)= g (qR K x) :=
 congrArg Subtype.val (zlv K g x)
@[simp]
lemma zHm:(zjr K).ker= GK K:=by
 ext g
 rw [MonoidHom.mem_ker,zmE,AlgEquiv.ext_iff]
 simp_rw [← zlv,(zuP K).eq_iff]
 rfl
end Restrict
end Ztv
end
end
end
section
section
noncomputable section
namespace Ztv.Arith
open IntermediateField
variable {K ι:Type*} [Field K] [CharZero K] {x:ι→ K}
def zhT (x:ι→ K):Set (ι→ K) :=
 Set.range (fun g:Gal(K/ℚ) ↦ fun i ↦ g (x i))
def zay (x:ι→ K):Set (Set K) :=
 Set.range (fun g:Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))
lemma zuD (x:ι→ K) :
   zay x= Set.range '' zhT x :=
 Set.range_comp Set.range (fun g:Gal(K/ℚ) ↦ fun i ↦ g (x i))
def zfr (x:ι→ K) (p:Gal(K/ℚ) × ι):K :=
 p.1 (x p.2)
lemma zut (x:ι→ K) :
   Set.range (zfr x) = ⋃₀ zay x:=by
 ext
 constructor
 · rintro ⟨⟨g,i⟩,rfl⟩
   exact ⟨_,⟨g,rfl⟩,i,rfl⟩
 · rintro ⟨_,⟨g,rfl⟩,i,rfl⟩
   exact ⟨(g,i),rfl⟩
lemma zrI (x:ι→ K) (g:Gal(K/ℚ)) :
   g∈ (zC x).fixingSubgroup↔ ∀ i,g (x i)= x i:=by
 rw [IntermediateField.mem_fixingSubgroup_iff]
 refine ⟨fun h i ↦ h _ (zni x i),fun h y hy ↦ ?_⟩
 have he:g.toAlgHom.comp (zC x).val= (zC x).val:=by
   apply adjoin_algHom_ext
   rintro _ ⟨i,rfl⟩
   exact h i
 exact DFunLike.congr_fun he ⟨y,hy⟩
lemma zsh (x:ι→ K) :
   (zC x).fixingSubgroup= MulAction.stabilizer Gal(K/ℚ) x:=by
 ext
 rw [zrI,MulAction.mem_stabilizer_iff,funext_iff]
 rfl
open scoped Pointwise in
lemma zsu (H:Subgroup Gal(K/ℚ)) [H.FiniteIndex]
   (h : ∀ g∈ H,∀ i,g (x i)∈ Set.range x) :
   (zay x).ncard≤ H.index:=by
 have horb:zay x= MulAction.orbit Gal(K/ℚ) (Set.range x):=by
   apply congrArg Set.range
   exact funext fun g ↦ Set.range_comp g x
 rw [horb,← MulAction.index_stabilizer]
 apply Subgroup.index_antitone
 intro g hg
 rw [MulAction.mem_stabilizer_iff]
 show (g:Gal(K/ℚ)) '' Set.range x= _
 apply Set.Subset.antisymm
 · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
   exact h g hg i
 · rintro _ ⟨i,rfl⟩
   exact ⟨_,h _ (H.inv_mem hg) i,g.apply_symm_apply _⟩
variable [Normal ℚ K]
lemma ztj (x:ι→ K) :
   (zhT x).ncard= qb x:=by
 have:IsGalois ℚ K:=⟨⟩
 rw [zdt,finrank_eq_fixingSubgroup_index,zsh,
   MulAction.index_stabilizer]
 rfl
lemma zsL (hx:(Set.range x).Finite):(zhT x).Finite :=
 Set.finite_of_ncard_pos (by rw [ztj];exact zhY hx)
lemma zky (hx:(Set.range x).Finite):(zay x).Finite:=by
 rw [zuD]
 exact (zsL hx).image _
lemma zsg (hx:(Set.range x).Finite) :
   (Set.range (zfr x)).Finite:=by
 rw [zut]
 refine (zky hx).sUnion ?_
 rintro _ ⟨g,rfl⟩
 exact zcl hx g
lemma zrQ (hx:(Set.range x).Finite) :
   zm (zfr x)≤ (zay x).ncard* zm x:=by
 classical
 let:=(zky hx).fintype
 choose g hg using (fun s:zay x ↦
   show ∃ g:Gal(K/ℚ),Set.range (fun i ↦ g (x i))= s.val from s.property)
 calc
   _≤ ∑ s,zm (fun i ↦ g s (x i)):=by
     refine zrK (fun s _ ↦ zcl hx (g s)) ?_
     rintro ⟨f,i⟩
     refine ⟨⟨_,f,rfl⟩,Finset.mem_univ _,?_⟩
     rw [hg]
     exact ⟨i,rfl⟩
   _ = _:=by simp [zhE]
namespace Emb
lemma zxp (v w:Emb K) (h:v.base= w.base) :
   ∃ g:Gal(K/ℚ),v.comap (g:K →+* K)= w:=by
 rcases v with ⟨p,κ⟩
 rcases w with ⟨q,σ⟩
 change p= q at h
 subst q
 let:=κ.toAlgebra
 exact ⟨σ.toRatAlgHom.restrictNormal' K,congrArg (mk p)
   (RingHom.ext (σ.toRatAlgHom.restrictNormal_commutes K))⟩
lemma zrX (v:Emb K) (hx:(Set.range x).Finite) :
   v.jG x≤ (zay x).ncard* zm x:=by
 have hf:=zsg hx
 have h (w:Emb K) (hw:w.base= v.base):v.jG x≤ w.jG (zfr x):=by
   obtain ⟨g,rfl⟩:=zxp w v hw
   exact zfW _ (w.zbw hf) fun i ↦ w.jL hf (g,i)
 refine le_trans ?_ (zrQ hx)
 rw [← zfE hf]
 refine le_trans ?_ (ztu v.base (zft hf)
   (fun w ↦ w.zbw hf))
 obtain ⟨b,hb⟩:=(zft hf).bounded
 rw [zeQ]
 exact (zfa (fun σ ↦ ⟨h ⟨_,σ⟩ rfl,
   (le_abs_self _).trans (hb ⟨_,σ⟩)⟩)).1
lemma zsH (v:Emb K) (hx:(Set.range x).Finite) (i:ι) :
   v.abv (x i)≤ Real.exp ((zay x).ncard* zm x) :=
 (v.jL hx i).trans (Real.exp_le_exp.mpr (v.zrX hx))
end Emb
lemma Emb.zzI (v:Emb K) (hx:(Set.range x).Finite)
   (H:Subgroup Gal(K/ℚ)) [H.FiniteIndex]
   (h : ∀ g∈ H,∀ i,g (x i)∈ Set.range x) (i:ι) :
   v.abv (x i)≤ Real.exp (H.index* zm x) :=
 (v.zsH hx i).trans (Real.exp_le_exp.mpr
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (zsu H h))
     (zdh _)))
section Complex
end Complex
end Ztv.Arith
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
class System (P:Type*) (K:outParam (Type*)) [outParam (Field K)] where
 abv:P→ AbsoluteValue K ℝ
 jI:P→ Prop
 jq (v:P) : ¬ jI v→ IsNonarchimedean (abv v)
 mean:(P→ ℝ)→ ℝ
 zg:(P→ ℝ)→ Prop
export System (abv jI mean)
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
abbrev Light (f:P→ ℝ):Prop:=System.zg f
def arch (v:P) (c:ℝ):ℝ:=if jI v then c else 0
class Laws (P:Type*) {K:outParam (Type*)} [outParam (Field K)] [outParam (System P K)]:Prop where
 qN (c:ℝ):Light fun v:P => arch v c
 jA (x:K):Light fun v:P => log (abv v x)
 zoU {f g:P→ ℝ} (hg:Light g)
   (h : ∀ v,|f v|≤ |g v|):Light f
 zpT {f g:P→ ℝ} (hf:Light f) (hg:Light g) :
   Light fun v => f v+ g v
 zpU (c:ℝ) {f:P→ ℝ} (hf:Light f) :
   Light fun v => c* f v
 zag (c:ℝ):mean (fun v:P => arch v c)= c
 product_formula (x:K):mean (fun v:P => log (abv v x))= 0
 zah {f g:P→ ℝ} (hf:Light f) (hg:Light g)
   (h : ∀ v,f v≤ g v):mean f≤ mean g
 jS {f g:P→ ℝ} (hf:Light f) (hg:Light g) :
   mean (fun v => f v+ g v)= mean f+ mean g
 zcN (c:ℝ) {f:P→ ℝ} (hf:Light f) :
   mean (fun v => c* f v)= c* mean f
structure IsSeminorm (v:P) (g:V→ ℝ):Prop where
 nonneg (x):0≤ g x
 add_le (x y):g (x+ y)≤ g x+ g y
 smul (a:K) (x):g (a • x)= abv v a* g x
 jq : ¬ jI v→ IsNonarchimedean g
structure zq (v:P) (g:V→ ℝ):Prop extends IsSeminorm v g where
 bound (f:V →ₗ[K] K) : ∃ C:ℝ,∀ x,abv v (f x)≤ C* g x
structure Good (g:P→ V→ ℝ):Prop where
 seminorm (v):IsSeminorm v (g v)
 upper (x) : ∃ E,Light E∧ ∀ v,g v x≤ exp (E v)
 lower (f:V →ₗ[K] K) :
   ∃ E,Light E∧ ∀ v x,abv v (f x)≤ exp (E v)* g v x
def height (g:P→ V→ ℝ) (x:V):ℝ:=mean fun v => log (g v x)
variable {ι:Type*}
def zy [Fintype ι] [DecidableEq ι] (v:P) (g:V→ ℝ)
   (b a:Basis ι K V):ℝ :=
 (∑ i,log (g (a i))) - log (abv v (b.det a))
def zu [Fintype ι] [DecidableEq ι] (v:P) (g:V→ ℝ)
   (b:Basis ι K V):ℝ :=
 ⨅ a,zy v g b a
def zh (g:P→ V→ ℝ):ℝ :=
 if _:FiniteDimensional K V then mean fun v => zu v (g v) (Module.finBasis K V)
 else 0
def sup (v:P) (x:ι→ K):ℝ := ⨆ i,abv v (x i)
def test (v:P) (f:V →ₗ[K] (ι→ K)) (x:V):ℝ:=sup v (f x)
def quotient (g:V→ ℝ) (p:V →ₗ[K] W) (y:W):ℝ :=
 sInf (g '' {x | p x= y})
def zR (g:V→ ℝ) (x:ι→ V):ℝ := ⨆ i,g (x i)
def tensor (v:P) (g:V→ ℝ) (h:W→ ℝ) (z:V ⊗[K] W):ℝ :=
 sSup { a | ∃ r,IsSeminorm v r∧ (∀ x y,r (x ⊗ₜ y)≤ g x* h y)∧ r z= a}
def qC (g:P→ V→ ℝ) (E:P→ ℝ):Prop :=
 ∀ S:Submodule K V,S≠ ⊥ →
   ∃ f:V →ₗ[K] K,(∃ x∈ S,f x≠ 0) ∧
     ∀ v,∀ x∈ S,abv v (f x)≤ exp (E v)* g v x
end Ztv.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Gauge
variable {K:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
instance:System (Emb K) K where
 abv:=Emb.abv
 jI v:=v.base= none
 jq:=Emb.isNonarchimedean
 mean:=Emb.mean K
 zg:=Emb.zg
@[simp] lemma zJj (v:Emb K):abv v= v.abv:=rfl
@[simp] lemma zIs (v:Emb K):jI v↔ v.base= none:=Iff.rfl
@[simp] lemma zqj (v:Emb K) (c:ℝ):arch v c= v.arch c:=by
 simp [arch,Emb.arch]
end Ztv.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K:Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι:Type*}
instance:Laws (Emb K) where
 qN c:=by simp only [zqj];exact Emb.qN c
 jA:=Emb.jA
 zoU hg:=Emb.zg.mono hg
 zpT hf hg:=Emb.zg.add hf hg
 zpU c _ hf:=Emb.zg.const_mul hf c
 zag c:=by simp only [zqj];exact Emb.zag c
 product_formula:=Emb.product_formula
 zah hf hg:=Emb.zah hf hg
 jS _ _:=Emb.jS ..
 zcN _ _ _:=Emb.znh ..
end Ztv.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
lemma zqD {v:P} (h:jI v) (c:ℝ):arch v c= c:=if_pos h
lemma zzK {v:P} (h : ¬jI v) (c:ℝ):arch v c= 0:=if_neg h
@[simp] lemma zpF (v:P):arch v 0= 0:=by simp [arch]
lemma zxN (v:P) (a b:ℝ):arch v (a* b)= a* arch v b:=by
 by_cases h:jI v <;> simp [arch,h]
lemma zgc (v:P) {a b:ℝ} (h:a≤ b):arch v a≤ arch v b:=by
 unfold arch
 split <;> [exact h;exact le_rfl]
lemma zaE (v:P) {a:ℝ} (h:0≤ a):0≤ arch v a :=
 (zpF _).symm.trans_le (zgc v h)
export Laws (qN jA zah zag zcN jS product_formula)
section
variable [Laws P] {f g:P→ ℝ}
lemma zdP:Light (fun _:P => 0):=by
 simpa using (qN (P:=P) 0)
lemma Light.mono (hg:Light g) (h : ∀ v,|f v|≤ |g v|):Light f :=
 Laws.zoU hg h
lemma Light.add (hf:Light f) (hg:Light g):Light fun v => f v+ g v :=
 Laws.zpT hf hg
lemma Light.const_mul (c:ℝ) (hf:Light f):Light fun v => c* f v :=
 Laws.zpU c hf
lemma Light.abs (hf:Light f):Light fun v => |f v| :=
 hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf:Light f):Light fun v => - f v :=
 hf.mono (fun _ => (abs_neg _).le)
lemma znG {h:P→ ℝ} (hf:Light f) (hg:Light g)
   (hl : ∀ v,f v≤ h v) (hr : ∀ v,h v≤ g v):Light h:=by
 apply (hf.abs.add hg.abs).mono
 intro v
 rw [abs_of_nonneg (by positivity:0≤ |f v| + |g v|),abs_le]
 exact ⟨le_trans (by linear_combination abs_nonneg (g v)+ neg_le_abs (f v)) (hl v),
   (hr v).trans (by linear_combination abs_nonneg (f v)+ le_abs_self (g v))⟩
lemma zjm:mean (fun _:P => 0)= 0:=by simpa using (zag (P:=P) 0)
lemma qZ (hf:Light f) (h : ∀ v,0≤ f v):0≤ mean f :=
 zjm.symm.trans_le (zah zdP hf h)
lemma zDV (hf:Light f):mean (fun v => -f v) = -mean f:=by
 simpa using zcN (-1) hf
end
structure qh (f:P→ ℝ) (m:ℝ):Prop where
 zg:Light f
 eq:mean f= m
lemma Light.zgz {f:P→ ℝ} (hf:Light f):qh f (mean f):=⟨hf,rfl⟩
section
variable [Laws P] {f g:P→ ℝ} {a b:ℝ}
lemma qh.le (hf:qh f a) (hg:qh g b)
   (h : ∀ v,f v≤ g v):a≤ b:=by
 rw [← hf.eq,← hg.eq]
 exact zah hf.zg hg.zg h
lemma zfD (c:ℝ):qh (fun v:P => arch v c) c :=
 ⟨qN c,zag c⟩
lemma zoQ (x:K):qh (fun v:P => log (abv v x)) 0 :=
 ⟨jA _,product_formula _⟩
lemma zog:qh (fun _:P => 0) 0:=⟨zdP,zjm⟩
lemma qh.neg (hf:qh f a):qh (fun v => -f v) (-a) :=
 ⟨hf.zg.neg,by rw [zDV hf.zg,hf.eq]⟩
lemma qh.add (hf:qh f a) (hg:qh g b) :
   qh (fun v => f v+ g v) (a+ b) :=
 ⟨hf.zg.add hg.zg,by rw [jS hf.zg hg.zg,hf.eq,hg.eq]⟩
lemma qh.const_mul (c:ℝ) (hf:qh f a) :
   qh (fun v => c* f v) (c* a) :=
 ⟨hf.zg.const_mul c,by rw [zcN c hf.zg,hf.eq]⟩
lemma zBf {s:Finset ι} {f:ι→ P→ ℝ} {m:ι→ ℝ}
   (h : ∀ i∈ s,qh (f i) (m i)) :
   qh (fun v => ∑ i∈ s,f i v) (∑ i∈ s,m i):=by
 induction s using Finset.induction_on with
 | empty => simpa using (zog (P:=P))
 | insert i s hi ih =>
   simp only [Finset.sum_insert hi]
   exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma zgh {s:Finset ι} {f:ι→ P→ ℝ}
   (h : ∀ i∈ s,Light (f i)):Light (fun v => ∑ i∈ s,f i v) :=
 (zBf (fun i hi => (h i hi).zgz)).zg
lemma zls [Finite ι] {f:ι→ P→ ℝ}
   (h : ∀ i,Light (f i)) :
   ∃ g,Light g∧ (∀ v,0≤ g v)∧ ∀ v i,f i v≤ g v:=by
 cases nonempty_fintype ι
 refine ⟨_,zgh (s:=Finset.univ) (fun i _ => (h i).abs),
   fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,fun v i => ?_⟩
 exact (le_abs_self _).trans (Finset.single_le_sum (f:=fun j => |f j v|)
   (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
lemma zbv (v:P):IsSeminorm v (abv v) where
 nonneg:=(abv v).nonneg
 add_le:=(abv v).add_le
 smul:=map_mul (abv v)
 jq:=System.jq v
variable {v:P}
namespace IsSeminorm
variable {g:V→ ℝ} (hg:IsSeminorm v g)
include hg
lemma map_zero:g 0= 0:=by simpa using hg.smul 0 0
lemma map_neg (x:V):g (-x)= g x:=by simpa using hg.smul (-1) x
lemma comp (f:W →ₗ[K] V):IsSeminorm v (fun x => g (f x)) where
 nonneg _:=hg.nonneg _
 add_le x y:=by rw [map_add];exact hg.add_le ..
 smul a x:=by rw [map_smul,hg.smul]
 jq hv x y:=by simp only [map_add];exact hg.jq hv _ _
lemma scale {c:ℝ} (hc:0≤ c):IsSeminorm v (fun x => c* g x) where
 nonneg x:=mul_nonneg hc (hg.nonneg x)
 add_le x y:=by rw [← mul_add];exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
 smul a x:=by rw [hg.smul,mul_left_comm]
 jq hv x y:=by
   beta_reduce
   rw [← mul_max_of_nonneg _ _ hc]
   exact mul_le_mul_of_nonneg_left (hg.jq hv _ _) hc
lemma sum_le (s:Finset ι) (f:ι→ V) :
   g (∑ i∈ s,f i)≤ ∑ i∈ s,g (f i):=by
 induction s using Finset.induction_on with
 | empty => simp [hg.map_zero]
 | insert a s ha ih =>
   rw [Finset.sum_insert ha,Finset.sum_insert ha]
   exact (hg.add_le ..).trans (add_le_add le_rfl ih)
lemma zvR (hv : ¬jI v) {s:Finset ι} {f:ι→ V}
   {C:ℝ} (hC:0≤ C) (h : ∀ i∈ s,g (f i)≤ C):g (∑ i∈ s,f i)≤ C:=by
 rcases s.eq_empty_or_nonempty with rfl | hs
 · simpa [hg.map_zero] using hC
 exact ((hg.jq hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma zDt {s:Finset ι} {f:ι→ V}
   {C:ℝ} (hC:0≤ C) (h : ∀ i∈ s,g (f i)≤ C) :
   g (∑ i∈ s,f i)≤ exp (arch v (log s.card))* C:=by
 by_cases hv:jI v
 · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
   rw [zqD hv,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
 · simpa only [zzK hv,exp_zero,one_mul] using hg.zvR hv hC h
lemma zdS [Fintype ι] {f:ι→ V} {C:ℝ} (hC:0≤ C)
   (h : ∀ i,g (f i)≤ C) :
   g (∑ i,f i)≤ exp (arch v (log (Fintype.card ι)))* C :=
 hg.zDt hC (fun i _ => h i)
end IsSeminorm
lemma zmz {g:ι→ V→ ℝ} (hg : ∀ i,IsSeminorm v (g i))
   (hb : ∀ x,BddAbove (Set.range (fun i => g i x))) :
   IsSeminorm v (fun x => ⨆ i,g i x):=by
 have h0 (x:V):0≤ ⨆ i,g i x:=iSup_nonneg fun i => (hg i).nonneg x
 refine ⟨h0,fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
   fun a x => ?_,fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
 · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
 · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
   exact iSup_congr (fun i => (hg i).smul a x)
 · exact fun i => ((hg i).jq hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace zq
variable {g:V→ ℝ} (hg:zq v g)
include hg
lemma zero_iff (x:V):g x= 0↔ x= 0:=by
 refine ⟨fun h => ?_,by rintro rfl;exact hg.map_zero⟩
 by_contra hx
 obtain ⟨f,hf⟩:=Module.Projective.exists_dual_eq_one K hx
 obtain ⟨C,hc⟩:=hg.bound f
 specialize hc x
 norm_num [h,hf] at hc
lemma pos {x:V} (hx:x≠ 0):0 < g x :=
 (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
lemma zpH (f:V →ₗ[K] K) : ∃ c:ℝ,∀ x,abv v (f x)≤ exp c* g x:=by
 obtain ⟨C,h⟩:=hg.bound f
 exact ⟨log C,fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
lemma znU [Finite ι] (f:ι→ V →ₗ[K] K) :
   ∃ c:ℝ,∀ x i,abv v (f i x)≤ exp c* g x:=by
 choose c h using fun i => hg.zpH (f i)
 obtain ⟨d,hd⟩:=(Set.finite_range c).bddAbove
 exact ⟨d,fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
   (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
lemma comp {f:W →ₗ[K] V} (hf:Function.Injective f) :
   zq v (fun x => g (f x)):=by
 obtain ⟨r,hr⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
 refine ⟨hg.toIsSeminorm.comp _,fun l => ?_⟩
 obtain ⟨C,h⟩:=hg.bound (l.comp r)
 refine ⟨C,fun x => ?_⟩
 have hr':r (f x)= x:=LinearMap.congr_fun hr x
 simpa only [LinearMap.comp_apply,hr'] using h (f x)
end zq
namespace Good
variable {g:P→ V→ ℝ} (hg:Good g)
include hg
lemma je (v):zq v (g v):=by
 refine ⟨hg.seminorm v,fun f => ?_⟩
 obtain ⟨E, -,h⟩:=hg.lower f
 exact ⟨_,h v⟩
lemma nonneg (v) (x):0≤ g v x:=(hg.seminorm v).nonneg x
lemma pos (v) {x} (hx:x≠ 0):0 < g v x:=(hg.je v).pos hx
lemma map_zero (v):g v 0= 0:=(hg.seminorm v).map_zero
lemma smul (v) (a:K) (x):g v (a • x)= abv v a* g v x :=
 (hg.seminorm v).smul ..
lemma comp {f:W →ₗ[K] V} (hf:Function.Injective f) :
   Good (fun v x => g v (f x)):=by
 obtain ⟨r,hr⟩:=f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
 refine ⟨fun v => (hg.seminorm v).comp _,fun _ => hg.upper _,fun l => ?_⟩
 obtain ⟨E,hE,h⟩:=hg.lower (l.comp r)
 refine ⟨E,hE,fun v x => ?_⟩
 have hr':r (f x)= x:=LinearMap.congr_fun hr x
 simpa only [LinearMap.comp_apply,hr'] using h v (f x)
lemma submodule (S:Submodule K V):Good (fun v (x:S) => g v x) :=
 hg.comp S.subtype_injective
variable [Laws P]
lemma ziI [Finite ι] (x:ι→ V) :
   ∃ E,Light E∧ ∀ v i,g v (x i)≤ exp (E v):=by
 choose E hE h using fun i => hg.upper (x i)
 obtain ⟨F,hF, -,h'⟩:=zls hE
 exact ⟨F,hF,fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
lemma zom [Finite ι] (f:ι→ V →ₗ[K] K) :
   ∃ E,Light E∧ ∀ v x i,abv v (f i x)≤ exp (E v)* g v x:=by
 choose E hE h using fun i => hg.lower (f i)
 obtain ⟨F,hF, -,h'⟩:=zls hE
 exact ⟨F,hF,fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
   (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
lemma zCo {h:P→ V→ ℝ} (hs : ∀ v,IsSeminorm v (h v))
   {E F:P→ ℝ} (hE:Light E) (hF:Light F)
   (he : ∀ v x,g v x≤ exp (E v)* h v x)
   (hf : ∀ v x,h v x≤ exp (F v)* g v x):Good h:=by
 refine ⟨hs,fun x => ?_,fun f => ?_⟩
 · obtain ⟨A,hA,ha⟩:=hg.upper x
   refine ⟨_,hF.add hA,fun v => (hf _ _).trans ?_⟩
   rw [exp_add]
   exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
 · obtain ⟨A,hA,ha⟩:=hg.lower f
   refine ⟨_,hA.add hE,fun v x => (ha _ _).trans ?_⟩
   rw [exp_add,mul_assoc]
   exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
lemma jA (x:V):Light fun v => log (g v x):=by
 by_cases hx:x= 0
 · simpa only [hx,hg.map_zero,log_zero] using (zdP (P:=P))
 obtain ⟨A,hA,ha⟩:=hg.upper x
 obtain ⟨f,hf⟩:=Module.Projective.exists_dual_eq_one K hx
 obtain ⟨B,hB,hb⟩:=hg.lower f
 refine znG hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
 rw [← exp_le_exp,exp_log (hg.pos v hx),exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _),mul_comm]
 simpa [hf] using hb v x
lemma znd (x:V):qh (fun v => log (g v x)) (height g x) :=
 (hg.jA _).zgz
lemma zBg {a:K} (ha:a≠ 0) (x:V) :
   height g (a • x)= height g x:=by
 by_cases hx:x= 0
 · rw [hx,smul_zero]
 have e v:log (g v (a • x))= log (abv v a)+ log (g v x):=by
   rw [hg.smul,log_mul (by simpa) (hg.pos v hx).ne']
 unfold height
 simp_rw [e]
 exact (((zoQ _).add (hg.znd _)).eq).trans (zero_add _)
lemma zit {x:V} {a:K} (ha:a≠ 0)
   {E:P→ ℝ} (hE:Light E) (h : ∀ v,abv v a≤ exp (E v)* g v x) :
   - mean E≤ height g x:=by
 rw [neg_le_iff_add_nonneg']
 refine (zoQ a).le (hE.zgz.add (hg.znd _)) (fun v => ?_)
 exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
   rw [exp_add];exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
lemma zBl (v:P):zq v (abv v) where
 toIsSeminorm:=zbv v
 bound f:=by
   refine ⟨abv v (f 1),fun x => ?_⟩
   rw [mul_comm,← map_mul,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
lemma zDJ [Laws P]:Good (fun v:P => abv v) where
 seminorm:=zbv
 upper x:=⟨_,jA x,fun _ => le_exp_log _⟩
 lower f:=by
   refine ⟨_,jA (f 1),fun v x => ?_⟩
   refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
   rw [mul_comm,← map_mul,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
omit [AddCommGroup V] [Module K V] in
lemma zgd {g:V→ ℝ} {x:ι→ V} {c:ℝ} (hc:0≤ c)
   (h : ∀ i,g (x i)≤ c):zR g x≤ c:=Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
lemma zcD [Finite ι] (g:V→ ℝ) (x:ι→ V) (i:ι) :
   g (x i)≤ zR g x:=le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
lemma IsSeminorm.zR [Finite ι] {g:V→ ℝ} (hg:IsSeminorm v g) :
   IsSeminorm v (zR (ι:=ι) g) :=
 zmz (fun i => hg.comp (LinearMap.proj (φ:=fun _ => V) i))
   (fun _ => (Set.finite_range _).bddAbove)
lemma IsSeminorm.znx [Finite ι] [DecidableEq ι] {g:V→ ℝ}
   (hg:IsSeminorm v g) (i:ι) (x:V):Gauge.zR g (Pi.single i x)= g x:=by
 apply le_antisymm
 · refine zgd (hg.nonneg _) fun j => ?_
   by_cases h:j= i
   · rw [h,Pi.single_eq_same]
   · rw [Pi.single_eq_of_ne h,hg.map_zero];exact hg.nonneg _
 · simpa using zcD g (Pi.single i x) i
lemma IsSeminorm.zmt [Fintype ι] [DecidableEq ι] {g:V→ ℝ}
   (hg:IsSeminorm v g) {h:W→ ℝ} (hh:IsSeminorm v h)
   (f:(ι→ V) →ₗ[K] W) {c:ℝ}
   (hf : ∀ y i,h (f (Pi.single i y))≤ exp c* g y) (x) :
   h (f x)≤ exp (arch v (log (Fintype.card ι))+ c)* Gauge.zR g x:=by
 conv_lhs => rw [← Finset.univ_sum_single x,map_sum]
 rw [exp_add,mul_assoc]
 exact hh.zdS (mul_nonneg (exp_pos _).le (hg.zR.nonneg _))
   (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (zcD g x i) (exp_pos _).le)
lemma zq.zR [Finite ι] {g:V→ ℝ} (hg:zq v g) :
   zq v (zR (ι:=ι) g):=by
 refine ⟨hg.toIsSeminorm.zR,fun f => ?_⟩
 cases nonempty_fintype ι
 obtain ⟨c,hc⟩:=hg.znU (fun i => f.comp (LinearMap.single K (fun _ => V) i))
 exact ⟨_,hg.zmt (zbv _) f (c:=c) hc⟩
lemma Good.zR [Laws P] [Finite ι] {g:P→ V→ ℝ} (hg:Good g) :
   Good (fun v => zR (ι:=ι) (g v)):=by
 refine ⟨fun v => (hg.seminorm v).zR,fun x => ?_,fun f => ?_⟩
 · obtain ⟨E,hE,h⟩:=hg.ziI x
   exact ⟨E,hE,fun v => zgd (exp_pos _).le (h v)⟩
 · cases nonempty_fintype ι
   obtain ⟨E,hE,h⟩:=hg.zom (fun i => f.comp (LinearMap.single K (fun _ => V) i))
   exact ⟨_,(qN _).add hE,
     fun v => (hg.seminorm v).zmt (zbv _) f (c:=E v) (h v)⟩
lemma zga (v:P) (x:ι→ K):0≤ sup v x :=
 iSup_nonneg (fun _ => (abv v).nonneg _)
lemma sup_le {x:ι→ K} {c:ℝ} (hc:0≤ c) (h : ∀ i,abv v (x i)≤ c) :
   sup v x≤ c:=Real.iSup_le h hc
lemma le_sup [Finite ι] (v:P) (x:ι→ K) (i:ι) :
   abv v (x i)≤ sup v x:=zcD _ _ _
lemma ziN [Finite ι] (v:P):zq v (sup (ι:=ι) v) :=
 (zBl v).zR
lemma zcL [Laws P] [Finite ι]:Good (sup (P:=P) (ι:=ι)) :=
 zDJ.zR
@[simp]
lemma zIA [Finite ι] [DecidableEq ι] (v:P) (i:ι) (x:K) :
   sup v (Pi.single i x)= abv v x :=
 (zbv v).znx i x
lemma zgA [Finite ι] (v:P) (f:V →ₗ[K] (ι→ K)) (x:V) (i:ι) :
   abv v (f x i)≤ test v f x:=le_sup v (f x) i
lemma zjL {f:V →ₗ[K] (ι→ K)} {x:V} {c:ℝ}
   (hc:0≤ c) (h : ∀ i,abv v (f x i)≤ c):test v f x≤ c :=
 sup_le hc h
lemma zhX [Finite ι] (v:P) (f:V →ₗ[K] (ι→ K)) :
   IsSeminorm v (test v f) :=
 (ziN v).toIsSeminorm.comp f
lemma zAo [Finite ι] (v:P) {f:V →ₗ[K] (ι→ K)}
   (hf:Function.Injective f):zq v (test v f) :=
 (ziN v).comp hf
lemma zpN [Laws P] [Finite ι] {f:V →ₗ[K] (ι→ K)}
   (hf:Function.Injective f):Good (fun v:P => test v f) :=
 zcL.comp hf
lemma zCU [Laws P] [Finite ι] (b:Basis ι K V) :
   Good (fun v:P => fun x => sup v (b.repr x)):=by
 simpa only [LinearEquiv.coe_coe,Basis.equivFun_apply] using
   (zcL (P:=P)).comp (f:=b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
lemma zHv [Finite ι] (v:P) (b:Basis ι K V) (i) :
   sup v (b.repr (b i))= 1:=by simp [Finsupp.single_eq_pi_single]
lemma IsSeminorm.ziP [Finite ι] {g:V→ ℝ} (hg:IsSeminorm v g)
   (b:Basis ι K V) {x:V} {C:ℝ} (hC:0≤ C)
   (h : ∀ i,abv v (b.repr x i)* g (b i)≤ C) :
   g x≤ exp (arch v (log (finrank K V)))* C:=by
 cases nonempty_fintype ι
 rw [← b.sum_repr x,Module.finrank_eq_card_basis b]
 exact hg.zdS hC (fun i => by rw [hg.smul];exact h i)
lemma IsSeminorm.zEC [Finite ι] {g:V→ ℝ} (hg:IsSeminorm v g)
   (b:Basis ι K V) {c:ℝ} (h : ∀ i,g (b i)≤ exp c) (x:V) :
   g x≤ exp (arch v (log (finrank K V))+ c)* sup v (b.repr x):=by
 rw [exp_add,mul_assoc,mul_comm (exp c)]
 exact hg.ziP b (mul_nonneg (zga ..) (exp_pos _).le)
   (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (zga ..))
lemma zzb [Laws P] [Finite ι] {g:P→ V→ ℝ}
   (hg : ∀ v,IsSeminorm v (g v)) (b:Basis ι K V)
   {E F:P→ ℝ} (hE:Light E) (hF:Light F)
   (he : ∀ v i,g v (b i)≤ exp (E v))
   (hf : ∀ v x i,abv v (b.repr x i)≤ exp (F v)* g v x):Good g :=
 (zCU b).zCo hg hF ((qN _).add hE)
   (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
   (fun v x => (hg v).zEC b (he v) x)
lemma zq.zdK [Finite ι] {g:V→ ℝ} (hg:zq v g) (b:Basis ι K V) :
   ∃ c:ℝ,∀ x i,abv v (b.repr x i)≤ exp c* g x :=
 hg.znU b.coord
lemma Good.zdK [Laws P] [Finite ι] {g:P→ V→ ℝ} (hg:Good g) (b:Basis ι K V) :
   ∃ E,Light E∧ ∀ v x i,abv v (b.repr x i)≤ exp (E v)* g v x :=
 hg.zom b.coord
end Ztv.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ:Type*} {v:P}
def jO {L:Type*} [AddCommMonoid L] [Module K L]
   (f:ι→ V →ₗ[K] L) (x:κ→ V):Matrix ι κ L :=
 Matrix.of fun i j => f i (x j)
@[simp]
lemma zwh {L:Type*} [AddCommMonoid L] [Module K L]
   (f:ι→ V →ₗ[K] L) (x:κ→ V) (i j) :
   jO f x i j= f i (x j):=rfl
lemma zwi (b:Basis ι K V) (x:κ→ V) :
   jO b.coord x= b.toMatrix x:=rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
lemma zkD (b:Basis ι K V) :
   jO b.coord b= 1:=by simp [zwi]
section
variable {L:Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
lemma zxV (b:Basis ι K V) (f:ι→ V →ₗ[K] L) (x:κ→ V) :
   jO f b* (b.toMatrix x).map (algebraMap K L)= jO f x:=by
 ext i j
 simp only [Matrix.mul_apply,zwh,Matrix.map_apply,Basis.toMatrix_apply]
 simp_rw [mul_comm (f i _),← Algebra.smul_def,← map_smul,← map_sum,Basis.sum_repr]
lemma zuF (b:Basis ι K V) (f:ι→ V →ₗ[K] L) (x:ι→ V) :
   (jO f b).det* algebraMap K L (b.det x)= (jO f x).det:=by
 rw [← zxV b f x,Matrix.det_mul,Basis.det_apply,RingHom.map_det]
 rfl
private lemma zwD (n:ℕ):log n.factorial≤ n* log n:=by
 rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos),exp_nat_mul]
 exact le_trans (by exact_mod_cast n.factorial_le_pow:(n.factorial:ℝ)≤ (n:ℝ) ^ n)
   (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α:AbsoluteValue L ℝ}
lemma zxL (hα:IsSeminorm v α) (x:K):α (algebraMap K L x)= abv v x:=by
 simpa [Algebra.smul_def] using hα.smul x 1
lemma zBI (hα:IsSeminorm v α) (M:Matrix ι ι L) (r c:ι→ ℝ)
   (h : ∀ i j,α (M i j)≤ exp (r i+ c j)) :
   α M.det≤ exp ((∑ i,r i)+ (∑ j,c j) +
     Fintype.card ι* arch v (log (Fintype.card ι))):=by
 rw [Matrix.det_apply]
 refine (hα.zdS (C:=exp ((∑ i,r i)+ (∑ j,c j)))
   (exp_pos _).le (fun σ => ?_)).trans ?_
 · rw [α.map_units_int_smul,map_prod]
   refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
   rw [← exp_sum,Finset.sum_add_distrib,Equiv.sum_comp σ]
 · rw [← exp_add,exp_le_exp,Fintype.card_perm,add_comm,← zxN]
   exact add_le_add le_rfl (zgc _ (zwD _))
end
lemma zcE {g:V→ ℝ} {b:Basis ι K V} {c:ℝ}
   (h : ∀ a,c≤ zy v g b a):c≤ zu v g b :=
 have:Nonempty (Basis ι K V):=⟨b⟩
 le_ciInf h
lemma jx (v:P) (g:V→ ℝ) (b:Basis ι K V) {ε:ℝ} (hε:0 < ε) :
   ∃ a,zy v g b a≤ zu v g b+ ε:=by
 by_contra! h
 exact (zcE fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
lemma det_pos (v:P) (b a:Basis ι K V):0 < abv v (b.det a) :=
 (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L:Type*} [Field L] [Algebra K L] {α:AbsoluteValue L ℝ} {g:V→ ℝ}
lemma zvg (hα:IsSeminorm v α)
   (f:ι→ V →ₗ[K] L) (w:ι→ ℝ)
   (hf : ∀ x i,α (f i x)≤ exp (-w i)* g x)
   (b:Basis ι K V) (hd:(jO f b).det≠ 0) (a:Basis ι K V) :
   log (α (jO f b).det)+ (∑ i,w i) -
     finrank K V* arch v (log (finrank K V))≤ zy v g b a:=by
 have h (i j):α (jO f a i j)≤ exp (-w i+ log (g (a j))):=by
   rw [exp_add]
   exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
 have H:=zBI hα (jO f a) (fun i => -w i) (fun j => log (g (a j))) h
 have hp:=α.pos hd
 have hp':=det_pos v b a
 rw [Finset.sum_neg_distrib,← Module.finrank_eq_card_basis b,
   ← zuF b f a,map_mul,zxL hα,
   ← log_le_iff_le_exp (mul_pos hp hp'),log_mul hp.ne' hp'.ne'] at H
 unfold zy
 linear_combination H
end
section
variable {g:V→ ℝ}
lemma zkT (b:Basis ι K V) (w:ι→ ℝ)
   (h : ∀ x i,abv v (b.repr x i)≤ exp (-w i)* g x) (a) :
   (∑ i,w i) - finrank K V* arch v (log (finrank K V))≤ zy v g b a:=by
 simpa [zkD] using zvg
   (g:=g) (zbv v) b.coord w h b (by simp [zkD]) a
lemma zlP (b:Basis ι K V) (w:ι→ ℝ)
   (h : ∀ x i,abv v (b.repr x i)≤ exp (-w i)* g x) :
   (∑ i,w i) - finrank K V* arch v (log (finrank K V))≤ zu v g b :=
 zcE (zkT b w h)
lemma zgZ (b:Basis ι K V) (c:ℝ)
   (h : ∀ x i,abv v (b.repr x i)≤ exp c* g x) :
   - (finrank K V* (c+ arch v (log (finrank K V))))≤ zu v g b:=by
 have H:=zlP (v:=v) (g:=g) b (fun _ => -c) (by simpa)
 rw [Finset.sum_const,Finset.card_univ,← Module.finrank_eq_card_basis b,nsmul_eq_mul] at H
 linear_combination H
@[simp]
lemma znc (v:P) (g:V→ ℝ) (b:Basis ι K V) :
   zy v g b b = ∑ i,log (g (b i)):=by simp [zy,Basis.det_self]
namespace zq
variable (hg:zq v g)
include hg
lemma bddBelow (b:Basis ι K V):BddBelow (Set.range (zy v g b)):=by
 obtain ⟨c,hc⟩:=hg.zdK b
 have h:=zkT (v:=v) (g:=g) b (fun _ => -c) (by simpa)
 exact ⟨_,Set.forall_mem_range.mpr h⟩
lemma zav (b a:Basis ι K V) :
   zu v g b≤ zy v g b a :=
 ciInf_le (hg.bddBelow b) a
lemma znH (b:Basis ι K V):zu v g b≤ ∑ i,log (g (b i)):=by
 rw [← znc v]
 exact hg.zav ..
lemma zlA (b:Basis ι K V) (w:ι→ ℝ)
   (h : ∀ i,g (b i)≤ exp (w i)):zu v g b≤ ∑ i,w i :=
 (hg.znH b).trans <| Finset.sum_le_sum
   fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
lemma zyl (b:Basis ι K V) (h : ∀ i,g (b i)≤ 1):zu v g b≤ 0:=by
 simpa using hg.zlA b (fun _ => 0) (by simpa)
end zq
end
section
variable (v:P) (g:V→ ℝ) (h:W→ ℝ)
lemma zfd (b b' a:Basis ι K V) :
   zy v g b' a= zy v g b a+ log (abv v (b.det b')):=by
 unfold zy
 rw [← Basis.det_mul_det b b' a,map_mul,
   log_mul (det_pos ..).ne' (det_pos ..).ne']
 ring
variable [Fintype κ] [DecidableEq κ]
lemma zvA (e:ι ≃ κ) (b a:Basis ι K V) :
   zy v g (b.reindex e) (a.reindex e)= zy v g b a:=by
 unfold zy
 rw [Basis.det_reindex,show a.reindex e ∘ e = ⇑a from funext (by simp)]
 rw [← Equiv.sum_comp e]
 simp
lemma zym (e:ι ≃ κ) (b:Basis ι K V) :
   zu v g (b.reindex e)= zu v g b:=by
 have hs:Function.Surjective (fun a:Basis ι K V => a.reindex e) :=
   fun a => ⟨a.reindex e.symm,by ext;simp⟩
 unfold zu
 rw [← hs.iInf_comp]
 exact iInf_congr (zvA v g e b)
end
lemma zq.zfu {g:V→ ℝ} (hg:zq v g) (b b':Basis ι K V) :
   zu v g b'= zu v g b+ log (abv v (b.det b')):=by
 apply le_antisymm
 · rw [← sub_le_iff_le_add]
   exact zcE (fun a => sub_le_iff_le_add.mpr
     ((hg.zav b' a).trans_eq (zfd v g b b' a)))
 exact zcE (fun a => (add_le_add_left (hg.zav b a) _).trans_eq
   (zfd v g b b' a).symm)
section
variable {g h:V→ ℝ}
lemma zeJ {x y c:ℝ} (hx:0 < x) (h:x≤ exp c* y) :
   log x≤ log y+ c:=by
 rw [log_le_iff_le_exp hx,add_comm,exp_add]
 exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace zq
variable (hg:zq v g)
include hg
lemma zzn (c:ℝ) (hle : ∀ x,g x≤ exp c* h x) (b:Basis ι K V) :
   zu v g b≤ zu v h b+ finrank K V* c:=by
 rw [← sub_le_iff_le_add]
 refine zcE fun a => sub_le_iff_le_add.mpr ((hg.zav b a).trans ?_)
 have hf:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
   zeJ (hg.pos (a.ne_zero i)) (hle _))
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
 unfold zy
 rw [Module.finrank_eq_card_basis a]
 linear_combination hf
end zq
end
namespace Good
variable [Laws P] {g h:P→ V→ ℝ} (hg:Good g)
include hg
lemma zok (b:Basis ι K V):Light fun v => zu v (g v) b:=by
 obtain ⟨E,hE,he⟩:=hg.zdK b
 refine znG ((hE.add (qN _)).const_mul _).neg
   (zgh (s:=Finset.univ) (fun i _ => hg.jA (b i)))
   (fun v => zgZ b (E v) (he v)) ?_
 exact fun v => (hg.je v).znH b
lemma zqJ (b:Basis ι K V):zh g= mean (fun v => zu v (g v) b):=by
 have:FiniteDimensional K V:=b.equivFun.symm.finiteDimensional
 rw [zh,dif_pos this]
 let a:=Module.finBasis K V
 let b':=b.reindex (b.indexEquiv a)
 have e v:zu v (g v) b= zu v (g v) a+ log (abv v (a.det b')) :=
   (zym ..).symm.trans ((hg.je v).zfu a b')
 simp_rw [e]
 rw [jS (hg.zok a) (Laws.jA _),product_formula,add_zero]
lemma qK (b:Basis ι K V) :
   qh (fun v => zu v (g v) b) (zh g) :=
 ⟨hg.zok b,(hg.zqJ b).symm⟩
variable [FiniteDimensional K V]
lemma zdI (hh:Good h) {E:P→ ℝ} (hE:Light E)
   (hle : ∀ v x,g v x≤ exp (E v)* h v x):zh g≤ zh h+ finrank K V* mean E :=
 (hg.qK (Module.finBasis K V)).le
   ((hh.qK (Module.finBasis K V)).add (hE.zgz.const_mul _))
   (fun v => (hg.je v).zzn _ (hle v) _)
end Good
lemma zun [Subsingleton V] (v:P) (g:V→ ℝ) (b:Basis ι K V) :
   zu v g b= 0:=by
 have:IsEmpty ι:=⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
 have:Nonempty (Basis ι K V):=⟨b⟩
 simp [zu,zy]
lemma zvr [Laws P] [Subsingleton V] (g:P→ V→ ℝ):zh g= 0:=by
 simp [zh,zun,zjm]
lemma zq.zBp [Unique ι] {g:V→ ℝ} (hg:zq v g) (b:Basis ι K V) :
   zu v g b= log (g (b default)):=by
 have:Nonempty (Basis ι K V):=⟨b⟩
 refine (iInf_congr (fun a => ?_)).trans ciInf_const
 have he:=b.sum_repr (a default)
 have he':(b.det a) • b default= a default:=by
   rw [Basis.det_apply,Matrix.det_unique,Basis.toMatrix_apply]
   rwa [Fintype.sum_unique] at he
 unfold zy
 rw [Fintype.sum_unique,← he',hg.smul,log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
 ring
lemma Good.zCH [Laws P] {g:P→ V→ ℝ} (hg:Good g) (hr:finrank K V= 1)
   {x:V} (hx:x≠ 0):zh g= height g x:=by
 have:FiniteDimensional K V := .of_finrank_pos (by rw [hr];decide)
 let b:=Module.finBasisOfFinrankEq K V hr
 have h:=b.sum_repr x
 rw [Fintype.sum_unique] at h
 have hne:b.repr x default≠ 0:=by
   intro hn
   rw [hn,zero_smul] at h
   exact hx h.symm
 conv_rhs => rw [← h]
 rw [hg.zBg hne,hg.zqJ b]
 simp_rw [fun v => (hg.je v).zBp b]
 rfl
lemma zuV (v:P) :
   zu v (sup v) (Pi.basisFun K ι)≤ 0 :=
 (ziN v).zyl _ (fun _ => by simp)
lemma zzk (v:P) :
   - (Fintype.card ι* arch v (log (Fintype.card ι))) ≤
     zu v (sup v) (Pi.basisFun K ι):=by
 have h (x:ι→ K) (i) :
     abv v ((Pi.basisFun K ι).repr x i)≤ exp 0* sup v x:=by
   rw [Pi.basisFun_repr,exp_zero,one_mul]
   exact le_sup ..
 simpa only [Module.finrank_pi,zero_add] using zgZ _ 0 h
omit [Fintype ι] [DecidableEq ι] in
lemma zwf [Finite ι] [Laws P] :
   zh (sup (P:=P) (ι:=ι))≤ 0:=by
 cases nonempty_fintype ι
 exact (zcL.qK _).le zog zuV
omit [DecidableEq ι] in
lemma zBn [Laws P] :
   - (Fintype.card ι* log (Fintype.card ι))≤ zh (sup (P:=P) (ι:=ι)) :=
 ((zfD _).const_mul _).neg.le (zcL.qK _) zzk
open Function (update)
lemma zpk (a:Basis ι K V) (i) (x) :
   a.det (update (⇑a) i x)= a.repr x i:=by
 rw [Basis.det_apply,Basis.toMatrix_update,← Matrix.cramer_apply]
 simp [Matrix.cramer_one]
lemma zdl (b:Basis ι K V) {x:ι→ V} (h:b.det x≠ 0) :
   ∃ a:Basis ι K V,⇑a= x :=
 let h':=b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
 ⟨_,Basis.coe_mk h'.1 h'.2.ge⟩
lemma zyc (v:P) (g:V→ ℝ) (b a:Basis ι K V) (e:ι ≃ ι) :
   zy v g b (a.reindex e)= zy v g b a:=by
 unfold zy
 rw [Basis.coe_reindex,AlternatingMap.map_perm _ _ e.symm,
   AbsoluteValue.map_units_int_smul]
 exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
lemma zoe (v:P) (g:V→ ℝ) (b a:Basis ι K V)
   {i} {x} (h:a.repr x i≠ 0) :
   ∃ a':Basis ι K V,⇑a'= update (⇑a) i x ∧
     zy v g b a'= zy v g b a +
       (log (g x) - (log (abv v (a.repr x i))+ log (g (a i)))):=by
 obtain ⟨a',he⟩:=zdl (x:=update (⇑a) i x) a (by rwa [zpk])
 refine ⟨a',he,?_⟩
 rw [zfd v g a b a',zfd v g a b a,
   znc,zy,he,zpk]
 have e :
     (∑ j,log (g (update (⇑a) i x j))) - (∑ j,log (g (a j))) =
       log (g x) - log (g (a i)):=by
   rw [← Finset.sum_sub_distrib,Fintype.sum_eq_single i,Function.update_self]
   intro j hj
   rw [Function.update_of_ne hj,sub_self]
 linear_combination e
def zgr (v:P) (g:V→ ℝ) (a:Basis ι K V) (ε:ℝ):Prop :=
 ∀ x i,abv v (a.repr x i)* g (a i)≤ exp ε* g x
namespace zq
variable {g:V→ ℝ} (hg:zq v g)
include hg
lemma zqk {b a:Basis ι K V} {ε:ℝ}
   (h:zy v g b a≤ zu v g b+ ε) :
   zgr v g a ε:=by
 intro x i
 by_cases hx:x= 0
 · simp [hx,hg.map_zero]
 by_cases hd:a.repr x i= 0
 · rw [hd,map_zero,zero_mul]
   exact mul_nonneg (exp_pos _).le (hg.nonneg _)
 obtain ⟨a', -,e⟩:=zoe v g b a hd
 have h':=hg.zav b a'
 suffices log (abv v (a.repr x i))+ log (g (a i))≤ ε+ log (g x) by
   rwa [← exp_le_exp,exp_add,exp_add,exp_log ((abv v).pos hd),
     exp_log (hg.pos (a.ne_zero _)),exp_log (hg.pos hx)] at this
 rw [e] at h'
 linear_combination h+ h'
lemma zxo [FiniteDimensional K V] {ε:ℝ} (hε:0 < ε) :
   ∃ a:Basis (Fin (finrank K V)) K V,zgr v g a ε:=by
 obtain ⟨a,ha⟩:=jx v g (Module.finBasis K V) hε
 exact ⟨a,hg.zqk ha⟩
lemma zxs (b a:Basis ι K V) {x:V} (hx:x≠ 0) :
   ∃ i,a.repr x i≠ 0∧ ∃ a':Basis ι K V,
     ⇑a'= update (⇑a) i x ∧
     zy v g b a'≤ zy v g b a+ arch v (log (finrank K V)):=by
 have:Nonempty ι:=by
   by_contra! h
   exact hx (by simpa using (a.sum_repr x).symm)
 obtain ⟨i,hi⟩:=Finite.exists_max (fun i => abv v (a.repr x i)* g (a i))
 have h:=hg.ziP a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
 have hd:a.repr x i≠ 0:=by
   intro he
   rw [he,map_zero,zero_mul,mul_zero] at h
   exact (hg.pos hx).not_ge h
 obtain ⟨a',he,e⟩:=zoe v g b a hd
 refine ⟨i,hd,a',he,?_⟩
 have hl:=zeJ (hg.pos hx) h
 rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
 rw [e]
 linear_combination hl
end zq
omit [Fintype ι] [DecidableEq ι] in
lemma zgr.zqR {g:V→ ℝ} {a:Basis ι K V} {ε:ℝ}
   (h:zgr v g a ε) (hg:zq v g) (x i) :
   abv v (a.repr x i)≤ exp (ε - log (g (a i)))* g x:=by
 rw [exp_sub,exp_log (hg.pos (a.ne_zero _)),div_mul_eq_mul_div,
   le_div_iff₀ (hg.pos (a.ne_zero _))]
 exact h x i
end Ztv.Arith.Gauge
end
end
end
section
open scoped TensorProduct in
private lemma zdC {R M N:Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
   [Module R M] [Module R N] {motive:M ⊗[R] N→ Prop} (z:M ⊗[R] N)
   (tmul : ∀ x y,motive (x ⊗ₜ[R] y))
   (add : ∀ x y,motive x→ motive y→ motive (x+ y)):motive z :=
 TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace Ztv.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v:P}
open Function (Surjective)
section
variable {p:V →ₗ[K] W} {g:V→ ℝ}
lemma zdJ (hp:Surjective p) {y:W} {c:ℝ}
   (h : ∀ x,p x= y→ c≤ g x):c≤ quotient g p y :=
 le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x,hx,rfl⟩;exact h x hx)
lemma zba (hp:Surjective p) {y:W} {c t:ℝ} (hc:0≤ c)
   (h : ∀ x,p x= y→ t≤ c* g x):t≤ c* quotient g p y:=by
 rcases hc.eq_or_lt with rfl | hc
 · obtain ⟨x,hx⟩:=hp y
   simpa using h x hx
 rw [← div_le_iff₀' hc]
 exact zdJ hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
lemma zii (hp:Surjective p) {y:W} {c:ℝ}
   (h:quotient g p y < c) : ∃ x,p x= y∧ g x < c:=by
 by_contra! hn
 exact h.not_ge (zdJ hp hn)
namespace IsSeminorm
variable (hg:IsSeminorm v g)
include hg
lemma zaF (p:V →ₗ[K] W) (x):quotient g p (p x)≤ g x :=
 csInf_le ⟨0,by rintro _ ⟨z, -,rfl⟩;exact hg.nonneg _⟩ ⟨x,rfl,rfl⟩
lemma quotient (hp:Surjective p):IsSeminorm v (quotient g p):=by
 let q:=Gauge.quotient g p
 have h0 (y):0≤ q y:=zdJ hp (fun _ _ => hg.nonneg _)
 show IsSeminorm v q
 refine ⟨h0,fun y z => ?_,fun a y => ?_,fun hv y z => ?_⟩
 · rw [← sub_le_iff_le_add]
   refine zdJ hp ?_
   rintro x rfl
   rw [sub_le_iff_le_add,← sub_le_iff_le_add']
   refine zdJ hp ?_
   rintro w rfl
   rw [sub_le_iff_le_add',← map_add]
   exact (hg.zaF p _).trans (hg.add_le ..)
 · have H (a:K) (y:W):q (a • y)≤ abv v a* q y:=by
     apply zba hp ((abv v).nonneg _)
     rintro x rfl
     rw [← map_smul,← hg.smul]
     exact hg.zaF ..
   apply le_antisymm (H ..)
   by_cases ha:a= 0
   · rw [ha,_root_.map_zero,zero_mul];exact h0 _
   have h:=H a⁻¹ (a • y)
   rw [inv_smul_smul₀ ha,map_inv₀,← div_eq_inv_mul] at h
   exact (le_div_iff₀' ((abv v).pos ha)).mp h
 · by_contra h
   obtain ⟨h₁,h₂⟩:=max_lt_iff.mp (lt_of_not_ge h)
   obtain ⟨x,rfl,hx⟩:=zii hp h₁
   obtain ⟨w,rfl,hw⟩:=zii hp h₂
   exact (lt_irrefl _) (((hg.zaF p (x+ w)).trans (hg.jq hv _ _)).trans_lt
     (by rw [map_add];exact max_lt hx hw))
end IsSeminorm
lemma zq.quotient (hg:zq v g) (hp:Surjective p) :
   zq v (quotient g p):=by
 refine ⟨hg.toIsSeminorm.quotient hp,fun f => ?_⟩
 obtain ⟨c,hc⟩:=hg.zpH (f.comp p)
 refine ⟨exp c,fun y => zba hp (exp_pos _).le ?_⟩
 rintro x rfl
 exact hc x
lemma zq.exists_lift (hg:zq v g) (hp:Surjective p)
   (y) {ε:ℝ} (hε:0 < ε) :
   ∃ x,p x= y∧ g x≤ exp ε* Gauge.quotient g p y:=by
 by_cases hy:y= 0
 · exact ⟨0,by rw [map_zero,hy],by rw [hy,hg.map_zero,(hg.quotient hp).map_zero,mul_zero]⟩
 obtain ⟨x,hpx,hx⟩:=zii hp
   (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
 exact ⟨x,hpx,hx.le⟩
lemma Good.quotient {g:P→ V→ ℝ} (hg:Good g) (hp:Surjective p) :
   Good (fun v => quotient (g v) p):=by
 refine ⟨fun v => (hg.seminorm v).quotient hp,fun y => ?_,fun f => ?_⟩
 · obtain ⟨x,rfl⟩:=hp y
   obtain ⟨E,hE,h⟩:=hg.upper x
   exact ⟨E,hE,fun v => ((hg.seminorm v).zaF p _).trans (h v)⟩
 · obtain ⟨E,hE,h⟩:=hg.lower (f.comp p)
   refine ⟨E,hE,fun v y => zba hp (exp_pos _).le ?_⟩
   rintro x rfl
   exact h v x
end
namespace zq
variable {g:V→ ℝ} (hg:zq v g)
include hg
end zq
section
variable {g:V→ ℝ} {h:W→ ℝ}
private abbrev Candidates (v:P) (g:V→ ℝ) (h:W→ ℝ) :=
 {r:V ⊗[K] W→ ℝ // IsSeminorm v r∧ ∀ x y,r (x ⊗ₜ y)≤ g x* h y}
private lemma zjv:tensor v g h= fun z => ⨆ r:Candidates v g h,r.val z:=by
 funext z
 unfold tensor iSup
 congr 1
 ext a
 constructor
 · rintro ⟨r,h₁,h₂,ha⟩;exact ⟨⟨r,h₁,h₂⟩,ha⟩
 · rintro ⟨⟨r,h₁,h₂⟩,ha⟩;exact ⟨r,h₁,h₂,ha⟩
private lemma zpA (z:V ⊗[K] W) :
   BddAbove (Set.range (fun r:Candidates v g h => r.val z)):=by
 induction z using zdC with
 | tmul x y => exact ⟨g x* h y,by rintro _ ⟨r,rfl⟩;exact r.2.2 ..⟩
 | add x y hx hy =>
   obtain ⟨a,ha⟩:=hx
   obtain ⟨b,hb⟩:=hy
   refine ⟨a+ b,?_⟩
   rintro _ ⟨r,rfl⟩
   exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
lemma zeZ (v:P) (g:V→ ℝ) (h:W→ ℝ):IsSeminorm v (tensor v g h):=by
 rw [zjv]
 exact zmz (fun r => r.2.1) zpA
lemma zzE (v:P) (g:V→ ℝ) (h:W→ ℝ) (z) :
   0≤ tensor v g h z :=
 (zeZ v g h).nonneg _
namespace IsSeminorm
lemma zdu (hg:IsSeminorm v g) (hh:IsSeminorm v h) (x y) :
   tensor v g h (x ⊗ₜ y)≤ g x* h y:=by
 rw [zjv]
 exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
lemma zCZ {r:V ⊗[K] W→ ℝ} (hr:IsSeminorm v r)
   (hb : ∀ x y,r (x ⊗ₜ y)≤ g x* h y) (z) :
   r z≤ tensor v g h z:=by
 rw [zjv]
 exact le_ciSup (zpA _) ⟨r,hr,hb⟩
lemma zzl {r:V ⊗[K] W→ ℝ} (hr:IsSeminorm v r)
   {C:ℝ} (hC:0≤ C) (hb : ∀ x y,r (x ⊗ₜ y)≤ C* (g x* h y)) (z) :
   r z≤ C* tensor v g h z:=by
 rcases hC.eq_or_lt with rfl | hC
 · simp only [zero_mul] at hb ⊢
   induction z using zdC with
   | tmul x y => exact hb ..
   | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
 rw [← inv_mul_le_iff₀ hC]
 exact (hr.scale (inv_pos.mpr hC).le).zCZ
   (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
lemma zfb
   {U:Type*} [AddCommGroup U] [Module K U]
   {r:U→ ℝ} (hr:IsSeminorm v r) (f:V ⊗[K] W →ₗ[K] U)
   {C:ℝ} (hC:0≤ C) (hf : ∀ x y,r (f (x ⊗ₜ y))≤ C* (g x* h y)) (z) :
   r (f z)≤ C* tensor v g h z :=
 (hr.comp f).zzl hC hf z
variable {V' W':Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
end IsSeminorm
variable {ι κ:Type*}
lemma znr (b:Basis ι K V) (c:Basis κ K W)
   {i:ι} {j:κ} {C D:ℝ} (hC:0≤ C) (hD:0≤ D)
   (hb : ∀ x,abv v (b.repr x i)≤ C* g x)
   (hc : ∀ y,abv v (c.repr y j)≤ D* h y) (z) :
   abv v ((b.tensorProduct c).repr z (i,j))≤ (C* D)* tensor v g h z:=by
 refine (zbv v).zfb ((b.tensorProduct c).coord (i,j))
   (mul_nonneg hC hD) (fun x y => ?_) z
 rw [Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,
   mul_comm (c.repr y j),map_mul,mul_mul_mul_comm C D]
 exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
end
lemma Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
   {g:P→ V→ ℝ} {h:P→ W→ ℝ} (hg:Good g) (hh:Good h) :
   Good (fun v => tensor v (g v) (h v)):=by
 let b:=Module.finBasis K V
 let c:=Module.finBasis K W
 obtain ⟨D,hD,hd⟩:=hg.zdK b
 obtain ⟨E,hE,he⟩:=hh.zdK c
 obtain ⟨B,hB,hb⟩:=hg.ziI b
 obtain ⟨F,hF,hf⟩:=hh.ziI c
 apply zzb (fun _ => zeZ ..) (b.tensorProduct c)
   (hB.add hF) (hD.add hE)
 · rintro v ⟨i,j⟩
   rw [exp_add,Basis.tensorProduct_apply]
   exact ((hg.seminorm v).zdu (hh.seminorm v) ..).trans
     (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
 · rintro v z ⟨i,j⟩
   rw [exp_add]
   exact znr b c (exp_pos _).le (exp_pos _).le
     (fun x => hd v x i) (fun y => he v y j) z
def evalLeft (f:V →ₗ[K] K):V ⊗[K] W →ₗ[K] W :=
 (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
def evalRight (f:W →ₗ[K] K):V ⊗[K] W →ₗ[K] V :=
 (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
lemma zyQ (f:V →ₗ[K] K) (x:V) (y:W) :
   evalLeft f (x ⊗ₜ y)= f x • y:=by simp [evalLeft]
@[simp]
lemma zmY (f:W →ₗ[K] K) (x:V) (y:W) :
   evalRight f (x ⊗ₜ y)= f y • x:=by simp [evalRight]
lemma zmX (f:V →ₗ[K] K) (l:W →ₗ[K] K) (z:V ⊗[K] W) :
   l (evalLeft f z)= f (evalRight l z):=by
 induction z using zdC with
 | tmul => simp [mul_comm]
 | add x y hx hy => simp only [map_add,hx,hy]
lemma zAG {ι:Type*} [Fintype ι] (b:Basis ι K V) (z:V ⊗[K] W) :
   ∑ i,(b i ⊗ₜ evalLeft (b.coord i) z)= z:=by
 induction z using zdC with
 | tmul =>
   simp only [zyQ,Basis.coord_apply,← TensorProduct.smul_tmul,
     ← TensorProduct.sum_tmul,Basis.sum_repr]
 | add x y hx hy =>
   simp only [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib,hx,hy]
lemma zzD {ι:Type*} [Fintype ι] (b:Basis ι K W) (z:V ⊗[K] W) :
   ∑ i,(evalRight (b.coord i) z ⊗ₜ b i)= z:=by
 induction z using zdC with
 | tmul =>
   simp only [zmY,Basis.coord_apply,TensorProduct.smul_tmul,
     ← TensorProduct.tmul_sum,Basis.sum_repr]
 | add x y hx hy =>
   simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hx,hy]
variable {g:V→ ℝ} {h:W→ ℝ}
lemma IsSeminorm.zzZ (hg:IsSeminorm v g) (f:W →ₗ[K] K)
   {C:ℝ} (hC:0≤ C) (hf : ∀ y,abv v (f y)≤ C* h y) (z) :
   g (evalRight f z)≤ C* tensor v g h z:=by
 refine hg.zfb _ hC (fun x y => ?_) z
 rw [zmY,hg.smul,mul_comm (g x),← mul_assoc]
 exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
lemma zsS
   (hg:IsSeminorm v g) (hh:IsSeminorm v h)
   {V' W':Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
   {p:V →ₗ[K] V'} {q:W →ₗ[K] W'}
   (hp:Surjective p) (hq:Surjective q)
   {U:Type*} [AddCommGroup U] [Module K U]
   {r:U→ ℝ} (hr:IsSeminorm v r) (f:V' ⊗[K] W' →ₗ[K] U)
   {C:ℝ} (hC:0≤ C) (hf : ∀ x y,r (f (p x ⊗ₜ q y))≤ C* (g x* h y)) (z) :
   r (f z)≤ C* tensor v (quotient g p) (quotient h q) z:=by
 refine hr.zfb _ hC (fun x' y' => ?_) z
 rw [mul_comm (quotient g p x'),← mul_assoc]
 apply zba hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
 rintro x rfl
 rw [mul_right_comm]
 apply zba hq (mul_nonneg hC (hg.nonneg _))
 rintro y rfl
 rw [mul_assoc]
 exact hf x y
end Ztv.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U:Type*} [AddCommGroup U] [Module K U] {ι κ:Type*} {v:P}
section
variable {i:U →ₗ[K] V} {p:V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def ziq (i:U →ₗ[K] V) (p:V →ₗ[K] W) (b:Basis ι K U) (c:Basis κ K W)
   (d:Basis (ι ⊕ κ) K V):Prop :=
 ∀ (x:ι→ U) (y:κ→ V),d.det (Sum.elim (i ∘ x) y)= b.det x* c.det (p ∘ y)
lemma zkO (hi:Injective i) (hp:Surjective p) (hip:Exact i p)
   (b:Basis ι K U) (c:Basis κ K W) : ∃ d,ziq i p b c d:=by
 obtain ⟨s,hs⟩:=i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
 obtain ⟨e,rfl,rfl⟩:=hip.splitInjectiveEquiv hp ⟨s,hs⟩
 refine ⟨(b.prod c).map e.symm,fun x y => ?_⟩
 rw [Basis.det_apply,Basis.det_apply,Basis.det_apply,
   ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
 congr 1
 ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply,Basis.map_repr]
lemma zmg (C:ℝ) {x y:ℝ}
   (h : ∀ ε:ℝ,0 < ε→ x≤ y+ C* ε):x≤ y:=by
 apply le_of_forall_pos_le_add
 intro t ht
 rcases le_or_gt C 0 with hc | hc
 · linear_combination h 1 one_pos+ hc+ ht
 simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b:Basis ι K U} {c:Basis κ K W} {d:Basis (ι ⊕ κ) K V} {g:V→ ℝ}
lemma zq.zxz (hg:zq v g)
   (h:ziq i p b c d) (hp:Surjective p) :
   zu v g d≤ zu v (fun x => g (i x)) b+ zu v (Gauge.quotient g p) c:=by
 apply zmg (2+ Fintype.card κ)
 intro ε hε
 let q:=Gauge.quotient g p
 obtain ⟨a,ha⟩:=jx v (fun x => g (i x)) b hε
 obtain ⟨a',ha'⟩:=jx v q c hε
 choose y hy he using fun j => hg.exists_lift hp (a' j) hε
 have hd:=h a y
 rw [show p ∘ y = ⇑a' from funext hy] at hd
 obtain ⟨A,hA⟩:=zdl (x:=Sum.elim (i ∘ a) y) d
   (by rw [hd];exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
 refine (hg.zav d A).trans ?_
 rw [zy,hA,hd,map_mul,log_mul (det_pos ..).ne' (det_pos ..).ne',
   Fintype.sum_sum_type]
 simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
 have hpos j:y j≠ 0:=by
   have:=A.ne_zero (.inr j)
   rwa [hA,Sum.elim_inr] at this
 have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
   zeJ (hg.pos (hpos j)) (he j))
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
 unfold zy at ha ha'
 linear_combination hs+ ha+ ha'
private lemma zq.adapt (hg:zq v g) (hi:Injective i) (b:Basis ι K U)
   (d e:Basis (ι ⊕ κ) K V) (s:Finset ι) :
   ∃ A:Basis (ι ⊕ κ) K V,(∀ j∈ s,A (.inl j)∈ Set.range i) ∧
     zy v g d A≤ zy v g d e+ s.card* arch v (log (finrank K V)):=by
 induction s using Finset.induction_on with
 | empty => exact ⟨e,by simp,by simp⟩
 | insert j s hj ih =>
   obtain ⟨A,hA,hc⟩:=ih
   let f:U →ₗ[K] (s→ K):=LinearMap.pi fun k => (A.coord (.inl k)).comp i
   have:=b.equivFun.symm.finiteDimensional
   have hf:LinearMap.ker f≠ ⊥ := by
     apply LinearMap.ker_ne_bot_of_finrank_lt
     rw [Module.finrank_pi,Fintype.card_coe,Module.finrank_eq_card_basis b]
     exact Finset.card_lt_univ_of_notMem hj
   obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hf
   obtain ⟨l,hl,a,ha,hca⟩:=hg.zxs d A (x:=i x) ((map_ne_zero_iff i hi).mpr hx0)
   refine ⟨a.reindex (Equiv.swap (.inl j) l),?_,?_⟩
   · intro k hk
     rw [Basis.reindex_apply,Equiv.symm_swap,ha]
     rcases Finset.mem_insert.mp hk with rfl | hk
     · rw [Equiv.swap_apply_left,Function.update_self]
       exact Set.mem_range_self _
     · have hkl:Sum.inl k≠ l:=by
         rintro rfl
         exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k,hk⟩)
       have hkj:k≠ j:=fun he => hj (he ▸ hk)
       rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl,Function.update_of_ne hkl]
       exact hA k hk
   · rw [zyc,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
     linear_combination hc+ hca
lemma zq.zxx (hg:zq v g)
   (h:ziq i p b c d) (hi:Injective i) (hp:Surjective p) :
   zu v (fun x => g (i x)) b+ zu v (Gauge.quotient g p) c
     ≤ zu v g d+ finrank K U* arch v (log (finrank K V)):=by
 rw [← sub_le_iff_le_add,Module.finrank_eq_card_basis b]
 refine zcE fun e => sub_le_iff_le_add.mpr ?_
 obtain ⟨A,hA,he⟩:=hg.adapt hi b d e Finset.univ
 rw [Finset.card_univ] at he
 apply le_trans _ he
 choose x hx using fun j => hA j (Finset.mem_univ j)
 let y:=fun j => A (.inr j)
 have hd:=h x y
 rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx,fun _ => rfl⟩] at hd
 have hn:=(d.isUnit_det A).ne_zero
 rw [hd,mul_ne_zero_iff] at hn
 obtain ⟨a,rfl⟩:=zdl b hn.1
 obtain ⟨a',ha⟩:=zdl c hn.2
 have hq:=hg.quotient hp
 apply (add_le_add ((hg.comp hi).zav b a) (hq.zav c a')).trans
 have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
   show log (Gauge.quotient g p (a' j))≤ log (g (A (.inr j))) from
     Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha];exact hg.zaF p _))
 unfold zy
 rw [hd,← ha,map_mul,log_mul (det_pos ..).ne' (det_pos ..).ne',Fintype.sum_sum_type]
 simp only [hx]
 linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i:U →ₗ[K] V} {p:V →ₗ[K] W}
variable {g:P→ V→ ℝ} (hg:Good g)
include hg
lemma zyP (hi:Injective i) (hp:Surjective p) (hip:Exact i p) :
   zh g≤ zh (fun v x => g v (i x))+ zh (fun v => Gauge.quotient (g v) p):=by
 have:=FiniteDimensional.of_injective i hi
 have:=FiniteDimensional.of_surjective p hp
 obtain ⟨d,hd⟩:=zkO hi hp hip (Module.finBasis K U) (Module.finBasis K W)
 exact (hg.qK d).le
   (((hg.comp hi).qK _).add ((hg.quotient hp).qK _))
   (fun v => (hg.je v).zxz hd hp)
lemma znF (hi:Injective i) (hp:Surjective p) (hip:Exact i p) :
   zh (fun v x => g v (i x))+ zh (fun v => Gauge.quotient (g v) p)
     ≤ zh g+ finrank K U* log (finrank K V):=by
 have:=FiniteDimensional.of_injective i hi
 have:=FiniteDimensional.of_surjective p hp
 obtain ⟨d,hd⟩:=zkO hi hp hip (Module.finBasis K U) (Module.finBasis K W)
 exact (((hg.comp hi).qK _).add ((hg.quotient hp).qK _)).le
   ((hg.qK d).add ((zfD _).const_mul _))
   (fun v => (hg.je v).zxx hd hi hp)
lemma zrW (S:Submodule K V) :
   zh (fun v (x:S) => g v x)+ zh (fun v => Gauge.quotient (g v) S.mkQ)
     ≤ zh g+ finrank K S* log (finrank K V) :=
 hg.znF (i:=S.subtype) (p:=S.mkQ) S.subtype_injective S.mkQ_surjective
   (LinearMap.exact_subtype_mkQ S)
variable {h:P→ W→ ℝ} {r:P→ U→ ℝ} {E F:P→ ℝ}
lemma zsQ
   (hr:Good r) (hh:Good h) (hi:Injective i) (hp:Surjective p) (hip:Exact i p)
   (hE:Light E) (hF:Light F)
   (he : ∀ v x,r v x≤ exp (E v)* g v (i x))
   (hf : ∀ v y,h v (p y)≤ exp (F v)* g v y) :
   zh r+ zh h≤ zh g+ finrank K U* (mean E+ log (finrank K V))
     + finrank K W* mean F:=by
 have:=FiniteDimensional.of_injective i hi
 have:=FiniteDimensional.of_surjective p hp
 have hf' (v) (z):h v z≤ exp (F v)* Gauge.quotient (g v) p z:=by
   apply zba hp (exp_pos _).le
   rintro y rfl
   exact hf ..
 linear_combination hr.zdI (hg.comp hi) hE he +
   hh.zdI (hg.quotient hp) hF hf'+ hg.znF hi hp hip
lemma zsI
   (hr:Good r) (hh:Good h) (hi:Injective i) (hp:Surjective p) (hip:Exact i p)
   (hE:Light E) (hF:Light F)
   (he : ∀ v x,g v (i x)≤ exp (E v)* r v x)
   (hf : ∀ v z,Gauge.quotient (g v) p z≤ exp (F v)* h v z) :
   zh g≤ zh r+ zh h+ finrank K U* mean E+ finrank K W* mean F:=by
 have:=FiniteDimensional.of_injective i hi
 have:=FiniteDimensional.of_surjective p hp
 linear_combination (hg.comp hi).zdI hr hE he +
   (hg.quotient hp).zdI hh hF hf+ hg.zyP hi hp hip
end Good
variable {g:P→ V→ ℝ} {h:P→ W→ ℝ} {E F:P→ ℝ}
private lemma zCm {p:W →ₗ[K] V} (hp:Injective p)
   {S:Submodule K W} (hS:S≠ ⊥):S.map p≠ ⊥ := by
 intro he
 apply hS
 exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace qC
variable (d:qC g E)
include d
lemma comp {p:W →ₗ[K] V} (hp:Injective p):qC (fun v x => g v (p x)) E:=by
 intro S hS
 obtain ⟨f,⟨_,⟨x,hx,rfl⟩,hf⟩,hb⟩:=d _ (zCm hp hS)
 exact ⟨f.comp p,⟨x,hx,hf⟩,fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
lemma submodule (S:Submodule K V):qC (fun v (x:S) => g v x) E :=
 d.comp S.subtype_injective
lemma zit [Laws P] (hg:Good g) (hE:Light E) {x:V} (hx:x≠ 0) :
   - mean E≤ height g x:=by
 obtain ⟨f,⟨y,hy,hyf⟩,hf⟩:=d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
 have hne:f x≠ 0:=by
   obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hy
   intro h
   exact hyf (by rw [map_smul,h,smul_zero])
 exact hg.zit hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end qC
namespace qC
variable [FiniteDimensional K V]
lemma exists_line [Nontrivial V] (d:qC g E) :
   ∃ S:Submodule K V,finrank K S= 1 ∧
     qC (fun v => quotient (g v) S.mkQ) E:=by
 let P' (S:Submodule K V) := ∀ T:Submodule K V,¬ T≤ S →
   ∃ f:V →ₗ[K] K,S≤ LinearMap.ker f∧ ¬ T≤ LinearMap.ker f ∧
     ∀ v,∀ x∈ T,abv v (f x)≤ exp (E v)* g v x
 obtain ⟨S,⟨hS,hP⟩,hmin⟩:=(measure (fun S:Submodule K V => finrank K S)).wf.has_min
   {S | S≠ ⊥∧ P' S} ⟨⊤,top_ne_bot,fun _ h => (h le_top).elim⟩
 refine ⟨S,le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS),?_⟩
 · obtain ⟨f,⟨x,hx,hxf⟩,hf⟩:=d S hS
   let R:=S ⊓ LinearMap.ker f
   have hRS:R < S:=lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
   have hbot:R = ⊥ := by
     by_contra hn
     refine hmin R ⟨hn,?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
     intro T hT
     by_cases ht:T≤ S
     · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h),fun _ _ hy => hf _ _ (ht hy)⟩
     · obtain ⟨f',hf',h⟩:=hP T ht
       exact ⟨f',hRS.le.trans hf',h⟩
   have hin:Injective (f.comp S.subtype):=by
     rw [injective_iff_map_eq_zero]
     intro y hy
     have hy':y.val∈ R:=⟨y.prop,hy⟩
     rw [hbot,Submodule.mem_bot] at hy'
     exact Subtype.ext hy'
   simpa using LinearMap.finrank_le_finrank_of_injective hin
 · intro T hT
   have hn : ¬ T.comap S.mkQ≤ S:=by
     intro h
     apply hT
     rw [← le_bot_iff]
     intro y hy
     obtain ⟨x,rfl⟩:=S.mkQ_surjective y
     have hx:x∈ LinearMap.ker S.mkQ:=by rw [Submodule.ker_mkQ];exact h hy
     rw [Submodule.mem_bot];exact hx
   obtain ⟨f,hS,hf,h⟩:=hP _ hn
   refine ⟨S.liftQ f hS,?_,?_⟩
   · by_contra! he
     exact hf (fun x hx => he (S.mkQ x) hx)
   · intro v y hy
     apply zba S.mkQ_surjective (exp_pos _).le
     rintro x rfl
     exact h v x hy
open scoped QuotientGroup
private lemma bound_aux [Laws P] (d:qC g E) (hg:Good g) (hE:Light E)
   (N:ℕ) (hN:finrank K V≤ N) :
   -(finrank K V* (mean E+ log N))≤ zh g:=by
 induction n:finrank K V using Nat.strong_induction_on generalizing V with
 | h n' ih =>
   cases subsingleton_or_nontrivial V
   · simp [zvr,← n,Module.finrank_zero_of_subsingleton]
   obtain ⟨S,hS,hd⟩:=d.exists_line
   have hr:=S.finrank_quotient_add_finrank
   rw [hS] at hr
   have hq:=ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
     (by omega) rfl
   have:=Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
   obtain ⟨x,hx⟩:=exists_ne (0:S)
   have hx':=(d.submodule S).zit (hg.submodule S) hE hx
   have he:=hg.zrW S
   rw [(hg.submodule S).zCH hS hx,hS,Nat.cast_one,one_mul] at he
   have hl:=Real.log_le_log (by exact_mod_cast Module.finrank_pos (R:=K) (M:=V))
     (Nat.cast_le (α:=ℝ) |>.mpr hN)
   rw [← n,← hr,Nat.cast_add,Nat.cast_one]
   linear_combination hq+ hx'+ he+ hl
lemma zEB [Laws P] (d:qC g E) (hg:Good g) (hE:Light E) :
   -(finrank K V* (mean E+ log (finrank K V)))≤ zh g :=
 d.bound_aux hg hE _ le_rfl
end qC
lemma ztJ {x y:ℝ} (hy:0≤ y)
   (h : ∀ ε,0 < ε→ x≤ exp ε* y):x≤ y:=by
 by_contra! hx
 rcases hy.eq_or_lt with e | hy
 · have h':=h 1 one_pos
   rw [← e,mul_zero] at h'
   exact hx.not_ge (h'.trans e.le)
 have hl:=le_of_forall_pos_le_add (fun ε he =>
   zeJ (hy.trans hx) (h ε he))
 exact hl.not_gt (Real.log_lt_log hy hx)
lemma zsd [FiniteDimensional K W]
   {g:V→ ℝ} {h:W→ ℝ} (hg:IsSeminorm v g) (hh:zq v h)
   (f:V →ₗ[K] K) {C:ℝ} (hC:0≤ C)
   (z:V ⊗[K] W) (hf : ∀ l:W →ₗ[K] K,
     abv v (f (evalRight l z))≤ C* g (evalRight l z)) :
   h (evalLeft f z) ≤
     exp (arch v (log (finrank K W)))* (C* tensor v g h z):=by
 have h0:=mul_nonneg hC (zzE v g h z)
 apply ztJ (mul_nonneg (exp_pos _).le h0)
 intro ε hε
 obtain ⟨a,ha⟩:=hh.zxo hε
 rw [mul_left_comm]
 refine hh.ziP a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
 rw [← Basis.coord_apply,zmX]
 have hi:=hh.pos (a.ne_zero i)
 rw [← le_div_iff₀ hi,mul_left_comm,mul_div_assoc]
 apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
 have hb:=hg.zzZ (a.coord i) (exp_pos _).le (fun y => ha.zqR hh y i) z
 rwa [exp_sub,exp_log hi,div_mul_eq_mul_div] at hb
lemma qC.tensor [FiniteDimensional K W] (d:qC g E) (d':qC h F)
   (hg:Good g) (hh:Good h) :
   qC (fun v => tensor v (g v) (h v))
     (fun v => E v+ F v+ arch v (log (finrank K W))):=by
 intro S hS
 let T := ⨆ l:W →ₗ[K] K,S.map (evalRight l)
 have hT' (l:W →ₗ[K] K) (z) (hz:z∈ S):evalRight l z∈ T :=
   (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
 have hT:T≠ ⊥ := by
   obtain ⟨z,hz,hz0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hS
   intro he
   have h0 (l:W →ₗ[K] K):evalRight l z= 0:=by simpa [he] using hT' l z hz
   exact hz0 (by simpa [h0] using (zzD (Module.finBasis K W) z).symm)
 obtain ⟨f,⟨x,hx,hx0⟩,hf⟩:=d _ hT
 have hn:S.map (evalLeft f)≠ ⊥ := by
   intro he
   have ht:T≤ LinearMap.ker f:=by
     refine iSup_le fun l => ?_
     rintro _ ⟨z,hz,rfl⟩
     have h0:evalLeft f z= 0:=by
       have:evalLeft f z∈ S.map (evalLeft f):=⟨z,hz,rfl⟩
       simpa [he] using this
     rw [LinearMap.mem_ker,← zmX,h0,map_zero]
   exact hx0 (ht hx)
 obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩:=d' _ hn
 refine ⟨l.comp (evalLeft f),⟨z,hz,hzl⟩,fun v y hy => ?_⟩
 apply (hl v _ ⟨y,hy,rfl⟩).trans
 have hy':=zsd (hg.seminorm v) (hh.je v) f (exp_pos _).le
   y (fun l => hf v _ (hT' l y hy))
 refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
 rw [exp_add,exp_add]
 ring
variable [Fintype ι] [DecidableEq ι]
def qE (v:P) (g:V→ ℝ) (b:Basis ι K V) (t:ℝ):Prop :=
 ∀ ε:ℝ,0 < ε → ∃ a:Basis ι K V,∃ w:ι→ ℝ,
   (∀ i,g (a i)≤ exp (ε+ w i)) ∧
   (∀ x i,abv v (a.repr x i)≤ exp (ε - w i)* g x) ∧
   (∑ i,w i) - log (abv v (b.det a))= t
lemma zq.zcW {g:V→ ℝ} (hg:zq v g) (b:Basis ι K V) :
   qE v g b (zu v g b):=by
 intro ε hε
 cases isEmpty_or_nonempty ι
 · have:Nonempty (Basis ι K V):=⟨b⟩
   exact ⟨b,0,isEmptyElim,fun _ => isEmptyElim,by simp [zu,zy]⟩
 obtain ⟨a,ha⟩:=jx v g b hε
 let c:=(zy v g b a - zu v g b) / Fintype.card ι
 have hn:(1:ℝ)≤ Fintype.card ι:=by exact_mod_cast (Fintype.card_pos (α:=ι))
 have hn':=zero_lt_one.trans_le hn
 have hc0:=sub_nonneg.mpr (hg.zav b a)
 have hc:0≤ c:=div_nonneg hc0 hn'.le
 have hc':c≤ ε:=(div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
 refine ⟨a,fun i => log (g (a i)) - c,fun i => ?_,fun x i => ?_,?_⟩
 · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
 · exact ((hg.zqk ha).zqR hg x i).trans (mul_le_mul_of_nonneg_right
     (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
 · rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   unfold c
   rw [mul_div_cancel₀ _ hn'.ne',zy]
   ring
lemma zq.zwC {g:V→ ℝ} (hg:zq v g)
   {b:Basis ι K V} {t} (h:qE v g b t) :
   zu v g b≤ t ∧
   t≤ zu v g b+ finrank K V* arch v (log (finrank K V)):=by
 constructor <;> apply zmg (Fintype.card ι) <;> intro ε hε
 · obtain ⟨a,w,hg',-,he⟩:=h ε hε
   have h':=hg.zlA a _ hg'
   rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     hg.zfu b a] at h'
   linear_combination h'+ he
 · obtain ⟨a,w,-,hr,he⟩:=h ε hε
   have h':=zlP (g:=g) (v:=v) a (fun i => w i - ε) (by simpa)
   rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     hg.zfu b a] at h'
   linear_combination h' - he
lemma Good.zmW [Laws P] (hg:Good g) {b:Basis ι K V}
   {T:P→ ℝ} {t} (hm:qh T t)
   (h : ∀ v,qE v (g v) b (T v)) :
   zh g≤ t∧ t≤ zh g+ finrank K V* log (finrank K V):=by
 have h' v:=(hg.je v).zwC (h v)
 have hc:=hg.qK b
 exact ⟨hc.le hm (fun v => (h' v).1),
   hm.le (hc.add ((zfD _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
lemma zvs (b a:Basis ι K V) (c d:Basis κ K W) :
   (b.tensorProduct c).det (a.tensorProduct d) =
     b.det a ^ Fintype.card κ* c.det d ^ Fintype.card ι:=by
 rw [Basis.det_apply,Basis.det_apply,Basis.det_apply,← Matrix.det_kronecker]
 congr 1
 ext ⟨i,j⟩ ⟨k,l⟩
 rw [Basis.toMatrix_apply,Basis.tensorProduct_apply,
   Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm]
 rfl
lemma qE.tensor {g:V→ ℝ} {h:W→ ℝ}
   {b:Basis ι K V} {c:Basis κ K W}
   {s t} (hs:qE v g b s) (ht:qE v h c t)
   (hg:IsSeminorm v g) (hh:IsSeminorm v h) :
   qE v (tensor v g h) (b.tensorProduct c) (finrank K W* s+ finrank K V* t):=by
 intro ε hε
 obtain ⟨a,u,ha,hr,rfl⟩:=hs _ (half_pos hε)
 obtain ⟨d,w,hd,hd',rfl⟩:=ht _ (half_pos hε)
 refine ⟨a.tensorProduct d,fun i => u i.1+ w i.2,?_,?_,?_⟩
 · rintro ⟨i,j⟩
   rw [Basis.tensorProduct_apply,
     show ε+ (u i+ w j)= (ε/2+ u i)+ (ε/2+ w j) by ring,exp_add]
   exact (hg.zdu hh ..).trans
     (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
 · rintro z ⟨i,j⟩
   rw [show ε - (u i+ w j)= (ε/2 - u i)+ (ε/2 - w j) by ring,exp_add]
   exact znr a d (exp_pos _).le (exp_pos _).le
     (fun x => hr x i) (fun y => hd' y j) z
 · rw [zvs,map_mul,map_pow,map_pow,
     log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
     log_pow,log_pow,Module.finrank_eq_card_basis b,Module.finrank_eq_card_basis c,
     Fintype.sum_prod_type]
   simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     ← Finset.mul_sum]
   ring
lemma Good.zoH [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
   (hg:Good g) (hh:Good h) :
   zh (fun v => Gauge.tensor v (g v) (h v))≤ finrank K W* zh g+ finrank K V* zh h ∧
   finrank K W* zh g+ finrank K V* zh h ≤
     zh (fun v => Gauge.tensor v (g v) (h v))
     + finrank K (V ⊗[K] W)* log (finrank K (V ⊗[K] W)):=by
 let b:=Module.finBasis K V
 let c:=Module.finBasis K W
 exact (hg.tensor hh).zmW
   (((hg.qK b).const_mul _).add ((hh.qK c).const_mul _))
   (fun v => ((hg.je v).zcW b).tensor ((hh.je v).zcW c)
     (hg.seminorm v) (hh.seminorm v))
lemma zzS (b a:Basis ι K V) :
   (Pi.basis (fun _:κ => b)).det (Pi.basis (fun _:κ => a)) =
     b.det a ^ Fintype.card κ:=by
 let e:=(Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
 have he:(Pi.basis (fun _:κ => b)).toMatrix (Pi.basis (fun _:κ => a)) =
     (Matrix.blockDiagonal (fun _:κ => b.toMatrix a)).submatrix e e:=by
   ext ⟨i,k⟩ ⟨j,l⟩
   rw [Basis.toMatrix_apply,Pi.basis_repr,Pi.basis_apply,Matrix.submatrix_apply]
   change (b.repr ((Pi.single j (a l):κ→ V) i)) k= Matrix.blockDiagonal _ (k,i) (l,j)
   by_cases h:i= j
   · rw [h,Pi.single_eq_same,Matrix.blockDiagonal_apply_eq,Basis.toMatrix_apply]
   · rw [Pi.single_eq_of_ne h,map_zero,Matrix.blockDiagonal_apply_ne _ _ _ h]
     rfl
 rw [Basis.det_apply,he,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal,
   Finset.prod_const,Finset.card_univ,Basis.det_apply]
lemma qE.zR {g:V→ ℝ} {b:Basis ι K V} {t}
   (ht:qE v g b t) (hg:IsSeminorm v g) :
   qE v (zR g) (Pi.basis (fun _:κ => b)) (Fintype.card κ* t):=by
 intro ε hε
 obtain ⟨a,w,ha,hr,rfl⟩:=ht ε hε
 refine ⟨Pi.basis (fun _:κ => a),fun i => w i.2,fun i => ?_,fun x i => ?_,?_⟩
 · rw [Pi.basis_apply,hg.znx]
   exact ha _
 · rw [Pi.basis_repr]
   exact (hr ..).trans (mul_le_mul_of_nonneg_left (zcD ..) (exp_pos _).le)
 · rw [zzS,map_pow,log_pow,Fintype.sum_sigma]
   simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_sub]
omit [DecidableEq κ] in
lemma Good.zAT [Laws P] [FiniteDimensional K V] (hg:Good g) :
   zh (fun v => Gauge.zR (ι:=κ) (g v))≤ Fintype.card κ* zh g ∧
   Fintype.card κ* zh g≤ zh (fun v => Gauge.zR (ι:=κ) (g v)) +
     finrank K (κ→ V)* log (finrank K (κ→ V)):=by
 let b:=Module.finBasis K V
 exact hg.zR.zmW ((hg.qK b).const_mul _)
   (fun v => ((hg.je v).zcW b).zR (hg.seminorm v))
end Ztv.Arith.Gauge
end
end
end
section
open scoped TensorProduct in
private lemma zzG {R M N:Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
   [Module R M] [Module R N] {motive:M ⊗[R] N→ Prop} (z:M ⊗[R] N)
   (tmul : ∀ x y,motive (x ⊗ₜ[R] y))
   (add : ∀ x y,motive x→ motive y→ motive (x+ y)):motive z :=
 TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace Ztv.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J:Type*}
def Pivot (f:V →ₗ[K] (J→ K)) (b:Basis I K V):Prop :=
 ∀ i,∃ j,∀ x,f x j= b.repr x i
variable [Fintype I] [DecidableEq I]
private lemma zmR (b:Basis I K V) (f:V →ₗ[K] (J→ K))
   (i:I) (j:J) (h:f (b i) j≠ 0) :
   ∃ a:Basis I K V,
     (∀ x,f x j= a.repr x i) ∧
     (∀ k,k≠ i → ∀ x,b.repr x k= a.repr x k) ∧
     b.det a= (f (b i) j)⁻¹ ∧
     ∀ k,b k - a k= ((f (b k) j - if k= i then 1 else 0) / f (b i) j) • b i:=by
 let t (k:I):=(f (b k) j - if k= i then 1 else 0) / f (b i) j
 let A (k:I):=b k - t k • b i
 have ho (k) (hk:k≠ i) (l):b.repr (A l) k= b.repr (b l) k:=by
   simp [A,Finsupp.single_apply,Ne.symm hk]
 have hd:b.det A= (f (b i) j)⁻¹:=by
   have hm:b.toMatrix A =
       (b.toMatrix b).updateRow i (fun k => b.repr (A k) i):=by
     ext k l
     rw [Matrix.updateRow_apply,Basis.toMatrix_apply,Basis.toMatrix_apply]
     split
     · next he => rw [he]
     · next he => exact ho _ he _
   rw [Basis.det_apply,hm,← Matrix.cramer_transpose_apply]
   simp [Matrix.cramer_one,A,t]
   field_simp;ring
 obtain ⟨a,ha⟩:=zdl b (hd.trans_ne (inv_ne_zero h))
 refine ⟨a,?_,?_,by rw [ha,hd],fun k => by simp [ha,A,t]⟩
 · have he:(LinearMap.proj j).comp f= a.coord i:=by
     apply a.ext
     intro k
     rw [Basis.coord_apply,Basis.repr_self_apply,ha]
     simp [A,t,div_mul_cancel₀ _ h]
   exact fun x => LinearMap.congr_fun he x
 · intro k hk
   have he:b.coord k= a.coord k:=by
     apply a.ext
     intro l
     rw [Basis.coord_apply,Basis.coord_apply,a.repr_self_apply,ha,
       ho _ hk,b.repr_self_apply]
   exact fun x => LinearMap.congr_fun he x
variable {f:V →ₗ[K] (J→ K)} {b:Basis I K V}
lemma Pivot.exchange (hb:Pivot f b) {i:I} {j:J} (h:f (b i) j≠ 0) :
   ∃ a:Basis I K V,Pivot f a ∧
     (∀ x,f x j= a.repr x i) ∧
     (∀ k,k≠ i → ∀ x,b.repr x k= a.repr x k) ∧
     b.det a= (f (b i) j)⁻¹ ∧
     ∀ k,b k - a k= ((f (b k) j - if k= i then 1 else 0) / f (b i) j) • b i:=by
 obtain ⟨a,ha,ho,hm⟩:=zmR b f i j h
 refine ⟨a,fun k => ?_,ha,ho,hm⟩
 by_cases hk:k= i
 · subst k;exact ⟨_,ha⟩
 · obtain ⟨l,hl⟩:=hb k
   exact ⟨l,fun x => (hl x).trans (ho k hk x)⟩
omit [DecidableEq I] in
lemma zAd (b:Basis I K V) (hf:Function.Injective f) :
   ∃ a:Basis I K V,Pivot f a:=by
 suffices ∀ s:Finset I,∃ a:Basis I K V,∀ i∈ s,∃ j,∀ x,f x j= a.repr x i by
   simpa [Pivot] using this Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty => exact ⟨b,by simp⟩
 | insert i s hi ih =>
   obtain ⟨b',hb⟩:=ih
   have : ∃ j,f (b' i) j≠ 0:=by
     by_contra! h
     exact b'.ne_zero i (hf (by rw [map_zero];exact funext h))
   obtain ⟨j,h⟩:=this
   obtain ⟨a,ha,ho, -⟩:=zmR b' f i j h
   refine ⟨a,fun k hk => ?_⟩
   rcases Finset.mem_insert.mp hk with rfl | hk
   · exact ⟨_,ha⟩
   obtain ⟨l,hl⟩:=hb k hk
   exact ⟨l,fun x => (hl x).trans (ho k (by rintro rfl;contradiction) x)⟩
omit [DecidableEq I] in
lemma zAh [Finite J]:Set.Finite {b:Basis I K V | Pivot f b}:=by
 let T:={b:Basis I K V // Pivot f b}
 choose j hj using (fun b:T => b.property)
 have hin:Function.Injective j:=by
   intro b c h
   have he (x) (i):b.val.repr x i= c.val.repr x i:=by rw [← hj,← hj,h]
   apply Subtype.ext
   ext i
   exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply,he,c.val.repr_self_apply])
 exact Finite.of_injective _ hin
omit [DecidableEq I] in
lemma zlt [Finite J] (α:AbsoluteValue K ℝ)
   (b:Basis I K V) (hf:Function.Injective f) :
   ∃ a:Basis I K V,Pivot f a∧ ∀ i j,α (f (a i) j)≤ 1:=by
 obtain ⟨a,ha,hmin⟩:=Set.exists_min_image _
   (fun a:Basis I K V => α (b.det a)) zAh (zAd b hf)
 change Pivot f a at ha
 refine ⟨a,ha,fun i j => ?_⟩
 by_cases h:f (a i) j= 0
 · rw [h,map_zero];exact zero_le_one
 obtain ⟨c,hc, -, -,hd, -⟩:=ha.exchange h
 specialize hmin c hc
 rw [← Basis.det_mul_det b a c,hd,map_mul,map_inv₀,← div_eq_mul_inv,
   le_div_iff₀ (α.pos h)] at hmin
 exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)
lemma zvy [Finite J] [DecidableEq J] (α:AbsoluteValue K ℝ)
   (f:V →ₗ[K] (J→ K)) (hf:Function.Injective f) :
   ∃ p:(J→ K) →ₗ[K] V,(∀ x,p (f x)= x) ∧
     (∀ j i,α (f (p (Pi.single j 1)) i)≤ 1) ∧
     (∀ j i,α ((Pi.single j (1:K):J→ K) i - f (p (Pi.single j 1)) i)≤ 1):=by
 have:=FiniteDimensional.of_injective f hf
 obtain ⟨a,ha,hs⟩:=zlt α (Module.finBasis K V) hf
 choose j hj using ha
 have hin:Function.Injective j:=by
   intro i k h
   by_contra hik
   have he:=hj i (a i)
   rw [h,hj,Basis.repr_self_apply,Basis.repr_self_apply,if_neg hik,if_pos rfl] at he
   exact zero_ne_one he
 let p:(J→ K) →ₗ[K] V:=a.equivFun.symm.toLinearMap.comp
   (LinearMap.pi (fun i => LinearMap.proj (φ:=fun _ => K) (j i)))
 have hp x i:a.repr (p x) i= x (j i):=by
   rw [← Basis.equivFun_apply]
   change a.equivFun (a.equivFun.symm (fun k => x (j k))) i= _
   rw [LinearEquiv.apply_symm_apply]
 have hr x:p (f x)= x:=a.ext_elem (fun i => by rw [hp,hj])
 refine ⟨p,hr,?_⟩
 rw [← forall_and]
 intro k
 rw [← forall_and]
 intro l
 by_cases h:k∈ Set.range j
 · obtain ⟨i,rfl⟩:=h
   have he:p (Pi.single (j i) 1)= a i:=by
     apply a.ext_elem
     intro m
     rw [hp,Basis.repr_self_apply]
     by_cases him:i= m
     · simp [him]
     rw [Pi.single_eq_of_ne (hin.ne (Ne.symm him)),if_neg him]
   rw [he]
   refine ⟨hs i l,?_⟩
   by_cases hl:l= j i
   · rw [hl,Pi.single_eq_same,hj,Basis.repr_self_apply,if_pos rfl,sub_self,map_zero]
     exact zero_le_one
   · rw [Pi.single_eq_of_ne hl,zero_sub,α.map_neg]
     exact hs ..
 · have he:p (Pi.single k 1)= 0:=by
     apply a.ext_elem
     intro i
     rw [hp,Pi.single_eq_of_ne (show j i≠ k from fun e => h ⟨i,e⟩)]
     simp
   rw [he,map_zero,Pi.zero_apply,map_zero,sub_zero]
   refine ⟨zero_le_one,?_⟩
   by_cases hl:l= k
   · simp [hl]
   rw [Pi.single_eq_of_ne hl,map_zero]
   exact zero_le_one
omit [Fintype I] [DecidableEq I] in
lemma Pivot.zgA [Finite J] (hb:Pivot f b) (v:P) (x:V) (i) :
   abv v (b.repr x i)≤ test v f x:=by
 obtain ⟨j,hj⟩:=hb i
 rw [← hj]
 exact Gauge.zgA ..
omit [Fintype I] [DecidableEq I] in
lemma Pivot.injective (hb:Pivot f b):Function.Injective f:=by
 intro x y h
 apply b.ext_elem
 intro i
 obtain ⟨j,hj⟩:=hb i
 rw [← hj,← hj,h]
variable [Finite J]
lemma Pivot.zol (hb:Pivot f b) (v:P) :
   0≤ zu v (test v f) b+ finrank K V* arch v (log (finrank K V)):=by
 have h:=zgZ (v:=v) (g:=test v f) b 0
   (fun x i => by rw [exp_zero,one_mul];exact hb.zgA ..)
 linear_combination h
lemma Pivot.zDF (hb:Pivot f b) (v:P) (i j) :
   abv v (f (b i) j) ≤
     exp (zu v (test v f) b+ finrank K V* arch v (log (finrank K V))):=by
 by_cases h:f (b i) j= 0
 · rw [h,map_zero];exact (exp_pos _).le
 obtain ⟨c,hc, -, -,hd, -⟩:=hb.exchange h
 have h':=hc.zol v
 rw [(zAo v hb.injective).zfu b c,hd,map_inv₀,log_inv] at h'
 rw [← log_le_iff_le_exp ((abv v).pos h)]
 linear_combination h'
omit [DecidableEq I] in
lemma zvw (v:P) (b:Basis I K V) (hf:Function.Injective f) :
   ∃ a:Basis I K V,Pivot f a∧ ∀ i,test v f (a i)≤ 1:=by
 obtain ⟨a,ha,hs⟩:=zlt (abv v) b hf
 exact ⟨a,ha,fun i => zjL zero_le_one (hs i)⟩
omit [DecidableEq I] in
lemma Pivot.ztZ [Laws P] (hb:Pivot f b) :
   ∃ E:P→ ℝ,
     qh E (zh (fun v:P => test v f)+ finrank K V* log (finrank K V)) ∧
     (∀ v,0≤ E v)∧ ∀ v i j,abv v (f (b i) j)≤ exp (E v):=by
 exact ⟨_,((zpN hb.injective).qK b).add
   ((zfD _).const_mul _),hb.zol,hb.zDF⟩
lemma zyB (hf:Function.Injective f) {v:P} {h:W→ ℝ}
   (hh:IsSeminorm v h) (z:V ⊗[K] W) {C:ℝ} (hC:0≤ C)
   (hz : ∀ j,h (evalLeft ((LinearMap.proj j).comp f) z)≤ C) :
   tensor v (test v f) h z≤ exp (arch v (log (finrank K V)))* C:=by
 have:=FiniteDimensional.of_injective f hf
 obtain ⟨a,ha,hs⟩:=zvw v (Module.finBasis K V) hf
 conv_lhs => rw [← zAG a z]
 conv_rhs => rw [Module.finrank_eq_card_basis a]
 apply (zeZ ..).zdS hC
 intro i
 refine ((zhX v f).zdu hh ..).trans ?_
 obtain ⟨j,hj⟩:=ha i
 rw [← show (LinearMap.proj j).comp f= a.coord i from LinearMap.ext hj]
 exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)
variable {L:Type*} [Finite L]
lemma zux (hf:Function.Injective f) (g:W →ₗ[K] (L→ K))
   (t:J→ L→ V ⊗[K] W →ₗ[K] K)
   (ht : ∀ j k x y,t j k (x ⊗ₜ y)= f x j* g y k)
   (v:P) (z:V ⊗[K] W) {C:ℝ} (hC:0≤ C) (hz : ∀ j k,abv v (t j k z)≤ C) :
   tensor v (test v f) (test v g) z≤ exp (arch v (log (finrank K V)))* C:=by
 refine zyB hf (zhX ..) z hC (fun j => zjL hC fun k => ?_)
 have h (u:V ⊗[K] W):g (evalLeft ((LinearMap.proj j).comp f) u) k= t j k u:=by
   induction u using zzG with
   | tmul x y => simp [ht]
   | add x y hx hy => simp [hx,hy]
 rw [h]
 exact hz ..
end Ztv.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Local
open IsLocalRing
def integers (K:Type*) [NormedField K] [IsUltrametricDist K]:ValuationSubring K :=
 NormedField.valuation.valuationSubring
abbrev res (K:Type*) [NormedField K] [IsUltrametricDist K] :=
 ResidueField (integers K)
variable (p:ℕ) [Fact p.Prime]
abbrev zo:=PadicAlgCl p
section IntermediateField
variable {K L M:Type*} [Field K] [NormedField L]
 [Algebra K L] [NormedField M] [NormedAlgebra L M]
 (F:IntermediateField K L)
scoped instance:NormedAlgebra F M where
 norm_smul_le x y:=norm_smul_le (x:L) y
end IntermediateField
scoped instance {k K L:Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
   [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
   (F:IntermediateField K L):NormedAlgebra k F where
 norm_smul_le x y:=norm_smul_le x (y:L)
section IntermediateField
variable {K L:Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
 (F:IntermediateField K L)
scoped instance:NontriviallyNormedField F where
 non_trivial:=by
   obtain ⟨x,hx⟩:=NormedField.exists_one_lt_norm K
   exact ⟨algebraMap K F x,by rwa [norm_algebraMap']⟩
scoped instance [ProperSpace K] [FiniteDimensional K F]:ProperSpace F :=
 FiniteDimensional.proper K F
end IntermediateField
section Padic
variable (K L M:Type*) [NormedField K] [NormedField L] [NormedField M]
 [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]
scoped instance (priority:=100) [ProperSpace K]:FiniteDimensional ℚ_[p] K :=
 FiniteDimensional.of_locallyCompactSpace ℚ_[p]
include p in
lemma charZero:CharZero K :=
 (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
lemma norm_p : ‖(p:K)‖ = (p:ℝ)⁻¹:=by
 rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap',Padic.norm_p]
lemma norm_p_lt_one : ‖(p:K)‖ < 1:=by
 rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap']
 exact Padic.norm_p_lt_one
scoped instance (priority:=100) [NormedAlgebra K L]:IsScalarTower ℚ_[p] K L :=
 IsScalarTower.of_algebraMap_eq <| by
   let:=charZero p K
   let:=charZero p L
   exact fun x => congrFun ((Padic.denseRange_ratCast p).equalizer
     (continuous_algebraMap ℚ_[p] L)
     ((continuous_algebraMap K L).comp (continuous_algebraMap ℚ_[p] K))
     (funext fun y => by simp)) x
section Zp
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
lemma zuY (x:ℤ_[p]) : ‖algebraMap ℤ_[p] K x‖ = ‖x‖ := by
 rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K,norm_algebraMap']
 rfl
scoped instance (priority:=100):IsBoundedSMul ℤ_[p] K :=
 IsBoundedSMul.of_norm_smul_le fun x y => by rw [Algebra.smul_def,norm_mul,zuY]
scoped instance (priority:=100) [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
   [NormedAlgebra K L]:IsScalarTower ℤ_[p] K L :=
 IsScalarTower.to₁₃₄ ℤ_[p] ℚ_[p] K L
end Zp
scoped instance:UniformContinuousConstSMul ℤ_[p] (zo p) :=
 uniformContinuousConstSMul_of_continuousConstSMul _ _
scoped instance:IsScalarTower ℤ_[p] ℚ_[p] ℂ_[p] :=
 IsScalarTower.of_algebraMap_eq fun x =>
   congrArg (algebraMap (zo p) ℂ_[p])
     (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (zo p) x)
end Padic
section Inclusion
variable {k L:Type*} [Field k] [NormedField L] [Algebra k L]
 {E F:IntermediateField k L}
end Inclusion
variable {K L M:Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
 [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]
@[simp] lemma zfF {x:K}:x∈ integers K↔ ‖x‖≤ 1:=Iff.rfl
lemma norm_le_one (x:integers K) : ‖x‖≤ 1:=x.prop
lemma zmF (x:integers K) : ‖(x:K)‖≤ 1:=x.prop
lemma zeU:Valuation.Integers (R:=K) NormedField.valuation (integers K) :=
 Valuation.integer.integers _
lemma dvd_iff_norm_le {x y:integers K}:x ∣ y↔ ‖y‖≤ ‖x‖ :=
 zeU.dvd_iff_le
lemma zkU {x y:integers K}:x∈ Ideal.span {y}↔ ‖x‖≤ ‖y‖ := by
 rw [Ideal.mem_span_singleton,dvd_iff_norm_le]
lemma isUnit_iff_norm {x:integers K}:IsUnit x↔ ‖x‖ = 1 :=
 zeU.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
lemma norm_coe_unit (x:(integers K)ˣ) : ‖((x:integers K):K)‖ = 1 :=
 isUnit_iff_norm.mp x.isUnit
lemma zaY {x:integers K} :
   x∈ maximalIdeal (integers K)↔ ‖x‖ < 1 :=
 (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x),ne_of_lt⟩
lemma zko {x:integers K} :
   residue (integers K) x= 0↔ ‖x‖ < 1 :=
 (IsLocalRing.residue_eq_zero_iff _).trans zaY
lemma zhq {x y:integers K} :
   residue (integers K) x= residue (integers K) y↔ ‖x - y‖ < 1:=by
 rw [← zko,map_sub,sub_eq_zero]
variable (K) in
lemma znW:(integers K:Set K)= Metric.closedBall 0 1:=by
 ext;simp
variable (K) in
lemma zvD:IsClosed (integers K:Set K):=by
 rw [znW]
 exact Metric.isClosed_closedBall
instance [CompleteSpace K]:CompleteSpace (integers K) :=
 letI:=zvD K
 IsClosed.completeSpace_coe
instance [ProperSpace K]:CompactSpace (integers K) :=
 isCompact_iff_compactSpace.mp (show IsCompact (integers K:Set K) from by
   rw [znW]
   exact isCompact_closedBall ..)
section Proper
open scoped NormedField
variable (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
private lemma zlS :
   IsDiscreteValuationRing (integers F)∧ Finite (res F):=by
 let:Valuation.RankOne (Valued.v (R:=F)) :=
   inferInstanceAs (Valuation.RankOne (NormedField.valuation (K:=F)))
 exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
     (K:=F)).mp (inferInstanceAs (CompactSpace (integers F)))).2
instance:IsDiscreteValuationRing (integers F):=(zlS F).1
instance:Finite (res F):=(zlS F).2
end Proper
section Algebras
variable [NormedAlgebra K L]
lemma zkp {x:K} :
   algebraMap K L x∈ integers L↔ x∈ integers K:=by
 rw [zfF,zfF,norm_algebraMap']
instance zGy:Algebra (integers K) (integers L) where
 smul x y:=⟨x.val • y.val,by
   rw [Algebra.smul_def]
   exact mul_mem (zkp.mpr x.prop) y.prop⟩
 algebraMap :=
   { toFun:=fun x => ⟨algebraMap K L x,zkp.mpr x.prop⟩
     map_zero':=Subtype.ext <| map_zero (algebraMap K L)
     map_one':=Subtype.ext <| map_one (algebraMap K L)
     map_add' x y:=Subtype.ext <| map_add (algebraMap K L) x.val y.val
     map_mul' x y:=Subtype.ext <| map_mul (algebraMap K L) x.val y.val}
 commutes' _ _:=mul_comm ..
 smul_def' x y:=Subtype.ext <| Algebra.smul_def (x:K) (y:L)
@[simp]
lemma zFv (x:integers K) :
   (algebraMap (integers K) (integers L) x:L)= algebraMap K L x:=rfl
@[simp]
lemma zGd (x:integers K) (y:integers L) :
   (↑(x • y):L)= (x:K) • (y:L):=rfl
lemma zsv (x:integers K) :
   ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x:K)
instance:IsLocalHom (algebraMap (integers K) (integers L)) :=
 ⟨fun _ h => isUnit_iff_norm.mpr
   ((zsv _).symm.trans (isUnit_iff_norm.mp h))⟩
instance:IsBoundedSMul (integers K) (integers L) :=
 IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x:K) (y:L)
instance:IsBoundedSMul (integers K) L :=
 IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x:K) y
instance:Module.IsTorsionFree (integers K) (integers L) :=
 Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
   Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
instance:IsScalarTower (integers K) (integers L) M :=
 IsScalarTower.of_algebraMap_eq fun x =>
   IsScalarTower.algebraMap_apply K L M (x:K)
instance:IsScalarTower (integers K) (integers L) (integers M) :=
 IsScalarTower.of_algebraMap_eq fun x =>
   Subtype.ext (IsScalarTower.algebraMap_apply K L M (x:K))
end Algebras
section Padic
variable [NormedAlgebra ℚ_[p] K]
def zgx:ℤ_[p] ≃+* integers ℚ_[p] :=
 RingEquiv.refl ℤ_[p]
@[simp] lemma zHV (x:ℤ_[p]) :
   (zgx p x:ℚ_[p])= x:=rfl
@[simp] lemma zGo (x:integers ℚ_[p]) :
   ((zgx p).symm x:ℚ_[p])= x:=rfl
instance:Algebra ℤ_[p] (integers K) :=
 Algebra.compHom (integers K) (zgx p).toRingHom
@[simp] lemma zFp (x:ℤ_[p]) :
   (algebraMap ℤ_[p] (integers K) x:K)= algebraMap ℚ_[p] K x:=rfl
@[simp] lemma zFF (x:ℤ_[p]) (y:integers K) :
   (↑(x • y):K)= (x:ℚ_[p]) • (y:K):=rfl
lemma zrP (x:ℤ_[p]) :
   ‖algebraMap ℤ_[p] (integers K) x‖ = ‖x‖ := norm_algebraMap' K (x:ℚ_[p])
instance:IsLocalHom (algebraMap ℤ_[p] (integers K)) :=
 ⟨fun _ h => PadicInt.isUnit_iff.mpr
   ((zrP _ _).symm.trans (isUnit_iff_norm.mp h))⟩
instance:IsBoundedSMul ℤ_[p] (integers K) :=
 IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x:ℚ_[p]) (y:K)
instance:Module.IsTorsionFree ℤ_[p] (integers K) :=
 Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
   Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))
variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
instance:IsScalarTower ℤ_[p] (integers K) (integers L) :=
 IsScalarTower.of_algebraMap_eq fun x =>
   Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] K L (x:ℚ_[p]))
instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] :
   IsScalarTower ℤ_[p] (integers K) L :=
 IsScalarTower.of_algebraMap_eq fun x =>
   (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L x).trans
     (IsScalarTower.algebraMap_apply ℚ_[p] K L (x:ℚ_[p]))
def zCw:res ℚ_[p] ≃+* ZMod p :=
 (ResidueField.mapEquiv (zgx p).symm).trans PadicInt.residueField
@[simp]
lemma zAQ:Nat.card (res ℚ_[p])= p:=by
 rw [Nat.card_congr (zCw p).toEquiv,Nat.card_eq_fintype_card,ZMod.card]
scoped instance:CharP (ResidueField ℤ_[p]) p :=
 CharP.of_ringHom_of_ne_zero PadicInt.residueField.symm.toRingHom p
   (Fact.out:p.Prime).ne_zero
variable (K) in
lemma zfl : ‖(p:integers K)‖ = (p:ℝ)⁻¹:=norm_p p K
variable (K) in
lemma zhd : ‖(p:integers K)‖ < 1:=norm_p_lt_one p K
variable (K) in
lemma zlD:(p:integers K)∈ maximalIdeal (integers K) :=
 zaY.mpr (zhd p K)
variable (K) in
lemma zdV:CharP (res K) p:=by
 rw [CharP.charP_iff_prime_eq_zero (Fact.out:p.Prime),
   ← map_natCast (residue (integers K)),residue_eq_zero_iff]
 exact zlD p K
instance:CharP (res ℚ_[p]) p:=zdV p _
instance:CharP (res (zo p)) p:=zdV p _
instance:CharP (res ℂ_[p]) p:=zdV p _
instance (F:IntermediateField ℚ_[p] K):CharP (res F) p:=zdV p _
end Padic
def zcX (f:K →+* L) (hf:Isometry f):integers K →+* integers L :=
 (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
   (hf.norm_map_of_map_zero (map_zero f) (x:K)).le.trans (zmF x)
@[simp]
lemma zIm (f:K →+* L) (hf:Isometry f) (x:integers K) :
   (zcX f hf x:L)= f x:=rfl
instance (f:K →+* L) (hf:Isometry f):IsLocalHom (zcX f hf):=by
 refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
 exact (hf.norm_map_of_map_zero (map_zero f) (x:K)).symm.trans (isUnit_iff_norm.mp hx)
def zgG (f:K →+* L) (hf:Isometry f):res K →+* res L :=
 ResidueField.map (zcX f hf)
@[simp]
lemma zyn (f:K →+* L) (hf:Isometry f) (x:integers K) :
   zgG f hf (residue _ x)= residue _ (zcX f hf x):=rfl
@[simp]
lemma zIM :
   zgG (RingHom.id K) isometry_id= RingHom.id (res K) :=
 ResidueField.map_id
section
variable (K L) [NormedAlgebra K L]
lemma zvI :
   zcX (algebraMap K L) (algebraMap_isometry K L) =
     algebraMap (integers K) (integers L):=rfl
lemma zvJ :
   zgG (algebraMap K L) (algebraMap_isometry K L) =
     algebraMap (res K) (res L):=by
 refine RingHom.ext fun x => ?_
 obtain ⟨x,rfl⟩:=residue_surjective x
 rw [zyn,ResidueField.algebraMap_residue,zvI]
end
scoped instance (priority:=2000):SMul ℚ ℂ_[p] :=
 DivisionRing.toRatAlgebra.toSMul
open scoped NNRat in
scoped instance (priority:=2000):SMul ℚ≥0 ℂ_[p] :=
 DivisionSemiring.toNNRatAlgebra.toSMul
end Ztv.Arith.Local
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Local
open Filter IsLocalRing
open scoped Topology
variable (p:ℕ) [Fact p.Prime]
abbrev GQp:=Gal(zo p/ℚ_[p])
section Spectral
variable {K L M:Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
 [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]
lemma norm_eq_spectralNorm {x:L} (hx:IsAlgebraic K x) :
   ‖x‖ = spectralNorm K L x:=by
 let E:=IntermediateField.adjoin K {x}
 let y:E:=⟨x,IntermediateField.mem_adjoin_simple_self K x⟩
 have:FiniteDimensional K E:=IntermediateField.adjoin.finiteDimensional hx.isIntegral
 exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)
lemma zrY (f:L →ₐ[K] M) {x:L} (hx:IsAlgebraic K x) :
   ‖f x‖ = ‖x‖ := by
 rw [norm_eq_spectralNorm hx,norm_eq_spectralNorm (hx.algHom f)]
 rw [spectralNorm,spectralNorm,minpoly.algHom_eq f f.injective]
lemma zxw [Algebra.IsAlgebraic K L] (f:L →ₐ[K] M):Isometry f :=
 AddMonoidHomClass.isometry_of_norm f fun x =>
   zrY f (Algebra.IsAlgebraic.isAlgebraic x)
scoped instance [Algebra.IsAlgebraic K L]:IsIsometricSMul Gal(L/K) L :=
 ⟨fun g => zxw g.toAlgHom⟩
end Spectral
section Completion
open UniformSpace Completion
lemma zkf {G X I:Type*} [TopologicalSpace G]
   [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
   {f:I→ X} (hd:DenseRange f)
   (hc : ∀ i,Continuous (fun g:G => g • f i)) :
   ContinuousSMul G X:=by
 refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
 obtain ⟨i,hi⟩:=hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
 filter_upwards [
   Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
   (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
   with y hy hy'
 apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
 rw [(isometry_smul X y.1).dist_eq,(isometry_smul X x.1).dist_eq,dist_comm (f i)]
 exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)
variable (G X:Type*)
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] :
   IsIsometricSMul G (Completion X) :=
 ⟨fun g => (isometry_smul X g).completion_map⟩
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
   [TopologicalSpace G] [ContinuousSMul G X]:ContinuousSMul G (Completion X):=by
 refine zkf denseRange_coe fun x => ?_
 let:UniformContinuousConstSMul G X :=
   ⟨fun g => (isometry_smul X g).uniformContinuous⟩
 simp_rw [← coe_smul]
 exact (continuous_coe X).comp (continuous_id'.smul continuous_const)
scoped instance [Monoid G] [NormedRing X] [MulSemiringAction G X]
   [UniformContinuousConstSMul G X] :
   MulSemiringAction G (Completion X) where
 smul_one g:=by rw [← coe_one,← coe_smul,smul_one]
 smul_mul g x y:=by
   refine induction_on₂ x y ?_ (fun x y => ?_)
   · exact isClosed_eq ((continuous_fst.mul continuous_snd).const_smul g)
       ((continuous_fst.const_smul g).mul (continuous_snd.const_smul g))
   rw [← coe_mul,← coe_smul,smul_mul',coe_mul,coe_smul,coe_smul]
end Completion
section
variable (K L:Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
 [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
scoped instance:UniformContinuousConstSMul Gal(L/K) L :=
 ⟨fun g => (isometry_smul L g).uniformContinuous⟩
scoped instance:ContinuousSMul Gal(L/K) L :=
 zkf (f:=id) (denseRange_id) fun x =>
   continuous_iff_continuousAt.mpr fun g =>
     tendsto_const_nhds.congr'
       (EventuallyEq.symm (zeD (Algebra.IsAlgebraic.isAlgebraic x) g))
lemma zyq (g:Gal(L/K)) (x:L) : ‖g x‖ = ‖x‖ :=
 (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x
end
variable {p}
@[simp]
lemma zGV (g:GQp p) (x:zo p) : ‖g x‖ = ‖x‖ :=
 zyq _ _ g x
@[simp]
lemma zyM (g:GQp p) (x:zo p) :
   (g x:ℂ_[p])= g • (x:ℂ_[p]) :=
 UniformSpace.Completion.coe_smul g x
@[simp]
lemma ztq (g:GQp p) (x:zo p) :
   algebraMap (zo p) ℂ_[p] (g x)= g • algebraMap (zo p) ℂ_[p] x :=
 zyM ..
scoped instance {G X:Type*} [Group G] [PseudoEMetricSpace X] [SMul G X] [IsIsometricSMul G X]
   (H:Subgroup G):IsIsometricSMul H X :=
 ⟨fun g => isometry_smul X (g:G)⟩
section Integers
variable {G K:Type*} [Group G] [NormedField K] [IsUltrametricDist K]
 [MulSemiringAction G K] [IsIsometricSMul G K]
scoped instance:MulSemiringAction G (integers K) where
 smul g x:=⟨g • x.1,
   ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (zmF x)⟩
 one_smul x:=Subtype.ext (one_smul G x.val)
 mul_smul g h x:=Subtype.ext (mul_smul g h x.val)
 smul_zero g:=Subtype.ext (smul_zero g)
 smul_add g x y:=Subtype.ext (smul_add g x.val y.val)
 smul_one g:=Subtype.ext (smul_one g)
 smul_mul g x y:=Subtype.ext (smul_mul' g x.val y.val)
scoped instance:IsIsometricSMul G (integers K) :=
 ⟨fun g x y => isometry_smul K g x.val y.val⟩
scoped instance [TopologicalSpace G] [ContinuousSMul G K]:ContinuousSMul G (integers K) :=
 Topology.IsInducing.subtypeVal.continuousSMul (Y:=integers K) continuous_id (fun {_ _} => rfl)
scoped instance {R:Type*} [NormedField R] [IsUltrametricDist R] [NormedAlgebra R K]
   [SMulCommClass G R K]:SMulCommClass G (integers R) (integers K) :=
 ⟨fun g r x => Subtype.ext (smul_comm g r.val x.val)⟩
scoped instance [NormedAlgebra ℚ_[p] K] [SMulCommClass G ℚ_[p] K] :
   SMulCommClass G ℤ_[p] (integers K) :=
 ⟨fun g r x => Subtype.ext (smul_comm g (r:ℚ_[p]) x.val)⟩
lemma zlg [TopologicalSpace G] [ContinuousSMul G K] (g:G) (x:res K) :
   ∀ᶠ h in 𝓝 g,h • x= g • x:=by
 obtain ⟨x,rfl⟩:=residue_surjective x
 filter_upwards [
   Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y:=x))).tendsto g) 1
     zero_lt_one]
   with h hh
 rw [← ResidueField.residue_smul,← ResidueField.residue_smul,zhq,
   ← dist_eq_norm]
 exact hh
end Integers
variable (p) in
def inertia:Subgroup (GQp p) :=
 (MulAction.toPermHom (GQp p) (res (zo p))).ker
lemma mem_inertia {g:GQp p} :
   g∈ inertia p↔ ∀ x:res (zo p),g • x= x:=by
 rw [inertia,MonoidHom.mem_ker,Equiv.ext_iff]
 rfl
instance:(inertia p).Normal:=by unfold inertia;infer_instance
def zaH (g:GQp p) (q:ℕ):Prop :=
 ∀ x:zo p,‖x‖≤ 1 → ‖g x ^ q - x‖ < 1
variable {g h:GQp p} {q r:ℕ}
lemma zhB :
   zaH g q↔ ∀ x:res (zo p),(g • x) ^ q= x:=by
 rw [residue_surjective.forall]
 simp_rw [← ResidueField.residue_smul,← map_pow,zhq]
 exact ⟨fun h x => h x x.prop,fun h x hx => h ⟨x,hx⟩⟩
@[simp]
lemma zHl:zaH g 1↔ g∈ inertia p:=by
 simp [zhB,mem_inertia]
lemma zsq (p:ℕ) [Fact p.Prime] (q:ℕ) :
   IsClosed {g:GQp p | zaH g q}:=by
 refine isClosed_iff_frequently.mpr fun g hg => zhB.mpr fun x => ?_
 obtain ⟨h,hh,he⟩:=(hg.and_eventually (zlg g x)).exists
 rw [← he]
 exact zhB.mp hh x
variable (p) in
lemma zmf:IsClosed (inertia p:Set (GQp p)):=by
 simpa using zsq p 1
namespace zaH
end zaH
section Completed
variable (F:IntermediateField ℚ_[p] (zo p))
def jQ:IntermediateField ℚ_[p] ℂ_[p] :=
 let S:=(IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
 let T:=S.toSubfield.topologicalClosure
 { T with
   algebraMap_mem':=fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
   inv_mem':=fun _ hx => T.inv_mem hx}
lemma zyL :
   (jQ F:Set ℂ_[p])= closure (Set.range (algebraMap F ℂ_[p])):=rfl
lemma zkn (x:F):algebraMap F ℂ_[p] x∈ jQ F :=
 subset_closure (Set.mem_range_self x)
lemma zuR:IsClosed (jQ F:Set ℂ_[p]):=by
 rw [zyL]
 exact isClosed_closure
instance:CompleteSpace (jQ F) :=
 letI:=zuR F
 IsClosed.completeSpace_coe
scoped instance:NormedAlgebra F (jQ F) where
 algebraMap:=(algebraMap F ℂ_[p]).codRestrict (jQ F) (zkn F)
 smul x y:=⟨x • y.1,by
   rw [Algebra.smul_def]
   exact mul_mem (zkn F x) y.prop⟩
 smul_def' x y:=Subtype.ext (Algebra.smul_def x y.1)
 commutes' _ _:=mul_comm ..
 norm_smul_le x y:=norm_smul_le x y.1
scoped instance:IsScalarTower F (jQ F) ℂ_[p] :=
 IsScalarTower.of_algebraMap_eq fun _ => rfl
@[simp]
lemma zFs (x:F) :
   (algebraMap F (jQ F) x:ℂ_[p])= algebraMap F ℂ_[p] x:=rfl
lemma zkM:DenseRange (algebraMap F (jQ F)):=by
 intro x
 rw [closure_subtype,← Set.range_comp]
 exact x.prop
end Completed
section Action
variable {L:Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
 [MulSemiringAction (GQp p) L] (F:IntermediateField ℚ_[p] L)
 [IsInvariantSubfield (GQp p) F.toSubfield]
scoped instance:MulSemiringAction (GQp p) F :=
 IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield
scoped instance [IsIsometricSMul (GQp p) L]:IsIsometricSMul (GQp p) F :=
 ⟨fun g x y => isometry_smul L g x.1 y.1⟩
scoped instance [ContinuousSMul (GQp p) L]:ContinuousSMul (GQp p) F :=
 Topology.IsInducing.subtypeVal.continuousSMul (Y:=F) continuous_id (fun {_ _} => rfl)
scoped instance [SMulCommClass (GQp p) ℚ_[p] L]:SMulCommClass (GQp p) ℚ_[p] F :=
 ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
scoped instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
   [SMulCommClass (GQp p) ℤ_[p] L]:SMulCommClass (GQp p) ℤ_[p] F :=
 ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
end Action
section
variable (F:IntermediateField ℚ_[p] (zo p))
scoped instance [Normal ℚ_[p] F]:IsInvariantSubfield (GQp p) F.toSubfield where
 smul_mem g x hx:=by
   change g (algebraMap F (zo p) ⟨x,hx⟩)∈ F
   rw [← AlgEquiv.restrictNormal_commutes]
   exact Subtype.property _
variable [IsInvariantSubfield (GQp p) F.toSubfield]
lemma zuA (x:F) (g:GQp p) :
   algebraMap F ℂ_[p] (g • x)= g • algebraMap F ℂ_[p] x :=
 ztq g x
scoped instance:IsInvariantSubfield (GQp p) (jQ F).toSubfield where
 smul_mem g:=by
   have h:Set.MapsTo (g • ·) (Set.range (algebraMap F ℂ_[p])) (Set.range (algebraMap F ℂ_[p])) :=
     by rintro _ ⟨x,rfl⟩;exact ⟨g • x,zuA F x g⟩
   exact h.closure (continuous_const_smul g)
end
open IntermediateField
variable (p)
def qT:IntermediateField ℚ_[p] (zo p) :=
 fixedField (inertia p)
@[simp]
lemma zhj:(qT p).fixingSubgroup= inertia p :=
 InfiniteGalois.fixingSubgroup_fixedField ⟨_,zmf p⟩
instance:IsGalois ℚ_[p] (qT p) :=
 (InfiniteGalois.normal_iff_isGalois _).mp (by rw [zhj];infer_instance)
abbrev zdr:=jQ (qT p)
lemma zsK {K L:Type*} [Field K] [Field L]
   [∀ i,HasEnoughRootsOfUnity K (p ^ i)]
   [∀ i,HasEnoughRootsOfUnity L (p ^ i)]
   (ι:K →+* L) (g:K ≃+* K) (h:L ≃+* L) (H : ∀ x,ι (g x)= h (ι x)) :
   cyclotomicCharacter K p g= cyclotomicCharacter L p h:=by
 refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_)
 obtain ⟨x,hx⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ n)
 have hy:=hx.map_of_injective ι.injective
 apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
 rw [← cyclotomicCharacter.spec _ _ _ hy.pow_eq_one,← map_pow,
   ← cyclotomicCharacter.spec _ _ _ hx.pow_eq_one,H]
def cyc:GQp p →* ℤ_[p]ˣ :=
 (cyclotomicCharacter (zo p) p).comp (MulSemiringAction.toRingAut _ _)
end Ztv.Arith.Local
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Local
open Filter IsLocalRing
open scoped Topology
section zFh
variable {K:Type*} [NormedField K] [IsUltrametricDist K]
variable {I:Ideal (integers K)} {x:integers K}
lemma zkv (x:integers K) :
   (Ideal.span {x}:Set (integers K))= Metric.closedBall 0 ‖x‖ := by
 ext y
 rw [SetLike.mem_coe,zkU,Metric.mem_closedBall,dist_zero_right]
lemma zAp (hI:I≠ ⊥):IsOpen (I:Set (integers K)):=by
 obtain ⟨x,hx,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hI
 refine I.toAddSubgroup.isOpen_of_mem_nhds
   (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
 rw [← zkv]
 exact (Ideal.span_singleton_le_iff_mem ..).mpr hx
lemma zhA (hI:I≠ ⊥) (hx : ‖x‖ < 1) (h:I≤ Ideal.span {x}) :
   IsAdic I:=by
 refine isAdic_iff.mpr ⟨fun n => zAp (pow_ne_zero n hI),fun s hs => ?_⟩
 obtain ⟨r,hr,hs⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hs
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hr hx
 refine ⟨n,Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
 rw [Ideal.span_singleton_pow,zkv,norm_pow]
 exact (Metric.closedBall_subset_closedBall hn.le).trans hs
lemma zBj (hx0:x≠ 0) (hx : ‖x‖ < 1) :
   IsAdic (Ideal.span {x}) :=
 zhA (by simpa using hx0) hx le_rfl
lemma zum [IsDiscreteValuationRing (integers K)] :
   IsAdic (maximalIdeal (integers K)):=by
 obtain ⟨x,hx⟩:=(inferInstance:(maximalIdeal (integers K)).IsPrincipal).principal
 exact zhA (IsDiscreteValuationRing.not_a_field _)
   (zaY.mp ((Ideal.span_singleton_le_iff_mem ..).mp hx.ge)) hx.le
variable [CompleteSpace K]
lemma zsj (hx : ‖x‖ < 1) (h:I≤ Ideal.span {x}) :
   IsAdicComplete I (integers K):=by
 obtain rfl | hI:=eq_or_ne I ⊥
 · infer_instance
 · exact (zhA hI hx h).isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩
lemma zlj (hx : ‖x‖ < 1) :
   IsAdicComplete (Ideal.span {x}) (integers K) :=
 zsj hx le_rfl
instance [IsDiscreteValuationRing (integers K)] :
   IsAdicComplete (maximalIdeal (integers K)) (integers K) :=
 zum.isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩
lemma henselianRing (hI:I≠ ⊤):HenselianRing (integers K) I:=by
 have him:=le_maximalIdeal hI
 have hj:I≤ Ideal.jacobson ⊥ := him.trans (jacobson_eq_maximalIdeal _ bot_ne_top).ge
 refine ⟨hj,fun f hf a ha hu => ?_⟩
 have:IsAdicComplete (Ideal.span {f.eval a}) (integers K) :=
   zlj (zaY.mp (him ha))
 have hl:=isLocalHom_of_le_jacobson_bot I hj
 obtain ⟨x,hx,hx'⟩:=HenselianRing.is_henselian f hf a
   (Ideal.mem_span_singleton_self _) ((IsUnit.of_map (Ideal.Quotient.mk I) _ hu).map _)
 exact ⟨x,hx,((Ideal.span_singleton_le_iff_mem ..).mpr ha) hx'⟩
instance:HenselianLocalRing (integers K) where
 is_henselian f hf a ha hu :=
   have:=henselianRing (I:=maximalIdeal (integers K)) (maximalIdeal.isMaximal _).ne_top
   HenselianRing.is_henselian f hf a ha (hu.map _)
end zFh
variable (p:ℕ) [Fact p.Prime]
section Padic
variable (K:Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
lemma zDN :
   IsAdic (Ideal.span {(p:integers K)}) :=
 have hp:=(Fact.out:p.Prime).pos
 zBj (norm_ne_zero_iff.mp (by rw [zfl];positivity))
   (zhd p K)
instance:IsHausdorff (Ideal.span {(p:integers K)}) (integers K) :=
 (zDN p K).isHausdorff_iff.mpr inferInstance
instance:IsHausdorff (maximalIdeal ℤ_[p]) (integers K):=by
 rw [← IsHausdorff.map_algebraMap_iff (S:=integers K),
   PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,map_natCast]
 infer_instance
variable [CompleteSpace K]
instance:IsAdicComplete (Ideal.span {(p:integers K)}) (integers K) :=
 zlj (zhd p K)
instance:IsAdicComplete (maximalIdeal ℤ_[p]) (integers K):=by
 rw [← IsAdicComplete.map_algebraMap_iff (S:=integers K),
   PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,map_natCast]
 infer_instance
instance:IsAdicComplete (Ideal.span {(p:ℤ_[p])}) (integers K):=by
 rw [← PadicInt.maximalIdeal_eq_span_p]
 infer_instance
end Padic
section Integral
variable {K L:Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
 [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
open Polynomial
lemma zkz {x:L} (hx:IsAlgebraic K x) :
   IsIntegral (integers K) x↔ ‖x‖≤ 1:=by
 refine ⟨fun h => zeU.mem_of_integral (h.tower_top),fun h => ?_⟩
 have hm:=minpoly.monic hx.isIntegral
 rw [norm_eq_spectralNorm hx,spectralNorm,spectralValue_le_one_iff hm] at h
 have hl:minpoly K x∈ lifts (algebraMap (integers K) K):=by
   rw [lifts_iff_coeff_lifts]
   exact fun i => ⟨⟨_,h i⟩,rfl⟩
 obtain ⟨f,hf, -,hfm⟩:=lifts_and_natDegree_eq_and_monic hl hm
 exact ⟨f,hfm,by rw [← aeval_def,← aeval_map_algebraMap K,hf,minpoly.aeval]⟩
instance [Algebra.IsAlgebraic K L] :
   IsIntegralClosure (integers L) (integers K) L where
 algebraMap_injective:=Subtype.val_injective
 isIntegral_iff {x}:=by
   rw [zkz (Algebra.IsAlgebraic.isAlgebraic x)]
   exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.prop⟩
scoped instance [Algebra.IsAlgebraic K L] :
   Algebra.IsIntegral (integers K) (integers L) :=
 IsIntegralClosure.isIntegral_algebra _ L
scoped instance [IsNoetherianRing (integers K)] [FiniteDimensional K L]
   [Algebra.IsSeparable K L] :
   Module.Finite (integers K) (integers L) :=
 IsIntegralClosure.finite _ K L _
end Integral
section Padic
variable (K:Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
scoped instance [Algebra.IsAlgebraic ℚ_[p] K] :
   Algebra.IsIntegral ℤ_[p] (integers K) :=
 (inferInstance:Algebra.IsIntegral (integers ℚ_[p]) (integers K))
scoped instance [FiniteDimensional ℚ_[p] K] :
   Module.Finite ℤ_[p] (integers K) :=
 (inferInstance:Module.Finite (integers ℚ_[p]) (integers K))
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
lemma zvE {x:K} (hx:IsAlgebraic ℚ_[p] x) :
   IsIntegral ℤ_[p] x↔ ‖x‖≤ 1:=by
 rw [← zkz hx]
 unfold IsIntegral
 rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
 rfl
instance [Algebra.IsAlgebraic ℚ_[p] K] :
   IsIntegralClosure (integers K) ℤ_[p] K where
 algebraMap_injective:=Subtype.val_injective
 isIntegral_iff {x}:=by
   rw [zvE _ _ (Algebra.IsAlgebraic.isAlgebraic x)]
   exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.prop⟩
end Padic
section Orthogonal
variable {K L:Type*} [NormedField K] [IsUltrametricDist K]
 [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
 {ι:Type*} {x:ι→ integers L}
 (hx:LinearIndependent (res K) (fun i => residue _ (x i)))
include hx
lemma zly (s:Finset ι) (a:ι→ K) (i:ι) (hi:i∈ s) :
   ‖a i‖≤ ‖∑ j∈ s,a j • (x j:L)‖ := by
 classical
 obtain ⟨k,hk,hmax⟩:=s.exists_max_image (fun j => ‖a j‖) ⟨i,hi⟩
 apply (hmax i hi).trans
 by_contra! h
 have hpos:=(norm_nonneg _).trans_lt h
 let b (j:ι):integers K :=
   if h:j∈ s then ⟨(a k)⁻¹* a j,by
     rw [zfF,norm_mul,norm_inv,inv_mul_le_iff₀ hpos,mul_one]
     exact hmax _ h⟩ else 0
 have hb j (hj:j∈ s):(b j:K)= (a k)⁻¹* a j:=by simp [b,hj]
 have hz:residue _ (∑ j∈ s,b j • x j)= 0:=by
   have eq:algebraMap (integers L) L (∑ j∈ s,b j • x j) =
       (a k)⁻¹ • (∑ j∈ s,a j • (x j:L)):=by
     rw [map_sum,Finset.smul_sum]
     refine Finset.sum_congr rfl fun j hj => ?_
     rw [← mul_smul,← hb j hj];rfl
   apply zko.mpr
   change ‖algebraMap (integers L) L _‖ < 1
   rwa [eq,norm_smul,norm_inv,inv_mul_lt_iff₀ hpos,mul_one]
 have hz':(∑ j∈ s,residue _ (b j) • residue _ (x j))= 0:=by
   simp only [Algebra.smul_def,ResidueField.algebraMap_residue,← map_mul,← map_sum]
   simpa only [Algebra.smul_def] using hz
 have hb1:b k= 1:=Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
 have:=linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
 rw [hb1,map_one] at this
 exact one_ne_zero this
lemma zgY :
   LinearIndependent K (fun i => (x i:L)):=by
 refine linearIndependent_iff'.mpr fun s a h i hi => ?_
 have:=zly hx s a i hi
 simpa [h] using this
variable [FiniteDimensional K L]
lemma zth [Fintype ι] (he:Fintype.card ι= Module.finrank K L)
   (y:integers L) :
   ∃ c:ι→ integers K,∑ i,c i • x i= y∧ ∀ i,‖c i‖≤ ‖y‖ := by
 have:Nonempty ι:=Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
 obtain ⟨a,ha⟩ : ∃ a:ι→ K,∑ i,a i • (x i:L)= (y:L):=by
   rw [← Submodule.mem_span_range_iff_exists_fun,
     (zgY hx).span_eq_top_of_card_eq_finrank he]
   trivial
 have hn i : ‖a i‖≤ ‖y‖ :=
   (zly hx _ a i (Finset.mem_univ i)).trans (by rw [ha];exact le_rfl)
 refine ⟨fun i => ⟨a i,(hn i).trans (norm_le_one y)⟩,?_,hn⟩
 apply Subtype.ext
 change algebraMap (integers L) L _ = _
 rw [map_sum]
 exact ha
omit hx
variable (K L)
omit [FiniteDimensional K L] in
private lemma zhn :
   ∃ x:Module.Free.ChooseBasisIndex (res K) (res L)→ integers L,
     LinearIndependent (res K) (fun i => residue _ (x i)):=by
 choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
 exact ⟨x,by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩
scoped instance:FiniteDimensional (res K) (res L):=by
 obtain ⟨x,hx⟩:=zhn K L
 have:=(zgY hx).finite
 exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))
lemma zyb:Module.finrank (res K) (res L)≤ Module.finrank K L:=by
 obtain ⟨x,hx⟩:=zhn K L
 rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
 exact (zgY hx).fintype_card_le_finrank
lemma zrw
   (he:Module.finrank (res K) (res L)= Module.finrank K L) :
   (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
     maximalIdeal (integers L):=by
 apply le_antisymm
 · exact map_maximalIdeal_le _
 · obtain ⟨x,hx⟩:=zhn K L
   rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
   intro y hy
   obtain ⟨c,hc,hn⟩:=zth hx he y
   rw [← hc]
   refine sum_mem fun i _ => ?_
   rw [Algebra.smul_def]
   exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (zaY.mpr
     ((hn i).trans_lt (zaY.mp hy))))
end Orthogonal
section Residue
variable {K L:Type*} [NormedField K] [IsUltrametricDist K]
 [NormedField L] [IsUltrametricDist L]
open IntermediateField
scoped instance (priority:=100) [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
   Algebra.IsAlgebraic (res K) (res L):=by
 constructor
 intro x
 obtain ⟨x,rfl⟩:=residue_surjective x
 let E:=adjoin K {(x:L)}
 have:FiniteDimensional K E :=
   adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x:L)).isIntegral
 let y:integers E:=⟨⟨x,mem_adjoin_simple_self K (x:L)⟩,x.prop⟩
 exact (Algebra.IsAlgebraic.isAlgebraic (R:=res K) (residue _ y)).algHom
   (IsScalarTower.toAlgHom _ _ (res L))
open Polynomial
lemma zmK [IsAlgClosed K] {f:Polynomial (integers K)} (hf:f.Monic) :
   f.Splits:=by
 let σ:=algebraMap (integers K) K
 refine Splits.of_splits_map_of_injective (i:=σ) Subtype.val_injective
   (IsAlgClosed.splits _) (fun x hx => ?_)
 have hx':IsIntegral (integers K) x :=
   ⟨f,hf,(eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
 exact ⟨⟨x,zeU.mem_of_integral hx'⟩,rfl⟩
instance [IsAlgClosed K]:IsAlgClosed (res K):=by
 refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
 have hs:f.Splits:=by
   obtain ⟨g,rfl, -,hg⟩:=lifts_and_natDegree_eq_and_monic
     (map_surjective _ residue_surjective f) hf
   exact (zmK hg).map _
 exact hs.exists_eval_eq_zero hi.degree_pos.ne'
lemma zty [IsAlgClosed K] {f:Polynomial (integers K)}
   (hf:f.Monic) (x:integers K) (hx:f.eval x∈ maximalIdeal _) :
   ∃ y,f.eval y= 0∧ y - x∈ maximalIdeal _:=by
 have hr:residue _ x∈ (f.map (residue _)).roots:=by
   rwa [mem_roots (hf.map _).ne_zero,Polynomial.IsRoot,eval_map_apply,
     IsLocalRing.residue_eq_zero_iff]
 rw [(zmK hf).roots_map_of_ne_zero (hf.map _).ne_zero,
   Multiset.mem_map] at hr
 obtain ⟨y,hy,e⟩:=hr
 exact ⟨y,(mem_roots hf.ne_zero).mp hy,
   (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub,e,sub_self])⟩
instance (priority:=100) [IsAlgClosed K]:HenselianLocalRing (integers K) where
 is_henselian _ hf x hx _:=zty hf x hx
lemma zyK {f:K →+* L} (hf:Isometry f) (hd:DenseRange f)
   (x:integers L) {ε:ℝ} (hε:0 < ε) : ∃ y,‖x - zcX f hf y‖ < ε:=by
 obtain ⟨y,hy⟩:=hd.exists_dist_lt (x:L) (lt_min hε zero_lt_one)
 have hy':y∈ integers K:=by
   rw [zfF,← hf.norm_map_of_map_zero (map_zero f)]
   rw [← dist_zero_left]
   apply (IsUltrametricDist.dist_triangle_max _ (x:L) _).trans
   rw [dist_zero_left]
   exact max_le x.prop (lt_min_iff.mp hy).2.le
 exact ⟨⟨y,hy'⟩,(by rw [← dist_eq_norm];exact (lt_min_iff.mp hy).1)⟩
lemma zvS {f:K →+* L} (hf:Isometry f) (hd:DenseRange f) :
   Function.Surjective (zgG f hf):=by
 intro x
 obtain ⟨x,rfl⟩:=residue_surjective x
 obtain ⟨y,hy⟩:=zyK hf hd x zero_lt_one
 exact ⟨residue _ y,(zhq.mpr hy).symm⟩
variable [NormedAlgebra K L]
lemma zkl (hd:DenseRange (algebraMap K L)) :
   Function.Surjective (algebraMap (res K) (res L)):=by
 rw [← zvJ]
 exact zvS _ hd
omit [IsUltrametricDist K] in
lemma exists_norm_eq (hd:DenseRange (algebraMap K L)) (x:L) :
   ∃ y:K,‖y‖ = ‖x‖ := by
 obtain rfl | hx:=eq_or_ne x 0
 · exact ⟨0,by simp⟩
 obtain ⟨y,hy⟩:=hd.exists_dist_lt x (norm_pos_iff.mpr hx)
 exact ⟨y,by
   rw [← dist_zero_left x] at hy ⊢
   rw [← norm_algebraMap' L,← dist_zero_left,
     IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne',max_eq_left hy.le]⟩
end Residue
section Discrete
open IsDiscreteValuationRing
variable {K:Type*} [NormedField K] [IsUltrametricDist K]
lemma zle {π:integers K}
   (hπ:π≠ 0) (hm:maximalIdeal (integers K)= Ideal.span {π}) :
   IsDiscreteValuationRing (integers K):=by
 refine ofHasUnitMulPowIrreducibleFactorization
   ⟨π,irreducible_of_span_eq_maximalIdeal _ hπ hm,fun {x} hx => ?_⟩
 have hlt : ‖π‖ < 1:=zaY.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
 have hf:FiniteMultiplicity π x:=by
   refine ⟨n,fun h => ?_⟩
   have hd:=dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
   rw [dvd_iff_norm_le,norm_pow] at hd
   exact hn.not_ge hd
 obtain ⟨c,hc,hnd⟩:=hf.exists_eq_pow_mul_and_not_dvd
 have hu:IsUnit c:=by
   rwa [← notMem_maximalIdeal,hm,Ideal.mem_span_singleton]
 exact ⟨_,hu.unit,hc.symm⟩
lemma zwn [IsDiscreteValuationRing (integers K)] {π:integers K}
   (hπ:Irreducible π) {x:K} (hx:x≠ 0) :
   ∃ n:ℤ,‖x‖ = ‖π‖ ^ n:=by
 obtain ⟨n,u,rfl⟩:=exists_units_eq_smul_zpow_of_irreducible hπ hx
 refine ⟨n,?_⟩
 change ‖(↑(u:integers K):K)* (π:K) ^ n‖ = _
 rw [norm_mul,norm_coe_unit,one_mul,norm_zpow]
 rfl
end Discrete
def jb (p:ℕ) (K:Type*) [NormedField K]:Prop :=
 ∀ x:K,x≠ 0 → ∃ n:ℤ,‖x‖ = (p:ℝ) ^ n
section jb
variable {p} {K L:Type*} [NormedField K] [NormedField L]
omit [Fact p.Prime] in
lemma jb.of_dense [NormedAlgebra K L] [IsUltrametricDist L]
   (h:jb p K) (hd:DenseRange (algebraMap K L)) :
   jb p L:=by
 intro x hx
 obtain ⟨y,hy⟩:=exists_norm_eq hd x
 rw [← hy]
 exact h y (norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr hx)))
variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (p K) in
lemma znJ:(p:integers K)≠ 0:=by
 rw [← norm_ne_zero_iff,zfl]
 have:=(Fact.out:p.Prime).pos
 positivity
lemma zgX :
   jb p K↔ maximalIdeal (integers K)= Ideal.span {(p:integers K)}:=by
 constructor
 · intro h
   refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (zlD p K))
   intro x hx
   rw [zkU,zfl]
   by_cases hx':(x:K)= 0
   · change ‖(x:K)‖≤ _
     rw [hx',norm_zero]
     positivity
   obtain ⟨n,hn : ‖x‖ = _⟩:=h x hx'
   have hp:1 < (p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_lt
   rw [zaY,hn,← zpow_zero (p:ℝ),zpow_lt_zpow_iff_right₀ hp] at hx
   rw [hn,← zpow_neg_one,zpow_le_zpow_iff_right₀ hp]
   omega
 · intro hm x hx
   have:=zle (znJ p K) hm
   obtain ⟨n,hn⟩:=zwn
     ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
   exact ⟨-n,by rw [hn,zfl,zpow_neg,inv_zpow]⟩
lemma jb.maximalIdeal_eq (h:jb p K) :
   maximalIdeal (integers K)= Ideal.span {(p:integers K)} :=
 zgX.mp h
lemma jb.dvr (h:jb p K) :
   IsDiscreteValuationRing (integers K) :=
 zle (znJ p K) h.maximalIdeal_eq
variable (p) in
lemma zAK:jb p ℚ_[p] :=
 zgX.mpr (PadicInt.maximalIdeal_eq_span_p ..)
lemma zsy [FiniteDimensional ℚ_[p] K]
   (he:Module.finrank (res ℚ_[p]) (res K)= Module.finrank ℚ_[p] K) :
   jb p K:=by
 rw [zgX,← zrw _ _ he,
   (zAK p).maximalIdeal_eq,Ideal.map_span,Set.image_singleton,map_natCast]
end jb
section Hensel
variable {R:Type*} [CommRing R] [IsLocalRing R]
open Polynomial
lemma zzX {f:R[X]} {x y:R} (hx:f.eval x= 0) (hy:f.eval y= 0)
   (he:residue _ x= residue _ y) (hu:IsUnit (f.derivative.eval x)):x= y :=
 eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
   ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub,he,sub_self])) hu
lemma zvQ {n:ℕ} (hn:IsUnit (n:R)) {x y:R}
   (hx:x ^ n= 1) (hy:y ^ n= 1) (he:residue _ x= residue _ y):x= y:=by
 have hn0:n≠ 0:=by rintro rfl;simp at hn
 have hu:IsUnit x:=IsUnit.of_pow_eq_one hx hn0
 exact zzX (f:=X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
   simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))
end Hensel
section Lift
variable {R:Type*} [CommRing R] [HenselianLocalRing R]
open Polynomial
lemma zuL {f:R[X]} (hf:f.Monic) (x:ResidueField R)
   (hx:aeval x f= 0) (hu:aeval x f.derivative≠ 0) :
   ∃ y:R,f.eval y= 0∧ residue _ y= x :=
 ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp
   (inferInstance:HenselianLocalRing R) f hf x hx hu
lemma zsf {n:ℕ} (hn:IsUnit (n:R)) (x:ResidueField R)
   (hx:x ^ n= 1) :
   ∃ y:R,y ^ n= 1∧ residue _ y= x:=by
 have hn0:n≠ 0:=by rintro rfl;simp at hn
 have hu:IsUnit x:=IsUnit.of_pow_eq_one hx hn0
 have h:=zuL (R:=R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
   (by simpa [derivative_X_pow] using
     ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
 simpa [sub_eq_zero] using h
end Lift
section Padic
variable {K:Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (K) in
lemma isUnit_natCast (n:ℕ):IsUnit (n:integers K)↔ ¬ p ∣ n:=by
 have:=zdV p K
 rw [← notMem_maximalIdeal,← IsLocalRing.residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero_iff _ p]
variable {p}
variable (p)
lemma ztg [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x:res K}
   (hx:x≠ 0) :
   ∃ n:ℕ,¬ p ∣ n∧ x ^ n= 1:=by
 let E:=IntermediateField.adjoin (res ℚ_[p]) {x}
 have:FiniteDimensional (res ℚ_[p]) E :=
   IntermediateField.adjoin.finiteDimensional
     (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
 have:Finite E:=Module.finite_of_finite (res ℚ_[p])
 let y:E:=⟨x,IntermediateField.mem_adjoin_simple_self _ x⟩
 have hy:y≠ 0:=fun h => hx (congrArg Subtype.val h)
 have hp:p ∣ Nat.card E:=by
   rw [Module.natCard_eq_pow_finrank (K:=res ℚ_[p]),zAQ]
   exact dvd_pow_self _ Module.finrank_pos.ne'
 refine ⟨Nat.card E - 1,fun hd => ?_,?_⟩
 · have:=Nat.dvd_sub hp hd
   rw [Nat.sub_sub_self Nat.card_pos] at this
   exact (Fact.out:p.Prime).not_dvd_one this
 · let:=Fintype.ofFinite E
   rw [Nat.card_eq_fintype_card]
   exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
lemma zwq [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
   {x:res K} (hx:x≠ 0) :
   ∃ (n:ℕ) (y:integers K),¬ p ∣ n∧ y ^ n= 1∧ residue _ y= x:=by
 obtain ⟨n,hn,he⟩:=ztg p hx
 obtain ⟨y,hy⟩:=zsf ((isUnit_natCast p K n).mpr hn) x he
 exact ⟨n,y,hn,hy⟩
instance:Algebra.IsAlgebraic (res ℚ_[p]) (res ℂ_[p]):=by
 constructor
 intro x
 obtain ⟨y,rfl⟩:=zkl (K:=zo p) (L:=ℂ_[p])
   UniformSpace.Completion.denseRange_coe x
 exact (Algebra.IsAlgebraic.isAlgebraic y).algHom
   (IsScalarTower.toAlgHom (res ℚ_[p]) (res (zo p)) (res ℂ_[p]))
end Padic
end Ztv.Arith.Local
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Local
open IntermediateField Filter
open scoped Topology
variable {p:ℕ} [Fact p.Prime]
section
variable (ι:zb →+* zo p)
def zdc:GQp p →* GQ :=
 letI:=ι.toAlgebra
 (AlgEquiv.restrictNormalHom zb).comp (AlgEquiv.restrictScalarsHom ℚ)
@[simp]
lemma zfY (g:GQp p) (x:zb):ι (zdc ι g x)= g (ι x) :=
 letI:=ι.toAlgebra
 AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) zb x
lemma zxk:Continuous (zdc ι):=by
 refine zkL.mpr fun x _ g => ?_
 filter_upwards [zeD (Algebra.IsAlgebraic.isAlgebraic (ι x)) g] with h hh
 apply ι.injective
 rwa [zfY,zfY]
scoped instance:Nonempty (zb →+* zo p) :=
 ⟨(IsAlgClosed.lift (R:=ℚ)).toRingHom⟩
variable (p)
def zjZ:GQ →* ℤ_[p]ˣ :=
 (cyclotomicCharacter zb p).comp (MulSemiringAction.toRingAut _ _)
variable {p}
@[simp]
lemma zpJ (g:GQp p):zjZ p (zdc ι g)= cyc p g :=
 zsK p ι (MulSemiringAction.toRingAut _ _ (zdc ι g))
   (MulSemiringAction.toRingAut _ _ g) (zfY ι g)
end
scoped instance (p:Nat.Primes):Fact (p:ℕ).Prime:=⟨p.2⟩
end Ztv.Arith.Local
end
end
end
section
section
noncomputable section
namespace Ztv
open Complex
open scoped Real
def qB (n:ℕ):AddChar (ZMod n) zb :=
 if h:n= 0 then 1 else
   have:NeZero n:=⟨h⟩
   { toFun:=fun a => ⟨ZMod.stdAddChar a,by
       change IsIntegral ℚ _
       apply IsIntegral.of_pow (NeZero.pos n)
       rw [← AddChar.map_nsmul_eq_pow]
       simp [isIntegral_one]⟩
     map_zero_eq_one':=Subtype.ext ZMod.stdAddChar.map_zero_eq_one
     map_add_eq_mul':=fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b)}
def jF (n:ℕ):zb:=qB n 1
@[simp] lemma zHP (n:ℕ):qB n 1= jF n:=rfl
lemma ziz {n:ℕ} [NeZero n] (a:ZMod n) :
   (qB n a:ℂ)= ZMod.stdAddChar a:=by
 rw [qB,dif_neg (NeZero.ne n)]
 rfl
lemma zts (n:ℕ) (a:ℤ) :
   (qB n (a:ZMod n):ℂ)= exp (2* π* I* a / n):=by
 by_cases h:n= 0
 · subst n
   simp [qB]
 · have:NeZero n:=⟨h⟩
   rw [ziz,ZMod.stdAddChar_coe]
lemma ziA (n:ℕ) :
   (jF n:ℂ)= exp (2* π* I / n):=by
 simpa using zts n 1
lemma zeE (n:ℕ) [NeZero n] :
   IsPrimitiveRoot (jF n) n:=by
 refine IsPrimitiveRoot.of_map_of_injective ?_ zb.val.injective
 change IsPrimitiveRoot (jF n:ℂ) n
 rw [ziA]
 exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)
lemma zlw (n:ℕ) [NeZero n]:Function.Injective (qB n):=by
 intro x y h
 apply ZMod.injective_stdAddChar
 rw [← ziz,← ziz,h]
lemma zmm (n a:ℕ) :
   qB n (a:ZMod n)= jF n ^ a:=by
 simpa using (qB n).map_nsmul_eq_pow a 1
@[simp] lemma zwQ {n:ℕ} (a:ZMod n):qB n a≠ 0:=by
 intro h
 simpa [h] using (qB n).map_add_eq_mul a (-a)
@[simp] lemma zGv (n:ℕ):jF n≠ 0:=zwQ _
@[simp] lemma zox {n:ℕ} (a:ZMod n):qB n a ^ n= 1:=by
 rw [← AddChar.map_nsmul_eq_pow]
 simp
@[simp] lemma zHQ (n:ℕ):jF n ^ n= 1:=zox _
lemma zmn {n m:ℕ} [NeZero n] (h:m ∣ n) :
   jF n ^ (n / m)= jF m:=by
 apply Subtype.ext
 change (jF n:ℂ) ^ (n / m)= _
 rw [ziA,ziA,← Complex.exp_nat_mul,Nat.cast_div h]
 have hn:(n:ℂ)≠ 0:=by exact_mod_cast NeZero.ne n
 congr 1
 field_simp
 exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)
lemma zwR {n m:ℕ} [NeZero n] (h:m ∣ n) (a:ZMod n) :
   qB n a ^ (n / m)= qB m (a.cast:ZMod m):=by
 rw [← ZMod.natCast_zmod_val a,ZMod.cast_natCast h,
   zmm,pow_right_comm,zmn h,zmm]
def ji (n:ℕ):GQ →* (ZMod n)ˣ :=
 if h:n= 0 then 1 else
   have:NeZero n:=⟨h⟩
   (modularCyclotomicCharacter zb (zeE n).card_rootsOfUnity).comp
     (MulSemiringAction.toRingAut GQ zb)
lemma zop (n:ℕ) [NeZero n] (σ:GQ) :
   ji n σ =
     modularCyclotomicCharacter zb (zeE n).card_rootsOfUnity
       σ.toRingEquiv:=by
 rw [ji,dif_neg (NeZero.ne n)]
 rfl
lemma zoV (σ:GQ) {n:ℕ} [NeZero n] {z:zb} (hz:z ^ n= 1) :
   σ z= z ^ (ji n σ).val.val:=by
 rw [zop]
 exact modularCyclotomicCharacter.spec zb
   (zeE n).card_rootsOfUnity σ.toRingEquiv
   (rootsOfUnity.mkOfPowEq z hz).property
lemma zAl (σ:GQ) {n:ℕ} (a:ZMod n) :
   σ (qB n a)= qB n ((ji n σ).val* a):=by
 by_cases h:n= 0
 · subst n
   simp [qB]
 · have:NeZero n:=⟨h⟩
   rw [zoV _ (zox _),← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
     ZMod.natCast_zmod_val]
lemma zfC (σ:GQ) (n:ℕ) :
   σ (jF n)= qB n (ji n σ).val:=by
 simpa using zAl σ (1:ZMod n)
lemma zAR {n m:ℕ} [NeZero n] (h:m ∣ n) (σ:GQ) :
   ((ji n σ).val.cast:ZMod m)= (ji m σ).val:=by
 have:NeZero m:=⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
 apply zlw
 rw [← zwR h,← zfC,← zfC,← map_pow,zmn h]
lemma zsr (n:ℕ):IsLocallyConstant (ji n):=by
 rw [IsLocallyConstant.iff_eventually_eq]
 intro σ
 by_cases h:n= 0
 · subst n
   simp [ji]
 have:NeZero n:=⟨h⟩
 filter_upwards [zeD
   (Algebra.IsAlgebraic.isAlgebraic (jF n)) σ] with τ hτ
 exact Units.ext (zlw _ (by rwa [← zfC,← zfC]))
end Ztv
end
end
end
section
section
namespace Ztv.Arith.Local
lemma zxQ (p:ℕ) [Fact p.Prime] (g:GQ) (n:ℕ) :
   PadicInt.toZModPow n (zjZ p g).val= (ji (p^n) g).val:=by
 rw [zop]
 exact cyclotomicCharacter.toZModPow ..
end Ztv.Arith.Local
end
end
section
section
namespace IsPrimitiveRoot
open Polynomial
variable {K L:Type*} [NormedField K] [NormedField L] [IsUltrametricDist L] {ζ η:L}
variable {p n:ℕ} [hp:Fact p.Prime]
omit [IsUltrametricDist L] in
lemma zBr (h:IsPrimitiveRoot ζ n) (hn:n≠ 0) : ‖ζ‖ = 1:=by
 apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
 rw [← norm_pow,h.pow_eq_one,one_pow,norm_one]
lemma zmp [NeZero n] (h:IsPrimitiveRoot ζ n) (hη:η ^ n= 1) :
   ‖η - 1‖≤ ‖ζ - 1‖ := by
 obtain ⟨i,_,rfl⟩:=h.eq_pow_of_pow_eq_one hη
 rw [← geom_sum_mul,norm_mul]
 exact mul_le_of_le_one_left (norm_nonneg _)
   (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
     (fun j _ => by rw [norm_pow,h.zBr (NeZero.ne _),one_pow]))
lemma zsY (h:IsPrimitiveRoot ζ (p ^ (n+1))) :
   ‖ζ - 1‖ ^ Nat.totient (p ^ (n+1)) = ‖(p:L)‖ := by
 classical
 rw [← eval_one_cyclotomic_prime_pow n,cyclotomic_eq_prod_X_sub_primitiveRoots h,
   eval_prod,norm_prod,← h.card_primitiveRoots,← Finset.prod_const]
 refine Finset.prod_congr rfl fun η hη => ?_
 rw [eval_sub,eval_X,eval_C,norm_sub_rev 1]
 have hη':=isPrimitiveRoot_of_mem_primitiveRoots hη
 exact le_antisymm (hη'.zmp h.pow_eq_one) (h.zmp hη'.pow_eq_one)
end IsPrimitiveRoot
namespace Ztv.zaD
open Polynomial
variable {K L:Type*} [NormedField K] [NormedField L] [IsUltrametricDist L]
variable [NormedAlgebra K L]
variable {q:ℝ} (hq:1 < q)
 (hd : ∀ x:K,x≠ 0 → ∃ m:ℤ,‖x‖ = q ^ m)
include hq hd
lemma zvt {x y:K} (h : ‖x‖ < ‖y‖) :
   ‖x‖ * q≤ ‖y‖ := by
 rcases eq_or_ne x 0 with rfl | hx
 · simp
 obtain ⟨a,ha⟩:=hd x hx
 obtain ⟨b,hb⟩:=hd y (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
 rw [ha,hb] at h ⊢
 rw [← zpow_add_one₀ (zero_lt_one.trans hq).ne',zpow_le_zpow_iff_right₀ hq]
 exact (zpow_lt_zpow_iff_right₀ hq).mp h
variable {π:L} {d:ℕ} (hd₀:0 < d) (he : ‖π‖^d= q⁻¹)
include hd₀ he
omit hd [IsUltrametricDist L] in
private lemma size (i:ℕ) (hi:i < d) :
   0 < ‖π‖∧ ‖π‖ < 1∧ q⁻¹ < ‖π‖ ^ i:=by
 have hπ₀:0 < ‖π‖ := by
   apply lt_of_le_of_ne (norm_nonneg _)
   intro h
   apply (inv_pos.mpr (zero_lt_one.trans hq)).ne
   rw [← he,← h,zero_pow hd₀.ne']
 have hπ₁ : ‖π‖ < 1:=by
   by_contra! h
   exact (inv_lt_one_of_one_lt₀ hq).not_ge (he ▸ one_le_pow₀ h)
 exact ⟨hπ₀,hπ₁,he ▸ pow_lt_pow_right_of_lt_one₀ hπ₀ hπ₁ hi⟩
omit [NormedAlgebra K L] [IsUltrametricDist L] in
private lemma zrf (x y:K) (hx:x≠ 0)
   {i j:ℕ} (hij:i < j) (hj:j < d) :
   ‖x‖ * ‖π‖^i≠ ‖y‖ * ‖π‖^j:=by
 obtain ⟨h₀,h₁,h₂⟩:=size hq hd₀ he j hj
 rcases lt_or_ge ‖x‖ ‖y‖ with h | h
 · refine ne_of_lt ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h₀.le h₁.le)).trans_lt ?_)
   refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h₂ ((norm_nonneg _).trans_lt h))
   rw [← div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans hq)]
   exact zvt hq hd h
 · exact ne_of_gt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h
     (pow_lt_pow_right_of_lt_one₀ h₀ h₁ hij) (pow_nonneg h₀.le _) (norm_pos_iff.mpr hx))
lemma zsG (f:K[X]) (hf:f.natDegree < d) (i:ℕ) :
   ‖f.coeff i‖ * ‖π‖^i≤ ‖aeval π f‖ := by
 rcases eq_or_ne (f.coeff i) 0 with hi | hi
 · simp [hi]
 have hii:=mem_support_iff.mpr hi
 rw [aeval_def,eval₂_eq_sum,sum_def,
   IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i,hii⟩]
 · simp_rw [norm_mul,norm_algebraMap',norm_pow]
   exact Finset.le_sup' (f:=fun j => ‖f.coeff j‖ * ‖π‖^j) hii
 · intro j hj k hk hjk
   simp only [norm_mul,norm_algebraMap',norm_pow]
   rcases hjk.lt_or_gt with h|h
   · exact zrf hq hd hd₀ he _ _ (mem_support_iff.mp hj) h
       ((le_natDegree_of_mem_supp k hk).trans_lt hf)
   · exact (zrf hq hd hd₀ he _ _ (mem_support_iff.mp hk) h
       ((le_natDegree_of_mem_supp j hj).trans_lt hf)).symm
lemma zzs (f:K[X]) (hf:f.natDegree < d) (i:ℕ) (hi:f.coeff i≠ 0) :
   ‖f.coeff i‖ < ‖aeval π f‖ * q:=by
 have hii:=(le_natDegree_of_mem_supp i (mem_support_iff.mpr hi)).trans_lt hf
 rw [← div_lt_iff₀ (zero_lt_one.trans hq),div_eq_mul_inv]
 exact (mul_lt_mul_of_pos_left (size hq hd₀ he i hii).2.2 (norm_pos_iff.mpr hi)).trans_le
   (zsG hq hd hd₀ he f hf i)
end Ztv.zaD
namespace IsPrimitiveRoot
open Ztv.zaD Polynomial
variable {K L:Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
variable [IsUltrametricDist K] [IsUltrametricDist L]
private lemma ztX (g:K[X]) (i:ℕ) :
   ∃ j,‖(taylor (-1) g).coeff i‖≤ ‖g.coeff j‖ := by
 rw [taylor_coeff,eval_eq_sum_range]
 obtain ⟨j,_,hj⟩:=IsUltrametricDist.exists_norm_finsetSum_le
   (Finset.range ((hasseDeriv i g).natDegree+ 1))
   (fun j => (hasseDeriv i g).coeff j* (-1)^j)
 rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,hasseDeriv_coeff,norm_mul] at hj
 exact ⟨_,hj.trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))⟩
variable {p n:ℕ} [hp:Fact p.Prime]
variable {ζ:L} (h:IsPrimitiveRoot ζ (p^(n+1)))
 (hpn : ‖(p:K)‖ = (p:ℝ)⁻¹)
 (hd : ∀ x:K,x≠ 0 → ∃ m:ℤ,‖x‖ = (p:ℝ)^m)
include h hpn hd
lemma zuy (f:K[X]) (hf:f.natDegree < Nat.totient (p^(n+1)))
   (i:ℕ) (hi:f.coeff i≠ 0) :
   ‖f.coeff i‖ < ‖aeval ζ f‖ * p:=by
 obtain ⟨j,hj⟩:=ztX (taylor 1 f) i
 simp only [taylor_taylor,neg_add_cancel,taylor_zero] at hj
 have e : ‖ζ - 1‖^Nat.totient (p^(n+1))= (p:ℝ)⁻¹:=by
   rw [h.zsY,← map_natCast (algebraMap K L),norm_algebraMap',hpn]
 refine hj.trans_lt ?_
 have ht:=zzs (by exact_mod_cast hp.1.one_lt) hd
   (Nat.totient_pos.mpr (pow_pos hp.1.pos _)) e (taylor 1 f) (by rwa [natDegree_taylor]) j
   (norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le hj))
 simpa [taylor_apply,aeval_comp] using ht
omit [IsUltrametricDist K] [IsUltrametricDist L] hpn hd in
private lemma zBS:aeval ζ (cyclotomic (p^(n+1)) K)= 0:=by
 rw [aeval_def,← eval_map,map_cyclotomic]
 exact h.isRoot_cyclotomic (pow_pos hp.1.pos _)
lemma znS:minpoly K ζ= cyclotomic (p^(n+1)) K:=by
 have he:=zBS (K:=K) h
 have hm:=cyclotomic.monic (p^(n+1)) K
 have hm':=minpoly.monic (show IsIntegral K ζ from ⟨_,hm,he⟩)
 refine (eq_of_monic_of_dvd_of_natDegree_le hm' hm (minpoly.dvd _ _ he) ?_).symm
 rw [natDegree_cyclotomic]
 by_contra! hb
 have:=h.zuy hpn hd _ hb _ (hm'.coeff_natDegree ▸ one_ne_zero)
 simp [hm'.coeff_natDegree,minpoly.aeval] at this
 exact this.not_ge zero_le_one
open IntermediateField
variable [FiniteDimensional K L]
end IsPrimitiveRoot
end
end
section
section
noncomputable section
namespace Ztv.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable (p:ℕ) [Fact p.Prime]
lemma zlp {F:Type*} [NormedField F]
   [IsUltrametricDist F] [NormedAlgebra F (zo p)] (g:GQp p)
   (h : ∀ x:F,g (algebraMap F (zo p) x)= algebraMap F (zo p) x)
   (x:res F) :
   g • algebraMap (res F) (res (zo p)) x =
     algebraMap (res F) (res (zo p)) x:=by
 obtain ⟨x,rfl⟩:=residue_surjective x
 rw [ResidueField.algebraMap_residue,← ResidueField.residue_smul]
 exact congrArg (residue _) (Subtype.ext (h x))
abbrev zpe:=Gal((res (zo p))/(res ℚ_[p]))
def zcp:GQp p →* zpe p where
 toFun g :=
   { MulSemiringAction.toRingEquiv _ _ g with
     commutes':=zlp p g (g.commutes)}
 map_one':=AlgEquiv.ext (fun x => one_smul (GQp p) x)
 map_mul' g h:=AlgEquiv.ext (mul_smul g h)
lemma zsm:Continuous (zcp p) :=
 zkL.mpr fun x _ g => zlg g x
lemma zvG:(zcp p).ker= inertia p:=by
 ext g
 rw [MonoidHom.mem_ker,AlgEquiv.ext_iff,mem_inertia]
 rfl
scoped instance:T2Space (zpe p):=krullTopology_t2
scoped instance:IsAlgClosure (res ℚ_[p]) (res (zo p)) :=
 ⟨inferInstance,inferInstance⟩
scoped instance:IsGalois (res ℚ_[p]) (res (zo p)):=⟨⟩
variable {p}
variable (F:IntermediateField ℚ_[p] (zo p))
def zcq:IntermediateField (res ℚ_[p]) (res (zo p)) :=
 (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (zo p))).fieldRange
lemma zmi {x:res (zo p)} :
   x∈ zcq F↔ ∃ y,algebraMap (res F) (res (zo p)) y= x :=
 Iff.rfl
def zvP:res F ≃ₐ[res ℚ_[p]] zcq F :=
 AlgHom.equivFieldRange _
lemma zkj :
   zcq F= fixedField (F.fixingSubgroup.map (zcp p)):=by
 apply le_antisymm
 · rintro x ⟨y,rfl⟩
   refine (mem_fixedField_iff ..).mpr ?_
   rintro _ ⟨g,hg,rfl⟩
   exact zlp p g
     (fun z:F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
 · intro x hx
   obtain rfl | h0:=eq_or_ne x 0
   · exact zero_mem _
   obtain ⟨n,y,hn,hy,rfl⟩:=zwq p h0
   have hF:(y:zo p)∈ F:=by
     rw [← InfiniteGalois.fixedField_fixingSubgroup F,mem_fixedField_iff]
     intro g hg
     suffices g • y= y from congrArg Subtype.val this
     apply zvQ ((isUnit_natCast p _ n).mpr hn) _ hy
     · rw [ResidueField.residue_smul]
       exact (mem_fixedField_iff ..).mp hx _ ⟨g,hg,rfl⟩
     · rw [← smul_pow',hy,smul_one]
   let z:integers F:=⟨⟨y,hF⟩,y.prop⟩
   exact (zmi _).mpr ⟨residue _ z,ResidueField.algebraMap_residue ..⟩
lemma zkc :
   F.fixingSubgroup.map (zcp p)= (zcq F).fixingSubgroup:=by
 rw [zkj]
 exact (InfiniteGalois.fixingSubgroup_fixedField
   ⟨_,((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (zsm p)).isClosed⟩).symm
lemma zkS :
   Module.finrank (res ℚ_[p]) (zcq F) =
     Module.finrank (res ℚ_[p]) (res F) :=
 (zvP F).symm.toLinearEquiv.finrank_eq
variable (p) in
@[simp]
lemma zwM :
   zcq (⊥ : IntermediateField ℚ_[p] (zo p)) = ⊥ := by
 rw [← IntermediateField.finrank_eq_one_iff,zkS]
 exact le_antisymm
   ((zyb ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
   Module.finrank_pos
variable (p) in
lemma zsw:Function.Surjective (zcp p):=by
 intro σ
 obtain ⟨g, -,hg⟩:σ∈ (⊤ : Subgroup (GQp p)).map (zcp p):=by
   rw [← fixingSubgroup_bot,zkc,zwM,fixingSubgroup_bot]
   trivial
 exact ⟨g,hg⟩
lemma zry :
   (F.fixingSubgroup ⊔ inertia p).index= Module.finrank (res ℚ_[p]) (res F):=by
 rw [← zvG,← Subgroup.comap_map_eq,
   Subgroup.index_comap_of_surjective _ (zsw p),
   zkc,← finrank_eq_fixingSubgroup_index,zkS]
variable (K:IntermediateField ℚ ℂ) (ι:zb →+* zo p)
variable {K ι}
variable {ι':zb →+* zo p}
section BaseChange
variable {L:IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
 {g:GQp p} {σ:GK K}
end BaseChange
lemma zAC {G:Type*} [Group G] (H N:Subgroup G) [N.Normal] :
   H.relIndex N= H.relIndex (H ⊔ N):=by
 rw [sup_comm]
 let f:=Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N≤ N ⊔ H from le_sup_left)
 refine Nat.card_eq_of_bijective f ⟨f.injective,?_⟩
 rintro ⟨⟨x,hx⟩⟩
 obtain ⟨y,hy,z,hz,rfl⟩:=Subgroup.mem_sup_of_normal_left.mp hx
 refine ⟨QuotientGroup.mk (⟨y,hy⟩:N),?_⟩
 apply QuotientGroup.eq.mpr
 change y⁻¹* (y* z)∈ H
 simpa using hz
lemma zrM :
   F.fixingSubgroup.relIndex (inertia p)* Module.finrank (res ℚ_[p]) (res F) =
     Module.finrank ℚ_[p] F:=by
 rw [zAC,← zry,
   Subgroup.relIndex_mul_index le_sup_left,finrank_eq_fixingSubgroup_index]
section
variable (K) [NumberField K] (ι)
variable {K} {L:IntermediateField ℚ ℂ} [NumberField L]
end
open NumberField
variable (p K) [NumberField K]
end Ztv.Arith.Local
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable {p:ℕ} [Fact p.Prime]
namespace zaH
variable {g:GQp p} {q:ℕ}
end zaH
section Norm
variable {K:Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]
end Norm
section
variable {K:Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
 [Algebra.IsAlgebraic ℚ_[p] K]
end
variable {F:IntermediateField ℚ_[p] (zo p)}
lemma zAs :
   F≤ qT p↔ inertia p≤ F.fixingSubgroup :=
 IntermediateField.le_iff_le ..
lemma zss [FiniteDimensional ℚ_[p] F] :
   F≤ qT p↔ Module.finrank (res ℚ_[p]) (res F)= Module.finrank ℚ_[p] F:=by
 rw [zAs,← Subgroup.relIndex_eq_one,← zrM,
   eq_comm (b:=_ * _),mul_eq_right₀ Module.finrank_pos.ne']
variable (p) in
lemma zif:jb p (qT p):=by
 intro x hx
 let F:=ℚ_[p]⟮(x:zo p)⟯
 have le:F≤ qT p:=adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
 have:FiniteDimensional ℚ_[p] F :=
   adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
 have h:=zsy (zss.mp le)
 let y:F:=⟨x,mem_adjoin_simple_self ℚ_[p] (x:zo p)⟩
 change ∃ n:ℤ,‖y‖ = _
 exact h y (fun he => hx (Subtype.ext (congrArg (fun z:F => z.val) he)))
variable (p)
lemma ztM :
   Function.Surjective (algebraMap (res (qT p)) (res (zo p))):=by
 intro x
 apply (zmi _).mp
 rw [zkj,zhj,mem_fixedField_iff]
 rintro _ ⟨g,hg,rfl⟩
 exact mem_inertia.mp hg x
instance:IsAlgClosed (res (qT p)) :=
 IsAlgClosed.of_ringEquiv _ _
   (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective,ztM p⟩).symm
instance:IsAlgClosed (res (zdr p)) :=
 IsAlgClosed.of_ringEquiv _ _
   (RingEquiv.ofBijective (algebraMap (res (qT p)) (res (zdr p)))
     ⟨(algebraMap (res (qT p)) (res (zdr p))).injective,
     zkl (zkM (qT p))⟩)
instance:IsDiscreteValuationRing (integers (qT p)) :=
 (zif p).dvr
lemma zsx:jb p (zdr p) :=
 (zif p).of_dense (zkM _)
instance:IsDiscreteValuationRing (integers (zdr p)) :=
 (zsx p).dvr
variable {p} {q:ℕ} {g:GQp p}
end Ztv.Arith.Local
end
end
end
section
section
noncomputable section
namespace Ztv.Arith.Local
open IntermediateField Filter
open scoped Topology
variable {p:ℕ} [Fact p.Prime]
section Split
variable (K:Type*) [Field K] [NumberField K]
variable {K}
end Split
section Split
variable (K:IntermediateField ℚ ℂ) [NumberField K]
variable {K}
end Split
lemma zvq (n:ℕ):Continuous (ji n) :=
 (zsr n).continuous
lemma zzp {n:ℕ} [NeZero n] {z:zb} (hz:IsPrimitiveRoot z n)
   (σ:GQ) (u:(ZMod n)ˣ) :
   ji n σ= u↔ σ z= z ^ u.val.val:=by
 rw [zoV σ hz.pow_eq_one]
 refine ⟨fun h => by rw [h],fun h => ?_⟩
 exact Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
lemma zrO {n:ℕ} {x y:zo p}
   (hx:IsPrimitiveRoot x (p ^ n)) (hy:IsPrimitiveRoot y (p ^ n)) :
   ∃ g∈ inertia p,g x= y:=by
 cases n with
 | zero =>
     have hx':x= 1:=by simpa using hx.pow_eq_one
     have hy':y= 1:=by simpa using hy.pow_eq_one
     exact ⟨1,one_mem _,hx'.trans hy'.symm⟩
 | succ n =>
     have hn:=norm_p p (qT p)
     have hd:=zif p
     have h:IsConjRoot (qT p) y x :=
       (hy.znS hn hd).trans (hx.znS hn hd).symm
     obtain ⟨g,hg⟩:=h.exists_algEquiv
     refine ⟨g.restrictScalars ℚ_[p],?_,hg⟩
     rw [← zhj,IntermediateField.mem_fixingSubgroup_iff]
     exact fun z hz => g.commutes ⟨z,hz⟩
variable (ι:zb →+* zo p)
lemma zsk (n:ℕ) (u:(ZMod (p ^ n))ˣ) :
   ∃ g∈ inertia p,ji (p ^ n) (zdc ι g)= u:=by
 have hz:=zeE (p ^ n)
 have hz':=hz.map_of_injective ι.injective
 obtain ⟨g,hg,he⟩:=zrO hz'
   (hz'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
 refine ⟨g,hg,(zzp hz ..).mpr (ι.injective ?_)⟩
 rw [zfY,he,map_pow]
instance zFL:CompactSpace (inertia p) :=
 isCompact_iff_compactSpace.mp (zmf p).isCompact
variable (p)
lemma zsJ (u:ℤ_[p]ˣ) :
   ∃ g∈ inertia p,cyc p g= u:=by
 let i:zb →+* zo p:=Classical.arbitrary _
 let s (n:ℕ) :=
   {g:inertia p | (ji (p ^ n) (zdc i g)).val= PadicInt.toZModPow n u.val}
 have hc (n:ℕ):IsClosed (s n) :=
   isClosed_eq (Units.continuous_val.comp
     ((zvq _).comp ((zxk i).comp continuous_subtype_val))) continuous_const
 have hd (n:ℕ):s (n+ 1)⊆ s n:=by
   intro g hg
   simp only [s,Set.mem_ofPred] at hg ⊢
   rw [← zAR (pow_dvd_pow p (Nat.le_succ n)),hg,
     PadicInt.cast_toZModPow _ _ (Nat.le_succ n)]
 have hne (n:ℕ):(s n).Nonempty:=by
   obtain ⟨g,hg,he⟩:=zsk i n
     (Units.map (PadicInt.toZModPow n).toMonoidHom u)
   exact ⟨⟨g,hg⟩,congrArg Units.val he⟩
 obtain ⟨g,hg⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
   s hd hne (hc 0).isCompact hc
 refine ⟨g,g.prop,Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)⟩
 rw [← zpJ i,zxQ]
 exact Set.mem_iInter.mp hg n
lemma zxR:Function.Surjective (cyc p):=by
 intro u
 obtain ⟨g,_,h⟩:=zsJ p u
 exact ⟨g,h⟩
lemma zxl:Function.Surjective (zjZ p):=by
 intro u
 obtain ⟨g,rfl⟩:=zxR p u
 exact ⟨_,zpJ (Classical.arbitrary _) g⟩
variable {p}
namespace zaH
variable {q:ℕ} {g:GQp p} {n:ℕ}
variable {ℓ:ℕ} [Fact ℓ.Prime]
end zaH
variable {ι} {K:IntermediateField ℚ ℂ}
namespace zBE
variable {σ:GK K} {n:ℕ}
variable {ℓ:ℕ} [Fact ℓ.Prime]
end zBE
end Ztv.Arith.Local
end
end
end
section
section
namespace Ztv.ze
abbrev U (S:Finset ℂ):Set ℂ:=(S:Set ℂ)ᶜ
@[simp] lemma zJx {S:Finset ℂ} {z:ℂ}:z∈ U S↔ z ∉ S:=Iff.rfl
lemma zDO (S:Finset ℂ):IsOpen (U S):=S.finite_toSet.isClosed.isOpen_compl
end Ztv.ze
end
end
section
section
noncomputable section
namespace Ztv.ze
open Polynomial
structure Line (k:Type) [Field k] where
 d:k[X]
 ne:d≠ 0
variable {k:Type} [Field k]
namespace Line
variable (L:Line k)
def R:Type:=Localization.Away L.d
instance:CommRing L.R:=inferInstanceAs (CommRing (Localization.Away L.d))
instance:Algebra k L.R:=inferInstanceAs (Algebra k (Localization.Away L.d))
instance:Algebra k[X] L.R:=inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance:IsScalarTower k k[X] L.R:=inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
instance:IsLocalization.Away L.d L.R :=
 inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
instance:IsDomain L.R :=
 IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
lemma injective:Function.Injective (algebraMap k[X] L.R) :=
 IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
lemma zaP:IsUnit (algebraMap k[X] L.R L.d) :=
 IsLocalization.Away.algebraMap_isUnit L.d
instance:IsPrincipalIdealRing L.R:=by
 constructor
 intro I
 rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
 infer_instance
def t:L.R:=algebraMap k[X] L.R X
variable {M:Type*} [CommRing M] (ι:k →+* M)
def eval (z:M) (hz:IsUnit (L.d.eval₂ ι z)):Sol ι L.R :=
 ⟨IsLocalization.Away.lift L.d (g:=eval₂RingHom ι z) hz,fun r => by
   erw [IsScalarTower.algebraMap_apply k k[X] L.R,IsLocalization.Away.lift_eq]
   simp⟩
@[simp] lemma zas (z:M) (hz):L.eval ι z hz L.t= z:=by
 change (IsLocalization.Away.lift L.d (g:=eval₂RingHom ι z) hz:L.R →+* M) (algebraMap _ _ X)= z
 erw [IsLocalization.Away.lift_eq]
 simp
variable {ι}
lemma jo (p:Sol ι L.R) (f:k[X]) :
   p (algebraMap _ _ f)= f.eval₂ ι (p L.t):=by
 have h:p.toRingHom.comp (algebraMap k[X] L.R)= eval₂RingHom ι (p L.t):=by
   apply Polynomial.ringHom_ext
   · intro r
     rw [RingHom.comp_apply,← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
     simp
   · simp [t]
 exact DFunLike.congr_fun h f
lemma zaM {p q:Sol ι L.R} (h:p L.t= q L.t):p= q:=by
 have H:p.toRingHom= q.toRingHom:=by
   apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
   apply DFunLike.ext
   intro f
   simp only [RingHom.coe_comp,Function.comp_apply,Sol.coe_toRingHom]
   rw [L.jo,L.jo,h]
 have:=DFunLike.congr_fun H
 exact Sol.ext this
lemma qY (p:Sol ι L.R):IsUnit (L.d.eval₂ ι (p L.t)):=by
 rw [← L.jo]
 exact L.zaP.map p
def zN (ι:k →+* ℂ):Finset ℂ :=
 (L.d.map ι).roots.toFinset
lemma zcG (ι:k →+* ℂ) (z:ℂ):z∈ L.zN ι↔ L.d.eval₂ ι z= 0:=by
 simp [zN,mem_roots (Polynomial.map_ne_zero L.ne),IsRoot,eval_map]
def map {K:Type} [Field K] (ι:k →+* K):Line K :=
 ⟨L.d.map ι,Polynomial.map_ne_zero L.ne⟩
end Line
structure Cover (L:Line k) where
 carrier:Type
 [ring:CommRing carrier]
 [alg:Algebra L.R carrier]
 [poly:Algebra k[X] carrier]
 [base:Algebra k carrier]
 [towerPoly:IsScalarTower k[X] L.R carrier]
 [tower:IsScalarTower k L.R carrier]
 [finite:Module.Finite L.R carrier]
 [etale:Algebra.Etale L.R carrier]
namespace Cover
variable {L:Line k}
instance:type_of% @ring := @ring
instance:type_of% @alg := @alg
instance:type_of% @poly := @poly
instance:type_of% @base := @base
instance:type_of% @towerPoly := @towerPoly
instance:type_of% @tower := @tower
instance:type_of% @finite := @finite
instance:type_of% @etale := @etale
instance:CoeSort (Cover L) Type:=⟨carrier⟩
variable (A:Cover L)
instance:IsScalarTower k k[X] A :=
 .of_algebraMap_eq fun a => by
   rw [IsScalarTower.algebraMap_apply k L.R A,
     IsScalarTower.algebraMap_apply k k[X] L.R,
     ← IsScalarTower.algebraMap_apply]
instance:Module.Free L.R A:=by infer_instance
def deg:ℕ:=Module.finrank L.R A
def basis:Module.Basis (Fin A.deg) L.R A:=Module.finBasis _ _
def t:A:=algebraMap L.R A L.t
lemma zat:A.t= algebraMap k[X] A X :=
 (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M:Type*} [CommRing M]
abbrev Pt (ι:k →+* M):=Sol ι A
def z {ι:k →+* M} (p:A.Pt ι):M:=p A.t
abbrev Fiber (ι:k →+* M) (z₀:M):={p:A.Pt ι // A.z p= z₀}
def res {ι:k →+* M} (p:A.Pt ι):Sol ι L.R :=
 p.comp (IsScalarTower.toAlgHom k L.R A)
lemma qY {ι:k →+* M} (p:A.Pt ι) :
   IsUnit (L.d.eval₂ ι (A.z p)):=L.qY (A.res p)
lemma zyG {ι:k →+* ℂ} (p:A.Pt ι) :
   A.z p ∉ L.zN ι :=
 mt (L.zcG ..).mp (A.qY p).ne_zero
lemma zHE [TopologicalSpace M] (ι:k →+* M) :
   Continuous (A.z (ι:=ι)):=Sol.continuous_apply _
variable {A} {B:Cover L}
def pull (f:A →ₐ[L.R] B) {ι:k →+* M} (p:B.Pt ι):A.Pt ι :=
 p.comp (f.restrictScalars k)
@[simp] lemma zIv (f:A →ₐ[L.R] B) {ι:k →+* M} (p:B.Pt ι) (a:A) :
   pull f p a= p (f a):=rfl
@[simp] lemma zgJ (f:A →ₐ[L.R] B) {ι:k →+* M} (p:B.Pt ι) :
   A.z (pull f p)= B.z p:=by simp [z,t]
def zES (L:Line k) (A:Type) [CommRing A] [Algebra L.R A]
   [Module.Finite L.R A] [Algebra.Etale L.R A]:Cover L:=by
 letI:=Algebra.compHom A (algebraMap k L.R)
 letI:=Algebra.compHom A (algebraMap k[X] L.R)
 exact {
   carrier:=A
   tower := .of_algebraMap_eq fun _ => rfl
   towerPoly := .of_algebraMap_eq fun _ => rfl}
variable (A) {ι:k →+* M}
def fiberEquiv (z:M) (hz:IsUnit (L.d.eval₂ ι z)) :
   A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
 toFun p:=⟨p.val.toRingHom,fun r => by
   have e:A.res p.val= L.eval ι z hz:=L.zaM (p.2.trans (L.zas ..).symm)
   have:=DFunLike.congr_fun e r
   exact this⟩
 invFun p :=
   ⟨⟨p.toRingHom,fun a => by
     rw [IsScalarTower.algebraMap_apply k L.R A,p.commutes']
     exact (L.eval ι z hz).commutes a⟩,by
     change p (algebraMap L.R A _)= _
     rw [p.commutes]
     exact L.zas ..⟩
 left_inv _:=rfl
 right_inv _:=rfl
end Cover
end Ztv.ze
end
end
end
section
open scoped TensorProduct in
private lemma zyE {R M N:Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
   [Module R M] [Module R N] {motive:M ⊗[R] N→ Prop} (z:M ⊗[R] N)
   (tmul : ∀ x y,motive (x ⊗ₜ[R] y))
   (add : ∀ x y,motive x→ motive y→ motive (x+ y)):motive z :=
 TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace Ztv
open TensorProduct Module
variable {R S T K A B C:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
 [CommRing A] [CommRing B] [CommRing C]
 [Algebra R A] [Algebra S B] [Algebra T C]
def Sol.pre (σ:R →+* S) (f:A →+* B)
   (hf : ∀ r,f (algebraMap R A r)= algebraMap S B (σ r))
   {g:S →+* K} (x:Sol g B):Sol (g.comp σ) A :=
 ⟨x.toRingHom.comp f,fun r => by simp [hf]⟩
structure zn (σ:R →+* S) (f:A →+* B):Prop where
 commutes (r:R):f (algebraMap R A r)= algebraMap S B (σ r)
 bijective {K:Type} [CommRing K] (g:S →+* K) :
   Function.Bijective (Sol.pre σ f commutes (g:=g))
namespace zn
variable {σ:R →+* S} {f:A →+* B} (h:zn σ f)
def sol (g:S →+* K):Sol g B ≃ Sol (g.comp σ) A :=
 Equiv.ofBijective _ (h.bijective g)
@[simp] lemma zIW (g:S →+* K) (x:Sol g B) (a:A) :
   h.sol g x a= x (f a):=rfl
@[simp] lemma zin (g:S →+* K) (x:Sol (g.comp σ) A) (a:A) :
   (h.sol g).symm x (f a)= x a :=
 DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a
def lift (g:S →+* K) (p:A →+* K) (hp : ∀ r,p (algebraMap R A r)= g (σ r)):B →+* K :=
 ((h.sol g).symm ⟨p,hp⟩).toRingHom
@[simp] lemma lift_algebraMap (g:S →+* K) (p:A →+* K) (hp) (s:S) :
   h.lift g p hp (algebraMap S B s)= g s:=Sol.commutes' _ _
@[simp] lemma lift_apply (g:S →+* K) (p:A →+* K) (hp) (a:A) :
   h.lift g p hp (f a)= p a:=h.zin g ⟨p,hp⟩ _
section
include h
lemma zaM {g:S →+* K} {x y:Sol g B} (e : ∀ a,x (f a)= y (f a)):x= y :=
 (h.sol g).injective <| Sol.ext e
lemma hom_ext {x y:B →+* K}
   (e₁ : ∀ s,x (algebraMap S B s)= y (algebraMap S B s))
   (e₂ : ∀ a,x (f a)= y (f a)):x= y:=by
 let g:=y.comp (algebraMap S B)
 have:(⟨x,e₁⟩:Sol g B)= ⟨y,fun _ => rfl⟩:=h.zaM e₂
 exact congrArg Sol.toRingHom this
lemma smul (r:R) (a:A):f (r • a)= σ r • f a:=by
 simp [Algebra.smul_def,h.commutes]
end
lemma comp {τ:S →+* T} {f':B →+* C} (h':zn τ f') (h:zn σ f) :
   zn (τ.comp σ) (f'.comp f) :=
 ⟨by simp [h.commutes,h'.commutes],fun g =>
   (h.bijective (g.comp τ)).comp (h'.bijective g)⟩
lemma ofEquiv {B':Type} [CommRing B'] [Algebra R B'] (e:A ≃ₐ[R] B') :
   zn (RingHom.id R) e.toAlgHom.toRingHom:=by
 refine ⟨e.commutes,fun g => ?_⟩
 refine Function.bijective_iff_has_inverse.mpr
   ⟨(fun x => x.comp e.symm.toAlgHom),?_,?_⟩ <;>
   intro x <;> apply Sol.ext <;> intro a <;> simp [Sol.pre]
section zDy
variable {D E:Type} [CommRing D] [CommRing E]
 [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
 [IsScalarTower R A D] [IsScalarTower S B E]
 {p:D →+* E}
include h
lemma vertical (hp:zn f p):zn σ p:=by
 refine ⟨fun r => ?_,fun g => ⟨fun x y e => ?_,fun x => ?_⟩⟩
 · rw [IsScalarTower.algebraMap_apply R A D,hp.commutes,h.commutes,
     IsScalarTower.algebraMap_apply S B E]
 · have e₁ : ∀ a,x (p a)= y (p a):=DFunLike.congr_fun e
   apply Sol.ext
   change ∀ a,x.toRingHom a= y.toRingHom a
   refine DFunLike.congr_fun (hp.hom_ext (x:=x.toRingHom) (y:=y.toRingHom) ?_ e₁)
   change ∀ b,(x.toRingHom.comp (algebraMap B E)) b= (y.toRingHom.comp (algebraMap B E)) b
   refine DFunLike.congr_fun
     (h.hom_ext (x:=x.toRingHom.comp (algebraMap B E)) (y:=y.toRingHom.comp (algebraMap B E)) ?_ ?_)
   · intro s
     simp only [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,Sol.coe_toRingHom,Sol.commutes]
   · intro a
     simp only [RingHom.comp_apply,← hp.commutes,Sol.coe_toRingHom,e₁]
 · let y:=(h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
   have u (a:A):x.toRingHom (algebraMap A D a)= y.toRingHom (f a):=by simp [y]
   refine ⟨⟨hp.lift y.toRingHom x.toRingHom u,fun s => ?_⟩,Sol.ext fun a => hp.lift_apply ..⟩
   rw [IsScalarTower.algebraMap_apply S B E,hp.lift_algebraMap,y.commutes']
lemma zoX (hp:zn σ p)
   (hp' : ∀ a,p (algebraMap A D a)= algebraMap B E (f a)):zn f p:=by
 refine ⟨hp',fun g => ⟨fun x y e => ?_,fun x => ?_⟩⟩
 · have u:=hp.zaM (x:=x.restrictScalars S) (y:=y.restrictScalars S) (DFunLike.congr_fun e)
   exact Sol.ext fun a => by exact DFunLike.congr_fun u a
 · let t:=g.comp (algebraMap S B)
   have ec (r:R):x.toRingHom (algebraMap R D r)= t (σ r):=by
     rw [IsScalarTower.algebraMap_apply R A D,x.commutes',RingHom.comp_apply,h.commutes];rfl
   let y:=hp.lift t x.toRingHom ec
   refine ⟨⟨y,?_⟩,Sol.ext fun a => hp.lift_apply ..⟩
   change ∀ b,(y.comp (algebraMap B E)) b= g b
   refine DFunLike.congr_fun (h.hom_ext ?_ ?_)
   · intro s
     rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,hp.lift_algebraMap]
     rfl
   · intro a
     rw [RingHom.comp_apply,← hp',hp.lift_apply,x.commutes']
     rfl
end zDy
section Unique
variable {B':Type} [CommRing B'] [Algebra S B'] {f':A →+* B'} (h':zn σ f')
def zbF:B →ₐ[S] B' where
 __:=h.lift (algebraMap S B') f' h'.commutes
 commutes' _:=h.lift_algebraMap ..
@[simp] lemma zwd (a:A):h.zbF h' (f a)= f' a:=h.lift_apply ..
lemma zmV :
   (h'.zbF h).comp (h.zbF h')= AlgHom.id S B:=by
 suffices ((h'.zbF h).comp (h.zbF h')).toRingHom= RingHom.id B from
   DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
 apply h.hom_ext <;> simp
def compare:B ≃ₐ[S] B' :=
 AlgEquiv.ofAlgHom (h.zbF h') (h'.zbF h)
   (h'.zmV h) (h.zmV h')
@[simp] lemma zdx (a:A):h.compare h' (f a)= f' a:=h.zwd ..
@[simp] lemma zzR:(h.compare h').symm= h'.compare h:=rfl
end Unique
section Tensor
variable [Algebra R S]
lemma tensor (R S A:Type) [CommRing R] [CommRing S] [CommRing A]
   [Algebra R S] [Algebra R A] :
   zn (algebraMap R S) (Algebra.TensorProduct.includeRight:A →ₐ[R] S ⊗[R] A).toRingHom :=
 ⟨by intro;simp [← IsScalarTower.algebraMap_apply],
   fun _ => Sol.tensorEquiv.bijective⟩
variable (h:zn (algebraMap R S) f)
def tensorEquiv:S ⊗[R] A ≃ₐ[S] B :=
 (tensor R S A).compare h
@[simp] lemma zhQ (s:S) (a:A) :
   h.tensorEquiv (s ⊗ₜ[R] a)= s • f a:=by
 have:h.tensorEquiv (1 ⊗ₜ[R] a)= f a:=(tensor R S A).zdx h a
 rw [← this,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
lemma zys (e:S ⊗[R] A ≃ₐ[S] B) (he : ∀ a,e (1 ⊗ₜ[R] a)= f a) :
   zn (algebraMap R S) f:=by
 have:f= e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
   DFunLike.ext _ _ fun a => (he a).symm
 rw [this]
 exact (ofEquiv e).comp (tensor R S A)
end Tensor
include h in
lemma induction {motive:B→ Prop}
   (smul : ∀ s:S,∀ a:A,motive (s • f a))
   (add : ∀ x y,motive x→ motive y→ motive (x+y)) (b:B):motive b:=by
 let:=σ.toAlgebra
 change zn (algebraMap R S) f at h
 obtain ⟨b,rfl⟩:=h.tensorEquiv.surjective b
 induction b using zyE with
 | add _ _ ha hb => rw [map_add];exact add _ _ ha hb
 | tmul => rw [h.zhQ];apply smul
section Basis
variable {ι:Type*}
def basis (b:Basis ι R A):Basis ι S B:=by
 letI:=σ.toAlgebra
 have h':zn (algebraMap R S) f:=h
 exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv
@[simp] lemma basis_apply (b:Basis ι R A) (i:ι) :
   h.basis b i= f (b i):=by
 let:=σ.toAlgebra
 have h':zn (algebraMap R S) f:=h
 rw [basis,Basis.map_apply,Basis.baseChange_apply]
 exact (tensor R S A).zdx h' _
lemma basis_repr (b:Basis ι R A) (a:A) (i:ι) :
   (h.basis b).repr (f a) i= σ (b.repr a i):=by
 let:=σ.toAlgebra
 have h':zn (algebraMap R S) f:=h
 rw [basis,Basis.map_repr,LinearEquiv.trans_apply]
 have:h'.tensorEquiv.toLinearEquiv.symm (f a)= 1 ⊗ₜ[R] a:=by
   apply h'.tensorEquiv.toLinearEquiv.injective
   rw [LinearEquiv.apply_symm_apply]
   exact ((tensor R S A).zdx h' _).symm
 rw [this,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
 rfl
lemma of_basis (b:Basis ι R A) (c:Basis ι S B)
   (comm : ∀ r,f (algebraMap R A r)= algebraMap S B (σ r)) (hc : ∀ i,f (b i)= c i) :
   zn σ f:=by
 let:=σ.toAlgebra
 let u:S ⊗[R] A →ₐ[S] B :=
   { (tensor R S A).lift (algebraMap S B) f comm with
     commutes':=(tensor R S A).lift_algebraMap _ _ _}
 have hu (a:A):u (1 ⊗ₜ[R] a)= f a:=(tensor R S A).lift_apply _ _ comm a
 have e:u.toLinearMap= ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap:=by
   refine (b.baseChange S).ext fun i => ?_
   rw [LinearEquiv.coe_coe,Basis.equiv_apply,Basis.baseChange_apply]
   exact (hu _).trans (hc _)
 have bij:Function.Bijective u:=by
   change Function.Bijective u.toLinearMap
   rw [e]
   exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
 exact zys (AlgEquiv.ofBijective u bij) hu
end Basis
include h in
lemma injective [Module.Free R A] (hi:Function.Injective σ) :
   Function.Injective f:=by
 let b:=Module.Free.chooseBasis R A
 intro x y e
 apply b.repr.injective
 ext i
 apply hi
 rw [← h.basis_repr,← h.basis_repr,e]
include h in
lemma surjective (hs:Function.Surjective σ):Function.Surjective f:=by
 intro b
 induction b using h.induction with
 | smul s a =>
   obtain ⟨r,rfl⟩:=hs s
   exact ⟨_,h.smul r a⟩
 | add _ _ hx hy =>
   obtain ⟨x,rfl⟩:=hx
   obtain ⟨y,rfl⟩:=hy
   exact ⟨_,map_add f x y⟩
def zzA [TopologicalSpace K] [IsTopologicalRing K] (g:S →+* K) :
   Sol g B ≃ₜ Sol (g.comp σ) A where
 toEquiv:=h.sol g
 continuous_toFun:=(Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
 continuous_invFun:=by
   change Continuous (h.sol g).symm
   refine (Sol.continuous_iff _).mpr fun b => ?_
   induction b using h.induction with
   | smul =>
     simp only [Sol.map_smul,zin]
     exact continuous_const.mul (Sol.continuous_apply _)
   | add _ _ hx hy =>
     simp only [map_add]
     exact hx.add hy
end zn
end Ztv
end
end
end
section
section
noncomputable section
namespace Ztv.ze
open Polynomial Module TensorProduct
variable {k K E:Type} [Field k] [Field K] [Field E]
 {S:Type} [CommRing S]
namespace Line
lemma ext {L M:Line k} (h:L.d= M.d):L= M:=by
 cases L;cases M;cases h;rfl
structure Change (σ:k →+* K) (L:Line k) (M:Line K):Prop where
 d:M.d= L.d.map σ
variable {L:Line k} {M:Line K} {N:Line E} {σ:k →+* K} {τ:K →+* E}
lemma change (L:Line k) (σ:k →+* K):Change σ L (L.map σ):=⟨rfl⟩
namespace Change
lemma id (L:Line k):Change (RingHom.id k) L L:=⟨by simp⟩
lemma comp (h':Change τ M N) (h:Change σ L M):Change (τ.comp σ) L N :=
 ⟨by rw [h'.d,h.d,Polynomial.map_map]⟩
variable (h:Change σ L M)
include h
lemma eq:M= L.map σ:=ext h.d
lemma zdW (g:K →+* S) (z:S):M.d.eval₂ g z= L.d.eval₂ (g.comp σ) z:=by
 rw [h.d,eval₂_map]
lemma zN (ι:K →+* ℂ):M.zN ι= L.zN (ι.comp σ):=by
 ext z
 rw [M.zcG,L.zcG,h.zdW]
def sol:Sol ((algebraMap K M.R).comp σ) L.R :=
 L.eval _ M.t (by
   rw [← h.zdW]
   exact M.qY ⟨RingHom.id _,fun _ => rfl⟩)
def hom:L.R →+* M.R:=h.sol.toRingHom
@[simp] lemma zgL:h.hom L.t= M.t:=L.zas ..
@[simp] lemma zjA (a:k):h.hom (algebraMap k L.R a)= algebraMap K M.R (σ a) :=
 h.sol.commutes _
@[simp] lemma zjB (p:k[X]) :
   h.hom (algebraMap k[X] L.R p)= algebraMap K[X] M.R (p.map σ):=by
 let y:Sol (algebraMap K M.R) M.R:=⟨RingHom.id _,fun _ => rfl⟩
 change h.sol _ = y (algebraMap K[X] M.R (p.map σ))
 rw [L.jo,M.jo,eval₂_map,show h.sol L.t= M.t from h.zgL]
 rfl
lemma zA:zn σ h.hom:=by
 refine ⟨h.zjA,fun g => ⟨fun x y e => ?_,fun x => ?_⟩⟩
 · apply M.zaM
   rw [← h.zgL]
   exact DFunLike.congr_fun e L.t
 · refine ⟨M.eval g (x L.t) (by rw [h.zdW];exact L.qY x),L.zaM ?_⟩
   simp [Sol.pre]
lemma injective:Function.Injective h.hom:=h.zA.injective σ.injective
end Change
lemma hom_ext (L:Line k) {f g:L.R →+* S}
   (hb : ∀ r,f (algebraMap k L.R r)= g (algebraMap k L.R r)) (ht:f L.t= g L.t) :
   f= g:=by
 have:(⟨f,hb⟩:Sol (g.comp (algebraMap k L.R)) L.R)= ⟨g,fun _ => rfl⟩ :=
   L.zaM ht
 exact congrArg Sol.toRingHom this
lemma Change.hom_id (L:Line k):(Change.id L).hom= RingHom.id L.R :=
 L.hom_ext (by simp) (by simp)
@[simp] lemma zIS (L:Line k) (σ:k →+* K) (ι:K →+* ℂ) :
   (L.map σ).zN ι= L.zN (ι.comp σ) :=
 (L.change σ).zN ι
@[simp] lemma map_id (L:Line k):L.map (RingHom.id k)= L:=(Change.id L).eq.symm
end Line
variable {L:Line k} {M:Line K} {N:Line E} {σ:k →+* K} {τ:K →+* E}
namespace Cover
structure Change (σ:k →+* K) (A:Cover L) (B:Cover M) extends A →+* B where
 line:Line.Change σ L M
 qG:zn line.hom toRingHom
variable {A:Cover L} {B:Cover M} {C:Cover N}
namespace Change
instance:FunLike (Change σ A B) A B where
 coe e:=e.toRingHom
 coe_injective:=by
   rintro ⟨e,_⟩ ⟨f,_⟩ h
   have:e= f:=DFunLike.coe_injective h
   cases this;rfl
instance:RingHomClass (Change σ A B) A B where
 map_zero e:=map_zero e.toRingHom
 map_add e:=map_add e.toRingHom
 map_one e:=map_one e.toRingHom
 map_mul e:=map_mul e.toRingHom
variable (e:Change σ A B)
@[simp] lemma coe_toRingHom : ⇑e.toRingHom= e:=rfl
lemma zA:zn σ e.toRingHom:=e.line.zA.vertical e.qG
@[simp] lemma zFd (r:L.R) :
   e (algebraMap L.R A r)= algebraMap M.R B (e.line.hom r) :=
 e.qG.commutes r
@[simp] lemma map_t:e A.t= B.t:=by simp [t]
@[simp] lemma map_base (r:k):e (algebraMap k A r)= algebraMap K B (σ r) :=
 e.zA.commutes r
@[simp] lemma zJd (p:k[X]) :
   e (algebraMap k[X] A p)= algebraMap K[X] B (p.map σ):=by
 rw [IsScalarTower.algebraMap_apply k[X] L.R A,zFd,e.line.zjB,
   ← IsScalarTower.algebraMap_apply]
lemma smul (r:k) (a:A):e (r • a)= σ r • e a:=e.zA.smul r a
lemma injective:Function.Injective e:=e.zA.injective σ.injective
lemma surjective (h:Function.Surjective σ):Function.Surjective e :=
 e.zA.surjective h
def basis {ι:Type*} (b:Basis ι L.R A):Basis ι M.R B:=e.qG.basis b
@[simp] lemma basis_apply {ι:Type*} (b:Basis ι L.R A) (i:ι) :
   e.basis b i= e (b i):=e.qG.basis_apply b i
lemma basis_repr {ι:Type*} (b:Basis ι L.R A) (a:A) (i:ι) :
   (e.basis b).repr (e a) i= e.line.hom (b.repr a i) :=
 e.qG.basis_repr b a i
include e in lemma deg:B.deg= A.deg:=by
 change finrank M.R B= A.deg
 simpa using finrank_eq_card_basis (e.basis A.basis)
def pt (ι:K →+* S):B.Pt ι ≃ A.Pt (ι.comp σ):=e.zA.sol ι
@[simp] lemma zJf (ι:K →+* S) (p:B.Pt ι) (a:A):e.pt ι p a= p (e a):=rfl
@[simp] lemma zHo (ι:K →+* S) (p:A.Pt (ι.comp σ)) (a:A) :
   (e.pt ι).symm p (e a)= p a :=
 e.zA.zin ι p a
@[simp] lemma zka (ι:K →+* S) (p:B.Pt ι):A.z (e.pt ι p)= B.z p:=by simp [z]
@[simp] lemma zIX (ι:K →+* S) (p:A.Pt (ι.comp σ)) :
   B.z ((e.pt ι).symm p)= A.z p:=by
 rw [← e.zka,Equiv.apply_symm_apply]
def fiber (ι:K →+* S) (z:S):B.Fiber ι z ≃ A.Fiber (ι.comp σ) z :=
 Equiv.subtypeEquiv (e.pt ι) (by simp)
@[simp] lemma zHZ (ι:K →+* S) (z:S) (p:B.Fiber ι z) :
   (e.fiber ι z p).val= e.pt ι p.val:=rfl
@[simp] lemma zGr (ι:K →+* S) (z:S) (p:A.Fiber (ι.comp σ) z) :
   ((e.fiber ι z).symm p).val= (e.pt ι).symm p.val:=rfl
section Homeomorph
variable [TopologicalSpace S] [IsTopologicalRing S] {ι:K →+* S} {ι₀:k →+* S}
def homeo (h:ι.comp σ= ι₀):B.Pt ι ≃ₜ A.Pt ι₀ :=
 (e.zA.zzA ι).trans
   { toFun:=fun p => p.ofEq h
     invFun:=fun p => p.ofEq h.symm
     left_inv:=fun _ => rfl
     right_inv:=fun _ => rfl
     continuous_toFun:=(Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
     continuous_invFun:=(Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _}
@[simp] lemma zIb (h:ι.comp σ= ι₀) (p:B.Pt ι) (a:A) :
   e.homeo h p a= p (e a):=rfl
@[simp] lemma zGs (h:ι.comp σ= ι₀) (p:A.Pt ι₀) (a:A) :
   (e.homeo h).symm p (e a)= p a :=
 DFunLike.congr_fun ((e.homeo h).apply_symm_apply p) _
@[simp] lemma zEJ (h:ι.comp σ= ι₀) (p:B.Pt ι) :
   A.z (e.homeo h p)= B.z p:=by simp [z]
@[simp] lemma zHR (h:ι.comp σ= ι₀) (p:A.Pt ι₀) :
   B.z ((e.homeo h).symm p)= A.z p:=by
 rw [← e.zEJ h,Homeomorph.apply_symm_apply]
end Homeomorph
section Tensor
variable [Algebra k K]
def tensorEquiv (e:Change (algebraMap k K) A B):K ⊗[k] A ≃ₐ[K] B :=
 e.zA.tensorEquiv
@[simp] lemma zhQ (e:Change (algebraMap k K) A B) (x:K) (a:A) :
   e.tensorEquiv (x ⊗ₜ[k] a)= x • e a :=
 e.zA.zhQ _ _
end Tensor
def zpr (h:Line.Change σ L M) (f:A →+* B) (hf:zn σ f)
   (ht:f A.t= B.t):Change σ A B where
 toRingHom:=f
 line:=h
 qG:=by
   refine h.zA.zoX hf ?_
   change ∀ r,(f.comp (algebraMap L.R A)) r= ((algebraMap M.R B).comp h.hom) r
   refine DFunLike.congr_fun (L.hom_ext ?_ ?_)
   · intro r
     simp [← IsScalarTower.algebraMap_apply,hf.commutes]
   · simpa [t] using ht
def comp (d:Change τ B C) (e:Change σ A B):Change (τ.comp σ) A C :=
 zpr (d.line.comp e.line) _ (d.zA.comp e.zA) (by simp)
@[simp] lemma comp_apply (d:Change τ B C) (e:Change σ A B) (a:A) :
   d.comp e a= d (e a):=rfl
def ofEquiv {A':Cover L} (f:A ≃ₐ[L.R] A'):Change (RingHom.id k) A A' where
 toRingHom:=f.toAlgHom.toRingHom
 line:=Line.Change.id L
 qG:=by
   rw [Line.Change.hom_id]
   exact .ofEquiv f
@[simp] lemma zHn {A':Cover L} (f:A ≃ₐ[L.R] A') (a:A) :
   ofEquiv f a= f a:=rfl
def id (A:Cover L):Change (RingHom.id k) A A:=ofEquiv (AlgEquiv.refl)
@[simp] lemma id_apply (a:A):id A a= a:=rfl
def ofEq {σ':k →+* K} (h:σ= σ'):Change σ' A B where
 toRingHom:=e.toRingHom
 line:=h ▸ e.line
 qG:=by subst σ';exact e.qG
@[simp] lemma ofEq_apply {σ':k →+* K} (h:σ= σ') (a:A) :
   e.ofEq h a= e a:=rfl
variable {A':Cover L} {B':Cover M}
lemma hom_ext {f g:B →ₐ[M.R] B'} (h : ∀ a,f (e a)= g (e a)):f= g:=by
 have p:f.toRingHom= g.toRingHom:=e.qG.hom_ext (by simp) h
 exact DFunLike.ext _ _ fun _ => by exact DFunLike.congr_fun p _
def lift (f:A →+* B')
   (hf : ∀ r,f (algebraMap L.R A r)= algebraMap M.R B' (e.line.hom r)) :
   B →ₐ[M.R] B' where
 __:=e.qG.lift (algebraMap M.R B') f hf
 commutes':=e.qG.lift_algebraMap _ _ _
@[simp] lemma lift_apply (f:A →+* B') (hf) (a:A) :
   e.lift f hf (e a)= f a:=e.qG.lift_apply _ f hf a
def hom (e':Change σ A' B') (f:A →ₐ[L.R] A'):B →ₐ[M.R] B' :=
 e.lift (e'.toRingHom.comp f.toRingHom) (by simp)
@[simp] lemma hom_apply (e':Change σ A' B') (f:A →ₐ[L.R] A') (a:A) :
   e.hom e' f (e a)= e' (f a):=by simp [hom]
def equiv (e':Change σ A' B') (f:A ≃ₐ[L.R] A'):B ≃ₐ[M.R] B' :=
 AlgEquiv.ofAlgHom (e.hom e' f.toAlgHom) (e'.hom e f.symm.toAlgHom)
   (e'.hom_ext (by simp)) (e.hom_ext (by simp))
@[simp] lemma equiv_apply (e':Change σ A' B') (f:A ≃ₐ[L.R] A') (a:A) :
   e.equiv e' f (e a)= e' (f a) :=
 e.hom_apply e' f.toAlgHom a
@[simp] lemma equiv_symm (e':Change σ A' B') (f:A ≃ₐ[L.R] A') :
   (e.equiv e' f).symm= e'.equiv e f.symm:=rfl
def compare (e':Change σ A B'):B ≃ₐ[M.R] B':=e.equiv e' .refl
@[simp] lemma zdx (e':Change σ A B') (a:A) :
   e.compare e' (e a)= e' a:=e.equiv_apply _ _ _
@[simp] lemma zzR (e':Change σ A B') :
   (e.compare e').symm= e'.compare e:=rfl
@[simp] lemma zEF (e':Change σ A' B') (f:A →ₐ[L.R] A')
   (ι:K →+* S) (p:B'.Pt ι) :
   e.pt ι (pull (e.hom e' f) p)= pull f (e'.pt ι p):=by
 apply Sol.ext;intro a;simp
@[simp] lemma zHM (e':Change σ A' B') (f:A →ₐ[L.R] A')
   (ι:K →+* S) (p:A'.Pt (ι.comp σ)) :
   (e.pt ι).symm (pull f p)= pull (e.hom e' f) ((e'.pt ι).symm p):=by
 apply (e.pt ι).injective;simp
end Change
end Cover
end Ztv.ze
namespace Ztv.zn
open TensorProduct
variable {R S:Type} [CommRing R] [CommRing S] {σ:R →+* S}
 {A B:Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] {f:A →+* B}
lemma finite (h:zn σ f) [Module.Finite R A]:Module.Finite S B:=by
 let:=σ.toAlgebra
 change zn (algebraMap R S) f at h
 exact .equiv h.tensorEquiv.toLinearEquiv
lemma etale (h:zn σ f) [Algebra.Etale R A]:Algebra.Etale S B:=by
 let:=σ.toAlgebra
 change zn (algebraMap R S) f at h
 exact .of_equiv h.tensorEquiv
end Ztv.zn
namespace Ztv.ze.Cover
open Polynomial TensorProduct
variable {k K:Type} [Field k] [Field K]
 {L:Line k} {M:Line K} {σ:k →+* K} (A:Cover L)
section OfChange
variable (h:Line.Change σ L M)
 {B:Type} [CommRing B] [Algebra K B] {f:A →+* B} (hf:zn σ f)
def zfN:M.R →+* B :=
 h.zA.lift (algebraMap K B) (f.comp (algebraMap L.R A)) fun r => by
   rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,hf.commutes]
lemma zwH (r:K) :
   A.zfN h hf (algebraMap K M.R r)= algebraMap K B r :=
 h.zA.lift_algebraMap ..
lemma zmG (r:L.R) :
   A.zfN h hf (h.hom r)= f (algebraMap L.R A r) :=
 h.zA.lift_apply ..
def zqs:Cover M:=by
 letI:=(A.zfN h hf).toAlgebra
 letI:IsScalarTower K M.R B :=
   .of_algebraMap_eq fun r => (A.zwH h hf r).symm
 have hb:zn h.hom f :=
   h.zA.zoX hf (fun r => (A.zmG h hf r).symm)
 letI:=Algebra.compHom B (algebraMap K[X] M.R)
 exact {
   carrier:=B
   towerPoly := .of_algebraMap_eq fun _ => rfl
   finite:=hb.finite
   etale:=hb.etale}
def zyr:Change σ A (A.zqs h hf) :=
 Change.zpr h f hf (by
   change f (algebraMap L.R A L.t)= A.zfN h hf M.t
   rw [← h.zgL,zmG])
end OfChange
section Tensor
variable (K) [Algebra k K]
end Tensor
def zrl (h:Line.Change σ L M):Cover M :=
 letI:=σ.toAlgebra
 A.zqs h (zn.tensor k K A)
def zql (h:Line.Change σ L M):Change σ A (A.zrl h) :=
 letI:=σ.toAlgebra
 A.zyr h (zn.tensor k K A)
def map (σ:k →+* K):Cover (L.map σ):=A.zrl (L.change σ)
def change (σ:k →+* K):Change σ A (A.map σ):=A.zql (L.change σ)
@[simp] lemma zJo (σ:k →+* K):(A.map σ).deg= A.deg:=(A.change σ).deg
section Restrict
variable [Algebra k K]
lemma zzj (h:Line.Change (algebraMap k K) L M) :
   letI:=h.hom.toAlgebra
   zn (algebraMap k L.R) (algebraMap K M.R):=by
 let:=h.hom.toAlgebra
 refine ⟨fun r => (h.zjA r).symm,fun g => ⟨fun x y e => ?_,fun x => ?_⟩⟩
 · have:x.toRingHom= y.toRingHom:=h.zA.hom_ext
     (DFunLike.congr_fun e) fun r => (x.commutes r).trans (y.commutes r).symm
   exact Sol.ext fun _ => by exact DFunLike.congr_fun this _
 · exact ⟨⟨h.zA.lift x.toRingHom g (fun r => (x.commutes r).symm),
      fun r => h.zA.lift_apply ..⟩,Sol.ext fun a => h.zA.lift_algebraMap ..⟩
variable [CharZero k] [FiniteDimensional k K]
lemma zsM:Algebra.Etale k K:=by
 have:Algebra.FormallyEtale k K:=Algebra.FormallyEtale.of_isSeparable k K
 have:Algebra.FinitePresentation k K :=
   Algebra.FinitePresentation.of_finiteType.mp inferInstance
 exact {}
variable (h:Line.Change (algebraMap k K) L M)
 (B:Cover M)
def restrict:Cover L:=by
 letI:=h.hom.toAlgebra
 letI:=Algebra.compHom B h.hom
 have:IsScalarTower L.R M.R B := .of_algebraMap_eq fun _ => rfl
 have:Algebra.Etale k K:=zsM
 have hb:zn (algebraMap k L.R) (algebraMap K M.R):=zzj h
 have:Module.Finite L.R M.R:=hb.finite
 have:Algebra.Etale L.R M.R:=hb.etale
 have:Module.Finite L.R B := .trans M.R _
 have:Algebra.Etale L.R B := .comp _ M.R _
 exact Cover.zES L B
lemma zuv (a:k) :
   (algebraMap k (B.restrict h) a:B)= algebraMap K B (algebraMap k K a):=by
 change algebraMap M.R B (h.hom (algebraMap k L.R a))= _
 rw [h.zjA,← IsScalarTower.algebraMap_apply]
lemma zCy:((B.restrict h).t:B)= B.t :=
 congrArg (algebraMap M.R B) h.zgL
variable {S:Type} [CommRing S] {ι:K →+* S}
def zfZ (p:B.Pt ι):(B.restrict h).Pt (ι.comp (algebraMap k K)) :=
 ⟨p.toRingHom,fun r => by rw [zuv];exact p.commutes _⟩
lemma zAM (p:B.Pt ι) :
   (B.restrict h).z (B.zfZ h p)= B.z p :=
 congrArg p (B.zCy h)
lemma ztC:Function.Injective (B.zfZ h (ι:=ι)) :=
 fun _ _ e => Sol.ext fun b => DFunLike.congr_fun e (show B.restrict h from b)
lemma ztc [TopologicalSpace S] :
   Continuous (B.zfZ h (ι:=ι)) :=
 (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
end Restrict
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv
open Module Polynomial
variable {R A S B K:Type} [CommRing R] [CommRing A] [CommRing S]
 [CommRing B] [Field K] [Algebra R A] [Algebra S B]
 {σ:R →+* S} {τ:R →+* K}
namespace zn
variable {f:A →+* B} (h:zn σ f)
lemma leftMulMatrix {ι:Type*} [Fintype ι] [DecidableEq ι]
   (b:Basis ι R A) (a:A) :
   Algebra.leftMulMatrix (h.basis b) (f a)= (Algebra.leftMulMatrix b a).map σ:=by
 ext i j
 rw [Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul,h.basis_apply,← map_mul,
   h.basis_repr,Algebra.leftMulMatrix_eq_repr_mul]
include h
variable [Module.Free R A] [Module.Finite R A]
lemma trace (a:A):σ (Algebra.trace R A a)= Algebra.trace S B (f a):=by
 classical
 let b:=Free.chooseBasis R A
 rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace (h.basis b),
   h.leftMulMatrix]
 simp [Matrix.trace]
lemma charpoly [Module.Free S B] [Module.Finite S B] (a:A) :
   (Algebra.lmul R A a).charpoly.map σ= (Algebra.lmul S B (f a)).charpoly:=by
 classical
 let b:=Free.chooseBasis R A
 rw [← LinearMap.charpoly_toMatrix _ b,
   ← LinearMap.charpoly_toMatrix _ (h.basis b),
   ← Algebra.leftMulMatrix_apply,← Algebra.leftMulMatrix_apply,
   h.leftMulMatrix,Matrix.charpoly_map]
end zn
namespace Sol
variable {I J:Type}
def evalMap (x:I→ Sol σ A):A →+* (I→ S) :=
 RingHom.pi fun i => (x i).toRingHom
@[simp] lemma zyR (x:I→ Sol σ A) (a:A) (i:I) :
   evalMap x a i= x i a:=rfl
def zi (x:I→ Sol σ A):Prop:=zn σ (evalMap x)
namespace zi
variable {x:I→ Sol σ A} (h:zi x)
lemma zA (h:zi x):zn σ (evalMap x):=h
def basis (b:Basis J R A):Basis J S (I→ S):=h.zA.basis b
@[simp] lemma basis_apply (b:Basis J R A) (j:J) (i:I) :
   h.basis b j i= x i (b j):=by simp [basis]
lemma of_basis (b:Basis J R A) (c:Basis J S (I→ S))
   (hc : ∀ j i,c j i= x i (b j)):zi x :=
 zn.of_basis b c (by intro;ext;exact Sol.commutes ..) (fun j => funext fun i => (hc j i).symm)
include h in
lemma reindex (e:J ≃ I):zi (fun j => x (e j)):=by
 have he:=zn.ofEquiv (AlgEquiv.piCongrLeft' S (fun _:I => S) e.symm)
 exact he.comp h.zA
include h in
lemma injective [Nontrivial S]:Function.Injective x:=by
 classical
 intro i j hij
 have H (b:I→ S):b i= b j:=by
   induction b using h.zA.induction with
   | smul => simp [hij]
   | add _ _ h₁ h₂ => simp [h₁,h₂]
 by_contra hne
 simpa [hne] using H (Pi.single j 1)
variable [Fintype I]
lemma zhK [DecidableEq I] (a:I→ S) :
   Algebra.leftMulMatrix (Pi.basisFun S I) a= Matrix.diagonal a:=by
 ext
 rw [Algebra.leftMulMatrix_eq_repr_mul]
 simp [Pi.single_apply,Matrix.diagonal_apply]
lemma zbu [DecidableEq I] (b:Basis I R A) :
   zi x↔ IsUnit (Matrix.of fun i j => x i (b j)).det:=by
 let v:I→ I→ S:=fun j i => x i (b j)
 let c:=Pi.basisFun S I
 have hv:Matrix.of (fun i j => x i (b j))= c.toMatrix v:=by
   ext;simp [c,Basis.toMatrix_apply,v]
 rw [hv]
 change zi x↔ IsUnit (c.det v)
 constructor
 · intro h'
   have:v= h'.basis b:=by ext;simp [v]
   rw [this]
   exact c.isUnit_det _
 · intro h'
   obtain ⟨hl,hs⟩:=c.is_basis_iff_det.mpr h'
   exact of_basis b (.mk hl hs.ge) (by simp [v])
variable [Module.Free R A] [Module.Finite R A]
include h
lemma trace (a:A):σ (Algebra.trace R A a) = ∑ i,x i a:=by
 classical
 rw [h.zA.trace,Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
   zhK,Matrix.trace_diagonal]
 rfl
lemma charpoly (a:A) :
   (Algebra.lmul R A a).charpoly.map σ = ∏ i,(X - C (x i a)):=by
 classical
 rw [h.zA.charpoly,
   ← LinearMap.charpoly_toMatrix _ (Pi.basisFun S I),
   ← Algebra.leftMulMatrix_apply,zhK,Matrix.charpoly_diagonal]
 rfl
lemma card [Nontrivial S]:Fintype.card I= finrank R A:=by
 have:Nontrivial R:=σ.domain_nontrivial
 simpa using finrank_eq_card_basis (h.basis (Module.finBasis R A))
end zi
lemma linearIndependent (b:Basis J R A) :
   LinearIndependent K (fun x:Sol τ A => (fun j => x (b j))):=by
 let:=τ.toAlgebra
 change LinearIndependent K (fun x:Sol (algebraMap R K) A => (fun j => x (b j)))
 let f:(A →ₗ[R] K) →ₗ[K] J→ K:=⟨⟨fun u j => u (b j),fun _ _ => rfl⟩,fun _ _ => rfl⟩
 have hf:Function.Injective f:=fun _ _ e => b.ext (congrFun e)
 exact ((linearIndependent_algHom_toLinearMap R A K).map' f
   (LinearMap.ker_eq_bot.mpr hf)).comp equivAlgHom equivAlgHom.injective
section Field
variable [Module.Free R A] [Module.Finite R A]
lemma finite (τ:R →+* K):Finite (Sol τ A) :=
 (linearIndependent (Free.chooseBasis R A)).finite
lemma card_le (τ:R →+* K) [Fintype (Sol τ A)] :
   Fintype.card (Sol τ A)≤ finrank R A:=by
 have:Nontrivial R:=τ.domain_nontrivial
 simpa using (linearIndependent (τ:=τ) (Module.finBasis R A)).fintype_card_le_finrank
namespace zi
variable {x:I→ Sol τ A} [Fintype I]
lemma of_injective (hi:Function.Injective x) (hc:Fintype.card I= finrank R A) :
   zi x:=by
 classical
 have:Nontrivial R:=τ.domain_nontrivial
 let b:=(Module.finBasis R A).reindex (Fintype.equivFinOfCardEq hc).symm
 rw [zbu b,← Matrix.isUnit_iff_isUnit_det,
   ← Matrix.linearIndependent_rows_iff_isUnit]
 exact (linearIndependent b).comp x hi
lemma bijective (h:zi x):Function.Bijective x:=by
 have:Finite (Sol τ A):=finite τ
 let:=Fintype.ofFinite (Sol τ A)
 exact (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
   le_antisymm (Fintype.card_le_of_injective x h.injective)
     (h.card.symm ▸ card_le τ)⟩
lemma zDz (h:zi x) [Fintype (Sol τ A)] :
   Fintype.card (Sol τ A)= finrank R A :=
 (Fintype.card_congr (Equiv.ofBijective x h.bijective).symm).trans h.card
end zi
open TensorProduct
lemma zkY [Algebra R K] [Algebra.IsFiniteSplit K (K ⊗[R] A)]
   [Fintype (Sol (algebraMap R K) A)] :
   Fintype.card (Sol (algebraMap R K) A)= finrank R A:=by
 obtain ⟨n,⟨e⟩⟩:=Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] A)
 have h:=(zn.ofEquiv e).comp (zn.tensor R K A)
 let f:=e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
 let x (i:Fin n):Sol (algebraMap R K) A :=
   ⟨(Pi.evalRingHom (fun _ => K) i).comp f,fun r => congrFun (h.commutes r) i⟩
 have:zi x:=h
 exact this.zDz
variable [Algebra.Etale R A] [IsAlgClosed K]
lemma card (τ:R →+* K) [Fintype (Sol τ A)] :
   Fintype.card (Sol τ A)= finrank R A:=by
 let:=τ.toAlgebra
 change Fintype.card (Sol (algebraMap R K) A)= _
 exact zkY
lemma qz (τ:R →+* K):zi (fun x:Sol τ A => x):=by
 have:Finite (Sol τ A):=finite τ
 let:=Fintype.ofFinite (Sol τ A)
 exact .of_injective (fun _ _ h => h) (card τ)
lemma zuK [Fintype I] (b:Basis I R A) (τ:R →+* K) :
   ∃ x:I→ Sol τ A,zi x:=by
 have:Nontrivial R:=τ.domain_nontrivial
 have:Finite (Sol τ A):=finite τ
 let:=Fintype.ofFinite (Sol τ A)
 exact ⟨_,(qz τ).reindex (Fintype.equivOfCardEq
   (by rw [card τ,finrank_eq_card_basis b]))⟩
end Field
end Sol
open scoped Matrix
variable {I J:Type}
lemma Sol.zi.discr [Fintype I] [DecidableEq I]
   [Module.Free R A] [Module.Finite R A]
   {x:I→ Sol σ A} (h:Sol.zi x) (v:I→ A) :
   σ (Algebra.discr R v)= (Matrix.of fun i j => x i (v j)).det ^ 2:=by
 rw [Algebra.discr_def,RingHom.map_det,sq]
 let M:=Matrix.of fun i j => x i (v j)
 have:σ.mapMatrix (Algebra.traceMatrix R v)= Mᵀ* M:=by
   ext i j
   change σ (Algebra.traceMatrix R v i j)= _
   simp [Algebra.traceMatrix_apply,Algebra.traceForm_apply,h.trace,Matrix.mul_apply,M]
 rw [this,Matrix.det_mul,Matrix.det_transpose]
namespace zdN
lemma isUnit_of_map_ne_zero (r:R)
   (h : ∀ (K:Type) [Field K] [IsAlgClosed K] (τ:R →+* K),τ r≠ 0) :
   IsUnit r:=by
 by_contra hn
 obtain ⟨m,hm,le⟩ :=
   Ideal.exists_le_maximal (Ideal.span {r}) (mt Ideal.span_singleton_eq_top.mp hn)
 let:=Ideal.Quotient.field m
 let K:=AlgebraicClosure (R ⧸ m)
 apply h K ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m))
 have:Ideal.Quotient.mk m r= 0 :=
   Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span rfl))
 simp [this]
lemma zAq [Algebra.Etale R A] [Fintype I] [DecidableEq I] (b:Basis I R A) :
   IsUnit (Algebra.discr R b):=by
 have:=Module.Finite.of_basis b
 have:=Module.Free.of_basis b
 refine isUnit_of_map_ne_zero _ fun K _ _ τ => ?_
 obtain ⟨x,h⟩:=Sol.zuK b τ
 rw [h.discr]
 exact ((Sol.zi.zbu b).mp h).pow 2 |>.ne_zero
def Dual (b c:Basis I R A):Prop :=
 ∀ a i,Algebra.trace R A (a* c i)= b.repr a i
lemma dual_iff [DecidableEq I] (b c:Basis I R A) :
   Dual b c↔ ∀ i j,Algebra.trace R A (b i* c j)= if i= j then 1 else 0:=by
 constructor
 · intro h i j;rw [h (b i) j,Basis.repr_self,Finsupp.single_apply]
 · intro h a i
   have H:Algebra.traceForm R A (c i)= b.coord i:=by
     refine b.ext fun j => ?_
     rw [Algebra.traceForm_apply,mul_comm,h]
     simp [Finsupp.single_apply]
   rw [mul_comm,← Algebra.traceForm_apply,H]
   rfl
lemma ztw [Fintype I] [DecidableEq I]
   (b:Basis I R A) (h:IsUnit (Algebra.discr R b)) :
   ∃ c:Basis I R A,Dual b c:=by
 have hM:IsUnit (LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A)).det:=by
   have eq:LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A) =
       Algebra.traceMatrix R b:=by
     ext i j
     rw [LinearMap.toMatrix_apply,Algebra.traceMatrix_apply]
     simp [Algebra.traceForm_apply,mul_comm]
   rw [eq,← Algebra.discr_def]
   exact h
 let e:=LinearEquiv.ofIsUnitDet hM
 refine ⟨b.dualBasis.map e.symm,fun a i => ?_⟩
 rw [mul_comm,← Algebra.traceForm_apply,Basis.map_apply]
 change e _ a= _
 rw [LinearEquiv.apply_symm_apply]
 simp
lemma zoK [Finite I] [Algebra.Etale R A] (b:Basis I R A) :
   ∃ c:Basis I R A,Dual b c:=by
 classical
 let:=Fintype.ofFinite I
 exact ztw b (zAq b)
def dual [Finite I] [Algebra.Etale R A] (b:Basis I R A):Basis I R A :=
 (zoK b).choose
lemma zCL [Finite I] [Algebra.Etale R A] (b:Basis I R A) :
   Dual b (dual b) :=
 (zoK b).choose_spec
namespace Dual
variable {b c:Basis I R A} (d:Dual b c)
include d
lemma symm:Dual c b:=by
 classical
 rw [dual_iff] at *
 intro i j
 rw [mul_comm,d,eq_comm (a:=j)]
lemma trace (a:A) (i:I):Algebra.trace R A (a* c i)= b.repr a i:=d _ _
lemma ext {a a':A} (h : ∀ y,Algebra.trace R A (a* y)= Algebra.trace R A (a'* y)) :
   a= a' :=
 b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace,← d.trace];exact h _
lemma unique {c':Basis I R A} (d':Dual b c'):c= c':=by
 ext i
 exact d.ext fun y => by rw [mul_comm,d.trace,mul_comm,d'.trace]
lemma transpose (a:A) (i j:I) :
   b.repr (a* b i) j= c.repr (a* c j) i:=by
 rw [← d.trace,← d.symm.trace,mul_right_comm]
lemma change {f:A →+* B} (h:zn σ f) [Finite I] :
   Dual (h.basis b) (h.basis c):=by
 classical
 have:=Module.Finite.of_basis b
 have:=Module.Free.of_basis b
 rw [dual_iff] at *
 intro i j
 rw [h.basis_apply,h.basis_apply,← map_mul,← h.trace,d]
 split <;> simp
variable [Fintype I]
lemma sum_mul : ∑ i,b i* c i= 1:=by
 classical
 refine d.ext fun y => ?_
 rw [one_mul]
 conv_lhs =>
   rw [Finset.sum_mul,map_sum]
   arg 2;ext i
   rw [mul_comm,← mul_assoc,d.trace]
 rw [Algebra.trace_eq_matrix_trace b y]
 simp [Matrix.trace,Algebra.leftMulMatrix_eq_repr_mul]
lemma zbU {V:Type} [AddCommMonoid V] [Module R V]
   (f:A →ₗ[R] A →ₗ[R] V) (a:A) :
   ∑ i,f (a* b i) (c i) = ∑ i,f (b i) (a* c i):=by
 conv_lhs =>
   arg 2;ext i
   rw [← b.sum_repr (a* b i)]
 conv_rhs =>
   arg 2;ext i
   rw [← c.sum_repr (a* c i)]
 simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,d.transpose]
 rw [Finset.sum_comm]
open KaehlerDifferential
lemma eq_mul (x y:Sol σ A) (a:A) :
   (∑ i,x (b i)* y (c i))* x a= (∑ i,x (b i)* y (c i))* y a:=by
 let:=σ.toAlgebra
 let f:A →ₗ[R] A →ₗ[R] S:=LinearMap.mk₂ R (fun a b => x a* y b)
   (fun _ _ _ => by simp [add_mul])
   (fun _ _ _ => by rw [Sol.map_smul,mul_assoc,Algebra.smul_def];rfl)
   (fun _ _ _ => by simp [mul_add])
   (fun _ _ _ => by rw [Sol.map_smul,mul_left_comm,Algebra.smul_def];rfl)
 have e : ∑ i,x (a* b i)* y (c i) = ∑ i,x (b i)* y (a* c i):=d.zbU f a
 simpa only [Finset.sum_mul,Finset.mul_sum,map_mul,mul_assoc,mul_comm,mul_left_comm] using e
lemma zqo (x:Sol σ A) : ∑ i,x (b i)* x (c i)= 1:=by
 simp only [← map_mul,← map_sum,d.sum_mul,map_one]
lemma zDE [IsDomain S] {x y:Sol σ A} (h:x≠ y) :
   ∑ i,x (b i)* y (c i)= 0 :=
 by_contra fun hn => h (Sol.ext fun a => mul_left_cancel₀ hn (d.eq_mul x y a))
end Dual
end zdN
namespace Sol.zi
variable [Fintype I] {x:I→ Sol σ A} (h:Sol.zi x)
 {b c:Basis J R A} (d:zdN.Dual b c)
include h d
lemma repr (v:I→ S) (j:J) [Finite J] :
   (h.basis b).repr v j = ∑ i,v i* x i (c j):=by
 classical
 rw [basis,
   ← (d.change h.zA).trace,Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
   zhK,Matrix.trace_diagonal]
 simp [Pi.mul_apply,zyR]
lemma coord [DecidableEq J] [Finite J] (j j':J) :
   ∑ i,x i (b j)* x i (c j')= if j= j' then 1 else 0:=by
 simp only [← h.basis_apply b]
 rw [← h.repr d,Basis.repr_self,Finsupp.single_apply]
lemma dot [DecidableEq I] [Fintype J] (i i':I) :
   ∑ j,x i (b j)* x i' (c j)= if i= i' then 1 else 0:=by
 have e:=congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
 simp [Finset.sum_apply,h.repr d,Pi.single_apply] at e
 simpa only [mul_comm] using e
lemma matrix_mul [DecidableEq I] [Fintype J] :
   (Matrix.of fun i j => x i (b j))* (Matrix.of fun j i => x i (c j))= 1:=by
 ext i i'
 simp [Matrix.mul_apply,h.dot d,Matrix.one_apply]
end Sol.zi
variable [Module.Free R A] [Module.Finite R A]
namespace Sol.zi
variable {x:I→ Sol σ A} (h:Sol.zi x)
include h
end Sol.zi
end Ztv
namespace Ztv.ze.Cover
open Module Polynomial
variable {k K:Type} [Field k] [Field K] {L:Line k} (A:Cover L)
 {S:Type} [CommRing S] {ι:k →+* S} {z:S}
 {I J:Type}
def charpoly (a:A):L.R[X]:=(Algebra.lmul L.R A a).charpoly
def traceDual (b:Basis J L.R A):Basis J L.R A :=
 letI:=Module.Finite.finite_basis b
 zdN.dual b
lemma dual (b:Basis J L.R A):zdN.Dual b (A.traceDual b) :=
 letI:=Module.Finite.finite_basis b
 zdN.zCL b
lemma zmM (b:Basis J L.R A) (a:A) (i:J) :
   Algebra.trace L.R A (a* A.traceDual b i)= b.repr a i :=
 A.dual b a i
lemma zwr (p:A.Fiber ι z) (hz:IsUnit (L.d.eval₂ ι z)) (r:L.R) :
   p.val (algebraMap L.R A r)= L.eval ι z hz r :=
 (A.fiberEquiv _ hz p).commutes _
structure zi (x:I→ A.Fiber ι z):Prop where
 good:IsUnit (L.d.eval₂ ι z)
 sol:Sol.zi (fun i => A.fiberEquiv z good (x i))
variable {A}
namespace zi
variable {x:I→ A.Fiber ι z} (h:A.zi x)
def basis (b:Basis J L.R A):Basis J S (I→ S):=h.sol.basis b
@[simp] lemma basis_apply (b:Basis J L.R A) (j:J) (i:I) :
   h.basis b j i= (x i).val (b j):=h.sol.basis_apply ..
lemma zbu [Fintype I] [DecidableEq I] (b:Basis I L.R A)
   (hz:IsUnit (L.d.eval₂ ι z)) :
   A.zi x↔ IsUnit (Matrix.of fun i j => (x i).val (b j)).det :=
 ⟨fun h => (Sol.zi.zbu b).mp h.sol,
   fun hm => ⟨hz,(Sol.zi.zbu b).mpr hm⟩⟩
include h
lemma injective [Nontrivial S]:Function.Injective x :=
 fun _ _ e => h.sol.injective (congrArg _ e)
variable [Fintype I]
lemma card [Nontrivial S]:Fintype.card I= A.deg:=h.sol.card
lemma trace (a:A) :
   L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i,(x i).val a :=
 h.sol.trace a
lemma charpoly (a:A) :
   (A.charpoly a).map (L.eval ι z h.good).toRingHom = ∏ i,(X - C ((x i).val a)) :=
 h.sol.charpoly a
lemma coord [DecidableEq J] (b:Basis J L.R A) (j j':J) :
   ∑ i,(x i).val (b j)* (x i).val (A.traceDual b j') =
     if j= j' then 1 else 0 :=
 letI:=Module.Finite.finite_basis b
 h.sol.coord (A.dual b) _ _
lemma dot [DecidableEq I] [Fintype J] (b:Basis J L.R A) (i i':I) :
   ∑ j,(x i).val (b j)* (x i').val (A.traceDual b j) =
     if i= i' then 1 else 0 :=
 h.sol.dot (A.dual b) i i'
lemma matrix_mul [DecidableEq I] [Fintype J] (b:Basis J L.R A) :
   (Matrix.of fun i j => (x i).val (b j))* (Matrix.of fun j i => (x i).val (A.traceDual b j))= 1 :=
 h.sol.matrix_mul (A.dual b)
end zi
section Field
variable (A) (τ:k →+* K) (z:K)
lemma finite_fiber:Finite (A.Fiber τ z):=by
 cases isEmpty_or_nonempty (A.Fiber τ z) with
 | inl => infer_instance
 | inr h =>
   obtain ⟨⟨p,rfl⟩⟩:=h
   let e:=A.fiberEquiv _ (A.qY p)
   exact @Finite.of_equiv _ _ (Sol.finite _) e.symm
instance:Fintype (A.Fiber τ z) :=
 letI:=A.finite_fiber τ z
 Fintype.ofFinite _
lemma zir:Fintype.card (A.Fiber τ z)≤ A.deg:=by
 cases isEmpty_or_nonempty (A.Fiber τ z) with
 | inl => simp
 | inr h =>
   obtain ⟨⟨p,rfl⟩⟩:=h
   let e:=A.fiberEquiv _ (A.qY p)
   let:=Fintype.ofEquiv _ e
   rw [Fintype.card_congr e]
   exact Sol.card_le _
variable {A τ z}
lemma zi.of_injective [Fintype I] {x:I→ A.Fiber τ z}
   (hz:L.d.eval₂ τ z≠ 0)
   (hi:Function.Injective x) (hc:Fintype.card I= A.deg) :
   A.zi x :=
 ⟨hz.isUnit,.of_injective ((A.fiberEquiv z hz.isUnit).injective.comp hi) hc⟩
lemma zi.bijective [Fintype I] {x:I→ A.Fiber τ z}
   (h:A.zi x):Function.Bijective x:=by
 refine (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
   le_antisymm (Fintype.card_le_of_injective x h.injective) ?_⟩
 rw [h.card];exact A.zir ..
lemma zlk (hz:L.d.eval₂ τ z≠ 0)
   (hc:Fintype.card (A.Fiber τ z)= A.deg) :
   A.zi (fun p:A.Fiber τ z => p) :=
 .of_injective hz (fun _ _ h => h) hc
variable (A) [IsAlgClosed K]
lemma jN (hz:L.d.eval₂ τ z≠ 0):Fintype.card (A.Fiber τ z)= A.deg:=by
 let e:=A.fiberEquiv _ hz.isUnit
 let:=Fintype.ofEquiv _ e
 rw [Fintype.card_congr e]
 exact Sol.card _
lemma qz (hz:L.d.eval₂ τ z≠ 0):A.zi (fun p:A.Fiber τ z => p) :=
 zlk hz (A.jN hz)
end Field
namespace Change
variable {σ:k →+* K} {M:Line K} {B:Cover M} (e:Change σ A B)
lemma charpoly (a:A) :
   B.charpoly (e a)= (A.charpoly a).map e.line.hom :=
 (e.qG.charpoly a).symm
lemma trace (a:A) :
   Algebra.trace M.R B (e a)= e.line.hom (Algebra.trace L.R A a) :=
 (e.qG.trace a).symm
lemma traceDual (b:Basis J L.R A) :
   B.traceDual (e.basis b)= e.basis (A.traceDual b) :=
 letI:=Module.Finite.finite_basis b
 (B.dual _).unique ((A.dual b).change e.qG)
end Change
variable (A)
lemma monic_charpoly (a:A):(A.charpoly a).Monic :=
 LinearMap.charpoly_monic _
lemma zmQ (a:A):aeval a (A.charpoly a)= 0:=by
 have h:Algebra.lmul L.R A (aeval a (A.charpoly a))= 0:=by
   rw [← aeval_algHom_apply]
   exact LinearMap.aeval_self_charpoly _
 simpa using DFunLike.congr_fun h 1
@[simp] lemma zlC (a:A):(A.charpoly a).natDegree= A.deg :=
 LinearMap.charpoly_natDegree _
lemma zwj (p:A.Pt ι) (a:A) :
   (A.charpoly a).eval₂ (A.res p).toRingHom (p a)= 0:=by
 have:=congrArg p.toRingHom (A.zmQ a)
 rw [aeval_def,hom_eval₂,map_zero] at this
 exact this
end Ztv.ze.Cover
namespace Ztv.ze
open Polynomial
variable {k K:Type} [Field k] [Field K]
 {L:Line k} {U:Set K}
lemma Line.zAN (L:Line k) (τ:k →+* K) {a:L.R}
   (hU:U.Infinite)
   (h : ∀ z∈ U,∀ hz,L.eval τ z hz a= 0):a= 0:=by
 obtain ⟨n,f,hf⟩:=IsLocalization.Away.surj L.d a
 have H:(f* L.d).map τ= 0:=by
   apply Polynomial.eq_zero_of_infinite_isRoot
   apply hU.mono
   intro z hz
   rw [Set.mem_ofPred,IsRoot,eval_map,eval₂_mul]
   by_cases he:L.d.eval₂ τ z= 0
   · rw [he,mul_zero]
   have u:=congrArg (L.eval τ z (Ne.isUnit he)) hf
   rw [map_mul,h z hz,zero_mul,L.jo,L.zas] at u
   rw [← u,zero_mul]
 have:f= 0:=by simpa [L.ne] using H
 rw [this,map_zero] at hf
 exact (mul_eq_zero.mp hf).resolve_right (L.zaP.pow _).ne_zero
namespace Cover
variable (A:Cover L) (τ:k →+* K) [IsAlgClosed K]
lemma zBW (hU:U.Infinite) {a b:A}
   (h : ∀ p:A.Pt τ,A.z p∈ U→ p a= p b):a= b:=by
 refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
   (L.zAN τ hU (fun z hz hu => ?_))
 rw [map_sub,(A.qz hu.ne_zero).trace,(A.qz hu.ne_zero).trace,
   sub_eq_zero]
 exact Finset.sum_congr rfl fun p _ => by
   rw [map_mul,map_mul,h p.val (p.property.symm ▸ hz)]
lemma zrd {a b:A} (h : ∀ p:A.Pt τ,p a= p b):a= b :=
 A.zBW τ Set.infinite_univ (fun p _ => h p)
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
variable {k:Type} [Field k] {L:Line k}
def proj (A:Cover L) (ι:k →+* ℂ) (p:A.Pt ι):U (L.zN ι) :=
 ⟨A.z p,A.zyG p⟩
section
variable (A:Cover L) (ι:k →+* ℂ)
@[simp] lemma coe_proj (p:A.Pt ι):(A.proj ι p:ℂ)= A.z p:=rfl
variable {A ι}
variable {B:Cover L}
@[simp] lemma zIT (f:A →ₐ[L.R] B) (p:B.Pt ι) :
   A.proj ι (pull f p)= B.proj ι p :=
 Subtype.ext (zgJ f p)
end
class Clopen:Prop where
 zGf {k:Type} [Field k] [IsAlgClosed k] {L:Line k}
   (A:Cover L) (ι:k →+* ℂ) (S:Set (A.Pt ι)) (h:IsClopen S) :
   ∃ a:A,IsIdempotentElem a∧ ∀ p:A.Pt ι,p a= 1↔ p∈ S
class RET:Prop where
 full {k:Type} [Field k] [IsAlgClosed k] {L:Line k} {A B:Cover L}
   {ι:k →+* ℂ}
   (g:B.Pt ι→ A.Pt ι) (hc:Continuous g) (hg : ∀ p,A.z (g p)= B.z p) :
   ∃! f:A →ₐ[L.R] B,pull f= g
 zxn {k:Type} [Field k] [Algebra k ℂ]
   (L:Line k) {X:Type} [TopologicalSpace X]
   (p:X→ U (L.zN (algebraMap k ℂ))) (hp:IsCoveringMap p)
   (hf : ∀ y,(p ⁻¹' {y}).Finite) :
   ∃ K:IntermediateField k ℂ,FiniteDimensional k K ∧
   ∃ A:Cover (L.map (algebraMap k K)),∃ e:X ≃ₜ A.Pt (algebraMap K ℂ),
     ∀ x,A.z (e x)= p x
namespace RET
variable [RET]
lemma zJm
   (L:Line k) (ι:k →+* ℂ) {X:Type} [TopologicalSpace X]
   (p:X→ U (L.zN ι)) (hp:IsCoveringMap p)
   (hf : ∀ y,(p ⁻¹' {y}).Finite) :
   ∃ A:Cover L,∃ f:X→ A.Pt ι,Continuous f∧ Function.Injective f ∧
     ∀ x,A.proj ι (f x)= p x:=by
 let:=ι.toAlgebra
 obtain ⟨K,hK,A,e,he⟩:=zxn L p hp hf
 have:CharZero k:=ι.charZero
 let hL:=L.change (algebraMap k K)
 exact ⟨A.restrict hL,A.zfZ hL (ι:=algebraMap K ℂ) ∘ e,
   (A.ztc hL).comp e.continuous,
   (A.ztC hL).comp e.injective,
   fun x => Subtype.ext ((A.zAM hL _).trans (he x))⟩
end RET
section
variable {A B C:Cover L} {ι:k →+* ℂ}
private lemma zEG (p:A.Pt ι):pull (AlgHom.id L.R A) p= p:=rfl
private lemma zDn (f:B →ₐ[L.R] C) (g:A →ₐ[L.R] B) (p:C.Pt ι) :
   pull (f.comp g) p= pull g (pull f p):=rfl
end
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv.Analytic
open Set Topology Filter
open scoped ContDiff
abbrev Cn (n:ℕ):=Fin n→ ℂ
inductive Reg where
| smooth
| hol
deriving DecidableEq
namespace Reg
instance:PartialOrder Reg where
 le i j:=i= smooth∨ j= hol
 le_refl i:=by cases i <;> simp
 le_trans i j k:=by cases i <;> cases j <;> cases k <;> simp
 le_antisymm i j:=by cases i <;> cases j <;> simp
@[simp] lemma zqd (k:Reg):smooth≤ k := .inl rfl
@[simp] lemma zra (k:Reg):k≤ hol := .inr rfl
@[simp] lemma zGh : ¬ hol≤ smooth:=by rintro (h|h) <;> cases h
@[simp] lemma zCY {k:Reg}:k≤ smooth↔ k= smooth :=
 ⟨(·.antisymm (zqd k)),le_of_eq⟩
@[simp] lemma zEO {k:Reg}:hol≤ k↔ k= hol :=
 ⟨(zra k).antisymm,fun h => le_of_eq h.symm⟩
end Reg
variable {k l:Reg}
def zI {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
   [NormedSpace ℝ E] [NormedSpace ℝ F] (f:E→ F) (x:E):Prop :=
 ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ f y
namespace zI
variable {E F G:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
 [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
 {f f':E→ F} {g:F→ G} {x:E}
protected lemma contDiffAt (h:zI f x):ContDiffAt ℝ ∞ f x :=
 mem_of_mem_nhds h
protected lemma eventually (h:zI f x) : ∀ᶠ y in 𝓝 x,zI f y :=
 eventually_eventually_nhds.mpr h
protected lemma continuousAt (h:zI f x):ContinuousAt f x :=
 h.contDiffAt.continuousAt
protected lemma congr (h:zI f x) (he:f =ᶠ[𝓝 x] f'):zI f' x :=
 (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
   hy.1.congr_of_eventuallyEq hy.2
protected lemma comp (hg:zI g (f x)) (hf:zI f x) :
   zI (g ∘ f) x :=
 (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1
lemma of_contDiff (h:ContDiff ℝ ∞ f):zI f x :=
 .of_forall (fun _ => h.contDiffAt)
lemma zzw [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
   (h:AnalyticAt ℂ f x):zI f x :=
 h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
end zI
section
variable {E F G:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
 [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
 [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
 {f f':E→ F} {g:F→ G} {x:E}
def zS (k:Reg) (f:E→ F) (x:E):Prop:=match k with
 | .smooth => zI f x
 | .hol => AnalyticAt ℂ f x
namespace zS
protected lemma congr (h:zS k f x) (he:f =ᶠ[𝓝 x] f'):zS k f' x:=by
 cases k
 · exact zI.congr h he
 · exact AnalyticAt.congr h he
protected lemma comp (hg:zS k g (f x)) (hf:zS k f x) :
   zS k (g ∘ f) x:=by
 cases k
 · exact zI.comp hg hf
 · exact AnalyticAt.comp hg hf
protected lemma const {y:F}:zS k (fun _ => y) x:=by
 cases k
 · exact zI.of_contDiff contDiff_const
 · exact analyticAt_const
protected lemma id:zS k id x:=by
 cases k
 · exact zI.of_contDiff contDiff_id
 · exact analyticAt_id
variable [CompleteSpace F]
protected lemma zjb (h:zS k f x):zI f x:=by
 cases k
 · exact h
 · exact .zzw h
protected lemma mono (h:zS k f x) (le:l≤ k):zS l f x:=by
 cases l
 · exact h.zjb
 · cases Reg.zEO.mp le;exact h
protected lemma continuousAt (h:zS k f x):ContinuousAt f x :=
 h.zjb.continuousAt
protected lemma eventually (h:zS k f x) : ∀ᶠ y in 𝓝 x,zS k f y:=by
 cases k
 · exact zI.eventually h
 · exact AnalyticAt.eventually_analyticAt h
end zS
end
class zf (X:Type*) [TopologicalSpace X] where
 zv (k:Reg) {n:ℕ}:(Cn n→ X)→ Cn n→ Prop
 congr {k:Reg} {n:ℕ} {f g:Cn n→ X} {x:Cn n} :
   zv k f x→ f =ᶠ[𝓝 x] g→ zv k g x
 eventually {k:Reg} {n:ℕ} {f:Cn n→ X} {x:Cn n} :
   zv k f x → ∀ᶠ y in 𝓝 x,zv k f y
 continuousAt {k:Reg} {n:ℕ} {f:Cn n→ X} {x:Cn n} :
   zv k f x→ ContinuousAt f x
 const {k:Reg} {n:ℕ} {x:Cn n} {c:X}:zv k (fun _ => c) x
 mono {k l:Reg} {n:ℕ} {f:Cn n→ X} {x:Cn n} :
   zv k f x→ l≤ k→ zv l f x
 precomp {k:Reg} {m n:ℕ} {f:Cn n→ X} {g:Cn m→ Cn n} {x:Cn m} :
   zv k f (g x)→ zS k g x→ zv k (f ∘ g) x
export zf (zv)
namespace zf.zv
alias congr:=zf.congr
alias eventually:=zf.eventually
alias continuousAt:=zf.continuousAt
alias mono:=zf.mono
alias precomp:=zf.precomp
end zf.zv
variable {X Y Z:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [zf X] [zf Y] [zf Z]
def za (k:Reg) (f:X→ Y) (x:X):Prop :=
 ∀ᶠ y in 𝓝 x,ContinuousAt f y ∧
   ∀ ⦃l:Reg⦄,l≤ k → ∀ ⦃n:ℕ⦄ ⦃p:Cn n→ X⦄ ⦃t:Cn n⦄,
     p t= y→ zv l p t→ zv l (f ∘ p) t
def zK (k:Reg) (f:X→ Y) (s:Set X):Prop :=
 ∀ ⦃x⦄,x∈ s→ za k f x
variable {f f':X→ Y} {x:X} {g:Y→ Z}
namespace za
protected lemma eventually (h:za k f x) : ∀ᶠ y in 𝓝 x,za k f y :=
 eventually_eventually_nhds.mpr h
protected lemma continuousAt (h:za k f x):ContinuousAt f x :=
 (Filter.Eventually.self_of_nhds h).1
lemma zfi {n:ℕ} {p:Cn n→ X} {t:Cn n} (h:za k f (p t))
   (le:l≤ k) (hp:zv l p t):zv l (f ∘ p) t :=
 (Filter.Eventually.self_of_nhds h).2 le rfl hp
lemma zjh {n:ℕ} {p:Cn n→ X} {t:Cn n} (h:za k f (p t))
   (hp:zv k p t):zv k (f ∘ p) t :=
 h.zfi le_rfl hp
protected lemma mono (h:za k f x) (le:l≤ k):za l f x :=
 Eventually.mono h fun _ hy => ⟨hy.1,fun _ hl' => hy.2 (hl'.trans le)⟩
lemma qx (h:za k f x):(Ztv.Analytic.za .smooth) f x:=h.mono (Reg.zqd k)
lemma zgu (h:(Ztv.Analytic.za .hol) f x):za k f x:=h.mono (Reg.zra k)
protected lemma congr (h:za k f x) (he:f =ᶠ[𝓝 x] f'):za k f' x:=by
 filter_upwards [h,eventually_eventually_nhds.mpr he] with y hy he'
 refine ⟨hy.1.congr he',?_⟩
 rintro _ le _ _ _ rfl hp
 exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')
protected lemma comp (hg:za k g (f x)) (hf:za k f x):za k (g ∘ f) x:=by
 filter_upwards [hf.eventually,hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
 refine ⟨hg'.continuousAt.comp hf'.continuousAt,?_⟩
 rintro _ le _ p t rfl hp
 exact hg'.zfi (p:=f ∘ p) le (hf'.zfi le hp)
end za
lemma zbE {c:Y}:za k (fun _ => c) x :=
 Eventually.of_forall fun _ => ⟨continuousAt_const,fun _ _ _ _ _ _ _ => zf.const⟩
lemma zak:za k (fun x => x) x :=
 Eventually.of_forall fun _ => ⟨continuousAt_id,fun _ _ _ _ _ _ hp => hp⟩
variable {s t:Set X} {u:Set Y}
namespace zK
protected lemma continuousOn (h:zK k f s):ContinuousOn f s :=
 fun _ hx => (h hx).continuousAt.continuousWithinAt
protected lemma mono (h:zK k f s) (ht:t⊆ s):zK k f t:=fun _ hx => h (ht hx)
protected lemma of_le (h:zK k f s) (le:l≤ k):zK l f s :=
 fun _ hx => (h hx).mono le
end zK
lemma zqx:zK k id s:=fun _ _ => zak
section Initial
variable {A:Type*} [TopologicalSpace A] {I:Type*} {T:I→ Type*}
 [∀ i,TopologicalSpace (T i)] [∀ i,zf (T i)]
 (pr : ∀ i,A→ T i) (d:I→ Set A)
def zf.initial:zf A where
 zv k _ p t :=
   ∀ᶠ b in 𝓝 t,ContinuousAt p b∧ ∀ i,p b∈ d i→ zv k (pr i ∘ p) b
 congr h he:=by
   filter_upwards [h,he,eventually_eventually_nhds.mpr he] with b hb he' he''
   refine ⟨hb.1.congr he'',fun i hi => ?_⟩
   rw [← he'] at hi
   exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
 eventually:=eventually_eventually_nhds.mpr
 continuousAt h:=(Eventually.self_of_nhds h).1
 const:=Eventually.of_forall fun _ => ⟨continuousAt_const,fun _ _ => zf.const⟩
 mono h le:=h.mono fun _ hb => ⟨hb.1,fun i hi => (hb.2 i hi).mono le⟩
 precomp hp hg:=by
   filter_upwards [hg.continuousAt.tendsto.eventually hp,hg.eventually] with b hb hg'
   exact ⟨hb.1.comp hg'.continuousAt,fun i hi => (hb.2 i hi).precomp hg'⟩
lemma znQ (i:I) (hd:IsOpen (d i)) (hc:ContinuousOn (pr i) (d i)) :
   letI:=zf.initial pr d
   zK k (pr i) (d i):=by
 intro a ha
 filter_upwards [hd.eventually_mem ha] with b hb
 refine ⟨hc.continuousAt (hd.mem_nhds hb),?_⟩
 rintro l _ _ _ _ rfl hp
 exact (Eventually.self_of_nhds hp).2 i hb
lemma znN {h:X→ A}
   (hreg : ∀ᶠ y in 𝓝 x,ContinuousAt h y ∧
     ∀ i,h y∈ d i→ za k (pr i ∘ h) y) :
   letI:=zf.initial pr d
   za k h x:=by
 filter_upwards [hreg,eventually_eventually_nhds.mpr hreg] with y hy hy'
 refine ⟨hy.1,?_⟩
 rintro l le _ p t rfl hp
 filter_upwards [hp.continuousAt.tendsto.eventually hy',hp.eventually] with b hb hp'
 exact ⟨hb.1.comp hp'.continuousAt,fun i hi => (hb.2 i hi).zfi le hp'⟩
end Initial
section Induced
variable {A:Type*} [TopologicalSpace A] (j:A→ Y)
def zf.induced:zf A :=
 zf.initial (fun _:Unit => j) (fun _ => univ)
lemma znM (hj:Continuous j) {a:A} :
   letI:=zf.induced j
   za k j a :=
 znQ (k:=k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)
lemma ztk {h:X→ A} (hc : ∀ᶠ y in 𝓝 x,ContinuousAt h y)
   (hreg:za k (j ∘ h) x) :
   letI:=zf.induced j
   za k h x :=
 znN (fun _:Unit => j) (fun _ => univ)
   ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1,fun _ _ => hy.2⟩)
lemma zhD (hj:IsInducing j) {h:X→ A} :
   letI:=zf.induced j
   za k h x↔ za k (j ∘ h) x:=by
 let:=zf.induced j
 refine ⟨fun hh => (znM j hj.continuous).comp hh,fun hh =>
   ztk j ?_ hh⟩
 exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt
end Induced
section Subtype
instance {p:X→ Prop}:zf (Subtype p) :=
 zf.induced Subtype.val
lemma zby {p:Y→ Prop} {h:X→ Subtype p} :
   za k h x↔ za k (fun x => (h x:Y)) x :=
 zhD Subtype.val (IsInducing.subtypeVal (t:={y | p y}))
lemma zbo {p:X→ Prop} {x:Subtype p} :
   za k (fun y => y.1) x :=
 znM Subtype.val continuous_subtype_val
lemma za.restrict (hf:za k f x) (hx:x∈ s) :
   za k (s.domRestrict f) ⟨x,hx⟩ :=
 hf.comp (f:=Subtype.val) zbo
end Subtype
instance:zf (X × Y) where
 zv k _ p t:=zv k (Prod.fst ∘ p) t∧ zv k (Prod.snd ∘ p) t
 congr h he:=⟨h.1.congr (he.fun_comp _),h.2.congr (he.fun_comp _)⟩
 eventually h:=h.1.eventually.and h.2.eventually
 continuousAt h:=h.1.continuousAt.prodMk_nhds h.2.continuousAt
 mono h le:=⟨h.1.mono le,h.2.mono le⟩
 precomp hp hg:=⟨hp.1.precomp hg,hp.2.precomp hg⟩
 const:=⟨zf.const,zf.const⟩
lemma zoY {n:ℕ} {p:Cn n→ X × Y} {t:Cn n} :
   zv k p t↔ zv k (Prod.fst ∘ p) t∧ zv k (Prod.snd ∘ p) t:=Iff.rfl
lemma zcH {xy:X × Y}:za k Prod.fst xy :=
 Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt,fun _ _ _ _ _ _ hp => hp.1⟩
lemma zcI {xy:X × Y}:za k Prod.snd xy :=
 Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt,fun _ _ _ _ _ _ hp => hp.2⟩
lemma za.prodMk {h:X→ Z} (hf:za k f x) (hh:za k h x) :
   za k (fun x => (f x,h x)) x:=by
 filter_upwards [hf,hh] with y hf' hh'
 exact ⟨hf'.1.prodMk_nhds hh'.1,fun _ le _ _ _ he hp =>
   ⟨hf'.2 le he hp,hh'.2 le he hp⟩⟩
section Pi
variable {I:Type*} {T:I→ Type*} [∀ i,TopologicalSpace (T i)] [∀ i,zf (T i)]
 {h:X → ∀ i,T i}
instance:zf (∀ i,T i) :=
 zf.initial (fun i h => h i) (fun _ => univ)
lemma zbD (i:I) {a : ∀ i,T i}:za k (fun u => u i) a :=
 znQ (k:=k) (fun i (h : ∀ i,T i) => h i) (fun _ => univ) i isOpen_univ
   (continuous_apply i).continuousOn (mem_univ a)
lemma za.apply (hh:za k h x) (i:I):za k (fun x => h x i) x :=
 (zbD i).comp hh
lemma zbN :
   za k h x↔ ∀ᶠ y in 𝓝 x,∀ i,za k (fun x => h x i) y :=
 ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
   fun hh => znN (fun i (h : ∀ i,T i) => h i) (fun _ => univ)
     (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt,fun i _ => hy i⟩)⟩
lemma zqv [Finite I] :
   za k h x↔ ∀ i,za k (fun x => h x i) x :=
 ⟨fun hh => hh.apply,
   fun hh => zbN.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩
lemma za.pi [Finite I] (hh : ∀ i,za k (fun x => h x i) x) :
   za k (fun x i => h x i) x :=
 zqv.mpr hh
lemma zpZ [Finite I] {n:ℕ} {p:Cn n → ∀ i,T i} {t:Cn n} :
   zv k p t↔ ∀ i,zv k (fun t => p t i) t:=by
 refine ⟨fun hp i => (zbD i).zjh hp,fun hp => ?_⟩
 have he : ∀ᶠ b in 𝓝 t,∀ i,zv k (fun t => p t i) b :=
   eventually_all.mpr fun i => (hp i).eventually
 exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt),fun i _ => hb i⟩
end Pi
class IsSmoothModel (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [zf E]:Prop where
 jn {n:ℕ} {f:Cn n→ E} {x:Cn n} :
   zv .smooth f x↔ zI f x
class qo (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedSpace ℂ E] [zf E]:Prop extends IsSmoothModel E where
 jP {n:ℕ} {f:Cn n→ E} {x:Cn n}:zv .hol f x↔ AnalyticAt ℂ f x
export IsSmoothModel (jn)
export qo (jP)
section
variable (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
def zf.ofReal:zf E where
 zv _:=zI
 congr:=zI.congr
 eventually:=zI.eventually
 continuousAt:=zI.continuousAt
 const := .of_contDiff contDiff_const
 mono h _:=h
 precomp h hg:=h.comp hg.zjb
instance : @IsSmoothModel E _ _ (zf.ofReal E):=by
 let:=zf.ofReal E
 exact { jn := .rfl}
variable [NormedSpace ℂ E] [CompleteSpace E]
def zf.ofComplex:zf E where
 zv k:=zS k
 congr:=zS.congr
 eventually:=zS.eventually
 continuousAt:=zS.continuousAt
 const := .const
 mono:=zS.mono
 precomp:=zS.comp
instance ztG : @qo E _ _ _ (zf.ofComplex E):=by
 let:=zf.ofComplex E
 exact { jn := .rfl,jP := .rfl}
end
instance:zf ℂ:=zf.ofComplex ℂ
instance:qo ℂ:=ztG ℂ
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
 [NormedSpace ℝ E] [NormedSpace ℝ F] [zf E] [zf F]
lemma zfI [NormedSpace ℂ E] [qo E] {n:ℕ} {p:Cn n→ E} {t:Cn n} :
   zv k p t↔ zS k p t:=by
 cases k
 · exact jn
 · exact jP
instance [IsSmoothModel E] [IsSmoothModel F]:IsSmoothModel (E × F) where
 jn:=by
   intros
   rw [zoY,jn,jn]
   constructor
   · rintro ⟨h₁,h₂⟩
     exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
   · intro h
     exact ⟨Eventually.mono h fun _ hb => hb.fst,Eventually.mono h fun _ hb => hb.snd⟩
instance [NormedSpace ℂ E] [NormedSpace ℂ F] [qo E] [qo F] :
   qo (E × F) where
 toIsSmoothModel:=inferInstance
 jP:=by
   intros
   rw [zoY,jP,jP]
   exact ⟨fun h => h.1.prod h.2,fun h =>
     ⟨analyticAt_fst.comp h,analyticAt_snd.comp h⟩⟩
section
variable {I:Type*} [Fintype I] {T:I→ Type*}
 [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,zf (T i)]
instance [∀ i,IsSmoothModel (T i)]:IsSmoothModel (∀ i,T i) where
 jn:=by
   intros
   rw [zpZ]
   simp only [jn,zI,contDiffAt_pi,eventually_all]
instance [∀ i,NormedSpace ℂ (T i)] [∀ i,qo (T i)] :
   qo (∀ i,T i) where
 toIsSmoothModel:=inferInstance
 jP:=by
   intro n p t
   rw [zpZ]
   simp only [jP]
   exact (analyticAt_pi_iff (f:=fun i t => p t i)).symm
end
lemma zjE {n:ℕ} {p:Cn n→ X} {t:Cn n} :
   za k p t↔ zv k p t:=by
 constructor
 · intro h
   have hid:zv k id t:=zfI.mpr .id
   exact h.zjh (p:=id) hid
 · intro hp
   filter_upwards [hp.eventually] with b hb
   refine ⟨hb.continuousAt,?_⟩
   rintro l le _ _ _ rfl hq
   exact (hb.mono le).precomp (zfI.mp hq)
alias ⟨za.zjQ,zf.zv.qF⟩:=zjE
instance:zf ℝ:=zf.induced Complex.ofReal
lemma zck {h:X→ ℝ} :
   za k (fun x => (h x:ℂ)) x↔ za k h x :=
 (zhD _ Complex.isometry_ofReal.isEmbedding.isInducing).symm
lemma za.ofReal {h:X→ ℝ} (hh:za k h x) :
   za k (fun x => (h x:ℂ)) x:=zck.mpr hh
instance:IsSmoothModel ℝ where
 jn:=by
   intro n p t
   rw [← zjE,← zck,zjE,jn]
   exact ⟨fun h => (zI.of_contDiff Complex.reCLM.contDiff).comp h,
     fun h => (zI.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩
lemma zI.qx [IsSmoothModel E] [IsSmoothModel F]
   {f:E→ F} {x:E} (h:zI f x):(Ztv.Analytic.za .smooth) f x:=by
 filter_upwards [h.eventually] with y hy
 refine ⟨hy.continuousAt,?_⟩
 rintro l le _ _ _ rfl hp
 cases Reg.zCY.mp le
 exact jn.mpr (hy.comp (jn.mp hp))
lemma zdg [IsSmoothModel E] [IsSmoothModel F]
   {f:E→ F} {x:E} (h:ContDiff ℝ ∞ f):(Ztv.Analytic.za .smooth) f x :=
 (zI.of_contDiff h).qx
section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [qo E] [qo F]
 [CompleteSpace F] {f:E→ F} {x:E}
lemma zS.qF (h:zS k f x):za k f x:=by
 filter_upwards [h.eventually] with y hy
 refine ⟨hy.continuousAt,?_⟩
 rintro l le _ _ _ rfl hp
 exact zfI.mpr ((hy.mono le).comp (zfI.mp hp))
lemma zhp (h:AnalyticAt ℂ f x):(Ztv.Analytic.za .hol) f x :=
 zS.qF h
end
end Ztv.Analytic
end
end
end
section
section
noncomputable section
open Topology Filter Ztv.Analytic
namespace Ztv.Sol
variable {R A B:Type*} [CommRing R] [CommRing A] [Algebra R A]
 [CommRing B] [Algebra R B]
 {ι:R →+* ℂ}
 {X:Type*} [TopologicalSpace X] [zf X] {x:X} {k:Reg}
instance:zf (Sol ι A) :=
 zf.induced (fun y => (y:A→ ℂ))
lemma zfw {f:X→ Sol ι A} :
   za k (fun x => (f x:A→ ℂ)) x↔ za k f x :=
 (zhD _ isEmbedding.isInducing).symm
lemma zeb {f:X→ Sol ι A} :
   za k f x↔ ∀ᶠ y in 𝓝 x,∀ a:A,za k (fun x => f x a) y :=
 zfw.symm.trans zbN
lemma zbD (p:Sol ι A) (a:A):za k (fun y => y a) p :=
 (zfw.mpr zak).apply a
lemma zCu (p:Sol ι B) (f:A →ₐ[R] B) :
   za k (fun y => y.comp f) p :=
 zeb.mpr <| Eventually.of_forall fun _ a => zbD _ (f a)
end Ztv.Sol
end
end
end
section
section
noncomputable section
namespace Ztv.Analytic
open Set Topology Filter
open scoped ContDiff
variable {k:Reg}

section Model
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
 [NormedSpace ℝ E] [NormedSpace ℝ F] [zf E] [zf F]
 {f:E→ F} {x:E}
section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]
variable [FiniteDimensional ℝ E]
end Smooth
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [qo E] [qo F]
lemma zsp (hs:(Ztv.Analytic.za .smooth) f x)
   (ha : ∀ᶠ y in 𝓝 x,AnalyticAt ℂ f y):(Ztv.Analytic.za .hol) f x:=by
 filter_upwards [hs.eventually,ha] with y hs' ha'
 refine ⟨hs'.continuousAt,?_⟩
 rintro (_|_) _ _ _ _ rfl hp
 · exact hs'.zjh hp
 · exact jP.mpr (ha'.comp (jP.mp hp))
lemma zdq (hs:ContDiff ℂ ∞ f) (ha : ∀ x,AnalyticAt ℂ f x) :
   za k f x :=
 (zsp (zdg (hs.restrict_scalars ℝ))
   (Eventually.of_forall ha)).zgu
lemma zjp (L:E ≃L[ℂ] F):za k (fun x => L x) x :=
 zdq L.contDiff L.analyticAt
variable [FiniteDimensional ℂ E]
lemma za.analyticAt (hf:(Ztv.Analytic.za .hol) f x):AnalyticAt ℂ f x:=by
 let e:E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
   (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
 have hf':(Ztv.Analytic.za .hol) f (e.symm (e x)):=by simpa using hf
 have h:AnalyticAt ℂ (f ∘ e.symm) (e x) :=
   jP.mp (hf'.comp (zjp _)).zjQ
 exact (h.comp (e.analyticAt x)).congr
   (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))
variable [CompleteSpace F]
lemma zdX:(Ztv.Analytic.za .hol) f x↔ AnalyticAt ℂ f x :=
 ⟨za.analyticAt,zhp⟩
end Model
class zet (k:Reg) (Y:Type*) [TopologicalSpace Y] [zf Y] [Add Y]:Prop where
 zgm {y:Y × Y}:za k (fun z => z.1+ z.2) y
class zeu (k:Reg) (Y:Type*) [TopologicalSpace Y] [zf Y] [Neg Y]:Prop where
 zgn {y:Y}:za k Neg.neg y
class zbj (k:Reg) (Y:Type*) [TopologicalSpace Y] [zf Y] [Mul Y]:Prop where
 zec {y:Y × Y}:za k (fun z => z.1* z.2) y
class zdU (k:Reg) (Y:Type*) [TopologicalSpace Y] [zf Y] [Zero Y] [Inv Y]:Prop where
 zjq {y:Y}:y≠ 0→ za k Inv.inv y
class zcQ (k:Reg) (R Y:Type*) [TopologicalSpace R] [zf R]
   [TopologicalSpace Y] [zf Y] [SMul R Y]:Prop where
 zdR {y:R × Y}:za k (fun z => z.1 • z.2) y
variable {X Y:Type*} [TopologicalSpace X] [zf X] [TopologicalSpace Y] [zf Y]
 {x:X}
namespace za
variable {f g:X→ Y}
protected lemma add [Add Y] [zet k Y] (hf:za k f x) (hg:za k g x) :
   za k (fun x => f x+ g x) x :=
 zet.zgm.comp (hf.prodMk hg)
protected lemma neg [Neg Y] [zeu k Y] (hf:za k f x) :
   za k (fun x => - f x) x :=
 zeu.zgn.comp hf
protected lemma mul [Mul Y] [zbj k Y] (hf:za k f x) (hg:za k g x) :
   za k (fun x => f x* g x) x :=
 zbj.zec.comp (hf.prodMk hg)
protected lemma inv [Zero Y] [Inv Y] [zdU k Y] (hf:za k f x) (h:f x≠ 0) :
   za k (fun x => (f x)⁻¹) x :=
 (zdU.zjq h).comp hf
protected lemma div [GroupWithZero Y] [zbj k Y] [zdU k Y]
   (hf:za k f x) (hg:za k g x) (h:g x≠ 0) :
   za k (fun x => f x / g x) x:=by
 simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)
protected lemma pow [Monoid Y] [zbj k Y] (hf:za k f x) (n:ℕ) :
   za k (fun x => f x ^ n) x:=by
 induction n with
 | zero => simp only [pow_zero];exact zbE
 | succ n ih => simp only [pow_succ];exact ih.mul hf
protected lemma smul {R:Type*} [TopologicalSpace R] [zf R] [SMul R Y] [zcQ k R Y]
   {c:X→ R} (hc:za k c x) (hf:za k f x) :
   za k (fun x => c x • f x) x :=
 zcQ.zdR.comp (hc.prodMk hf)
end za
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [zf E]
 {A:Type*} [NormedRing A] [zf A]
section Complex
variable [NormedSpace ℂ E] [qo E]
 [NormedAlgebra ℂ A] [NormedSpace ℝ A] [qo A]
instance:zet k E where
 zgm:=zdq (contDiff_fst.add contDiff_snd)
   fun _ => analyticAt_fst.add analyticAt_snd
instance:zeu k E where
 zgn:=zdq contDiff_id.neg fun _ => analyticAt_id.neg
instance:zbj k A where
 zec:=zdq (contDiff_fst.mul contDiff_snd)
   fun _ => analyticAt_fst.mul analyticAt_snd
instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E]:zcQ k A E where
 zdR:=zdq (contDiff_fst.smul contDiff_snd)
   fun _ => analyticAt_fst.smul analyticAt_snd
end Complex
variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]
instance:zet .smooth E where
 zgm:=zdg (contDiff_fst.add contDiff_snd)
instance:zeu .smooth E where
 zgn:=zdg contDiff_id.neg
instance:zbj .smooth A where
 zec:=zdg (contDiff_fst.mul contDiff_snd)
instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]:zcQ .smooth A E where
 zdR:=zdg (contDiff_fst.smul contDiff_snd)
end
instance:zdU k ℂ where
 zjq h:=(zhp (analyticAt_inv h)).zgu
instance:zet k ℝ where
 zgm:=by
   intro
   rw [← zck]
   simp only [Complex.ofReal_add]
   exact zcH.ofReal.add zcI.ofReal
instance:zeu k ℝ where
 zgn:=by
   intro
   rw [← zck]
   simp only [Complex.ofReal_neg]
   exact zak.ofReal.neg
instance:zbj k ℝ where
 zec:=by
   intro
   rw [← zck]
   simp only [Complex.ofReal_mul]
   exact zcH.ofReal.mul zcI.ofReal
instance:zdU k ℝ where
 zjq h:=by
   rw [← zck]
   simp only [Complex.ofReal_inv]
   exact zak.ofReal.inv (Complex.ofReal_ne_zero.mpr h)
instance:zcQ k ℝ ℝ where
 zdR:=zbj.zec
instance (priority:=900) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedSpace ℂ E] [zf E] [qo E]:zcQ k ℝ E where
 zdR:=by
   intro y
   have h:za k (fun z:ℝ × E => (z.1:ℂ) • z.2) y:=zcH.ofReal.smul zcI
   exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)
end Ztv.Analytic
end
end
end
section
section
noncomputable section
namespace Ztv.Analytic
open Set Topology Filter
open scoped ContDiff
structure zJ (k:Reg) (X Y:Type*) [TopologicalSpace X] [zf X]
   [TopologicalSpace Y] [zf Y] extends OpenPartialHomeomorph X Y where
 zaU:zK k toOpenPartialHomeomorph source
 zbg:zK k toOpenPartialHomeomorph.symm target
abbrev zD (X Y:Type*) [TopologicalSpace X] [zf X]
   [TopologicalSpace Y] [zf Y]:=zJ .hol X Y
variable {k l:Reg}
 {X Y Z W:Type*}
 [TopologicalSpace X] [zf X] [TopologicalSpace Y] [zf Y]
 [TopologicalSpace Z] [zf Z] [TopologicalSpace W] [zf W]
 {x:X} {y:Y}
namespace zJ
variable (e:zJ k X Y)
def coeFn:X→ Y:=e.toOpenPartialHomeomorph
instance:CoeFun (zJ k X Y) fun _ => X→ Y:=⟨coeFn⟩
protected def symm:zJ k Y X :=
 ⟨e.toOpenPartialHomeomorph.symm,e.zbg,e.zaU⟩
@[simp] lemma symm_symm:e.symm.symm= e:=rfl
@[simp] lemma symm_source:e.symm.source= e.target:=rfl
@[simp] lemma symm_target:e.symm.target= e.source:=rfl
@[simp] lemma zFn : ⇑e.toOpenPartialHomeomorph= e:=rfl
@[simp] lemma zFl : ⇑e.toOpenPartialHomeomorph.symm= e.symm:=rfl
@[simp] lemma map_source (hx:x∈ e.source):e x∈ e.target:=e.map_source' hx
@[simp] lemma map_target (hy:y∈ e.target):e.symm y∈ e.source:=e.map_target' hy
@[simp] lemma left_inv (hx:x∈ e.source):e.symm (e x)= x:=e.left_inv' hx
@[simp] lemma right_inv (hy:y∈ e.target):e (e.symm y)= y:=e.right_inv' hy
lemma zeL (hx:x∈ e.source) : ∀ᶠ z in 𝓝 x,e.symm (e z)= z :=
 (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
lemma zkN (hy:y∈ e.target) : ∀ᶠ z in 𝓝 y,e (e.symm z)= z :=
 e.symm.zeL hy
lemma qF (hx:x∈ e.source):za k (fun x => e x) x:=e.zaU hx
lemma zbI (hy:y∈ e.target):za k (fun y => e.symm y) y :=
 e.symm.qF hy
lemma qx (hx:x∈ e.source):(Ztv.Analytic.za .smooth) e x:=(e.qF hx).qx
lemma zim (le:l≤ k) (hx:x∈ e.source) {g:Y→ Z} :
   za l (g ∘ e) x↔ za l g (e x):=by
 refine ⟨fun h => ?_,fun h => h.comp ((e.qF hx).mono le)⟩
 have he:=e.map_source hx
 have h':za l (g ∘ e) (e.symm (e x)):=(e.left_inv hx).symm ▸ h
 exact (h'.comp ((e.zbI he).mono le)).congr
   ((e.zkN he).mono fun _ hy => congrArg g hy)
def ofLE (le:l≤ k):zJ l X Y :=
 ⟨e.toOpenPartialHomeomorph,e.zaU.of_le le,e.zbg.of_le le⟩
@[simp] lemma zIe (le:l≤ k):(e.ofLE le).source= e.source:=rfl
@[simp] lemma zIf (le:l≤ k):(e.ofLE le).target= e.target:=rfl
@[simp] lemma coe_ofLE (le:l≤ k) : ⇑(e.ofLE le)= e:=rfl
@[simp] lemma zHg (le:l≤ k) : ⇑(e.ofLE le).symm= e.symm:=rfl
section
variable (k X)
protected def refl:zJ k X X :=
 ⟨.refl _,zqx,zqx⟩
@[simp] lemma refl_source:(zJ.refl k X).source= univ:=rfl
@[simp] lemma refl_target:(zJ.refl k X).target= univ:=rfl
@[simp] lemma refl_symm:(zJ.refl k X).symm= zJ.refl k X:=rfl
@[simp] lemma coe_refl : ⇑(zJ.refl k X)= id:=rfl
end
section
variable (e':zJ k Y Z)
protected def trans:zJ k X Z where
 toOpenPartialHomeomorph:=e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
 zaU:=by
   rw [OpenPartialHomeomorph.trans_source]
   exact fun _ hx => (e'.qF hx.2).comp (e.qF hx.1)
 zbg:=by
   rw [OpenPartialHomeomorph.trans_target]
   exact fun _ hz => (e.zbI hz.2).comp (e'.zbI hz.1)
@[simp] lemma trans_source:(e.trans e').source= e.source∩ e ⁻¹' e'.source :=
 OpenPartialHomeomorph.trans_source _ _
@[simp] lemma trans_target:(e.trans e').target= e'.target∩ e'.symm ⁻¹' e.target :=
 OpenPartialHomeomorph.trans_target _ _
@[simp] lemma coe_trans : ⇑(e.trans e')= e' ∘ e:=rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm= e.symm ∘ e'.symm:=rfl
end
section
variable (s:Set X)
protected def restr:zJ k X Y where
 toOpenPartialHomeomorph:=e.toOpenPartialHomeomorph.restr s
 zaU:=by
   rw [OpenPartialHomeomorph.restr_source]
   exact e.zaU.mono inter_subset_left
 zbg:=by
   rw [OpenPartialHomeomorph.restr_target]
   exact e.zbg.mono inter_subset_left
@[simp] lemma restr_source:(e.restr s).source= e.source∩ interior s :=
 OpenPartialHomeomorph.restr_source _ _
@[simp] lemma restr_target:(e.restr s).target= e.target∩ e.symm ⁻¹' interior s :=
 OpenPartialHomeomorph.restr_target _ _
@[simp] lemma zIG : ⇑(e.restr s)= e:=rfl
@[simp] lemma zGT : ⇑(e.restr s).symm= e.symm:=rfl
end
section
variable (e':zJ k Z W)
protected def prod:zJ k (X × Z) (Y × W) where
 toOpenPartialHomeomorph:=e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
 zaU _ h:=((e.qF h.1).comp zcH).prodMk ((e'.qF h.2).comp zcI)
 zbg _ h:=((e.zbI h.1).comp zcH).prodMk ((e'.zbI h.2).comp zcI)
@[simp] lemma prod_source:(e.prod e').source= e.source ×ˢ e'.source:=rfl
@[simp] lemma prod_target:(e.prod e').target= e.target ×ˢ e'.target:=rfl
@[simp] lemma prod_apply (x:X × Z):e.prod e' x= (e x.1,e' x.2):=rfl
@[simp] lemma prod_symm_apply (y:Y × W) :
   (e.prod e').symm y= (e.symm y.1,e'.symm y.2):=rfl
end
section
variable (h:X ≃ₜ Y) (h₁ : ∀ x,za k h x) (h₂ : ∀ y,za k h.symm y)
def zaC:zJ k X Y :=
 ⟨h.toOpenPartialHomeomorph,fun _ _ => h₁ _,fun _ _ => h₂ _⟩
@[simp] lemma zFO:(zaC h h₁ h₂).source= univ:=rfl
@[simp] lemma zFP:(zaC h h₁ h₂).target= univ:=rfl
@[simp] lemma zGp : ⇑(zaC h h₁ h₂)= h:=rfl
@[simp] lemma zFA : ⇑(zaC h h₁ h₂).symm= h.symm:=rfl
end
end zJ
section
variable (e:PartialEquiv X Y) (hs:IsOpen e.source) (ht:IsOpen e.target)
 (hf:zK k e e.source) (hg:zK k e.symm e.target)
def zJ.znj:zJ k X Y where
 toPartialEquiv:=e
 continuousOn_toFun:=hf.continuousOn
 continuousOn_invFun:=hg.continuousOn
 open_source:=hs
 open_target:=ht
 zaU:=hf
 zbg:=hg
end
section
variable (s:Set X) (hs:s.Nonempty)
def zD.subtype:zD s X:=by
 classical
 let g:X→ s:=fun x => if h:x∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
 have hg : ∀ x∈ interior s,(g x:X)= x :=
   fun x hx => by simp [g,interior_subset hx]
 let e:PartialEquiv s X:={
   toFun:=Subtype.val
   invFun:=g
   source:=Subtype.val ⁻¹' interior s
   target:=interior s
   map_source':=fun _ hx => hx
   map_target':=fun x hx => show (g x:X)∈ interior s by rwa [hg x hx]
   left_inv':=fun _ hx => Subtype.ext (hg _ hx)
   right_inv':=fun _ hx => hg _ hx
 }
 exact zJ.znj e (isOpen_interior.preimage continuous_subtype_val)
   isOpen_interior (fun _ _ => zbo)
   (fun _ hx => zby.mpr <| zak.congr
     ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))
@[simp] lemma zD.zGZ:(zD.subtype s hs).source= Subtype.val ⁻¹' interior s :=
 rfl
@[simp] lemma zD.zHa:(zD.subtype s hs).target= interior s:=rfl
@[simp] lemma zD.coe_subtype : ⇑(zD.subtype s hs)= Subtype.val:=rfl
end
namespace zf
variable {A:Type*} [TopologicalSpace A] {I:Type*} {T:I→ Type*}
 [∀ i,TopologicalSpace (T i)] [∀ i,zf (T i)]
 (e : ∀ i,OpenPartialHomeomorph A (T i))
end zf
section
variable {𝕜 E F:Type*} [NontriviallyNormedField 𝕜]
 [NormedAddCommGroup E] [NormedAddCommGroup F] [zf E] [zf F]
namespace zJ
section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
 (e:zJ k E F) {x:E}
lemma zlz (hx:x∈ e.source)
   (hf:DifferentiableAt 𝕜 e x) (hg:DifferentiableAt 𝕜 e.symm (e x)) :
   Function.LeftInverse (fderiv 𝕜 e.symm (e x)) (fderiv 𝕜 e x):=by
 have h:=(hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
   ((hasFDerivAt_id x).congr_of_eventuallyEq (e.zeL hx))
 exact fun v => DFunLike.congr_fun h v
def zyX (hx:x∈ e.source)
   (hf:DifferentiableAt 𝕜 e x) (hg:DifferentiableAt 𝕜 e.symm (e x)):E ≃L[𝕜] F :=
 .equivOfInverse (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
   (e.zlz hx hf hg)
   (by simpa only [Function.RightInverse,symm_symm,e.left_inv hx] using
     e.symm.zlz (e.map_source hx) hg (by simpa [e.left_inv hx] using hf))
end
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {x:E}
section
variable [IsSmoothModel E] [IsSmoothModel F]
 [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e:zJ k E F)
end
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [qo E] [qo F]
 [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e:zD E F)
def zAg (hx:x∈ e.source):E ≃L[ℂ] F :=
 e.zyX hx (e.qF hx).analyticAt.differentiableAt
   (e.zbI (e.map_source hx)).analyticAt.differentiableAt
end zJ
namespace zD
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
 [qo E] [qo F] (L:E ≃L[ℂ] F)
def zeA:zD E F :=
 zJ.zaC L.toHomeomorph (fun _ => zjp L) (fun _ => zjp L.symm)
@[simp] lemma zHK:(zeA L).source= univ:=rfl
@[simp] lemma zHL:(zeA L).target= univ:=rfl
@[simp] lemma zIF : ⇑(zeA L)= L:=rfl
@[simp] lemma zGS : ⇑(zeA L).symm= L.symm:=rfl
end zD
end
def ql (x:X) (n:ℕ):Prop :=
 ∃ e:zD X (Cn n),x∈ e.source
class jz (X:Type*) [TopologicalSpace X] [zf X]:Prop where
 zCa (x:X) : ∃ n,ql x n
def zgv (X:Type*) [TopologicalSpace X] [zf X] (n:ℕ):Prop :=
 ∀ x:X,ql x n
def zgQ (x:X):ℕ :=
 open scoped Classical in
 if h : ∃ n,ql x n then h.choose else 0
variable {n m:ℕ}
lemma zgv.zCF (h:zgv X n):jz X :=
 ⟨fun x => ⟨n,h x⟩⟩
lemma zJ.zcz (e:zD X Y) (hx:x∈ e.source) :
   ql (e x) n↔ ql x n:=by
 constructor
 · rintro ⟨f,hf⟩
   refine ⟨e.trans f,?_⟩
   rw [e.trans_source]
   exact ⟨hx,hf⟩
 · rintro ⟨f,hf⟩
   refine ⟨e.symm.trans f,?_⟩
   rw [zJ.trans_source]
   exact ⟨e.map_source hx,mem_preimage.mpr (by rwa [e.left_inv hx])⟩
lemma ql.unique (hn:ql x n) (hm:ql x m):n= m:=by
 obtain ⟨e,hx⟩:=hn
 obtain ⟨f,hf⟩:=(e.zcz hx).mpr hm
 simpa only [Cn,Module.finrank_pi,Fintype.card_fin] using
   (f.zAg hf).toLinearEquiv.finrank_eq
lemma ql.zqI (h:ql x n):zgQ x= n:=by
 have he : ∃ n,ql x n:=⟨n,h⟩
 rw [zgQ,dif_pos he]
 exact he.choose_spec.unique h
lemma zfM [jz X] (x:X):ql x (zgQ x):=by
 obtain ⟨n,hn⟩:=jz.zCa x
 rwa [hn.zqI]
lemma zcz [jz X]:ql x n↔ zgQ x= n :=
 ⟨ql.zqI,fun h => h ▸ zfM x⟩
section Model
variable (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
 [zf E] [qo E] [FiniteDimensional ℂ E]
lemma znL:zgv E (Module.finrank ℂ E) :=
 fun x => ⟨zD.zeA (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv,mem_univ x⟩
instance (priority:=100):jz E :=
 (znL E).zCF
end Model
lemma ql.prod (hx:ql x n) (hy:ql y m):ql (x,y) (n+m):=by
 obtain ⟨e,hx⟩:=hx
 obtain ⟨f,hy⟩:=hy
 apply ((e.prod f).zcz (x:=(x,y)) ⟨hx,hy⟩).mp
 have hd:zgv (Cn n × Cn m) (n+ m):=by
   simpa only [Cn,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] using
     znL (Cn n × Cn m)
 exact hd _
instance [jz X] [jz Y]:jz (X × Y) :=
 ⟨fun z => ⟨_,(zfM z.1).prod (zfM z.2)⟩⟩
lemma zyd {s:Set X} {x:s} (hs:s∈ 𝓝 (x:X)) :
   ql x n↔ ql (x:X) n :=
 ((zD.subtype s ⟨_,x.2⟩).zcz (x:=x) (mem_interior_iff_mem_nhds.mpr hs)).symm
lemma zvl [jz X] {s:Set X} (hs:IsOpen s):jz s :=
 ⟨fun x => ⟨_,(zyd (hs.mem_nhds x.2)).mpr (zfM _)⟩⟩
instance [jz X] (s:TopologicalSpace.Opens X):jz s :=
 zvl s.isOpen
end Ztv.Analytic
end
end
end
section
section
noncomputable section
open Topology Filter
namespace Ztv.Sol
variable {R A B L:Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
 [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
section Restrict
variable {ι:R →+* L}
variable (A) in
def restrict (q:Sol ι B):Sol ι A:=q.comp (IsScalarTower.toAlgHom R A B)
@[simp] lemma restrict_apply (q:Sol ι B) (a:A) :
   q.restrict A a= q (algebraMap _ _ a):=rfl
variable (A) in
lemma continuous_restrict [TopologicalSpace L]:Continuous (restrict A (ι:=ι) (B:=B)) :=
 continuous_comp _
variable (A) in
def zDq [TopologicalSpace L]:C(Sol ι B,Sol ι A) :=
 ⟨_,continuous_restrict A⟩
@[simp] lemma zHh [TopologicalSpace L] :
   ⇑(zDq A (ι:=ι) (B:=B))= (restrict A:_ → Sol ι A):=rfl
lemma restrict_injective (S:Submonoid A) [IsLocalization S B] :
   Function.Injective (restrict A (ι:=ι) (B:=B)):=by
 intro q r h
 apply Sol.ext
 apply DFunLike.congr_fun (f:=q.toRingHom) (g:=r.toRingHom)
 apply IsLocalization.ringHom_ext S
 exact congrArg toRingHom h
end Restrict
section Away
variable (B) {ι:R →+* L} (s:A) [IsLocalization.Away s B]
def zjC (q:Sol ι A) (h:IsUnit (q s)):Sol ι B :=
 ⟨IsLocalization.Away.lift s (g:=q.toRingHom) h,fun a => by
   rw [IsScalarTower.algebraMap_apply R A B,IsLocalization.Away.lift_eq]
   exact q.commutes a⟩
@[simp] lemma zyj (q:Sol ι A) (h) (a:A) :
   q.zjC B s h (algebraMap A B a)= q a :=
 IsLocalization.Away.lift_eq s (g:=q.toRingHom) h a
@[simp] lemma zfc (q:Sol ι A) (h) :
   (q.zjC B s h).restrict A= q :=
 Sol.ext (zyj B s q h)
variable {B}
lemma zxF (q:Sol ι B):IsUnit (q.restrict A s) :=
 (IsLocalization.Away.algebraMap_isUnit (S:=B) s).map q
end Away
open Analytic
variable (A) in
lemma zyu {k:Reg} {ι:R →+* ℂ} (q:Sol ι B) :
   za k (restrict A) q :=
 q.zCu _
lemma zlG (S:Submonoid A) [IsLocalization S B] {ι:R →+* ℂ}
   {X:Type*} [TopologicalSpace X] [zf X] {x:X} {f:X→ Sol ι B} {k:Reg} :
   za k (restrict A ∘ f) x↔ za k f x:=by
 refine ⟨fun h => ?_,fun h => (zyu _ _).comp h⟩
 rw [zeb] at h ⊢
 filter_upwards [h] with y hy b
 obtain ⟨⟨a,s⟩,hb⟩:=IsLocalization.surj S b
 have hn (z:X):(restrict A ∘ f) z s≠ 0 :=
   ((IsLocalization.map_units B s).map (f z)).ne_zero
 have eq:(fun z => f z b) =
     (fun z => (restrict A ∘ f) z a / (restrict A ∘ f) z s):=by
   funext z
   rw [eq_div_iff (hn z)]
   change _ * f z _ = f z _
   rw [← map_mul]
   exact congrArg (f z) hb
 rw [eq]
 exact (hy a).div (hy s) (hn y)
section AwayComplex
variable (B) {ι:R →+* ℂ} (s:A) [IsLocalization.Away s B]
def zpG:Sol ι B ≃ₜ {x:Sol ι A | x s≠ 0} where
 toFun q:=⟨q.restrict A,(q.zxF s).ne_zero⟩
 invFun x:=x.val.zjC B s (isUnit_iff_ne_zero.mpr x.property)
 left_inv _:=restrict_injective (Submonoid.powers s) (zfc ..)
 right_inv _:=Subtype.ext (zfc ..)
 continuous_toFun:=(continuous_restrict _).subtype_mk _
 continuous_invFun:=by
   rw [continuous_iff_continuousAt]
   intro x
   apply za.continuousAt (k := .hol)
   rw [← zlG (Submonoid.powers s)]
   simpa only [Function.comp_def,zfc] using
     (zbo (k := .hol) (x:=x))
@[simp]
lemma zHx (q:Sol ι B):(zpG B s q).val= q.restrict A:=rfl
@[simp]
lemma zFx (x:{x:Sol ι A | x s≠ 0}) :
   ((zpG B s).symm x).restrict A= x.val:=zfc ..
end AwayComplex
section Proper
variable {ι:R →+* L}
open Polynomial
lemma zxv {b:B} {p:A[X]} (h:aeval b p= 0) (q:Sol ι B) :
   (p.map (q.restrict A).toRingHom).IsRoot (q b):=by
 change (p.map (q.toRingHom.comp (algebraMap A B))).IsRoot (q.toRingHom b)
 rw [IsRoot,← Polynomial.map_map,eval_map,eval₂_at_apply,eval_map,
   ← aeval_def,h,map_zero]
open scoped NNReal
private lemma zyN {A R:Type*} [CommRing R] [CommRing A] [Algebra R A]
   {ι:R →+* ℂ} {p:A[X]} (hp:p.Monic) :
   Continuous (fun q:Sol ι A => (p.map q.toRingHom).cauchyBound):=by
 simp only [cauchyBound,(hp.map _).leadingCoeff,nnnorm_one,div_one,hp.natDegree_map,
   coeff_map,coe_toRingHom]
 exact Continuous.add (Continuous.finset_sup_apply (fun i _ =>
   (continuous_apply (p.coeff i)).nnnorm)) continuous_const
variable (A) in
lemma ztH [Algebra.IsIntegral A B] {σ:R →+* ℂ} :
   IsProperMap (restrict A (ι:=σ) (B:=B)):=by
 refine isProperMap_iff_ultrafilter.mpr ⟨continuous_restrict _,?_⟩
 intro 𝒰 x hx
 have hcoord (b:B) : ∃ z:ℂ,Tendsto (fun q => q b) (𝒰:Filter (Sol σ B)) (𝓝 z):=by
   obtain ⟨p,hp,hb⟩:=Algebra.IsIntegral.isIntegral (R:=A) b
   obtain ⟨d,hd⟩:=exists_gt (p.map x.toRingHom).cauchyBound
   have hd' : ∀ᶠ q in (𝒰:Filter (Sol σ B)),(p.map (q.restrict A).toRingHom).cauchyBound < d :=
     ((zyN hp).continuousAt.tendsto.comp hx).eventually (gt_mem_nhds hd)
   have hlim : ↑(𝒰.map fun q => q b)≤ 𝓟 (Metric.closedBall (0:ℂ) d):=by
     apply le_principal_iff.mpr
     change ∀ᶠ q in (𝒰:Filter (Sol σ B)),dist (q b) 0≤ d
     filter_upwards [hd'] with q hq
     rw [dist_zero_right]
     exact NNReal.coe_le_coe.mpr
       (((zxv hb q).norm_lt_cauchyBound (hp.map _).ne_zero).trans hq).le
   obtain ⟨z,-,hz⟩:=(isCompact_closedBall ..).ultrafilter_le_nhds _ hlim
   exact ⟨z,hz⟩
 choose z hz using hcoord
 let q:Sol σ B :=
   { toFun:=z
     map_add':=fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).add (hz b))
       (.of_forall fun q => map_add q _ _)
     map_mul':=fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).mul (hz b))
       (.of_forall fun q => map_mul q _ _)
     map_zero':=tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
       (.of_forall fun q => map_zero q)
     map_one':=tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
       (.of_forall fun q => map_one q)
     commutes':=fun _ => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
       (.of_forall fun q => q.commutes _)}
 refine ⟨q,Sol.ext fun a => tendsto_nhds_unique (hz (algebraMap A B a))
   ((continuous_apply a).continuousAt.tendsto.comp hx),?_⟩
 exact tendsto_id'.mp (isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hz))
end Proper
section Fiber
variable (B) {ι:R →+* L}
def zvc (p:Sol ι A) :
   {q:Sol ι B // q.restrict A= p} ≃ Sol p.toRingHom B where
 toFun q:=⟨q.val.toRingHom,fun a => DFunLike.congr_fun q.property a⟩
 invFun q:=⟨⟨q.toRingHom,fun r => by
   rw [IsScalarTower.algebraMap_apply R A B,q.commutes']
   exact p.commutes r⟩,Sol.ext fun a => q.commutes a⟩
 left_inv _:=rfl
 right_inv _:=rfl
lemma ztz [Module.Finite A B] {K:Type*} [Field K]
   {σ:R →+* K} (p:Sol σ A) :
   {q:Sol σ B | q.restrict A= p}.Finite:=by
 let:=p.toRingHom.toAlgebra
 exact Set.finite_coe_iff.mp (Finite.of_equiv (B →ₐ[A] K)
   ((zvc B p).trans equivAlgHom).symm)
end Fiber
section Poly
open Polynomial
def polynomialEquiv (ι:R →+* L):Sol ι R[X] ≃ L where
 toFun p:=p X
 invFun z:=⟨eval₂RingHom ι z,fun a => by rw [Polynomial.algebraMap_eq];simp⟩
 right_inv z:=eval₂_X ..
 left_inv p:=by
   apply Sol.ext
   change ∀ a,(eval₂RingHom ι (p X)) a= p.toRingHom a
   apply DFunLike.congr_fun
   apply Polynomial.ringHom_ext
   · intro a;simpa [Polynomial.algebraMap_eq] using (p.commutes a).symm
   · simp
@[simp] lemma zFD (ι:R →+* L) (p):polynomialEquiv ι p= p X:=rfl
@[simp] lemma zkh (ι:R →+* L) (z) (a:R[X]) :
   (polynomialEquiv ι).symm z a= a.eval₂ ι z:=rfl
lemma zki {k:Reg} (ι:R →+* ℂ) (z) :
   za k (polynomialEquiv ι).symm z:=by
 refine zeb.mpr <| .of_forall fun w a => ?_
 induction a using Polynomial.induction_on' with
 | monomial =>
   simp only [zkh,eval₂_monomial]
   exact zbE.mul (zak.pow _)
 | add a b ha hb => simp only [map_add];exact ha.add hb
def zmI (ι:R →+* ℂ):Sol ι R[X] ≃ₜ ℂ where
 toEquiv:=polynomialEquiv ι
 continuous_toFun:=continuous_apply _
 continuous_invFun:=continuous_iff_continuousAt.mpr fun z =>
   (zki (k := .hol) ι z).continuousAt
@[simp] lemma zFE (ι:R →+* ℂ) (p):zmI ι p= p X:=rfl
@[simp] lemma zFq (ι:R →+* ℂ) (z) (a:R[X]) :
   (zmI ι).symm z a= a.eval₂ ι z:=rfl
end Poly
end Ztv.Sol
end
end
end
section
section
noncomputable section
open Filter Topology Function
namespace Ztv.Analytic
variable {X Y Z W:Type*}
 [TopologicalSpace X] [zf X] [TopologicalSpace Y] [zf Y]
 [TopologicalSpace Z] [zf Z] [TopologicalSpace W] [zf W]
structure qW (f:X→ Y) (x:X):Prop where
 jt:(Ztv.Analytic.za .hol) f x
 zds : ∃ g,(Ztv.Analytic.za .hol) g (f x)∧ g ∘ f =ᶠ[𝓝 x] id
def zdD (f:X→ Y):Prop :=
 ∀ x,qW f x
structure zfz (f:X→ Y):Prop where
 zHH:zdD f
 isEmbedding:IsEmbedding f
structure zt (f:X→ Y) (x:X):Prop where
 jt:(Ztv.Analytic.za .hol) f x
 exists_inverse : ∃ g,(Ztv.Analytic.za .hol) g (f x)∧ g ∘ f =ᶠ[𝓝 x] id∧ f ∘ g =ᶠ[𝓝 (f x)] id
variable {f f':X→ Y} {g:Y→ Z} {x:X} {y:Y} {z:Z}
namespace qW
lemma congr (h:qW f x) (e:f =ᶠ[𝓝 x] f'):qW f' x :=
 ⟨h.jt.congr e,let ⟨r,hr,he⟩:=h.zds;⟨r,e.self_of_nhds ▸ hr,(e.symm.fun_comp r).trans he⟩⟩
lemma comp (hg:qW g (f x)) (hf:qW f x) :
   qW (g ∘ f) x:=by
 obtain ⟨r,hr,er⟩:=hf.zds
 obtain ⟨s,hs,es⟩:=hg.zds
 refine ⟨hg.jt.comp hf.jt,r ∘ s,za.comp ?_ hs,
   ((es.comp_tendsto hf.jt.continuousAt).fun_comp r).trans er⟩
 rwa [show s ((g ∘ f) x)= _ from es.self_of_nhds]
lemma zim {p:Z→ X} {k:Reg} (h:qW f (p z))
   (hp:ContinuousAt p z):za k (f ∘ p) z↔ za k p z:=by
 obtain ⟨r,hr,e⟩:=h.zds
 exact ⟨fun h' => (hr.zgu.comp (f:=f ∘ p) h').congr (e.comp_tendsto hp),
   fun h' => h.jt.zgu.comp h'⟩
end qW
namespace zdD
lemma jt (h:zdD f) (x:X):(Ztv.Analytic.za .hol) f x:=(h x).jt
lemma continuous (h:zdD f):Continuous f :=
 continuous_iff_continuousAt.mpr fun x => (h.jt x).continuousAt
end zdD
namespace zfz
lemma continuous (h:zfz f):Continuous f:=h.isEmbedding.continuous
lemma injective (h:zfz f):Injective f:=h.isEmbedding.injective
end zfz
namespace zt
lemma zbt (h:zt f x):qW f x :=
 ⟨h.jt,let ⟨_,hr,e,_⟩:=h.exists_inverse;⟨_,hr,e⟩⟩
lemma map_nhds_eq (h:zt f x):map f (𝓝 x)= 𝓝 (f x):=by
 obtain ⟨g,hg,e,e'⟩:=h.exists_inverse
 have eg:Tendsto g (𝓝 (f x)) (𝓝 x) :=
   hg.continuousAt.tendsto.trans_eq (congrArg nhds e.self_of_nhds)
 refine le_antisymm h.jt.continuousAt ?_
 simpa only [map_map,map_congr e',map_id] using map_mono (m:=f) eg
lemma ziR (h:qW f x) (hm:𝓝 (f x)≤ map f (𝓝 x)) :
   zt f x:=by
 obtain ⟨g,hg,e⟩:=h.zds
 refine ⟨h.jt,g,hg,e,?_⟩
 apply Eventually.filter_mono hm
 exact eventually_map.mpr (e.fun_comp f)
lemma congr (h:zt f x) (e:f =ᶠ[𝓝 x] f'):zt f' x :=
 ziR (h.zbt.congr e)
   (by rw [← e.self_of_nhds,← map_congr e,h.map_nhds_eq])
lemma comp (hg:zt g (f x)) (hf:zt f x) :
   zt (g ∘ f) x :=
 ziR (hg.zbt.comp hf.zbt)
   (by rw [← map_map,hf.map_nhds_eq,hg.map_nhds_eq];exact le_rfl)
lemma ztW {s:Set X} (h:zt f x) (hs:s∈ 𝓝 x) :
   ∃ e:zD X Y,x∈ e.source∧ ⇑e= f∧ e.source⊆ s:=by
 obtain ⟨g,hg,e,e'⟩:=h.exists_inverse
 obtain ⟨U,hU,oU,hx⟩:=mem_nhds_iff.mp (inter_mem hs (e.and h.jt.eventually))
 obtain ⟨V,hV,oV,hy⟩:=mem_nhds_iff.mp (e'.and hg.eventually)
 refine ⟨zJ.znj {
   toFun:=f
   invFun:=g
   source:=U∩ f ⁻¹' V
   target:=V∩ g ⁻¹' U
   map_source':=fun _ h => ⟨h.2,show (g ∘ f) _∈ U by rw [(hU h.1).2.1];exact h.1⟩
   map_target':=fun _ h => ⟨h.2,show (f ∘ g) _∈ V by rw [(hV h.1).1];exact h.1⟩
   left_inv':=fun _ h => (hU h.1).2.1
   right_inv':=fun _ h => (hV h.1).1
 } ?_ ?_ (fun _ h => (hU h.1).2.2) (fun _ h => (hV h.1).2),⟨hx,hy⟩,rfl,
   fun _ h => (hU h.1).1⟩
 · exact ContinuousOn.isOpen_inter_preimage
     (fun _ h => (hU h).2.2.continuousAt.continuousWithinAt) oU oV
 · exact ContinuousOn.isOpen_inter_preimage
     (fun _ h => (hV h).2.continuousAt.continuousWithinAt) oV oU
lemma zdE (h:zt f x) : ∃ e:zD X Y,x∈ e.source∧ ⇑e= f :=
 let ⟨e,a,b,_⟩:=h.ztW univ_mem
 ⟨e,a,b⟩
end zt
lemma zJ.zjz (e:zD X Y) (hx:x∈ e.source):zt e x :=
 ⟨e.qF hx,e.symm,e.zbI (e.map_source hx),e.zeL hx,
   e.zkN (e.map_source hx)⟩
namespace zt
lemma zcz {n:ℕ} (h:zt f x):ql x n↔ ql (f x) n:=by
 obtain ⟨e,hx,rfl⟩:=h.zdE
 exact (e.zcz hx).symm
lemma symm {r:Y→ X} (h:zt f x) (hr:r ∘ f =ᶠ[𝓝 x] id) :
   zt r (f x):=by
 obtain ⟨e,hx,rfl⟩:=h.zdE
 refine (e.symm.zjz (e.map_source hx)).congr ?_
 rw [← h.map_nhds_eq,EventuallyEq,eventually_map]
 filter_upwards [e.zeL hx,hr] with _ a b using a.trans b.symm
lemma zoM (h:zt f x) :
   ∃ r,zt r (f x)∧ r ∘ f =ᶠ[𝓝 x] id∧ f ∘ r =ᶠ[𝓝 (f x)] id :=
 let ⟨r,_,l,t⟩:=h.exists_inverse
 ⟨r,h.symm l,l,t⟩
lemma zsE (h:zt f x) :
   qW (g ∘ f) x↔ qW g (f x):=by
 obtain ⟨r,hr,l,t⟩:=h.zoM
 have lr:r (f x)= x:=l.self_of_nhds
 refine ⟨fun hg => (qW.comp (g:=g ∘ f) ?_ hr.zbt).congr (t.fun_comp g),
   fun hg => hg.comp h.zbt⟩
 rwa [lr]
lemma comp_iff (h:zt f x) :
   zt (g ∘ f) x↔ zt g (f x) :=
 ⟨fun hg => ziR (h.zsE.mp hg.zbt)
   (by rw [← h.map_nhds_eq,map_map,hg.map_nhds_eq];exact le_rfl),
  fun hg => hg.comp h⟩
lemma postcomp_iff (h:zt g (f x)) (hf:ContinuousAt f x) :
   zt (g ∘ f) x↔ zt f x:=by
 obtain ⟨r,hr,l,t⟩:=h.zoM
 exact ⟨fun hg => (hr.comp (f:=g ∘ f) hg).congr (l.comp_tendsto hf),h.comp⟩
lemma isLocalHomeomorph (h : ∀ x,zt f x):IsLocalHomeomorph f:=by
 intro x
 obtain ⟨e,hx,rfl⟩:=(h x).zdE
 exact ⟨e.toOpenPartialHomeomorph,hx,rfl⟩
lemma subtype_val {s:Set X} {p:s} (h:s∈ 𝓝 (p:X)) :
   zt Subtype.val p :=
 (zD.subtype s ⟨_,p.2⟩).zjz (mem_interior_iff_mem_nhds.mpr h)
lemma zaC (e:X ≃ₜ Y) (he:(Ztv.Analytic.za .hol) e x) (hs:(Ztv.Analytic.za .hol) e.symm (e x)) :
   zt e x :=
 ⟨he,e.symm,hs,.of_forall (e.symm_apply_apply),.of_forall (e.apply_symm_apply)⟩
end zt
end Ztv.Analytic
end
end
end
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z:Scheme.{u}}
variable {R S A B C:Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
abbrev Sp (R:Type u) [CommRing R]:Scheme.{u}:=Spec (.of R)
def Sp.map (f:A →+* B):Sp B ⟶ Sp A :=
 Spec.map (CommRingCat.ofHom f)
structure Scheme.pt (X:Scheme.{u}) (A:Type u) [CommRing A] where
 hom:Sp A ⟶ X
lemma Scheme.pt.ext {x y:X.pt A} (h0:x.hom= y.hom):x= y:=by
 cases x;cases y;congr <;> assumption
def Scheme.Hom.pt (f:X ⟶ Y) (x:X.pt A):Y.pt A :=
 ⟨x.hom ≫ f⟩
def Scheme.pt.map (x:X.pt A) (f:A →+* B):X.pt B :=
 ⟨Sp.map f ≫ x.hom⟩
namespace Sp
@[simp] lemma map_id:map (RingHom.id A)= 𝟙 (Sp A) :=
 Spec.map_id _
lemma map_comp (g:B →+* C) (f:A →+* B) :
   map (g.comp f)= map g ≫ map f :=
 Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
def pre (f:Sp B ⟶ Sp A):A →+* B :=
 (Spec.preimage f).hom
@[simp] lemma pre_map (f:A →+* B):pre (map f)= f :=
 congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))
@[simp] lemma map_pre (f:Sp B ⟶ Sp A):map (pre f)= f :=
 Spec.map_preimage f
end Sp
namespace Scheme.pt
lemma zgF (f:X ⟶ Y) (x:X.pt A) :
   (f.pt x).hom= x.hom ≫ f:=rfl
lemma hom_map (x:X.pt A) (g:A →+* B) :
   (x.map g).hom= Sp.map g ≫ x.hom:=rfl
@[simp] lemma zjX (x:X.pt A):Scheme.Hom.pt (𝟙 X) x= x:=by
 apply Scheme.pt.ext
 rw [zgF,Category.comp_id]
@[simp] lemma qf (f:X ⟶ Y) (g:Y ⟶ Z) (x:X.pt A) :
   (f ≫ g).pt x= g.pt (f.pt x) :=
 Scheme.pt.ext (Category.assoc x.hom f g).symm
@[simp] lemma zcY (f:X ⟶ Y) (x:X.pt A) (g:A →+* B) :
   f.pt (x.map g)= (f.pt x).map g :=
 Scheme.pt.ext (Category.assoc _ _ _)
@[simp] lemma map_id (x:X.pt A):x.map (RingHom.id A)= x:=by
 apply Scheme.pt.ext
 rw [hom_map,Sp.map_id,Category.id_comp]
@[simp] lemma map_map (x:X.pt A) (f:A →+* B) (g:B →+* C) :
   (x.map f).map g= x.map (g.comp f):=by
 apply Scheme.pt.ext
 rw [hom_map,hom_map,hom_map,Sp.map_comp,Category.assoc]
end Scheme.pt
def Sp.pt (f:R →+* A):(Sp R).pt A :=
 ⟨Sp.map f⟩
def Scheme.pt.toRingHom (x:(Sp R).pt A):R →+* A :=
 Sp.pre x.hom
namespace Sp
lemma zgF (f:R →+* A):(pt f).hom= map f:=rfl
@[simp] lemma zbe (x:(Sp R).pt A):pt x.toRingHom= x :=
 Scheme.pt.ext (map_pre _)
@[simp] lemma toRingHom_pt (f:R →+* A):(pt f).toRingHom= f :=
 pre_map _
@[simp] lemma zcY (f:R →+* A) (g:A →+* B) :
   (pt f).map g= pt (g.comp f) :=
 Scheme.pt.ext (map_comp g f).symm
@[simp] lemma map_pt (g:R →+* S) (x:(Sp S).pt A) :
   (map g).pt x= pt (x.toRingHom.comp g):=by
 apply Scheme.pt.ext
 rw [Scheme.pt.zgF,zgF,map_comp]
 unfold Scheme.pt.toRingHom
 rw [map_pre]
@[simp] lemma toRingHom_map (x:(Sp R).pt A) (g:A →+* B) :
   (x.map g).toRingHom= g.comp x.toRingHom:=by
 rw [← zbe x,zcY,toRingHom_pt,toRingHom_pt]
def zeq:(Sp R).pt A ≃ (R →+* A) where
 toFun:=Scheme.pt.toRingHom
 invFun:=pt
 left_inv:=zbe
 right_inv:=toRingHom_pt
end Sp
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
open CategoryTheory Topology
namespace AlgebraicGeometry
variable {X Y Z S S':Scheme.{0}}
namespace Scheme.pt
abbrev zau (R:Type) [CommRing R]:TopologicalSpace ((Sp R).pt ℂ) :=
 .induced (fun x => (x.toRingHom:R→ ℂ)) inferInstance
instance zxi:TopologicalSpace (X.pt ℂ) :=
 ⨆ (R:Type) (_:CommRing R) (g:Sp R ⟶ X),
   .coinduced g.pt (zau R)
private lemma znf {t:Set (X.pt ℂ)} :
   IsOpen t↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),
     IsOpen[zau R] (g.pt ⁻¹' t):=by
 simp only [isOpen_iSup_iff,isOpen_coinduced]
lemma zkw (R:Type) [CommRing R] :
   (zxi (X:=Sp R))= zau R:=by
 ext t
 rw [znf]
 constructor
 · intro h
   have hid:(Scheme.Hom.pt (𝟙 (Sp R)):(Sp R).pt ℂ→ _)= id:=funext zjX
   simpa only [hid,Set.preimage_id] using h R (𝟙 _)
 · intro ht A inst g
   let:=zau A
   let:=zau R
   suffices Continuous[zau A,zau R] g.pt from
     ht.preimage this
   rw [zau,zau,continuous_induced_rng]
   rw [← Sp.map_pre g]
   simp only [Function.comp_def,Sp.map_pt,Sp.toRingHom_pt,continuous_pi_iff]
   intro r
   exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom
lemma zeS {t:Set (X.pt ℂ)} :
   IsOpen t↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),IsOpen (g.pt ⁻¹' t):=by
 rw [znf]
 apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
 rw [← zkw]
end Scheme.pt
lemma Scheme.Hom.zac (f:X ⟶ Y):Continuous (f.pt:X.pt ℂ→ _):=by
 refine continuous_def.2 fun t ht => Scheme.pt.zeS.mpr fun R _ g => ?_
 have h:f.pt ∘ g.pt= ((g ≫ f).pt:(Sp R).pt ℂ→ _) :=
   funext fun x => (pt.qf g f x).symm
 rw [← Set.preimage_comp,h]
 exact Scheme.pt.zeS.mp ht R (g ≫ f)
namespace Sp
variable (R:Type) [CommRing R]
lemma zeH:IsEmbedding
   (fun x:(Sp R).pt ℂ => (x.toRingHom:R→ ℂ)):=by
 refine ⟨⟨Scheme.pt.zkw R⟩,fun x y h => ?_⟩
 exact Sp.zeq.injective (DFunLike.coe_injective h)
lemma zgV (r:R) :
   Continuous (fun x:(Sp R).pt ℂ => x.toRingHom r) :=
 (continuous_apply _).comp (zeH R).continuous
variable {R}
end Sp
namespace Scheme.Hom
abbrev An (π:X ⟶ S) (s:S.pt ℂ):Type:={x:X.pt ℂ // π.pt x= s}
variable (f:X ⟶ Y) {π:X ⟶ S} {s:S.pt ℂ}
def zeB {π':Y ⟶ S'} {s':S'.pt ℂ}
   (h : ∀ x:π.An s,π'.pt (f.pt x.1)= s'):π.An s→ π'.An s' :=
 fun x => ⟨f.pt x.1,h x⟩
section Square
variable {π':Y ⟶ S'} {s':S'.pt ℂ}
 (h : ∀ x:π.An s,π'.pt (f.pt x.1)= s')
@[simp]
lemma zIZ (x:π.An s):(f.zeB h x).1= f.pt x.1:=rfl
lemma zxj:Continuous (f.zeB h) :=
 (f.zac.comp continuous_subtype_val).subtype_mk _
variable (k:S ⟶ S') (w:CategoryStruct.comp f π'= CategoryStruct.comp π k) (hs:k.pt s= s')
def zFj (w:CategoryStruct.comp f π'= CategoryStruct.comp π k) (hs:k.pt s= s'):π.An s→ π'.An s' :=
 f.zeB (fun x => by rw [← pt.qf,w,pt.qf,x.2,hs])
@[simp]
lemma zJa (x:π.An s):(f.zFj k w hs x).1= f.pt x.1:=rfl
end Square
section Triangle
variable {π':Y ⟶ S} (w:CategoryStruct.comp f π'= π)
def an (w:CategoryStruct.comp f π'= π):π.An s→ π'.An s :=
 f.zeB (fun x => by rw [← pt.qf,w,x.2])
@[simp]
lemma zJu (x:π.An s):(f.an w x).1= f.pt x.1:=rfl
lemma znw:Continuous (f.an (s:=s) w) :=
 f.zxj _
end Triangle
end Scheme.Hom
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
open CategoryTheory Filter Topology Ztv.Analytic
namespace AlgebraicGeometry
variable {X Y S S':Scheme.{0}} {k:Reg}
namespace Scheme.pt
instance zHD:zf (X.pt ℂ) where
 zv k _ p t :=
   ∃ (R:Type) (_:CommRing R) (g:Sp R ⟶ X) (q:_ → (Sp R).pt ℂ),
     p =ᶠ[𝓝 t] g.pt ∘ q ∧
     za k (fun z => ((q z).toRingHom:R→ ℂ)) t
 congr:=by
   rintro _ _ _ _ _ ⟨R,i,g,q,h,hq⟩ e
   exact ⟨R,i,g,q,e.symm.trans h,hq⟩
 eventually:=by
   rintro _ _ _ _ ⟨R,i,g,q,h,hq⟩
   filter_upwards [eventually_eventually_nhds.mpr h,hq.eventually] with _ e a
   exact ⟨R,i,g,q,e,a⟩
 continuousAt:=by
   rintro _ _ _ t ⟨R,i,g,q,h,hq⟩
   have hc:ContinuousAt q t :=
     (Sp.zeH R).continuousAt_iff.mpr hq.continuousAt
   exact (g.zac.continuousAt.comp hc).congr h.symm
 const:=by
   intro _ _ _ c
   refine ⟨ℂ,inferInstance,c.hom,fun _ => ⟨𝟙 _⟩,.of_forall fun _ => ?_,zbE⟩
   exact Scheme.pt.ext (Category.id_comp _).symm
 mono:=by
   rintro _ _ _ _ _ ⟨R,i,g,q,h,hq⟩ he
   exact ⟨R,i,g,q,h,hq.mono he⟩
 precomp:=by
   rintro _ _ _ _ v _ ⟨R,i,g,q,h,hq⟩ hv
   exact ⟨R,i,g,q ∘ v,hv.continuousAt.tendsto.eventually h,
     hq.comp hv.qF⟩
end Scheme.pt
namespace Scheme.Hom
lemma zal (f:X ⟶ Y) (x:X.pt ℂ):za k f.pt x:=by
 refine Eventually.of_forall fun _ => ⟨f.zac.continuousAt,?_⟩
 rintro _ _ _ _ _ _ ⟨R,i,g,q,h,hq⟩
 refine ⟨R,i,g ≫ f,q,?_,hq⟩
 filter_upwards [h] with z hz
 rw [Function.comp_apply,hz,Function.comp_apply,Function.comp_apply,pt.qf]
variable (f:X ⟶ Y) {π:X ⟶ S} {s:S.pt ℂ}
lemma zCt {π':Y ⟶ S'} {s':S'.pt ℂ}
   (h : ∀ x:π.An s,π'.pt (f.pt x.1)= s') (x:π.An s) :
   za k (f.zeB h) x :=
 zby.mpr ((f.zal _).comp zbo)
lemma zqu {π':Y ⟶ S} (w:CategoryStruct.comp f π'= π) (x:π.An s) :
   za k (f.an w) x:=f.zCt _ x
end Scheme.Hom
namespace Sp
variable {R:Type} [CommRing R]
lemma zde (x:(Sp R).pt ℂ) (r:R) :
   za k (fun y => y.toRingHom r) x:=by
 refine Eventually.of_forall fun _ => ⟨(zgV R r).continuousAt,?_⟩
 rintro _ _ _ _ _ _ ⟨A,i,g,q,h,hq⟩
 refine (hq.apply (Sp.pre g r)).zjQ.congr ?_
 filter_upwards [h] with z hz
 rw [Function.comp_apply,hz,Function.comp_apply]
 conv_rhs => rw [← Sp.map_pre g,Sp.map_pt,Sp.toRingHom_pt]
 rfl
lemma zmJ (x:(Sp R).pt ℂ) :
   za k (fun y => (y.toRingHom:R→ ℂ)) x :=
 zbN.mpr (Eventually.of_forall fun _ _ => zde _ _)
variable {T:Type*} [TopologicalSpace T] [zf T] {t:T}
lemma zfn {x:T→ (Sp R).pt ℂ} :
   za k x t↔ za k (fun t => ((x t).toRingHom:R→ ℂ)) t:=by
 refine ⟨fun hx => (zmJ _).comp hx,fun h => ?_⟩
 filter_upwards [h.eventually] with a ha
 refine ⟨(zeH R).continuousAt_iff.mpr ha.continuousAt,?_⟩
 rintro _ hk _ p _ rfl hp
 exact ⟨R,inferInstance,𝟙 _,x ∘ p,
   .of_forall fun _ => (Scheme.pt.zjX _).symm,
   (ha.mono hk).comp hp.qF⟩
lemma zdF {x:T→ R →+* ℂ} :
   za k (fun t => Sp.pt (x t)) t↔ za k (fun t => (x t:R→ ℂ)) t:=by
 rw [zfn]
 simp only [Sp.toRingHom_pt]
end Sp
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology
variable (X:Scheme.{u})
def Os (x:X):Type u:=X.presheaf.stalk x
instance (x:X):CommRing (X.Os x) :=
 inferInstanceAs <| CommRing (X.presheaf.stalk x)
instance (x:X):IsLocalRing (X.Os x):=by
 exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)
def zV (U:X.Opens) (x:X) (hx:x∈ U):Γ(X,U) →+* X.Os x :=
 (X.presheaf.germ U x hx).hom
abbrev Raw:Type u:=(x:X)→ X.Os x
def za (x:X) (s:X.Raw):Prop :=
 ∃ (U:X.Opens) (_:x∈ U) (t:Γ(X,U)),∀ y hy,s y= X.zV U y hy t
def zK (U:Set X) (s:X.Raw):Prop :=
 ∀ x∈ U,X.za x s
open Classical in
def zrn (U:X.Opens) (t:Γ(X,U)):X.Raw :=
 fun x ↦ if h:x∈ U then X.zV U x h t else 0
variable {X} {Y Z:Scheme.{u}} (f:X ⟶ Y) (g:Y ⟶ Z)
def Hom.zL (x:X):Y.Os (f x) →+* X.Os x :=
 (f.stalkMap x).hom
def Hom.zrb (x:X) (y:Y) (h:f x= y):Y.Os y →+* X.Os x :=
 h ▸ f.zL x
def Hom.zaR:Y.Raw →+* X.Raw where
 toFun s x:=f.zL x (s (f x))
 map_zero':=funext fun _ ↦ map_zero _
 map_add' _ _:=funext fun _ ↦ map_add _ _ _
 map_one':=funext fun _ ↦ map_one _
 map_mul' _ _:=funext fun _ ↦ map_mul _ _ _
namespace Hom
instance (x:X):IsLocalHom (f.zL x) :=
 inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
instance (x:X) (y:Y) (h:f x= y):IsLocalHom (f.zrb x y h):=by
 subst y
 exact inferInstanceAs <| IsLocalHom (f.zL x)
lemma zon (U:Y.Opens) (x:X) (hx:f x∈ U) (s:Γ(Y,U)) :
   f.zL x (Y.zV U _ hx s)= X.zV (f ⁻¹ᵁ U) x hx (f.app U s) :=
 f.germ_stalkMap_apply U x hx s
lemma zAA (s:Y.Raw) (x:X) :
   f.zaR s x= f.zL x (s (f x)):=rfl
lemma zDL (x:X):(𝟙 X:X ⟶ X).zL x= RingHom.id (X.Os x) :=
 CommRingCat.hom_ext_iff.mp (stalkMap_id X x)
lemma zcy (x:X) :
   (f ≫ g).zL x= (f.zL x).comp (g.zL (f x)) :=
 CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)
@[simp] lemma zIJ (X:Scheme.{u}):(𝟙 X:X ⟶ X).zaR= RingHom.id X.Raw:=by
 apply RingHom.ext
 intro s
 funext x
 exact DFunLike.congr_fun (zDL x) _
@[simp] lemma zHY:(f ≫ g).zaR= f.zaR.comp g.zaR:=by
 apply RingHom.ext
 intro s
 funext x
 exact DFunLike.congr_fun (f.zcy g x) _
end Hom
variable (X)
lemma zbG {U V:X.Opens} (i:U ⟶ V) (x:X) (hx:x∈ U) (s:Γ(X,V)) :
   X.zV U x hx (X.presheaf.map i.op s) =
     X.zV V x (i.le hx) s :=
 X.presheaf.germ_res_apply i x hx s
lemma zwm {x:X} (a:X.Os x) :
   ∃ (U:X.Opens) (hx:x∈ U) (s:Γ(X,U)),X.zV U x hx s= a :=
 X.presheaf.exists_germ_eq a
lemma zpa {U:X.Opens} (t:Γ(X,U)) {x:X} (hx:x∈ U) :
   X.zrn U t x= X.zV U x hx t:=dif_pos hx
lemma zBv (U:X.Opens) (t:Γ(X,U)):X.zK U (X.zrn U t) :=
 fun _ hx ↦ ⟨U,hx,t,fun _ hy ↦ X.zpa t hy⟩
lemma zpo {U:X.Opens} {s t:Γ(X,U)}
   (h : ∀ y hy,X.zV U y hy s= X.zV U y hy t):s= t :=
 TopCat.Presheaf.section_ext X.sheaf U s t h
lemma zAe {x:X} (a:X.Os x) : ∃ s:X.Raw,X.za x s∧ s x= a:=by
 obtain ⟨U,hx,t,rfl⟩:=X.zwm a
 exact ⟨_,X.zBv U t x hx,X.zpa t hx⟩
variable {X} {x:X} {s t:X.Raw}
lemma za.eventually (h:X.za x s) : ∀ᶠ y in 𝓝 x,X.za y s:=by
 obtain ⟨U,hx,a,ha⟩:=h
 exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U,hy,a,ha⟩
lemma za.exists_mem (h:X.za x s) {P:X→ Prop} (hP : ∀ᶠ y in 𝓝 x,P y) :
   ∃ (U:X.Opens) (_:x∈ U) (_ : ∀ y∈ U,P y) (a:Γ(X,U)),
     ∀ y hy,s y= X.zV U y hy a:=by
 obtain ⟨V,hx,a,ha⟩:=h
 obtain ⟨U,hU,op,hx⟩:=mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
 let i:(⟨U,op⟩:X.Opens) ⟶ V:=homOfLE fun _ hy ↦ (hU hy).1
 exact ⟨⟨U,op⟩,hx,fun _ hy ↦ (hU hy).2,X.presheaf.map i.op a,fun y hy ↦
   (ha y (i.le hy)).trans (X.zbG i y hy a).symm⟩
lemma za.eventuallyEq (hs:X.za x s) (ht:X.za x t) (h:s x= t x) :
   ∀ᶠ y in 𝓝 x,s y= t y:=by
 obtain ⟨U,hxU,a,ha⟩:=hs
 obtain ⟨V,hxV,b,hb⟩:=ht
 rw [ha x hxU,hb x hxV] at h
 obtain ⟨W,hx,i,j,h'⟩:=X.presheaf.germ_eq x hxU hxV a b h
 filter_upwards [W.isOpen.mem_nhds hx] with y hy
 rw [ha y (i.le hy),hb y (j.le hy),← X.zbG i y hy,← X.zbG j y hy,h']
lemma zK.zij {U:X.Opens} (h:X.zK U s) :
   ∃ a:Γ(X,U),∀ y hy,X.zV U y hy a= s y:=by
 choose V hx hV b hb using fun x:U ↦
   (h x x.2).exists_mem (P:=(·∈ U)) (U.isOpen.mem_nhds x.2)
 let i (x:U):V x ⟶ U:=homOfLE fun _ hy ↦ hV x _ hy
 have cov:U≤ ⨆ x,V x:=fun y hy ↦
   le_iSup V (⟨y,hy⟩:U) (hx ⟨y,hy⟩)
 obtain ⟨a,ha, -⟩:=X.sheaf.existsUnique_gluing' V U i cov b (by
   intro x y
   apply X.zpo
   intro z hz
   refine (X.zbG (homOfLE inf_le_left) z hz (b x)).trans
     (Eq.trans ?_ (X.zbG (homOfLE inf_le_right) z hz (b y)).symm)
   exact (hb x z hz.1).symm.trans (hb y z hz.2))
 refine ⟨a,fun y hy ↦ ?_⟩
 let x:U:=⟨y,hy⟩
 erw [← X.zbG (i x) y (hx x)]
 exact (congrArg _ (ha x)).trans (hb x y _).symm
def zK.zqc {U:X.Opens} (h:X.zK U s):Γ(X,U) :=
 h.zij.choose
@[simp]
lemma zK.zwt {U:X.Opens} (h:X.zK U s) (y:X) (hy:y∈ U) :
   X.zV U y hy h.zqc= s y :=
 h.zij.choose_spec y hy
lemma za.map (x:X) {s:Y.Raw} (h:Y.za (f x) s):X.za x (f.zaR s):=by
 obtain ⟨U,hx,a,ha⟩:=h
 exact ⟨f ⁻¹ᵁ U,hx,f.app U a,fun y hy ↦ by
   rw [f.zAA,ha (f y) hy]
   erw [f.zon]⟩
lemma za.zAf (h:X.za x s) : ∃ U:X.Opens,x∈ U∧ X.zK U s:=by
 obtain ⟨U,hx,a,ha⟩:=h
 exact ⟨U,hx,fun _ hy ↦ ⟨U,hy,a,ha⟩⟩
lemma za.exists₂ (hs:X.za x s) (ht:X.za x t) :
   ∃ (U:X.Opens) (_:x∈ U) (a b:Γ(X,U)),
     (∀ y hy,s y= X.zV U y hy a)∧ ∀ y hy,t y= X.zV U y hy b:=by
 obtain ⟨U,hx,h,a,ha⟩:=hs.exists_mem ht.eventually
 have h:X.zK U t:=h
 exact ⟨U,hx,a,h.zqc,ha,fun y hy ↦ (h.zwt y hy).symm⟩
variable {U:Set X}
lemma za.mul (hs:X.za x s) (ht:X.za x t):X.za x (s* t):=by
 obtain ⟨V,hx,a,b,ha,hb⟩:=hs.exists₂ ht
 exact ⟨V,hx,a* b,fun y hy ↦ by rw [Pi.mul_apply,ha y hy,hb y hy,map_mul]⟩
variable (X)
@[simp] lemma zCv (x:X):X.za x 0 :=
 ⟨⊤,trivial,0,fun _ _ ↦ (map_zero _).symm⟩
@[simp] lemma zDp (x:X):X.za x 1 :=
 ⟨⊤,trivial,1,fun _ _ ↦ (map_one _).symm⟩
@[simp] lemma zIy (U:Set X):X.zK U 0:=fun y _ ↦ X.zCv y
@[simp] lemma zIV (U:Set X):X.zK U 1:=fun y _ ↦ X.zDp y
variable {X}
end AlgebraicGeometry.Scheme
end
end
end
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z:Scheme.{u}}
variable {A B R:Type u} [CommRing A] [CommRing B] [CommRing R]
namespace Scheme
lemma Hom.ziG (f:X ⟶ Y) [Mono f]:Function.Injective (f.pt:X.pt A→ _) :=
 fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)
def qn (X:Scheme.{u}) (y:X):X.pt (X.Os y):=⟨X.fromSpecStalk y⟩
instance (y:X):Mono (X.qn y).hom :=
 inferInstanceAs (Mono (X.fromSpecStalk y))
lemma zhv (y:X) :
   Function.Injective ((X.qn y).map:(X.Os y →+* A)→ _):=by
 intro f g h
 have:Sp.map f= Sp.map g:=(cancel_mono (X.qn y).hom).mp (congrArg pt.hom h)
 simpa only [Sp.pre_map] using congrArg Sp.pre this
lemma zqP (f:X ⟶ Y) (x:X) :
   f.pt (X.qn x)= (Y.qn (f x)).map (f.zL x) :=
 pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm
namespace pt
variable [IsLocalRing A] [IsLocalRing B]
def support (x:X.pt A):X:=x.hom (IsLocalRing.closedPoint A)
@[simp] lemma zIB (f:X ⟶ Y) (x:X.pt A) :
   (f.pt x).support= f x.support:=rfl
@[simp] lemma zow (y:X):(X.qn y).support= y :=
 fromSpecStalk_closedPoint
lemma zuw (x:X.pt A) (i:Sp A) :
   x.hom i ⤳ x.support :=
 (IsLocalRing.specializes_closedPoint i).map x.hom.continuous
def jg (x:X.pt A):X.Os x.support →+* A :=
 (stalkClosedPointTo x.hom).hom
instance (x:X.pt A):IsLocalHom x.jg :=
 isLocalHom_stalkClosedPointTo' x.hom
def zaL (x:X.pt A) (y:X) (h:x.support= y):X.Os y →+* A :=
 h ▸ x.jg
lemma zAY (x:X.pt A):x.zaL _ rfl= x.jg:=rfl
instance (x:X.pt A) (y:X) (h:x.support= y):IsLocalHom (x.zaL y h):=by
 subst y;rw [zAY];infer_instance
@[simp] lemma zfm (x:X.pt A) :
   (X.qn x.support).map x.jg= x :=
 pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)
@[simp] lemma zhM (x:X.pt A) (y:X) (h:x.support= y) :
   (X.qn y).map (x.zaL y h)= x:=by
 subst y
 exact zfm x
@[simp] lemma zGq (y:X) (f:X.Os y →+* A)
   (h:((X.qn y).map f).support= y) :
   ((X.qn y).map f).zaL y h= f :=
 zhv y (zhM _ _ h)
@[simp] lemma zzY (y:X) :
   (X.qn y).zaL y (zow _)= RingHom.id _ :=
 zhv y ((zhM ..).trans (map_id _).symm)
lemma zBY (f:X ⟶ Y) (x:X.pt A) (y:X) (z:Y)
   (h:x.support= y) (k:f y= z) :
   (f.pt x).zaL z ((congrArg f h).trans k) =
     (x.zaL y h).comp (f.zrb y z k):=by
 subst y z
 change (f.pt x).jg= x.jg.comp (f.zL x.support)
 apply zhv
 calc
   _ = f.pt x:=zfm _
   _ = f.pt ((X.qn x.support).map x.jg):=congrArg f.pt (zfm x).symm
   _ = (f.pt (X.qn x.support)).map x.jg:=zcY _ _ _
   _ = ((Y.qn (f x.support)).map (f.zL x.support)).map x.jg :=
     congrArg (fun a => a.map x.jg) (zqP f x.support)
   _ = _:=map_map _ _ _
def eval (x:X.pt A):X.Raw →+* A :=
 x.jg.comp (Pi.evalRingHom X.Os x.support)
lemma zpL (x:X.pt A) (y:X) (h:x.support= y) (s:X.Raw) :
   x.eval s= x.zaL y h (s y):=by
 subst y
 rfl
lemma eval_congr (x:X.pt A) {s t:X.Raw} (h:s x.support= t x.support) :
   x.eval s= x.eval t :=
 congrArg x.jg h
lemma zem (f:X ⟶ Y) (x:X.pt A) (s:Y.Raw) :
   (f.pt x).eval s= x.eval (f.zaR s):=by
 rw [zpL (f.pt x) (f x.support) rfl,zBY f x _ _ rfl rfl]
 rfl
@[simp] lemma zCP (y:X) (s:X.Raw):(X.qn y).eval s= s y:=by
 rw [zpL _ _ (zow y),zzY,RingHom.id_apply]
def lift (x:X.pt A) (f:Y ⟶ X) [IsOpenImmersion f]
   (h:x.support∈ Set.range f):Y.pt A :=
 ⟨IsOpenImmersion.lift f x.hom (by
   rintro _ ⟨i,rfl⟩
   exact (x.zuw i).mem_open f.isOpenEmbedding.isOpen_range h)⟩
@[simp] lemma zer (x:X.pt A) (f:Y ⟶ X) [IsOpenImmersion f]
   (h:x.support∈ Set.range f):f.pt (x.lift f h)= x :=
 pt.ext (IsOpenImmersion.lift_fac ..)
lemma zwG (f:Y ⟶ X) [IsOpenImmersion f] (x:X.pt A) :
   x∈ Set.range f.pt↔ x.support∈ Set.range f:=by
 constructor
 · rintro ⟨y,rfl⟩
   exact ⟨y.support,rfl⟩
 · exact fun h => ⟨_,x.zer f h⟩
def restrict (x:X.pt A) (U:X.Opens) (h:x.support∈ U):U.toScheme.pt A :=
 x.lift U.ι (by rwa [U.range_ι])
@[simp] lemma zIg (x:X.pt A) (U:X.Opens) (h:x.support∈ U) :
   U.ι.pt (x.restrict U h)= x :=
 x.zer _ _
end pt
end Scheme
namespace Sp
def raw:R →+* (Sp R).Raw :=
 RingHom.pi fun x => ((Sp R).qn x).toRingHom
lemma zDo (r:R) (x:Sp R) :
   raw r x= ((Sp R).qn x).toRingHom r:=rfl
def global:R ≃+* Γ(Sp R,⊤) :=
 (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
lemma zpb (r:R) (x:Sp R) :
   raw r x= (Sp R).zV ⊤ x trivial (global r):=by
 let φ:=((Sp R).zV ⊤ x trivial).comp global.toRingHom
 have h:(Sp R).qn x= pt φ :=
   Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
 rw [zDo,h,toRingHom_pt]
 rfl
lemma zgo (r:R) (x:Sp R):(Sp R).za x (raw r) :=
 ⟨⊤,trivial,global r,fun y _ => zpb r y⟩
@[simp] lemma zcK [IsLocalRing A] (x:(Sp R).pt A) (r:R) :
   x.eval (raw r)= x.toRingHom r:=by
 symm
 calc
   _ = (((Sp R).qn x.support).map x.jg).toRingHom r:=by rw [x.zfm]
   _ = _:=by rw [toRingHom_map];rfl
end Sp
namespace Scheme.Hom
def zaN (f:X ⟶ Sp R):R →+* X.Raw :=
 f.zaR.comp Sp.raw
@[simp] lemma zAb [IsLocalRing A] (f:X ⟶ Sp R) (r:R) (x:X.pt A) :
   x.eval (f.zaN r)= (f.pt x).toRingHom r :=
 (pt.zem f x _).symm.trans (Sp.zcK _ r)
lemma ziu (f:X ⟶ Sp R) (r:R) (x:X) :
   f.zaN r x= (f.pt (X.qn x)).toRingHom r :=
 (pt.zCP _ _).symm.trans (zAb ..)
lemma zwN (f:X ⟶ Sp R) (g:A →+* R) (a:A) :
   (f ≫ Sp.map g).zaN a= f.zaN (g a):=by
 funext x
 rw [ziu,ziu,pt.qf,Sp.map_pt,Sp.toRingHom_pt,
   RingHom.comp_apply]
lemma zhO (s:Γ(X,⊤)) (x:X) :
   X.toSpecΓ.zaN s x= X.zV ⊤ x trivial s:=by
 have h:X.toSpecΓ.pt (X.qn x)= Sp.pt (X.zV ⊤ x trivial) :=
   Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
 rw [ziu,h,Sp.toRingHom_pt]
lemma zna (r:R →+* X.Raw) (h : ∀ a,X.zK Set.univ (r a)) :
   ∃ f:X ⟶ Sp R,f.zaN= r:=by
 have h' (a:R) : ∃ s,X.toSpecΓ.zaN s= r a:=by
   obtain ⟨s,hs⟩:=zK.zij (U := ⊤) (h a)
   exact ⟨s,funext fun x => (zhO s x).trans (hs x trivial)⟩
 have hi:Function.Injective X.toSpecΓ.zaN:=by
   intro s t e
   apply X.zpo
   intro x _
   rw [← zhO,← zhO,e]
 choose s hs using h'
 let g:R →+* Γ(X,⊤) :=
   { toFun:=s
     map_zero':=hi (by simp only [hs,map_zero])
     map_add':=fun a b => hi (by simp only [map_add,hs])
     map_one':=hi (by simp only [hs,map_one])
     map_mul':=fun a b => hi (by simp only [map_mul,hs])}
 exact ⟨X.toSpecΓ ≫ Sp.map g,
   RingHom.ext fun a => (zwN _ _ a).trans (hs a)⟩
def zDf (r:R →+* X.Raw) (h : ∀ a,X.zK Set.univ (r a)):X ⟶ Sp R :=
 (zna r h).choose
@[simp] lemma zGl (r:R →+* X.Raw) (h : ∀ a,X.zK Set.univ (r a)) :
   (zDf r h).zaN= r :=
 (zna r h).choose_spec
end Scheme.Hom
namespace Scheme.pt
variable [IsLocalRing A] [IsLocalRing B]
end Scheme.pt
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
open CategoryTheory Topology Filter Ztv.Analytic
namespace AlgebraicGeometry
variable {X Y S:Scheme.{0}} {R:Type} [CommRing R] {k:Reg}
   {T:Type*} [TopologicalSpace T] [zf T] {t:T}
namespace Sp
lemma ztT (x:(Sp R).pt ℂ) (r:R) :
   x.support∈ PrimeSpectrum.basicOpen r↔ x.toRingHom r≠ 0:=by
 rw [← zbe x,toRingHom_pt]
 change (¬¬IsUnit (x.toRingHom r))↔ _
 simp
lemma zaw :
   Continuous (fun x:(Sp R).pt ℂ => x.support):=by
 apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
 rintro _ ⟨r,rfl⟩
 have e:((fun x:(Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r:Set (PrimeSpectrum _)))
     = {x | x.toRingHom r≠ 0}:=Set.ext fun x => ztT x r
 erw [e]
 exact isOpen_ne_fun (zgV R r) continuous_const
end Sp
lemma Scheme.pt.zaw :
   Continuous (fun x:X.pt ℂ => x.support):=by
 apply continuous_def.mpr
 intro U hU
 apply zeS.mpr
 intro R _ g
 exact hU.preimage (g.continuous.comp Sp.zaw)
namespace Sp
private lemma zxt (x:Sp R) (a:(Sp R).Os x) :
   ∃ r s:R,IsUnit (raw s x)∧ a* raw s x= raw r x:=by
 let p:PrimeSpectrum R:=x
 let B:=(Spec.structureSheaf R).presheaf.stalk p
 have h (r):raw r x= algebraMap R B r:=zpb r x
 obtain ⟨⟨r,s⟩,e⟩:=IsLocalization.surj p.asIdeal.primeCompl (show B from a)
 refine ⟨r,s,?_,?_⟩
 · rw [h]
   exact IsLocalization.map_units B s
 · rw [h,h]
   exact e
lemma zfX {x:(Sp R).pt ℂ} {f:(Sp R).Raw}
   (h:(Sp R).za x.support f) :
   za k (fun y => y.eval f) x:=by
 obtain ⟨r,s,u,e⟩:=zxt _ (f x.support)
 have hs:x.toRingHom s≠ 0:=by
   rw [← zcK]
   exact (u.map x.jg).ne_zero
 have he:=(h.mul (zgo s _)).eventuallyEq (zgo r _) e
 apply ((zde x r).div (zde x s) hs).congr
 filter_upwards [zaw.continuousAt.tendsto.eventually he,
     (zgV R s).continuousAt.eventually_ne hs] with y ey hy
 apply (div_eq_iff hy).mpr
 rw [← zcK,← zcK,← map_mul]
 exact y.eval_congr ey.symm
end Sp
section Final
variable {Z:Type*} [TopologicalSpace Z] {f:X.pt ℂ→ Z} {U:Set (X.pt ℂ)}
lemma Scheme.pt.continuousOn_iff (hU:IsOpen U) :
   ContinuousOn f U↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),
     ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U):=by
 refine ⟨fun h R _ g => h.comp g.zac.continuousOn (fun _ => id),fun h => ?_⟩
 rw [continuousOn_open_iff hU]
 intro V hV
 apply zeS.mpr
 intro R _ g
 exact (h R g).isOpen_inter_preimage (hU.preimage g.zac) hV
variable [zf Z]
lemma zAB (hU:IsOpen U) :
   zK k f U↔ ∀ (R:Type) [CommRing R] (g:Sp R ⟶ X),
     zK k (f ∘ g.pt) (g.pt ⁻¹' U):=by
 refine ⟨fun h _ _ g _ hx => (h hx).comp (g.zal _),fun h => ?_⟩
 have hc:=(Scheme.pt.continuousOn_iff hU).mpr
   (fun R _ g => (h R g).continuousOn)
 intro x hx
 filter_upwards [hU.eventually_mem hx] with y hy
 refine ⟨hc.continuousAt (hU.mem_nhds hy),?_⟩
 rintro l le _ p s rfl ⟨R,_,g,q,e,hq⟩
 rw [e.eq_of_nhds] at hy
 exact (((h R g hy).mono le).comp (Sp.zfn.mpr hq)).zjQ.congr (e.symm.fun_comp f)
end Final
lemma Scheme.pt.zfX {x:X.pt ℂ} {f:X.Raw} (h:X.za x.support f) :
   (Ztv.Analytic.za) k (fun y => y.eval f) x:=by
 obtain ⟨U,hx,hU⟩:=h.zAf
 have ho:=U.isOpen.preimage zaw
 refine (zAB ho).mpr ?_ hx
 intro R _ g
 simp only [Function.comp_def,zem]
 intro y hy
 exact Sp.zfX ((hU _ hy).map g _)
lemma Scheme.za.zCg {x:X.pt ℂ} {f:X.Raw} (h:X.za x.support f) :
   (Ztv.Analytic.za .hol) (fun y => y.eval f) x:=pt.zfX h
lemma Scheme.pt.zvp {x:X.pt ℂ} {f:X.Raw} (h:X.za x.support f) :
   ContinuousAt (fun y => y.eval f) x :=
 h.zCg.continuousAt
namespace Scheme.pt
variable {I:Type*} {l:Filter I}
lemma zfs (x:X.pt ℂ) :
   ∃ (R:Type) (_:CommRing R) (g:Sp R ⟶ X) (_:IsOpenImmersion g)
     (y:(Sp R).pt ℂ),g.pt y= x:=by
 let f:=X.affineCover.f (X.affineCover.idx x.support)
 have h:x.support∈ Set.range f:=X.affineCover.covers _
 have:IsOpenImmersion f:=by unfold f;infer_instance
 have e:=x.zer f h
 exact ⟨_,_,f,this,_,e⟩
lemma zlf (g:X ⟶ Y) [IsOpenImmersion g] (x:X.pt ℂ)
   {v:I→ Y.pt ℂ}
   (h:Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
   ∀ᶠ i in l,v i∈ Set.range g.pt:=by
 have:=g.isOpenEmbedding.isOpen_range.eventually_mem
   (show (g.pt x).support∈ Set.range g from ⟨_,rfl⟩)
 exact (h.eventually this).mono fun _ => (zwG _ _).mpr
lemma zqa (g:X ⟶ Y) [SurjectiveOnStalks g]
   {x:X.pt ℂ} {f:X.Raw} (h:X.za x.support f) :
   ∃ s:Y.Raw,Y.za (g.pt x).support s ∧
     ∀ᶠ z in 𝓝 x.support,g.zaR s z= f z:=by
 obtain ⟨a,e⟩:=g.stalkMap_surjective x.support (f x.support)
 obtain ⟨s,hs,rfl⟩:=Y.zAe a
 exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩
section Limit
def zae (u:I→ X.pt ℂ) (l:Filter I) (x:X.pt ℂ):Prop :=
 Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
 ∀ f:X.Raw,X.za x.support f →
   Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))
variable {u:I→ X.pt ℂ} {x:X.pt ℂ}
lemma zae.zdo
   (g:X ⟶ Y) [IsPreimmersion g] {v:I→ Y.pt ℂ}
   (h:zae v l (g.pt x)) (e:v =ᶠ[l] g.pt ∘ u) :
   zae u l x:=by
 have hc:Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
   g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
 refine ⟨hc,fun f hf => ?_⟩
 obtain ⟨s,hs,es⟩:=zqa g hf
 have ht:=h.2 s hs
 rw [zem,x.eval_congr es.self_of_nhds] at ht
 apply ht.congr'
 filter_upwards [e,hc.eventually es] with i ei hi
 rw [ei,Function.comp_apply,zem]
 exact (u i).eval_congr hi
lemma zae.zyA {u:I→ (Sp R).pt ℂ} {x:(Sp R).pt ℂ}
   (h:zae u l x):Tendsto u l (𝓝 x):=by
 rw [(Sp.zeH R).tendsto_nhds_iff,tendsto_pi_nhds]
 intro r
 simpa only [Sp.zcK] using! h.2 _ (Sp.zgo r _)
lemma zae.tendsto (h:zae u l x):Tendsto u l (𝓝 x):=by
 classical
 obtain ⟨R,_,g,_,z,rfl⟩:=zfs x
 let v:I→ (Sp R).pt ℂ:=fun i =>
   if h:u i∈ Set.range g.pt then h.choose else z
 have e:g.pt ∘ v =ᶠ[l] u:=by
   filter_upwards [zlf g z h.1] with i hi
   simp only [Function.comp_apply,v,dif_pos hi]
   exact hi.choose_spec
 have hv:=(zae.zdo g h e.symm).zyA
 exact (g.zac.continuousAt.tendsto.comp hv).congr' e
lemma tendsto_iff:Tendsto u l (𝓝 x) ↔
   Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
   ∀ f:X.Raw,X.za x.support f →
     Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
 ⟨fun h => ⟨zaw.continuousAt.tendsto.comp h,
   fun _ hf => (zvp hf).tendsto.comp h⟩,
  zae.tendsto⟩
end Limit
section Regular
def jT (k:Reg) (u:T→ X.pt ℂ) (t:T):Prop :=
 ∀ᶠ z in 𝓝 t,ContinuousAt (fun w => (u w).support) z ∧
   ∀ f:X.Raw,X.za (u z).support f→ (Ztv.Analytic.za) k (fun w => (u w).eval f) z
variable {u:T→ X.pt ℂ}
lemma jT.zdo (g:X ⟶ Y) [IsPreimmersion g]
   {v:T→ Y.pt ℂ} (h:jT k v t) (e:v =ᶠ[𝓝 t] g.pt ∘ u) :
   jT k u t:=by
 unfold jT
 filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
 have hc:ContinuousAt (fun w => (u w).support) z :=
   g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
 refine ⟨hc,fun f hf => ?_⟩
 obtain ⟨s,hs,es⟩:=zqa g hf
 apply (hz.2 s (by rw [ez.eq_of_nhds];exact hs)).congr
 filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
 rw [ew,Function.comp_apply,zem]
 exact (u w).eval_congr hw
lemma jT.affine {u:T→ (Sp R).pt ℂ} (h:jT k u t):(Ztv.Analytic.za) k u t:=by
 rw [Sp.zfn,zbN]
 filter_upwards [h] with z hz
 intro r
 simpa only [Sp.zcK] using! hz.2 _ (Sp.zgo r _)
lemma jT.qF (h:jT k u t):(Ztv.Analytic.za) k u t:=by
 classical
 obtain ⟨R,_,g,_,x,hx⟩:=zfs (u t)
 let v:T→ (Sp R).pt ℂ:=fun z =>
   if h:u z∈ Set.range g.pt then h.choose else x
 have he : ∀ᶠ z in 𝓝 t,u z∈ Set.range g.pt :=
   zlf g x (by rw [hx];exact h.self_of_nhds.1)
 have e:g.pt ∘ v =ᶠ[𝓝 t] u:=by
   filter_upwards [he] with z hz
   simp only [Function.comp_apply,v,dif_pos hz]
   exact hz.choose_spec
 have hv:=(jT.zdo g h e.symm).affine
 exact ((g.zal _).comp hv).congr e
lemma zeb:(Ztv.Analytic.za) k u t ↔
   ∀ᶠ z in 𝓝 t,ContinuousAt (fun w => (u w).support) z ∧
     ∀ f:X.Raw,X.za (u z).support f→ (Ztv.Analytic.za) k (fun w => (u w).eval f) z :=
 ⟨fun h => h.eventually.mono (fun _ hz =>
     ⟨zaw.continuousAt.comp hz.continuousAt,
      fun _ hf => (zfX hf).comp hz⟩),
   jT.qF⟩
end Regular
end Scheme.pt
namespace Scheme.Hom
variable (f:X ⟶ Y)
lemma zhN [SurjectiveOnStalks f] {K:Type} [Field K] :
   Set.range (f.pt:X.pt K→ _)= pt.support ⁻¹' Set.range f:=by
 ext y
 constructor
 · rintro ⟨x,rfl⟩
   exact ⟨_,rfl⟩
 · rintro ⟨z,hz⟩
   let g:=y.zaL _ hz.symm
   have hk:RingHom.ker (f.zL z)≤ RingHom.ker g:=by
     intro a ha
     apply RingHom.mem_ker.mpr
     by_contra h
     have hu:=(isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
     exact (hu.map (f.zL z)).ne_zero ha
   let h:=(f.zL z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
   have e:h.comp (f.zL z)= g:=RingHom.liftOfSurjective_comp ..
   refine ⟨(X.qn z).map h,?_⟩
   rw [pt.zcY,zqP,pt.map_map,e]
   exact y.zhM _ _
lemma zcm [IsPreimmersion f] :
   IsEmbedding (f.pt:X.pt ℂ→ _):=by
 refine ⟨isInducing_iff_nhds.mpr (fun x =>
   le_antisymm (map_le_iff_le_comap.mp f.zac.continuousAt) ?_),f.ziG⟩
 have ht:Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
   map_le_iff_le_comap.mpr le_rfl
 exact tendsto_id'.mp (pt.zae.zdo f (u:=id)
   (pt.tendsto_iff.mp ht) .rfl).tendsto
lemma zhu [IsOpenImmersion f] :
   IsOpenEmbedding (f.pt:X.pt ℂ→ _):=by
 refine ⟨f.zcm,?_⟩
 rw [zhN]
 exact f.isOpenEmbedding.isOpen_range.preimage pt.zaw
lemma ztE [IsClosedImmersion f] :
   IsClosedEmbedding (f.pt:X.pt ℂ→ _):=by
 refine ⟨f.zcm,?_⟩
 rw [zhN]
 exact f.isClosedEmbedding.isClosed_range.preimage pt.zaw
lemma zlT [IsPreimmersion f] {u:T→ X.pt ℂ} :
   (Ztv.Analytic.za) k (fun z => f.pt (u z)) t↔ (Ztv.Analytic.za) k u t :=
 ⟨fun h => (pt.jT.zdo f (pt.zeb.mp h) .rfl).qF,
   fun h => (f.zal _).comp h⟩
variable {π:X ⟶ S} {π':Y ⟶ S} {s:S.pt ℂ}
def zpE (π:X ⟶ S) (s:S.pt ℂ):C(π.An s,X) :=
 ⟨fun x => x.1.support,pt.zaw.comp continuous_subtype_val⟩
lemma zyf [IsPreimmersion f] (w:CategoryStruct.comp f π'= π) :
   IsEmbedding (f.an (s:=s) w) :=
 IsEmbedding.of_comp (f.znw w) continuous_subtype_val
   (f.zcm.comp IsEmbedding.subtypeVal)
lemma zvM [IsPreimmersion f] (w:CategoryStruct.comp f π'= π) {u:T→ π.An s} :
   (Ztv.Analytic.za) k (fun z => f.an w (u z)) t↔ (Ztv.Analytic.za) k u t:=by
 rw [zby,zby]
 exact f.zlT
lemma zwJ [SurjectiveOnStalks f] (w:CategoryStruct.comp f π'= π) :
   Set.range (f.an (s:=s) w)= (π'.zpE s) ⁻¹' Set.range f:=by
 ext y
 constructor
 · rintro ⟨x,rfl⟩
   exact ⟨_,rfl⟩
 · intro hy
   obtain ⟨x,hx⟩:y.1∈ Set.range f.pt:=by rw [f.zhN];exact hy
   exact ⟨⟨x,by rw [← w,pt.qf,hx,y.2]⟩,Subtype.ext hx⟩
lemma zlx [IsOpenImmersion f] (w:CategoryStruct.comp f π'= π) :
   IsOpenEmbedding (f.an (s:=s) w) :=
 ⟨f.zyf w,by
   rw [zwJ]
   exact f.isOpenEmbedding.isOpen_range.preimage (π'.zpE s).continuous⟩
def znV {U V:Type} [TopologicalSpace U] [zf U]
   [TopologicalSpace V] [zf V] [Nonempty U]
   (g:U→ V) (h:IsOpenEmbedding g) (hg : ∀ u,(Ztv.Analytic.za .hol) g u)
   (hi : ∀ (v:V→ U) (x:V),(Ztv.Analytic.za .hol) (fun z => g (v z)) x→ (Ztv.Analytic.za .hol) v x) :
   zD U V where
 toOpenPartialHomeomorph:=h.toOpenPartialHomeomorph g
 zaU _ _:=hg _
 zbg:=by
   let e:=h.toOpenPartialHomeomorph g
   intro x hx
   exact hi _ x (zak.congr
     ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))
def zcw [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
   zD (X.pt ℂ) (Y.pt ℂ) :=
 znV f.pt f.zhu f.zal (fun _ _ => f.zlT.mp)
def ziJ [IsOpenImmersion f] [Nonempty (π.An s)] (w:CategoryStruct.comp f π'= π) :
   zD (π.An s) (π'.An s) :=
 znV (f.an w) (f.zlx w) (f.zqu w)
   (fun _ _ => (f.zvM w).mp)
variable [IsOpenImmersion f]
section
variable [Nonempty (X.pt ℂ)]
@[simp] lemma zFY:f.zcw.source= Set.univ:=rfl
@[simp] lemma zFZ:f.zcw.target= Set.range f.pt :=
 f.zhu.toOpenPartialHomeomorph_target _
@[simp] lemma zGA:(f.zcw:X.pt ℂ→ Y.pt ℂ)= f.pt:=rfl
end
section
variable [Nonempty (π.An s)] (w:CategoryStruct.comp f π'= π)
@[simp] lemma zFT :
   (f.ziJ (s:=s) w).source= Set.univ:=rfl
@[simp] lemma zFU :
   (f.ziJ (s:=s) w).target= Set.range (f.an w) :=
 (f.zlx w).toOpenPartialHomeomorph_target _
@[simp] lemma zGz :
   (f.ziJ w:π.An s→ π'.An s)= f.an w:=rfl
end
end Scheme.Hom
namespace Scheme.pt
open CategoryTheory.Limits
def zeg (x:X.pt ℂ) (y:Y.pt ℂ):(X ⨯ Y).pt ℂ :=
 ⟨prod.lift x.hom y.hom⟩
lemma zAk (x:X.pt ℂ) (y:Y.pt ℂ) :
   Hom.pt prod.fst (zeg x y)= x:=pt.ext (prod.lift_fst ..)
lemma zAD (x:X.pt ℂ) (y:Y.pt ℂ) :
   Hom.pt prod.snd (zeg x y)= y:=pt.ext (prod.lift_snd ..)
lemma zoZ (z:(X ⨯ Y).pt ℂ) :
   zeg (Hom.pt prod.fst z) (Hom.pt prod.snd z)= z :=
 pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))
private lemma zye {A:Type} [CommRing A]
   (f:Sp R ⟶ X) (g:Sp A ⟶ Y)
   (w:(Sp R).pt ℂ × (Sp A).pt ℂ) :
   (Ztv.Analytic.za .hol) (fun z => zeg (f.pt z.1) (g.pt z.2)) w:=by
 let V:=(Sp R).pt ℂ × (Sp A).pt ℂ
 let H:Subalgebra ℂ (V→ ℂ) :=
   { carrier:={p | ∀ z,(Ztv.Analytic.za .hol) p z}
     algebraMap_mem':=fun _ _ => zbE
     add_mem':=fun a b z => (a z).add (b z)
     mul_mem':=fun a b z => (a z).mul (b z)}
 let a:=(RingHom.pi fun z:V => z.1.toRingHom).codRestrict H
   (fun r _ => (Sp.zde _ r).comp zcH)
 let b:=(RingHom.pi fun z:V => z.2.toRingHom).codRestrict H
   (fun r _ => (Sp.zde _ r).comp zcI)
 let p:=prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
 let φ (z:V):=(Pi.evalRingHom _ z).comp H.val.toRingHom
 have hφ:(Ztv.Analytic.za .hol) (fun z => Sp.pt (φ z)) w :=
   Sp.zdF.mpr (zbN.mpr (Eventually.of_forall fun z q => q.2 z))
 apply ((p.zal _).comp hφ).congr (Eventually.of_forall fun z => ?_)
 rw [Function.comp_apply,← zoZ (p.pt _)]
 unfold p
 rw [← qf,← qf,prod.lift_fst,prod.lift_snd,
   qf,qf,Sp.map_pt,Sp.map_pt,Sp.toRingHom_pt]
 have ha:(φ z).comp a= z.1.toRingHom:=RingHom.ext fun _ => rfl
 have hb:(φ z).comp b= z.2.toRingHom:=RingHom.ext fun _ => rfl
 rw [ha,hb,Sp.zbe,Sp.zbe]
lemma zEy (w:X.pt ℂ × Y.pt ℂ):(Ztv.Analytic.za .hol) (fun z => zeg z.1 z.2) w:=by
 obtain ⟨x,y⟩:=w
 obtain ⟨R,_,f,_,x,rfl⟩:=zfs x
 obtain ⟨A,_,g,_,y,rfl⟩:=zfs y
 have:Nonempty ((Sp R).pt ℂ):=⟨x⟩
 have:Nonempty ((Sp A).pt ℂ):=⟨y⟩
 exact ((f.zcw.prod g.zcw).zim
   (x:=(x,y)) le_rfl ⟨trivial,trivial⟩).mp (zye f g _)
def znl (X Y:Scheme.{0}):(X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
 toFun z:=(Hom.pt prod.fst z,Hom.pt prod.snd z)
 invFun w:=⟨prod.lift w.1.hom w.2.hom⟩
 left_inv:=zoZ
 right_inv _:=Prod.ext (zAk _ _) (zAD _ _)
 continuous_toFun:=(Hom.zac _).prodMk (Hom.zac _)
 continuous_invFun:=continuous_iff_continuousAt.mpr fun _ => (zEy _).continuousAt
end Scheme.pt
open CategoryTheory.Limits
section Pullback
variable {P:Scheme.{0}} {a:P ⟶ X} {b:P ⟶ Y} {f:X ⟶ S} {g:Y ⟶ S}
 (h:IsPullback a b f g)
include h
lemma zrG:IsImmersion (prod.lift a b):=by
 have hd:IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g):=by
   refine IsPullback.mk' ?_ ?_ ?_
   · simp [h.w]
   · intro _ _ _ _ e
     exact h.hom_ext
       (by simpa [prod.lift_fst] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.fst) e)
       (by simpa [prod.lift_snd] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.snd) e)
   · intro _ u v e
     have e₁:CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp v prod.fst) f= u:=by simpa [prod.lift_fst] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.fst) e.symm
     have e₂:CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp v prod.snd) g= u:=by simpa [prod.lift_snd] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.snd) e.symm
     refine ⟨h.lift _ _ (e₁.trans e₂.symm),?_,?_⟩
     · rw [← Category.assoc,h.lift_fst,e₁]
     · apply prod.hom_ext <;> simp [prod.lift_fst,prod.lift_snd]
 exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance
open Scheme
lemma _root_.CategoryTheory.IsPullback.zcm :
   IsEmbedding (fun z:P.pt ℂ => (a.pt z,b.pt z)):=by
 have:=zrG h
 have e:(pt.znl X Y) ∘ (prod.lift a b).pt =
     (fun z => (a.pt z,b.pt z)):=by
   funext z
   change (Hom.pt prod.fst _,Hom.pt prod.snd _)= _
   rw [← pt.qf,← pt.qf,prod.lift_fst,prod.lift_snd]
 rw [← e]
 exact (pt.znl X Y).isEmbedding.comp (prod.lift a b).zcm
lemma _root_.CategoryTheory.IsPullback.zEc :
   Set.range (fun z:P.pt ℂ => (a.pt z,b.pt z)) =
     {p | f.pt p.1= g.pt p.2}:=by
 ext p
 constructor
 · rintro ⟨z,rfl⟩
   exact (pt.qf _ _ _).symm.trans (by rw [h.w];exact pt.qf _ _ _)
 · intro hp
   exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
     Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩
variable {y:Y.pt ℂ} {s:S.pt ℂ} (e:g.pt y= s)
section
variable {π:P ⟶ S} (w:CategoryStruct.comp a f= π)
end
end Pullback
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
open Filter Topology Ztv.Analytic CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry
variable {P X Y S:Scheme.{0}}
section Pullback
variable {a:P ⟶ X} {b:P ⟶ Y} {f:X ⟶ S} {g:Y ⟶ S}
 (h:IsPullback a b f g)
def _root_.CategoryTheory.IsPullback.zot :
   P.pt ℂ ≃ₜ Function.Pullback (f.pt:X.pt ℂ→ _) g.pt :=
 h.zcm.toHomeomorph.trans (.setCongr h.zEc)
lemma _root_.CategoryTheory.IsPullback.zwI (z:P.pt ℂ) :
   (h.zot z).1= (a.pt z,b.pt z):=rfl
variable {k:Reg}
end Pullback
namespace Scheme.Hom
variable (f:X ⟶ Y) {π:X ⟶ S} {π':Y ⟶ S} {s:S.pt ℂ}
lemma toPullbackDiag_pt :
   toPullbackDiag (f.pt:X.pt ℂ→ _) =
     (IsPullback.of_hasPullback f f).zot ∘ (pullback.diagonal f).pt:=by
 funext x
 apply Subtype.ext
 simp only [Function.comp_apply,IsPullback.zwI,← pt.qf,
   pullback.diagonal_fst,pullback.diagonal_snd,pt.zjX]
 rfl
section
variable [AlgebraicGeometry.IsSeparated f]
lemma zlO:IsSeparatedMap (f.pt:X.pt ℂ→ _):=by
 rw [isSeparatedMap_iff_isClosedEmbedding,toPullbackDiag_pt]
 exact (Homeomorph.isClosedEmbedding _).comp (ztE _)
instance zIC (y:Y.pt ℂ):T2Space (f.An y) where
 t2 x x':=f.zlO.comp_right continuous_subtype_val Subtype.val_injective x x'
   (x.2.trans x'.2.symm)
end
instance _root_.AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
   T2Space (X.pt ℂ) where
 t2 x x':=(terminal.from X).zlO x x' (pt.ext (Subsingleton.elim ..))
section
variable [IsOpenImmersion (pullback.diagonal f)]
lemma zti:IsLocallyInjective (f.pt:X.pt ℂ→ _):=by
 rw [IsLocallyInjective_iff_isOpenEmbedding,toPullbackDiag_pt]
 exact (Homeomorph.isOpenEmbedding _).comp (zhu _)
end
end Scheme.Hom
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
open scoped TensorProduct
open scoped KaehlerDifferential
namespace RingHom
variable {R A:Type*} [CommRing R] [CommRing A] {ι:Type*}
def qk (f:R →+* A) (z:ι→ A):Prop :=
 (MvPolynomial.eval₂Hom f z).FormallySmooth
def jy (f:R →+* A) (z:ι→ A):Prop :=
 (MvPolynomial.eval₂Hom f z).FormallyEtale
end RingHom
end
end
end
section
section
noncomputable section
open CategoryTheory
universe u
namespace AlgebraicGeometry.Scheme.Hom
variable {X S:Scheme.{u}} {ι:Type*}
def qm (f:X ⟶ S) (x:X):Prop :=
 ∃ U:X.Opens,x∈ U∧ LocallyOfFinitePresentation (U.ι ≫ f)
structure zQ (f:X ⟶ S) (x:X):Prop where
 zW:f.qm x
 zZ:(f.zL x).FormallySmooth
structure qd (f:X ⟶ S) (x:X):Prop where
 zW:f.qm x
 zZ:(f.zL x).FormallyEtale
structure jK (f:X ⟶ S) (x:X) (z:ι→ X.Os x):Prop where
 zW:f.qm x
 zZ:(f.zL x).qk z
structure zD (f:X ⟶ S) (x:X) (z:ι→ X.Os x):Prop where
 zW:f.qm x
 zZ:(f.zL x).jy z
end AlgebraicGeometry.Scheme.Hom
end
end
end
section
section
noncomputable section
namespace RingHom
universe u v w
open Function
variable {R:Type u} {A:Type v} {B C:Type*}
 [CommRing R] [CommRing A] [CommRing B] [CommRing C]
 {f:R →+* A} {g:A →+* B}
lemma formallyEtale_iff :
   f.FormallyEtale↔ f.FormallySmooth∧ f.FormallyUnramified:=by
 let:=f.toAlgebra
 exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm
lemma FormallyEtale.formallySmooth (hf:f.FormallyEtale):f.FormallySmooth :=
 (formallyEtale_iff.mp hf).1
lemma FormallyEtale.formallyUnramified (hf:f.FormallyEtale):f.FormallyUnramified :=
 (formallyEtale_iff.mp hf).2
lemma FormallyEtale.of_bijective (hf:Bijective f):f.FormallyEtale :=
 formallyEtale_iff.mpr ⟨.of_bijective hf,.of_surjective hf.2⟩
lemma FormallyEtale.localization [Algebra R A] (M:Submonoid R) [IsLocalization M A] :
   (algebraMap R A).FormallyEtale :=
 formallyEtale_algebraMap.mpr (.of_isLocalization M)
lemma FormallySmooth.of_comp (hf:f.FormallyUnramified)
   (h:(g.comp f).FormallySmooth):g.FormallySmooth:=by
 algebraize [f,g,g.comp f]
 exact Algebra.FormallySmooth.of_restrictScalars R A B
lemma FormallySmooth.lift (hf:f.FormallySmooth)
   {p:B →+* C} (surj:Surjective p) (nilp:IsNilpotent (ker p))
   {r:R →+* B} {a:A →+* C} (h:p.comp r= a.comp f) :
   ∃ b:A →+* B,p.comp b= a∧ b.comp f= r:=by
 algebraize [f,r,p.comp r]
 let q:B →ₐ[R] C:=⟨p,fun _ ↦ rfl⟩
 let x:A →ₐ[R] C:=⟨a,RingHom.congr_fun h.symm⟩
 let y:=Algebra.FormallySmooth.liftOfSurjective x q surj nilp
 exact ⟨y.toRingHom,congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
   x q surj nilp),RingHom.ext y.commutes⟩
lemma FormallyUnramified.ext (hf:f.FormallyUnramified) {p:B →+* C}
   (nilp:IsNilpotent (ker p)) {a b:A →+* B}
   (h:p.comp a= p.comp b) (hh:a.comp f= b.comp f):a= b:=by
 algebraize [f,b.comp f]
 let x:A →ₐ[R] B:=⟨a,RingHom.congr_fun hh⟩
 let y:A →ₐ[R] B:=⟨b,fun _ ↦ rfl⟩
 exact congrArg AlgHom.toRingHom
   (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)
lemma FormallySmooth.of_lift (h : ∀ ⦃D:Type max u v⦄ [CommRing D] (p:D →+* A),
   Surjective p→ ker p ^ 2 = ⊥ → ∀ (r:R →+* D),p.comp r= f →
   ∃ b:A →+* D,p.comp b= RingHom.id _∧ b.comp f= r) :
   f.FormallySmooth:=by
 let:=f.toAlgebra
 let P:=Algebra.Generators.self R A
 let a:=IsScalarTower.toAlgHom R P.Ring A
 let p:=a.kerSquareLift
 have surj:Surjective p :=
   Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
 have sq:ker p.toRingHom ^ 2 = ⊥ := by
   rw [AlgHom.ker_kerSquareLift,Ideal.cotangentIdeal_square]
 obtain ⟨b,h1,h2⟩:=h p.toRingHom surj sq _ p.comp_algebraMap
 exact Algebra.FormallySmooth.of_split a ⟨b,RingHom.congr_fun h2⟩
   (AlgHom.ext (RingHom.congr_fun h1))
lemma FormallyUnramified.zgH (h : ∀ ⦃D:Type v⦄ [CommRing D] (p:D →+* A),
   ker p ^ 2 = ⊥ → ∀ (a b:A →+* D),p.comp a= RingHom.id _ →
   p.comp b= RingHom.id _ → a.comp f= b.comp f→ a= b) :
   f.FormallyUnramified:=by
 let:=f.toAlgebra
 let p:=(Algebra.TensorProduct.lmul' R (S:=A)).kerSquareLift
 have sq:ker p.toRingHom ^ 2 = ⊥ := by
   rw [AlgHom.ker_kerSquareLift,Ideal.cotangentIdeal_square]
 constructor
 by_contra! hn
 obtain ⟨a,b,ne⟩:=(KaehlerDifferential.endEquiv R A).injective.nontrivial
 exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
   (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
   (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))
variable {ι:Type w} {κ:Type*} {z:ι→ A} {t:κ→ B}
open MvPolynomial
def zbf (f:R →+* A) (z:ι→ A):Prop :=
 (eval₂Hom f z).FormallyUnramified
lemma zmy:f.jy z↔ f.qk z∧ f.zbf z :=
 formallyEtale_iff
lemma jy.zBe (h:f.jy z):f.qk z :=
 (zmy.mp h).1
lemma qk.formallySmooth (h:f.qk z):f.FormallySmooth:=by
 have:(eval₂Hom f z).comp (algebraMap R _)= f:=RingHom.ext (eval₂Hom_C _ _)
 rw [← this]
 exact .comp (formallySmooth_algebraMap.mpr inferInstance) h
lemma qk.lift (hf:f.qk z)
   {p:B →+* C} (surj:Surjective p) (nilp:IsNilpotent (ker p))
   {r:R →+* B} {a:A →+* C} (h:p.comp r= a.comp f)
   (v:ι→ B) (hv : ∀ i,p (v i)= a (z i)) :
   ∃ b:A →+* B,p.comp b= a∧ b.comp f= r∧ ∀ i,b (z i)= v i:=by
 obtain ⟨b,hp,hb⟩:=FormallySmooth.lift hf surj nilp
   (r:=eval₂Hom r v) (a:=a) (by rw [comp_eval₂Hom,comp_eval₂Hom,h,funext hv])
 refine ⟨b,hp,RingHom.ext fun x ↦ ?_,fun i ↦ ?_⟩
 · simpa using RingHom.congr_fun hb (MvPolynomial.C x)
 · simpa using RingHom.congr_fun hb (X i)
lemma zbf.ext (hf:f.zbf z)
   {p:B →+* C} (nilp:IsNilpotent (ker p)) {a b:A →+* B}
   (h:p.comp a= p.comp b) (hh:a.comp f= b.comp f)
   (hz : ∀ i,a (z i)= b (z i)):a= b :=
 FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom,comp_eval₂Hom,hh,funext hz])
lemma qk.of_lift (h : ∀ ⦃D:Type max u v w⦄ [CommRing D] (p:D →+* A),
   Surjective p→ ker p ^ 2 = ⊥ → ∀ (r:R →+* D),p.comp r= f →
   ∀ v:ι→ D,(∀ i,p (v i)= z i) →
   ∃ b:A →+* D,p.comp b= RingHom.id _∧ b.comp f= r∧ ∀ i,b (z i)= v i) :
   f.qk z:=by
 refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
 obtain ⟨b,hp,hb,hz⟩:=h p surj sq (r.comp MvPolynomial.C)
   (by rw [← RingHom.comp_assoc,hr];exact RingHom.ext (eval₂Hom_C _ _))
   (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
 refine ⟨b,hp,ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
 · rw [RingHom.comp_apply,eval₂Hom_C]
   exact RingHom.congr_fun hb x
 · simpa using hz i
lemma zbf.zgH (h : ∀ ⦃D:Type v⦄ [CommRing D] (p:D →+* A),
   ker p ^ 2 = ⊥ → ∀ (a b:A →+* D),p.comp a= RingHom.id _ →
   p.comp b= RingHom.id _ → a.comp f= b.comp f →
   (∀ i,a (z i)= b (z i))→ a= b) :
   f.zbf z :=
 FormallyUnramified.zgH fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
   (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
   (fun i ↦ by simpa using RingHom.congr_fun hab (X i))
lemma qk.restrict (h:f.qk z) {e:κ→ ι} (he:Injective e) :
   f.qk (z ∘ e):=by
 refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
 choose w hw using fun i ↦ surj (z i)
 obtain ⟨b,hp,hb,hz⟩:=h.lift surj ⟨2,sq⟩ (a:=RingHom.id _) hr (extend e v w) (by
   intro i
   by_cases hi : ∃ j,e j= i
   · obtain ⟨j,rfl⟩:=hi
     rw [he.extend_apply]
     exact hv j
   · rw [extend_apply' _ _ _ hi]
     exact hw i)
 exact ⟨b,hp,hb,fun j ↦ (hz (e j)).trans (he.extend_apply _ _ _)⟩
lemma zlL [IsEmpty ι]:f.qk z↔ f.FormallySmooth:=by
 refine ⟨qk.formallySmooth,fun h ↦ qk.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
 obtain ⟨b,hp,hb⟩:=h.lift surj ⟨2,sq⟩ (a:=RingHom.id _) hr
 exact ⟨b,hp,hb,isEmptyElim⟩
lemma FormallyUnramified.zCB (h:f.FormallyUnramified) (z:ι→ A):f.zbf z :=
 zbf.zgH fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2,sq⟩ (ha.trans hb.symm) hab
lemma zwX [IsEmpty ι]:f.zbf z↔ f.FormallyUnramified :=
 ⟨fun h ↦ .zgH fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2,sq⟩ (ha.trans hb.symm) hab isEmptyElim,
  fun h ↦ h.zCB _⟩
lemma zlK [IsEmpty ι]:f.jy z↔ f.FormallyEtale:=by
 rw [zmy,formallyEtale_iff,zlL,zwX]
lemma qk.postcomp (hf:f.qk z) (hg:g.FormallySmooth) :
   (g.comp f).qk (g ∘ z):=by
 unfold qk
 change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
 rw [← comp_eval₂Hom]
 exact .comp hf hg
lemma jy.postcomp (hf:f.jy z) (hg:g.FormallyEtale) :
   (g.comp f).jy (g ∘ z):=by
 unfold jy
 change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
 rw [← comp_eval₂Hom]
 exact .comp hf hg
section Quotient
variable {w:κ→ A}
end Quotient
section BaseChange
variable {S:Type*} [CommRing S] [Algebra R S] [Algebra R A]
 [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R S B] [IsScalarTower R A B]
end BaseChange
end RingHom
end
end
end
section
section
noncomputable section
open CategoryTheory Filter Topology
namespace AlgebraicGeometry
universe u
variable {X Y Z:Scheme.{u}} {f:X ⟶ Y} {g:Y ⟶ Z}
lemma zkb (f:X ⟶ Y) (g:Y ⟶ Z)
   [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
   LocallyOfFinitePresentation f:=by
 refine (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
   ((RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
     RingHom.finitePresentation_holdsForLocalizationAway).left)).mpr fun x ↦ ?_
 obtain ⟨U,hU,hxU, -⟩:=exists_isAffineOpen_mem_and_subset
   (show g (f x)∈ (⊤ : Z.Opens) from trivial)
 obtain ⟨V,hV,hxV,leV⟩:=exists_isAffineOpen_mem_and_subset
   (show f x∈ g ⁻¹ᵁ U from hxU)
 obtain ⟨W,hW,hxW,leW⟩:=exists_isAffineOpen_mem_and_subset
   (show x∈ f ⁻¹ᵁ V from hxV)
 refine ⟨⟨V,hV⟩,⟨W,hW⟩,hxW,leW,
   RingHom.FinitePresentation.of_comp_finiteType _ ?_ (g.finiteType_appLE hU hV leV)⟩
 rw [← CommRingCat.hom_comp]
 erw [f.appLE_comp_appLE]
 exact (f ≫ g).finitePresentation_appLE hU hW _
namespace Scheme.Hom
variable {x:X}
lemma zW (f:X ⟶ Y) [LocallyOfFinitePresentation f] (x:X):f.qm x :=
 ⟨⊤,trivial,inferInstance⟩
lemma zuM:LocallyOfFinitePresentation f↔ ∀ x,f.qm x:=by
 refine ⟨fun _ ↦ zW f,fun h ↦ ?_⟩
 choose U hx hU using h
 letI:IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
   HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation) (Q:=RingHom.FinitePresentation)
 refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) U
   (top_le_iff.mp ?_) hU
 exact fun x _ ↦ le_iSup U x (hx x)
lemma qm.shrink (h:f.qm x) {U:X.Opens} (hx:x∈ U) :
   ∃ V≤ U,x∈ V∧ LocallyOfFinitePresentation (V.ι ≫ f):=by
 obtain ⟨V,hxV,hV⟩:=h
 refine ⟨U ⊓ V,inf_le_left,⟨hx,hxV⟩,?_⟩
 rw [← X.homOfLE_ι (inf_le_right (a:=U) (b:=V)),Category.assoc]
 infer_instance
lemma qm.comp (hf:f.qm x) (hg:g.qm (f x)):(f ≫ g).qm x:=by
 obtain ⟨U,hx,hU⟩:=hg
 obtain ⟨V,leV,hxV,hV⟩:=hf.shrink (show x∈ f ⁻¹ᵁ U from hx)
 have:LocallyOfFinitePresentation (f.resLE U V leV ≫ U.ι):=by rwa [f.resLE_comp_ι]
 have:=zkb (f.resLE U V leV) U.ι
 refine ⟨V,hxV,?_⟩
 rw [← Category.assoc,← f.resLE_comp_ι leV,Category.assoc]
 infer_instance
lemma qm.zCn (h:(f ≫ g).qm x) {U:Y.Opens} (hx:f x∈ U)
   [LocallyOfFiniteType (U.ι ≫ g)]:f.qm x:=by
 obtain ⟨V,leV,hxV,hV⟩:=h.shrink (show x∈ f ⁻¹ᵁ U from hx)
 rw [← Category.assoc,← f.resLE_comp_ι leV,Category.assoc] at hV
 have:=zkb (f.resLE U V leV) (U.ι ≫ g)
 refine ⟨V,hxV,?_⟩
 rw [← f.resLE_comp_ι leV]
 infer_instance
lemma qm.of_comp (h:(f ≫ g).qm x) (hg:g.qm (f x)):f.qm x :=
 let ⟨_U,hx,_hU⟩:=hg
 h.zCn hx
lemma qm.zaq (h:(f ≫ g).qm x) [IsOpenImmersion f]:g.qm (f x):=by
 obtain ⟨U,hx,hU⟩:=h
 rw [← Category.assoc] at hU
 refine ⟨(U.ι ≫ f).opensRange,⟨⟨x,hx⟩,rfl⟩,?_⟩
 rw [← isoOpensRange_inv_comp,Category.assoc]
 infer_instance
variable {X' Y':Scheme.{u}} {f':X' ⟶ Y'} {i:X' ⟶ X} {j:Y' ⟶ Y} {x':X'}
lemma qx (f:X ⟶ Y) [Smooth f] (x:X):f.zQ x :=
 ⟨f.zW x,mem_smoothLocus.mp ((f.smoothLocus_eq_top).ge (show x∈ (⊤ : X.Opens) from trivial))⟩
lemma zel (f:X ⟶ Y) [AlgebraicGeometry.Etale f] (x:X):f.qd x :=
 ⟨f.zW x,RingHom.formallyEtale_iff.mpr
   ⟨(f.qx x).zZ,FormallyUnramified.stalkMap _ _⟩⟩
lemma qd.qx (h:f.qd x):f.zQ x :=
 ⟨h.zW,h.zZ.formallySmooth⟩
lemma zgW:Smooth f↔ ∀ x,f.zQ x:=by
 refine ⟨fun _ ↦ f.qx,fun h ↦ ?_⟩
 have:=zuM.mpr (fun x ↦ (h x).zW)
 exact smoothLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦ mem_smoothLocus.mpr (h x).zZ)
variable {ι κ:Type*} {z:ι→ X.Os x} {t:κ→ Y.Os (f x)}
lemma jK.qx (h:f.jK x z):f.zQ x :=
 ⟨h.zW,h.zZ.formallySmooth⟩
lemma zD.coord (h:f.zD x z):f.jK x z :=
 ⟨h.zW,h.zZ.zBe⟩
lemma zD.qx (h:f.zD x z):f.zQ x :=
 h.coord.qx
lemma jK.restrict (h:f.jK x z) {e:κ→ ι} (he:Function.Injective e) :
   f.jK x (z ∘ e) :=
 ⟨h.zW,h.zZ.restrict he⟩
lemma zoG [IsEmpty ι]:f.jK x z↔ f.zQ x :=
 ⟨jK.qx,fun h ↦ ⟨h.zW,RingHom.zlL.mpr h.zZ⟩⟩
lemma zoF [IsEmpty ι]:f.zD x z↔ f.qd x :=
 ⟨fun h ↦ ⟨h.zW,RingHom.zlK.mp h.zZ⟩,
  fun h ↦ ⟨h.zW,RingHom.zlK.mpr h.zZ⟩⟩
lemma zQ.comp (hf:f.zQ x) (hg:g.zQ (f x)) :
   (f ≫ g).zQ x :=
 ⟨hf.zW.comp hg.zW,by rw [zcy];exact hg.zZ.comp hf.zZ⟩
lemma zQ.of_comp (h:(f ≫ g).zQ x) (hg:g.qd (f x)) :
   f.zQ x :=
 ⟨h.zW.of_comp hg.zW,
   .of_comp hg.zZ.formallyUnramified (by rw [← zcy];exact h.zZ)⟩
lemma qd.comp (hf:f.qd x) (hg:g.qd (f x)) :
   (f ≫ g).qd x :=
 ⟨hf.zW.comp hg.zW,by rw [zcy];exact hg.zZ.comp hf.zZ⟩
section
variable {R A B:Type*} [CommRing R] [CommRing A] [CommRing B]
 {a:R →+* A} {b:A →+* B} {w:ι→ A}
lemma _root_.RingHom.qk.zhf
   (h:(b.comp a).qk (b ∘ w)) (hb:Function.Bijective b):a.qk w:=by
 let e:=RingEquiv.ofBijective b hb
 simpa only [Function.comp_def,show ∀ x,e.symm.toRingHom (b x)= x from e.symm_apply_apply,
   show e.symm.toRingHom.comp (b.comp a)= a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
   using h.postcomp (g:=e.symm.toRingHom) (.of_bijective e.symm.bijective)
lemma _root_.RingHom.jy.zhf
   (h:(b.comp a).jy (b ∘ w)) (hb:Function.Bijective b):a.jy w:=by
 let e:=RingEquiv.ofBijective b hb
 simpa only [Function.comp_def,show ∀ x,e.symm.toRingHom (b x)= x from e.symm_apply_apply,
   show e.symm.toRingHom.comp (b.comp a)= a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
   using h.postcomp (g:=e.symm.toRingHom) (.of_bijective e.symm.bijective)
end
private lemma zkK (f:X ⟶ Y) [IsOpenImmersion f] (x:X) :
   Function.Bijective (f.zL x) :=
 ConcreteCategory.bijective_of_isIso (f.stalkMap x)
lemma jK.zaq (h:(f ≫ g).jK x (f.zL x ∘ t)) [IsOpenImmersion f] :
   g.jK (f x) t:=by
 have hr:=h.zZ
 rw [zcy] at hr
 exact ⟨h.zW.zaq,hr.zhf (zkK ..)⟩
lemma zQ.zaq (h:(f ≫ g).zQ x) [IsOpenImmersion f] :
   g.zQ (f x) :=
 (zoG (z:=Empty.elim)).mp (jK.zaq (zoG.mpr h))
lemma zD.zaq (h:(f ≫ g).zD x (f.zL x ∘ t)) [IsOpenImmersion f] :
   g.zD (f x) t:=by
 have hr:=h.zZ
 rw [zcy] at hr
 exact ⟨h.zW.zaq,hr.zhf (zkK ..)⟩
lemma qd.zaq (h:(f ≫ g).qd x) [IsOpenImmersion f] :
   g.qd (f x) :=
 (zoF (z:=Empty.elim)).mp (zD.zaq (zoF.mpr h))
lemma zQ.eventually (h:f.zQ x) : ∀ᶠ y in 𝓝 x,f.zQ y:=by
 obtain ⟨U,hx,hU⟩:=h.zW
 let a:U:=⟨x,hx⟩
 have ha:a∈ (U.ι ≫ f).smoothLocus :=
   mem_smoothLocus.mpr (((U.ι.qx a).comp h).zZ)
 have hop:=U.ι.isOpenEmbedding.isOpenMap _ (U.ι ≫ f).smoothLocus.isOpen
 apply mem_of_superset (hop.mem_nhds (show x∈ _ from ⟨a,ha,rfl⟩))
 rintro _ ⟨y,hy,rfl⟩
 exact zQ.zaq ⟨Hom.zW _ _,mem_smoothLocus.mp hy⟩
lemma zQ.nhds (h:f.zQ x) : ∃ U:X.Opens,x∈ U∧ Smooth (U.ι ≫ f):=by
 obtain ⟨U,hU,op,hx⟩:=mem_nhds_iff.mp h.eventually
 exact ⟨⟨U,op⟩,hx,zgW.mpr fun y ↦
   (qx _ y).comp (hU y.property)⟩
section affine
variable {U:Y.Opens} {V:X.Opens}
lemma _root_.AlgebraicGeometry.IsAffineOpen.ztA
   (hV:IsAffineOpen V) (hx:x∈ V):(X.zV V x hx).FormallyEtale:=by
 let:=(X.zV V x hx).toAlgebra
 have:IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x,hx⟩).asIdeal :=
   hV.isLocalization_stalk ⟨x,hx⟩
 exact RingHom.FormallyEtale.localization (R:=Γ(X,V)) (A:=X.Os x)
   (hV.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
lemma zvn (f:X ⟶ Y) (e:V≤ f ⁻¹ᵁ U) (hx:x∈ V) :
   (f.zL x).comp (Y.zV U (f x) (e hx)) =
     (X.zV V x hx).comp (f.appLE U V e).hom :=
 RingHom.ext fun a ↦ (f.zon _ _ _ _).trans
   (X.zbG (CategoryTheory.homOfLE e) x hx (f.app U a)).symm
lemma zsC (f:X ⟶ Y) (x:X) :
   ∃ (U:Y.Opens) (V:X.Opens),IsAffineOpen U∧ IsAffineOpen V ∧
     V≤ f ⁻¹ᵁ U∧ x∈ V:=by
 obtain ⟨U,hU,hx, -⟩:=exists_isAffineOpen_mem_and_subset
   (show f x∈ (⊤ : Y.Opens) from trivial)
 obtain ⟨V,hV,hxV,e⟩:=exists_isAffineOpen_mem_and_subset (show x∈ f ⁻¹ᵁ U from hx)
 exact ⟨U,V,hU,hV,e,hxV⟩
lemma zgT (hU:IsAffineOpen U) (hV:IsAffineOpen V)
   (e:V≤ f ⁻¹ᵁ U) (hx:x∈ V) :
   letI:=(f.appLE U V e).hom.toAlgebra
   (f.zL x).FormallyUnramified ↔
     hV.primeIdealOf ⟨x,hx⟩∈ Algebra.unramifiedLocus Γ(Y,U) Γ(X,V):=by
 let:=(f.appLE U V e).hom.toAlgebra
 let:=(X.zV V x hx).toAlgebra
 let:=((X.zV V x hx).comp (f.appLE U V e).hom).toAlgebra
 let p:=(hV.primeIdealOf ⟨x,hx⟩).asIdeal
 have:IsLocalization.AtPrime (X.Os x) p:=hV.isLocalization_stalk ⟨x,hx⟩
 have:IsScalarTower Γ(Y,U) Γ(X,V) (X.Os x) := .of_algebraMap_eq' rfl
 refine Iff.trans (b:=((f.zL x).comp (Y.zV U (f x) (e hx))).FormallyUnramified)
   ⟨(hU.ztA _).formallyUnramified.comp,.of_comp⟩ ?_
 rw [zvn f e hx]
 exact Algebra.FormallyUnramified.iff_of_equiv ((IsLocalization.algEquiv
   p.primeCompl (X.Os x) (Localization.AtPrime p)).restrictScalars Γ(Y,U))
lemma zrv :
   FormallyUnramified f↔ ∀ x,(f.zL x).FormallyUnramified:=by
 refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _,fun h ↦
   ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
 let:=(f.appLE U V e).hom.toAlgebra
 refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
 have hs:Function.Surjective hV.primeIdealOf:=fun q ↦
   ⟨hV.isoSpec.inv q,congrArg (fun (g:Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
 obtain ⟨⟨x,hx⟩,rfl⟩:=hs q
 exact (zgT hU hV e hx).mp (h x)
lemma zru [LocallyOfFiniteType f]
   (h:(f.zL x).FormallyUnramified) :
   ∀ᶠ y in 𝓝 x,(f.zL y).FormallyUnramified:=by
 obtain ⟨U,V,hU,hV,e,hx⟩:=f.zsC x
 let:=(f.appLE U V e).hom.toAlgebra
 have:Algebra.FiniteType Γ(Y,U) Γ(X,V):=f.finiteType_appLE hU hV e
 have op:IsOpen (hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y,U) Γ(X,V)) :=
   Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
 apply mem_of_superset ((V.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds
   ⟨⟨x,hx⟩,(zgT hU hV e hx).mp h,rfl⟩)
 rintro _ ⟨⟨y,hy⟩,h',rfl⟩
 exact (zgT hU hV e hy).mpr h'
end affine
lemma zAW :
   f.qd x↔ f.zQ x∧ (f.zL x).FormallyUnramified :=
 ⟨fun h ↦ ⟨h.qx,h.zZ.formallyUnramified⟩,
   fun ⟨s,u⟩ ↦ ⟨s.zW,RingHom.formallyEtale_iff.mpr ⟨s.zZ,u⟩⟩⟩
lemma zsn:AlgebraicGeometry.Etale f↔ ∀ x,f.qd x:=by
 refine ⟨fun _ ↦ f.zel,fun h ↦ ?_⟩
 have:=zgW.mpr (fun x ↦ (h x).qx)
 have:=zrv.mpr (fun x ↦ (h x).zZ.formallyUnramified)
 exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _
lemma qd.eventually (h:f.qd x) : ∀ᶠ y in 𝓝 x,f.qd y:=by
 obtain ⟨U,hx,hU⟩:=h.qx.nhds
 letI:CommRing ((U:Scheme).Os ⟨x,hx⟩):=Scheme.instCommRingOs _ _
 have atU:=((U.ι.zel ⟨x,hx⟩).comp h).zZ.formallyUnramified
 obtain ⟨V,hV,op,hxV⟩:=mem_nhds_iff.mp (zru atU)
 apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x,hx⟩,hxV,rfl⟩)
 rintro _ ⟨y,hy,rfl⟩
 exact qd.zaq (zAW.mpr ⟨Hom.qx _ y,hV hy⟩)
lemma qd.nhds (h:f.qd x) :
   ∃ U:X.Opens,x∈ U∧ AlgebraicGeometry.Etale (U.ι ≫ f):=by
 obtain ⟨U,hU,op,hx⟩:=mem_nhds_iff.mp h.eventually
 exact ⟨⟨U,op⟩,hx,zsn.mpr fun y ↦
   (zel _ y).comp (hU y.property)⟩
end Scheme.Hom
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
namespace Ztv
open IsLocalRing
class zhR (R:Type*) [CommRing R]:Prop extends HenselianLocalRing R where
 zjs:IsSepClosed (ResidueField R)
instance:type_of% @zhR.zjs := @zhR.zjs
lemma ztI {K L:Type*} [Field K] [Field L] [IsSepClosed L]
   (e:K ≃+* L):IsSepClosed K:=by
 refine IsSepClosed.of_exists_root K fun p _ hp hs => ?_
 obtain ⟨x,hx⟩:=IsSepClosed.exists_eval₂_eq_zero e.toRingHom p hp.degree_pos.ne' hs
 obtain ⟨y,rfl⟩:=(show Function.Surjective e.toRingHom from e.surjective) x
 rw [Polynomial.eval₂_at_apply,map_eq_zero] at hx
 exact ⟨y,hx⟩
instance (priority:=100) (K:Type*) [Field K] [IsSepClosed K]:zhR K where
 zjs:=ztI
   (RingEquiv.ofBijective (residue K) ⟨(residue K).injective,residue_surjective⟩).symm
namespace Hensel
open Polynomial
variable {R:Type*} [CommRing R] [HenselianLocalRing R]
variable {A S:Type*} [CommRing A] [CommRing S] [Algebra A S]
section
variable [Algebra A R]
private lemma zve (P:StandardEtalePair A)
   (f:P.Ring →ₐ[A] ResidueField R) :
   ∃ g:P.Ring →ₐ[A] R,(IsScalarTower.toAlgHom A R (ResidueField R)).comp g= f:=by
 have h:=P.hasMap_X.map f
 obtain ⟨a,ha,ha'⟩:=((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp (show HenselianLocalRing R from ‹_›)
   (P.f.map (algebraMap A R)) (P.monic_f.map _) (f P.X)
   (by rw [aeval_map_algebraMap];exact h.1)
   (by rw [derivative_map,aeval_map_algebraMap];exact h.isUnit_derivative_f.ne_zero)
 have ha'':algebraMap R (ResidueField R) a= f P.X:=ha'
 have hmap:P.HasMap a:=by
   rw [Polynomial.IsRoot,eval_map_algebraMap] at ha
   refine ⟨ha,IsUnit.of_map (residue R) _ ?_⟩
   rw [← ResidueField.algebraMap_eq,← aeval_algebraMap_apply,ha'']
   exact h.2
 refine ⟨P.lift a hmap,P.hom_ext ?_⟩
 rw [AlgHom.comp_apply,StandardEtalePair.lift_X]
 exact ha''
private lemma zzC [Algebra.IsStandardEtale A S]
   (f:S →ₐ[A] ResidueField R) : ∃ g:S →ₐ[A] R,∀ s,residue R (g s)= f s:=by
 obtain ⟨P⟩:Nonempty (StandardEtalePresentation A S):=inferInstance
 obtain ⟨g,hg⟩:=zve P.P (f.comp P.equivRing.symm.toAlgHom)
 refine ⟨g.comp P.equivRing.toAlgHom,fun s => ?_⟩
 simpa using DFunLike.congr_fun hg (P.equivRing s)
private lemma zBP {B:Type*} [CommRing B] [Algebra A B] [Algebra B S]
   [IsScalarTower A B S] [Algebra.IsStandardEtale B S]
   (f:S →ₐ[A] ResidueField R) (g:B →ₐ[A] R)
   (hw : ∀ b,residue R (g b)= f (algebraMap B S b)) :
   ∃ g:S →ₐ[A] R,∀ s,residue R (g s)= f s:=by
 let:=g.toAlgebra
 have:IsScalarTower A B R := .of_algebraMap_eq fun a => (g.commutes a).symm
 let F:S →ₐ[B] ResidueField R :=
   { f with
     commutes':=by
       intro b
       rw [IsScalarTower.algebraMap_apply B R (ResidueField R)]
       exact (hw b).symm}
 obtain ⟨g',hg'⟩:=zzC F
 exact ⟨g'.restrictScalars A,hg'⟩
private lemma zzr {ι:Type*} (f:MvPolynomial ι A →ₐ[A] ResidueField R) :
   ∃ g:MvPolynomial ι A →ₐ[A] R,∀ p,residue R (g p)= f p:=by
 choose r hr using fun i => residue_surjective (f (MvPolynomial.X i))
 have h:(IsScalarTower.toAlgHom A R (ResidueField R)).comp (MvPolynomial.aeval r)= f:=by
   ext i
   rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
   exact hr i
 exact ⟨MvPolynomial.aeval r,DFunLike.congr_fun h⟩
lemma zBx [Algebra.Smooth A S] (f:S →ₐ[A] ResidueField R) :
   ∃ g:S →ₐ[A] R,∀ s,residue R (g s)= f s:=by
 have:=RingHom.ker_isPrime f.toRingHom
 obtain ⟨x,hx,n,_,_,_⟩ :=
   Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R:=A) (p:=RingHom.ker f.toRingHom)
 have hx:IsUnit (f x):=isUnit_iff_ne_zero.mpr hx
 let f':Localization.Away x →ₐ[A] ResidueField R:=IsLocalization.Away.liftAlgHom x hx
 obtain ⟨g,hg⟩:=zzr
   (f'.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) _))
 obtain ⟨g',hg'⟩:=zBP f' g hg
 refine ⟨g'.comp (IsScalarTower.toAlgHom ..),fun s => ?_⟩
 rw [AlgHom.comp_apply,hg']
 simp [f']
end
variable {ι σ:Type*}
end Hensel
end Ztv
end
end
end
section
section
noncomputable section
open CategoryTheory Filter Topology
universe u
namespace AlgebraicGeometry.Scheme.Hom
variable {X Y:Scheme.{u}} {f:X ⟶ Y}
lemma zQ.zuH {x:X} (h:f.zQ x) :
   ∃ (R S:Type u) (_:CommRing R) (_:CommRing S)
     (i:Sp R ⟶ Y) (_:IsOpenImmersion i)
     (j:Sp S ⟶ X) (_:IsOpenImmersion j)
     (g:R →+* S),
     x∈ Set.range j∧ CategoryStruct.comp (Sp.map g) i= CategoryStruct.comp j f∧ g.Smooth:=by
 obtain ⟨U,hU,hxU,_⟩:=exists_isAffineOpen_mem_and_subset
   (show f x∈ (⊤ : Y.Opens) from trivial)
 obtain ⟨W,hW,oW,hxW⟩:=mem_nhds_iff.mp h.eventually
 obtain ⟨V,hV,hxV,hVW⟩:=exists_isAffineOpen_mem_and_subset
   (show x∈ f ⁻¹ᵁ U ⊓ (⟨W,oW⟩:X.Opens) from ⟨hxU,hxW⟩)
 have e:=hU.SpecMap_appLE_fromSpec f hV (hVW.trans inf_le_left)
 refine ⟨Γ(Y,U),Γ(X,V),inferInstance,inferInstance,hU.fromSpec,inferInstance,
   hV.fromSpec,inferInstance,(f.appLE U V (hVW.trans inf_le_left)).hom,
   hV.range_fromSpec.ge hxV,e,(HasRingHomProperty.Spec_iff (P := @Smooth)).mp ?_⟩
 rw [zgW]
 intro z
 refine .of_comp ?_ (zel hU.fromSpec _)
 rw [e]
 exact (qx hV.fromSpec z).comp (hW (hVW (hV.range_fromSpec.le ⟨z,rfl⟩)).2)
end AlgebraicGeometry.Scheme.Hom
open IsLocalRing in
lemma RingHom.Smooth.ztf {R S A k:Type*}
   [CommRing R] [CommRing S] [CommRing A] [HenselianLocalRing A] [Field k]
   {f:R →+* S} (h:f.Smooth)
   {p:A →+* k} [IsLocalHom p] (hp:Function.Surjective p)
   {x:S →+* k} {y:R →+* A} (he:x.comp f= p.comp y) :
   ∃ z:S →+* A,p.comp z= x∧ z.comp f= y:=by
 let:=f.toAlgebra
 let:=y.toAlgebra
 have:Algebra.Smooth R S:=h
 have hpres (a:A):ResidueField.lift p (residue A a)= p a:=rfl
 let e:=RingEquiv.ofBijective (ResidueField.lift p)
   ⟨(ResidueField.lift p).injective,fun z => by
     obtain ⟨a,rfl⟩:=hp z;exact ⟨_,hpres a⟩⟩
 have hc (r:R):e (algebraMap R (ResidueField A) r)= x (f r) :=
   DFunLike.congr_fun he.symm r
 obtain ⟨g,hg⟩:=Ztv.Hensel.zBx (A:=R)
   (.mk (e.symm.toRingHom.comp x) (fun r => e.symm_apply_eq.mpr (hc r).symm))
 exact ⟨g.toRingHom,RingHom.ext fun s =>
   (e.eq_symm_apply.mp (hg s)),g.comp_algebraMap⟩
namespace AlgebraicGeometry.Scheme.Hom
end AlgebraicGeometry.Scheme.Hom
end
end
end
section
section
noncomputable section
open Filter Topology
namespace Ztv.Analytic
class zz (A:Type*) [CommRing A] [Algebra ℂ A] where
 value:A →ₐ[ℂ] ℂ
 op {ι:Type} [Fintype ι] (f:(ι→ ℂ)→ ℂ) (v:ι→ A):A
 zfH {ι:Type} [Fintype ι] {f} {v:ι→ A} (hf : ¬AnalyticAt ℂ f (value ∘ v)) :
   op f v= 0
 zbS {ι:Type} [Fintype ι] {f} {v:ι→ A} (hf:AnalyticAt ℂ f (value ∘ v)) :
   value (op f v)= f (value ∘ v)
 zbQ {ι:Type} [Fintype ι] {f g} {v:ι→ A}
     (h:f =ᶠ[𝓝 (value ∘ v)] g):op f v= op g v
 zaj {ι:Type} [Fintype ι] (c:ℂ) (v:ι→ A) :
   op (fun _ => c) v= algebraMap ℂ A c
 zbR {ι:Type} [Fintype ι] (i:ι) (v:ι→ A) :
   op (fun z => z i) v= v i
 op_add {ι:Type} [Fintype ι] {f g:(ι→ ℂ)→ ℂ} {v:ι→ A}
     (hf:AnalyticAt ℂ f (value ∘ v)) (hg:AnalyticAt ℂ g (value ∘ v)) :
   op (fun z => f z+ g z) v= op f v+ op g v
 op_mul {ι:Type} [Fintype ι] {f g:(ι→ ℂ)→ ℂ} {v:ι→ A}
     (hf:AnalyticAt ℂ f (value ∘ v)) (hg:AnalyticAt ℂ g (value ∘ v)) :
   op (fun z => f z* g z) v= op f v* op g v
 op_comp {ι κ:Type} [Fintype ι] [Fintype κ]
     {f:(κ→ ℂ)→ ℂ} {g:(ι→ ℂ)→ (κ→ ℂ)} {v:ι→ A}
     (hf:AnalyticAt ℂ f (g (value ∘ v))) (hg:AnalyticAt ℂ g (value ∘ v)) :
   op (fun z => f (g z)) v= op f (fun j => op (fun z => g z j) v)
namespace zz
variable {A B C:Type*} [CommRing A] [CommRing B] [CommRing C]
 [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [zz A] [zz B] [zz C]
 {ι κ:Type} [Fintype ι] [Fintype κ]
@[simp] lemma zGb:type_of% @zaj := @zaj
@[simp] lemma zGc:type_of% @zbR := @zbR
lemma zax {z:ι→ ℂ} (i:ι) :
   AnalyticAt ℂ (fun v => v i) z :=
 (analyticAt_pi_iff (Fm:=fun (_:ι) => ℂ) (f:=fun j (v:ι→ ℂ) => v j)).mp analyticAt_id i
lemma isUnit_iff {x:A}:IsUnit x↔ value x≠ 0:=by
 refine ⟨fun hx => (hx.map value).ne_zero,fun h => isUnit_iff_exists_inv.mpr ?_⟩
 let v:Unit→ A:=fun _ => x
 refine ⟨op (fun z => (z ())⁻¹) v,?_⟩
 have ha:=zax (z:=value ∘ v) ()
 have hb:AnalyticAt ℂ (fun z => (z ())⁻¹) (value ∘ v):=ha.inv h
 have he:(fun z => z ()* (z ())⁻¹) =ᶠ[𝓝 (value ∘ v)] fun _ => (1:ℂ) :=
   (ha.continuousAt.eventually_ne h).mono fun _ hz => mul_inv_cancel₀ hz
 simpa [op_mul ha hb] using zbQ he
lemma isLocalRing (A:Type*) [CommRing A] [Algebra ℂ A] [zz A] :
   IsLocalRing A:=by
 let:=(value (A:=A)).toRingHom.domain_nontrivial
 apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
 intro x
 rw [isUnit_iff,isUnit_iff]
 by_cases h:value x= 0
 · right;rw [map_sub,h,sub_zero,map_one];exact one_ne_zero
 · exact Or.inl h
instance:IsLocalHom (value (A:=A)) where
 map_nonunit _ hu:=isUnit_iff.mpr hu.ne_zero
structure Hom (A B:Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
   [zz A] [zz B] extends A →ₐ[ℂ] B where
 zgI (x:A):value (toAlgHom x)= value x
 op' {ι:Type} [Fintype ι] (f:(ι→ ℂ)→ ℂ) (v:ι→ A) :
   toAlgHom (op f v)= op f (fun i => toAlgHom (v i))
namespace Hom
lemma toAlgHom_injective:Function.Injective (toAlgHom (A:=A) (B:=B)):=by
 rintro ⟨f,_⟩ ⟨g,_⟩ rfl
 rfl
instance:FunLike (Hom A B) A B where
 coe φ:=φ.toAlgHom
 coe_injective:=DFunLike.coe_injective.comp toAlgHom_injective
instance:AlgHomClass (Hom A B) ℂ A B where
 map_add φ:=map_add φ.toAlgHom
 map_mul φ:=map_mul φ.toAlgHom
 map_one φ:=map_one φ.toAlgHom
 map_zero φ:=map_zero φ.toAlgHom
 commutes φ:=φ.toAlgHom.commutes
@[simp]
lemma coe_toAlgHom (φ:Hom A B):(φ.toAlgHom:A→ B)= φ:=rfl
@[simp]
lemma zIi (φ:Hom A B) (x:A):value (φ x)= value x:=φ.zgI x
@[simp]
lemma zJv (φ:Hom A B) (f:(ι→ ℂ)→ ℂ) (v:ι→ A) :
   φ (op f v)= op f (fun i => φ (v i)):=φ.op' f v
instance (φ:Hom A B):IsLocalHom φ where
 map_nonunit x h:=isUnit_iff.mpr (by simpa using isUnit_iff.mp h)
def id (A:Type*) [CommRing A] [Algebra ℂ A] [zz A]:Hom A A where
 toAlgHom := .id _ _
 zgI _:=rfl
 op' _ _:=rfl
@[simp]
lemma id_apply (x:A):id A x= x:=rfl
def comp (φ:Hom B C) (ψ:Hom A B):Hom A C where
 toAlgHom:=φ.toAlgHom.comp ψ.toAlgHom
 zgI _:=by simp
 op' _ _:=by simp
@[simp]
lemma comp_apply (φ:Hom B C) (ψ:Hom A B) (x:A) :
   φ.comp ψ x= φ (ψ x):=rfl
def ofAlgHom (φ:A →ₐ[ℂ] B) (hv : ∀ x,value (φ x)= value x)
   (ho : ∀ {ι:Type} [Fintype ι] (f:(ι→ ℂ)→ ℂ) (v:ι→ A),
     AnalyticAt ℂ f (value ∘ v)→ φ (op f v)= op f (φ ∘ v)):Hom A B where
 toAlgHom:=φ
 zgI:=hv
 op' f v:=by
   by_cases h:AnalyticAt ℂ f (value ∘ v)
   · exact ho f v h
   · rw [zfH h,map_zero,zfH]
     simpa only [Function.comp_def,hv] using h
end Hom
open scoped Classical in
instance:zz ℂ where
 value:=AlgHom.id ℂ ℂ
 op f v:=if AnalyticAt ℂ f v then f v else 0
 zfH h:=if_neg h
 zbS h:=if_pos h
 zbQ:=by
   intro ι _ f g v h
   by_cases hf:AnalyticAt ℂ f v
   · rw [if_pos hf,if_pos (hf.congr h)]
     exact h.eq_of_nhds
   · rw [if_neg hf,if_neg]
     exact fun hg => hf (hg.congr h.symm)
 zaj c v:=if_pos analyticAt_const
 zbR i v:=if_pos (zax i)
 op_add hf hg:=by
   simp at hf hg
   rw [if_pos hf,if_pos hg,if_pos]
   exact hf.add hg
 op_mul hf hg:=by
   simp at hf hg
   rw [if_pos hf,if_pos hg,if_pos]
   exact hf.mul hg
 op_comp:=by
   intro ι κ _ _ f g v hf hg
   simp at hf hg
   have hh (j:κ):AnalyticAt ℂ (fun z => g z j) v:=(zax j).fun_comp hg
   simp only [if_pos (hh _)]
   rw [if_pos,if_pos hf]
   exact hf.fun_comp hg
@[simp]
lemma zHy (z:ℂ):value z= z:=rfl
lemma zja {f:(ι→ ℂ)→ ℂ} {v:ι→ ℂ} (hf:AnalyticAt ℂ f v) :
   op f v= f v :=
 zbS (v:=v) hf
def residue (A:Type*) [CommRing A] [Algebra ℂ A] [zz A]:Hom A ℂ :=
 Hom.ofAlgHom value (fun _ => rfl)
   (fun _ _ hf => (zbS hf).trans (zja hf).symm)
@[simp]
lemma zHt (a:A):residue A a= value a:=rfl
end zz
end Ztv.Analytic
end
end
end
section
noncomputable section
open Filter Topology
open scoped Polynomial ContDiff
namespace Ztv.Analytic.zz
variable {A:Type*} [CommRing A] [Algebra ℂ A] [zz A]
 {ι:Type} [Fintype ι]
lemma op_sum {J:Type*} {s:Finset J} {f:J→ (ι→ ℂ)→ ℂ} {v:ι→ A}
   (hf : ∀ j∈ s,AnalyticAt ℂ (f j) (value ∘ v)) :
   op (fun z => ∑ j∈ s,f j z) v = ∑ j∈ s,op (f j) v:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert j s h ih =>
   have hs:=fun a ha => hf a (Finset.mem_insert_of_mem ha)
   simp only [Finset.sum_insert h]
   rw [op_add (hf j (Finset.mem_insert_self ..)) (Finset.analyticAt_fun_sum s hs),ih hs]
lemma op_pow {f:(ι→ ℂ)→ ℂ} {v:ι→ A} (hf:AnalyticAt ℂ f (value ∘ v)) (n:ℕ) :
   op (fun z => f z ^ n) v= op f v ^ n:=by
 induction n with
 | zero => simp
 | succ n ih =>
   simp only [pow_succ]
   rw [op_mul (f:=fun z => f z ^ n) (hf.pow _) hf,ih]
private lemma zzg {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
   {f:E × ℂ→ ℂ} {p:E} {a b:ℂ} (h:AnalyticAt ℂ f (p,a)) (hz:f (p,a)= 0)
   (hd:HasDerivAt (fun t => f (p,t)) b a) (hb:b≠ 0) :
   ∃ g,AnalyticAt ℂ g p∧ g p= a∧ ∀ᶠ x in 𝓝 p,f (x,g x)= 0:=by
 have hi:(fderiv ℂ f (p,a) ∘L .inr ℂ E ℂ).IsInvertible:=by
   rw [((h.differentiableAt.hasFDerivAt.comp a
     (hasFDerivAt_prodMk_right p a)).unique hd.hasFDerivAt)]
   exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 b hb),rfl⟩
 have hc:=h.contDiffAt (n:=ω)
 have pn:(ω:ℕ∞ω)≠ 0:=by simp
 exact ⟨_,(hc.contDiffAt_implicitFunction pn hi).analyticAt,
   hc.implicitFunction_apply_self pn hi,(hc.eventually_apply_implicitFunction pn hi).mono
     fun _ he => he.trans hz⟩
lemma lift_root (P:A[X]) (a:ℂ)
   (ha:(P.map value.toRingHom).eval a= 0)
   (hd:(P.map value.toRingHom).derivative.eval a≠ 0) :
   ∃ x,P.eval x= 0∧ value x= a:=by
 let J:=Fin (P.natDegree+ 1)
 let v:J→ A:=fun i => P.coeff i
 let p:=value ∘ v
 let f:(J→ ℂ) × ℂ→ ℂ:=fun z => ∑ i:J,z.1 i* z.2 ^ (i:ℕ)
 have hf:AnalyticAt ℂ f (p,a) :=
   Finset.analyticAt_fun_sum _ fun i _ =>
     ((zax i).comp analyticAt_fst).mul (analyticAt_snd.pow _)
 have hpa (t):f (p,t)= (P.map value.toRingHom).eval t:=by
   rw [← Polynomial.eval₂_eq_eval_map,Polynomial.eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range]
   rfl
 obtain ⟨g,hg,hga,he⟩:=zzg hf ((hpa a).trans ha)
   (by simp only [hpa];exact Polynomial.hasDerivAt ..) hd
 refine ⟨op g v,?_,(zbS hg).trans hga⟩
 rw [Polynomial.eval_eq_sum_range,← Fin.sum_univ_eq_sum_range]
 have hz:=zbQ (v:=v) (f:=fun z => f (z,g z)) (g:=fun _ => 0) he
 dsimp only [f] at hz
 rw [zaj,map_zero,
   op_sum (f:=fun i z => z i* g z ^ (i:ℕ)) (fun i _ => (zax i).mul (hg.pow _))] at hz
 refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
 rw [op_mul (g:=fun z => g z ^ (i:ℕ)) (zax i) (hg.pow _),zbR,op_pow hg]
lemma mem_maximalIdeal_iff [IsLocalRing A] (x:A) :
   x∈ IsLocalRing.maximalIdeal A↔ value x= 0:=by
 rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_iff,not_ne_iff]
lemma zuN (A:Type*) [CommRing A] [Algebra ℂ A] [zz A] :
   HenselianLocalRing A:=by
 have:=isLocalRing A
 constructor
 intro P _ a ha hd
 obtain ⟨x,hx,e⟩:=lift_root P (value.toRingHom a)
   (by rw [Polynomial.eval_map_apply];exact (mem_maximalIdeal_iff _).mp ha)
   (by rw [Polynomial.derivative_map,Polynomial.eval_map_apply];exact isUnit_iff.mp hd)
 exact ⟨x,hx,(mem_maximalIdeal_iff _).mpr (by rw [map_sub,sub_eq_zero];exact e)⟩
end Ztv.Analytic.zz
end
end
section
section
noncomputable section
open Topology Filter
namespace Ztv.Analytic.zz
variable {T:Type*} [TopologicalSpace T]
structure Family (A:T→ Type*) [∀ t,CommRing (A t)] [∀ t,Algebra ℂ (A t)]
   [∀ t,zz (A t)] (x:T) where
 allowed:Subalgebra ℂ (∀ t,A t)
 cont (u) (h:u∈ allowed):ContinuousAt (fun t => value (u t)) x
 zew {ι:Type} [Fintype ι] (f:(ι→ ℂ)→ ℂ) (u:ι → ∀ t,A t)
     (h : ∀ i,u i∈ allowed)
     (hf:AnalyticAt ℂ f (fun i => value (u i x))) :
   (fun t => op f (fun i => u i t))∈ allowed
namespace Family
variable {A:T→ Type*} [∀ t,CommRing (A t)] [∀ t,Algebra ℂ (A t)]
   [∀ t,zz (A t)] {x:T} (F:Family A x)
def zjo:Ideal F.allowed where
 carrier:={u | ∀ᶠ t in 𝓝 x,u.1 t= 0}
 zero_mem':=Eventually.of_forall fun _ => rfl
 add_mem':=by
   intro u v hu hv
   exact (Eventually.and hu hv).mono fun _ h => add_eq_zero_iff_eq_neg.mpr
     (by rw [h.1,h.2,neg_zero])
 smul_mem' c u hu:=Eventually.mono hu fun _ h => mul_eq_zero_of_right _ h
def Stalk:=F.allowed ⧸ F.zjo
instance:CommRing F.Stalk:=inferInstanceAs (CommRing (_ ⧸ F.zjo))
instance:Algebra ℂ F.Stalk:=inferInstanceAs (Algebra ℂ (_ ⧸ F.zjo))
def germ:F.allowed →ₐ[ℂ] F.Stalk:=Ideal.Quotient.mkₐ _ _
lemma zhU:Function.Surjective F.germ :=
 Ideal.Quotient.mkₐ_surjective _ _
def repr (a:F.Stalk):F.allowed:=(F.zhU a).choose
@[simp]
lemma zge (a:F.Stalk):F.germ (F.repr a)= a :=
 (F.zhU a).choose_spec
lemma zbC {u v:F.allowed} :
   F.germ u= F.germ v↔ ∀ᶠ t in 𝓝 x,u.1 t= v.1 t:=by
 refine Ideal.Quotient.eq.trans ?_
 change (∀ᶠ t in 𝓝 x,u.1 t - v.1 t= 0)↔ _
 simp only [sub_eq_zero]
def lift {B:Type*} [CommRing B] [Algebra ℂ B]
   (φ:F.allowed →ₐ[ℂ] B)
   (h : ∀ u:F.allowed,(∀ᶠ t in 𝓝 x,u.1 t= 0)→ φ u= 0) :
   F.Stalk →ₐ[ℂ] B :=
 Ideal.Quotient.liftₐ _ φ h
@[simp]
lemma zIL {B:Type*} [CommRing B] [Algebra ℂ B]
   (φ:F.allowed →ₐ[ℂ] B) (h) (u:F.allowed):F.lift φ h (F.germ u)= φ u :=
 rfl
def zgs:F.Stalk →ₐ[ℂ] A x :=
 F.lift ((Pi.evalAlgHom _ _ x).comp F.allowed.val) (fun _ h => h.self_of_nhds)
@[simp]
lemma zHf (u:F.allowed):F.zgs (F.germ u)= u.1 x:=rfl
def res:F.Stalk →ₐ[ℂ] ℂ:=value.comp F.zgs
@[simp]
lemma zJh (u:F.allowed):F.res (F.germ u)= value (u.1 x):=rfl
section Represents
def qi (t:T) (a:F.Stalk):A t:=(F.repr a).1 t
lemma zbs {a b:F.Stalk} (h : ∀ᶠ t in 𝓝 x,F.qi t a= F.qi t b) :
   a= b:=by simpa using F.zbC.mpr h
lemma zjd (u:F.allowed) : ∀ᶠ t in 𝓝 x,F.qi t (F.germ u)= u.1 t :=
 F.zbC.mp (F.zge _)
lemma zAL (a:F.Stalk):F.qi x a= F.zgs a :=
 congrArg F.zgs (F.zge a)
lemma zeV (a:F.Stalk):value (F.qi x a)= F.res a :=
 congrArg value (F.zAL a)
lemma zDu (a b:F.Stalk) :
   ∀ᶠ t in 𝓝 x,F.qi t (a+ b)= F.qi t a+ F.qi t b :=
 (F.zbC (v:=F.repr a+ F.repr b)).mp (by simp)
lemma zDv (a b:F.Stalk) :
   ∀ᶠ t in 𝓝 x,F.qi t (a* b)= F.qi t a* F.qi t b :=
 (F.zbC (v:=F.repr a* F.repr b)).mp (by simp)
lemma zwY (c:ℂ) :
   ∀ᶠ t in 𝓝 x,F.qi t (algebraMap ℂ _ c)= algebraMap ℂ _ c :=
 (F.zbC (v:=algebraMap ℂ _ c)).mp (by simp)
variable {ι κ:Type} [Fintype ι] [Fintype κ]
omit [Fintype ι] in
lemma zeO (v:ι→ F.Stalk) :
   Tendsto (fun t => value ∘ (F.qi t ∘ v)) (𝓝 x) (𝓝 (F.res ∘ v)):=by
 rw [tendsto_pi_nhds]
 intro i
 dsimp only [Function.comp_apply]
 rw [← F.zeV]
 exact F.cont _ (F.repr (v i)).2
lemma eventually_analyticAt {f:(ι→ ℂ)→ ℂ} {v:ι→ F.Stalk}
   (hf:AnalyticAt ℂ f (F.res ∘ v)) :
   ∀ᶠ t in 𝓝 x,AnalyticAt ℂ f (value ∘ (F.qi t ∘ v)) :=
 (F.zeO v).eventually hf.eventually_analyticAt
open scoped Classical in
def jV (f:(ι→ ℂ)→ ℂ) (v:ι→ F.Stalk):F.Stalk :=
 if hf:AnalyticAt ℂ f (F.res ∘ v) then
   F.germ ⟨(fun t => op f (F.qi t ∘ v)),F.zew f
     (fun i t => F.qi t (v i)) (fun i => (F.repr (v i)).2)
     (by simp only [zeV];exact hf)⟩
 else 0
lemma qL {f:(ι→ ℂ)→ ℂ} {v:ι→ F.Stalk}
   (hf:AnalyticAt ℂ f (F.res ∘ v)) :
   ∀ᶠ t in 𝓝 x,F.qi t (F.jV f v)= op f (F.qi t ∘ v):=by
 rw [jV,dif_pos hf]
 exact F.zjd _
lemma zpu {f:(ι→ ℂ)→ ℂ} {v:ι→ F.Stalk}
   (hf:AnalyticAt ℂ f (F.res ∘ v)) :
   F.res (F.jV f v)= f (F.res ∘ v):=by
 rw [← F.zeV,(F.qL hf).self_of_nhds,
   zbS (F.eventually_analyticAt hf).self_of_nhds]
 exact congrArg f (funext fun i => F.zeV (v i))
end Represents
instance:zz F.Stalk where
 value:=F.res
 op:=F.jV
 zfH h:=dif_neg h
 zbS:=F.zpu
 zbQ:=by
   intro ι _ f g v h
   by_cases hf:AnalyticAt ℂ f (F.res ∘ v)
   · apply F.zbs
     filter_upwards [F.qL hf,F.qL (hf.congr h),
       (F.zeO v).eventually (eventually_eventually_nhds.mpr h)] with _ e e' H
     rw [e,e']
     exact zbQ H
   · have hg : ¬AnalyticAt ℂ g (F.res ∘ v):=fun hg => hf (hg.congr h.symm)
     simp only [jV,dif_neg hf,dif_neg hg]
 zaj c v:=by
   apply F.zbs
   filter_upwards [F.zwY c,
     F.qL (f:=fun _ => c) (v:=v) analyticAt_const] with _ h e
   rw [e,h,zaj]
 zbR i v:=by
   apply F.zbs
   filter_upwards [F.qL (v:=v) (zax i)] with _ e
   rw [e,zbR];rfl
 op_add:=by
   intro ι _ f g v hf hg
   apply F.zbs
   have ha:AnalyticAt ℂ (fun z => f z+ g z) (F.res ∘ v):=hf.add hg
   filter_upwards [F.qL ha,F.zDu (F.jV f v) (F.jV g v),
     F.qL hf,F.qL hg,F.eventually_analyticAt hf,
     F.eventually_analyticAt hg] with _ a b c d f' g'
   rw [a,b,c,d,op_add f' g']
 op_mul:=by
   intro ι _ f g v hf hg
   apply F.zbs
   have ha:AnalyticAt ℂ (fun z => f z* g z) (F.res ∘ v):=hf.mul hg
   filter_upwards [F.qL ha,F.zDv (F.jV f v) (F.jV g v),
     F.qL hf,F.qL hg,F.eventually_analyticAt hf,
     F.eventually_analyticAt hg] with _ a b c d f' g'
   rw [a,b,c,d,op_mul f' g']
 op_comp:=by
   intro ι κ _ _ f g v hf hg
   apply F.zbs
   let b:κ→ F.Stalk:=fun j => F.jV (fun z => g z j) v
   change ∀ᶠ t in 𝓝 x,_ = F.qi t (F.jV f b)
   have hj (j:κ):AnalyticAt ℂ (fun z => g z j) (F.res ∘ v) :=
     (zax j).fun_comp hg
   have hb:AnalyticAt ℂ f (F.res ∘ b):=by
     rw [show F.res ∘ b= g (F.res ∘ v) from funext fun j => F.zpu (hj j)]
     exact hf
   filter_upwards [F.qL (hf.fun_comp hg),F.qL hb,
     eventually_all.mpr (fun j => F.qL (hj j)),
     (F.zeO v).eventually hg.eventually_analyticAt,
     (hg.continuousAt.tendsto.comp (F.zeO v)).eventually
       hf.eventually_analyticAt] with t e e' h hg' hf'
   rw [e,e',show F.qi t ∘ b =
     (fun j => op (fun z => g z j) (F.qi t ∘ v)) from funext h]
   exact op_comp hf' hg'
@[simp]
lemma zID (u:F.allowed):value (F.germ u)= value (u.1 x):=rfl
variable {ι:Type} [Fintype ι]
lemma zEi {f:(ι→ ℂ)→ ℂ} {v:ι→ F.Stalk}
   (hf:AnalyticAt ℂ f (value ∘ v)) :
   ∀ᶠ t in 𝓝 x,F.qi t (op f v)= op f (F.qi t ∘ v) :=
 F.qL hf
lemma zqM (f:(ι→ ℂ)→ ℂ) (u:ι→ F.allowed)
   (hf:AnalyticAt ℂ f (fun i => value ((u i).1 x))) :
   op f (fun i => F.germ (u i)) =
     F.germ ⟨fun t => op f (fun i => (u i).1 t),
       F.zew f _ (fun i => (u i).2) hf⟩:=by
 let b:F.allowed:=⟨_,F.zew f _ (fun i => (u i).2) hf⟩
 change _ = F.germ b
 apply F.zbs
 filter_upwards [F.zEi (v:=fun i => F.germ (u i)) hf,F.zjd b,
   eventually_all.mpr (fun i => F.zjd (u i))] with _ e e' h
 rw [e,e']
 exact congrArg (op f) (funext h)
def liftHom {B:Type*} [CommRing B] [Algebra ℂ B] [zz B]
   (φ:F.allowed →ₐ[ℂ] B)
   (h : ∀ u:F.allowed,(∀ᶠ t in 𝓝 x,u.1 t= 0)→ φ u= 0)
   (hv : ∀ u,value (φ u)= value (u.1 x))
   (ho : ∀ {ι:Type} [Fintype ι] (f:(ι→ ℂ)→ ℂ) (u:ι→ F.allowed)
     (hf:AnalyticAt ℂ f (fun i => value ((u i).1 x))),
     φ ⟨fun t => op f (fun i => (u i).1 t),
       F.zew f _ (fun i => (u i).2) hf⟩= op f (φ ∘ u)):Hom F.Stalk B :=
 .ofAlgHom (F.lift φ h)
   (by intro a;obtain ⟨u,rfl⟩:=F.zhU a;exact hv u)
   (by
     intro _ _ f v hf
     let u:=F.repr ∘ v
     have he:(fun i => F.germ (u i))= v:=funext fun _ => F.zge _
     rw [← he] at hf ⊢
     rw [F.zqM f u hf]
     exact ho f u hf)
@[simp]
lemma zHI {B:Type*} [CommRing B] [Algebra ℂ B] [zz B]
   (φ:F.allowed →ₐ[ℂ] B) (h hv ho) (u:F.allowed) :
   F.liftHom φ h hv ho (F.germ u)= φ u:=rfl
end Family
end Ztv.Analytic.zz
end
end
end
section
section
noncomputable section
open Topology Filter
namespace Ztv.Analytic
open zz
variable {X Y Z:Type*} [TopologicalSpace X] [zf X]
   [TopologicalSpace Y] [zf Y] [TopologicalSpace Z] [zf Z]
def qg (x:X):zz.Family (fun _ => ℂ) x where
 allowed :=
   { carrier:={f | (Ztv.Analytic.za .hol) f x}
     mul_mem':=fun h g => za.mul h g
     add_mem':=fun h g => za.add h g
     algebraMap_mem':=fun _ => zbE}
 cont _ h:=za.continuousAt h
 zew f u h hf:=by
   have hu:(Ztv.Analytic.za .hol) (fun y i => u i y) x:=zqv.mpr h
   change AnalyticAt ℂ f (fun i => u i x) at hf
   apply ((zhp hf).comp hu).congr
   filter_upwards [hu.continuousAt.tendsto.eventually hf.eventually_analyticAt] with _ hy
   exact (zja hy).symm
def zH (x:X):=(qg x).Stalk
variable {x:X}
instance:CommRing (zH x):=inferInstanceAs (CommRing (qg x).Stalk)
instance:Algebra ℂ (zH x):=inferInstanceAs (Algebra ℂ (qg x).Stalk)
instance:zz (zH x):=inferInstanceAs (zz (qg x).Stalk)
instance:IsLocalRing (zH x):=zz.isLocalRing _
open scoped Classical in
def qt (x:X) (f:X→ ℂ):zH x :=
 if h:(Ztv.Analytic.za .hol) f x then (qg x).germ ⟨f,h⟩ else 0
variable {f g:X→ ℂ}
lemma qV (h:(Ztv.Analytic.za .hol) f x) :
   qt x f= (qg x).germ ⟨f,h⟩:=dif_pos h
def zH.rep (a:zH x):X→ ℂ:=((qg x).repr a).1
lemma zH.zaJ (a:zH x):(Ztv.Analytic.za .hol) a.rep x:=((qg x).repr a).2
@[simp]
lemma zH.ziK (a:zH x):qt x a.rep= a:=by
 rw [qV a.zaJ]
 exact (qg x).zge a
lemma zik (hf:(Ztv.Analytic.za .hol) f x) (hg:(Ztv.Analytic.za .hol) g x) :
   qt x f= qt x g↔ f =ᶠ[𝓝 x] g:=by
 rw [qV hf,qV hg]
 exact (qg x).zbC
lemma znC (h:f =ᶠ[𝓝 x] g):qt x f= qt x g:=by
 by_cases hf:(Ztv.Analytic.za .hol) f x
 · exact (zik hf (hf.congr h)).mpr h
 · have hg : ¬ (Ztv.Analytic.za .hol) g x:=fun hg => hf (hg.congr h.symm)
   simp [qt,hf,hg]
lemma zH.zEt {a b:zH x} (h:a.rep =ᶠ[𝓝 x] b.rep):a= b:=by
 simpa using znC h
lemma zfy (hf:(Ztv.Analytic.za .hol) f x):value (qt x f)= f x:=by
 rw [qV hf]
 rfl
@[simp]
lemma zH.zJg (a:zH x):a.rep x= value a:=by
 simpa using (zfy a.zaJ).symm
@[simp]
lemma zze (c:ℂ):qt x (fun _ => c)= algebraMap ℂ _ c:=by
 rw [qV zbE]
 exact (qg x).germ.commutes c
lemma zBh (hf:(Ztv.Analytic.za .hol) f x) (hg:(Ztv.Analytic.za .hol) g x) :
   qt x (fun y => f y+ g y)= qt x f+ qt x g:=by
 have h:(Ztv.Analytic.za .hol) (fun y => f y+ g y) x:=hf.add hg
 rw [qV h,qV hf,qV hg]
 exact map_add (qg x).germ ⟨f,hf⟩ ⟨g,hg⟩
lemma zBi (hf:(Ztv.Analytic.za .hol) f x) (hg:(Ztv.Analytic.za .hol) g x) :
   qt x (fun y => f y* g y)= qt x f* qt x g:=by
 have h:(Ztv.Analytic.za .hol) (fun y => f y* g y) x:=hf.mul hg
 rw [qV h,qV hf,qV hg]
 exact map_mul (qg x).germ ⟨f,hf⟩ ⟨g,hg⟩
variable {ι:Type} [Fintype ι]
namespace zH
def zrc {s:X→ Y} (hs:(Ztv.Analytic.za .hol) s x) :
   (qg (s x)).allowed →ₐ[ℂ] (qg x).allowed where
 toFun g:=⟨g.1 ∘ s,(show (Ztv.Analytic.za .hol) g.1 (s x) from g.2).comp hs⟩
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
 map_zero':=rfl
 map_one':=rfl
 commutes' _:=rfl
def pull (s:X→ Y) (hs:(Ztv.Analytic.za .hol) s x):Hom (zH (s x)) (zH x) :=
 (qg _).liftHom ((qg x).germ.comp (zrc hs))
   (fun _ hu => Eq.trans
     (((qg x).zbC (v:=0)).mpr (hs.continuousAt.tendsto.eventually hu))
     (map_zero (qg x).germ))
   (fun _ => rfl)
   (fun p u hp => ((qg x).zqM p (zrc hs ∘ u) hp).symm)
lemma zfJ (s:X→ Y) (hs:(Ztv.Analytic.za .hol) s x)
   {p:Y→ ℂ} (hp:(Ztv.Analytic.za .hol) p (s x)) :
   pull s hs (qt (s x) p)= qt x (p ∘ s):=by
 rw [qV hp,qV (hp.comp hs)]
 rfl
lemma zEh (s:X→ Y) (hs:(Ztv.Analytic.za .hol) s x) (a:zH (s x)) :
   (pull s hs a).rep =ᶠ[𝓝 x] a.rep ∘ s:=by
 apply (zik (zaJ _) (a.zaJ.comp hs)).mp
 rw [← zfJ s hs a.zaJ,ziK,ziK]
@[simp]
lemma zEG (a:zH x):pull id zak a= a :=
 zEt (zEh id zak a)
lemma zDn (s:X→ Y) (hs:(Ztv.Analytic.za .hol) s x)
   (t:Y→ Z) (ht:(Ztv.Analytic.za .hol) t (s x)) (a:zH (t (s x))) :
   pull (fun x => t (s x)) (ht.comp hs) a= pull s hs (pull t ht a):=by
 rw [← ziK a,zfJ (fun x => t (s x)) _ a.zaJ,
   zfJ _ _ a.zaJ,
   zfJ _ _ (a.zaJ.comp ht)]
 rfl
end zH
namespace zH
variable {A:Type*} [CommRing A] [Algebra ℂ A] [zz A]
 {c:ι→ ℂ}
def coord (c:ι→ ℂ) (i:ι):zH c :=
 qt c (fun z => z i)
omit [Fintype ι] in
@[simp]
lemma zIj (i:ι):value (coord c i)= c i :=
 zfy (zbD _)
variable (v:ι→ A) (h:value ∘ v= c)
def zEs:(qg c).allowed →ₐ[ℂ] A:=by
 have hf (a:(qg c).allowed):AnalyticAt ℂ a.1 (value ∘ v):=by
   rw [h]
   exact zdX.mp a.2
 exact
   { toFun:=fun a => op a.1 v
     map_one':=(zaj 1 v).trans (map_one _)
     map_zero':=(zaj 0 v).trans (map_zero _)
     map_mul':=fun a b => op_mul (hf a) (hf b)
     map_add':=fun a b => op_add (hf a) (hf b)
     commutes':=fun _ => zaj _ _}
def eval:Hom (zH c) A :=
 (qg c).liftHom (zEs v h)
   (by
     intro a e
     change op a.1 v= 0
     refine (zbQ (g:=fun _ => 0) (by rw [h];exact e)).trans ?_
     rw [zaj,map_zero])
   (by
     intro a
     change value (op a.1 v)= a.1 c
     rw [zbS,h]
     rw [h]
     exact zdX.mp a.2)
   (by
     intro κ _ f u hf
     let g:(ι→ ℂ)→ κ→ ℂ:=fun t i => (u i).1 t
     have hg:AnalyticAt ℂ g (value ∘ v):=by
       rw [h]
       exact AnalyticAt.pi fun i => zdX.mp (u i).2
     have hf':AnalyticAt ℂ f (g (value ∘ v)):=by rw [h];exact hf
     refine Eq.trans (zbQ ?_) (op_comp hf' hg)
     filter_upwards [hg.continuousAt.tendsto.eventually hf'.eventually_analyticAt] with _ ht
     exact zja ht)
lemma zAa {f:(ι→ ℂ)→ ℂ} (hf:AnalyticAt ℂ f c) :
   eval v h (qt c f)= op f v:=by
 rw [qV (zdX.mpr hf)]
 rfl
@[simp]
lemma zIo (i:ι) :
   eval v h (coord c i)= v i :=
 (zAa v h (zax i)).trans (zz.zbR _ _)
end zH
end Ztv.Analytic
end
end
end
section
section
noncomputable section
open Filter Topology
namespace Ztv.Analytic
variable {k:Reg} {T:Type*} [TopologicalSpace T] [zf T] {t:T}
 {R σ:Type*} [CommRing R]
namespace za
lemma zAx (P:MvPolynomial σ R)
   {f:T→ R →+* ℂ} (hf : ∀ r,za k (fun x => f x r) t)
   {v:T→ σ→ ℂ} (hv : ∀ i,za k (fun x => v x i) t) :
   za k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t:=by
 induction P using MvPolynomial.induction_on with
 | C => simp only [MvPolynomial.eval₂Hom_C];exact hf _
 | add P Q hP hQ => simp only [map_add];exact hP.add hQ
 | mul_X P i hP =>
   simp only [map_mul,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_X]
   exact hP.mul (hv i)
end za
open AlgebraicGeometry
lemma ztl {R σ:Type} [CommRing R]
   {f:T→ R →+* ℂ} {v:T→ σ→ ℂ}
   (hf:za k (fun x => (f x:R→ ℂ)) t) (hv:za k v t) :
   za k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t:=by
 rw [Sp.zdF,zbN]
 filter_upwards [hf.eventually,hv.eventually] with _ hf hv P
 exact za.zAx P (fun r => hf.apply r) (fun i => hv.apply i)
end Ztv.Analytic
end
end
end
section
noncomputable section
open Filter Topology Ztv.Analytic CategoryTheory
namespace AlgebraicGeometry
namespace Sp
variable {R S:Type} [CommRing R] [CommRing S]
 {T:Type} [TopologicalSpace T] [zf T] {t:T}
private def zfU {u:T→ R →+* ℂ} (hu:(Ztv.Analytic.za .hol) (fun z => (u z:R→ ℂ)) t) :
   R →+* zH t where
 toFun a:=qt t fun z => u z a
 map_one':=by simp
 map_zero':=by simp
 map_add' a b:=by simp only [map_add];exact zBh (hu.apply a) (hu.apply b)
 map_mul' a b:=by simp only [map_mul];exact zBi (hu.apply a) (hu.apply b)
private lemma factor {u:T→ R →+* ℂ} (hu:(Ztv.Analytic.za .hol) (fun z => (u z:R→ ℂ)) t)
   (f:R →+* S) (hf:Function.Surjective f) (hfg:(RingHom.ker f).FG)
   (v:S →+* zH t) (he:zfU hu= v.comp f) :
   ∃ w:T→ S →+* ℂ,(Ztv.Analytic.za .hol) (fun z => (w z:S→ ℂ)) t ∧
     w t= zz.value.toRingHom.comp v ∧
     ∀ᶠ z in 𝓝 t,(w z).comp f= u z:=by
 obtain ⟨s,hs⟩:=hfg
 have hz : ∀ᶠ z in 𝓝 t,∀ r∈ s,u z r= 0:=by
   refine (eventually_all_finset _).mpr fun r hr => ?_
   have hr0:f r= 0:=RingHom.mem_ker.mp (hs.le <| Submodule.subset_span hr)
   apply (zik (hu.apply r) zbE).mp
   change zfU hu r= _
   rw [he,RingHom.comp_apply,hr0,zze,map_zero,map_zero]
 classical
 let w:=fun z => if h:RingHom.ker f≤ RingHom.ker (u z) then
     f.liftOfSurjective hf ⟨u z,h⟩ else zz.value.toRingHom.comp v
 have hw : ∀ᶠ z in 𝓝 t,(w z).comp f= u z:=by
   filter_upwards [hz] with z hz'
   have h:RingHom.ker f≤ RingHom.ker (u z):=by rw [← hs];exact Ideal.span_le.mpr hz'
   simp only [w,dif_pos h,RingHom.liftOfSurjective_comp]
 refine ⟨w,?_,?_,hw⟩
 · rw [zbN]
   filter_upwards [eventually_eventually_nhds.mpr hw,hu.eventually] with z h hz b
   obtain ⟨r,rfl⟩:=hf b
   exact (hz.apply r).congr (h.mono fun _ e => DFunLike.congr_fun e.symm r)
 · apply (RingHom.cancel_right hf).mp
   rw [hw.self_of_nhds,RingHom.comp_assoc,← he]
   exact RingHom.ext fun r => (zfy (hu.apply r)).symm
open MvPolynomial in
private lemma exists_lift {u:T→ R →+* ℂ} (hu:(Ztv.Analytic.za .hol) (fun z => (u z:R→ ℂ)) t)
   {f:R →+* S} (hf:f.Smooth) {x:S →+* ℂ} (hx:x.comp f= u t) :
   ∃ w:T→ S →+* ℂ,(Ztv.Analytic.za .hol) (fun z => (w z:S→ ℂ)) t ∧
     w t= x∧ ∀ᶠ z in 𝓝 t,(w z).comp f= u z:=by
 have:=zz.zuN (zH t)
 have surj:Function.Surjective (zz.value (A:=zH t)).toRingHom :=
   fun c => ⟨algebraMap ℂ _ c,zz.value.commutes c⟩
 have:IsLocalHom (zz.value (A:=zH t)).toRingHom :=
   ⟨fun _ hx => zz.isUnit_iff.mpr hx.ne_zero⟩
 obtain ⟨v,rfl,hv⟩:=hf.ztf surj (y:=zfU hu)
   (hx.trans (RingHom.ext fun r => (zfy (hu.apply r)).symm))
 let:=f.toAlgebra
 have:Algebra.Smooth R S:=hf
 obtain ⟨n,P,hP,hfg⟩:=Algebra.FinitePresentation.out (R:=R) (A:=S)
 let y:=fun z => eval₂Hom (u z) (fun i => (v (P (X i))).rep z)
 have hy:(Ztv.Analytic.za .hol) (fun z => (y z:_ → ℂ)) t:=Sp.zdF.mp
   (ztl hu (za.pi fun _ => zH.zaJ _))
 have yc (z):(y z).comp C= u z:=eval₂Hom_comp_C ..
 have Pc:P.toRingHom.comp C= f:=P.comp_algebraMap
 have he:zfU hy= v.comp P.toRingHom:=by
   refine ringHom_ext' ?_ fun i => ?_
   · rw [RingHom.comp_assoc,Pc,hv]
     exact RingHom.ext fun r => znC (.of_forall fun z => DFunLike.congr_fun (yc z) r)
   · change qt t (fun z => y z (X i))= v (P (X i))
     simp [y]
 obtain ⟨w,hw,hw0,e⟩:=factor hy P.toRingHom hP hfg v he
 exact ⟨w,hw,hw0,e.mono fun z h => by rw [← Pc,← RingHom.comp_assoc,h,yc]⟩
private lemma zED {f:R →+* S} (hf:f.Smooth)
   {u:T→ (Sp R).pt ℂ} (hu:(Ztv.Analytic.za .hol) u t)
   {x:(Sp S).pt ℂ} (hx:(Sp.map f).pt x= u t) :
   ∃ w,(Ztv.Analytic.za .hol) w t∧ w t= x∧ (Sp.map f).pt ∘ w =ᶠ[𝓝 t] u:=by
 have h:x.toRingHom.comp f= (u t).toRingHom:=by rw [← hx,Sp.map_pt,Sp.toRingHom_pt]
 obtain ⟨w,hw,hw0,e⟩:=exists_lift (Sp.zfn.mp hu) hf h
 refine ⟨fun z => Sp.pt (w z),Sp.zdF.mpr hw,
   by simp only [hw0,Sp.zbe],e.mono fun z he => ?_⟩
 rw [Function.comp_apply,Sp.map_pt,Sp.toRingHom_pt,he,Sp.zbe]
end Sp
namespace Scheme.Hom
variable {X Y:Scheme.{0}} {f:X ⟶ Y}
section
variable {x:X.pt ℂ}
lemma zkd (f:X ⟶ Y) [IsOpenImmersion f] (x:X.pt ℂ) :
   zt f.pt x :=
 letI:=Nonempty.intro x
 f.zcw.zjz (by simp)
lemma zQ.zwo (h:f.zQ x.support) :
   ∃ g:Y.pt ℂ→ X.pt ℂ,(Ztv.Analytic.za .hol) g (f.pt x)∧ g (f.pt x)= x ∧
     f.pt ∘ g =ᶠ[𝓝 (f.pt x)] id:=by
 obtain ⟨R,S,_,_,i,_,j,_,p,hx,e,hp⟩:=h.zuH
 obtain ⟨x,rfl⟩ : ∃ x',j.pt x'= x:=⟨_,x.zer j hx⟩
 rw [← pt.qf,← e,pt.qf]
 obtain ⟨u,hu,l,r⟩:=(i.zkd ((Sp.map p).pt x)).exists_inverse
 obtain ⟨w,hw,hw0,hew⟩:=Sp.zED hp hu l.self_of_nhds.symm
 refine ⟨j.pt ∘ w,(j.zal _).comp hw,congrArg j.pt hw0,?_⟩
 refine EventuallyEq.trans ?_ r
 filter_upwards [hew] with z he
 rw [Function.comp_apply,Function.comp_apply,← pt.qf,← e,pt.qf,
   Function.comp_apply,← he]
 rfl
lemma ziM (f:X ⟶ Y) [Etale f] (x:X.pt ℂ) :
   zt f.pt x:=by
 obtain ⟨g,hg,l,r⟩:=(f.qx x.support).zwo
 refine ⟨f.zal _,g,hg,?_,r⟩
 obtain ⟨U,hU,hx,hi⟩:=f.zti x
 have hc:=f.zac.continuousAt (x:=x)
 have ht:Tendsto (g ∘ f.pt) (𝓝 x) (𝓝 x) :=
   (hg.continuousAt.comp hc).tendsto.trans_eq (congrArg nhds l)
 filter_upwards [hc.tendsto.eventually r,hU.eventually_mem hx,
   ht.eventually (hU.eventually_mem hx)] with z e hz hz'
 exact hi hz' hz e
lemma qd.ziM (h:f.qd x.support):zt f.pt x:=by
 obtain ⟨U,hx,he⟩:=h.nhds
 obtain ⟨x,rfl⟩ : ∃ z,U.ι.pt z= x :=
   ⟨_,x.zer U.ι (by rwa [U.range_ι])⟩
 exact (U.ι.zkd x).comp_iff.mp
   (((U.ι ≫ f).ziM x).congr (.of_forall fun _ => pt.qf ..))
end
variable {S:Scheme.{0}} {π:X ⟶ S} {π':Y ⟶ S} {s:S.pt ℂ}
 {x:π.An s}
private lemma zzJ {g:Y.pt ℂ→ X.pt ℂ}
   (w:CategoryStruct.comp f π'= π)
   (hg:(Ztv.Analytic.za .hol) g (f.pt x.1)) (l:g (f.pt x.1)= x.1)
   (r:f.pt ∘ g =ᶠ[𝓝 (f.pt x.1)] id) :
   ∃ h,(Ztv.Analytic.za .hol) h (f.an w x)∧ h (f.an w x)= x ∧
     f.an w ∘ h =ᶠ[𝓝 (f.an w x)] id ∧
     ∀ᶠ y in 𝓝 (f.an w x),(h y).1= g y.1:=by
 classical
 let h:=fun y:π'.An s => if hy:π.pt (g y.1)= s then (⟨_,hy⟩:π.An s) else x
 have er : ∀ᶠ y in 𝓝 (f.an w x),f.pt (g y.1)= y.1 :=
   (continuous_subtype_val.continuousAt (x:=f.an w x)).tendsto.eventually r
 have eh : ∀ᶠ y in 𝓝 (f.an w x),(h y).1= g y.1:=by
   filter_upwards [er] with y he
   have hy:π.pt (g y.1)= s:=by rw [← w,pt.qf,he];exact y.2
   simp [h,hy]
 refine ⟨h,zby.mpr ((hg.comp (f:=Subtype.val) (x:=f.an w x) zbo).congr
     (eh.mono fun _ e => e.symm)),
   Subtype.ext (eh.self_of_nhds.trans l),?_,eh⟩
 filter_upwards [er,eh] with y er e
 exact Subtype.ext ((congrArg f.pt e).trans er)
lemma qd.ziL (h:f.qd x.1.support)
   (w:CategoryStruct.comp f π'= π):zt (f.an w) x:=by
 obtain ⟨g,hg,l,r⟩:=h.ziM.exists_inverse
 obtain ⟨a,ha,_,r',e⟩:=zzJ (x:=x) w hg l.self_of_nhds r
 refine ⟨f.zqu w _,a,ha,?_,r'⟩
 filter_upwards [(f.znw w).continuousAt.tendsto.eventually e,
   continuous_subtype_val.continuousAt.tendsto.eventually l] with _ he hl
 exact Subtype.ext (he.trans hl)
variable (f)
lemma ziL [Etale f] (w:CategoryStruct.comp f π'= π) (x:π.An s) :
   zt (f.an w) x :=
 (f.zel _).ziL w
end Scheme.Hom
end AlgebraicGeometry
end
end
section
section
noncomputable section
open AlgebraicGeometry Ztv.Analytic
namespace Ztv.Sol
universe u
variable {R A B C D:Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
 [Algebra R A] [Algebra R B] {ι:R →+* C}
def pt (x:Sol ι A):(Sp A).pt C:=Sp.pt x.toRingHom
@[simp]
lemma toRingHom_pt (x:Sol ι A):x.pt.toRingHom= x.toRingHom :=
 Sp.toRingHom_pt _
lemma zqO (x:Sol ι A):(Sp.map (algebraMap R A)).pt x.pt= Sp.pt ι:=by
 have h:x.toRingHom.comp (algebraMap R A)= ι:=RingHom.ext x.commutes
 rw [Sp.map_pt,toRingHom_pt,h]
@[simp]
lemma zcY (x:Sol ι A) (σ:C →+* D) :
   (x.map σ).pt= x.pt.map σ :=
 (Sp.zcY x.toRingHom σ).symm
lemma qf (x:Sol ι B) (f:A →ₐ[R] B) :
   (x.comp f).pt= (Sp.map f.toRingHom).pt x.pt:=by
 rw [Sp.map_pt,toRingHom_pt]
 rfl
lemma ziG:Function.Injective (pt:Sol ι A→ _):=by
 intro x y h
 have he:x.toRingHom= y.toRingHom:=by rw [← toRingHom_pt,h,toRingHom_pt]
 exact Sol.ext fun a => DFunLike.congr_fun he a
def zgS (x:(Sp A).pt C) (h:(Sp.map (algebraMap R A)).pt x= Sp.pt ι) :
   Sol ι A where
 toRingHom:=x.toRingHom
 commutes':=by
   have he:=congrArg Scheme.pt.toRingHom h
   rw [Sp.map_pt,Sp.toRingHom_pt,Sp.toRingHom_pt] at he
   exact fun r => DFunLike.congr_fun he r
@[simp]
lemma zIu (x:(Sp A).pt C) (h:(Sp.map (algebraMap R A)).pt x= Sp.pt ι) (a:A) :
   zgS x h a= x.toRingHom a:=rfl
@[simp]
lemma zjK (x:(Sp A).pt C) (h:(Sp.map (algebraMap R A)).pt x= Sp.pt ι) :
   (zgS x h).pt= x:=Sp.zbe x
@[simp]
lemma zEE (x:Sol ι A):zgS x.pt x.zqO= x :=
 ziG (zjK _ _)
def zeq (ι:R →+* C) (A:Type u) [CommRing A] [Algebra R A] :
   Sol ι A ≃ {x:(Sp A).pt C // (Sp.map (algebraMap R A)).pt x= Sp.pt ι} where
 toFun x:=⟨x.pt,x.zqO⟩
 invFun x:=zgS x.1 x.2
 left_inv:=zEE
 right_inv _:=Subtype.ext (zjK _ _)
end Ztv.Sol
namespace Ztv.Sol
variable {R A:Type} [CommRing R] [CommRing A] [Algebra R A] {ι:R →+* ℂ} {k:Reg}
lemma zal (x:Sol ι A):za k pt x :=
 Sp.zdF.mpr (zfw.mpr zak)
lemma znO (x:Sol ι A):za k (zeq ι A) x :=
 zby.mpr (zal _)
lemma zlE
   (x:(Sp.map (algebraMap R A)).An (Sp.pt ι)) :
   za k (zeq ι A).symm x :=
 zfw.mp ((Sp.zmJ _).comp zbo)
def zbW (ι:R →+* ℂ) (A:Type) [CommRing A] [Algebra R A] :
   Sol ι A ≃ₜ (Sp.map (algebraMap R A)).An (Sp.pt ι) where
 toEquiv:=zeq ι A
 continuous_toFun:=continuous_iff_continuousAt.mpr fun _ =>
   (znO (k := .hol) _).continuousAt
 continuous_invFun:=continuous_iff_continuousAt.mpr fun _ =>
   (zlE (k := .hol) _).continuousAt
lemma znP (x:Sol ι A):za k (zbW ι A) x:=znO _
lemma zlF (x:(Sp.map (algebraMap R A)).An (Sp.pt ι)) :
   za k (zbW ι A).symm x:=zlE _
@[simp]
lemma zGj (x:Sol ι A) :
   (zbW ι A x).val= x.pt:=rfl
@[simp]
lemma zGL (x:(Sp.map (algebraMap R A)).An (Sp.pt ι)) :
   ((zbW ι A).symm x).pt= x.val :=
 zjK x.val x.property
@[simp]
lemma zFu (x:(Sp.map (algebraMap R A)).An (Sp.pt ι)) (a:A) :
   (zbW ι A).symm x a= x.val.toRingHom a:=rfl
end Ztv.Sol
end
end
end
section
section
noncomputable section
open Filter Topology Ztv.Analytic
namespace Ztv.Sol
open AlgebraicGeometry
lemma zlM {R:Type} [CommRing R] (A:Type) [CommRing A] [Algebra R A]
   {B:Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
   [Algebra.Etale A B] {ι:R →+* ℂ} (p:Sol ι B) :
   zt (restrict A) p:=by
 have:Etale (Sp.map (algebraMap A B)) :=
   (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
 have w:CategoryTheory.CategoryStruct.comp (Sp.map (algebraMap A B))
     (Sp.map (algebraMap R A))= Sp.map (algebraMap R B):=by
   rw [IsScalarTower.algebraMap_eq R A B,Sp.map_comp]
 have hb:zt (zbW ι B) p :=
   .zaC _ (znP _) (zlF _)
 have ha:zt (zbW ι A) (restrict A p) :=
   .zaC _ (znP _) (zlF _)
 rw [← ha.postcomp_iff (continuous_restrict A).continuousAt]
 refine (((Sp.map _).ziL w _).comp hb).congr (.of_forall fun q => ?_)
 apply Subtype.ext
 exact (qf q (IsScalarTower.toAlgHom R A B)).symm
lemma zsO {R:Type} [CommRing R]
   (A:Type) [CommRing A] [Algebra R A]
   {B:Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
   [Algebra.Etale A B] [Module.Finite A B] {ι:R →+* ℂ} :
   IsCoveringMap (restrict A (ι:=ι) (B:=B)) :=
 fun x => (ztH A).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
   (fun y _ => ztz B y)
   (zt.isLocalHomeomorph (zlM A)).isLocalHomeomorphOn x (Set.mem_univ x)
end Ztv.Sol
namespace Ztv.ze
variable {k:Type} [Field k]
namespace Line
variable (L:Line k) (ι:k →+* ℂ)
lemma zmw (z:U (L.zN ι)):IsUnit (L.d.eval₂ ι z.val) :=
 isUnit_iff_ne_zero.mpr (mt (L.zcG ..).mpr z.property)
lemma znm {r:Reg} (z:U (L.zN ι)) :
   za r (fun w => L.eval ι w.val (L.zmw ι w)) z:=by
 rw [← Sol.zlG (Submonoid.powers L.d)]
 refine ((Sol.zki ι _).comp zbo).congr ?_
 exact .of_forall fun w => Sol.ext fun f => by
   rw [Function.comp_apply,Sol.zkh,Function.comp_apply,
     Sol.restrict_apply,L.jo,L.zas]
def zei:Sol ι L.R ≃ₜ U (L.zN ι) where
 toFun p:=⟨p L.t,mt (L.zcG ..).mp (L.qY p).ne_zero⟩
 invFun w:=L.eval ι w.val (L.zmw ι w)
 left_inv _:=L.zaM (L.zas ..)
 right_inv _:=Subtype.ext (L.zas ..)
 continuous_toFun:=(Sol.continuous_apply _).subtype_mk _
 continuous_invFun:=continuous_iff_continuousAt.mpr fun z =>
   (L.znm (r := .hol) ι z).continuousAt
@[simp] lemma zHC (p:Sol ι L.R):(L.zei ι p:ℂ)= p L.t:=rfl
lemma zyv {r:Reg} (p:Sol ι L.R):za r (L.zei ι) p :=
 zby.mpr (Sol.zbD _ _)
lemma zuu {r:Reg} (z:U (L.zN ι)) :
   za r (L.zei ι).symm z :=
 L.znm _ _
lemma zvC (p:Sol ι L.R):zt (L.zei ι) p :=
 .zaC _ (L.zyv ..) (L.zuu ..)
end Line
namespace Cover
variable {L:Line k} (A:Cover L) (ι:k →+* ℂ)
lemma zzf (p:A.Pt ι):zt (A.proj ι) p :=
 (L.zvC ι _).comp (Sol.zlM L.R p)
lemma ziY (p:A.Pt ι):zt A.z p :=
 (zt.subtype_val ((zDO _).mem_nhds (A.proj ι p).property)).comp (A.zzf ι p)
lemma isCoveringMap:IsCoveringMap (A.proj ι) :=
 (Sol.zsO L.R).homeomorph_comp (L.zei ι)
def zri (x:A.Pt ι):zD (A.Pt ι) ℂ :=
 (A.ziY ι x).zdE.choose
lemma zCG (x:A.Pt ι) : ⇑(A.zri ι x)= A.z :=
 (A.ziY ι x).zdE.choose_spec.2
lemma zHU (x y:A.Pt ι):A.zri ι x y= A.z y :=
 congrFun (A.zCG ι x) y
variable {ι}
lemma zBu {X:Type*} [TopologicalSpace X] [zf X]
   {s:X→ A.Pt ι} {x:X} (hs:ContinuousAt s x) {r:Reg} :
   za r (A.z ∘ s) x↔ za r s x :=
 (A.ziY ι _).zbt.zim hs
lemma zxd {s:ℂ→ A.Pt ι} {x:ℂ} (hs:ContinuousAt s x)
   (hz:AnalyticAt ℂ (A.z ∘ s) x) (a:A) :
   AnalyticAt ℂ (fun w => s w a) x :=
 ((Sol.zbD _ a).comp ((A.zBu hs).mp (zdX.mpr hz))).analyticAt
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
open Polynomial Module
variable {k:Type} [Field k]
namespace Line
variable (L:Line k)
abbrev emb:k[X] →ₐ[k] L.R:=IsScalarTower.toAlgHom _ _ _
def Bdd (n:ℤ):Submodule k L.R :=
 (degreeLT k (n+1).toNat).map L.emb.toLinearMap
lemma zap {n:ℤ} {a:L.R} :
   a∈ L.Bdd n ↔
     ∃ p:k[X],(p≠ 0→ (p.natDegree:ℤ)≤ n)∧ algebraMap k[X] L.R p= a:=by
 apply exists_congr
 intro p
 apply and_congr_left'
 by_cases hp:p= 0
 · simp [hp]
 rw [SetLike.mem_coe,mem_degreeLT,degree_eq_natDegree hp,Nat.cast_lt,imp_iff_right hp]
 omega
@[simp] lemma jM {n:ℤ} {p:k[X]} :
   algebraMap k[X] L.R p∈ L.Bdd n↔ (p≠ 0→ (p.natDegree:ℤ)≤ n):=by
 simp [L.zap,L.injective.eq_iff]
lemma zDx:Monotone L.Bdd:=fun _ _ h _ ha => by
 obtain ⟨p,hp,rfl⟩:=L.zap.mp ha
 exact L.jM.mpr fun e => (hp e).trans h
lemma zEk {n:ℤ} (hn:n < 0):L.Bdd n = ⊥ := by
 refine le_bot_iff.mp fun a ha => ?_
 obtain ⟨p,hp,rfl⟩:=L.zap.mp ha
 have:p= 0:=by_contra fun h => by specialize hp h;omega
 simp [this]
lemma zoW {m n:ℤ} {a b:L.R} (ha:a∈ L.Bdd m) (hb:b∈ L.Bdd n) :
   a* b∈ L.Bdd (m+n):=by
 obtain ⟨p,hp,rfl⟩:=L.zap.mp ha
 obtain ⟨q,hq,rfl⟩:=L.zap.mp hb
 rw [← map_mul,L.jM]
 intro h
 specialize hp (left_ne_zero_of_mul h)
 specialize hq (right_ne_zero_of_mul h)
 have:=natDegree_mul_le (p:=p) (q:=q)
 omega
lemma zoL :
   ∃ g,g ∘ₗ L.emb.toLinearMap= LinearMap.id :=
 L.emb.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.injective)
def poly:L.R →ₗ[k] k[X]:=L.zoL.choose
@[simp] lemma zdp (p:k[X]) :
   L.poly (algebraMap k[X] L.R p)= p :=
 DFunLike.congr_fun L.zoL.choose_spec p
lemma zoo {n:ℤ} {a:L.R} :
   a∈ L.Bdd n↔ algebraMap k[X] L.R (L.poly a)= a∧ L.poly a∈ degreeLT k (n+1).toNat:=by
 constructor
 · rintro ⟨p,hp,rfl⟩
   rw [show L.emb.toLinearMap p= algebraMap k[X] L.R p from rfl,L.zdp]
   exact ⟨rfl,hp⟩
 · rintro ⟨h₁,h₂⟩
   exact ⟨_,h₂,h₁⟩
lemma zfh {n:ℤ} {a:L.R} (h:a∈ L.Bdd n) :
   algebraMap k[X] L.R (L.poly a)= a:=(L.zoo.mp h).1
lemma zBs {n:ℤ} {a:L.R} (h:a∈ L.Bdd n) (ha:L.poly a≠ 0) :
   ((L.poly a).natDegree:ℤ)≤ n :=
 L.jM.mp (by rw [L.zfh h];exact h) ha
end Line
namespace Cover
variable {L:Line k} (A:Cover L)
def reg:Subalgebra k[X] A:=integralClosure k[X] A
open HahnSeries
open scoped LaurentSeries
def W (n:ℤ):Submodule k A where
 carrier:={a | a∈ A.reg∧ ∀ (K:Type) [Field K] (ι:k →+* K) (e:ℕ+)
   (p:A.Pt ((HahnSeries.C:K →+* K⸨X⸩).comp ι)),
   A.z p= single (-(e:ℤ)) 1→ ((-n* e:ℤ):WithTop ℤ)≤ (p a).orderTop}
 zero_mem':=⟨A.reg.zero_mem,by intros;rw [map_zero,orderTop_zero];exact le_top⟩
 add_mem':=fun ha hb => ⟨A.reg.add_mem ha.1 hb.1,fun K _ ι e p hp => by
   rw [map_add]
   exact le_trans (le_min (ha.2 K ι e p hp) (hb.2 K ι e p hp)) min_orderTop_le_orderTop_add⟩
 smul_mem':=fun c _ ha =>
   ⟨(A.reg.restrictScalars k).smul_mem ha.1 c,fun K _ ι e p hp => by
     rw [Sol.map_smul,orderTop_mul]
     exact (ha.2 K ι e p hp).trans (le_add_of_nonneg_left orderTop_single_le)⟩
lemma zY:Monotone A.W:=fun _ _ h _ ha =>
 ⟨ha.1,fun K _ ι e p hp => le_trans (WithTop.coe_le_coe.mpr
   (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))) (ha.2 K ι e p hp)⟩
variable {A} {m n:ℤ} {a b:A}
lemma qs (ha:a∈ A.W m) (hb:b∈ A.W n):a*b∈ A.W (m+n) :=
 ⟨A.reg.mul_mem ha.1 hb.1,fun K _ ι e p hp => by
   rw [map_mul,orderTop_mul,neg_add,add_mul,WithTop.coe_add]
   exact add_le_add (ha.2 K ι e p hp) (hb.2 K ι e p hp)⟩
variable (A)
lemma zgk:(1:A)∈ A.W 0 :=
 ⟨A.reg.one_mem,by intros;simp⟩
lemma zqT:A.t∈ A.W 1 :=
 ⟨by rw [zat];exact A.reg.algebraMap_mem _,fun K _ ι e p hp => by
   rw [← z,hp,orderTop_single one_ne_zero]
   simp⟩
lemma zfQ (i:ℕ):A.t^i∈ A.W i:=by
 induction i with
 | zero => simpa using A.zgk
 | succ i ih => simpa [pow_succ] using qs ih A.zqT
lemma zcj {f:k[X]} (h:f≠ 0→ (f.natDegree:ℤ)≤ n) :
   algebraMap k[X] A f∈ A.W n:=by
 by_cases hf:f= 0
 · simp [hf]
 specialize h hf
 rw [f.as_sum_range_C_mul_X_pow,map_sum]
 refine (A.W n).sum_mem fun i hi => ?_
 rw [map_mul,map_pow,← A.zat,← Polynomial.algebraMap_eq,
   ← IsScalarTower.algebraMap_apply,← Algebra.smul_def]
 exact (A.W n).smul_mem _ (A.zY
   (show (i:ℤ)≤ n by rw [Finset.mem_range] at hi;omega) (A.zfQ i))
lemma zwa {r:L.R} (hr:r∈ L.Bdd n) :
   algebraMap L.R A r∈ A.W n:=by
 obtain ⟨f,h,rfl⟩:=L.zap.mp hr
 rw [← IsScalarTower.algebraMap_apply]
 exact A.zcj h
variable {A}
lemma zpw {r:L.R} (hr:r∈ L.Bdd m) (ha:a∈ A.W n) :
   r • a∈ A.W (m+n):=by
 rw [Algebra.smul_def]
 exact qs (A.zwa hr) ha
lemma zBq {B:Cover L} (f:A →ₐ[L.R] B) (ha:a∈ A.reg) :
   f a∈ B.reg:=IsIntegral.map f ha
lemma zgj {B:Cover L} (f:A →ₐ[L.R] B) (ha:a∈ A.W n) :
   f a∈ B.W n :=
 ⟨zBq f ha.1,fun K _ ι e p hp =>
   ha.2 K ι e (pull f p) (by simpa only [zgJ])⟩
variable (A)
structure Frame (ι:Type) extends Basis ι L.R A where
 wt:ι→ ℕ
 zcv {a:A} :
   a∈ A.reg↔ ∀ i,∃ p:k[X],algebraMap k[X] L.R p= toBasis.repr a i
 qc {a:A} {n:ℤ} :
   a∈ A.W n↔ ∀ i,toBasis.repr a i∈ L.Bdd (n - wt i)
namespace Frame
variable {A} {ι:Type} (F:A.Frame ι)
instance:CoeFun (A.Frame ι) (fun _ => ι→ A):=⟨fun F => F.toBasis⟩
@[simp] lemma coe_toBasis : ⇑F.toBasis= F:=rfl
@[simp] lemma repr_self (i:ι):F.repr (F i)= Finsupp.single i 1:=F.toBasis.repr_self _
lemma zaT (i:ι):F i∈ A.W (F.wt i):=by
 refine F.qc.mpr fun j => ?_
 by_cases hij:i= j
 · simp [hij,L.zap]
   exact ⟨1,by simp⟩
 · simp [hij]
lemma zep (i:ι):F i∈ A.reg:=(F.zaT i).1
def qy (i:ι):A →ₗ[k] k[X] :=
 L.poly ∘ₗ (F.coord i).restrictScalars k
lemma zdf (ha:a∈ A.reg) (i:ι) :
   algebraMap k[X] L.R (F.qy i a)= F.repr a i:=by
 obtain ⟨p,h⟩:=F.zcv.mp ha i
 change algebraMap k[X] L.R (L.poly (F.repr a i))= _
 rw [← h,L.zdp]
lemma zyO (ha:a∈ A.W n) (i:ι) :
   F.qy i a∈ degreeLT k (n - F.wt i+ 1).toNat :=
 (L.zoo.mp (F.qc.mp ha i)).2
include F in
lemma zjS (hn:n < 0):A.W n = ⊥ := by
 refine le_bot_iff.mp fun a ha => ?_
 change a= 0
 apply F.repr.injective
 ext i
 rw [map_zero,Finsupp.zero_apply]
 have:=F.qc.mp ha i
 rwa [L.zEk (by omega),Submodule.mem_bot] at this
lemma ziv [Fintype ι] (ha:a∈ A.reg) :
   ∑ i,F.qy i a • F i= a:=by
 simp_rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,F.zdf ha]
 exact F.toBasis.sum_repr _
lemma zld [DecidableEq ι] (p:k[X]) (i j:ι) :
   F.qy i (p • F j)= if j= i then p else 0:=by
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R]
 change L.poly (F.repr _ i)= _
 simp only [map_smul,repr_self,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
 split <;> simp
namespace zdL
section
open scoped Classical
variable {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
 [Finite ι] (b:ι→ M) (c:M →ₗ[R] (ι→ R))
 (hc:Function.Injective c) (h : ∀ i,c (b i)= Pi.single i 1)
include hc h
def basis:Basis ι R M :=
 Basis.ofEquivFun <| .ofBijective c ⟨hc,by
   let:=Fintype.ofFinite ι
   intro v
   refine ⟨∑ i,v i • b i,?_⟩
   simp only [map_sum,map_smul,h]
   ext j
   simp [Finset.sum_apply,Pi.single_apply]⟩
lemma basis_repr (x:M) (i:ι):(basis b c hc h).repr x i= c x i:=by
 rw [← Basis.equivFun_apply,basis,Basis.equivFun_ofEquivFun]
 rfl
lemma basis_apply (i:ι):basis b c hc h i= b i:=by
 apply (basis b c hc h).repr.injective
 ext j
 rw [Basis.repr_self,Finsupp.single_apply,basis_repr,h,Pi.single_apply]
 rw [eq_comm (a:=i)]
end
end zdL
include F in lemma finiteIndex:Finite ι:=Module.Finite.finite_basis F.toBasis
lemma zlc {a b:A} (ha:a∈ A.reg) (hb:b∈ A.reg)
   (h : ∀ i,F.qy i a= F.qy i b):a= b:=by
 let:=F.finiteIndex
 let:=Fintype.ofFinite ι
 rw [← F.ziv ha,← F.ziv hb]
 simp_rw [h]
def zEg:A.reg →ₗ[k[X]] (ι→ k[X]) where
 toFun x i:=F.qy i x
 map_add' x y:=funext fun i => map_add (F.qy i) x.val y.val
 map_smul' p x:=by
   ext i:1
   change F.qy i (p • (x:A))= p* F.qy i x
   apply L.injective
   rw [map_mul,F.zdf x.2,F.zdf (A.reg.smul_mem x.2 p)]
   rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R p (x:A),map_smul]
   rfl
def zqw:Basis ι k[X] A.reg :=
 letI:=F.finiteIndex
 zdL.basis (fun i => ⟨F i,F.zep i⟩) F.zEg
   (fun x y h => Subtype.ext <| F.zlc x.2 y.2 (congrFun h))
   (by
     classical
     intro i
     funext j
     change F.qy j (F i)= _
     simpa [Pi.single_apply,eq_comm] using F.zld 1 j i)
@[simp] lemma zGX (i:ι):(F.zqw i:A)= F i:=by
 let:=F.finiteIndex
 erw [zqw,zdL.basis_apply]
variable (n)
abbrev zaW:=Σ i:ι,Fin (n - F.wt i+ 1).toNat
def zrp (s:F.zaW n):A.W n :=
 ⟨A.t ^ (s.2:ℕ)* F s.1,by
   have h:=s.2.isLt
   exact A.zY (show (s.2.val:ℤ)+ F.wt s.1≤ n by omega)
     (qs (A.zfQ _) (F.zaT _))⟩
def zqX:A.W n →ₗ[k] (F.zaW n→ k) :=
 LinearMap.pi fun s =>
   (Polynomial.lcoeff k s.2 ∘ₗ F.qy s.1) ∘ₗ (A.W n).subtype
lemma zvX:Function.Injective (F.zqX n):=by
 intro a b h
 refine Subtype.ext (F.zlc a.property.1 b.property.1 fun i => ?_)
 ext j
 by_cases hj:j < (n - F.wt i+ 1).toNat
 · exact congrFun h ⟨i,j,hj⟩
 have hzero (a:A.W n):(F.qy i a).coeff j= 0 :=
   coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (F.zyO a.2 i))
     (Nat.cast_le.mpr (not_lt.mp hj)))
 rw [hzero,hzero]
open scoped Classical in
lemma zAO (s:F.zaW n) :
   F.zqX n (F.zrp n s)= Pi.single s 1:=by
 rcases s with ⟨i,j⟩
 funext ⟨i',j'⟩
 change (F.qy i' (A.t ^ (j:ℕ)* F i)).coeff j'= _
 rw [A.zat,← map_pow,← Algebra.smul_def,F.zld]
 by_cases h:i= i'
 · subst i'
   simp [coeff_X_pow,Pi.single_apply,Fin.ext_iff]
 · simp [h,Ne.symm h]
def zar:Basis (F.zaW n) k (A.W n) :=
 letI:=F.finiteIndex
 zdL.basis (F.zrp n) _ (F.zvX n) fun s => by
   rw [F.zAO]
   funext i
   simp only [Pi.single_apply]
   congr
@[simp] lemma zix (s:F.zaW n) :
   (F.zar n s:A)= A.t ^ (s.2:ℕ)* F s.1:=by
 let:=F.finiteIndex
 rw [zar,zdL.basis_apply]
 rfl
include F in lemma zee:Module.Finite k (A.W n) :=
 letI:=F.finiteIndex
 Module.Finite.of_basis (F.zar n)
lemma zaI [Fintype ι] :
   finrank k (A.W n) = ∑ i,(n - F.wt i+ 1).toNat:=by
 rw [finrank_eq_card_basis (F.zar n)]
 simp [zaW]
variable {κ:Type}
def reindex (e:ι ≃ κ):A.Frame κ where
 toBasis:=F.toBasis.reindex e
 wt i:=F.wt (e.symm i)
 zcv:=by
   intro a
   rw [F.zcv,← e.forall_congr_right]
   simp
 qc:=by
   intro a n
   rw [F.qc,← e.forall_congr_right]
   simp
@[simp] lemma reindex_toBasis (e:ι ≃ κ) :
   (F.reindex e).toBasis= F.toBasis.reindex e:=rfl
@[simp] lemma reindex_apply (e:ι ≃ κ) (j:κ):F.reindex e j= F (e.symm j) :=
 F.toBasis.reindex_apply e j
@[simp] lemma zIz (e:ι ≃ κ) (j:κ) :
   (F.reindex e).wt j= F.wt (e.symm j):=rfl
variable {n}
include F in
lemma zzq {p:k[X]} (hp:p≠ 0) (ha:a∈ A.reg) :
   algebraMap k[X] A p* a∈ A.W n↔ a∈ A.W (n - p.natDegree):=by
 rw [F.qc,F.qc]
 apply forall_congr'
 intro i
 obtain ⟨f,hf⟩:=F.zcv.mp ha i
 rw [IsScalarTower.algebraMap_apply k[X] L.R A,← Algebra.smul_def,
   map_smul,Finsupp.smul_apply,smul_eq_mul,← hf,← map_mul,
   L.jM,L.jM]
 by_cases h:f= 0
 · simp [h]
 rw [imp_iff_right (mul_ne_zero hp h),imp_iff_right h,natDegree_mul hp h]
 omega
include F in
lemma zst:a∈ A.reg↔ ∃ n,a∈ A.W n:=by
 constructor
 · intro ha
   let:=F.finiteIndex
   choose p hp using F.zcv.mp ha
   obtain ⟨n,hn⟩:=(Set.finite_range (fun i => (p i).natDegree+ F.wt i)).bddAbove
   refine ⟨n,F.qc.mpr fun i => ?_⟩
   have:(p i).natDegree+ F.wt i≤ n:=hn ⟨i,rfl⟩
   rw [← hp i,L.jM]
   omega
 · rintro ⟨n,h⟩
   exact h.1
end Frame
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace LaurentSeries
scoped instance (priority:=high) {S R:Type*} [CommSemiring S] [Semiring R] [Algebra S R] :
   Algebra S (HahnSeries ℤ R):=HahnSeries.instAlgebra
end LaurentSeries
namespace LaurentSeries
open scoped PowerSeries
open HahnSeries
variable {R S T K:Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]
section Algebra
open scoped Polynomial RatFunc
scoped instance [Algebra S R]:IsScalarTower S R⟦X⟧ R⸨X⸩ :=
 .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm
scoped instance:IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
 .of_algebraMap_eq fun _ => rfl
scoped instance [Algebra S R]:IsScalarTower S R[X] R⸨X⸩ :=
 .of_algebraMap_eq fun s =>
   show C (algebraMap S R s) =
     (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s):R[X]) from by
       rw [Polynomial.coe_C,ofPowerSeries_C]
scoped instance [Algebra S K]:IsScalarTower S K⟮X⟯ K⸨X⸩ :=
 .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩
scoped instance:FaithfulSMul R R⸨X⸩ :=
 (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective
scoped instance [CharZero R]:CharZero R⸨X⸩ :=
 charZero_of_injective_ringHom (C_injective (R:=R))
scoped instance (p:ℕ) [CharP R p]:CharP R⸨X⸩ p :=
 charP_of_injective_ringHom (C_injective (R:=R)) _
end Algebra
def zc (x:R⸨X⸩) (n:ℤ):Prop:=(n:WithTop ℤ)≤ x.orderTop
variable {x y:R⸨X⸩} {m n:ℤ}
lemma qu:zc x n↔ ∀ i,i < n→ x.coeff i= 0:=by
 simp only [zc,le_orderTop_iff_forall,WithTop.coe_lt_coe]
lemma zc.coeff_eq_zero (hx:zc x n) {i:ℤ} (h:i < n) :
   x.coeff i= 0:=qu.mp hx i h
lemma zc.le (hx:zc x n) {i:ℤ} (hi:x.coeff i≠ 0) :
   n≤ i:=le_of_not_gt fun h => hi (hx.coeff_eq_zero h)
lemma zc.mono (hx:zc x n) (h:m≤ n) :
   zc x m:=(WithTop.coe_le_coe.mpr h).trans hx
lemma jZ (hx:x≠ 0) :
   zc x n↔ n≤ x.order:=by
 rw [zc,← order_eq_orderTop_of_ne_zero hx,WithTop.coe_le_coe]
lemma jm (x:R⸨X⸩):zc x x.order :=
 qu.mpr fun _ => coeff_eq_zero_of_lt_order
lemma zkx {ι:Type*} [Finite ι] (f:ι→ R⸨X⸩) :
   ∃ n,∀ i,zc (f i) n:=by
 obtain ⟨n,h⟩:=(Set.finite_range fun i => (f i).order).bddBelow
 exact ⟨n,fun i => (jm _).mono (h (Set.mem_range_self i))⟩
lemma zrT (h : ∀ n,zc x n):x= 0:=by
 ext i;exact (h (i+1)).coeff_eq_zero (by omega)
@[simp]
lemma zbd (n:ℤ):zc (0:R⸨X⸩) n:=by
 simp [zc]
lemma zfk (n:ℤ) (r:R):zc (single n r) n :=
 orderTop_single_le
lemma zCd (r:R):zc (C r) 0 :=
 zfk 0 r
lemma ziD:zc (1:R⸨X⸩) 0 :=
 zCd 1
lemma zc.add (hx:zc x n) (hy:zc y n) :
   zc (x+y) n :=
 le_trans (le_min hx hy) min_orderTop_le_orderTop_add
lemma zc.neg (hx:zc x n):zc (-x) n:=by
 rwa [zc,orderTop_neg]
lemma zc.sub (hx:zc x n) (hy:zc y n) :
   zc (x-y) n:=by
 rw [sub_eq_add_neg];exact hx.add hy.neg
lemma zc.mul (hx:zc x m) (hy:zc y n) :
   zc (x*y) (m+n):=by
 rw [zc,WithTop.coe_add]
 exact (add_le_add hx hy).trans orderTop_add_le_mul
lemma zc.pow (hx:zc x n) (k:ℕ) :
   zc (x ^ k) (k* n):=by
 induction k with
 | zero => simpa using (ziD (R:=R))
 | succ k ih =>
   rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
   exact ih.mul hx
lemma ziE {ι:Type*} {s:Finset ι} {f:ι→ R⸨X⸩}
   (h : ∀ i∈ s,zc (f i) n):zc (∑ i∈ s,f i) n :=
 Finset.sum_induction f (zc · n) (fun _ _ hx hy => hx.add hy) (zbd _) h
lemma zc.coeff_mul (hx:zc x m) (hy:zc y n) (i:ℤ) :
   (x*y).coeff i = ∑ j∈ Finset.Icc m (i-n),x.coeff j* y.coeff (i-j):=by
 let e:ℤ ↪ (ℤ × ℤ):=⟨fun j => (j,i-j),fun _ _ h => congrArg Prod.fst h⟩
 rw [HahnSeries.coeff_mul,Finset.sum_subset (s₂:=(Finset.Icc m (i-n)).map e),Finset.sum_map]
 · rfl
 · rintro ⟨j,k⟩ h
   obtain ⟨hj,hk,he⟩:=Finset.mem_antidiagonal.mp h
   have hk':=hy.le hk
   exact Finset.mem_map.mpr ⟨j,Finset.mem_Icc.mpr ⟨hx.le hj,by omega⟩,
     Prod.ext rfl (show i-j= k by omega)⟩
 · intro p hp h
   obtain ⟨j,-,rfl⟩:=Finset.mem_map.mp hp
   by_contra hn
   exact h (Finset.mem_antidiagonal.mpr
     ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn,add_sub_cancel ..⟩)
lemma zc.znu (hx:zc x m) (hy:zc y n) :
   (x*y).coeff (m+n)= x.coeff m* y.coeff n:=by
 simp [hx.coeff_mul hy]
@[simp]
lemma zoh (f:R⟦X⟧):zc (f:R⸨X⸩) 0 :=
 qu.mpr fun i hi => by rw [PowerSeries.coeff_coe,if_pos hi]
def zfP (x:R⸨X⸩):R⟦X⟧ :=
 PowerSeries.mk fun n => x.coeff n
@[simp]
lemma zhw (x:R⸨X⸩) (n:ℕ) :
   PowerSeries.coeff n (zfP x)= x.coeff n :=
 PowerSeries.coeff_mk ..
@[simp]
lemma zFr (x:R⸨X⸩) :
   PowerSeries.constantCoeff (zfP x)= x.coeff 0:=by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff,zhw,Nat.cast_zero]
@[simp]
lemma zGN (f:R⟦X⟧):zfP (f:R⸨X⸩)= f:=by
 ext i;rw [zhw,coeff_coe_powerSeries]
lemma zc.zxh (hx:zc x 0) :
   (zfP x:R⸨X⸩)= x:=by
 ext i;rw [PowerSeries.coeff_coe];split
 · exact (hx.coeff_eq_zero ‹_›).symm
 · rw [zhw,Int.natAbs_of_nonneg (by omega)]
lemma zvB :
   zc x 0↔ ∃ f:R⟦X⟧,(f:R⸨X⸩)= x :=
 ⟨fun h => ⟨_,h.zxh⟩,by rintro ⟨f,rfl⟩;exact zoh _⟩
lemma zc.zyT (hx:zc x 0) :
   ∃ f:R⟦X⟧,(f:R⸨X⸩)= x :=
 zvB.mp hx
lemma zcc :
   zc (single m 1* x) n↔ zc x (n-m):=by
 constructor
 · intro h
   have:=(zfk (-m) 1).mul h
   rw [← mul_assoc,single_mul_single,neg_add_cancel,one_mul,
       show single (0:ℤ) (1:R)= 1 from rfl,one_mul] at this
   exact this.mono (by omega)
 · intro h
   exact ((zfk _ _).mul h).mono (by omega)
lemma zc.zkQ (hx:zc x m) :
   ∃ f:R⟦X⟧,single m 1* (f:R⸨X⸩)= x:=by
 obtain ⟨f,h⟩:=(((zfk (-m) 1).mul hx).mono (m:=0) (by omega)).zyT
 exact ⟨f,by rw [h,← mul_assoc];simp⟩
def mkOfBound (a:ℤ→ R) (n:ℤ) (h : ∀ i < n,a i= 0):R⸨X⸩ :=
 ofSuppBddBelow a ⟨n,fun _ hi => le_of_not_gt fun h' => hi (h _ h')⟩
@[simp]
lemma zGC (a:ℤ→ R) (n:ℤ) (h) (i:ℤ) :
   (mkOfBound a n h).coeff i= a i:=rfl
variable (f:R →+* S)
private lemma zoi (hx:zc x m):zc (x.map f) m :=
 qu.mpr fun i hi =>
   show f (x.coeff i)= 0 by rw [hx.coeff_eq_zero hi,map_zero]
def mapHom (f:R →+* S):R⸨X⸩ →+* S⸨X⸩ where
 toFun x:=x.map f
 map_zero':=by ext;exact map_zero f
 map_add' x y:=by ext;exact map_add f _ _
 map_one':=by
   ext i
   change f ((1:R⸨X⸩).coeff i)= _
   simp [coeff_one,apply_ite f]
 map_mul' x y:=by
   have hx:=jm x
   have hy:=jm y
   ext i
   change f ((x*y).coeff i)= _
   rw [hx.coeff_mul hy,map_sum,(zoi f hx).coeff_mul (zoi f hy)]
   exact Finset.sum_congr rfl fun _ _ => map_mul f _ _
@[simp]
lemma znX (x:R⸨X⸩) (i:ℤ) :
   (mapHom f x).coeff i= f (x.coeff i):=rfl
@[simp]
lemma znI (i:ℤ) (r:R) :
   mapHom f (single i r)= single i (f r):=by
 ext;rw [znX,coeff_single,coeff_single];split <;> simp
lemma zDU (r:R):mapHom f (C r)= C (f r) :=
 znI ..
@[simp]
lemma mapHom_id (x:R⸨X⸩):mapHom (RingHom.id R) x= x:=rfl
variable {f}
lemma zuh (hf:Function.Injective f) :
   zc (mapHom f x) n↔ zc x n:=by
 simp [qu,map_eq_zero_iff f hf]
def mapAlgHom [Algebra T R] [Algebra T S] (φ:R →ₐ[T] S) :
   R⸨X⸩ →ₐ[T] S⸨X⸩ where
 __:=mapHom φ.toRingHom
 commutes' r:=(zDU _ (algebraMap T R r)).trans (congrArg C (φ.commutes r))
@[simp]
lemma mapAlgHom_apply [Algebra T R] [Algebra T S] (φ:R →ₐ[T] S) (x:R⸨X⸩) :
   mapAlgHom φ x= mapHom φ.toRingHom x:=rfl
def expand (e:ℕ+):R⸨X⸩ →ₐ[R] R⸨X⸩ :=
 embDomainAlgHom (.mulLeft (e:ℤ))
   (mul_right_injective₀ (by positivity:(e:ℤ)≠ 0))
   (fun _ _ => mul_le_mul_iff_right₀ (by positivity:0 < (e:ℤ)))
variable (e d:ℕ+)
@[simp]
lemma coeff_expand_mul (x:R⸨X⸩) (i:ℤ) :
   (expand e x).coeff ((e:ℤ)* i)= x.coeff i:=by
 unfold expand;exact embDomain_coeff
lemma coeff_expand_of_not_dvd (x:R⸨X⸩) {i:ℤ} (hi : ¬ (e:ℤ) ∣ i) :
   (expand e x).coeff i= 0:=by
 apply HahnSeries.embDomain_of_notMem_range
 rintro ⟨j,h⟩
 exact hi ⟨j,h.symm⟩
lemma coeff_expand (x:R⸨X⸩) (i:ℤ) :
   (expand e x).coeff i= if (e:ℤ) ∣ i then x.coeff (i / (e:ℤ)) else 0:=by
 split
 · rename_i h;obtain ⟨j,rfl⟩:=h
   rw [coeff_expand_mul,Int.mul_ediv_cancel_left _ (by positivity)]
 · exact coeff_expand_of_not_dvd e x ‹_›
@[simp]
lemma zHj (i:ℤ) (r:R) :
   expand e (single i r)= single ((e:ℤ)*i) r :=
 embDomain_single
lemma expand_injective:Function.Injective (expand (R:=R) e) :=
 embDomain_injective
lemma zxD (x:R⸨X⸩) :
   (expand e x).orderTop= WithTop.map ((e:ℤ) * ·) x.orderTop :=
 orderTop_embDomain
lemma order_expand (x:R⸨X⸩) :
   (expand e x).order= (e:ℤ)* x.order:=by
 by_cases hx:x= 0
 · simp [hx]
 have hx':=(map_ne_zero_iff _ (expand_injective e)).mpr hx
 apply WithTop.coe_injective
 rw [order_eq_orderTop_of_ne_zero hx',zxD,← order_eq_orderTop_of_ne_zero hx,
     WithTop.map_coe]
lemma zug :
   zc (expand e x) ((e:ℤ)*n)↔ zc x n:=by
 by_cases hx:x= 0
 · simp [hx]
 have hx':=(map_ne_zero_iff _ (expand_injective e)).mpr hx
 rw [jZ hx',jZ hx,order_expand,
   mul_le_mul_iff_right₀ (by positivity:0 < (e:ℤ))]
lemma zc.expand (hx:zc x n) :
   zc (expand e x) ((e:ℤ)*n) :=
 (zug _).mpr hx
@[simp]
lemma expand_one (x:R⸨X⸩):expand 1 x= x:=by
 ext;simp [coeff_expand]
lemma zCc (g:R⟦X⟧) :
   expand e (g:R⸨X⸩)= PowerSeries.expand e e.pos.ne' g:=by
 ext i
 by_cases hi:i < 0
 · rw [PowerSeries.coeff_coe,if_pos hi]
   exact ((zoh g).expand e).coeff_eq_zero (by simpa)
 obtain ⟨j,rfl⟩:=Int.eq_ofNat_of_zero_le (not_lt.mp hi)
 rw [coeff_expand,← Int.natCast_ediv,coeff_coe_powerSeries,coeff_coe_powerSeries,
     PowerSeries.coeff_expand]
 simp only [Int.natCast_dvd_natCast]
def contract (e:ℕ+) (x:R⸨X⸩):R⸨X⸩ :=
 mkOfBound (fun i => x.coeff ((e:ℤ)*i)) (min 0 x.order) (by
   intro i hi
   obtain ⟨hi0,hix⟩:=lt_min_iff.mp hi
   apply coeff_eq_zero_of_lt_order
   have he:1≤ (e:ℤ):=by have:=e.pos;omega
   exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_right he hi0.le) hix)
@[simp]
lemma coeff_contract (x:R⸨X⸩) (i:ℤ) :
   (contract e x).coeff i= x.coeff ((e:ℤ)*i):=rfl
@[simp]
lemma contract_expand (x:R⸨X⸩):contract e (expand e x)= x:=by
 ext;rw [coeff_contract,coeff_expand_mul]
namespace ziV
def aux (u:Rˣ) (x:R⸨X⸩):R⸨X⸩ :=
 mkOfBound (fun i => ↑(u ^ i)* x.coeff i) x.order
   (fun _ h => by rw [coeff_eq_zero_of_lt_order h,mul_zero])
lemma zbK (u:Rˣ) (x:R⸨X⸩) (i:ℤ) :
   (aux u x).coeff i = ↑(u ^ i)* x.coeff i:=rfl
lemma ziC (u:Rˣ) (hx:zc x n) :
   zc (aux u x) n :=
 qu.mpr fun _ h => by rw [zbK,hx.coeff_eq_zero h,mul_zero]
lemma zrg (u:Rˣ) (r:R):aux u (C r)= C r:=by
 ext i;rw [zbK,C_apply,coeff_single]
 split <;> simp [*]
end ziV
open ziV in
def rescale (u:Rˣ):R⸨X⸩ →ₐ[R] R⸨X⸩ where
 toFun:=aux u
 map_zero':=by ext;rw [zbK,coeff_zero,mul_zero]
 map_one':=zrg u 1
 map_add' _ _:=by ext;simp only [coeff_add,zbK,mul_add]
 commutes':=zrg u
 map_mul' x y:=by
   have hx:=jm x
   have hy:=jm y
   ext i
   rw [zbK,hx.coeff_mul hy,(ziC u hx).coeff_mul (ziC u hy),
     Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [zbK,zbK,mul_mul_mul_comm _ (x.coeff j),← Units.val_mul,
     ← zpow_add,add_sub_cancel]
variable (u v:Rˣ)
@[simp]
lemma coeff_rescale (x:R⸨X⸩) (i:ℤ) :
   (rescale u x).coeff i = ↑(u ^ i)* x.coeff i:=rfl
@[simp]
lemma zyx (i:ℤ) (r:R) :
   rescale u (single i r)= single i (↑(u ^ i)* r):=by
 ext;rw [coeff_rescale,coeff_single,coeff_single]
 split <;> simp [*]
@[simp]
lemma zFH:zc (rescale u x) n↔ zc x n:=by
 simp only [qu,coeff_rescale,Units.mul_right_eq_zero]
lemma zc.rescale (hx:zc x n):zc (rescale u x) n :=
 ziV.ziC u hx
@[simp]
lemma rescale_one (x:R⸨X⸩):rescale 1 x= x:=by
 ext;simp
lemma rescale_mul (x:R⸨X⸩) :
   rescale (u*v) x= rescale u (rescale v x):=by
 ext;simp [mul_zpow,mul_assoc]
def zfK (u:Rˣ):R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
 __:=rescale u
 invFun:=rescale u⁻¹
 left_inv x:=by change rescale u⁻¹ (rescale u x)= x;simp [← rescale_mul]
 right_inv x:=by change rescale u (rescale u⁻¹ x)= x;simp [← rescale_mul]
@[simp]
lemma zGa (x:R⸨X⸩) :
   zfK u x= rescale u x:=rfl
@[simp]
lemma zGk:(zfK u).symm= zfK u⁻¹ :=
 AlgEquiv.ext fun _ => rfl
lemma rescale_injective:Function.Injective (rescale u) :=
 (zfK u).injective
end LaurentSeries
end
end
end
section
section
noncomputable section
namespace Ztv.zoz.zqB
open PowerSeries Function
open scoped LaurentSeries
private lemma mulAux {S:Type*} [CommRing S] (a x b y s:S) :
   (a+s*x)*(b+s*y)= a*b+ s*(a*y+ x*(b+s*y)):=by ring
lemma zmc {k R:Type*} [CommRing k] [CommRing R] (i:k →+* R)
   (r:R →+* k) (hri : ∀ a,r (i a)= a)
   {t:R} (ht:IsLeftRegular t) (hr : ∀ x,r x= 0↔ t ∣ x) :
   ∃ f:R →+* k⟦X⟧,(∀ a,f (i a)= C a)∧ (∀ x,constantCoeff (f x)= r x)∧ f t= X:=by
 have h (x:R) : ∃ y,x= i (r x)+ t* y:=by
   obtain ⟨y,hy⟩:=(hr (x - i (r x))).mp (by rw [map_sub,hri,sub_self])
   exact ⟨y,by rw [← hy,add_sub_cancel]⟩
 have decomp (x:R) : ∃ a y,x= i a+ t* y:=⟨r x,h x⟩
 choose D hD using h
 let f (x:R):=mk fun n => r (D^[n] x)
 have cc (x:R):constantCoeff (f x)= r x :=
   by rw [← coeff_zero_eq_constantCoeff,coeff_mk,iterate_zero_apply]
 have step (a:k) (x:R):f (i a+ t* x)= C a+ X* f x:=by
   have rt:r (i a+ t* x)= a :=
     by rw [map_add,hri,(hr _).mpr (dvd_mul_right t x),add_zero]
   have d:x= D (i a+ t* x):=by
     have:=hD (i a+ t* x)
     rw [rt] at this
     exact ht (add_left_cancel this)
   ext (_ | n)
   · simp [coeff_zero_eq_constantCoeff,cc,rt]
   · rw [coeff_mk,iterate_succ_apply,← d,map_add,coeff_succ_X_mul,coeff_mk,coeff_C,
         if_neg (Nat.succ_ne_zero n),zero_add]
 have add (x y:R):f (x+y)= f x+ f y:=by
   ext n;rw [map_add]
   induction n generalizing x y with
   | zero => rw [coeff_zero_eq_constantCoeff,cc,cc,cc,map_add]
   | succ n ih =>
     obtain ⟨a,x,rfl⟩:=decomp x
     obtain ⟨b,y,rfl⟩:=decomp y
     rw [add_add_add_comm,← map_add,← mul_add,step,step,step]
     simpa only [map_add,coeff_succ_X_mul,coeff_C,if_neg (Nat.succ_ne_zero n),zero_add]
       using ih x y
 have zero:f 0= 0:=by simpa using add 0 0
 have const (a:k):f (i a)= C a:=by simpa [zero] using step a 0
 have one:f 1= 1:=by simpa using const 1
 have mul (x y:R):f (x*y)= f x* f y:=by
   ext n
   induction n generalizing x y with
   | zero => rw [coeff_zero_eq_constantCoeff,map_mul,cc,cc,cc,map_mul]
   | succ n ih =>
     obtain ⟨a,x,rfl⟩:=decomp x
     obtain ⟨b,y,rfl⟩:=decomp y
     rw [step,step,mulAux,mulAux (C a),← map_mul,step,map_mul]
     rw [map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,add,map_add,map_add,
         ih,ih,const,step]
 refine ⟨{ toFun:=f,map_zero':=zero,map_one':=one,map_add':=add,
           map_mul':=mul},const,cc,?_⟩
 change f t= X
 simpa [one] using step 0 1
variable {K:Type*} [Field K] [CharZero K] [IsAlgClosed K]
lemma zwp {u:K⟦X⟧} (hu:IsUnit u) {n:ℕ} (hn:0 < n) :
   ∃ v,IsUnit v∧ v ^ n= u:=by
 obtain ⟨a,ha⟩:=IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
 have ha':a≠ 0:=by
   rintro rfl
   exact (hu.map constantCoeff).ne_zero (ha.symm.trans (zero_pow hn.ne'))
 obtain ⟨v,hv,h'⟩:=HenselianRing.is_henselian (I:=Ideal.span {X})
   _ (Polynomial.monic_X_pow_sub_C u hn.ne') (C a)
   (by simp [Ideal.mem_span_singleton,X_dvd_iff,ha])
   (by
     apply IsUnit.map
     rw [isUnit_iff_constantCoeff,map_sub,Polynomial.derivative_X_pow]
     simp [ha',hn.ne'])
 rw [Ideal.mem_span_singleton,X_dvd_iff,map_sub,sub_eq_zero,constantCoeff_C] at h'
 exact ⟨v,by rw [isUnit_iff_constantCoeff,h'];exact ha'.isUnit,
   by simpa [Polynomial.IsRoot,sub_eq_zero] using hv⟩
open IsDiscreteValuationRing IsLocalRing in
lemma ztx {D:Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
   (i:K →+* D) (r:D →+* K) (hri : ∀ a,r (i a)= a)
   {x:D} (hx0:x≠ 0) (hx:r x= 0) :
   ∃ (e:ℕ+) (g:D →+* K⟦X⟧),Injective g∧ (∀ a,g (i a)= C a)∧ g x= X ^ (e:ℕ):=by
 have hk:=ker_eq_maximalIdeal r (fun a => ⟨_,hri a⟩)
 obtain ⟨t,ht⟩:=exists_irreducible D
 obtain ⟨f,hf, -,hft⟩:=zmc i r hri (t:=t)
   (mul_right_injective₀ ht.ne_zero)
   (fun _ => by rw [← RingHom.mem_ker,hk,ht.maximalIdeal_eq,Ideal.mem_span_singleton])
 obtain ⟨e,u,he⟩:=eq_unit_mul_pow_irreducible hx0 ht
 have he0:0 < e:=Nat.pos_of_ne_zero (by
   rintro rfl;rw [he,pow_zero,mul_one] at hx
   exact (u.isUnit.map r).ne_zero hx)
 obtain ⟨v,hv,hve⟩:=zwp (u.isUnit.map f) he0
 obtain ⟨g,hg, -,hgX⟩:=zmc C constantCoeff constantCoeff_C (t:=v* X)
   (mul_right_injective₀ (mul_ne_zero hv.ne_zero X_ne_zero))
   (fun _ => by rw [← Ideal.mem_span_singleton,Ideal.span_singleton_mul_left_unit hv,
     Ideal.mem_span_singleton,X_dvd_iff])
 have h:g.comp f x= X ^ e:=by
   rw [he,RingHom.comp_apply,map_mul f,map_pow,hft,← hve,← mul_pow,map_pow,hgX]
 refine ⟨⟨e,he0⟩,g.comp f,?_,fun a => by rw [RingHom.comp_apply,hf,hg],h⟩
 rw [RingHom.injective_iff_ker_eq_bot]
 by_contra hn
 have hkm:=eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)
 rw [← RingHom.mem_ker,hk,← hkm,RingHom.mem_ker,h] at hx
 exact pow_ne_zero e X_ne_zero hx
set_option synthInstance.maxHeartbeats 300000 in
omit [CharZero K] in
lemma zyW {R:Type*} [CommRing R] (B:Type*) [CommRing B] [Algebra R B]
   [Algebra.IsIntegral R B] (h:Injective (algebraMap R B)) (f:R →+* K) :
   ∃ g:B →+* K,∀ x,g (algebraMap R B x)= f x:=by
 let P:=RingHom.ker f
 have:P.IsPrime:=RingHom.ker_isPrime f
 obtain ⟨Q, -,hQ,hQP⟩:=P.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) (by
   change RingHom.ker _≤ _
   rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
   exact bot_le)
 have:Q.LiesOver P:=⟨hQP.symm⟩
 let:Algebra (R ⧸ P) K:=f.kerLift.toAlgebra
 have:Module.IsTorsionFree (R ⧸ P) K :=
   Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
 let g:(B ⧸ Q) →ₐ[R ⧸ P] K:=IsAlgClosed.lift
 exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q),fun x => g.commutes (Ideal.Quotient.mk P x)⟩
lemma zCA {R S:Type*} [CommRing R] [CommRing S] (f g:R⟦X⟧ →+* S⟦X⟧)
   (hC : ∀ a,f (C a)= g (C a)) (hX:f X= g X) (hg:X ∣ g X)
   (x:R⟦X⟧):f x= g x:=by
 have h (n:ℕ):X ^ n ∣ f x - g x:=by
   induction n generalizing x with
   | zero => rw [pow_zero];exact one_dvd _
   | succ n ih =>
     let a:=constantCoeff x
     obtain ⟨y,hy⟩:X ∣ x - C a:=X_dvd_iff.mpr (by simp [a])
     rw [pow_succ',sub_eq_iff_eq_add.mp hy,map_add,map_add,hC,add_sub_add_right_eq_sub,
         map_mul,map_mul,hX,← mul_sub]
     exact mul_dvd_mul hg (ih y)
 ext n
 have:=X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _)
 rwa [map_sub,sub_eq_zero] at this
lemma zse (B:Type*) [CommRing B] [IsDedekindDomain B]
   [Algebra K⟦X⟧ B] [Algebra.IsIntegral K⟦X⟧ B] (hi:Injective (algebraMap K⟦X⟧ B)) :
   ∃ (e:ℕ+) (f:B →+* K⟦X⟧),Injective f ∧
     ∀ x,f (algebraMap K⟦X⟧ B x)= expand e e.pos.ne' x:=by
 let i:=algebraMap K⟦X⟧ B
 obtain ⟨r,hr⟩:=zyW B hi constantCoeff
 let P:=RingHom.ker r
 have:P.IsPrime:=RingHom.ker_isPrime _
 have hx0:i X≠ 0:=(map_ne_zero_iff i hi).mpr X_ne_zero
 have hx:r (i X)= 0:=(hr X).trans constantCoeff_X
 have hp:P≠ ⊥ := by
   intro h
   have:i X∈ P:=hx
   rw [h] at this;exact hx0 this
 let D:=Localization.AtPrime P
 have:=IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
 let j:=algebraMap B D
 have hj:Injective j:=IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
 let s:D →+* K:=IsLocalization.lift (g:=r)
   (fun y:P.primeCompl => isUnit_iff_ne_zero.mpr y.2)
 have hs (y):s (j y)= r y:=IsLocalization.lift_eq _ _
 obtain ⟨e,g,hg,hC,hX⟩:=ztx (j.comp (i.comp C)) s
   (fun a => (hs _).trans ((hr _).trans (constantCoeff_C a)))
   ((map_ne_zero_iff j hj).mpr hx0) ((hs _).trans hx)
 refine ⟨e,g.comp j,hg.comp hj,zCA ((g.comp j).comp i)
   (expand e e.pos.ne').toRingHom (fun a => (hC a).trans (expand_C ..).symm)
   (hX.trans (expand_X ..).symm) ?_⟩
 rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,expand_X]
 exact dvd_pow_self _ e.pos.ne'
lemma zuJ (K L:Type*) [Field K] [CharZero K] [IsAlgClosed K]
   [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L] :
   ∃ (e:ℕ+) (φ:L →+* K⸨X⸩),φ.comp (algebraMap K⸨X⸩ L) =
     (LaurentSeries.expand e).toRingHom:=by
 let i:=algebraMap K⟦X⟧ K⸨X⸩
 let j:=algebraMap K⸨X⸩ L
 let:Algebra K⟦X⟧ L:=(j.comp i).toAlgebra
 have:IsScalarTower K⟦X⟧ K⸨X⸩ L := .of_algebraMap_eq fun _ => rfl
 have hi:Injective i:=IsFractionRing.injective ..
 let B:=integralClosure K⟦X⟧ L
 have:=IsIntegralClosure.isDedekindDomain K⟦X⟧ K⸨X⸩ L B
 have:=IsIntegralClosure.isFractionRing_of_finite_extension K⟦X⟧ K⸨X⸩ L B
 have hb:Injective (algebraMap K⟦X⟧ B) :=
   fun _ _ h => hi (j.injective (congrArg (algebraMap B L) h))
 obtain ⟨e,g,hg,h⟩:=zse B hb
 have hg':Injective (i.comp g):=hi.comp hg
 refine ⟨e,IsFractionRing.lift hg',IsLocalization.ringHom_ext
   (nonZeroDivisors K⟦X⟧) (RingHom.ext fun x => ?_)⟩
 change (IsFractionRing.lift hg') (algebraMap B L (algebraMap K⟦X⟧ B x))= _
 rw [IsFractionRing.lift_algebraMap,RingHom.comp_apply,h]
 exact (LaurentSeries.zCc e x).symm
lemma splits (P:Polynomial K⸨X⸩) :
   ∃ e:ℕ+,(P.map (LaurentSeries.expand e).toRingHom).Splits:=by
 obtain ⟨e,φ,h⟩:=zuJ K P.SplittingField
 exact ⟨e,by rw [← h,← Polynomial.map_map];exact (Polynomial.SplittingField.splits P).map φ⟩
open Polynomial
open scoped TensorProduct
private lemma zDG {k B:Type*} [Field k] [CommRing B] [Algebra k B]
   [Module.Finite k B] [Algebra.FormallyUnramified k B]
   {s:Set B} (hs:Algebra.adjoin k s = ⊤) {P:Polynomial k}
   (hp:P≠ 0) (hsplit:P.Splits) (h : ∀ x∈ s,aeval x P= 0) :
   ∃ n:ℕ,Nonempty (B ≃ₐ[k] (Fin n→ k)):=by
 have:=Algebra.FormallyUnramified.isReduced_of_field k B
 have:IsArtinianRing B:=isArtinian_of_tower k inferInstance
 have surj (i:MaximalSpectrum B):Surjective (algebraMap k (B ⧸ i.asIdeal)):=by
   let q:=Ideal.Quotient.mkₐ k i.asIdeal
   have hc:Algebra.adjoin k s≤ (⊥ : Subalgebra k (B ⧸ i.asIdeal)).comap q:=by
     rw [Algebra.adjoin_le_iff]
     intro x hx
     change q x∈ (algebraMap k _).range
     apply hsplit.mem_range_of_isRoot hp
     rw [IsRoot,eval_map_algebraMap,aeval_algHom_apply,h x hx,map_zero]
   rw [hs] at hc
   intro y
   obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
   exact hc (Algebra.mem_top (x:=x))
 obtain ⟨n,⟨e⟩⟩:=Finite.exists_equiv_fin (MaximalSpectrum B)
 let g (i:MaximalSpectrum B) :=
   (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ i.asIdeal))
     ⟨(algebraMap k _).injective,surj i⟩).symm
 exact ⟨n,⟨((IsArtinianRing.equivPi B).restrictScalars k).trans <|
   (AlgEquiv.piCongrRight g).trans (AlgEquiv.piCongrLeft' k (fun _ => k) e)⟩⟩
lemma zzB {R:Type*} [CommRing R] (A:Type*) [CommRing A] [Algebra R A]
   [Module.Finite R A] [Algebra.FormallyUnramified R A] (f:R →+* K⸨X⸩) :
   ∃ e:ℕ+,
     letI:=((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
     ∃ n:ℕ,Nonempty ((K⸨X⸩ ⊗[R] A) ≃ₐ[K⸨X⸩] (Fin n→ K⸨X⸩)):=by
 obtain ⟨s,hs⟩:=Algebra.FiniteType.out (R:=R) (A:=A)
 have:Nontrivial R:=f.domain_nontrivial
 choose p hp hr using fun x:A => Algebra.IsIntegral.isIntegral (R:=R) x
 let P := ∏ x∈ s,p x
 have hm:P.Monic:=monic_prod_of_monic _ _ (fun x _ => hp x)
 obtain ⟨e,he⟩:=splits (P.map f)
 refine ⟨e,?_⟩
 let:=((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
 rw [map_map] at he
 change (P.map (algebraMap R K⸨X⸩)).Splits at he
 refine zDG (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs)
   (hm.map _).ne_zero he ?_
 rintro _ ⟨x,hx,rfl⟩
 change aeval (Algebra.TensorProduct.includeRight (A:=K⸨X⸩) (R:=R) x) _ = 0
 rw [aeval_map_algebraMap,aeval_algHom_apply]
 have h:aeval x P= 0:=by
   unfold P;rw [map_prod]
   exact Finset.prod_eq_zero hx (hr x)
 rw [h,map_zero]
end Ztv.zoz.zqB
end
end
end
section
section
noncomputable section
namespace Ztv.ze
open LaurentSeries HahnSeries
open Polynomial hiding C expand
variable {k K F:Type} [Field k] [Field K] [Field F]
namespace Line
def coord (x:Option K) (e:ℕ+):K⸨X⸩ :=
 match x with
 | none => single (-(e:ℤ)) 1
 | some y => C y+ single (e:ℤ) 1
variable (x:Option K) (e:ℕ+)
@[simp] lemma zpj :
   coord (none:Option K) e= single (-(e:ℤ)) 1:=rfl
@[simp] lemma zIn (y:K) :
   coord (some y) e= C y+ single (e:ℤ) 1:=rfl
lemma zob (d:ℕ+) :
   expand d (coord x e)= coord x (d*e):=by
 cases x <;> simp
lemma zAv (f:K →+* F) :
   mapHom f (coord x e)= coord (x.map f) e:=by
 cases x <;> simp
lemma zzz (u:Kˣ) (hu:u ^ (e:ℕ)= 1) :
   rescale u (coord x e)= coord x e:=by
 cases x <;> simp [hu]
lemma zlI (f:K[X]) (n:ℤ) :
   f.eval₂ C (single n 1) =
     ∑ i∈ Finset.range (f.natDegree+ 1),single ((i:ℤ)*n) (f.coeff i):=by
 simp [eval₂_eq_sum_range,single_pow,C_apply,single_mul_single]
lemma zhi (f:K[X]) {n:ℤ} (hn:n≠ 0) (m:ℕ) :
   (f.eval₂ C (single n 1)).coeff ((m:ℤ)*n)= f.coeff m:=by
 rw [zlI]
 simp [coeff_single,mul_left_inj' hn]
 exact fun h => (coeff_eq_zero_of_natDegree_lt h).symm
lemma zkq (f:K[X]) {n j:ℤ} (h : ∀ m:ℕ,j≠ (m:ℤ)*n) :
   (f.eval₂ C (single n 1)).coeff j= 0:=by
 simp [zlI,h]
lemma zkA {f:K[X]} (hf:f≠ 0) {n:ℤ} (hn:n≠ 0) :
   f.eval₂ C (single n 1)≠ 0:=by
 intro h
 exact hf (Polynomial.ext fun m => by rw [← zhi f hn m,h];simp)
variable (ι:k →+* K)
lemma zht (f:k[X]) (y:K) :
   f.eval₂ (C.comp ι) (coord (some y) e) =
     (taylor y (f.map ι)).eval₂ C (single (e:ℤ) 1):=by
 rw [← eval₂_map,taylor_apply,eval₂_comp]
 simp [add_comm]
lemma zdk {f:k[X]} (hf:f≠ 0) :
   f.eval₂ (C.comp ι) (coord x e)≠ 0:=by
 have hf':=Polynomial.map_ne_zero (f:=ι) hf
 cases x with
 | none => rw [← eval₂_map];exact zkA hf' (neg_ne_zero.mpr (by positivity))
 | some y =>
   rw [zht]
   exact zkA (mt (taylor_eq_zero _ _).mp hf') (by positivity)
end Line
namespace Line
variable (L:Line k) (ι:k →+* K) (x:Option K) (e:ℕ+)
def subst:Sol ((C:K →+* K⸨X⸩).comp ι) L.R :=
 L.eval _ _ (zdk x e ι L.ne).isUnit
@[simp] lemma zqS:L.subst ι x e L.t= coord x e:=L.zas ..
lemma zaG (f:k[X]) :
   L.subst ι x e (algebraMap k[X] L.R f) =
     f.eval₂ (C.comp ι) (coord x e):=by
 rw [L.jo,zqS]
lemma zhW:Function.Injective (L.subst ι x e):=by
 change Function.Injective (L.subst ι x e).toRingHom
 rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers L.d)]
 intro f g
 constructor
 · exact congrArg _
 · contrapose!
   intro h
   rw [← sub_ne_zero,← map_sub,← map_sub,Sol.coe_toRingHom,zaG]
   exact zdk _ _ _ (sub_ne_zero.mpr fun he => h (congrArg _ he))
lemma expand_subst (d:ℕ+) (r:L.R) :
   expand d (L.subst ι x e r)= L.subst ι x (d*e) r:=by
 have h:(expand d).toRingHom.comp (L.subst ι x e).toRingHom =
     (L.subst ι x (d*e)).toRingHom :=
   L.hom_ext (by simp) (by simp [zob])
 exact DFunLike.congr_fun h r
variable (f:k[X])
lemma zhH (y:K) (n:ℕ) :
   (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff ((n:ℤ)* e) =
     (taylor y (f.map ι)).coeff n:=by
 rw [zaG,zht,zhi _ (by positivity)]
lemma zla (y:K) {i:ℤ} (hi : ∀ n:ℕ,i≠ (n:ℤ)* e) :
   (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff i= 0:=by
 rw [zaG,zht,zkq _ hi]
lemma zhG (n:ℕ) :
   (L.subst ι none e (algebraMap k[X] L.R f)).coeff (-(n:ℤ)* e)= ι (f.coeff n):=by
 rw [zaG,zpj,← eval₂_map,neg_mul,← mul_neg,
   zhi _ (neg_ne_zero.mpr (by positivity)),coeff_map]
lemma zkZ {i:ℤ} (hi : ∀ n:ℕ,i≠ -(n:ℤ)* e) :
   (L.subst ι none e (algebraMap k[X] L.R f)).coeff i= 0:=by
 rw [zaG,zpj,← eval₂_map]
 exact zkq _ (by simpa only [mul_neg,neg_mul] using hi)
lemma zch :
   L.subst ι x e (algebraMap k[X] L.R f)= 0↔ f= 0:=by
 simp [(L.zhW ι x e).eq_iff' (map_zero _),L.injective.eq_iff' (map_zero _)]
lemma znk {s:K⸨X⸩} {j:ℤ} (h:s.coeff j≠ 0)
   (h' : ∀ i < j,s.coeff i= 0) :
   s.order= j :=
 le_antisymm ((jm s).le h) <|
   (jZ (by rintro rfl;simp at h)).mp (qu.mpr h')
lemma zaZ (y:K) :
   (L.subst ι (some y) e (algebraMap k[X] L.R f)).order =
     (rootMultiplicity y (f.map ι):ℤ)* e:=by
 by_cases hf:f= 0
 · simp [hf]
 rw [rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
 apply znk
 · rw [zhH]
   exact trailingCoeff_nonzero_iff_nonzero.mpr
     (mt (taylor_eq_zero _ _).mp (Polynomial.map_ne_zero hf))
 · intro i hi
   by_cases he : ∃ n:ℕ,i= (n:ℤ)* e
   · obtain ⟨n,rfl⟩:=he
     rw [zhH]
     exact coeff_eq_zero_of_lt_natTrailingDegree <|
       Int.ofNat_lt.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
   · exact L.zla ι e f y (not_exists.mp he)
lemma zfe :
   (L.subst ι none e (algebraMap k[X] L.R f)).order =
     -(f.natDegree:ℤ)* e:=by
 by_cases hf:f= 0
 · simp [hf]
 apply znk
 · rw [zhG]
   exact (_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hf)
 · intro i hi
   by_cases he : ∃ n:ℕ,i = -(n:ℤ)* e
   · obtain ⟨n,rfl⟩:=he
     rw [zhG,coeff_eq_zero_of_natDegree_lt,map_zero]
     exact Int.ofNat_lt.mp <| neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
   · exact L.zkZ ι e f (not_exists.mp he)
lemma zuj (y:K) :
   zc (L.subst ι (some y) e (algebraMap k[X] L.R f)) 0 :=
 (jm _).mono (by rw [zaZ];positivity)
lemma zkr (n:ℤ) :
   zc (L.subst ι none e (algebraMap k[X] L.R f)) (-n* e) ↔
     algebraMap k[X] L.R f∈ L.Bdd n:=by
 by_cases hf:f= 0
 · simp [hf,zbd]
 rw [jZ (mt (L.zch ι none e f).mp hf),
   zfe,jM,imp_iff_right hf,
   mul_le_mul_iff_left₀ (by positivity),neg_le_neg_iff]
lemma zui {r:L.R} {n:ℤ} (h:r∈ L.Bdd n) :
   zc (L.subst ι none e r) (-n* e):=by
 obtain ⟨_,_,rfl⟩:=L.zap.mp h
 exact (L.zkr ..).mpr h
lemma zuq {r:L.R} (hd:(L.d.map ι).Splits)
   (h : ∀ y:K,L.d.eval₂ ι y= 0 → ∃ e:ℕ+,zc (L.subst ι (some y) e r) 0) :
   ∃ f:k[X],algebraMap k[X] L.R f= r:=by
 classical
 by_cases hr:r= 0
 · exact ⟨0,by simp [hr]⟩
 obtain ⟨n,f,hf⟩:=IsLocalization.Away.surj L.d r
 rw [← _root_.map_pow] at hf
 suffices L.d^n ∣ f by
   obtain ⟨g,rfl⟩:=this
   rw [_root_.map_mul,_root_.map_pow,mul_comm] at hf
   exact ⟨g,(mul_left_cancel₀ (pow_ne_zero _ L.zaP.ne_zero) hf).symm⟩
 have hn:=pow_ne_zero n L.ne
 have hn':=Polynomial.map_ne_zero (f:=ι) hn
 rw [← Polynomial.map_dvd_map' ι]
 apply Splits.dvd_of_roots_le_roots (by rw [Polynomial.map_pow];exact hd.pow _) hn'
 rw [Multiset.le_iff_count]
 intro y
 rw [count_roots,count_roots]
 by_cases hy:L.d.eval₂ ι y= 0
 · obtain ⟨e,he⟩:=h y hy
   rw [← Int.ofNat_le,← mul_le_mul_iff_left₀ (show 0 < (e:ℤ) by positivity),
     ← L.zaZ,← L.zaZ,← hf,_root_.map_mul]
   have hr':L.subst ι (some y) e r≠ 0:=by
     rw [← map_zero (L.subst ..)]
     exact (L.zhW ..).ne hr
   rw [order_mul hr' (mt (L.zch ..).mp hn)]
   exact le_add_of_nonneg_left ((jZ hr').mp he)
 · refine le_trans (not_lt.mp (mt (rootMultiplicity_pos hn').mp ?_)) (Nat.zero_le _)
   rw [IsRoot,eval_map,eval₂_pow]
   exact pow_ne_zero _ hy
end Line
namespace Cover
variable {L:Line k} (A:Cover L)
 (ι:k →+* K) (x:Option K) (e:ℕ+)
def chi (a:A) (i:ℕ):k[X] :=
 L.poly ((A.charpoly a).coeff (A.deg - i))
abbrev Branch :=
 A.Fiber (C.comp ι) (Line.coord x e)
def zs:Prop :=
 Fintype.card (A.Branch ι x e)= A.deg
def zoE :
   A.Branch ι x e ≃ Sol (L.subst ι x e).toRingHom A :=
 A.fiberEquiv _ (Line.zdk x e ι L.ne).isUnit
open scoped TensorProduct in
lemma jl [CharZero K] [IsAlgClosed K] :
   ∃ e,A.zs ι x e:=by
 obtain ⟨e,h⟩:=zoz.zqB.zzB A (L.subst ι x 1).toRingHom
 have E:(expand e).toRingHom.comp (L.subst ι x 1).toRingHom =
     (L.subst ι x e).toRingHom :=
   DFunLike.ext _ _ fun r => (L.expand_subst _ _ _ _ _).trans (by simp)
 rw [E] at h
 refine ⟨e,?_⟩
 let:=(L.subst ι x e).toRingHom.toAlgebra
 have:Algebra.IsFiniteSplit K⸨X⸩ (K⸨X⸩ ⊗[L.R] A):=⟨h⟩
 let:=Fintype.ofEquiv _ (A.zoE ι x e)
 rw [zs,Fintype.card_congr (A.zoE ι x e)]
 exact Sol.zkY
variable {A ι x e}
lemma zs.card (h:A.zs ι x e) :
   Fintype.card (A.Branch ι x e)= A.deg:=h
lemma zs.qz (h:A.zs ι x e) :
   A.zi (fun p:A.Branch ι x e => p) :=
 zlk (Line.zdk x e ι L.ne) h
lemma zi.zEI {I:Type} [Fintype I] {b:I→ A.Branch ι x e}
   (h:A.zi b):A.zs ι x e:=by
 rw [zs,← Fintype.card_congr (Equiv.ofBijective b h.bijective)]
 exact h.card
lemma zs.charpoly (h:A.zs ι x e) (a:A) :
   (A.charpoly a).map (L.subst ι x e).toRingHom =
     ∏ p:A.Branch ι x e,(X - Polynomial.C (p.val a)) :=
 h.qz.charpoly a
namespace Branch
variable (p:A.Branch ι x e)
lemma t:p.val A.t= Line.coord x e:=p.property
lemma algebraMap_apply (r:L.R) :
   p.val (algebraMap L.R A r)= L.subst ι x e r :=
 A.zwr p _ r
lemma poly (f:k[X]) :
   p.val (algebraMap k[X] A f)= f.eval₂ (C.comp ι) (Line.coord x e):=by
 rw [IsScalarTower.algebraMap_apply k[X] L.R A,p.algebraMap_apply,Line.zaG]
lemma smul (r:L.R) (a:A) :
   p.val (r • a)= L.subst ι x e r* p.val a:=by
 rw [Algebra.smul_def,map_mul,algebraMap_apply]
lemma ext {p q:A.Branch ι x e} (h : ∀ a,p.val a= q.val a):p= q :=
 Subtype.ext (DFunLike.ext _ _ h)
def map (f:K →+* F):A.Branch (f.comp ι) (x.map f) e :=
 ⟨⟨(mapHom f).comp p.val.toRingHom,by simp⟩,
   show mapHom f (p.val A.t)= _ by rw [p.t,Line.zAv]⟩
@[simp] lemma map_apply (f:K →+* F) (a:A) :
   (p.map f).val a= mapHom f (p.val a):=rfl
def expand (d:ℕ+):A.Branch ι x (d*e) :=
 ⟨⟨(LaurentSeries.expand d).toRingHom.comp p.val.toRingHom,by simp⟩,
   show LaurentSeries.expand d (p.val A.t)= _ by rw [p.t,Line.zob]⟩
@[simp] lemma expand_apply (d:ℕ+) (a:A) :
   (p.expand d).val a= LaurentSeries.expand d (p.val a):=rfl
lemma expand_injective (d:ℕ+) :
   Function.Injective (fun p:A.Branch ι x e => p.expand d):=fun _ _ h =>
 ext fun a => LaurentSeries.expand_injective d
   (DFunLike.congr_fun (congrArg Subtype.val h) a)
def rescale (u:Kˣ) (hu:u ^ (e:ℕ)= 1):A.Branch ι x e :=
 ⟨⟨(LaurentSeries.rescale u).toRingHom.comp p.val.toRingHom,by simp⟩,
   show LaurentSeries.rescale u (p.val A.t)= _ by rw [p.t,Line.zzz _ _ u hu]⟩
@[simp] lemma zHs (u:Kˣ) (hu) (a:A) :
   (p.rescale u hu).val a= LaurentSeries.rescale u (p.val a):=rfl
lemma zvO (u:Kˣ) (hu) :
   Function.Bijective (fun p:A.Branch ι x e => p.rescale u hu) :=
 (Finite.injective_iff_bijective).mp fun _ _ h =>
   ext fun a => LaurentSeries.rescale_injective u
     (DFunLike.congr_fun (congrArg Subtype.val h) a)
end Branch
lemma zrD {I:Type} [Fintype I]
   {b:I→ A.Branch ι x e} (hb:Function.Injective b)
   (h:Fintype.card I= A.deg):A.zi b :=
 .of_injective (Line.zdk x e ι L.ne) hb h
namespace zs
variable (h:A.zs ι x e)
include h
lemma zwP (d:ℕ+) :
   A.zi (fun p:A.Branch ι x e => p.expand d) :=
 zrD (Branch.expand_injective d) h
lemma expand (d:ℕ+):A.zs ι x (d*e) :=
 (h.zwP d).zEI
lemma of_dvd {d:ℕ+} (hd:e ∣ d):A.zs ι x d:=by
 obtain ⟨c,rfl⟩:=hd
 rw [mul_comm]
 exact h.expand c
lemma ext {a b:A} (hab : ∀ p:A.Branch ι x e,p.val a= p.val b):a= b :=
 h.qz.sol.zA.injective (L.zhW ι x e) (funext hab)
end zs
namespace Change
variable {M:Line F} {B:Cover M}
 {σ:k →+* F} (u:Change σ A B)
 (τ:F →+* K)
def branch (x:Option K) (e:ℕ+) :
   B.Branch τ x e ≃ A.Branch (τ.comp σ) x e :=
 u.fiber (C.comp τ) (Line.coord x e)
@[simp] lemma zzL (p:B.Branch τ x e) (a:A) :
   (u.branch τ x e p).val a= p.val (u a):=rfl
@[simp] lemma zlH (p:A.Branch (τ.comp σ) x e) (a:A) :
   ((u.branch τ x e).symm p).val (u a)= p.val a:=by
 rw [← zzL,Equiv.apply_symm_apply]
include u in
lemma zBA :
   B.zs τ x e↔ A.zs (τ.comp σ) x e:=by
 rw [zs,zs,Fintype.card_congr (u.branch τ x e),u.deg]
end Change
lemma qc {a:A} {n:ℤ} :
   a∈ A.W n↔ a∈ A.reg ∧
     ∀ (K:Type) [Field K] (ι:k →+* K) (e:ℕ+) (p:A.Branch ι none e),
     zc (p.val a) (-n* e) :=
 ⟨fun h => ⟨h.1,fun K _ ι e p => h.2 K ι e p.val p.property⟩,
  fun h => ⟨h.1,fun K _ ι e p hp => h.2 K ι e ⟨p,hp⟩⟩⟩
end Cover
namespace Initial
variable {I:Type*}
lemma zEa (s:Finset I) {r:I→ K⸨X⸩} {n:ℤ}
   (hr : ∀ i∈ s,zc (r i) n) (j:ℕ) :
   let a:=(∏ i∈ s,(X - Polynomial.C (r i))).coeff j
   let d:=((s.card:ℤ)-j)*n
   zc a d∧ a.coeff d =
     (∏ i∈ s,(X - Polynomial.C ((r i).coeff n))).coeff j:=by
 classical
 induction s using Finset.induction_on generalizing j with
 | empty =>
   cases j <;> simp [Polynomial.coeff_one,zbd,ziD]
 | @insert i s hi ih =>
   dsimp only
   have h:=hr i (Finset.mem_insert_self ..)
   specialize ih (fun k hk => hr k (Finset.mem_insert_of_mem hk))
   rw [Finset.prod_insert hi,Finset.prod_insert hi,sub_mul,sub_mul (a:=(X:K[X])),
     Polynomial.coeff_sub,Polynomial.coeff_sub (R:=K),coeff_C_mul,coeff_C_mul,
     Finset.card_insert_of_notMem hi]
   rw [show (((s.card+ 1:ℕ):ℤ) - j)* n= n+ ((s.card:ℤ)-j)*n by push_cast;ring]
   rw [HahnSeries.coeff_sub,h.znu (ih j).1,(ih j).2,sub_left_inj]
   constructor
   · refine zc.sub ?_ (h.mul (ih j).1)
     cases j with
     | zero => simp [zbd]
     | succ j =>
       rw [coeff_X_mul];push_cast
       rw [show n+ ((s.card:ℤ)- (j+1))*n= ((s.card:ℤ)-j)*n by ring]
       exact (ih j).1
   · cases j with
     | zero => simp
     | succ j =>
       rw [coeff_X_mul,coeff_X_mul];push_cast
       rw [show n+ ((s.card:ℤ)- (j+1))*n= ((s.card:ℤ)-j)*n by ring]
       exact (ih j).2
lemma zpi {P:K⸨X⸩[X]} (hP:P.Monic) {d:ℕ} (hd:P.natDegree= d)
   {n:ℤ} (hc : ∀ i≤ d,zc (P.coeff (d-i)) ((i:ℤ)* n))
   {r:K⸨X⸩} (hr:P.eval r= 0) :
   zc r n:=by
 by_cases hz:r= 0
 · exact hz.symm ▸ zbd n
 rw [jZ hz]
 by_contra! hl
 rw [eval_eq_sum_range,Finset.sum_range_succ,hP.coeff_natDegree,one_mul,hd] at hr
 have h:zc (r ^ d) ((d:ℤ)*r.order+1):=by
   rw [eq_neg_of_add_eq_zero_right hr]
   refine zc.neg (ziE fun j hj => ?_)
   rw [Finset.mem_range] at hj
   have h:=hc (d-j) (by omega)
   rw [Nat.sub_sub_self hj.le,Int.ofNat_sub hj.le] at h
   refine (h.mul ((jm _).pow _)).mono ?_
   have:=mul_lt_mul_of_pos_left hl (show 0 < (d:ℤ)-j by omega)
   rw [sub_mul] at this
   omega
 rw [jZ (pow_ne_zero _ hz),order_pow,nsmul_eq_mul] at h
 omega
end Initial
namespace Cover
variable {L:Line k} {A:Cover L} {ι:k →+* K} {x:Option K} {e:ℕ+}
 {a:A} {n:ℤ}
lemma zs.initial (h:A.zs ι x e)
   (ha : ∀ p:A.Branch ι x e,zc (p.val a) n)
   (i:ℕ) (hi:i≤ A.deg) :
   let c:=L.subst ι x e ((A.charpoly a).coeff (A.deg-i))
   zc c ((i:ℤ)* n)∧ c.coeff ((i:ℤ)* n) =
     (∏ p:A.Branch ι x e,(X - Polynomial.C ((p.val a).coeff n))).coeff (A.deg-i):=by
 have hf:=Initial.zEa Finset.univ (fun p _ => ha p) (A.deg-i)
 rw [← h.charpoly,coeff_map,Finset.card_univ,h.card,
   Int.ofNat_sub hi,sub_sub_cancel] at hf
 exact hf
lemma Branch.zhk (p:A.Branch ι x e)
   (hc : ∀ i≤ A.deg,
     zc (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i:ℤ)* n)) :
   zc (p.val a) n:=by
 refine Initial.zpi ((A.monic_charpoly a).map (L.subst ι x e).toRingHom)
   (d:=A.deg) ?_ ?_ ?_
 · rw [(A.monic_charpoly a).natDegree_map,zlC]
 · simpa only [coeff_map,Sol.coe_toRingHom] using hc
 · rw [eval_map,← show (A.res p.val)= L.subst ι x e from
     L.zaM (p.t.trans (L.zqS ..).symm)]
   exact A.zwj p.val a
lemma zs.qu (h:A.zs ι x e) :
   (∀ p:A.Branch ι x e,zc (p.val a) n) ↔
     ∀ i≤ A.deg,
       zc (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i:ℤ)* n) :=
 ⟨fun ha i hi => (h.initial ha i hi).1,
  fun hc p => p.zhk hc⟩
lemma Branch.zcn (p:A.Branch ι none e) (ha:a∈ A.W n) :
   zc (p.val a) (-n* e) :=
 ((qc).mp ha).2 K ι e p
lemma Branch.zaz {x:K} (p:A.Branch ι (some x) e) (ha:a∈ A.reg) :
   zc (p.val a) 0:=by
 obtain ⟨f,hf,h⟩:=ha
 let g:=(L.subst ι (some x) e).toRingHom.comp (algebraMap k[X] L.R)
 refine Initial.zpi (hf.map g) rfl ?_ ?_
 · intro i hi
   rw [mul_zero,coeff_map]
   exact L.zuj ..
 · have hg:g= p.val.toRingHom.comp (algebraMap k[X] A) :=
     DFunLike.ext _ _ fun r => by
       simp [g,p.poly,Line.zaG]
   rw [eval_map,hg,← Sol.coe_toRingHom,← hom_eval₂,h,map_zero]
lemma zic
   (hc : ∀ i≤ A.deg,(A.charpoly a).coeff (A.deg-i)∈ (algebraMap k[X] L.R).range) :
   a∈ A.reg:=by
 have:A.charpoly a∈ lifts (algebraMap k[X] L.R):=by
   rw [lifts_iff_coeff_lifts]
   intro j
   by_cases hj:j≤ A.deg
   · rw [← Nat.sub_sub_self hj]
     exact hc _ (Nat.sub_le ..)
   · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj)]
     exact ⟨0,map_zero _⟩
 obtain ⟨f,hf⟩:=this
 change f.map _ = _ at hf
 refine ⟨f,L.injective.monic_map_iff.mpr ?_,?_⟩
 · rw [hf]
   exact A.monic_charpoly a
 · rw [← aeval_def,← aeval_map_algebraMap L.R,hf]
   exact A.zmQ a
lemma zvK
   (hc : ∀ i≤ A.deg,(A.charpoly a).coeff (A.deg-i)∈ L.Bdd (i*n)) :
   a∈ A.W n:=by
 refine qc.mpr ⟨zic (fun i hi => ⟨_,L.zfh (hc i hi)⟩),?_⟩
 intro K _ ι e p
 refine p.zhk fun i hi => ?_
 rw [← mul_assoc,mul_neg]
 exact L.zui _ _ (hc i hi)
lemma zku
   (hd:(L.d.map ι).Splits)
   (h : ∀ y,L.d.eval₂ ι y= 0 → ∃ e,A.zs ι (some y) e ∧
     ∀ p:A.Branch ι (some y) e,zc (p.val a) 0) :
   ∀ i≤ A.deg,(A.charpoly a).coeff (A.deg-i)∈ (algebraMap k[X] L.R).range:=by
 intro i hi
 refine L.zuq ι hd fun y hy => ?_
 obtain ⟨e,he,h⟩:=h y hy
 exact ⟨e,by simpa using he.qu.mp h i hi⟩
lemma zdA
   (hd:(L.d.map ι).Splits)
   (h : ∀ y,L.d.eval₂ ι y= 0 → ∃ e,A.zs ι (some y) e ∧
     ∀ p:A.Branch ι (some y) e,zc (p.val a) 0) :
   a∈ A.reg :=
 zic (zku hd h)
variable [CharZero k]
lemma zwK :
   a∈ A.reg ↔
     ∀ i≤ A.deg,(A.charpoly a).coeff (A.deg-i)∈ (algebraMap k[X] L.R).range:=by
 refine ⟨fun ha => ?_,zic⟩
 let ι:=algebraMap k (AlgebraicClosure k)
 refine zku (ι:=ι) (IsAlgClosed.splits _) fun y _ => ?_
 obtain ⟨e,he⟩:=A.jl ι (some y)
 exact ⟨e,he,fun p => p.zaz ha⟩
lemma zig (ha:a∈ A.reg) (i:ℕ) :
   algebraMap k[X] L.R (A.chi a i)= (A.charpoly a).coeff (A.deg-i):=by
 obtain ⟨f,hf⟩:=zwK.mp ha (min i A.deg) (min_le_right ..)
 rw [show A.deg - min i A.deg= A.deg - i by omega] at hf
 rw [chi,← hf,Line.zdp]
lemma zs.bdd (h:A.zs ι none e) (ha:a∈ A.reg)
   (hp : ∀ p:A.Branch ι none e,zc (p.val a) (-n* e)) :
   ∀ i≤ A.deg,(A.charpoly a).coeff (A.deg-i)∈ L.Bdd (i*n):=by
 intro i hi
 rw [← zig ha,← L.zkr ι e,zig ha]
 rw [← mul_neg,mul_assoc]
 exact h.qu.mp hp i hi
lemma zs.qc (h:A.zs ι none e) :
   a∈ A.W n↔ a∈ A.reg ∧
     ∀ p:A.Branch ι none e,zc (p.val a) (-n* e) :=
 ⟨fun ha => ⟨ha.1,fun p => p.zcn ha⟩,
  fun ha => zvK <| h.bdd ha.1 ha.2⟩
omit [CharZero k] in
@[simp] lemma zGP (a:A):A.chi a 0= 1:=by
 rw [chi,Nat.sub_zero,← zlC A a,(A.monic_charpoly a).coeff_natDegree]
 simpa using L.zdp 1
lemma zs.zero (h:A.zs ι none e) (ha:a∈ A.reg)
   (hp : ∀ p:A.Branch ι none e,zc (p.val a) 1) :
   a= 0:=by
 refine h.ext fun p => ?_
 rw [map_zero]
 refine zrT fun n => p.zhk fun i hi => ?_
 have h':=h.qu.mp hp i hi
 rcases i.eq_zero_or_pos with rfl | hi'
 · simpa using h'
 rw [← zig ha] at h' ⊢
 by_cases h₀:A.chi a i= 0
 · simp [h₀,zbd]
 rw [jZ (mt (L.zch ..).mp h₀),
   Line.zfe,neg_mul] at h'
 have:=show 0≤ ((A.chi a i).natDegree:ℤ)*e by positivity
 omega
lemma zjS (A:Cover L) (hn:n < 0) :
   A.W n = ⊥ := by
 obtain ⟨e,h⟩:=A.jl (algebraMap k (AlgebraicClosure k)) none
 exact le_bot_iff.mp fun a ha =>
   h.zero ha.1 fun p => (p.zcn ha).mono
     (Int.add_one_le_iff.mpr (mul_pos (by omega) (by positivity)))
lemma zdn :
   a∈ A.reg↔ ∃ n:ℕ,a∈ A.W n:=by
 refine ⟨fun ha => ?_,by rintro ⟨n,hn⟩;exact hn.1⟩
 let ι:=algebraMap k (AlgebraicClosure k)
 obtain ⟨e,h⟩:=A.jl ι none
 obtain ⟨n,hn⟩:=zkx (fun p:A.Branch ι none e => p.val a)
 exact ⟨(-n).toNat,h.qc.mpr ⟨ha,fun p => (hn p).mono (by
   rw [neg_mul,neg_le]
   exact le_trans (Int.self_le_toNat _)
     (le_mul_of_one_le_right (by positivity) (by have:=e.pos;omega)))⟩⟩
omit [CharZero k] in
lemma zeG (a:A) :
   ∃ n:ℕ,L.d^n • a∈ A.reg:=by
 have h:=Algebra.IsIntegral.isIntegral (R:=L.R) a
 obtain ⟨⟨_,n,rfl⟩,ha⟩ :=
   IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers L.d) a h
 exact ⟨n,ha⟩
namespace Change
variable {M:Line K} {B:Cover M}
 (u:Change ι A B)
lemma zqQ :
   u a∈ B.reg↔ a∈ A.reg:=by
 have:CharZero K:=charZero_of_injective_ringHom ι.injective
 let τ:=algebraMap K (AlgebraicClosure K)
 constructor
 · intro ha
   refine zdA (ι:=τ.comp ι) (IsAlgClosed.splits _) fun y _ => ?_
   obtain ⟨e,h⟩:=A.jl (τ.comp ι) (some y)
   refine ⟨e,h,fun p => ?_⟩
   rw [← u.zlH]
   exact Branch.zaz _ ha
 · intro ha
   refine zdA (ι:=τ) (IsAlgClosed.splits _) fun y _ => ?_
   obtain ⟨e,h⟩:=B.jl τ (some y)
   exact ⟨e,h,fun p => (u.branch τ _ _ p).zaz ha⟩
lemma W_iff :
   u a∈ B.W n↔ a∈ A.W n:=by
 have:CharZero K:=charZero_of_injective_ringHom ι.injective
 let τ:=algebraMap K (AlgebraicClosure K)
 obtain ⟨e,h⟩:=B.jl τ none
 rw [h.qc,((u.zBA τ).mp h).qc,u.zqQ,
   ← (u.branch τ none e).forall_congr_right]
 rfl
end Change
end Cover
end Ztv.ze
end
end
end
section
open scoped TensorProduct in
private lemma zyF {R M N:Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
   [Module R M] [Module R N] {motive:M ⊗[R] N→ Prop} (z:M ⊗[R] N)
   (tmul : ∀ x y,motive (x ⊗ₜ[R] y))
   (add : ∀ x y,motive x→ motive y→ motive (x+ y)):motive z :=
 TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace Ztv
open TensorProduct
universe u v w
variable {R S T:Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N:Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
structure zk (σ:R →+* S) (f:M→ N):Prop where
 zbB : ∀ [Algebra R S],algebraMap R S= σ →
   ∃ e:S ⊗[R] M ≃ₗ[S] N,∀ x,e (1 ⊗ₜ[R] x)= f x
namespace zk
variable {σ:R →+* S} {f:M→ N}
section Algebra
variable [alg:Algebra R S]
lemma of_equiv (e:S ⊗[R] M ≃ₗ[S] N) (he : ∀ x,e (1 ⊗ₜ[R] x)= f x) :
   zk (algebraMap R S) f where
 zbB:=by
   intro alg' ha
   have:alg'= alg:=Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
   subst alg'
   exact ⟨e,he⟩
def equiv (h:zk (algebraMap R S) f):S ⊗[R] M ≃ₗ[S] N :=
 (h.zbB rfl).choose
lemma equiv_apply (h:zk (algebraMap R S) f) (x:M) :
   h.equiv (1 ⊗ₜ[R] x)= f x :=
 (h.zbB rfl).choose_spec x
@[simp] lemma equiv_tmul (h:zk (algebraMap R S) f) (s:S) (x:M) :
   h.equiv (s ⊗ₜ[R] x)= s • f x:=by
 rw [← h.equiv_apply,← map_smul,smul_tmul',smul_eq_mul,mul_one]
variable [Module R N] [IsScalarTower R S N]
lemma isBaseChange {f:M →ₗ[R] N} (h:zk (algebraMap R S) f) :
   IsBaseChange S f :=
 IsBaseChange.of_equiv _ h.equiv_apply
lemma _root_.IsBaseChange.zdb {f:M →ₗ[R] N} (h:IsBaseChange S f) :
   zk (algebraMap R S) f :=
 of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))
end Algebra
protected lemma map_add (h:zk σ f) (x y:M):f (x+ y)= f x+ f y:=by
 let:=σ.toAlgebra
 obtain ⟨e,he⟩:=h.zbB rfl
 rw [← he,← he x,← he y,tmul_add,map_add]
protected lemma map_smul (h:zk σ f) (r:R) (x:M) :
   f (r • x)= σ r • f x:=by
 let:=σ.toAlgebra
 obtain ⟨e,he⟩:=h.zbB rfl
 rw [← he,← he x,tmul_smul,← IsScalarTower.algebraMap_smul S r,map_smul]
 rfl
def linearMap (h:zk σ f):M →ₛₗ[σ] N where
 toFun:=f
 map_add':=h.map_add
 map_smul':=h.map_smul
@[simp] lemma linearMap_apply (h:zk σ f) (x:M):h.linearMap x= f x:=rfl
lemma induction (h:zk σ f) (motive:N→ Prop)
   (smul : ∀ (s:S) x,motive (s • f x))
   (add : ∀ x y,motive x→ motive y→ motive (x+ y)) (y:N):motive y:=by
 let:=σ.toAlgebra
 have h':zk (algebraMap R S) f:=h
 obtain ⟨z,rfl⟩:=h'.equiv.surjective y
 induction z using zyF with
 | tmul s x => rw [equiv_tmul];exact smul s x
 | add _ _ ih jh => rw [map_add];exact add _ _ ih jh
lemma ext {P:Type*} [AddCommMonoid P] [Module T P]
   {τ:S →+* T} (h:zk σ f) {u v:N →ₛₗ[τ] P}
   (hEq : ∀ x,u (f x)= v (f x)):u= v:=by
 ext y
 induction y using h.induction with
 | smul => rw [u.map_smulₛₗ,v.map_smulₛₗ,hEq]
 | add _ _ ih jh => rw [map_add,map_add,ih,jh]
section Lift
variable {P:Type*} [AddCommMonoid P] [Module S P]
lemma exists_lift (h:zk σ f) (g:M →ₛₗ[σ] P) :
   ∃ u:N →ₗ[S] P,∀ x,u (f x)= g x:=by
 let:=σ.toAlgebra
 let:=Module.compHom N σ
 let:=Module.compHom P σ
 have:IsScalarTower R S N:=IsScalarTower.of_compHom R S N
 have:IsScalarTower R S P:=IsScalarTower.of_compHom R S P
 let f':M →ₗ[R] N:=⟨⟨f,h.map_add⟩,h.map_smul⟩
 let g':M →ₗ[R] P:=⟨⟨g,map_add g⟩,g.map_smulₛₗ⟩
 have bc:IsBaseChange S f':=isBaseChange (f:=f') h
 exact ⟨bc.lift g',bc.lift_eq g'⟩
def lift (h:zk σ f) (g:M →ₛₗ[σ] P):N →ₗ[S] P :=
 (h.exists_lift g).choose
@[simp] lemma lift_apply (h:zk σ f) (g:M →ₛₗ[σ] P) (x:M) :
   h.lift g (f x)= g x :=
 (h.exists_lift g).choose_spec x
end Lift
section LiftSemi
variable {P:Type*} [AddCommMonoid P] [Module T P]
lemma zeX (h:zk σ f) (τ:S →+* T) (g:M →ₛₗ[τ.comp σ] P) :
   ∃ u:N →ₛₗ[τ] P,∀ x,u (f x)= g x:=by
 let:=Module.compHom P τ
 let g':M →ₛₗ[σ] P:=⟨⟨g,map_add g⟩,g.map_smulₛₗ⟩
 obtain ⟨u,hu⟩:=h.exists_lift g'
 exact ⟨⟨⟨u,map_add u⟩,u.map_smulₛₗ⟩,hu⟩
def zCj (h:zk σ f) (τ:S →+* T) (g:M →ₛₗ[τ.comp σ] P):N →ₛₗ[τ] P :=
 (h.zeX τ g).choose
@[simp] lemma zGu (h:zk σ f) (τ:S →+* T) (g:M →ₛₗ[τ.comp σ] P) (x:M) :
   h.zCj τ g (f x)= g x :=
 (h.zeX τ g).choose_spec x
end LiftSemi
lemma of_lift_unique {S:Type u} [CommSemiring S] {σ:R →+* S}
   {M:Type v} [AddCommMonoid M] [Module R M]
   {N:Type w} [AddCommMonoid N] [Module S N] (f:M →ₛₗ[σ] N)
   (h : ∀ (P:Type (max u v w)) [AddCommMonoid P] [Module S P] (g:M →ₛₗ[σ] P),
     ∃! u:N →ₗ[S] P,∀ x,u (f x)= g x) :
   zk σ f:=by
 let:=σ.toAlgebra
 let:=Module.compHom N σ
 have:IsScalarTower R S N:=IsScalarTower.of_compHom R S N
 let f':M →ₗ[R] N:=⟨⟨f,map_add f⟩,f.map_smulₛₗ⟩
 change zk (algebraMap R S) f'
 apply IsBaseChange.zdb
 apply IsBaseChange.of_lift_unique
 intro P _ _ _ _ g
 let g':M →ₛₗ[σ] P:=⟨⟨g,map_add g⟩,fun r x =>
   (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
 obtain ⟨u,hu,huniq⟩:=h P g'
 exact ⟨u,LinearMap.ext hu,fun _ e => huniq _ (DFunLike.congr_fun e)⟩
section Comp
variable {P:Type*} [AddCommMonoid P] [Module T P]
variable {τ:S →+* T}
lemma comp {g:N→ P} (hg:zk τ g) (hf:zk σ f) :
   zk (τ.comp σ) (fun x => g (f x)):=by
 have:RingHomCompTriple σ τ (τ.comp σ):=⟨rfl⟩
 let F:M →ₛₗ[τ.comp σ] P:=hg.linearMap.comp hf.linearMap
 apply of_lift_unique F
 intro Q _ _ k
 obtain ⟨a,ha⟩:=hf.zeX τ k
 obtain ⟨b,hb⟩:=hg.exists_lift a
 refine ⟨b,fun x => (hb (f x)).trans (ha x),fun c hc => ?_⟩
 refine hg.ext fun y => ?_
 have eq:c.comp hg.linearMap= a:=hf.ext fun x => (hc x).trans (ha x).symm
 exact (DFunLike.congr_fun eq y).trans (hb y).symm
lemma of_comp (hf:zk σ f) (g:N →ₛₗ[τ] P)
   (h:zk (τ.comp σ) (fun x => g (f x))):zk τ g:=by
 have:RingHomCompTriple σ τ (τ.comp σ):=⟨rfl⟩
 apply of_lift_unique
 intro Q _ _ k
 obtain ⟨a,ha⟩:=h.exists_lift (k.comp hf.linearMap)
 have e:a.comp g= k:=hf.ext ha
 refine ⟨a,DFunLike.congr_fun e,fun b hb => ?_⟩
 exact h.ext fun x => (hb (f x)).trans (ha x).symm
lemma comp_iff (hf:zk σ f) (g:N →ₛₗ[τ] P) :
   zk (τ.comp σ) (fun x => g (f x))↔ zk τ g :=
 ⟨of_comp hf g,fun h => h.comp hf⟩
end Comp
lemma surjective (h:zk σ f) (hσ:Function.Surjective σ) :
   Function.Surjective f:=by
 intro y
 induction y using h.induction with
 | smul s x => obtain ⟨r,rfl⟩:=hσ s;exact ⟨_,h.map_smul r x⟩
 | add _ _ ih jh =>
   obtain ⟨x,rfl⟩:=ih
   obtain ⟨y,rfl⟩:=jh
   exact ⟨_,h.map_add x y⟩
lemma bijective (h:zk σ f) (hσ:Function.Bijective σ) :
   Function.Bijective f:=by
 let e:=RingEquiv.ofBijective σ hσ
 let τ:=e.symm.toRingHom
 let g:M →ₛₗ[τ.comp σ] M:=⟨⟨id,fun _ _ => rfl⟩,fun r x =>
   congrArg (· • x) (e.symm_apply_apply r).symm⟩
 obtain ⟨u,hu⟩:=h.zeX τ g
 have hu':Function.LeftInverse u f:=hu
 exact ⟨hu'.injective,h.surjective hσ.2⟩
lemma of_bijective (f:M →ₛₗ[σ] N) (hσ:Function.Surjective σ)
   (hf:Function.Bijective f):zk σ f:=by
 apply of_lift_unique
 intro P _ _ g
 let e:=Equiv.ofBijective f hf
 let u:N→ P:=fun y => g (e.symm y)
 have hu (x:M):u (f x)= g x:=congrArg g (e.symm_apply_apply x)
 let U:N →ₗ[S] P:={
   toFun:=u
   map_add':=by
     rintro x y
     obtain ⟨x,rfl⟩:=hf.2 x
     obtain ⟨y,rfl⟩:=hf.2 y
     rw [← map_add,hu,hu,hu,map_add]
   map_smul':=by
     intro s y
     obtain ⟨r,rfl⟩:=hσ s
     obtain ⟨x,rfl⟩:=hf.2 y
     change u (σ r • f x)= σ r • u (f x)
     rw [← f.map_smulₛₗ,hu,hu,g.map_smulₛₗ]
 }
 refine ⟨U,hu,fun v hv => LinearMap.ext fun y => ?_⟩
 obtain ⟨x,rfl⟩:=hf.2 y
 exact (hv x).trans (hu x).symm
lemma iff_bijective (f:M →ₛₗ[σ] N) (hσ:Function.Bijective σ) :
   zk σ f↔ Function.Bijective f :=
 ⟨fun h => h.bijective hσ,of_bijective f hσ.2⟩
lemma zwv {P:Type*} [AddCommMonoid P] [Module R P] (f:M →ₗ[R] P) :
   zk (RingHom.id R) f↔ Function.Bijective f :=
 iff_bijective _ Function.bijective_id
lemma zuO {P:Type*} [AddCommMonoid P] [Module S P]
   (h:zk σ f) (g:M →ₛₗ[σ] P) :
   zk σ g↔ Function.Bijective (h.lift g):=by
 rw [← zwv,← h.comp_iff]
 simp
section LiftEquiv
variable {P:Type*} [AddCommMonoid P] [Module S P] {g:M→ P}
def liftEquiv (h:zk σ f) (h':zk σ g):N ≃ₗ[S] P :=
 LinearEquiv.ofBijective _ ((h.zuO h'.linearMap).mp h')
@[simp] lemma liftEquiv_apply (h:zk σ f) (h':zk σ g) (x:M) :
   h.liftEquiv h' (f x)= g x :=
 h.lift_apply _ _
@[simp] lemma liftEquiv_symm_apply (h:zk σ f) (h':zk σ g) (x:M) :
   (h.liftEquiv h').symm (g x)= f x:=by
 rw [← h.liftEquiv_apply h' x,LinearEquiv.symm_apply_apply]
end LiftEquiv
end zk
end Ztv
end
end
end
section
section
noncomputable section
namespace Submodule
variable {R S T:Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M:Type*} [AddCommMonoid M] [Module R M]
variable {N:Type*} [AddCommMonoid N] [Module S N]
variable {P:Type*} [AddCommMonoid P] [Module T P]
variable {σ:R →+* S} {τ:S →+* T}
def zbX (f:M →ₛₗ[σ] N) (p:Submodule R M):Submodule S N :=
 span S (f '' p)
lemma zuW (f:M →ₛₗ[σ] N) {p:Submodule R M} {x} (hx:x∈ p) :
   f x∈ p.zbX f :=
 subset_span ⟨x,hx,rfl⟩
lemma zkt {f:M →ₛₗ[σ] N} {p:Submodule R M} {q:Submodule S N} :
   p.zbX f≤ q↔ p≤ q.comap f :=
 span_le.trans Set.image_subset_iff
lemma zws (f:M →ₛₗ[σ] N) :
   GaloisConnection (zbX f) (comap f) :=
 fun _ _ => zkt
variable (f:M →ₛₗ[σ] N)
@[simp]
lemma zIh:zbX f ⊥ = ⊥ :=
 (zws f).l_bot
lemma zAE (s:Set M) :
   (span R s).zbX f= span S (f '' s) :=
 eq_of_forall_ge_iff fun _ => by
   rw [zkt,span_le,span_le,Set.image_subset_iff];rfl
variable {f}
end Submodule
namespace Ztv.zk
open Function Submodule
open scoped TensorProduct
section
variable {R S:Type*} [CommSemiring R] [CommSemiring S]
variable {M:Type*} [AddCommMonoid M] [Module R M]
variable {N:Type*} [AddCommMonoid N] [Module S N]
variable {σ:R →+* S} {f:M →ₛₗ[σ] N}
variable [Algebra R S] {f:M→ N}
def extract (h:zk (algebraMap R S) f) (l:S →ₗ[R] R):N →+ M :=
 let g:=(TensorProduct.lid R M).toLinearMap.comp (l.rTensor M)
 g.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom
lemma zlu (h:zk (algebraMap R S) f) (l:S →ₗ[R] R) (s:S) (x:M) :
   h.extract l (s • f x)= l s • x:=by
 change (TensorProduct.lid R M) ((l.rTensor M) (h.equiv.symm (s • f x)))= _
 rw [← h.equiv_tmul,LinearEquiv.symm_apply_apply]
 rfl
lemma zub (h:zk (algebraMap R S) f) (l:S →ₗ[R] R) (x:M) :
   h.extract l (f x)= l 1 • x:=by
 simpa only [one_smul] using h.zlu l 1 x
variable {f:M →ₛₗ[algebraMap R S] N}
lemma zBb (h:zk (algebraMap R S) f)
   {p:Submodule R M} {y:N} (hy:y∈ p.zbX f)
   (l:S →ₗ[R] R) :
   h.extract l y∈ p:=by
 suffices ∀ s:S,h.extract l (s • y)∈ p from (one_smul S y ▸ this 1)
 induction hy using Submodule.span_induction with
 | mem y hy =>
   obtain ⟨x,hx,rfl⟩:=hy
   intro s
   rw [zlu]
   exact p.smul_mem _ hx
 | zero => simp
 | add _ _ _ _ ih jh =>
   intro s
   rw [smul_add,_root_.map_add]
   exact p.add_mem (ih s) (jh s)
 | smul _ _ _ ih =>
   intro s
   rw [smul_smul]
   exact ih _
end
section
variable {K L:Type*} [Field K] [Field L]
variable {M:Type*} [AddCommGroup M] [Module K M]
variable {N:Type*} [AddCommGroup N] [Module L N]
variable {σ:K →+* L} {f:M →ₛₗ[σ] N}
lemma ztb (h:zk σ f) {p:Submodule K M} {x:M} :
   f x∈ p.zbX f↔ x∈ p:=by
 refine ⟨fun hx => ?_,zuW f⟩
 let:=σ.toAlgebra
 obtain ⟨l,hl⟩:=Module.Projective.exists_dual_eq_one K (one_ne_zero:(1:L)≠ 0)
 have ex:=h.zBb hx l
 rwa [zub,hl,one_smul] at ex
variable {M':Type*} [AddCommGroup M'] [Module K M']
variable {N':Type*} [AddCommGroup N'] [Module L N']
variable {g:M' →ₛₗ[σ] N'}
variable {a:M →ₗ[K] M'} {a':N →ₗ[L] N'}
lemma zsl {f:M→ N} (h:zk σ f) {x} {s:Set M} :
   f x∈ Submodule.span L (f '' s)↔ x∈ Submodule.span K s:=by
 rw [show f= (h.linearMap:M→ N) from rfl,← zAE]
 exact (show zk σ h.linearMap from h).ztb
end
end Ztv.zk
end
end
end
section
section
noncomputable section
universe u v w
open Set Function Cardinal
namespace IntermediateField
variable {F:Type*} {E:Type u} [Field F] [Field E] [Algebra F E]
 {K L M N:IntermediateField F E} {x:E} {s t:Set E}
 {E':Type*} [Field E'] [Algebra F E']
def zcA (K:IntermediateField F E) (s:Set E):IntermediateField F E :=
 (adjoin K s).restrictScalars F
section
variable (K s)
lemma ziy:K.zcA s= K ⊔ adjoin F s:=by
 rw [zcA,restrictScalars_adjoin,adjoin_union,adjoin_self]
@[simp] lemma zGx:K.zcA ∅ = K:=by simp [ziy]
@[simp] lemma zHe:(⊥ : IntermediateField F E).zcA s= adjoin F s:=by
 simp [ziy]
@[simp] lemma zyI (L:IntermediateField F E) :
   K.zcA (L:Set E)= K ⊔ L:=by simp [ziy]
end
section
variable {I J:Type*} {a:I→ E} {b:J→ E}
variable {F' B:Type*} [Field F'] [Field B] [Algebra F' B] (g:E →+* B) (e:F ≃+* F')
lemma zyJ (f:F →+* F')
   (he : ∀ x,g (algebraMap F E x)= algebraMap F' B (f x))
   (h:AlgebraicIndependent F' (g ∘ a)):AlgebraicIndependent F a:=by
 let:=f.toAlgebra
 let:=((algebraMap F' B).comp f).toAlgebra
 have:IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
 let j:E →ₐ[F] B:={ g with commutes':=he}
 exact (h.restrictScalars (algebraMap F F').injective).of_comp j
lemma _root_.AlgebraicIndependent.zpX (h:AlgebraicIndependent L a) (hKL:K≤ L) :
   AlgebraicIndependent K a :=
 zyJ (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h
end
def acl (K:IntermediateField F E):IntermediateField F E :=
 (algebraicClosure K E).restrictScalars F
lemma zcT:x∈ K.acl↔ IsAlgebraic K x :=
 mem_algebraicClosure_iff
lemma zaQ (K:IntermediateField F E):K≤ K.acl :=
 fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x,hx⟩
lemma zqg (h:K≤ L):K.acl≤ L.acl :=
 algebraicClosure.le_restrictScalars K (extendScalars h) E
lemma zpg {ι:Type*} {a:ι→ E} :
   AlgebraicIndependent K.acl a↔ AlgebraicIndependent K a :=
 ⟨fun h => h.zpX K.zaQ,fun h => h.algebraicClosure⟩
@[simp] lemma zJl (K:IntermediateField F E):K.acl.acl= K.acl:=by
 ext x
 rw [zcT,zcT]
 exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
   zpg.trans algebraicIndependent_iff_transcendental)
lemma zAP (K:IntermediateField F E) [IsAlgClosed K]:K.acl= K:=by
 refine le_antisymm ?_ K.zaQ
 rw [acl,eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
 rintro _ ⟨x,rfl⟩
 exact x.2
instance (K:IntermediateField F E) [IsAlgClosed E]:IsAlgClosed K.acl :=
 show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K
lemma ztD {A B:Type*} [Field A] [Field B] [IsAlgClosed A] (e:A ≃+* B) :
   IsAlgClosed B:=by
 constructor
 intro p
 have:=(IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
 simpa [Polynomial.map_map] using this
section
variable {ι:Type*} [Nonempty ι] {A:ι→ IntermediateField F E} (hA:Directed (·≤ ·) A)
include hA
end
section
variable {ι:Type*} {a:ι→ E}
end
open AlgebraicIndependent
def qD (K L:IntermediateField F E):Cardinal.{u} :=
 Algebra.trdeg K (adjoin K (L:Set E))
variable {I:Type u} {a:I→ E}
lemma zis:(matroid F E).Indep s↔ AlgebraicIndependent F ((↑):s→ E) :=
 matroid_indep_iff
lemma zmC:(matroid F E).closure s= ((adjoin F s).acl:Set E):=by
 ext
 rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
   SetLike.mem_coe,zcT,isAlgebraic_adjoin_iff]
lemma zwF :
   (matroid K E).closure s= ((K.zcA s).acl:Set E) :=
 zmC
lemma zpW (h:AlgebraicIndependent F a) (hs : ∀ i,a i∈ s) :
   #I≤ (matroid F E).cRk s:=by
 rw [mk_congr (Equiv.ofInjective a h.injective)]
 exact (zis.mpr h.coe_range).cardinalMk_le_cRk_of_subset
   (range_subset_iff.mpr hs)
lemma zAJ (K:IntermediateField F E) :
   Algebra.trdeg F K= (matroid F E).cRk K:=by
 apply le_antisymm
 · obtain ⟨s,hs⟩:=exists_isTranscendenceBasis F K
   rw [← hs.cardinalMk_eq_trdeg]
   exact zpW (hs.1.map' K.val.injective) fun i => i.1.2
 · apply Matroid.cRk_le_iff.mpr
   intro s hs
   let a:s→ K:=fun x => ⟨x,hs.subset x.2⟩
   exact (of_comp (x:=a) K.val (zis.mp hs.indep)).cardinalMk_le_trdeg
lemma zlq (F:Type*) [Field F] [Algebra F E] (s:Set E) :
   Algebra.trdeg F (adjoin F s)= (matroid F E).cRk s:=by
 rw [zAJ]
 refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
 rw [← Matroid.cRk_closure _ s,zmC]
 exact (matroid F E).cRk_mono (zaQ _)
lemma zff (K L:IntermediateField F E) :
   K.qD L= (matroid K E).cRk L:=by
 rw [qD,zlq]
lemma ziH (h:L≤ (K ⊔ M).acl):K.qD L≤ K.qD M:=by
 rw [zff,zff,← Matroid.cRk_closure _ (M:Set E),
   zwF,zyI]
 exact (matroid K E).cRk_mono h
lemma zno (h:L≤ M):K.qD L≤ K.qD M :=
 ziH (h.trans (le_sup_right.trans (zaQ _)))
@[simp] lemma zHr (K L:IntermediateField F E) :
   K.qD (K ⊔ L)= K.qD L :=
 le_antisymm (ziH (zaQ _)) (zno le_sup_right)
@[simp] lemma zHq (K L:IntermediateField F E) :
   K.qD L.acl= K.qD L :=
 le_antisymm (ziH (zqg le_sup_right)) (zno L.zaQ)
lemma znn (h:K≤ L.acl):L.qD M≤ K.qD M:=by
 rw [zff,zff]
 exact Matroid.cRk_le_iff.mpr fun _ hs =>
   zpW ((zpg.mpr (zis.mp hs.indep)).zpX h)
     (fun i => hs.subset i.2)
@[simp] lemma zHd (K L:IntermediateField F E) :
   K.acl.qD L= K.qD L :=
 le_antisymm (znn (K.zaQ.trans (zaQ _))) (znn le_rfl)
lemma zvN:K.qD L= 0↔ L≤ K.acl:=by
 rw [qD,trdeg_eq_zero_iff,isAlgebraic_adjoin_iff_isAlgebraic]
 simp only [← zcT]
 exact forall₂_congr fun _ _ => .rfl
@[simp] lemma zGY (K:IntermediateField F E):K.qD K= 0 :=
 zvN.mpr K.zaQ
lemma zEW {J:Type*} {b:J→ E} :
   IsTranscendenceBasis F b↔ AlgebraicIndependent F b∧ (adjoin F (range b)).acl = ⊤ := by
 rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
   ← isAlgebraic_adjoin_iff_top]
 refine and_congr_right fun _ => ?_
 rw [eq_top_iff]
 exact ⟨fun h x _ => zcT.mpr (h.1 x),fun h => ⟨fun _ => zcT.mp (h trivial)⟩⟩
end IntermediateField
end
end
end
section
section
noncomputable section
open Function Set IntermediateField Cardinal
universe u v
namespace Ztv.zqV
variable {F:Type*} {E:Type u} {D:Type v} [Field F] [Field E] [Field D]
 [Algebra F E] [Algebra F D]
 {I:Type*} {a:I→ E} {b:I→ D}
 {K:IntermediateField F E}
lemma zlh (ha:AlgebraicIndependent F a)
   (hb:AlgebraicIndependent F b) :
   ∃ e:adjoin F (range a) ≃ₐ[F] adjoin F (range b),
     ∀ i,(e ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩:D)= b i:=by
 refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField,fun i => ?_⟩
 let p:MvPolynomial I F:=MvPolynomial.X i
 have h:ha.aevalEquivField (algebraMap _ _ p) =
     ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩ :=
   Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe];exact MvPolynomial.aeval_X ..)
 rw [← h,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,
   hb.aevalEquivField_algebraMap_apply_coe]
 exact MvPolynomial.aeval_X ..
lemma zwk [IsAlgClosed D] (ha:IsTranscendenceBasis F a)
   (hb:AlgebraicIndependent F b) :
   ∃ f:E →ₐ[F] D,∀ i,f (a i)= b i:=by
 obtain ⟨e,he⟩:=zlh ha.1 hb
 have:=ha.isAlgebraic_field
 obtain ⟨f,hf⟩:=IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E:=E)
   ((adjoin F (range b)).val.comp e.toAlgHom)
 refine ⟨f,fun i => ?_⟩
 have h:=DFunLike.congr_fun hf ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩
 exact h.trans (he i)
lemma zxr [IsAlgClosed E] [IsAlgClosed D] (ha:IsTranscendenceBasis F a)
   (hb:IsTranscendenceBasis F b) :
   ∃ e:E ≃ₐ[F] D,∀ i,e (a i)= b i:=by
 obtain ⟨f,hf⟩:=zwk ha hb.1
 have:IsAlgClosed f.fieldRange:=ztD f.equivFieldRange.toRingEquiv
 have hr:adjoin F (range b)≤ f.fieldRange :=
   adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_,hf i⟩)
 replace hr:=zqg hr
 rw [(zEW.mp hb).2,zAP] at hr
 have hs:Surjective f:=fun y => hr (show y∈ (⊤ : IntermediateField F D) from trivial)
 exact ⟨AlgEquiv.ofBijective f ⟨f.injective,hs⟩,hf⟩
lemma zAV [IsAlgClosed E] [IsAlgClosed D]
   (h:Cardinal.lift.{v} (Algebra.trdeg F E)= Cardinal.lift.{u} (Algebra.trdeg F D)) :
   Nonempty (E ≃ₐ[F] D):=by
 obtain ⟨s,hs⟩:=exists_isTranscendenceBasis F E
 obtain ⟨t,ht⟩:=exists_isTranscendenceBasis F D
 rw [← hs.cardinalMk_eq_trdeg,← ht.cardinalMk_eq_trdeg] at h
 obtain ⟨e⟩:=Cardinal.lift_mk_eq'.mp h
 obtain ⟨f,_⟩:=zxr hs ((isTranscendenceBasis_equiv e).mpr ht)
 exact ⟨f⟩
private lemma zzM {x y z t:Cardinal.{u}} (h₁:x+ y= t) (h₂:x+ z= t)
   (h:x < ℵ₀∨ x < t):y= z:=by
 rcases lt_or_ge x ℵ₀ with hf | hi
 · rw [add_comm] at h₁ h₂
   exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
     (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
 have hx:=h.resolve_left hi.not_gt
 have hi':=hi.trans hx.le
 have eq {w:Cardinal} (hw:x+ w= t):w= t :=
   (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
     (add_lt_of_lt hi' hx hw').ne hw)
 exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
lemma ztY {B:Type u} [Field B] [Algebra F B] [IsAlgClosed B]
   (f:K →ₐ[F] B)
   (h:Algebra.trdeg F K < ℵ₀∨ Algebra.trdeg F K < Algebra.trdeg F E)
   (he:Algebra.trdeg F E= Algebra.trdeg F B) :
   ∃ σ:E ≃ₐ[F] B,∀ x:K,σ x= f x:=by
 let:=f.toRingHom.toAlgebra
 have:IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
 have hd:Algebra.trdeg K E= Algebra.trdeg K B :=
   zzM (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
 obtain ⟨e⟩:Nonempty (E ≃ₐ[K] B):=zAV (by simpa)
 exact ⟨e.restrictScalars F,fun x => e.commutes x⟩
lemma exists_extend (f:K →ₐ[F] E)
   (h:Algebra.trdeg F K < ℵ₀∨ Algebra.trdeg F K < Algebra.trdeg F E) :
   ∃ σ:E ≃ₐ[F] E,∀ x:K,σ x= f x :=
 ztY f h rfl
lemma zkP {s:Set E} (h:s.Finite) (f:adjoin F s →ₐ[F] E) :
   ∃ σ:E ≃ₐ[F] E,∀ x:adjoin F s,σ x= f x:=by
 apply exists_extend f
 left
 rw [zlq]
 exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
lemma zxY [Finite I] {a':I→ E}
   (ha:AlgebraicIndependent F a) (ha':AlgebraicIndependent F a') :
   ∃ σ:E ≃ₐ[F] E,∀ i,σ (a i)= a' i:=by
 obtain ⟨e,he⟩:=zlh ha ha'
 obtain ⟨σ,hσ⟩:=zkP (finite_range a)
   ((adjoin F (range a')).val.comp e.toAlgHom)
 exact ⟨σ,fun i => (hσ ⟨a i,subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
lemma zrU {x y:E} (hx:Transcendental F x)
   (hy:Transcendental F y) :
   ∃ σ:E ≃ₐ[F] E,σ x= y:=by
 obtain ⟨σ,hσ⟩:=zxY (algebraicIndependent_iff_transcendental.mpr hx)
   (algebraicIndependent_iff_transcendental.mpr hy)
 exact ⟨σ,hσ 0⟩
variable (F)
lemma zCS [CharZero F] (x:E) :
   (∀ σ:E ≃ₐ[F] E,σ x= x)↔ x∈ (⊥ : IntermediateField F E):=by
 refine ⟨fun h => ?_,?_⟩
 · have ha:IsAlgebraic F x:=by
     by_contra hx
     have hy:Transcendental F (x+ 1) :=
       fun h' => hx (by simpa using h'.sub isAlgebraic_one)
     obtain ⟨σ,hσ⟩:=zrU hx hy
     have:=hσ.symm.trans (h σ)
     simp at this
   have huniq (f:F⟮x⟯ →ₐ[F] E):f= F⟮x⟯.val:=by
     obtain ⟨σ,hσ⟩:=zkP (finite_singleton x) f
     apply adjoin_algHom_ext
     intro y hy
     obtain rfl:y= x:=hy
     exact (hσ ⟨y,mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
   have:Unique (F⟮x⟯ →ₐ[F] E):=⟨⟨_⟩,huniq⟩
   have he:F⟮x⟯ = ⊥ := by
     rw [← IntermediateField.finrank_eq_one_iff,adjoin.finrank ha.isIntegral,
       ← card_algHom_adjoin_integral (K:=E) F ha.isIntegral
         (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
     exact Nat.card_unique
   exact he ▸ mem_adjoin_simple_self F x
 · rintro ⟨y,rfl⟩ σ
   exact σ.commutes y
variable {F}
end Ztv.zqV
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
open Polynomial Module
variable {k:Type} [Field k] [CharZero k] {L:Line k} {A:Cover L}
 {a:A} {n:ℤ}
open LaurentSeries
lemma zfB {K:Type} [Field K] {s t:K⸨X⸩} (hs:s≠ 0)
   {n m:ℤ} (h:zc (s*t) n) (h':s.order+ m≤ n) :
   zc t m:=by
 by_cases ht:t= 0
 · simp [ht,zbd]
 rw [jZ ht]
 rw [jZ (mul_ne_zero hs ht),HahnSeries.order_mul hs ht] at h
 exact le_of_add_le_add_left (h'.trans h)
lemma zBw {f:k[X]} (hne:f≠ 0) (hf:IsCoprime f L.d)
   (ha:f • a∈ A.reg):a∈ A.reg:=by
 let ι:=algebraMap k (AlgebraicClosure k)
 refine zdA (ι:=ι) (IsAlgClosed.splits _) fun y hy => ?_
 obtain ⟨e,h⟩:=A.jl ι (some y)
 refine ⟨e,h,fun p => ?_⟩
 have hz:f.eval₂ ι y≠ 0:=by
   have hh:IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y):=hf.map (eval₂RingHom ι y)
   rw [hy,isCoprime_zero_right] at hh
   exact hh.ne_zero
 have ho:=p.zaz ha
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,Branch.smul] at ho
 refine zfB (mt (L.zch ..).mp hne) ho ?_
 rw [Line.zaZ,rootMultiplicity_eq_zero (by simpa [IsRoot,eval_map] using hz)]
 simp
omit [CharZero k] in
lemma zjc {f:k[X]} (hf:f≠ 0) (ha:a∈ A.reg) :
   f • a∈ A.W n↔ a∈ A.W (n - f.natDegree):=by
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R]
 constructor
 · intro h
   refine qc.mpr ⟨ha,fun K _ ι e p => ?_⟩
   have ho:=p.zcn h
   rw [Branch.smul] at ho
   exact zfB (mt (L.zch ..).mp hf) ho
     (by rw [Line.zfe];exact le_of_eq (by ring))
 · intro h
   simpa using zpw ((L.jM (p:=f)).mpr (fun _ => le_rfl)) h
lemma zvd {f:k[X]} (hne:f≠ 0) (hf:IsCoprime f L.d) :
   f • a∈ A.W n↔ a∈ A.W (n - f.natDegree) :=
 ⟨fun h => (zjc hne (zBw hne hf h.1)).mp h,
  fun h => (zjc hne h.1).mpr h⟩
lemma zyH {x:k} (hx:L.d.eval x≠ 0) :
   (X - C x) • a∈ A.W n↔ a∈ A.W (n-1):=by
 rw [zvd (X_sub_C_ne_zero _)
     ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
   natDegree_X_sub_C,Int.ofNat_one]
variable {I:Type}
section
variable (b:Basis I L.R A) (wt:I→ ℕ)
 (hb : ∀ i,b i∈ A.W (wt i))
 (h : ∀ n (a:A),a∈ A.W n → ∀ i,b.repr a i∈ L.Bdd (n-wt i))
def Frame.zgC:A.Frame I where
 toBasis:=b
 wt:=wt
 zcv:=by
   let:=Module.Finite.finite_basis b
   let:=Fintype.ofFinite I
   intro a
   constructor
   · intro ha i
     obtain ⟨n,hn⟩:=zdn.mp ha
     exact ⟨_,L.zfh (h _ a hn i)⟩
   · intro ha
     rw [← b.sum_repr a]
     refine A.reg.sum_mem fun i _ => ?_
     obtain ⟨p,hp⟩:=ha i
     rw [← hp,IsScalarTower.algebraMap_smul]
     exact A.reg.smul_mem (hb i).1 _
 qc:=by
   let:=Module.Finite.finite_basis b
   let:=Fintype.ofFinite I
   intro a n
   refine ⟨h _ _,fun ha => ?_⟩
   rw [← b.sum_repr a]
   exact (A.W n).sum_mem fun i _ => by simpa using zpw (ha i) (hb i)
@[simp] lemma Frame.zGJ:(Frame.zgC b wt hb h).toBasis= b:=rfl
@[simp] lemma Frame.zIt:(Frame.zgC b wt hb h).wt= wt:=rfl
end
variable [Fintype I]
lemma zue (g:I→ A) (wt:I→ ℕ)
   (hcard:Fintype.card I= A.deg)
   (hg : ∀ i,g i∈ A.W (wt i))
   (h : ∀ n (a:A),a∈ A.W n →
     ∃ c:I→ L.R,(∀ i,c i∈ L.Bdd (n-wt i))∧ ∑ i,c i • g i= a) :
   ∃ F:A.Frame I,(∀ i,F i= g i)∧ F.wt= wt:=by
 have hs : ⊤≤ Submodule.span L.R (Set.range g):=by
   intro a _
   obtain ⟨m,ha⟩:=zeG a
   obtain ⟨n,hn⟩:=zdn.mp ha
   obtain ⟨c,_,hc⟩:=h _ _ hn
   rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,_root_.map_pow] at hc
   rw [← Submodule.smul_mem_iff_of_isUnit _ (L.zaP.pow m),← hc]
   exact Submodule.sum_mem _ fun i _ =>
     Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
 let b:=basisOfTopLeSpanOfCardEqFinrank g hs hcard
 have hb : ⇑b= g:=coe_basisOfTopLeSpanOfCardEqFinrank ..
 rw [← hb] at hg h ⊢
 refine ⟨Frame.zgC b wt hg ?_,fun _ => rfl,rfl⟩
 intro n a ha i
 obtain ⟨c,hc,rfl⟩:=h n a ha
 classical
 simpa [Finsupp.single_apply] using hc i
lemma zsD {x:k} (hx:L.d.eval x≠ 0)
   (g:I→ A) (wt:I→ ℕ)
   (hcard:Fintype.card I= A.deg)
   (hg : ∀ i,g i∈ A.W (wt i))
   (h : ∀ (n:ℕ) (a:A),a∈ A.W n →
     ∃ c:I→ k,(∀ i,n < wt i→ c i= 0) ∧
       ∃ b:A,a - ∑ i,c i • g i= (X - C x) • b) :
   ∃ F:A.Frame I,(∀ i,F i= g i)∧ F.wt= wt:=by
 refine zue g wt hcard hg ?_
 intro n
 induction n using (measure (fun n:ℤ => (n+1).toNat)).wf.induction with
 | h n ih =>
   intro a ha
   rcases lt_or_ge n 0 with hn|hn
   · rw [A.zjS hn,Submodule.mem_bot] at ha
     exact ⟨0,by simp [ha]⟩
   lift n to ℕ using hn
   obtain ⟨c,hc,b,hb⟩:=h n a ha
   have hb':b∈ A.W ((n:ℤ)-1):=by
     rw [← zyH hx,← hb]
     refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
     rcases le_or_gt (wt i) n with hi|hi
     · exact (A.W n).smul_mem _ (A.zY (Int.ofNat_le.mpr hi) (hg i))
     · simp [hc i hi]
   have lt:((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat:=by omega
   obtain ⟨d,hd,hd'⟩:=ih ((n:ℤ)-1) lt b hb'
   refine ⟨fun i => algebraMap k[X] L.R (X-C x)* d i+ algebraMap k L.R (c i),fun i => ?_,?_⟩
   · apply Submodule.add_mem
     · have hf:algebraMap k[X] L.R (X-C x)∈ L.Bdd 1:=by simp [-map_sub]
       convert L.zoW hf (hd i) using 2
       omega
     · rcases le_or_gt (wt i) n with hi|hi
       · rw [IsScalarTower.algebraMap_apply k k[X] L.R,Polynomial.algebraMap_eq]
         simp [hi]
       · simp [hc i hi]
   · simp only [add_smul,mul_smul,Finset.sum_add_distrib,IsScalarTower.algebraMap_smul]
     rw [← Finset.smul_sum,hd',← hb,sub_add_cancel]
end Ztv.ze.Cover
namespace Ztv
open Module
variable {k V I:Type*} [Field k] [AddCommGroup V] [Module k V]
 [FiniteDimensional k V] [Fintype I]
lemma zkE (s:ℕ→ Set V)
   (hs:Submodule.span k (⋃ n,s n) = ⊤)
   (hI:Fintype.card I= finrank k V) :
   ∃ (b:Basis I k V) (w:I→ ℕ),(∀ i,b i∈ s (w i)) ∧
     ∀ n,∀ x∈ s n,∀ i,n < w i→ b.repr x i= 0:=by
 classical
 have hex : ∃ N,∃ (b:Basis I k V) (w:I→ ℕ),
     (∀ i,b i∈ s (w i))∧ ∑ i,w i= N:=by
   obtain ⟨t,ht,hsp,hli⟩:=exists_linearIndependent k (⋃ n,s n)
   let b:=Basis.mk hli (by rw [Subtype.range_coe,hsp,hs])
   let:=Module.Finite.finite_basis b
   let:=Fintype.ofFinite t
   let e:I ≃ t:=Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
   choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
   exact ⟨_,b.reindex e.symm,w,by simpa [b],rfl⟩
 obtain ⟨b,w,hb,hw⟩:=Nat.find_spec hex
 refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
 by_contra hne
 have:Nonempty I:=⟨i⟩
 have hli:=b.linearIndependent.update i x
   ⟨1,one_mem _,b.repr x,mem_nonZeroDivisors_of_ne_zero hne,by simp⟩
 have hlt : ∑ j,Function.update w i n j < ∑ j,w j:=by
   refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,by simpa⟩
   by_cases hj:j= i
   · simpa [hj] using hi.le
   · simp [hj]
 rw [hw] at hlt
 refine Nat.find_min hex hlt ⟨Basis.mk hli
   (hli.span_eq_top_of_card_eq_finrank hI).ge,Function.update w i n,fun j => ?_,rfl⟩
 by_cases hj:j= i
 · simpa [hj]
 · simpa [hj] using hb j
end Ztv
namespace Ztv.ze.Cover
open Polynomial Module
variable {k:Type} [Field k] {L:Line k} (A:Cover L)
namespace Eval
variable {x:k} (hx:L.d.eval x≠ 0)
def point:Sol (RingHom.id k) L.R :=
 L.eval _ _ hx.isUnit
lemma zps (f:k[X]) :
   point hx (algebraMap k[X] L.R f)= f.eval x:=by
 erw [point,Line.jo,Line.zas]
 rfl
lemma zzV {r:L.R} (h:point hx r= 0) :
   algebraMap k[X] L.R (X - C x) ∣ r:=by
 obtain ⟨n,f,hf⟩:=IsLocalization.Away.surj L.d r
 have hd:X - C x ∣ f :=
   dvd_iff_isRoot.mpr (by rw [IsRoot,← zps hx,← hf,_root_.map_mul,h,zero_mul])
 rw [← (L.zaP.pow n).dvd_mul_right,hf]
 exact _root_.map_dvd _ hd
def eval:A →ₗ[k] (Fin A.deg→ k) where
 toFun a i:=point hx (A.basis.repr a i)
 map_add' a b:=funext fun i => by simp
 map_smul' r a:=funext fun i => by
   simp only [← IsScalarTower.algebraMap_smul (R:=k) L.R r a,map_smul,
     Finsupp.smul_apply,smul_eq_mul]
   simp
lemma zxW (f:k[X]) (a:A) :
   eval A hx (f • a)= f.eval x • eval A hx a:=by
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R]
 funext i
 change point hx (A.basis.repr (_ • a) i)= _
 rw [map_smul,Finsupp.smul_apply,smul_eq_mul,_root_.map_mul,zps]
 rfl
lemma surj:Function.Surjective (eval A hx):=by
 intro v
 exact ⟨∑ i,algebraMap k L.R (v i) • A.basis i,funext fun j => by
   change point hx (A.basis.repr (∑ i,algebraMap k L.R (v i) • A.basis i) j)= _
   simp only [map_sum,map_smul,Basis.repr_self,Finsupp.finsetSum_apply,
     Finsupp.smul_apply,smul_eq_mul]
   simp [Finsupp.single_apply,apply_ite (point hx)]⟩
lemma kernel {a:A} (h:eval A hx a= 0) :
   ∃ b:A,a= (X - C x) • b:=by
 choose r hr using fun i => zzV hx (r:=A.basis.repr a i) (congrFun h i)
 exact ⟨∑ i,r i • A.basis i,by
   rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,Finset.smul_sum]
   simp_rw [← mul_smul,← hr]
   rw [Basis.sum_repr]⟩
variable [CharZero k]
lemma exists_lift (v:Fin A.deg→ k) :
   ∃ n:ℕ,∃ a∈ A.W n,eval A hx a= v:=by
 obtain ⟨a,ha⟩:=surj A hx v
 obtain ⟨m,hm⟩:=zeG a
 obtain ⟨n,hn⟩:=zdn.mp hm
 exact ⟨n,_,(A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn,by
   rw [map_smul,zxW,ha,eval_pow,inv_smul_smul₀ (pow_ne_zero _ hx)]⟩
end Eval
variable [CharZero k]
lemma zmd (s:ℕ→ Set A)
   (hs : ∀ n:ℕ,Submodule.span k (s n)= A.W n) :
   ∃ F:A.Frame (Fin A.deg),∀ i,F i∈ s (F.wt i):=by
 obtain ⟨x,hx⟩ : ∃ x,L.d.eval x≠ 0:=by
   by_contra! h
   have:Infinite k:=Infinite.of_injective _ Nat.cast_injective
   exact L.ne (Polynomial.funext fun x => by simp [h])
 let E:=Eval.eval A hx
 have hall:Submodule.span k (⋃ n,E '' s n) = ⊤ := by
   refine top_unique fun v _ => ?_
   obtain ⟨n,a,ha,rfl⟩:=Eval.exists_lift A hx v
   apply Submodule.span_mono (Set.subset_iUnion _ n)
   rw [← Submodule.map_span,hs]
   exact ⟨a,ha,rfl⟩
 obtain ⟨b,w,hb,hmin⟩:=zkE (I:=Fin A.deg) _ hall (by simp)
 choose g hg hg' using hb
 have hw (i):g i∈ A.W (w i):=by
   rw [← hs]
   exact Submodule.subset_span (hg i)
 obtain ⟨F,hF,hwt⟩:=zsD hx g w (by simp) hw (by
   intro n a ha
   refine ⟨b.repr (E a),fun i hi => ?_,Eval.kernel A hx ?_⟩
   · have hk:A.W n≤ LinearMap.ker (b.coord i ∘ₗ E):=by
       rw [← hs,Submodule.span_le]
       exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
     exact hk ha
   · change E _ = _
     simp [hg'])
 exact ⟨F,by simpa only [hF,hwt]⟩
lemma jx:Nonempty (A.Frame (Fin A.deg)) :=
 (A.zmd (fun n => A.W n) (by simp)).nonempty
def frame:A.Frame (Fin A.deg):=A.jx.some
lemma zee (n:ℤ):Module.Finite k (A.W n) :=
 A.frame.zee n
end Ztv.ze.Cover
namespace Ztv
open Module
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V] {I:Type*}
lemma zuI (f:I→ Dual K V)
   (h : ∀ x:V,(∀ i,f i x= 0)→ x= 0) :
   ∃ (b:Basis (Fin (finrank K V)) K V) (p:Fin (finrank K V)→ I),
     ∀ x j,b.repr x j= f (p j) x:=by
 have hbot:(Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
   refine le_bot_iff.mp fun x hx => h x fun i =>
     (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
 have htop:Submodule.span K (Set.range f) = ⊤ := by
   have:=congrArg Submodule.dualAnnihilator hbot
   rwa [Subspace.dualCoannihilator_dualAnnihilator_eq,Submodule.dualAnnihilator_bot] at this
 obtain ⟨d,w,hd,-⟩:=zkE (k:=K) (I:=Fin (finrank K V))
   (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
 choose p hp using hd
 refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
 rw [Basis.map_repr,LinearEquiv.symm_symm,LinearEquiv.trans_apply,Basis.dualBasis_repr,hp]
 rfl
lemma zsW {S:Type*} (g:S→ K →+* K)
   (f:I→ Dual K V) (h : ∀ x:V,(∀ i,f i x= 0)→ x= 0)
   (hg : ∀ s x,∃ y,∀ i,g s (f i x)= f i y) :
   Submodule.span K {x | ∀ s i,g s (f i x)= f i x} = ⊤ := by
 obtain ⟨b,p,hp⟩:=zuI f h
 apply top_unique
 rw [← b.span_eq]
 refine Submodule.span_mono ?_
 rintro _ ⟨j,rfl⟩ s i
 obtain ⟨y,hy⟩:=hg s (b j)
 have:y= b j:=by
   apply b.repr.injective
   ext l
   rw [hp y,← hy,← hp]
   simp [Finsupp.single_apply]
 rw [hy,this]
end Ztv
namespace Ztv
open scoped TensorProduct
variable {R S A B:Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
 [Algebra R A] [Algebra S B] {σ:R →+* S} {f:A →+* B}
lemma zn.zdb (h:zn σ f):zk σ f:=by
 let:=σ.toAlgebra
 change zn (algebraMap R S) f at h
 exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)
end Ztv
namespace Ztv.ze
open Module Polynomial
variable {k K E:Type} [Field k] [Field K] [Field E]
 {L:Line k} {M:Line K} {N:Line E}
 {σ:k →+* K} {τ:k →+* E}
lemma Line.Change.zDg
   (u:Change σ L M) (v:Change τ L N)
   (ρ:K →+* E) (h:ρ.comp σ= τ) :
   Change ρ M N :=
 ⟨by rw [u.d,Polynomial.map_map,h,v.d]⟩
namespace Cover.Change
variable {A:Cover L} {B:Cover M} {D:Cover N}
 (u:Change σ A B)
def zgt (v:Change τ A D) (ρ:K →+* E) (h:ρ.comp σ= τ) :
   Change ρ B D :=
 let g:=B.zql (u.line.zDg v.line ρ h)
 (ofEquiv (((g.comp u).ofEq h).compare v)).comp g
@[simp] lemma zGW (v:Change τ A D) (ρ:K →+* E) (h) (a:A) :
   u.zgt v ρ h (u a)= v a :=
 zdx ..
def jW {I:Type*} (b:Basis I k A):Basis I K B:=u.zA.basis b
@[simp] lemma zAr {I:Type*} (b:Basis I k A) (i:I) :
   u.jW b i= u (b i):=u.zA.basis_apply ..
lemma zoS {I:Type*} (b:Basis I k A) (a:A) (i:I) :
   (u.jW b).repr (u a) i= σ (b.repr a i):=u.zA.basis_repr ..
lemma zzv {I:Type*} (b:Basis I k A)
   (v:Change τ A D) (ρ:K →+* E) (h) (z:B) (i:I) :
   (v.jW b).repr (u.zgt v ρ h z) i= ρ ((u.jW b).repr z i):=by
 have he:(u.zgt v ρ h).jW (u.jW b)= v.jW b :=
   DFunLike.ext _ _ (by simp)
 rw [← he,zoS]
lemma mem_range_iff {I:Type*} (b:Basis I k A) (z:B) :
   z∈ Set.range u↔ ∀ i,(u.jW b).repr z i∈ Set.range σ:=by
 constructor
 · rintro ⟨a,rfl⟩ i;exact ⟨_,(u.zoS b a i).symm⟩
 · intro h
   choose c hc using h
   let d:=(u.jW b).repr z
   refine ⟨∑ i∈ d.support,c i • b i,?_⟩
   simp only [map_sum,u.smul,hc,← u.zAr]
   exact (u.jW b).linearCombination_repr z
variable [CharZero k] (n:ℤ)
lemma zwO [IsAlgClosed K] :
   Submodule.span K (u '' (A.W n:Set A))= B.W n:=by
 let:=σ.toAlgebra
 have:=charZero_of_injective_ringHom σ.injective
 have:=B.zee n
 let b:=Basis.ofVectorSpace k A
 let c:=u.jW b
 let g (s:K ≃ₐ[k] K):K →+* K:=s.toAlgHom.toRingHom
 let f:=fun i => (c.coord i) ∘ₗ (B.W n).subtype
 have h:=zsW g f (fun x hx =>
   Subtype.ext (c.repr.injective (by ext i;simpa [f] using hx i))) (by
     intro s x
     let v:=u.zgt u (g s) (DFunLike.ext _ _ s.commutes)
     exact ⟨⟨v x.val,v.W_iff.mpr x.property⟩,fun i => (u.zzv ..).symm⟩)
 apply le_antisymm
 · refine Submodule.span_le.mpr ?_
   rintro _ ⟨x,hx,rfl⟩
   exact u.W_iff.mpr hx
 rw [← Submodule.map_subtype_top (B.W n),← h,Submodule.map_span]
 refine Submodule.span_mono ?_
 rintro _ ⟨x,hx,rfl⟩
 obtain ⟨a,ha⟩:=(u.mem_range_iff b x).mpr
   fun i => (zqV.zCS k _).mp fun s => hx s i
 exact ⟨a,u.W_iff.mp (ha.symm ▸ x.property),ha⟩
omit [CharZero k] in
lemma zdb:zk σ u:=u.zA.zdb
lemma zEV :
   Submodule.span K (u '' (A.W n:Set A))= B.W n:=by
 let v:=B.change (algebraMap K (AlgebraicClosure K))
 have:=charZero_of_injective_ringHom σ.injective
 ext b
 rw [← v.zdb.zsl,← Set.image_comp]
 change _∈ Submodule.span _ ((v.comp u) '' _)↔ _
 rw [(v.comp u).zwO,v.W_iff]
def zgN:A.W n →ₛₗ[σ] B.W n :=
 u.zdb.linearMap.restrict fun _ h => u.W_iff.mpr h
@[simp] lemma zBF (a:A.W n):(u.zgN n a:B)= u a:=rfl
def frame {I:Type} (F:A.Frame I):B.Frame I :=
 haveI:=charZero_of_injective_ringHom σ.injective
 .zgC (u.basis F.toBasis) F.wt
   (fun i => by rw [u.basis_apply,u.W_iff];exact F.zaT _)
   (by
     intro m z hz i
     rw [← u.zEV m] at hz
     induction hz using Submodule.span_induction with
     | mem x hx =>
       obtain ⟨a,ha,rfl⟩:=hx
       rw [u.basis_repr]
       obtain ⟨p,hp,he⟩:=L.zap.mp (F.qc.mp ha i)
       rw [← he,u.line.zjB,M.jM,natDegree_map]
       exact fun h => hp fun hz => h (by simp [hz])
     | zero => simp
     | add => simp only [map_add,Finsupp.add_apply];exact Submodule.add_mem _ ‹_› ‹_›
     | smul c x _ ih =>
       rw [← IsScalarTower.algebraMap_smul M.R c x,map_smul,Finsupp.smul_apply,
         IsScalarTower.algebraMap_smul]
       exact Submodule.smul_mem _ _ ih)
variable {I:Type} (F:A.Frame I)
@[simp] lemma znB:(u.frame F).toBasis= u.basis F.toBasis:=rfl
@[simp] lemma zoP (i:I):u.frame F i= u (F i):=u.basis_apply ..
@[simp] lemma zDI:(u.frame F).wt= F.wt:=rfl
lemma zzH (s:F.zaW n) :
   (u.frame F).zar n s= u.zgN n (F.zar n s):=by
 apply Subtype.ext
 erw [Frame.zix,zBF,Frame.zix]
 simp
include u in
lemma zaI :
   finrank K (B.W n)= finrank k (A.W n):=by
 rw [(u.frame A.frame).zaI,A.frame.zaI,zDI]
def zEU:A.reg →+* B.reg where
 toFun a:=⟨u a,u.zqQ.mpr a.2⟩
 map_zero':=Subtype.ext (map_zero u)
 map_one':=Subtype.ext (map_one u)
 map_add' _ _:=Subtype.ext (map_add u _ _)
 map_mul' _ _:=Subtype.ext (map_mul u _ _)
@[simp] lemma zHN (a:A.reg) :
   (u.zEU a:B)= u a:=rfl
end Cover.Change
namespace Cover
open LaurentSeries
variable {A:Cover L} {a:A}
lemma zpn {f:k[X]} (hf:IsUnit (algebraMap k[X] L.R f))
   (hd:(L.d.map σ).Splits)
   (h : ∀ y,L.d.eval₂ σ y= 0 → ∃ e,A.zs σ (some y) e ∧
     ∀ p:A.Branch σ (some y) e,
       zc (p.val a) ((rootMultiplicity y (f.map σ):ℤ)* e)) :
   ∃ b∈ A.reg,f • b= a:=by
 have hu:IsUnit (algebraMap k[X] A f):=by
   rw [IsScalarTower.algebraMap_apply k[X] L.R A]
   exact hf.map _
 obtain ⟨b,hb⟩:=hu.dvd (a:=a)
 refine ⟨b,zdA hd (fun y hy => ?_),(Algebra.smul_def ..).trans hb.symm⟩
 obtain ⟨e,he,ho⟩:=h y hy
 refine ⟨e,he,fun p => ?_⟩
 specialize ho p
 rw [hb,IsScalarTower.algebraMap_apply k[X] L.R A,_root_.map_mul,
   p.algebraMap_apply] at ho
 exact zfB (hf.map _ |>.ne_zero) ho (by rw [Line.zaZ,add_zero])
variable [CharZero k]
lemma zDC {n:ℤ} (hd:(L.d.map σ).Splits)
   (h : ∀ y,L.d.eval₂ σ y= 0 → ∃ e,A.zs σ (some y) e ∧
     ∀ p:A.Branch σ (some y) e,
       zc (p.val a) ((rootMultiplicity y (L.d.map σ):ℤ)* e))
   {e:ℕ+} (he:A.zs σ none e)
   (hi : ∀ p:A.Branch σ none e,zc (p.val a) (-n* e)) :
   ∃ b∈ A.W (n - L.d.natDegree),L.d • b= a:=by
 obtain ⟨b,hb,rfl⟩:=zpn L.zaP hd h
 exact ⟨b,(zjc L.ne hb).mp (he.qc.mpr ⟨A.reg.smul_mem hb _,hi⟩),rfl⟩
variable [IsAlgClosed k] {x:k} {e:ℕ+}
lemma zuG (hx:L.d.eval x= 0) (he:A.zs (.id k) (some x) e)
   (ha:a∈ A.reg) (h : ∀ p:A.Branch (.id k) (some x) e,zc (p.val a) e) :
   ∃ b∈ A.reg,(X-C x) • b= a:=by
 have hu:IsUnit (algebraMap k[X] L.R (X-C x)) :=
   isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.zaP
 refine zpn (σ:=RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
 classical
 rw [Polynomial.map_id,rootMultiplicity_X_sub_C]
 split
 · subst y
   exact ⟨e,he,by simpa using h⟩
 · obtain ⟨d,hd⟩:=A.jl (.id k) (some y)
   exact ⟨d,hd,fun p => by simpa using p.zaz ha⟩
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Taylor
open PowerSeries
variable {R A S:Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]
private lemma zjP {f g:S⟦X⟧} :
   Ideal.Quotient.mk (.span {X}) f= Ideal.Quotient.mk (.span {X}) g ↔
   constantCoeff f= constantCoeff g:=by
 rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem,Ideal.mem_span_singleton,X_dvd_iff,
   map_sub,sub_eq_zero]
section
variable [Algebra.FormallySmooth R A]
   (base:R →+* S⟦X⟧) (init:A →+* S)
   (h : ∀ r:R,constantCoeff (base r)= init (algebraMap R A r))
include h in
lemma exists_lift :
   ∃ f:A →+* S⟦X⟧,
   (∀ r,f (algebraMap R A r)= base r)∧ ∀ a,constantCoeff (f a)= init a:=by
 let:=base.toAlgebra
 let I:Ideal S⟦X⟧ := .span {X}
 let q:A →ₐ[R] S⟦X⟧ ⧸ I :=
   { ((Ideal.Quotient.mk I).comp C).comp init with
       commutes':=by
         intro r
         apply zjP.mpr
         exact (constantCoeff_C _).trans (h r).symm}
 obtain ⟨f,hf⟩:=Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
 exact ⟨f.toRingHom,f.commutes,
   fun a => (zjP.mp (AlgHom.congr_fun hf a)).trans (constantCoeff_C _)⟩
def lift:A →+* S⟦X⟧ :=
 (exists_lift base init h).choose
@[simp] lemma lift_algebraMap (r:R):lift base init h (algebraMap R A r)= base r :=
 (exists_lift base init h).choose_spec.1 r
@[simp] lemma zFW (a:A):constantCoeff (lift base init h a)= init a :=
 (exists_lift base init h).choose_spec.2 a
end
variable (R) in
lemma ext [Algebra.FormallyUnramified R A] {f g:A →+* S⟦X⟧}
   (h : ∀ r:R,f (algebraMap R A r)= g (algebraMap R A r))
   (h0 : ∀ a,constantCoeff (f a)= constantCoeff (g a)):f= g:=by
 let:=(g.comp (algebraMap R A)).toAlgebra
 let f':A →ₐ[R] S⟦X⟧ := { f with commutes':=h}
 let g':A →ₐ[R] S⟦X⟧ := { g with commutes':=fun _ => rfl}
 suffices f'= g' from congrArg AlgHom.toRingHom this
 let I:Ideal S⟦X⟧ := .span {X}
 apply Algebra.FormallyUnramified.ext_of_iInf I _ (fun a => zjP.mpr (h0 a))
 simpa using (inferInstance:IsHausdorff I S⟦X⟧).iInf_pow_smul
end Ztv.ze.Taylor
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
open scoped Polynomial
open PowerSeries
variable {k:Type} [Field k] {L:Line k} (A:Cover L)
variable {M:Type*} [CommRing M] {ι:k →+* M}
lemma zfT:Algebra.Etale k[X] A:=by
 have:=Algebra.Etale.of_isLocalizationAway (A:=L.R) L.d
 exact Algebra.Etale.comp _ L.R _
local instance:type_of% @zfT := @zfT
section Taylor
variable (p:A.Pt ι)
private lemma ziw :
   ∃ g:A.Pt (C.comp ι),
     (∀ f:k[X],g (algebraMap _ _ f) =
       (Polynomial.taylor (A.z p) (f.map ι):M⟦X⟧)) ∧
     ∀ x,constantCoeff (g x)= p x:=by
 let base:=Polynomial.coeToPowerSeries.ringHom.comp
   ((Polynomial.taylorAlgHom (A.z p)).toRingHom.comp (Polynomial.mapRingHom ι))
 have hb (f:k[X]):base f= Polynomial.taylor (A.z p) (f.map ι):=rfl
 have hc (f:k[X]):constantCoeff (base f)= p.toRingHom (algebraMap _ _ f):=by
   rw [hb,← coeff_zero_eq_constantCoeff,Polynomial.coeff_coe,
       Polynomial.taylor_coeff_zero,Polynomial.eval_map,
       IsScalarTower.algebraMap_apply _ L.R]
   exact (L.jo (A.res p) f).symm
 obtain ⟨g,hg,hg0⟩:=Taylor.exists_lift _ _ hc
 have hm (c:k):g (algebraMap k A c)= (C.comp ι) c:=by
   rw [IsScalarTower.algebraMap_apply k k[X],hg,hb]
   simp
 exact ⟨⟨g,hm⟩,hg,hg0⟩
def taylor:A.Pt (C.comp ι):=(ziw A p).choose
lemma ziT (f:k[X]) :
   A.taylor p (algebraMap _ _ f)= Polynomial.taylor (A.z p) (f.map ι) :=
 (ziw A p).choose_spec.1 f
@[simp] lemma zeI (x:A) :
   constantCoeff (A.taylor p x)= p x :=
 (ziw A p).choose_spec.2 x
lemma zvm (x:A) :
   coeff 0 (A.taylor p x)= p x:=by simp
@[simp] lemma zcP:A.taylor p A.t= C (A.z p)+ X:=by
 rw [A.zat,ziT,add_comm]
 simp
lemma zdj (c:k) :
   A.taylor p (algebraMap k A c)= C (ι c) :=
 Sol.commutes _ _
lemma ziU (c:k) (x:A) :
   A.taylor p (c • x)= ι c • A.taylor p x:=by
 rw [Algebra.smul_def,map_mul,zdj,smul_eq_C_mul]
lemma zed (f:A →+* M⟦X⟧)
   (hk : ∀ c:k,f (algebraMap k A c)= C (ι c))
   (ht:f A.t= C (A.z p)+ X)
   (h0 : ∀ x,constantCoeff (f x)= p x)
   (x:A):A.taylor p x= f x:=by
 suffices (A.taylor p).toRingHom= f from DFunLike.congr_fun this x
 apply Taylor.ext k[X] _ (fun x => (zeI ..).trans (h0 x).symm)
 suffices (A.taylor p).toRingHom.comp (algebraMap k[X] A) =
     f.comp (algebraMap k[X] A) from DFunLike.congr_fun this
 apply Polynomial.ringHom_ext
 · intro c
   simp only [RingHom.comp_apply,← Polynomial.algebraMap_eq,
     ← IsScalarTower.algebraMap_apply,hk]
   exact zdj ..
 · simp only [RingHom.comp_apply,← zat,ht,Sol.coe_toRingHom,zcP]
@[simp] lemma zpz {N:Type*} [CommRing N] (σ:M →+* N) (x:A) :
   A.taylor (p.map σ) x= PowerSeries.map σ (A.taylor p x):=by
 apply zed _ _ ((PowerSeries.map σ).comp (A.taylor p).toRingHom) _ _ _ x <;>
   simp [z]
 intro y
 rw [← coeff_zero_eq_constantCoeff,coeff_map,zvm]
@[simp] lemma zBy {ι':k →+* M} (e:ι= ι') (x:A) :
   A.taylor (p.ofEq e) x= A.taylor p x:=by
 subst e;rfl
variable {A}
@[simp] lemma zpd {B:Cover L} (f:A →ₐ[L.R] B) (q:B.Pt ι) (x:A) :
   A.taylor (pull f q) x= B.taylor q (f x):=by
 apply zed _ _ ((B.taylor q).toRingHom.comp f.toRingHom) _ _ _ x
 · intro c
   rw [RingHom.comp_apply,
       show f.toRingHom (algebraMap _ _ c)= _ from (f.restrictScalars k).commutes c]
   exact zdj ..
 · rw [RingHom.comp_apply,
       show f.toRingHom A.t= B.t from f.commutes _,zgJ]
   exact zcP ..
 · simp
end Taylor
section Hasse
def τ:A.Pt (C.comp (algebraMap k A)) :=
 A.taylor ⟨RingHom.id A,fun _ => rfl⟩
@[simp] lemma zJy:A.τ A.t= C A.t+ X:=zcP _ _
lemma zEL (f:k[X]) :
   A.τ (algebraMap _ _ f)= Polynomial.taylor A.t (f.map (algebraMap _ _)) :=
 ziT _ _ _
@[simp] lemma zhI (x:A):constantCoeff (A.τ x)= x :=
 zeI _ _ _
lemma zwV (p:A.Pt ι) (x:A) :
   A.taylor p x= PowerSeries.map p.toRingHom (A.τ x):=by
 let gen:A.Pt (algebraMap k A):=⟨RingHom.id _,fun _ => rfl⟩
 have e:p.toRingHom.comp (algebraMap k A)= ι:=RingHom.ext p.commutes
 calc
   _ = A.taylor ((gen.map p.toRingHom).ofEq e) x:=rfl
   _ = _:=(zBy ..).trans (zpz ..)
def hasse (n:ℕ):A →ₗ[k] A where
 toFun x:=coeff n (A.τ x)
 map_add' _ _:=by simp
 map_smul' c x:=by
   simp [Algebra.smul_def]
lemma zcJ (n:ℕ) (x:A):coeff n (A.τ x)= A.hasse n x:=by rfl
lemma zaA (n:ℕ) (p:A.Pt ι) (x:A) :
   coeff n (A.taylor p x)= p (A.hasse n x):=by
 rw [zwV,coeff_map];rfl
@[simp] lemma zIq (x:A):A.hasse 0 x= x:=by
 rw [← zcJ,coeff_zero_eq_constantCoeff,zhI]
lemma zqC (f:k[X]):Polynomial.aeval A.t f= algebraMap _ _ f:=by
 have:Polynomial.aeval A.t= IsScalarTower.toAlgHom k k[X] A :=
   Polynomial.algHom_ext (by simp [A.zat])
 rw [this];rfl
lemma zCe (n:ℕ) (f:k[X]) :
   A.hasse n (algebraMap _ _ f)= algebraMap _ _ (Polynomial.hasseDeriv n f):=by
 have e:Polynomial.hasseDeriv n (f.map (algebraMap k A)) =
     (Polynomial.hasseDeriv n f).map (algebraMap k A):=by
   ext i
   simp [Polynomial.hasseDeriv_coeff]
 rw [← zcJ,zEL,Polynomial.coeff_coe,Polynomial.taylor_coeff,e,
     Polynomial.eval_map,← Polynomial.aeval_def,zqC]
lemma zwu {k':Type} [Field k'] {L':Line k'} (B:Cover L')
   (σ:k →+* k') (f:A →+* B)
   (hk : ∀ c,f (algebraMap k A c)= algebraMap k' B (σ c)) (ht:f A.t= B.t)
   (n:ℕ) (x:A):B.hasse n (f x)= f (A.hasse n x):=by
 let p:A.Pt ((algebraMap k' B).comp σ):=⟨f,hk⟩
 have:A.taylor p x= B.τ (f x):=by
   apply zed _ _ (B.τ.toRingHom.comp f) _ _ _ x
   · simp [hk]
   · simp [z,p,ht]
   · simp [p]
 rw [← zcJ,← this,zaA];rfl
end Hasse
section Derivation
def δ:Derivation k A A :=
 Derivation.mk' (A.hasse 1) fun x y => by
   rw [← zcJ,map_mul,coeff_one_mul,zhI,zhI,
       zcJ,zcJ,smul_eq_mul,smul_eq_mul,add_comm]
   exact congrArg₂ _ (mul_comm ..) (mul_comm ..)
lemma zpO (x:A):A.hasse 1 x= A.δ x:=by rfl
lemma zEK (f:k[X]) :
   A.δ (algebraMap _ _ f)= algebraMap _ _ (Polynomial.derivative f):=by
 rw [← zpO,zCe,Polynomial.hasseDeriv_one]
@[simp] lemma zrt:A.δ A.t= 1:=by
 rw [A.zat,zEK,Polynomial.derivative_X,map_one]
open KaehlerDifferential
variable {N:Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
omit [IsScalarTower k A N] in
private lemma zxm (d:Derivation k A N) (ht:d A.t= 0)
   (x:A):d x= 0:=by
 let:=Module.compHom N (algebraMap k[X] A)
 let:IsScalarTower k[X] A N := .of_algebraMap_smul fun _ _ => rfl
 let d':Derivation k[X] A N:={
   toFun:=d
   map_add':=map_add d
   map_smul':=by
     intro f a
     have:d (algebraMap k[X] A f)= 0:=by
       rw [← zqC,Derivation.map_aeval,ht,smul_zero]
     rw [Algebra.smul_def,d.leibniz,this,smul_zero,add_zero]
     rfl
   leibniz':=d.leibniz
   map_one_eq_zero':=d.map_one_eq_zero}
 change d' x= 0
 rw [← Derivation.liftKaehlerDifferential_comp_D]
 rw [Subsingleton.elim (D _ _ x) 0,map_zero]
lemma zma (d:Derivation k A N) (x:A) :
   d x= A.δ x • d A.t:=by
 let d':=(LinearMap.toSpanSingleton A N (d A.t)).compDer A.δ
 have ht:(d - d') A.t= 0:=by
   change d A.t - A.δ A.t • d A.t= 0
   rw [zrt,one_smul,sub_self]
 exact sub_eq_zero.mp (zxm A _ ht x)
def ω:A ≃ₗ[A] Ω[A⁄k]:=by
 refine LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton A _ (D k A A.t))
   A.δ.liftKaehlerDifferential ?_ ?_
 · ext x
   change A.δ.liftKaehlerDifferential (D k A x) • D k A A.t= _
   rw [Derivation.liftKaehlerDifferential_comp_D]
   exact (zma A (D k A) x).symm
 · apply LinearMap.ext
   intro x
   change A.δ.liftKaehlerDifferential (x • D k A A.t)= x
   rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,zrt,smul_eq_mul,mul_one]
lemma zEj (x:A):A.ω x= x • D k A A.t:=by rfl
@[simp] lemma zFg (x:A):A.ω (A.δ x)= D k A x:=by
 rw [zEj];exact (zma ..).symm
@[simp] lemma zIY (x:A):A.ω.symm (D k A x)= A.δ x:=by
 rw [← zFg,LinearEquiv.symm_apply_apply]
end Derivation
section Jets
variable (a:k) (l:ℕ)
def zB:A →ₗ[k] (A.Fiber (.id k) a × Fin l→ k) where
 toFun x i:=coeff (i.2:ℕ) (A.taylor i.1.1 x)
 map_add' _ _:=by ext;simp
 map_smul' _ _:=by ext;simp [ziU]
lemma zbH (x:A) (i) :
   A.zB a l x i= coeff (i.2:ℕ) (A.taylor i.1.1 x):=rfl
lemma zdy (x:A) :
   A.zB a l x= 0 ↔
     ∀ (p:A.Fiber (.id k) a) (n:ℕ),n < l→ coeff n (A.taylor p.1 x)= 0:=by
 constructor
 · intro h p n hn
   exact congrFun h (p,⟨n,hn⟩)
 · intro h
   ext i
   exact h _ _ i.2.2
lemma zhy (p:A.Fiber (.id k) a) (f:k[X]) :
   A.taylor p.1 (algebraMap _ _ f)= Polynomial.taylor a f:=by
 rw [ziT,Polynomial.map_id,p.2]
lemma zhJ (p:A.Fiber (.id k) a) :
   A.taylor p.1 (A.t - algebraMap k A a)= X:=by
 rw [map_sub,zcP,zdj,p.2,RingHom.id_apply,add_sub_cancel_left]
lemma ziZ (x:A) (m:ℕ) (i) :
   A.zB a l ((A.t - algebraMap k A a)^m* x) i =
     if m≤ i.2 then
       A.zB a l x (i.1,⟨i.2 - m,lt_of_le_of_lt (Nat.sub_le ..) i.2.2⟩)
     else 0:=by
 simp only [zbH,map_mul,map_pow,zhJ,coeff_X_pow_mul']
end Jets
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
open HahnSeries LaurentSeries
namespace zoy
variable {k:Type} [Field k] {e:ℕ+}
private lemma average {u:kˣ} (hu:IsPrimitiveRoot (u:k) (e:ℕ))
   {s:k⸨X⸩} (hs:zc s 0) :
   zc (C ((e:ℕ)* s.coeff 0) -
     ∑ i∈ Finset.range e,rescale (u^i) s) e:=by
 refine qu.mpr fun j hj => ?_
 simp only [coeff_sub,coeff_sum,coeff_rescale]
 rcases lt_trichotomy j 0 with h|rfl|h
 · simp [hs.coeff_eq_zero h,h.ne]
 · simp
 lift j to ℕ using h.le
 have hj':=hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
 simp only [zpow_natCast,Units.val_pow_eq_pow_val,← Finset.sum_mul]
 simp_rw [pow_right_comm _ _ j]
 rw [geom_sum_eq hj',pow_right_comm,hu.pow_eq_one]
 simp [show j≠ 0 by omega]
variable [CharZero k] [IsAlgClosed k] {P I:Type} [Fintype I]
 (B:P→ I→ k⸨X⸩)
 (hB : ∀ p i,zc (B p i) 0)
 (hrot : ∀ p (u:kˣ),u^(e:ℕ)= 1 → ∃ q,∀ i,rescale u (B q i)= B p i)
 (hred : ∀ c:I→ k,(∀ p,zc (∑ i,C (c i)* B p i) e) → ∀ i,c i= 0)
include hB hrot hred
lemma zcV (v:I→ k⸨X⸩) (hv : ∀ i,zc (v i) 0)
   (h : ∀ p,zc (∑ i,v i* B p i) e)
   (i:I):(v i).coeff 0= 0:=by
 obtain ⟨x,hx⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
 let u:=Units.mk0 x (hx.ne_zero e.ne_zero)
 have hu:IsPrimitiveRoot (u:k) (e:ℕ):=hx
 have hpow:u^(e:ℕ)= 1:=Units.ext (by simp [hu.pow_eq_one])
 refine (mul_eq_zero.mp (hred (fun i => (e:ℕ)* (v i).coeff 0) ?_ i)).resolve_left (by simp)
 intro p
 have ha:zc (∑ i,(∑ j∈ Finset.range e,rescale (u^j) (v i))* B p i) e:=by
   simp_rw [Finset.sum_mul]
   rw [Finset.sum_comm]
   refine ziE fun j _ => ?_
   obtain ⟨q,hq⟩:=hrot p (u^j) (by rw [pow_right_comm,hpow,one_pow])
   simpa only [map_sum,map_mul,hq] using (h q).rescale (u^j)
 rw [← sub_add_cancel (∑ i,C ((e:ℕ)* (v i).coeff 0)* B p i)
   (∑ i,(∑ j∈ Finset.range e,rescale (u^j) (v i))* B p i)]
 refine zc.add ?_ ha
 rw [← Finset.sum_sub_distrib]
 refine ziE fun i _ => ?_
 rw [← sub_mul]
 exact ((average hu (hv i)).mul (hB p i)).mono (by omega)
lemma bound (v:I→ k⸨X⸩) {n:ℤ}
   (h : ∀ p,zc (∑ i,v i* B p i) n) :
   ∀ i,zc (v i) (n+ (1-e)):=by
 suffices ∀ m,(∀ i,zc (v i) m) → ∀ i,zc (v i) (n+ (1-e)) by
   obtain ⟨m,hm⟩:=zkx v
   exact this m hm
 intro m
 induction m using (measure (fun m => (n+ (1-e) - m).toNat)).wf.induction with
 | h m ih =>
   intro hm
   rcases le_or_gt (n+ (1-e)) m with hm'|hm'
   · exact fun i => (hm i).mono hm'
   have hlt:(n+ (1-e) - (m+1)).toNat < (n+ (1-e) - m).toNat:=by omega
   refine ih (m+1) hlt (fun i => qu.mpr fun j hj => ?_)
   rcases lt_or_eq_of_le (show j≤ m by omega) with hj'|rfl
   · exact (hm i).coeff_eq_zero hj'
   have hzero:=zcV B hB hrot hred (fun i => single (-j) 1* v i)
     (fun i => zcc.mpr (by simpa using hm i)) (by
       intro p
       simp only [mul_assoc,← Finset.mul_sum,zcc]
       exact (h p).mono (by omega)) i
   simpa only [coeff_single_mul,one_mul,zero_sub,neg_neg] using hzero
end zoy
open Polynomial hiding C expand
variable {k K:Type} [Field k] [Field K] {L:Line k} {A:Cover L}
 {ι:k →+* K} {I:Type}
lemma Branch.zDY {x:K} {e:ℕ+}
   (p:A.Branch ι (some x) e)
   (hx:L.d.eval₂ ι x≠ 0) (a:A) :
   zc (p.val a) 0:=by
 obtain ⟨n,hn⟩:=zeG a
 have h:=p.zaz hn
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,Branch.smul] at h
 refine zfB (mt (L.zch ..).mp (pow_ne_zero _ L.ne)) h ?_
 rw [Line.zaZ,rootMultiplicity_eq_zero]
 · simp
 · rw [IsRoot,eval_map,eval₂_pow]
   exact pow_ne_zero _ hx
namespace Frame
variable (F:A.Frame I) {x:Option K} {e:ℕ+}
def shift (x:Option K) (i:I):ℤ :=
 match x with
 | some _ => 0
 | none => F.wt i
def ja (p:A.Branch ι x e) (i:I):K⸨X⸩ :=
 single (F.shift x i* e) 1* p.val (F i)
lemma zva (p:A.Branch ι x e) (i:I) :
   zc (F.ja p i) 0:=by
 rw [ja,zcc]
 cases x with
 | some x => simpa [shift] using p.zaz (F.zep i)
 | none => simpa [shift] using p.zcn (F.zaT i)
lemma zvb (p:A.Branch ι x e) (i:I) (u:Kˣ)
   (hu:u^(e:ℕ)= 1) :
   rescale u (F.ja p i) =
     F.ja (p.rescale u hu) i:=by
 rw [ja,ja,map_mul,zyx,zpow_mul',zpow_natCast,hu]
 simp
def jB (p:A.Branch ι x e) (i:I):K⸨X⸩ :=
 single (-(F.shift x i* e)) 1* p.val (A.traceDual F.toBasis i)
lemma zDc [Fintype I] [DecidableEq (A.Branch ι x e)]
   (he:A.zs ι x e) (p q:A.Branch ι x e) :
   ∑ i,F.jB q i* F.ja p i= if p= q then 1 else 0:=by
 rw [← he.qz.dot F.toBasis p q]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [jB,ja,mul_mul_mul_comm,single_mul_single,neg_add_cancel,mul_one,
   show single 0 (1:K)= (1:K⸨X⸩) from rfl,one_mul,mul_comm]
private lemma zqy [Fintype I] (r:I→ L.R) (i:I) :
   F.repr (∑ j,r j • F j) i= r i:=by
 classical
 simp [Finsupp.single_apply]
section Closed
variable [CharZero k] [IsAlgClosed k] [Fintype I]
private lemma zEf (x:k) (hx:L.d.eval x= 0)
   (he:A.zs (.id k) (some x) e) (c:I→ k)
   (h : ∀ p:A.Branch (.id k) (some x) e,
     zc (∑ i,C (c i)* F.ja p i) e)
   (i:I):c i= 0:=by
 let a := ∑ j,algebraMap k[X] L.R (Polynomial.C (c j)) • F j
 have ha:a∈ A.reg:=A.reg.sum_mem fun j _ => by
   rw [IsScalarTower.algebraMap_smul]
   exact A.reg.smul_mem (F.zep j) _
 obtain ⟨b,hb,hba⟩:=zuG hx he ha (by
   intro p
   simp only [a,map_sum,Branch.smul,Line.zaG,eval₂_C]
   simpa [ja,shift] using h p)
 have hpol:Polynomial.C (c i)= (X - Polynomial.C x)* F.qy i b:=by
   apply L.injective
   rw [_root_.map_mul,F.zdf hb,← smul_eq_mul,← Finsupp.smul_apply,
     ← map_smul,IsScalarTower.algebraMap_smul,hba]
   unfold a
   rw [zqy]
 simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private lemma zEe
   (he:A.zs (.id k) none e) (c:I→ k)
   (h : ∀ p:A.Branch (.id k) none e,
     zc (∑ i,C (c i)* F.ja p i) e)
   (i:I):c i= 0:=by
 obtain ⟨n,hn⟩:=(Set.finite_range F.wt).bddAbove
 have hn (j):F.wt j≤ n:=hn ⟨j,rfl⟩
 let f (j):=Polynomial.C (c j)* X ^ (n - F.wt j)
 let a := ∑ j,algebraMap k[X] L.R (f j) • F j
 have ha:a∈ A.reg:=A.reg.sum_mem fun j _ => by
   rw [IsScalarTower.algebraMap_smul]
   exact A.reg.smul_mem (F.zep j) _
 have hp (p:A.Branch (.id k) none e) :
     p.val a= single (-(n:ℤ)*e) 1 * ∑ j,C (c j)* F.ja p j:=by
   simp only [a,map_sum,Branch.smul,Line.zaG,Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _ => ?_
   simp [f,ja,shift,single_pow,hn,← mul_assoc,single_mul_single,
     show -(((n:ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
 have hw:a∈ A.W ((n:ℤ)-1):=he.qc.mpr ⟨ha,fun p => by
   rw [hp,zcc]
   exact (h p).mono (le_of_eq (by ring))⟩
 have hi:=F.qc.mp hw i
 unfold a at hi
 rw [F.zqy,Line.jM] at hi
 by_contra hz
 have hc:Polynomial.C (c i)≠ 0:=C_ne_zero.mpr hz
 specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
 unfold f at hi
 rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero),natDegree_C,natDegree_X_pow] at hi
 omega
private lemma zsR (x:Option k)
   (he:A.zs (.id k) x e) (p:A.Branch (.id k) x e) (i:I) :
   zc (F.jB p i) (1-e):=by
 have:DecidableEq (A.Branch (.id k) x e):=Classical.typeDecidableEq _
 by_cases hreg : ∃ y,x= some y∧ L.d.eval y≠ 0
 · obtain ⟨y,rfl,hy⟩:=hreg
   rw [jB,zcc]
   exact (p.zDY hy _).mono (by simp [shift];have:=e.pos;omega)
 rw [← zero_add ((1:ℤ)-e)]
 refine zoy.bound F.ja F.zva ?_ ?_ (F.jB p)
   (fun q:A.Branch (.id k) x e => ?_) i
 · intro q u hu
   obtain ⟨r,rfl⟩:=(Branch.zvO u hu).surjective q
   exact ⟨r,fun _ => F.zvb ..⟩
 · cases x with
   | none => exact F.zEe he
   | some x => exact F.zEf x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
 · rw [F.zDc he]
   split
   · exact ziD
   · exact zbd _
omit [CharZero k] [IsAlgClosed k] in
lemma zsi {d:ℕ+} {n:ℤ} {s:k⸨X⸩}
   (h:zc (expand d s) (d*n+ 1)) :
   zc s (n+1):=by
 refine qu.mpr fun j hj => ?_
 rw [← coeff_expand_mul d]
 exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
   (mul_le_mul_of_nonneg_left (by omega) (by positivity)))
private lemma zwA {x:Option k}
   (p:A.Branch (.id k) x e) (i:I) :
   zc (F.jB p i) (1-e):=by
 obtain ⟨d,hd⟩:=A.jl (.id k) x
 rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
 apply zsi (d:=d)
 have hh:=F.zsR x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
 simpa [jB,mul_assoc,mul_left_comm,sub_eq_add_neg,add_comm] using hh
end Closed
variable [CharZero k]
lemma zms (p:A.Branch ι x e) (i:I) :
   zc (F.jB p i) (1-e):=by
 have:=F.finiteIndex
 let:=Fintype.ofFinite I
 let g:=algebraMap K (AlgebraicClosure K)
 let u:=A.change (g.comp ι)
 have:=charZero_of_injective_ringHom (g.comp ι).injective
 rw [← zuh g.injective]
 have hh:=(u.frame F).zwA
   ((u.branch (.id _) _ _).symm (p.map g)) i
 have he:(u.frame F).shift (x.map g) i= F.shift x i:=by
   cases x <;> rfl
 rw [jB,he,u.znB,u.traceDual,u.basis_apply,
   u.zlH,Branch.map_apply] at hh
 rwa [jB,map_mul,znI,map_one]
lemma zyD {x:K} (p:A.Branch ι (some x) e) (i:I) :
   zc (p.val (A.traceDual F.toBasis i)) (1-e):=by
 simpa [jB,shift] using F.zms p i
lemma zyC (p:A.Branch ι none e) (i:I) :
   zc (p.val (A.traceDual F.toBasis i)) (((F.wt i:ℤ)-1)*e+ 1):=by
 have h:=F.zms p i
 rw [jB,zcc,shift] at h
 exact h.mono (le_of_eq (by ring))
lemma zmv (i:I) :
   L.d • A.traceDual F.toBasis i∈ A.reg:=by
 let g:=algebraMap k (AlgebraicClosure k)
 refine zdA (ι:=g) (IsAlgClosed.splits _) fun y hy => ?_
 obtain ⟨e,he⟩:=A.jl g (some y)
 refine ⟨e,he,fun p => ?_⟩
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,Branch.smul]
 refine ((jm _).mul (F.zyD p i)).mono ?_
 have h:1≤ rootMultiplicity y (L.d.map g) :=
   (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
     (by rw [IsRoot,eval_map];exact hy)
 have:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0≤ (e:ℤ) by positivity)
 rw [Line.zaZ]
 omega
lemma zlZ (p:A.Branch ι none e) (i:I) :
   zc (p.val (L.d • A.traceDual F.toBasis i))
     (-((L.d.natDegree:ℤ)+1-F.wt i)*e+ 1):=by
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,Branch.smul]
 exact ((jm _).mul (F.zyC p i)).mono (le_of_eq (by
   rw [Line.zfe];ring))
lemma zny (i:I) :
   L.d • A.traceDual F.toBasis i∈ A.W ((L.d.natDegree:ℤ)+1-F.wt i) :=
 Cover.qc.mpr ⟨F.zmv i,
   fun _ _ _ _ p => (F.zlZ p i).mono (by omega)⟩
lemma zgM (i:I):F.wt i≤ L.d.natDegree:=by
 by_contra! h
 obtain ⟨e,he⟩:=A.jl (algebraMap k (AlgebraicClosure k)) none
 have hh:0≤ -((L.d.natDegree:ℤ)+1-F.wt i)*e :=
   mul_nonneg (by omega) (by positivity)
 have hz:=he.zero (F.zmv i)
   (fun p => (F.zlZ p i).mono (by omega))
 rw [← IsScalarTower.algebraMap_smul (R:=k[X]) L.R] at hz
 exact (A.traceDual F.toBasis).ne_zero i
   (L.zaP.smul_left_cancel.mp (hz.trans (smul_zero _).symm))
variable [Fintype I]
end Frame
open TensorProduct Module
variable {e:ℕ+}
namespace zFi
def zDj (ι:k →+* K) (e:ℕ+):k⸨X⸩ →+* K⸨X⸩ :=
 (expand e).toRingHom.comp (mapHom ι)
@[simp] lemma zGK (v:k⸨X⸩) :
   zDj ι e v= expand e (mapHom ι v):=rfl
end zFi
namespace Frame
variable [CharZero k] (F:A.Frame I)
end Frame
end Ztv.ze.Cover
namespace LaurentSeries
open HahnSeries
variable {R:Type*} [CommRing R]
def zgK:R⸨X⸩ →ₗ[R] R⸨X⸩ :=
 LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R
lemma zAX (s:R⸨X⸩):zgK s= single 1 1* derivative R s:=rfl
@[simp] lemma zHW (s:R⸨X⸩) (i:ℤ) :
   (zgK s).coeff i= (i:R)* s.coeff i:=by
 rw [zAX,coeff_single_mul]
 simp [derivative_apply,hasseDeriv_coeff,zsmul_eq_mul]
@[simp] lemma zHF (i:ℤ) (r:R) :
   zgK (single i r)= single i ((i:R)*r):=by
 ext j
 by_cases h:j= i <;> simp [h]
@[simp] lemma zJp (r:R):zgK (C r)= 0:=by simp
end LaurentSeries
namespace Ztv.ze.Cover
open HahnSeries LaurentSeries
open Polynomial hiding C expand
variable {k K:Type} [Field k] [Field K] {L:Line k} {A:Cover L}
 {ι:k →+* K} {x:Option K} {e:ℕ+}
variable [CharZero K] {a:A} {q:k[X]}
variable {n:ℤ}
variable [CharZero k] (A)
open Module
variable [IsAlgClosed k] [Nontrivial A]
 {V:Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace Cover
open Function
variable {k:Type} [Field k] {L:Line k} {A T:Cover L}
def jC (f:A →ₐ[L.R] T) {K:Type*} [CommRing K] {ι:k →+* K} {x:K}
   (p:T.Fiber ι x):A.Fiber ι x :=
 ⟨pull f p.1,(zgJ ..).trans p.2⟩
@[simp]
lemma zGM (f:A →ₐ[L.R] T) {K:Type*} [CommRing K]
   {ι:k →+* K} {x:K} (p:T.Fiber ι x) (a:A) :
   (jC f p).1 a= p.1 (f a):=rfl
def Splits {I:Type*} (f:I→ A →ₐ[L.R] T):Prop :=
 ∀ {K:Type} [Field K] [IsAlgClosed K] {ι:k →+* K} {x:K}
   (p:T.Fiber ι x),Bijective (fun i => jC (f i) p)
def SplitBy (A T:Cover L):Prop :=
 ∃ f:Fin A.deg→ A →ₐ[L.R] T,Splits f
def Regular (T:Cover L):Prop:=T.SplitBy T∧ T.deg≠ 0
lemma Splits.splitBy {I:Type*} {f:I→ A →ₐ[L.R] T} (h:Splits f)
   (hi:I ≃ Fin A.deg):A.SplitBy T :=
 ⟨fun i => f (hi.symm i),fun p => (h p).comp hi.symm.bijective⟩
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace qa
open Arith
def zcS {L:Line zb} (A:Cover L) (c:zb) (n l:ℕ):ℝ :=
 Gauge.zh (P:=Emb zb) (fun v (x:A.W n) => Gauge.sup v (A.zB c l x))
class zbT:Prop where
 spec (L:Line zb) (c:zb) (hc:L.d.eval c≠ 0) :
   ∃ C:ℝ,1≤ C ∧
   ∀ A T:Cover L,A.SplitBy T→ T.Regular →
   ∀ n:ℕ,L.d.natDegree+ 1≤ n→ n≤ 4* (L.d.natDegree+ 1) →
   ∀ l:ℕ,n+ 1≤ l→ l≤ 4* (L.d.natDegree+ 1)+ 2 →
   zcS A c n l≤ C* A.deg* Real.log (A.deg+ T.deg+ 2)
end qa
end Ztv.ze
end
end
end
section
open scoped TensorProduct in
private lemma zns {R M N:Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
   [Module R M] [Module R N] {motive:M ⊗[R] N→ Prop} (z:M ⊗[R] N)
   (tmul : ∀ x y,motive (x ⊗ₜ[R] y))
   (add : ∀ x y,motive x→ motive y→ motive (x+ y)):motive z :=
 TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace Ztv.ze
open Module Function
open scoped TensorProduct
variable {k:Type} [Field k] {L:Line k} {A T:Cover L}
namespace Cover
section Casimir
variable {J:Type} [Fintype J] (b:Basis J L.R A)
def zbU (g g':A →ₐ[L.R] T):T :=
 ∑ j,g (b j)* g' (A.traceDual b j)
lemma zzN (g:A →ₐ[L.R] T):zbU b g g= 1 :=
 (A.dual b).zqo (Sol.equivAlgHom.symm g)
lemma zsT {K:Type} [CommRing K] [IsDomain K]
   {ι:k →+* K} {z:K} (p:T.Fiber ι z) (g g':A →ₐ[L.R] T) :
   p.val (zbU b g g')= 0↔ jC g p≠ jC g' p:=by
 have hz:IsUnit (L.d.eval₂ ι z):=p.property ▸ T.qY p.val
 let e:=A.fiberEquiv z hz
 rw [← e.injective.ne_iff]
 simp only [zbU,map_sum,map_mul]
 change ∑ j,(e (jC g p)) (b j)* (e (jC g' p)) (A.traceDual b j)
   = 0↔ _
 constructor
 · intro h h'
   rw [h',(A.dual b).zqo] at h
   exact one_ne_zero h
 · exact (A.dual b).zDE
end Casimir
variable {I:Type*} {f:I→ A →ₐ[L.R] T}
lemma Splits.zbU [DecidableEq I] (h:Splits f)
   {J:Type} [Fintype J] (b:Basis J L.R A) (i i':I) :
   ∑ j,f i (b j)* f i' (A.traceDual b j)= if i= i' then 1 else 0:=by
 split
 next e => subst i';exact zzN ..
 next e =>
   apply T.zrd (algebraMap k (AlgebraicClosure k))
   intro p
   rw [map_zero]
   exact (zsT b ⟨p,rfl⟩ ..).mpr ((h ⟨p,rfl⟩).injective.ne e)
variable [Fintype I]
end Cover
namespace qa.zbm
open Polynomial
abbrev D (L:Line k):ℕ:=L.d.natDegree+ 1
abbrev B (L:Line k):ℕ:=D L+ D L
abbrev pred (L:Line k):ℕ:=D L+ L.d.natDegree
abbrev top (L:Line k):ℕ:=B L+ B L
abbrev mid (L:Line k):ℕ:=B L+ D L
abbrev TW (A T:Cover L) (b:ℕ):=A.W b ⊗[k] T.W b
section Mult
variable (A) {m n:ℕ}
abbrev ju:A:=algebraMap k[X] A L.d
lemma zCq:IsUnit (ju A):=by
 rw [ju,IsScalarTower.algebraMap_apply k[X] L.R A]
 exact L.zaP.map _
lemma zpV (f:A →ₐ[L.R] T):f (ju A)= ju T :=
 (f.restrictScalars k[X]).commutes _
def zbi (h:m+ D L≤ n):A.W m →ₗ[k] A.W n :=
 (LinearMap.mulLeft k (ju A)).restrict fun _ hx =>
   A.zY (show (D L:ℤ)+ (m:ℤ)≤ n by omega)
     (Cover.qs (A.zcj (by intro;dsimp [D];omega)) hx)
@[simp] lemma zyp (h:m+ D L≤ n) (x:A.W m) :
   (zbi A h x).val= ju A* x.val:=rfl
lemma zlB (h:m+ D L≤ n):Injective (zbi A h) :=
 fun _ _ e => Subtype.ext ((zCq A).mul_right_inj.mp (congrArg Subtype.val e))
abbrev zbZ:A.W (D L) →ₗ[k] A.W (B L):=zbi A le_rfl
abbrev zgB:A.W (mid L) →ₗ[k] A.W (top L) :=
 zbi A (by unfold mid top B;omega)
abbrev H:=(A.W (B L)) ⧸ LinearMap.range (zbZ A)
abbrev toH:A.W (B L) →ₗ[k] H A:=Submodule.mkQ _
lemma toH_surjective:Surjective (toH A):=Submodule.mkQ_surjective _
abbrev jD (c:k):A:=A.t - algebraMap k A c
lemma zzO (c:k):jD A c∈ A.W 1 :=
 (A.W _).sub_mem A.zqT (by
   simpa [Algebra.smul_def] using (A.W 1).smul_mem c
     (A.zY (show (0:ℤ)≤ 1 by decide) A.zgk))
lemma zwc (c:k) (j:ℕ):jD A c ^ j∈ A.W j:=by
 induction j with
 | zero => simpa using A.zgk
 | succ _ ih => simpa [pow_succ] using Cover.qs ih (zzO A c)
def shift (c:k) (j:ℕ) (h:m+ j≤ n):A.W m →ₗ[k] A.W n :=
 (LinearMap.mulLeft k (jD A c ^ j)).restrict fun _ hx =>
   A.zY (show (j:ℤ)+ m≤ n by omega) (Cover.qs (zwc ..) hx)
@[simp] lemma shift_apply (c:k) (j:ℕ) (h:m+ j≤ n) (x:A.W m) :
   (shift A c j h x).val= jD A c ^ j* x.val:=rfl
lemma zAw (f:A →ₐ[L.R] T) (c:k):f (jD A c)= jD T c:=by
 rw [jD,jD,map_sub,
   show f A.t= T.t from f.commutes _,
   show f (algebraMap k A c)= _ from (f.restrictScalars k).commutes c]
abbrev raise (c:k) (b:ℕ):A.W b →ₗ[k] A.W (b+1:ℕ) :=
 shift A c 1 le_rfl
abbrev up (b:ℕ):A.W b →ₗ[k] A.W (b+1:ℕ) :=
 Submodule.inclusion (A.zY (by omega))
@[simp] lemma zjF (b:ℕ) (x:A.W b):(up A b x).val= x.val:=rfl
variable (T)
abbrev zAF (F M N:Type) [Field F] [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N]
   (g h:M →ₗ[F] N):M →ₗ[F] N:=g - h
def diff (c:k) (b:ℕ):TW A T b →ₗ[k] TW A T (b+1) :=
 zAF k (TW A T b) (TW A T (b+1))
   (TensorProduct.map (raise A c b) (up T b)) (TensorProduct.map (up A b) (raise T c b))
set_option maxHeartbeats 1200000 in
lemma zji (c:k) (b:ℕ) (x:A.W b) (y:T.W b) :
   diff A T c b (x ⊗ₜ y)= raise A c b x ⊗ₜ up T b y - up A b x ⊗ₜ raise T c b y:=by
 rfl
end Mult
section Diagonal
variable {I:Type} (f:I→ A →ₐ[L.R] T)
def diag (b:ℕ):TW A T b →ₗ[k] (I→ T.W (b+b:ℕ)) :=
 TensorProduct.lift (LinearMap.mk₂ k
   (fun x y i => ⟨f i x* y,by
     rw [Nat.cast_add]
     exact Cover.qs (Cover.zgj (f i) x.property) y.property⟩)
   (by intros;ext;simp [add_mul])
   (fun r x y => funext fun i => Subtype.ext <| by
     change f i (r • x.val)* y.val= r • _
     rw [show f i (r • x.val)= _ from map_smul ((f i).restrictScalars k) r x.val]
     exact smul_mul_assoc ..)
   (by intros;ext;simp [mul_add])
   (fun r x y => funext fun i => Subtype.ext <| mul_smul_comm ..))
lemma zbL (b:ℕ) (x:A.W b) (y:T.W b) (i) :
   (diag f b (x ⊗ₜ y) i).val= f i x* y:=by
 rw [diag,TensorProduct.lift.tmul];rfl
lemma zCJ (c:k) (b:ℕ) (x:TW A T b) :
   diag f (b+1) (diff A T c b x)= 0:=by
 induction x using zns with
 | add _ _ ih ih' => rw [map_add,map_add,ih,ih',add_zero]
 | tmul x y =>
   rw [zji,map_sub,sub_eq_zero]
   ext i
   rw [zbL,zbL,zjF,zjF,raise,raise,shift_apply,shift_apply,
     pow_one,pow_one,map_mul,zAw]
   ac_rfl
abbrev Image:=LinearMap.range (diag f (B L))
abbrev qU:TW A T (B L) →ₗ[k] Image f:=LinearMap.rangeRestrict _
lemma diag_sum {S:Type} (b:ℕ) (s:Finset S)
   (z:S→ TW A T b) (i) :
   (diag f b (∑ j∈ s,z j) i).val = ∑ j∈ s,(diag f b (z j) i).val:=by
 rw [map_sum,Finset.sum_apply,Submodule.coe_sum]
lemma zxq {S:Type} (G:T.Frame S)
   (b:ℕ) (hw : ∀ s,G.wt s≤ b)
   {m:ℕ} (hm:m≤ b) {a:A} (ha:a∈ A.W m)
   {y:T} (hy:y∈ T.W ((b:ℤ)+b-m)) :
   ∃ z:TW A T b,∀ i,(diag f b z i).val= f i a* y:=by
 let n:=(b:ℤ)+b-m
 have:=G.finiteIndex
 let:=Fintype.ofFinite S
 let e:=G.zar n
 have monomial (s:G.zaW n) :
     ∃ z:TW A T b,∀ i,(diag f b z i).val= f i a* (e s).val:=by
   obtain ⟨s,j⟩:=s
   let l:=min j.val (b-m)
   let r:=j.val - l
   have hl:(l:ℤ)+ m≤ b:=by unfold l;omega
   have hr:(r:ℤ)+ G.wt s≤ b:=by
     have:=hw s
     have hj:=j.isLt
     unfold r l
     unfold n at *
     omega
   have hj:l+r= j.val:=by unfold r l;omega
   let u:A.W b:=⟨A.t ^ l* a,A.zY hl
     (Cover.qs (A.zfQ l) ha)⟩
   let v:T.W b:=⟨T.t ^ r* G s,T.zY hr
     (Cover.qs (T.zfQ r) (G.zaT s))⟩
   refine ⟨u ⊗ₜ v,fun i => ?_⟩
   rw [zbL,G.zix]
   change f i (A.t ^ l* a)* (T.t ^ r* G s)= f i a* (T.t ^ j.val* G s)
   rw [map_mul,map_pow,show f i A.t= T.t from (f i).commutes _,← hj,pow_add]
   ac_rfl
 choose z hz using monomial
 let c:=e.repr ⟨y,hy⟩
 refine ⟨∑ s,c s • z s,fun i => ?_⟩
 rw [diag_sum]
 calc
   _ = f i a* (∑ s,c s • e s).val:=by
     rw [Submodule.coe_sum,Finset.mul_sum]
     refine Finset.sum_congr rfl fun s _ => ?_
     rw [map_smul,Pi.smul_apply,Submodule.coe_smul_of_tower,hz,
       Submodule.coe_smul_of_tower,mul_smul_comm]
   _ = _:=by rw [e.sum_repr]
structure zje {S:Type} (F:A.Frame S):Prop where
 weight (s):F.wt s≤ D L
 dual (s):ju A* A.traceDual F.toBasis s∈ A.W ((D L:ℤ) - F.wt s)
def qQ:Prop := ∀ y:I→ T.W (mid L),(fun i => zgB T (y i))∈ Image f
lemma zuE [Fintype I] (hf:Cover.Splits f)
   {S R:Type} {F:A.Frame S} {G:T.Frame R} (hF:zje F) (hG:zje G) :
   qQ f:=by
 classical
 have:=F.finiteIndex
 let:=Fintype.ofFinite S
 have hdb:D L≤ B L:=Nat.le_add_right ..
 intro y
 let a:=A.traceDual F.toBasis
 let v (j:I) (s:S):=f j (ju A* a s)* (y j).val
 have hv j s:v j s∈ T.W ((B L:ℤ)+ B L - F.wt s) :=
   T.zY (by show (D L:ℤ) - F.wt s+ mid L≤ _;unfold mid B;omega)
     (Cover.qs (Cover.zgj (f j) (hF.dual s)) (y j).property)
 choose z hz using fun j s => zxq f G (B L)
   (fun r => (hG.weight r).trans hdb) ((hF.weight s).trans hdb) (F.zaT s) (hv j s)
 refine ⟨∑ j,∑ s,z j s,?_⟩
 ext i
 simp_rw [diag_sum,hz]
 calc
   _ = ∑ j,(if i= j then 1 else 0)* (ju T* (y j).val):=by
     refine Finset.sum_congr rfl fun j _ => ?_
     rw [← hf.zbU F.toBasis i j,Finset.sum_mul]
     refine Finset.sum_congr rfl fun s _ => ?_
     unfold v a
     rw [map_mul,zpV]
     ac_rfl
   _ = _:=by simp [zgB];rfl
namespace qQ
variable {f} (hc:qQ f)
def zeC:(I→ T.W (mid L)) →ₗ[k] Image f :=
 (LinearMap.pi fun i => (zgB T).comp (LinearMap.proj i)).codRestrict _ hc
lemma ziX (y:I→ T.W (mid L)) (i) :
   (hc.zeC y).val i= zgB T (y i):=rfl
lemma zxO:Injective hc.zeC :=
 fun _ _ e => funext fun i => zlB _ (by unfold mid top B;omega)
   (congrFun (congrArg Subtype.val e) i)
abbrev zqr (F V:Type) [Field F] [AddCommGroup V] [Module F V] (N:Submodule F V):=V ⧸ N
abbrev Edge:=zqr k (Image f) (LinearMap.range hc.zeC)
abbrev toEdge:Image f →ₗ[k] hc.Edge:=Submodule.mkQ _
lemma toEdge_surjective:Surjective hc.toEdge:=Submodule.mkQ_surjective _
lemma exactEdge:Function.Exact hc.zeC hc.toEdge:=by
 intro x
 rw [toEdge,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] <;> rfl
lemma zero_left (x:A.W (D L)) (y:T.W (B L)) :
   hc.toEdge (qU f (zbZ A x ⊗ₜ y))= 0:=by
 rw [toEdge,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
 let z:I→ T.W (mid L):=fun i => ⟨f i x* y,
   T.zY (show (D L:ℤ)+B L≤ mid L by unfold mid;omega)
     (Cover.qs (Cover.zgj (f i) x.property) y.property)⟩
 refine ⟨z,Subtype.ext ?_⟩
 ext i
 rw [ziX]
 change ju T* (f i x.val* y.val)= (diag f _ _ i).val
 rw [zbL]
 change _ = f i (ju A* x.val)* _
 rw [map_mul,zpV,mul_assoc]
lemma zero_right (x:A.W (B L)) (y:T.W (D L)) :
   hc.toEdge (qU f (x ⊗ₜ zbZ T y))= 0:=by
 rw [toEdge,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
 let z:I→ T.W (mid L):=fun i => ⟨f i x* y,
   T.zY (show (B L:ℤ)+D L≤ mid L by unfold mid;omega)
     (Cover.qs (Cover.zgj (f i) x.property) y.property)⟩
 refine ⟨z,Subtype.ext ?_⟩
 ext i
 rw [ziX]
 change ju T* (f i x.val* y.val)= (diag f _ _ i).val
 rw [zbL]
 exact mul_left_comm _ _ _
lemma zxT
   {U V X Y Z:Type}
   [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
   [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
   [AddCommGroup Z] [Module k Z]
   (u:U →ₗ[k] X) (v:V →ₗ[k] Y)
   (g:X ⊗[k] Y →ₗ[k] Z) (hs:Surjective g)
   (hl : ∀ a y,g (u a ⊗ₜ y)= 0) (hr : ∀ x b,g (x ⊗ₜ v b)= 0) :
   ∃ e:(X ⧸ LinearMap.range u) ⊗[k] (Y ⧸ LinearMap.range v) →ₗ[k] Z,
     Surjective e∧ ∀ x y,e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y)= g (x ⊗ₜ y):=by
 let g₁:=(LinearMap.range u).liftQ (TensorProduct.curry g) (by
   rintro _ ⟨a,rfl⟩
   exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => hl a y))
 let g₂:=(LinearMap.range v).liftQ g₁.flip (by
   rintro _ ⟨b,rfl⟩
   apply LinearMap.mem_ker.mpr
   refine LinearMap.ext fun x => ?_
   obtain ⟨x,rfl⟩:=Submodule.mkQ_surjective _ x
   exact hr x b)
 let e:=TensorProduct.lift g₂.flip
 have he (x y):e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y)= g (x ⊗ₜ y):=by
   unfold e
   rw [TensorProduct.lift.tmul]
   rfl
 refine ⟨e,fun z => ?_,he⟩
 obtain ⟨q,rfl⟩:=hs z
 refine ⟨TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _) q,?_⟩
 induction q using zns with
 | tmul => rw [TensorProduct.map_tmul,he]
 | add _ _ ih ih' => rw [map_add,map_add,map_add,ih,ih']
lemma zzW :
   ∃ e:H A ⊗[k] H T →ₗ[k] hc.Edge,Surjective e ∧
     ∀ x y,e (toH A x ⊗ₜ toH T y)= hc.toEdge (qU f (x ⊗ₜ y)) :=
 zxT (zbZ A) (zbZ T) (hc.toEdge.comp (qU f))
   (hc.toEdge_surjective.comp (LinearMap.surjective_rangeRestrict _))
   hc.zero_left hc.zero_right
end qQ
end Diagonal
class qv (A:Cover L):Prop where
 zcu : ∃ F:A.Frame (Fin A.deg),zje F
abbrev zO (L:Line k):=8* D L
abbrev cap (A:Cover L):=zO L* A.deg
variable (A) [qv A]
scoped instance (n:ℤ):Module.Finite k (A.W n):=by
 obtain ⟨F,_⟩:=qv.zcu (A:=A)
 exact F.zee n
lemma jR {n:ℕ} (hn:n < zO L) :
   finrank k (A.W n)≤ cap A:=by
 obtain ⟨F,_⟩:=qv.zcu (A:=A)
 rw [F.zaI]
 calc
   _≤ ∑ _:Fin A.deg,zO L:=Finset.sum_le_sum fun _ _ => by omega
   _ = _:=by simp [cap,mul_comm]
lemma zDB (n j:ℕ) (hn:D L≤ n) :
   finrank k (A.W (n+j:ℕ))= finrank k (A.W n)+ j*A.deg:=by
 obtain ⟨F,hF⟩:=qv.zcu (A:=A)
 rw [F.zaI,F.zaI,show j*A.deg = ∑ _:Fin A.deg,j by simp [mul_comm],
   ← Finset.sum_add_distrib]
 exact Finset.sum_congr rfl fun i _ => by have:=hF.weight i;omega
lemma zez:finrank k (H A)≤ cap A :=
 le_trans (Submodule.finrank_quotient_le _) (jR A (by unfold zO B D;omega))
variable (T) [qv T]
lemma zjO {n:ℕ} (hn:n < zO L) :
   finrank k (TW A T n)≤ cap A* cap T:=by
 unfold TW
 rw [finrank_tensorProduct]
 exact Nat.mul_le_mul (jR A hn) (jR T hn)
lemma zzT:finrank k (H A ⊗[k] H T)≤ cap A* cap T:=by
 rw [finrank_tensorProduct]
 exact Nat.mul_le_mul (zez A) (zez T)
variable {A T} {I:Type} (f:I→ A →ₐ[L.R] T)
lemma zCK:finrank k (Image f)≤ cap A* cap T :=
 (LinearMap.finrank_range_le _).trans (zjO A T (by unfold B zO D;omega))
lemma contains [Fintype I] (hf:Cover.Splits f):qQ f :=
 zuE f hf qv.zcu.choose_spec qv.zcu.choose_spec
end qa.zbm
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace Cover
open Polynomial Module
variable {k:Type} [Field k] {L:Line k} (A:Cover L)
def jc:A →ₗ[k] k[X] :=
 L.poly ∘ₗ (Algebra.trace L.R A).restrictScalars k
namespace Frame
variable {A} {ι:Type} (F:A.Frame ι)
include F
lemma zqe {u:A} {n:ℤ} (hu:u∈ A.W n):Algebra.trace L.R A u∈ L.Bdd n:=by
 classical
 have:=F.finiteIndex
 let:=Fintype.ofFinite ι
 rw [Algebra.trace_eq_matrix_trace F.toBasis]
 apply (L.Bdd n).sum_mem
 intro i _
 simpa [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply] using F.qc.mp (qs hu (F.zaT i)) i
lemma zhh {u:A} (hu:u∈ A.reg) :
   algebraMap k[X] L.R (A.jc u)= Algebra.trace L.R A u:=by
 obtain ⟨_,hn⟩:=F.zst.mp hu
 exact L.zfh (F.zqe hn)
lemma zwW {u:A} {n:ℤ} (hu:u∈ A.W n) (h:A.jc u≠ 0) :
   ((A.jc u).natDegree:ℤ)≤ n :=
 L.zBs (F.zqe hu) h
variable {R:Type*} [CommRing R] {σ:k →+* R}
lemma zeW (p:Sol σ L.R) {u:A} (hu:u∈ A.reg) :
   (A.jc u).eval₂ σ (p L.t)= p (Algebra.trace L.R A u):=by
 rw [← L.jo,F.zhh hu]
end Frame
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace Cover
open Polynomial Module
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {ι:Type}
variable {R:Type} [CommRing R] {σ:k →+* R} {z:R}
variable {I:Type} [Fintype I]
lemma zi.zeW {x:I→ A.Fiber σ z} (h:A.zi x)
   (F:A.Frame ι) {u:A} (hu:u∈ A.reg) :
   (A.jc u).eval₂ σ z = ∑ i,(x i).1 u:=by
 rw [← h.trace,← F.zeW _ hu]
 simp
variable {K:Type} [Field K] {M:Line K} {B:Cover M} {τ:k →+* K}
lemma Change.jc (e:Change τ A B) (F:A.Frame ι)
   {u:A} (hu:u∈ A.reg):B.jc (e u)= (A.jc u).map τ:=by
 change M.poly (Algebra.trace M.R B (e u))= _
 rw [e.trace,← F.zhh hu,e.line.zjB,M.zdp]
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace Cover
open scoped Polynomial
open PowerSeries
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {ι:Type}
variable {R:Type} [CommRing R] {σ:k →+* R} {z:R}
variable {I:Type} [Fintype I]
def zBc (p:A.Fiber σ z):A.Fiber (C.comp σ) (C z+ X) :=
 ⟨A.taylor p.1,by change A.taylor p.1 A.t= _;rw [A.zcP,p.2]⟩
namespace zi
variable {x:I→ A.Fiber σ z} (h:A.zi x)
include h
variable [Nontrivial R]
lemma taylor:A.zi (fun i => zBc (x i)):=by
 classical
 have hz:IsUnit (L.d.eval₂ (C.comp σ) (C z+ X)):=by
   rw [isUnit_iff_constantCoeff,Polynomial.hom_eval₂,← RingHom.comp_assoc]
   simpa using h.good
 let b:=(Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
 rw [zbu b hz,isUnit_iff_constantCoeff,RingHom.map_det]
 convert (zbu b h.good).mp h using 2
 ext i j
 exact A.zeI _ _
end zi
lemma zxP (f:k[X]) :
   (Polynomial.taylor z (f.map σ):R⟦X⟧)= f.eval₂ (C.comp σ) (C z+ X):=by
 suffices Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom z).toRingHom.comp
     (Polynomial.mapRingHom σ))= Polynomial.eval₂RingHom (C.comp σ) (C z+ X) from
   DFunLike.congr_fun this f
 apply Polynomial.ringHom_ext <;> simp [add_comm]
namespace zi
variable {x:I→ A.Fiber σ z} (h:A.zi x)
variable [Nontrivial R]
include h
lemma zlV {u:A} {f:k[X]}
   (hf:algebraMap k[X] L.R f= Algebra.trace L.R A u) :
   (Polynomial.taylor z (f.map σ):R⟦X⟧) =
     ∑ i,A.taylor (x i).1 u:=by
 have:=h.taylor.trace u
 rw [← hf,L.jo,L.zas,← zxP] at this
 exact this
lemma zwe (F:A.Frame ι)
   {u:A} (hu:u∈ A.reg) (j:ι) :
   (Polynomial.taylor z ((F.qy j u).map σ):R⟦X⟧) =
     ∑ i,A.taylor (x i).1 u* A.taylor (x i).1 (A.traceDual F.toBasis j):=by
 simp_rw [← map_mul]
 apply h.zlV
 rw [A.zmM,F.zdf hu]
end zi
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace Cover
open Polynomial Module
variable {k:Type} [Field k] {L:Line k} {A:Cover L}
variable {m n:ℤ} {u:A}
section scalar
variable (A)
def zjT (m n:ℤ) (f:k[X]) (hf:f.natDegree+ m≤ n) :
   A.W m →ₗ[k] A.W n where
 toFun u:=⟨algebraMap k[X] A f* (u:A),A.zY hf <|
   qs (A.zcj (fun _ => le_rfl)) u.property⟩
 map_add' _ _:=Subtype.ext (mul_add ..)
 map_smul' _ _:=Subtype.ext (mul_smul_comm ..)
@[simp] lemma zCD {f:k[X]} (hf:f.natDegree+ m≤ n)
   (u:A.W m) :
   (A.zjT m n f hf u:A)= algebraMap k[X] A f* (u:A):=rfl
lemma zuX {f:k[X]} (hne:f≠ 0) :
   Function.Injective ((algebraMap k[X] A f) * ·):=by
 rw [IsScalarTower.algebraMap_apply k[X] L.R A]
 simp_rw [← Algebra.smul_def]
 exact smul_right_injective A ((map_ne_zero_iff _ L.injective).mpr hne)
lemma zxb {f:k[X]} (hf:f.natDegree+ m≤ n)
   (hne:f≠ 0) :
   Function.Injective (A.zjT m n f hf) :=
 fun _ _ h => Subtype.ext <| A.zuX hne (congrArg Subtype.val h)
def zbY (c:k) (l:ℕ) (hlt:l+ m≤ n):A.W m →ₗ[k] A.W n :=
 A.zjT m n ((X - C c)^l) (by simpa using hlt)
lemma zhF (c:k) (l:ℕ) :
   algebraMap k[X] A ((X - C c)^l) =
     (A.t - algebraMap k A c)^l:=by
 rw [map_pow,map_sub,← zat,← algebraMap_eq,
   ← IsScalarTower.algebraMap_apply]
lemma zgq (c:k) (l:ℕ) :
   (A.t - algebraMap k A c)^l∈ A.W l:=by
 rw [← A.zhF]
 exact A.zcj (fun _ => by simp)
@[simp] lemma zfR (c:k) (l:ℕ) (hlt:l+ m≤ n)
   (u:A.W m) :
   (A.zbY c l hlt u:A)= (A.t - algebraMap k A c)^l* (u:A):=by
 rw [zbY,zCD,zhF]
lemma zlX (c:k) (l:ℕ) (hlt:l+ m≤ n) :
   Function.Injective (A.zbY c l hlt) :=
 A.zxb _ (pow_ne_zero l (X_sub_C_ne_zero _))
end scalar
def qJ (A:Cover L) (m:ℤ) (c:k) (l:ℕ) :
   A.W m →ₗ[k] (A.Fiber (.id k) c × Fin l→ k) :=
 A.zB c l ∘ₗ (A.W m).subtype
lemma zoB (c:k) (l:ℕ) (x:A.W m) :
   A.qJ m c l x= A.zB c l x:=rfl
variable {ι:Type} {c:k} {l:ℕ}
lemma zmA (c:k) (l:ℕ) (u:A) :
   A.zB c l ((A.t - algebraMap k A c)^l* u)= 0:=by
 ext i
 rw [ziZ,if_neg (not_le.mpr i.2.isLt)]
 rfl
namespace Frame
variable (F:A.Frame ι) (hs:A.zi (fun p:A.Fiber (.id k) c => p))
include hs
lemma zrS (hu:u∈ A.reg) (hz:A.zB c l u= 0) (i:ι) :
   (X - C c)^l ∣ F.qy i u:=by
 have hd:PowerSeries.X ^ l ∣ (Polynomial.taylor c (F.qy i u):PowerSeries k):=by
   rw [← Polynomial.map_id (p:=F.qy i u),hs.zwe F hu]
   exact Finset.dvd_sum (fun p _ => dvd_mul_of_dvd_left
     (PowerSeries.X_pow_dvd_iff.mpr ((A.zdy ..).mp hz p)) _)
 rw [X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
 simpa [taylor_apply] using PowerSeries.X_pow_dvd_iff.mp hd
include F
lemma zdy (hu:u∈ A.W m) :
   A.zB c l u= 0 ↔
     ∃ v∈ A.W (m - l),u= (A.t - algebraMap k A c)^l* v:=by
 constructor
 · intro hz
   have:=F.finiteIndex
   let:=Fintype.ofFinite ι
   choose f hf using F.zrS hs hu.1 hz
   let v := ∑ i,f i • F i
   have hv:v∈ A.reg :=
     A.reg.sum_mem (fun i _ => A.reg.smul_mem (F.zep i) _)
   have h:algebraMap k[X] A ((X - C c)^l)* v= u:=by
     simp only [v,← Algebra.smul_def,Finset.smul_sum,smul_smul,← hf]
     exact F.ziv hu.1
   refine ⟨v,?_,(A.zhF c l ▸ h.symm)⟩
   have:=(F.zzq (pow_ne_zero l (X_sub_C_ne_zero c)) hv).mp (h.symm ▸ hu)
   simpa using this
 · rintro ⟨v,_,rfl⟩;exact zmA ..
lemma zvW (hlt:m < l) (hu:u∈ A.W m) (hz:A.zB c l u= 0) :
   u= 0:=by
 obtain ⟨v,hv,rfl⟩:=(F.zdy hs hu).mp hz
 rw [F.zjS (by omega),Submodule.mem_bot] at hv
 rw [hv,mul_zero]
lemma zhS (hlt:m < l) :
   Function.Injective (A.qJ m c l) :=
 (injective_iff_map_eq_zero _).mpr fun x hx =>
   Subtype.ext (F.zvW hs hlt x.property hx)
lemma zpR (he:l+ n= m) :
   LinearMap.ker (A.qJ m c l) =
     LinearMap.range (A.zbY c l he.le):=by
 ext x:1
 rw [LinearMap.mem_ker,zoB,F.zdy hs x.property,
   show m - l= n by omega,LinearMap.mem_range]
 simp only [Subtype.ext_iff,zfR,Subtype.exists]
 simp [eq_comm]
lemma zud (m:ℤ) (l:ℕ) :
   finrank k (LinearMap.range (A.qJ m c l))+ finrank k (A.W (m - l)) =
     finrank k (A.W m):=by
 have:=F.zee m
 have:=(A.qJ m c l).finrank_range_add_finrank_ker
 rwa [F.zpR hs (n:=m - l) (by omega),
   LinearMap.finrank_range_of_inj (A.zlX ..)] at this
omit hs in
lemma zxu (hlt : ∀ i,(F.wt i:ℤ)+ l≤ m+ 1) :
   finrank k (A.W (m - l))+ A.deg* l= finrank k (A.W m):=by
 have:=F.finiteIndex
 let:=Fintype.ofFinite ι
 have e:A.deg* l = ∑ _i:ι,l:=by
   simp [deg,finrank_eq_card_basis F.toBasis]
 rw [F.zaI,F.zaI,e,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun i _ => ?_)
 specialize hlt i
 omega
lemma zlW (hlt : ∀ i,(F.wt i:ℤ)+ l≤ m+ 1) :
   Function.Surjective (A.qJ m c l):=by
 apply LinearMap.range_eq_top.mp
 apply Submodule.eq_top_of_finrank_eq
 rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,hs.card]
 have:=F.zxu hlt
 have:=F.zud hs m l
 omega
omit hs in
lemma zAi (m:ℤ) :
   finrank k (A.W m)≤ A.deg* (m+ 1).toNat:=by
 have:=F.finiteIndex
 let:=Fintype.ofFinite ι
 rw [F.zaI,deg,finrank_eq_card_basis F.toBasis]
 simpa using (Finset.sum_le_sum (s:=Finset.univ)
   (fun i _ => show (m - F.wt i+ 1).toNat≤ (m+ 1).toNat by omega))
end Frame
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace qa
open Cover PowerSeries
open scoped Polynomial
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {c:k}
abbrev D (L:Line k):=L.d.natDegree+ 1
abbrev zP (A:Cover L) (c:k):=A.Fiber (.id k) c
abbrev J (A:Cover L) (c:k) (l:ℕ):=zP A c × Fin l
abbrev Ordinary (A:Cover L) (c:k) :=
 A.zi (fun p:zP A c => p)
def qE (A:Cover L):Prop :=
 ∃ F:A.Frame (Fin A.deg),(∀ i,F.wt i≤ D L) ∧
   ∀ i,L.d • A.traceDual F.toBasis i∈ A.W (D L - (F.wt i:ℤ))
def jet (p:zP A c) (i:ℕ):A →ₗ[k] k where
 toFun f:=coeff i (A.taylor p.val f)
 map_add' _ _:=by simp
 map_smul' _ _:=by simp [ziU]
lemma zdY (p:zP A c) (i:ℕ) (f:A) :
   jet p i f= coeff i (A.taylor p.val f):=rfl
lemma zcB (p:zP A c) (i j:ℕ) (f:A) :
   jet p i ((A.t - algebraMap k A c)^j* f) =
     if j≤ i then jet p (i-j) f else 0:=by
 simp only [zdY,map_mul,map_pow,A.zhJ,coeff_X_pow_mul']
def tail (c:k) (l j:ℕ) (f:A):J A c l→ k :=
 fun i => jet i.1 (j+ i.2.val) f
structure Witness (g:A):Prop where
 clear:L.d • g∈ A.W (D L)
 test {f:A} {n:ℤ} (hf:f∈ A.W n) :
   Algebra.trace L.R A (f* g)∈ L.Bdd n
section Formula
variable {ι:Type} [Fintype ι] (F:A.Frame ι) (r:ι→ k[X])
lemma zBC (hd : ∀ i,
     L.d • A.traceDual F.toBasis i∈ A.W (D L - (F.wt i:ℤ)))
   (hr : ∀ i,(r i).natDegree≤ F.wt i) :
   Witness (∑ i,r i • A.traceDual F.toBasis i) where
 clear:=by
   rw [Finset.smul_sum]
   refine (A.W _).sum_mem (fun i _ => ?_)
   rw [smul_comm,Algebra.smul_def]
   exact A.zY (show F.wt i+ (D L - (F.wt i:ℤ))≤ D L by omega)
     (qs (A.zcj (fun _ => by exact_mod_cast hr i)) (hd i))
 test {f n} hf:=by
   rw [Finset.mul_sum,map_sum]
   refine (L.Bdd _).sum_mem (fun i _ => ?_)
   rw [mul_smul_comm,← IsScalarTower.algebraMap_smul (R:=k[X]) L.R,
     map_smul,smul_eq_mul,zmM]
   exact L.zDx (show F.wt i+ (n - F.wt i)≤ n by omega)
     (L.zoW
       (L.jM.mpr (fun _ => by exact_mod_cast hr i))
       (F.qc.mp hf i))
private lemma zBt (hs:Ordinary A c)
   (z:zP A c→ k⟦X⟧) (p:zP A c) :
   ∑ i,(∑ q:zP A c,z q* A.taylor q.1 (F i)) *
     A.taylor p.1 (A.traceDual F.toBasis i)= z p:=by
 classical
 have h (q:zP A c) :
     ∑ i,A.taylor q.1 (F i)* A.taylor p.1 (A.traceDual F.toBasis i) =
       if q= p then 1 else 0 :=
   hs.taylor.dot F.toBasis q p
 simp_rw [Finset.sum_mul,mul_assoc]
 rw [Finset.sum_comm]
 simp_rw [← Finset.mul_sum,h]
 simp
end Formula
lemma zDw (hs:Ordinary A c) (hF:qE A)
   {m:ℕ} {z:zP A c→ k⟦X⟧}
   (h : ∀ f∈ A.W (m - 1:ℤ),
     coeff m (∑ p,z p* A.taylor p.1 f)= 0) :
   ∃ g:A,Witness g∧ ∀ p i,i≤ m→ jet p i g= coeff i (z p):=by
 obtain ⟨F,_,hd⟩:=hF
 let b (i:Fin A.deg) := ∑ p,z p* A.taylor p.1 (F i)
 let r (i:Fin A.deg):=Polynomial.taylor (-c) (trunc (m+1) (b i))
 refine ⟨_,zBC F r hd ?_,?_⟩
 · intro i
   rw [Polynomial.natDegree_taylor,Polynomial.natDegree_le_iff_coeff_eq_zero]
   intro n hn
   rw [coeff_trunc]
   split
   · have e:=h _ (A.zY (by omega)
       (qs (A.zgq c (m-n)) (F.zaT i)))
     simp_rw [map_mul,map_pow,A.zhJ,
       mul_left_comm (z _) (X ^ _),← Finset.mul_sum] at e
     rwa [coeff_X_pow_mul',if_pos (by omega),show m-(m-n)= n by omega] at e
   · rfl
 · intro p j hj
   rw [← zBt F hs z p,zdY,← sub_eq_zero,← map_sub]
   refine (X_pow_dvd_iff (n:=m+1)).mp ?_ j (by omega)
   rw [map_sum,← Finset.sum_sub_distrib]
   refine Finset.dvd_sum (fun i _ => ?_)
   rw [Algebra.smul_def,map_mul,← sub_mul,zhy]
   apply dvd_mul_of_dvd_left
   change X ^ (m+1) ∣ (Polynomial.taylor c (r i):k⟦X⟧) - b i
   refine X_pow_dvd_iff.mpr (fun k hk => ?_)
   simp [r,Polynomial.taylor_taylor,coeff_trunc,hk]
lemma Witness.zero_coeff (hs:Ordinary A c) {g:A} (hg:Witness g)
   {f:A} {n:ℕ} (hf:f∈ A.W (n - 1:ℤ)) :
   coeff n (∑ p:zP A c,A.taylor p.1 f* A.taylor p.1 g)= 0:=by
 obtain ⟨r,hr,e⟩:=L.zap.mp (hg.test hf)
 simp_rw [← map_mul]
 rw [← hs.zlV e,Polynomial.map_id,Polynomial.coeff_coe]
 by_cases hz:r= 0
 · simp [hz]
 apply Polynomial.coeff_eq_zero_of_natDegree_lt
 rw [Polynomial.natDegree_taylor]
 specialize hr hz
 omega
def row (c:k) (m:ℕ) (g:A):J A c (m+1)→ k :=
 fun i => jet i.1 (m-i.2.val) g
private lemma zmu (f g:k⟦X⟧) (m j:ℕ) :
   coeff (j+m) (f*g) =
     (∑ i:Fin j,coeff (j+m-i.val) g* coeff i.val f) +
       (∑ i:Fin (m+1),coeff (m-i.val) g* coeff (j+i.val) f):=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rw [show (j+m).succ= j+(m+1) from rfl,Finset.sum_range_add _ j (m+1),← Fin.sum_univ_eq_sum_range,
   ← Fin.sum_univ_eq_sum_range]
 simp [mul_comm,show ∀ i,j+m-(j+i)= m-i by omega]
lemma Witness.pair (hs:Ordinary A c) {g:A} (hg:Witness g)
   {m j:ℕ} {f:A} (hf:f∈ A.W (m - 1+ (j:ℤ))) :
   row c m g ⬝ᵥ tail c (m+1) j f =
     -∑ i:J A c j,jet i.1 (j+ m - i.2.val) g* A.zB c j f i:=by
 have h:=hg.zero_coeff hs (n:=j+ m)
   (A.zY (by omega) hf)
 simp_rw [map_sum,zmu,Finset.sum_add_distrib] at h
 rw [eq_neg_iff_add_eq_zero,add_comm,dotProduct,
   Fintype.sum_prod_type,Fintype.sum_prod_type]
 exact h
lemma zBB (hs:Ordinary A c) (hF:qE A)
   {m:ℕ} (r:J A c (m+1)→ k)
   (h : ∀ f∈ A.W (m - 1:ℤ),r ⬝ᵥ A.zB c (m+1) f= 0) :
   ∃ g:A,Witness g∧ row c m g= r:=by
 let z (p:zP A c) :=
   mk (fun n => r (p,⟨m-n,by omega⟩))
 have hz (p:zP A c) (i:Fin (m+1)) :
     coeff (m-i.val) (z p)= r (p,i):=by
   rw [coeff_mk]
   congr
   omega
 obtain ⟨g,hg,e⟩:=zDw hs hF (m:=m) (z:=z) (by
   intro f hf
   rw [map_sum,← h f hf,dotProduct,Fintype.sum_prod_type]
   refine Finset.sum_congr rfl (fun p _ => ?_)
   rw [mul_comm]
   simpa [hz,zbH] using zmu (A.taylor p.1 f) (z p) m 0)
 refine ⟨g,hg,?_⟩
 funext ⟨p,i⟩
 exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)
end qa
end Ztv.ze
namespace Ztv.ze
namespace qa
open Cover PowerSeries
variable {k:Type} [Field k]
structure Carry (α:AbsoluteValue k ℝ) (N:ℕ) (r:ℝ):Prop where
 one:1≤ r
 size:IsNonarchimedean α∨ (N:ℝ)≤ r
variable {α:AbsoluteValue k ℝ} {N:ℕ} {r M:ℝ}
namespace Carry
variable (h:Carry α N r)
include h
lemma nonneg:0≤ r:=zero_le_one.trans h.one
lemma mono {N':ℕ} {r':ℝ} (hN:N'≤ N) (hr:r≤ r') :
   Carry α N' r' :=
 ⟨h.one.trans hr,h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩
lemma sum {ι:Type*} {s:Finset ι} {f:ι→ k} (hs:s.card≤ N)
   (hM:0≤ M) (hf : ∀ i∈ s,α (f i)≤ M) :
   α (∑ i∈ s,f i)≤ r*M:=by
 rcases h.size with hv | hN
 · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
   rcases Finset.eq_empty_or_nonempty s with rfl | ht
   · simpa using hM
   exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
 · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
   simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM
lemma add {x y:k} (hN:2≤ N) (hx:α x≤ M) (hy:α y≤ M) :
   α (x+ y)≤ r*M:=by
 simpa using h.sum (f := ![x,y]) (s:=Finset.univ) (by simpa using hN)
   ((α.nonneg _).trans hx) (by intro i _;fin_cases i <;> assumption)
lemma sub {x y:k} (hN:2≤ N) (hx:α x≤ M) (hy:α y≤ M) :
   α (x - y)≤ r*M:=by
 rw [sub_eq_add_neg]
 exact h.add hN hx (by rwa [α.map_neg])
end Carry
def zan (α:AbsoluteValue k ℝ) (l:ℕ) (f:k⟦X⟧) (M:ℝ):Prop :=
 ∀ i,i < l→ α (coeff i f)≤ M
variable {l:ℕ}
namespace zan
lemma mono {l':ℕ} {M':ℝ} {f:k⟦X⟧} (hf:zan α l f M)
   (hl:l'≤ l) (hM:M≤ M'):zan α l' f M' :=
 fun i hi => (hf i (hi.trans_le hl)).trans hM
lemma mul {f g:k⟦X⟧} {m:ℝ}
   (hf:zan α l f m) (hg:zan α l g M) (h:Carry α N r) (hl:l≤ N) :
   zan α l (f*g) (r*(m*M)):=by
 intro i hi
 have hm:=(α.nonneg _).trans (hf i hi)
 have hM:=(α.nonneg _).trans (hg i hi)
 rw [coeff_mul]
 apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
 rintro ⟨a,b⟩ hab
 have:a+b= i:=by simpa using hab
 rw [map_mul]
 exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm
end zan
variable {L:Line k} {A:Cover L} {c:k} {f:A}
def zx (α:AbsoluteValue k ℝ) (c:k) (l:ℕ) (f:A) (M:ℝ):Prop :=
 ∀ p:zP A c,∀ i,i < l→ α (jet p i f)≤ M
namespace zx
lemma mono {l':ℕ} {M':ℝ} (hf:zx α c l f M)
   (hl:l'≤ l) (hM:M≤ M'):zx α c l' f M' :=
 fun p i hi => (hf p i (hi.trans_le hl)).trans hM
lemma zB (hf:zx α c l f M) (i:J A c l) :
   α (A.zB c l f i)≤ M :=
 hf i.1 _ i.2.isLt
lemma zjJ (hf : ∀ i,α (A.zB c l f i)≤ M):zx α c l f M :=
 fun p i hi => hf (p,⟨i,hi⟩)
lemma of_row {m:ℕ} (hf : ∀ i,α (row c m f i)≤ M):zx α c (m+1) f M:=by
 intro p i hi
 rw [← show m - (m-i)= i by omega]
 exact hf (p,⟨m-i,by omega⟩)
lemma ps (hf:zx α c l f M) (p:zP A c) :
   zan α l (A.taylor p.1 f) M :=
 hf p
lemma shift {l':ℕ} (hf:zx α c l f M) (hM:0≤ M) (j:ℕ)
   (hl:l'≤ j+ l) :
   zx α c l' ((A.t - algebraMap k A c)^j* f) M:=by
 intro p i hi
 rw [zcB]
 split
 · exact hf p _ (by omega)
 · simpa
lemma zDX {l':ℕ} {j:ℕ}
   (hf:zx α c l ((A.t - algebraMap k A c)^j* f) M)
   (hl:j+ l'≤ l):zx α c l' f M:=by
 intro p i hi
 simpa [zcB] using hf p (i+j) (by omega)
end zx
def boundary (L:Line k) (c a:k):k⟦X⟧ :=
 C a* (Polynomial.taylor c L.d:k⟦X⟧)
lemma zmL (p:zP A c) (a:k) (f:A) :
   A.taylor p.1 (a • L.d • f)= boundary L c a* A.taylor p.1 f:=by
 rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,
   zdj,zhy,RingHom.id_apply,← mul_assoc]
 rfl
structure Boundary (α:AbsoluteValue k ℝ) (L:Line k) (c a:k) (l:ℕ)
   (r:ℝ):Prop where
 unit:IsUnit (boundary L c a)
 short:zan α l (boundary L c a) r
 inv:zan α l (boundary L c a)⁻¹ r
namespace Boundary
variable {a:k} (hb:Boundary α L c a l r)
include hb
lemma mono {l':ℕ} {r':ℝ} (hl:l'≤ l) (hr:r≤ r') :
   Boundary α L c a l' r' :=
 ⟨hb.unit,hb.short.mono hl hr,hb.inv.mono hl hr⟩
lemma forward (h:Carry α N r) (hl:l≤ N) (hf:zx α c l f M) :
   zx α c l (a • L.d • f) (r*(r*M)):=by
 intro p i hi
 rw [zdY,zmL]
 exact hb.short.mul (hf.ps p) h hl i hi
lemma backward (h:Carry α N r) (hl:l≤ N) (hf:zx α c l (a • L.d • f) M) :
   zx α c l f (r*(r*M)):=by
 intro p i hi
 have:=hb.inv.mul (hf.ps p) h hl i hi
 rwa [zmL,← mul_assoc,PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
   one_mul] at this
end Boundary
structure Local (α:AbsoluteValue k ℝ) (A:Cover L) (c:k)
   (l:ℕ) (r:ℝ):Prop where
 ord:Ordinary A c
 frame:qE A
 carry:Carry α (l*(A.deg+1)) r
 boundary : ∃ a,Boundary α L c a l r
 zgR {n:ℕ} (hn:n < l) {f:A} (hf:f∈ A.W n) {M:ℝ}
   (hM:0≤ M) (hs:zx α c (n+1) f M) :
   zx α c l f (r*M)
namespace Local
variable (h:Local α A c l r)
include h
lemma one:1≤ r:=h.carry.one
lemma nonneg:0≤ r:=h.carry.nonneg
lemma zaK:Carry α l r :=
 h.carry.mono (by rw [Nat.mul_add,Nat.mul_one];omega) le_rfl
lemma zqH {j:ℕ} (hj:j≤ l) :
   Carry α (Fintype.card (J A c j)) r:=by
 refine h.carry.mono ?_ le_rfl
 rw [Fintype.card_prod,Fintype.card_fin,h.ord.card,Nat.mul_comm]
 exact Nat.mul_le_mul hj (by omega)
lemma witness (hl:D L < l) {g:A} (hg:Witness g) (hM:0≤ M)
   (hs:zx α c (D L+ 1) g M) :
   zx α c l g (r^5*M):=by
 obtain ⟨a,hb⟩:=h.boundary
 have:=(hb.mono hl le_rfl).forward h.zaK hl hs
 have hr:=h.nonneg
 have:=h.zgR hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
 exact (hb.backward h.zaK le_rfl this).mono le_rfl (by apply le_of_eq;ring)
lemma zCM {m j:ℕ} (hm:D L≤ m) (hl:j+ m < l)
   (hf:f∈ A.W (m - 1+ (j:ℤ))) (hM:0≤ M) (hs:zx α c j f M)
   {t:J A c (m+1)→ k}
   (ht : ∀ x∈ A.W (m-1:ℤ),t ⬝ᵥ A.zB c (m+1) x= 0)
   (hb : ∀ i,α (t i)≤ 1) :
   α (t ⬝ᵥ tail c (m+1) j f)≤ r^6*M:=by
 obtain ⟨g,hg,rfl⟩:=zBB h.ord h.frame t ht
 have hgs:zx α c l g (r^5):=by
   simpa only [mul_one] using h.witness (by omega) hg zero_le_one
     ((zx.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
 rw [hg.pair h.ord hf,α.map_neg,show r^6*M= r*(r^5*M) by ring]
 have hr:=h.nonneg
 refine (h.zqH (j:=j) (by omega)).sum (by simp) (by positivity)
   (fun i _ => ?_)
 rw [map_mul]
 exact mul_le_mul (hgs _ _ (by omega)) (hs.zB i) (α.nonneg _) (by positivity)
end Local
end qa
end Ztv.ze
namespace Ztv.ze
namespace qa
open PowerSeries
open scoped Polynomial
variable {k:Type} [Field k] {α:AbsoluteValue k ℝ} {l:ℕ} {r:ℝ}
end qa
end Ztv.ze
namespace Ztv.ze.qa
open Cover
open scoped Classical
section qM
variable {k V I:Type} [Field k] [AddCommGroup V] [Module k V]
structure qM (α:AbsoluteValue k ℝ) (f:V →ₗ[k] (I→ k)) where
 back:(I→ k) →ₗ[k] V
 left : ∀ x,back (f x)= x
 bound : ∀ j i,α (f (back (Pi.single j 1)) i)≤ 1
 diff : ∀ j i,α ((Pi.single j 1:I→ k) i - f (back (Pi.single j 1)) i)≤ 1
namespace qM
lemma zua [Finite I] (α:AbsoluteValue k ℝ) (f:V →ₗ[k] (I→ k))
   (hf:Function.Injective f):Nonempty (qM α f):=by
 obtain ⟨p,hp,hb,hd⟩:=Arith.Gauge.zvy α f hf
 exact ⟨p,hp,hb,hd⟩
variable {α:AbsoluteValue k ℝ} {f:V →ₗ[k] (I→ k)} (p:qM α f)
def mat (i j:I):k :=
 f (p.back (Pi.single j 1)) i
def zjH (i j:I):k :=
 (Pi.single j 1:I→ k) i - p.mat i j
variable [Fintype I]
lemma mul (x:I→ k) (i:I) :
   p.mat i ⬝ᵥ x= f (p.back x) i:=by
 conv_rhs => rw [show x = ∑ j,x j • Pi.single j (1:k) by
   ext;simp [Finset.sum_apply,Pi.single_apply]]
 simp [Finset.sum_apply,mat,dotProduct,mul_comm]
lemma zqn (x:I→ k) (i:I) :
   p.zjH i ⬝ᵥ x= x i - f (p.back x) i:=by
 rw [← p.mul]
 simp [zjH,dotProduct,sub_mul,Finset.sum_sub_distrib,Pi.single_apply]
lemma kill (x:V) (i:I) :
   p.zjH i ⬝ᵥ f x= 0:=by
 rw [p.zqn,p.left,sub_self]
lemma zDH {x y:I→ k} {r M:ℝ}
   (h:Carry α (Fintype.card I) r) (hM:0≤ M)
   (hy : ∀ i,α (x i - y i)≤ M) (i:I) :
   α (f (p.back x) i - f (p.back y) i)≤ r*M:=by
 rw [← p.mul,← p.mul,← dotProduct_sub,dotProduct]
 apply h.sum (by simp) hM
 intro j _
 rw [map_mul]
 exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)
end qM
end qM
variable {k:Type} [Field k] {L:Line k} {A:Cover L} {c:k}
abbrev qI (A:Cover L) (c:k) (m:ℕ) :
   A.W (m-1:ℤ) →ₗ[k] (J A c (m+1)→ k) :=
 A.qJ (m-1:ℤ) c (m+1)
lemma qE.zxa (hF:qE A) (hs:Ordinary A c) (m:ℕ) :
   Function.Injective (qI A c m):=by
 obtain ⟨F,_⟩:=hF
 exact F.zhS hs (by omega)
namespace Local
variable {α:AbsoluteValue k ℝ} {l m j:ℕ} {r M:ℝ}
variable (h:Local α A c l r)
include h
lemma zpy (p:qM α (qI A c m)) (hm:D L≤ m) (hl:j+ m < l)
   {f:A} (hf:f∈ A.W (m - 1+ (j:ℤ))) (hM:0≤ M) (hs:zx α c j f M)
   (i:J A c (m+1)) :
   α (tail c (m+1) j f i - qI A c m (p.back (tail c (m+1) j f)) i)≤ r^6*M:=by
 rw [← p.zqn]
 exact h.zCM hm hl hf hM hs (fun x hx => p.kill ⟨x,hx⟩ i) (fun k => p.diff k i)
private lemma zDa (p:qM α (qI A c m))
   (hm:D L≤ m) (hl:j+ m < l)
   (y:J A c j→ k) (hM:0≤ M) (hy : ∀ i,α (y i)≤ M) :
   ∃ x∈ A.W (m - 1+ (j:ℤ)),A.zB c j x= y∧ zx α c l x (r^7*M):=by
 obtain ⟨F,hw,_⟩:=h.frame
 obtain ⟨f,he⟩:=F.zlW (m:=m - 1+ (j:ℤ)) h.ord
   (by intro i;have:=hw i;omega) y
 rw [zoB] at he
 have hs:zx α c j (f:A) M:=zx.zjJ (by rwa [he])
 let g:=p.back (tail c (m+1) j (f:A))
 let x:=(f:A) - (A.t - algebraMap k A c)^j* (g:A)
 have hx:x∈ A.W (m - 1+ (j:ℤ)) :=
   Submodule.sub_mem _ f.property (A.zY (by omega)
     (qs (A.zgq c j) g.property))
 have he':A.zB c j x= y:=by
   simp [x,zmA,he]
 refine ⟨x,hx,he',?_⟩
 rw [show r^7*M= r*(r^6*M) by ring]
 refine h.zgR hl (A.zY (by omega) hx) (by have:=h.nonneg;positivity) ?_
 intro q i hi
 dsimp [x]
 rw [map_sub,zcB]
 split
 · have:=h.zpy p hm hl f.property hM hs (q,⟨i-j,by omega⟩)
   change α (jet q (j+ (i-j)) f - jet q (i-j) g)≤ _ at this
   rwa [show j+ (i-j)= i by omega] at this
 · rw [sub_zero]
   exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))
lemma retraction (m:ℕ):Nonempty (qM α (qI A c m)) :=
 qM.zua α _ (h.frame.zxa h.ord m)
lemma lift {n:ℤ} (hl:j+ D L < l)
   (hn:L.d.natDegree+ (j:ℤ)≤ n)
   (y:J A c j→ k) (hM:0≤ M) (hy : ∀ i,α (y i)≤ M) :
   ∃ x∈ A.W n,A.zB c j x= y∧ zx α c l x (r^7*M):=by
 obtain ⟨p⟩:=h.retraction (D L)
 obtain ⟨x,hx,hxx⟩:=h.zDa p le_rfl hl y hM hy
 exact ⟨x,A.zY (by unfold D;omega) hx,hxx⟩
end Local
end Ztv.ze.qa
end
end
end
section
open scoped TensorProduct in
private lemma zio {R M N:Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
   [Module R M] [Module R N] {motive:M ⊗[R] N→ Prop} (z:M ⊗[R] N)
   (tmul : ∀ x y,motive (x ⊗ₜ[R] y))
   (add : ∀ x y,motive x→ motive y→ motive (x+ y)):motive z :=
 TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace Ztv.ze
namespace qa.zbm
open Cover
open scoped TensorProduct
variable {k:Type} [Field k] {L:Line k} {A T:Cover L} {c:k} {b:ℕ}
def column (A:Cover L) (b:ℕ) (q:zP T c) (j:ℕ) :
   TW A T b →ₗ[k] A.W b :=
 (TensorProduct.rid k _).toLinearMap.comp <|
   TensorProduct.map LinearMap.id ((jet q j).comp (T.W b).subtype)
def bi (p:zP A c) (q:zP T c) (i j:ℕ) :
   TW A T b →ₗ[k] k :=
 (jet p i).comp ((A.W b).subtype.comp (column A b q j))
section
variable (p:zP A c) (q:zP T c)
lemma znT (i j:ℕ) (z:TW A T b) :
   bi p q i j z= jet p i (column A b q j z):=rfl
lemma zek (i j:ℕ) (x:A.W b) (y:T.W b) :
   bi p q i j (x ⊗ₜ y)= jet p i x* jet q j y:=by
 simp [bi,column,mul_comm]
def flip (z:TW A T b):TW T A b :=
 TensorProduct.comm k _ _ z
lemma zqG (i j:ℕ) (z:TW A T b) :
   bi q p j i (flip z)= bi p q i j z:=by
 unfold flip
 induction z using zio with
 | tmul => simp [zek,mul_comm]
 | add _ _ ih ih' => simp [ih,ih']
lemma zqF (i j:ℕ) (w:TW A T b) :
   bi p q i j (diff A T c b w) =
     (if 1≤ i then bi p q (i-1) j w else 0) -
     (if 1≤ j then bi p q i (j-1) w else 0):=by
 induction w using zio with
 | tmul =>
   simp only [zji,map_sub,zek,zjF,raise,shift_apply,jD,zcB]
   split_ifs <;> simp
 | add _ _ ih ih' =>
   simp only [map_add,ih,ih']
   split_ifs <;> abel
lemma zxf {w:TW A T b} (hw:diff A T c b w= 0) (i j:ℕ) :
   bi p q i j w= 0:=by
 have h (i j:ℕ):=zqF p q (i+1) j w
 simp [hw] at h
 induction j generalizing i with
 | zero => simpa using (h i 0).symm
 | succ j ih => simpa [ih] using (h i (j+1)).symm
def db (z:TW A T b) (n:ℕ):k :=
 ∑ j∈ Finset.range (n+1),bi p q (n-j) j z
def part (z:TW A T b) (i j:ℕ):k :=
 ∑ v∈ Finset.range (j+1),bi p q (i+j+1-v) v z
lemma zEq (z:TW A T b) (n:ℕ) :
   db q p (flip z) n= db p q z n:=by
 unfold db
 simp_rw [zqG]
 rw [← Finset.sum_range_reflect]
 refine Finset.sum_congr rfl (fun v hv => ?_)
 rw [Finset.mem_range] at hv
 rw [show n+1-1-v= n-v by omega,show n-(n-v)=v by omega]
lemma zzx (z:TW A T b) (i j:ℕ) :
   part p q z i j+ part q p (flip z) j i= db p q z (i+j+1):=by
 unfold part db
 rw [show i+j+1+1= (j+1)+(i+1) by omega,Finset.sum_range_add _ (j+1) (i+1)]
 congr 1
 rw [← Finset.sum_range_reflect]
 refine Finset.sum_congr rfl (fun v hv => ?_)
 rw [Finset.mem_range] at hv
 rw [zqG]
 congr 2 <;> omega
lemma zDl (z:TW A T b) (i j:ℕ) :
   bi p q (i+1) (j+1) z= part p q z i (j+1) - part p q z (i+1) j:=by
 rw [part,Finset.sum_range_succ,part,
   show i+(j+1)+1 - (j+1)= i+1 by omega,
   show i+(j+1)= i+1+j by omega,add_sub_cancel_left]
lemma zDm (z:TW A T b) (i:ℕ) :
   bi p q (i+1) 0 z= part p q z i 0:=by simp [part]
lemma zDk (z:TW A T b) (j:ℕ) :
   bi p q 0 (j+1) z= db p q z (j+1) - part p q z 0 j:=by
 rw [db,Finset.sum_range_succ,part,zero_add,Nat.sub_self,add_sub_cancel_left]
def stack (z:TW A T b) (j:ℕ):A :=
 ∑ v∈ Finset.range (j+1),jD A c ^ v* (column A b q v z:A)
lemma zDs (z:TW A T b) (j:ℕ) :
   stack q z j∈ A.W (b - 1+ ((j+1:ℕ):ℤ)):=by
 refine (A.W _).sum_mem (fun v hv => ?_)
 rw [Finset.mem_range] at hv
 exact A.zY (by omega)
   (qs (A.zgq c v) (column A b q v z).property)
lemma zyh (z:TW A T b) (j:ℕ) {n:ℕ} (hn:n < j+1) :
   jet p n (stack q z j)= db p q z n:=by
 simp only [stack,map_sum,jD,zcB,← znT,db]
 rw [← Finset.sum_filter]
 refine Finset.sum_congr ?_ (fun _ _ => rfl)
 ext v;simp;omega
lemma zyi (z:TW A T b) (i j:ℕ) :
   jet p (j+1+i) (stack q z j)= part p q z i j:=by
 simp only [stack,map_sum,jD,zcB,← znT,part]
 refine Finset.sum_congr rfl (fun v hv => ?_)
 rw [Finset.mem_range] at hv
 rw [if_pos (by omega),show j+1+i=i+j+1 by omega]
end
section Diagonal
variable {I:Type} (f:I→ A →ₐ[L.R] T)
lemma zDP (z:TW A T b) (q:zP T c) (s:I) (n:ℕ) :
   jet q n (diag f b z s)= db (jC (f s) q) q z n:=by
 induction z using zio with
 | add _ _ ih ih' =>
   simp only [map_add,Pi.add_apply,Submodule.coe_add,ih,ih',db,
     Finset.sum_add_distrib]
 | tmul x y =>
   rw [zbL,zdY,map_mul,← A.zpd,mul_comm,
     PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   refine Finset.sum_congr rfl (fun j _ => ?_)
   rw [zek]
   exact mul_comm ..
variable {f} {α:AbsoluteValue k ℝ} {l:ℕ} {M:ℝ}
def zad (α:AbsoluteValue k ℝ) (c:k) (l:ℕ) (z:TW A T b) (M:ℝ):Prop :=
 ∀ (p:zP A c) (q:zP T c) n,n < l→ α (db p q z n)≤ M
lemma zad.flip' {z:TW A T b} (h:zad α c l z M) :
   zad α c l (flip z) M:=by
 intro q p n hn
 rw [zEq]
 exact h p q n hn
lemma ztU [IsAlgClosed k] (hf:Cover.Splits f)
   {z:TW A T b} (h : ∀ s,zx α c l (diag f b z s:T) M) :
   zad α c l z M:=by
 intro p q n hn
 obtain ⟨s,hs⟩:=(hf q).surjective p
 change jC _ _ = _ at hs
 rw [← hs,← zDP]
 exact h s q n hn
end Diagonal
abbrev jH (A:Cover L) (c:k) (b:ℕ) :=
 A.qJ b c (b+1+1)
section Estimate
variable {α:AbsoluteValue k ℝ} {l:ℕ} {r M:ℝ}
lemma znz (hA:Local α A c l r) (b:ℕ) :
   Nonempty (qM α (jH A c b)):=by
 have:=hA.retraction (b+1)
 rwa [qI,show ((b+1:ℕ):ℤ) - 1= b by omega] at this
def table (z:TW A T b) (p:J A c (b+1)) (q:J T c (b+1)) :=
 part p.1 q.1 z p.2 q.2
lemma zzQ (hA:Local α A c l r) (hm:D L≤ b) (hl:b+b+1 < l)
   {z:TW A T b} (hM:0≤ M) (hz:zad α c l z M)
   (p:qM α (qI A c b)) (i:J A c (b+1)) (j:J T c (b+1)) :
   α (table z i j - qI A c b (p.back (table z · j)) i)≤ r^6*M:=by
 have et:tail c (b+1) (j.2.val+1) (stack j.1 z j.2)= (table z · j) :=
   funext fun _ => zyi ..
 have:=hA.zpy p hm (by omega) (zDs j.1 z j.2) hM
   (fun q n hn => by rw [zyh _ _ _ _ hn];exact hz q j.1 n (by omega)) i
 rwa [et] at this
lemma znv (hA:Local α A c l r) (hm:D L≤ b+1)
   (hl:b+1+(b+1)+1 < l)
   {z:TW A T (b+1)} (hM:0≤ M) (hz:zad α c l z M) :
   ∀ (p:qM α (jH A c b)) i j,
   α (table z i j - jH A c b (p.back (table z · j)) i)≤ r^6*M:=by
 have:=zzQ hA hm hl hM hz
 rwa [qI,show ((b+1:ℕ):ℤ) - 1= b by omega] at this
open scoped Classical
def zjN (p:qM α (jH A c b)) (x:J A c (b+1+1)→ T.W b):TW A T b :=
 letI:DecidableEq (J A c (b+1+1)):=fun _ _ => Classical.propDecidable _
 ∑ i,p.back (Pi.single i 1) ⊗ₜ x i
lemma zCE (p:qM α (jH A c b)) (x:J A c (b+1+1)→ T.W b)
   (i:J A c (b+1+1)) (j:J T c (b+1+1)) :
   bi i.1 j.1 i.2 j.2 (zjN p x) =
     jH A c b (p.back (fun u => jH T c b (x u) j)) i:=by
 rw [zjN,map_sum,← p.mul]
 refine Finset.sum_congr rfl (fun _ _ => ?_)
 rw [zek]
 rfl
lemma zCz (hT:Local α T c l r) (hm:D L≤ b+1)
   (hl:b+1+(b+1)+1 < l) {z:TW A T (b+1)} (hM:0≤ M)
   (hz:zad α c l z M) (i:J A c (b+1+1)) :
   ∃ x:T.W b,∀ j,α (table z i j - jH T c b x j)≤ r^7*M:=by
 obtain ⟨p⟩:=znz hT b
 refine ⟨-p.back (table (flip z) · i),fun j => ?_⟩
 have hh:=znv hT hm hl hM hz.flip' p j i
 have e:table z i j+ table (flip z) j i= db i.1 j.1 z (i.2.val+j.2.val+1) :=
   zzx ..
 rw [map_neg,Pi.neg_apply,eq_sub_of_add_eq e,sub_neg_eq_add,
   show ∀ a b c:k,a-b+c= a-(b-c) by intros;abel,show r^7*M= r*(r^6*M) by ring]
 exact hT.zaK.sub (by omega) ((hz _ _ _ (by omega)).trans
   (le_mul_of_one_le_left hM (one_le_pow₀ hT.one))) hh
lemma zAS (hA:Local α A c l r) (hT:Local α T c l r)
   (hm:D L≤ b+1)
   (hl:b+1+(b+1)+1 < l) {z:TW A T (b+1)} (hM:0≤ M)
   (hz:zad α c l z M) :
   ∃ w:TW A T b,∀ (i:J A c (b+1+1)) (j:J T c (b+1+1)),
     α (table z i j - bi i.1 j.1 i.2 j.2 w)≤ r^9*M:=by
 choose x hx using zCz hT hm hl hM hz
 obtain ⟨p⟩:=znz hA b
 refine ⟨zjN p x,fun i j => ?_⟩
 let y:=(table z · j)
 let y':=fun u => jH T c b (x u) j
 have hr:=hA.nonneg
 have hh:α (jH A c b (p.back y) i - jH A c b (p.back y') i)≤ r^8*M:=by
   rw [show r^8*M= r*(r^7*M) by ring]
   exact p.zDH (hA.zqH (by omega)) (by positivity) (fun i => hx i j) _
 rw [zCE,← sub_add_sub_cancel (table z i j) (jH A c b (p.back y) i),
   show r^9*M= r*(r^8*M) by ring]
 exact hA.zaK.add (by omega) ((znv hA hm hl hM hz p i j).trans
   (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.one (by decide)) hM)) hh
lemma zDD (hA:Local α A c l r) (hT:Local α T c l r)
   (hm:D L≤ b+1) (hl:b+1+(b+1)+1 < l)
   {z:TW A T (b+1)} (hM:0≤ M) (hz:zad α c l z M) :
   ∃ w:TW A T b,∀ (p:zP A c) (q:zP T c) i j,
     i≤ b+1→ j≤ b+1 →
     α (bi p q i j (z - diff A T c b w))≤ r^10*M:=by
 obtain ⟨w,hw⟩:=zAS hA hT hm hl hM hz
 refine ⟨w,fun p q i j hi hj => ?_⟩
 have hp (u v:ℕ) (hu:u≤ b+1) (hv:v≤ b+1) :
     α (part p q z u v - bi p q u v w)≤ r^9*M :=
   hw (p,⟨u,by omega⟩) (q,⟨v,by omega⟩)
 have hd (n:ℕ) (hn:n < l):α (db p q z n)≤ r^9*M :=
   (hz p q n hn).trans (le_mul_of_one_le_left hM (one_le_pow₀ hA.one))
 have hm':=le_mul_of_one_le_left
   (mul_nonneg (pow_nonneg hA.nonneg 9) hM) hA.one
 rw [map_sub,zqF,show r^10*M= r*(r^9*M) by ring]
 cases i <;> cases j <;> simp
 · simpa [db] using (hd 0 (by omega)).trans hm'
 · rw [zDk,show ∀ a b c:k,a-b+c= a-(b-c) by intros;abel]
   exact hA.zaK.sub (by omega) (hd _ (by omega)) (hp _ _ hi (by omega))
 · rw [zDm]
   exact (hp _ _ (by omega) hj).trans hm'
 · rw [zDl,sub_sub_sub_comm]
   exact hA.zaK.sub (by omega) (hp _ _ (by omega) hj) (hp _ _ hi (by omega))
end Estimate
open Arith.Gauge
variable {P:Type} [System P k]
abbrev len (L:Line k):=top L+ 2
structure zao (v:P) (A:Cover L) (c:k) (r:ℝ):Prop
   extends Local (abv v) A c (len L) r where
 zjY:Boundary (abv v) L c 1 (len L) r
 size : ∀ m:ℕ,m≤ zO L* (A.deg+ 1) →
   Real.exp (arch v (Real.log m))≤ r
def zef (A:Cover L) (c:k) (n l:ℕ) (v:P):A.W n→ ℝ :=
 test v (A.qJ n c l)
abbrev gw (A:Cover L) (c:k) (n:ℕ) (v:P) :=
 zef A c n (n+1) v
abbrev gtw (A T:Cover L) (c:k) (n:ℕ) (v:P):TW A T n→ ℝ :=
 tensor v (gw A c n v) (gw T c n v)
abbrev gh (A:Cover L) (c:k) (v:P):H A→ ℝ :=
 quotient (gw A c (B L) v) (toH A)
variable {I:Type}
def gi (f:I→ A →ₐ[L.R] T) (c:k) (v:P) (z:Image f):ℝ :=
 zR (gw T c (top L) v) z.val
variable {f:I→ A →ₐ[L.R] T}
abbrev qQ.ge (hc:qQ f) (c:k) (v:P):hc.Edge→ ℝ :=
 quotient (gi f c v) hc.toEdge
variable {n l:ℕ} {v:P}
lemma qe:IsSeminorm v (gw A c n v):=zhX ..
lemma zpQ [Finite I] (v:P) (c:k) (f:I→ A →ₐ[L.R] T):IsSeminorm v (gi f c v):=by
 have h:=IsSeminorm.zR (ι:=I) (qe (A:=T) (c:=c) (n:=top L) (v:=v))
 refine ⟨fun z => h.nonneg z.val,fun z w => h.add_le z.val w.val,fun a z => h.smul a z.val,?_⟩
 exact fun hv z w => h.jq hv z.val w.val
lemma zyy (c:k) (l:ℕ) (v:P) (x:A.W n) :
   zx (abv v) c l x.val (zef A c n l v x) :=
 zx.zjJ (fun i => zgA v (A.qJ n c l) x i)
lemma zeh (c:k) (v:P) (x:A.W n) :
   zx (abv v) c (n+1) x.val (gw A c n v x) :=
 zyy c _ v x
lemma ziO {x:A.W n} {M:ℝ} (hM:0≤ M)
   (hx:zx (abv v) c l x.val M) :
   zef A c n l v x≤ M :=
 zjL hM hx.zB
lemma zcb {x:A.W n} {M:ℝ} (hM:0≤ M)
   (hx:zx (abv v) c (n+1) x.val M) :
   gw A c n v x≤ M:=ziO hM hx
lemma zqp [qv A] (hA:Ordinary A c) (hl:n < l) :
   Function.Injective (A.qJ n c l):=by
 obtain ⟨F,_⟩:=qv.zcu (A:=A)
 exact F.zhS hA (by omega)
section Good
variable (P) [Laws P]
lemma znE [qv A] (hA:Ordinary A c) (hl:n < l) :
   Good (P:=P) (zef A c n l) :=
 zpN (zqp hA hl)
lemma zeo [qv A] (hA:Ordinary A c) (n:ℕ) :
   Good (P:=P) (gw A c n) :=
 znE P hA (by omega)
lemma zEv [qv A] (hA:Ordinary A c) :
   Good (P:=P) (gh A c) :=
 (zeo P hA _).quotient (toH_surjective _)
lemma zjx [qv A] [qv T] (hA:Ordinary A c)
   (hT:Ordinary T c) (n:ℕ) :
   Good (P:=P) (gtw A T c n) :=
 (zeo P hA n).tensor (zeo P hT n)
variable [qv T] [Finite I]
lemma zjI (f:I→ A →ₐ[L.R] T) (hT:Ordinary T c) :
   Good (P:=P) (gi f c) :=
 (zeo P hT _).zR.submodule (Image f)
lemma qQ.zEu (hc:qQ f) (hT:Ordinary T c) :
   Good (P:=P) (hc.ge c) :=
 (zjI P f hT).quotient hc.toEdge_surjective
end Good
lemma zjy (v:P) {j m:ℕ} (he:j+ m= n) (x:A.W m) :
   gw A c n v (A.zbY c j (by omega) x)= gw A c m v x:=by
 apply le_antisymm
 · refine zcb (qe.nonneg _) ?_
   rw [zfR]
   exact (zeh c v x).shift (qe.nonneg _) _ (by omega)
 · refine zcb (qe.nonneg _) ?_
   have:=zeh c v (n:=n) (A.zbY c j (by omega) x)
   rw [zfR] at this
   exact this.zDX (by omega)
lemma zEw (v:P) {j:ℕ} (hj:j≤ n+1) (x:A.W n) :
   Arith.Gauge.sup v (A.qJ n c j x)≤ gw A c n v x :=
 ziO (qe.nonneg _) ((zeh c v x).mono hj le_rfl)
namespace zao
variable {r:ℝ} (hA:zao v A c r)
include hA
lemma expand (hn:n < len L) (x:A.W n) :
   zx (abv v) c (len L) x.val (r*gw A c n v x) :=
 hA.zgR hn x.property (qe.nonneg _) (zeh c v x)
lemma zEx (hn:n < len L) (hl:l≤ len L) (x:A.W n) :
   zef A c n l v x≤ r*gw A c n v x :=
 ziO (mul_nonneg hA.nonneg (qe.nonneg _)) ((hA.expand hn x).mono hl le_rfl)
lemma zCX (hn:n < len L) {j:ℕ} (hj:j+ D L≤ n)
   (y:J A c j→ k) :
   ∃ x:A.W n,A.qJ n c j x= y ∧
     gw A c n v x≤ r^7*Arith.Gauge.sup v y:=by
 obtain ⟨x,hx,he,hs⟩:=hA.lift (lt_of_le_of_lt hj hn)
   (n:=n) (by unfold D at hj;omega) y (zga v y)
   (Arith.Gauge.le_sup v y)
 exact ⟨⟨x,hx⟩,he,zcb
   (mul_nonneg (pow_nonneg hA.nonneg _) (zga ..)) (hs.mono hn le_rfl)⟩
lemma zEb {m:ℕ} (h:m+ D L≤ n) (hn:n < len L) (x:A.W m) :
   gw A c n v (zbi A h x)≤ r^3* gw A c m v x:=by
 have ht:=hA.zjY.forward hA.zaK le_rfl (hA.expand (by omega) x)
 rw [one_smul,Algebra.smul_def] at ht
 refine zcb (mul_nonneg (pow_nonneg hA.nonneg _) (qe.nonneg _)) ?_
 exact ht.mono hn (le_of_eq (by ring))
lemma zDR {m:ℕ} (h:m+ D L≤ n) (hn:n < len L) (x:A.W m) :
   gw A c m v x≤ r^3* gw A c n v (zbi A h x):=by
 have ht:zx (abv v) c (len L) ((1:k) • L.d • x.val)
     (r*gw A c n v (zbi A h x)):=by
   rw [one_smul,Algebra.smul_def]
   exact hA.expand hn (zbi A h x)
 refine zcb (mul_nonneg (pow_nonneg hA.nonneg _) (qe.nonneg _)) ?_
 exact (hA.zjY.backward hA.zaK le_rfl ht).mono (by omega)
   (le_of_eq (by ring))
omit hA in
lemma zEp [Finite I] (hT:zao v T c r) (hc:qQ f)
   (x:I→ T.W (mid L)) :
   gi f c v (hc.zeC x)≤ r^3* zR (gw T c (mid L) v) x:=by
 have hr:=pow_nonneg hT.nonneg 3
 refine zgd (mul_nonneg hr (qe.zR.nonneg x)) (fun i => ?_)
 rw [hc.ziX]
 exact (hT.zEb _ (show top L < len L by unfold len;omega) _).trans
   (mul_le_mul_of_nonneg_left (zcD _ _ i) hr)
lemma zDi (hT:zao v T c r) (f:I→ A →ₐ[L.R] T)
   (x:A.W (B L)) (y:T.W (B L)) :
   gi f c v (qU f (x ⊗ₜ y)) ≤
     r^3* (gw A c (B L) v x* gw T c (B L) v y):=by
 have hr:=mul_nonneg (pow_nonneg hA.nonneg 3)
   (mul_nonneg ((qe (c:=c) (v:=v)).nonneg x)
     ((qe (c:=c) (v:=v)).nonneg y))
 refine zgd hr (fun i => zcb hr (fun q n hn => ?_))
 change abv v (jet q n (diag f _ (x ⊗ₜ y) i))≤ _
 rw [zbL,zdY,map_mul,← zpd]
 have hl:B L < len L:=by unfold len top;omega
 exact (((hA.expand hl x).ps (jC (f i) q)).mul ((hT.expand hl y).ps q)
   hA.zaK le_rfl n (by unfold len;omega)).trans (le_of_eq (by ring))
set_option maxHeartbeats 450000 in
lemma zBU [Finite I] (hT:zao v T c r) (hc:qQ f)
   (e:H A ⊗[k] H T →ₗ[k] hc.Edge)
   (he : ∀ x y,e (toH A x ⊗ₜ toH T y)= hc.toEdge (qU f (x ⊗ₜ y)))
   (z:H A ⊗[k] H T) :
   hc.ge c v (e z)≤ r^3* tensor v (gh A c v) (gh T c v) z:=by
 have hg:IsSeminorm v (gi f c v) :=
   zpQ v c f
 refine zsS qe qe (toH_surjective A)
   (toH_surjective T) (hg.quotient hc.toEdge_surjective) e (pow_nonneg hA.nonneg _)
   (fun x y => ?_) z
 rw [he]
 exact (hg.zaF _ _).trans (hA.zDi hT f ..)
lemma sub_le {V:Type} [AddCommGroup V] [Module k V] {g:V→ ℝ}
   (hg:IsSeminorm v g) {x y:V} {M:ℝ} (hx:g x≤ M) (hy:g y≤ M) :
   g (x-y)≤ r*M:=by
 have hM:=(hg.nonneg x).trans hx
 have:=hg.zdS (f := ![x,-y]) hM (by
   intro i
   fin_cases i <;> simpa [hg.map_neg])
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA.size 2 ?_) hM)
 · simpa [sub_eq_add_neg]
 · rw [Nat.mul_add,Nat.mul_one];unfold zO D;omega
lemma up_le (hn:n+1 < len L) (x:A.W n) :
   gw A c (n+1) v (up A n x)≤ r*gw A c n v x :=
 zcb (mul_nonneg hA.nonneg (qe.nonneg _))
   ((hA.expand (by omega) x).mono hn le_rfl)
omit hA in
lemma zqt (c:k) (v:P) (x:A.W n) :
   gw A c (n+1) v (raise A c n x)= gw A c n v x:=by
 have e:raise A c n x= A.zbY c 1 (by omega) x:=by
   ext;rw [raise,shift_apply,zfR]
 rw [e,zjy _ (by omega)]
lemma zEr (hT:zao v T c r) (hn:n+1 < len L)
   (w:TW A T n) :
   gtw A T c (n+1) v (diff A T c n w)≤ r^2* gtw A T c n v w:=by
 have hg:IsSeminorm v (gtw A T c (n+1) v):=zeZ ..
 refine hg.zfb _ (sq_nonneg r) (fun x y => ?_) w
 rw [zji,sq,mul_assoc]
 apply hA.sub_le hg
 · refine (qe.zdu qe _ _).trans ?_
   rw [zqt,mul_left_comm r]
   exact mul_le_mul_of_nonneg_left (hT.up_le hn y) (qe.nonneg x)
 · refine (qe.zdu qe _ _).trans ?_
   rw [zqt,← mul_assoc]
   exact mul_le_mul_of_nonneg_right (hA.up_le hn x) (qe.nonneg y)
lemma zqY [qv A] (hn:n < zO L)
   {z:TW A T n} {M:ℝ} (hM:0≤ M)
   (hz : ∀ (p:zP A c) (q:zP T c) i j,i≤ n→ j≤ n →
     abv v (bi p q i j z)≤ M) :
   gtw A T c n v z≤ r*M:=by
 refine (zux (zqp hA.ord (lt_add_one n)) (T.qJ n c (n+1))
   (fun i j => bi i.1 j.1 i.2 j.2) (fun i j x y => zek _ _ _ _ x y)
   v z hM (fun i j => hz _ _ _ _ (by omega) (by omega))).trans ?_
 refine mul_le_mul_of_nonneg_right (hA.size _ ((jR A hn).trans ?_)) hM
 exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
section Strict
variable [IsAlgClosed k] [Finite I] [qv A]
variable (hT:zao v T c r) (hf:Cover.Splits f)
include hT hf
set_option maxHeartbeats 450000 in
lemma approx (z:TW A T (B L)) :
   ∃ w:TW A T (pred L),
     gtw A T c (B L) v (z - diff A T c (pred L) w)
     ≤ r^12* gi f c v (qU f z):=by
 have hi:IsSeminorm v (gi f c v):=zpQ v c f
 have hm:=mul_nonneg hA.nonneg (hi.nonneg (qU f z))
 have hz:zad (abv v) c (len L) z (r* gi f c v (qU f z)):=by
   refine ztU hf (fun s => ?_)
   have htop:top L < len L:=by unfold len;omega
   exact (hT.expand htop _).mono le_rfl (mul_le_mul_of_nonneg_left
     (zcD _ (diag f (B L) z) s) hA.nonneg)
 obtain ⟨w,hw⟩:=zDD (b:=pred L) hA.toLocal hT.toLocal
   (by change D L≤ B L;unfold B;omega)
   (by change top L+ 1 < top L+ 2;omega) hm hz
 have hl:B L < zO L:=by unfold B zO D;omega
 exact ⟨w,(hA.zqY hl (mul_nonneg (pow_nonneg hA.nonneg _) hm) hw).trans
   (le_of_eq (by ring))⟩
omit hA hT hf [IsAlgClosed k] [Finite I] [qv A] in
lemma zpY (w:TW A T (pred L)) :
   qU f (diff A T c (pred L) w)= 0 :=
 Subtype.ext (zCJ ..)
lemma zDh (y:Image f) :
   ∃ x,qU f x= y ∧
     gtw A T c (B L) v x≤ r^12* gi f c v y:=by
 have hs:Function.Surjective (qU f):=LinearMap.surjective_rangeRestrict _
 obtain ⟨z,rfl⟩:=hs y
 obtain ⟨w,hw⟩:=hA.approx hT hf z
 exact ⟨_,by rw [map_sub,zpY];exact sub_zero (qU f z),hw⟩
variable [Laws P] [qv T]
omit hf [IsAlgClosed k] [Finite I] in
lemma zxU :
   Function.Injective (diff A T c (pred L)):=by
 refine (injective_iff_map_eq_zero _).mpr (fun w hw => ?_)
 have hg:=(zjx P hA.ord hT.ord (pred L)).je v
 apply (hg.zero_iff _).mp
 refine le_antisymm ?_ (hg.nonneg _)
 simpa using hA.zqY (n:=pred L) (z:=w)
   (by unfold pred zO D;omega) (le_refl 0) (by
     intros;rw [zxf _ _ hw,map_zero])
lemma zDQ :
   LinearMap.ker (qU f)= LinearMap.range (diff A T c (pred L)):=by
 ext z:1
 rw [LinearMap.mem_ker,LinearMap.mem_range]
 constructor
 · intro hz
   obtain ⟨w,hw⟩:=hA.approx hT hf z
   rw [hz,(zjI P f hT.ord).map_zero,mul_zero] at hw
   have hg:=(zjx P hA.ord hT.ord (B L)).je v
   exact ⟨w,(sub_eq_zero.mp ((hg.zero_iff _).mp (le_antisymm hw (hg.nonneg _)))).symm⟩
 · rintro ⟨w,rfl⟩;exact zpY w
end Strict
end zao
end qa.zbm
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
open Polynomial
open scoped NNReal
variable {k:Type} [Field k] {L:Line k} (A:Cover L)
variable {Ω:Type*} [NormedField Ω] (ι:k →+* Ω) (c:Ω) (r:ℝ)
def zE (x:A):ℝ :=
 max 0 (⨆ p:{p:A.Pt ι // ‖A.z p - c‖≤ r},‖p.1 x‖)
def qA:A→ ℝ:=A.zE ι 0 1
lemma jv (x:A):0≤ A.zE ι c r x:=le_max_left ..
lemma zfo (x:A):0≤ A.qA ι x:=jv ..
private lemma zDZ (f:k[X]) :
   ∃ M:ℝ≥0,∀ p:A.Pt ι,‖A.z p - c‖≤ r → ‖p (algebraMap _ _ f)‖≤ M:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg =>
   obtain ⟨M,hM⟩:=hf;obtain ⟨N,hN⟩:=hg
   refine ⟨M+N,fun p hp => ?_⟩
   rw [_root_.map_add,_root_.map_add]
   exact (norm_add_le ..).trans (add_le_add (hM p hp) (hN p hp))
 | monomial n a =>
   refine ⟨‖ι a‖₊ * (r.toNNReal + ‖c‖₊)^n,fun p hp => ?_⟩
   rw [← C_mul_X_pow_eq_monomial,_root_.map_mul,_root_.map_pow,← A.zat,
       ← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply,_root_.map_mul,
       _root_.map_pow,Sol.commutes,norm_mul,norm_pow]
   simp only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_add,coe_nnnorm]
   gcongr
   calc
     ‖A.z p‖ = ‖(A.z p - c)+ c‖ := by rw [sub_add_cancel]
     _≤ _:=(norm_add_le ..).trans (add_le_add (hp.trans (le_max_left ..)) le_rfl)
private lemma zET {x:A} (hx:x∈ A.reg) :
   ∃ M:ℝ,∀ p:A.Pt ι,‖A.z p - c‖≤ r → ‖p x‖≤ M:=by
 obtain ⟨f,hf,hx⟩:=hx
 choose M hM using zDZ A ι c r
 let m:=(Finset.range f.natDegree).sup fun i => M (f.coeff i)
 refine ⟨(m:ℝ)+ 1,fun p hp => ?_⟩
 let g:=p.toRingHom.comp (algebraMap k[X] A)
 have hz:(f.map g).IsRoot (p.toRingHom x):=by
   rw [IsRoot,eval_map,← hom_eval₂,hx,map_zero]
 have h:(f.map g).cauchyBound≤ m+ 1:=by
   rw [cauchyBound,(hf.map g).leadingCoeff,nnnorm_one,div_one,hf.natDegree_map]
   refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
   rw [coeff_map]
   exact le_trans (show ‖g (f.coeff i)‖₊≤ M (f.coeff i) from hM _ p hp)
     (Finset.le_sup (f:=fun i => M (f.coeff i)) hi)
 exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound (hf.map g).ne_zero).le.trans h)
variable {A ι c r}
lemma zbz {x:A} {M:ℝ} (hM:0≤ M)
   (h : ∀ p:A.Pt ι,‖A.z p - c‖≤ r → ‖p x‖≤ M) :
   A.zE ι c r x≤ M :=
 max_le hM (Real.iSup_le (fun p => h p.1 p.2) hM)
lemma zdz {x:A} (hx:x∈ A.reg)
   (p:A.Pt ι) (hp : ‖A.z p - c‖≤ r) : ‖p x‖≤ A.zE ι c r x:=by
 refine le_max_of_le_right (le_ciSup
   (f:=fun p:{p:A.Pt ι // ‖A.z p - c‖≤ r} => ‖p.1 x‖) ?_ ⟨p,hp⟩)
 obtain ⟨M,hM⟩:=zET A ι c r hx
 exact ⟨M,by rintro _ ⟨q,rfl⟩;exact hM q.1 q.2⟩
lemma zxG {x:A} (hx:x∈ A.reg) {r':ℝ} (h:r≤ r') :
   A.zE ι c r x≤ A.zE ι c r' x :=
 zbz (jv ..) fun p hp => zdz hx p (hp.trans h)
section
variable (A ι c r)
@[simp] lemma zxH:A.zE ι c r 0= 0 :=
 le_antisymm (zbz le_rfl fun _ _ => by simp) (jv ..)
@[simp] lemma zHu:A.qA ι 0= 0 :=
 zxH ..
@[simp] lemma zyz (x:A):A.zE ι c r (-x)= A.zE ι c r x:=by
 simp [zE]
@[simp] lemma zHO (x:A):A.qA ι (-x)= A.qA ι x :=
 zyz ..
end
section
variable (ι c r) {x y:A} (hx:x∈ A.reg) (hy:y∈ A.reg)
include hx hy
omit hy
end
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv
open Polynomial
namespace Gauss
open scoped NNReal
section Fractions
variable {A:Type*} [CommRing A] [Nontrivial A]
variable (v:AbsoluteValue A ℝ) (hv:IsNonarchimedean v)
include hv in
def toValuation:Valuation A ℝ≥0 where
 toFun a:=⟨v a,v.nonneg a⟩
 map_zero':=NNReal.eq (map_zero v)
 map_one':=NNReal.eq (map_one v)
 map_mul' a b:=NNReal.eq (map_mul v a b)
 map_add_le_max' a b:=hv a b
@[simp] lemma zGB (a:A):(toValuation v hv a:ℝ)= v a:=rfl
lemma toValuation_avoids:nonZeroDivisors A≤ (toValuation v hv).supp.primeCompl :=
 fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))
variable {L:Type*} [Field L]
def ofValuation (w:Valuation L ℝ≥0):AbsoluteValue L ℝ where
 toFun x:=w x
 map_mul' _ _:=congrArg NNReal.toReal (w.map_mul _ _)
 nonneg' _:=NNReal.coe_nonneg _
 eq_zero' _:=NNReal.coe_eq_zero.trans w.zero_iff
 add_le' x y:=NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))
lemma zup (w:Valuation L ℝ≥0):IsNonarchimedean (ofValuation w) :=
 fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)
variable (L) [Algebra A L] [IsFractionRing A L]
def zgy:AbsoluteValue L ℝ :=
 ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)
lemma zia:IsNonarchimedean (zgy v hv L):=zup _
@[simp] lemma zeR (a:A) :
   zgy v hv L (algebraMap A L a)= v a :=
 congrArg NNReal.toReal
   ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)
end Fractions
section Polynomial
variable {A:Type*} [CommRing A]
variable (v:AbsoluteValue A ℝ)
lemma zdm {f:A[X]} {r:ℝ} :
   f.gaussNorm v 1≤ r↔ ∀ n,v (f.coeff n)≤ r:=by
 constructor
 · intro h n
   simpa only [one_pow,mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
 · intro h
   obtain ⟨i,hi⟩:=f.exists_eq_gaussNorm v 1
   rw [hi,one_pow,mul_one]
   exact h i
variable (hv:IsNonarchimedean v)
def zqN:AbsoluteValue A[X] ℝ :=
 letI:=gaussNorm_isAbsoluteValue hv zero_lt_one
 IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)
lemma zxB:IsNonarchimedean (zqN v hv) :=
 isNonarchimedean_gaussNorm v hv zero_le_one
end Polynomial
end Gauss
variable {k:Type*} [Field k]
section
variable (v:AbsoluteValue k ℝ) (hv:IsNonarchimedean v)
def zai:AbsoluteValue (RatFunc k) ℝ :=
 Gauss.zgy (Gauss.zqN v hv) (Gauss.zxB v hv) (RatFunc k)
lemma zmk:IsNonarchimedean (zai v hv) :=
 Gauss.zia _ _ _
@[simp] lemma zeM (f:k[X]) :
   zai v hv (algebraMap k[X] (RatFunc k) f)= f.gaussNorm v 1 :=
 Gauss.zeR _ _ _ _
@[simp] lemma zdO (a:k):zai v hv (RatFunc.C a)= v a:=by
 rw [← RatFunc.algebraMap_C,zeM,gaussNorm_C]
@[simp] lemma zFK (a:k) :
   zai v hv (algebraMap k (RatFunc k) a)= v a :=
 zdO v hv a
@[simp] lemma zIp:zai v hv RatFunc.X= 1:=by
 rw [← RatFunc.algebraMap_X,zeM,← monomial_one_one_eq_X,gaussNorm_monomial]
 simp
@[simp] lemma zHG (f:k[X]):zai v hv f= f.gaussNorm v 1 :=
 zeM v hv f
end
variable {Ω:Type*} [NormedField Ω]
structure zF (ι:k →+* Ω) (x:Ω):Prop where
 norm_eq_one : ‖x‖ = 1
 zfv (f:k[X]) (i:ℕ) : ‖ι (f.coeff i)‖≤ ‖f.eval₂ ι x‖
namespace Gauss
variable {ι:k →+* Ω} {x:Ω}
def zes (ι:k →+* Ω):AbsoluteValue k ℝ where
 toFun a := ‖ι a‖
 map_mul' a b:=by simp
 nonneg' _:=norm_nonneg _
 eq_zero' a:=by simp
 add_le' a b:=by simpa using norm_add_le (ι a) (ι b)
@[simp] lemma zzy (a:k):zes ι a = ‖ι a‖ := rfl
variable [IsUltrametricDist Ω]
lemma zib:IsNonarchimedean (zes ι):=by
 intro a b
 simpa only [zzy,map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)
lemma zfG (hx : ‖x‖≤ 1) (f:k[X]) {r:ℝ}
   (h : ∀ i,‖ι (f.coeff i)‖≤ r) : ‖f.eval₂ ι x‖≤ r:=by
 rw [eval₂_eq_sum_range]
 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
   ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
 rw [norm_mul,norm_pow]
 exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)
end Gauss
namespace zF
variable {ι:k →+* Ω} {x:Ω} (hx:zF ι x)
include hx
lemma eval_injective:Function.Injective (eval₂RingHom ι x):=by
 refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
 change f.eval₂ ι x= 0 at hf
 ext i
 have:=hx.zfv f i
 simpa [hf] using this
def qH:RatFunc k →+* Ω:=IsFractionRing.lift hx.eval_injective
@[simp] lemma zhs (f:k[X]) :
   hx.qH (algebraMap k[X] (RatFunc k) f)= f.eval₂ ι x :=
 IsFractionRing.lift_algebraMap _ _
@[simp] lemma zpK (a:k):hx.qH (RatFunc.C a)= ι a:=by
 rw [← RatFunc.algebraMap_C,zhs,eval₂_C]
@[simp] lemma zCO:hx.qH RatFunc.X= x:=by
 rw [← RatFunc.algebraMap_X,zhs,eval₂_X]
@[simp] lemma zFX (a:k) :
   hx.qH (algebraMap k (RatFunc k) a)= ι a :=
 hx.zpK a
variable {k':Type*} [Field k'] {Ω':Type*} [NormedField Ω']
lemma restrict (j:k' →+* k):zF (ι.comp j) x:=by
 refine ⟨hx.norm_eq_one,fun f i ↦ ?_⟩
 simpa only [coeff_map,eval₂_map,RingHom.comp_apply] using hx.zfv (f.map j) i
omit hx in
lemma map_iff (φ:Ω →+* Ω') (h : ∀ a,‖φ a‖ = ‖a‖) :
   zF (φ.comp ι) (φ x)↔ zF ι x:=by
 constructor <;> rintro ⟨h1,h2⟩ <;> exact
   ⟨by simpa only [h] using h1,
     fun f i ↦ by simpa only [RingHom.comp_apply,← hom_eval₂,h] using h2 f i⟩
lemma map (φ:Ω →+* Ω') (h : ∀ a,‖φ a‖ = ‖a‖) :
   zF (φ.comp ι) (φ x) :=
 (map_iff φ h).2 hx
variable [IsUltrametricDist Ω]
lemma zml (f:k[X]) {r:ℝ} :
   ‖f.eval₂ ι x‖≤ r↔ ∀ i,‖ι (f.coeff i)‖≤ r :=
 ⟨fun h i ↦ (hx.zfv f i).trans h,Gauss.zfG hx.norm_eq_one.le f⟩
end zF
lemma zF.zCp
   (v:AbsoluteValue k ℝ) (hv:IsNonarchimedean v) (j:RatFunc k →+* Ω)
   (hj : ∀ a,‖j a‖ = zai v hv a) :
   zF (j.comp RatFunc.C) (j RatFunc.X):=by
 refine ⟨by simp [hj],fun f i ↦ ?_⟩
 have he:eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
     j.comp (algebraMap k[X] (RatFunc k)):=by
   apply ringHom_ext
   · intro a
     simp
   · simp
 change ‖j (RatFunc.C _)‖≤ ‖eval₂RingHom _ _ f‖
 rw [he,RingHom.comp_apply,hj,hj,zdO,zeM]
 exact (Gauss.zdm v).mp le_rfl i
namespace Gauss
end Gauss
namespace zF
variable [IsUltrametricDist Ω] {ι:k →+* Ω} {x:Ω} {n:ℕ}
end zF
lemma Gauss.zEH {R:Type*} [Semiring R] {j j':RatFunc k →+* R}
   (h : ∀ a,j (RatFunc.C a)= j' (RatFunc.C a)) (hX:j RatFunc.X= j' RatFunc.X) :
   j= j':=by
 apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
 apply ringHom_ext
 · simpa using h
 · simpa using hX
lemma zF.zBZ (j:RatFunc k →+* Ω)
   (h:zF (j.comp RatFunc.C) (j RatFunc.X)) :
   h.qH= j :=
 Gauss.zEH h.zpK h.zCO
end Ztv
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
variable {k:Type} [Field k] {L:Line k} (A:Cover L)
variable {Ω:Type} [NormedField Ω] (ι:k →+* Ω)
structure zab (traceLoss:ℝ):Prop where
 zFe {x:A} (hx:x∈ A.reg) (hne:x≠ 0) (c:Ω) {r:ℝ} (hr:0 < r) :
   0 < A.zE ι c r x
 zjR {x:A} (hx:x∈ A.reg) {c:Ω} {r:ℝ} (hr:0 < r)
     {M:ℝ} (hM:0≤ M) :
   A.zE ι c r x≤ M ↔
     ∀ m i:ℕ,‖(Polynomial.taylor c
       ((A.jc (x^m)).map ι)).coeff i‖ * r^i≤ traceLoss* M^m
 zjw {n:ℕ} {x:A} (hx:x∈ A.W n)
     (c:Ω) {r:ℝ} (hr:0 < r) (p:A.Pt ι) :
   ‖p x‖≤ A.zE ι c r x* (max 1 (‖A.z p - c‖ / r)) ^ n
namespace zab
variable {A ι} {loss:ℝ} (h:zab A ι loss)
include h
lemma zev {n:ℕ} {x:A} (hx:x∈ A.W n) (p:A.Pt ι) :
   ‖p x‖≤ A.qA ι x* (max 1 ‖A.z p‖) ^ n:=by
 simpa [qA] using h.zjw hx 0 zero_lt_one p
lemma compare {n:ℕ} {x:A} (hx:x∈ A.W n)
   {c c':Ω} {r r' s:ℝ} (hr:0 < r) (hs:1≤ s)
   (hsub : ∀ z,‖z - c'‖≤ r' → ‖z - c‖≤ s* r) :
   A.zE ι c' r' x≤ A.zE ι c r x* s ^ n:=by
 refine zbz (mul_nonneg (jv ..) (pow_nonneg (by linarith) _))
   fun p hp => (h.zjw hx c hr p).trans ?_
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
   (max_le hs ((div_le_iff₀ hr).mpr (hsub _ hp))) _) (jv ..)
lemma zex {n:ℕ} {x:A} (hx:x∈ A.W n)
   (c:Ω) {r r':ℝ} (hr:0 < r) (hr':r≤ r') :
   A.zE ι c r' x≤ A.zE ι c r x* (r'/r) ^ n:=by
 refine h.compare hx hr ((one_le_div hr).mpr hr') ?_
 rw [div_mul_cancel₀ _ hr.ne']
 exact fun _ => id
end zab
open PowerSeries
def jw (g:ℕ):Prop :=
 (∃ T:Cover L,A.SplitBy T∧ T.Regular∧ T.deg= g)∨ g= A.deg.factorial
lemma SplitBy.zcU {A T:Cover L} (h:A.SplitBy T) (hT:T.Regular) :
   A.jw T.deg :=
 Or.inl ⟨T,h,hT,rfl⟩
lemma jw.ne_zero {A:Cover L} {g:ℕ} (h:A.jw g) :
   g≠ 0:=by
 rcases h with ⟨T,_,hT,rfl⟩|rfl
 · exact hT.2
 · exact Nat.factorial_ne_zero _
structure zdM (c:Ω) (R S W:ℝ) (loss:ℕ→ ℝ):Prop where
 cauchy {x:A} {M:ℝ} (hM:0≤ M)
     (h : ∀ p:A.Pt ι,‖A.z p - c‖ < R → ‖p x‖≤ M)
     (p:A.Fiber ι c) (i:ℕ) :
   ‖coeff i (A.taylor p.1 x)‖ * S ^ i≤ M
 zbP {x:A} (hx:x∈ A.reg) (p:A.Fiber ι c) (i:ℕ) :
   ‖coeff i (A.taylor p.1 x)‖ * S ^ i≤ A.zE ι c S x
 qI {n:ℕ} {x:A} (hx:x∈ A.W n) {M:ℝ} (hM:0≤ M)
     (h : ∀ (p:A.Fiber ι c) (i:ℕ),i≤ n → ‖coeff i (A.taylor p.1 x)‖ * W ^ i≤ M) :
   A.zE ι c W x≤ loss n* M
class qX:Prop where
 complex {k:Type} [Field k] [CharZero k] {L:Line k}
     (A:Cover L) (ι:k →+* ℂ) :
   A.zab ι A.deg
 finite {k:Type} [Field k] [CharZero k] {L:Line k}
     {Ω:Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
     (A:Cover L) (ι:k →+* Ω) :
   A.zab ι 1
 zFc {k:Type} [Field k] [CharZero k] {L:Line k}
     {Ω:Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
     {A:Cover L} {ι:k →+* Ω} {z:Ω} (hz:zF ι z)
     {x:A} (hx:x∈ A.reg) {M:ℝ} (hM:0≤ M) :
   A.qA ι x≤ M↔ ∀ p:A.Fiber ι z,‖p.1 x‖≤ M
 zoI {k:Type} [Field k] [CharZero k] {L:Line k}
     (A:Cover L) (ι:k →+* ℂ) {c:ℂ} {R:ℝ} (hR:0 < R)
     (hd : ∀ z,‖z - c‖ < R→ L.d.eval₂ ι z≠ 0) :
   A.zdM ι c R R (R / 4) (fun n ↦ 2* (n+1:ℝ))
 zpm {k:Type} [Field k] [CharZero k] {L:Line k}
     {Ω:Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
     (A:Cover L) (ι:k →+* Ω) {g:ℕ} (hg:A.jw g)
     {c:Ω} {R:ℝ} (hR:0 < R) (hd : ∀ z,‖z - c‖ < R→ L.d.eval₂ ι z≠ 0) :
   A.zdM ι c R (R * ‖(g:Ω)‖ ^ 2) (R * ‖(g:Ω)‖ ^ 2) (fun _ ↦ 1)
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
variable {k:Type} [Field k] {L:Line k} (A:Cover L)
variable {K K':Type} [Field K] [Field K']
variable {ι:k →+* K} {x:K}
def zea (σ:K →+* K') (p:A.Fiber ι x):A.Fiber (σ.comp ι) (σ x) :=
 ⟨p.val.map σ,congrArg σ p.property⟩
@[simp]
lemma zHp (σ:K →+* K') (p:A.Fiber ι x) :
   (A.zea σ p).val= p.val.map σ:=rfl
lemma zul (σ:K →+* K') :
   Function.Injective (A.zea σ (ι:=ι) (x:=x)):=by
 intro p q h
 exact Subtype.ext (Sol.ext fun a => σ.injective <|
   congrArg (fun p':A.Fiber _ _ => p'.val a) h)
section
variable [IsAlgClosed K]
lemma zkX (σ:K →+* K') :
   Function.Bijective (A.zea σ (ι:=ι) (x:=x)):=by
 apply (A.zul σ).bijective_of_nat_card_le
 cases isEmpty_or_nonempty (A.Fiber (σ.comp ι) (σ x))
 · simp
 next h =>
   obtain ⟨p⟩:=h
   have hp:=(A.qY p.val).ne_zero
   rw [p.property,← Polynomial.hom_eval₂] at hp
   rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
     A.jN ((map_ne_zero_iff σ σ.injective).mp hp)]
   exact A.zir _ _
def zcM (σ:K →+* K') :
   A.Fiber ι x ≃ A.Fiber (σ.comp ι) (σ x) :=
 Equiv.ofBijective _ (A.zkX σ)
@[simp]
lemma zHJ (σ:K →+* K') (p:A.Fiber ι x) :
   (A.zcM σ p).val= p.val.map σ:=rfl
lemma zuo (σ:K →+* K')
   (p:A.Fiber (σ.comp ι) (σ x)) (a:A) :
   σ (((A.zcM σ).symm p).val a)= p.val a :=
 congrArg (fun p' => p'.val a) ((A.zcM σ).apply_symm_apply p)
variable {ι':k →+* K'} {x':K'}
def zdQ (σ:K →+* K') (h:σ.comp ι= ι') (hx:σ x= x') :
   A.Fiber ι x ≃ A.Fiber ι' x':=h ▸ hx ▸ A.zcM σ
@[simp]
lemma zhL (σ:K →+* K') (h:σ.comp ι= ι') (hx:σ x= x')
   (p:A.Fiber ι x) (a:A) :
   (A.zdQ σ h hx p).val a= σ (p.val a):=by
 subst ι' x'
 rfl
lemma zFC (σ:K →+* K') (h:σ.comp ι= ι') (hx:σ x= x')
   (p:A.Fiber ι' x') (a:A) :
   σ (((A.zdQ σ h hx).symm p).val a)= p.val a:=by
 subst ι' x'
 exact A.zuo σ p a
end
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
open PowerSeries LaurentSeries Arith Real
variable {L:Line zb}
structure jr (A:Cover L) (c:zb) (v:Emb zb) (loss:ℝ):Prop where
 nonneg:0≤ loss
 zqm {n r:ℕ} {x:A} (hx:L.d ^ r • x∈ A.W n)
     (p:A.Fiber (.id _) c) (i:ℕ) :
   v.abv (coeff i (A.taylor p.val x)) ≤
     exp (((n:ℝ)+ i+ r+ 1)* loss)* A.qA v.hom (L.d ^ r • x)
 bound {n:ℕ} {x:A} (hx:x∈ A.W n)
     {M:ℝ} (hM:0≤ M) (hj : ∀ i,v.abv (A.zB c (n+1) x i)≤ M) :
   A.qA v.hom x≤ exp (((n:ℝ)+ 1)* loss)* M
 zjD {n:ℕ} {x:A} (hx:x∈ A.W n)
     {z:Option zb} (hz : ∀ w∈ z,L.d.eval w= 0)
     {e:ℕ+} (he:A.zs (.id _) z e) {j:ℤ}
     (hj : ∀ p:A.Branch (.id _) z e,zc (p.val x) j)
     (p:A.Branch (.id _) z e) :
   v.abv ((p.val x).coeff j)≤ exp (((n:ℝ)+ 1)* loss)* A.qA v.hom x
namespace jr
variable {A:Cover L} {c:zb} {v:Emb zb} {loss:ℝ}
variable (h:A.jr c v loss) {n:ℕ} {x:A}
include h
lemma zbP (hx:x∈ A.W n) (p:A.Fiber (.id _) c) (i:ℕ) :
   v.abv (coeff i (A.taylor p.val x)) ≤
     exp (((n:ℝ)+ i+ 1)* loss)* A.qA v.hom x:=by
 simpa using h.zqm (r:=0) (x:=x) (n:=n) (by simpa) p i
lemma zEA (hx:x∈ A.W n) (m:ℕ) (i) :
   v.abv (A.zB c m x i)≤ exp (((n:ℝ)+ m)* loss)* A.qA v.hom x:=by
 refine (h.zbP hx i.1 i.2.val).trans (mul_le_mul_of_nonneg_right
   (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ h.nonneg)) (zfo ..))
 exact_mod_cast (show n+ i.2.val+ 1≤ n+ m by omega)
lemma extend (hx:x∈ A.W n) {M:ℝ} (hM:0≤ M)
   (hj : ∀ i,v.abv (A.zB c (n+1) x i)≤ M)
   (m:ℕ) (i) :
   v.abv (A.zB c m x i)≤ exp ((2* (n:ℝ)+ m+ 1)* loss)* M:=by
 rw [show _ * loss= ((n:ℝ)+ m)* loss+ ((n:ℝ)+ 1)* loss by ring,
   exp_add,mul_assoc]
 exact (h.zEA hx m i).trans (mul_le_mul_of_nonneg_left (h.bound hx hM hj) (exp_nonneg _))
lemma leading (hx:x∈ A.W n) {M:ℝ} (hM:0≤ M)
   (hm : ∀ i,v.abv (A.zB c (n+1) x i)≤ M)
   {z:Option zb} (hz : ∀ w∈ z,L.d.eval w= 0)
   {e:ℕ+} (he:A.zs (.id _) z e) {j:ℤ}
   (hj : ∀ p:A.Branch (.id _) z e,zc (p.val x) j)
   (p:A.Branch (.id _) z e) :
   v.abv ((p.val x).coeff j)≤ exp ((2* (n:ℝ)+ 2)* loss)* M:=by
 rw [show _ * loss= ((n:ℝ)+ 1)* loss+ ((n:ℝ)+ 1)* loss by ring,
   exp_add,mul_assoc]
 exact (h.zjD hx hz he hj p).trans
   (mul_le_mul_of_nonneg_left (h.bound hx hM hm) (exp_nonneg _))
end jr
class qP:Prop where
 family (L:Line zb) (Z:Finset zb) :
   ∃ C:ℝ,1≤ C∧ ∀ g:ℕ,∃ loss:Emb zb→ ℝ,
     Emb.zT loss (C* log (g+ 2)) ∧
     (∀ v,v.base= none→ loss v≤ C) ∧
     ∀ c∈ Z,L.d.eval c≠ 0 → ∀ {A:Cover L},A.jw g →
       ∀ v,A.jr c v (loss v)
lemma qP.bound [qP] (L:Line zb) (c:zb)
   (hc:L.d.eval c≠ 0) :
   ∃ C:ℝ,1≤ C∧ ∀ g:ℕ,∃ loss:Emb zb→ ℝ,
     Emb.zT loss (C* log (g+ 2)) ∧
     (∀ v,v.base= none→ loss v≤ C) ∧
     ∀ {A:Cover L},A.jw g → ∀ v,A.jr c v (loss v):=by
 obtain ⟨C,hC,h⟩:=qP.family L {c}
 refine ⟨C,hC,fun g => ?_⟩
 obtain ⟨l,b,a,e⟩:=h g
 exact ⟨l,b,a,e c (by simp) hc⟩
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace qa
open Cover
section
variable {k:Type} [Field k] [CharZero k] {L:Line k} (A:Cover L)
lemma zcW:qE A:=by
 refine ⟨A.frame,fun i => (A.frame.zgM i).trans (Nat.le_succ _),fun i => ?_⟩
 simpa [D] using A.frame.zny i
namespace zbm
scoped instance:qv A:=by
 obtain ⟨F,hw,hd⟩:=zcW A
 exact ⟨F,hw,fun i => by simpa only [Algebra.smul_def] using hd i⟩
end zbm
end
namespace zbm
open LaurentSeries Arith Arith.Gauge
variable {L:Line zb} {A:Cover L} {c:zb}
def threshold (L:Line zb) (e:ℕ+):Option zb→ ℤ
 | none => -(pred L:ℤ)* e
 | some z => Polynomial.rootMultiplicity z L.d* (e:ℤ)
variable {z:Option zb} {e:ℕ+} {j:ℤ}
lemma zAy (x:A.W (D L)) (p:A.Branch (.id _) z e) :
   zc (p.val (zbZ A x)) (threshold L e z):=by
 rw [zbZ,zyp]
 cases z with
 | none =>
   apply p.zcn
   refine A.zY (show (L.d.natDegree:ℤ)+ D L≤ pred L by unfold pred;omega)
     (qs (A.zcj fun _ => le_rfl) x.property)
 | some z =>
   rw [map_mul,ju,IsScalarTower.algebraMap_apply (Polynomial zb) L.R A,
     p.algebraMap_apply]
   simpa [threshold,Line.zaZ] using
     (jm (L.subst (.id _) (some z) e (algebraMap _ L.R L.d))).mul
       (p.zaz x.property.1)
lemma zEX {x:A.W (B L)}
   (h : ∀ z:Option zb,(∀ w∈ z,L.d.eval w= 0) →
     ∀ e,A.zs (.id _) z e → ∀ p:A.Branch (.id _) z e,
       zc (p.val x) (threshold L e z)) :
   toH A x= 0:=by
 obtain ⟨e,he⟩:=A.jl (.id _) none
 obtain ⟨y,hy,hx⟩:=zDC (n:=pred L) (a:=x.val) (IsAlgClosed.splits _)
   (fun z hz => by
     obtain ⟨e,he⟩:=A.jl (.id _) (some z)
     exact ⟨e,he,by simpa [threshold] using h (some z) (by simpa using hz) e he⟩)
   he (h none (by simp) e he)
 rw [toH,← LinearMap.mem_ker,Submodule.ker_mkQ]
 exact ⟨⟨y,by simpa [pred] using hy⟩,Subtype.ext ((Algebra.smul_def ..).symm.trans hx)⟩
def zFf (hj:j < threshold L e z) (p:A.Branch (.id _) z e) :
   H A →ₗ[zb] zb :=
 Submodule.liftQ _
   { toFun:=fun x => (p.val x).coeff j
     map_add':=by intro x y;rw [Submodule.coe_add,map_add,HahnSeries.coeff_add]
     map_smul':=by
       intro r x
       rw [Submodule.coe_smul_of_tower,Algebra.smul_def,map_mul,p.val.commutes]
       change (algebraMap _ _ r* p.val x).coeff j= _
       rw [← Algebra.smul_def,HahnSeries.coeff_smul,RingHom.id_apply]}
   (by
     rintro _ ⟨x,rfl⟩
     exact LinearMap.mem_ker.mpr (qu.mp (zAy x p) j hj))
abbrev zd:=Emb zb
open Real
lemma zcV {loss E:zd→ ℝ} (h : ∀ v,A.jr c v (loss v))
   (hl : ∀ v,(2* B L+ 2:ℝ)* loss v≤ E v) :
   qC (gh A c) E:=by
 intro S hS
 obtain ⟨x0,hx0,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hS
 obtain ⟨x,rfl⟩:=toH_surjective A x0
 have:=mt (zEX (x:=x)) hne
 simp only [qu] at this
 push Not at this
 obtain ⟨z,hz,e,he,p0,j0,hj0,hc⟩:=this
 let P (j:ℤ) := ∃ p:A.Branch (.id _) z e,
   ∃ x,toH A x∈ S∧ (p.val x).coeff j≠ 0
 have hb : ∃ b,∀ j,P j→ b≤ j:=by
   cases z with
   | none =>
     exact ⟨- (B L:ℤ)* e,fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
       hy (qu.mp (p.zcn y.property) j hj)⟩
   | some z =>
     exact ⟨0,fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
       hy (qu.mp (p.zaz y.property.1) j hj)⟩
 have hp0:P j0:=⟨p0,x,hx0,hc⟩
 obtain ⟨j,⟨p,y,hy,hc'⟩,min⟩:=Int.exists_least_of_bdd hb ⟨j0,hp0⟩
 refine ⟨zFf ((min j0 hp0).trans_lt hj0) p,⟨_,hy,hc'⟩,fun v a ha => ?_⟩
 apply zba (toH_surjective A) (exp_nonneg _)
 rintro b rfl
 have hm:=(qe (c:=c) (v:=v)).nonneg b
 refine ((h v).leading (j:=j) b.property hm (zeh c v b).zB hz he ?_ p).trans
   (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl v)) hm)
 exact fun q => qu.mpr fun i hi => by
   by_contra hn
   exact hi.not_ge (min i ⟨q,b,ha,hn⟩)
abbrev wide (A:Cover L):=zO L* (A.deg+1)
lemma zfL (A:Cover L):cap A < wide A:=by
 exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by unfold zO D;omega)
structure jX (E:zd→ ℝ) (n:ℕ):Prop where
 zg:Light E
 zgw (v):arch v (log (n+1))≤ E v
variable {E:zd→ ℝ} {n:ℕ}
namespace jX
variable (h:jX E n)
include h
lemma nonneg (v):0≤ E v :=
 (zaE v (log_nonneg (show 1≤ (n:ℝ)+1 by simp))).trans (h.zgw v)
lemma mono {m:ℕ} (hm:m≤ n):jX E m :=
 ⟨h.zg,fun v => le_trans (zgc _ (log_le_log (by positivity) (by gcongr))) (h.zgw v)⟩
lemma zqE (v) {m:ℕ} (hm:m≤ n+1):arch v (log m)≤ E v:=by
 rcases m.eq_zero_or_pos with rfl|hp
 · simpa using h.nonneg v
 exact le_trans (zgc _ (log_le_log (by positivity) (by exact_mod_cast hm))) (h.zgw v)
lemma qZ:0≤ mean E:=Gauge.qZ h.zg h.nonneg
end jX
structure zaV (A:Cover L) (c:zb) (E:zd→ ℝ):Prop
   extends jX E (cap A) where
 ord:Ordinary A c
 jf (v):zao v A c (exp (E v))
 zcV:qC (gh A c) E
lemma fixed (hc:L.d.eval c≠ 0) :
   ∃ F:zd→ ℝ,Light F∧ (∀ v,0≤ F v) ∧
     ∀ v,Boundary (Gauge.abv v) L c 1 (len L) (exp (F v)):=by
 let d:=boundary L c 1
 let x (i:Bool × Fin (len L)):=PowerSeries.coeff i.2.val (if i.1 then d else d⁻¹)
 have hx:=Emb.zbc (Set.finite_range x)
 refine ⟨_,hx.zg,hx.nonneg,fun v => ⟨?_,fun i hi => ?_,fun i hi => ?_⟩⟩
 · simpa [boundary,PowerSeries.isUnit_iff_constantCoeff,Polynomial.taylor_coeff_zero] using hc
 · exact v.jL (Set.finite_range x) (true,⟨i,hi⟩)
 · exact v.jL (Set.finite_range x) (false,⟨i,hi⟩)
lemma zDT (hc:L.d.eval c≠ 0) (b:jX E (wide A))
   (hf : ∀ v,Boundary (Gauge.abv v) L c 1 (len L) (exp (E v)))
   {loss:zd→ ℝ} (h : ∀ v,A.jr c v (loss v))
   (hl : ∀ v,(3* len L)* loss v≤ E v) :
   zaV A c E:=by
 have ord:=A.qz (τ := .id _) hc
 refine ⟨b.mono (zfL A).le,ord,fun v => {
   ord
   frame:=zcW A
   carry := ?_
   boundary:=⟨_,hf v⟩
   zgR := ?_
   zjY:=hf v
   size:=fun m hm => exp_le_exp.mpr (b.zqE v (Nat.le_succ_of_le hm))
 },zcV h ?_⟩
 · refine ⟨one_le_exp (b.nonneg v),?_⟩
   by_cases hv:jI v
   · right
     have hv':=b.zgw v
     rw [zqD hv] at hv'
     refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp hv')
     norm_cast
     apply Nat.le_succ_of_le
     exact Nat.mul_le_mul_right _ (by unfold len top B zO D;omega)
   · exact Or.inl (System.jq v hv)
 · intro n hn x hx M hm hs
   refine zx.zjJ (fun i => ((h v).extend hx hm hs.zB _ i).trans
     (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_trans
       (mul_le_mul_of_nonneg_right ?_ (h v).nonneg) (hl v))) hm))
   exact_mod_cast show 2*n+len L+1≤ 3*len L by omega
 · exact fun v => le_trans (mul_le_mul_of_nonneg_right (by unfold len top;push_cast;linarith)
     (h v).nonneg) (hl v)
structure zey (A T:Cover L) (c:zb) (E:zd→ ℝ):Prop
   extends jX E (cap A* cap T) where
 lhs:zaV A c E
 rhs:zaV T c E
lemma zDS (A T:Cover L) :
   log (↑(wide A* wide T)+ 1) ≤
     2* log (zO L+ 1)+ 2* log (A.deg+ T.deg+ 2):=by
 let s:=(zO L:ℝ)+ 1
 let r:=(A.deg:ℝ)+ T.deg+ 2
 have ha:(wide A:ℝ)+ 1≤ s*r:=by
   unfold wide s r;push_cast
   rw [← sub_nonneg]
   ring_nf
   positivity
 have ht:(wide T:ℝ)+ 1≤ s*r:=by
   unfold wide s r;push_cast
   rw [← sub_nonneg]
   ring_nf
   positivity
 have hs:0 < s:=by unfold s;positivity
 have hr:0 < r:=by unfold r;positivity
 rw [← mul_add,← log_mul hs.ne' hr.ne',two_mul,← log_mul (by positivity) (by positivity)]
 refine log_le_log (by positivity) (le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity)))
 push_cast;nlinarith
lemma zAc [qP] (hc:L.d.eval c≠ 0) :
   ∃ C:ℝ,1≤ C∧ ∀ A T:Cover L,A.SplitBy T→ T.Regular →
     ∃ E,zey A T c E∧ mean E≤ C* log (A.deg+ T.deg+ 2):=by
 obtain ⟨F,hF,hF0,hFv⟩:=fixed hc
 obtain ⟨C,hC,win⟩:=qP.bound L c hc
 let K:=(3:ℝ)* len L
 have hK:0≤ K:=by unfold K;positivity
 let a:=mean F+ 2* log (zO L+ 1)
 have ha:0≤ a:=add_nonneg (qZ hF hF0)
   (mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_left (by positivity))))
 have h2:0 < log 2:=log_pos (by norm_num)
 refine ⟨2+ a / log 2+ K*C,by
   have:=div_nonneg ha h2.le
   have:=mul_nonneg hK (zero_le_one.trans hC)
   linarith,fun A T hA hT => ?_⟩
 obtain ⟨loss,b,_,hw⟩:=win T.deg
 let W:=wide A* wide T
 let s:=log (W+1)
 have hs (v:zd):0≤ arch v s:=zaE v (log_nonneg (by simp))
 let E (v:zd):=F v+ K* loss v+ arch v s
 have hkl:=Light.const_mul K (show Light loss from b.zg)
 have boo:jX E W :=
   ⟨(hF.add hkl).add (qN s),fun v => le_add_of_nonneg_left
     (add_nonneg (hF0 v) (mul_nonneg hK (b.nonneg v)))⟩
 have zrr (S:Cover L) (hS:S.SplitBy T) (hle:wide S≤ W) :
     zaV S c E:=by
   refine zDT hc (boo.mono hle) (fun v => (hFv v).mono le_rfl
     (exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hK (b.nonneg v))).trans
       (le_add_of_nonneg_right (hs v))))) (hw (hS.zcU hT))
     (fun v => (le_add_of_nonneg_left (hF0 v)).trans (le_add_of_nonneg_right (hs v)))
 have pos (S:Cover L):1≤ wide S:=(zfL S).trans_le' (Nat.zero_le _)
 refine ⟨E,⟨boo.mono (Nat.mul_le_mul (zfL A).le (zfL T).le),
   zrr A hA (Nat.le_mul_of_pos_right _ (pos T)),
   zrr T hT.left (Nat.le_mul_of_pos_left _ (pos A))⟩,?_⟩
 let z:=log (A.deg+ T.deg+ 2)
 have hz:a≤ a / log 2* z:=by
   rw [div_mul_eq_mul_div,le_div_iff₀ h2]
   exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))) ha
 have hl:mean loss≤ C*z :=
   b.zh.trans (mul_le_mul_of_nonneg_left
     (log_le_log (by positivity) (by simp)) (zero_le_one.trans hC))
 unfold E
 rw [jS (hF.add hkl) (qN s),zag,jS hF hkl,zcN _ (show Light loss from b.zg)]
 unfold s W
 unfold a z at *
 linear_combination hz+ K* hl+ zDS A T
open Module Function
open scoped TensorProduct
abbrev zcZ (V:Type) [AddCommGroup V] [Module zb V]:=finrank zb V
def err (E:zd→ ℝ) (n:ℕ):=n* mean E
abbrev zaO {V:Type} [AddCommGroup V] [Module zb V]
   (v:zd→ V→ ℝ):=zh v
namespace jX
variable (b:jX E n)
include b
lemma zca {m:ℕ} (hm:m≤ n) {p x:ℝ} (hp:0≤ p) (hx:x≤ p* mean E) :
   m* x≤ p* err E n:=by
 unfold err
 rw [mul_left_comm]
 exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans
   (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hp b.qZ))
lemma zgp {m:ℕ} (hm:m≤ n) (p:ℕ) :
   m* mean (fun v => (p:ℝ)*E v)≤ p* err E n:=by
 rw [zcN _ b.zg]
 exact b.zca hm (by positivity) le_rfl
lemma zdZ {m:ℕ} (hm:m≤ n):log m≤ mean E :=
 (zag _).symm.trans_le <| zah (qN _) b.zg
   (fun v => b.zqE v (Nat.le_succ_of_le hm))
lemma sized {m:ℕ} (hm:m≤ n) {x:ℝ} (hx:x≤ mean E) :
   m*x≤ err E n:=by simpa using b.zca hm zero_le_one (by simpa using hx)
variable {U V W:Type} [AddCommGroup U] [Module zb U]
 [AddCommGroup V] [Module zb V] [FiniteDimensional zb V]
 [AddCommGroup W] [Module zb W]
 {i:U →ₗ[zb] V} {j:V →ₗ[zb] W}
 {f:zd→ U→ ℝ} {g:zd→ V→ ℝ} {h:zd→ W→ ℝ}
section
variable (d:zcZ V≤ n) (hf:Good f) (hg:Good g) (hh:Good h)
 (hi:Function.Injective i) (hj:Surjective j) (he:LinearMap.ker j= LinearMap.range i)
 (p q:ℕ)
include d hf hg hh hi hj he
lemma zjn
   (hp : ∀ v x,g v (i x)≤ exp (E v)^p* f v x)
   (hq : ∀ v y,quotient (g v) j y≤ exp (E v)^q* h v y) :
   zh g≤ zh f+ zh h+ (p+q:ℝ)*err E n:=by
 refine (hg.zsI hf hh hi hj (LinearMap.exact_iff.mpr he)
   (b.zg.const_mul (p:ℝ)) (b.zg.const_mul (q:ℝ))
   (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
 linear_combination
   b.zgp ((LinearMap.finrank_le_finrank_of_injective hi).trans d) p +
   b.zgp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
omit he in
lemma exactBound (heq:Function.Exact i j) (p q:ℕ)
   (hp : ∀ v x,g v (i x)≤ exp (E v)^p* f v x)
   (hq : ∀ v y,quotient (g v) j y≤ exp (E v)^q* h v y) :
   zh g≤ zh f+ zh h+ (p+q:ℝ)*err E n:=
 b.zjn d hf hg hh hi hj (LinearMap.exact_iff.mp heq) p q hp hq
lemma zjl
   (hp : ∀ v x,f v x≤ exp (E v)^p* g v (i x))
   (hq : ∀ v y,h v (j y)≤ exp (E v)^q* g v y) :
   zh f+ zh h≤ zh g+ (p+q+1:ℝ)*err E n:=by
 refine (hg.zsQ hf hh hi hj (LinearMap.exact_iff.mpr he)
   (b.zg.const_mul (p:ℝ)) (b.zg.const_mul (q:ℝ))
   (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
 have di:=(LinearMap.finrank_le_finrank_of_injective hi).trans d
 linear_combination
   b.zgp di p+ b.sized di (b.zdZ d) +
   b.zgp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
end
lemma zDA (d:zcZ V≤ n) (hg:Good g) (hh:Good h)
   (hj:Surjective j)
   (hq : ∀ v y,h v (j y)≤ exp (E v)^3* g v y)
   {D:zd→ ℝ} (det:qC g D) (bd:Light D) (hd:mean D≤ 3* mean E) :
   zh h≤ zh g+ 8* err E n:=by
 let S:=LinearMap.ker j
 have hs:=hg.submodule S
 have h1:=b.zjl d hs hg hh S.subtype_injective hj
   (Submodule.range_subtype _).symm 0 3 (by simp) hq
 have ds:=S.finrank_le.trans d
 push_cast at h1
 linear_combination h1+ (det.submodule S).zEB hs bd +
   b.zca ds (by norm_num) hd+ b.sized ds (b.zdZ ds)
end jX
lemma zej {d m n:ℕ} (hd:d≤ m) (h:0≤ mean E) {x p:ℝ}
   (hp:0≤ p) (hx:x≤ p* err E n) :
   d*x≤ p*err E (m*n):=by
 refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
 unfold err
 rw [Nat.cast_mul,mul_left_comm,← mul_assoc (d:ℝ)]
 gcongr
lemma zju {d m n:ℕ} (hd:d≤ n) (h:0≤ mean E) {x p:ℝ}
   (hp:0≤ p) (hx:x≤ p* err E m) :
   d*x≤ p*err E (m*n) :=
 Nat.mul_comm n m ▸ zej hd h hp hx
lemma zgg (L:Line zb):len L≤ zO L:=by
 unfold len top B zO D
 omega
abbrev wc (A:Cover L) (c:zb) (n:ℕ):=zaO (gw A c n)
abbrev base (A:Cover L) (c:zb):=wc A c (D L)
namespace zaV
variable (a:zaV A c E)
include a
lemma good (n):Good (P:=zd) (gw A c n):=zeo zd a.ord n
lemma zjV:Good (P:=zd) (gh A c):=zEv zd a.ord
lemma transport (hn:D L≤ n) (hl:n < len L) :
   wc A c n - base A c≤ 7* err E (cap A) ∧
   base A c - wc A c n≤ 2* err E (cap A):=by
 let j:=n - D L
 have e:j+ D L= n:=Nat.sub_add_cancel hn
 have ez:(j:ℤ)+ D L= n:=by omega
 have hi:=A.zlX c j ez.le
 have he:=A.frame.zpR a.ord ez
 have hj:Surjective (A.qJ n c j):=A.frame.zlW a.ord fun i => by
   have:=A.frame.zgM i
   unfold D at e;omega
 have dn:=jR A (hl.trans_le (zgg L))
 have dj:=(LinearMap.finrank_le_finrank_of_surjective hj).trans dn
 rw [finrank_fintype_fun_eq_card] at dj
 unfold base wc zaO
 constructor
 · have h:=a.zjn dn (a.good _) (a.good _) zcL hi hj he 0 7
     (fun v x => by rw [pow_zero,one_mul,zjy v e])
     (fun v y => by
       obtain ⟨x,rfl,hx⟩:=(a.jf v).zCX hl e.le y
       exact (qe.zaF _ _).trans hx)
   simp only [Nat.cast_zero,Nat.cast_ofNat] at h
   linear_combination h+ zwf (P:=zd) (ι:=J A c j)
 · have h:=a.zjl dn (a.good _) (a.good _) zcL hi hj he 0 0
     (fun v x => by rw [pow_zero,one_mul,zjy v e])
     (fun v x => by rw [pow_zero,one_mul];exact zEw v (by omega) x)
   simp only [Nat.cast_zero] at h
   linear_combination h+ zBn (P:=zd) (ι:=J A c j)+ a.sized dj (a.zdZ dj)
lemma zEP (hn:D L≤ n) (hl:n < len L) {l:ℕ}
   (hl₁:n < l) (hl₂:l≤ len L) :
   zcS A c n l≤ base A c+ 8* err E (cap A):=by
 refine ((znE zd a.ord hl₁).zdI (a.good _) a.zg
   (fun v => (a.jf v).zEx hl hl₂)).trans ?_
 linear_combination (a.transport hn hl).1 +
   a.sized (jR A (hl.trans_le (zgg L))) le_rfl
end zaV
lemma zda (L:Line zb):B L < len L:=by unfold len top;omega
lemma d_b (L:Line zb):D L≤ B L:=Nat.le_add_right ..
lemma zrh (L:Line zb):B L < zO L:=(zda L).trans_le (zgg L)
lemma zaV.znt (a:zaV A c E) :
   zaO (gh A c)≤ 11* err E (cap A):=by
 have h:=a.zjl (jR A (zrh L)) (a.good (D L)) (a.good _) a.zjV
   (zlB A le_rfl) (toH_surjective A) (Submodule.ker_mkQ _) 3 0
   (fun v => (a.jf v).zDR _ (zda L))
   (fun v x => by rw [pow_zero,one_mul];exact qe.zaF _ _)
 simp only [Nat.cast_ofNat,Nat.cast_zero] at h
 linear_combination h+ (a.transport (d_b L) (zda L)).1
namespace zey
variable {T:Cover L} {f:Fin A.deg→ A →ₐ[L.R] T}
variable (b:zey A T c E)
include b
lemma zrk (f:Fin A.deg→ A →ₐ[L.R] T):Good (P:=zd) (gi f c) :=
 zjI zd f b.rhs.ord
lemma zrj (hc:qQ f):Good (P:=zd) (hc.ge c) :=
 hc.zEu zd b.rhs.ord
lemma zCN (hc:qQ f) :
   zaO (hc.ge c)≤ 30* err E (cap A* cap T):=by
 obtain ⟨e,s,he⟩:=hc.zzW
 have ha:=b.lhs.zjV
 have ht:=b.rhs.zjV
 have d:=b.lhs.zcV.tensor b.rhs.zcV ha ht
 refine (b.zDA (zzT A T) (ha.tensor ht) (b.zrj hc) s
   (fun v => (b.lhs.jf v).zBU (b.rhs.jf v) hc e he)
   d ((b.zg.add b.zg).add (qN _)) ?_).trans ?_
 · rw [jS (b.zg.add b.zg) (qN _),jS b.zg b.zg,zag]
   linear_combination b.rhs.zdZ (zez T)
 · linear_combination (ha.zoH ht).1 +
     zju (zez T) b.qZ (by norm_num) b.lhs.znt +
     zej (zez A) b.qZ (by norm_num) b.rhs.znt
set_option maxHeartbeats 2000000 in
lemma zCh (hc:qQ f) :
   zaO (gi f c)≤ A.deg* base T c+ 40* err E (cap A* cap T):=by
 have gm:=b.rhs.good (mid L)
 have h:=b.exactBound (zCK f) gm.zR (b.zrk f) (b.zrj hc)
   hc.zxO hc.toEdge_surjective hc.exactEdge 3 0
   (fun v => zao.zEp (b.rhs.jf v) hc)
   (fun v z => by rw [pow_zero,one_mul])
 simp only [Nat.cast_ofNat,Nat.cast_zero] at h
 have hh:=(gm.zAT (κ:=Fin A.deg)).1
 rw [Fintype.card_fin] at hh
 have t:=(b.rhs.transport (n:=mid L) (Nat.le_add_left ..)
   (by unfold mid len top B;omega)).1
 have hd:A.deg≤ cap A:=Nat.le_mul_of_pos_left _ (by unfold zO D;omega)
 linear_combination h+ hh+ b.zCN hc+ zej hd b.qZ (by norm_num) t
lemma zjM (n:ℕ):Good (P:=zd) (gtw A T c n) :=
 zjx zd b.lhs.ord b.rhs.ord n
lemma zEY (hf:Splits f) :
   zaO (gtw A T c (B L)) ≤
     zaO (gtw A T c (pred L))+ A.deg* base T c+ 54* err E (cap A* cap T):=by
 let u:=Classical.ofNonempty (α:=zd)
 have h:=b.zjn (zjO A T (zrh L)) (b.zjM (pred L)) (b.zjM (B L)) (b.zrk f)
   ((b.lhs.jf u).zxU (b.rhs.jf u))
   (show Surjective (qU f) from LinearMap.surjective_rangeRestrict _)
   ((b.lhs.jf u).zDQ (b.rhs.jf u) hf) 2 12
   (fun v => (b.lhs.jf v).zEr (b.rhs.jf v) (zda L))
   (fun v y => by
     obtain ⟨x,rfl,hx⟩:=(b.lhs.jf v).zDh (b.rhs.jf v) hf y
     exact (((b.zjM (B L)).seminorm v).zaF _ _).trans hx)
 simp only [Nat.cast_ofNat] at h
 linear_combination h+ b.zCh (contains f hf)
def term (A T:Cover L) (c:zb) (n:ℕ) :=
 zcZ (T.W n)* base A c+ zcZ (A.W n)* base T c
lemma zoC (hn:D L≤ n) (hl:n < len L) :
   zaO (gtw A T c n) - term A T c n≤ 14* err E (cap A* cap T) ∧
   term A T c n - zaO (gtw A T c n)≤ 5* err E (cap A* cap T):=by
 have a:=b.lhs.transport hn hl
 have t:=b.rhs.transport hn hl
 have l:=hl.trans_le (zgg L)
 have d:=zjO A T l
 have h:=(b.lhs.good n).zoH (b.rhs.good n)
 unfold term
 constructor
 · linear_combination h.1 +
     zju (jR T l) b.qZ (by norm_num) a.1 +
     zej (jR A l) b.qZ (by norm_num) t.1
 · linear_combination h.2+ b.sized d (b.zdZ d) +
     zju (jR T l) b.qZ (by norm_num) a.2 +
     zej (jR A l) b.qZ (by norm_num) t.2
lemma diagonal (hf:Splits f) :
   T.deg* base A c≤ 73* err E (cap A* cap T):=by
 have hp:D L≤ pred L:=Nat.le_add_right ..
 have zrs (A:Cover L):zcZ (A.W (B L))= zcZ (A.W (pred L))+ A.deg:=by
   have:=zDB A (pred L) 1 hp
   rw [one_mul] at this
   exact this
 have e:term A T c (B L) - term A T c (pred L) =
     T.deg* base A c+ A.deg* base T c:=by
   rw [term,term,zrs,zrs]
   simp only [Nat.cast_add]
   ring
 linear_combination b.zEY hf+ (b.zoC (d_b L) (zda L)).2 +
   (b.zoC hp ((Nat.lt_succ_self _).trans (zda L))).1 - e
end zey
lemma zBm {T:Cover L} (b:zey A T c E) (hf:A.SplitBy T) (hT:T.Regular)
   (hn:D L≤ n) (hl:n < len L) {l:ℕ} (hl₁:n < l) (hl₂:l≤ len L) :
   zcS A c n l≤ ((73* zO L+ 8)* zO L)* A.deg* mean E:=by
 obtain ⟨f,hf⟩:=hf
 have d:=b.diagonal hf
 have t:=b.lhs.zEP hn hl hl₁ hl₂
 have ht:0 < (T.deg:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hT.right
 unfold err cap at d t
 simp only [Nat.cast_mul] at d t ⊢
 apply le_of_mul_le_mul_left _ ht
 linear_combination d+ (T.deg:ℝ)* t
lemma zuB [qP]:zbT where
 spec L c hc:=by
   obtain ⟨C,hC,h⟩:=zAc hc
   let K:=((73:ℝ)* zO L+ 8)* zO L
   have ht:1≤ (zO L:ℝ):=by
     exact_mod_cast show 1≤ zO L by unfold zO D;omega
   have hk:1≤ K:=one_le_mul_of_one_le_of_one_le (by linarith) ht
   refine ⟨K*C,one_le_mul_of_one_le_of_one_le hk hC,?_⟩
   intro A T hf hT n hn hn' l hl hl'
   obtain ⟨E,b,hE⟩:=h A T hf hT
   have e:len L= 4* (L.d.natDegree+ 1)+ 2:=by unfold len top B D;omega
   refine (zBm b hf hT hn (by omega) hl (by omega)).trans ?_
   have hk':0≤ K:=zero_le_one.trans hk
   change K* _ * _≤ _
   linear_combination (K* A.deg)* hE
end zbm
end qa
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace Cover
open Function
variable {k:Type} [Field k] {L:Line k} {A T:Cover L}
variable {K:Type} [Field K] {M:Line K} {B S:Cover M}
variable {I:Type*} {f:I→ A →ₐ[L.R] T} {σ:k →+* K}
lemma Splits.change (h:Splits f) (e:Change σ A B) (d:Change σ T S) :
   Splits (fun i => e.hom d (f i)):=by
 intro E _ _ ι x p
 apply (Bijective.of_comp_iff' (e.fiber ι x).bijective _).mp
 convert h (d.fiber ι x p) using 1
 funext i
 exact Subtype.ext (e.zEF d (f i) ι p.val)
lemma SplitBy.change (h:A.SplitBy T) (e:Change σ A B) (d:Change σ T S) :
   B.SplitBy S:=by
 obtain ⟨_,hf⟩:=h
 exact Splits.splitBy (hf.change e d) (finCongr e.deg.symm)
lemma Regular.change (h:A.Regular) (e:Change σ A B):B.Regular :=
 ⟨h.1.change e e,e.deg.trans_ne h.2⟩
lemma SplitBy.map (h:A.SplitBy T) (σ:k →+* K) :
   (A.map σ).SplitBy (T.map σ):=h.change (A.change σ) (T.change σ)
lemma Regular.map (h:A.Regular) (σ:k →+* K) :
   (A.map σ).Regular:=h.change (A.change σ)
end Cover
end Ztv.ze
end
end
end
section
section
noncomputable section
namespace Ztv
open Filter PowerSeries Metric
open scoped Topology
def zr (x:ℂ) (f:ℂ→ ℂ):PowerSeries ℂ :=
 PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial
variable {x:ℂ} {f g:ℂ→ ℂ} {ι:Type*}
lemma jk (x f) (n:ℕ) :
   coeff n (zr x f)= iteratedDeriv n f x / n.factorial :=
 coeff_mk ..
@[simp] lemma zrR (x f) :
   constantCoeff (zr x f)= f x:=by
 rw [← coeff_zero_eq_constantCoeff,jk]
 simp
@[simp] lemma zFy (x f) :
   coeff 1 (zr x f)= deriv f x:=by
 simp [jk]
lemma zvf (h:f =ᶠ[𝓝 x] g):zr x f= zr x g:=by
 ext
 rw [jk,jk,h.iteratedDeriv_eq]
@[simp] lemma zeT (x c) :
   zr x (fun _ => c)= C c:=by
 ext n
 cases n <;> simp [jk,coeff_C,iteratedDeriv_const]
@[simp] lemma zGm (x):zr x 0= 0 :=
 (zeT x 0).trans (map_zero _)
@[simp] lemma zGw (x):zr x 1= 1 :=
 (zeT x 1).trans (map_one _)
@[simp] lemma zid (x) :
   zr x id= X+ C x:=by
 ext n
 rw [jk,iteratedDeriv_id,map_add,coeff_X,coeff_C]
 match n with
 | 0 | 1 | _ + 2 => simp
@[simp] lemma zFS (x) :
   zr x (fun z => z)= X+ C x:=zid x
lemma zvT (x) (c:ℂ) (f) :
   zr x (c • f)= c • zr x f:=by
 ext
 simp [jk,iteratedDeriv_const_smul_field,mul_div_assoc]
lemma zwT (x f) :
   zr x (-f) = -zr x f:=by simpa using zvT x (-1) f
lemma zhP (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
   zr x (f+ g)= zr x f+ zr x g:=by
 ext
 simp only [jk,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,map_add,add_div]
lemma zmo (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
   zr x (f - g)= zr x f - zr x g:=by
 rw [sub_eq_add_neg,sub_eq_add_neg,zhP hf hg.neg,zwT]
@[simp] lemma zFo (x) :
   zr x (fun z => z - x)= X:=by
 change zr x (id - fun _ => x)= X
 rw [zmo analyticAt_id analyticAt_const,zid,
   zeT,add_sub_cancel_right]
lemma zwS (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
   zr x (f* g)= zr x f* zr x g:=by
 ext n
 rw [jk,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
   Finset.sum_div,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 refine Finset.sum_congr rfl fun i hi => ?_
 rw [jk,jk,Nat.cast_choose _
   (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
 field_simp [Nat.factorial_ne_zero]
lemma zwU {s:Finset ι} {f:ι→ ℂ→ ℂ} (h : ∀ i∈ s,AnalyticAt ℂ (f i) x) :
   zr x (∑ i∈ s,f i) = ∑ i∈ s,zr x (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.forall_mem_insert] at h
   rw [Finset.sum_insert hi,Finset.sum_insert hi,
     zhP h.1 (s.analyticAt_sum h.2),ih h.2]
lemma ztN (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
   zr x (fun z => f z+ g z)= zr x f+ zr x g:=zhP hf hg
lemma zkW (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
   zr x (fun z => f z* g z)= zr x f* zr x g:=zwS hf hg
lemma zFJ (hf:AnalyticAt ℂ f x) (hg:AnalyticAt ℂ g x) :
   zr x (fun z => f z - g z)= zr x f - zr x g:=zmo hf hg
lemma ztO {s:Finset ι} {f:ι→ ℂ→ ℂ} (h : ∀ i∈ s,AnalyticAt ℂ (f i) x) :
   zr x (fun z => ∑ i∈ s,f i z) = ∑ i∈ s,zr x (f i):=by
 rw [← zwU h];congr 1;funext z;rw [Finset.sum_apply]
def ztr (x:ℂ):Subalgebra ℂ (ℂ→ ℂ) where
 carrier:={f | AnalyticAt ℂ f x}
 add_mem':=AnalyticAt.add
 mul_mem':=AnalyticAt.mul
 algebraMap_mem' _:=analyticAt_const
@[simp] lemma zFt:f∈ ztr x↔ AnalyticAt ℂ f x := .rfl
variable {r C₀:ℝ}
lemma zsa (hr:0 < r) (hf:DiffContOnCl ℂ f (ball x r))
   (hC : ∀ z∈ sphere x r,‖f z‖≤ C₀) (n:ℕ) :
   ‖coeff n (zr x f)‖≤ C₀ / r ^ n:=by
 rw [jk,norm_div,Complex.norm_natCast,div_le_iff₀' (by positivity),
   ← mul_div_assoc]
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC
lemma zuk (hf:DifferentiableOn ℂ f (ball x r)) {z:ℂ} (hz:z∈ ball x r) :
   HasSum (fun n => coeff n (zr x f)* (z - x) ^ n) (f z):=by
 simpa [jk,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
   using Complex.hasSum_taylorSeries_on_ball hf hz
open scoped NNReal ENNReal
variable {a:ℕ→ ℂ}
variable {R:Type*} [CommSemiring R] [Algebra R ℂ]
end Ztv
end
end
end
section
section
namespace Ztv.ze.Cover
open Filter PowerSeries
open scoped Topology
variable {k:Type} [Field k] {L:Line k} (A:Cover L) {ι:k →+* ℂ}
variable {z₀:ℂ} {p:ℂ→ A.Pt ι}
   (hz : ∀ᶠ z in 𝓝 z₀,A.z (p z)= z)
   (h : ∀ a,AnalyticAt ℂ (fun z => p z a) z₀)
include hz h
lemma zkC (a:A) :
   zr z₀ (fun z => p z a)= A.taylor (p z₀) a:=by
 let T:A →+* PowerSeries ℂ:={
   toFun a:=zr z₀ fun z => p z a
   map_zero':=by simp
   map_one':=by simp
   map_add':=by
     intro a b
     simp only [map_add]
     exact ztN (h a) (h b)
   map_mul':=by
     intro a b
     simp only [map_mul]
     exact zkW (h a) (h b)}
 refine (A.zed (p z₀) T ?_ ?_ ?_ a).symm
 · simp [T]
 · rw [hz.self_of_nhds,add_comm,← zid]
   exact zvf hz
 · exact fun _ => zrR ..
end Ztv.ze.Cover
end
end
section
section
namespace Ztv.ze.Cover.Change
variable {k k':Type} [Field k] [Field k'] {L:Line k} {L':Line k'}
 {A:Cover L} {B:Cover L'} {σ:k →+* k'} (e:Change σ A B)
@[simp] lemma zjk (i:ℕ) (a:A) :
   B.hasse i (e a)= e (A.hasse i a) :=
 A.zwu B σ e.toRingHom e.map_base e.map_t i a
@[simp] lemma δ_map (a:A) :
   B.δ (e a)= e (A.δ a):=by
 simpa only [zpO] using e.zjk 1 a
section
variable {R:Type*} [CommRing R] {ι:k →+* R} {ι':k' →+* R}
lemma zAI {q:B.Pt ι'} {p:A.Pt ι} (h : ∀ a,q (e a)= p a) (a:A) :
   B.taylor q (e a)= A.taylor p a:=by
 ext
 rw [zaA,zaA,zjk,h]
end
variable {R:Type} [CommRing R] {ι':k' →+* R}
@[simp] lemma zpz (q:B.Pt ι') (a:A) :
   B.taylor q (e a)= A.taylor (e.pt _ q) a :=
 e.zAI (fun _ => rfl) _
end Ztv.ze.Cover.Change
end
end
section
noncomputable section
namespace Ztv.Arith.Echelon
open Function Module Real
open scoped Classical
variable {K V J S T:Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]
section
variable (key:J→ S) (f:V →ₗ[K] J→ K)
def zN:Set J :=
 {j | ∃ x:V,f x j≠ 0∧ ∀ i,key i < key j→ f x i= 0}
def select:V →ₗ[K] zN key f→ K where
 toFun x j:=f x j
 map_add' _ _:=by ext;simp
 map_smul' _ _:=by ext;simp
variable {key f} [Fintype J]
lemma zqz {x:V} {Z:Set J}
   (h : ∀ j∈ Z,∀ i,key i < key j→ i∈ Z)
   (hp : ∀ j∈ zN key f,j∈ Z→ f x j= 0) :
   ∀ j∈ Z,f x j= 0:=by
 by_contra! hn
 let bad:=Finset.univ.filter fun j => j∈ Z∧ f x j≠ 0
 obtain ⟨j,hj,hmin⟩:=bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
 obtain ⟨_,hz,hne⟩:=Finset.mem_filter.mp hj
 refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
 exact of_not_not fun he => hi.not_ge
   (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))
lemma bijective (hk:Injective key) (hf:Injective f) :
   Bijective (select key f):=by
 constructor
 · rw [injective_iff_map_eq_zero]
   intro x hx
   apply hf
   rw [map_zero]
   exact funext fun j => zqz (key:=key) (Z:=Set.univ) (by simp)
     (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
 intro v
 suffices ∀ Z:Finset (zN key f),∃ x,∀ i∈ Z,f x i= v i by
   obtain ⟨x,hx⟩:=this Finset.univ
   exact ⟨x,funext fun i => hx i (Finset.mem_univ _)⟩
 intro Z
 induction Z using Finset.induction_on_max_value (fun (j:zN key f) => key j.val) with
 | empty => exact ⟨0,by simp⟩
 | insert j Z hj le ih =>
   obtain ⟨x,hx⟩:=ih
   obtain ⟨y,hy,hy'⟩:=j.property
   refine ⟨x+ ((v j - f x j) / f y j) • y,fun i hi => ?_⟩
   rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
   rcases Finset.mem_insert.mp hi with rfl | hi
   · rw [div_mul_cancel₀ _ hy,add_sub_cancel]
   · have ne:key i≠ key j:=fun he => hj (Subtype.ext (hk he) ▸ hi)
     rw [hy' i (lt_of_le_of_ne (le i hi) ne),mul_zero,add_zero,hx i hi]
variable (hk:Injective key) (hf:Injective f)
def eqv:V ≃ₗ[K] zN key f→ K :=
 LinearEquiv.ofBijective (select key f) (bijective hk hf)
def interpolate:(J→ K) →ₗ[K] V :=
 (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)
lemma zgf (w:J→ K) (i:zN key f) :
   f (interpolate hk hf w) i= w i :=
 congrFun ((eqv hk hf).apply_symm_apply (fun j => w j)) i
lemma zCV (x:V):interpolate hk hf (f x)= x :=
 (eqv hk hf).symm_apply_apply x
include hk hf in
lemma card:Fintype.card (zN key f)= finrank K V :=
 (finrank_eq_card_basis (Basis.ofEquivFun (eqv hk hf))).symm
lemma compatible {key':J→ S} (hk':Injective key')
   (e:Equiv.Perm J) (he : ∀ j,key' (e j)= key j)
   (σ:K →+* K) (hσ : ∀ x,∃ y,∀ j,σ (f x j)= f y (e j))
   (w:J→ K) (hw : ∀ j,σ (w j)= w (e j)) (j:J) :
   σ (f (interpolate hk hf w) j)= f (interpolate hk' hf w) (e j):=by
 have hm:Set.MapsTo e (zN key f) (zN key' f):=by
   rintro i ⟨x,ne,hx⟩
   obtain ⟨y,hy⟩:=hσ x
   refine ⟨y,by simpa [← hy],fun j hj => ?_⟩
   obtain ⟨j,rfl⟩:=e.surjective j
   rw [← hy,hx j (by simpa [he] using hj),map_zero]
 have hb:=(Fintype.bijective_iff_injective_and_card (Set.MapsTo.restrict _ _ _ hm)).mpr
   ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)),
     (card hk hf).trans (card hk' hf).symm⟩
 obtain ⟨y,hy⟩:=hσ (interpolate hk hf w)
 suffices y= interpolate hk' hf w from this ▸ hy j
 apply (eqv hk' hf).injective
 funext i
 change f y i= f _ i
 rw [zgf]
 obtain ⟨i,rfl⟩:=hb.2 i
 change f y (e i)= w (e i)
 rw [← hy,zgf,hw]
lemma zgE [CharZero K] [Algebra.IsAlgebraic ℚ K] {N:ℝ}
   (hc:Gauge.zh (fun v:Emb K => Gauge.test v f)≤ N)
   (hd:(finrank K V:ℝ)≤ N) :
   ∃ l,Emb.zT l (N+ (N+ N*N)) ∧
     ∀ (v:Emb K) (w:J→ K) (b:ℝ),
       (∀ j,v.abv (w j)≤ exp b) →
       ∀ j,v.abv (f (interpolate hk hf w) j)≤ exp (l v+ b):=by
 let a:=Basis.ofEquivFun (eqv hk hf)
 have hr (i) (x):a.repr x i= f x i:=Basis.ofEquivFun_repr_apply ..
 have p:Gauge.Pivot f a:=fun i => ⟨i,fun x => (hr i x).symm⟩
 obtain ⟨u,m,nn,hu⟩:=p.ztZ (P:=Emb K)
 have hn:=(Nat.cast_nonneg _).trans hd
 have bu:Emb.zT u (N+ N*N) :=
   ⟨m.1,nn,m.2.le.trans (add_le_add hc (mul_le_mul_of_nonneg
     hd ((log_le_self (by positivity)).trans hd) (by positivity) hn))⟩
 refine ⟨_,(Emb.zdG hn).add bu,fun v w b hw j => ?_⟩
 rw [← a.sum_repr (interpolate hk hf w),map_sum,Finset.sum_apply,add_assoc]
 refine v.zeP ?_ fun i _ => ?_
 · rw [Finset.card_univ,card hk hf];linarith [add_one_le_exp N]
 rw [map_smul,Pi.smul_apply,hr,zgf,smul_eq_mul,mul_comm]
 exact v.ziW (hu v i j) (hw i)
end
def zen (N:ℝ):=N+ (N+ N* (N+ (N+ N*N)))
lemma zvx [CharZero K] [Algebra.IsAlgebraic ℚ K]
   [Fintype J] [Fintype T] [Nonempty T]
   (key:T→ J→ S) (hk : ∀ t,Injective (key t))
   (f:V →ₗ[K] J→ K) (hf:Injective f) {N:ℝ}
   (hc:Gauge.zh (fun v:Emb K => Gauge.test v f)≤ N)
   (hd:(finrank K V:ℝ)≤ N)
   (ht:(Fintype.card T:ℝ)≤ N) :
   ∃ P:(J→ K) →ₗ[K] (J→ K),
     (∀ w,∃ x,f x= P w) ∧
     (∀ x,P (f x)= f x) ∧
     (∀ Z:Set J,(∀ t,∀ j∈ Z,∀ i,key t i < key t j→ i∈ Z) →
       ∀ w:J→ K,(∀ j∈ Z,w j= 0) → ∀ j∈ Z,P w j= 0) ∧
     (∀ (e:Equiv.Perm J) (s:Equiv.Perm T),(∀ t j,key (s t) (e j)= key t j) →
       ∀ σ:K →+* K,(∀ x,∃ y,∀ j,σ (f x j)= f y (e j)) →
         ∀ w:J→ K,(∀ j,σ (w j)= w (e j)) → ∀ j,σ (P w j)= P w (e j)) ∧
     ∃ l,Emb.zT l (zen N) ∧
       ∀ (v:Emb K) (w:J→ K) (b:ℝ),
         (∀ j,v.abv (w j)≤ exp b) → ∀ j,v.abv (P w j)≤ exp (l v+ b):=by
 let g:=(Fintype.card T:K)
 have hg:g≠ 0:=Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
 let F:=g⁻¹ • (∑ t,interpolate (hk t) hf)
 let P:=f ∘ₗ F
 have app (w j) :
     P w j= g⁻¹ * ∑ t,f (interpolate (hk t) hf w) j:=by
   simp [P,F,Finset.sum_apply]
 refine ⟨P,fun w => ⟨F w,rfl⟩,?_,?_,?_,?_⟩
 · intro x
   funext j
   simp_rw [app,zCV]
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   exact inv_mul_cancel_left₀ hg _
 · intro Z hz w hw j hj
   rw [app,Finset.sum_eq_zero,mul_zero]
   intro t _
   exact zqz (hz t) (fun i hi hi' =>
     (zgf _ _ w ⟨i,hi⟩).trans (hw i hi')) j hj
 · intro e s he σ hσ w hw j
   rw [app,app,map_mul,map_inv₀,map_sum,show σ g= g by simp [g]]
   congr 1
   exact Fintype.sum_equiv s _ _ fun t =>
     compatible (hk t) hf (hk (s t)) e (he t) σ hσ w hw j
 choose u bu hu using (fun t => zgE (hk t) hf hc hd)
 have hone:(1:ℝ)≤ Fintype.card T:=by exact_mod_cast Fintype.card_pos (α:=T)
 have hn:0≤ N:=zero_le_one.trans (hone.trans ht)
 let y (_:Unit):=g⁻¹
 have hy:zm y≤ N:=by
   change height _≤ _
   rw [zpp]
   have h:=zne K (Fintype.card T:ℤ)
   rw [Int.cast_natCast,Int.norm_natCast,max_eq_right hone] at h
   exact h.le.trans ((log_le_self (by positivity)).trans ht)
 have fin:=Set.finite_range y
 have bs:=Emb.zT.sum (s:=Finset.univ) (fun t _ => bu t)
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bs
 refine ⟨_,((Emb.zbc fin).mono hy).add ((Emb.zdG hn).add
   (bs.mono (mul_le_mul_of_nonneg_right ht (by positivity)))),fun v w b hw j => ?_⟩
 rw [app,add_assoc]
 refine v.ziW (v.jL fin ()) ?_
 rw [add_assoc]
 refine v.zeP (by rw [Finset.card_univ];linarith [add_one_le_exp N])
   fun t h => (hu t v w b hw j).trans ?_
 exact exp_le_exp.mpr (add_le_add_left
   (Finset.single_le_sum (f:=fun t => u t v) (fun a _ => (bu a).nonneg v) h) b)
end Ztv.Arith.Echelon
end
end
section
noncomputable section
namespace Ztv.ze.Cover.zqA
open Arith Real
variable {M:Line zb} {B:Cover M} {c:zb} {D:ℕ}
abbrev Slot (B:Cover M) (c:zb):=B.Fiber (.id zb) c
abbrev Vec (B:Cover M) (c:zb):=Slot B c→ zb
abbrev Idx (B:Cover M) (c:zb) (D:ℕ):=Slot B c × Fin (D+1)
abbrev Jet (B:Cover M) (c:zb) (D:ℕ):=Idx B c D→ zb
def val (c:zb):B →ₗ[zb] Vec B c where
 toFun x p:=p.val x
 map_add' _ _:=by ext;simp
 map_smul' _ _:=by ext;simp [Sol.map_smul]
abbrev j (c:zb) (D:ℕ):B →ₗ[zb] Jet B c D:=B.zB c (D+1)
def head:Jet B c D →ₗ[zb] Vec B c:=LinearMap.pi fun p => LinearMap.proj (p,0)
lemma zqZ (x:B):head (j c D x)= val c x:=by
 funext p
 change B.zB c _ x (p,0)= p.val x
 simp [zbH]
structure Symm (B:Cover M) (c:zb) where
 σ:zb →+* zb
 e:Equiv.Perm (Slot B c)
namespace Symm
variable (s:Symm B c)
def idx (D:ℕ):Equiv.Perm (Idx B c D):=s.e.prodCongr (Equiv.refl _)
def fixed (x:Vec B c) := ∀ p,s.σ (x p)= x (s.e p)
def zbM (x:Jet B c D) := ∀ i,s.σ (x i)= x (s.idx D i)
def preserves (P:Jet B c D →ₗ[zb] Jet B c D) :=
 ∀ w,s.zbM w→ s.zbM (P w)
end Symm
def qS (v:Emb zb) (b:ℝ) {I:Type} (x:I→ zb) :=
 ∀ i,v.abv (x i)≤ exp b
lemma qS.mono {v:Emb zb} {a b:ℝ} {I:Type} {x:I→ zb}
   (h:qS v a x) (hab:a≤ b):qS v b x :=
 fun i => (h i).trans (exp_le_exp.mpr hab)
section Combining
abbrev Proj (B:Cover M) (c:zb) (D:ℕ) :=
 Jet B c (2*D) →ₗ[zb] Jet B c (2*D)
structure Good (P:Proj B c D) (l:Emb zb→ ℝ):Prop where
 ok:M.d.eval c≠ 0
 nonneg : ∀ v,0≤ l v
 image w : ∃ x∈ B.W D,j c (2*D) x= P w
 id {x}:x∈ B.W D→ P (j c (2*D) x)= j c (2*D) x
 tri (k:ℕ) (u w:Jet B c (2*D)) :
   (∀ i:Idx B c (2*D),i.2.val < k→ u i= w i) →
   ∀ i:Idx B c (2*D),i.2.val < k→ P u i= P w i
 zh v b w:qS v b w→ qS v (l v+ b) (P w)
abbrev Lift (B:Cover M) (c:zb) (D:ℕ) :=
 Vec B c →ₗ[zb] Jet B c D
structure Partial (P:Proj B c D) (m:ℕ) (l:Emb zb→ ℝ)
   (H:Lift B c D):Prop where
 image w : ∃ x∈ B.W m,j c D x= H w
 zaX {x}:x∈ B.W m→ head (H (val c x))= val c x
 fixed (s:Symm B c):s.preserves P → ∀ w,s.fixed w→ s.zbM (H w)
 zh v b w:qS v b w→ qS v (l v+ b) (H w)
def zbk (k:ℕ):Vec B c →ₗ[zb] Jet B c D where
 toFun w i:=if i.2.val= k then w i.1 else 0
 map_add' _ _:=by funext i;by_cases h:i.2.val= k <;> simp [h]
 map_smul' _ _:=by ext;simp
variable {P:Proj B c D} {l:Emb zb→ ℝ} (h:Good P l)
include h
lemma zAz {m:ℕ} (hm:m≤ D) :
   ∃ H,Partial P m l H:=by
 let k:=D-m
 let e (i:Idx B c D):Idx B c (2*D):=(i.1,⟨k+i.2,by omega⟩)
 refine ⟨LinearMap.pi (fun i => (LinearMap.proj (e i)).comp (P.comp (zbk k))),
   ?_,?_,?_,?_⟩
 · intro w
   obtain ⟨y,hy,eq⟩:=h.image (zbk k w)
   have hz:B.zB c k y= 0:=by
     funext i
     change j c (2*D) y (i.1,⟨i.2,by omega⟩)= 0
     rw [eq,h.tri k (zbk k w) 0 (fun u hu => if_neg hu.ne),map_zero]
     rfl
     exact i.2.2
   obtain ⟨x,hx,rfl⟩:=(B.frame.zdy (B.qz h.ok) hy).mp hz
   rw [show (D:ℤ)-k= m by omega] at hx
   refine ⟨x,hx,funext fun i => ?_⟩
   change _ = P (zbk k w) (e i)
   rw [← eq]
   dsimp only [j]
   rw [ziZ]
   simp [e,zbH]
 · intro x hx
   let y:=(B.t-algebraMap zb B c)^k* x
   have hy:y∈ B.W D :=
     B.zY (by omega:(k:ℤ)+m≤ D) (qs (B.zgq c k) hx)
   have hs : ∀ i:Idx B c (2*D),i.2.val < k+1 →
       zbk k (val c x) i= j c (2*D) y i:=by
     rintro ⟨p,n⟩ hn
     dsimp only [j,y]
     rw [ziZ]
     change (if n.val= k then p.val x else 0)= if k≤ n.val then _ else _
     change n.val < k+1 at hn
     rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | hi
     · rw [if_neg hl.ne,if_neg (not_le.mpr hl)]
     · rw [if_pos hi,if_pos hi.ge]
       simp [zbH,hi]
   funext p
   change P (zbk k (val c x)) (e (p,0))= _
   have hi:(e (p,0)).2.val < k+1:=by simp [e]
   rw [h.tri _ _ _ hs _ hi,h.id hy,← hs _ hi]
   exact if_pos (by simp [e])
 · intro s hp w hw i
   refine hp (zbk k w) ?_ (e i)
   intro u
   change s.σ (if u.2.val= k then w u.1 else 0) =
     if u.2.val= k then w (s.e u.1) else 0
   split
   · exact hw _
   · exact map_zero _
 · intro v b w hw i
   refine h.zh _ _ (zbk k w) ?_ (e i)
   intro u
   change v.abv (if u.2.val= k then w u.1 else 0)≤ _
   split
   · exact hw _
   · rw [map_zero];exact exp_nonneg _
def running (l:Emb zb→ ℝ) (m:ℕ) (v:Emb zb) :=
 m* (l v+ 2*v.arch (log 2))
structure Fit (P:Proj B c D) (m:ℕ) (l:Emb zb→ ℝ) (J:Lift B c D):Prop where
 image w : ∃ x∈ B.W ((m:ℤ) - 1),j c D x= J w
 filtered (i:ℕ) (hi:i < m) (x:B) (hx:x∈ B.W i) :
   head (J (val c x))= val c x∧ ∃ y∈ B.W i,j c D y= J (val c x)
 fixed (s:Symm B c):s.preserves P → ∀ w,s.fixed w→ s.zbM (J w)
 zh v w:qS v 0 w→ qS v (running l m v) (J w)
lemma fit (m:ℕ) (hm:m≤ D+1) : ∃ J,Fit P m l J:=by
 induction m with
 | zero =>
   refine ⟨0,fun w => ⟨0,Submodule.zero_mem _,by simp⟩,fun i hi => by omega,?_,?_⟩
   · exact fun s _ w _ i => map_zero _
   · intro v w _ i;simp;exact (exp_pos _).le
 | succ m ih =>
   obtain ⟨J,hJ⟩:=ih (by omega)
   obtain ⟨H,hH⟩:=zAz h (by omega:m≤ D)
   let F:=J+ H.comp (LinearMap.id - head.comp J)
   have app (w):F w= J w+ H (w - head (J w)):=rfl
   have step (w) : ∃ x∈ B.W m,j c D x= J w:=by
     obtain ⟨x,hx,e⟩:=hJ.image w
     exact ⟨x,B.zY (by omega) hx,e⟩
   have img (w) : ∃ x∈ B.W m,j c D x= F w:=by
     obtain ⟨x,hx,e⟩:=step w
     obtain ⟨y,hy,e'⟩:=hH.image (w - head (J w))
     exact ⟨x+y,(B.W _).add_mem hx hy,by rw [map_add,e,e',app]⟩
   refine ⟨F,by simpa using img,?_,?_,?_⟩
   · intro i hi x hx
     rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
     · have hs:=hJ.filtered _ hi' x hx
       rw [app,hs.1,sub_self,map_zero,add_zero]
       exact hs
     · refine ⟨?_,img _⟩
       obtain ⟨y,hy,e⟩:=step (val c x)
       rw [app,← e,map_add,zqZ,← map_sub,hH.zaX ((B.W _).sub_mem hx hy),
         map_sub,add_sub_cancel]
   · intro s hp w hw i
     have u:=hJ.fixed s hp w hw
     rw [app,Pi.add_apply,Pi.add_apply,map_add,u i]
     congr 1
     refine hH.fixed s hp _ ?_ i
     intro p
     rw [Pi.sub_apply,Pi.sub_apply,map_sub,hw p]
     exact congrArg (_ - ·) (u (p,0))
   · intro v w hw i
     have u:=hJ.zh v w hw
     have t:=v.zaE (log_nonneg (by norm_num:(1:ℝ)≤ 2))
     have:=h.nonneg v
     have hw':=hw.mono (by unfold running;positivity:0≤ running l m v)
     have diff:qS v (v.arch (log 2)+ running l m v) (w - head (J w)) :=
       fun p => v.abv_sub_le (hw' p) (u (p,0))
     rw [app,Pi.add_apply,show running l (m+1) v =
       v.arch (log 2)+ (l v+ (v.arch (log 2)+ running l m v)) by
         unfold running;push_cast;ring]
     exact v.zpf (u.mono (by linarith) i) (hH.zh _ _ _ diff i)
end Combining
variable {k:Type} [Field k] {L:Line k} {A T:Cover L}
 {ρ:k →+* zb} (u:Change ρ A B)
abbrev Fix (ρ:k →+* zb) :=
 {σ:zb →+* zb // σ.comp ρ= ρ}
section Galois
lemma zEd [CharZero k] {x:zb} (h : ∀ σ:Fix ρ,σ.val x= x) :
   ∃ a,ρ a= x:=by
 let:=ρ.toAlgebra
 have:Algebra.IsAlgebraic k zb := .tower_top (K:=ℚ) k
 have:Normal k zb:=⟨fun _ => IsAlgClosed.splits _⟩
 have:IsGalois k zb:=⟨⟩
 exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=k) x).mpr fun σ =>
   h ⟨σ.toAlgHom.toRingHom,RingHom.ext (fun a => σ.commutes a)⟩
variable (a:k) (σ:Fix ρ)
def zbl:Slot B (ρ a) ≃ A.Fiber ρ (ρ a):=u.fiber (.id _) (ρ a)
def act (A:Cover L):Equiv.Perm (A.Fiber ρ (ρ a)) :=
 A.zdQ σ.val σ.property (RingHom.congr_fun σ.property a)
lemma zjf (p:A.Fiber ρ (ρ a)) (x:A) :
   (act a σ A p).val x= σ.val (p.val x):=zhL ..
def action:Symm B (ρ a) where
 σ:=σ.val
 e:=zbl u a |>.trans (act a σ A) |>.trans (zbl u a).symm
lemma zqh (p:Slot B (ρ a)) :
   zbl u a ((action u a σ).e p)= act a σ A (zbl u a p) :=
 Equiv.apply_symm_apply ..
lemma zpM (x:A):(action u a σ).fixed (val (ρ a) (u x)):=by
 intro p
 change σ.val ((zbl u a p).val x)= (zbl u a _).val x
 rw [zqh,zjf]
variable [CharZero k] (m:ℕ)
def basis:Module.Basis (A.frame.zaW m) zb (B.W m) :=
 (u.frame A.frame).zar m
lemma zoD (i):basis u m i= u.zgN m (A.frame.zar m i) :=
 u.zzH ..
abbrev wj (c:zb) (m D:ℕ):B.W m →ₗ[zb] Jet B c D :=
 B.qJ m c (D+1)
lemma zxE (i):(action u a σ).zbM
   (wj (ρ a) m D (basis u m i)):=by
 intro z
 rw [zoD]
 change σ.val (B.zB _ _ (u _) z)= B.zB _ _ (u _) ((action u a σ).idx D z)
 simp only [zbH,zaA,Change.zjk]
 exact zpM u a σ _ z.1
lemma zrm (x:B.W m) :
   ∃ y:B.W m,
     (∀ z,σ.val (wj (ρ a) m D x z)= wj (ρ a) m D y ((action u a σ).idx D z)) ∧
     ∀ i,σ.val ((basis u m).repr x i)= (basis u m).repr y i:=by
 let b:=basis u m
 let y:=b.equivFun.symm (fun i => σ.val (b.repr x i))
 have yc (i):σ.val (b.repr x i)= b.repr y i :=
   congrFun (b.equivFun.apply_symm_apply (fun i => σ.val (b.repr x i))).symm i
 refine ⟨y,fun z => ?_,yc⟩
 conv_lhs => rw [← b.sum_repr x]
 conv_rhs => rw [← b.sum_repr y]
 rw [map_sum,Finset.sum_apply,map_sum,map_sum,Finset.sum_apply]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
   map_mul,yc,show σ.val (wj _ _ _ (b i) z)= _ from zxE u a σ m i z]
lemma zre (hc:M.d.eval c≠ 0) (hm:m≤ D) :
   Function.Injective (wj (B:=B) c m D) :=
 B.frame.zhS (B.qz hc) (by omega)
lemma descend (hc:M.d.eval (ρ a)≠ 0) (hm:m≤ D)
   (x:B.W m)
   (h : ∀ σ,(action u a σ).zbM (wj (ρ a) m D x)) :
   ∃ x'∈ A.W m,u x'= x:=by
 have fixed (i) (σ:Fix ρ) :
     σ.val ((basis u m).repr x i)= (basis u m).repr x i:=by
   obtain ⟨y,hy,yc⟩:=zrm (D:=D) u a σ m x
   have e:x= y:=(zre m hc hm) (by
     funext z
     obtain ⟨z,rfl⟩:=((action u a σ).idx D).surjective z
     exact (h σ z).symm.trans (hy z))
   rw [yc,← e]
 choose s hs using (fun i => zEd (fixed i))
 let x' := ∑ i,s i • A.frame.zar m i
 have e:u.zgN m x'= x:=by
   simp only [x',map_sum,LinearMap.map_smulₛₗ,hs,← zoD]
   exact (basis u m).sum_repr x
 exact ⟨_,x'.property,congrArg Subtype.val e⟩
end Galois
variable (a:k)
section Extract
variable [CharZero k]
lemma zzP {P:Proj B (ρ a) D} {l:Emb zb→ ℝ} {J:Lift B (ρ a) D}
   (hc:M.d.eval (ρ a)≠ 0) (hD:M.d.natDegree≤ D)
   (hp : ∀ σ,(action u a σ).preserves P) (hj:Fit P (D+1) l J) :
   ∃ F:A.Frame (Fin A.deg),∀ i,j (ρ a) D (u (F i))= J (val (ρ a) (u (F i))):=by
 let S (n:ℕ):={x:A | x∈ A.W n∧ (n≤ D→ val (ρ a) (u x)≠ 0 →
   j (ρ a) D (u x)= J (val (ρ a) (u x)))}
 have span (n):Submodule.span k (S n)= A.W n:=by
   refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) fun x hx => ?_
   by_cases hn:n≤ D
   swap
   · exact Submodule.subset_span ⟨hx,fun h => (hn h).elim⟩
   obtain ⟨zaX,y,hy,eq⟩:=hj.filtered n (by omega) (u x) (u.W_iff.mpr hx)
   have inv (σ):(action u a σ).zbM (j (ρ a) D y):=by
     rw [eq]
     exact hj.fixed _ (hp σ) _ (zpM u a σ x)
   obtain ⟨z,hz,hzy⟩:=descend u a n hc hn ⟨y,hy⟩ inv
   change u z= y at hzy
   subst y
   rw [← eq,zqZ] at zaX
   have h1:z∈ S n:=⟨hz,fun _ _ => by rw [eq,zaX]⟩
   have h2:x-z∈ S n:=⟨(A.W _).sub_mem hx hz,fun _ h =>
     (h (by rw [map_sub,map_sub,zaX,sub_self])).elim⟩
   rw [← sub_add_cancel x z]
   exact Submodule.add_mem _ (Submodule.subset_span h2) (Submodule.subset_span h1)
 obtain ⟨F,hF⟩:=A.zmd S span
 refine ⟨F,fun i => (hF i).2 (((u.frame F).zgM i).trans hD) ?_⟩
 let b:=(B.qz hc).basis (u.frame F).toBasis
 have e:b i= val (ρ a) (u (F i)):=by
   funext p
   change b i p= p.val _
   simp only [b,zi.basis_apply]
   rw [Change.zoP]
 rw [← e]
 exact b.ne_zero i
end Extract
variable [CharZero k]
lemma project (hs:A.SplitBy T) (hT:T.Regular)
   (hc:M.d.eval (ρ a)≠ 0)
   {N:ℝ} (zh:qa.zcS B (ρ a) D (2*D+1)≤ N)
   (dim:(Module.finrank zb (B.W D):ℝ)≤ N)
   (deg:(T.deg:ℝ)≤ N) :
   ∃ (P:Proj B (ρ a) D),∃ l,
     Good P l∧ (∀ σ,(action u a σ).preserves P)∧ Emb.zT l (Echelon.zen N):=by
 obtain ⟨f,hf⟩:=hs
 have ha:L.d.eval₂ ρ (ρ a)≠ 0 :=
   (u.line.zdW (.id _) _).symm.trans_ne hc
 have:Nonempty (T.Fiber ρ (ρ a)) :=
   Fintype.card_pos_iff.mp (by rw [T.jN ha];exact Nat.pos_of_ne_zero hT.2)
 let enum (t:T.Fiber ρ (ρ a)):Fin A.deg ≃ A.Fiber ρ (ρ a) :=
   Equiv.ofBijective _ (hf t)
 let label t:=(zbl u a).trans (enum t).symm
 let key t (z:Idx B (ρ a) (2*D)):=toLex (z.2.val,label t z.1)
 have hk (t):Function.Injective (key t):=by
   intro i j e
   obtain ⟨a,b⟩:=Prod.mk.inj (toLex.injective e)
   exact Prod.ext ((label t).injective b) (Fin.ext a)
 obtain ⟨P,img,retr,tri,fixed,l,b,qS⟩:=Echelon.zvx key hk
   (wj (ρ a) D (2*D)) (zre D hc (by omega)) zh dim
   (by rwa [T.jN ha])
 refine ⟨P,l,⟨hc,b.nonneg,fun w => ?_,fun hx => retr ⟨_,hx⟩,?_,fun v b w => qS v w b⟩,?_,b⟩
 · obtain ⟨x,hx⟩:=img w
   exact ⟨x,x.property,hx⟩
 · intro m v w h i hi
   rw [← sub_eq_zero,← Pi.sub_apply,← map_sub]
   refine tri {i | i.2.val < m} ?_ _ (fun j hj => sub_eq_zero.mpr (h j hj)) i hi
   intro t j hj i hij
   rcases Prod.Lex.toLex_lt_toLex.mp hij with hij | ⟨hij,_⟩
   · exact lt_trans hij hj
   · exact lt_of_eq_of_lt hij hj
 · intro σ
   refine fixed ((action u a σ).idx _) (act a σ T) ?_ σ.val ?_
   · have h (t p):label (act a σ T t) ((action u a σ).e p)= label t p:=by
       dsimp only [label]
       rw [Equiv.trans_apply,zqh,Equiv.trans_apply]
       obtain ⟨i,he⟩:=(enum t).surjective (zbl u a p)
       rw [← he,Equiv.symm_apply_apply,Equiv.symm_apply_eq]
       apply Subtype.ext
       refine Sol.ext fun x => ?_
       rw [zjf]
       exact (zjf a σ t (f i x)).symm
     intro t i
     exact congrArg (fun x => toLex (i.2.val,x)) (h t i.1)
   · intro x
     obtain ⟨y,hy,_⟩:=zrm (D:=2*D) u a σ D x
     exact ⟨y,hy⟩
lemma zBV (hs:A.SplitBy T) (hT:T.Regular)
   (hc:M.d.eval (ρ a)≠ 0) (hD:M.d.natDegree≤ D)
   {N:ℝ} (zh:qa.zcS B (ρ a) D (2*D+1)≤ N)
   (dim:(Module.finrank zb (B.W D):ℝ)≤ N)
   (deg:(T.deg:ℝ)≤ N) :
   ∃ F:A.Frame (Fin A.deg),∃ l,
     Emb.zT l ((D+1)* (Echelon.zen N+ 2* log 2)) ∧
     ∀ (v:Emb zb) (b:Fin A.deg→ zb),
       let x := ∑ i,b i • u (F i)
       (∀ p:B.Fiber (.id _) (ρ a),v.abv (p.val x)≤ 1) →
       ∀ j,v.abv (B.zB (ρ a) (D+1) x j)≤ exp (l v):=by
 obtain ⟨P,l,h,p,b⟩:=project u a hs hT hc zh dim deg
 obtain ⟨J,hj⟩:=fit h _ le_rfl
 obtain ⟨F,hF⟩:=zzP u a hc hD p hj
 refine ⟨F,running l (D+1),?_,?_⟩
 · rw [← Nat.cast_add_one]
   exact (b.add ((Emb.zdG (log_nonneg (by norm_num))).mul
     (by norm_num))).mul (Nat.cast_nonneg _)
 · intro v b x hx
   change qS _ _ (j (ρ a) D x)
   have e:j (ρ a) D x= J (val (ρ a) x):=by
     simp only [x,map_sum,map_smul,hF]
   rw [e]
   exact hj.zh v _ (fun p => (hx p).trans (exp_zero).ge)
end Ztv.ze.Cover.zqA
end
end
section
section
noncomputable section
namespace Ztv.ze.Cover
variable {k:Type} [Field k] {L:Line k} (A:Cover L)
variable {K:Type} [Field K] (ι:k →+* K) (x:K) (E:Type) [Field E] [Algebra K E]
abbrev qr :=
 A.Fiber ((algebraMap K E).comp ι) (algebraMap K E x)
def zG:IntermediateField K E :=
 IntermediateField.adjoin K {c | ∃ (p:A.qr ι x E) (a:A),p.val a= c}
lemma zeY (M:IntermediateField K E) :
   A.zG ι x E≤ M↔ ∀ (p:A.qr ι x E) (a:A),p.val a∈ M:=by
 rw [zG,IntermediateField.adjoin_le_iff]
 exact ⟨fun h p a => h ⟨p,a,rfl⟩,by rintro h _ ⟨p,a,rfl⟩;exact h p a⟩
variable {A ι x E}
lemma zfq (p:A.qr ι x E) (a:A) :
   p.val a∈ A.zG ι x E :=
 (A.zeY ι x E _).mp le_rfl p a
variable {E':Type} [Field E'] [Algebra K E']
def zco (σ:E →ₐ[K] E') (p:A.qr ι x E):A.qr ι x E' :=
 ⟨⟨σ.toRingHom.comp p.val.toRingHom,fun r => by simp⟩,
   (congrArg σ p.property).trans (σ.commutes _)⟩
@[simp]
lemma zFQ (σ:E →ₐ[K] E') (p:A.qr ι x E) (a:A) :
   (zco σ p).val a= σ (p.val a) :=
 rfl
variable (A ι x)
lemma zsA [IsAlgClosed E] (σ:E →ₐ[K] E') :
   Function.Bijective (zco σ:A.qr ι x E→ _):=by
 have h:σ.toRingHom.comp ((algebraMap K E).comp ι)= (algebraMap K E').comp ι :=
   DFunLike.ext _ _ fun _ => σ.commutes _
 let e:=A.zdQ σ.toRingHom h (σ.commutes x)
 have he : ∀ p,zco σ p= e p:=fun _ =>
   Subtype.ext (Sol.ext fun _ => (A.zhL ..).symm)
 rw [funext he]
 exact e.bijective
lemma zlQ (σ:E →ₐ[K] E') :
   (A.zG ι x E).map σ≤ A.zG ι x E':=by
 rw [IntermediateField.map_le_iff_le_comap,zeY]
 exact fun p a => zfq (zco σ p) a
lemma zyo [IsAlgClosed E] (σ:E →ₐ[K] E') :
   (A.zG ι x E).map σ= A.zG ι x E':=by
 refine (A.zlQ ι x σ).antisymm ?_
 rw [zeY]
 intro p a
 obtain ⟨p,rfl⟩:=(A.zsA ι x σ).2 p
 exact ⟨_,zfq p a,rfl⟩
variable (E)
instance zGg [IsAlgClosed E]:Normal K (A.zG ι x E):=by
 let σ:AlgebraicClosure K →ₐ[K] E:=IsAlgClosed.lift
 have h:Normal K (A.zG ι x (AlgebraicClosure K)) :=
   IntermediateField.normal_iff_forall_map_le.mpr fun _ => A.zlQ ι x _
 rw [← A.zyo ι x σ]
 exact Normal.of_algEquiv ((A.zG ι x (AlgebraicClosure K)).equivMap σ)
instance zFM [IsAlgClosed E] [CharZero K] :
   IsGalois K (A.zG ι x E):=by
 exact .mk
section Action
variable {A ι x E}
def zfp (p:A.qr ι x E) :
   A.qr ι x (A.zG ι x E) :=
 ⟨⟨p.val.toRingHom.codRestrict (A.zG ι x E) (zfq p),
     fun a => Subtype.ext (p.val.commutes a)⟩,
   Subtype.ext p.property⟩
@[simp]
lemma zFI (p:A.qr ι x E) (a:A) :
   ((zfp p).val a:E)= p.val a :=
 rfl
@[simp]
lemma zFR (p:A.qr ι x E) :
   zco ((A.zG ι x E)).val (zfp p)= p :=
 rfl
variable (A ι x E)
abbrev zoN:MulAction ((A.zG ι x E) ≃ₐ[K] (A.zG ι x E)) (A.qr ι x E) where
 smul σ p:=zco (((A.zG ι x E)).val.comp σ.toAlgHom) (zfp p)
 one_smul _:=rfl
 mul_smul _ _ _:=rfl
def fiberPerm:((A.zG ι x E) ≃ₐ[K] (A.zG ι x E)) →* Equiv.Perm (A.qr ι x E) :=
 letI:=zoN A ι x E
 MulAction.toPermHom _ _
variable {A ι x E}
variable (A ι x E)
lemma zho:Function.Injective (A.fiberPerm ι x E):=by
 intro σ τ h
 apply AlgEquiv.coe_toAlgHom_injective
 apply IntermediateField.adjoin_algHom_ext
 rintro _ ⟨p,a,rfl⟩
 exact Subtype.ext <| congrArg (fun π:Equiv.Perm (A.qr ι x E) => (π p).val a) h
instance zFm [IsAlgClosed E] [CharZero K] :
   FiniteDimensional K (A.zG ι x E):=by
 have:Finite ((A.zG ι x E) ≃ₐ[K] (A.zG ι x E)):=Finite.of_injective _ (A.zho ι x E)
 exact IsGalois.finiteDimensional_of_finite ..
end Action
lemma zrx [IsAlgClosed E] [CharZero K] :
   Module.finrank K (A.zG ι x E) ∣ A.deg.factorial:=by
 classical
 rw [← IsGalois.card_aut_eq_finrank]
 refine (Subgroup.card_dvd_of_injective _ (A.zho ι x E)).trans ?_
 rw [Nat.card_eq_fintype_card,Fintype.card_perm]
 exact Nat.factorial_dvd_factorial (A.zir ..)
lemma zmT [IsAlgClosed E] (hx:L.d.eval₂ ι x≠ 0) :
   Fintype.card (A.qr ι x E)= A.deg :=
 A.jN (by rw [← Polynomial.hom_eval₂];simpa using hx)
private lemma zAU (G X:Type*) [Group G] [MulAction G X]
   (h : ∀ x:X,∀ g g':G,g • x= g' • x→ g= g') :
   Nat.card G ∣ Nat.card X:=by
 let s:=MulAction.orbitRel G X
 let f:G × Quotient s→ X:=fun (g,q) => g • q.out
 have hf (g:G) (q:Quotient s):Quotient.mk s (f (g,q))= q :=
   Eq.trans (Quotient.sound (show s (f (g,q)) q.out from ⟨g,rfl⟩)) (Quotient.out_eq q)
 have bij:Function.Bijective f:=by
   constructor
   · rintro ⟨g,q⟩ ⟨g',q'⟩ e
     have hq:q= q':=(hf g q).symm.trans ((congrArg (Quotient.mk s) e).trans (hf _ _))
     subst q'
     exact Prod.ext (h _ _ _ e) rfl
   · intro x
     obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
     exact ⟨(g,Quotient.mk s x),hg⟩
 rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod]
 exact dvd_mul_right _ _
variable {A} {T:Cover L}
lemma znb
   (f:A →ₐ[L.R] A)
   (σ:A.zG ι x E ≃ₐ[K] A.zG ι x E) (p:A.qr ι x E) :
   A.fiberPerm ι x E σ (jC f p) =
     jC f (A.fiberPerm ι x E σ p) :=
 rfl
variable [IsAlgClosed E]
lemma Regular.zha [CharZero K]
   (h:A.Regular) (hx:L.d.eval₂ ι x≠ 0) :
   Module.finrank K (A.zG ι x E) ∣ A.deg:=by
 rw [← IsGalois.card_aut_eq_finrank,← A.zmT ι x E hx,← Nat.card_eq_fintype_card]
 let:=A.zoN ι x E
 refine zAU _ _ ?_
 intro p σ τ he
 change A.fiberPerm ι x E σ p= A.fiberPerm ι x E τ p at he
 apply A.zho
 apply Equiv.ext
 intro q
 obtain ⟨f,hf⟩:=h.1
 obtain ⟨i,rfl⟩:=(hf p).2 q
 rw [znb,znb,he]
variable {ι x E}
lemma SplitBy.zkR
   (hs:A.SplitBy T) (p:T.qr ι x E) :
   A.zG ι x E≤ IntermediateField.adjoin K (Set.range p.val):=by
 rw [zeY]
 intro q a
 obtain ⟨f,hf⟩:=hs
 obtain ⟨i,rfl⟩:=(hf p).2 q
 exact IntermediateField.subset_adjoin K _ ⟨f i a,rfl⟩
lemma Regular.zyY
   (h:A.Regular) (p:A.qr ι x E) :
   A.zG ι x E= IntermediateField.adjoin K (Set.range p.val):=by
 refine (h.1.zkR p).antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
 rintro _ ⟨a,rfl⟩
 exact zfq p a
variable (ι x E)
lemma SplitBy.zyZ
   (hs:A.SplitBy T) (hT:T.Regular) (hx:L.d.eval₂ ι x≠ 0) :
   A.zG ι x E≤ T.zG ι x E:=by
 have hp:Nonempty (T.qr ι x E):=by
   rw [← Fintype.card_pos_iff,T.zmT ι x E hx]
   exact Nat.pos_of_ne_zero hT.2
 obtain ⟨p⟩:=hp
 rw [hT.zyY p]
 exact hs.zkR p
lemma SplitBy.zha [CharZero K]
   (hs:A.SplitBy T) (hT:T.Regular) (hx:L.d.eval₂ ι x≠ 0) :
   Module.finrank K (A.zG ι x E) ∣ T.deg :=
 (IntermediateField.finrank_dvd_of_le_right (hs.zyZ ι x E hT hx)).trans
   (hT.zha ι x E hx)
end Ztv.ze.Cover
end
end
end
section
section
noncomputable section
namespace Ztv.ze
namespace zdv
open Polynomial Filter
open scoped Topology
section
variable (K:Type*) [NontriviallyNormedField K] [IsAlgClosed K]
lemma lt_norm_lt {x y:ℝ} (hx:0≤ x) (hxy:x < y) :
   ∃ a:K,x < ‖a‖∧ ‖a‖ < y:=by
 rcases hx.eq_or_lt with h|hx
 · subst x
   exact NormedField.exists_norm_lt K hxy
 have hy:=hx.trans hxy
 obtain ⟨b,hb⟩:=NormedField.exists_one_lt_norm K
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
 have hn0:n≠ 0:=by rintro rfl;simp at hn;exact (not_lt_of_ge hb.le) hn
 obtain ⟨m,hm,hm'⟩:=exists_mem_Ico_zpow (pow_pos hx n) hb
 obtain ⟨a,ha⟩:=IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
 refine ⟨a,(pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
   (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
 · rwa [← norm_pow,ha,norm_zpow]
 · rw [← norm_pow,ha,norm_zpow,zpow_add_one₀ (by linarith)]
   calc
     _≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
     _ < y ^ n:=by rwa [← lt_div_iff₀' (pow_pos hx n),← div_pow]
lemma zfj {r:ℝ} (hr:0 < r) :
   ∃ᶠ x in 𝓝 r,0 < x∧ x < r∧ ∃ a:K,‖a‖ = x:=by
 refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
   nhdsWithin_le_nhds
 obtain ⟨a,h,h'⟩:=lt_norm_lt K (le_max_left ..) (max_lt hr hy)
 obtain ⟨h,h''⟩:=max_lt_iff.mp h
 exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩
end
lemma zza {K:Type*} [Field K] (p:K[X])
   {n:ℕ} (hn:p.natDegree < n) {z:K} (hz:IsPrimitiveRoot z n)
   {i:ℕ} (hi:i < n) (a:K) :
   p.coeff i* a^i* n =
     ∑ j∈ Finset.range n,p.eval (a* z^j) / (z^i)^j:=by
 have hz0:=hz.ne_zero (by omega)
 simp_rw [eval_eq_sum_range' hn,Finset.sum_div,mul_pow,← mul_assoc,mul_div_assoc]
 rw [Finset.sum_comm]
 have term (j k:ℕ) :
     (z ^ j) ^ k / (z ^ i) ^ j= (z ^ k / z ^ i)^j:=by rw [div_pow,pow_right_comm z]
 simp_rw [term,← Finset.mul_sum]
 rw [Finset.sum_eq_single i]
 · simp [div_self (pow_ne_zero i hz0)]
 · intro k hk h
   have hne:z ^ k / z ^ i≠ 1 :=
     fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
       ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
   rw [geom_sum_eq hne,div_pow,pow_right_comm z k,pow_right_comm z i,hz.pow_eq_one]
   simp
 · exact fun h => (h (Finset.mem_range.mpr hi)).elim
def zdT (K:Type*) [NormedField K]:Prop :=
 ∀ m:ℕ,∃ n:ℕ,m < n∧ 0 < ‖(n:K)‖ ∧
   ∀ (M:ℝ) (f:ℕ→ K),(∀ j,‖f j‖≤ M) →
     ‖∑ j∈ Finset.range n,f j‖≤ M * ‖(n:K)‖
lemma zvo:zdT ℂ:=by
 intro m
 refine ⟨m+1,m.lt_succ_self,by rw [Complex.norm_natCast];positivity,?_⟩
 intro M f h
 rw [Complex.norm_natCast,mul_comm M]
 simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)
lemma zmN (K:Type*) [NormedField K] [IsUltrametricDist K] :
   zdT K:=by
 intro m
 obtain ⟨n,hn,hn'⟩ : ∃ n:ℕ,m < n∧ 1≤ ‖(n:K)‖ := by
   have h:=IsUltrametricDist.norm_add_le_max ((m+1+1:ℕ):K) (-((m+1:ℕ):K))
   rw [norm_neg,← sub_eq_add_neg] at h
   rw [Nat.cast_succ,add_sub_cancel_left,norm_one,← Nat.cast_succ,le_max_iff] at h
   rcases h with h|h <;> exact ⟨_,by omega,h⟩
 refine ⟨n,hn,zero_lt_one.trans_le hn',fun M f h => ?_⟩
 have hM:=(norm_nonneg _).trans (h 0)
 exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
   (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')
lemma zrZ {K:Type*} [NormedField K] [IsAlgClosed K]
   (hK:zdT K) (p:K[X]) (a:K) {M:ℝ}
   (h : ∀ t:K,‖t‖ = ‖a‖ → ‖p.eval t‖≤ M) (i:ℕ) :
   ‖p.coeff i‖ * ‖a‖^i≤ M:=by
 obtain ⟨n,hn,hn0,hav⟩:=hK (max i p.natDegree)
 have:NeZero (n:K):=⟨norm_pos_iff.mp hn0⟩
 obtain ⟨z,hz⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K n
 have hz1 : ‖z‖ = 1:=by
   rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n≠ 0 by omega),← norm_pow,
       hz.pow_eq_one,norm_one]
 rw [← mul_le_mul_iff_left₀ hn0,← norm_pow,← norm_mul,← norm_mul,
     zza p (by omega) hz (by omega)]
 refine hav _ _ fun j => ?_
 rw [norm_div,norm_pow,norm_pow,hz1,one_pow,one_pow,div_one]
 exact h _ (by rw [norm_mul,norm_pow,hz1,one_pow,mul_one])
lemma zkG {K:Type*} [NontriviallyNormedField K] [IsAlgClosed K]
   (hK:zdT K) (p:K[X]) {r M:ℝ} (hr:0 < r)
   (h : ∀ t:K,‖t‖ < r → ‖p.eval t‖≤ M) (i:ℕ) :
   ‖p.coeff i‖ * r^i≤ M:=by
 refine le_of_tendsto_of_tendsto_of_frequently
   (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
 apply (zfj K hr).mono
 rintro _ ⟨-,h',a,rfl⟩
 exact zrZ hK p a (fun t ht => h t (ht ▸ h')) i
lemma zsb {K:Type*} [NontriviallyNormedField K]
   {U:Set K} (hU:IsOpen U) (p:K[X]) {M:ℝ} {S:Set K} (hS:S.Finite)
   (h : ∀ t∈ U,t ∉ S → ‖p.eval t‖≤ M)
   {t:K} (ht:t∈ U) : ‖p.eval t‖≤ M:=by
 apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s:={t}ᶜ))
 have : ∀ᶠ s in 𝓝[≠] t,s ∉ S:=nhdsNE_le_cofinite _ (show Sᶜ∈ cofinite by simpa)
 filter_upwards [this,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs
section
variable {K:Type*} [NormedField K] [CharZero K] {I:Type*} [Fintype I]
lemma zrL {x:I→ K}
   (h:Tendsto (fun n:ℕ => ∑ i,x i ^ n) atTop (𝓝 0)) (i:I) :
   x i≠ 1:=by
 classical
 have recstep (s:Finset I):Tendsto
     (fun n:ℕ => ∑ j,x j ^ n * ∏ k∈ s,(x j - x k)) atTop (𝓝 0):=by
   induction s using Finset.induction_on with
   | empty => simpa using h
   | @insert k s hk ih =>
     have h1:=ih.comp (tendsto_add_atTop_nat 1)
     have h2:=h1.sub (ih.mul_const (x k))
     rw [zero_mul,sub_zero] at h2
     apply h2.congr
     intro n
     rw [Function.comp_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun j _ => ?_
     rw [Finset.prod_insert hk,pow_succ]
     ring
 intro hi
 let s:=Finset.univ.filter fun j => x j≠ 1
 let t:=Finset.univ.filter fun j => x j= 1
 let c := ∏ k∈ s,(1 - x k)
 have ht:0 < t.card:=Finset.card_pos.mpr ⟨i,by simp [t,hi]⟩
 have hc:c≠ 0 :=
   Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
     (Ne.symm (Finset.mem_filter.mp hk).2)
 have hc':t.card • c≠ 0:=by
   rw [nsmul_eq_mul]
   exact mul_ne_zero (by exact_mod_cast ht.ne') hc
 apply hc'
 refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
 rw [← Finset.sum_filter_of_ne (p:=fun j => x j= 1)]
 · exact Finset.sum_eq_card_nsmul fun j hj => by
     rw [(Finset.mem_filter.mp hj).2,one_pow,one_mul]
 · intro j hj hne
   by_contra he
   exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
     (show j∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)
lemma zkg {x:I→ K} {M a b:ℝ} (hM:0≤ M)
   (h : ∀ n:ℕ,‖∑ i,x i ^ n‖≤ (a*n+b)*M^n) (i:I) :
   ‖x i‖≤ M:=by
 by_contra! hx
 have hxi:0 < ‖x i‖ := hM.trans_lt hx
 apply zrL (x:=fun j => x j / x i) _ i
 · exact div_self (norm_pos_iff.mp hxi)
 have h0:0≤ M / ‖x i‖ := by positivity
 have h1:=(div_lt_one hxi).mpr hx
 have ht:Tendsto (fun n:ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0):=by
   simpa only [add_mul,mul_assoc,pow_one,mul_zero,add_zero] using
     ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
       ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
 refine squeeze_zero_norm (fun n => ?_) ht
 simp_rw [div_pow]
 rw [← Finset.sum_div,norm_div,norm_pow,← mul_div_assoc]
 exact div_le_div_of_nonneg_right (h n) (by positivity)
lemma zkF {x:I→ K} {M b:ℝ} (hM:0≤ M)
   (h : ∀ n:ℕ,‖∑ i,x i ^ n‖≤ b*M^n) (i:I) :
   ‖x i‖≤ M :=
 zkg (a:=0) (b:=b) hM (by simpa) i
end
section
variable {K:Type*} [NormedField K]
lemma zfG {p:K[X]} {n:ℕ} (hn:p.natDegree≤ n)
   {r M:ℝ} (hr:0 < r) (h : ∀ i,‖p.coeff i‖ * r ^ i≤ M)
   (t:K) {s:ℝ} (hs:1≤ s) (ht : ‖t‖≤ r* s) :
   ‖p.eval t‖≤ (n+1:ℝ)* (M* s^n):=by
 have hM:0≤ M:=(by positivity:0≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
 rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
 have hs0:0≤ s:=by linarith
 have hbound (i:ℕ) (hi:i∈ Finset.range (n+1)) :
     ‖p.coeff i* t ^ i‖≤ M* s^n:=by
   rw [norm_mul,norm_pow]
   calc
     _≤ ‖p.coeff i‖ * (r*s)^i:=by gcongr
     _≤ M* s^n:=by
       rw [mul_pow,← mul_assoc]
       exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
         (Finset.mem_range.mp hi))) (by positivity) hM
 simpa using norm_sum_le_of_le _ hbound
lemma zrA [CharZero K] {I:Type*} [Fintype I]
   {x:I→ K} {t:K} (p:ℕ→ K[X])
   {n:ℕ} (hn : ∀ m,(p m).natDegree≤ n*m)
   (hp : ∀ m,(p m).eval t = ∑ i,x i ^ m)
   {r M C:ℝ} (hr:0 < r) (hM:0≤ M)
   (h : ∀ m i,‖(p m).coeff i‖ * r ^ i≤ C* M^m)
   {s:ℝ} (hs:1≤ s) (ht : ‖t‖≤ r* s) (i:I) :
   ‖x i‖≤ M* s^n:=by
 have hs0:0≤ s:=by linarith
 refine zkg (a:=n*C) (b:=C)
   (by positivity) (fun m => ?_) i
 rw [← hp m]
 refine (zfG (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
 rw [mul_pow M,pow_mul,Nat.cast_mul]
 ring
lemma zor {p:K[X]} (hp:p.Splits)
   {t:K} {r:ℝ} (hr:0≤ r) (ht : ∀ a∈ p.roots,r≤ dist t a) :
   ‖p.leadingCoeff‖ * r ^ p.natDegree≤ ‖p.eval t‖ := by
 rw [hp.eval_eq_prod_roots,norm_mul,hp.natDegree_eq_card_roots]
 refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
 generalize p.roots= m at *
 induction m using Multiset.induction_on with
 | empty => simp
 | @cons a m ih =>
   rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ',norm_mul,
       ← dist_eq_norm]
   exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
     (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg
lemma zoq [IsUltrametricDist K] {p:K[X]} (hp:p.Splits)
   {c:K} {r:ℝ} (h : ∀ t,‖t - c‖ < r→ p.eval t≠ 0)
   {t:K} (ht : ‖t - c‖ < r) :
   ‖p.eval t‖ = ‖p.eval c‖ := by
 have hr (a) (ha:a∈ p.roots):r≤ ‖c - a‖ := by
   rw [norm_sub_rev]
   exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
 rw [hp.eval_eq_prod_roots,hp.eval_eq_prod_roots,norm_mul,norm_mul]
 congr 1
 generalize p.roots= m at *
 induction m using Multiset.induction_on with
 | empty => simp
 | @cons a m ih =>
   have ha:=ht.trans_le (hr a (Multiset.mem_cons_self ..))
   rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
       norm_mul,norm_mul,ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
       IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
       max_eq_right ha.le]
end
end zdv
namespace Line
open zdv Polynomial
variable {k:Type} [Field k] (L:Line k) (ι:k →+* ℂ)
lemma zuQ {R:ℝ} (hR:0 < R) (t:ℂ)
   (h : ∀ a∈ L.zN ι,1/R≤ dist t a) :
   ‖L.d.eval₂ ι t‖⁻¹≤ ‖ι L.d.leadingCoeff‖⁻¹* R^L.d.natDegree:=by
 have hb:=zor (IsAlgClosed.splits (L.d.map ι))
   (show 0≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
 rw [eval_map,leadingCoeff_map,natDegree_map] at hb
 have hl:0 < ‖ι L.d.leadingCoeff‖ :=
   norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
 simpa [one_div,mul_comm] using one_div_le_one_div_of_le (by positivity) hb
end Line
open Polynomial
namespace Cover
variable {k:Type} [Field k] {L:Line k} (A:Cover L) (ι:k →+* ℂ)
open Filter
end Cover
end Ztv.ze
end
end
end
section
namespace Ztv.ze.Cover
open zdv
open Polynomial hiding taylor
variable {k:Type} [Field k] [CharZero k] {L:Line k} {A:Cover L}
namespace Growth
variable {x:A}
lemma degree {n:ℕ} (hx:x∈ A.W n) (m:ℕ) :
   (A.jc (x^m)).natDegree≤ n*m:=by
 by_cases h:A.jc (x^m)= 0
 · simp [h]
 have hp (i:ℕ):x^i∈ A.W (n*i):=by
   induction i with
   | zero => simpa using A.zgk
   | succ i ih => simpa [pow_succ,mul_add] using qs ih hx
 obtain ⟨F⟩:=A.jx
 exact_mod_cast F.zwW (hp m) h
variable {Ω:Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
 {ι:k →+* Ω} {c:Ω} {r:ℝ}
lemma eval (hx:x∈ A.reg) (m:ℕ) {z:Ω} (hz:L.d.eval₂ ι z≠ 0) :
   (A.jc (x^m)).eval₂ ι z = ∑ p:A.Fiber ι z,(p.val x)^m:=by
 obtain ⟨F⟩:=A.jx
 simpa using (A.qz hz).zeW F (A.reg.pow_mem hx m)
lemma zhV {n:ℕ} (hx:x∈ A.W n) (hr:0 < r)
   {M C:ℝ} (hM:0≤ M)
   (h : ∀ m i,‖(Polynomial.taylor c ((A.jc (x^m)).map ι)).coeff i‖ * r^i≤ C* M^m)
   {s:ℝ} (hs:1≤ s)
   (p:A.Pt ι) (hp : ‖A.z p - c‖≤ r* s) :
   ‖p x‖≤ M* s^n:=by
 have:CharZero Ω:=charZero_of_injective_ringHom ι.injective
 refine zrA
   (x:=fun q:A.Fiber ι (A.z p) => q.val x) _ ?_ ?_ hr hM h hs hp ⟨p,rfl⟩
 · intro m
   rw [natDegree_taylor,natDegree_map]
   exact degree hx m
 · intro m
   rw [taylor_eval,sub_add_cancel,eval_map,eval hx.1 m (A.qY p).ne_zero]
def zEo (A:Cover L) (ι:k →+* Ω) (C:ℝ):Prop :=
 ∀ {z:Ω},L.d.eval₂ ι z≠ 0 → ∀ {M:ℝ},0≤ M →
   ∀ f:A.Fiber ι z→ Ω,(∀ p,‖f p‖≤ M) → ‖∑ p,f p‖≤ C*M
variable {C:ℝ} (av:zdT Ω) (hs:zEo A ι C)
include av hs
lemma zjg (hx:x∈ A.reg) (hr:0 < r) {M:ℝ} (hM:0≤ M)
   (h:A.zE ι c r x≤ M) (m i:ℕ) :
   ‖(Polynomial.taylor c ((A.jc (x^m)).map ι)).coeff i‖ * r^i≤ C* M^m:=by
 refine zkG av _ hr (fun t ht => ?_) i
 rw [taylor_eval]
 have hS:=finite_setOfPred_isRoot (Polynomial.map_ne_zero (f:=ι) L.ne)
 have ht':t+ c∈ Metric.ball c r:=by simpa [dist_eq_norm] using ht
 refine zsb Metric.isOpen_ball _ hS ?_ ht'
 intro z hz hd
 have hd:L.d.eval₂ ι z≠ 0:=by
   rw [← eval_map]
   exact hd
 rw [eval_map,eval hx m hd]
 refine hs hd (pow_nonneg hM m) _ fun p => ?_
 rw [norm_pow]
 exact pow_le_pow_left₀ (norm_nonneg _)
   ((zdz hx p.val (by rw [p.property,← dist_eq_norm];exact le_of_lt hz)).trans h) m
lemma zgE:A.zab ι C where
 zjw hx _ _ hr p :=
   zhV hx hr (jv ..)
     (zjg av hs hx.1 hr (jv ..) le_rfl)
     (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
 zjR hx _ _ hr _ hM:=by
   refine ⟨zjg av hs hx hr hM,fun h => zbz hM ?_⟩
   obtain ⟨n,hn⟩:=zdn.mp hx
   intro p hp
   simpa using zhV hn hr hM h (s:=1) le_rfl p (by simpa)
 zFe {x} hx hne c _ hr:=by
   contrapose! hne
   apply A.zrd ι
   intro p
   obtain ⟨n,hn⟩:=zdn.mp hx
   have h:=zhV hn hr le_rfl (zjg av hs hx hr le_rfl hne)
     (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
   simpa using h
end Growth
lemma zhe (A:Cover L) (ι:k →+* ℂ) :
   A.zab ι A.deg:=by
 refine Growth.zgE zvo ?_
 intro z hz M _ f h
 simpa [A.jN hz] using norm_sum_le_of_le Finset.univ (fun p _ => h p)
variable {Ω:Type} [NontriviallyNormedField Ω]
lemma zhl [IsAlgClosed Ω] [IsUltrametricDist Ω]
   (A:Cover L) (ι:k →+* Ω) :
   A.zab ι 1:=by
 refine Growth.zgE (zmN _) ?_
 intro z _ M hm f h
 rw [one_mul]
 exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun p _ => h p)
section zEl
open LaurentSeries
variable {K:Type} [Field K] {ρ:k →+* K} {σ:K →+* Ω}
omit [CharZero k] in
lemma zAm (z:Option K) (e:ℕ+) (f:k[X]) {b:ℝ}
   (h : ∀ i,‖(Polynomial.taylor (σ (z.getD 0)) (f.map (σ.comp ρ))).coeff i‖≤ b)
   (j:ℤ) :
   ‖σ ((L.subst ρ z e (algebraMap k[X] L.R f)).coeff j)‖≤ b:=by
 have hb:=(norm_nonneg _).trans (h 0)
 cases z with
 | none =>
   by_cases hj : ∃ n:ℕ,j = -(n:ℤ)* e
   · obtain ⟨n,rfl⟩:=hj
     rw [L.zhG]
     simpa using h n
   · rw [L.zkZ _ _ _ (not_exists.mp hj)]
     simpa
 | some z =>
   by_cases hj : ∃ n:ℕ,j= (n:ℤ)* e
   · obtain ⟨n,rfl⟩:=hj
     rw [L.zhH,← coeff_map,map_taylor,Polynomial.map_map]
     exact h n
   · rw [L.zla _ _ _ _ (not_exists.mp hj)]
     simpa
lemma zBR {x:K⸨X⸩} {j:ℤ} (h:zc x j) (m:ℕ) :
   (x^m).coeff (m*j)= x.coeff j ^ m:=by
 induction m with
 | zero => simp
 | succ m ih =>
   rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
     (h.pow m).znu h,ih,pow_succ]
lemma zs.zzi {z:Option K} {e:ℕ+} (h:A.zs ρ z e)
   {loss:ℝ} (hs:A.zab (σ.comp ρ) loss)
   {x:A} (hx:x∈ A.reg) {j:ℤ}
   (hj : ∀ p:A.Branch ρ z e,zc (p.val x) j)
   (p:A.Branch ρ z e) :
   ‖σ ((p.val x).coeff j)‖≤ A.zE (σ.comp ρ) (σ (z.getD 0)) 1 x:=by
 have:CharZero Ω:=charZero_of_injective_ringHom (σ.comp ρ).injective
 refine zkF
   (x:=fun q:A.Branch ρ z e => σ ((q.val x).coeff j)) (b:=loss)
   (jv ..) ?_ p
 intro m
 obtain ⟨F⟩:=A.jx
 have hb:=(hs.zjR hx (c:=σ (z.getD 0)) zero_lt_one (jv ..)).mp le_rfl m
 simp only [one_pow,mul_one] at hb
 have hb:=zAm (L:=L) z e _ hb (m*j)
 rw [F.zhh (A.reg.pow_mem hx m),Line.subst,
     h.qz.trace,HahnSeries.coeff_sum,map_sum] at hb
 simpa only [_root_.map_pow,zBR (hj _)] using hb
end zEl
section
variable {E:Type} [NormedField E]
structure qO (ι:k →+* Ω) (c:Ω) (r:ℝ)
   (τ:k →+* E) (z:E):Prop where
 pos:0 < r
 eval (f:k[X]) {M:ℝ} :
   ‖f.eval₂ τ z‖≤ M ↔
     ∀ i,‖(Polynomial.taylor c (f.map ι)).coeff i‖ * r^i≤ M
namespace qO
variable {ι:k →+* Ω} {c:Ω} {r:ℝ} {τ:k →+* E} {z:E}
omit [CharZero k] in
lemma standard [IsUltrametricDist Ω] {z:Ω} (hz:zF ι z) :
   qO ι 0 1 ι z where
 pos:=zero_lt_one
 eval f:=by simp [hz.zml]
omit [CharZero k] in
lemma zca [IsUltrametricDist E] {σ:Ω →+* E}
   (hσ : ∀ a,‖σ a‖ = ‖a‖) (hz:zF σ z)
   (c:Ω) {s:Ω} (hs:0 < ‖s‖) :
   qO ι c ‖s‖ (σ.comp ι) (σ c+ σ s* z) where
 pos:=hs
 eval f:=by
   have he:((Polynomial.taylor c (f.map ι)).comp (C s* X)).eval₂ σ z =
       f.eval₂ (σ.comp ι) (σ c+ σ s* z):=by
     rw [taylor_apply,eval₂_comp,eval₂_comp,eval₂_map]
     simp [add_comm]
   intro M
   rw [← he,hz.zml]
   simp only [comp_C_mul_X_coeff,hσ,norm_mul,norm_pow]
omit [CharZero k] in
lemma ne (h:qO ι c r τ z) {f:k[X]} (hf:f≠ 0) :
   f.eval₂ τ z≠ 0:=by
 intro he
 have hc:=(h.eval f).mp (show ‖_‖≤ 0 by simp [he])
 have:Polynomial.taylor c (f.map ι)= 0:=by
   ext i
   specialize hc i
   rw [← zero_mul (r^i),mul_le_mul_iff_left₀ (pow_pos h.pos i)] at hc
   simpa using hc
 exact hf (by simpa [taylor_eq_zero] using this)
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
lemma znq [IsUltrametricDist E] (h:qO ι c r τ z)
   {I:Type} [Fintype I] {p:I→ A.Fiber τ z} (hp:A.zi p)
   {x:A} (hx:x∈ A.reg) {M:ℝ} (hM:0≤ M) :
   A.zE ι c r x≤ M↔ ∀ i,‖(p i).val x‖≤ M:=by
 obtain ⟨F⟩:=A.jx
 rw [(A.zhl ι).zjR hx h.pos hM]
 simp_rw [← h.eval,hp.zeW F (A.reg.pow_mem hx _),_root_.map_pow]
 have:CharZero E:=charZero_of_injective_ringHom τ.injective
 constructor
 · exact fun ht => zkF hM ht
 · intro hm m
   rw [one_mul]
   refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM m) ?_
   intro i _
   rw [norm_pow]
   exact pow_le_pow_left₀ (norm_nonneg _) (hm i) m
lemma qA [IsAlgClosed E] [IsUltrametricDist E] (h:qO ι c r τ z)
   {x:A} (hx:x∈ A.reg) {M:ℝ} (hM:0≤ M) :
   A.zE ι c r x≤ M↔ ∀ p:A.Fiber τ z,‖p.val x‖≤ M :=
 h.znq (A.qz (h.ne L.ne)) hx hM
omit [CharZero k] in
lemma norm_const (h:qO ι c r τ z)
   (f:k[X]) {R:ℝ} (hr:r < R)
   (hd : ∀ w,‖w - c‖ < R→ f.eval₂ ι w≠ 0)
   {w:Ω} (hw : ‖w - c‖≤ r) :
   ‖f.eval₂ ι w‖ = ‖f.eval₂ τ z‖ := by
 simp_rw [← eval_map] at hd
 have hs:=IsAlgClosed.splits (f.map ι)
 rw [← eval_map,zoq hs hd (hw.trans_lt hr)]
 apply le_antisymm
 · simpa [taylor_coeff_zero] using (h.eval f).mp le_rfl 0
 · refine (h.eval f).mpr (zkG (zmN _) _ h.pos ?_)
   intro t ht
   rw [taylor_eval,zoq hs hd (by simpa using ht.trans hr)]
end qO
omit [CharZero k] in
lemma zdi {τ:k →+* E} (p:A.Pt τ)
   (f:k[X]) (n:ℕ) (x:A) :
   ‖p (f^n • x)‖ = ‖f.eval₂ τ (A.z p)‖^n * ‖p x‖ := by
 rw [Algebra.smul_def,_root_.map_mul,_root_.map_pow,_root_.map_pow,norm_mul,norm_pow,
   IsScalarTower.algebraMap_apply k[X] L.R A]
 congr 3
 exact L.jo (A.res p) f
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
lemma qO.zpI [IsAlgClosed E] [IsUltrametricDist E]
   {ι:k →+* Ω} {c:Ω} {r:ℝ} {τ:k →+* E} {z:E}
   (h:qO ι c r τ z)
   {R:ℝ} (hr:r < R)
   (hd : ∀ w,‖w - c‖ < R→ L.d.eval₂ ι w≠ 0)
   (x:A) {M:ℝ} (hM:0≤ M) :
   (∀ p:A.Pt ι,‖A.z p - c‖≤ r → ‖p x‖≤ M) ↔
     ∀ p:A.Fiber τ z,‖p.val x‖≤ M:=by
 obtain ⟨n,hn⟩:=zeG x
 have hn0:0 < ‖L.d.eval₂ τ z‖^n :=
   pow_pos (norm_pos_iff.mpr (h.ne L.ne)) n
 trans A.zE ι c r (L.d^n • x)≤ ‖L.d.eval₂ τ z‖^n* M
 · constructor
   · intro hm
     refine zbz (mul_nonneg hn0.le hM) (fun p hp => ?_)
     rw [zdi,h.norm_const L.d hr hd hp,mul_le_mul_iff_right₀ hn0]
     exact hm p hp
   · intro hm p hp
     have hb:=(zdz hn p hp).trans hm
     rwa [zdi,h.norm_const L.d hr hd hp,mul_le_mul_iff_right₀ hn0] at hb
 · rw [h.qA hn (mul_nonneg hn0.le hM)]
   refine forall_congr' fun p => ?_
   rw [zdi,p.property,mul_le_mul_iff_right₀ hn0]
lemma zCT {ι:k →+* Ω} {z:Ω} (hz:zF ι z)
   {x:A} (hx:x∈ A.reg) {M:ℝ} (hM:0≤ M) :
   A.qA ι x≤ M↔ ∀ p:A.Fiber ι z,‖p.val x‖≤ M :=
 (qO.standard hz).qA hx hM
end
end Ztv.ze.Cover
end
section
section
noncomputable section
namespace Ztv.zaD
open Module
def zbr (V:Type*) [Norm V]:Prop :=
 ∀ d:ℝ,0 < d → ∃ r > d,∀ x:V,‖x‖ < r → ‖x‖≤ d
variable {K V:Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
private lemma extend_one {P:Submodule K V} (ht:P≠ ⊤) (hc:IsClosed (P:Set V))
   (c:ℝ) (hc₁:1≤ c) (hd:c= 1→ zbr P) :
   ∃ y:V,y≠ 0∧ ∀ z∈ P,∀ a:K,
     max ‖a • y‖ ‖z‖≤ c * ‖a • y+ z‖ := by
 obtain ⟨x,hx⟩ : ∃ x:V,x ∉ P:=by
   by_contra! h
   exact ht (top_unique fun x _ => h x)
 let d:=Metric.infDist x (P:Set V)
 have hne:(P:Set V).Nonempty:=⟨_,P.zero_mem⟩
 have hpos:0 < d:=(Metric.infDist_pos_iff_notMem_closure hne).mp (by rw [hc.closure_eq];exact hx)
 obtain ⟨w,hwP,hw⟩ : ∃ w∈ P,dist x w≤ c* d:=by
   rcases hc₁.eq_or_lt with rfl | h
   · obtain ⟨r,hr,hr'⟩:=hd rfl d hpos
     obtain ⟨w,hwP,hw⟩:=(Metric.infDist_lt_iff hne).mp hr
     refine ⟨w,hwP,?_⟩
     rw [one_mul]
     by_contra! h
     obtain ⟨u,huP,hu⟩:=(Metric.infDist_lt_iff hne).mp h
     have hw':dist u w < r :=
       (IsUltrametricDist.dist_triangle_max u x w).trans_lt
         (max_lt (by rw [dist_comm];exact hu.trans hw) hw)
     have hs:dist u w≤ d:=by
       rw [dist_eq_norm] at hw' ⊢
       exact hr' ⟨_,P.sub_mem huP hwP⟩ hw'
     exact lt_irrefl _ ((IsUltrametricDist.dist_triangle_max x u w).trans_lt
       (max_lt hu (hs.trans_lt h)))
   · obtain ⟨w,hwP,hw⟩:=(Metric.infDist_lt_iff hne).mp (show d < c* d from lt_mul_of_one_lt_left hpos h)
     exact ⟨_,hwP,hw.le⟩
 refine ⟨x - w,sub_ne_zero.mpr (by rintro rfl;contradiction),?_⟩
 intro z hz a
 have hc₀:0≤ c:=zero_le_one.trans hc₁
 have hb : ‖a • (x - w)‖≤ c * ‖a • (x - w)+ z‖ := by
   rcases eq_or_ne a 0 with rfl | ha
   · simp only [zero_smul,norm_zero];exact mul_nonneg hc₀ (norm_nonneg _)
   rw [norm_smul,← dist_eq_norm,show a • (x - w)+ z= a • (x - (w - a⁻¹ • z)) by
        rw [← sub_add,smul_add,smul_inv_smul₀ ha],
       norm_smul,mul_left_comm c,← dist_eq_norm]
   exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
     (Metric.infDist_le_dist_of_mem (show _∈ (P:Set V) from P.sub_mem hwP (P.smul_mem _ hz))) hc₀))
     (norm_nonneg _)
 refine max_le hb ?_
 have h:=IsUltrametricDist.norm_add_le_max (-(a • (x - w))) (a • (x - w)+ z)
 rw [neg_add_cancel_left,norm_neg] at h
 exact h.trans (max_le hb (le_mul_of_one_le_left (norm_nonneg _) hc₁))
variable {ι:Type*} [Fintype ι]
def zam (K:Type*) [NontriviallyNormedField K] [NormedSpace K V] (e:ι→ V) (c:ℝ):Prop :=
 (∀ i,e i≠ 0)∧ ∀ (a:ι→ K) (i:ι),
   ‖a i • e i‖≤ c * ‖∑ j,a j • e j‖
variable {e:ι→ V} {c:ℝ}
omit [IsUltrametricDist V] in
lemma zam.linearIndependent (h:zam K e c):LinearIndependent K e:=by
 refine Fintype.linearIndependent_iff.mpr ?_
 intro a ha i
 simpa [ha,h.1] using h.2 a i
lemma zam.discrete (h:zam K e 1) (hd:zbr K) :
   zbr (Submodule.span K (Set.range e)):=by
 intro d hp
 have he i:0 < ‖e i‖ := norm_pos_iff.mpr (h.1 i)
 choose r hr hr' using fun i => hd _ (div_pos hp (he i))
 obtain ⟨y,hy,hy'⟩ : ∃ y > d,∀ i,y≤ r i * ‖e i‖ := by
   cases isEmpty_or_nonempty ι
   · exact ⟨d+ 1,lt_add_one d,isEmptyElim⟩
   · obtain ⟨i,hi⟩:=Finite.exists_min fun i => r i * ‖e i‖
     exact ⟨_,(div_lt_iff₀ (he i)).mp (hr i),hi⟩
 refine ⟨_,hy,?_⟩
 rintro ⟨x,hx⟩
 obtain ⟨a,rfl⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hx
 change ‖∑ i,a i • e i‖ < y → ‖∑ i,a i • e i‖≤ d
 intro hx'
 apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le
 intro i _
 have hbound:=h.2 a i
 rw [norm_smul,one_mul] at hbound
 rw [norm_smul,← le_div_iff₀ (he i)]
 apply hr'
 apply lt_of_mul_lt_mul_right _ (he i).le
 exact hbound.trans_lt (hx'.trans_le (hy' i))
lemma jx [CompleteSpace K] [FiniteDimensional K V] {n:ℕ} (hn:n≤ finrank K V)
   (hc:1≤ c) (hd:c= 1→ zbr K) :
   ∃ e:Fin n→ V,zam K e c:=by
 induction n generalizing c with
 | zero => exact ⟨0,isEmptyElim,fun _ => isEmptyElim⟩
 | succ n ih =>
   have hroot:=Real.one_le_sqrt.mpr hc
   have hmul:=Real.mul_self_sqrt (zero_le_one.trans hc)
   have hd' : √c= 1→ zbr K :=
     fun h => hd (by rw [← hmul,h,one_mul])
   obtain ⟨e,he⟩:=ih (Nat.le_of_succ_le hn) hroot hd'
   let P:=Submodule.span K (Set.range e)
   have ht:P≠ ⊤ := by
     have:finrank K P= n:=(finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _)
     intro h
     rw [h,finrank_top] at this
     omega
   have hdP : √c= 1→ zbr P:=by
     intro h
     rw [h] at he
     exact he.discrete (hd' h)
   obtain ⟨y,hy,hy'⟩:=extend_one ht P.closed_of_finiteDimensional _ hroot hdP
   refine ⟨Fin.cons y e,?_,?_⟩
   · intro i
     cases i using Fin.cases with
     | zero => simpa using hy
     | succ i => simpa using he.1 i
   · intro a i
     simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
     let b:=fun j:Fin n => a j.succ
     have hz:(∑ j,b j • e j)∈ P :=
       (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨b,rfl⟩
     obtain ⟨h1,h2⟩:=max_le_iff.mp (hy' _ hz (a 0))
     rw [← hmul,mul_assoc]
     cases i using Fin.cases with
     | zero =>
       rw [Fin.cons_zero]
       exact h1.trans (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hroot)
     | succ j =>
       rw [Fin.cons_succ]
       exact (he.2 b j).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
variable (K V)
lemma exists_basis [CompleteSpace K] [FiniteDimensional K V] (hc:1≤ c)
   (hd:c= 1→ zbr K) :
   ∃ e:Basis (Fin (finrank K V)) K V,zam K e c:=by
 obtain ⟨e,he⟩:=jx (K:=K) (V:=V) le_rfl hc hd
 have htop:=Submodule.eq_top_of_finrank_eq
   ((finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _))
 refine ⟨Basis.mk he.linearIndependent htop.ge,?_⟩
 rwa [Basis.coe_mk]
variable {K V} {b:Basis ι K V}
omit [IsUltrametricDist V] in
lemma zam.zpt (h:zam K b c) (v:V) (i:ι) :
   ‖b.repr v i‖ * ‖b i‖≤ c * ‖v‖ := by
 have hv:=h.2 (b.repr v) i
 rwa [norm_smul,b.sum_repr] at hv
end Ztv.zaD
end
end
end
section
section
noncomputable section
namespace Ztv.zaD
open Module
open scoped Classical
section Dual
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
 [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {ι:Type*} [Fintype ι]
variable [DecidableEq ι]
lemma zfx (b:Basis ι K L) (x:L) (i:ι) :
   b.repr x i= Algebra.trace K L (b.traceDual i* x):=by
 have h:=b.traceDual.traceDual_repr_apply x i
 rw [b.traceDual_traceDual] at h
 rw [mul_comm]
 exact h
variable {C:Type*} [Field C] [Algebra K C] [IsAlgClosed C]
lemma zvh (b:Basis ι K L) (τ σ:L →ₐ[K] C) :
   ∑ i,τ (b i)* σ (b.traceDual i)= if σ= τ then 1 else 0:=by
 apply sub_eq_zero.mp
 refine Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K L C)
   (fun g => (∑ i,τ (b i)* g (b.traceDual i)) - if g= τ then 1 else 0) ?_ σ
 ext x
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,smul_eq_mul,
   LinearMap.zero_apply,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
 calc
   _ = ∑ i,τ (b.repr x i • b i):=by
     simp only [Finset.sum_mul,mul_assoc]
     rw [Finset.sum_comm]
     apply Finset.sum_congr rfl
     intro i _
     simp only [← Finset.mul_sum,← map_mul,← trace_eq_sum_embeddings]
     rw [zfx,map_smul,Algebra.smul_def,mul_comm (τ _)]
   _ = _:=by rw [← map_sum,b.sum_repr];simp
lemma zlU (b:Basis ι K L) :
   ∑ i,b i* b.traceDual i= 1:=by
 let τ:L →ₐ[K] AlgebraicClosure K:=IsAlgClosed.lift
 apply (show Function.Injective τ from τ.injective)
 simp only [map_sum,map_mul,map_one,zvh,ite_true]
end Dual
section Gap
variable (K L:Type*) [Field K] [NormedField L] [Algebra K L]
def jd:ℝ :=
 sInf (norm '' {x | Algebra.trace K L x= 1})
private lemma zvV:BddBelow (norm '' {x | Algebra.trace K L x= 1}) :=
 ⟨0,by rintro _ ⟨x, -,rfl⟩;exact norm_nonneg _⟩
lemma zBz {x:L} (hx:Algebra.trace K L x= 1) :
   jd K L≤ ‖x‖ :=
 csInf_le (zvV K L) ⟨x,hx,rfl⟩
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
lemma zoT {r:ℝ} (h : ∀ x:L,Algebra.trace K L x= 1→ r≤ ‖x‖) :
   r≤ jd K L:=by
 obtain ⟨x,hx⟩:=Algebra.trace_surjective K L 1
 refine le_csInf ⟨‖x‖,x,hx,rfl⟩ ?_
 rintro _ ⟨y,hy,rfl⟩
 exact h y hy
lemma zie:0≤ jd K L :=
 zoT _ _ fun _ _ => norm_nonneg _
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end Gap
section Norm
variable (K L:Type*) [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
lemma zsc (x:L) :
   jd K L * ‖Algebra.trace K L x‖≤ ‖x‖ := by
 by_cases e:Algebra.trace K L x= 0
 · simp [e]
 rw [← le_div_iff₀ (norm_pos_iff.mpr e),div_eq_inv_mul,← norm_inv,← norm_smul]
 exact zBz _ _ (by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ e])
lemma zrB :
   jd K L * ‖(finrank K L:K)‖≤ 1:=by
 have h:=zsc K L (algebraMap K L 1)
 rwa [Algebra.trace_algebraMap,map_one,norm_one,nsmul_one] at h
variable {K L}
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] {b:Basis ι K L}
lemma zam.zmj {c:ℝ} (h:zam K b c) (hc:0 < c) (i:ι) :
   ‖b i‖ * ‖b.traceDual i‖≤ c* jd K L:=by
 rw [← div_le_iff₀' hc]
 apply zoT
 intro x hx
 rw [div_le_iff₀' hc,← le_div_iff₀ (norm_pos_iff.mpr (b.traceDual.ne_zero i))]
 have hy:=h.zpt (x / b.traceDual i) i
 rwa [zfx,mul_div_cancel₀ _ (b.traceDual.ne_zero i),hx,norm_one,one_mul,
   norm_div,← mul_div_assoc] at hy
variable (K L)
private lemma zBo {a b:ℝ} (h : ∀ c:ℝ,1 < c→ a≤ c* b):a≤ b:=by
 have he:a≤ 1* b:=by
   apply ge_of_tendsto (f:=fun c => c* b) (x:=nhdsWithin (1:ℝ) (Set.Ioi 1))
   · exact (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
   · exact Filter.eventually_of_mem self_mem_nhdsWithin h
 simpa using he
lemma zmH [CompleteSpace K] [IsUltrametricDist L]:1≤ jd K L:=by
 apply zBo
 intro c hc
 obtain ⟨e,he⟩:=exists_basis K L hc.le (by intro h;exact (hc.ne' h).elim)
 have hc₀:=zero_lt_one.trans hc
 rw [← norm_one (α:=L),← zlU e]
 apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
   (mul_nonneg hc₀.le (zie _ _))
 intro i _
 rw [norm_mul]
 exact he.zmj hc₀ i
end Norm

end Ztv.zaD
end
end
end
section
section
namespace Ztv.zaD
open Module PowerSeries
variable {K L:Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
 [FiniteDimensional K L] [Algebra.IsSeparable K L]
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma zsX (b:Basis ι K L) (x:L) (j:ι) :
   ∑ i,(b.repr (x* b i) j) • b.traceDual i= x* b.traceDual j:=by
 convert b.traceDual.sum_repr (x* b.traceDual j) using 1
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [zfx,zfx,b.traceDual_traceDual]
 congr 2
 ring
private lemma zCI (b:Basis ι K L) (D:L →+ L) (x:L) :
   D x =
     ∑ i,((D x* b i+ x* D (b i) - D (x* b i)) +
       ∑ j,(D ((b.repr (x* b i) j) • b j) - (b.repr (x* b i) j) • D (b j)))
       * b.traceDual i:=by
 simp_rw [Finset.sum_sub_distrib,← map_sum,b.sum_repr,
   ← add_sub_assoc,sub_add_cancel]
 simp_rw [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 simp_rw [mul_assoc,← Finset.mul_sum,zlU,mul_one]
 rw [eq_sub_iff_add_eq,add_right_inj]
 simp_rw [Finset.sum_mul]
 rw [Finset.sum_comm,Finset.mul_sum]
 refine Finset.sum_congr rfl fun j _ => ?_
 simp_rw [smul_mul_assoc,← mul_smul_comm _ (D (b j)),← Finset.mul_sum,
   zsX]
 ring
end
variable [CompleteSpace K] [IsUltrametricDist L]
open Filter Topology
lemma zwg (D:L →+ L) {M:ℝ} (hM:0≤ M)
   (d : ∀ x y,‖D x* y+ x* D y - D (x* y)‖≤ M* (‖x‖ * ‖y‖))
   (hd : ∀ a,‖D (algebraMap K L a)‖≤ M * ‖a‖)
   (x:L) :
   ‖D x‖≤ M * ‖x‖ * jd K L:=by
 have s (a:K) (y:L) : ‖D (a • y) - a • D y‖≤ M* (‖a‖ * ‖y‖):=by
   simp only [Algebra.smul_def]
   set z:=algebraMap K L a
   rw [show _ - z* D y =
       D z* y - (D z* y+ z* D y - D (z* y)) by ring]
   rw [sub_eq_add_neg]
   refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
   · rw [norm_mul,← mul_assoc]
     exact mul_le_mul_of_nonneg_right (hd a) (norm_nonneg _)
   · simpa only [norm_neg,z,norm_algebraMap'] using d z y
 rw [← one_mul (M* _),← one_mul (jd _ _)]
 refine ge_of_tendsto (show Tendsto (fun c => c* (M * ‖x‖)* (c* jd K L))
   (𝓝[>] (1:ℝ)) (𝓝 _) from
   (continuousWithinAt_id.mul continuousWithinAt_const).mul
     (continuousWithinAt_id.mul continuousWithinAt_const)) ?_
 filter_upwards [self_mem_nhdsWithin] with c (hc:1 < c)
 have hc0:0 < c:=zero_lt_one.trans hc
 obtain ⟨b,hb⟩:=exists_basis K L hc.le (fun e => (hc.ne' e).elim)
 have:=zie K L
 rw [zCI b D x]
 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
 rw [norm_mul]
 apply le_trans _ (mul_le_mul_of_nonneg_left (hb.zmj hc0 i) (by positivity))
 rw [← mul_assoc _ ‖b i‖]
 refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
 refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
 · rw [mul_assoc,mul_assoc]
   exact (d ..).trans (le_mul_of_one_le_left (by positivity) hc.le)
 · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
     (by positivity) (fun j _ => (s ..).trans ?_)
   rw [mul_left_comm c M,mul_assoc,mul_assoc,← norm_mul]
   exact mul_le_mul_of_nonneg_left (hb.zpt _ j) hM
lemma ztS (f:L →+* L⟦X⟧)
   (hf : ∀ x,constantCoeff (f x)= x)
   (hd : ∀ (n:ℕ) a,‖coeff n (f (algebraMap K L a))‖≤ ‖a‖)
   (n:ℕ) (x:L) :
   ‖coeff n (f x)‖≤ ‖x‖ * jd K L ^ (2* n - 1):=by
 have hG:=zmH K L
 set G:=jd K L
 have hGp:0≤ G:=zero_le_one.trans hG
 induction n using Nat.strong_induction_on generalizing x with
 | h n ih =>
   by_cases hn:n= 0
   · simp [hn,hf]
   rw [show 2*n-1= 2*n-2+1 by omega,pow_succ,← mul_assoc,mul_comm ‖x‖]
   let D:=(coeff (R:=L) n).toAddMonoidHom.comp f.toAddMonoidHom
   refine zwg D (by positivity) ?_
     (fun a => (hd n a).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hG))) x
   intro a b
   change ‖coeff n (f a)* b+ a* coeff n (f b) - coeff n (f (a*b))‖≤ _
   rw [norm_sub_rev,map_mul]
   have h:coeff n (f a* f b) - (coeff n (f a)* b+ a* coeff n (f b)) =
       coeff n ((f a - C a)* (f b - C b)):=by
     simp [mul_sub,sub_mul,coeff_C,hn]
     ring
   rw [h,coeff_mul]
   have hn0:0≤ G ^ (2*n-2)* (‖a‖ * ‖b‖):=by positivity
   refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn0 ?_
   rintro ⟨i,j⟩ hij
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
   change i+ j= n at hij
   by_cases hi:i= 0
   · simpa [hi,hf] using hn0
   by_cases hj:j= 0
   · simpa [hj,hf] using hn0
   simp only [map_sub,coeff_C,hi,hj,ite_false,sub_zero]
   rw [norm_mul]
   refine (mul_le_mul (ih i (by omega) a) (ih j (by omega) b)
     (norm_nonneg _) (by positivity)).trans ?_
   rw [mul_mul_mul_comm,← pow_add,
     show 2*i-1+(2*j-1)= 2*n-2 by omega,mul_comm]
lemma zDb (t:K →+* K⟦X⟧)
   (ht : ∀ x,constantCoeff (t x)= x)
   (hd : ∀ (n:ℕ) x,‖coeff n (t x)‖≤ ‖x‖)
   {g:ℕ} (hg:finrank K L ∣ g) :
   ∃ f:L →+* L⟦X⟧,(∀ x,constantCoeff (f x)= x) ∧
     (∀ a,f (algebraMap K L a)= map (algebraMap K L) (t a)) ∧
     (∀ (n:ℕ) x,‖coeff n (f x)‖ * (‖(g:L)‖ ^ 2)^n≤ ‖x‖):=by
 have:=Algebra.FormallyEtale.of_isSeparable K L
 obtain ⟨f,he,hf⟩:=ze.Taylor.exists_lift
   ((PowerSeries.map (algebraMap K L)).comp t) (.id L) (fun a => by
     rw [RingHom.comp_apply,← coeff_zero_eq_constantCoeff_apply,coeff_map,
       coeff_zero_eq_constantCoeff_apply,ht];rfl)
 refine ⟨f,hf,he,fun n x => ?_⟩
 have hb:=ztS (K:=K) f hf
   (by simpa only [he,RingHom.comp_apply,coeff_map,norm_algebraMap']) n x
 have hG:=zie K L
 have hg':jd K L * ‖(g:L)‖≤ 1:=by
   obtain ⟨m,rfl⟩:=hg
   rw [Nat.cast_mul,norm_mul,← mul_assoc]
   have hm:jd K L * ‖(finrank K L:L)‖≤ 1:=by
     simpa only [← map_natCast (algebraMap K L),norm_algebraMap'] using
       zrB K L
   exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
     (IsUltrametricDist.norm_natCast_le_one ..)
 have hb':=hb.trans (mul_le_mul_of_nonneg_left
   (pow_le_pow_right₀ (zmH K L) (Nat.sub_le _ _)) (norm_nonneg _))
 refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
 rw [← pow_mul,mul_assoc,← mul_pow]
 exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hg')
end Ztv.zaD
namespace Ztv.zF
open PowerSeries
open scoped Polynomial
variable {k K:Type*} [Field k] [NormedField K] [IsUltrametricDist K]
 {ι:k →+* K} {z:K}
private lemma zAH (hz:zF ι z) (p:k[X]) (n:ℕ) :
   ‖(Polynomial.taylor z (p.map ι)).coeff n‖≤ ‖p.eval₂ ι z‖ := by
 rw [Polynomial.taylor_coeff]
 refine Gauss.zfG (ι := .id K) hz.norm_eq_one.le _ fun i => ?_
 rw [RingHom.id_apply,Polynomial.hasseDeriv_coeff,Polynomial.coeff_map,norm_mul]
 exact (mul_le_of_le_one_left (norm_nonneg _)
   (IsUltrametricDist.norm_natCast_le_one ..)).trans (hz.zfv ..)
private lemma zCr (x y:K⟦X⟧) (hy:constantCoeff y≠ 0)
   (h : ∀ i,‖coeff i y‖≤ ‖constantCoeff y‖)
   {M:ℝ} (hM:0≤ M)
   (hx : ∀ i,‖coeff i (x* y)‖≤ M * ‖constantCoeff y‖) (i:ℕ) :
   ‖coeff i x‖≤ M:=by
 induction i using Nat.strong_induction_on with
 | h i ih =>
   rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy),← norm_mul,← coeff_mul_C]
   have he:x* C (constantCoeff y)= x* y+ x* (C (constantCoeff y) - y):=by ring
   rw [he,map_add]
   refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx i) ?_)
   rw [coeff_mul]
   have hb:0≤ M * ‖constantCoeff y‖ := by positivity
   refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb ?_
   rintro ⟨a,b⟩ hab
   have hn:a+ b= i:=Finset.HasAntidiagonal.mem_antidiagonal.mp hab
   by_cases h0:b= 0
   · simpa [h0] using hb
   rw [norm_mul]
   refine mul_le_mul (ih a (by omega)) ?_ (norm_nonneg _) hM
   simpa [coeff_C,h0] using h b
open scoped nonZeroDivisors
private lemma zCb (hz:zF ι z) :
   ∃ f:RatFunc k →+* K⟦X⟧,
     (∀ p:k[X],f (algebraMap _ _ p)= (Polynomial.taylor z (p.map ι):K[X])) ∧
     (∀ a,constantCoeff (f a)= hz.qH a) ∧
     (∀ a i,‖coeff i (f a)‖≤ ‖hz.qH a‖):=by
 let g:=Polynomial.coeToPowerSeries.ringHom.comp
   ((Polynomial.taylorAlgHom z).toRingHom.comp (Polynomial.mapRingHom ι))
 have hg (p:k[X]):constantCoeff (g p)= p.eval₂ ι z:=by
   rw [← coeff_zero_eq_constantCoeff_apply]
   change coeff 0 (Polynomial.taylor z (p.map ι):K⟦X⟧)= _
   rw [Polynomial.coeff_coe,Polynomial.taylor_coeff_zero,Polynomial.eval_map]
 have hu (p:k[X]⁰):IsUnit (g p):=by
   rw [isUnit_iff_constantCoeff,hg]
   exact ((map_ne_zero_iff _ hz.eval_injective).mpr (nonZeroDivisors.ne_zero p.prop)).isUnit
 let f:RatFunc k →+* K⟦X⟧ := IsLocalization.lift hu
 have hf (p:k[X]):f (algebraMap _ _ p)= g p:=IsLocalization.lift_eq _ _
 have he:constantCoeff.comp f= hz.qH:=by
   apply IsLocalization.ringHom_ext k[X]⁰
   exact RingHom.ext fun p => by simp [hf,hg]
 refine ⟨f,hf,DFunLike.congr_fun he,fun a => ?_⟩
 have hb (p:k[X]) (i:ℕ) : ‖coeff i (g p)‖≤ ‖constantCoeff (g p)‖ := by
   rw [hg]
   change ‖coeff i (Polynomial.taylor z (p.map ι):K⟦X⟧)‖≤ _
   rw [Polynomial.coeff_coe]
   exact zAH hz p i
 obtain ⟨⟨p,q⟩,h⟩:=IsLocalization.surj k[X]⁰ a
 refine zCr (f a) (g q) ((hu q).map _).ne_zero (hb q) (norm_nonneg _) (fun i => ?_)
 rw [← he,RingHom.comp_apply _ f,← norm_mul,← map_mul,← hf q,← map_mul,h,hf]
 exact hb p i
variable [CompleteSpace K]
open PowerSeries.WithPiTopology
omit [IsUltrametricDist K] in
private lemma zyV {σ:k →+* K} (hd:DenseRange σ)
   (f:k →+* K⟦X⟧) (hb : ∀ a i,‖coeff i (f a)‖≤ ‖σ a‖) :
   ∃ g:K →+* K⟦X⟧,Continuous g∧ ∀ a,g (σ a)= f a:=by
 let:=NormedField.induced k K σ σ.injective
 have hu:=(AddMonoidHomClass.isometry_of_norm σ (fun _ => rfl)).isUniformInducing
 have hc:UniformContinuous f:=by
   apply uniformContinuous_of_continuousAt_zero
   rw [ContinuousAt,map_zero,tendsto_iff_coeff_tendsto]
   intro i
   rw [map_zero]
   apply squeeze_zero_norm (fun a => hb a i)
   change Filter.Tendsto (fun a => ‖a‖) _ _
   simpa using (continuous_norm.tendsto (0:k))
 exact ⟨IsDenseInducing.extendRingHom hu hd hc,
   (uniformContinuous_uniformly_extend hu hd hc).continuous,
   (hu.isDenseInducing hd).extend_eq hc.continuous⟩
lemma zyU (hz:zF ι z) (hd:DenseRange hz.qH) :
   ∃ g:K →+* K⟦X⟧,(∀ a,constantCoeff (g a)= a) ∧
     (∀ n a,‖coeff n (g a)‖≤ ‖a‖) ∧
     (∀ c,g (ι c)= C (ι c))∧ g z= C z+ X:=by
 obtain ⟨f,hp,hf,hb⟩:=zCb hz
 obtain ⟨g,hc,hg⟩:=zyV hd f hb
 have hp' (p:k[X]) :
     g (p.eval₂ ι z)= (Polynomial.taylor z (p.map ι):K[X]):=by
   rw [← hz.zhs,hg,hp]
 refine ⟨g,fun a => hd.induction_on a ?_ ?_,fun n a => hd.induction_on a ?_ ?_,
   fun c => by simpa using hp' (Polynomial.C c),
   by simpa [add_comm] using hp' Polynomial.X⟩
 · exact isClosed_eq ((continuous_constantCoeff _).comp hc) continuous_id
 · intro a
   rw [hg,hf]
 · exact isClosed_le ((continuous_coeff _ n).comp hc).norm continuous_norm
 · intro a
   rw [hg]
   exact hb a n
end Ztv.zF
end
end
section
section
noncomputable section
universe u
namespace Ztv.Gauss
open Topology UniformSpace
variable {k:Type u} [Field k]
lemma zhx (v:AbsoluteValue k ℝ) (hv:IsNonarchimedean v)
   (hnt : ∃ a,1 < v a) :
   ∃ (K:Type u) (_:NontriviallyNormedField K) (_:IsUltrametricDist K)
     (_:CompleteSpace K) (ι:k →+* K),(∀ a,‖ι a‖ = v a)∧ DenseRange ι:=by
 let:=v.toNormedField
 have:IsUltrametricDist k :=
   IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv
 let:NontriviallyNormedField (Completion k) :=
   { non_trivial:=by
       obtain ⟨a,ha⟩:=hnt
       exact ⟨a,by rwa [Completion.norm_coe]⟩}
 exact ⟨Completion k,inferInstance,IsUltrametricDist.of_normedAlgebra k,
   inferInstance,algebraMap _ _,Completion.norm_coe,Completion.denseRange_coe⟩
abbrev normedAlgebra {K L:Type*} [NormedField K] [NormedField L]
   (j:K →+* L) (hj : ∀ a,‖j a‖ = ‖a‖):NormedAlgebra K L :=
 letI:=j.toAlgebra
 { norm_smul_le:=fun a x ↦ le_of_eq (by
     change ‖j a* x‖ = _
     rw [norm_mul,hj])}
lemma zmZ (K:Type u) [NontriviallyNormedField K] [CharZero K]
   [IsUltrametricDist K] [CompleteSpace K] :
   ∃ (Ω:Type u) (_:NontriviallyNormedField Ω) (_:IsUltrametricDist Ω)
     (_:CompleteSpace Ω) (_:IsAlgClosed Ω) (_:NormedAlgebra K Ω),
     Dense {x:Ω | IsAlgebraic K x}:=by
 let A:=AlgebraicClosure K
 let:=spectralNorm.normedField K A
 let:=spectralNorm.normedAlgebra K A
 have:=IsUltrametricDist.of_normedAlgebra K (L:=A)
 have hnt : ∃ a:A,1 < ‖a‖ := by
   obtain ⟨a,ha⟩:=NontriviallyNormedField.non_trivial (α:=K)
   exact ⟨algebraMap K A a,by rwa [norm_algebraMap']⟩
 obtain ⟨Ω,n,ult,cp,j,hj,hd⟩:=zhx
   (NormedField.toAbsoluteValue A) IsUltrametricDist.norm_add_le_max hnt
 change ∀ a,‖j a‖ = ‖a‖ at hj
 let:=normedAlgebra (j.comp (algebraMap K A))
   (fun a ↦ (hj _).trans (norm_algebraMap' A a))
 let:=j.toAlgebra
 have:=(RingHom.charZero_iff (algebraMap K Ω).injective).mp inferInstance
 refine ⟨Ω,n,ult,cp,IsAlgClosed.of_denseRange (K:=A) hd,inferInstance,Dense.mono ?_ hd⟩
 rintro _ ⟨a,rfl⟩
 exact (Algebra.IsAlgebraic.isAlgebraic (R:=K) a).algHom
   ({ j with commutes':=fun _ ↦ rfl}:A →ₐ[K] Ω)
lemma zrE [CharZero k] (v:AbsoluteValue k ℝ) (hv:IsNonarchimedean v)
   (hnt : ∃ a,1 < v a) :
   ∃ (Ω:Type u) (_:NontriviallyNormedField Ω) (_:IsUltrametricDist Ω)
     (_:CompleteSpace Ω) (_:IsAlgClosed Ω) (ι:k →+* Ω),∀ a,‖ι a‖ = v a:=by
 obtain ⟨K,_,_,_,j,hj,_⟩:=zhx v hv hnt
 have:=(RingHom.charZero_iff j.injective).mp inferInstance
 obtain ⟨Ω,n,ult,cp,ac,alg,_⟩:=zmZ K
 exact ⟨Ω,n,ult,cp,ac,(algebraMap K Ω).comp j,
   fun a ↦ (norm_algebraMap' Ω _).trans (hj a)⟩
variable (v:AbsoluteValue k ℝ) (hv:IsNonarchimedean v)
lemma zuf (hnt : ∃ a,1 < v a) : ∃ f,1 < zai v hv f:=by
 obtain ⟨a,ha⟩:=hnt
 exact ⟨RatFunc.C a,by rwa [zdO]⟩
include hv in
lemma zte (hnt : ∃ a,1 < v a) :
   ∃ (K:Type u) (_:NontriviallyNormedField K) (_:IsUltrametricDist K)
     (_:CompleteSpace K) (ι:k →+* K) (x:K) (hx:zF ι x),
     (∀ a,‖ι a‖ = v a)∧ DenseRange hx.qH:=by
 obtain ⟨K,n,ult,cp,j,hj,hd⟩:=zhx
   (zai v hv) (zmk v hv) (zuf v hv hnt)
 refine ⟨K,n,ult,cp,_,_,zF.zCp v hv j hj,
   fun a ↦ (hj _).trans (zdO v hv a),?_⟩
 rwa [zF.zBZ]
open Polynomial in
include hv in
lemma zya {r:ℝ} (hr:0 < r) :
   ∃ w:AbsoluteValue (RatFunc k) ℝ,IsNonarchimedean w ∧
     (∀ a,w (RatFunc.C a)= v a)∧ w RatFunc.X= r:=by
 let:=gaussNorm_isAbsoluteValue hv hr
 let g:=IsAbsoluteValue.toAbsoluteValue (gaussNorm v r)
 have hg:IsNonarchimedean g:=isNonarchimedean_gaussNorm v hv hr.le
 refine ⟨zgy g hg (RatFunc k),zia g hg (RatFunc k),fun a ↦ ?_,?_⟩
 · rw [← RatFunc.algebraMap_C,zeR]
   exact gaussNorm_C v r a
 · rw [← RatFunc.algebraMap_X,zeR]
   change gaussNorm v r X= r
   rw [← monomial_one_one_eq_X,gaussNorm_monomial]
   simp
include hv in
lemma zmb [CharZero k] :
   ∃ (Ω:Type u) (_:NontriviallyNormedField Ω) (_:IsUltrametricDist Ω)
     (_:CompleteSpace Ω) (_:IsAlgClosed Ω) (ι:k →+* Ω),∀ a,‖ι a‖ = v a:=by
 obtain ⟨w,hw,he,hx⟩:=zya v hv zero_lt_two
 obtain ⟨Ω,n,ult,cp,ac,j,hj⟩:=zrE w hw
   ⟨RatFunc.X,one_lt_two.trans_eq hx.symm⟩
 exact ⟨Ω,n,ult,cp,ac,j.comp RatFunc.C,fun a ↦ (hj _).trans (he a)⟩
end Ztv.Gauss
namespace Ztv.zF
variable {k K Ω:Type*} [Field k] [NormedField K] [NormedField Ω]
variable {ι:k →+* K} {x:K} {j:k →+* Ω} {y:Ω}
variable (hx:zF ι x) (hd:DenseRange hx.qH)
variable [IsUltrametricDist K] [IsUltrametricDist Ω] [CompleteSpace Ω]
end Ztv.zF
namespace Ztv.Gauss
variable {L:Type*} [Field L]
private structure zCC (s:Set (L × ℝ)) (x y:L) (a b:ℝ):Prop where
 unique:x= y→ a= b
 nonneg:0≤ a
 zero:a= 0↔ x= 0
 neg:(-x,a)∈ s
 inv:(x⁻¹,a⁻¹)∈ s
 mul:(x* y,a* b)∈ s
 add : ∃ c≤ max a b,(x+ y,c)∈ s
private structure jU (s:Set (L × ℝ)):Prop where
 zero:(0,0)∈ s
 one:(1,1)∈ s
 step {x y:L} {a b:ℝ}:(x,a)∈ s→ (y,b)∈ s→ zCC s x y a b
private lemma znD {K:Type*} [Field K] (j:K →+* L)
   (v:AbsoluteValue K ℝ) (hv:IsNonarchimedean v) :
   jU (Set.range fun x ↦ (j x,v x)):=by
 refine ⟨⟨0,by simp⟩,⟨1,by simp⟩,?_⟩
 rintro _ _ _ _ ⟨x,h⟩ ⟨y,h'⟩
 cases h;cases h'
 exact ⟨fun e ↦ congrArg v (j.injective e),v.nonneg x,by simp,
   ⟨-x,by simp⟩,⟨x⁻¹,by simp⟩,⟨x* y,by simp⟩,_,hv x y,x+ y,by simp⟩
private lemma jU.maximal {s:Set (L × ℝ)} (h:jU s) :
   ∃ t,s⊆ t∧ Maximal jU t:=by
 refine zorn_subset_nonempty {t | jU t} ?_ s h
 rintro C hC hch ⟨u,hu⟩
 change ∀ ⦃t⦄,t∈ C→ jU t at hC
 refine ⟨⋃₀ C,⟨⟨u,hu,(hC hu).zero⟩,⟨u,hu,(hC hu).one⟩,?_⟩,
   fun _ ht ↦ Set.subset_sUnion_of_mem ht⟩
 rintro x y a b ⟨r,hr,hx⟩ ⟨r',hr',hy⟩
 obtain ⟨t,ht,hrt,hr't⟩:=hch.directedOn r hr r' hr'
 obtain ⟨he,hn,hz,hn',hi,hm,c,hc,hp⟩:=(hC ht).step (hrt hx) (hr't hy)
 exact ⟨he,hn,hz,⟨t,ht,hn'⟩,⟨t,ht,hi⟩,⟨t,ht,hm⟩,c,hc,t,ht,hp⟩
private lemma jU.range {s:Set (L × ℝ)} (h:jU s) :
   ∃ (K:Subfield L) (v:AbsoluteValue K ℝ),
     IsNonarchimedean v∧ s= Set.range (fun x:K ↦ ((x:L),v x)):=by
 let K:Subfield L:={
   carrier:={x | ∃ a,(x,a)∈ s}
   zero_mem':=⟨_,h.zero⟩
   one_mem':=⟨_,h.one⟩
   mul_mem':=by rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩;exact ⟨_,(h.step hx hy).mul⟩
   neg_mem':=by rintro _ ⟨_,hx⟩;exact ⟨_,(h.step hx hx).neg⟩
   inv_mem':=by rintro _ ⟨_,hx⟩;exact ⟨_,(h.step hx hx).inv⟩
   add_mem':=by
     rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩
     obtain ⟨c,_,hc⟩:=(h.step hx hy).add
     exact ⟨c,hc⟩}
 choose f hf using show ∀ x:K,∃ a,((x:L),a)∈ s from fun x ↦ x.2
 have st (x y:K):=h.step (hf x) (hf y)
 have he (x:K) {a:ℝ} (ha:((x:L),a)∈ s):f x= a :=
   (h.step (hf x) ha).unique rfl
 have hn (x:K):=(st x x).nonneg
 have hadd:IsNonarchimedean f:=by
   intro x y
   obtain ⟨c,hc,hp⟩:=(st x y).add
   rwa [he (x+ y) hp]
 let v:AbsoluteValue K ℝ:={
   toFun:=f
   map_mul' x y:=he _ (st x y).mul
   nonneg':=hn
   eq_zero' x:=by simpa using (st x x).zero
   add_le' x y:=(hadd x y).trans (max_le_add_of_nonneg (hn x) (hn y))}
 refine ⟨K,v,hadd,Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr hf)⟩
 rintro ⟨x,a⟩ ha
 exact ⟨⟨x,a,ha⟩,Prod.ext rfl (he _ ha)⟩
open Polynomial in
private lemma jU.isAlgebraic (K:Subfield L) (v:AbsoluteValue K ℝ)
   (hv:IsNonarchimedean v)
   (hmax:Maximal jU (Set.range fun x:K ↦ ((x:L),v x))) :
   Algebra.IsAlgebraic K L:=by
 constructor
 intro x
 by_contra hx
 have hinj:Function.Injective (aeval x:K[X] →ₐ[K] L).toRingHom :=
   transcendental_iff_injective.mp hx
 let j:RatFunc K →+* L:=IsFractionRing.lift hinj
 have he (p:K[X]):j (algebraMap _ _ p)= aeval x p :=
   IsFractionRing.lift_algebraMap hinj p
 have hs:Set.range (fun y:K ↦ ((y:L),v y)) ⊆
     Set.range (fun f ↦ (j f,zai v hv f)):=by
   rintro _ ⟨y,rfl⟩
   refine ⟨RatFunc.C y,?_⟩
   dsimp only
   rw [zdO,← RatFunc.algebraMap_C,he,aeval_C]
   rfl
 obtain ⟨y,hy⟩:=hmax.2 (znD j _ (zmk v hv)) hs
   (Set.mem_range_self RatFunc.X)
 have hyx:(y:L)= j RatFunc.X:=congrArg Prod.fst hy
 rw [← RatFunc.algebraMap_X,he,aeval_X] at hyx
 exact hx (hyx ▸ isAlgebraic_algebraMap y)
lemma ztv {R:Type*} [CommRing R] (i:R →+* L)
   (hi:Function.Injective i) (v:AbsoluteValue R ℝ) (hv:IsNonarchimedean v)
   [CharZero L] :
   ∃ w:AbsoluteValue L ℝ,IsNonarchimedean w∧ ∀ a,w (i a)= v a:=by
 have:IsDomain R:=hi.isDomain i
 let F:=FractionRing R
 obtain ⟨s,hs,hmax⟩:=(znD (IsFractionRing.lift hi) _ (zia v hv F)).maximal
 obtain ⟨K,u,hu,rfl⟩:=hmax.1.range
 have:=jU.isAlgebraic K u hu hmax
 obtain ⟨Ω,_,_,_,_,j,hj⟩:=zmb u hu
 let:=j.toAlgebra
 let J:L →ₐ[K] Ω:=IsAlgClosed.lift
 refine ⟨zes J.toRingHom,zib,fun a ↦ ?_⟩
 change ‖J (i a)‖ = v a
 obtain ⟨x,hx⟩:=hs (Set.mem_range_self (algebraMap R F a))
 dsimp only at hx
 rw [IsFractionRing.lift_algebraMap,zeR] at hx
 obtain ⟨hxa,huv⟩:=Prod.mk.inj hx
 rw [← show algebraMap K L x= i a from hxa,J.commutes]
 exact (hj x).trans huv
end Ztv.Gauss
namespace Ztv.zF
open Polynomial Topology
variable {k Ω:Type*} [Field k] [NormedField Ω] {ι:k →+* Ω} {x:Ω}
variable (hx:zF ι x)
def zdH:Subfield Ω :=
 hx.qH.fieldRange.topologicalClosure
lemma zxA {a:Ω} :
   a∈ hx.zdH↔ a∈ closure (Set.range hx.qH):=Iff.rfl
lemma ztF:IsClosed (hx.zdH:Set Ω) :=
 Subfield.isClosed_topologicalClosure _
instance [CompleteSpace Ω]:CompleteSpace hx.zdH :=
 hx.ztF.completeSpace_coe
lemma zAZ (f:RatFunc k):hx.qH f∈ hx.zdH :=
 hx.zxA.mpr (subset_closure (Set.mem_range_self _))
def zBX:RatFunc k →+* hx.zdH :=
 hx.qH.codRestrict _ hx.zAZ
@[simp] lemma zGR (f:RatFunc k):(hx.zBX f:Ω)= hx.qH f:=rfl
variable [IsUltrametricDist Ω]
variable {n:ℕ} (hn:0 < n)
open IntermediateField
end Ztv.zF
end
end
end
section
section
noncomputable section
namespace Ztv
universe u
open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries
variable {k:Type u} [Field k]
def zj (v:AbsoluteValue k ℝ) (s:k⸨X⸩):Prop :=
 ∃ R,∀ i,v (s.coeff i)≤ R
def zX (v:AbsoluteValue k ℝ) (s:k⸨X⸩):ℝ :=
 ⨆ i,v (s.coeff i)
variable {v:AbsoluteValue k ℝ} {s t:k⸨X⸩}
lemma zuS :
   zj v s↔ BddAbove (Set.range fun i ↦ v (s.coeff i)) :=
 by simp [zj,BddAbove,upperBounds,Set.Nonempty]
lemma zj.le (h:zj v s) (i:ℤ) :
   v (s.coeff i)≤ zX v s :=
 le_ciSup (zuS.mp h) i
lemma zj.nonneg (h:zj v s):0≤ zX v s :=
 (v.nonneg _).trans (h.le 0)
lemma zj.norm_le_iff (h:zj v s) {R:ℝ} :
   zX v s≤ R↔ ∀ i,v (s.coeff i)≤ R :=
 ⟨fun hR i ↦ (h.le i).trans hR,ciSup_le⟩
namespace Gauss
variable (v)
lemma zpS (i j:ℤ) (a:k) :
   v ((single i a).coeff j)≤ v a:=by
 rw [coeff_single]
 split
 · exact le_rfl
 · rw [map_zero]
   exact v.nonneg _
end Gauss
namespace zj
variable (v)
lemma single (i:ℤ) (a:k):zj v (HahnSeries.single i a) :=
 ⟨_,fun j ↦ Gauss.zpS v i j a⟩
lemma C (a:k):zj v (HahnSeries.C a):=single v 0 a
lemma algebraMap (a:k):zj v (algebraMap k k⸨X⸩ a):=C v a
end zj
@[simp] lemma zuT (i:ℤ) (a:k) :
   zX v (single i a)= v a:=by
 refine le_antisymm (ciSup_le fun j ↦ Gauss.zpS v i j a) ?_
 simpa using (zj.single v i a).le i
@[simp] lemma zwy:zX v 0= 0:=by simp [zX]
lemma zj.norm_zero_iff (h:zj v s) :
   zX v s= 0↔ s= 0:=by
 constructor
 · intro hz
   ext i
   exact v.eq_zero.mp (le_antisymm ((h.le i).trans_eq hz) (v.nonneg _))
 · rintro rfl;exact zwy
lemma zke (n:ℤ) :
   zj v (single n 1* s)↔ zj v s:=by
 simp only [zj,coeff_single_mul,one_mul]
 exact exists_congr fun _ ↦
   ⟨fun h i ↦ by simpa only [add_sub_cancel_right] using h (i+ n),fun h i ↦ h _⟩
lemma zhc (n:ℤ) :
   zX v (single n 1* s)= zX v s:=by
 simp only [zX,coeff_single_mul,one_mul]
 exact (Equiv.subRight n).surjective.iSup_comp (fun i ↦ v (s.coeff i))
lemma zci (f:k⟦X⟧) {R:ℝ} :
   (∀ i:ℤ,v ((f:k⸨X⸩).coeff i)≤ R)↔ ∀ n,v (PowerSeries.coeff n f)≤ R:=by
 constructor
 · intro h n
   simpa only [LaurentSeries.coeff_coe_powerSeries] using h n
 · intro h i
   rw [PowerSeries.coeff_coe]
   split
   · rw [map_zero];exact (v.nonneg _).trans (h 0)
   · exact h _
lemma zhb (f:k⟦X⟧) :
   zj v (f:k⸨X⸩)↔ ∃ R,∀ n,v (PowerSeries.coeff n f)≤ R :=
 exists_congr fun _ ↦ zci f
lemma zj.norm_coe (f:k⟦X⟧) (h:zj v (f:k⸨X⸩)) :
   zX v (f:k⸨X⸩)= PowerSeries.gaussNorm v 1 f:=by
 simp only [PowerSeries.gaussNorm_eq,one_pow,mul_one]
 have hb:BddAbove (Set.range fun n ↦ v (PowerSeries.coeff n f)):=by
   obtain ⟨R,hR⟩:=(zhb f).mp h
   exact ⟨R,Set.forall_mem_range.mpr hR⟩
 exact eq_of_forall_ge_iff fun _ ↦ by rw [h.norm_le_iff,ciSup_le_iff hb,zci]
namespace Gauss
lemma zBG (hv:IsNonarchimedean v) {ι:Type*} (s:Finset ι) (f:ι→ k)
   {R:ℝ} (hR:0≤ R) (h : ∀ i∈ s,v (f i)≤ R) :
   v (∑ i∈ s,f i)≤ R:=by
 rcases s.eq_empty_or_nonempty with rfl | hs
 · simpa
 · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma znY (hv:IsNonarchimedean v) {R S:ℝ}
   (h : ∀ i,v (s.coeff i)≤ R) (g : ∀ i,v (t.coeff i)≤ S) (i:ℤ) :
   v ((s* t).coeff i)≤ R* S:=by
 have hR:=(v.nonneg _).trans (h 0)
 rw [HahnSeries.coeff_mul]
 apply zBG hv _ _ (mul_nonneg hR ((v.nonneg _).trans (g 0)))
 intro j _
 rw [map_mul]
 exact mul_le_mul (h _) (g _) (v.nonneg _) hR
end Gauss
namespace zj
lemma add (h:zj v s) (g:zj v t) :
   zj v (s+ t) :=
 ⟨zX v s+ zX v t,
   fun i ↦ by rw [coeff_add];exact (v.add_le _ _).trans (add_le_add (h.le i) (g.le i))⟩
lemma mul (h:zj v s) (g:zj v t) (hv:IsNonarchimedean v) :
   zj v (s* t) :=
 ⟨_,Gauss.znY hv h.le g.le⟩
lemma norm_add (h:zj v s) (g:zj v t) (hv:IsNonarchimedean v) :
   zX v (s+ t)≤ max (zX v s) (zX v t):=by
 refine ciSup_le fun i ↦ ?_
 rw [coeff_add]
 exact (hv _ _).trans (max_le_max (h.le i) (g.le i))
end zj
namespace Gauss
open PowerSeries Filter Topology
variable {f g:k⟦X⟧} {R S T:ℝ}
private lemma znR (hf : ∀ n,v (PowerSeries.coeff n f)≤ R) (n:ℕ) :
   Polynomial.gaussNorm v 1 (trunc n f)≤ R:=by
 refine (zdm v).mpr fun i ↦ ?_
 rw [coeff_trunc]
 split
 · exact hf _
 · rw [map_zero];exact (v.nonneg _).trans (hf i)
lemma zvL (hv:IsNonarchimedean v)
   (hf : ∀ n,v (PowerSeries.coeff n f)≤ R) (hg : ∀ n,v (PowerSeries.coeff n g)≤ S)
   (h : ∀ n,v (PowerSeries.coeff n (f* g))≤ T) (i j:ℕ) :
   v (PowerSeries.coeff i f)* v (PowerSeries.coeff j g)≤ T:=by
 suffices ∀ r:ℝ,0 < r→ r < 1 →
     v (PowerSeries.coeff i f)* r ^ i* (v (PowerSeries.coeff j g)* r ^ j)≤ T by
   have idt:Tendsto (fun r:ℝ ↦ r) (𝓝[<] 1) (𝓝 1):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
   simpa only [one_pow,mul_one] using le_of_tendsto
     (((idt.pow i).const_mul _).mul ((idt.pow j).const_mul _))
     ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).mono (fun r hr ↦ this r hr.1 hr.2))
 intro r hr hr1
 have hT:=(v.nonneg _).trans (h 0)
 have hR:=(v.nonneg _).trans (hf 0)
 have hRS:=mul_nonneg hR ((v.nonneg _).trans (hg 0))
 have ht:Tendsto (fun n:ℕ ↦ max T (R* S* r ^ n)) atTop (𝓝 T):=by
   simpa only [mul_zero,max_eq_left hT] using
     (tendsto_const_nhds (x:=T)).max
       ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (R* S))
 apply ge_of_tendsto ht
 filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j] with n hi hj
 have hf':=(trunc n f).le_gaussNorm v hr.le i
 have hg':=(trunc n g).le_gaussNorm v hr.le j
 rw [coeff_trunc,if_pos hi] at hf'
 rw [coeff_trunc,if_pos hj] at hg'
 apply le_trans (mul_le_mul hf' hg'
   (mul_nonneg (v.nonneg _) (pow_nonneg hr.le _)) (Polynomial.gaussNorm_nonneg _ _ hr.le))
 rw [← Polynomial.gaussNorm_mul hv hr]
 obtain ⟨d,hd⟩:=(trunc n f* trunc n g).exists_eq_gaussNorm v r
 rw [hd]
 rcases lt_or_ge d n with hlo | hhi
 · apply le_max_of_le_left
   rw [← Polynomial.coeff_coe,Polynomial.coe_mul,
     ← coeff_mul_eq_coeff_trunc_mul_trunc _ _ hlo]
   exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hr.le hr1.le)).trans (h d)
 · apply le_max_of_le_right
   refine mul_le_mul ((zdm v).mp ?_ d)
     (pow_le_pow_of_le_one hr.le hr1.le hhi) (pow_nonneg hr.le _) hRS
   rw [Polynomial.gaussNorm_mul hv zero_lt_one]
   exact mul_le_mul (znR hf _) (znR hg _)
     (Polynomial.gaussNorm_nonneg _ _ zero_le_one) hR
private lemma zCi (hv:IsNonarchimedean v)
   (hf:zj v (f:k⸨X⸩)) (hg:zj v (g:k⸨X⸩)) :
   zX v (f:k⸨X⸩)* zX v (g:k⸨X⸩) ≤
     zX v ((f:k⸨X⸩)* (g:k⸨X⸩)):=by
 have h:=(hf.mul hg hv).le
 rw [← PowerSeries.coe_mul] at h ⊢
 have hfg:=(zci _).mp h
 have hf':=(zci _).mp hf.le
 have hg':=(zci _).mp hg.le
 rw [hg.norm_coe,PowerSeries.gaussNorm_eq]
 simp only [one_pow,mul_one]
 rw [Real.mul_iSup_of_nonneg hf.nonneg]
 refine ciSup_le fun j ↦ ?_
 rw [hf.norm_coe,PowerSeries.gaussNorm_eq]
 simp only [one_pow,mul_one]
 rw [Real.iSup_mul_of_nonneg (v.nonneg _)]
 exact ciSup_le fun i ↦ zvL hv hf' hg' hfg i j
end Gauss
lemma zj.norm_mul (h:zj v s) (g:zj v t)
   (hv:IsNonarchimedean v) :
   zX v (s* t)= zX v s* zX v t:=by
 refine le_antisymm (ciSup_le (Gauss.znY hv h.le g.le)) ?_
 obtain ⟨a,ha⟩:=(LaurentSeries.jm s).zkQ
 obtain ⟨b,hb⟩:=(LaurentSeries.jm t).zkQ
 rw [← ha,zke] at h
 rw [← hb,zke] at g
 rw [← ha,← hb,zhc,zhc,
   mul_mul_mul_comm,single_mul_single,mul_one,zhc]
 exact Gauss.zCi hv h g
namespace Gauss
variable (v) (hv:IsNonarchimedean v)
def zmS:Subalgebra k k⸨X⸩ where
 carrier:={s | zj v s}
 algebraMap_mem':=zj.algebraMap v
 add_mem':=zj.add
 mul_mem' h g:=zj.mul h g hv
def zBN:AbsoluteValue (zmS v hv) ℝ where
 toFun s:=zX v s
 map_mul' s t:=zj.norm_mul s.prop t.prop hv
 nonneg' s:=zj.nonneg s.prop
 eq_zero' s:=(zj.norm_zero_iff s.prop).trans
   (show (s:k⸨X⸩)= 0↔ s= 0 by simp)
 add_le' s t:=(zj.norm_add s.prop t.prop hv).trans
   (max_le_add_of_nonneg (zj.nonneg s.prop) (zj.nonneg t.prop))
lemma zuC:IsNonarchimedean (zBN v hv) :=
 fun s t ↦ zj.norm_add s.prop t.prop hv
end Gauss
variable {Ω:Type*} [NormedField Ω]
def zaa (v:AbsoluteValue k ℝ) (σ:k⸨X⸩ →+* Ω):Prop :=
 ∀ ⦃s⦄,zj v s → ‖σ s‖ = zX v s
lemma Gauss.zxZ [CharZero k] (v:AbsoluteValue k ℝ)
   (hv:IsNonarchimedean v) :
   ∃ (Ω:Type u) (_:NontriviallyNormedField Ω) (_:IsUltrametricDist Ω)
     (_:CompleteSpace Ω) (_:IsAlgClosed Ω) (σ:k⸨X⸩ →+* Ω),
     zaa v σ:=by
 obtain ⟨w,hw,he⟩:=Gauss.ztv (Gauss.zmS v hv).val.toRingHom
   Subtype.val_injective _ (Gauss.zuC v hv)
 obtain ⟨Ω,n,u,c,a,σ,hσ⟩:=Gauss.zmb w hw
 exact ⟨Ω,n,u,c,a,σ,fun s hs ↦ (hσ s).trans (he ⟨s,hs⟩)⟩
lemma Gauss.laurent_X :
   algebraMap k[X] k⸨X⸩ Polynomial.X= single 1 1:=by
 change ofPowerSeries ℤ k ((Polynomial.X:k[X]):k⟦X⟧)= _
 rw [Polynomial.coe_X,PowerSeries.coe_X]
lemma Gauss.zwE {R:Type*} [CommSemiring R]
   (σ:k⸨X⸩ →+* R) (p:k[X]) :
   σ (algebraMap k[X] k⸨X⸩ p) =
     p.eval₂ (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)):=by
 suffices σ.comp (algebraMap k[X] k⸨X⸩) =
   Polynomial.eval₂RingHom (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1))
   from DFunLike.congr_fun this p
 apply Polynomial.ringHom_ext
 · intro a
   rw [RingHom.comp_apply,← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
   simp
 · rw [RingHom.comp_apply,Gauss.laurent_X]
   simp
lemma zlm (v:AbsoluteValue k ℝ) (p:k[X]) :
   zj v (algebraMap k[X] k⸨X⸩ p):=by
 refine (zhb (p:k⟦X⟧)).mpr ⟨p.gaussNorm v 1,fun n ↦ ?_⟩
 rw [Polynomial.coeff_coe]
 exact (Gauss.zdm v).mp le_rfl _
lemma zwx (v:AbsoluteValue k ℝ) (p:k[X]) :
   zX v (algebraMap k[X] k⸨X⸩ p)= p.gaussNorm v 1 :=
 (zj.norm_coe (p:k⟦X⟧) (zlm v p)).trans
   (p.gaussNorm_coe_powerSeries v zero_le_one)
namespace zaa
variable {σ:k⸨X⸩ →+* Ω} (h:zaa v σ)
include h
lemma norm_le_iff (hs:zj v s) {R:ℝ} :
   ‖σ s‖≤ R↔ ∀ i,v (s.coeff i)≤ R:=by rw [h hs,hs.norm_le_iff]
lemma zbP (hs:zj v s) (i:ℤ):v (s.coeff i)≤ ‖σ s‖ :=
 (h.norm_le_iff hs).mp le_rfl i
lemma zxC (f:k⟦X⟧) (hf : ∃ R,∀ n,v (PowerSeries.coeff n f)≤ R) {R:ℝ} :
   ‖σ (f:k⸨X⸩)‖≤ R↔ ∀ n,v (PowerSeries.coeff n f)≤ R:=by
 rw [h.norm_le_iff ((zhb f).mpr hf),zci]
lemma norm_single (i:ℤ) (a:k) : ‖σ (single i a)‖ = v a:=by
 rw [h (zj.single _ _ _),zuT]
lemma zER (a:k) : ‖σ (C a)‖ = v a:=h.norm_single 0 a
lemma norm_algebraMap (a:k) : ‖σ (algebraMap k k⸨X⸩ a)‖ = v a:=h.zER a
lemma zDe (p:k[X]) :
   ‖σ (algebraMap k[X] k⸨X⸩ p)‖ = p.gaussNorm v 1:=by
 rw [h (zlm _ _),zwx]
lemma zEz:zF (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)):=by
 refine ⟨by rw [h.norm_single,map_one],fun f i ↦ ?_⟩
 rw [RingHom.comp_apply,h.norm_algebraMap,← Gauss.zwE,h.zDe]
 exact (Gauss.zdm v).mp le_rfl _
end zaa
section Change
variable {k':Type*} [Field k'] {w:AbsoluteValue k' ℝ}
variable (φ:k⸨X⸩ →+* k'⸨X⸩)
variable (he : ∀ (s:k⸨X⸩) (R:ℝ),
 (∀ i,w ((φ s).coeff i)≤ R)↔ ∀ i,v (s.coeff i)≤ R)
include he in
lemma zsP :
   zj w (φ s)↔ zj v s :=
 exists_congr (he s)
include he in
lemma zaa.comp {σ:k'⸨X⸩ →+* Ω} (h:zaa w σ) :
   zaa v (σ.comp φ) :=
 fun s hs ↦ eq_of_forall_ge_iff fun _ ↦ by
   rw [RingHom.comp_apply,h.norm_le_iff ((zsP φ he).mpr hs),he,
     hs.norm_le_iff]
open LaurentSeries
lemma zaa.restrict {σ:k'⸨X⸩ →+* Ω} (h:zaa w σ)
   (j:k →+* k') (hj : ∀ a,w (j a)= v a) :
   zaa v (σ.comp (mapHom j)) :=
 h.comp _ (fun s R ↦ by simp only [znX,hj])
variable {σ:k⸨X⸩ →+* Ω}
end Change
end Ztv
end
end
end
section
namespace Ztv.ze.Cover
variable {k:Type} [Field k] {L:Line k} {A:Cover L}
open PowerSeries
namespace zgb
section
local instance:type_of% @zfT := @zfT
open scoped Polynomial
variable {F:Type} [Field F]
@[local simp] lemma zpv (s a:F):rescale s (C a)= C a:=by
 ext i
 by_cases h:i= 0 <;> simp [coeff_rescale,coeff_C,h]
@[local simp] lemma rescale_zero (s:F) (f:F⟦X⟧) :
   constantCoeff (rescale s f)= constantCoeff f:=by
 simp only [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul]
lemma zCx {τ:k →+* F} {y:F} (p:A.Fiber τ y)
   (t:F →+* F⟦X⟧) (ht : ∀ a,constantCoeff (t a)= a)
   (hk : ∀ c,t (τ c)= C (τ c))
   {s:F} (hy:t y= C y+ C s* X)
   (i:ℕ) (x:A) :
   coeff i (t (p.val x))= s ^ i* p.val (A.hasse i x):=by
 rw [← zaA,← coeff_rescale]
 suffices t.comp p.val.toRingHom= (rescale s).comp (A.taylor p.val).toRingHom from
   congrArg _ (DFunLike.congr_fun this x)
 refine Taylor.ext k[X] ?_ (fun _ => by simp [ht])
 apply DFunLike.congr_fun (f:=(t.comp p.val.toRingHom).comp (algebraMap k[X] A))
   (g:=((rescale s).comp (A.taylor p.val).toRingHom).comp (algebraMap k[X] A))
 apply Polynomial.ringHom_ext
 · intro c
   simp only [RingHom.comp_apply,← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
   simp [hk]
 · simp only [RingHom.comp_apply,← zat,Sol.coe_toRingHom]
   have h:p.val A.t= y:=p.property
   rw [h,hy,zcP,p.property]
   simp [rescale_X]
end
variable {g:ℕ} (hg:A.jw g)
section Field
variable {K:Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
 {τ:k →+* K} {s y:K}
 (t:K →+* K⟦X⟧) (ht : ∀ a,constantCoeff (t a)= a)
 (hb : ∀ i a,‖coeff i (t a)‖≤ ‖a‖)
 (hk : ∀ c,t (τ c)= C (τ c))
 (hy:t y= C y+ C s* X)
include ht hb hk hy
lemma zCQ
   {F:Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
   [FiniteDimensional K F] (d:Module.finrank K F ∣ g)
   (p:A.qr τ y F) (i:ℕ) (x:A) :
   ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g:K)‖ ^ 2) ^ i≤ ‖p.val x‖ := by
 obtain ⟨f,hf,he,h⟩:=zaD.zDb t ht hb d
 have b:=h i (p.val x)
 rw [zCx p f hf _ (s:=algebraMap K F s)] at b
 · simpa only [mul_pow,norm_mul,norm_pow,norm_algebraMap',
     ← map_natCast (algebraMap K F) g,mul_comm,mul_left_comm,mul_assoc] using b
 · simp [he,hy]
 · intro c
   rw [RingHom.comp_apply,he,hk]
   simp
include hg in
lemma zBd (hd:L.d.eval₂ τ y≠ 0)
   {E:Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E] [IsAlgClosed E]
   (p:A.qr τ y E) (i:ℕ) (x:A) :
   ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g:K)‖ ^ 2) ^ i≤ ‖p.val x‖ := by
 have d:Module.finrank K (A.zG τ y E) ∣ g:=by
   rcases hg with ⟨T,h,hT,rfl⟩ | rfl
   · exact h.zha τ y E hT hd
   · exact A.zrx ..
 exact zCQ t ht hb hk hy d (zfp p) i x
end Field
variable [CharZero k]
 {Ω:Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
 {ι:k →+* Ω} {c:Ω} {R:ℝ}
 (hR:0 < R) (hd : ∀ w,‖w - c‖ < R→ L.d.eval₂ ι w≠ 0)
open zdv
include hg hd
include hR in
lemma cauchy {x:A} {M:ℝ} (hM:0≤ M)
   (h : ∀ p:A.Pt ι,‖A.z p - c‖ < R → ‖p x‖≤ M)
   (p:A.Fiber ι c) (i:ℕ) :
   ‖coeff i (A.taylor p.val x)‖ * (R * ‖(g:Ω)‖ ^ 2) ^ i≤ M:=by
 rw [zaA]
 have:CharZero Ω:=charZero_of_injective_ringHom ι.injective
 have hgp:0 < ‖(g:Ω)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne_zero)
 apply le_of_tendsto_of_tendsto_of_frequently
   (tendsto_const_nhds.mul
     ((Filter.tendsto_id.mul_const _).pow _)) tendsto_const_nhds
 apply (zfj Ω hR).mono
 rintro _ ⟨hs,hs',s,rfl⟩
 obtain ⟨K,_,_,_,σ,z,hz,hσ,hden⟩:=Gauss.zte
   (Gauss.zes (.id Ω)) Gauss.zib (NormedField.exists_one_lt_norm Ω)
 change ∀ a,‖σ a‖ = ‖a‖ at hσ
 let y:=σ c+ σ s* z
 have hk:=qO.zca (ι:=ι) hσ hz c hs
 have:CharZero K:=charZero_of_injective_ringHom σ.injective
 obtain ⟨E,_,_,_,_,_,-⟩:=Gauss.zmZ K
 have he:qO ι c ‖s‖ ((algebraMap K E).comp (σ.comp ι)) (algebraMap K E y):=by
   rw [show y= _ from rfl,map_add,map_mul]
   exact qO.zca (by simp [hσ]) (hz.map _ (norm_algebraMap' E)) c hs
 have ht:0 < (‖s‖ * ‖(g:Ω)‖ ^ 2) ^ i:=by positivity
 refine (le_div_iff₀ ht).mp
   ((he.zpI hs' hd _ (div_nonneg hM ht.le)).mpr ?_ p.val (by simp [p.property]))
 intro q
 rw [le_div_iff₀ ht]
 refine le_trans ?_ ((he.zpI hs' hd _ hM).mp
   (fun p hp => h p (hp.trans_lt hs')) q)
 obtain ⟨t,h0,hb,hk',hz'⟩:=hz.zyU hden
 rw [← hσ s,← hσ (g:Ω),map_natCast]
 apply zBd hg t h0 hb (fun a => hk' (ι a)) _ (hk.ne L.ne) q
 simp only [map_add,map_mul,hk',hz']
 ring
include hR
open scoped LaurentSeries
lemma exact_iff {s:Ω} (hs:0 < ‖s‖) (hr : ‖s‖≤ R * ‖(g:Ω)‖ ^ 2)
   {x:A} (hx:x∈ A.reg) {M:ℝ} (hM:0≤ M) :
   A.zE ι c ‖s‖ x≤ M ↔
     ∀ (p:A.Fiber ι c) (i:ℕ),‖coeff i (A.taylor p.val x)‖ * ‖s‖ ^ i≤ M:=by
 have:CharZero Ω:=charZero_of_injective_ringHom ι.injective
 obtain ⟨E,_,_,_,_,σ,hσ⟩ :=
   Gauss.zxZ (Gauss.zes (.id Ω)) Gauss.zib
 let f:=σ.comp (HahnSeries.ofPowerSeries ℤ Ω)
 let τ:=σ.comp (algebraMap Ω Ω⸨X⸩)
 let y:=σ (HahnSeries.single 1 1)
 have hX:f X= y:=by simp [f,y,HahnSeries.ofPowerSeries_X]
 have hC (a:Ω):f (C a)= τ a:=by
   dsimp only [f,RingHom.comp_apply]
   rw [HahnSeries.ofPowerSeries_C]
   rfl
 have hy:zF τ y:=hσ.zEz
 have read:=qO.zca (ι:=ι) hσ.norm_algebraMap hy c hs
 let lift (p:A.Fiber ι c):A.Fiber (τ.comp ι) (τ c+ τ s* y) :=
   ⟨⟨f.comp ((rescale s).comp (A.taylor p.val).toRingHom),by simp [zpv,hC]⟩,
     by
       change f (rescale s (A.taylor p.val A.t))= _
       simp [p.property,zpv,rescale_X,hC,hX]⟩
 have inj:Function.Injective f:=σ.injective.comp HahnSeries.ofPowerSeries_injective
 have hlift:A.zi lift:=by
   refine .of_injective (read.ne L.ne) ?_ (A.jN (hd _ (by simpa)))
   intro p q h
   refine Subtype.ext (DFunLike.ext _ _ (fun a => ?_))
   have he:rescale s (A.taylor p.val a)= rescale s (A.taylor q.val a) :=
     inj (DFunLike.congr_fun (congrArg Subtype.val h) a)
   simpa [rescale_zero] using congrArg constantCoeff he
 rw [read.znq hlift hx hM]
 refine forall_congr' fun p => ?_
 have hb (i:ℕ) :
     ‖coeff i (rescale s (A.taylor p.val x))‖≤ A.zE ι c R x:=by
   rw [coeff_rescale,norm_mul,norm_pow,mul_comm]
   refine le_trans ?_ (cauchy hg hR hd (jv ..)
     (fun p hp => zdz hx p hp.le) p i)
   gcongr
 simpa [coeff_rescale,mul_comm] using!
   hσ.zxC (rescale s (A.taylor p.val x)) ⟨_,hb⟩ (R:=M)
lemma zbP {S:ℝ} (hS:0 < S) (hle:S≤ R * ‖(g:Ω)‖ ^ 2)
   {x:A} (hx:x∈ A.reg) (p:A.Fiber ι c) (i:ℕ) :
   ‖coeff i (A.taylor p.val x)‖ * S ^ i≤ A.zE ι c S x:=by
 apply le_of_tendsto_of_tendsto_of_frequently
   (tendsto_const_nhds.mul (Filter.tendsto_id.pow i)) tendsto_const_nhds
 apply (zfj Ω hS).mono
 rintro _ ⟨hs,hs',s,rfl⟩
 exact (exact_iff hg hR hd hs (hs'.le.trans hle) hx
   (jv ..)).mp (zxG hx hs'.le) p i
lemma qI {S:ℝ} (hS:0 < S) (hle:S≤ R * ‖(g:Ω)‖ ^ 2)
   {n:ℕ} {x:A} (hx:x∈ A.W n) {M:ℝ} (hM:0≤ M)
   (h : ∀ (p:A.Fiber ι c) (i:ℕ),i≤ n → ‖coeff i (A.taylor p.val x)‖ * S ^ i≤ M) :
   A.zE ι c S x≤ M:=by
 rw [← show M* (S/S)^n= M by simp [hS.ne']]
 apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
   (tendsto_const_nhds.mul ((tendsto_const_nhds.div Filter.tendsto_id hS.ne').pow n))
 apply (zfj Ω hS).mono
 rintro _ ⟨hs,hs',s,rfl⟩
 let q:=S / ‖s‖
 have hq:1 < q:=(one_lt_div hs).mpr hs'
 have hqp:=zero_lt_one.trans hq
 let m:=A.zE ι c ‖s‖ x
 have zex:A.zE ι c S x≤ m* q ^ n :=
   (A.zhl ι).zex hx c hs hs'.le
 suffices m≤ M from zex.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hqp.le _))
 have hm:m≤ max M (m / q):=by
   refine (exact_iff hg hR hd hs (hs'.le.trans hle) hx.1
     (hM.trans (le_max_left ..))).mpr ?_
   intro p i
   by_cases hi:i≤ n
   · refine le_max_of_le_left (le_trans ?_ (h p i hi))
     gcongr
   · refine le_max_of_le_right ((le_div_iff₀ hqp).mpr ?_)
     rw [← mul_le_mul_iff_left₀ (pow_pos hqp n),mul_assoc,← pow_succ']
     apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
       (show n+1≤ i by omega)) (by positivity))
     rw [mul_assoc,← mul_pow,show ‖s‖ * q= S from mul_div_cancel₀ _ hs.ne']
     exact (zbP hg hR hd hS hle hx.1 p i).trans zex
 by_contra! ht
 exact not_lt_of_ge hm (max_lt ht
   ((div_lt_iff₀ hqp).mpr (lt_mul_of_one_lt_right (hM.trans_lt ht) hq)))
end zgb
lemma zxJ
   [CharZero k]
   {Ω:Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
   (A:Cover L) (ι:k →+* Ω) {g:ℕ} (hg:A.jw g)
   {c:Ω} {R:ℝ} (hR:0 < R)
   (hd : ∀ w,‖w - c‖ < R→ L.d.eval₂ ι w≠ 0) :
   A.zdM ι c R (R * ‖(g:Ω)‖ ^ 2) (R * ‖(g:Ω)‖ ^ 2) (fun _ ↦ 1):=by
 have:CharZero Ω:=charZero_of_injective_ringHom ι.injective
 have hg0:=norm_pos_iff.mpr (Nat.cast_ne_zero (R:=Ω) |>.mpr hg.ne_zero)
 have hS:=mul_pos hR (pow_pos hg0 2)
 exact
   { cauchy:=zgb.cauchy hg hR hd
     zbP:=zgb.zbP hg hR hd hS le_rfl
     qI:=fun hx _ hM h => (zgb.qI hg hR hd hS le_rfl hx hM h).trans
       (one_mul _).symm.le}
section
variable [CharZero k]
 {Ω:Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
 {ι:k →+* Ω} {c:Ω} {R:ℝ}
 (hR:0 < R) (hd : ∀ w,‖w - c‖ < R→ L.d.eval₂ ι w≠ 0)
include hR hd
variable {g:ℕ} (hg:A.jw g)
include hg
end
end Ztv.ze.Cover
end
section
namespace Ztv.ze.Cover
open Metric Filter PowerSeries
open scoped Topology
variable {k:Type} [Field k] {L:Line k} {A:Cover L}
   {ι:k →+* ℂ} {c:ℂ} {R:ℝ}
   (hR:0 < R) (hd : ∀ z,‖z - c‖ < R→ L.d.eval₂ ι z≠ 0)
include hR hd
private lemma zpl {z:ℂ} (hz:z∈ ball c R)
   (p:A.Pt ι) (hp:A.z p= z) :
   ∃ s:ℂ→ A.Pt ι,
     s z= p∧ (∀ w∈ ball c R,A.z (s w)= w) ∧
     ∀ x:A,DifferentiableOn ℂ (fun w => s w x) (ball c R) ∧
       zr c (fun w => s w x)= A.taylor (s c) x:=by
 classical
 let f:C(ball c R,U (L.zN ι)) :=
   ⟨fun w => ⟨w.1,mt (L.zcG ..).mp (hd _ (mem_ball_iff_norm.mp w.2))⟩,by fun_prop⟩
 let:=(convex_ball c R).contractibleSpace ⟨_,hz⟩
 let:=(convex_ball c R).locallyPathConnectedSpace
 obtain ⟨F,hp',hF⟩:=((A.isCoveringMap ι).existsUnique_continuousMap_lifts
   f ⟨z,hz⟩ p (Subtype.ext hp)).exists
 let s (w:ℂ):=if h:w∈ ball c R then F ⟨w,h⟩ else p
 have he:(ball c R).domRestrict s= F:=by
   funext w;exact dif_pos w.2
 have hcont:ContinuousOn s (ball c R):=by
   rw [continuousOn_iff_continuous_domRestrict,he]
   exact F.continuous
 have hs (w) (hw:w∈ ball c R):A.z (s w)= w:=by
   simp only [s,dif_pos hw]
   exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
 have hn (w) (hw:w∈ ball c R):A.z ∘ s =ᶠ[𝓝 w] id :=
   eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => hs v hv)
 have ha (x:A):AnalyticOnNhd ℂ (fun w => s w x) (ball c R):=fun w hw =>
   A.zxd (hcont.continuousAt (isOpen_ball.mem_nhds hw))
     (analyticAt_id.congr (hn w hw).symm) x
 have hc:=mem_ball_self (x:=c) hR
 exact ⟨s,by simpa only [s,dif_pos hz],hs,fun x => ⟨(ha x).differentiableOn,
   A.zkC (p:=s) (hn c hc) (fun x => ha x _ hc) x⟩⟩
private lemma zmU {x:A} {M:ℝ}
   (h : ∀ p:A.Pt ι,‖A.z p - c‖ < R → ‖p x‖≤ M)
   (p:A.Fiber ι c) (i:ℕ) :
   ‖coeff i (A.taylor p.1 x)‖ * R ^ i≤ M:=by
 obtain ⟨s,hsc,hs,ha⟩:=zpl hR hd (mem_ball_self hR) p.val p.property
 rw [← hsc,← (ha x).2]
 have ht:Tendsto (fun r => r ^ i) (𝓝[<] R) (𝓝 (R ^ i)):=tendsto_nhdsWithin_of_tendsto_nhds
   (tendsto_id.pow i)
 refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
 filter_upwards [Ioo_mem_nhdsLT hR] with r hr
 rw [← le_div_iff₀ (pow_pos hr.1 i)]
 refine zsa hr.1 (DifferentiableOn.diffContOnCl
   ((ha x).1.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)))) ?_ i
 intro z hz
 have hz':=closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)
 exact h (s z) (by rw [hs z hz'];exact mem_ball_iff_norm.mp hz')
private lemma zlY {x:A} (hx:x∈ A.reg) (p:A.Fiber ι c) (i:ℕ) :
   ‖coeff i (A.taylor p.1 x)‖ * R ^ i≤ A.zE ι c R x :=
 zmU hR hd (fun q hq => zdz hx q hq.le) p i
private lemma zzU [CharZero k] :
   A.zdM ι c R R (R / 4) (fun n => 2* (n+1:ℝ)):=by
 refine ⟨fun _ => zmU hR hd,zlY hR hd,?_⟩
 intro n x hx M hM hj
 let S:=A.zE ι c (R/4) x
 have hS:0≤ S:=jv ..
 suffices S≤ S / 3+ (n+1:ℝ)* M by
   change S≤ _
   linarith
 have h4:R / 4 < R:=by linarith
 have hg:=(A.zhe ι).zex hx c (by positivity) h4.le
 rw [show R / (R/4)= 4 by field_simp] at hg
 refine zbz (by positivity) fun p hp => ?_
 have hz:=mem_ball_iff_norm.mpr (hp.trans_lt h4)
 obtain ⟨s,hsp,hs,ha⟩:=zpl hR hd hz p rfl
 have ht:=zuk (ha x).1 hz
 rw [(ha x).2,hsp] at ht
 let q:A.Fiber ι c:=⟨s c,hs c (mem_ball_self hR)⟩
 let f (i:ℕ):=coeff i (A.taylor q.1 x)* (A.z p - c)^i
 change HasSum f (p x) at ht
 have hf (i:ℕ) : ‖f i‖≤ ‖coeff i (A.taylor q.1 x)‖ * (R/4)^i:=by
   simp only [f,norm_mul,norm_pow]
   gcongr
 refine (norm_le_norm_sub_add (p x) (∑ i∈ Finset.range (n+1),f i)).trans
   (add_le_add ?_ ?_)
 ·
   have high (i:ℕ) : ‖f (i+ (n+1))‖≤ S / 4* (1/4)^i:=by
     refine (hf _).trans ?_
     rw [div_pow,← mul_div_assoc]
     have hb:=(zlY hR hd hx.1 q (i+ (n+1))).trans hg
     refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
     change S* 4^n / _≤ _
     apply le_of_eq
     rw [pow_add,pow_succ,div_pow,one_pow];field_simp
   have zFk:HasSum (fun i => S / 4* (1/4)^i) (S/3):=by
     convert! (hasSum_geometric_of_lt_one (r:=1/4) (by norm_num)
       (by norm_num)).mul_left (S/4) using 1
     ring
   exact ((hasSum_nat_add_iff' (n+1)).mpr ht).norm_le_of_bounded zFk high
 · simpa using norm_sum_le_of_le (Finset.range (n+1))
     (fun i hi => (hf i).trans (hj q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
omit hR hd
lemma qX.zbA:qX where
 complex:=zhe
 finite:=zhl
 zFc:=zCT
 zoI _ _ _ _ hr h:=zzU hr h
 zpm:=zxJ
end Ztv.ze.Cover
end
section
section
noncomputable section
namespace Ztv.ze.Cover
variable {k:Type} [Field k] {L:Line k}
open PowerSeries Arith Filter
open scoped Classical Topology
structure Transfer (A:Cover L) where
 u:Bool→ Fin A.deg→ A
 dual {E:Type} [Field E] [IsAlgClosed E] (ι:k →+* E) {x:E}
     (hx:L.d.eval₂ ι x≠ 0) (b:Bool) (i j:Fin A.deg) :
   ∑ p:A.Fiber ι x,p.val (u b i)* p.val (u (!b) j)= if i= j then 1 else 0
namespace Transfer
variable {A:Cover L} (T:A.Transfer)
section Ring
variable {R:Type} [CommRing R] {ι:k →+* R}
def K (b:Bool) (p q:A.Pt ι):R :=
 ∑ i,p (T.u b i)* q (T.u (!b) i)
lemma zJt (b:Bool) (p q:A.Pt ι) :
   T.K b p q= T.K (!b) q p:=by
 simp [K,mul_comm]
def jJ (b:Bool) (p q:A.Pt ι):PowerSeries R :=
 ∑ i,A.taylor p (T.u b i)* C (q (T.u (!b) i))
lemma znZ (b:Bool) (p q:A.Pt ι) (n:ℕ) :
   coeff n (T.jJ b p q) =
     ∑ i,p (A.hasse n (T.u b i))* q (T.u (!b) i):=by
 simp [jJ,zaA]
@[simp]
lemma ztt (b:Bool) (p q:A.Pt ι) :
   constantCoeff (T.jJ b p q)= T.K b p q:=by
 simpa [K] using T.znZ b p q 0
variable {R':Type} [CommRing R'] (σ:R →+* R') {ι':k →+* R'}
lemma zzo (b:Bool) (p q:A.Pt ι) (p' q':A.Pt ι')
   (hp : ∀ a,σ (p a)= p' a) (hq : ∀ a,σ (q a)= q' a) :
   PowerSeries.map σ (T.jJ b p q)= T.jJ b p' q':=by
 ext
 simp [znZ,hp,hq]
end Ring
section Point
variable {E:Type} [Field E] [IsAlgClosed E] {ι:k →+* E} {x:E}
def zbV (b:Bool) (ι:k →+* E) (x:E):Matrix (A.Fiber ι x) (Fin A.deg) E :=
 Matrix.of fun p i => p.val (T.u b i)
lemma zkI (b:Bool) (hx:L.d.eval₂ ι x≠ 0) :
   (T.zbV b ι x).transpose* T.zbV (!b) ι x= 1:=by
 ext i j
 rw [Matrix.one_apply]
 exact T.dual _ hx b i j
lemma ztd (b:Bool) (hx:L.d.eval₂ ι x≠ 0) :
   T.zbV b ι x* (T.zbV (!b) ι x).transpose= 1:=by
 rw [Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq (A.jN hx))]
 simpa using T.zkI (!b) hx
lemma zqW (b:Bool) (p q:A.Fiber ι x) :
   T.K b p.val q.val= if p= q then 1 else 0:=by
 have hx:=(A.qY p.val).ne_zero
 rw [p.property] at hx
 change (T.zbV b ι x* (T.zbV (!b) ι x).transpose) p q= _
 rw [T.ztd b hx,Matrix.one_apply]
end Point
section Complex
variable {ι:k →+* ℂ} {p:ℂ→ A.Pt ι} {x:ℂ}
lemma zHz (hp : ∀ a,AnalyticAt ℂ (fun z => p z a) x)
   (b:Bool) (q:A.Pt ι) :
   AnalyticAt ℂ (fun z => T.K b (p z) q) x:=by
 unfold K
 fun_prop
lemma zHb (hz : ∀ᶠ z in 𝓝 x,A.z (p z)= z)
   (hp : ∀ a,AnalyticAt ℂ (fun z => p z a) x) (b:Bool) (q:A.Pt ι) :
   zr x (fun z => T.K b (p z) q)= T.jJ b (p x) q:=by
 unfold K jJ
 rw [ztO]
 · refine Finset.sum_congr rfl fun i _ => ?_
   rw [zkW (hp _) analyticAt_const,zeT,
     A.zkC hz hp]
 · exact fun i _ => (hp _).mul analyticAt_const
end Complex
abbrev Idx (A:Cover L) (ρ:k →+* zb) (a:k) (Z:Finset zb) (m:ℕ) :=
 (Σ x:Z,A.Fiber ρ x.val) × A.Fiber ρ (ρ a) × Bool × Fin (m+1)
def coeffs (ρ:k →+* zb) (a:k) (Z:Finset zb) (m:ℕ) :
   Idx A ρ a Z m→ zb
 | (⟨_,p⟩,q,b,i) => coeff i.val (T.jJ b p.val q.val)
structure zBD (ρ:k →+* zb) (a:k) (Z:Finset zb) (c g:ℕ) (H:ℝ):Prop where
 height (m:ℕ) :
   zm (T.coeffs ρ a Z m)≤ H+ (c:ℝ)* m* Real.log (A.deg+ g+ 2)
 arch (ι:k →+* ℂ) (b:Bool) (p:A.Pt ι) (q:A.Fiber ι (ι a))
     {R:ℝ} (hR:0≤ R)
     (hp : ‖A.z p‖≤ Real.exp R)
     (hd : ∀ z∈ L.zN ι,Real.exp (-R)≤ ‖A.z p - z‖) :
   ‖T.K b p q.val‖≤ Real.exp (H+ (c:ℝ)* R)
end Transfer
def zcr (Q:Prop):Prop :=
 ∀ {k:Type} [Field k] [NumberField k]
   (L:Line k) (ρ:k →+* zb) (a:k) (_:L.d.eval a≠ 0) (Z:Finset zb),
 ∃ c:ℕ,1≤ c∧ ∀ {A T:Cover L},A.SplitBy T→ T.Regular →
   ∃ H:ℝ,1≤ H∧ (Q→ H≤ (A.deg+ T.deg+ 2:ℝ) ^ c) ∧
     ∃ K:A.Transfer,K.zBD ρ a Z c T.deg H
lemma zcr.mono {Q Q':Prop} (h:zcr Q) (imp:Q'→ Q) :
   zcr Q':=by
 intro k _ _ L ρ a ha Z
 obtain ⟨c,hc,h⟩:=h L ρ a ha Z
 refine ⟨c,hc,fun hs hT => ?_⟩
 obtain ⟨H,hH,hb,k⟩:=h hs hT
 exact ⟨H,hH,hb ∘ imp,k⟩
abbrev zbq:Prop:=zcr False
abbrev zbp:Prop:=zcr True
end Ztv.ze.Cover
end
end
end
section
noncomputable section
namespace Ztv.ze.Cover.zbx
open Arith Real PowerSeries
open scoped Classical
variable {k:Type} [Field k] {L:Line k} {A:Cover L}
abbrev Frames (A:Cover L):=A.Frame (Fin A.deg)
def mk (F:Frames A):A.Transfer where
 u b i:=if b then A.traceDual F.toBasis i else F i
 dual ι _ hx b i j:=by
   cases b
   · exact (A.qz hx).coord F.toBasis i j
   · simpa [mul_comm,eq_comm] using (A.qz hx).coord F.toBasis j i
variable {ρ:k →+* zb} {c:zb}
abbrev degree (M:Line zb):=M.d.natDegree+ 1
def factor (M:Line zb) (c:zb):PowerSeries zb:=Polynomial.taylor c M.d
def core (T:A.Transfer) (b:Bool) (p q:A.Fiber ρ c):PowerSeries zb :=
 factor (L.map ρ) c ^ b.toNat* T.jJ b p.val q.val
def zdd (T:A.Transfer) (ρ:k →+* zb) (c:zb) :
   Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1)→ zb :=
 fun (b,p,q,i) => coeff i (core T b p q)
lemma inverse (F:Frames A) (hc:L.d.eval₂ ρ c≠ 0) (p r:A.Fiber ρ c) :
   (∑ q,core (mk F) false p q* core (mk F) true r q) =
     if p= r then factor (L.map ρ) c else 0:=by
 simp only [core,Bool.toNat_false,pow_zero,one_mul,Bool.toNat_true,pow_one,
   show ∀ x y,x* (factor (L.map ρ) c* y)= _ from fun x y => mul_left_comm ..,← Finset.mul_sum]
 let X (b):=Matrix.of fun (s:A.Fiber ρ c) i => A.taylor s.val ((mk F).u b i)
 let E (b):=(mk F).zbV b ρ c
 let Y b:=(E b).map C
 have e:(E true).transpose* E false= 1:=(mk F).zkI true hc
 have y:(Y true).transpose* Y false= 1:=by
   change (E true).transpose.map C* (E false).map C= 1
   rw [← Matrix.map_mul,e,Matrix.map_one _ (map_zero _) (map_one _)]
 have x:X false* (X true).transpose= 1 :=
   (A.qz hc).taylor.matrix_mul F.toBasis
 change _ * ((X false* (Y true).transpose) *
   (X true* (Y false).transpose).transpose) p r= _
 rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,
   ← Matrix.mul_assoc _ (Y false),y,Matrix.one_mul,x,Matrix.one_apply]
 simp
lemma zCs (F:Frames A) (hc:L.d.eval₂ ρ c≠ 0)
   (v:Emb zb) {a:ℝ} (ha:0≤ a) (D:ℕ)
   (hf : ∀ i,i≤ D→ v.abv (coeff i (factor (L.map ρ) c))≤ Real.exp a)
   (h : ∀ p q:A.Fiber ρ c,∀ i,i≤ D →
     v.abv (coeff i (core (mk F) false p q))≤ Real.exp a)
   (b:Bool) (r p:A.Fiber ρ c) (i:ℕ) (hi:i≤ D) :
   v.abv (coeff i (core (mk F) b r p)) ≤
     Real.exp ((D+1)* (v.arch (log 2+ ((D+1)+ A.deg))+ a)):=by
 let s:=v.arch (log 2+ ((D+1)+ A.deg))+ a
 have has:a≤ s :=
   le_add_of_nonneg_left (v.zaE (add_nonneg (log_nonneg (by norm_num)) (by positivity)))
 have hs:=ha.trans has
 refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
   (add_le_add_left (Nat.cast_le.mpr hi) 1) hs))
 cases b
 · exact (h r p i hi).trans (exp_le_exp.mpr
     (has.trans (le_mul_of_one_le_left hs (by simp))))
 induction i using Nat.strong_induction_on generalizing p with
 | h i ih =>
   have e:=congrArg (coeff i) (inverse F hc p r)
   simp_rw [map_sum,coeff_mul] at e
   rw [Finset.sum_comm,← Finset.add_sum_erase _ _ (a:=(0,i)) (by simp)] at e
   have zaX (q:A.Fiber ρ c) :
       coeff 0 (core (mk F) false p q)= if p=q then 1 else 0:=by
     simp [core,Transfer.zqW]
   simp only [zaX,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at e
   rw [eq_sub_of_add_eq e,show (i+1:ℝ)*s =
     v.arch (log 2)+ (v.arch (D+1)+ (v.arch A.deg+ (a+ i* s))) by
       rw [add_mul,one_mul];dsimp only [s];rw [Emb.zqi,Emb.zqi];ring]
   refine v.abv_sub_le ?_ (v.zeP ?_ ?_)
   · split
     · refine (hf i hi).trans (exp_le_exp.mpr ?_)
       linarith only [v.zaE (show 0≤ (D:ℝ)+1 by positivity),
         v.zaE (Nat.cast_nonneg A.deg),
         mul_nonneg (Nat.cast_nonneg i) hs]
     · rw [map_zero,map_zero];positivity
   · simp;linarith only [show (i:ℝ)≤ D by exact_mod_cast hi,add_one_le_exp ((D:ℝ)+1)]
   · rintro ⟨j,k⟩ hjk
     obtain ⟨ne,sum⟩:=Finset.mem_erase.mp hjk
     simp at sum ne
     have hk:k < i:=by omega
     refine v.zeP (by rw [Finset.card_univ,A.jN hc]; linarith [add_one_le_exp A.deg]) fun q _ =>
       v.ziW (h _ _ _ (by omega)) ((ih k hk q (by omega)).trans
         (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs)))
def col (T:A.Transfer) (b:Bool) (q:A.Pt ρ):A.map ρ :=
 ∑ i,q (T.u (!b) i) • A.change ρ (T.u b i)
def zcR (T:A.Transfer) (b:Bool) (q:A.Pt ρ):A.map ρ :=
 (L.map ρ).d ^ b.toNat • col T b q
lemma zjt (T:A.Transfer) (b:Bool) (q:A.Pt ρ)
   (p:(A.map ρ).Pt (.id zb)) :
   (A.map ρ).taylor p (col T b q) =
     T.jJ b ((A.change ρ).pt (.id _) p) q:=by
 simp [col,Transfer.jJ,ziU,smul_eq_C_mul,mul_comm]
lemma core_eq (T:A.Transfer) (b:Bool) (q:A.Fiber ρ c)
   (p:(A.map ρ).Fiber (.id zb) c) :
   (A.map ρ).taylor p.val (zcR T b q.val) =
     core T b ((A.change ρ).fiber (.id _) c p) q:=by
 rw [zcR,Algebra.smul_def,map_pow,map_mul,map_pow,
   zhy,zjt];rfl
lemma membership [CharZero k] (F:Frames A) (b:Bool) (q:A.Pt ρ) :
   zcR (mk F) b q∈ (A.map ρ).W (degree (L.map ρ)):=by
 let u:=A.change ρ
 rw [zcR,col,Finset.smul_sum]
 refine Submodule.sum_mem _ fun i _ => ?_
 rw [smul_comm]
 refine Submodule.smul_mem _ _ ?_
 cases b
 · simp only [Bool.toNat_false,pow_zero,one_smul]
   change u (F i)∈ _
   rw [← u.zoP]
   refine (A.map ρ).zY ?_ ((u.frame F).zaT i)
   have:=(u.frame F).zgM i
   unfold degree;omega
 · have h:=(u.frame F).zny i
   rw [u.znB,u.traceDual,u.basis_apply] at h
   rw [Bool.toNat_true,pow_one]
   exact (A.map ρ).zY (by unfold degree;omega) h
def fk (M:Line zb) (c:zb) (i:Fin (degree M+1)) :=
 coeff i.val (factor M c)
def primary (M:Line zb) (c:zb) (N:ℝ):ℝ :=
 let d:ℝ:=degree M+ 1
 d* (log 2+ (d+ N) +
   (d* (Echelon.zen N+ 2* log 2)+ zm (fk M c)))
lemma zBQ [CharZero k] {T:Cover L} (hs:A.SplitBy T) (hT:T.Regular)
   (a:k) (ha:L.d.eval₂ ρ (ρ a)≠ 0)
   {N:ℝ}
   (zh:qa.zcS (A.map ρ) (ρ a) (degree (L.map ρ)) (2*degree (L.map ρ)+1)≤ N)
   (dim:(Module.finrank zb ((A.map ρ).W (degree (L.map ρ))):ℝ)≤ N)
   (da:(A.deg:ℝ)≤ N) (dt:(T.deg:ℝ)≤ N) :
   ∃ F:Frames A,zm (zdd (mk F) ρ (ρ a))≤ primary (L.map ρ) (ρ a) N:=by
 let M:=L.map ρ
 let c:=ρ a
 let d:=degree M
 have hc:M.d.eval c≠ 0:=(Polynomial.eval_map _ _).trans_ne ha
 obtain ⟨F,l,bl,hl⟩:=zqA.zBV (A.change ρ) a hs hT hc (Nat.le_succ _) zh dim dt
 have fin:=Set.finite_range (fk M c)
 have arch:=Emb.zdG (K:=zb)
   (show 0≤ log 2+ (((d:ℝ)+1)+ A.deg) from
     add_nonneg (log_nonneg (by norm_num)) (by positivity))
 refine ⟨F,((arch.add (bl.add (Emb.zbc fin))).mul
   (by positivity:0≤ (d:ℝ)+1)).mono ?_ |>.aff ?_⟩
 · dsimp [primary];gcongr
 rintro v ⟨b,r,p,i⟩
 have nl:=bl.nonneg v
 have na:=v.zbw fin
 refine zCs F ha v (add_nonneg nl na) d ?_ ?_ b r p _ (Nat.le_of_lt_succ i.isLt)
 · exact fun n hn => (v.jL fin ⟨n,Nat.lt_succ_of_le hn⟩).trans
     (exp_le_exp.mpr (le_add_of_nonneg_left nl))
 · intro p q n hn
   obtain ⟨p,rfl⟩:=((A.change ρ).fiber (.id _) c).surjective p
   rw [← core_eq,zcR,Bool.toNat_false,pow_zero,one_smul]
   refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right na))
   refine hl v _ ?_ (p,⟨n,Nat.lt_succ_of_le hn⟩)
   intro s
   change v.abv (s.val (col (mk F) false q.val))≤ 1
   rw [← (A.map ρ).zeI,zjt,Transfer.ztt]
   change v.abv ((mk F).K false ((A.change ρ).fiber (.id _) c s).val q.val)≤ _
   rw [Transfer.zqW]
   split <;> simp
variable [NumberField k]
def zgP (F:Frames A) (ρ:k →+* zb) (a:k) :=
 zm (zdd (mk F) ρ (ρ a))
lemma orbit (F:Frames A) (a:k) (v:Emb zb) (i) :
   v.abv (zdd (mk F) ρ (ρ a) i)≤ Real.exp ((Module.finrank ℚ k:ℝ)* zgP F ρ a):=by
 let E:=ρ.toRatAlgHom.fieldRange
 have he:Module.finrank ℚ k= E.fixingSubgroup.index :=
   ρ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq.trans
     E.finrank_eq_fixingSubgroup_index
 have:E.fixingSubgroup.FiniteIndex:=⟨by rw [← he];exact Module.finrank_pos.ne'⟩
 rw [he]
 refine v.zzI (Set.finite_range _) _ ?_ i
 rintro g hg ⟨b,p,q,j⟩
 let σ:=g.toAlgHom.toRingHom
 have fix (x):σ (ρ x)= ρ x :=
   (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ ⟨x,rfl⟩
 have comp:σ.comp ρ= ρ:=RingHom.ext fix
 let e:=A.zdQ σ comp (fix a)
 refine ⟨⟨b,e p,e q,j⟩,?_⟩
 dsimp only [zdd]
 change _ = σ _
 have fm:PowerSeries.map σ (factor (L.map ρ) (ρ a))= factor (L.map ρ) (ρ a):=by
   ext n:1
   simp only [factor,coeff_map,Polynomial.coeff_coe]
   change σ ((Polynomial.taylor _ (L.d.map ρ)).coeff _)= _
   rw [← Polynomial.coeff_map,Polynomial.map_taylor,fix,Polynomial.map_map,comp]
   rfl
 rw [← coeff_map]
 unfold core
 rw [map_mul (PowerSeries.map σ),map_pow (PowerSeries.map σ),fm,
   Transfer.zzo _ σ b _ _ (e p).val (e q).val]
   <;> exact fun _ => (zhL ..).symm
variable (F:Frames A) (ρ) (a:k)
lemma zpq {v:Emb zb} {l:ℝ} (wa:(A.map ρ).jr (ρ a) v l)
   {m:ℝ} (h : ∀ i,v.abv (zdd (mk F) ρ (ρ a) i)≤ Real.exp m)
   (b:Bool) (q:A.Fiber ρ (ρ a)) :
   (A.map ρ).qA v.hom (zcR (mk F) b q.val) ≤
     Real.exp ((degree (L.map ρ)+1)* l+ m):=by
 rw [exp_add]
 refine wa.bound (membership F b _) (exp_nonneg _) ?_
 rintro ⟨p,j⟩
 rw [zbH,core_eq]
 exact h ⟨b,_,q,j⟩
lemma zAn (Z:Finset zb) {l:Emb zb→ ℝ} {H:ℝ}
   (bud:Emb.zT l H)
   (wa : ∀ v,(A.map ρ).jr (ρ a) v (l v))
   (w : ∀ x∈ Z,(L.map ρ).d.eval x≠ 0 → ∀ v,(A.map ρ).jr x v (l v))
   (m:ℕ) :
   zm ((mk F).coeffs ρ a Z m) ≤
     (2*degree (L.map ρ)+3+m)*H+ zgP F ρ a:=by
 have fin:=Set.finite_range (zdd (mk F) ρ (ρ a))
 refine ((bud.mul (by positivity:0≤ 2*(degree (L.map ρ):ℝ)+3+m)).add
   (Emb.zbc fin)).aff ?_
 rintro v ⟨⟨x,p⟩,q,b,i⟩
 obtain ⟨p,rfl⟩:=((A.change ρ).fiber (.id _) x.val).surjective p
 have ord:=((A.map ρ).qY p.val).ne_zero
 rw [p.property] at ord
 change v.abv (coeff _ ((mk F).jJ b ((A.change ρ).pt _ p.val) q.val))≤ _
 rw [← zjt]
 refine ((w _ x.property ord v).zqm (membership F b q.val) p i).trans ?_
 refine (mul_le_mul_of_nonneg_left (zpq ρ F a (wa v)
   (v.jL fin) b q) (exp_nonneg _)).trans ?_
 rw [← exp_add,exp_le_exp,← add_assoc,← add_mul]
 refine add_le_add (mul_le_mul_of_nonneg_right ?_ (bud.nonneg v)) le_rfl
 have hi:(i.val:ℝ)≤ m:=by exact_mod_cast Nat.le_of_lt_succ i.isLt
 cases b <;> simp <;> linarith
def front (L:Line k):ℝ :=
 let x:=L.d.leadingCoeff⁻¹
 (minpoly ℚ x).natDegree* height x
lemma zof:0≤ front L :=
 mul_nonneg (Nat.cast_nonneg _) (zzd _)
lemma zBL {l:Emb zb→ ℝ} {C:ℝ}
   (wa : ∀ v,(A.map ρ).jr (ρ a) v (l v))
   (wl : ∀ v,v.base= none→ l v≤ C)
   (ι:k →+* ℂ) (b:Bool) (p:A.Pt ι) (q:A.Fiber ι (ι a))
   {R:ℝ} (hR:0≤ R)
   (hp : ‖A.z p‖≤ Real.exp R)
   (hd : ∀ z∈ L.zN ι,Real.exp (-R)≤ ‖A.z p - z‖) :
   ‖(mk F).K b p q.val‖ ≤
     Real.exp (front L+ (degree (L.map ρ)+1)*C+ Module.finrank ℚ k* zgP F ρ a +
       (degree (L.map ρ)+(L.d.natDegree:ℝ))* R):=by
 have den:(‖L.d.eval₂ ι (A.z p)‖^b.toNat)⁻¹≤ Real.exp (front L+ L.d.natDegree* R):=by
   cases b
   · simp only [Bool.toNat_false,pow_zero,inv_one]
     exact one_le_exp (add_nonneg zof (by positivity))
   · rw [Bool.toNat_true,pow_one,exp_add,exp_nat_mul]
     refine (L.zuQ ι (exp_pos R) _
       (by simpa [dist_eq_norm,exp_neg] using hd)).trans ?_
     rw [← norm_inv,← map_inv₀]
     exact mul_le_mul_of_nonneg_right (norm_map_le ..) (by positivity)
 have ne:=norm_ne_zero_iff.mpr (A.qY p).ne_zero
 rw [← inv_mul_cancel_left₀ (pow_ne_zero b.toNat ne) ‖(mk F).K b p q.val‖]
 obtain ⟨σ,rfl⟩:=Emb.zih ρ ι
 obtain ⟨q,rfl⟩:=(A.zcM (ι:=ρ) (x:=ρ a) σ).surjective q
 obtain ⟨p,rfl⟩:=((A.change ρ).pt σ).surjective p
 have eq:(mk F).K b ((A.change ρ).pt σ p) (A.zcM σ q).val =
     p (col (mk F) b q.val):=by
   simp [Transfer.K,col,Sol.map_smul,mul_comm]
 refine (mul_le_mul_of_nonneg_right den (by positivity)).trans ?_
 rw [eq,Change.zka,← (A.change ρ).line.zdW,← zdi]
 let v:Emb zb:=⟨none,σ⟩
 have y:=((A.map ρ).zhe σ).zev (membership F b q.val) p
 rw [Change.zka] at hp
 have z:=y.trans (mul_le_mul (zpq ρ F a (wa v) (orbit F a v) b q)
   (pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hR) hp) _) (by positivity)
   (exp_nonneg _))
 refine (mul_le_mul_of_nonneg_left z (exp_nonneg _)).trans ?_
 rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
 linarith only [mul_le_mul_of_nonneg_left (wl v rfl)
   (show 0≤ (degree (L.map ρ):ℝ)+ 1 by positivity)]
def Poly (f:ℝ→ ℝ) := ∃ n:ℕ,∀ x,2≤ x → |f x|≤ x^n
namespace Poly
variable {f g:ℝ→ ℝ}
lemma const (a:ℝ):Poly (fun _ => a):=by
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt |a| (by norm_num:(1:ℝ) < 2)
 exact ⟨n,fun _ h => hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩
lemma id:Poly (fun x => x) :=
 ⟨1,fun x hx => by rw [pow_one,abs_of_pos (by linarith)]⟩
lemma add (hf:Poly f) (hg:Poly g):Poly (fun x => f x+ g x):=by
 obtain ⟨m,hm⟩:=hf
 obtain ⟨n,hn⟩:=hg
 refine ⟨m+n+1,fun x hx => ?_⟩
 have h:1≤ x:=by linarith
 rw [pow_succ']
 refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
   (pow_nonneg (zero_le_one.trans h) (m+n))))
 rw [two_mul]
 exact add_le_add ((hm x hx).trans (pow_le_pow_right₀ h (by omega)))
   ((hn x hx).trans (pow_le_pow_right₀ h (by omega)))
lemma mul (hf:Poly f) (hg:Poly g):Poly (fun x => f x* g x):=by
 obtain ⟨m,hm⟩:=hf
 obtain ⟨n,hn⟩:=hg
 refine ⟨m+n,fun x hx => ?_⟩
 rw [abs_mul,pow_add]
 exact mul_le_mul (hm x hx) (hn x hx) (abs_nonneg _) (pow_nonneg (by linarith) _)
end Poly
def size (A T:Cover L):=A.deg+ (T.deg:ℝ)+ 2
lemma zDr [qa.zbT] (ha:L.d.eval₂ ρ (ρ a)≠ 0) :
   ∃ f,Poly f∧ ∀ A T:Cover L,A.SplitBy T→ T.Regular →
     ∃ F:Frames A,zgP F ρ a≤ f (size A T):=by
 obtain ⟨C,hC,h⟩:=qa.zbT.spec (L.map ρ) (ρ a)
   ((Polynomial.eval_map _ _).trans_ne ha)
 let D:=degree (L.map ρ)
 let N (x:ℝ):=C* x* x+ x* (D+1)
 have pn:Poly N:=((Poly.const C).mul Poly.id |>.mul Poly.id).add
   (Poly.id.mul (Poly.const _))
 refine ⟨fun x => primary (L.map ρ) (ρ a) (N x),?_,?_⟩
 · dsimp only [primary,Echelon.zen]
   repeat' first | exact pn | exact Poly.const _ | apply Poly.add | apply Poly.mul
 intro A T hs hT
 specialize h _ _ (hs.map ρ) (hT.map ρ) D le_rfl (by unfold D degree;omega)
   (2*D+1) (by omega) (by unfold D degree;omega)
 rw [(A.change ρ).deg,(T.change ρ).deg] at h
 have hd:=(A.map ρ).frame.zAi D
 rw [(A.change ρ).deg,show ((D:ℤ)+1).toNat= D+1 by omega] at hd
 let x:=size A T
 have da:(A.deg:ℝ)≤ x:=by unfold x size;linarith
 have dt:(T.deg:ℝ)≤ x:=by unfold x size;linarith
 have hx:1≤ x:=by unfold x size;linarith
 have x0:=zero_le_one.trans hx
 have C0:=zero_le_one.trans hC
 have dim:x* (D+1)≤ N x:=le_add_of_nonneg_left (by positivity)
 have xn:x≤ N x:=(le_mul_of_one_le_right x0 (by simp:(1:ℝ)≤ D+1)).trans dim
 refine zBQ hs hT a ha ?_ ?_ (da.trans xn) (dt.trans xn)
 · exact h.trans ((mul_le_mul
     (mul_le_mul_of_nonneg_left da C0) (log_le_self x0) (log_nonneg hx)
     (mul_nonneg C0 x0)).trans (le_add_of_nonneg_right (by positivity)))
 · exact le_trans (by exact_mod_cast hd)
     ((mul_le_mul_of_nonneg_right da (by positivity:(0:ℝ)≤ D+1)).trans dim)
end Ztv.ze.Cover.zbx
namespace Ztv.ze.Cover
open zbx Arith Real
lemma zbp.zbA [qP] [qa.zbT] :
   zbp:=by
 classical
 intro k _ _ L ρ a ha Z
 have ha':L.d.eval₂ ρ (ρ a)≠ 0:=by simpa using ha
 obtain ⟨f,pf,qS⟩:=zDr ρ a ha'
 obtain ⟨C,hC,w⟩:=qP.family (L.map ρ) (insert (ρ a) Z)
 let D:ℝ:=degree (L.map ρ)
 let arch (x):=front L+ (D+1)*C+ Module.finrank ℚ k* f x
 let fee (x):=(2*D+3)* (C*x)+ f x
 let H x:=1+ arch x+ fee x
 have poly:Poly H:=by
   dsimp only [H,arch,fee]
   repeat' first | exact pf | exact zbx.Poly.const _ | exact zbx.Poly.id | apply zbx.Poly.add | apply zbx.Poly.mul
 obtain ⟨n,p⟩:=poly
 obtain ⟨t,ht⟩:=exists_nat_gt (max C (D+L.d.natDegree))
 let b:=n+t
 have hb:max C (D+L.d.natDegree)≤ b:=ht.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
 obtain ⟨cb,db⟩:=max_le_iff.mp hb
 refine ⟨b,by exact_mod_cast hC.trans cb,?_⟩
 intro A T hs hT
 let x:=size A T
 have x2:2≤ x:=by unfold x size;linarith
 have x1:1≤ x:=by linarith
 have x0:=zero_le_one.trans x1
 obtain ⟨F,hF⟩:=qS _ _ hs hT
 have f0:0≤ f x:=(zdh _).trans hF
 have zcU:=(hs.map ρ).zcU (hT.map ρ)
 rw [(T.change ρ).deg] at zcU
 obtain ⟨l,zh,loss,win⟩:=w T.deg
 have C0:=zero_le_one.trans hC
 have zFa:=zh.mono (mul_le_mul_of_nonneg_left (show log (T.deg+2)≤ log x by
   apply log_le_log (by positivity);unfold x size;linarith) C0)
 have wa:=win (ρ a) (Finset.mem_insert_self ..)
   ((Polynomial.eval_map _ _).trans_ne ha') zcU
 have D0:0≤ D:=Nat.cast_nonneg _
 have fL:0≤ front L:=zof
 have h1:0≤ arch x:=by unfold arch;positivity
 have h2:0≤ fee x:=by unfold fee;positivity
 refine ⟨H x,by unfold H;linarith,
   fun _ => (le_abs_self _).trans ((p _ x2).trans (pow_le_pow_right₀ x1 (Nat.le_add_right ..))),
   zbx.mk F,?_,?_⟩
 · intro m
   refine (zAn ρ F a Z zFa wa (fun y hy hz =>
     win y (Finset.mem_insert_of_mem hy) hz zcU) m).trans ?_
   rw [add_mul,add_right_comm]
   refine add_le_add ?_ ?_
   · refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
       (log_le_self x0) C0) (by positivity)) hF).trans ?_
     exact le_add_of_nonneg_left (add_nonneg zero_le_one h1)
   · rw [← mul_assoc,mul_comm _ C]
     exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _))
       (log_nonneg x1)
 · intro ι side p q R hR hp hd
   refine (zBL ρ F a wa loss ι side p q hR hp hd).trans (exp_le_exp.mpr
     (add_le_add ?_ (mul_le_mul_of_nonneg_right db hR)))
   refine (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans ?_
   change arch x≤ 1+ arch x+ fee x
   linarith only [h2]
lemma zbq.zbA (h:zbp):zbq :=
 zcr.mono h (fun _ => trivial)
end Ztv.ze.Cover
end
end
section
noncomputable section
namespace Ztv.ze.Cover.zoA
open Arith Real
variable {L:Line zb} {g:ℕ} {c:zb} {v:Emb zb} {E:ℝ}
structure zgD (L:Line zb) (g:ℕ) (c:zb) (v:Emb zb) (E:ℝ):Prop where
 nonneg:0≤ E
 arch:v.base= none→ 4≤ exp E
 center:v.abv c≤ exp E
 zjD : ∀ w∈ L.d.roots,v.abv w≤ exp E
 gap : ∀ w∈ L.d.roots,exp (-E)≤ v.abv (c - w)
 zaX:exp (-E)≤ v.abv L.d.leadingCoeff
 degree:exp (-E)≤ v.abv g
def K (L:Line zb):ℝ:=7+ 2* L.d.natDegree
lemma zro (L:Line zb):7≤ K L:=by unfold K;simp
namespace zgD
variable (h:zgD L g c v E)
include h
lemma scale (x:ℝ) (hx:x≤ 7):x* E≤ K L* E :=
 mul_le_mul_of_nonneg_right (hx.trans (zro L)) h.nonneg
lemma ziQ:0≤ K L* E :=
 (zero_mul E).symm.le.trans (h.scale 0 (by norm_num))
lemma add (x y:qw v.base) :
   ‖x+ y‖≤ exp E* max ‖x‖ ‖y‖ := by
 by_cases hv:v.base= none
 · exact (norm_add_le ..).trans (((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
     (two_mul _).symm).trans (mul_le_mul_of_nonneg_right
     ((by norm_num:(2:ℝ)≤ 4).trans (h.arch hv)) (by positivity)))
 · have:=qw.isUltrametricDist hv
   exact (IsUltrametricDist.norm_add_le_max ..).trans (le_mul_of_one_le_left
     (by positivity) (one_le_exp h.nonneg))
lemma close (t:zb) (ht:v.abv t≤ exp E)
   {z:qw v.base} (hz : ‖z - v.hom t‖≤ 1) :
   ‖z‖≤ exp (2*E):=by
 rw [two_mul,exp_add,← sub_add_cancel z (v.hom t)]
 exact (h.add ..).trans (mul_le_mul_of_nonneg_left
   (max_le (hz.trans (one_le_exp h.nonneg)) ht) (exp_nonneg _))
lemma radius:exp (-(2*E))≤ 1 :=
 exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) h.nonneg))
open Polynomial in
lemma lower {z:qw v.base} (hz : ‖z - v.hom c‖ < exp (-(2*E))) :
   exp (-(K L* E))≤ ‖L.d.eval₂ v.hom z‖ := by
 have gap (w) (hw:w∈ (L.d.map v.hom).roots):exp (-(2*E))≤ dist z w:=by
   rw [(IsAlgClosed.splits _).roots_map] at hw
   obtain ⟨u,hu,rfl⟩:=Multiset.mem_map.mp hw
   rw [dist_eq_norm]
   by_contra! he
   refine not_lt_of_ge (h.gap _ hu) ?_
   rw [← Emb.zcO,_root_.map_sub,← sub_add_sub_cancel (v.hom c) z (v.hom u),
     show -E= E + -(2*E) by ring,exp_add]
   refine (h.add ..).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ he) (exp_pos _))
   rwa [norm_sub_rev]
 have hb:=zdv.zor (IsAlgClosed.splits _) (exp_nonneg _) gap
 rw [eval_map,natDegree_map,leadingCoeff_map] at hb
 refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.zaX
   (pow_nonneg (exp_nonneg _) _)).trans hb)
 rw [← exp_nat_mul,← exp_add,exp_le_exp]
 unfold K;linarith only [h.nonneg]
variable {A:Cover L}
lemma disk [qX] (hg:A.jw g) :
   ∃ S W loss,
     A.zdM v.hom (v.hom c) (exp (-(2*E))) S W loss ∧
     exp (-(4*E))≤ W∧ W≤ 1∧ W≤ S ∧
     ∀ n:ℕ,loss n≤ exp ((n+1:ℝ)*E):=by
 have hd : ∀ z,‖z - v.hom c‖ < exp (-(2*E))→ L.d.eval₂ v.hom z≠ 0 :=
   fun _ hz => norm_pos_iff.mp ((exp_pos _).trans_le (h.lower hz))
 by_cases hv:v.base= none
 · have ha:=h.arch hv
   obtain ⟨base,σ⟩:=v
   change base= none at hv
   subst base
   refine ⟨_,_,_,qX.zoI A σ (exp_pos _) hd,?_,
     by linarith only [h.radius],by linarith [exp_pos (-(2*E))],fun n => ?_⟩
   · rw [le_div_iff₀ (by norm_num:(0:ℝ) < 4)]
     refine (mul_le_mul_of_nonneg_left ha (exp_nonneg _)).trans ?_
     rw [← exp_add,exp_le_exp]
     linarith only [h.nonneg]
   · rw [add_mul,one_mul,add_comm _ E,exp_add,exp_nat_mul]
     have h2:2≤ exp E:=by linarith only [ha]
     exact mul_le_mul h2
       ((show (n:ℝ)+1≤ 2^n by exact_mod_cast Nat.lt_two_pow_self).trans
         (pow_le_pow_left₀ (by norm_num) h2 n)) (by positivity) (exp_nonneg _)
 · have:=qw.isUltrametricDist hv
   refine ⟨_,_,_,qX.zpm A v.hom hg (exp_pos _) hd,?_,?_,le_rfl,
     fun n => one_le_exp (mul_nonneg (by positivity) h.nonneg)⟩
   · have hm:=h.degree
     rw [← Emb.zcO,map_natCast] at hm
     rw [show -(4*E) = -(2*E)+ (-E + -E) by ring,exp_add,exp_add,← sq]
     gcongr
   · exact (mul_le_of_le_one_left (by positivity) h.radius).trans (pow_le_one₀ (norm_nonneg _)
       (IsUltrametricDist.norm_natCast_le_one _ _))
variable {B:ℝ} (hs:A.zab v.hom B)
include hs
lemma zev {n:ℕ} {x:A} (hx:x∈ A.W n)
   {t:zb} (ht:v.abv t≤ exp E) (p:A.Pt v.hom)
   (hp : ‖A.z p - v.hom t‖≤ 1) :
   ‖p x‖≤ exp (((n:ℝ)+1)* (K L* E))* A.qA v.hom x:=by
 rw [mul_comm]
 refine (hs.zev hx p).trans (mul_le_mul_of_nonneg_left ?_ (zfo ..))
 refine (pow_le_pow_left₀ (by positivity)
   (max_le (one_le_exp h.ziQ)
     ((h.close t ht hp).trans (exp_le_exp.mpr (h.scale 2 (by norm_num))))) n).trans ?_
 rw [← exp_nat_mul,exp_le_exp]
 exact mul_le_mul_of_nonneg_right (by linarith) h.ziQ
omit h hs in
lemma pay {l a x s y:ℝ} {i:ℕ} (hx:0≤ x) (hs':exp (-l)≤ s)
   (hb:s ^ i* x≤ exp (a* l)* y) :
   x≤ exp ((a+ i)* l)* y:=by
 rw [add_comm a,add_mul,exp_add,mul_assoc,← inv_mul_le_iff₀ (exp_pos _),
   ← exp_neg,← mul_neg,exp_nat_mul]
 exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hs' i) hx).trans hb
open PowerSeries
omit h hs in
lemma zpC (p:A.Fiber (.id _) c) (x:A) (i:ℕ) :
   v.abv (coeff i (A.taylor p.val x)) =
     ‖coeff i (A.taylor (A.zea v.hom p).val x)‖ := by
 rw [zaA,zaA]
 rfl
lemma zqU [qX] (hg:A.jw g) :
   A.jr c v (K L* E):=by
 obtain ⟨S,W,loss,d,lo,up,ws,loss_le⟩:=h.disk hg
 have pos:=(exp_pos _).trans_le lo
 refine ⟨h.ziQ,?_,?_,?_⟩
 · intro n r x hx p i
   rw [zpC,show (n:ℝ)+i+r+1= n+1+r+i by ring]
   refine pay (norm_nonneg _) ((exp_le_exp.mpr (neg_le_neg
     (h.scale 4 (by norm_num)))).trans (lo.trans ws)) ?_
   rw [mul_comm]
   refine d.cauchy (mul_nonneg (exp_nonneg _) (zfo ..)) (fun q hq => ?_)
     (A.zea v.hom p) i
   refine pay (norm_nonneg _) (h.lower hq) ?_
   rw [← zdi]
   exact h.zev hs hx h.center q (hq.le.trans h.radius)
 · intro n x hx M hM hj
   have ht:A.zE v.hom (v.hom c) W x≤ loss n* M:=by
     refine d.qI hx hM fun p i hi => ?_
     refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pos.le up)).trans ?_
     obtain ⟨q,rfl⟩:=(A.zkX (ι:=.id _) v.hom).2 p
     exact (zpC q x i).symm.le.trans (hj (q,⟨i,by omega⟩))
   refine (hs.compare hx (c:=v.hom c) pos (s:=exp (6*E))
     (one_le_exp (mul_nonneg (by norm_num) h.nonneg)) ?_).trans ?_
   · intro z hz
     rw [sub_zero] at hz
     refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_nonneg (6*E)))
     rw [← exp_add,show 6*E + -(4*E)= E+E by ring,exp_add,sub_eq_add_neg]
     refine (h.add ..).trans (mul_le_mul_of_nonneg_left
       (max_le (hz.trans (one_le_exp h.nonneg)) ?_) (exp_nonneg _))
     rw [norm_neg]
     exact h.center
   · rw [mul_comm,← exp_nat_mul]
     refine (mul_le_mul_of_nonneg_left (ht.trans
       (mul_le_mul_of_nonneg_right (loss_le _) hM)) (exp_nonneg _)).trans ?_
     rw [← mul_assoc,← exp_add]
     refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM
     refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.scale 7 le_rfl) (by positivity))
     linarith only [h.nonneg]
 · intro n x hx z hz e he j hj p
   refine (he.zzi (σ:=v.hom) hs hx.1 hj p).trans
     (zbz (mul_nonneg (exp_nonneg _) (zfo ..))
       (h.zev hs hx (t:=z.getD 0) ?_))
   cases z with
   | none => simpa using exp_nonneg E
   | some w => exact h.zjD w ((Polynomial.mem_roots L.ne).mpr (hz w rfl))
omit hs
lemma qI [qX] (hg:A.jw g) :
   A.jr c v (K L* E):=by
 by_cases hv:v.base= none
 · obtain ⟨base,σ⟩:=v
   change base= none at hv
   subst base
   exact h.zqU (qX.complex A σ) hg
 · have:=qw.isUltrametricDist hv
   exact h.zqU (qX.finite ..) hg
end zgD
lemma zjj {x:zb} (hx:x≠ 0) (h:v.abv x⁻¹≤ exp E) :
   exp (-E)≤ v.abv x:=by
 rw [exp_neg]
 rw [map_inv₀] at h
 simpa using (inv_anti₀ (inv_pos.mpr (v.abv.pos hx)) h)
lemma zBT (g:ℕ) :
   ∃ f:Emb zb→ ℝ,
     Emb.zT f (log (g+ 2))∧ (∀ v,v.base= none→ f v≤ 0) ∧
     (g≠ 0 → ∀ v,exp (-(f v))≤ v.abv g):=by
 let d (_:Unit):=(g:zb)⁻¹
 refine ⟨_,(Emb.zbc (Set.finite_range d)).mono ?_,?_,?_⟩
 · change height _≤ _
   have h:=zne zb (g:ℤ)
   simp only [Int.cast_natCast,Int.norm_natCast] at h
   rw [zpp,h]
   exact log_le_log (by positivity) (max_le (by linarith) (by linarith))
 · intro v hv
   refine v.zfW le_rfl fun _ => ?_
   have h:v.abv g= (g:ℝ):=by
     simpa using v.ztP hv (g:ℤ)
   dsimp [d]
   rw [map_inv₀,h,exp_zero]
   cases g
   · norm_num
   · exact inv_le_one_of_one_le₀ (by simp)
 · exact fun hg v => zjj (by exact_mod_cast hg)
     (v.jL (Set.finite_range d) ())
lemma zCR (L:Line zb) (Z:Finset zb) :
   ∃ (b:ℝ) (f:Emb zb→ ℝ),0≤ b∧ Emb.zT f b ∧
     (∀ v,v.base= none→ f v≤ b) ∧
     ∀ c∈ Z,L.d.eval c≠ 0 → ∀ (g:ℕ) v E,f v≤ E→ exp (-E)≤ v.abv g →
       zgD L g c v E:=by
 classical
 let P:=L.d.roots.toFinset
 let d:Z ⊕ P ⊕ (Z × P) ⊕ Unit→ zb:=Sum.elim Subtype.val
   (Sum.elim Subtype.val (Sum.elim
     (fun p => (p.1.val - p.2.val)⁻¹) (fun _ => L.d.leadingCoeff⁻¹)))
 have hd:=Set.finite_range d
 have a:0≤ log 4:=log_nonneg (by norm_num)
 have hb:=(Emb.zbc hd).add (Emb.zdG a)
 obtain ⟨s,_,hs⟩:=hb.zg
 refine ⟨max _ (s none),_,le_max_of_le_left (add_nonneg (zdh d) a),
   hb.mono (le_max_left ..),?_,?_⟩
 · exact fun v hv => le_max_of_le_right (((le_abs_self _).trans (hs v)).trans_eq
     (congrArg s hv))
 intro c hc hz g v E he hdeg
 have h (i):v.abv (d i)≤ exp E :=
   (v.jL hd i).trans (exp_le_exp.mpr
     ((le_add_of_nonneg_right (v.zaE a)).trans he))
 refine ⟨(hb.nonneg v).trans he,?_,h (.inl ⟨c,hc⟩),fun w hw =>
   h (.inr (.inl ⟨w,Multiset.mem_toFinset.mpr hw⟩)),?_,?_,hdeg⟩
 · intro hv
   rw [← log_le_iff_le_exp (by norm_num:(0:ℝ) < 4)]
   simpa [Emb.arch,hv] using (le_add_of_nonneg_left (v.zbw hd)).trans he
 · intro w hw
   have ne:c≠ w:=fun e => hz (e.symm ▸ (Polynomial.mem_roots L.ne).mp hw)
   exact zjj (sub_ne_zero.mpr ne)
     (h (.inr (.inr (.inl (⟨c,hc⟩,⟨w,Multiset.mem_toFinset.mpr hw⟩)))))
 · exact zjj (Polynomial.leadingCoeff_ne_zero.mpr L.ne)
     (h (.inr (.inr (.inr ()))))
end Ztv.ze.Cover.zoA
namespace Ztv.ze.Cover
open zoA Real
lemma qP.zbA [qX]:qP:=by
 constructor
 intro L Z
 obtain ⟨b,f,b0,hf,fa,h⟩:=zCR L Z
 have K1:=(by norm_num:(1:ℝ)≤ 7).trans (zro L)
 have K0:=zero_le_one.trans K1
 refine ⟨K L* (2*b+1),one_le_mul_of_one_le_of_one_le K1 (by linarith),fun g => ?_⟩
 obtain ⟨d,hd,da,dg⟩:=zBT g
 refine ⟨_,((hf.add hd).mul K0).mono ?_,?_,?_⟩
 · rw [mul_assoc]
   refine mul_le_mul_of_nonneg_left ?_ K0
   have l:(1:ℝ) - (2:ℝ)⁻¹≤ log (g+2) :=
     (one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 2)).trans
       (log_le_log (by norm_num) (by linarith))
   linarith only [mul_le_mul_of_nonneg_left l b0]
 · intro v hv
   exact mul_le_mul_of_nonneg_left
     ((add_le_add (fa v hv) (da v hv)).trans (by linarith)) K0
 · intro c hc hz A hg v
   exact (h c hc hz g v _ (le_add_of_nonneg_right (hd.nonneg v))
     ((exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
       (hf.nonneg v)))).trans (dg hg.ne_zero v))).qI hg
end Ztv.ze.Cover
end
end
section
section
lemma Ztv.ze.Cover.qX.zaf :
   Ztv.ze.Cover.qX :=
 @Ztv.ze.Cover.qX.zbA
lemma Ztv.ze.Cover.qP.zaf :
   Ztv.ze.Cover.qP :=
 @Ztv.ze.Cover.qP.zbA
   (@Ztv.ze.Cover.qX.zaf)
lemma Ztv.ze.qa.zbT.zaf :
   Ztv.ze.qa.zbT :=
 @Ztv.ze.qa.zbm.zuB
   (@Ztv.ze.Cover.qP.zaf)
lemma Ztv.ze.Cover.zbp.zaf :
   Ztv.ze.Cover.zbp :=
 @Ztv.ze.Cover.zbp.zbA
   (@Ztv.ze.Cover.qP.zaf)
   (@Ztv.ze.qa.zbT.zaf)
lemma Ztv.ze.Cover.zbq.zaf :
   Ztv.ze.Cover.zbq :=
 @Ztv.ze.Cover.zbq.zbA
   (@Ztv.ze.Cover.zbp.zaf)
end
end
end
open scoped Classical Kronecker
open Filter
open OMA.R_RiemannZetaValues_irrational_seven_R3_H3_R1_H2_R1
open Ztv
open ze Arith
noncomputable section
variable {k:Type} [Field k] {L:Line k} (A T:Cover L)
variable {E:Type} [Field E] (ι:k →+* E) (x:E)

private abbrev Pt (A:Cover L) (ι:k →+* E) :=
 {p:A →+* E // ∀ r,p (algebraMap k A r)= ι r}
private abbrev Fib (A:Cover L) (ι:k →+* E) (x:E) :=
 {p:Pt A ι // p.1 A.t= x}
private def zgO:Pt A ι ≃ A.Pt ι where
 toFun p:=⟨p.1,p.2⟩
 invFun p:=⟨p.toRingHom,p.commutes'⟩
 left_inv _:=rfl
 right_inv _:=rfl
private def asFiber:Fib A ι x ≃ A.Fiber ι x where
 toFun p:=⟨zgO A ι p.1,p.2⟩
 invFun p:=⟨(zgO A ι).symm p.1,p.2⟩
 left_inv _:=rfl
 right_inv _:=rfl

private lemma zpc:A.SplitBy T ↔
   ∃ f:Fin A.deg→ A →ₐ[L.R] T,
     ∀ (E:Type) [Field E] [IsAlgClosed E] (ι:k →+* E) (x:E)
       (p:Fib T ι x) (q:Fib A ι x),∃! i,p.1.1.comp (f i).toRingHom= q.1.1:=by
 apply exists_congr
 intro f
 have eq (E:Type) [Field E] (ι:k →+* E) (x:E) (p:Fib T ι x) (q:Fib A ι x)
     (i:Fin A.deg) :
     Cover.jC (f i) (asFiber T ι x p)= asFiber A ι x q ↔
       p.1.1.comp (f i).toRingHom= q.1.1 :=
   ⟨fun h => congrArg (fun r => r.val.toRingHom) h,
     fun h => Subtype.ext (Sol.ext fun y => DFunLike.congr_fun h y)⟩
 constructor
 · intro h E _ _ ι x p q
   simpa only [eq E ι x p q] using
     ((Function.bijective_iff_existsUnique _).mp (h (asFiber T ι x p)) (asFiber A ι x q))
 · intro h E _ _ ι x p
   apply (Function.bijective_iff_existsUnique _).mpr
   intro q
   exact (existsUnique_congr (eq E ι x ((asFiber T ι x).symm p) ((asFiber A ι x).symm q))).mpr
     (h E ι x _ _)

private abbrev Keys (ρ:k →+* zb) (a:k) (Z:Finset zb) (m:ℕ) :=
 (Σ x:Z,Fib A ρ x.val) × Fib A ρ (ρ a) × Bool × Fin (m+1)
private def zEZ (ρ:k →+* zb) (a:k) (Z:Finset zb) (m:ℕ) :
   Keys A ρ a Z m ≃ Cover.Transfer.Idx A ρ a Z m :=
 Equiv.prodCongr (Equiv.sigmaCongrRight fun x => asFiber A ρ x.val)
   (Equiv.prodCongr (asFiber A ρ (ρ a)) (Equiv.refl _))

set_option maxHeartbeats 3200000 in
lemma toBound (h:Cover.zbq) : ∀ (k:Type) [Field k] [NumberField k] (d:Polynomial k),
 d≠ 0 → ∀ (ρ:k →+* algebraicClosure ℚ ℂ) (a:k),d.eval a≠ 0 →
 ∀ Z:Finset (algebraicClosure ℚ ℂ),(transferOrder d ρ a Z).choose≠ ⊤ := by
 intro k _ _ d hd ρ a ha Z he
 let L:Line k:=⟨d,hd⟩
 obtain ⟨c,hc,H⟩:=h L ρ a ha Z
 have hl:=(transferOrder d ρ a Z).choose_spec.1 c
 rw [he] at hl
 apply (WithTop.coe_lt_top c).not_ge
 apply hl
 refine ⟨hc,?_⟩
 intro A₀ T₀ ra aa pa ba ta ka fa ea rt at' pt bt tt kt ft et ss st nz idx z
 let A:Cover L := @Cover.mk k _ L A₀ ra aa pa ba ta ka fa ea
 let T:Cover L := @Cover.mk k _ L T₀ rt at' pt bt tt kt ft et
 obtain ⟨v,hv,_,u,hu⟩:=H ((zpc A T).mpr ss) ⟨(zpc T T).mpr st,nz⟩
 refine ⟨v,hv,u.u,?_,?_,?_⟩
 · intro E _ _ ι x fin hi b i j
   letI:Fintype (Fib A ι x):=fin
   refine Eq.trans ?_ (u.dual ι hi b i j)
   letI:Fintype (A.Fiber ι x):=Cover.instFintypeFiber A ι x
   exact Fintype.sum_equiv (asFiber A ι x) _ _ (fun _ => rfl)
 · intro τ hk ht h0 m I y F
   let g:Keys A ρ a Z m→ zb:=fun (⟨_,p⟩,q,b,i) =>
     PowerSeries.coeff i.val (∑ j,τ p.1 (u.u b j)* PowerSeries.C (q.1.1 (u.u (!b) j)))
   change zm g≤ _
   refine le_trans (le_of_eq ?_) (hu.height m)
   rw [← zrJ (u.coeffs ρ a Z m) (zEZ A ρ a Z m).surjective]
   apply congrArg zm
   funext i
   obtain ⟨⟨x,p⟩,q,b,i⟩:=i
   have f:=A.zed (zgO A ρ p.1) (τ p.1) (hk _) (ht _) (h0 _)
   change PowerSeries.coeff i.val (∑ j,τ p.1 (u.u b j)* PowerSeries.C (q.1.1 (u.u (!b) j)))= _
   simp_rw [← f]
   rfl
 · intro ι b p q r
   exact hu.arch ι b (zgO A ι p) (asFiber A ι (ι a) q)

end
set_option maxHeartbeats 2000000 in
theorem OMA.solution:OMA.R_RiemannZetaValues_irrational_seven_R3_H3_R1_H2_R1.H2 :=
 ⟨toBound Cover.zbq.zaf,Arith.Local.zxl 2⟩
