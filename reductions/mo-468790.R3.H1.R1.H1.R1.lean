import OMAReductions.R_mo_468790_R3_H1_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- AffineSol
section
section
namespace OAT
variable {R S L M:Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
public structure Sol (ι:R →+* L) (A:Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r:R):toRingHom (algebraMap R A r) = ι r
namespace Sol
variable {ι:R →+* L} {A B:Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
public instance:FunLike (Sol ι A) A L where
  coe x:= x.toRingHom
  coe_injective:= by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have:x = y:= DFunLike.coe_injective h
    cases this
    rfl
public instance:RingHomClass (Sol ι A) A L where
  map_zero x:= map_zero x.toRingHom
  map_one x:= map_one x.toRingHom
  map_add x:= map_add x.toRingHom
  map_mul x:= map_mul x.toRingHom
@[simp] theorem commutes (x:Sol ι A) (r:R):x (algebraMap R A r) = ι r:= x.commutes' r
theorem map_smul (x:Sol ι A) (r:R) (a:A):x (r • a) = ι r * x a:= by
  rw [Algebra.smul_def,map_mul,commutes]
theorem ext {x y:Sol ι A} (h:∀ a,x a = y a):x = y:= DFunLike.ext _ _ h
@[simp] theorem coe_toRingHom (x:Sol ι A):⇑x.toRingHom = x:= rfl
@[simp] theorem coe_mk (x:A →+* L) (hx):⇑(mk (ι:= ι) x hx) = x:= rfl
public def ofEq (x:Sol ι A) {ι':R →+* L} (e:ι = ι'):Sol ι' A :=
  ⟨x.toRingHom,e ▸ x.commutes⟩
@[simp] theorem ofEq_apply (x:Sol ι A) {ι':R →+* L} (e:ι = ι') (a:A) :
    x.ofEq e a = x a:= rfl
public def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x:= { x.toRingHom with commutes':= x.commutes }
  invFun f:= ⟨f.toRingHom,f.commutes⟩
  left_inv _:= rfl
  right_inv _:= rfl
@[simp] theorem equivAlgHom_apply [Algebra R L] (x:Sol (algebraMap R L) A) (a:A) :
    equivAlgHom x a = x a:= rfl
@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x:A →ₐ[R] L) (a:A) :
    equivAlgHom.symm x a = x a:= rfl
public def map (x:Sol ι A) (σ:L →+* M):Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom,fun r => congrArg σ (x.commutes r)⟩
@[simp] theorem map_apply (x:Sol ι A) (σ:L →+* M) (a:A) :
    x.map σ a = σ (x a):= rfl
public def comp (x:Sol ι B) (f:A →ₐ[R] B):Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom,fun r => by simp⟩
@[simp] theorem comp_apply (x:Sol ι B) (f:A →ₐ[R] B) (a:A) :
    x.comp f a = x (f a):= rfl
public def restrictScalars (S:Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x:Sol ι A):Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom,fun s => by rw [IsScalarTower.algebraMap_apply S R A,x.commutes']; rfl⟩
@[simp] theorem restrictScalars_apply (S:Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x:Sol ι A) (a:A) :
    x.restrictScalars S a = x a:= rfl
section Topology
open Topology
variable [TopologicalSpace L]
public instance:TopologicalSpace (Sol ι A):= .induced (fun x => (x:A→ L)) inferInstance
theorem isEmbedding:IsEmbedding fun x:Sol ι A => (x:A→ L) :=
  ⟨⟨rfl⟩,DFunLike.coe_injective⟩
public instance [T2Space L]:T2Space (Sol ι A):= isEmbedding.t2Space
theorem continuous_apply (a:A):Continuous fun x:Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous
theorem continuous_iff {X:Type*} [TopologicalSpace X] (f:X→ Sol ι A) :
    Continuous f ↔ ∀ a,Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff
theorem continuous_comp (f:A →ₐ[R] B) :
    Continuous fun x:Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _
end Topology
open TensorProduct
section Tensor
variable [Algebra R S] {σ:S →+* L}
public def restrictTensor (x:Sol σ (S ⊗[R] A)):Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] theorem restrictTensor_apply (x:Sol σ (S ⊗[R] A)) (a:A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a):= rfl
public noncomputable def extendTensor (x:Sol (σ.comp (algebraMap R S)) A):Sol σ (S ⊗[R] A):= by
  letI:= σ.toAlgebra
  letI:= (σ.comp (algebraMap R S)).toAlgebra
  letI:IsScalarTower R S L:= IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)
@[simp] theorem extendTensor_tmul (x:Sol (σ.comp (algebraMap R S)) A) (s:S) (a:A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a:= by
  let:= σ.toAlgebra
  let:= (σ.comp (algebraMap R S)).toAlgebra
  let:IsScalarTower R S L:= IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a
public noncomputable def tensorEquiv:Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun:= restrictTensor
  invFun:= extendTensor
  left_inv x:= by
    apply Sol.ext; intro v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul s a =>
      rw [extendTensor_tmul,restrictTensor_apply,← Sol.map_smul]
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  right_inv x:= by apply Sol.ext; intro _; simp
public noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv:= tensorEquiv
  continuous_toFun:= (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun:= by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simpa only [map_zero] using continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)
end Tensor
end Sol
end OAT
end
end

-- Arith.Adelic.Defs
section
noncomputable section
namespace OAT.Arith
section
lemma primes_fact (p:Nat.Primes):Fact p.val.Prime:= ⟨p.2⟩
noncomputable local instance _linst_92ea_primes_fact_1:∀ (p:Nat.Primes),Fact (Nat.Prime ↑p):= @_root_.OAT.Arith.primes_fact
public abbrev closureAt:Option Nat.Primes→ Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt:Option Nat.Primes→ Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p:Option Nat.Primes)
public instance:NontriviallyNormedField (closureAt p):= by cases p <;> infer_instance
public instance:NontriviallyNormedField (completedAt p):= by cases p <;> infer_instance
public instance:CharZero (closureAt p):= by cases p <;> infer_instance
public instance:CharZero (completedAt p):= by cases p <;> infer_instance
public instance:IsAlgClosed (closureAt p):= by cases p <;> infer_instance
public instance:IsAlgClosed (completedAt p):= by cases p <;> infer_instance
public instance:CompleteSpace (completedAt p):= by cases p <;> infer_instance
public instance:NormedAlgebra (closureAt p) (completedAt p):= by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p:Option Nat.Primes} (h:p ≠ none) :
    IsUltrametricDist (closureAt p):= by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p:Option Nat.Primes} (h:p ≠ none) :
    IsUltrametricDist (completedAt p):= by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap:DenseRange (algebraMap (closureAt p) (completedAt p)):= by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K:Type*) [Field K] where
  base:Option Nat.Primes
  hom:K →+* closureAt base
namespace Emb
variable {K L:Type*} [Field K] [Field L] (v:Emb K)
public def cHom:K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x:K):v.cHom x = algebraMap _ _ (v.hom x):= rfl
public def abv:AbsoluteValue K ℝ:= NumberField.place v.hom
@[simp] lemma norm_hom (x:K):‖v.hom x‖ = v.abv x:= rfl
@[simp] lemma norm_cHom (x:K):‖v.cHom x‖ = v.abv x:= by
  rw [cHom_apply,norm_algebraMap',norm_hom]
lemma isNonarchimedean (h:v.base ≠ none):IsNonarchimedean v.abv:= by
  have:= closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom,← norm_hom,← norm_hom,map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c:ℝ):ℝ:= if v.base = none then c else 0
@[simp] lemma arch_zero:v.arch 0 = 0:= by simp [arch]
lemma arch_nonneg {c:ℝ} (h:0 ≤ c):0 ≤ v.arch c:= by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c:ℝ} (h:0 ≤ c):v.arch c ≤ c:= by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b:ℝ):v.arch (a + b) = v.arch a + v.arch b:= by
  unfold arch
  split <;> simp
lemma arch_mono:Monotone v.arch:= by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f:K →+* L) (w:Emb L):Emb K:= ⟨w.base,w.hom.comp f⟩
section
variable (f:K →+* L) (w:Emb L)
@[simp] lemma base_comap:(w.comap f).base = w.base:= rfl
lemma hom_comap:(w.comap f).hom = w.hom.comp f:= rfl
lemma cHom_comap:(w.comap f).cHom = w.cHom.comp f:= rfl
@[simp] lemma abv_comap (x:K):(w.comap f).abv x = w.abv (f x):= rfl
@[simp] lemma arch_comap (c:ℝ):(w.comap f).arch c = w.arch c:= rfl
end
public def light (f:Emb K→ ℝ):Prop :=
  ∃ g:Option Nat.Primes→ ℝ,Summable g ∧ ∀ w,|f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι:Type*} (l:Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m:(ι→ ℝ) →ₗ[ℝ] ℝ,∀ f x,Tendsto f l (𝓝 x)→ m f = x:= by
  let C:Submodule ℝ (ι→ ℝ) :=
    { carrier:= {f | ∃ x,Tendsto f l (𝓝 x)}
      zero_mem':= ⟨_,tendsto_const_nhds⟩
      add_mem':= by
        rintro f g ⟨x,hx⟩ ⟨y,hy⟩
        exact ⟨_,hx.add hy⟩
      smul_mem':= by
        rintro c f ⟨x,hx⟩
        exact ⟨_,hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f:C ↦ show ∃ x,Tendsto f.val l (𝓝 x) from f.property)
  let m₁:C →ₗ[ℝ] ℝ :=
    { toFun:= m₀
      map_add':= fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul':= fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m,hm⟩:= m₁.exists_extend
  refine ⟨m,fun f x h ↦ ?_⟩
  have h':f ∈ C:= ⟨_,h⟩
  exact (LinearMap.congr_fun hm ⟨f,h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear:(ι→ ℝ) →ₗ[ℝ] ℝ:= (exists_limLinear l).choose
lemma limLinear_eq {f:ι→ ℝ} {x:ℝ} (h:Tendsto f l (𝓝 x)):limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U:Ultrafilter ι) {f:ι→ ℝ} {S:Set ℝ} (hS:IsCompact S)
    (h:∀ i,f i ∈ S):limLinear (U:Filter ι) f ∈ S:= by
  obtain ⟨x,hx,ht⟩:= hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U:Filter ι),f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x:= x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A:Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i:E →+* F) (σ:E →+* A):∃ τ:F →+* A,τ.comp i = σ:= by
  let:= i.toAlgebra
  let:= σ.toAlgebra
  have:Algebra.IsAlgebraic E F:= Algebra.IsAlgebraic.tower_top (K:= ℚ) E
  let τ:F →ₐ[E] A:= IsAlgClosed.lift
  exact ⟨τ.toRingHom,τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ:E →+* A) :
    Nat.card {τ:F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F:= by
  let:= σ.toAlgebra
  let e:{τ:F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun:= fun τ ↦ { τ.val with commutes':= RingHom.congr_fun τ.property }
      invFun:= fun τ ↦ ⟨τ.toRingHom,τ.comp_algebraMap⟩
      left_inv:= fun _ ↦ rfl
      right_inv:= fun _ ↦ rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i:E →+* F) (f:(E →+* A)→ ℝ) :
    𝔼 τ:F →+* A,f (τ.comp i) = 𝔼 σ,f σ:= by
  classical
  let:= i.toAlgebra
  have fibers (σ:E →+* A) :
      Fintype.card {τ:F →+* A // τ.comp i = σ} = Module.finrank E F:= by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A):ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect,← Fintype.sum_fiberwise' (fun τ:F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const,Finset.card_univ,fibers,nsmul_eq_mul]
  rw [← Finset.mul_sum,← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card,NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F,Nat.cast_mul,
    ← mul_assoc,mul_comm (Module.finrank E F:ℝ)]
end
variable (K:Type*) [Field K] [CharZero K]
public structure Stage where
  field:IntermediateField ℚ K
  fd:FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s:Stage K):NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance:Nonempty (Stage K):= ⟨⟨⊥,inferInstance⟩⟩
public instance:Preorder (Stage K):= Preorder.lift field
public instance:IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field,inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E:Type*} [Field E] [NumberField E] (i:E →+* K) :
    ∀ᶠ s:Stage K in atTop,∀ x,i x ∈ s.field:= by
  let j:= i.toRatAlgHom
  let s₀:Stage K:= ⟨j.fieldRange,j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x,rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s:Stage K) {A:Type*} [Field A] [IsAlgClosed A]
public def lift (σ:s.field →+* A):K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ:s.field →+* A) (x:s.field):s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx:((K →+* A)→ ℝ) →ₗ[ℝ] ℝ where
  toFun f:= 𝔼 τ,f (s.lift τ)
  map_add' f g:= Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f:= (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f:(K →+* A)→ ℝ} {a b:ℝ}
    (h:∀ σ,f σ ∈ Set.Icc a b):s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E:Type*} [Field E] [NumberField E] (i:E →+* K)
    (f:(E →+* A)→ ℝ) (h:∀ x,i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ,f τ:= by
  let j:= i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p:Option Nat.Primes):((K →+* closureAt p)→ ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop:Filter (Stage K)):Filter _)).comp
    (LinearMap.pi (fun s:Stage K ↦ s.approx))
variable {K} {p:Option Nat.Primes}
lemma localMean_mem_Icc {f:(K →+* closureAt p)→ ℝ} {a b:ℝ}
    (h:∀ σ,f σ ∈ Set.Icc a b):localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s:Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E:Type*} [Field E] [NumberField E] (i:E →+* K)
    (f:(E →+* closureAt p)→ ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ,f τ:= by
  rw [localMean,LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p:Option Nat.Primes):(Emb K→ ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p:Option Nat.Primes) (f:Emb K→ ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p,σ⟩):= rfl
variable (K) in
public def mean:(Emb K→ ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s:Finset (Option Nat.Primes) ↦
    ∑ p ∈ s,contribution p))
lemma mean_eq_of_hasSum {f:Emb K→ ℝ} {x:ℝ}
    (h:HasSum (fun p ↦ contribution p f) x):mean K f = x:= by
  rw [mean,LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s:Finset _ ↦ ∑ p ∈ s,contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAT.Arith
end
end

-- Arith.Gauge.Defs
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
public class System (P:Type*) (K:outParam (Type*)) [outParam (Field K)] where
  abv:P→ AbsoluteValue K ℝ
  IsArch:P→ Prop
  nonarch (v:P):¬ IsArch v→ IsNonarchimedean (abv v)
  mean:(P→ ℝ)→ ℝ
  light:(P→ ℝ)→ Prop
export System (abv IsArch mean)
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
public abbrev Light (f:P→ ℝ):Prop:= System.light f
public def arch (v:P) (c:ℝ):ℝ:= if IsArch v then c else 0
public class Laws (P:Type*) {K:outParam (Type*)} [outParam (Field K)] [outParam (System P K)]:Prop where
  light_arch (c:ℝ):Light fun v:P => arch v c
  light_log (x:K):Light fun v:P => log (abv v x)
  light_of_le {f g:P→ ℝ} (hg:Light g)
    (h:∀ v,|f v| ≤ |g v|):Light f
  light_add {f g:P→ ℝ} (hf:Light f) (hg:Light g) :
    Light fun v => f v + g v
  light_mul (c:ℝ) {f:P→ ℝ} (hf:Light f) :
    Light fun v => c * f v
  mean_arch (c:ℝ):mean (fun v:P => arch v c) = c
  product_formula (x:K):mean (fun v:P => log (abv v x)) = 0
  mean_mono {f g:P→ ℝ} (hf:Light f) (hg:Light g)
    (h:∀ v,f v ≤ g v):mean f ≤ mean g
  mean_add {f g:P→ ℝ} (hf:Light f) (hg:Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c:ℝ) {f:P→ ℝ} (hf:Light f) :
    mean (fun v => c * f v) = c * mean f
public structure IsSeminorm (v:P) (g:V→ ℝ):Prop where
  nonneg (x):0 ≤ g x
  add_le (x y):g (x + y) ≤ g x + g y
  smul (a:K) (x):g (a • x) = abv v a * g x
  nonarch:¬ IsArch v→ IsNonarchimedean g
public structure IsGauge (v:P) (g:V→ ℝ):Prop extends IsSeminorm v g where
  bound (f:V →ₗ[K] K):∃ C:ℝ,∀ x,abv v (f x) ≤ C * g x
public structure Good (g:P→ V→ ℝ):Prop where
  seminorm (v):IsSeminorm v (g v)
  upper (x):∃ E,Light E ∧ ∀ v,g v x ≤ exp (E v)
  lower (f:V →ₗ[K] K) :
    ∃ E,Light E ∧ ∀ v x,abv v (f x) ≤ exp (E v) * g v x
public def height (g:P→ V→ ℝ) (x:V):ℝ:= mean fun v => log (g v x)
variable {ι:Type*}
public def frameCost [Fintype ι] [DecidableEq ι] (v:P) (g:V→ ℝ)
    (b a:Basis ι K V):ℝ :=
  (∑ i,log (g (a i))) - log (abv v (b.det a))
public def logDet [Fintype ι] [DecidableEq ι] (v:P) (g:V→ ℝ)
    (b:Basis ι K V):ℝ :=
  ⨅ a,frameCost v g b a
public def cost (g:P→ V→ ℝ):ℝ :=
  if _:FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
public def sup (v:P) (x:ι→ K):ℝ:= ⨆ i,abv v (x i)
public def test (v:P) (f:V →ₗ[K] (ι→ K)) (x:V):ℝ:= sup v (f x)
public def quotient (g:V→ ℝ) (p:V →ₗ[K] W) (y:W):ℝ :=
  sInf (g '' {x | p x = y})
public def copies (g:V→ ℝ) (x:ι→ V):ℝ:= ⨆ i,g (x i)
public def tensor (v:P) (g:V→ ℝ) (h:W→ ℝ) (z:V ⊗[K] W):ℝ :=
  sSup { a | ∃ r,IsSeminorm v r ∧ (∀ x y,r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
public def dual (v:P) (g:V→ ℝ) (f:V →ₗ[K] K):ℝ :=
  ⨆ x,abv v (f x) / g x
public def Detect (g:P→ V→ ℝ) (E:P→ ℝ):Prop :=
  ∀ S:Submodule K V,S ≠ ⊥ →
    ∃ f:V →ₗ[K] K,(∃ x ∈ S,f x ≠ 0) ∧
      ∀ v,∀ x ∈ S,abv v (f x) ≤ exp (E v) * g v x
end OAT.Arith.Gauge
end
end
end

-- Arith.Geometry.Transfer
section
section
noncomputable section
namespace OAT.Arith
open Module Matrix
open scoped InnerProductSpace
public def gaussian:Subring ℂ:= GaussianInt.toComplex.range
theorem mem_gaussian {z:ℂ} :
    z ∈ gaussian ↔ ∃ a b:ℤ,z = a + b * Complex.I:= by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,_,GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩,GaussianInt.toComplex_def' ..⟩
theorem I_mem_gaussian:Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0,1,by simp⟩
public class TransferLaws:Prop where
  euclidean {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ:Submodule ℤ E) (x:E) (H:ℝ) (hH:0 < H)
      (hx:∀ y:E,‖y‖ ≤ H →
        (∀ z ∈ Γ,∃ n:ℤ,⟪y,z⟫_ℝ = n)→ ∃ n:ℤ,|⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ,‖z - x‖ ≤ (finrank ℝ E:ℝ)^2 / H
  real {ι:Type} [Fintype ι]
      (Γ:Submodule ℤ (ι→ ℝ)) (x:ι→ ℝ) (H:ℝ) (hH:0 < H)
      (hx:∀ y:ι→ ℝ,(∀ i,|y i| ≤ H) →
        (∀ z ∈ Γ,∃ n:ℤ,y ⬝ᵥ z = n)→ ∃ n:ℤ,|y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ,‖z - x‖ ≤ (Fintype.card ι:ℝ)^2 / H
  torus {ι κ:Type} [Fintype ι] [Fintype κ]
      (X:Matrix ι κ ℂ) (y:ι→ ℂ) (B ε:ℝ) (hB:0 < B) (hε:0 < ε)
      (hy:∀ p:ι→ ℂ,(∀ i,p i ∈ gaussian) →
        (∀ i,ε * ‖p i‖ ≤ 100 * ((Fintype.card ι:ℝ)+1)^3) →
        (∀ j,B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι:ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z:κ→ ℂ,(∀ j,‖z j‖ ≤ B) ∧
        ∀ i,∃ g ∈ gaussian,‖y i - (X *ᵥ z) i - g‖ ≤ ε
end OAT.Arith
end
end
end

-- Arith.Place.Defs
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAT.Arith
variable (K:Type*) [Field K] [NumberField K]
public abbrev FinPlace:= HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v:InfinitePlace K)
| fin (v:FinPlace K)
variable {K}
variable {L:Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v:FinPlace K)
public def resPrime:Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ),Nat.absNorm_under_prime _⟩
lemma resPrime_mem:(v.resPrime.val:𝓞 K) ∈ v.asIdeal:= Int.absNorm_under_mem _
lemma intCast_mem (n:ℤ):(n:𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val:ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n:ℕ):(n:𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n:= by
  rw [← Int.cast_natCast,v.intCast_mem,Int.natCast_dvd_natCast]
lemma prime_mem_iff (n:ℕ) (hn:n.Prime) :
    (n:𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n:= by
  rw [natCast_mem,Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int:v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val:ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
public abbrev place:Place K:= .fin v
public def e:ℕ:= v.asIdeal.ramificationIdx ℤ
public def f:ℕ:= v.asIdeal.inertiaDeg ℤ
public def deg:ℕ:= v.e * v.f
lemma e_pos:0 < v.e:= by
  let:AddMonoid.FG (𝓞 K):= AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos:0 < v.f:= by
  let:AddMonoid.FG (𝓞 K):= AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos:0 < v.deg:= Nat.mul_pos v.e_pos v.f_pos
public def mathlib:FinitePlace K:= FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq:Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg:ℝ)⁻¹):= by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv:AbsoluteValue K ℝ where
  toFun x:= v.mathlib.val x ^ (v.deg:ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r:ℝ => r ^ (v.deg:ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x:= Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h,inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _:= v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean:IsNonarchimedean v.abv:= v.isNonarchimedean'
lemma abv_pow_deg (x:K):v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
public def comap (g:K →+* L) (w:FinPlace L):FinPlace K :=
  letI:= g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g:K →+* L) (w:FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g):= rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g:K →+* L) (w:FinPlace L) (x:𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal:= Iff.rfl
@[simp] lemma resPrime_comap (g:K →+* L) (w:FinPlace L) :
    (w.comap g).resPrime = w.resPrime:= by
  apply Subtype.ext
  have h:= (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal,map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
public abbrev PPlace (K:Type*) [Field K] [NumberField K] (p:ℕ) :=
  {v:FinPlace K // v.resPrime.val = p}
variable {p:ℕ}
namespace PPlace
public def place (v:PPlace K p):Place K:= .fin v.val
public def comap (g:K →+* L) (w:PPlace L p):PPlace K p :=
  ⟨w.val.comap g,by simpa using w.property⟩
end PPlace
namespace Place
variable (v:Place K)
public def abv:AbsoluteValue K ℝ:= match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg:ℕ:= match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base:Option Nat.Primes:= match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf:Prop:= v.base = none
public def weight:ℝ:= v.deg / (Module.finrank ℚ K:ℝ)
section
variable (w:InfinitePlace K) (z:FinPlace K)
@[simp] lemma abv_inf:(inf w).abv = w.val:= rfl
@[simp] lemma abv_fin:(fin z).abv = z.abv:= rfl
omit [NumberField K] in
@[simp] lemma deg_inf:(inf w).deg = w.mult:= rfl
omit [NumberField K] in
@[simp] lemma deg_fin:(fin z).deg = z.deg:= rfl
@[simp] lemma base_inf:(inf w).base = none:= rfl
@[simp] lemma base_fin:(fin z).base = some z.resPrime:= rfl
@[simp] lemma isInf_inf:(inf w).IsInf:= rfl
@[simp] lemma not_isInf_fin:¬(fin z).IsInf:= Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAT.Arith.FinPlace.place_eq:z.place = fin z:= rfl
end
lemma deg_pos:0 < v.deg:= by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos:0 < v.weight:= by
  rw [weight]
  have:= v.deg_pos
  have:0 < Module.finrank ℚ K:= Module.finrank_pos
  positivity
lemma isNonarchimedean (h:¬v.IsInf):IsNonarchimedean v.abv:= by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
public def comap (f:K →+* L) (w:Place L):Place K:= match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f:K →+* L) (z:InfinitePlace L) :
    (inf z).comap f = inf (z.comap f):= rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f:K →+* L) (z:FinPlace L) :
    (fin z).comap f = fin (z.comap f):= rfl
@[simp] lemma base_comap (f:K →+* L) (w:Place L) :
    (w.comap f).base = w.base:= by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f:K →+* L) (w:Place L) :
    (w.comap f).IsInf ↔ w.IsInf:= by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v:FinPlace K) (x:𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal:= by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne',v.abv_pow_deg,mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v:Place K)
lemma exists_one_lt_abv:∃ x,1 < v.abv x:= by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K),?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val:K)⁻¹,?_⟩
    have h:= (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0:= w.resPrime.property.ne_zero
    rw [map_inv₀,one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
public structure Completion where
  toRaw:AbsoluteValue.Completion v.abv
public def completionEquivRaw:v.Completion ≃ v.abv.Completion where
  toFun:= Completion.toRaw
  invFun:= Completion.mk
  left_inv _:= rfl
  right_inv _:= rfl
public instance:NormedField v.Completion :=
  letI:NormedField v.Completion:= fast_instance% v.completionEquivRaw.normedField
  let e:v.Completion ≃+* v.abv.Completion :=
    { toEquiv:= v.completionEquivRaw
      map_mul':= fun _ _ => rfl
      map_add':= fun _ _ => rfl }
  let f:= e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance:NormedField v.Completion) with
    ratCast:= fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def:= fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul:= fun q y => (⟨algebraMap K v.abv.Completion q⟩:v.Completion) * y
    qsmul_def:= fun _ _ => rfl }
public def completionEquiv:v.Completion ≃+* v.abv.Completion :=
  { toEquiv:= v.completionEquivRaw
    map_mul':= fun _ _ => rfl
    map_add':= fun _ _ => rfl }
public instance:Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul:= fun x y => (⟨algebraMap K v.abv.Completion x⟩:v.Completion) * y }
public instance:CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry:Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance:CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x:K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap:DenseRange (algebraMap K v.Completion):= by
  let e:v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv,Isometry.of_dist_eq fun _ _ => rfl⟩
  have h:= e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y,rfl⟩
  exact ⟨y.ofAbs,rfl⟩
public instance:NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x,hx⟩:= v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x,by simpa⟩⟩
lemma isUltrametricDist (h:¬v.IsInf):IsUltrametricDist v.Completion:= by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y:v.Completion,‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add,norm_algebraMap] using v.isNonarchimedean h a b
public instance (z:FinPlace K):IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z:PPlace K p):IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F:Type*} [NormedField F] [CompleteSpace F] (f:K →+* F)
    (hf:∀ x,‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend:v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry:Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x:K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x:v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖:= by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v:PPlace K p)
@[simp] lemma abv_place:v.place.abv = v.val.abv:= rfl
@[simp] lemma deg_place:v.place.deg = v.val.deg:= rfl
@[simp] lemma base_place:v.place.base = some v.val.resPrime:= rfl
@[simp] lemma not_isInf:¬v.place.IsInf:= Option.some_ne_none _
end PPlace
end OAT.Arith
end
end
end

-- Basic
section
namespace OAT
public noncomputable abbrev qbar:IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance:IsAlgClosure ℚ qbar:= algebraicClosure.isAlgClosure ℚ ℂ
public instance:IsAlgClosed qbar:= IsAlgClosure.isAlgClosed ℚ
end OAT
end

-- Curves.AlgebraDefs
section
section
noncomputable section
open KaehlerDifferential
namespace OAT.Curves
public class SmoothCurve (k A:Type*) [Field k] [CommRing A] [Algebra k A]:Prop
    extends Algebra.Smooth k A where
  rankAtStalk:Module.rankAtStalk (R:= A) Ω[A⁄k] = 1
public abbrev HdR (k A:Type*) [Field k] [CommRing A] [Algebra k A] :=
  Ω[A⁄k] ⧸ LinearMap.range (D k A).toLinearMap
public abbrev classOf (k A:Type*) [Field k] [CommRing A] [Algebra k A] :
    Ω[A⁄k] →ₗ[k] HdR k A :=
  Submodule.mkQ _
end OAT.Curves
end
end
end

-- Shared.Compound
section
noncomputable section
namespace OAT.CauchyBinet
open Matrix Polynomial
variable {R m n:Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem coeff_det_one_add_X_smul_card (M:Matrix n n R) :
    (Matrix.det (1 + (X:R[X]) • M.map C)).coeff (Fintype.card n) = M.det:= by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets:(Finset.univ:Finset n).powersetCard (Fintype.card n) =
      {Finset.univ}:= by
    ext s
    simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets,Finset.sum_singleton]
  let e:(Finset.univ:Finset n) ≃ n :=
    { toFun:= Subtype.val
      invFun:= fun i => ⟨i,Finset.mem_univ i⟩
      left_inv:= fun _ => rfl
      right_inv:= fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M
theorem det_one_add_X_mul_comm (A:Matrix n m R) (B:Matrix m n R) :
    Matrix.det (1 + (X:R[X]) • (A * B).map C) =
      Matrix.det (1 + (X:R[X]) • (B * A).map C):= by
  simpa only [Matrix.smul_mul,Matrix.mul_smul,← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X:R[X]) • A.map C) (B.map C)
theorem det_mul_eq_sum_principal_minors (A:Matrix n m R) (B:Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ:Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val:s→ m) (Subtype.val:s→ m)):= by
  rw [← coeff_det_one_add_X_smul_card (A * B),det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
end OAT.CauchyBinet
section
open Set (powersetCard)
variable {m n p R S:Type*} {k l:ℕ}
namespace OAT
public def enumSubEquiv (I:powersetCard m k):Fin k ≃ (I.val:Finset m) :=
  Fintype.equivOfCardEq (by simp)
public def enumSub (I:powersetCard m k):Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)
@[simp]
theorem coe_enumSubEquiv (I:powersetCard m k) (i:Fin k) :
    (enumSubEquiv I i:m) = enumSub I i :=
  rfl
theorem enumSub_mem (I:powersetCard m k) (i:Fin k) :
    enumSub I i ∈ I :=
  (enumSubEquiv I i).property
@[simp]
theorem range_enumSub (I:powersetCard m k):Set.range (enumSub I) = I:= by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact enumSub_mem I i
  · intro hx
    refine ⟨(enumSubEquiv I).symm ⟨x,hx⟩,?_⟩
    rw [← coe_enumSubEquiv,Equiv.apply_symm_apply]
theorem prod_enumSub {M:Type*} [CommMonoid M] (I:powersetCard m k) (f:m→ M) :
    ∏ i,f (enumSub I i) = ∏ x ∈ I.val,f x:= by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)
theorem sum_enumSub {M:Type*} [AddCommMonoid M] (I:powersetCard m k) (f:m→ M) :
    ∑ i,f (enumSub I i) = ∑ x ∈ I.val,f x:= by
  exact ((enumSubEquiv I).sum_comp (fun x => f x.val)).trans (Finset.sum_coe_sort _ _)
end OAT
namespace Matrix
open OAT
variable [CommRing R]
theorem cauchyBinet [Fintype m] (A:Matrix (Fin k) m R) (B:Matrix m (Fin k) R) :
    (A * B).det = ∑ I:powersetCard m k,
      (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det:= by
  classical
  rw [CauchyBinet.det_mul_eq_sum_principal_minors,Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s,(Finset.mem_powersetCard.mp hs).2⟩,Finset.mem_univ _,rfl⟩
  · intro I _
    rw [mul_comm,← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl
public def compound (k:ℕ) (A:Matrix m n R) :
    Matrix (powersetCard m k) (powersetCard n k) R :=
  .of fun I J => (A.submatrix (enumSub I) (enumSub J)).det
theorem compound_apply (A:Matrix m n R)
    (I:powersetCard m k) (J:powersetCard n k) :
    A.compound k I J = (A.submatrix (enumSub I) (enumSub J)).det :=
  rfl
theorem compound_mul [Fintype n] (k:ℕ) (A:Matrix m n R) (B:Matrix n p R) :
    (A * B).compound k = A.compound k * B.compound k:= by
  ext I J
  exact cauchyBinet (A.submatrix (enumSub I) id) (B.submatrix id (enumSub J))
theorem compound_transpose (k:ℕ) (A:Matrix m n R) :
    A.transpose.compound k = (A.compound k).transpose:= by
  ext I J
  exact det_transpose _
theorem compound_map [CommRing S] {F:Type*} [FunLike F R S] [RingHomClass F R S]
    (k:ℕ) (A:Matrix m n R) (f:F) :
    (A.map f).compound k = (A.compound k).map f:= by
  ext I J
  exact ((f:R →+* S).map_det (A.submatrix _ _)).symm
theorem compound_diagonal [DecidableEq m] (k:ℕ) (d:m→ R) :
    (diagonal d).compound k =
      diagonal (fun I => ∏ x ∈ I.val,d x):= by
  ext I J
  rw [compound_apply]
  by_cases h:I = J
  · subst J
    rw [diagonal_apply_eq,submatrix_diagonal d _ (enumSub I).injective,det_diagonal]
    exact prod_enumSub I d
  · rw [diagonal_apply_ne _ h]
    obtain ⟨x,hx,hx'⟩:= (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h
    obtain ⟨i,rfl⟩:x ∈ Set.range (enumSub I):= range_enumSub I ▸ hx
    apply det_eq_zero_of_row_eq_zero i
    intro j
    exact diagonal_apply_ne _ (fun he => hx' (he.symm ▸ enumSub_mem J j))
@[simp]
theorem compound_one [DecidableEq m] (k:ℕ) :
    (1:Matrix m m R).compound k = 1:= by
  simpa using compound_diagonal k (1:m→ R)
section square
variable [DecidableEq m] [Fintype m] {A:Matrix m m R}
theorem compound_isUnit (k:ℕ) (hA:IsUnit A):IsUnit (A.compound k):= by
  apply IsUnit.of_mul_eq_one (A⁻¹.compound k)
  rw [← compound_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA),compound_one]
theorem compound_isUnit_det (k:ℕ) (hA:IsUnit A.det):IsUnit (A.compound k).det :=
  (isUnit_iff_isUnit_det _).mp (compound_isUnit k ((isUnit_iff_isUnit_det _).mpr hA))
theorem compound_inv (k:ℕ) (hA:IsUnit A.det) :
    (A⁻¹).compound k = (A.compound k)⁻¹:= by
  symm
  apply inv_eq_right_inv
  rw [← compound_mul,mul_nonsing_inv _ hA,compound_one]
end square
theorem jacobi_blocks [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A B:Matrix (m ⊕ n) (m ⊕ n) R) (h:A * B = 1) :
    A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det:= by
  rw [← fromBlocks_toBlocks A,← fromBlocks_toBlocks B,
    fromBlocks_multiply,← fromBlocks_one] at h
  have eq :
      A * fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1:Matrix n n R) =
        fromBlocks (1:Matrix m m R) A.toBlocks₁₂ 0 A.toBlocks₂₂:= by
    conv_lhs => rw [← fromBlocks_toBlocks A,fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.mul_one,zero_add]
    congr 1
    · exact congrArg toBlocks₁₁ h
    · exact congrArg toBlocks₂₁ h
  apply_fun det at eq
  simpa only [det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,mul_one,one_mul]
    using eq
section Jacobi
variable [DecidableEq m] [Fintype m] (h:l + k = Fintype.card m)
public def _root_.OAT.enumSubCompl (h:l + k = Fintype.card m)
    (I:powersetCard m k):(Fin k ⊕ Fin l) ≃ m :=
  (Equiv.sumCongr (enumSubEquiv I)
      ((enumSubEquiv (Set.powersetCard.compl h I)).trans
        (Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_compl))).trans
    (Equiv.sumCompl (fun x => x ∈ I.val))
theorem det_submatrix_equivs [DecidableEq n] [Fintype n] (r c:n ≃ m)
    (A:Matrix m m R) :
    (A.submatrix r c).det = (Equiv.Perm.sign (c.symm.trans r):ℤ) * A.det:= by
  rw [← det_permute,← det_submatrix_equiv_self c (A.submatrix _ id)]
  congr 1
  ext
  simp
theorem compound_inv_apply {A:Matrix m m R} (hA:IsUnit A.det)
    (I J:powersetCard m k) :
    (Equiv.Perm.sign ((enumSubCompl h I).symm.trans (enumSubCompl h J)):ℤ) * A.det *
        (A⁻¹).compound k I J =
      A.compound l (Set.powersetCard.compl h J) (Set.powersetCard.compl h I):= by
  rw [← det_submatrix_equivs]
  exact jacobi_blocks _ ((A⁻¹).submatrix (enumSubCompl h I) (enumSubCompl h J)) (by
    rw [submatrix_mul_equiv,mul_nonsing_inv A hA,submatrix_one _ (enumSubCompl h J).injective])
end Jacobi
theorem det_mul_expand_cols [Fintype n] [DecidableEq m] [Fintype m]
    (A:Matrix m n R) (B:Matrix n m R) :
    (A * B).det = ∑ x:m→ n,(A.submatrix id x).det * ∏ i,B (x i) i:= by
  simp only [det_apply',mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib,Finset.mul_sum,
    Finset.sum_mul,submatrix_apply,id_eq,mul_assoc]
  rw [Finset.sum_comm]
section exteriorQuot
public def exteriorQuot (m:Type*) (k:ℕ) (R:Type*) [DecidableEq m] [CommRing R] :
    Matrix (powersetCard m k) (Fin k→ m) R :=
  .of fun I x => ((1:Matrix m m R).submatrix (enumSub I) x).det
variable [DecidableEq m]
theorem exteriorQuot_map [CommRing S] {F:Type*} [FunLike F R S] [RingHomClass F R S]
    (f:F) :
    (exteriorQuot m k R).map f = exteriorQuot m k S:= by
  ext I x
  have e:(1:Matrix m m R).map f = 1 :=
    Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)
  simp only [exteriorQuot,map_apply,of_apply]
  rw [← e]
  exact (f:R →+* S).map_det _
variable [Fintype m]
theorem exteriorQuot_right_inv :
    ∃ Q:Matrix (Fin k→ m) (powersetCard m k) R,exteriorQuot m k R * Q = 1:= by
  refine ⟨(1:Matrix (Fin k→ m) (Fin k→ m) R).submatrix (Equiv.refl _) (fun I => enumSub I),?_⟩
  rw [Matrix.mul_submatrix_one]
  exact compound_one k
theorem exteriorQuot_surjective:Function.Surjective (exteriorQuot m k R).mulVec:= by
  obtain ⟨Q,h⟩:= exteriorQuot_right_inv (m:= m) (k:= k) (R:= R)
  exact fun x => ⟨Q.mulVec x,by rw [mulVec_mulVec,h,one_mulVec]⟩
theorem compound_times_exteriorQuot [Fintype n] [DecidableEq n] (k:ℕ) (A:Matrix m n R) :
    A.compound k * exteriorQuot n k R =
      exteriorQuot m k R * of (fun x y => ∏ i,A (x i) (y i)):= by
  ext I y
  calc
    _ = ((A * (1:Matrix n n R)).submatrix (enumSub I) y).det :=
      (cauchyBinet (A.submatrix (enumSub I) id) ((1:Matrix n n R).submatrix id y)).symm
    _ = (((1:Matrix m m R) * A).submatrix (enumSub I) y).det:= by rw [Matrix.mul_one,Matrix.one_mul]
    _ = _:= det_mul_expand_cols ((1:Matrix m m R).submatrix (enumSub I) id) (A.submatrix id y)
end exteriorQuot
theorem compound_weight_eq {W:Type*} [AddCommMonoid W]
    {w:m→ W} {v:n→ W} {A:Matrix m n R}
    (h:∀ i j,A i j ≠ 0→ w i = v j)
    (I:powersetCard m k) (J:powersetCard n k) (hne:A.compound k I J ≠ 0) :
    ∑ x ∈ I.val,w x = ∑ y ∈ J.val,v y:= by
  rw [compound_apply,det_apply'] at hne
  obtain ⟨σ,-,hs⟩:= Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← sum_enumSub I,← sum_enumSub J,← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i hi
  apply h
  intro he
  apply hs
  rw [Finset.prod_eq_zero hi he,mul_zero]
end Matrix
end
end
end

-- Shared.MvPolynomial.Coefficient
section
namespace MvPolynomial
variable {σ R:Type*} [CommSemiring R]
theorem coeff_add_apply (m:σ →₀ ℕ) (p q:MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q:= by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m:σ →₀ ℕ):coeff m (0:MvPolynomial σ R) = 0:= by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m:σ →₀ ℕ) (i:σ) :
    coeff m (X i:MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n:σ →₀ ℕ) (a:R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q:MvPolynomial σ R) (m:σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S:Type*} [SMulZeroClass S R]
    (m:σ →₀ ℕ) (a:S) (p:MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T:Type*} [CommRing T] (m:σ →₀ ℕ)
    (p:MvPolynomial σ T):coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T:Type*} [CommRing T] (m:σ →₀ ℕ)
    (p q:MvPolynomial σ T):coeff m (p - q) = coeff m p - coeff m q:= by
  rw [sub_eq_add_neg,coeff_add_apply,coeff_neg_apply,← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m:σ →₀ ℕ) :
    coeff m (1:MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T:Type*} [CommSemiring T] (f:R →+* T)
    (p:MvPolynomial σ R) (m:σ →₀ ℕ):coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I:Type*} (s:Finset I) (f:I→ MvPolynomial σ R)
    (m:σ →₀ ℕ):coeff m (∑ i ∈ s,f i) = ∑ i ∈ s,coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m:σ →₀ ℕ) (a:R) :
  coeff m (C a:MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m:σ →₀ ℕ) (a:R) (p:MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m:σ →₀ ℕ) (i:σ)
    (p:MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end

-- Shared.ZariskiCurve
section
section
noncomputable section
namespace OAT
variable {K ι:Type*} [Field K]
public def zcl (S:Set (ι→ K)):Set (ι→ K) :=
  {x | ∀ p:MvPolynomial ι K,(∀ y ∈ S,MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}
theorem subset_zcl (S:Set (ι→ K)):S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx
@[simp] theorem zcl_idem (S:Set (ι→ K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)
theorem mapsTo_zcl_of_polynomial {κ:Type*}
    (f:κ→ MvPolynomial ι K) {S:Set (ι→ K)} {T:Set (κ→ K)}
    (hf:Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T):= by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)
theorem mapsTo_zcl_of_mul (s:ι→ K) {S:Set (ι→ K)}
    (hs:Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S):= by
  let f (i:ι):MvPolynomial ι K:= MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x:ι→ K) (i:ι):MvPolynomial.eval x (f i) = s i * x i:= by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S:= S) (T:= S)
    (by simpa only [heval] using hs)
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c:ι→ Polynomial K) {S:Set (ι→ K)}
    (hc:∀ t:K,t ≠ 0→ (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S:= by
  intro p hp
  let f:Polynomial K:= p.eval₂ Polynomial.C c
  have heval (t:K):f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p:= by
    have hC:(Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K:= by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl,MvPolynomial.polynomial_eval_eval₂,hC,
      MvPolynomial.eval₂_id]
  have hf:f = 0:= by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0:K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval,hf,Polynomial.eval_zero]
open MvPolynomial
theorem zcl_eq_zeroLocus (S:Set (ι→ K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl
theorem zcl_mono {S T:Set (ι→ K)} (h:S ⊆ T):zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)
theorem mem_zcl_iff {S:Set (ι→ K)} {x:ι→ K} :
    x ∈ zcl S ↔ ∀ p:MvPolynomial ι K,(∀ y ∈ S,eval y p = 0)→ eval x p = 0 :=
  Iff.rfl
theorem zcl_subset_zcl {S T:Set (ι→ K)} (h:S ⊆ zcl T):zcl S ⊆ zcl T:= by
  simpa using zcl_mono h
@[simp] theorem zcl_univ:zcl (Set.univ:Set (ι→ K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)
@[simp] theorem zcl_empty:zcl (∅:Set (ι→ K)) = ∅:= by
  simp [zcl_eq_zeroLocus,vanishingIdeal_empty]
theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S:Set (ι→ K)) :
    IsClosed (zcl S):= by
  simp only [zcl,Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)
theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S:Set (ι→ K)):closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)
theorem zcl_pi (s:ι→ Set K) (hs:∀ i,(s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ:= by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp),map_zero]
theorem mem_zcl_of_grid {σ:Type*} {S:Set (ι→ K)} (P:ι→ MvPolynomial σ K)
    (s:σ→ Set K) (hs:∀ i,(s i).Infinite)
    (h:∀ x:σ→ K,(∀ i,x i ∈ s i)→ (eval x ∘ P) ∈ S) (y:σ→ K) :
    (eval y ∘ P) ∈ zcl S:= by
  apply mapsTo_zcl_of_polynomial P (S:= Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]
theorem mem_zcl_of_map_grid {k σ:Type*} [Field k] {S:Set (ι→ K)} (φ:k →+* K)
    (P:ι→ MvPolynomial σ k) (s:σ→ Set k) (hs:∀ i,(s i).Infinite)
    (h:∀ x:σ→ k,(∀ i,x i ∈ s i)→ (φ ∘ eval x ∘ P) ∈ S) (y:σ→ K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S:= by
  have he:eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx
variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x:K | IsOfFinOrder x}:= by
  intro hc
  let:= hc.fintype
  let S:= {x:K | IsOfFinOrder x}
  let f (x:S):S:= ⟨x.val ^ 2,IsOfFinOrder.pow x.property⟩
  have hf:Function.Injective f:= by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩:= IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x,IsOfFinOrder.of_pow hy (by decide)⟩,rfl⟩
  have hneg:IsOfFinOrder (-1:K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by simp⟩
  have h:f ⟨-1,hneg⟩ = f ⟨1,IsOfFinOrder.one⟩:= by simp [f]
  have hn:(-1:K) = 1:= congrArg Subtype.val (hf h)
  exact (by norm_num:(-1:K) ≠ 1) hn
lemma isIntegral_root {x:K} (hx:IsOfFinOrder x):IsIntegral ℤ x:= by
  obtain ⟨n,hn,h⟩:= hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
end OAT
end
end
end

-- Tensor.Dual.SplitPower
section
section
noncomputable section
namespace OAT.Tensor.Dual
open Polynomial Finset
section SplitPower
variable {I R S:Type*} [CommSemiring R] [CommSemiring S]
public def splitPower (n j:ℕ) (a b:I→ R) (i:Fin n→ I):R :=
  (∏ k,(C (a (i k)) + X * C (b (i k)))).coeff j
lemma coeff_prod_affine [DecidableEq I] (s:Finset I) (a b:I→ R) (j:ℕ) :
    (∏ k ∈ s,(C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j,(∏ k ∈ t,b k) * ∏ k ∈ s \ t,a k:= by
  have h:s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card):= by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add,finsetSum_coeff,h,Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib,prod_const,mul_assoc,← _root_.map_prod C,← _root_.map_prod C,
    ← _root_.map_mul C,mul_comm,coeff_C_mul_X_pow]
lemma splitPower_sum (n j:ℕ) (a b:I→ R) (i:Fin n→ I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j,(∏ k ∈ s,b (i k)) * ∏ k ∈ univ \ s,a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j
lemma splitPower_sum_ite (n j:ℕ) (a b:I→ R) (i:Fin n→ I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j,∏ k,if k ∈ s then b (i k) else a (i k):= by
  have h (s:Finset (Fin n)):univ \ s = univ.filter (· ∉ s):= by ext; simp
  simp [splitPower_sum,Finset.prod_ite,h]
lemma map_splitPower (φ:R →+* S) (n j:ℕ) (a b:I→ R) (i:Fin n→ I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i:= by
  unfold splitPower
  rw [← coeff_map,Polynomial.map_prod]
  simp
lemma splitPower_perm (n j:ℕ) (a b:I→ R) (i:Fin n→ I) (e:Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i:= by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl
lemma splitPower_zero (n:ℕ) (a b:I→ R) (i:Fin n→ I) :
    splitPower n 0 a b i = ∏ k,a (i k):= by
  simp [splitPower_sum]
lemma splitPower_of_lt {n j:ℕ} (h:n < j) (a b:I→ R) (i:Fin n→ I) :
    splitPower n j a b i = 0:= by
  rw [splitPower_sum,Finset.powersetCard_eq_empty.mpr (by simpa using h),Finset.sum_empty]
lemma splitPower_smul_right (n j:ℕ) (a b:I→ R) (z:R) (i:Fin n→ I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i:= by
  rw [splitPower_sum,splitPower_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib,(mem_powersetCard.mp hs).2,mul_assoc]
lemma splitPower_smul_left (n j:ℕ) (a b:I→ R) (z:R) (i:Fin n→ I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i:= by
  rw [splitPower_sum,splitPower_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib,Finset.card_sdiff_of_subset,(mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _
end SplitPower
section SplitDot
variable {I R S:Type*} [Finite I] [CommRing R] [CommRing S] {n:ℕ}
public def splitDot (f:(Fin n→ I)→ ℤ) (j:ℕ) (a b:I→ R):R :=
  letI:= Fintype.ofFinite (Fin n→ I)
  ∑ i,(f i:R) * splitPower n j a b i
lemma splitDot_sum [inst:Fintype (Fin n→ I)] (f:(Fin n→ I)→ ℤ) (j:ℕ) (a b:I→ R) :
    splitDot f j a b = ∑ i,(f i:R) * splitPower n j a b i:= by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl
lemma map_splitDot (φ:R →+* S) (f:(Fin n→ I)→ ℤ) (j:ℕ) (a b:I→ R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b):= by
  let:= Fintype.ofFinite I
  simp only [splitDot_sum,map_sum,map_mul,map_intCast,map_splitPower]
lemma splitDot_zero [Fintype (Fin n→ I)] (f:(Fin n→ I)→ ℤ) (a b:I→ R) :
    splitDot f 0 a b = ∑ i,(f i:R) * ∏ k,a (i k):= by
  simp [splitDot_sum,splitPower_zero]
lemma splitDot_of_lt (f:(Fin n→ I)→ ℤ) {j:ℕ} (h:n < j) (a b:I→ R) :
    splitDot f j a b = 0:= by
  let:= Fintype.ofFinite I
  simp [splitDot_sum,splitPower_of_lt h]
lemma splitDot_smul_left (f:(Fin n→ I)→ ℤ) (j:ℕ) (a b:I→ R) (z:R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b:= by
  let:= Fintype.ofFinite I
  simp only [splitDot_sum,splitPower_smul_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma splitDot_smul_right (f:(Fin n→ I)→ ℤ) (j:ℕ) (a b:I→ R) (z:R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b:= by
  let:= Fintype.ofFinite I
  simp only [splitDot_sum,splitPower_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
public def PairVanishes (f:(Fin n→ I)→ ℤ) (θ:ℝ) (a b:I→ R):Prop :=
  ∀ j:ℕ,(j:ℝ) ≤ θ * n→ splitDot f j a b = 0
namespace PairVanishes
variable {f:(Fin n→ I)→ ℤ} {θ:ℝ} {a b:I→ R}
lemma mono (h:PairVanishes f θ a b) {θ':ℝ} (h':θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
lemma of_le_degree (h:∀ j:ℕ,(j:ℝ) ≤ θ * n→ j ≤ n→ splitDot f j a b = 0) :
    PairVanishes f θ a b:= by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)
lemma map (h:PairVanishes f θ a b) (φ:R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b):= by
  intro j hj
  rw [← map_splitDot,h j hj,map_zero]
lemma map_iff (φ:R →+* S) (hi:Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b:= by
  refine ⟨fun h j hj ↦ hi ?_,fun h ↦ h.map _⟩
  rw [map_splitDot,h j hj,map_zero]
lemma smul_left (h:PairVanishes f θ a b) (z:R) :
    PairVanishes f θ (z • a) b:= by
  intro j hj
  rw [splitDot_smul_left,h j hj,mul_zero]
lemma smul_right (h:PairVanishes f θ a b) (z:R) :
    PairVanishes f θ a (z • b):= by
  intro j hj
  rw [splitDot_smul_right,h j hj,mul_zero]
end PairVanishes
end SplitDot
end OAT.Tensor.Dual
end
end
end

-- Tensor.Layout
section
section
noncomputable section
namespace OAT.Tensor
public structure Layout (S X:Type) where
  rel:S→ X→ X→ Prop
  equivalence (s:S):Equivalence (rel s)
  separate:∀ {x y},(∀ s,rel s x y)→ x = y
  glue:∀ (_:X) (f:S→ X),∃ x,∀ s,rel s x (f s)
variable {S S' X Y Z I K:Type}
namespace Layout
theorem ext {L M:Layout S X} (h:∀ s x y,L.rel s x y ↔ M.rel s x y):L = M:= by
  have:L.rel = M.rel:= by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl
@[simp]
theorem refl (L:Layout S X) (s:S) (x:X):L.rel s x x :=
  (L.equivalence s).refl x
theorem symm (L:Layout S X) {s:S} {x y:X} (h:L.rel s x y):L.rel s y x :=
  (L.equivalence s).symm h
theorem trans (L:Layout S X) {s:S} {x y z:X}
    (h:L.rel s x y) (k:L.rel s y z):L.rel s x z :=
  (L.equivalence s).trans h k
public def atom (s:S) (X:Type):Layout S X where
  rel t x y:= t = s→ x = y
  equivalence _ :=
    ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h k e => (h e).trans (k e)⟩
  separate h:= h s rfl
  glue _ f:= ⟨_,fun _ e => congrArg f e.symm⟩
@[simp]
theorem rel_atom (s t:S) (x y:X) :
    (atom s X).rel t x y ↔ (t = s→ x = y):= Iff.rfl
public def subsingle (S X:Type) [Subsingleton X]:Layout S X where
  rel _ _ _:= True
  equivalence _:= ⟨fun _ => ⟨⟩,id,fun _ => id⟩
  separate _:= Subsingleton.elim ..
  glue x _:= ⟨x,fun _ => ⟨⟩⟩
public def prod (L:Layout S X) (M:Layout S Y):Layout S (X × Y) where
  rel s a b:= L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1,M.refl s a.2⟩,
      fun h => ⟨L.symm h.1,M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1,M.trans h.2 k.2⟩⟩
  separate h:= Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f:= by
    obtain ⟨x,hx⟩:= L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩:= M.glue a.2 fun s => (f s).2
    exact ⟨(x,y),fun s => ⟨hx s,hy s⟩⟩
public def pi {A:I→ Type} (L:∀ i,Layout S (A i)):Layout S (∀ i,A i) where
  rel s a b:= ∀ i,(L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h:= funext fun i => (L i).separate fun s => h s i
  glue a f:= by
    obtain ⟨x,hx⟩:= Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x,fun s i => hx i s⟩
public def comap (L:Layout S X) (e:Y ≃ X):Layout S Y where
  rel s a b:= L.rel s (e a) (e b)
  equivalence s:= ⟨fun a => L.refl s (e a),fun h => L.symm h,fun h k => L.trans h k⟩
  separate h:= e.injective (L.separate h)
  glue a f:= by
    obtain ⟨x,hx⟩:= L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x,by simpa only [Equiv.apply_symm_apply]⟩
public def map (L:Layout S X) (f:S→ S'):Layout S' X where
  rel t x y:= ∀ s,f s = t→ L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h:= L.separate fun s => h (f s) s rfl
  glue x g:= by
    obtain ⟨y,hy⟩:= L.glue x fun s => g (f s)
    exact ⟨y,fun t s e => e ▸ hy s⟩
public abbrev pow (L:Layout S X) (n:ℕ):Layout S (Fin n→ X):= pi (fun _ => L)
public abbrev wire (s t:S) (X:Type):= (atom s X).prod (atom t X)
public abbrev triple (s t u:S) (X:Type):= (atom s X).prod (wire t u X)
public abbrev shared (f:I→ S) (X:Type):= pi (fun i => atom (f i) X)
variable (L:Layout S X) (M:Layout S Y)
@[simp]
theorem rel_subsingle [Subsingleton X] (s:S) (x y:X) :
    (subsingle S X).rel s x y:= trivial
@[simp]
theorem rel_prod (s:S) (a b:X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2:= Iff.rfl
@[simp]
theorem rel_pi {A:I→ Type} (Ls:∀ i,Layout S (A i)) (s:S) (a b:∀ i,A i) :
    (pi Ls).rel s a b ↔ ∀ i,(Ls i).rel s (a i) (b i):= Iff.rfl
@[simp]
theorem rel_comap (e:Y ≃ X) (s:S) (a b:Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b):= Iff.rfl
@[simp]
theorem rel_map (f:S→ S') (t:S') (x y:X) :
    (L.map f).rel t x y ↔ ∀ s,f s = t→ L.rel s x y:= Iff.rfl
public def supp:Set S:= {s | ∃ x y,¬ L.rel s x y}
theorem rel_of_notMem {s:S} (h:s ∉ L.supp) (x y:X):L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
public def At (s:S) (f:X→ K):Prop :=
  ∀ x y,L.rel s x y→ f x = f y
public def Local (f:X→ Y):Prop :=
  ∀ s,∀ ⦃x y⦄,L.rel s x y→ M.rel s (f x) (f y)
public def Pure [CommMonoid K] (T:X→ K):Prop :=
  ∃ (s:Finset S) (c:K) (f:S→ X→ K),
    (∀ i,L.At i (f i)) ∧ ∀ x,T x = c * ∏ i ∈ s,f i x
public def Res (L:Layout S X) [CommSemiring K] (T:X→ K)
    (M:Layout S Y) (U:Y→ K):Prop :=
  ∃ f:X × Y→ K,(L.prod M).Pure f ∧ ∀ y,U y = ∑ᶠ x,T x * f (x,y)
theorem res_iff [Fintype X] [CommSemiring K] (T:X→ K) (U:Y→ K) :
    L.Res T M U ↔ ∃ f:X × Y→ K,(L.prod M).Pure f ∧ ∀ y,U y = ∑ x,T x * f (x,y):= by
  simp only [Res,finsum_eq_sum_of_fintype]
end Layout
public def tmul [Mul K] (T:X→ K) (U:Y→ K):X × Y→ K :=
  fun p => T p.1 * U p.2
public def tpi [Fintype I] {A:I→ Type} [CommMonoid K]
    (T:∀ i,A i→ K):(∀ i,A i)→ K :=
  fun x => ∏ i,T i (x i)
public abbrev tpow [CommMonoid K] (T:X→ K) (n:ℕ):(Fin n→ X)→ K :=
  tpi (fun _ => T)
@[simp] theorem tmul_apply [Mul K] (T:X→ K) (U:Y→ K) (p:X × Y) :
    tmul T U p = T p.1 * U p.2:= rfl
@[simp] theorem tpi_apply [Fintype I] {A:I→ Type} [CommMonoid K]
    (T:∀ i,A i→ K) (x:∀ i,A i) :
    tpi T x = ∏ i,T i (x i):= rfl
theorem tpow_apply [CommMonoid K] (T:X→ K) (n:ℕ) (x:Fin n→ X) :
    tpow T n x = ∏ i,T (x i):= rfl
open Classical
public def wire (X K:Type) [Zero K] [One K]:X × X→ K :=
  fun p => if p.1 = p.2 then 1 else 0
public def triple (X K:Type) [Zero K] [One K]:X × X × X→ K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
public def shared (I X K:Type) [Zero K] [One K]:(I→ X)→ K :=
  fun p => if ∀ i j,p i = p j then 1 else 0
end OAT.Tensor
end
end
end

-- Curves.PeriodDefs
section
section
noncomputable section
namespace OAT.Curves
variable {k A:Type*} [Field k] [CommRing A] [Algebra k A] {ι:k →+* ℂ}
public def PiecewiseSmooth (c:ℝ→ Sol ι A):Prop :=
  ContinuousOn c (Set.Icc 0 1) ∧
    ∃ (n:ℕ) (t:ℕ→ ℝ),t 0 = 0 ∧ t n = 1 ∧
      ∀ i,i < n→ t i < t (i+1) ∧
        ∀ f:A,ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i+1)))
public def pullCoeff (c:ℝ→ Sol ι A) (e:List (A × A)) (t:ℝ):ℂ :=
  (e.map fun p => c t p.1 * deriv (fun s => c s p.2) t).sum
public def wordIntegral {ι':Type*} (w:ι'→ ℝ→ ℂ):List ι'→ ℝ→ ℂ
  | [],_ => 1
  | a :: l,t => ∫ s in (0:ℝ)..t,w a s * wordIntegral w l s
public def periods:Set ℂ :=
  {z | ∃ (A:Type) (_:CommRing A) (_:Algebra qbar A) (_:SmoothCurve qbar A)
    (c:ℝ→ Sol (algebraMap qbar ℂ) A),
    PiecewiseSmooth c ∧ (∀ f,c 0 f ∈ qbar) ∧ (∀ f,c 1 f ∈ qbar) ∧
      ∃ l,z = wordIntegral (pullCoeff c) l 1}
public def periodField:IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar periods
end OAT.Curves
end
end
end

-- Shared.PowerSpan
section
section
namespace OAT
section
variable {K:Type*} [Field K]
theorem zcl_submodule {κ:Type*} [Fintype κ] (U:Submodule K (κ→ K)) :
    zcl (U:Set (κ→ K)) = U:= by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i:κ):κ→ K:= fun j ↦ if i = j then 1 else 0
  let p:MvPolynomial κ K:= ∑ i,MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y:κ→ K):MvPolynomial.eval y p = f y:= by
    have hy:∑ i,y i • e i = y:= by
      ext j
      simp [e,Finset.sum_apply,Pi.smul_apply,mul_ite]
    simpa [p,mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K:Type} [Field K]
theorem tpow_mem_span_of_zcl [Fintype ι] {S:Set (ι→ K)}
    {x:ι→ K} (hx:x ∈ zcl S) (n:ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S):= by
  classical
  let f (w:Fin n→ ι):MvPolynomial ι K:= ∏ j,MvPolynomial.X (w j)
  let U:= Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y:ι→ K) (w:Fin n→ ι):MvPolynomial.eval y (f w) = tpow y n w:= by
    simp [f,tpow]
  have hm:Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U:Set _):= by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y,hy,rfl⟩
  have hh:= mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule,heval] at hh
  exact hh
end Tensor
end OAT
end
end

-- Tensor.Layout.Basic
section
section
noncomputable section
namespace OAT.Tensor.Layout
variable {S S' S'' X Y Z I K:Type}
variable {A:I→ Type}
variable (L:Layout S X) (M:Layout S Y) (N:Layout S Z) (D:∀ i,Layout S (A i))
theorem supp_atom (s:S) (X:Type):(atom s X).supp ⊆ {s}:= by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim
theorem supp_prod:(L.prod M).supp ⊆ L.supp ∪ M.supp:= by
  rintro s ⟨x,y,h⟩
  by_cases h1:L.rel s x.1 y.1
  · exact Or.inr ⟨x.2,y.2,fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1,y.1,h1⟩
theorem supp_pi:(pi D).supp ⊆ ⋃ i,(D i).supp:= by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩:= not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i,x i,y i,hi⟩
theorem supp_pow (n:ℕ):(L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
theorem supp_comap (e:Y ≃ X):(L.comap e).supp = L.supp:= by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_,_,h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x,e.symm y,by simpa⟩
@[simp]
theorem supp_map (f:S→ S'):(L.map f).supp = f '' L.supp:= by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩:= not_forall.mp h
    obtain ⟨he,hn⟩:= Classical.not_imp.mp hs
    exact ⟨s,⟨x,y,hn⟩,he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y,fun h' => h (h' s rfl)⟩
theorem subsingleton_of_supp {L:Layout S X} (h:L.supp = ∅):Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩
theorem injOn_rel:Set.InjOn L.rel L.supp:= by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩:= L.glue x fun i => if i = s then x else y
  have hs:L.rel s z x:= by simpa using hz s
  have ht:L.rel s z y:= by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
theorem finite_supp [Finite X]:L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] theorem map_id:L.map id = L:= by
  apply Layout.ext; intro s x y
  simp
theorem map_comp (f:S→ S') (g:S'→ S''):L.map (g ∘ f) = (L.map f).map g:= by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
theorem map_atom (s:S) (X:Type) (f:S→ S') :
    (atom s X).map f = atom (f s) X:= by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
theorem map_prod (f:S→ S') :
    (L.prod M).map f = (L.map f).prod (M.map f):= by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1,fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e,h.2 t e⟩⟩
@[simp]
theorem map_pi (f:S→ S') :
    (pi D).map f = pi (fun i => (D i).map f):= by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i,fun h t e i => h i t e⟩
@[simp]
theorem map_comap (f:S→ S') (e:Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e:= by
  apply Layout.ext; intro _ _ _; exact Iff.rfl
theorem map_congr {f g:S→ S'} (h:Set.EqOn f g L.supp):L.map f = L.map g:= by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht:t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht:t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
theorem rel_map_of_injective (f:S→ S') (hf:Function.Injective f) (s:S) (x y:X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl,fun h _ e => (hf e).symm ▸ h⟩
theorem local_id:L.Local L id:= fun _ _ _ => id
theorem local_const (y:Y):L.Local M (fun _ => y):= fun s _ _ _ => M.refl s y
theorem local_fst:(L.prod M).Local L Prod.fst:= fun _ _ _ h => h.1
theorem local_snd:(L.prod M).Local M Prod.snd:= fun _ _ _ h => h.2
theorem local_eval (i:I):(pi D).Local (D i) (fun x => x i):= fun _ _ _ h => h i
theorem local_comap (e:Y ≃ X):(L.comap e).Local L e:= fun _ _ _ => id
theorem local_comap_symm (e:Y ≃ X):L.Local (L.comap e) e.symm:= by
  intro s x y h
  simpa
theorem local_atom_iff (s:S) (f:X→ Y):L.Local (atom s Y) f ↔ L.At s f:= by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
theorem at_atom (s:S) (f:X→ Y):(atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
theorem At.local_atom {s:S} {f:X→ Y} (h:L.At s f):L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
theorem Local.comp {g:Y→ Z} {f:X→ Y} (hg:M.Local N g) (hf:L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
theorem At.pull {s:S} {g:Y→ K} {f:X→ Y} (hg:M.At s g) (hf:L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
theorem At.then_apply {s:S} {f:X→ Y} (hf:L.At s f) (g:Y→ Z) :
    L.At s (fun x => g (f x)):= fun _ _ e => congrArg g (hf _ _ e)
theorem Local.prod {f:X→ Y} {g:X→ Z} (hf:L.Local M f) (hg:L.Local N g) :
    L.Local (M.prod N) (fun x => (f x,g x)) :=
  fun s _ _ e => ⟨hf s e,hg s e⟩
theorem local_pi {f:X→ ∀ i,A i} (h:∀ i,L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
theorem Local.map {f:X→ Y} (h:L.Local M f) (g:S→ S') :
    (L.map g).Local (M.map g) f:= fun _ _ _ e s es => h s (e s es)
theorem At.map {s:S} {f:X→ K} (h:L.At s f) (g:S→ S') :
    (L.map g).At (g s) f:= fun _ _ e => h _ _ (e s rfl)
theorem Local.rel_iff {f:X→ Y} (h:L.Local M f) (hf:Function.Injective f)
    (s:S) (x y:X) :
    M.rel s (f x) (f y) ↔ L.rel s x y:= by
  refine ⟨?_,fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩:= L.glue x fun t => if t = s then x else y
  have hs:L.rel s z x:= by simpa using hz s
  have he:f z = f y:= by
    apply M.separate
    intro t
    by_cases et:t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
theorem Local.symm {e:X ≃ Y} (h:L.Local M e):M.Local L e.symm:= by
  intro s x y he
  simpa [← h.rel_iff e.injective]
theorem local_equiv_iff (e:X ≃ Y):L.Local M e ↔ L = M.comap e:= by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e
end
public def setoid (s:S):Setoid X:= ⟨_,L.equivalence s⟩
public abbrev Leg (s:S):= Quotient (L.setoid s)
public def coord (s:S) (x:X):L.Leg s:= Quotient.mk _ x
@[simp]
theorem coord_eq_iff (s:S) (x y:X):L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact,@Quotient.sound _ (L.setoid s) x y⟩
theorem coord_surjective (s:S):Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
theorem at_coord (s:S):L.At s (L.coord s):= fun x y => (L.coord_eq_iff s x y).mpr
variable {L} in
public def At.lift {s:S} {f:X→ K} (h:L.At s f):L.Leg s→ K :=
  Quotient.lift f h
variable {L} in
@[simp]
theorem At.lift_coord {s:S} {f:X→ K} (h:L.At s f) (x:X) :
    h.lift (L.coord s x) = f x:= rfl
theorem coord_out (s:S) (x:L.Leg s):L.coord s x.out = x :=
  Quotient.out_eq _
public instance [Nonempty X] (s:S):Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
public def legEquiv [Nonempty X]:X ≃ ∀ s,L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩:= L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x,funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] theorem legEquiv_apply [Nonempty X] (x:X) (s:S) :
    L.legEquiv x s = L.coord s x:= rfl
public def legEquivOn [Nonempty X] (B:Set S) (hB:L.supp ⊆ B) :
    X ≃ ∀ s:B,L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs:s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s:S):L.Leg s:= if hs:s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩:= L.legEquiv.surjective g
      exact ⟨x,funext fun s => by simpa [g,s.property] using congrFun e s.val⟩)
@[simp] theorem legEquivOn_apply [Nonempty X] (B:Set S) (hB:L.supp ⊆ B)
    (x:X) (s:B) :
    L.legEquivOn B hB x s = L.coord s x:= rfl
theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
theorem local_legEquivOn [Nonempty X] (B:Set S) (hB:L.supp ⊆ B) :
    L.Local (pi fun s:B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAT.Tensor.Layout
end
end
end

-- Tensor.Price
section
section
noncomputable section
namespace OAT.Tensor
public abbrev Plane:= EuclideanSpace ℝ (Fin 2)
variable {S X:Type}
public def bits (X:Type):ℝ:= Real.logb 2 (Nat.card X)
public def perim3 [Dist S] (a b c:S):= (dist a b + dist b c + dist c a)/2
public structure Wires (S:Type) where
  E:Type
  [finE:Fintype E]
  src:E→ S
  dst:E→ S
  alphabet:E→ Type
  [finA:∀ i,Fintype (alphabet i)]
  [nonempty:∀ i,Nonempty (alphabet i)]
public noncomputable instance _inst_3ac4_finE_1:{S:Type}→ (self:OAT.Tensor.Wires S)→ Fintype.{0} self.E:= @_root_.OAT.Tensor.Wires.finE
public noncomputable instance _inst_3ac4_finA_2:{S:Type}→ (self:OAT.Tensor.Wires S)→ (i:self.E)→ Fintype.{0} (self.alphabet i):= @_root_.OAT.Tensor.Wires.finA
public noncomputable instance _inst_3ac4_nonempty_3:∀ {S:Type} (self:OAT.Tensor.Wires S) (i:self.E),Nonempty.{1} (self.alphabet i):= @_root_.OAT.Tensor.Wires.nonempty
namespace Wires
variable (W:Wires S)
public abbrev Index:= ∀ i,W.alphabet i × W.alphabet i
public def layout:Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)
public def tensor (K:Type) [CommSemiring K]:W.Index→ K :=
  tpi fun i => wire (W.alphabet i) K
public def cost [Dist S]:ℝ :=
  ∑ i,dist (W.src i) (W.dst i) * bits (W.alphabet i)
end Wires
variable [Dist S]
public def Supply (L:Layout S X) (T:X→ ℂ) (p:ℝ):Prop :=
  ∃ W:Wires S,W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T
public def ShortSupply (L:Layout S X) (T:X→ ℂ) (p r:ℝ):Prop :=
  ∃ (I:Type) (_:Fintype I) (U:I→ X→ ℂ),
    (Fintype.card I:ℝ) ≤ (2:ℝ)^r ∧ (∀ i,Supply L (U i) p) ∧ T = ∑ i,U i
public def TP (L:Layout S X) (T:X→ ℂ) (p:ℝ):Prop :=
  ∀ ε:ℝ,0 < ε→ ∀ᶠ n:ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)
public structure Width (A:Set S) (w:ℝ):Prop where
  nonneg:0 ≤ w
  tp {I:Type} [Finite I] (f:I→ S) (hf:∀ i,f i ∈ A)
    (X:Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)
end OAT.Tensor
end
end
end

-- Tensor.Layout.Restrictions
section
section
noncomputable section
namespace OAT.Tensor.Layout
variable {S S' X Y Z X' Y' I K K':Type}
variable {L:Layout S X} {M:Layout S Y} {N:Layout S Z}
variable {T T':X→ K} {U:Y→ K} {V:Z→ K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h:L.Pure T) (e:∀ x,T x = T' x):L.Pure T' :=
  funext e ▸ h
theorem pure_const (L:Layout S X) (c:K):L.Pure (fun _ => c) :=
  ⟨∅,c,fun _ _ => 1,fun _ _ _ _ => rfl,by simp⟩
theorem At.pure {s:S} (h:L.At s T):L.Pure T:= by
  classical
  refine ⟨{s},1,fun i x => if i = s then T x else 1,?_,by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
theorem Pure.mul (h:L.Pure T) (k:L.Pure T'):L.Pure (fun x => T x * T' x):= by
  classical
  obtain ⟨s,c,f,hf,he⟩:= h
  obtain ⟨t,d,g,hg,he'⟩:= k
  refine ⟨s ∪ t,c * d,fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1),?_,?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e,hg i x y e]
  · intro x
    dsimp only
    rw [he,he',mul_mul_mul_comm,Finset.prod_mul_distrib,
      Finset.prod_ite_mem,Finset.prod_ite_mem]
    simp
theorem pure_prod {J:Type*} {s:Finset J} {T:J→ X→ K}
    (h:∀ i ∈ s,L.Pure (T i)):L.Pure (fun x => ∏ i ∈ s,T i x):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1:K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pull {f:Y→ X} (h:L.Pure T) (hf:M.Local L f) :
    M.Pure (fun y => T (f y)):= by
  obtain ⟨s,c,g,hg,e⟩:= h
  exact ⟨s,c,fun i y => g i (f y),fun i => (hg i).pull hf,fun y => e (f y)⟩
theorem Pure.tmul (h:L.Pure T) (k:M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem pure_tpi {A:I→ Type} [Fintype I] {D:∀ i,Layout S (A i)}
    {T:∀ i,A i→ K} (h:∀ i,(D i).Pure (T i)):(pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))
theorem Pure.map (h:L.Pure T) (f:S→ S'):(L.map f).Pure T:= by
  obtain ⟨s,c,g,hg,e⟩:= h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
theorem Pure.hom [CommMonoid K'] {F:Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h:L.Pure T) (f:F) :
    L.Pure (fun x => f (T x)):= by
  obtain ⟨s,c,g,hg,e⟩:= h
  exact ⟨s,f c,fun i x => f (g i x),fun i => (hg i).then_apply f,
    fun x => by simp only [e,map_mul,_root_.map_prod]⟩
theorem Pure.factor (h:L.Pure T) (s:Finset S) (hs:L.supp ⊆ s) :
    ∃ (c:K) (f:S→ X→ K),
      (∀ i,L.At i (f i)) ∧ ∀ x,T x = c * ∏ i ∈ s,f i x:= by
  classical
  obtain ⟨t,c,f,hf,e⟩:= h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c,f,hf,fun x => isEmptyElim x⟩
  let v:= t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v,f i a,fun i x => if i ∈ t then f i x else 1,?_,?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv:∏ i ∈ v,f i a = ∏ i ∈ v,f i x:= by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi,his⟩:= Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj,hi⟩)) a x
    dsimp only
    rw [e,hv,Finset.prod_ite_mem,mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
theorem Pure.factor_nonempty (h:L.Pure T) (s:Finset S) (hne:s.Nonempty)
    (hs:L.supp ⊆ s) :
    ∃ f:S→ X→ K,(∀ i,L.At i (f i)) ∧ ∀ x,T x = ∏ i ∈ s,f i x:= by
  classical
  obtain ⟨c,f,hf,e⟩:= h.factor s hs
  obtain ⟨a,ha⟩:= hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x,?_,?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e,Finset.prod_mul_distrib]
    simp [ha]
theorem Pure.factor_all [Fintype S] [Nonempty S] (h:L.Pure T) :
    ∃ f:S→ X→ K,(∀ i,L.At i (f i)) ∧ ∀ x,T x = ∏ i,f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)
end Monoid
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g:X→ Y} (hf:L.Local M f) (hg:L.Local M g) :
    L.Pure (fun x => if f x = g x then (1:K) else 0):= by
  classical
  let s:= M.finite_supp.toFinset
  refine ⟨s,1,fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0,?_,?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e),(M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he:(∀ i ∈ s,M.coord i (f x) = M.coord i (g x)) ↔ f x = g x:= by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi:i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul,Finset.prod_boole,he]
variable [CommSemiring K]
theorem sum_factor [Fintype X] [Nonempty X] (s:Finset S) (hs:L.supp ⊆ s)
    (f:S→ X→ K) (hf:∀ i,L.At i (f i)) :
    ∑ x,∏ i ∈ s,f i x = ∏ i ∈ s,∑ᶠ y:L.Leg i,f i y.out:= by
  classical
  let (i:S):= Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p:= (· ∈ s)) (fun _ => Iff.rfl),Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p:= (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
theorem Pure.contract [Fintype Y] {T:X × Y→ K} (h:(L.prod M).Pure T) :
    L.Pure (fun x => ∑ y,T (x,y)):= by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0:K)
  obtain ⟨s,c,f,hf,e⟩:= h
  let s':= s ∪ M.finite_supp.toFinset
  let g (x:X) (i:S) (y:Y):= if i ∈ s then f i (x,y) else (1:K)
  refine ⟨s',c,fun i x => ∑ᶠ z:M.Leg i,g x i z.out,?_,?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g,hf i (x,z.out) (x',z.out) ⟨he,M.refl ..⟩]
  · intro x
    have hs':M.supp ⊆ s':= by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg:∀ i,M.At i (g x i):= by
      intro i y y' he
      simp only [g,hf i (x,y) (x,y') ⟨L.refl ..,he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g,e,Finset.prod_ite_mem]
    simp [s']
theorem res_kernel [Fintype X] (T:X→ K) {f:X × Y→ K} (hf:(L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x,T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f,hf,fun _ => rfl⟩
theorem Res.trans [Finite X] [Finite Y] (h:L.Res T M U) (k:M.Res U N V) :
    L.Res T N V:= by
  let:= Fintype.ofFinite X
  let:= Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩:= h
  obtain ⟨g,hg,e'⟩:= k
  let a (p:(X × Z) × Y):= (p.1.1,p.2)
  let b (p:(X × Z) × Y):= (p.2,p.1.2)
  have ha:((L.prod N).prod M).Local (L.prod M) a:= fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb:((L.prod N).prod M).Local (M.prod N) b:= fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_,((hf.pull ha).mul (hg.pull hb)).contract,?_⟩
  intro z
  simp only [e',e,a,b,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
theorem res_pull_contract [Finite X] [Fintype Z] (T:X→ K)
    {f:Y × Z→ X} {g:Y × Z→ K}
    (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z,T (f (y,z)) * g (y,z)):= by
  classical
  let:= Fintype.ofFinite X
  rw [res_iff]
  let a (p:(X × Y) × Z):= p.1.1
  let b (p:(X × Y) × Z):= (p.1.2,p.2)
  have ha:((L.prod M).prod N).Local L a:= fun _ _ _ h => h.1.1
  have hb:((L.prod M).prod N).Local (M.prod N) b:= fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_,((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract,?_⟩
  intro y
  simp only [a,b,Finset.mul_sum]
  rw [Finset.sum_comm (f:= fun x z => T x * _)]
  simp
theorem res_pull_mul [Finite X] (T:X→ K) {f:Y→ X} {g:Y→ K}
    (hf:M.Local L f) (hg:M.Pure g) :
    L.Res T M (fun y => T (f y) * g y):= by
  have h:= M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
theorem res_pull [Finite X] (T:X→ K) {f:Y→ X} (hf:M.Local L f) :
    L.Res T M (fun y => T (f y)):= by
  simpa using res_pull_mul T hf (M.pure_const (1:K))
theorem res_refl [Finite X] (L:Layout S X) (T:X→ K) :
    L.Res T L T:= res_pull T L.local_id
theorem res_contract [Finite X] [Fintype Y] (L:Layout S X) (M:Layout S Y)
    (T:X × Y→ K) :
    (L.prod M).Res T L (fun x => ∑ y,T (x,y)):= by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1:K))
theorem res_mul [Finite X] (T:X→ K) (h:L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h
theorem Res.map (h:L.Res T M U) (f:S→ S') :
    (L.map f).Res T (M.map f) U:= by
  obtain ⟨g,hg,e⟩:= h
  exact ⟨g,by rw [← map_prod]; exact hg.map f,e⟩
theorem Res.hom [Finite X] [CommSemiring K'] {F:Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h:L.Res T M U) (f:F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)):= by
  let:= Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩:= h
  exact ⟨_,hg.hom f,fun y => by simp only [e,map_sum,map_mul]⟩
theorem Res.tmul [Finite X] [Finite X']
    {L':Layout S X'} {M':Layout S Y'} {T':X'→ K} {U':Y'→ K}
    (h:L.Res T M U) (h':L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U'):= by
  let:= Fintype.ofFinite X
  let:= Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩:= h
  obtain ⟨g,hg,e'⟩:= h'
  let D:= (L.prod L').prod (M.prod M')
  let a (p:(X × X') × (Y × Y')):= (p.1.1,p.2.1)
  let b (p:(X × X') × (Y × Y')):= (p.1.2,p.2.2)
  have ha:D.Local (L.prod M) a:= fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb:D.Local (L'.prod M') b:= fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_,(hf.pull ha).mul (hg.pull hb),?_⟩
  intro y
  rw [tmul_apply,e,e',Finset.sum_mul,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,tmul_apply,a,b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem res_tpi [Fintype I] {X Y:I→ Type} [∀ i,Finite (X i)]
    {L:∀ i,Layout S (X i)} {M:∀ i,Layout S (Y i)}
    {T:∀ i,X i→ K} {U:∀ i,Y i→ K}
    (h:∀ i,(L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U):= by
  classical
  let (i:I):= Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩:= Classical.axiomOfChoice h
  let a (i:I) (p:(∀ j,X j) × (∀ j,Y j)):= (p.1 i,p.2 i)
  have ha (i:I):((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i,h.2 i⟩
  refine ⟨fun p => ∏ i,f i (a i p),pure_prod (fun i _ => (hf i).1.pull (ha i)),?_⟩
  intro y
  simp only [tpi_apply,fun i => (hf i).2,Fintype.prod_sum,Finset.prod_mul_distrib,a]
theorem Res.tpow [Finite X] (h:L.Res T M U) (n:ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)
theorem Pure.res [Finite X] (h:L.Pure T) (k:L.Res T M U):M.Pure U:= by
  let:= Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩:= k
  rw [funext e]
  have hs:(M.prod L).Local (L.prod M) Prod.swap:= fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I→ X)]
    (g:(I→ X)→ K) :
    ∑ x,Tensor.shared I X K x * g x = ∑ a,g (fun _ => a):= by
  classical
  let i:= Classical.arbitrary I
  let f (a:X) (_:I):= a
  have h (x:I→ X) :
      Tensor.shared I X K x * g x = ∑ a,if x = f a then g x else 0:= by
    rw [Finset.sum_eq_single (x i)]
    · have hx:(∀ i j,x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared,hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
theorem res_sum_shared [Finite X] [Fintype I] {U:I→ Y→ K} (s:Finset S)
    (hL:L.supp ⊆ s) (hM:M.supp ⊆ s) (h:∀ i,L.Res T M (U i)) :
    (L.prod (shared (fun a:s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i,U i y):= by
  classical
  let:= Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩:= Classical.axiomOfChoice h
  have hs:(L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i:I):∃ c:K,∀ p,f i p = c:= by
      obtain ⟨c,g,_,e⟩:= (hf i).1.factor ∅ hs
      exact ⟨c,by simpa using e⟩
    obtain ⟨c,hc⟩:= Classical.axiomOfChoice hc
    refine ⟨_,pure_const _ (∑ i,c i),?_⟩
    intro y
    simp [Fintype.sum_prod_type,fun i => (hf i).2,hc,Tensor.shared,Finset.mul_sum]
    rw [Finset.sum_comm]
  · have:Nonempty (↥s):= hne.to_subtype
    obtain ⟨g,hg⟩:= Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a:s) (p:(X × (s→ I)) × Y):= g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a,k a p,pure_prod (fun a _ => At.pure (s:= a.val) ?_),?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type,tmul_apply,fun i => (hf i).2,
        mul_assoc,← Finset.mul_sum,sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2,Finset.prod_subtype s (p:= (· ∈ s)) (fun _ => Iff.rfl)]
end OAT.Tensor.Layout
end
end
end

-- Tensor.Robust.Spec
section
section
namespace OAT.Tensor
public inductive IsTarget:{X:Type}→ Layout Plane X→ (X→ ℂ)→ ℝ→ Prop where
  | wire (a b:Plane) (A:Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c:Plane) (A:Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z:Type} {L:Layout Plane X} {M:Layout Plane Z}
      {T:X→ ℂ} {U:Z→ ℂ} {p q:ℝ}
      (hT:IsTarget L T p) (hU:IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I:Type} [Fintype I] {X:I→ Type} {L:∀ i,Layout Plane (X i)}
      {T:∀ i,X i→ ℂ} {w:I→ ℝ}
      (h:∀ i,IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i,w i)
  | reindex {X Z:Type} {L:Layout Plane X} {M:Layout Plane Z}
      {T:X→ ℂ} {U:Z→ ℂ} {w:ℝ}
      (h:IsTarget L T w) (e:Z ≃ X)
      (he:∀ s x y,M.rel s x y ↔ L.rel s (e x) (e y))
      (hU:∀ z,U z = T (e z)) :
      IsTarget M U w
public class RobustPrice:Prop where
  obstruction {X:Type} [Fintype X] {L:Layout Plane X}
    {Y:X→ ℂ} {w:ℝ} (hY:IsTarget L Y w)
    {u v:ℕ} {g h:ℝ} (hg:0 < g) (hh:0 ≤ h)
    (hgap:u * h < v * g) :
    ∀ᶠ n:ℕ in Filter.atTop,
      ¬ ∃ Z D:(Fin n→ X)→ ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x,∃ c:ℤ,Z x = (c:ℂ) / 2^(u*n)) ∧
        (∀ x,∃ c:ℤ,D x = (2:ℂ)^(v*n) * c) ∧
        ∑ x,‖tpow Y n x - Z x - D x‖ ≤ ((2:ℝ)^n)⁻¹
namespace IsTarget
variable {X:Type} {L:Layout Plane X} {Y:X→ ℂ} {w:ℝ}
theorem pow (h:IsTarget L Y w) (n:ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n):= by
  simpa [mul_comm] using IsTarget.pi fun _:Fin n => h
theorem finite (h:IsTarget L Y w):Finite X:= by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
theorem zero_or_one (h:IsTarget L Y w) (x:X):Y x = 0 ∨ Y x = 1:= by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e,zero_mul])
    rw [e,one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he:∃ i,T i (x i) = 0
    · obtain ⟨i,hi⟩:= he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i,hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
theorem exists_one (h:IsTarget L Y w):∃ x,Y x = 1:= by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩:= (inferInstance:Nonempty A)
    exact ⟨(a,a),by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩:= (inferInstance:Nonempty A)
    exact ⟨(a,a,a),by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x,hx⟩:= iT
    obtain ⟨y,hy⟩:= iU
    exact ⟨(x,y),by simp [hx,hy]⟩
  | pi _ ih =>
    obtain ⟨x,hx⟩:= Classical.axiomOfChoice ih
    exact ⟨x,by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x,hx⟩:= ih
    exact ⟨e.symm x,by rw [hU,e.apply_symm_apply,hx]⟩
theorem nonempty (h:IsTarget L Y w):Nonempty X:= by
  obtain ⟨x,_⟩:= h.exists_one
  exact ⟨x⟩
theorem ne_zero (h:IsTarget L Y w):Y ≠ 0:= by
  rintro rfl
  obtain ⟨_,h⟩:= h.exists_one
  exact zero_ne_one h
end IsTarget
theorem Wires.isTarget (W:Wires Plane):IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..
end OAT.Tensor
end
end

-- Tensor.Price.Basic
section
section
noncomputable section
namespace OAT.Tensor
variable {S S' X Y Z:Type}
theorem bits_nonneg (X:Type):0 ≤ bits X:= by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e:X ≃ Y):bits X = bits Y:= by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X:Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X):= by rw [bits,Nat.card_eq_fintype_card]
theorem bits_le_iff (X:Type) [Fintype X] [Nonempty X] (r:ℝ) :
    bits X ≤ r ↔ (Fintype.card X:ℝ) ≤ (2:ℝ)^r:= by
  rw [bits_eq,Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X:Type) [Fintype X] [Nonempty X] :
    (2:ℝ)^(bits X) = Fintype.card X:= by
  rw [bits_eq,Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X:Type) [Fintype X] :
    (Fintype.card X:ℝ) ≤ (2:ℝ)^(bits X):= by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero,Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X:Type) [Subsingleton X]:bits X = 0:= by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool:bits Bool = 1:= by norm_num [bits_eq]
theorem bits_fun (X Y:Type) [Finite X] :
    bits (X→ Y) = Nat.card X * bits Y:= by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y:Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y:= by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I:Type} [Fintype I] (X:I→ Type)
    [∀ i,Finite (X i)] [∀ i,Nonempty (X i)] :
    bits (∀ i,X i) = ∑ i,bits (X i):= by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
public def map (W:Wires S) (f:S→ S'):Wires S' where
  E:= W.E
  src:= fun i => f (W.src i)
  dst:= fun i => f (W.dst i)
  alphabet:= W.alphabet
theorem layout_map (W:Wires S) (f:S→ S') :
    (W.map f).layout = W.layout.map f:= by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W:Wires S) (f:S→ S') {c:ℝ}
    (hf:∀ s t,dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost:= by
  simp only [map,cost,Finset.mul_sum,← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
public def empty (S:Type):Wires S where
  E:= Empty
  src:= Empty.elim
  dst:= Empty.elim
  alphabet:= fun _ => Unit
public def single (s t:S) (X:Type) [Finite X] [Nonempty X]:Wires S where
  E:= Unit
  src:= fun _ => s
  dst:= fun _ => t
  alphabet:= fun _ => X
  finA:= fun _ => Fintype.ofFinite X
public def append (V W:Wires S):Wires S where
  E:= V.E ⊕ W.E
  src:= Sum.elim V.src W.src
  dst:= Sum.elim V.dst W.dst
  alphabet:= Sum.elim V.alphabet W.alphabet
  finA:= Sum.rec V.finA W.finA
  nonempty:= Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W:Wires S) :
    (V.append W).cost = V.cost + W.cost:= by
  exact Fintype.sum_sum_type (fun i:V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
public def join (V W:Wires S) (p:V.Index × W.Index):(V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W:Wires S) (p:V.Index × W.Index) (K:Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p:= by
  exact Fintype.prod_sum_type (fun i:V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W:Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W):= by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L:Layout S X} {M:Layout S Y}
variable {T T':X→ ℂ} {U:Y→ ℂ} {p q r d:ℝ}
theorem Wires.supply (W:Wires S):Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W,le_rfl,W.layout.res_refl _⟩
theorem Supply.mono (h:Supply L T p) (hp:p ≤ q):Supply L T q:= by
  obtain ⟨W,hw,e⟩:= h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h:Supply L T p) (hr:L.Res T M U) :
    Supply M U p:= by
  obtain ⟨W,hw,e⟩:= h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h:Supply L T p)
    {f:Y→ X} (hf:M.Local L f):Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h:Supply L T p) (f:S→ S') {c:ℝ}
    (hc:0 ≤ c) (hf:∀ s t,dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p):= by
  obtain ⟨W,hw,e⟩:= h
  refine ⟨W.map f,(W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc),?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h:Supply L T p) (k:Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q):= by
  obtain ⟨V,hv,e⟩:= h
  obtain ⟨W,hw,e'⟩:= k
  have z:= (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ),Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h:L.Pure T):Supply L T 0:= by
  let W:= Wires.empty S
  let a:W.Index:= fun i => Empty.elim i
  have hc:W.cost = 0:= by
    have:IsEmpty W.E:= show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he:W.tensor ℂ a = 1:= by
    have:IsEmpty W.E:= show IsEmpty Empty from inferInstance
    simp [Wires.tensor,tpi]
  have z:= W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t:S) (X:Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X):= by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton,mul_zero]
    have e:wire X ℂ = fun _ => 1:= funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W:= Wires.single s t X
  let a (p:X × X):W.Index:= fun _ => p
  have ha:(Layout.wire s t X).Local W.layout a:= fun _ _ _ h _ => h
  have hc:W.cost = dist s t * bits X:= by
    have hcard:@Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _:W.E,dist s t * bits X) = _
    rw [Finset.sum_const,Finset.card_univ,hcard,one_nsmul]
  have he (p):W.tensor ℂ (a p) = wire X ℂ p:= by
    have hcard:@Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _:W.E,wire X ℂ p) = _
    rw [Finset.prod_const,Finset.card_univ,hcard,pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h:Supply L T p) (k:Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I:Type*} {s:Finset I} {T:I→ X→ ℂ} {p:I→ ℝ}
    (h:∀ i ∈ s,Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s,T i x) (∑ i ∈ s,p i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1:ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his,Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I:Type} [Fintype I] {X:I→ Type} [∀ i,Finite (X i)]
    {L:∀ i,Layout S (X i)} {T:∀ i,X i→ ℂ} {p:I→ ℝ}
    (h:∀ i,Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i,p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h:Supply L T p) (n:ℕ) :
    Supply (L.pow n) (tpow T n) (n * p):= by
  simpa using supply_tpi (fun _:Fin n => h)
theorem Supply.short (h:Supply L T p):ShortSupply L T p 0 :=
  ⟨Unit,inferInstance,fun _ => T,by simp,fun _ => h,by simp⟩
namespace ShortSupply
theorem zero (L:Layout S X) (p r:ℝ):ShortSupply L 0 p r :=
  ⟨Empty,inferInstance,Empty.elim,
    by simp only [Fintype.card_empty,Nat.cast_zero]; positivity,fun i => i.elim,by simp⟩
theorem mono (h:ShortSupply L T p r) (hp:p ≤ q) (hr:r ≤ d) :
    ShortSupply L T q d:= by
  obtain ⟨I,inst,W,hc,hw,e⟩:= h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h:ShortSupply L T p r) (f:S→ S') {c:ℝ}
    (hc:0 ≤ c) (hf:∀ s t,dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r:= by
  obtain ⟨I,inst,W,hI,hw,e⟩:= h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h:ShortSupply L T p r) (hr:L.Res T M U) :
    ShortSupply M U p r:= by
  let:= Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩:= hr
  obtain ⟨I,inst,W,hI,hw,he⟩:= h
  refine ⟨I,inst,fun i y => ∑ x,W i x * f (x,y),hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf),?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h:ShortSupply L T p r)
    {f:Y→ X} (hf:M.Local L f):ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h:ShortSupply L T p r) (k:ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d):= by
  obtain ⟨I,inst,V,hI,hv,rfl⟩:= h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩:= k
  refine ⟨I × J,inferInstance,fun a => Tensor.tmul (V a.1) (W a.2),?_,
    fun a => (hv a.1).tmul (hw a.2),?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,Real.rpow_add (by norm_num:(0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type,tmul_apply,Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h:ShortSupply L T p r) (k:ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h:Supply L T p):TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h:L.Pure T):TP L T 0:= h.supply.tp
theorem Layout.At.tp [Finite X] {s:S} (h:L.At s T):TP L T 0:= h.pure.tp
theorem Wires.tp (W:Wires S):TP W.layout (W.tensor ℂ) W.cost:= W.supply.tp
theorem tp_wire (s t:S) (X:Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h:TP L T p) (hp:p ≤ q):TP L T q:= by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h:TP L T p) (e:∀ x,T x = T' x):TP L T' p:= funext e ▸ h
theorem of_forall_lt (h:∀ q,p < q→ TP L T q):TP L T p:= by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L:Layout S X) (p:ℝ):TP L 0 p:= by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e:tpow (0:X→ ℂ) n = 0:= by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L:Layout S X) [Finite X] (c:ℂ):TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h:TP L T p) (hr:L.Res T M U):TP M U p:= by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h:TP L T p) {f:Y→ X} (hf:M.Local L f) :
    TP M (fun y => T (f y)) p:= h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h:TP L T p) (f:S→ S') {c:ℝ}
    (hc:0 ≤ c) (hf:∀ s t,dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p):= by
  intro ε hε
  let δ:= ε / (c+1)
  have hδ:0 < δ:= by unfold δ; positivity
  have he:c * δ + δ = ε:= by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn:= hn.map f hc hf
  rw [Layout.pow,Layout.map_pi,← mul_assoc,mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h:TP L T p) (k:TP L T' q) :
    TP L (fun x => T x * T' x) (p + q):= by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with n hn kn
  have e:tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x:= by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h:TP L T p) (k:TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h:TP L T p) (c:ℂ):TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I:Type*} {s:Finset I} {T:I→ X→ ℂ} {p:I→ ℝ}
    (h:∀ i ∈ s,TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s,T i x) (∑ i ∈ s,p i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his,Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I:Type} [Fintype I] {X:I→ Type} [∀ i,Finite (X i)]
    {L:∀ i,Layout S (X i)} {T:∀ i,X i→ ℂ} {p:I→ ℝ}
    (h:∀ i,TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i,p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h:TP L T p) (n:ℕ) :
    TP (L.pow n) (tpow T n) (n * p):= by
  simpa using tpi (fun _:Fin n => h)
theorem contract [Finite X] [Fintype Y] {V:X × Y→ ℂ} (h:TP (L.prod M) V p) :
    TP L (fun x => ∑ y,V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t:S} {V:X × Y × Y→ ℂ}
    (h:TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y,V (x,y,y)) (p + dist s t * bits Y):= by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t:S} {V:X × Y→ ℂ}
    (h:TP (L.prod (Layout.atom t Y)) V p) {g:X→ Y} (hg:L.At s g) :
    TP L (fun x => V (x,g x)) (p + dist s t * bits Y):= by
  let:= Fintype.ofFinite Y
  have hf:(L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t:S} {V:X × Y→ ℂ}
    (h:TP (L.prod (Layout.atom t Y)) V p) (s:S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y):= by
  let M:= L.prod (Layout.atom s Y)
  have hf:(M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)):= fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg:M.At s Prod.snd:= fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B:Set S}
theorem mono (h:Width A p) (hp:p ≤ q):Width A q where
  nonneg:= h.nonneg.trans hp
  tp f hf X:= (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h:Width A p) (hB:B ⊆ A):Width B p where
  nonneg:= h.nonneg
  tp f hf X:= h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h:TP L T p)
    {I:Type} [Fintype I] {U:I→ Y→ ℂ} {w:ℝ}
    (hw:Width (L.supp ∪ M.supp) w)
    (hr:∀ i,L.Res T M (U i)) :
    TP M (fun y => ∑ i,U i y) (p + w * bits I):= by
  let s:= (L.finite_supp.union M.finite_supp).toFinset
  have he:(s:Set S) = L.supp ∪ M.supp:= by simp [s]
  have hw':= hw.tp (fun i:s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAT.Tensor
end
end
end

-- Tensor.Dual.Spec
section
section
noncomputable section
namespace OAT.Tensor.Dual
variable {I X:Type}
public structure Atom (Cheap:(I→ ℂ)→ ℝ→ Prop) (B p:ℝ) (T:I→ qbar):Prop where
  integral (i:I):IsIntegral ℤ (T i)
  house (σ:qbar →+* ℂ) (i:I):‖σ (T i)‖ ≤ (2:ℝ) ^ B
  cheap (σ:qbar →+* ℂ):Cheap (σ ∘ T) p
public structure EntryLift (I X:Type) where
  row:X→ I
  sign:X→ ℤ
  bound (x:X):|sign x| ≤ 1
public def EntryLift.act (E:EntryLift I X) (T:I→ ℂ):X→ ℂ :=
  fun x => E.sign x * T (E.row x)
public class Multiplicity:Prop where
  lift {I X:Type} [Finite I] {L:Layout Plane X}
      {E:EntryLift I X} {Y:I→ ℤ} {w:ℝ}
      (hY:IsTarget L (E.act fun i => Y i) w)
      (hwidth:Width L.supp 100)
      {B h g d θ:ℝ} (hB:100 ≤ B)
      (hI:(Nat.card I:ℝ) ≤ (2:ℝ) ^ B)
      (hX:(Nat.card X:ℝ) ≤ (2:ℝ) ^ B)
      (hg:0 < g) (hgd:g ≤ d) (hd:1 ≤ d) (hdh:d ≤ h)
      (hexpensive:∀ T:I→ ℂ,TP L (E.act T) (w + h))
      (hθ:0 ≤ θ) (hθ':θ ≤ 1/2)
      (hrate:2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n:ℕ in Filter.atTop,∃ f:(Fin n→ I)→ ℤ,
      (∀ i,|(f i:ℝ)| ≤ (2:ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b:I→ qbar,Atom (fun T => TP L (E.act T)) B (w-g) a →
        Atom (fun T => TP L (E.act T)) B (w+d) b→ PairVanishes f θ a b
theorem Multiplicity.exists_sep [Multiplicity] [Finite X] {L:Layout Plane X}
    {Y:X→ ℤ} {w:ℝ}
    (hY:IsTarget L (fun x => Y x) w)
    (hwidth:Width L.supp 100)
    {B h g d θ:ℝ} (hB:100 ≤ B)
    (hX:(Nat.card X:ℝ) ≤ (2:ℝ) ^ B)
    (hg:0 < g) (hgd:g ≤ d) (hd:1 ≤ d) (hdh:d ≤ h)
    (hexpensive:∀ T,TP L T (w + h))
    (hθ:0 ≤ θ) (hθ':θ ≤ 1/2)
    (hrate:2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n:ℕ in Filter.atTop,∃ f:(Fin n→ X)→ ℤ,
      (∀ i,|(f i:ℝ)| ≤ (2:ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b:X→ qbar,Atom (TP L) B (w-g) a →
        Atom (TP L) B (w+d) b→ PairVanishes f θ a b:= by
  let E:EntryLift X X:= ⟨id,fun _ => 1,by simp⟩
  have act (T):E.act T = T:= by funext; simp [E,EntryLift.act]
  simpa only [act] using
    Multiplicity.lift (E:= E) (Y:= Y) (w:= w) (by rwa [act]) hwidth hB hX hX
      hg hgd hd hdh (fun _ => hexpensive _) hθ hθ' hrate
end OAT.Tensor.Dual
end
end
end

-- Tensor.Price.Power
section
section
noncomputable section
namespace OAT.Tensor
variable {S X Y I:Type} [Dist S] {L:Layout S X} {T:X→ ℂ}
variable {p q r d:ℝ}
namespace ShortSupply
theorem congr (h:ShortSupply L T p r) {U:X→ ℂ} (e:∀ x,T x = U x) :
    ShortSupply L U p r:= funext e ▸ h
theorem prod [Finite X] {I:Type*} {s:Finset I} {T:I→ X→ ℂ} {p r:I→ ℝ}
    (h:∀ i ∈ s,ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s,T i x) (∑ i ∈ s,p i) (∑ i ∈ s,r i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1:ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his,Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T:I→ X→ ℂ}
    (h:∀ i,ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i,T i x) p (bits I + r):= by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i,J i,inferInstance,fun a => U a.1 a.2,?_,fun a => hu a.1 a.2,?_⟩
  · rw [Fintype.card_sigma,Nat.cast_sum,Real.rpow_add (by norm_num:(0:ℝ)<2)]
    calc
      _ ≤ ∑ _i:I,(2:ℝ)^r:= Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I:ℝ) * _:= by simp
      _ ≤ _:= mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma,he,Finset.sum_apply]
theorem format [Finite X] (L:Layout S X) (T:X→ ℂ) :
    ShortSupply L T 0 (bits X):= by
  classical
  let:= Fintype.ofFinite X
  let U (i x:X):= T i * (if x = i then (1:ℂ) else 0)
  refine ⟨X,inferInstance,U,card_le_rpow_bits _,?_,?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n:ℕ}
    (h:ShortSupply (L.pow m) (tpow T m) p r)
    (k:ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d):= by
  have hf:(L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg:(L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n:ℕ}
    (h:ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r:= by
  have hf:(L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
public def Rate (L:Layout S X) (T:X→ ℂ) (p r:ℝ):Prop :=
  ∃ c:ℝ,∀ n:ℕ,ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h:Rate L T p r) (hp:p ≤ q) (hr:r ≤ d) :
    Rate L T q d:= by
  obtain ⟨c,h⟩:= h
  exact ⟨c,fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L:Layout S X) (T:X→ ℂ)
    (p r:ℝ) (n:ℕ) :
    ∃ c:ℝ,0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c):= by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩:= ih
    let x:= - (p*n)
    let y:= bits (Fin n→ X) - r*n
    let z:= max c (max x y)
    have hcz:c ≤ z:= le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx:x ≤ z:= le_max_of_le_right (le_max_left ..)
      have hy:y ≤ z:= le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h:TP L T p) (ε:ℝ) (hε:0 < ε) :
    Rate L T (p+ε) ε:= by
  obtain ⟨n,hn⟩:= Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩:= shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h:∀ ε:ℝ,0 < ε→ Rate L T (p+ε) ε):TP L T p:= by
  intro ε hε
  obtain ⟨c,h⟩:= h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R:= ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn:c ≤ n * (ε/2):= (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m:ℕ} (hm:0 < m)
    (h:Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r:= by
  obtain ⟨c,h⟩:= h
  obtain ⟨d,_,k⟩:= shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩:∃ a b,b < m ∧ n = a*m + b :=
    ⟨_,_,Nat.mod_lt n hm,(Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m:ℕ} (hm:0 < m)
    (h:TP (L.pow m) (Tensor.tpow T m) (m * p)):TP L T p:= by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp:I→ X→ ℂ} {p r c:I→ ℝ}
    (h:∀ i (n:ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n:ℕ} (f:Fin n→ I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j,p (f j)) + ∑ i,c i) ((∑ j,r (f j)) + ∑ i,c i):= by
  classical
  let V (i:I) (x:Fin n→ X):= ∏ j:{j // f j = i},Tp (f j.val) (x j)
  have hi (i:I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j:{j // f j = i},p (f j.val)) + c i)
        ((∑ j:{j // f j = i},r (f j.val)) + c i):= by
    let m:= Fintype.card {j // f j = i}
    let e:Fin m ≃ {j // f j = i}:= (Fintype.equivFin _).symm
    have ha:(L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d:I→ ℝ):∑ j:{j // f j = i},d (f j.val) = d i*m:= by
      simp [show ∀ j:{j // f j = i},f j.val = i from Subtype.property,m,mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z:= ShortSupply.prod (s:= Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib,Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T:I→ X→ ℂ}
    (h:∀ i,Rate L (T i) p r) :
    Rate L (fun x => ∑ i,T i x) p (bits I + r):= by
  unfold Rate at h
  obtain ⟨c,h⟩:= Classical.axiomOfChoice h
  refine ⟨∑ i,c i,fun n => ?_⟩
  have hw (f:Fin n→ I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i,c i) (r*n + ∑ i,c i):= by
    simpa [mul_comm] using
      ShortSupply.word (p:= fun _ => p) (r:= fun _ => r) (c:= c) h f
  have hz:= ShortSupply.sum hw
  rw [bits_fun,Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h:∀ ε:ℝ,0 < ε →
      ∃ (n:ℕ) (I:Type) (_:Fintype I) (U:I→ (Fin n→ X)→ ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i,TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x,tpow T n x = ∑ i,U i x)) :
    TP L T p:= by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩:= h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAT.Tensor
end
end
end

-- Tensor.Price.Sums
section
section
noncomputable section
namespace OAT.Tensor
variable {I:Type} {n:ℕ}
public def wordType (f:Fin n→ I) (i:I):Fin (n+1) :=
  ⟨Nat.card {j // f j = i},Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j:{j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g:Fin n→ I} (h:wordType f = wordType g) :
    ∃ e:Equiv.Perm (Fin n),∀ j,g (e j) = f j:= by
  classical
  have hc (i:I):Fintype.card {j // f j = i} = Fintype.card {j // g j = i}:= by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_,Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k:ℕ) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,(↑(n+1:ℕ):ℝ)^k ≤ (2:ℝ)^(ε*n):= by
  let r:= (2:ℝ)^ε
  have hr:1 < r:= Real.one_lt_rpow (by norm_num) hε
  have hr0:0 < r:= zero_lt_one.trans hr
  have he:∀ᶠ m:ℕ in atTop,(m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h:= (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ',← mul_assoc,one_div,inv_mul_cancel₀ hr0.ne',one_mul,
       show r = (2:ℝ)^ε from rfl,← Real.rpow_mul_natCast (by norm_num:(0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I:Type) [Finite I] {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,bits (I→ Fin (n+1)) ≤ ε*n:= by
  classical
  let:= Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f:Fin n→ I)
    (ℓ:I→ ℝ) (hℓ:∑ i,(2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j,ℓ (f j):= by
  classical
  let len (g:Fin n→ I):= ∑ j,ℓ (g j)
  let W (g:Fin n→ I):= (2:ℝ)^(-len g)
  have hw:∑ g,W g ≤ 1:= by
    calc
      _ = ∑ g:Fin n→ I,∏ j,(2:ℝ)^(-ℓ (g j)):= by
        simp only [W,len,← Real.rpow_sum_of_pos (by norm_num:(0:ℝ)<2),Finset.sum_neg_distrib]
      _ = (∑ i,(2:ℝ)^(-ℓ i))^n:= by
        simpa using (Fintype.prod_sum (fun (_:Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _:= pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a:I→ Fin (n+1)):= ∑ g:{g // wordType g = a},W g
  have ha:weight (wordType f) ≤ 1:= by
    have hsum:∑ a,weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a):0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g:{g // wordType g = wordType f}):W g = W f:= by
    obtain ⟨e,he⟩:= perm_of_wordType_eq g.property
    have:len g = len f:= Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 2),← div_eq_mul_inv] at ha
  have:Nonempty {g // wordType g = wordType f}:= ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X:Type} [Dist S] {L:Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g:Fin n→ I} (h:wordType f = wordType g)
    (L:Layout S X) (T:I→ X→ ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)):= by
  obtain ⟨e,he⟩:= perm_of_wordType_eq h
  have ha:(L.pow n).Local (L.pow n) (fun x j => x (e j)):= fun _ _ _ h j => h _
  have eq:(fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)):= by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q:ℝ}
theorem tp_sum_length [Fintype I] {T:I→ X→ ℂ}
    (hw:Width L.supp w)
    (ℓ:I→ ℝ) (hℓ:∑ i,(2:ℝ)^(-ℓ i) ≤ 1)
    (h:∀ i,TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i,T i x) p:= by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f:Fin n→ I):= tpi (fun j => T (f j))
  let V (a:I→ Fin (n+1)) (x:Fin n→ X) :=
    ∑ f:{f // wordType f = a},U f x
  refine ⟨n,I→ Fin (n+1),inferInstance,V,hn,hcard,?_,?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩:= hne
    have hu:= TP.tpi (fun j => h (f j))
    have hw':Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv:= hu.sum_res hw' (fun g:{g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T:I→ X→ ℂ}
    (hw:Width L.supp w) (h:∀ i,TP L (T i) p) :
    TP L (fun x => ∑ i,T i x) (p + w * bits I):= by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num:(0:ℝ) ≤ 2),← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T:I→ X→ ℂ} {p:I→ ℝ}
    (hw:Width L.supp w) (hw0:0 < w)
    (h:∀ i,TP L (T i) (p i))
    (hq:∑ i,(2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i,T i x) q:= by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub,Real.rpow_sub (by norm_num:(0:ℝ)<2),← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s:Finset I} {T:I→ X→ ℂ}
    (hw:Width L.supp w) (h:∀ i ∈ s,TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s,T i x) (p + w * Real.logb 2 s.card):= by
  have h':= TP.sum hw (fun i:s => h i i.property)
  rw [bits_eq,Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p:= (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U:X→ ℂ}
    (h:TP L T p) (k:TP L U q) (hw:Width L.supp w) :
    TP L (T + U) (max p q + w):= by
  let V (i:Bool):= if i then T else U
  have hv:∀ i,TP L (V i) (max p q):= by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z:= TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T:X→ ℂ} (h:TP L T p):TP L (-T) p:= by
  simpa using h.smul (-1)
theorem TP.sub {T U:X→ ℂ}
    (h:TP L T p) (k:TP L U q) (hw:Width L.supp w) :
    TP L (T - U) (max p q + w):= by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAT.Tensor
end
end
end

-- Tensor.Dual.Symmetric
section
section
noncomputable section
namespace OAT.Tensor
variable {I K:Type} {n:ℕ}
public def IsSymmetric (T:(Fin n→ I)→ K):Prop :=
  ∀ (σ:Equiv.Perm (Fin n)) (w:Fin n→ I),T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x:I→ K) (n:ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T:(Fin n→ I)→ K} (hT:IsSymmetric T) :
    ∃ f,T = f ∘ wordType:= by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ,hσ⟩:= perm_of_wordType_eq h
  have:w = w' ∘ σ:= (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K:Type) (n:ℕ) [Field K] :
    Submodule K ((Fin n→ I)→ K) where
  carrier:= {T | IsSymmetric T}
  zero_mem' _ _:= rfl
  add_mem' hf hg σ w:= congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w:= congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A:Set ((Fin n→ I)→ K)} (hA:∀ T ∈ A,IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I:= by
  let L:= LinearMap.funLeft K K (@wordType I n)
  have h:symmetricSpace I K n ≤ LinearMap.range L:= by
    intro T hT
    obtain ⟨f,rfl⟩:= IsSymmetric.factor hT
    exact ⟨f,rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let:= Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A:Set ((Fin n→ I)→ K)}
    (hA:∀ T ∈ A,IsSymmetric T) {U} (hU:U ∈ Submodule.span K A) :
    ∃ (k:ℕ) (T:Fin k→ (Fin n→ I)→ K) (c:Fin k→ K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i,T i ∈ A) ∧ U = ∑ i,c i • T i:= by
  obtain ⟨T,hT,h,-⟩:= Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c,hc⟩:= (Submodule.mem_span_range_iff_exists_fun K (v:= T) (x:= U)).mp (h.symm ▸ hU)
  refine ⟨_,T,c,?_,hT,hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T:(Fin n→ I)→ K} (hT:IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n):= by
  classical
  let:= Fintype.ofFinite I
  obtain ⟨f,rfl⟩:= hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H:= I→ Fin (n+1)
  let e (h:H) (w):K:= if h = wordType w then 1 else 0
  have formula (g:H→ K) :
      φ (g ∘ wordType) = ∑ h,φ (e h) * g h:= by
    rw [show g ∘ wordType = ∑ h,g h • e h by ext; simp [e,H],map_sum]
    simp [mul_comm]
  let d (h:H):I →₀ ℕ:= Finsupp.equivFunOnFinite.symm fun i => h i
  have inj:Function.Injective d:= by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq:∑ h,monomial (d h) (φ (e h)) = 0:= by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum,eval_monomial,map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x,?_⟩
    funext w
    simp only [tpow_apply,Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d,wordType,Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz:φ (e h) = 0:= by
    simpa [MvPolynomial.coeff_sum,coeff_monomial,inj.eq_iff,H] using congrArg (fun p:MvPolynomial I K => p.coeff (d h)) eq
  rw [hz,zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,∀ (A:Set ((Fin n→ I)→ K)),
      (∀ T ∈ A,IsSymmetric T)→ ∀ U ∈ Submodule.span K A,
      ∃ (k:ℕ) (T:Fin k→ (Fin n→ I)→ K) (c:Fin k→ K),
        bits (Fin k) ≤ ε*n ∧ (∀ i,T i ∈ A) ∧ U = ∑ i,c i • T i:= by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k,T,c,hk,hT,heq⟩:= compress_span hA hU
  refine ⟨k,T,c,?_,hT,heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff,Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S:Type} [Dist S]
theorem eventually_tp_span {w ε:ℝ} (hw:0 ≤ w) (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,∀ (X:Type) [Finite X] (L:Layout S X),Width L.supp w →
      ∀ (f:((Fin n→ I)→ ℂ) →ₗ[ℂ] (X→ ℂ)) (p:ℝ) (A:Set ((Fin n→ I)→ ℂ)),
      (∀ T ∈ A,IsSymmetric T)→ (∀ T ∈ A,TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A,TP L (f U) (p + ε*n):= by
  filter_upwards [eventually_compress (I:= I) (K:= ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k,T,c,hk,hT,rfl⟩:= hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n:= by field_simp
  · simp
theorem TP.of_mem_zcl {L:Layout S I} {p:ℝ}
    {A:Set (I→ ℂ)} (hA:∀ T ∈ A,TP L T p)
    {U} (hU:U ∈ zcl A) :
    TP L U p:= by
  let:= Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I:= I) (K:= ℂ) hε)).exists
  obtain ⟨k,T,c,hk,hT,heq⟩ :=
    h _ (by rintro _ ⟨x,-,rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n,Fin k,inferInstance,fun i => c i • T i,hn,hk,?_,?_⟩
  · intro i
    obtain ⟨x,hx,he⟩:= hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq,Finset.sum_apply]
end OAT.Tensor
end
end
end

-- Tensor.Price.Width
section
section
noncomputable section
namespace OAT.Tensor
variable {S X Y I J:Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f:I→ S} {g:J→ S} {p:ℝ}
    (h:TP (Layout.shared f X) (shared I X ℂ) p) (hs:Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p:= by
  let:= Fintype.ofFinite X
  let:= Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f:= g) k)
  let:= Fintype.ofFinite J
  have:Nonempty I:= Nonempty.map j inferInstance
  have hf:((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_,Layout.pure_eq hf (Layout.local_snd _ _),?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z:J→ X => if z = y then (1:ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f:I→ S} {p:ℝ}
    (h:TP (Layout.shared f Y) (shared I Y ℂ) p) (e:X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p:= by
  have hf:(Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f:I→ S} {p:ℝ} {m:ℕ} (hm:0 < m)
    (h:TP (Layout.shared f (Fin m→ X)) (shared I (Fin m→ X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p:= by
  have hf:((Layout.shared f X).pow m).Local (Layout.shared f (Fin m→ X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared,tpow_apply,funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ,forall_const]
  grind
theorem width_range [Finite I] {f:I→ S} {p:ℝ} (hp:0 ≤ p)
    (h:∀ X:Type,[Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg:= hp
  tp {J} _ g hg X _:= by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty:Width (∅:Set S) 0:= by
  exact (width_range (f:= Empty.elim (C:= S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L:Layout S X} (T:X→ ℂ) (e:X→ ℤ)
    (he:∀ x,T x ≠ 0→ 0 ≤ e x) {p:ℝ}
    (h:∀ z:ℂ,z ≠ 0→ TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p:= by
  let A:= {u | TP L u p}
  let c (x:X):= Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H:TP L (fun x => (c x).eval 0) p:= by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    by_cases hx:T x = 0
    · simp [hx]
    rw [← zpow_natCast,Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  by_cases hx:T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have:= he x hx
    rw [zero_pow (by omega),mul_zero]
namespace SharingCycle
variable {n q:ℕ}
public abbrev Label (q:ℕ):= Fin q × Fin q
public def atTime (x:Label q) (i:ℕ):ℕ:= x.1.val + i*x.2.val
public abbrev Track (n q:ℕ):= Fin ((n+2)*q)
public def packet (i:Fin n) (x:Label q):Track n q :=
  ⟨atTime x (i.val+1),by
    unfold atTime
    calc
      _ < q + (n+1)*q:= Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _:= by ring⟩
public abbrev Scene (n q:ℕ):= Fin (n+1)→ Label q
public def valid (x:Scene n q):Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i:Fin n,packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x:Scene n q} (h:valid x) :
    ∑ i,((x i).2.val:ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0:ℤ):= by
  let u (i:Fin (n+1)):ℤ:= atTime (x i) i.val
  let v (i:Fin (n+1)):ℤ:= atTime (x i) (i.val+1)
  have link (i:Fin n):v i.castSucc = u i.succ :=
    congrArg (fun a:Track n q => (a.val:ℤ)) (h.2 i)
  have vel (i:Fin (n+1)):((x i).2.val:ℤ) = v i - u i:= by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc v,Fin.sum_univ_succ u]
  simp_rw [link]
  ring
public def energy (x:Scene n q):ℤ :=
  (∑ i,((x i).2.val:ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0:ℤ) + (n+1:ℤ) * ((x 0).2.val:ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1):ℤ))
theorem valid.energy_eq {x:Scene n q} (h:valid x) :
    energy x = ∑ i,(((x i).2.val:ℤ) - (x 0).2.val)^2:= by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,h.sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x:Scene n q} (h:valid x):0 ≤ energy x:= by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x:Scene n q):energy x = 0 ∧ valid x ↔ ∀ i j,x i = x j:= by
  constructor
  · rintro ⟨e,h⟩
    have vel (i):(x i).2 = (x 0).2:= by
      rw [h.energy_eq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have:= e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff,sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i:Fin n):x i.castSucc = x i.succ:= by
      have hs:= congrArg Fin.val (h.2 i)
      simp only [packet,atTime] at hs
      rw [vel i.castSucc,vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i):x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h:valid x :=
      ⟨congrArg _ (g ..),fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f:Fin (n+1)→ S)
theorem site (a:Label q→ ℂ) (i:Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0:= by
  apply Layout.At.tp (s:= f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A:Type} [Finite A] [DecidableEq A] (a:Label q→ A) (i j:Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A):= by
  have hf:(Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i),a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t),fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g:a (x i) = a (x j) <;> simp [wire,g]
public def path:ℝ:= ∑ i:Fin n,dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)):= by
  rw [path,Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e:(x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z:ℂ} (hz:z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0:= by
  have core (s:Finset (Fin (n+1))):TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s,((x i).2.val:ℤ)^2) 0:= by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi,zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val:ℤ)^2) i).mul ih
  have first:= site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0:ℤ) + (n+1:ℤ) * (a.2.val:ℤ)^2)) 0
  have last:= site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1):ℤ))) (Fin.last n)
  simpa only [energy,zpow_add₀ hz,add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)):= by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared,← zero_iff,ite_and]
end SharingCycle
variable {n:ℕ}
public def semiPerim (f:Fin (n+1)→ S):ℝ :=
  ((∑ i:Fin n,dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f:Fin (n+1)→ S):0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f:Fin (n+1)→ S):Width (Set.range f) (semiPerim f):= by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d:= path f * bits (Fin (n+2))
  let e:= p - semiPerim f * bits X
  have he:0 < e:= sub_pos.mpr hp
  obtain ⟨k,hk⟩:= exists_nat_gt (max (d/(2*e)) 0)
  have hk0:0 < k:= Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd:d ≤ k*(2*e):= (div_le_iff₀ (by positivity:0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q:= Nat.card (Fin k→ X)
  have hbits:bits (Fin q) = k * bits X:= by
    rw [← bits_congr (Finite.equivFin (Fin k→ X)),bits_fun,Nat.card_fin]
  have htrack:bits (Track n q) = bits (Fin (n+2)) + k * bits X:= by
    have hq:0 < q:= Nat.card_pos
    have:NeZero q:= ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq:Nat.card (Fin (k+k)→ X) = Nat.card (Label q):= by
    simp [Label,q,Nat.card_fun,pow_add]
  obtain ⟨g⟩:= Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A:Set S} (h:A.Finite):∃ w,Width A w:= by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_,width_empty⟩
  let:= h.fintype
  have:Nonempty A:= hne.to_subtype
  obtain ⟨n,hn⟩:= Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e:= (Finite.equivFinOfCardEq hn).symm
  let f (i:Fin (n+1)):= (e i).val
  refine ⟨_,(width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L:Layout S X):∃ w,Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a:S):Width ({a}:Set S) 0:= by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b:S):Width ({a,b}:Set S) (dist a b):= by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c:S) :
    Width ({a,b,c}:Set S) (perim3 a b c):= by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d:S) :
    Width ({a,b,c,d}:Set S) ((dist a b + dist b c + dist c d + dist d a)/2):= by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c:S) (X:Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X):= by
  have hf:(Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]):= by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B:Type}
public def Band (L:Layout S X) (s:S) (a:X→ A) (p:ℝ):Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L:Layout S X} {s:S} {a:X→ A} {p q:ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h:L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h:L.At s a) (t:S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h:Band L s a p) (hp:p ≤ q):Band L s a q:= TP.mono h hp
theorem congr (h:Band L s a p) {a':X→ A} (he:∀ x,a x = a' x) :
    Band L s a' p:= (funext he:a = a') ▸ h
theorem const [Finite X] [Finite A] (v:A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h:Band L s a p)
    {M:Layout S Y} {f:Y→ X} (hf:M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h:Band L s a p) (t:S) :
    Band L t a (p + dist s t * bits A):= by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h:Band L s a p)
    {U:X × A→ ℂ} (g:TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x,a x)) (p+q):= by
  let:= Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h:Band L s a p) (f:A→ ℂ) :
    TP L (fun x => f (a x)) p:= by
  have hat:(L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h:Band L s a p)
    {T:X→ ℂ} (hf:Function.FactorsThrough T a) :
    TP L T p:= by
  obtain ⟨f,rfl⟩:= (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h:Band L s a p)
    (ha:Function.Injective a) (T:X→ ℂ) :
    TP L T p:= h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h:Band L s a p) (f:A→ B) :
    Band L s (fun x => f (a x)) p:= by
  have hat:((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0):= by
    intro u v e
    simp only [e.2 rfl,e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h:Band L s a p)
    {b:X→ B} (g:Band L s b q) :
    Band L s (fun x => (a x,b x)) (p+q):= by
  have hf:(L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1,u.2.1)) :=
    fun _ _ _ e => ⟨e.1,fun t => congrArg Prod.fst (e.2 t)⟩
  have hg:(L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1,u.2.2)) :=
    fun _ _ _ e => ⟨e.1,fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha:a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A:I→ Type} [∀ i,Finite (A i)]
    {a:∀ i,X→ A i} {p:I→ ℝ} (h:∀ i,Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i,p i):= by
  have hf (i):(L.prod (Layout.atom s (∀ i,A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1,u.2 i)) :=
    fun _ _ _ e => ⟨e.1,fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f:I→ S) (A:I→ Type) [∀ i,Finite (A i)]
    (T:(∀ i,A i)→ ℂ) (s:S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i,dist (f i) s * bits (A i)):= by
  have h (i):(Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T:X→ ℂ}
    (h:ShortSupply L T p q) {w:ℝ} (hw:Width L.supp w) :
    TP L T (p + w*q):= by
  obtain ⟨I,inst,U,hc,hu,he⟩:= h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he,Fintype.sum_empty]
    exact TP.zero _ _
  have hi:= (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he,Finset.sum_apply]
theorem tp_format [Finite X] {w:ℝ} (hw:Width L.supp w) (T:X→ ℂ) :
    TP L T (w * bits X):= by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L:Layout S X) :
    ∃ p,∀ T,TP L T p:= by
  obtain ⟨_,h⟩:= L.exists_width
  exact ⟨_,tp_format h⟩
theorem isClosed_tp [Finite X] (L:Layout S X) (p:ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAT.Tensor
end
end
end

-- Tensor.Robust.TargetPrice
section
section
namespace OAT.Tensor
theorem IsTarget.tp {X:Type} {L:Layout Plane X} {Y:X→ ℂ} {w:ℝ}
    (h:IsTarget L Y w):TP L Y w:= by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have:= h₁.finite
    have:= h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have:= fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have:= h.finite
    exact (ih.pull (f:= e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm
end OAT.Tensor
end
end

-- Curves.Cover.Defs
section
section
noncomputable section
namespace OAT.Curves
open Polynomial
public structure Line (k:Type) [Field k] where
  d:k[X]
  ne:d ≠ 0
variable {k:Type} [Field k]
namespace Line
variable (L:Line k)
public def R:Type:= Localization.Away L.d
public instance:CommRing L.R:= inferInstanceAs (CommRing (Localization.Away L.d))
public instance:Algebra k L.R:= inferInstanceAs (Algebra k (Localization.Away L.d))
public instance:Algebra k[X] L.R:= inferInstanceAs (Algebra k[X] (Localization.Away L.d))
public instance:IsScalarTower k k[X] L.R:= inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
public instance:IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
public instance:IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem injective:Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem d_unit:IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d
public instance:IsPrincipalIdealRing L.R:= by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance
public def t:L.R:= algebraMap k[X] L.R X
variable {M:Type*} [CommRing M] (ι:k →+* M)
public def eval (z:M) (hz:IsUnit (L.d.eval₂ ι z)):Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g:= eval₂RingHom ι z) hz,fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R,IsLocalization.Away.lift_eq]
    simp⟩
@[simp] theorem eval_t (z:M) (hz):L.eval ι z hz L.t = z:= by
  change (IsLocalization.Away.lift L.d (g:= eval₂RingHom ι z) hz:L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp
variable {ι}
theorem sol_poly (p:Sol ι L.R) (f:k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t):= by
  have h:p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t):= by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,← Polynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f
theorem sol_ext {p q:Sol ι L.R} (h:p L.t = q L.t):p = q:= by
  have H:p.toRingHom = q.toRingHom:= by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp,Function.comp_apply,Sol.coe_toRingHom]
    rw [L.sol_poly,L.sol_poly,h]
  have:= DFunLike.congr_fun H
  exact Sol.ext this
theorem eval_isUnit (p:Sol ι L.R):IsUnit (L.d.eval₂ ι (p L.t)):= by
  rw [← L.sol_poly]
  exact L.d_unit.map p
public def poles (ι:k →+* ℂ):Finset ℂ :=
  (L.d.map ι).roots.toFinset
theorem mem_poles (ι:k →+* ℂ) (z:ℂ):z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0:= by
  simp [poles,mem_roots (Polynomial.map_ne_zero L.ne),IsRoot,eval_map]
public def map {K:Type} [Field K] (ι:k →+* K):Line K :=
  ⟨L.d.map ι,Polynomial.map_ne_zero L.ne⟩
public def punctured (S:Finset k):Line k :=
  ⟨∏ a ∈ S,(X - C a),Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩
end Line
public structure Cover (L:Line k) where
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
public noncomputable instance _inst_8183_ring_1:{k:Type}→ [inst:Field.{0} k]→ {L:OAT.Curves.Line k}→ (self:OAT.Curves.Cover L)→ CommRing.{0} self.carrier:= @_root_.OAT.Curves.Cover.ring
public noncomputable instance _inst_8183_alg_2:{k:Type}→ [inst:Field.{0} k]→ {L:OAT.Curves.Line k}→ (self:OAT.Curves.Cover L)→ Algebra.{0,0} L.R self.carrier:= @_root_.OAT.Curves.Cover.alg
public noncomputable instance _inst_8183_poly_3:{k:Type}→ [inst:Field.{0} k]→ {L:OAT.Curves.Line k}→ (self:OAT.Curves.Cover L)→ Algebra.{0,0} (Polynomial.{0} k) self.carrier:= @_root_.OAT.Curves.Cover.poly
public noncomputable instance _inst_8183_base_4:{k:Type}→ [inst:Field.{0} k]→ {L:OAT.Curves.Line k}→ (self:OAT.Curves.Cover L)→ Algebra.{0,0} k self.carrier:= @_root_.OAT.Curves.Cover.base
public noncomputable instance _inst_8183_towerPoly_5:∀ {k:Type} [inst:Field.{0} k] {L:OAT.Curves.Line k} (self:OAT.Curves.Cover L),IsScalarTower.{0,0,0} (Polynomial.{0} k) L.R self.carrier:= @_root_.OAT.Curves.Cover.towerPoly
public noncomputable instance _inst_8183_tower_6:∀ {k:Type} [inst:Field.{0} k] {L:OAT.Curves.Line k} (self:OAT.Curves.Cover L),IsScalarTower.{0,0,0} k L.R self.carrier:= @_root_.OAT.Curves.Cover.tower
public noncomputable instance _inst_8183_finite_7:∀ {k:Type} [inst:Field.{0} k] {L:OAT.Curves.Line k} (self:OAT.Curves.Cover L),Module.Finite.{0,0} L.R self.carrier:= @_root_.OAT.Curves.Cover.finite
public noncomputable instance _inst_8183_etale_8:∀ {k:Type} [inst:Field.{0} k] {L:OAT.Curves.Line k} (self:OAT.Curves.Cover L),Algebra.Etale.{0,0} L.R self.carrier:= @_root_.OAT.Curves.Cover.etale
public instance:CoeSort (Cover L) Type:= ⟨carrier⟩
variable (A:Cover L)
public instance:IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]
public instance:Module.Free L.R A:= by infer_instance
public def deg:ℕ:= Module.finrank L.R A
public def basis:Module.Basis (Fin A.deg) L.R A:= Module.finBasis _ _
public def t:A:= algebraMap L.R A L.t
theorem t_eq:A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M:Type*} [CommRing M]
public abbrev Pt (ι:k →+* M):= Sol ι A
public def z {ι:k →+* M} (p:A.Pt ι):M:= p A.t
public abbrev Fiber (ι:k →+* M) (z₀:M):= {p:A.Pt ι // A.z p = z₀}
public def res {ι:k →+* M} (p:A.Pt ι):Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)
theorem eval_isUnit {ι:k →+* M} (p:A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)):= L.eval_isUnit (A.res p)
theorem z_notMem_poles {ι:k →+* ℂ} (p:A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero
theorem continuous_z [TopologicalSpace M] (ι:k →+* M) :
    Continuous (A.z (ι:= ι)):= Sol.continuous_apply _
variable {A} {B:Cover L}
public def pull (f:A →ₐ[L.R] B) {ι:k →+* M} (p:B.Pt ι):A.Pt ι :=
  p.comp (f.restrictScalars k)
@[simp] theorem pull_apply (f:A →ₐ[L.R] B) {ι:k →+* M} (p:B.Pt ι) (a:A) :
    pull f p a = p (f a):= rfl
@[simp] theorem z_pull (f:A →ₐ[L.R] B) {ι:k →+* M} (p:B.Pt ι) :
    A.z (pull f p) = B.z p:= by simp [z,t]
theorem continuous_pull [TopologicalSpace M] (f:A →ₐ[L.R] B) (ι:k →+* M) :
    Continuous (pull f (ι:= ι)):= Sol.continuous_comp _
public def unit (L:Line k):Cover L where carrier:= L.R
public def unitPt {ι:k →+* M} (z:M) (hz:IsUnit (L.d.eval₂ ι z)):(unit L).Pt ι :=
  L.eval ι z hz
public def ofRing (L:Line k) (A:Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A]:Cover L:= by
  letI:= Algebra.compHom A (algebraMap k L.R)
  letI:= Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier:= A
    tower:= .of_algebraMap_eq fun _ => rfl
    towerPoly:= .of_algebraMap_eq fun _ => rfl }
variable (A) {ι:k →+* M}
public def fiberEquiv (z:M) (hz:IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p:= ⟨p.val.toRingHom,fun r => by
    have e:A.res p.val = L.eval ι z hz:= L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have:= DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom,fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A,p.commutes']
      exact (L.eval ι z hz).commutes a⟩,by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _:= rfl
  right_inv _:= rfl
end Cover
end OAT.Curves
end
end
end

-- Curves.Algebra
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAT.Curves
section Omega
variable {k A B C:Type*} [CommRing k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma omega_induction {P:Ω[A⁄k]→ Prop} (w:Ω[A⁄k])
    (term:∀ a b:A,P (a • D k A b)) (add:∀ w v,P w→ P v→ P (w+v)):P w:= by
  obtain ⟨w,rfl⟩:= tensorProductTo_surjective k A w
  induction w with
  | zero => simpa using term 0 0
  | tmul a b => rw [Derivation.tensorProductTo_tmul]; exact term a b
  | add w v hw hv => rw [map_add]; exact add _ _ hw hv
noncomputable local instance _linst_510f_of_commMonoid_1.{_su0,_su1,_su2}:∀ (A:Type _su0) (B:Type _su1) (G:Type _su2) [inst:CommMonoid.{_su2} G] [inst_1:SMul.{_su0,_su2} A G] [inst_2:SMul.{_su1,_su2} B G] [IsScalarTower.{_su0,_su2,_su2} A G G] [IsScalarTower.{_su1,_su2,_su2} B G G],SMulCommClass.{_su0,_su1,_su2} A B G:= @_root_.SMulCommClass.of_commMonoid.{_su0,_su1,_su2}
section
variable (K:Type*) [CommRing K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def omegaMapTo (f:A →ₐ[k] B):Ω[A⁄k] →ₗ[k] Ω[B⁄K] :=
  letI:= f.toRingHom.toAlgebra
  letI:IsScalarTower k A B:= .of_algebraMap_eq fun a => (f.commutes a).symm
  (KaehlerDifferential.map k K A B).restrictScalars k
@[simp]
lemma omegaMapTo_D (f:A →ₐ[k] B) (a:A) :
    omegaMapTo K f (D k A a) = D K B (f a) :=
  letI:= f.toRingHom.toAlgebra
  letI:IsScalarTower k A B:= .of_algebraMap_eq fun a => (f.commutes a).symm
  map_D k K A B a
@[simp]
lemma omegaMapTo_smul (f:A →ₐ[k] B) (a:A) (w:Ω[A⁄k]) :
    omegaMapTo K f (a • w) = f a • omegaMapTo K f w:= by
  let:= f.toRingHom.toAlgebra
  let:IsScalarTower k A B:= .of_algebraMap_eq fun a => (f.commutes a).symm
  change _ = algebraMap A B a • _
  rw [algebraMap_smul]
  exact LinearMap.map_smul (KaehlerDifferential.map k K A B) a w
lemma omegaMapTo_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    omegaMapTo K (IsScalarTower.toAlgHom k A B) =
      (KaehlerDifferential.map k K A B).restrictScalars k:= by
  refine LinearMap.ext ?_
  intro w
  change _ = KaehlerDifferential.map k K A B w
  induction w using omega_induction with
  | term a b => rw [omegaMapTo_smul,omegaMapTo_D,
      LinearMap.map_smul,map_D,IsScalarTower.toAlgHom_apply,algebraMap_smul]; rfl
  | add w v hw hv => rw [map_add,map_add,hw,hv]
end
public def omegaMap (f:A →ₐ[k] B):Ω[A⁄k] →ₗ[k] Ω[B⁄k]:= omegaMapTo k f
@[simp]
lemma omegaMap_D (f:A →ₐ[k] B) (a:A) :
    omegaMap f (D k A a) = D k B (f a) :=
  omegaMapTo_D _ f a
@[simp]
lemma omegaMap_smul (f:A →ₐ[k] B) (a:A) (w:Ω[A⁄k]) :
    omegaMap f (a • w) = f a • omegaMap f w :=
  omegaMapTo_smul _ f a w
@[simp]
lemma omegaMap_id (w:Ω[A⁄k]):omegaMap (AlgHom.id k A) w = w:= by
  induction w using omega_induction <;> simp [*]
lemma omegaMap_comp (g:B →ₐ[k] C) (f:A →ₐ[k] B) (w:Ω[A⁄k]) :
    omegaMap (g.comp f) w = omegaMap g (omegaMap f w):= by
  induction w using omega_induction <;> simp [*]
public def omegaExpr (k:Type*) [CommRing k] [Algebra k A] (l:List (A × A)):Ω[A⁄k] :=
  (l.map fun p => p.1 • D k A p.2).sum
lemma exists_omegaExpr (w:Ω[A⁄k]):∃ l,omegaExpr k l = w:= by
  induction w using omega_induction with
  | term a b => exact ⟨[(a,b)],by simp [omegaExpr]⟩
  | add w v hw hv =>
    obtain ⟨l,rfl⟩:= hw
    obtain ⟨m,rfl⟩:= hv
    exact ⟨l++m,by simp [omegaExpr]⟩
end Omega
variable {k A B C:Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma classOf_eq_zero (w:Ω[A⁄k]) :
    classOf k A w = 0 ↔ ∃ a,D k A a = w :=
  Submodule.Quotient.mk_eq_zero _
@[simp]
lemma classOf_D (a:A):classOf k A (D k A a) = 0 :=
  (classOf_eq_zero _).mpr ⟨a,rfl⟩
variable (k A) in
lemma classOf_surjective:Function.Surjective (classOf k A) :=
  Submodule.mkQ_surjective _
namespace HdR
section
variable (K:Type*) [Field K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def mapTo (f:A →ₐ[k] B):HdR k A →ₗ[k] HdR K B :=
  Submodule.liftQ _ (((classOf K B).restrictScalars k).comp (omegaMapTo K f)) <| by
    rintro _ ⟨x,rfl⟩
    change classOf K B (omegaMapTo K f (D k A x)) = 0
    rw [omegaMapTo_D,classOf_D]
@[simp]
lemma mapTo_classOf (f:A →ₐ[k] B) (w:Ω[A⁄k]) :
    mapTo K f (classOf k A w) = classOf K B (omegaMapTo K f w):= rfl
end
public def map (f:A →ₐ[k] B):HdR k A →ₗ[k] HdR k B:= mapTo k f
@[simp]
lemma map_classOf (f:A →ₐ[k] B) (w:Ω[A⁄k]) :
    map f (classOf k A w) = classOf k B (omegaMap f w):= rfl
@[simp]
lemma map_id (x:HdR k A):map (AlgHom.id k A) x = x:= by
  obtain ⟨w,rfl⟩:= classOf_surjective k A x
  rw [map_classOf,omegaMap_id]
lemma map_comp (g:B →ₐ[k] C) (f:A →ₐ[k] B) (x:HdR k A) :
    map (g.comp f) x = map g (map f x):= by
  obtain ⟨w,rfl⟩:= classOf_surjective k A x
  rw [map_classOf,map_classOf,map_classOf,omegaMap_comp]
end HdR
section Pushout
variable (k K A B:Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]
noncomputable local instance _linst_510f_of_commMonoid_2.{_su0,_su1,_su2}:∀ (A:Type _su0) (B:Type _su1) (G:Type _su2) [inst:CommMonoid.{_su2} G] [inst_1:SMul.{_su0,_su2} A G] [inst_2:SMul.{_su1,_su2} B G] [IsScalarTower.{_su0,_su2,_su2} A G G] [IsScalarTower.{_su1,_su2,_su2} B G G],SMulCommClass.{_su0,_su1,_su2} A B G:= @_root_.SMulCommClass.of_commMonoid.{_su0,_su1,_su2}
namespace HdR
public def mapBase:HdR k A →ₗ[k] HdR K B :=
  mapTo K (IsScalarTower.toAlgHom k A B)
@[simp]
lemma mapBase_classOf (w:Ω[A⁄k]) :
    mapBase k K A B (classOf k A w) = classOf K B (KaehlerDifferential.map k K A B w):= by
  rw [mapBase,mapTo_classOf,omegaMapTo_toAlgHom]; rfl
lemma isBaseChange [h:Algebra.IsPushout k K A B] :
    IsBaseChange K (mapBase k K A B):= by
  refine IsBaseChange.of_right_exact K _ _ _ (f:= (D k A).toLinearMap)
    (g:= classOf k A) (f':= (D K B).toLinearMap) (g':= classOf K B)
    ?_ ?_ h.out (KaehlerDifferential.isBaseChange k K A B)
    classOf_eq_zero (classOf_surjective k A) classOf_eq_zero (classOf_surjective K B)
  · exact LinearMap.ext fun a => map_D k K A B a
  · exact LinearMap.ext fun w => mapBase_classOf k K A B w
end HdR
lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B:= by
  let:= Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x,SmoothCurve.rankAtStalk]
  rfl
end Pushout
noncomputable local instance _linst_510f_rightAlgebra_3.{_su0,_su1,_su2}:{R:Type _su0}→ {A:Type _su1}→ {B:Type _su2}→ [inst:CommSemiring.{_su0} R]→ [inst_1:Semiring.{_su1} A]→ [inst_2:Algebra.{_su0,_su1} R A]→ [inst_3:CommSemiring.{_su2} B]→ [inst_4:Algebra.{_su0,_su2} R B]→ Algebra.{_su2,max _su2 _su1} B (TensorProduct.{_su0,_su1,_su2} R A B):= @_root_.Algebra.TensorProduct.rightAlgebra.{_su0,_su1,_su2}
public instance (K:Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _
noncomputable local instance _linst_510f_rightAlgebra_4.{_su0,_su1,_su2}:{R:Type _su0}→ {A:Type _su1}→ {B:Type _su2}→ [inst:CommSemiring.{_su0} R]→ [inst_1:Semiring.{_su1} A]→ [inst_2:Algebra.{_su0,_su1} R A]→ [inst_3:CommSemiring.{_su2} B]→ [inst_4:Algebra.{_su0,_su2} R B]→ Algebra.{_su2,max _su2 _su1} B (TensorProduct.{_su0,_su1,_su2} R A B):= @_root_.Algebra.TensorProduct.rightAlgebra.{_su0,_su1,_su2}
lemma HdR.isBaseChange_tensor (k K A:Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    IsBaseChange K (HdR.mapTo K (Algebra.TensorProduct.includeRight :
      A →ₐ[k] (K ⊗[k] A))) :=
  HdR.isBaseChange k K A _
variable (k A B) in
lemma SmoothCurve.of_etale [SmoothCurve k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B]:SmoothCurve k B:= by
  let:= Algebra.Smooth.comp k A B
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquivOfFormallyEtale k A B).symm,
    Module.rankAtStalk_baseChange x,SmoothCurve.rankAtStalk]
  rfl
public instance [SmoothCurve k A] (a:A):SmoothCurve k (Localization.Away a) :=
  SmoothCurve.of_etale k A _
public instance (k:Type*) [Field k]:SmoothCurve k (Polynomial k) where
  rankAtStalk:= by
    rw [Module.rankAtStalk_eq_of_equiv (polynomialEquiv k),
      Module.rankAtStalk_self]
section Line
variable {k:Type} [Field k]
public instance (L:Line k):SmoothCurve k L.R:= by
  let:Algebra.Etale (Polynomial k) L.R :=
    Algebra.Etale.of_isLocalizationAway L.d
  exact SmoothCurve.of_etale k (Polynomial k) _
public instance {L:Line k} (A:Cover L):SmoothCurve k A :=
  SmoothCurve.of_etale k L.R A
end Line
end OAT.Curves
end
end
end

-- Arith.Geometry.Minima
section
section
noncomputable section
namespace OAT.Arith
open Module (Basis finrank)
open scoped Classical
variable (K:Type*) [Field K] {V:Type*} [AddCommGroup V] [Module K V]
public def lowSpan (S:Set V) (h:V→ ℝ) (t:ℝ):Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}
public def minimum (S:Set V) (h:V→ ℝ) (i:ℕ):ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}
public structure DiscreteCost (S:Set V) (h:V→ ℝ):Prop where
  span:Submodule.span K S = ⊤
  finite (t:ℝ):(h '' {x ∈ S | h x ≤ t}).Finite
end OAT.Arith
end
end
end

-- Arith.Gauge.NF
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
universe u v
variable {K:Type u} [Field K] [NumberField K]
public instance:System (Place K) K where
  abv:= Place.abv
  IsArch:= Place.IsInf
  nonarch:= Place.isNonarchimedean
  mean f:= ∑ᶠ v,v.weight * f v
  light:= Function.HasFiniteSupport
@[simp] theorem abv_place (w:Place K):abv w = w.abv:= rfl
@[simp] theorem isArch_place (w:Place K):IsArch w ↔ w.IsInf:= Iff.rfl
theorem mean_place (f:Place K→ ℝ) :
    mean f = ∑ᶠ w,w.weight * f w:= rfl
theorem light_place (f:Place K→ ℝ) :
    Light f ↔ Function.HasFiniteSupport f:= Iff.rfl
variable {V:Type v}
public def ball (g:Place K→ V→ ℝ) (t:ℝ):Set V :=
  {x | ∀ w,g w x ≤ exp (arch w t)}
theorem mem_ball {g:Place K→ V→ ℝ} {t:ℝ} {x:V} :
    x ∈ ball g t ↔ ∀ w,g w x ≤ exp (arch w t):= Iff.rfl
public structure Rounds (g:Place K→ V→ ℝ) (E:Place K→ ℝ):Prop where
  light:Light E
  nonneg (w):0 ≤ E w
  up (w:Place K) (hw:¬ w.IsInf) (x:V) :
    ∃ a:K,g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x
variable [AddCommGroup V] [Module K V]
public abbrev minHeight (g:Place K→ V→ ℝ):ℕ→ ℝ:= minimum K Set.univ (height g)
variable (K)
public def spanLoss:ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b:Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i,IsIntegral ℤ (b i)) ∧ ∀ w:NumberField.InfinitePlace K,
      (∑ i,w (b i)) ≤ exp t})
public def fieldLoss:ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K
theorem spanLoss_nonneg:0 ≤ spanLoss K:= le_max_left ..
theorem fieldLoss_ge:100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)
variable {K}
public def loss (n:ℕ) (E:Place K→ ℝ):ℝ :=
  fieldLoss K + mean E + 4 * log ((n:ℝ) + 1)
public class ScalarCover:Prop where
  cover {K:Type u} [Field K] [NumberField K] {R:Place K→ ℝ} (hR:Light R)
    (hfinite:∀ w:Place K,¬ w.IsInf→ ∃ a:K,w.abv a = exp (R w))
    (hmean:fieldLoss K ≤ mean R) (c:Place K→ K) (hc:Function.HasFiniteSupport c) :
    ∃ a:K,a ≠ 0 ∧ ∀ w,w.abv (a - c w) ≤ exp (R w)
public class MinkowskiLaws:Prop where
  finite {K:Type u} [Field K] [NumberField K]
    {V:Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g) (t:ℝ) :
    (ball g t).Finite
  height_le {K:Type u} [Field K] [NumberField K]
    {V:Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g) {t:ℝ} {x:V}
    (hx:x ∈ ball g t) (hne:x ≠ 0):height g x ≤ t
  represent {K:Type u} [Field K] [NumberField K]
    {V:Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g) {E:Place K→ ℝ} (hE:Rounds g E)
    (x:V) :
    ∃ a:K,a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E)
  discrete {K:Type u} [Field K] [NumberField K]
    {V:Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g) :
    DiscreteCost K Set.univ (height g)
  sum_minHeight {K:Type u} [Field K] [NumberField K]
    {V:Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g) {E:Place K→ ℝ} (hE:Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V),minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E)
  log_count {K:Type u} [Field K] [NumberField K]
    {V:Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g:Place K→ V→ ℝ} (hg:Good g) {E:Place K→ ℝ} (hE:Rounds g E)
    (t:ℝ) :
    |log (ball g t).ncard / finrank ℚ K -
        ∑ i ∈ Finset.range (finrank K V),max 0 (t - minHeight g i)| ≤
      finrank K V * loss (finrank K V) E
end OAT.Arith.Gauge
end
end
end

-- CurvePeriods.Comparison
section
section
noncomputable section
namespace OAT.CurvePeriods
open NumberField
open scoped Kronecker
variable (K:Type) [Field K]
public structure Comparison (n:Type) [Fintype n] where
  mat:InfinitePlace K→ Matrix n n ℂ
  surjective (v):Function.Surjective (mat v).mulVec
variable {K} {n m l n' m':Type}
  [Fintype n] [Fintype m] [Fintype l] [Fintype n'] [Fintype m']
namespace Comparison
lemma ext (c d:Comparison K n) (h:∀ v,c.mat v = d.mat v):c = d:= by
  cases c; cases d
  cases funext h
  rfl
lemma unit (c:Comparison K n) (v:InfinitePlace K) [DecidableEq n]:IsUnit (c.mat v) :=
  Matrix.mulVec_surjective_iff_isUnit.mp (c.surjective v)
public def ofUnit [DecidableEq n] (M:InfinitePlace K→ Matrix n n ℂ)
    (h:∀ v,IsUnit (M v)):Comparison K n where
  mat:= M
  surjective v:= Matrix.mulVec_surjective_iff_isUnit.mpr (h v)
@[simp] lemma mat_ofUnit [DecidableEq n] (M:InfinitePlace K→ Matrix n n ℂ)
    (h):(ofUnit M h).mat = M:= rfl
open scoped Classical in
public instance:One (Comparison K n):= ⟨ofUnit (fun _ => 1) fun _ => isUnit_one⟩
@[simp] lemma mat_one [D:DecidableEq n] (v:InfinitePlace K) :
    (1:Comparison K n).mat v = 1:= by
  rw [Subsingleton.elim D (Classical.typeDecidableEq n)]
  rfl
open scoped Classical
public def sum (c:Comparison K n) (d:Comparison K m):Comparison K (n ⊕ m) :=
  ofUnit (fun v => Matrix.fromBlocks (c.mat v) 0 0 (d.mat v)) fun v =>
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨c.unit v,d.unit v⟩
@[simp] lemma mat_sum (c:Comparison K n) (d:Comparison K m) (v) :
    (c.sum d).mat v = Matrix.fromBlocks (c.mat v) 0 0 (d.mat v):= rfl
@[simp] lemma sum_one_one :
    (1:Comparison K n).sum (1:Comparison K m) = 1 :=
  ext _ _ fun v => by simp
public def prod (c:Comparison K n) (d:Comparison K m):Comparison K (n × m) :=
  ofUnit (fun v => c.mat v ⊗ₖ d.mat v) fun v =>
    Matrix.IsUnit.kronecker (c.unit v) (d.unit v)
@[simp] lemma mat_prod (c:Comparison K n) (d:Comparison K m) (v) :
    (c.prod d).mat v = c.mat v ⊗ₖ d.mat v:= rfl
@[simp] lemma prod_one_one :
    (1:Comparison K n).prod (1:Comparison K m) = 1 :=
  ext _ _ fun v => by simp
end Comparison
public structure Projection (c:Comparison K n) (d:Comparison K m) where
  mat:Matrix m n ℚ
  surjective:Function.Surjective mat.mulVec
  intertwine (v) :
    mat.map (algebraMap ℚ ℂ) * c.mat v = d.mat v * mat.map (algebraMap ℚ ℂ)
namespace Projection
variable {c:Comparison K n} {d:Comparison K m} {e:Comparison K l}
  {c':Comparison K n'} {d':Comparison K m'}
lemma exists_rightInverse [DecidableEq m] (p:Projection c d) :
    ∃ B:Matrix n m ℚ,p.mat * B = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mp p.surjective
public def refl [DecidableEq n] (c:Comparison K n):Projection c c where
  mat:= 1
  surjective:= Matrix.mulVec_surjective_iff_isUnit.mpr isUnit_one
  intertwine _:= by rw [Matrix.map_one _ (map_zero _) (map_one _)]; simp
public def trans (p:Projection c d) (q:Projection d e):Projection c e where
  mat:= q.mat * p.mat
  surjective:= by
    intro y
    rcases q.surjective y with ⟨z,rfl⟩
    rcases p.surjective z with ⟨_,rfl⟩
    rw [Matrix.mulVec_mulVec]
    exact ⟨_,rfl⟩
  intertwine v:= by
    rw [Matrix.map_mul,Matrix.mul_assoc,p.intertwine,← Matrix.mul_assoc,q.intertwine,
      Matrix.mul_assoc]
open scoped Classical
public def sum (p:Projection c d) (q:Projection c' d') :
    Projection (c.sum c') (d.sum d') where
  mat:= Matrix.fromBlocks p.mat 0 0 q.mat
  surjective:= by
    obtain ⟨a,ha⟩:= p.exists_rightInverse
    obtain ⟨b,hb⟩:= q.exists_rightInverse
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨Matrix.fromBlocks a 0 0 b,?_⟩
    simp [Matrix.fromBlocks_multiply,ha,hb]
  intertwine v:= by
    simp only [Matrix.fromBlocks_map,Comparison.mat_sum,Matrix.map_zero _ (map_zero _),
      Matrix.fromBlocks_multiply,p.intertwine,q.intertwine,Matrix.mul_zero,Matrix.zero_mul]
public def prod (p:Projection c d) (q:Projection c' d') :
    Projection (c.prod c') (d.prod d') where
  mat:= p.mat ⊗ₖ q.mat
  surjective:= by
    obtain ⟨a,ha⟩:= p.exists_rightInverse
    obtain ⟨b,hb⟩:= q.exists_rightInverse
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨a ⊗ₖ b,?_⟩
    rw [← Matrix.mul_kronecker_mul,ha,hb,Matrix.one_kronecker_one]
  intertwine v:= by
    have h:(p.mat ⊗ₖ q.mat).map (algebraMap ℚ ℂ) =
        p.mat.map (algebraMap ℚ ℂ) ⊗ₖ q.mat.map (algebraMap ℚ ℂ):= by
      ext i j
      exact map_mul (algebraMap ℚ ℂ) _ _
    simp only [h,Comparison.mat_prod,← Matrix.mul_kronecker_mul,p.intertwine,q.intertwine]
lemma eq_one (p:Projection c d) (h:c = 1):d = 1:= by
  subst c
  obtain ⟨B,hB⟩:= p.exists_rightInverse
  apply Comparison.ext
  intro v
  rw [Comparison.mat_one]
  have hB':p.mat.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ) = 1:= by
    rw [← Matrix.map_mul,hB,Matrix.map_one _ (map_zero _) (map_one _)]
  calc d.mat v
      _ = d.mat v * (p.mat.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ)):= by rw [hB',mul_one]
      _ = 1:= by rw [← Matrix.mul_assoc,← p.intertwine,Comparison.mat_one,Matrix.mul_one,hB']
end Projection
public structure CmpFamily (K:Type) [Field K] where
  mem:∀ {n:Type} [Fintype n],Comparison K n→ Prop
  one:∀ {n:Type} [Fintype n],mem (1:Comparison K n)
  sum:∀ {n m:Type} [Fintype n] [Fintype m]
        {c:Comparison K n} {d:Comparison K m},
        mem c→ mem d→ mem (c.sum d)
  prod:∀ {n m:Type} [Fintype n] [Fintype m]
        {c:Comparison K n} {d:Comparison K m},
        mem c→ mem d→ mem (c.prod d)
  quot:∀ {n m:Type} [Fintype n] [Fintype m]
        {c:Comparison K n} {d:Comparison K m},
        Projection c d→ mem c→ mem d
namespace CmpFamily
variable (K) in
public def trivial:CmpFamily K where
  mem c:= c = 1
  one:= rfl
  sum:= by rintro _ _ _ _ _ _ rfl rfl; exact Comparison.sum_one_one
  prod:= by rintro _ _ _ _ _ _ rfl rfl; exact Comparison.prod_one_one
  quot p:= p.eq_one
@[simp] lemma trivial_mem (c:Comparison K n):(trivial K).mem c ↔ c = 1:= Iff.rfl
end CmpFamily
end OAT.CurvePeriods
end
end
end

-- Arith.Place.Infinity
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAT.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place.Infinity
open NumberField.InfinitePlace
variable (v:InfinitePlace K)
public def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __:= (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _:= rfl
lemma isometry_equivMathlib:Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl
public def embedding:(Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom
lemma isometry_embedding:Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)
@[simp] lemma embedding_algebraMap (x:K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)
@[simp] lemma norm_embedding (x):‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x
variable {v}
public def ringEquivReal (hv:v.IsReal):(Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
@[simp] lemma coe_ringEquivReal (hv:v.IsReal) (x) :
    (ringEquivReal hv x:ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _
lemma isometry_ringEquivReal (hv:v.IsReal):Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)
public def ringEquivComplex (hv:v.IsComplex):(Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)
lemma ringEquivComplex_apply (hv:v.IsComplex) (x) :
    ringEquivComplex hv x = embedding v x:= rfl
variable (v)
lemma exists_ofReal :
    ∃ f:ℝ →+* (Place.inf v).Completion,∀ r,embedding v (f r) = r:= by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom,fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x:ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩
public instance:NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra:= (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x:= by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul,←norm_embedding,(exists_ofReal v).choose_spec,Complex.norm_real]
@[simp] lemma embedding_algebraMap_real (r:ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r
variable {v}
public def equivReal (hv:v.IsReal):(Place.inf v).Completion ≃ₐ[ℝ] ℝ where
  __:= ringEquivReal hv
  commutes' x:= Complex.ofReal_injective
    ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x))
@[simp] lemma coe_equivReal (hv:v.IsReal) (x) :
    (equivReal hv x:ℂ) = embedding v x :=
  coe_ringEquivReal hv x
lemma isometry_equivReal (hv:v.IsReal):Isometry (equivReal hv) :=
  isometry_ringEquivReal hv
@[simp] lemma norm_equivReal (hv:v.IsReal) (x):‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x
@[simp] lemma equivReal_algebraMap (hv:v.IsReal) (x:K) :
    equivReal hv (algebraMap K _ x) = InfinitePlace.embedding_of_isReal hv x :=
  Complex.ofReal_injective (by simp)
public def equivComplex (hv:v.IsComplex):(Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __:= ringEquivComplex hv
  commutes':= embedding_algebraMap_real v
lemma equivComplex_apply (hv:v.IsComplex) (x) :
    equivComplex hv x = embedding v x:= rfl
lemma isometry_equivComplex (hv:v.IsComplex):Isometry (equivComplex hv) :=
  isometry_embedding v
@[simp] lemma norm_equivComplex (hv:v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _
@[simp] lemma equivComplex_algebraMap (hv:v.IsComplex) (x:K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _
variable (v)
lemma finrank:Module.finrank ℝ (Place.inf v).Completion = v.mult:= by
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq,Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq,Complex.finrank_real_complex]
public instance:FiniteDimensional ℝ (Place.inf v).Completion :=
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)
lemma proper:ProperSpace (Place.inf v).Completion:= inferInstance
end Place.Infinity
public structure RootI (K:Type*) [Field K] where
  val:K
  sq:val ^ 2 = -1
theorem RootI.ext {F:Type*} [Field F] {x y:RootI F} (h:x.val = y.val):x = y:= by cases x; cases y; simp_all
namespace RootI
open NumberField.InfinitePlace
variable (i:RootI K) (v:InfinitePlace K)
include i
section
omit i
variable {A B:Type*} [Field A] [Field B]
public def map (f:A →+* B) (j:RootI A):RootI B where
  val:= f j.val
  sq:= by rw [← map_pow,j.sq,map_neg,map_one]
@[simp] lemma val_map (f:A →+* B) (j:RootI A) :
    (j.map f).val = f j.val:= rfl
end
omit [NumberField K] in
lemma isComplex:v.IsComplex:= by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq:= (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]
omit [NumberField K] in
lemma mult_eq:v.mult = 2:= mult_isComplex ⟨v,i.isComplex v⟩
lemma exists_equiv:∃ e:(Place.inf v).Completion ≃ₐ[ℝ] ℂ,Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I:= by
  let e:= Place.Infinity.equivComplex (i.isComplex v)
  let z:= algebraMap K (Place.inf v).Completion i.val
  have he:Isometry e:= Place.Infinity.isometry_equivComplex _
  have h:e z ^ 2 = Complex.I ^ 2:= by rw [← map_pow]; simp [z,← map_pow,i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e,he,h⟩
  · refine ⟨e.trans Complex.conjAe,Complex.conjLIE.isometry.comp he,?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]
public def algEquiv:(Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose
public def equiv:(Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv
public def embedding:K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)
lemma isometry_equiv:Isometry (i.equiv v) :=
  (i.exists_equiv v).choose_spec.1
@[simp] lemma embedding_val:i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2
@[simp] lemma equiv_algebraMap (x:K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x:= rfl
@[simp] lemma equiv_algebraMap_real (x:ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x
lemma algEquiv_apply (x) :
    i.algEquiv v x = i.equiv v x:= rfl
@[simp] lemma norm_equiv (x):‖i.equiv v x‖ = ‖x‖ :=
  (i.isometry_equiv v).norm_map_of_map_zero (map_zero _) x
@[simp] lemma norm_equiv_symm (x):‖(i.equiv v).symm x‖ = ‖x‖:= by
  rw [← i.norm_equiv v,RingEquiv.apply_symm_apply]
@[simp] lemma norm_embedding (x):‖i.embedding v x‖ = v x:= by
  rw [← equiv_algebraMap,norm_equiv,Place.norm_algebraMap]
  rfl
@[simp] lemma mk_embedding:InfinitePlace.mk (i.embedding v) = v :=
  InfinitePlace.ext _ _ (i.norm_embedding v)
lemma embedding_injective:Function.Injective i.embedding :=
  Function.LeftInverse.injective (i.mk_embedding)
lemma embedding_eq_iff (σ:K →+* ℂ) :
    i.embedding v = σ ↔ InfinitePlace.mk σ = v ∧ σ i.val = Complex.I:= by
  refine ⟨?_,?_⟩
  · rintro rfl; exact ⟨i.mk_embedding _,i.embedding_val _⟩
  · rintro ⟨h,hs⟩
    rcases InfinitePlace.mk_eq_iff.mp ((i.mk_embedding v).trans h.symm) with e | e
    · exact e
    · rw [←e,ComplexEmbedding.conjugate_coe_eq,i.embedding_val,Complex.conj_I] at hs
      exfalso
      exact (neg_ne_self.mpr Complex.I_ne_zero) hs
lemma embedding_mk (σ:K →+* ℂ) (hσ:σ i.val = Complex.I) :
    i.embedding (.mk σ) = σ :=
  (i.embedding_eq_iff _ _).mpr ⟨rfl,hσ⟩
lemma embedding_comap (f:K →+* L) (w:InfinitePlace L) :
    i.embedding (w.comap f) = ((i.map f).embedding w).comp f:= by
  rw [embedding_eq_iff,← InfinitePlace.comap_mk,mk_embedding]
  exact ⟨rfl,(i.map f).embedding_val w⟩
lemma embedding_map_apply (f:K →+* L) (w:InfinitePlace L) (x:K) :
    (i.map f).embedding w (f x) = i.embedding (w.comap f) x :=
  RingHom.congr_fun (i.embedding_comap f w).symm x
lemma place_abv (w:Place K):w.abv i.val = 1:= by
  apply (sq_eq_sq₀ (w.abv.nonneg _) zero_le_one).mp
  rw [← map_pow,i.sq]
  simp
lemma infinitePlace_apply:v i.val = 1:= i.place_abv (.inf v)
end RootI
end OAT.Arith
end
end
end

-- CurvePeriods.Geometry.Marks
section
section
noncomputable section
namespace OAT.CurvePeriods
open OAT.Arith NumberField
public structure Marks (K:Type) [Field K] [NumberField K] where
  finite:Finset (FinPlace K)
namespace Marks
variable {K:Type} [Field K] [NumberField K]
variable (S:Marks K)
public instance:Membership (Place K) (Marks K) :=
  ⟨fun S v => match v with
   | .inf _ => True
   | .fin p => p ∈ S.finite⟩
@[simp] lemma mem_inf (v:InfinitePlace K):Place.inf v ∈ S:= trivial
@[simp] lemma mem_fin (p:FinPlace K):Place.fin p ∈ S ↔ p ∈ S.finite:= Iff.rfl
lemma mem_of_isInf {v:Place K} (h:v.IsInf):v ∈ S:= by
  cases v
  · simp
  · simp at h
public instance:CoeSort (Marks K) (Type 0):= ⟨fun S => {v:Place K // v ∈ S}⟩
public abbrev inf (v:InfinitePlace K):S:= ⟨Place.inf v,trivial⟩
public abbrev fin (p:S.finite):S:= ⟨Place.fin p.val,p.prop⟩
@[simp] lemma inf_val (v:InfinitePlace K):(S.inf v).val = Place.inf v:= rfl
@[simp] lemma fin_val (p:S.finite):(S.fin p).val = Place.fin p.val:= rfl
public def elim {motive:S→ Sort*}
    (arch:∀ v,motive (S.inf v)) (nonarch:∀ p,motive (S.fin p)) :
    (x:S)→ motive x
  | ⟨.inf v,_⟩ => arch v
  | ⟨.fin p,hp⟩ => nonarch ⟨p,hp⟩
@[simp] lemma elim_inf {motive:S→ Sort*}
    (a:∀ v,motive (S.inf v)) (b:∀ p,motive (S.fin p)) (v) :
    S.elim (motive:= motive) a b (S.inf v) = a v:= rfl
@[simp] lemma elim_fin {motive:S→ Sort*}
    (a:∀ v,motive (S.inf v)) (b:∀ p,motive (S.fin p)) (p) :
    S.elim (motive:= motive) a b (S.fin p) = b p:= rfl
public def equiv:InfinitePlace K ⊕ S.finite ≃ S where
  toFun:= Sum.elim S.inf S.fin
  invFun:= S.elim Sum.inl Sum.inr
  left_inv x:= by cases x <;> rfl
  right_inv x:= by rcases x with ⟨_|_,_⟩ <;> rfl
public instance:Fintype S:= Fintype.ofEquiv _ S.equiv
lemma sum {A:Type*} [AddCommMonoid A] (f:S→ A) :
    (∑ v:S,f v) =
      (∑ v,f (S.inf v)) + ∑ p,f (S.fin p):= by
  rw [← Equiv.sum_comp S.equiv f,Fintype.sum_sum_type]
  rfl
lemma prod {A:Type*} [CommMonoid A] (f:S→ A) :
    (∏ v:S,f v) =
      (∏ v,f (S.inf v)) * ∏ p,f (S.fin p):= by
  rw [← Equiv.prod_comp S.equiv f,Fintype.prod_sum_type]
  rfl
lemma finite_set:Set.Finite {v:Place K | v ∈ S}:= by
  exact Set.finite_coe_iff.mp (inferInstanceAs (Finite S))
end Marks
variable {K:Type} [Field K] [NumberField K]
public def supNormAt {d:Type} (v:Place K) (x:d→ K):ℝ :=
  ⨆ i,v.abv (x i)
public def projHt {d:Type} (x:d→ K):ℝ :=
  ∑ᶠ v:Place K,v.weight * Real.log (supNormAt v x)
public abbrev LocalCoeff (S:Marks K) :=
  ∀ v:S,IntermediateField K v.val.Completion
public def testProduct {S:Marks K} {d:Type} [Fintype d]
    (M:∀ v:S,Matrix d d v.val.Completion) (x:d→ K):ℝ :=
  ∏ v:S,∏ i,(‖(M v).mulVec (fun j => algebraMap K _ (x j)) i‖ /
    supNormAt v.val x) ^ v.val.weight
public def JointSubspace (S:Marks K) (E:LocalCoeff S):Prop :=
  ∀ (d:Type) [Fintype d],2 ≤ Fintype.card d →
  ∀ (M:∀ v:S,Matrix d d v.val.Completion),
  (∀ v:S,LinearIndependent v.val.Completion (M v).row)→ (∀ v i j,M v i j ∈ E v) →
  ∀ ε:ℝ,0 < ε →
    ∃ U:Finset (Submodule K (d→ K)),(∀ W ∈ U,W ≠ ⊤) ∧
      ∀ x:d→ K,x ≠ 0 →
        testProduct M x < Real.exp ((-(Fintype.card d + ε)) * projHt x) →
        ∃ W ∈ U,x ∈ W
public def Escapes (K:Type) [Field K] {V:Type} [AddCommGroup V] [Module K V]
    {X:Type} (x:X→ V) (l:Filter X):Prop :=
  ∀ W:Submodule K V,W ≠ ⊤→ ∀ᶠ i in l,x i ∉ W
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Local
section
section
noncomputable section
namespace OAT.CurvePeriods
public def IntegerProduct (S:Finset Nat.Primes) {A:Type} [NormedField A] [CharZero A]
    (E:IntermediateField ℚ A)
    {P:S→ Type} [∀ p,NormedField (P p)] [∀ p,CharZero (P p)]
    (D:∀ p,IntermediateField ℚ (P p)):Prop :=
  ∀ (d:Type) [Fintype d],2 ≤ Fintype.card d →
  ∀ (a:Matrix d d A) (b:∀ p,Matrix d d (P p)),
  LinearIndependent A a.row→ (∀ p,LinearIndependent (P p) (b p).row) →
  (∀ i j,a i j ∈ E)→ (∀ p i j,b p i j ∈ D p) →
  ∀ ε:ℝ,0 < ε →
    ∃ W:Finset (Submodule ℚ (d→ ℚ)),(∀ w ∈ W,w ≠ ⊤) ∧
      ∀ x:d→ ℤ,x ≠ 0 →
      (∏ i,‖a.mulVec (fun j => x j) i‖) *
        (∏ p:S,∏ i,‖(b p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
      ∃ w ∈ W,(fun j => (x j:ℚ)) ∈ w
public structure Tests (K L V:Type) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] where
  ι:Type
  [finite:Finite ι]
  row:ι→ V →ₗ[K] L
  wt:ι→ ℝ
public instance {K L V:Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] (A:Tests K L V):Finite A.ι:= A.finite
namespace Tests
open Module
variable {K L V W:Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
public def Spans (A:Tests K L V):Prop :=
  Submodule.span L (Set.range A.row) = ⊤
public def DefinedOver (A:Tests K L V) (E:IntermediateField K L):Prop :=
  ∀ j x,A.row j x ∈ E
public abbrev comp (B:Tests K L W) (f:V →ₗ[K] W):Tests K L V where
  ι:= B.ι
  row j:= (B.row j).comp f
  wt:= B.wt
public abbrev restrict (A:Tests K L V) (U:Submodule K V):Tests K L U :=
  A.comp U.subtype
public abbrev sub (A:Tests K L V) {J:Type} [Finite J] (f:J→ A.ι):Tests K L V where
  ι:= J
  row j:= A.row (f j)
  wt j:= A.wt (f j)
public abbrev append (A B:Tests K L V):Tests K L V where
  ι:= A.ι ⊕ B.ι
  row:= Sum.elim A.row B.row
  wt:= Sum.elim A.wt B.wt
public def flag (A:Tests K L V) (s:ℝ):Submodule L (V →ₗ[K] L) :=
  Submodule.span L {φ | ∃ i,s ≤ A.wt i ∧ A.row i = φ}
public def Pulls (A:Tests K L V) (B:Tests K L W) (f:V →ₗ[K] W):Prop :=
  ∀ j,(B.row j).comp f ∈ A.flag (B.wt j)
public def IsBasis (A:Tests K L V) {J:Type} [Finite J] (r:J→ A.ι):Prop :=
  (A.sub r).Spans ∧ LinearIndependent L (A.row ∘ r)
public def cost (A:Tests K L V):ℝ :=
  sSup {b | ∃ r:Fin (finrank K V)→ A.ι,A.IsBasis r ∧ ∑ i,A.wt (r i) = b}
public def mag [Norm L] (A:Tests K L V) (t:ℝ) (x:V):ℝ :=
  sSup (insert 0 (Set.range fun j => Real.exp (A.wt j * t) * ‖A.row j x‖))
variable {J d:Type} [Finite J]
public abbrev ofMatrix (K:Type) [Field K] [Algebra K L] [Finite d]
    (M:Matrix J d L) (a:J→ ℝ):Tests K L (d→ K) where
  ι:= J
  row j:= (Pi.basisFun K d).constr L (M j)
  wt:= a
public def matrix [Finite d] (A:Tests K L (d→ K)):Matrix A.ι d L :=
  Matrix.of fun j => ((Pi.basisFun K d).constr L).symm (A.row j)
lemma ofMatrix_apply [Fintype d] (M:Matrix J d L) (a:J→ ℝ) (j:J)
    (x:d→ K) :
    (ofMatrix K M a).row j x = M.mulVec (fun i => algebraMap K L (x i)) j:= by
  change ((Pi.basisFun K d).constr L (M j)) x = ∑ i,_
  simp [Basis.constr_apply_fintype,Algebra.smul_def,mul_comm]
lemma matrix_mulVec [Fintype d] (A:Tests K L (d→ K)) (j:A.ι)
    (x:d→ K) :
    A.matrix.mulVec (fun i => algebraMap K L (x i)) j = A.row j x:= by
  rw [← ofMatrix_apply A.matrix A.wt j x]
  exact DFunLike.congr_fun (((Pi.basisFun K d).constr L).apply_symm_apply (A.row j)) x
variable (K)
lemma ofMatrix_li_iff [Finite d] (M:Matrix J d L) (a:J→ ℝ) :
    LinearIndependent L (ofMatrix K M a).row ↔ LinearIndependent L M.row:= by
  let e:= (Pi.basisFun K d).constr (M':= L) L
  exact ⟨LinearIndependent.of_comp e.toLinearMap,fun h => h.map' e.toLinearMap e.ker⟩
lemma ofMatrix_spans [Finite d] {M:Matrix d d L}
    (h:LinearIndependent L M.row) (a:d→ ℝ) :
    (ofMatrix K M a).Spans:= by
  let:= Fintype.ofFinite d
  let e:= (Pi.basisFun K d).constr (M':= L) L
  change Submodule.span L (Set.range (e.toLinearMap ∘ M.row)) = ⊤
  rw [Set.range_comp,← Submodule.map_span,h.span_eq_top_of_card_eq_finrank'
    (finrank_fintype_fun_eq_card L).symm,Submodule.map_top]
  exact e.range
public abbrev coords (L d:Type) [Field L] [Algebra K L] [Finite d] :
    Tests K L (d→ K) where
  ι:= d
  row i:= (Algebra.linearMap K L).comp (LinearMap.proj i)
  wt _:= 0
end Tests
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Box
section
section
noncomputable section
namespace OAT.CurvePeriods
open Filter Module
public def IsVertex (n:ℕ) (γ:ℕ→ ℝ) (g:ℕ):Prop :=
  g ≤ n ∧ (g = 0 ∨ g = n ∨ γ (g - 1) < γ g)
public def numSlopesLE (n:ℕ) (γ:ℕ→ ℝ) (s:ℝ):ℕ :=
  ((Finset.range n).filter (γ · ≤ s)).card
section
variable {K d:Type} [Field K] [Fintype d]
public def ordinate (γ:ℕ→ ℝ) (g:ℕ):ℝ:= ∑ i ∈ Finset.range g,γ i
public structure IsLowerPolygon (c:Submodule K (d→ K)→ ℝ) (γ:ℕ→ ℝ):Prop where
  mono:MonotoneOn γ (Set.Iio (Fintype.card d))
  le (W:Submodule K (d→ K)):ordinate γ (finrank K W) ≤ c W
  attains {g:ℕ}:IsVertex (Fintype.card d) γ g →
    ∃ W:Submodule K (d→ K),finrank K W = g ∧ c W = ordinate γ g
public def score (c:Submodule K (d→ K)→ ℝ) (s:ℝ) (W:Submodule K (d→ K)):ℝ :=
  s * finrank K W - c W
public structure IsLargest (c:Submodule K (d→ K)→ ℝ) (s:ℝ)
    (W:Submodule K (d→ K)):Prop where
  le (U):score c s U ≤ score c s W
  greatest {U}:score c s U = score c s W→ U ≤ W
public structure HasFace (c:Submodule K (d→ K)→ ℝ) (γ:ℕ→ ℝ)
    (s:ℝ) (W:Submodule K (d→ K)):Prop extends IsLargest c s W where
  score_eq:score c s W = ∑ i ∈ Finset.range (Fintype.card d),max (s - γ i) 0
  dim_eq:finrank K W = numSlopesLE (Fintype.card d) γ s
end
section
variable {X:Type}
public def HasCount (box:ℝ→ ℝ→ Set X) (a:ℝ):Prop :=
  ∀ ε:ℝ,0 < ε→ ∃ δ:ℝ,0 < δ ∧
    ∀ᶠ H:ℝ in atTop,∀ T:Set X,box H (-δ) ⊆ T→ T ⊆ box H δ →
      T.Finite ∧ H ^ (a - ε) ≤ (T.ncard:ℝ) ∧ (T.ncard:ℝ) ≤ H ^ (a + ε)
variable {K d:Type} [Field K] [Fintype d]
public structure HasBoxFace (ι:X→ d→ K) (box:ℝ→ ℝ→ ℝ→ Set X)
    (D:ℝ) (c:Submodule K (d→ K)→ ℝ) (γ:ℕ→ ℝ)
    (s:ℝ) (W:Submodule K (d→ K)):Prop extends HasFace c γ s W where
  count:HasCount (fun H => box H s) (D * score c s W)
  upper:∃ δ:ℝ,0 < δ ∧ ∀ᶠ H:ℝ in atTop,
    Submodule.span K (ι '' box H s δ) ≤ W
  lower (r:ℝ) (h:∀ i < Fintype.card d,γ i ≤ s→ γ i < r) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ H:ℝ in atTop,
      W ≤ Submodule.span K (ι '' box H r (-δ))
public structure HasBoxMinima (ι:X→ d→ K) (box:ℝ→ ℝ→ ℝ→ Set X)
    (γ:ℕ→ ℝ):Prop where
  past (i:ℕ) (hi:i < Fintype.card d) (ε:ℝ) (hε:0 < ε) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ H:ℝ in atTop,
      i < finrank K (Submodule.span K (ι '' box H (γ i + ε) (-δ))) ∧
      finrank K (Submodule.span K (ι '' box H (γ i - ε) δ)) ≤ i
end
scoped instance boxFactPrime (p:Nat.Primes):Fact (Nat.Prime p):= ⟨p.2⟩
public structure BoxData (S:Finset Nat.Primes) (d:Type) where
  real:Tests ℚ ℝ (d→ ℚ)
  padic:∀ p:S,Tests ℚ ℚ_[p.1] (d→ ℚ)
namespace BoxData
variable {S:Finset Nat.Primes} {d:Type}
public def cast (x:d→ ℤ):d→ ℚ:= fun i => x i
variable [Fintype d]
public def box (B:BoxData S d) (H s e:ℝ):Set (d→ ℤ) :=
  {x | ‖x‖ ≤ H ^ (s + e) ∧
    (∀ j,‖B.real.row j (cast x)‖ ≤ H ^ (s - B.real.wt j + e)) ∧
    ∀ p j,‖(B.padic p).row j (cast x)‖ ≤ H ^ (-(B.padic p).wt j + e)}
public def points (B:BoxData S d) (H s:ℝ):Set (d→ ℤ):= B.box H s 0
public def cost (B:BoxData S d) (W:Submodule ℚ (d→ ℚ)):ℝ :=
  ((B.real.append (Tests.coords ℚ ℝ d)).restrict W).cost +
    ∑ p:S,(((B.padic p).append (Tests.coords ℚ _ d)).restrict W).cost
public def DefinedOver (B:BoxData S d) (E:IntermediateField ℚ ℝ)
    (D:∀ p:S,IntermediateField ℚ ℚ_[p.1]):Prop :=
  B.real.DefinedOver E ∧ ∀ p,(B.padic p).DefinedOver (D p)
public structure Conclusions (B:BoxData S d):Prop where
  polygon:∃ γ,IsLowerPolygon B.cost γ ∧
    (∀ s,∃ W,HasBoxFace cast B.box 1 B.cost γ s W) ∧
    HasBoxMinima cast B.box γ
  only_zero (s:ℝ):(∀ W:Submodule ℚ (d→ ℚ),W ≠ ⊥→ s * finrank ℚ W < B.cost W) →
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ H in atTop,B.box H s δ = {0}
end BoxData
public def IntegralBoxTheorem:Prop :=
  ∀ {S:Finset Nat.Primes} {E:IntermediateField ℚ ℝ}
    {D:∀ p:S,IntermediateField ℚ ℚ_[p.1]},
    IntegerProduct S E D →
    ∀ {d:Type} [Fintype d] {B:BoxData S d},B.DefinedOver E D→ B.Conclusions
public def Tests.rank {K L V:Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] (A:Tests K L V):ℕ :=
  finrank L (Submodule.span L (Set.range A.row))
namespace BoxData
variable {S:Finset Nat.Primes} {d:Type} [Fintype d]
public def Uniform (B:BoxData S d) (u:ℝ):Prop :=
  (∀ j,B.real.wt j = u) ∧ ∀ p j,(B.padic p).wt j = u
public def rank (B:BoxData S d) (W:Submodule ℚ (d→ ℚ)):ℕ :=
  (B.real.restrict W).rank + ∑ p:S,((B.padic p).restrict W).rank
public structure Critical (B:BoxData S d) (u:ℝ):Prop where
  count:∃ W:Submodule ℚ (d→ ℚ),
    IsLargest (fun U => u * B.rank U) 1 W ∧
    HasCount (fun H => B.box H 1) (finrank ℚ W - u * B.rank W)
  below:(∃ W,u * B.rank W < finrank ℚ W) →
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ H in atTop,∃ x ∈ B.box H 1 (-δ),x ≠ 0
  above:(∀ W:Submodule ℚ (d→ ℚ),W ≠ ⊥→ (finrank ℚ W:ℝ) < u * B.rank W) →
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ H in atTop,B.box H 1 δ = {0}
end BoxData
public def CriticalBoxTheorem:Prop :=
  ∀ {S:Finset Nat.Primes} {E:IntermediateField ℚ ℝ}
    {D:∀ p:S,IntermediateField ℚ ℚ_[p.1]},
    IntegerProduct S E D →
    ∀ {d:Type} [Fintype d] {B:BoxData S d},B.DefinedOver E D →
    ∀ {u:ℝ},0 < u→ B.Uniform u→ B.Critical u
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Global
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Filter Module
open scoped Topology Classical
variable {K:Type} [Field K] [NumberField K]
public structure TestSystem (S:Marks K) (d:Type) where
  test:∀ v:S,Tests K v.val.Completion (d→ K)
  spans:∀ v,(test v).Spans
namespace TestSystem
variable {S:Marks K} {d:Type} (A:TestSystem S d)
public def DefinedOver (E:LocalCoeff S):Prop :=
  ∀ v,(A.test v).DefinedOver (E v)
public def cost (W:Submodule K (d→ K)):ℝ :=
  ∑ v:S,v.val.weight * ((A.test v).restrict W).cost
public def mag (t:ℝ) (v:Place K) (x:d→ K):ℝ :=
  if h:v ∈ S then (A.test ⟨v,h⟩).mag t x else supNormAt v x
public def ht (t:ℝ) (x:d→ K):ℝ :=
  ∑ᶠ v:Place K,v.weight * Real.log (A.mag t v x)
public def low (t r:ℝ):Submodule K (d→ K) :=
  Submodule.span K {x | A.ht t x ≤ r}
public def minimum (t:ℝ) (i:ℕ):ℝ :=
  sInf {r | i < finrank K (A.low t r)}
variable [Fintype d]
public def Realizes (t:ℝ) (b:Basis (Fin (Fintype.card d)) K (d→ K)):Prop :=
  ∀ i,A.ht t (b i) = A.minimum t i.val
public def HasLimits (γ:ℕ→ ℝ):Prop :=
  ∀ i < Fintype.card d,
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 (γ i))
public def Converges:Prop:= ∃ γ,A.HasLimits γ
public def Generic:Prop :=
  ∀ (t:ℕ→ ℝ),Tendsto t atTop atTop →
    ∀ x:ℕ→ d→ K,(∀ᶠ n in atTop,x n ≠ 0)→ Escapes K x atTop →
      ∀ s < A.cost ⊤ / Fintype.card d,
        ∀ᶠ n in atTop,s ≤ A.ht (t n) (x n) / t n
public structure PolygonConclusions (γ:ℕ→ ℝ):Prop extends IsLowerPolygon A.cost γ where
  vertex {g}:IsVertex (Fintype.card d) γ g →
    ∃ W:Submodule K (d→ K),finrank K W = g ∧ A.cost W = ordinate γ g ∧
      (∀ U:Submodule K (d→ K),finrank K U = g →
        A.cost U = ordinate γ g→ U = W) ∧
      ∀ᶠ t in atTop,∀ b,A.Realizes t b →
        Submodule.span K (b '' {i | i.val < g}) = W
public def box (H s e:ℝ):Set (d→ K) :=
  {x | ∀ v,A.mag (Real.log H) v x ≤
    if v.IsInf then H ^ (s + e) else if v ∈ S then H ^ e else 1}
public structure StableHull (s:ℝ) (W:Submodule K (d→ K)):Prop where
  upper:∃ ε:ℝ,0 < ε ∧ ∀ᶠ t in atTop,A.low t ((s + ε) * t) ≤ W
  lower (s':ℝ):s < s'→ ∀ᶠ t in atTop,W ≤ A.low t (s' * t)
public structure FaceConclusions (γ:ℕ→ ℝ) (s:ℝ)
    (W:Submodule K (d→ K)):Prop where
  boxFace:HasBoxFace id A.box (finrank ℚ K) A.cost γ s W
  stable:A.StableHull s W
end TestSystem
public def AllGeneric {S:Marks K} (E:LocalCoeff S):Prop :=
  ∀ (d:Type) [Fintype d] (A:TestSystem S d),A.DefinedOver E→ A.Generic
public def AllConverge {S:Marks K} (E:LocalCoeff S):Prop :=
  ∀ (d:Type) [Fintype d] (A:TestSystem S d),A.DefinedOver E→ A.Converges
public structure PolygonTheorem:Prop where
  equivs {K:Type} [Field K] [NumberField K] {S:Marks K} (E:LocalCoeff S) :
    (JointSubspace S E ↔ AllGeneric E) ∧ (AllGeneric E ↔ AllConverge E)
  individual {K:Type} [Field K] [NumberField K] {S:Marks K}
    {d:Type} [Fintype d] (A:TestSystem S d) (γ) :
    A.HasLimits γ→ A.PolygonConclusions γ
  realizes {K:Type} [Field K] [NumberField K] {S:Marks K}
    {d:Type} [Fintype d] (A:TestSystem S d) (t:ℝ) :
    ∃ b,A.Realizes t b
  attained {K:Type} [Field K] [NumberField K] {S:Marks K}
    {d:Type} [Fintype d] (A:TestSystem S d) (t:ℝ) (i:ℕ) (hi:i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i)
public def AdelicBoxTheorem:Prop :=
  ∀ {K:Type} [Field K] [NumberField K] {S:Marks K} {E:LocalCoeff S},
  JointSubspace S E →
  ∀ {d:Type} [Fintype d] (A:TestSystem S d),A.DefinedOver E →
    ∃ γ,A.HasLimits γ ∧ A.PolygonConclusions γ ∧
      (∀ s,∃ W,A.FaceConclusions γ s W) ∧
      HasBoxMinima id A.box γ
public structure BasisSystem (S:Marks K) (d:Type) where
  matrix:∀ v:S,Matrix d d v.val.Completion
  wt:S→ d→ ℝ
  li:∀ v:S,LinearIndependent v.val.Completion (matrix v).row
public abbrev BasisSystem.toTest {S:Marks K} {d:Type} [Finite d]
    (B:BasisSystem S d):TestSystem S d where
  test v:= Tests.ofMatrix K (B.matrix v) (B.wt v)
  spans v:= Tests.ofMatrix_spans K (B.li v) _
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Key
section
section
noncomputable section
open NumberField Matrix
open Real (exp)
open OAT.Arith
namespace OAT.CurvePeriods
section
variable {n R:Type*}
public def RespectsWeight [Zero R] (wt:n→ ℝ) (M:Matrix n n R):Prop :=
  ∀ ⦃i j⦄,wt i ≠ wt j→ M i j = 0
namespace RespectsWeight
variable {wt:n→ ℝ} {M M':Matrix n n R}
lemma smul [Zero R] {S:Type*} [Zero S] [SMulWithZero S R]
    (h:RespectsWeight wt M) (s:S):RespectsWeight wt (s • M):= by
  intro i j hij
  simp only [Matrix.smul_apply,h hij,smul_zero]
lemma mul [Fintype n] [Semiring R] (h:RespectsWeight wt M)
    (h':RespectsWeight wt M'):RespectsWeight wt (M * M'):= by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik:wt i = wt k
  · rw [h' (hik.symm.trans_ne hij),mul_zero]
  · rw [h hik,zero_mul]
lemma one [DecidableEq n] [Semiring R]:RespectsWeight wt (1:Matrix n n R):= by
  intro i j hij
  exact one_apply_ne (ne_of_apply_ne _ hij)
lemma inv [Fintype n] [DecidableEq n] [CommRing R] (h:RespectsWeight wt M) :
    RespectsWeight wt M⁻¹:= by
  by_cases hM:IsUnit M
  · let:= hM.invertible
    intro i j hij
    rcases hij.lt_or_gt with lt | gt
    · have tri:M.BlockTriangular (fun k ↦ -wt k) :=
        fun _ _ hlt ↦ h (neg_lt_neg_iff.mp hlt).ne
      exact blockTriangular_inv_of_blockTriangular tri (neg_lt_neg lt)
    · have tri:M.BlockTriangular wt:= fun _ _ hlt ↦ h hlt.ne'
      exact blockTriangular_inv_of_blockTriangular tri gt
  · rw [nonsing_inv_eq_ringInverse,Ring.inverse_non_unit M hM]
    exact fun _ _ _ ↦ rfl
end RespectsWeight
end
variable {K:Type} [Field K] [NumberField K]
variable {n:Type} [Fintype n] [DecidableEq n]
public structure Betti (S:Marks K) (cmp:Comparison K n) where
  r:S→ Matrix n n ℚ
  unit (u):IsUnit (r u)
  wt:S→ n→ ℝ
  compat (p:S.finite) (v:InfinitePlace K) :
    RespectsWeight (wt (S.fin p))
      ((r (S.fin p)).map (algebraMap ℚ ℂ) * (cmp.mat v)ᵀ *
        ((r (S.fin p)).map (algebraMap ℚ ℂ))⁻¹)
variable {S:Marks K} {cmp:Comparison K n}
namespace Betti
variable (i:RootI K) (B:Betti S cmp)
public def chart (v:InfinitePlace K) (u:S):Matrix n n ℂ :=
  (B.r u).map (algebraMap ℚ ℂ) * (cmp.mat v)ᵀ
lemma unit_r_map (u:S) (F:Type*) [Semiring F] [Algebra ℚ F] :
    IsUnit ((B.r u).map (algebraMap ℚ F)) :=
  (B.unit u).map (algebraMap ℚ F).mapMatrix
lemma unit_chart (v:InfinitePlace K) (u:S):IsUnit (B.chart v u) :=
  (B.unit_r_map u ℂ).mul (by rw [isUnit_transpose]; exact cmp.unit v)
public def test:∀ u:S,Matrix n n u.val.Completion :=
  S.elim (fun v ↦ (B.chart v (S.inf v)).map (i.equiv v).symm)
    (fun p ↦ (B.r (S.fin p)).map (algebraMap ℚ _))
lemma test_inf (v:InfinitePlace K) :
    B.test i (S.inf v) = (B.chart v (S.inf v)).map (i.equiv v).symm:= rfl
lemma test_fin (p:S.finite) :
    B.test i (S.fin p) = (B.r (S.fin p)).map (algebraMap ℚ _):= rfl
lemma unit_test:∀ u:S,IsUnit (B.test i u) :=
  S.elim (fun v ↦ (B.unit_chart v _).map (i.equiv v).symm.toRingHom.mapMatrix)
    (fun _ ↦ B.unit_r_map _ _)
public def system:BasisSystem S n where
  matrix:= B.test i
  wt:= B.wt
  li u:= linearIndependent_rows_of_isUnit (B.unit_test i u)
public def finiteTest (p:S.finite):Matrix n n K :=
  (B.r (S.fin p)).map (algebraMap ℚ K)
lemma unit_finiteTest (p:S.finite):IsUnit (B.finiteTest p):= B.unit_r_map _ _
lemma map_finiteTest (p:S.finite) {R:Type*} [Field R] [CharZero R] (f:K →+* R) :
    (B.finiteTest p).map f = (B.r (S.fin p)).map (algebraMap ℚ R):= by
  ext
  exact map_ratCast f _
lemma map_finiteTest_test (p:S.finite) :
    (B.finiteTest p).map (algebraMap K _) = B.test i (S.fin p) :=
  B.map_finiteTest p _
lemma map_test_inf (v:InfinitePlace K) :
    (B.test i (S.inf v)).map (i.equiv v) = B.chart v (S.inf v):= by
  ext
  exact RingEquiv.apply_symm_apply _ _
public def eval (u:S) (X:Matrix n n K):Matrix n n u.val.Completion :=
  B.test i u * X.map (algebraMap K _)
lemma unit_eval (u:S) {X:Matrix n n K} (h:IsUnit X):IsUnit (B.eval i u X) :=
  (B.unit_test i u).mul (h.map (algebraMap K _).mapMatrix)
lemma eval_inf (v:InfinitePlace K) (X:Matrix n n K) :
    (B.eval i (S.inf v) X).map (i.equiv v) =
      B.chart v (S.inf v) * X.map (i.embedding v):= by
  refine Eq.trans Matrix.map_mul ?_
  exact congrArg (· * X.map (i.embedding v)) (B.map_test_inf i v)
lemma eval_fin (p:S.finite) (X:Matrix n n K) :
    B.eval i (S.fin p) X = (B.finiteTest p * X).map (algebraMap K _):= by
  rw [eval,Matrix.map_mul,B.map_finiteTest_test i]
lemma norm_eval_inf (v:InfinitePlace K) (X:Matrix n n K) (j k:n) :
    ‖B.eval i (S.inf v) X j k‖ =
      ‖(B.chart v (S.inf v) * X.map (i.embedding v)) j k‖:= by
  rw [← eval_inf]
  exact (i.norm_equiv v _).symm
lemma norm_eval_fin (p:S.finite) (X:Matrix n n K) (j k:n) :
    ‖B.eval i (S.fin p) X j k‖ = p.val.abv ((B.finiteTest p * X) j k):= by
  rewrite [eval_fin,Matrix.map_apply,Place.norm_algebraMap]
  rfl
end Betti
public structure KeyData (_i:RootI K) (cmp:Comparison K n) (S:Marks K)
    extends Betti S cmp where
  κ:ℝ
  κ_pos:0 < κ
  mean (u):κ * Fintype.card n ≤ ∑ j,wt u j
  tilt:S
  star:InfinitePlace K
  tilt_case:tilt = S.inf star ∨ (cmp = 1 ∧ ∃ p,tilt = S.fin p)
  k:n
  y:n
  z:n
  yz:y ≠ z
  a:ℝ
  A:ℝ
  a_pos:0 < a
  A_pos:0 < A
namespace KeyData
variable {i:RootI K} (D:KeyData i cmp S)
public def High (H:ℕ):Matrix n n ℂ :=
  (H:ℂ) • D.chart D.star D.tilt
public def Low (L:ℕ) (t:InfinitePlace K × S):Matrix n n ℂ :=
  (L:ℂ)⁻¹ • D.chart t.1 t.2
lemma unit_High {H:ℕ} (hH:0 < H):IsUnit (D.High H):= by
  rw [High,Algebra.smul_def]
  have h:IsUnit (H:ℂ):= isUnit_iff_ne_zero.mpr (by exact_mod_cast hH.ne')
  exact (h.map _).mul (D.unit_chart _ _)
lemma unit_Low {L:ℕ} (hL:0 < L) (t:InfinitePlace K × S):IsUnit (D.Low L t):= by
  rw [Low,Algebra.smul_def]
  have h:IsUnit (L:ℂ):= isUnit_iff_ne_zero.mpr (by exact_mod_cast hL.ne')
  exact (h.inv.map _).mul (D.unit_chart _ _)
lemma Low_compat (L:ℕ) (v:InfinitePlace K) (p:S.finite) :
    RespectsWeight (D.wt (S.fin p))
      (D.Low L (v,S.fin p) * ((D.finiteTest p).map (i.embedding v))⁻¹):= by
  rw [Low,smul_mul_assoc,D.map_finiteTest]
  exact (D.compat p v).smul _
include D in
lemma card_pos:0 < Fintype.card n:= Fintype.card_pos_iff.mpr ⟨D.k⟩
public def tiltAbs (X:Matrix n n K) (j:n):ℝ :=
  ‖(D.eval i D.tilt X)⁻¹ D.k j‖
public structure Sample (w:ℕ) (X:Matrix n n K):Prop where
  pos:0 < w
  unit:IsUnit X
  integral {v:Place K}:v ∉ S→ ∀ j k,v.abv (X j k) ≤ 1
  small (u:S) (j k):k ≠ D.k→ ‖D.eval i u X j k‖ ≤ exp (-D.wt u j * w)
  eval_le (u:S) (j k):‖D.eval i u X j k‖ ≤ exp (D.A * w)
  bound (u:S) (j k):u.val.abv (X j k) ≤ exp (D.A * w)
  bound_inv (u:S) (j k):u.val.abv (X⁻¹ j k) ≤ exp (D.A * w)
  tilt_max (j):D.tiltAbs X j ≤ D.tiltAbs X D.z
  tilt_pos:0 < D.tiltAbs X D.z
  tilt_lo:exp (-D.A * w) ≤ D.tiltAbs X D.y / D.tiltAbs X D.z
  tilt_hi:D.tiltAbs X D.y / D.tiltAbs X D.z ≤ exp (-D.a * w)
public def Unbounded:Prop:= ∀ b:ℕ,∃ w ≥ b,∃ X,D.Sample w X
lemma Unbounded.spaced {D:KeyData i cmp S} (h:D.Unbounded) (m:ℕ) (B:ℝ) :
    ∃ (w:Fin m→ ℕ) (X:Fin m→ Matrix n n K),
      (∀ j,D.Sample (w j) (X j)) ∧ (∀ j,B ≤ w j) ∧
      ∀ j k,j < k→ B * w j ≤ (w k:ℝ):= by
  obtain ⟨b,hb⟩:= exists_nat_gt (max 1 B)
  obtain ⟨hb1,hbB⟩:= max_lt_iff.mp hb
  have hb1':1 ≤ b:= by exact_mod_cast hb1.le
  choose W hW hX using h
  let w:ℕ→ ℕ:= Nat.rec (W b) (fun _ k ↦ W (b*k))
  have nxt j:b * w j ≤ w (j+1):= hW _
  have mono:Monotone w :=
    monotone_nat_of_le_succ (fun j ↦ le_trans (Nat.le_mul_of_pos_left _ hb1') (nxt j))
  have H (j:Fin m):∃ X,D.Sample (w j) X:= by
    cases j.val with
    | zero => exact hX b
    | succ _ => exact hX _
  choose X hX using H
  refine ⟨fun j ↦ w j,X,hX,fun j ↦ hbB.le.trans ?_,?_⟩
  · exact_mod_cast le_trans (hW b) (mono (Nat.zero_le j.val))
  · intro j k hjk
    refine le_trans (mul_le_mul_of_nonneg_right hbB.le (Nat.cast_nonneg _)) ?_
    exact_mod_cast (nxt j.val).trans (mono (show j.val + 1 ≤ k.val from hjk))
public def HighX (H:ℕ) (X:Matrix n n K):Matrix n n ℂ :=
  D.High H * X.map (i.embedding D.star)
variable {D} {w:ℕ} {X:Matrix n n K}
lemma Sample.unit_HighX (h:D.Sample w X) {H:ℕ} (hH:0 < H) :
    IsUnit (D.HighX H X) :=
  (D.unit_High hH).mul (h.unit.map (i.embedding D.star).mapMatrix)
end KeyData
lemma map_matrix_inv {F L:Type*} [Field F] [Field L] (f:F →+* L) (A:Matrix n n F) :
    A⁻¹.map f = (A.map f)⁻¹:= by
  rw [Matrix.inv_def,Matrix.inv_def,Ring.inverse_eq_inv,Ring.inverse_eq_inv,
      ← RingHom.mapMatrix_apply f A,← f.map_det,← f.map_adjugate,← map_inv₀]
  ext
  exact map_mul f _ _
namespace KeyData
variable {i:RootI K} (D:KeyData i cmp S)
lemma high_bound (H:ℕ) :
    ∃ C:ℝ,0 < C ∧ ∀ {w X},D.Sample w X→ ∀ j k,
      ‖D.HighX H X j k‖ ≤ exp (C * w) ∧ ‖(D.HighX H X)⁻¹ j k‖ ≤ exp (C * w):= by
  obtain ⟨B,hB⟩:= Finite.exists_le fun j ↦
    max (∑ t,‖D.High H j t‖) (∑ t,‖(D.High H)⁻¹ t j‖)
  have hB0:0 ≤ B:= le_trans (by positivity) (hB D.k)
  refine ⟨B + D.A,add_pos_of_nonneg_of_pos hB0 D.A_pos,?_⟩
  intro w X hX j k
  have hBw:B ≤ exp (B * w):= by
    have hw:(1:ℝ) ≤ w:= by exact_mod_cast hX.pos
    exact le_trans (le_add_of_le_of_nonneg (le_mul_of_one_le_right hB0 hw) zero_le_one)
      (Real.add_one_le_exp _)
  rw [HighX,add_mul,Real.exp_add]
  constructor
  · rw [Matrix.mul_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_right ((max_le_iff.mp (hB j)).1.trans hBw)
      (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro t _
    rw [norm_mul,Matrix.map_apply,i.norm_embedding]
    exact mul_le_mul_of_nonneg_left (hX.bound (S.inf D.star) t k) (norm_nonneg _)
  · rw [Matrix.mul_inv_rev,← map_matrix_inv,Matrix.mul_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_right ((max_le_iff.mp (hB k)).2.trans hBw)
      (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro t _
    rw [norm_mul,Matrix.map_apply,i.norm_embedding,mul_comm]
    exact mul_le_mul_of_nonneg_left (hX.bound_inv (S.inf D.star) j t) (norm_nonneg _)
end KeyData
public def Key (i:RootI K) (cmp:Comparison K n):Prop :=
  ∀ (S:Marks K) (D:KeyData i cmp S),¬ D.Unbounded
public def BettiConverge (i:RootI K) (S:Marks K) (cmp:Comparison K n):Prop :=
  ∀ (B:Betti S cmp),(B.system i).toTest.Converges
public class Reduction:Prop where
  trivial {K:Type} [Field K] [NumberField K] (i:RootI K) (S:Marks K)
    (key:∀ (n:Type) [Fintype n] [DecidableEq n],Key i (1:Comparison K n))
    (n:Type) [Fintype n] [DecidableEq n]:BettiConverge i S (1:Comparison K n)
  general {K:Type} [Field K] [NumberField K] (i:RootI K) (S:Marks K) (A:CmpFamily K)
    (key:∀ (n:Type) [Fintype n] [DecidableEq n] (cmp:Comparison K n),
      A.mem cmp→ Key i cmp)
    (proxy:AllConverge (⊥:LocalCoeff S))
    (n:Type) [Fintype n] [DecidableEq n] (cmp:Comparison K n) :
      A.mem cmp→ BettiConverge i S cmp
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Frames.Spec
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith NumberField Matrix
open scoped Classical Kronecker
variable {K:Type} [Field K] [NumberField K]
  {n m:Type} [Fintype n] [Fintype m]
  (i:RootI K)
namespace Comparison
variable (c:Comparison K n)
public def here:(v:Place K)→ Matrix n n v.Completion
  | .inf w => (c.mat w).map (i.equiv w).symm
  | .fin _ => 1
lemma here_inf (w:InfinitePlace K) :
    c.here i (.inf w) = (c.mat w).map (i.equiv w).symm:= rfl
lemma here_fin [d:DecidableEq n] (w:FinPlace K) :
    c.here i (.fin w) = 1:= by
  rw [Subsingleton.elim d (Classical.typeDecidableEq n)]
  rfl
lemma unit_here [DecidableEq n] (v:Place K):IsUnit (c.here i v):= by
  cases v with
  | inf w => exact (c.unit w).map (i.equiv w).symm.toRingHom.mapMatrix
  | fin w => rw [here_fin]; exact isUnit_one
@[simp] lemma here_one [DecidableEq n] (v:Place K) :
    (1:Comparison K n).here i v = 1:= by
  cases v with
  | inf _ => rw [here_inf,mat_one,Matrix.map_one _ (map_zero _) (map_one _)]
  | fin _ => rw [here_fin]
@[simp] lemma here_sum (d:Comparison K m) (v:Place K) :
    (c.sum d).here i v = fromBlocks (c.here i v) 0 0 (d.here i v):= by
  cases v with
  | inf _ => simp only [here_inf,mat_sum,fromBlocks_map,Matrix.map_zero _ (map_zero _)]
  | fin _ => simp [here_fin]
@[simp] lemma here_prod (d:Comparison K m) (v:Place K) :
    (c.prod d).here i v = c.here i v ⊗ₖ d.here i v:= by
  cases v with
  | inf w =>
    rw [here_inf,mat_prod]
    ext
    exact map_mul (i.equiv w).symm _ _
  | fin _ => simp [here_fin]
end Comparison
lemma Betti.test_eq [DecidableEq n] {S:Marks K} {c:Comparison K n}
    (B:Betti S c) (v:S) :
    B.test i v = (B.r v).map (algebraMap ℚ _) * (c.here i v.val)ᵀ:= by
  induction v using S.elim with
  | arch w =>
    rw [B.test_inf]
    dsimp only [Marks.inf_val]
    rw [Comparison.here_inf,Betti.chart,Matrix.map_mul,
      Matrix.map_map]
    congr 2
    funext q
    rw [Function.comp_apply,eq_ratCast,eq_ratCast,map_ratCast]
  | nonarch _ =>
    rw [B.test_fin,Marks.fin_val,Comparison.here_fin,transpose_one,mul_one]
namespace CmpFamily
variable (A:CmpFamily K)
public def field (v:Place K):IntermediateField K v.Completion :=
  IntermediateField.adjoin K {x | ∃ (n:Type) (_:Fintype n) (c:Comparison K n),
    A.mem c ∧ ∃ j k,c.here i v j k = x}
public def coeff (S:Marks K):LocalCoeff S :=
  fun v => A.field i v.val
lemma entry_mem {c:Comparison K n} (h:A.mem c) (v:Place K) (j k:n) :
    c.here i v j k ∈ A.field i v :=
  IntermediateField.subset_adjoin _ _ ⟨n,_,c,h,j,k,rfl⟩
lemma field_fin (w:FinPlace K):A.field i (.fin w) = ⊥:= by
  refine bot_unique (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  rw [Comparison.here_fin,Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
public def Converges (S:Marks K):Prop :=
  ∀ (n:Type) [Fintype n] [DecidableEq n] (c:Comparison K n),
    A.mem c→ BettiConverge i S c
end CmpFamily
public def FrameTransfer:Prop :=
  ∀ {K:Type} [Field K] [NumberField K] (i:RootI K)
    (A:CmpFamily K) (S:Marks K),
    A.Converges i S→ JointSubspace S (A.coeff i S)
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Geometry.Results
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith Filter Module
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Marks K} {d:Type}
namespace TestSystem
public def Pulls {e:Type} (A:TestSystem S d) (B:TestSystem S e)
    (f:(d→ K) →ₗ[K] (e→ K)):Prop :=
  ∀ v,(A.test v).Pulls (B.test v) f
variable [Fintype d]
public def Minimizes (A:TestSystem S d) (t:ℝ) (e:d ≃ Fin (Fintype.card d))
    (b:Basis d K (d→ K)):Prop :=
  ∀ i,A.ht t (b i) = A.minimum t (e i).val
public structure Profile (A:TestSystem S d) (t:ℕ→ ℝ) (α:ℕ→ ℝ):Prop where
  times:Tendsto t atTop atTop
  tendsto (i:ℕ):i < Fintype.card d →
    Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))
  mono:MonotoneOn α (Set.Iio (Fintype.card d))
  sum:ordinate α (Fintype.card d) = A.cost ⊤
end TestSystem
section
variable {L:Type} [Field L]
public def basisMat (b:Basis d L (d→ L)):Matrix d d L :=
  Matrix.of (fun i j => b j i)
lemma basisMat_col (b:Basis d L (d→ L)):(basisMat b).col = b:= rfl
variable [Fintype d]
lemma basisMat_unit [DecidableEq d] (b:Basis d L (d→ L)):IsUnit (basisMat b) :=
  Matrix.linearIndependent_cols_iff_isUnit.mp b.linearIndependent
lemma compound_basisMat_li (k:ℕ) (b:Basis d L (d→ L)) :
    LinearIndependent L ((basisMat b).compound k).col:= by
  classical
  exact Matrix.linearIndependent_cols_iff_isUnit.mpr
    (Matrix.compound_isUnit k (basisMat_unit b))
public def compoundBasis (k:ℕ) (b:Basis d L (d→ L)) :
    Basis (Set.powersetCard d k) L (Set.powersetCard d k→ L) :=
  Basis.mk (compound_basisMat_li k b)
    ((compound_basisMat_li k b).span_eq_top_of_card_eq_finrank'
      (finrank_fintype_fun_eq_card L).symm).ge
lemma compoundBasis_apply (k:ℕ) (b:Basis d L (d→ L)) (I:Set.powersetCard d k) :
    compoundBasis k b I = ((basisMat b).compound k).col I:= by
  simp [compoundBasis]
lemma basisMat_compoundBasis (k:ℕ) (b:Basis d L (d→ L)) :
    basisMat (compoundBasis k b) = (basisMat b).compound k:= by
  ext i j
  exact congrFun (compoundBasis_apply k b j) i
end
namespace BasisSystem
variable [Fintype d]
lemma unit [DecidableEq d] (B:BasisSystem S d) (v):IsUnit (B.matrix v) :=
  Matrix.linearIndependent_rows_iff_isUnit.mp (B.li v)
public def compound (B:BasisSystem S d) (k:ℕ):BasisSystem S (Set.powersetCard d k) where
  matrix v:= (B.matrix v).compound k
  wt v I:= ∑ i ∈ I.val,B.wt v i
  li v:= by
    classical
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr
      (Matrix.compound_isUnit k (B.unit v))
lemma matrix_compound (B:BasisSystem S d) (k:ℕ) (v) :
    (B.compound k).matrix v = (B.matrix v).compound k:= rfl
lemma wt_compound (B:BasisSystem S d) (k:ℕ) (v) (I) :
    (B.compound k).wt v I = ∑ i ∈ I.val,B.wt v i:= rfl
public structure WedgeBounds (B:BasisSystem S d) (k:ℕ) (C:ℝ) (t:ℝ)
    (e:d ≃ Fin (Fintype.card d)) (b:Basis d K (d→ K)):Prop where
  upper (I:Set.powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b I) ≤
      (∑ i ∈ I.val,B.toTest.minimum t (e i).val) + C
  lower (I:Set.powersetCard d k) (x) (hx:(compoundBasis k b).repr x I ≠ 0) :
    (∑ i ∈ I.val,B.toTest.minimum t (e i).val) - C ≤
       (B.compound k).toTest.ht t x
end BasisSystem
public class GeometryResults:Prop where
  polygon:PolygonTheorem
  stableHull {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d)
      (h:A.Converges) (s:ℝ) :
    ∃ U,IsLargest A.cost s U ∧ A.StableHull s U
  retract {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] {e:Type} [Fintype e] {A:TestSystem S d} {B:TestSystem S e}
      (h:B.Converges)
      (f:(d→ K) →ₗ[K] (e→ K)) (g:(e→ K) →ₗ[K] (d→ K))
      (hr:g.comp f = LinearMap.id) (hf:A.Pulls B f) (hg:B.Pulls A g) :
    A.Converges
  semistable {K:Type} [Field K] [NumberField K] {S:Marks K} (E:LocalCoeff S) (h:¬ JointSubspace S E) :
    ∃ (d:Type) (_:Fintype d) (B:BasisSystem S d)
      (t:ℕ→ ℝ) (x:ℕ→ d→ K) (s₀ s:ℝ),
      B.toTest.DefinedOver E ∧ s₀ < s ∧
      (∀ U:Submodule K (d→ K),s * (finrank K U:ℝ) ≤ B.toTest.cost U) ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n,x n ≠ 0) ∧ (∀ n,B.toTest.ht (t n) (x n) ≤ s₀ * t n)
  minimum_mono {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d) (t:ℝ) :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d))
  shortest {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d)
      (t:ℝ) {x} (hx:x ≠ 0) :
    A.minimum t 0 ≤ A.ht t x
  minimizing {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d)
      (t:ℝ) (e:d ≃ Fin (Fintype.card d)) :
    ∃ b,A.Minimizes t e b
  minsum {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C
  representative {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d) :
    ∃ C:ℝ,∀ (t:ℝ) (x:d→ K),x ≠ 0 →
      ∃ c:K,c ≠ 0 ∧
        (∀ v:Place K,v.IsInf→ A.mag t v (c • x) ≤ Real.exp (A.ht t x + C)) ∧
        (∀ v:Place K,¬ v.IsInf→ A.mag t v (c • x) ≤ 1)
  profile {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d)
      {t:ℕ→ ℝ} (ht:Tendsto t atTop atTop) :
    ∃ φ:ℕ→ ℕ,StrictMono φ ∧ ∃ α,A.Profile (t ∘ φ) α
  divergence {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (A:TestSystem S d)
      (h:¬ A.Converges) :
    ∃ (t u:ℕ→ ℝ) (α β:ℕ→ ℝ) (k:ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k
  wedge {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (B:BasisSystem S d)
      (k:ℕ) :
    ∃ C,∀ t:ℝ,0 ≤ t→ ∀ e b,B.toTest.Minimizes t e b→ B.WedgeBounds k C t e b
  wedge_min {K:Type} [Field K] [NumberField K] {S:Marks K}
      {d:Type} [Fintype d] (B:BasisSystem S d)
      (k:ℕ) (hk:k ≤ Fintype.card d) :
    ∃ C:ℝ,∀ t:ℝ,0 ≤ t →
      |(B.compound k).toTest.minimum t 0 - ordinate (B.toTest.minimum t) k| ≤ C
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Projective.Defs
section
section
noncomputable section
namespace OAT.CurvePeriods
open Arith
variable {K:Type} [Field K] [NumberField K]
variable {d:Type} [Fintype d]
public def normalizedProduct {S:Marks K} (m:S→ (d→ K)→ d→ ℝ) (x:d→ K):ℝ :=
  ∏ v:S,∏ i,(m v x i / supNormAt v.val x) ^ v.val.weight
public def ProductConclusion (S:Marks K) (m:S→ (d→ K)→ d→ ℝ):Prop :=
  ∀ ε:ℝ,0 < ε →
  ∃ U:Finset (Submodule K (d→ K)),(∀ W ∈ U,W ≠ ⊤) ∧
    ∀ x:d→ K,x ≠ 0 →
      normalizedProduct m x < Real.exp (-(Fintype.card d + ε) * projHt x) →
      ∃ W ∈ U,x ∈ W
public def coeffFieldAt (E:IntermediateField ℚ ℂ) (b:Option Nat.Primes) :
    IntermediateField ℚ (closureAt b) :=
  Option.rec (motive:= fun b => IntermediateField ℚ (closureAt b))
    E (fun _ => algebraicClosure ℚ _) b
public def ProjectiveAt (S:Marks K) (E:IntermediateField ℚ ℂ):Prop :=
  ∀ (d:Type) [Fintype d],2 ≤ Fintype.card d →
  ∀ σ:∀ v:S,K →+* closureAt v.val.base,(∀ v x,‖σ v x‖ = v.val.abv x) →
  ∀ L:∀ v:S,Matrix d d (closureAt v.val.base),
    (∀ v:S,LinearIndependent (closureAt v.val.base) (L v).row) →
    (∀ v i j,L v i j ∈ coeffFieldAt E v.val.base) →
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun j => σ v (x j)) i‖)
public def GeneralProjective (E:IntermediateField ℚ ℂ):Prop :=
  ∀ (K:Type) [Field K] [NumberField K] (S:Marks K),ProjectiveAt S E
end OAT.CurvePeriods
end
end
end

-- CurvePeriods.Projective.Spec
section
section
noncomputable section
namespace OAT.CurvePeriods
public def PeriodComplex:IntermediateField ℚ ℂ :=
  Curves.periodField.restrictScalars ℚ
public def PeriodReal:IntermediateField ℚ ℝ :=
  PeriodComplex.comap (algebraMap ℝ ℂ).toRatAlgHom
theorem mem_periodComplex {x:ℂ}:x ∈ PeriodComplex ↔ x ∈ Curves.periodField:= Iff.rfl
theorem mem_periodReal {x:ℝ}:x ∈ PeriodReal ↔ (x:ℂ) ∈ Curves.periodField:= Iff.rfl
public def ProjectiveTheorem:Prop :=
  GeneralProjective PeriodComplex
local instance (p:Nat.Primes):Fact p.val.Prime:= ⟨p.2⟩
public def IntegerTheorem:Prop :=
  ∀ S:Finset Nat.Primes,IntegerProduct S PeriodComplex
    (P:= fun p => PadicAlgCl p.val.val) (fun _ => algebraicClosure ℚ _)
public def RPInteger:Prop :=
  ∀ S:Finset Nat.Primes,IntegerProduct S PeriodReal
    (P:= fun p => ℚ_[p.val.val]) (fun _ => algebraicClosure ℚ _)
public def IQReal:Prop :=
  IntegerProduct ∅ PeriodReal (P:= fun p => ℚ_[p.val.val]) (fun _ => ⊥)
public def IQComplex:Prop :=
  IntegerProduct ∅ PeriodComplex (P:= fun p => ℚ_[p.val.val]) (fun _ => ⊥)
end OAT.CurvePeriods
end
end
end

-- Curves.PeriodBasic
section
section
noncomputable section
open TensorProduct
namespace OAT.Curves
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
lemma wordIntegral_map {α β:Type*} {f:α→ β} {w:α→ ℝ→ ℂ} {w':β→ ℝ→ ℂ}
    (h:∀ a,w' (f a) = w a) (l:List α) :
    wordIntegral w' (l.map f) = wordIntegral w l:= by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext t
    simp only [List.map_cons,wordIntegral,h,ih]
section BaseChange
variable {K:Type} [Field K] [Algebra k K] {ι:K →+* ℂ}
lemma PiecewiseSmooth.extendTensor {c:ℝ→ Sol (ι.comp (algebraMap k K)) A}
    (h:PiecewiseSmooth c):PiecewiseSmooth (fun s => (c s).extendTensor):= by
  obtain ⟨hc,n,t,h₀,h₁,h⟩:= h
  refine ⟨Sol.tensorHomeomorph.symm.continuous.comp_continuousOn hc,n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1,fun x => ?_⟩⟩
  induction x with
  | zero => simp only [map_zero]; exact contDiffOn_const
  | tmul a b =>
    simp only [Sol.extendTensor_tmul]
    exact contDiffOn_const.mul ((h i hi).2 b)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
end BaseChange
lemma periods_subset:periods ⊆ periodField :=
  IntermediateField.subset_adjoin _ _
lemma wordIntegral_mem_periods [SmoothCurve k A] {ι:k →+* ℂ}
    {c:ℝ→ Sol ι A} (hc:PiecewiseSmooth c)
    (h₀:∀ f,c 0 f ∈ qbar) (h₁:∀ f,c 1 f ∈ qbar) (l:List (List (A × A))) :
    wordIntegral (pullCoeff c) l 1 ∈ periods:= by
  have hι (x:k):ι x ∈ qbar:= by
    rw [← (c 0).commutes]
    exact h₀ _
  let:= (ι.codRestrict qbar hι).toAlgebra
  change ℝ→ Sol ((algebraMap qbar ℂ).comp (algebraMap k qbar)) A at c
  let c' (s):Sol (algebraMap qbar ℂ) (qbar ⊗[k] A):= (c s).extendTensor
  have hmem (s) (hs:∀ f,c s f ∈ qbar) (x):c' s x ∈ qbar:= by
    induction x with
    | zero => simp
    | tmul a b =>
      dsimp [c']
      rw [Sol.extendTensor_tmul]
      exact mul_mem a.property (hs b)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  let f (a:A × A):= ((1:qbar) ⊗ₜ[k] a.1,(1:qbar) ⊗ₜ[k] a.2)
  refine ⟨_,inferInstance,inferInstance,inferInstance,c',?_,hmem 0 h₀,hmem 1 h₁,
    l.map (List.map f),?_⟩
  · exact PiecewiseSmooth.extendTensor (c:= c) hc
  · rw [wordIntegral_map (w:= pullCoeff c)]
    · rfl
    intro e
    funext s
    simp [pullCoeff,f,c',Function.comp_def]
lemma qbar_subset_periodField:↑qbar ⊆ (periodField:Set ℂ):= fun z hz =>
  periodField.algebraMap_mem ⟨z,hz⟩
open scoped ComplexConjugate
lemma PiecewiseSmooth.conjugate {ι:k →+* ℂ} {c:ℝ→ Sol ι A} (hc:PiecewiseSmooth c) :
    PiecewiseSmooth (fun s => (c s).map conj):= by
  obtain ⟨hc,n,t,h₀,h₁,h⟩:= hc
  refine ⟨?_,n,t,h₀,h₁,
    fun i hi => ⟨(h i hi).1,fun a => Complex.conjCLE.contDiff.comp_contDiffOn ((h i hi).2 a)⟩⟩
  exact Continuous.comp_continuousOn
    ((Sol.continuous_iff (fun p => p.map conj)).mpr fun a =>
      Complex.continuous_conj.comp (Sol.continuous_apply a)) hc
private lemma deriv_conj' (f:ℝ→ ℂ) (x:ℝ) :
    deriv (fun s => conj (f s)) x = conj (deriv f x) :=
  DFunLike.congr_fun (Complex.conjCLE.comp_fderiv (f:= f) (x:= x)) (1:ℝ)
lemma wordIntegral_conjugate {ι:k →+* ℂ} (c:ℝ→ Sol ι A) (l:List (List (A×A))) (s:ℝ) :
    wordIntegral (pullCoeff (fun t => (c t).map conj)) l s =
      conj (wordIntegral (pullCoeff c) l s):= by
  induction l generalizing s with
  | nil => simp [wordIntegral]
  | cons a l ih =>
    have hp (t):pullCoeff (fun u => (c u).map conj) a t = conj (pullCoeff c a t):= by
      simp [pullCoeff,deriv_conj',map_list_sum,Function.comp_def]
    simp only [wordIntegral,hp,ih,← map_mul,intervalIntegral,integral_conj,map_sub]
private lemma conj_mem {z:ℂ} (hz:z ∈ qbar):conj z ∈ qbar :=
  mem_algebraicClosure_iff.mpr <|
    IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
      (mem_algebraicClosure_iff.mp hz)
lemma conjugate_mem_periods {z:ℂ} (hz:z ∈ periods):conj z ∈ periods:= by
  obtain ⟨A,_,_,_,c,hc,h₀,h₁,l,rfl⟩:= hz
  rw [← wordIntegral_conjugate]
  exact wordIntegral_mem_periods hc.conjugate (fun a => conj_mem (h₀ a))
    (fun a => conj_mem (h₁ a)) l
lemma conj_mem_periodField {z:ℂ} (hz:z ∈ periodField):conj z ∈ periodField:= by
  induction hz using IntermediateField.adjoin_induction with
  | mem _ hz => exact periods_subset (conjugate_mem_periods hz)
  | algebraMap x => exact qbar_subset_periodField (conj_mem x.property)
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | inv _ _ ih => rw [map_inv₀]; exact inv_mem ih
  | mul _ _ _ _ ih jh => rw [map_mul]; exact mul_mem ih jh
lemma PiecewiseSmooth.of_contDiff {ι:k →+* ℂ} {c:ℝ→ Sol ι A}
    (hc:∀ f,ContDiff ℝ 1 (fun s => c s f)):PiecewiseSmooth c :=
  ⟨((Sol.continuous_iff c).mpr fun _ => (hc _).continuous).continuousOn,
   1,(fun n => n),Nat.cast_zero,Nat.cast_one,
   fun _ _ => ⟨Nat.cast_lt.mpr (Nat.lt_succ_self _),fun f => (hc f).contDiffOn⟩⟩
open Polynomial in
lemma log_mem_periods {z:ℂ} (hz:Complex.exp z ∈ qbar):z ∈ periods:= by
  let E (t:ℝ):= Complex.exp (↑t * z)
  let L:Line qbar:= ⟨X,X_ne_zero⟩
  let ι:= algebraMap qbar ℂ
  let c (t:ℝ):= L.eval ι (E t) (by
    change IsUnit (eval₂ ι (E t) X)
    rw [eval₂_X]; exact (Complex.exp_ne_zero _).isUnit)
  have ct (t):c t L.t = E t:= L.eval_t ..
  have hform (a:L.R):∃ (n:ℕ) (p:Polynomial qbar),
      ∀ t,c t a = p.eval₂ ι (E t) * ((E t)⁻¹) ^ n:= by
    have:IsLocalization.Away L.d L.R :=
      (show ∀ M:Line qbar,IsLocalization.Away M.d M.R from fun _ => inferInstance) L
    obtain ⟨n,p,h⟩:= IsLocalization.Away.surj L.d a
    change a * L.t ^ n = _ at h
    refine ⟨n,p,fun t => ?_⟩
    rw [← ct t,← L.sol_poly,← h,map_mul,map_pow,ct,
      inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)),mul_one]
  have hc:PiecewiseSmooth c:= by
    refine .of_contDiff fun a => ?_
    obtain ⟨n,p,h⟩:= hform a
    simp only [h]
    have hE:ContDiff ℝ 1 E :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    refine ContDiff.mul ?_ ?_
    · clear h
      induction p using Polynomial.induction_on' with
      | add _ _ ih jh => simp only [eval₂_add]; exact ih.add jh
      | monomial n _ => simp only [eval₂_monomial]; exact contDiff_const.mul (hE.pow n)
    · simp only [E,← Complex.exp_neg]
      exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp).pow n
  have he (t) (ht:E t ∈ qbar) (a):c t a ∈ qbar:= by
    obtain ⟨n,p,h⟩:= hform a
    rw [h]
    refine mul_mem ?_ (pow_mem (inv_mem ht) n)
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ ih jh => rw [eval₂_add]; exact add_mem ih jh
    | monomial n b => rw [eval₂_monomial]; exact mul_mem b.property (pow_mem ht n)
  have ht:IsUnit L.t:= L.d_unit
  let a:L.R:= ↑(ht.unit⁻¹)
  have a_mul:a * L.t = 1:= ht.unit.inv_mul
  have hp (s:ℝ):pullCoeff c [(a,L.t)] s = z:= by
    have hd:HasDerivAt E (E s * z) s:= by
      have h:HasDerivAt (fun u:ℝ => (u:ℂ)) 1 s:= by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x:= s))
      simpa using (h.mul_const z).cexp
    simp only [pullCoeff,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,ct]
    rw [hd.deriv,← mul_assoc,← ct,← map_mul,a_mul,map_one,one_mul]
  refine ⟨_,inferInstance,inferInstance,inferInstance,c,hc,
    he 0 (by simp [E]),he 1 (by simpa [E]),[[(a,L.t)]],?_⟩
  simp [wordIntegral,hp]
lemma log_mem_periodField {z:ℂ} (hz:Complex.exp z ∈ qbar):z ∈ periodField :=
  periods_subset (log_mem_periods hz)
end OAT.Curves
end
end
end

-- Arith.AlgHeight.Defs
section
section
noncomputable section
namespace OAT.Arith
variable {K ι:Type*} [Field K] [CharZero K]
public def jointDegree (x:ι→ K):ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
open Classical in
public def projectiveHeight (x:ι→ K):ℝ :=
  let F:= IntermediateField.adjoin ℚ (Set.range x)
  if h:(Set.range x).Finite ∧ NumberField F then
    letI:NumberField F:= h.2
    let y:ι→ F:= fun i ↦ ⟨x i,IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0
public def affineHeight (x:ι→ K):ℝ :=
  projectiveHeight (fun i ↦ Option.elim i 1 x)
public def height (x:K):ℝ:= affineHeight (fun _:Unit ↦ x)
end OAT.Arith
end
end
end

-- Drive.AGL
section
section
noncomputable section
open Matrix
namespace OAT
public structure AGL (ι R:Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin:GL ι R
  offset:ι→ R
theorem _root_.OAT.AGL.ext.{_su0,_su1} {ι:Type _su0} {R:Type _su1} [inst:DecidableEq.{_su0 + 1} ι] [inst_1:Fintype.{_su0} ι] [inst_2:CommRing.{_su1} R] {g h:OAT.AGL.{_su0,_su1} ι R}:Eq.{max (_su0 + 1) (_su1 + 1)} (OAT.AGL.lin.{_su0,_su1} g) (OAT.AGL.lin.{_su0,_su1} h)→ Eq.{max (_su0 + 1) (_su1 + 1)} (OAT.AGL.offset.{_su0,_su1} g) (OAT.AGL.offset.{_su0,_su1} h)→ Eq.{max (_su0 + 1) (_su1 + 1)} g h:= by cases g; cases h; intros; simp_all
namespace AGL
variable {ι R S T:Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]
public def act (g:AGL ι R) (x:ι→ R):ι→ R :=
  g.lin.val *ᵥ x + g.offset
public instance:Mul (AGL ι R):= ⟨fun g h => ⟨g.lin * h.lin,g.act h.offset⟩⟩
public instance:One (AGL ι R):= ⟨⟨1,0⟩⟩
public instance:Inv (AGL ι R):= ⟨fun g => ⟨g.lin⁻¹,-(g.lin⁻¹.val *ᵥ g.offset)⟩⟩
section
variable (g h:AGL ι R)
@[simp] lemma lin_mul:(g * h).lin = g.lin * h.lin:= rfl
@[simp] lemma lin_one:(1:AGL ι R).lin = 1:= rfl
@[simp] lemma lin_inv:g⁻¹.lin = g.lin⁻¹:= rfl
@[simp] lemma offset_mul:(g * h).offset = g.act h.offset:= rfl
@[simp] lemma offset_one:(1:AGL ι R).offset = 0:= rfl
lemma offset_inv:g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset):= rfl
@[simp] lemma act_zero:g.act 0 = g.offset:= by simp [act]
@[simp] lemma act_one (x:ι→ R):(1:AGL ι R).act x = x:= by simp [act]
lemma act_mul (x:ι→ R):(g * h).act x = g.act (h.act x):= by
  simp [act,mulVec_add,add_assoc]
end
public instance:Group (AGL ι R) where
  one_mul g:= AGL.ext (by simp) (by simp)
  mul_one g:= AGL.ext (by simp) (by simp)
  mul_assoc g h i:= AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g:= AGL.ext (by simp) (by simp [act,offset_inv])
lemma ext_act {g h:AGL ι R} (H:∀ x,g.act x = h.act x):g = h:= by
  have hb:g.offset = h.offset:= by simpa using H 0
  exact AGL.ext (Units.ext <| mulVec_injective <| funext fun x => by
    simpa [act,hb] using H x) hb
public def linear:GL ι R →* AGL ι R where
  toFun A:= ⟨A,0⟩
  map_one':= rfl
  map_mul' A B:= AGL.ext rfl (by simp)
@[simp] lemma lin_linear (A:GL ι R):(linear A).lin = A:= rfl
@[simp] lemma offset_linear (A:GL ι R):(linear A).offset = 0:= rfl
@[simp] lemma act_linear (A:GL ι R) (x):(linear A).act x = A.val *ᵥ x:= by simp [act]
public def shift (x:ι→ R):AGL ι R:= ⟨1,x⟩
section
variable (x y:ι→ R)
@[simp] lemma lin_shift:(shift x).lin = 1:= rfl
@[simp] lemma offset_shift:(shift x).offset = x:= rfl
@[simp] lemma act_shift:(shift x).act y = y + x:= by simp [act]
@[simp] lemma shift_zero:shift (0:ι→ R) = 1:= rfl
lemma shift_add:shift (x + y) = shift x * shift y :=
  AGL.ext (by simp) (by simp [add_comm])
lemma shift_neg:shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm
lemma conj_shift (g:AGL ι R) (x:ι→ R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x):= by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act,add_comm])
lemma decompose (g:AGL ι R) :
    shift g.offset * linear g.lin = g :=
  AGL.ext (by simp) (by simp)
end
public def map (f:R →+* S):AGL ι R →* AGL ι S where
  toFun g:= ⟨GeneralLinearGroup.map f g.lin,f ∘ g.offset⟩
  map_one':= AGL.ext (by simp) (by ext; simp)
  map_mul' g h:= AGL.ext (by simp) (by
    funext i
    simp [act,RingHom.map_mulVec])
section
variable (f:R →+* S) (g:AGL ι R)
@[simp] lemma lin_map:(map f g).lin = GeneralLinearGroup.map f g.lin:= rfl
@[simp] lemma offset_map:(map f g).offset = f ∘ g.offset:= rfl
@[simp] lemma map_linear (A:GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)
@[simp] lemma map_shift (x:ι→ R):map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl
lemma map_act (x:ι→ R):f ∘ g.act x = (map f g).act (f ∘ x):= by
  exact congrArg offset (_root_.map_mul (map f) g (shift x))
@[simp] lemma map_id:map (RingHom.id R) g = g:= rfl
lemma map_map (f:S →+* T) (h:R →+* S) (g:AGL ι R) :
    map f (map h g) = map (f.comp h) g:= rfl
end
public inductive Coord (ι:Type*)
  | lin (i j:ι)
  | linInv (i j:ι)
  | offset (i:ι)
  | offsetInv (i:ι)
  deriving DecidableEq,Fintype
@[simp]
public def coord (g:AGL ι R):Coord ι→ R
  | .lin i j => g.lin.val i j
  | .linInv i j => g.lin⁻¹.val i j
  | .offset i => g.offset i
  | .offsetInv i => g⁻¹.offset i
lemma coord_injective:Function.Injective (coord (ι:= ι) (R:= R)):= by
  intro g h e
  exact AGL.ext (Units.ext <| Matrix.ext fun i j => congrFun e (.lin i j))
    (funext fun i => congrFun e (.offset i))
lemma coord_map (f:R →+* S) (g:AGL ι R) :
    (map f g).coord = f ∘ g.coord:= by
  funext v
  cases v with
  | offsetInv => rw [coord,← map_inv]; rfl
  | _ => rfl
public instance [Finite R]:Finite (AGL ι R) :=
  .of_injective coord coord_injective
public instance [Finite R]:Fintype (AGL ι R):= Fintype.ofFinite _
lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι):= by
  simpa using Fintype.card_le_of_injective (coord (ι:= ι) (R:= R)) coord_injective
end AGL
end OAT
end
end
end

-- Groups.RSys.Matrix
section
section
noncomputable section
namespace OAT.Groups
open Matrix
open scoped Kronecker TensorProduct
public structure FI where
  α:Type
  [dec:DecidableEq α]
  [fin:Fintype α]
public noncomputable instance _inst_6123_dec_1:(self:OAT.Groups.FI)→ DecidableEq.{1} self.α:= @_root_.OAT.Groups.FI.dec
public noncomputable instance _inst_6123_fin_2:(self:OAT.Groups.FI)→ Fintype.{0} self.α:= @_root_.OAT.Groups.FI.fin
public instance:CoeSort FI Type:= ⟨FI.α⟩
public abbrev FI.of (n:Type) [DecidableEq n] [Fintype n]:FI:= ⟨n⟩
public inductive TensorExpr
  | x
  | one
  | plus (e f:TensorExpr)
  | tens (e f:TensorExpr)
  | dual (e:TensorExpr)
namespace TensorExpr
public abbrev idxFI (e:TensorExpr) (n:FI):FI :=
  TensorExpr.rec (motive:= fun _ => FI) n (.of Unit)
    (fun _ _ i j => .of (i ⊕ j)) (fun _ _ i j => .of (i × j)) (fun _ i => i) e
public abbrev idx (e:TensorExpr) (n:Type) [DecidableEq n] [Fintype n]:Type :=
  e.idxFI (.of n)
end TensorExpr
section linear
variable {m n R S:Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
public def glSum:GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun:= fun x ↦ fromBlocks x.1.val 0 0 x.2.val
      map_one':= fromBlocks_one
      map_mul':= fun x y ↦ by simp [fromBlocks_multiply] }
@[simp]
lemma glSum_val (x:GL m R × GL n R) :
    (glSum x).val = fromBlocks x.1.val 0 0 x.2.val:= rfl
@[simp]
lemma glSum_inv_val (x:GL m R × GL n R) :
    ((glSum x)⁻¹).val = fromBlocks (x.1⁻¹).val 0 0 (x.2⁻¹).val:= rfl
lemma glSum_injective:Function.Injective (glSum (m:= m) (n:= n) (R:= R)):= by
  intro x y h
  rw [Units.ext_iff,glSum_val,glSum_val,fromBlocks_inj] at h
  exact Prod.ext (Units.ext h.1) (Units.ext h.2.2.2)
public def glTens:GL m R × GL n R →* GL (m × n) R where
  toFun x:= x.1.kronecker x.2
  map_one':= Units.ext one_kronecker_one
  map_mul' x y:= Units.ext (mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val)
@[simp]
lemma glTens_val (x:GL m R × GL n R) :
    (glTens x).val = x.1.val ⊗ₖ x.2.val:= rfl
@[simp]
lemma glTens_inv_val (x:GL m R × GL n R) :
    ((glTens x)⁻¹).val = (x.1⁻¹).val ⊗ₖ (x.2⁻¹).val:= rfl
public def glDual:GL n R →* GL n R :=
  MonoidHom.toHomUnits
    { toFun:= fun x ↦ (x⁻¹).valᵀ
      map_one':= transpose_one
      map_mul':= fun x y ↦ (transpose_mul (y⁻¹).val (x⁻¹).val) }
@[simp]
lemma glDual_val (x:GL n R):(glDual x).val = (x⁻¹).valᵀ:= rfl
@[simp]
lemma glDual_inv_val (x:GL n R):((glDual x)⁻¹).val = x.valᵀ:= rfl
@[simp]
lemma glDual_glDual (x:GL n R):glDual (glDual x) = x:= rfl
public def glReindex (e:m ≃ n):GL m R ≃* GL n R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv
@[simp]
lemma glReindex_symm (e:m ≃ n):(glReindex (R:= R) e).symm = glReindex e.symm:= rfl
@[simp]
lemma glReindex_val (e:m ≃ n) (x:GL m R) :
    (glReindex e x).val = reindex e e x.val:= rfl
@[simp]
lemma glReindex_inv_val (e:m ≃ n) (x:GL m R) :
    ((glReindex e x)⁻¹).val = reindex e e (x⁻¹).val:= rfl
lemma map_glSum (σ:R →+* S) (x:GL m R) (y:GL n R) :
    GeneralLinearGroup.map σ (glSum (x,y)) =
      glSum (GeneralLinearGroup.map σ x,GeneralLinearGroup.map σ y):= by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ
lemma map_glTens (σ:R →+* S) (x:GL m R) (y:GL n R) :
    GeneralLinearGroup.map σ (glTens (x,y)) =
      glTens (GeneralLinearGroup.map σ x,GeneralLinearGroup.map σ y):= by
  ext i j
  exact map_mul σ _ _
lemma map_glDual (σ:R →+* S) (x:GL n R) :
    GeneralLinearGroup.map σ (glDual x) = glDual (GeneralLinearGroup.map σ x) :=
  rfl
lemma map_glReindex (σ:R →+* S) (e:m ≃ n) (x:GL m R) :
    GeneralLinearGroup.map σ (glReindex e x) = glReindex e (GeneralLinearGroup.map σ x) :=
  rfl
public def glLinear:GL n R ≃* ((n→ R) ≃ₗ[R] (n→ R)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)
lemma glLinear_apply (x:GL n R) (v:n→ R) :
    glLinear x v = x.val *ᵥ v:= rfl
lemma glLinear_eq_smul (x:GL n R) (v:n→ R) :
    glLinear x v = x • v:= rfl
lemma glLinear_toLinearMap (x:GL n R) :
    (glLinear x).toLinearMap = x.val.toLin':= rfl
lemma glLinear_symm_val (e:(n→ R) ≃ₗ[R] (n→ R)) :
    (glLinear.symm e).val = LinearMap.toMatrix' e.toLinearMap:= rfl
@[simp]
lemma glLinear_symm_mulVec (e:(n→ R) ≃ₗ[R] (n→ R)) (v:n→ R) :
    (glLinear.symm e).val *ᵥ v = e v :=
  congrArg (fun e => DFunLike.coe e v) (glLinear.apply_symm_apply e)
end linear
namespace TensorExpr
variable {n:Type} [DecidableEq n] [Fintype n] {R S:Type*} [CommRing R] [CommRing S]
public def eval (e:TensorExpr):GL n R →* GL (e.idx n) R :=
  TensorExpr.rec (motive:= fun e => GL n R →* GL (e.idx n) R)
    (.id _) 1 (fun _ _ g h => glSum.comp (g.prod h)) (fun _ _ g h => glTens.comp (g.prod h))
    (fun _ g => glDual.comp g) e
lemma eval_x (g:GL n R):x.eval g = g:= rfl
lemma eval_one (g:GL n R):one.eval g = 1:= rfl
lemma eval_plus (e f:TensorExpr) (g:GL n R) :
    (plus e f).eval g = glSum (e.eval g,f.eval g):= rfl
lemma eval_tens (e f:TensorExpr) (g:GL n R) :
    (tens e f).eval g = glTens (e.eval g,f.eval g):= rfl
lemma eval_dual (e:TensorExpr) (g:GL n R):e.dual.eval g = glDual (e.eval g):= rfl
lemma map_eval (σ:R →+* S) (e:TensorExpr) (g:GL n R) :
    GeneralLinearGroup.map σ (e.eval g) = e.eval (GeneralLinearGroup.map σ g):= by
  induction e with
  | x => rfl
  | one => exact map_one (GeneralLinearGroup.map σ)
  | plus _ _ ih jh => rw [eval_plus,eval_plus,map_glSum,ih,jh]
  | tens _ _ ih jh => rw [eval_tens,eval_tens,map_glTens,ih,jh]
  | dual _ ih => rw [eval_dual,eval_dual,map_glDual,ih]
end TensorExpr
variable {m n m' n' R:Type*} [CommRing R]
section sum
variable (m n R) in
public def vecSumEquiv:((m→ R) × (n→ R)) ≃ₗ[R] (m ⊕ n→ R) :=
  (LinearEquiv.sumArrowLequivProdArrow ..).symm
@[simp]
lemma vecSumEquiv_apply (p:(m→ R) × (n→ R)) :
    vecSumEquiv m n R p = Sum.elim p.1 p.2:= rfl
@[simp]
lemma vecSumEquiv_symm_apply (v:m ⊕ n→ R) :
    (vecSumEquiv m n R).symm v = (v ∘ Sum.inl,v ∘ Sum.inr):= rfl
variable [Fintype m] [Fintype n]
lemma fromBlocks_mulVec_sumElim
    (A:Matrix m' m R) (B:Matrix m' n R) (C:Matrix n' m R) (D:Matrix n' n R)
    (x:m→ R) (y:n→ R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) :=
  fromBlocks_mulVec ..
lemma fromBlocks_mulVec_sumElim_diag
    (A:Matrix m' m R) (D:Matrix n' n R) (x:m→ R) (y:n→ R) :
    fromBlocks A 0 0 D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (D *ᵥ y):= by
  rw [fromBlocks_mulVec_sumElim,zero_mulVec,zero_mulVec,add_zero,zero_add]
lemma fromBlocks_mulVec_vecSumEquiv
    (A:Matrix m' m R) (D:Matrix n' n R) (p:(m→ R) × (n→ R)) :
    fromBlocks A 0 0 D *ᵥ vecSumEquiv m n R p =
      vecSumEquiv m' n' R ((A.mulVecLin.prodMap D.mulVecLin) p) :=
  fromBlocks_mulVec_sumElim_diag ..
end sum
section tensor
public def vecTensor:(m→ R) →ₗ[R] (n→ R) →ₗ[R] (m × n→ R) :=
  LinearMap.mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..) (fun _ _ _ => funext fun _ => mul_left_comm ..)
@[simp]
lemma vecTensor_apply (x:m→ R) (y:n→ R) (i:m × n) :
    vecTensor x y i = x i.1 * y i.2:= rfl
lemma vecTensor_add_left (x x':m→ R) (y:n→ R) :
    vecTensor (x + x') y = vecTensor x y + vecTensor x' y:= by
  rw [map_add,LinearMap.add_apply]
lemma vecTensor_smul_left (r:R) (x:m→ R) (y:n→ R) :
    vecTensor (r • x) y = r • vecTensor x y:= by
  rw [map_smul,LinearMap.smul_apply]
lemma vecTensor_single_single [DecidableEq m] [DecidableEq n]
    (i:m) (j:n) (a b:R) :
    vecTensor (Pi.single i a) (Pi.single j b) = Pi.single (i,j) (a * b):= by
  funext ⟨k,l⟩
  by_cases h:l = j <;> simp [Pi.single_apply,h,ite_mul]
section equivalence
variable [Finite m] [Finite n]
variable (m n R) in
public def vecTensorEquiv:(m→ R) ⊗[R] (n→ R) ≃ₗ[R] (m × n→ R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun
@[simp]
lemma vecTensorEquiv_tmul (x:m→ R) (y:n→ R) :
    vecTensorEquiv m n R (x ⊗ₜ[R] y) = vecTensor x y:= by
  funext ⟨i,j⟩
  rw [vecTensorEquiv,Module.Basis.equivFun_apply,Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr,Pi.basisFun_repr]
  exact _root_.mul_comm ..
@[simp]
lemma vecTensorEquiv_symm_vecTensor (x:m→ R) (y:n→ R) :
    (vecTensorEquiv m n R).symm (vecTensor x y) = x ⊗ₜ[R] y:= by
  rw [← vecTensorEquiv_tmul,LinearEquiv.symm_apply_apply]
lemma vecTensor_induction {motive:(m × n→ R)→ Prop} (v:m × n→ R)
    (tmul:∀ x y,motive (vecTensor x y))
    (add:∀ u v,motive u→ motive v→ motive (u + v)):motive v:= by
  obtain ⟨t,rfl⟩:= (vecTensorEquiv m n R).surjective v
  induction t with
  | zero => simpa [vecTensor] using tmul 0 0
  | tmul x y => rw [vecTensorEquiv_tmul]; exact tmul ..
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh
end equivalence
variable [Fintype m] [Fintype n]
lemma dotProduct_vecTensor_vecTensor (x:m→ R) (y:n→ R) (x':m→ R) (y':n→ R) :
    vecTensor x y ⬝ᵥ vecTensor x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y'):= by
  unfold dotProduct
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma kronecker_mulVec_vecTensor
    (A:Matrix m' m R) (B:Matrix n' n R) (x:m→ R) (y:n→ R) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y):= by
  funext i
  exact dotProduct_vecTensor_vecTensor (A i.1) (B i.2) x y
lemma kronecker_mulVec_vecTensorEquiv [Finite m'] [Finite n']
    (A:Matrix m' m R) (B:Matrix n' n R) (t:(m→ R) ⊗[R] (n→ R)) :
    (A ⊗ₖ B) *ᵥ vecTensorEquiv m n R t =
      vecTensorEquiv m' n' R (TensorProduct.map A.mulVecLin B.mulVecLin t):= by
  induction t with
  | zero => simp
  | tmul x y =>
    rw [vecTensorEquiv_tmul,TensorProduct.map_tmul,vecTensorEquiv_tmul]
    exact kronecker_mulVec_vecTensor ..
  | add x y ih jh => rw [map_add,mulVec_add,map_add,map_add,ih,jh]
end tensor
section dual
variable [Fintype m] [Fintype n]
lemma transpose_mulVec_dotProduct (A:Matrix m n R) (x:m→ R) (y:n→ R) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y):= by
  rw [mulVec_transpose,dotProduct_mulVec]
variable [DecidableEq m] [DecidableEq n]
lemma dotProductEquiv_transpose_mulVec (A:Matrix m n R) (x:m→ R) :
    dotProductEquiv R n (Aᵀ *ᵥ x) =
      A.mulVecLin.dualMap (dotProductEquiv R m x) :=
  LinearMap.ext fun _ => transpose_mulVec_dotProduct ..
lemma dotProduct_glDual_mulVec (g:GL n R) (x y:n→ R) :
    ((glDual g).val *ᵥ x) ⬝ᵥ (g.val *ᵥ y) = x ⬝ᵥ y:= by
  rw [glDual_val,transpose_mulVec_dotProduct,mulVec_mulVec,Units.inv_mul,one_mulVec]
end dual
end OAT.Groups
end
end
end

-- MatrixApprox.Defs
section
section
noncomputable section
namespace OAT.MatrixApprox
variable {m n K:Type*}
public def MatSmall [Norm K] (h:ℝ) (A:Matrix m n K):Prop :=
  ∀ i j,‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r:ℝ) (A:Matrix m n K):Prop :=
  (A.rank:ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h:ℝ) (A B:Matrix m n K):Prop :=
  ∃ X,LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K:Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat:Matrix m n K
  inv:Matrix n m K
  mat_inv [DecidableEq m]:mat * inv = 1
  inv_mat [DecidableEq n]:inv * mat = 1
namespace Coord
variable {p q:Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem _simp_0273_mat_inv_1.{_su0,_su1,_su2}:∀ {m:Type _su0} {n:Type _su1} {K:Type _su2} [inst:Fintype.{_su0} m] [inst_1:Fintype.{_su1} n] [inst_2:Semiring.{_su2} K] (self:OAT.MatrixApprox.Coord.{_su0,_su1,_su2} m n K) [inst_3:DecidableEq.{_su0 + 1} m],Eq.{max (_su0 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2,max (max _su0 _su1) _su2,max _su0 _su2} (OAT.MatrixApprox.Coord.mat.{_su0,_su1,_su2} self) (OAT.MatrixApprox.Coord.inv.{_su0,_su1,_su2} self)) 1:= @_root_.OAT.MatrixApprox.Coord.mat_inv.{_su0,_su1,_su2}
@[simp] theorem _simp_0273_inv_mat_2.{_su0,_su1,_su2}:∀ {m:Type _su0} {n:Type _su1} {K:Type _su2} [inst:Fintype.{_su0} m] [inst_1:Fintype.{_su1} n] [inst_2:Semiring.{_su2} K] (self:OAT.MatrixApprox.Coord.{_su0,_su1,_su2} m n K) [inst_3:DecidableEq.{_su1 + 1} n],Eq.{max (_su1 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2,max (max _su0 _su1) _su2,max _su1 _su2} (OAT.MatrixApprox.Coord.inv.{_su0,_su1,_su2} self) (OAT.MatrixApprox.Coord.mat.{_su0,_su1,_su2} self)) 1:= @_root_.OAT.MatrixApprox.Coord.inv_mat.{_su0,_su1,_su2}
public def symm (G:Coord m n K):Coord n m K where
  mat:= G.inv
  inv:= G.mat
  mat_inv:= G.inv_mat
  inv_mat:= G.mat_inv
public def comp (G:Coord m n K) (H:Coord n p K):Coord m p K where
  mat:= G.mat * H.mat
  inv:= H.inv * G.inv
  mat_inv:= by
    intro
    classical
    rw [Matrix.mul_assoc,← Matrix.mul_assoc H.mat,mat_inv,Matrix.one_mul,mat_inv]
  inv_mat:= by
    intro
    classical
    rw [Matrix.mul_assoc,← Matrix.mul_assoc G.inv,inv_mat,Matrix.one_mul,inv_mat]
public def change (G:Coord m n K) (H:Coord p q K) (A:Matrix n q K):Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G:Coord m n K) (h:ℝ):Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι:Type*} [Fintype ι] {μ ν:ι→ Type*} [CommMonoid K]
public def piKronecker (A:∀ i,Matrix (μ i) (ν i) K):Matrix (∀ i,μ i) (∀ i,ν i) K :=
  Matrix.of fun x y => ∏ i,A i (x i) (y i)
theorem piKronecker_apply (A:∀ i,Matrix (μ i) (ν i) K)
    (x:∀ i,μ i) (y:∀ i,ν i) :
    piKronecker A x y = ∏ i,A i (x i) (y i):= rfl
end OAT.MatrixApprox
end
end
end

-- Shared.Rank
section
section
namespace Matrix
variable {K L:Type*} [Field K] [Field L]
variable {m n p q:Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M:Matrix m n K)
    (hq:M.rank = Fintype.card q) (rows:q→ m) (cols:q→ n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols):= by
  let restrict:= LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows,hcols⟩
    have hspan:Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row):= by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row,hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank:(M.submatrix rows cols).rank = (M.submatrix id cols).rank:= by
      rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
      have hs:= congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span,Submodule.map_span,← range_comp,← range_comp] at hs
      exact congrArg (fun S:Submodule K (q→ K) => Module.finrank K S) hs
    have hfull:(M.submatrix rows cols).rank = Fintype.card q:= by
      rw [hrank,Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h:LinearIndependent K (M.submatrix rows cols).row:= by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M:Matrix m n K) (h:Fintype.card q ≤ M.rank) :
    ∃ f:q ↪ m,LinearIndependent K (M.row ∘ f):= by
  classical
  obtain ⟨ι,s,hs,hs',hi⟩:= exists_linearIndependent' K M.row
  let:= Fintype.ofInjective s hs
  replace h:Fintype.card q ≤ Fintype.card ι:= by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank,hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩:= Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s,hs⟩,hi.comp _ e.injective⟩
lemma exists_independent_cols (M:Matrix m n K) (h:Fintype.card q ≤ M.rank) :
    ∃ f:q ↪ n,LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M:Matrix m n K)
    (h:Fintype.card q ≤ M.rank) :
    ∃ (f:q ↪ m) (g:q ↪ n),(M.submatrix f g).det ≠ 0:= by
  obtain ⟨f,hf⟩:= M.exists_independent_rows h
  let N:= M.submatrix f id
  have hN:N.rank = Fintype.card q:= N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g,hg⟩:= N.exists_independent_cols hN.ge
  exact ⟨f,g,(N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf,hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M:Matrix m n K}
    {f:q→ m} {g:q→ n} (h:(M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank:= by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M:Matrix m n K) (r:ℕ) :
    r ≤ M.rank ↔ ∃ (f:Fin r→ m) (g:Fin r→ n),(M.submatrix f g).det ≠ 0:= by
  constructor
  · intro h
    obtain ⟨f,g,h⟩:= M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_,_,h⟩
  · rintro ⟨f,g,h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M:Matrix m n K) (j:K →+* L) :
    (M.map j).rank = M.rank:= by
  have eqv (r:ℕ):r ≤ (M.map j).rank ↔ r ≤ M.rank:= by
    rw [le_rank_iff_minor,le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff,map_zero,j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R:Type*} [CommSemiring R] (M:Matrix m n R) (N:Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range:= by
  rw [range_mulVecLin,range_mulVecLin,range_mulVecLin,← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range,Sum.exists,Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M:Matrix m n K) (N:Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank:= by
  rw [rank,rank,range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M:Matrix m n K) (N:Matrix m p K) (j:K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range:= by
  rw [range_le_iff_rank,range_le_iff_rank,← fromCols_map,rank_map,rank_map]
lemma mem_range_map_iff (M:Matrix m n K) (j:K →+* L) (x:m→ K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range:= by
  have:= range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin,Submodule.span_le,Set.range_subset_iff,Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M:Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n:= by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero,rank]
  have h:= M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M:Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m:= by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top,rank,← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M:Matrix m n K) (j:K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec:= by
  rw [injective_mulVec_iff_rank,injective_mulVec_iff_rank,rank_map]
lemma surjective_mulVec_map_iff (M:Matrix m n K) (j:K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec:= by
  rw [surjective_mulVec_iff_rank,surjective_mulVec_iff_rank,rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L:Type*} [Field L] {V W:Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f:V →ₗ[L] W) (U:Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U:= by
  have hr:(f.domRestrict U).range = U.map f:= by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  have hk:((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker:= by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩
    · rintro ⟨hx,hf⟩; exact ⟨⟨x,hx⟩,hf,rfl⟩
  have hd:= (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr,← Submodule.finrank_map_subtype_eq U,hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K:Type*} [Field K] [Fintype n] [Fintype p]
    (M:Matrix m n K) (N:Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n:= by
  rw [rank,rank,rank,mulVecLin_mul,LinearMap.range_comp]
  have hp:= M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn:= M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk:= Submodule.finrank_mono (inf_le_right (a:= N.mulVecLin.range) (b:= M.mulVecLin.ker))
  omega
end Matrix
end
end

-- Arith.Adelic.Basic
section
section
noncomputable section
namespace OAT.Arith.Emb
variable {K L:Type*} [Field K] [Field L]
section
variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma base_surjective:Function.Surjective (base (K:= L)) :=
  fun p ↦ ⟨⟨p,Classical.ofNonempty⟩,rfl⟩
public instance:Nonempty (Emb L):= base_surjective.nonempty
lemma comap_surjective (i:K →+* L):Function.Surjective (comap i):= by
  rintro ⟨p,σ⟩
  obtain ⟨τ,ht⟩:= exists_comp_eq i σ
  exact ⟨⟨p,τ⟩,congrArg (mk p) ht⟩
end
section
variable {ι:Type*} {f g:Emb K→ ℝ}
lemma light.mono (hg:light g) (h:∀ v,|f v| ≤ |g v|):light f:= by
  obtain ⟨G,hG,hb⟩:= hg
  exact ⟨G,hG,fun v ↦ (h v).trans (hb v)⟩
lemma light.of_nonneg_of_le (hg:light g) (hf:∀ v,0 ≤ f v) (h:∀ v,f v ≤ g v) :
    light f :=
  hg.mono fun v ↦ ((abs_of_nonneg (hf v)).trans_le (h v)).trans (le_abs_self _)
lemma light.comp_base {g:Option Nat.Primes→ ℝ} (hg:Summable g) :
    light (fun v:Emb K ↦ g v.base) :=
  ⟨_,hg.abs,fun _ ↦ le_rfl⟩
lemma light_zero:light (fun _:Emb K ↦ (0:ℝ)):= light.comp_base summable_zero
lemma light.add (hf:light f) (hg:light g):light (fun v ↦ f v + g v):= by
  obtain ⟨F,hF,hF'⟩:= hf
  obtain ⟨G,hG,hG'⟩:= hg
  exact ⟨_,hF.add hG,fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩
lemma light.neg (hf:light f):light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le
lemma light.abs (hf:light f):light (fun v ↦ |f v|) :=
  hf.mono fun _ ↦ (abs_abs _).le
lemma light.sub (hf:light f) (hg:light g):light (fun v ↦ f v - g v):= by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light.const_mul (hf:light f) (a:ℝ):light (fun v ↦ a * f v):= by
  obtain ⟨F,hF,hb⟩:= hf
  refine ⟨_,hF.mul_left |a|,fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v
lemma light_sum {s:Finset ι} {f:ι→ Emb K→ ℝ} (h:∀ i ∈ s,light (f i)) :
    light (fun v ↦ ∑ i ∈ s,f i v):= by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))
lemma light_squeeze {h:Emb K→ ℝ} (hf:light f) (hg:light g)
    (hl:∀ v,f v ≤ h v) (hr:∀ v,h v ≤ g v):light h:= by
  apply (hf.abs.add hg.abs).mono
  intro v
  exact le_trans (abs_le'.mpr ⟨(hr v).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))),
    (neg_le_neg (hl v)).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩)
    (le_abs_self _)
lemma light.max (hf:light f) (hg:light g):light (fun v ↦ max (f v) (g v)) :=
  light_squeeze hf (hf.abs.add hg.abs) (fun _ ↦ le_max_left ..)
    (fun _ ↦ max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
lemma light.indicator (hf:light f) (s:Set (Emb K)):light (s.indicator f):= by
  exact hf.mono (fun v ↦ norm_indicator_le_norm_self (s:= s) f v)
lemma light.comap (hf:light f) (i:K →+* L):light (fun w ↦ f (w.comap i)):= by
  obtain ⟨F,hF,hb⟩:= hf
  exact ⟨F,hF,fun w ↦ hb (w.comap i)⟩
lemma light_of_supported (p:Option Nat.Primes) (c:ℝ) (hb:∀ v,|f v| ≤ c)
    (h:∀ v,v.base ≠ p→ f v = 0):light f:= by
  refine ⟨(fun q ↦ if q = p then c else 0),?_,?_⟩
  · exact (hasSum_single p (fun q hq ↦ if_neg hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv,abs_zero]
lemma light_arch (c:ℝ):light (fun v:Emb K ↦ v.arch c):= by
  refine light_of_supported none |c| ?_ (fun _ h ↦ if_neg h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp
lemma light.bounded (hf:light f):∃ C,∀ v,|f v| ≤ C:= by
  obtain ⟨F,hF,hb⟩:= hf
  exact ⟨_,fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p:Option Nat.Primes}
section
variable {f g:(K →+* closureAt p)→ ℝ}
lemma localMean_mono (hf:∃ a,∀ σ,a ≤ f σ) (hg:∃ b,∀ σ,g σ ≤ b)
    (h:∀ σ,f σ ≤ g σ) :
    localMean K p f ≤ localMean K p g:= by
  obtain ⟨a,ha⟩:= hf
  obtain ⟨b,hb⟩:= hg
  rw [← sub_nonneg,← map_sub]
  exact (localMean_mem_Icc (b:= b - a) (fun σ ↦
    ⟨sub_nonneg.mpr (h σ),sub_le_sub (hb σ) (ha σ)⟩)).1
lemma localMean_abs_le {b:ℝ} (h:∀ σ,|f σ| ≤ b):|localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))
@[simp] lemma localMean_const (a:ℝ):localMean K p (fun _ ↦ a) = a :=
  let h:= localMean_mem_Icc (p:= p) (K:= K) (f:= fun _ ↦ a) (fun _ ↦ ⟨le_rfl,le_rfl⟩)
  le_antisymm h.2 h.1
end
variable {f g:Emb K→ ℝ}
lemma light.hasSum (hf:light f):HasSum (fun p ↦ contribution p f) (mean K f):= by
  obtain ⟨F,hF,hb⟩:= hf
  have hs:Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p,σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum
lemma contribution_nonneg (hf:light f) (h:∀ v,0 ≤ f v):0 ≤ contribution p f:= by
  obtain ⟨c,hc⟩:= hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b:= c) (fun σ ↦
    ⟨h ⟨p,σ⟩,(le_abs_self _).trans (hc ⟨p,σ⟩)⟩)).1
lemma mean_nonneg (hf:light f) (h:∀ v,0 ≤ f v):0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)
lemma mean_mono (hf:light f) (hg:light g) (h:∀ v,f v ≤ g v) :
    mean K f ≤ mean K g:= by
  rw [← sub_nonneg,← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))
lemma contribution_le_mean (p:Option Nat.Primes) (hf:light f) (h:∀ v,0 ≤ f v) :
    contribution p f ≤ mean K f :=
  le_hasSum hf.hasSum _ (fun _ _ ↦ contribution_nonneg hf h)
lemma mean_eq_of_supported (p:Option Nat.Primes) (h:∀ v,v.base ≠ p→ f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p,σ⟩):= by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply,show (fun σ ↦ f ⟨q,σ⟩) = 0 from funext (fun _ ↦ h _ hq),map_zero]
@[simp] lemma mean_arch (c:ℝ):mean K (fun v ↦ v.arch c) = c:= by
  rw [mean_eq_of_supported (f:= fun v:Emb K ↦ v.arch c) none (fun _ h ↦ if_neg h)]
  exact localMean_const c
lemma mean_add (f g:Emb K→ ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g:= map_add _ f g
lemma mean_neg (f:Emb K→ ℝ):mean K (fun v ↦ -f v) = -mean K f:= map_neg _ f
lemma mean_sub (f g:Emb K→ ℝ) :
    mean K (fun v ↦ f v - g v) = mean K f - mean K g:= map_sub _ f g
lemma mean_const_mul (c:ℝ) (f:Emb K→ ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f:= map_smul (mean K) c f
lemma mean_sum {ι:Type*} (s:Finset ι) (f:ι→ Emb K→ ℝ) :
    mean K (fun v ↦ ∑ i ∈ s,f i v) = ∑ i ∈ s,mean K (f i):= by
  simp only [← map_sum,← Finset.sum_apply]
end
section
open scoped BigOperators
variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma localMean_eq_expect (p:Option Nat.Primes) (f:(K →+* closureAt p)→ ℝ) :
    localMean K p f = 𝔼 σ,f σ:= localMean_comp (RingHom.id K) f
lemma contribution_comap (i:K →+* L) (p:Option Nat.Primes) (f:Emb K→ ℝ) :
    contribution p (fun w ↦ f (w.comap i)) = contribution p f:= by
  rw [contribution_apply _ f,localMean_eq_expect]
  exact localMean_comp i (fun σ ↦ f ⟨p,σ⟩)
lemma mean_comap (i:K →+* L) {f:Emb K→ ℝ} (hf:light f) :
    mean L (fun w ↦ f (w.comap i)) = mean K f:= by
  apply mean_eq_of_hasSum
  simp only [contribution_comap]
  exact hf.hasSum
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p:Option Nat.Primes)
public def completedEquiv:(K →+* closureAt p) ≃ (K →+* completedAt p) :=
  (RingHom.equivRatAlgHom K (closureAt p)).trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ (fun _ ↦ IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom K (completedAt p)).symm)
public abbrev ofCompleted (κ:K →+* completedAt p):Emb K :=
  ⟨p,(completedEquiv p).symm κ⟩
lemma completedEquiv_eq (σ:K →+* closureAt p) :
    completedEquiv p σ = (mk p σ).cHom:= by
  ext x
  rfl
lemma cHom_ofCompleted (κ:K →+* completedAt p):(ofCompleted p κ).cHom = κ:= by
  unfold ofCompleted
  rw [← completedEquiv_eq,Equiv.apply_symm_apply]
lemma ofCompleted_cHom (v:Emb K):ofCompleted v.base v.cHom = v:= by
  obtain ⟨p,σ⟩:= v
  unfold ofCompleted
  rw [← completedEquiv_eq]
  change mk p ((completedEquiv p).symm _) = _
  rw [Equiv.symm_apply_apply]
end
end OAT.Arith.Emb
end
end
end

-- Arith.AlgHeight.Degree
section
section
noncomputable section
namespace OAT.Arith
variable {ι κ:Type*}
section
variable {α β γ:Type*} {x:ι→ α}
lemma finiteRange_map (hx:(Set.range x).Finite) (f:α→ β) :
    (Set.range (fun i ↦ f (x i))).Finite:= by
  rw [← Function.comp_def,Set.range_comp]
  exact hx.image _
lemma finiteRange_map_iff {f:α→ β} (hf:Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite:= by
  refine ⟨fun h ↦ ?_,fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def,Set.range_comp] at h
  exact h.of_finite_image hf.injOn
lemma finiteRange_comp (hx:(Set.range x).Finite) (f:κ→ ι) :
    (Set.range (fun i ↦ x (f i))).Finite :=
  hx.subset (Set.range_comp_subset_range _ _)
lemma finiteRange_option (hx:(Set.range x).Finite) (a:α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite:= by
  rw [Option.range_elim]
  exact hx.insert _
lemma finiteRange_sumElim {y:κ→ α} (hx:(Set.range x).Finite) (hy:(Set.range y).Finite) :
    (Set.range (Sum.elim x y)).Finite:= by
  rw [Set.Sum.elim_range]
  exact hx.union hy
lemma finiteRange_map₂ {y:ι→ β} (hx:(Set.range x).Finite) (hy:(Set.range y).Finite)
    (f:α→ β→ γ) :
    (Set.range (fun i ↦ f (x i) (y i))).Finite:= by
  refine (hx.image2 f hy).subset ?_
  rintro _ ⟨i,rfl⟩
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)
end
open IntermediateField
variable {K L:Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x:ι→ K} {y:κ→ K}
public def jointField (x:ι→ K):IntermediateField ℚ K:= adjoin ℚ (Set.range x)
lemma jointDegree_eq (x:ι→ K):jointDegree x = Module.finrank ℚ (jointField x):= rfl
lemma mem_jointField (x:ι→ K) (i:ι):x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i,rfl⟩
lemma jointField_le {F:IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i,x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff
lemma jointField_mono (h:Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h
public def jointRep (x:ι→ K) (i:ι):jointField x:= ⟨x i,mem_jointField x i⟩
@[simp] lemma coe_jointRep (x:ι→ K) (i:ι):(jointRep x i:K) = x i:= rfl
lemma finiteRange_jointRep (h:(Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h
lemma jointField_sumElim (x:ι→ K) (y:κ→ K) :
    jointField (Sum.elim x y) = jointField x ⊔ jointField y:= by
  rw [jointField,Set.Sum.elim_range,adjoin_union]
  rfl
lemma jointDegree_sumElim_le (x:ι→ K) (y:κ→ K) :
    jointDegree (Sum.elim x y) ≤ jointDegree x * jointDegree y:= by
  rw [jointDegree_eq,jointField_sumElim]
  exact finrank_sup_le _ _
lemma jointField_const [Nonempty ι] (x:K) :
    jointField (fun _:ι ↦ x) = ℚ⟮x⟯:= by
  rw [jointField,Set.range_const]
lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x:K} (hx:IsAlgebraic ℚ x) :
    jointDegree (fun _:ι ↦ x) = (minpoly ℚ x).natDegree:= by
  rw [jointDegree_eq,jointField_const,adjoin.finrank hx.isIntegral]
lemma jointField_map (f:K →ₐ[ℚ] L) (x:ι→ K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f:= by
  rw [jointField,← Function.comp_def,Set.range_comp]
  exact (adjoin_map ℚ _ _).symm
lemma jointDegree_map {F:Type*} [FunLike F K L] [RingHomClass F K L]
    (f:F) (x:ι→ K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x:= by
  let g:= (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq,jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm
lemma jointDegree_pos_iff:0 < jointDegree x ↔ NumberField (jointField x):= by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_,fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)
lemma jointDegree_one_iff:jointDegree x = 1 ↔ ∀ i,x i ∈ (⊥:IntermediateField ℚ K) :=
  finrank_adjoin_eq_one_iff.trans Set.range_subset_iff
@[simp] lemma jointDegree_rat (x:ι→ ℚ):jointDegree x = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥:IntermediateField ℚ ℚ).algebraMap_mem (x i)
@[simp] lemma jointDegree_ratCast (x:ι→ ℚ):jointDegree (fun i ↦ (x i:K)) = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥:IntermediateField ℚ K).algebraMap_mem (x i)
@[simp] lemma jointDegree_zero:jointDegree (0:ι→ K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ zero_mem _
@[simp] lemma jointDegree_one:jointDegree (1:ι→ K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ one_mem _
lemma jointDegree_pos_iff_of_finite (hx:(Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i,IsAlgebraic ℚ (x i):= by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_,fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have:= hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i,rfl⟩
      exact (h i).isIntegral
lemma jointDegree_le_of_mem (F:IntermediateField ℚ K) [NumberField F]
    (h:∀ i,x i ∈ F) :
    jointDegree x ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right (jointField_le.mpr h)
lemma jointDegree_le [NumberField K] (x:ι→ K) :
    jointDegree x ≤ Module.finrank ℚ K:= by
  rw [jointDegree_eq,← finrank_top' (E:= K)]
  exact finrank_le_of_le_right le_top
lemma jointDegree_mono_of_pos (hy:0 < jointDegree y) (h:∀ i,x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  have:= jointDegree_pos_iff.mp hy
  jointDegree_le_of_mem (jointField y) h
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_const [Nonempty ι] (x:K) :
    jointDegree (fun _:ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)
lemma jointDegree_pos (hx:(Set.range x).Finite):0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
lemma numberField_jointField (hx:(Set.range x).Finite):NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)
lemma jointDegree_mono (hy:(Set.range y).Finite) (h:∀ i,x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono_of_pos (jointDegree_pos hy) h
lemma jointDegree_le_of_subset (hy:(Set.range y).Finite) (h:Set.range x ⊆ Set.range y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono hy (jointField_le.mp (jointField_mono h))
lemma jointDegree_comp_le (hx:(Set.range x).Finite) (f:κ→ ι) :
    jointDegree (fun i ↦ x (f i)) ≤ jointDegree x :=
  jointDegree_mono hx fun i ↦ mem_jointField x (f i)
lemma minpoly_degree_le_jointDegree (hx:(Set.range x).Finite) (i:ι) :
    (minpoly ℚ (x i)).natDegree ≤ jointDegree x:= by
  rw [← jointDegree_const (ι:= Unit)]
  exact jointDegree_comp_le hx (fun _ ↦ i)
end OAT.Arith
end
end
end

-- Arith.Gauge.Basic
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
lemma arch_eq {v:P} (h:IsArch v) (c:ℝ):arch v c = c:= if_pos h
lemma arch_eq_zero {v:P} (h:¬IsArch v) (c:ℝ):arch v c = 0:= if_neg h
@[simp] lemma arch_zero (v:P):arch v 0 = 0:= by simp [arch]
lemma arch_add (v:P) (a b:ℝ):arch v (a + b) = arch v a + arch v b:= by
  by_cases h:IsArch v <;> simp [arch,h]
lemma arch_neg (v:P) (a:ℝ):arch v (-a) = - arch v a:= by
  by_cases h:IsArch v <;> simp [arch,h]
lemma arch_sub (v:P) (a b:ℝ):arch v (a - b) = arch v a - arch v b:= by
  rw [sub_eq_add_neg,arch_add,arch_neg,← sub_eq_add_neg]
lemma arch_const_mul (v:P) (a b:ℝ):arch v (a * b) = a * arch v b:= by
  by_cases h:IsArch v <;> simp [arch,h]
lemma arch_mono (v:P) {a b:ℝ} (h:a ≤ b):arch v a ≤ arch v b:= by
  unfold arch
  split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v:P) {a:ℝ} (h:0 ≤ a):0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)
export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)
section
variable [Laws P] {f g:P→ ℝ}
lemma light_zero:Light (fun _:P => 0):= by
  simpa using (light_arch (P:= P) 0)
lemma Light.mono (hg:Light g) (h:∀ v,|f v| ≤ |g v|):Light f :=
  Laws.light_of_le hg h
lemma Light.add (hf:Light f) (hg:Light g):Light fun v => f v + g v :=
  Laws.light_add hf hg
lemma Light.const_mul (c:ℝ) (hf:Light f):Light fun v => c * f v :=
  Laws.light_mul c hf
lemma Light.abs (hf:Light f):Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf:Light f):Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma Light.sub (hf:Light f) (hg:Light g):Light fun v => f v - g v:= by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light_squeeze {h:P→ ℝ} (hf:Light f) (hg:Light g)
    (hl:∀ v,f v ≤ h v) (hr:∀ v,h v ≤ g v):Light h:= by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity:0 ≤ |f v| + |g v|),abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩
lemma Light.max (hf:Light f) (hg:Light g):Light fun v => max (f v) (g v):= by
  refine light_squeeze hf (hf.abs.add hg.abs) (fun _ => le_max_left ..) fun v => ?_
  exact max_le
    ((le_abs_self _).trans <| le_add_of_nonneg_right (abs_nonneg _))
    ((le_abs_self _).trans <| le_add_of_nonneg_left (abs_nonneg _))
lemma mean_zero:mean (fun _:P => 0) = 0:= by simpa using (mean_arch (P:= P) 0)
lemma mean_nonneg (hf:Light f) (h:∀ v,0 ≤ f v):0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)
lemma mean_neg (hf:Light f):mean (fun v => -f v) = -mean f:= by
  simpa using mean_mul (-1) hf
lemma mean_sub (hf:Light f) (hg:Light g) :
    mean (fun v => f v - g v) = mean f - mean g:= by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg,mean_neg hg]
end
public structure HasMean (f:P→ ℝ) (m:ℝ):Prop where
  light:Light f
  eq:mean f = m
theorem Light.hasMean {f:P→ ℝ} (hf:Light f):HasMean f (mean f):= ⟨hf,rfl⟩
section
variable [Laws P] {f g:P→ ℝ} {a b:ℝ}
theorem HasMean.le (hf:HasMean f a) (hg:HasMean g b)
    (h:∀ v,f v ≤ g v):a ≤ b:= by
  rw [← hf.eq,← hg.eq]
  exact mean_mono hf.light hg.light h
theorem hasMean_arch (c:ℝ):HasMean (fun v:P => arch v c) c :=
  ⟨light_arch c,mean_arch c⟩
theorem hasMean_log (x:K):HasMean (fun v:P => log (abv v x)) 0 :=
  ⟨light_log _,product_formula _⟩
theorem hasMean_zero:HasMean (fun _:P => 0) 0:= ⟨light_zero,mean_zero⟩
theorem HasMean.neg (hf:HasMean f a):HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg,by rw [mean_neg hf.light,hf.eq]⟩
theorem HasMean.add (hf:HasMean f a) (hg:HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light,by rw [mean_add hf.light hg.light,hf.eq,hg.eq]⟩
theorem HasMean.sub (hf:HasMean f a) (hg:HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light,by rw [mean_sub hf.light hg.light,hf.eq,hg.eq]⟩
theorem HasMean.const_mul (c:ℝ) (hf:HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c,by rw [mean_mul c hf.light,hf.eq]⟩
theorem hasMean_sum {s:Finset ι} {f:ι→ P→ ℝ} {m:ι→ ℝ}
    (h:∀ i ∈ s,HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s,f i v) (∑ i ∈ s,m i):= by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P:= P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma light_sum {s:Finset ι} {f:ι→ P→ ℝ}
    (h:∀ i ∈ s,Light (f i)):Light (fun v => ∑ i ∈ s,f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light
lemma mean_sum {s:Finset ι} {f:ι→ P→ ℝ}
    (h:∀ i ∈ s,Light (f i)) :
    mean (fun v => ∑ i ∈ s,f i v) = ∑ i ∈ s,mean (f i) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).eq
lemma exists_light_bound [Finite ι] {f:ι→ P→ ℝ}
    (h:∀ i,Light (f i)) :
    ∃ g,Light g ∧ (∀ v,0 ≤ g v) ∧ ∀ v i,f i v ≤ g v:= by
  cases nonempty_fintype ι
  refine ⟨_,light_sum (s:= Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f:= fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
theorem isSeminorm_abv (v:P):IsSeminorm v (abv v) where
  nonneg:= (abv v).nonneg
  add_le:= (abv v).add_le
  smul:= map_mul (abv v)
  nonarch:= System.nonarch v
theorem isSeminorm_zero (v:P):IsSeminorm v (fun _:V => 0) where
  nonneg _:= le_rfl
  add_le:= by simp
  smul:= by simp
  nonarch _ _ _:= le_max_left ..
variable {v:P}
namespace IsSeminorm
variable {g:V→ ℝ} (hg:IsSeminorm v g)
include hg
theorem map_zero:g 0 = 0:= by simpa using hg.smul 0 0
theorem map_neg (x:V):g (-x) = g x:= by simpa using hg.smul (-1) x
theorem sub_le (x y:V):g (x - y) ≤ g x + g y:= by
  simpa only [sub_eq_add_neg,hg.map_neg] using hg.add_le x (-y)
theorem comp (f:W →ₗ[K] V):IsSeminorm v (fun x => g (f x)) where
  nonneg _:= hg.nonneg _
  add_le x y:= by rw [map_add]; exact hg.add_le ..
  smul a x:= by rw [map_smul,hg.smul]
  nonarch hv x y:= by simp only [map_add]; exact hg.nonarch hv _ _
theorem scale {c:ℝ} (hc:0 ≤ c):IsSeminorm v (fun x => c * g x) where
  nonneg x:= mul_nonneg hc (hg.nonneg x)
  add_le x y:= by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x:= by rw [hg.smul,mul_left_comm]
  nonarch hv x y:= by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc
theorem sum_le (s:Finset ι) (f:ι→ V) :
    g (∑ i ∈ s,f i) ≤ ∑ i ∈ s,g (f i):= by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)
theorem sum_bound_nonarch (hv:¬IsArch v) {s:Finset ι} {f:ι→ V}
    {C:ℝ} (hC:0 ≤ C) (h:∀ i ∈ s,g (f i) ≤ C):g (∑ i ∈ s,f i) ≤ C:= by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem sum_bound {s:Finset ι} {f:ι→ V}
    {C:ℝ} (hC:0 ≤ C) (h:∀ i ∈ s,g (f i) ≤ C) :
    g (∑ i ∈ s,f i) ≤ exp (arch v (log s.card)) * C:= by
  by_cases hv:IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv,exp_zero,one_mul] using hg.sum_bound_nonarch hv hC h
theorem sum_bound' [Fintype ι] {f:ι→ V} {C:ℝ} (hC:0 ≤ C)
    (h:∀ i,g (f i) ≤ C) :
    g (∑ i,f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)
end IsSeminorm
theorem isSeminorm_iSup {g:ι→ V→ ℝ} (hg:∀ i,IsSeminorm v (g i))
    (hb:∀ x,BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i,g i x):= by
  have h0 (x:V):0 ≤ ⨆ i,g i x:= iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0,fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_,fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace IsGauge
variable {g:V→ ℝ} (hg:IsGauge v g)
include hg
theorem zero_iff (x:V):g x = 0 ↔ x = 0:= by
  refine ⟨fun h => ?_,by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f,hf⟩:= Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C,hc⟩:= hg.bound f
  specialize hc x
  norm_num [h,hf] at hc
theorem pos {x:V} (hx:x ≠ 0):0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
theorem bound_exp (f:V →ₗ[K] K):∃ c:ℝ,∀ x,abv v (f x) ≤ exp c * g x:= by
  obtain ⟨C,h⟩:= hg.bound f
  exact ⟨log C,fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
theorem bound_finite [Finite ι] (f:ι→ V →ₗ[K] K) :
    ∃ c:ℝ,∀ x i,abv v (f i x) ≤ exp c * g x:= by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d,hd⟩:= (Set.finite_range c).bddAbove
  exact ⟨d,fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
theorem comp {f:W →ₗ[K] V} (hf:Function.Injective f) :
    IsGauge v (fun x => g (f x)):= by
  obtain ⟨r,hr⟩:= f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _,fun l => ?_⟩
  obtain ⟨C,h⟩:= hg.bound (l.comp r)
  refine ⟨C,fun x => ?_⟩
  have hr':r (f x) = x:= LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply,hr'] using h (f x)
theorem submodule (S:Submodule K V):IsGauge v (fun x:S => g x) :=
  hg.comp S.subtype_injective
theorem of_le {h:V→ ℝ} (hh:IsSeminorm v h) (C:ℝ)
    (hC:∀ x,g x ≤ C * h x):IsGauge v h:= by
  refine ⟨hh,fun f => ?_⟩
  obtain ⟨c,hc⟩:= hg.bound_exp f
  refine ⟨exp c * C,fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
theorem scale {c:ℝ} (hc:0 < c):IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)
end IsGauge
namespace Good
variable {g:P→ V→ ℝ} (hg:Good g)
include hg
theorem isGauge (v):IsGauge v (g v):= by
  refine ⟨hg.seminorm v,fun f => ?_⟩
  obtain ⟨E,-,h⟩:= hg.lower f
  exact ⟨_,h v⟩
theorem nonneg (v) (x):0 ≤ g v x:= (hg.seminorm v).nonneg x
theorem pos (v) {x} (hx:x ≠ 0):0 < g v x:= (hg.isGauge v).pos hx
theorem map_zero (v):g v 0 = 0:= (hg.seminorm v).map_zero
theorem smul (v) (a:K) (x):g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..
theorem comp {f:W →ₗ[K] V} (hf:Function.Injective f) :
    Good (fun v x => g v (f x)):= by
  obtain ⟨r,hr⟩:= f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _,fun _ => hg.upper _,fun l => ?_⟩
  obtain ⟨E,hE,h⟩:= hg.lower (l.comp r)
  refine ⟨E,hE,fun v x => ?_⟩
  have hr':r (f x) = x:= LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply,hr'] using h v (f x)
theorem submodule (S:Submodule K V):Good (fun v (x:S) => g v x) :=
  hg.comp S.subtype_injective
variable [Laws P]
theorem upper_finite [Finite ι] (x:ι→ V) :
    ∃ E,Light E ∧ ∀ v i,g v (x i) ≤ exp (E v):= by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F,hF,-,h'⟩:= exists_light_bound hE
  exact ⟨F,hF,fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
theorem lower_finite [Finite ι] (f:ι→ V →ₗ[K] K) :
    ∃ E,Light E ∧ ∀ v x i,abv v (f i x) ≤ exp (E v) * g v x:= by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F,hF,-,h'⟩:= exists_light_bound hE
  exact ⟨F,hF,fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
theorem of_compare {h:P→ V→ ℝ} (hs:∀ v,IsSeminorm v (h v))
    {E F:P→ ℝ} (hE:Light E) (hF:Light F)
    (he:∀ v x,g v x ≤ exp (E v) * h v x)
    (hf:∀ v x,h v x ≤ exp (F v) * g v x):Good h:= by
  refine ⟨hs,fun x => ?_,fun f => ?_⟩
  · obtain ⟨A,hA,ha⟩:= hg.upper x
    refine ⟨_,hF.add hA,fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A,hA,ha⟩:= hg.lower f
    refine ⟨_,hA.add hE,fun v x => (ha _ _).trans ?_⟩
    rw [exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
theorem scale {E:P→ ℝ} (hE:Light E) :
    Good (fun v x => exp (E v) * g v x):= by
  refine hg.of_compare (fun v => (hg.seminorm v).scale (exp_pos _).le) hE.neg hE
    (fun v x => ?_) (fun _ _ => le_rfl)
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
theorem light_log (x:V):Light fun v => log (g v x):= by
  by_cases hx:x = 0
  · simpa only [hx,hg.map_zero,log_zero] using (light_zero (P:= P))
  obtain ⟨A,hA,ha⟩:= hg.upper x
  obtain ⟨f,hf⟩:= Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B,hB,hb⟩:= hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp,exp_log (hg.pos v hx),exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _),mul_comm]
  simpa [hf] using hb v x
theorem hasMean_height (x:V):HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean
theorem height_zero:height g 0 = 0:= by simp [height,hg.map_zero,mean_zero]
theorem height_smul {a:K} (ha:a ≠ 0) (x:V) :
    height g (a • x) = height g x:= by
  by_cases hx:x = 0
  · rw [hx,smul_zero]
  have e v:log (g v (a • x)) = log (abv v a) + log (g v x):= by
    rw [hg.smul,log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)
theorem height_le {x:V} (hx:x ≠ 0)
    {E:P→ ℝ} (hE:Light E) (h:∀ v,g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))
theorem neg_le_height {x:V} {a:K} (ha:a ≠ 0)
    {E:P→ ℝ} (hE:Light E) (h:∀ v,abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x:= by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
theorem isGauge_abv (v:P):IsGauge v (abv v) where
  toIsSeminorm:= isSeminorm_abv v
  bound f:= by
    refine ⟨abv v (f 1),fun x => ?_⟩
    rw [mul_comm,← map_mul,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
theorem good_abv [Laws P]:Good (fun v:P => abv v) where
  seminorm:= isSeminorm_abv
  upper x:= ⟨_,light_log x,fun _ => le_exp_log _⟩
  lower f:= by
    refine ⟨_,light_log (f 1),fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm,← map_mul,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
omit [AddCommGroup V] [Module K V] in
theorem copies_le {g:V→ ℝ} {x:ι→ V} {c:ℝ} (hc:0 ≤ c)
    (h:∀ i,g (x i) ≤ c):copies g x ≤ c:= Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g:V→ ℝ) (x:ι→ V) (i:ι) :
    g (x i) ≤ copies g x:= le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
theorem IsSeminorm.copies [Finite ι] {g:V→ ℝ} (hg:IsSeminorm v g) :
    IsSeminorm v (copies (ι:= ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ:= fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)
theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g:V→ ℝ}
    (hg:IsSeminorm v g) (i:ι) (x:V):Gauge.copies g (Pi.single i x) = g x:= by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h:j = i
    · rw [h,Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h,hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i
theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g:V→ ℝ}
    (hg:IsSeminorm v g) {h:W→ ℝ} (hh:IsSeminorm v h)
    (f:(ι→ V) →ₗ[K] W) {c:ℝ}
    (hf:∀ y i,h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x:= by
  conv_lhs => rw [← Finset.univ_sum_single x,map_sum]
  rw [exp_add,mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)
theorem IsGauge.copies [Finite ι] {g:V→ ℝ} (hg:IsGauge v g) :
    IsGauge v (copies (ι:= ι) g):= by
  refine ⟨hg.toIsSeminorm.copies,fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c,hc⟩:= hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_,hg.bound_on_copies (isSeminorm_abv _) f (c:= c) hc⟩
theorem Good.copies [Laws P] [Finite ι] {g:P→ V→ ℝ} (hg:Good g) :
    Good (fun v => copies (ι:= ι) (g v)):= by
  refine ⟨fun v => (hg.seminorm v).copies,fun x => ?_,fun f => ?_⟩
  · obtain ⟨E,hE,h⟩:= hg.upper_finite x
    exact ⟨E,hE,fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E,hE,h⟩:= hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_,(light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c:= E v) (h v)⟩
theorem sup_nonneg (v:P) (x:ι→ K):0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)
theorem sup_le {x:ι→ K} {c:ℝ} (hc:0 ≤ c) (h:∀ i,abv v (x i) ≤ c) :
    sup v x ≤ c:= Real.iSup_le h hc
theorem le_sup [Finite ι] (v:P) (x:ι→ K) (i:ι) :
    abv v (x i) ≤ sup v x:= le_copies _ _ _
theorem isGauge_sup [Finite ι] (v:P):IsGauge v (sup (ι:= ι) v) :=
  (isGauge_abv v).copies
theorem good_sup [Laws P] [Finite ι]:Good (sup (P:= P) (ι:= ι)) :=
  good_abv.copies
@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v:P) (i:ι) (x:K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x
theorem le_test [Finite ι] (v:P) (f:V →ₗ[K] (ι→ K)) (x:V) (i:ι) :
    abv v (f x i) ≤ test v f x:= le_sup v (f x) i
theorem test_le {f:V →ₗ[K] (ι→ K)} {x:V} {c:ℝ}
    (hc:0 ≤ c) (h:∀ i,abv v (f x i) ≤ c):test v f x ≤ c :=
  sup_le hc h
theorem test_nonneg (v:P) (f:V →ₗ[K] (ι→ K)) (x:V):0 ≤ test v f x :=
  sup_nonneg v (f x)
theorem isSeminorm_test [Finite ι] (v:P) (f:V →ₗ[K] (ι→ K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f
theorem isGauge_test [Finite ι] (v:P) {f:V →ₗ[K] (ι→ K)}
    (hf:Function.Injective f):IsGauge v (test v f) :=
  (isGauge_sup v).comp hf
theorem good_test [Laws P] [Finite ι] {f:V →ₗ[K] (ι→ K)}
    (hf:Function.Injective f):Good (fun v:P => test v f) :=
  good_sup.comp hf
theorem height_sup_nonneg [Laws P] [Finite ι] (x:ι→ K) :
    0 ≤ height (sup (P:= P)) x:= by
  by_cases hx:x = 0
  · rw [hx,good_sup.height_zero]
  obtain ⟨i,hi⟩:∃ i,x i ≠ 0:= by simpa [funext_iff] using hx
  have:= (good_sup (P:= P)).neg_le_height (x:= x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this
theorem height_test_nonneg [Laws P] [Finite ι] (f:V →ₗ[K] (ι→ K)) (x:V) :
    0 ≤ height (fun v:P => test v f) x :=
  height_sup_nonneg (f x)
theorem isGauge_repr [Finite ι] (v:P) (b:Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)):= by
  simpa only [LinearEquiv.coe_coe,Basis.equivFun_apply] using
    (isGauge_sup v).comp (f:= b.equivFun.toLinearMap) b.equivFun.injective
theorem good_repr [Laws P] [Finite ι] (b:Basis ι K V) :
    Good (fun v:P => fun x => sup v (b.repr x)):= by
  simpa only [LinearEquiv.coe_coe,Basis.equivFun_apply] using
    (good_sup (P:= P)).comp (f:= b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
theorem sup_repr_self [Finite ι] (v:P) (b:Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1:= by simp [Finsupp.single_eq_pi_single]
theorem IsSeminorm.le_of_basis [Finite ι] {g:V→ ℝ} (hg:IsSeminorm v g)
    (b:Basis ι K V) {x:V} {C:ℝ} (hC:0 ≤ C)
    (h:∀ i,abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C:= by
  cases nonempty_fintype ι
  rw [← b.sum_repr x,Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)
theorem IsSeminorm.le_repr [Finite ι] {g:V→ ℝ} (hg:IsSeminorm v g)
    (b:Basis ι K V) {c:ℝ} (h:∀ i,g (b i) ≤ exp c) (x:V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x):= by
  rw [exp_add,mul_assoc,mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))
theorem isGauge_of_basis [Finite ι] {g:V→ ℝ} (hg:IsSeminorm v g)
    (b:Basis ι K V) (c:ℝ) (h:∀ x i,abv v (b.repr x i) ≤ exp c * g x):IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)
theorem good_of_basis [Laws P] [Finite ι] {g:P→ V→ ℝ}
    (hg:∀ v,IsSeminorm v (g v)) (b:Basis ι K V)
    {E F:P→ ℝ} (hE:Light E) (hF:Light F)
    (he:∀ v i,g v (b i) ≤ exp (E v))
    (hf:∀ v x i,abv v (b.repr x i) ≤ exp (F v) * g v x):Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)
theorem exists_exp_upper [Finite ι] (x:ι→ ℝ) :
    ∃ c:ℝ,∀ i,x i ≤ exp c:= by
  obtain ⟨C,hC⟩:= (Set.finite_range x).bddAbove
  exact ⟨_,fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩
theorem IsGauge.lower_basis [Finite ι] {g:V→ ℝ} (hg:IsGauge v g) (b:Basis ι K V) :
    ∃ c:ℝ,∀ x i,abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord
theorem Good.lower_basis [Laws P] [Finite ι] {g:P→ V→ ℝ} (hg:Good g) (b:Basis ι K V) :
    ∃ E,Light E ∧ ∀ v x i,abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord
theorem IsSeminorm.compare_basis [Finite ι]
    {g h:V→ ℝ} (hg:IsSeminorm v g) (hh:IsSeminorm v h)
    (b:Basis ι K V) {c d:ℝ} (hc:∀ i,g (b i) ≤ exp c)
    (hd:∀ x i,abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x:= by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le
theorem IsGauge.bound_map [FiniteDimensional K V]
    {g:V→ ℝ} {h:W→ ℝ} (hg:IsGauge v g) (hh:IsSeminorm v h) (f:V →ₗ[K] W) :
    ∃ c:ℝ,∀ x,h (f x) ≤ exp c * g x:= by
  let b:= Module.finBasis K V
  obtain ⟨c,hc⟩:= exists_exp_upper (fun i => h (f (b i)))
  obtain ⟨d,hd⟩:= hg.lower_basis b
  exact ⟨_,(hh.comp f).compare_basis hg.toIsSeminorm b hc hd⟩
theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g:P→ V→ ℝ} {h:P→ W→ ℝ} (hg:Good g) (hh:Good h) (f:V →ₗ[K] W) :
    ∃ E,Light E ∧ ∀ v x,h v (f x) ≤ exp (E v) * g v x:= by
  let b:= Module.finBasis K V
  obtain ⟨E,hE,he⟩:= hh.upper_finite (fun i => f (b i))
  obtain ⟨F,hF,hf⟩:= hg.lower_basis b
  exact ⟨_,((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩
end OAT.Arith.Gauge
end
end
end

-- Arith.Place.Value
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAT.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p:ℕ}
namespace FinPlace
variable (v:FinPlace K)
public def step:ℝ:= (v.resPrime.val:ℝ) ^ (v.e:ℝ)⁻¹
lemma one_lt_step:1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos:0 < v.step:= zero_lt_one.trans v.one_lt_step
lemma step_pow_e:v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg:v.step ^ v.deg = v.asIdeal.absNorm:= by
  rw [deg,pow_mul,step_pow_e,absNorm_eq,Nat.cast_pow]
lemma one_lt_step_nn:(1:ℝ≥0) < ⟨v.step,v.step_pos.le⟩:= v.one_lt_step
public def valToReal:ℤᵐ⁰→ ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z:ℝ≥0)
lemma valToReal_nonneg (z):0 ≤ v.valToReal z:= NNReal.coe_nonneg _
lemma valToReal_strictMono:StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b:ℝ≥0} (hb:b ≠ 0) (n:ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n):ℝ) = (b:ℝ) ^ n:= by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp),NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero:v.valToReal 0 = 0:= rfl
@[simp] lemma valToReal_one:v.valToReal 1 = 1:= by simp [valToReal]
@[simp] lemma valToReal_exp (n:ℤ):v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x:K):v.abv x = v.valToReal (v.valuation K x):= by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg,mathlib,FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz:z = 0
  · simp [hz,zero_pow v.deg_pos.ne']
  rw [← exp_log hz,toNNReal_exp,valToReal_exp,← zpow_natCast,← zpow_mul,mul_comm,
    zpow_mul,zpow_natCast,step_pow_deg,NNReal.coe_natCast]
lemma abv_eq_step {x:K} (hx:x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x):= by
  rw [abv_eq_val,← valToReal_exp,exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x:K) (n:ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n:= by
  rw [abv_eq_val,← valToReal_exp,v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x:K) (n:ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n:= by
  rw [abv_eq_val,← valToReal_exp,v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n:ℤ):∃ x,v.abv x = v.step ^ n:= by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y:K):v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y:= by
  rw [abv_eq_val,abv_eq_val,v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x:K):v.abv x ≤ 1 ↔ v.valuation K x ≤ 1:= by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x:𝓞 K):v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x:𝓞 K):v.abv (x:K) = 1 ↔ x ∉ v.asIdeal:= by
  rw [← abv_lt_one_iff,not_lt,(v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x:𝓞 K) (n:ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)):= by
  rw [abv_le_step_zpow_iff,RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x:K) :
    IsIntegral ℤ x ↔ ∀ v:FinPlace K,v.abv x ≤ 1:= by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩,?_⟩
  intro h
  have hval:∀ v:FinPlace K,v.valuation K x ≤ 1:= fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y,rfl⟩:= HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e:ℤ)):= by
  have hp:= v.resPrime.property.ne_zero
  have he:v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val:𝓞 K)}):= by
    rw [e,Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int,Ideal.map_span,Set.image_singleton,map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K),HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp),he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val:ℝ)⁻¹:= by
  rw [abv_eq_val,valuation_resPrime,valToReal_exp,zpow_neg,zpow_natCast,step_pow_e]
lemma abv_resPrime_lt_one:v.abv v.resPrime.val < 1:= by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial:v.abv.IsNontrivial :=
  ⟨_,by exact_mod_cast v.resPrime.property.ne_zero,v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R:Type*} [CommRing R] [Nontrivial R]
    {w:AbsoluteValue R ℝ} (hw:IsNonarchimedean w)
    {x:R} (hx:IsIntegral ℤ x):w x ≤ 1:= by
  let u:Valuation R ℝ≥0 :=
    { toFun:= fun x => ⟨w x,w.nonneg x⟩
      map_zero':= Subtype.ext (map_zero w)
      map_one':= Subtype.ext (map_one w)
      map_mul':= fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max':= fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v:FinPlace K)
lemma isEquiv_iff {w:AbsoluteValue K ℝ} (hw:IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x:𝓞 K,x ∈ v.asIdeal ↔ w x < 1:= by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff,?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a,b,e⟩:= v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb:b.val ∉ v.asIdeal:= b.property
  have ha:a ∈ v.asIdeal:= by
    rw [← abv_lt_one_iff,← e,map_mul,(v.abv_eq_one_iff _).mpr hb,mul_one]
    exact hx
  have bw:w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw:= (h _).mp ha
  rw [← e,map_mul,bw,mul_one] at aw
  exact aw
lemma eq_of_equiv {v v':FinPlace K} (h:v.abv.IsEquiv v'.abv):v = v':= by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective:Function.Injective (abv (K:= K)):= fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w:AbsoluteValue K ℝ} (hw:IsNonarchimedean w) (hn:w.IsNontrivial) :
    ∃ v:FinPlace K,v.abv.IsEquiv w:= by
  have hle (x:𝓞 K):= abv_le_one_of_isIntegral hw x.property
  let I:Ideal (𝓞 K) :=
    { carrier:= {x | w x < 1}
      zero_mem':= by simp
      add_mem':= by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem':= by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime:I.IsPrime:= by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K):K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot:I ≠ ⊥:= by
    intro he
    have aux (x:𝓞 K) (hx:x ≠ 0):w x = 1:= by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he,Ideal.mem_bot]
    obtain ⟨z,hz,wz⟩:= hn
    obtain ⟨x,y,hy,rfl⟩:= IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀,← RingOfIntegers.coe_eq_algebraMap,← RingOfIntegers.coe_eq_algebraMap,
      aux,aux,div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v:FinPlace K:= ⟨I,prime,bot⟩
  exact ⟨v,(v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w:AbsoluteValue K ℝ} (h:v.abv.IsEquiv w)
    (hp:w v.resPrime.val = (v.resPrime.val:ℝ)⁻¹):v.abv = w:= by
  obtain ⟨r,_,e⟩:= AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr:r = 1:= by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f:K →+* L) (w:FinPlace L) (x:K) :
    (w.comap f).abv x = w.abv (f x):= by
  let u:= w.abv.comp f.injective
  have hu:IsNonarchimedean u:= by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e:(w.comap f).abv = u:= by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal,← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast,abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v:PPlace K p):v.val.abv p = (p:ℝ)⁻¹:= by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f:K →+* L) (w:PPlace L p) (x:K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w:AbsoluteValue K ℝ} (hw:IsNonarchimedean w)
    (h:p.Prime) (hp:w p = (p:ℝ)⁻¹) :
    ∃ v:PPlace K p,v.val.abv = w:= by
  have hl:w p < 1:= by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v,hv⟩:= FinPlace.exists_equiv hw ⟨p,by exact_mod_cast h.ne_zero,hl.ne⟩
  have e:v.resPrime.val = p:= by
    rw [← v.prime_mem_iff p h,← FinPlace.abv_lt_one_iff,hv.lt_one_iff]
    simpa
  exact ⟨⟨v,e⟩,v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v:PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective:Function.Injective (resPrime (K:= ℚ)):= by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n:= Rat.ringOfIntegersEquiv x
  have e:x = (n:𝓞 ℚ):= Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e,intCast_mem,intCast_mem,h]
public instance:Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v:Place K)
@[simp] lemma abv_comap (f:K →+* L) (w:Place L) (x:K) :
    (w.comap f).abv x = w.abv (f x):= by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial:v.abv.IsNontrivial:= by
  obtain ⟨x,hx⟩:= v.exists_one_lt_abv
  exact ⟨x,v.abv.pos_iff.mp (zero_lt_one.trans hx),hx.ne'⟩
lemma not_isEquiv_fin_inf (w:FinPlace K) (z:InfinitePlace K) :
    ¬w.abv.IsEquiv z.val:= by
  intro h
  have hp:z w.resPrime.val < 1:= h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w:Place K):v.abv.IsEquiv w.abv ↔ v = w:= by
  refine ⟨fun h => ?_,by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective:Function.Injective (abv (K:= K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w:Place K} (h:∀ x,v.abv x = w.abv x):v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id:v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M:Type*} [Field M] [NumberField M]
    (f:L →+* K) (g:M →+* L):v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma rat_base_injective:Function.Injective (base (K:= ℚ)):= by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
lemma finite_isInf:{v:Place K | v.IsInf}.Finite:= by
  apply (Set.finite_range (inf (K:= K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf:∀ᶠ v:Place K in cofinite,¬v.IsInf:= by
  simpa [eventually_cofinite] using finite_isInf (K:= K)
lemma eventually_iff_fin {P:Place K→ Prop} :
    (∀ᶠ v in cofinite,P v) ↔ ∀ᶠ w in cofinite,P (fin w):= by
  rw [eventually_cofinite,eventually_cofinite]
  refine ⟨fun h => h.preimage (f:= fin) (fun _ _ _ _ => fin.inj),fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_,hv,rfl⟩
lemma eventually_one {x:K} (hx:x ≠ 0) :
    ∀ᶠ v:Place K in cofinite,v.abv x = 1:= by
  rw [eventually_iff_fin]
  have h:∀ᶠ w:FinPlace K in cofinite,w.mathlib x = 1:= by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx:{w:FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin,w.abv_pow_deg,one_pow]
lemma hasFiniteMulSupport {x:K} (hx:x ≠ 0) :
    Function.HasFiniteMulSupport (fun v:Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x:K) :
    ∀ᶠ v:Place K in cofinite,v.abv x ≤ 1:= by
  by_cases hx:x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x:K) :
    ∀ᶠ v:Place K in cofinite,Real.log (v.abv x) = 0:= by
  by_cases hx:x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv,Real.log_one]
lemma hasFiniteSupport_log (x:K) :
    Function.HasFiniteSupport (fun v:Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.abv_lt_step_iff (v:FinPlace K) (x:K) :
    v.abv x < v.step ↔ v.abv x ≤ 1:= by
  refine ⟨?_,fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx:x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step,zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
lemma FinPlace.finite_resPrime (K:Type*) [Field K] [NumberField K] (p:ℕ) :
    {v:FinPlace K | v.resPrime.val = p}.Finite:= by
  by_cases h:p.Prime
  · have hf:= Place.eventually_iff_fin.mp
      (Place.eventually_one (x:= (p:K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
public instance:Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K:Type*) [Field K] [NumberField K] (b:Option Nat.Primes) :
    {v:Place K | v.base = b}.Finite:= by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w,congrArg Subtype.val (Option.some.inj h),rfl⟩
public instance (b:Option Nat.Primes):Finite {v:Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f:K →+* L) (v:Place K) :
    {w:Place L | w.comap f = v}.Finite:= by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance:Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAT.Arith
end
end
end

-- Arith.Galois
section
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace OAT
section Krull
variable {F E:Type*} [Field F] [Field E] [Algebra F E]
theorem eventually_krull_apply_eq {x:E} (hx:IsAlgebraic F x)
    (g:Gal(E/F)):∀ᶠ h:Gal(E/F) in 𝓝 g,h x = g x:= by
  let L:= adjoin F {x}
  have:FiniteDimensional F L:= adjoin.finiteDimensional hx.isIntegral
  have ht:Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1):= by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix:g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix,g.symm_apply_apply])
theorem tendsto_krull_iff {X:Type*} {l:Filter X}
    {f:X→ Gal(E/F)} {g:Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x:E,IsAlgebraic F x→ ∀ᶠ i in l,f i x = g x:= by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g),fun h => ?_⟩
  suffices ht:Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L,hL,hs⟩:= (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b:= Module.finBasis F L
  have hb:∀ᶠ i in l,∀ j,f i (b j) = g (b j):= by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l,g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg:((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx':f i x = g x:= DFunLike.congr_fun hfg ⟨x,hx⟩
  change g.symm (f i x) = x
  rw [hx',g.symm_apply_apply]
theorem continuous_krull_iff {X:Type*} [TopologicalSpace X]
    {f:X→ Gal(E/F)} :
    Continuous f ↔
    ∀ x:E,IsAlgebraic F x→ ∀ i,∀ᶠ j in 𝓝 i,f j x = f i x:= by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt,tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx,fun h i x hx => h x hx i⟩
end Krull
public abbrev GQ:= Gal(qbar/ℚ)
public def galRes:Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g:Gal(ℂ/ℚ)) (x:qbar):(galRes g x:ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
theorem continuous_galRes:Continuous galRes:= by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x:ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes,coe_galRes]
variable (K:IntermediateField ℚ ℂ)
public def qPart:IntermediateField ℚ qbar:= K.comap qbar.val
@[simp]
theorem mem_qPart {x:qbar}:x ∈ qPart K ↔ (x:ℂ) ∈ K:= Iff.rfl
public def GK:Subgroup GQ:= (qPart K).fixingSubgroup
theorem mem_GK {g:GQ}:g ∈ GK K ↔ ∀ x:qbar,(x:ℂ) ∈ K→ g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone:Antitone GK:= by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK:IsClosed (GK K:Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
public instance compactSpace_GK:CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK:fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
theorem forall_GK_apply_eq_iff {x:qbar} :
    (∀ g ∈ GK K,g x = x) ↔ (x:ℂ) ∈ K:= by
  rw [← mem_qPart,← fixedField_GK]
  exact (mem_fixedField_iff ..).symm
@[simp]
theorem qPart_map (L:IntermediateField ℚ qbar):qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L:IntermediateField ℚ qbar):GK (L.map qbar.val) = L.fixingSubgroup:= by
  rw [GK,qPart_map]
@[simp]
theorem qPart_bot:qPart ⊥ = ⊥:= by
  ext x
  simp only [mem_qPart,IntermediateField.mem_bot]
  exact ⟨fun ⟨q,hq⟩ => ⟨q,Subtype.ext hq⟩,fun ⟨q,hq⟩ => ⟨q,congrArg Subtype.val hq⟩⟩
@[simp]
theorem GK_bot:GK ⊥ = ⊤:= by simp [GK]
@[simp]
theorem qPart_qbar:qPart qbar = ⊤:= by
  exact top_unique (fun x _ => x.prop)
@[simp]
theorem GK_qbar:GK qbar = ⊥:= by simp [GK]
section Instances
variable {L M:Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T:IntermediateField ℚ L) [NumberField S] [NumberField T]
public instance numberField_bot:NumberField (⊥:IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
public instance numberField_sup:NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
public instance numberField_map (i:L →ₐ[ℚ] M):NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar:K ≤ qbar:= le_algebraicClosure ℚ ℂ K
public def inclQbar:K →ₐ[ℚ] qbar:= inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x:K):(inclQbar K x:ℂ) = x:= rfl
theorem inclQbar_injective:Function.Injective (inclQbar K):= (inclQbar K).injective
public def equivQPart:K ≃ₐ[ℚ] qPart K where
  __:= (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x:= ⟨x.1.1,x.prop⟩
  left_inv _:= rfl
  right_inv _:= rfl
@[simp]
theorem coe_equivQPart (x:K):(equivQPart K x:qbar) = inclQbar K x:= rfl
public instance numberField_qPart:NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK:IsOpen (GK K:Set GQ):= fixingSubgroup_isOpen _
theorem index_GK:(GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
public instance finiteIndex_GK:(GK K).FiniteIndex where
  index_ne_zero:= by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff:(GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
public instance normal_GK [IsGalois ℚ K]:(GK K).Normal:= (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g:GQ} :
    g ∈ GK K ↔ ∀ x,g (inclQbar K x) = inclQbar K x:= by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop,fun h x hx => h ⟨x,hx⟩⟩
@[simp]
theorem apply_inclQbar (g:GK K) (x:K):(g:GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
theorem galRes_mem_GK {g:Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K,g x = x:= by
  simp_rw [mem_GK_iff_incl,Subtype.ext_iff,coe_galRes,coe_inclQbar]
  exact Subtype.forall
theorem comap_galRes_GK:(GK K).comap galRes = K.fixingSubgroup:= by
  ext g
  rw [Subgroup.mem_comap,galRes_mem_GK,K.mem_fixingSubgroup_iff]
variable (L:IntermediateField ℚ ℂ) [NumberField L]
omit [NumberField K] in
theorem GK_le_iff:GK K ≤ GK L ↔ L ≤ K:= by
  refine ⟨fun h x hx => ?_,fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x:= inclQbar L ⟨x,hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _
@[simp]
theorem map_qPart:(qPart K).map qbar.val = K:= by
  ext x
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x,hx⟩,hx,rfl⟩⟩
theorem qPart_sup:qPart (K ⊔ L) = qPart K ⊔ qPart L:= by
  have h:(qPart K ⊔ qPart L).map qbar.val = K ⊔ L :=
    (IntermediateField.map_sup (qPart K) (qPart L) qbar.val).trans
      (congrArg₂ (· ⊔ ·) (map_qPart K) (map_qPart L))
  exact (congrArg qPart h).symm.trans (qPart_map (qPart K ⊔ qPart L))
theorem GK_sup:GK (K ⊔ L) = GK K ⊓ GK L:= by
  unfold GK
  rw [qPart_sup,IntermediateField.fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s:Set GQ} (hs:s ∈ 𝓝 (1:GQ)) :
    ∃ L:IntermediateField ℚ ℂ,NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L:Set GQ) ⊆ s:= by
  obtain ⟨L,hL,hLn,hLs⟩:= (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI:FiniteDimensional ℚ L:= hL
  haveI:Normal ℚ L:= hLn
  haveI hnf:NumberField L:= NumberField.of_module_finite ℚ _
  have hnf_map:NumberField (L.map qbar.val) :=
    NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv
  have hgal_map:IsGalois ℚ (L.map qbar.val):= by
    have:IsGalois ℚ L:= { to_isSeparable:= inferInstance,to_normal:= hLn }
    exact @IsGalois.of_algEquiv ℚ _ _ _ _ _ _ _ this (L.equivMap qbar.val)
  have hex:(GK (L.map qbar.val):Set GQ) ⊆ s ∩ (GK K:Set GQ):= by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val,hnf_map,hgal_map,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right),hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U:Subgroup GQ) (h:IsOpen (U:Set GQ)) :
    ∃ L:IntermediateField ℚ ℂ,NumberField L ∧ GK L = U:= by
  let L:= fixedField U
  have he:L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U,U.isClosed_of_isOpen h⟩
  have hf:FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  haveI:NumberField L:= NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val,NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv,
    (GK_map L).trans he⟩
theorem exists_galois_GK_subset' [NumberField K] {s:Set (GK K)} (hs:s ∈ 𝓝 1) :
    ∃ L:IntermediateField ℚ ℂ,NumberField L ∧ IsGalois ℚ L ∧
      ∃ h:K ≤ L,∀ g:GK L,Subgroup.inclusion (GK_antitone h) g ∈ s:= by
  rw [nhds_subtype] at hs
  obtain ⟨t,ht,hts⟩:= hs
  obtain ⟨L,hL,hG,hK,hLt⟩:= exists_galois_GK_subset K ht
  exact ⟨L,hL,hG,hK,fun g => hts (hLt g.prop)⟩
section Restrict
variable [NumberField K] [Normal ℚ K]
public def restrictK:GQ →* Gal(K/ℚ) :=
  letI:= (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom K
@[simp]
theorem inclQbar_restrictK (g:GQ) (x:K) :
    inclQbar K (restrictK K g x) = g (inclQbar K x) :=
  letI:= (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g K x
@[simp]
theorem coe_restrictK (g:GQ) (x:K) :
    (restrictK K g x:ℂ) = g (inclQbar K x) :=
  congrArg Subtype.val (inclQbar_restrictK K g x)
theorem restrictK_surjective:Function.Surjective (restrictK K) :=
  letI:= (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _
@[simp]
theorem ker_restrictK:(restrictK K).ker = GK K:= by
  ext g
  rw [MonoidHom.mem_ker,mem_GK_iff_incl,AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK,(inclQbar_injective K).eq_iff]
  rfl
theorem continuous_restrictK:Continuous (restrictK K):= by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom (inclQbar K)) g] with h hh
  apply inclQbar_injective K
  rwa [inclQbar_restrictK,inclQbar_restrictK]
end Restrict
end OAT
end
end
end

-- MatrixApprox.Basic
section
section
noncomputable section
namespace OAT.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K:Type*} {r s a b:ℝ} {A A' B B':Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B:Matrix m n K):(A + B).rank ≤ A.rank + B.rank:= by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h:LowRank r A) (hrs:r ≤ s):LowRank s A:= le_trans h hrs
theorem nonneg (h:LowRank r A):0 ≤ r:= le_trans (Nat.cast_nonneg _) h
theorem zero:LowRank 0 (0:Matrix m n K):= by simp [LowRank]
theorem eq_zero (h:LowRank 0 A):A = 0:= by
  classical
  have he:A.rank = 0:= by simpa [LowRank] using h
  have hf:A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A:Matrix m n K):LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A:Matrix m n K):LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h:LowRank r A) (h':LowRank s B):LowRank (r+s) (A+B):= by
  have H:= (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h:LowRank r A) (B:Matrix n p K):LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h:LowRank r A) (B:Matrix p m K):LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A:Matrix m p K) (B:Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h:LowRank r A) (c:K):LowRank r (c • A):= by
  classical
  simpa only [Matrix.mul_smul,Matrix.mul_one] using
    h.mul_right (c • (1:Matrix n n K))
theorem neg (h:LowRank r A):LowRank r (-A):= by simpa using h.smul (-1)
theorem sub (h:LowRank r A) (h':LowRank s B):LowRank (r+s) (A-B):= by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h:LowRank r A):LowRank r Aᵀ:= by
  simpa only [LowRank,rank_transpose] using h
theorem submatrix [Fintype q] (h:LowRank r A) (f:p→ m) (g:q→ n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h:LowRank r A) (f:m ≃ p) (g:n ≃ q) :
    LowRank r (reindex f g A):= h.submatrix _ _
theorem finset_sum {T:Finset ι} {A:ι→ Matrix m n K} {r:ι→ ℝ}
    (h:∀ i ∈ T,LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T,r i) (∑ i ∈ T,A i):= by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A:ι→ Matrix m n K} {r:ι→ ℝ}
    (h:∀ i,LowRank (r i) (A i)) :
    LowRank (∑ i,r i) (∑ i,A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u:m→ K) (v:n→ K):LowRank 1 (vecMulVec u v):= by
  simpa only [LowRank,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B':Matrix n p K}
    (h:LowRank r (A-A')) (h':LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B'):= by
  simpa only [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P:n→ Prop) [DecidablePred P]
    (h:∀ i j,¬P j→ A i j = 0) :
    LowRank (Fintype.card {j // P j}) A:= by
  classical
  let V:Matrix {j // P j} n K:= Matrix.of fun j k => if j.val = k then 1 else 0
  suffices (A.submatrix id (Subtype.val:{j // P j}→ n)) * V = A from this ▸ mul _ V
  ext i k
  rw [Matrix.mul_apply]
  simp only [V,submatrix_apply,id_eq,of_apply]
  by_cases hk:P k
  · rw [Finset.sum_eq_single (⟨k,hk⟩:{j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)),mul_zero]
    · simp
  · rw [h i k hk,Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he:j.val = k => hk (he ▸ j.2)),mul_zero]
theorem of_rows [Fintype m] (P:m→ Prop) [DecidablePred P]
    (h:∀ i j,¬P i→ A i j = 0) :
    LowRank (Fintype.card {i // P i}) A:= by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y:K} (hx:‖x‖ ≤ exp a) (hy:‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b):= by
  rw [norm_mul,Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y:K} (hx:‖x‖ ≤ exp a) (hy:‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1):= by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖:= norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _:= by
      simpa only [mul_add,mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T:Finset ι} {f:ι→ K}
    (h:∀ i ∈ T,‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T,f i‖ ≤ exp (a + log T.card):= by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he,zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add,Real.exp_log hp,mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f:ι→ K} (h:∀ i,‖f i‖ ≤ exp a) :
    ‖∑ i,f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h:MatSmall a A) (hab:a ≤ b):MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero:MatSmall a (0:Matrix m n K):= by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h:MatSmall a A):MatSmall a (-A):= by
  intro i j; simpa using h i j
theorem add (h:MatSmall a A) (h':MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h:MatSmall a A) (h':MatSmall b B) :
    MatSmall (max a b + 1) (A-B):= by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h:MatSmall a A) {c:K} (h':‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B:Matrix n p K}
    (h:MatSmall a A) (h':MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B):= by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h:MatSmall a A):MatSmall a Aᵀ:= fun i j => h j i
theorem submatrix (h:MatSmall a A) (f:p→ m) (g:q→ n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h:MatSmall a A) (f:m ≃ p) (g:n ≃ q) :
    MatSmall a (reindex f g A):= h.submatrix _ _
theorem finset_sum {T:Finset ι} {A:ι→ Matrix m n K}
    (h:∀ i ∈ T,MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T,A i):= by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A:ι→ Matrix m n K} (h:∀ i,MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i,A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f:m→ K} (h:∀ i,‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f):= by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m]:MatSmall 0 (1:Matrix m m K):= by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h:MatSmall a (A-B)):Near 0 a A B :=
  ⟨0,LowRank.zero,by simpa⟩
theorem LowRank.near (h:LowRank r (A-B)) (a:ℝ):Near r a A B :=
  ⟨_,h,by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h:Near r a A B) (hrs:r ≤ s) (hab:a ≤ b):Near s b A B:= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨X,hX.mono hrs,e.mono hab⟩
theorem nonneg (h:Near r a A B):0 ≤ r:= by
  obtain ⟨_,hX,_⟩:= h
  exact hX.nonneg
theorem refl (a:ℝ) (A:Matrix m n K):Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h:Near r a A B):Near r a B A:= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨-X,hX.neg,by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h:Near 0 a A B):MatSmall a (A-B):= by
  obtain ⟨X,hX,e⟩:= h
  simpa [hX.eq_zero] using e
theorem of_corrected {C:Matrix m n K} (e:MatSmall a (A-C)) (h:LowRank r (C-B)) :
    Near r a A B:= ⟨_,h,by simpa⟩
theorem corrected (h:Near r a A B) :
    ∃ C,MatSmall a (A-C) ∧ LowRank r (C-B):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨B+X,by rwa [← sub_sub],by simpa⟩
theorem corrected' (h:Near r a A B) :
    ∃ C,LowRank r (A-C) ∧ MatSmall a (C-B):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨A-X,by simpa,by rwa [sub_right_comm]⟩
theorem trans (h:Near r a A B) (h':Near s b B B') :
    Near (r+s) (max a b + 1) A B':= by
  obtain ⟨X,hX,e⟩:= h
  obtain ⟨Y,hY,f⟩:= h'
  refine ⟨_,hX.add hY,?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h:Near r a A B) (h':LowRank s (B-B')) :
    Near (r+s) a A B':= by
  obtain ⟨C,e,hC⟩:= h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h:Near r a A A'):Near r a (-A) (-A'):= by
  obtain ⟨X,hX,e⟩:= h.symm
  exact ⟨X,hX,by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h:Near r a A A') (h':Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B'):= by
  obtain ⟨X,hX,e⟩:= h
  obtain ⟨Y,hY,f⟩:= h'
  refine ⟨_,hX.add hY,?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h:Near r a A A') (h':Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B'):= by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h:Near r a A A') {c:K} (h':‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A'):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.smul c,by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h:Near r a A A'):Near r a Aᵀ A'ᵀ:= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.transpose,by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h:Near r a A A') (f:p→ m) (g:q→ n) :
    Near r a (A.submatrix f g) (A'.submatrix f g):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.submatrix f g,e.submatrix f g⟩
theorem reindex [Fintype q] (h:Near r a A A') (f:m ≃ p) (g:n ≃ q) :
    Near r a (reindex f g A) (reindex f g A'):= h.submatrix _ _
theorem finset_sum {T:Finset ι} {A B:ι→ Matrix m n K} {r:ι→ ℝ}
    (h:∀ i ∈ T,Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T,r i) (a + log T.card) (∑ i ∈ T,A i) (∑ i ∈ T,B i):= by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_,LowRank.finset_sum hX,by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B:ι→ Matrix m n K} {r:ι→ ℝ}
    (h:∀ i,Near (r i) a (A i) (B i)) :
    Near (∑ i,r i) (a + log (Fintype.card ι)) (∑ i,A i) (∑ i,B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B:Matrix n p K} (h:Near r a A A') (hB:MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.mul_right B,by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B:Matrix p m K} (h:Near r a A A') (hB:MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A'):= by
  obtain ⟨X,hX,e⟩:= h
  exact ⟨_,hX.mul_left B,by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B':Matrix n p K} {e f:ℝ}
theorem mul_cross (h:Near r e A A') (h':Near s f B B')
    (hA:MatSmall a A') (hB:MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B'):= by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d:ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2:= by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h:Near r e A A') (h':Near s f B B')
    (hA:MatSmall a A) (hB:MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B'):= by
  obtain ⟨C,hC,rC⟩:= h.corrected
  obtain ⟨D,hD,rD⟩:= h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs:MatSmall (max a e + 1) C:= by simpa using hA.sub hC
  have hsum:= (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c:ℝ} (h:Near r (a-c) A A') (h':Near s (b-c) B B')
    (hA:MatSmall a A) (hB:MatSmall b B) (hc:0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B'):= by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAT.MatrixApprox
end
end
end

-- Shared.MatOp
section
section
noncomputable section
open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset
namespace Matrix
variable {m n p q r s R S:Type*}
section Block
public def prodBlock (A:Matrix (m × p) (n × q) R):Matrix m n (Matrix p q R) :=
  (comp ..).symm A
variable (A B:Matrix (m × p) (n × q) R) (i:m) (j:n)
theorem prodBlock_injective :
    Function.Injective (prodBlock (m:= m) (n:= n) (p:= p) (q:= q) (R:= R)) :=
  (comp ..).symm.injective
theorem prodBlock_ext {A B:Matrix (m × p) (n × q) R}
    (h:∀ i j,A.prodBlock i j = B.prodBlock i j):A = B :=
  prodBlock_injective (Matrix.ext h)
@[simp]
theorem prodBlock_apply (k l):A.prodBlock i j k l = A (i,k) (j,l):= rfl
theorem prodBlock_zero [Zero R]:(0:Matrix (m × p) (n × q) R).prodBlock i j = 0:= rfl
theorem prodBlock_add [Add R] :
    (A + B).prodBlock i j = A.prodBlock i j + B.prodBlock i j:= rfl
theorem prodBlock_sub [Sub R] :
    (A - B).prodBlock i j = A.prodBlock i j - B.prodBlock i j:= rfl
theorem prodBlock_smul [SMul S R] (a:S) :
    (a • A).prodBlock i j = a • A.prodBlock i j:= rfl
theorem prodBlock_sum {ι:Type*} [AddCommMonoid R]
    (t:Finset ι) (F:ι→ Matrix (m × p) (n × q) R) (i:m) (j:n) :
    (∑ k ∈ t,F k).prodBlock i j = ∑ k ∈ t,(F k).prodBlock i j:= by
  ext; simp only [prodBlock_apply,Matrix.sum_apply]
theorem prodBlock_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] (i':m) :
    (1:Matrix (m × p) (m × p) R).prodBlock i i' = if i = i' then 1 else 0:= by
  ext
  by_cases h:i = i' <;> simp [h,Matrix.one_apply]
theorem prodBlock_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (B:Matrix (n × q) (r × s) R) (i:m) (j:r) :
    (A * B).prodBlock i j = ∑ k,A.prodBlock i k * B.prodBlock k j:= by
  ext; simp only [prodBlock_apply,Matrix.mul_apply,Matrix.sum_apply,
    Fintype.sum_prod_type]
theorem prodBlock_kronecker [Semiring R]
    (A:Matrix m n R) (B:Matrix p q R) (i:m) (j:n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B:= rfl
end Block
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c:ℝ}
section Basic
variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]
theorem opNorm_le_iff {A:Matrix m n R} (hc:0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i,∑ j,‖A i j‖ ≤ c:= by
  change ‖A‖₊ ≤ ⟨c,hc⟩ ↔ _
  erw [linfty_opNNNorm_def,Finset.sup_le_iff]
  simp only [mem_univ,forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h':(↑(∑ j,‖A i j‖₊):ℝ) ≤ c:= NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h':(↑(∑ j,‖A i j‖₊):ℝ) ≤ c:= by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'
theorem row_le_opNorm (A:Matrix m n R) (i:m) :
    ∑ j,‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i
theorem entry_le_opNorm (A:Matrix m n R) (i:m) (j:n):‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)
theorem opNorm_le_card {A:Matrix m n R} (hc:0 ≤ c) (h:∀ i j,‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c:= by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)
theorem opNorm_mono {A:Matrix m n R} {B:Matrix m n S}
    (h:∀ i j,‖A i j‖ ≤ ‖B i j‖):‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)
theorem opNorm_map_le (A:Matrix m n R) (f:R→ S) (hf:∀ x,‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ :=
  opNorm_mono fun _ _ => hf _
theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1:Matrix m m R)‖ ≤ 1:= by
  change ‖diagonal (fun _:m => (1:R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
theorem opNorm_transpose_le (A:Matrix m n R) :
    ‖Aᵀ‖ ≤ Fintype.card m * ‖A‖ :=
  opNorm_le_card (norm_nonneg _) fun _ _ => A.entry_le_opNorm _ _
theorem opNorm_submatrix_le (A:Matrix m n R) (u:p→ m) {v:q→ n} (hv:Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖:= by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl
theorem opNorm_submatrix_equiv (A:Matrix m n R) (u:p ≃ m) (v:q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖:= by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective
theorem opNorm_reindex (A:Matrix m n R) (u:m ≃ p) (v:n ≃ q) :
    ‖reindex u v A‖ = ‖A‖ :=
  A.opNorm_submatrix_equiv u.symm v.symm
theorem opNorm_comp_le (A:Matrix m n (Matrix p q R)) :
    ‖comp _ _ _ _ _ A‖ ≤ ‖A‖:= by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm i.1)
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun j _ => (A i.1 j).row_le_opNorm i.2)
theorem opNorm_le_prodBlock (A:Matrix (m × p) (n × q) R) :
    ‖A‖ ≤ ‖A.prodBlock‖ :=
  A.prodBlock.opNorm_comp_le
theorem opNorm_le_card_block {A:Matrix (m × p) (n × q) R} (hc:0 ≤ c)
    (h:∀ i j,‖A.prodBlock i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c :=
  A.opNorm_le_prodBlock.trans (opNorm_le_card hc h)
theorem opNorm_block_le (A:Matrix (m × p) (n × q) R) (i j) :
    ‖A.prodBlock i j‖ ≤ ‖A‖ :=
  A.opNorm_submatrix_le (Prod.mk i) (v:= Prod.mk j) (fun _ _ => congrArg Prod.snd)
theorem opNorm_fromRows_le (A:Matrix m n R) (B:Matrix p n R) :
    ‖fromRows A B‖ ≤ max ‖A‖ ‖B‖:= by
  rw [opNorm_le_iff (by positivity)]
  rintro (i | i)
  · exact (A.row_le_opNorm i).trans (le_max_left _ _)
  · exact (B.row_le_opNorm i).trans (le_max_right _ _)
theorem opNorm_fromCols_le (A:Matrix m n R) (B:Matrix m q R) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖:= by
  rw [opNorm_le_iff (by positivity)]
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (A.row_le_opNorm i) (B.row_le_opNorm i)
theorem opNorm_fromBlocks_le (A:Matrix m n R) (B:Matrix m q R)
    (C:Matrix p n R) (D:Matrix p q R) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖):= by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (opNorm_fromRows_le ..).trans
    (max_le_max (opNorm_fromCols_le A B) (opNorm_fromCols_le C D))
theorem opNorm_blockDiagonal_le [DecidableEq p] {A:p→ Matrix m n R}
    (hc:0 ≤ c) (h:∀ i,‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c:= by
  rw [opNorm_le_iff hc]
  rintro ⟨i,k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply,apply_ite (‖·‖)]
theorem opNorm_blockDiagonal'_le [DecidableEq p] {ι κ:p→ Type*}
    [∀ i,Fintype (ι i)] [∀ i,Fintype (κ i)]
    {A:∀ i,Matrix (ι i) (κ i) R}
    (hc:0 ≤ c) (h:∀ i,‖A i‖ ≤ c) :
    ‖blockDiagonal' A‖ ≤ c:= by
  rw [opNorm_le_iff hc]
  rintro ⟨k,i⟩
  rw [Fintype.sum_sigma,sum_eq_single_of_mem k (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq]
    exact ((A k).row_le_opNorm i).trans (h k)
  intro k' _ hk
  simp only [blockDiagonal'_apply_ne _ _ _ hk.symm,norm_zero,sum_const_zero]
end Basic
theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A:Matrix m n R) (B:Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖:= by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _
namespace Norms.Operator
scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance:CompleteSpace (m→ n→ R))
end Norms.Operator
section Analytic
variable {K E:Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x:E}
theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f:E→ Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j,AnalyticAt K (fun z => f z i j) x:= by
  have ha:AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x:= by
    let e:Matrix m n R ≃L[K] (m→ n→ R):= ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f:= fun z i j => f z i j) h
  rw [ha,analyticAt_pi_iff (f:= fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f:= fun j z => f z i j)
theorem _root_.AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f:E→ Matrix m n R} (h:AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j
theorem _root_.AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f:E→ Matrix m n R} {g:E→ Matrix n p R}
    (h:AnalyticAt K f x) (k:AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (h.op_apply i t).fun_mul (k.op_apply t j)
theorem _root_.AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f:E→ Matrix m m R} (h:AnalyticAt K f x) (k:IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x:= by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f:= f) (x:= x) h
end Analytic
end Matrix
namespace OAT.MatrixApprox
variable {m n R:Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
  {A:Matrix m n R} {c:ℝ}
theorem MatSmall.of_op (h:‖A‖ ≤ Real.exp c):MatSmall c A :=
  fun i j => (A.entry_le_opNorm i j).trans h
theorem MatSmall.op (h:MatSmall c A) :
    ‖A‖ ≤ Fintype.card n * Real.exp c :=
  Matrix.opNorm_le_card (Real.exp_pos c).le h
end OAT.MatrixApprox
end
end
end

-- Shared.MvPolynomial.Norm
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R:Type*}
public def radiusWeight (r:σ→ ℝ≥0) (d:σ →₀ ℕ):ℝ:= d.prod fun i n => (r i:ℝ) ^ n
section Radius
variable (r:σ→ ℝ≥0)
lemma radiusWeight_nonneg (d:σ →₀ ℕ):0 ≤ radiusWeight r d:= by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d:σ →₀ ℕ):radiusWeight 1 d = 1:= by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero:radiusWeight r 0 = 1:= by simp [radiusWeight]
lemma radiusWeight_add (d e:σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i:σ) (n:ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i:ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c:ℝ≥0) (d:σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c:ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι:Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v:F) (s:Finset ι) (f:ι→ A) :
    v (∑ i ∈ s,f i) ≤ ∑ i ∈ s,v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F:Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v:F) (r:σ→ ℝ≥0)
namespace L1Aux
public def addNorm:AddGroupSeminorm (MvPolynomial σ R) where
  toFun p:= ∑ d ∈ p.support,v (coeff d p) * radiusWeight r d
  map_zero':= by simp
  neg' p:= by simp [map_neg_eq_map]
  add_le' p q:= by
    classical
    let s:= p.support ∪ q.support
    have extSum (f:MvPolynomial σ R) (h:f.support ⊆ s) :
        ∑ d ∈ f.support,v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s,v (coeff d f) * radiusWeight r d:= by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add,extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d:σ →₀ ℕ) (a:R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d:= by
  classical
  by_cases ha:a = 0
  · simp [ha]
  change ∑ e ∈ _,_ = _
  simp [support_monomial,ha]
lemma mul_le (p q:MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q:= by
  conv_lhs => rw [p.as_sum,q.as_sum,Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support,v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support,v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul,monomial_eq,mul_mul_mul_comm (v _),← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
public def l1:RingSeminorm (MvPolynomial σ R) where
  __:= L1Aux.addNorm v r
  mul_le':= L1Aux.mul_le v r
lemma l1_apply (p:MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support,v (coeff d p) * radiusWeight r d:= rfl
lemma l1_apply_of_support_subset {p:MvPolynomial σ R} {s:Finset (σ →₀ ℕ)}
    (h:p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s,v (coeff d p) * radiusWeight r d:= by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p:MvPolynomial σ R):l1 v 1 p = ∑ d ∈ p.support,v (coeff d p):= by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d:σ →₀ ℕ) (p:MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p:= by
  by_cases h:coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d:σ →₀ ℕ) (p:MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p:= by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d:σ →₀ ℕ) (a:R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a:R):l1 v r (C a) = v a:= by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial,radiusWeight_zero,mul_one]
@[simp]
lemma l1_one:l1 v r 1 = v 1:= l1_C ..
@[simp]
lemma l1_X (i:σ):l1 v r (X i) = v 1 * r i:= by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial,radiusWeight_single,pow_one]
end Weighted
end MvPolynomial
namespace OAT.MvPolynomialNorm
open MvPolynomial
variable {σ R:Type*}
scoped instance [SeminormedCommRing R]:SeminormedCommRing (MvPolynomial σ R) where
  __:= (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __:= (inferInstance:CommRing (MvPolynomial σ R))
end OAT.MvPolynomialNorm
open scoped OAT.MvPolynomialNorm
namespace MvPolynomial
variable {σ R:Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p:MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p:= rfl
lemma norm_eq_sum (p:MvPolynomial σ R):‖p‖ = ∑ d ∈ p.support,‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p:MvPolynomial σ R} {s:Finset (σ →₀ ℕ)}
    (h:p.support ⊆ s):‖p‖ = ∑ d ∈ s,‖coeff d p‖:= by
  rw [norm_eq_l1,l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d:σ →₀ ℕ) (p:MvPolynomial σ R):‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d:σ →₀ ℕ) (a:R):‖monomial d a‖ = ‖a‖:= by
  simp only [norm_eq_l1,l1_monomial,radiusWeight_one,mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a:R):‖(C a:MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i:σ):‖(X i:MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1:R)).trans norm_one
end MvPolynomial
namespace OAT.MvPolynomialNorm
open MvPolynomial
variable {σ R:Type*}
scoped instance [NormedCommRing R]:NormedCommRing (MvPolynomial σ R) where
  __:= (inferInstance:SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h:= by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R]:NormOneClass (MvPolynomial σ R) where
  norm_one:= (norm_C (σ:= σ) (1:R)).trans norm_one
scoped instance {S:Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R):= .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul,MvPolynomial.norm_eq_sum p,Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜:Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le:= norm_smul_le
end OAT.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S:Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G:Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v:F} {w:G}
lemma eval₂Hom_le_l1 {φ:R →+* S} {x:σ→ S} {r:σ→ ℝ≥0}
    (hφ:∀ a,w (φ a) ≤ v a) (hx:∀ i,w (x i) ≤ r i)
    (p:MvPolynomial σ R):w (eval₂Hom φ x p) ≤ l1 v r p:= by
  conv_lhs => rw [p.as_sum,map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d:σ →₀ ℕ) a,w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C,radiusWeight_zero,mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single,map_mul,map_pow,eval₂Hom_X',radiusWeight_add,
      radiusWeight_single,← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x:σ→ R} {r:σ→ ℝ≥0}
    (hx:∀ i,v (x i) ≤ r i) (p:MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ:= RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x:σ→ MvPolynomial τ R} {r:σ→ ℝ≥0} {r':τ→ ℝ≥0}
    (hx:∀ i,l1 v r' (x i) ≤ r i) (p:MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ:= C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v:F) {r:σ→ ℝ≥0} {A:ℝ} {p:MvPolynomial σ R}
    (h:∀ d ∈ p.support,radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A:= by
  rw [l1_apply,l1_apply_one,Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v:F) {r:ℝ≥0} (hr:1 ≤ r) (p:MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r:ℝ) ^ p.totalDegree:= by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r:σ→ ℝ≥0) {p:MvPolynomial σ R} {q:MvPolynomial σ S}
    (h:∀ d,v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q:= by
  classical
  rw [l1_apply_of_support_subset _ _ (s:= p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r:σ→ ℝ≥0) {φ:R →+* S} (h:∀ a,w (φ a) ≤ v a)
    (p:MvPolynomial σ R):l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r:σ→ ℝ≥0) {φ:R →+* S} (h:∀ a,w (φ a) = v a)
    (p:MvPolynomial σ R):l1 w r (map φ p) = l1 v r p:= by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..),l1_apply]
  simp_rw [coeff_map_apply,h]
lemma radiusWeight_mapDomain (r:τ→ ℝ≥0) (f:σ→ τ) (d:σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v:F) (r:τ→ ℝ≥0) (f:σ→ τ) (p:MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p:= by
  conv_lhs => rw [p.as_sum,map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial,l1_monomial,radiusWeight_mapDomain]
lemma l1_rename (v:F) (r:τ→ ℝ≥0) {f:σ→ τ} (hf:Function.Injective f)
    (p:MvPolynomial σ R):l1 v r (rename f p) = l1 v (r ∘ f) p:= by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs:p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support:= by
    intro e he
    obtain ⟨d,hd,rfl⟩:= Finset.mem_image.mp he
    rwa [mem_support_iff,coeff_rename_mapDomain f hf,← mem_support_iff]
  rw [l1_apply,l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf,radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p:MvPolynomial σ R} {q:MvPolynomial σ S}
    (h:∀ d,‖coeff d p‖ ≤ ‖coeff d q‖):‖p‖ ≤ ‖q‖:= by
  rw [norm_eq_l1,norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ:R →+* S} (h:∀ a,‖φ a‖ ≤ ‖a‖) (p:MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ:R →+* S} (h:∀ a,‖φ a‖ = ‖a‖) (p:MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖:= by
  rw [norm_eq_l1,norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f:σ→ τ) (p:MvPolynomial σ R):‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f:σ→ τ} (hf:Function.Injective f) (p:MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B:ℝ}
lemma norm_eval₂Hom_le {φ:R →+* S} {x:σ→ S}
    (hφ:∀ a,‖φ a‖ ≤ ‖a‖) (hx:∀ i,‖x i‖ ≤ 1) (p:MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v:= SeminormedRing.toRingSeminorm R) (w:= SeminormedRing.toRingSeminorm S)
    (r:= 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ:R →+* S} {x:σ→ S}
    (hφ:∀ a,‖φ a‖ ≤ ‖a‖) (hB:1 ≤ B) (hx:∀ i,‖x i‖ ≤ B)
    (p:MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree:= by
  let b:ℝ≥0:= ⟨B,zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v:= SeminormedRing.toRingSeminorm R)
    (w:= SeminormedRing.toRingSeminorm S) (r:= fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r:= b) hB p
lemma norm_eval_le {x:σ→ R} (hx:∀ i,‖x i‖ ≤ 1) (p:MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ:= RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x:σ→ R} (hB:1 ≤ B) (hx:∀ i,‖x i‖ ≤ B)
    (p:MvPolynomial σ R):‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ:= RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x:σ→ MvPolynomial τ R}
    (hx:∀ i,‖x i‖ ≤ 1) (p:MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ:= C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x:σ→ MvPolynomial τ R}
    (hB:1 ≤ B) (hx:∀ i,‖x i‖ ≤ B) (p:MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ:= C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end

-- Shared.MvPolynomial.Support
section
section
namespace MvPolynomial
variable {σ τ R S:Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e:σ →₀ ℕ} {a:R}
    (h:e ∈ (monomial d a).support):e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a:R} {e:σ →₀ ℕ}
    (h:e ∈ (C a).support):e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i:σ} {e:σ →₀ ℕ}
    (h:e ∈ (X i:MvPolynomial σ R).support):e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q:MvPolynomial σ R} {e}
    (h:e ∈ (p + q).support):e ∈ p.support ∨ e ∈ q.support:= by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι:Type*} {s:Finset ι} {p:ι→ MvPolynomial σ R} {e}
    (h:e ∈ (∑ i ∈ s,p i).support):∃ i ∈ s,e ∈ (p i).support:= by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q:MvPolynomial σ R} {e}
    (h:e ∈ (p * q).support) :
    ∃ d ∈ p.support,∃ d' ∈ q.support,d + d' = e:= by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι:Type*} {s:Finset ι} {p:ι→ MvPolynomial σ R} {e}
    (h:e ∈ (∏ i ∈ s,p i).support) :
    ∃ d:ι→ σ →₀ ℕ,(∀ i ∈ s,d i ∈ (p i).support) ∧ ∑ i ∈ s,d i = e:= by
  classical
  have:e ∈ ∑ i ∈ s,((p i).support:Set (σ →₀ ℕ)):= by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty,Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a:= (1:R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d,hd,d',hd',rfl⟩:= mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d,hd,hsum⟩:= (Set.mem_finsetSum ..).mp this
  exact ⟨d,fun _ => hd,hsum⟩
lemma mem_support_pow {p:MvPolynomial σ R} {n:ℕ} {e}
    (h:e ∈ (p ^ n).support) :
    ∃ d:Fin n→ σ →₀ ℕ,(∀ i,d i ∈ p.support) ∧ ∑ i,d i = e:= by
  rw [show p ^ n = ∏ _:Fin n,p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive:(σ →₀ ℕ)→ Prop} (d:σ →₀ ℕ)
    (zero:motive 0) (step:∀ (d:σ →₀ ℕ) (i:σ),motive d→ motive (d + Finsupp.single i 1)) :
    motive d:= by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add,← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r:(σ →₀ ℕ)→ (τ →₀ ℕ)→ Prop)
    (hadd:∀ {a b c d},r a c→ r b d→ r (a + b) (c + d))
    {φ:R →+* MvPolynomial τ S} {x:σ→ MvPolynomial τ S}
    (hφ:∀ a,∀ e ∈ (φ a).support,r 0 e)
    (hx:∀ i,∀ e ∈ (x i).support,r (Finsupp.single i 1) e)
    {p:MvPolynomial σ R} {e} (h:e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support,r d e:= by
  rw [p.as_sum,map_sum] at h
  obtain ⟨d,hd,h⟩:= mem_support_sum h
  refine ⟨d,hd,?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero',eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single,pow_one,map_mul,eval₂Hom_X']
    intro h
    obtain ⟨e₁,h₁,e₂,h₂,rfl⟩:= mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r:(σ →₀ ℕ)→ (τ →₀ ℕ)→ Prop)
    (h0:r 0 0)
    (hadd:∀ {a b c d},r a c→ r b d→ r (a + b) (c + d))
    {x:σ→ MvPolynomial τ R}
    (hx:∀ i,∀ e ∈ (x i).support,r (Finsupp.single i 1) e)
    {p:MvPolynomial σ R} {e} (h:e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support,r d e :=
  mem_support_eval₂Hom_rel (φ:= C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M:Type*} [AddCommMonoid M]
    (a:(σ →₀ ℕ) →+ M) (b:(τ →₀ ℕ) →+ M)
    {x:σ→ MvPolynomial τ R}
    {p:MvPolynomial σ R} {e:τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx:∀ i,∀ e ∈ (x i).support,b e = a (Finsupp.single i 1))
    (h:e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support,b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add,h,h',map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx:∀ i,∀ e ∈ (x i).support,b e ≤ a (Finsupp.single i 1))
    (h:e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support,b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add,map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p:MvPolynomial σ R} {n:ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support,d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p:MvPolynomial σ R} {d:σ →₀ ℕ}
    (h:d ∈ p.support):d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x:σ→ MvPolynomial τ R} {n:ℕ}
    (hx:∀ i,(x i).totalDegree ≤ n) (p:MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n:= by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d,hd,hb⟩:= mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add,map_add,add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p:MvPolynomial σ R} {s:Finset (σ →₀ ℕ)}
    (h:p.support ⊆ s):p = ∑ d ∈ s,monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s:Finset (σ →₀ ℕ)} {b:σ→ ℕ}
    (h:∀ d ∈ s,∀ i,d i ≤ b i):s.card ≤ ∏ i,(b i + 1):= by
  classical
  let f (d:s) (i:σ):Fin (b i + 1):= ⟨d.val i,Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf:Function.Injective f:= by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s:Finset (σ →₀ ℕ)} {b:ℕ}
    (h:∀ d ∈ s,d.degree ≤ b):s.card ≤ (b + 1) ^ Fintype.card σ:= by
  simpa using Finsupp.card_le_of_apply_le (b:= fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p:MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end
end

-- Shared.PolyAction.Defs
section
section
noncomputable section
namespace OAT.PolyAction
public structure Mon (σ:Type*) (d:ℕ) where
  val:σ →₀ ℕ
  le:val.degree ≤ d
theorem _root_.OAT.PolyAction.Mon.ext.{_su0} {σ:Type _su0} {d:ℕ} {x y:OAT.PolyAction.Mon.{_su0} σ d}:Eq.{_su0 + 1} (OAT.PolyAction.Mon.val.{_su0} x) (OAT.PolyAction.Mon.val.{_su0} y)→ Eq.{_su0 + 1} x y:= by cases x; cases y; intros; simp_all
variable {σ τ:Type*} {d:ℕ}
namespace Mon
public instance:Zero (Mon σ d):= ⟨⟨0,by simp⟩⟩
@[simp] lemma val_zero:(0:Mon σ d).val = 0:= rfl
theorem val_injective:Function.Injective (@val σ d):= fun _ _ => Mon.ext
public def equivSubtype:Mon σ d ≃ {v:σ →₀ ℕ | v.degree ≤ d} where
  toFun m:= ⟨m.val,m.le⟩
  invFun v:= ⟨v.val,v.property⟩
public instance [Finite σ]:Fintype (Mon σ d) :=
  letI:= (Finsupp.finite_of_degree_le (σ:= σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
public instance [DecidableEq σ]:DecidableEq (Mon σ d) :=
  val_injective.decidableEq
public instance:Inhabited (Mon σ d):= ⟨0⟩
theorem apply_le (m:Mon σ d) (i:σ):m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
theorem card_le (σ:Type*) [Fintype σ] (d:ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ:= by
  classical
  let f (m:Mon σ d) (i:σ):Fin (d+1):= ⟨m.val i,Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf:Function.Injective f:= by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
public def evalVec {R:Type*} [CommMonoid R] (d:ℕ) (x:σ→ R):Mon σ d→ R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial
variable {R:Type*} [CommSemiring R]
public def subMat {I J:Type*} (out:I→ τ →₀ ℕ) (inp:J→ σ →₀ ℕ)
    (f:τ→ MvPolynomial σ R):Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
public def affine (M:Matrix τ σ R) (b:τ→ R) (i:τ):MvPolynomial σ R :=
  (∑ j,C (M i j) * X j) + C (b i)
public def affMat (d:ℕ) (M:Matrix τ σ R) (b:τ→ R):Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAT.PolyAction
end
end
end

-- Arith.Gauge.Det
section
section
noncomputable section
namespace OAT.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K:Type*} [Field K] [System P K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ:Type*} {v:P}
public def evalMatrix {L:Type*} [AddCommMonoid L] [Module K L]
    (f:ι→ V →ₗ[K] L) (x:κ→ V):Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)
@[simp]
theorem evalMatrix_apply {L:Type*} [AddCommMonoid L] [Module K L]
    (f:ι→ V →ₗ[K] L) (x:κ→ V) (i j) :
    evalMatrix f x i j = f i (x j):= rfl
theorem evalMatrix_coord (b:Basis ι K V) (x:κ→ V) :
    evalMatrix b.coord x = b.toMatrix x:= rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem evalMatrix_coord_self (b:Basis ι K V) :
    evalMatrix b.coord b = 1:= by simp [evalMatrix_coord]
section
variable {L:Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
theorem evalMatrix_mul (b:Basis ι K V) (f:ι→ V →ₗ[K] L) (x:κ→ V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x:= by
  ext i j
  simp only [Matrix.mul_apply,evalMatrix_apply,Matrix.map_apply,Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _),← Algebra.smul_def,← map_smul,← map_sum,Basis.sum_repr]
theorem det_evalMatrix_mul (b:Basis ι K V) (f:ι→ V →ₗ[K] L) (x:ι→ V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det:= by
  rw [← evalMatrix_mul b f x,Matrix.det_mul,Basis.det_apply,RingHom.map_det]
  rfl
private theorem log_factorial_le (n:ℕ):log n.factorial ≤ n * log n:= by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos),exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow:(n.factorial:ℝ) ≤ (n:ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α:AbsoluteValue L ℝ}
theorem abv_algebraMap (hα:IsSeminorm v α) (x:K):α (algebraMap K L x) = abv v x:= by
  simpa [Algebra.smul_def] using hα.smul x 1
theorem abv_det_le (hα:IsSeminorm v α) (M:Matrix ι ι L) (r c:ι→ ℝ)
    (h:∀ i j,α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i,r i) + (∑ j,c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))):= by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C:= exp ((∑ i,r i) + (∑ j,c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul,map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum,Finset.sum_add_distrib,Equiv.sum_comp σ]
  · rw [← exp_add,exp_le_exp,Fintype.card_perm,add_comm,← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))
end
theorem le_logDet {g:V→ ℝ} {b:Basis ι K V} {c:ℝ}
    (h:∀ a,c ≤ frameCost v g b a):c ≤ logDet v g b :=
  have:Nonempty (Basis ι K V):= ⟨b⟩
  le_ciInf h
theorem exists_frame (v:P) (g:V→ ℝ) (b:Basis ι K V) {ε:ℝ} (hε:0 < ε) :
    ∃ a,frameCost v g b a ≤ logDet v g b + ε:= by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
theorem det_pos (v:P) (b a:Basis ι K V):0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L:Type*} [Field L] [Algebra K L] {α:AbsoluteValue L ℝ} {g:V→ ℝ}
theorem tests_le_frameCost (hα:IsSeminorm v α)
    (f:ι→ V →ₗ[K] L) (w:ι→ ℝ)
    (hf:∀ x i,α (f i x) ≤ exp (-w i) * g x)
    (b:Basis ι K V) (hd:(evalMatrix f b).det ≠ 0) (a:Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i,w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a:= by
  have h (i j):α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))):= by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H:= abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp:= α.pos hd
  have hp':= det_pos v b a
  rw [Finset.sum_neg_distrib,← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a,map_mul,abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'),log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H
theorem tests_le_logDet (hα:IsSeminorm v α)
    (f:ι→ V →ₗ[K] L) (w:ι→ ℝ)
    (hf:∀ x i,α (f i x) ≤ exp (-w i) * g x)
    (b:Basis ι K V) (hd:(evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i,w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)
theorem det_tests_le (hα:IsSeminorm v α) (f:ι→ V →ₗ[K] L)
    (hf:∀ x i,α (f i x) ≤ g x) (b:Basis ι K V) :
    α (evalMatrix f b).det ≤
      exp (logDet v g b + finrank K V * arch v (log (finrank K V))):= by
  by_cases hd:(evalMatrix f b).det = 0
  · rw [hd,map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (α.pos hd),← sub_le_iff_le_add]
  simpa using tests_le_logDet (g:= g) hα f (fun _ => 0) (by simpa) b hd
end
section
variable {g:V→ ℝ}
theorem le_frameCost_of_repr (b:Basis ι K V) (w:ι→ ℝ)
    (h:∀ x i,abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i,w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a:= by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g:= g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a
theorem le_logDet_of_repr (b:Basis ι K V) (w:ι→ ℝ)
    (h:∀ x i,abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i,w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)
theorem le_logDet_of_repr_const (b:Basis ι K V) (c:ℝ)
    (h:∀ x i,abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b:= by
  have H:= le_logDet_of_repr (v:= v) (g:= g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const,Finset.card_univ,← Module.finrank_eq_card_basis b,nsmul_eq_mul] at H
  linear_combination H
@[simp]
theorem frameCost_self (v:P) (g:V→ ℝ) (b:Basis ι K V) :
    frameCost v g b b = ∑ i,log (g (b i)):= by simp [frameCost,Basis.det_self]
namespace IsGauge
variable (hg:IsGauge v g)
include hg
theorem bddBelow (b:Basis ι K V):BddBelow (Set.range (frameCost v g b)):= by
  obtain ⟨c,hc⟩:= hg.lower_basis b
  have h:= le_frameCost_of_repr (v:= v) (g:= g) b (fun _ => -c) (by simpa)
  exact ⟨_,Set.forall_mem_range.mpr h⟩
theorem logDet_le_frameCost (b a:Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a
theorem logDet_le_sum (b:Basis ι K V):logDet v g b ≤ ∑ i,log (g (b i)):= by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..
theorem logDet_le_of_basis (b:Basis ι K V) (w:ι→ ℝ)
    (h:∀ i,g (b i) ≤ exp (w i)):logDet v g b ≤ ∑ i,w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
theorem logDet_le_zero (b:Basis ι K V) (h:∀ i,g (b i) ≤ 1):logDet v g b ≤ 0:= by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)
end IsGauge
end
section
variable (v:P) (g:V→ ℝ) (h:W→ ℝ)
theorem frameCost_change (b b' a:Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')):= by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a,map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring
theorem frameCost_map (f:V ≃ₗ[K] W) (b a:Basis ι K V) :
    frameCost v h (b.map f) (a.map f) = frameCost v (fun x => h (f x)) b a:= by
  unfold frameCost
  rw [Basis.det_map,show f.symm ∘ (a.map f) = ⇑a from funext (by simp)]
  simp
theorem logDet_map (f:V ≃ₗ[K] W) (b:Basis ι K V) :
    logDet v h (b.map f) = logDet v (fun x => h (f x)) b:= by
  have hs:Function.Surjective (fun a:Basis ι K V => a.map f) :=
    fun a => ⟨a.map f.symm,by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_map v h f b)
variable [Fintype κ] [DecidableEq κ]
theorem frameCost_reindex (e:ι ≃ κ) (b a:Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a:= by
  unfold frameCost
  rw [Basis.det_reindex,show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp
theorem logDet_reindex (e:ι ≃ κ) (b:Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b:= by
  have hs:Function.Surjective (fun a:Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm,by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)
end
theorem IsGauge.logDet_change {g:V→ ℝ} (hg:IsGauge v g) (b b':Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')):= by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)
section
variable {g h:V→ ℝ}
lemma log_le_of_le_exp_mul {x y c:ℝ} (hx:0 < x) (h:x ≤ exp c * y) :
    log x ≤ log y + c:= by
  rw [log_le_iff_le_exp hx,add_comm,exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace IsGauge
variable (hg:IsGauge v g)
include hg
theorem logDet_le_add (c:ℝ) (hle:∀ x,g x ≤ exp c * h x) (b:Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c:= by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf:= Finset.sum_le_sum (s:= Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf
theorem logDet_mono (hle:∀ x,g x ≤ h x) (b:Basis ι K V) :
    logDet v g b ≤ logDet v h b:= by
  simpa using hg.logDet_le_add (h:= h) 0 (by simpa) b
theorem logDet_scale (c:ℝ) (b:Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c:= by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le,sub_eq_add_neg,← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]) b
end IsGauge
end
namespace Good
variable [Laws P] {g h:P→ V→ ℝ} (hg:Good g)
include hg
theorem light_logDet (b:Basis ι K V):Light fun v => logDet v (g v) b:= by
  obtain ⟨E,hE,he⟩:= hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s:= Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b
theorem cost_eq (b:Basis ι K V):cost g = mean (fun v => logDet v (g v) b):= by
  have:FiniteDimensional K V:= b.equivFun.symm.finiteDimensional
  rw [cost,dif_pos this]
  let a:= Module.finBasis K V
  let b':= b.reindex (b.indexEquiv a)
  have e v:logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _),product_formula,add_zero]
theorem hasMean_logDet (b:Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b,(hg.cost_eq b).symm⟩
omit [DecidableEq ι] in
theorem cost_le_sum_height (b:Basis ι K V):cost g ≤ ∑ i,height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)
variable [FiniteDimensional K V]
theorem cost_le_add (hh:Good h) {E:P→ ℝ} (hE:Light E)
    (hle:∀ v x,g v x ≤ exp (E v) * h v x):cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)
theorem cost_mono (hh:Good h) (hle:∀ v x,g v x ≤ h v x):cost g ≤ cost h :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    (hh.hasMean_logDet (Module.finBasis K V)) (fun v => (hg.isGauge v).logDet_mono (hle v) _)
theorem cost_scale {E:P→ ℝ} (hE:Light E) :
    cost (fun v x => exp (E v) * g v x) = cost g + finrank K V * mean E:= by
  let b:= Module.finBasis K V
  rw [(hg.scale hE).cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_scale (E v) b]
  exact ((hg.hasMean_logDet b).add (hE.hasMean.const_mul _)).eq
theorem cost_equiv (f:W ≃ₗ[K] V) :
    cost (fun v x => g v (f x)) = cost g:= by
  have:= f.symm.finiteDimensional
  let b:= Module.finBasis K W
  have h:Good (fun v x => g v (f x)):= hg.comp (f:= f.toLinearMap) f.injective
  rw [h.cost_eq b,hg.cost_eq (b.map f)]
  simp_rw [logDet_map]
theorem cost_le_of_equiv {h:P→ W→ ℝ} (hh:Good h) (f:W ≃ₗ[K] V)
    {E:P→ ℝ} (hE:Light E)
    (hle:∀ v x,g v (f x) ≤ exp (E v) * h v x) :
    cost g ≤ cost h + finrank K V * mean E:= by
  rw [← hg.cost_equiv f,← f.finrank_eq]
  have:= f.symm.finiteDimensional
  exact (hg.comp (f:= f.toLinearMap) f.injective).cost_le_add hh hE hle
theorem cost_eq_of_equiv {h:P→ W→ ℝ} (f:W ≃ₗ[K] V)
    (heq:∀ v x,g v (f x) = h v x):cost g = cost h:= by
  rw [← hg.cost_equiv f,show (fun v x => g v (f x)) = h from funext fun v => funext (heq v)]
end Good
theorem logDet_subsingleton [Subsingleton V] (v:P) (g:V→ ℝ) (b:Basis ι K V) :
    logDet v g b = 0:= by
  have:IsEmpty ι:= ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have:Nonempty (Basis ι K V):= ⟨b⟩
  simp [logDet,frameCost]
theorem cost_subsingleton [Laws P] [Subsingleton V] (g:P→ V→ ℝ):cost g = 0:= by
  simp [cost,logDet_subsingleton,mean_zero]
theorem IsGauge.logDet_line [Unique ι] {g:V→ ℝ} (hg:IsGauge v g) (b:Basis ι K V) :
    logDet v g b = log (g (b default)):= by
  have:Nonempty (Basis ι K V):= ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he:= b.sum_repr (a default)
  have he':(b.det a) • b default = a default:= by
    rw [Basis.det_apply,Matrix.det_unique,Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique,← he',hg.smul,log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring
theorem Good.cost_line [Laws P] {g:P→ V→ ℝ} (hg:Good g) (hr:finrank K V = 1)
    {x:V} (hx:x ≠ 0):cost g = height g x:= by
  have:FiniteDimensional K V:= .of_finrank_pos (by rw [hr]; decide)
  let b:= Module.finBasisOfFinrankEq K V hr
  have h:= b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne:b.repr x default ≠ 0:= by
    intro hn
    rw [hn,zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne,hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl
theorem cost_abv [Laws P]:cost (fun v:P => abv v) = 0 :=
  (good_abv.cost_line (by simp) (one_ne_zero (α:= K))).trans (product_formula 1)
theorem logDet_sup_le_zero (v:P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)
theorem le_logDet_sup (v:P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι):= by
  have h (x:ι→ K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x:= by
    rw [Pi.basisFun_repr,exp_zero,one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi,zero_add] using le_logDet_of_repr_const _ 0 h
omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P:= P) (ι:= ι)) ≤ 0:= by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero
omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P:= P) (ι:= ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup
open Function (update)
theorem det_update (a:Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i:= by
  rw [Basis.det_apply,Basis.toMatrix_update,← Matrix.cramer_apply]
  simp [Matrix.cramer_one]
theorem exists_basis_det (b:Basis ι K V) {x:ι→ V} (h:b.det x ≠ 0) :
    ∃ a:Basis ι K V,⇑a = x :=
  let h':= b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_,Basis.coe_mk h'.1 h'.2.ge⟩
theorem frameCost_perm (v:P) (g:V→ ℝ) (b a:Basis ι K V) (e:ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a:= by
  unfold frameCost
  rw [Basis.coe_reindex,AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
theorem frame_update (v:P) (g:V→ ℝ) (b a:Basis ι K V)
    {i} {x} (h:a.repr x i ≠ 0) :
    ∃ a':Basis ι K V,⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))):= by
  obtain ⟨a',he⟩:= exists_basis_det (x:= update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a',he,?_⟩
  rw [frameCost_change v g a b a',frameCost_change v g a b a,
    frameCost_self,frameCost,he,det_update]
  have e :
      (∑ j,log (g (update (⇑a) i x j))) - (∑ j,log (g (a j))) =
        log (g x) - log (g (a i)):= by
    rw [← Finset.sum_sub_distrib,Fintype.sum_eq_single i,Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj,sub_self]
  linear_combination e
public def Auerbach (v:P) (g:V→ ℝ) (a:Basis ι K V) (ε:ℝ):Prop :=
  ∀ x i,abv v (a.repr x i) * g (a i) ≤ exp ε * g x
namespace IsGauge
variable {g:V→ ℝ} (hg:IsGauge v g)
include hg
theorem auerbach {b a:Basis ι K V} {ε:ℝ}
    (h:frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε:= by
  intro x i
  by_cases hx:x = 0
  · simp [hx,hg.map_zero]
  by_cases hd:a.repr x i = 0
  · rw [hd,map_zero,zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a',-,e⟩:= frame_update v g b a hd
  have h':= hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp,exp_add,exp_add,exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)),exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'
theorem exists_auerbach [FiniteDimensional K V] {ε:ℝ} (hε:0 < ε) :
    ∃ a:Basis (Fin (finrank K V)) K V,Auerbach v g a ε:= by
  obtain ⟨a,ha⟩:= exists_frame v g (Module.finBasis K V) hε
  exact ⟨a,hg.auerbach ha⟩
theorem exists_exchange (b a:Basis ι K V) {x:V} (hx:x ≠ 0) :
    ∃ i,a.repr x i ≠ 0 ∧ ∃ a':Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)):= by
  have:Nonempty ι:= by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i,hi⟩:= Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h:= hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd:a.repr x i ≠ 0:= by
    intro he
    rw [he,map_zero,zero_mul,mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a',he,e⟩:= frame_update v g b a hd
  refine ⟨i,hd,a',he,?_⟩
  have hl:= log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl
end IsGauge
omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g:V→ ℝ} {a:Basis ι K V} {ε:ℝ}
    (h:Auerbach v g a ε) (hg:IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x:= by
  rw [exp_sub,exp_log (hg.pos (a.ne_zero _)),div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i
end OAT.Arith.Gauge
end
end
end

open OAT OAT.CurvePeriods Matrix

-- 把每个真子空间扩张到一个有理超平面。
private theorem normal_exists (w : Submodule ℚ (Fin 3 → ℚ)) (hw : w ≠ ⊤) :
    ∃ t : Fin 3 → ℚ, t ≠ 0 ∧ ∀ x ∈ w, t ⬝ᵥ x = 0 := by
  obtain ⟨f, hn, hk⟩ := w.exists_le_ker_of_lt_top hw.lt_top
  obtain ⟨t, rfl⟩ := (dotProductEquiv ℚ (Fin 3)).surjective f
  exact ⟨t, fun h => hn (by rw [h, map_zero]), fun _ hx => hk hx⟩

private theorem log_in_field (p : ℕ) (hp : 0 < p) : Real.log p ∈ PeriodReal := by
  apply mem_periodReal.mpr
  apply Curves.log_mem_periodField
  rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hp), Complex.ofReal_natCast]
  exact natCast_mem qbar p

-- 行列式为一的三个线性形式，只有无穷位。
theorem finite_planes (h : IQReal) : OMA.R_mo_468790_R3_H1_R1.H1 := by
  classical
  let a : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1,0,0; Real.logb 2 3,-1,0; Real.logb 2 5,0,-1]
  have hu : LinearIndependent ℝ a.row := by
    apply linearIndependent_rows_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.det_fin_three]
    change IsUnit ((1:ℝ)*(-1)*(-1) - 1*0*0 - 0*Real.logb 2 3*(-1) +
      0*0*Real.logb 2 5 + 0*Real.logb 2 3*0 - 0*(-1)*Real.logb 2 5)
    norm_num
  have ha : ∀ i j, a i j ∈ PeriodReal := by
    have l2 : Real.log 2 ∈ PeriodReal := by simpa using log_in_field 2 (by decide)
    have l3 : Real.log 3 ∈ PeriodReal := by simpa using log_in_field 3 (by decide)
    have l5 : Real.log 5 ∈ PeriodReal := by simpa using log_in_field 5 (by decide)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a, Real.logb, div_mem l3 l2, div_mem l5 l2]
  obtain ⟨W, hW, hall⟩ := h (Fin 3) (by decide) a (fun _ => 0) hu
    (fun p => isEmptyElim p) ha (fun p => isEmptyElim p) (1/2) (by norm_num)
  choose t ht htw using fun w : W => normal_exists w.1 (hW w.1 w.2)
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
    exact ht w
  intro q p r hq hb
  let x : Fin 3 → ℤ := ![q,p,r]
  have hx : x ≠ 0 := fun he => hq (congrFun he 0)
  have normx : ‖x‖ ≤ max |(q : ℝ)| (max |(p : ℝ)| |(r : ℝ)|) := by
    rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    intro i
    fin_cases i <;> simp [x, Int.norm_eq_abs]
  obtain ⟨w, hw, hwx⟩ := hall x hx (by
    rw [Fin.prod_univ_three, Finset.prod_of_isEmpty, mul_one]
    have ev : a.mulVec (fun j => (x j : ℝ)) =
        ![(q:ℝ), q * Real.logb 2 3 - p, q * Real.logb 2 5 - r] := by
      ext i
      fin_cases i <;> simp [a, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [ev]
    change ‖(q : ℝ)‖ * ‖q * Real.logb 2 3 - p‖ * ‖q * Real.logb 2 5 - r‖ ≤ _
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, ← one_div,
      le_div_iff₀ (Real.sqrt_pos.2 (norm_pos_iff.mpr hx))]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), one_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_right normx (sq_nonneg _)).trans hb)
  refine ⟨t ⟨w, hw⟩, Finset.mem_image_of_mem t (Finset.mem_univ _), ?_⟩
  simpa [dotProduct, Fin.sum_univ_three, x, add_assoc] using htw ⟨w, hw⟩ _ hwx

namespace OMA.R_mo_468790_R3_H1_R1_H1_R1

def H1 : Prop :=
  OAT.Tensor.RobustPrice

def H2 : Prop :=
  OAT.Tensor.RobustPrice →
  OAT.CurvePeriods.IQReal

theorem main : H1 → H2 → OMA.R_mo_468790_R3_H1_R1.H1 := by
  exact fun h f => finite_planes (f h)

end OMA.R_mo_468790_R3_H1_R1_H1_R1
