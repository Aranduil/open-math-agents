import OMAReductions.R_RiemannZetaValues_irrational_eleven_R3_H3_R1_H2_R1
import Mathlib
/-! 有限 étale 覆盖上的传递核与分圆特征。改编自 OpenAI openai/math，Apache-2.0。 -/
noncomputable section
section
section
namespace OAI.NumberTheory.Transcendence
variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r
namespace Sol
variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl
instance : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom
@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r
theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]
theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl
@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl
def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩
@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl
def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl
@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl
def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩
@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl
def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩
@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl
def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩
@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl
section Topology
open Topology
variable [TopologicalSpace L]
instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance
theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩
instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space
theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous
theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff
theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _
end Topology
open TensorProduct
section Tensor
variable [Algebra R S] {σ : S →+* L}
def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl
noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)
@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a
noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext; intro v
    induction v with
    | zero => simp only [map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro; simp
end Tensor
end Sol
end OAI.NumberTheory.Transcendence
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance : type_of% @primes_fact := @primes_fact
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
instance : CharZero (closureAt p) := by cases p <;> infer_instance
instance : CharZero (completedAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
end
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
instance : Preorder (Stage K) := Preorder.lift field
instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
variable {K L : Type*} [Field K] [Field L]
section
variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma base_surjective : Function.Surjective (base (K := L)) :=
  fun p ↦ ⟨⟨p, Classical.ofNonempty⟩, rfl⟩
instance : Nonempty (Emb L) := base_surjective.nonempty
end
section
variable {ι : Type*} {f g : Emb K → ℝ}
lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩
lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩
lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero
lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩
lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le
lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v
lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))
lemma light_of_supported (p : Option Nat.Primes) (c : ℝ) (hb : ∀ v, |f v| ≤ c)
    (h : ∀ v, v.base ≠ p → f v = 0) : light f := by
  refine ⟨(fun q ↦ if q = p then c else 0), ?_, ?_⟩
  · exact (hasSum_single p (fun q hq ↦ if_neg hq)).summable
  · intro v
    beta_reduce
    split
    · exact hb v
    · rename_i hv
      rw [h v hv, abs_zero]
lemma light_arch (c : ℝ) : light (fun v : Emb K ↦ v.arch c) := by
  refine light_of_supported none |c| ?_ (fun _ h ↦ if_neg h)
  intro v
  unfold arch
  split
  · exact le_rfl
  · simp
lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}
section
variable {f g : (K →+* closureAt p) → ℝ}
lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))
@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1
end
variable {f g : Emb K → ℝ}
lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum
lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1
lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)
lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))
lemma contribution_le_mean (p : Option Nat.Primes) (hf : light f) (h : ∀ v, 0 ≤ f v) :
    contribution p f ≤ mean K f :=
  le_hasSum hf.hasSum _ (fun _ _ ↦ contribution_nonneg hf h)
lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]
@[simp] lemma mean_arch (c : ℝ) : mean K (fun v ↦ v.arch c) = c := by
  rw [mean_eq_of_supported (f := fun v : Emb K ↦ v.arch c) none (fun _ h ↦ if_neg h)]
  exact localMean_const c
lemma mean_add (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v + g v) = mean K f + mean K g := map_add _ f g
lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f
lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]
end
section
open scoped BigOperators
variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p : Option Nat.Primes)
end
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {K ι : Type*} [Field K] [CharZero K]
def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
open Classical in
def projectiveHeight (x : ι → K) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0
def affineHeight (x : ι → K) : ℝ :=
  projectiveHeight (fun i ↦ Option.elim i 1 x)
def height (x : K) : ℝ := affineHeight (fun _ : Unit ↦ x)
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {ι κ : Type*}
section
variable {α β γ : Type*} {x : ι → α}
lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _
lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn
lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _
end
open IntermediateField
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}
def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)
lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl
lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩
def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩
@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl
lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h
lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]
lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]
lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm
lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm
lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)
lemma jointDegree_one_iff : jointDegree x = 1 ↔ ∀ i, x i ∈ (⊥ : IntermediateField ℚ K) :=
  finrank_adjoin_eq_one_iff.trans Set.range_subset_iff
@[simp] lemma jointDegree_rat (x : ι → ℚ) : jointDegree x = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ ℚ).algebraMap_mem (x i)
@[simp] lemma jointDegree_ratCast (x : ι → ℚ) : jointDegree (fun i ↦ (x i : K)) = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ K).algebraMap_mem (x i)
@[simp] lemma jointDegree_zero : jointDegree (0 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ zero_mem _
@[simp] lemma jointDegree_one : jointDegree (1 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ one_mem _
lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)
lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
abbrev FinPlace := HeightOneSpectrum (𝓞 K)
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
abbrev place : Place K := .fin v
def e : ℕ := v.asIdeal.ramificationIdx ℤ
def f : ℕ := v.asIdeal.inertiaDeg ℤ
def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
def place (v : PPlace K p) : Place K := .fin v.val
def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
def IsInf : Prop := v.base = none
def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
local instance : type_of% @primes_fact := @primes_fact
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
end Emb
namespace Place
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K L ι : Type*} [Field K] [Field L] (v : Emb K)
section
variable {x y : K} {a b : ℝ}
lemma abv_mul_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp b) :
    v.abv (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abv.nonneg _) (exp_pos _).le
lemma abv_add_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x + y) ≤ exp (v.arch (log 2) + a) := by
  unfold arch
  split
  · rw [exp_add, exp_log (by norm_num), two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rename_i hv
    rw [zero_add]
    exact (v.isNonarchimedean hv x y).trans (max_le hx hy)
lemma abv_sub_le (hx : v.abv x ≤ exp a) (hy : v.abv y ≤ exp a) :
    v.abv (x - y) ≤ exp (v.arch (log 2) + a) := by
  rw [sub_eq_add_neg]
  exact v.abv_add_le hx (by rwa [v.abv.map_neg])
lemma abv_sum_le_of_card {s : Finset ι} {f : ι → K} (hb : s.card ≤ exp b)
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch b + a) := by
  unfold arch
  split
  · rw [exp_add]
    refine (v.abv.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (exp_pos _).le
  · rename_i hv
    rw [zero_add]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty, map_zero]
      exact (exp_pos _).le
    · exact ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
private lemma log_pair (a : K) :
    light (fun v ↦ log (v.abv a)) ∧ mean K (fun v ↦ log (v.abv a)) = 0 := by
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  have h : (fun v : Emb K ↦ log (v.abv a)) =
      (fun v ↦ log ((v.comap i).place.abv y)) := by
    funext v
    rw [place_abv]; rfl
  rw [h]
  have hf := Place.hasFiniteSupport_log y
  exact ⟨light_comp_place i _ hf, (mean_comp_place i _ hf).trans (Place.product_formula y)⟩
lemma light_log (x : K) : light (fun v ↦ log (v.abv x)) :=
  (log_pair x).1
lemma product_formula (x : K) : mean K (fun v ↦ log (v.abv x)) = 0 :=
  (log_pair x).2
end
def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))
def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)
variable {x : ι → K}
lemma abv_le_exp_logs (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logs x) :=
  (le_ciSup (finiteRange_map hx v.abv).bddAbove i).trans (le_exp_log _)
lemma logs_le (hne : x ≠ 0) {a : ℝ} (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logs x ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have : Nonempty ι := ⟨i⟩
  have hbd : BddAbove (Set.range (fun j ↦ v.abv (x j))) :=
    ⟨_, Set.forall_mem_range.mpr h⟩
  exact (log_le_iff_le_exp ((v.abv.pos hi).trans_le (le_ciSup hbd i))).mpr (ciSup_le h)
@[simp] lemma logs_zero : v.logs (0 : ι → K) = 0 := by
  cases isEmpty_or_nonempty ι <;> simp [logs]
lemma abv_le_exp_logsAff (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (v.logsAff x) :=
  v.abv_le_exp_logs (finiteRange_option hx 1) (some i)
lemma logsAff_nonneg (hx : (Set.range x).Finite) : 0 ≤ v.logsAff x :=
  by simpa [logsAff] using v.abv_le_exp_logs (finiteRange_option hx 1) none
lemma logsAff_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, v.abv (x i) ≤ exp a) :
    v.logsAff x ≤ a := by
  refine v.logs_le (Function.ne_iff.mpr ⟨none, one_ne_zero⟩) ?_
  rintro (_ | i)
  · exact (map_one _).trans_le (one_le_exp_iff.mpr ha)
  · exact h i
@[simp] lemma logsAff_zero : v.logsAff (0 : ι → K) = 0 :=
  le_antisymm (v.logsAff_le le_rfl (by simp)) (v.logsAff_nonneg Set.finite_range_const)
lemma logs_const [Nonempty ι] (a : K) :
    v.logs (fun _ : ι ↦ a) = log (v.abv a) := by simp [logs]
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]
variable {x : ι → K}
lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr
lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)
lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩
lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))
lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))
lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)
lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]
lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i
lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])
lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm
lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]
lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring
end Place
namespace FinPlace
variable (w : FinPlace K)
end FinPlace
namespace Place
variable (v : Place K) {x : ι → K}
lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)
lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)
omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none
lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))
end Place
variable {x : ι → K}
namespace Emb
variable {E : Type*} [Field E]
lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)
end Emb
lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
variable {ι K L : Type*} [Field K] [Field L]
section
variable [CharZero K] {x : ι → K}
lemma projectiveHeight_joint [NumberField (jointField x)] (hx : (Set.range x).Finite) :
    projectiveHeight x =
      Height.logHeight (jointRep x) / Module.finrank ℚ (jointField x) := by
  have h : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := ‹NumberField (jointField x)›
  simp only [projectiveHeight, dif_pos (And.intro hx h)]
  rfl
lemma projectiveHeight_junk (hx : ¬ ((Set.range x).Finite ∧ 0 < jointDegree x)) :
    projectiveHeight x = 0 := by
  rw [jointDegree_pos_iff] at hx
  unfold jointField at hx
  simp only [projectiveHeight, dif_neg hx]
variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
lemma projectiveHeight_map (f : F) (x : ι → K) :
    projectiveHeight (fun i ↦ f (x i)) = projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  case neg =>
    rw [projectiveHeight_junk hx, projectiveHeight_junk]
    have hf : Function.Injective f := (RingHomClass.toRingHom f).injective
    rwa [jointDegree_map, finiteRange_map_iff hf]
  let y i := f (x i)
  have hy : 0 < jointDegree y := (jointDegree_map f x).symm ▸ hx.2
  have := jointDegree_pos_iff.mp hx.2
  have := jointDegree_pos_iff.mp hy
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  have h : (jointField x).map g ≤ jointField y := (jointField_map g x).symm.le
  let i := (IntermediateField.inclusion h).comp ((jointField x).equivMap g).toAlgHom
  rw [projectiveHeight_joint hx.1, projectiveHeight_joint (show (Set.range y).Finite
    from finiteRange_map hx.1 f)]
  exact Place.normalized_logHeight_comp i.toRingHom (finiteRange_jointRep hx.1)
lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl
lemma height_map (f : F) (a : K) : height (f a) = height a :=
  affineHeight_map f (fun _ : Unit ↦ a)
end
section
variable [NumberField K] {x : ι → K}
lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm
lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)
lemma height_eq (a : K) : height a = Height.logHeight₁ a / Module.finrank ℚ K := by
  let e : Option Unit ≃ Fin 2 :=
    ⟨fun o ↦ o.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_|_) <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  rw [height, affineHeight_eq Set.finite_range_const, Height.logHeight₁_eq_logHeight,
    ← Height.logHeight_comp_equiv e]
  exact congrArg (fun x : Option Unit → K ↦ Height.logHeight x / Module.finrank ℚ K)
    (funext (by rintro (_|_) <;> rfl))
end
variable [CharZero K]
namespace Emb
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
lemma light_logs (hx : (Set.range x).Finite) : light (fun v ↦ v.logs x) := by
  have := numberField_jointField hx
  rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
  unfold logs
  exact light_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma light_logsAff (hx : (Set.range x).Finite) : light (fun v ↦ v.logsAff x) :=
  light_logs (finiteRange_option hx 1)
lemma mean_logs (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logs x) = projectiveHeight x := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  conv_lhs =>
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl]
    unfold logs
  exact mean_log_abvMax (algebraMap (jointField x) K) (finiteRange_jointRep hx)
lemma mean_logsAff (hx : (Set.range x).Finite) :
    mean K (fun v ↦ v.logsAff x) = affineHeight x :=
  mean_logs (finiteRange_option hx 1)
lemma projectiveHeight_le (hx : (Set.range x).Finite) (hne : x ≠ 0)
    {f : Emb K → ℝ} (hf : light f)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    projectiveHeight x ≤ mean K f := by
  rw [← mean_logs hx]
  exact mean_mono (light_logs hx) hf fun v ↦ v.logs_le hne (h v)
lemma affineHeight_le (hx : (Set.range x).Finite)
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ mean K f := by
  rw [← mean_logsAff hx]
  exact mean_mono (light_logsAff hx) hf fun v ↦ v.logsAff_le (hn v) (h v)
private lemma nonneg (hx : (Set.range x).Finite) : 0 ≤ projectiveHeight x := by
  rw [← mean_logs hx]
  by_cases h : x = 0
  · subst x
    simp
    exact (map_zero (mean K)).ge
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← product_formula (x i)]
    refine mean_mono (light_log _) (light_logs hx) fun v ↦ ?_
    exact (log_le_iff_le_exp (v.abv.pos hi)).mpr (v.abv_le_exp_logs hx i)
end Emb
lemma projectiveHeight_nonneg (x : ι → K) : 0 ≤ projectiveHeight x := by
  by_cases hx : (Set.range x).Finite ∧ 0 < jointDegree x
  · have := jointDegree_pos_iff.mp hx.2
    rw [show x = (fun i ↦ algebraMap (jointField x) K (jointRep x i)) from rfl,
      projectiveHeight_map]
    exact Emb.nonneg (finiteRange_jointRep hx.1)
  · exact (projectiveHeight_junk hx).ge
lemma affineHeight_nonneg (x : ι → K) : 0 ≤ affineHeight x := projectiveHeight_nonneg _
lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _
lemma Emb.affineHeight_le' [Algebra.IsAlgebraic ℚ K] {x : ι → K}
    {f : Emb K → ℝ} (hf : Emb.light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ Emb.mean K f := by
  by_cases hx : (Set.range x).Finite
  · exact Emb.affineHeight_le hx hf hn h
  · rw [affineHeight, projectiveHeight_junk]
    · exact Emb.mean_nonneg hf hn
    · rw [Option.range_elim]
      exact fun h' ↦ hx (h'.1.subset (Set.subset_insert _ _))
variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}
private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')
lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h
lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()
lemma norm_map_le (f : K →+* ℂ) (a : K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none, f⟩ a
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real NumberField
variable {ι : Type*}
private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]
variable (K : Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _
theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]
theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dif_pos ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]
theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)
@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)
@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero
section Reindex
variable {x : ι → K} {y : κ → K}
lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j
lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h
lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]
lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)
lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]
lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]
lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a
@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)
@[simp] lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)
end Reindex
section Scaling
variable {x : ι → K}
end Scaling
section Powers
@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]
end Powers
namespace Emb
structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a
namespace Budget
variable {f g : Emb K → ℝ} {a b : ℝ}
lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩
lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩
lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩
lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩
lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost
end Budget
lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩
lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩
end Emb
section Arithmetic
variable {x y : ι → K}
lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
end Arithmetic
section
variable (v : Emb K)
end
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
namespace OAI.NumberTheory.Transcendence
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end
section
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace OAI.NumberTheory.Transcendence
section Krull
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
theorem eventually_krull_apply_eq {x : E} (hx : IsAlgebraic F x)
    (g : Gal(E/F)) : ∀ᶠ h : Gal(E/F) in 𝓝 g, h x = g x := by
  let L := adjoin F {x}
  have : FiniteDimensional F L := adjoin.finiteDimensional hx.isIntegral
  have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_id'.const_mul g⁻¹).tendsto g
  filter_upwards [ht.eventually (L.fixingSubgroup_isOpen.mem_nhds (L.fixingSubgroup.one_mem))]
    with h hh
  have hfix : g.symm (h x) = x :=
    (L.mem_fixingSubgroup_iff _).mp hh x (mem_adjoin_simple_self F x)
  exact g.symm.injective (by rw [hfix, g.symm_apply_apply])
theorem tendsto_krull_iff {X : Type*} {l : Filter X}
    {f : X → Gal(E/F)} {g : Gal(E/F)} :
    Tendsto f l (𝓝 g) ↔
    ∀ x : E, IsAlgebraic F x → ∀ᶠ i in l, f i x = g x := by
  refine ⟨fun h _ hx => h.eventually (eventually_krull_apply_eq hx g), fun h => ?_⟩
  suffices ht : Tendsto (fun i => g⁻¹ * f i) l (𝓝 1) by
    simpa using ht.const_mul g
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).mp hs
  let b := Module.finBasis F L
  have hb : ∀ᶠ i in l, ∀ j, f i (b j) = g (b j) := by
    refine eventually_all.mpr fun j => h _ ?_
    exact (Algebra.IsAlgebraic.isAlgebraic (b j)).algHom L.val
  change ∀ᶠ i in l, g⁻¹ * f i ∈ s
  filter_upwards [hb] with i hi
  apply hs
  refine (L.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
  have hfg : ((f i).toAlgHom.comp L.val).toLinearMap = (g.toAlgHom.comp L.val).toLinearMap :=
    b.ext hi
  have hx' : f i x = g x := DFunLike.congr_fun hfg ⟨x, hx⟩
  change g.symm (f i x) = x
  rw [hx', g.symm_apply_apply]
theorem continuous_krull_iff {X : Type*} [TopologicalSpace X]
    {f : X → Gal(E/F)} :
    Continuous f ↔
    ∀ x : E, IsAlgebraic F x → ∀ i, ∀ᶠ j in 𝓝 i, f j x = f i x := by
  rw [continuous_iff_continuousAt]
  simp only [ContinuousAt, tendsto_krull_iff]
  exact ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩
end Krull
abbrev GQ := Gal(qbar/ℚ)
def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
variable (K : IntermediateField ℚ ℂ)
def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]
@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  have h := qPart_map ⊥
  erw [IntermediateField.map_bot] at h
  exact h
@[simp]
theorem GK_bot : GK ⊥ = ⊤ := by simp [GK]
@[simp]
theorem qPart_qbar : qPart qbar = ⊤ := by
  exact top_unique (fun x _ => x.prop)
@[simp]
theorem GK_qbar : GK qbar = ⊥ := by simp [GK]
section Instances
variable {L M : Type*} [Field L] [CharZero L] [Field M] [CharZero M]
  (S T : IntermediateField ℚ L) [NumberField S] [NumberField T]
instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
variable (L : IntermediateField ℚ ℂ) [NumberField L]
@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩
end Finite
section Restrict
variable [NumberField K] [Normal ℚ K]
def restrictK : GQ →* Gal(K/ℚ) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom K
@[simp]
theorem inclQbar_restrictK (g : GQ) (x : K) :
    inclQbar K (restrictK K g x) = g (inclQbar K x) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormal_commutes g K x
@[simp]
theorem coe_restrictK (g : GQ) (x : K) :
    (restrictK K g x : ℂ) = g (inclQbar K x) :=
  congrArg Subtype.val (inclQbar_restrictK K g x)
@[simp]
theorem ker_restrictK : (restrictK K).ker = GK K := by
  ext g
  rw [MonoidHom.mem_ker, mem_GK_iff_incl, AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK, (inclQbar_injective K).eq_iff]
  rfl
end Restrict
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open IntermediateField
variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}
def conjugateTuples (x : ι → K) : Set (ι → K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
def conjugateRanges (x : ι → K) : Set (Set K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))
lemma conjugateRanges_eq (x : ι → K) :
    conjugateRanges x = Set.range '' conjugateTuples x :=
  Set.range_comp Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
def allConjugates (x : ι → K) (p : Gal(K/ℚ) × ι) : K :=
  p.1 (x p.2)
lemma range_allConjugates (x : ι → K) :
    Set.range (allConjugates x) = ⋃₀ conjugateRanges x := by
  ext
  constructor
  · rintro ⟨⟨g, i⟩, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, i, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, i, rfl⟩
    exact ⟨(g, i), rfl⟩
lemma mem_fixingSubgroup_jointField (x : ι → K) (g : Gal(K/ℚ)) :
    g ∈ (jointField x).fixingSubgroup ↔ ∀ i, g (x i) = x i := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h i ↦ h _ (mem_jointField x i), fun h y hy ↦ ?_⟩
  have he : g.toAlgHom.comp (jointField x).val = (jointField x).val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    exact h i
  exact DFunLike.congr_fun he ⟨y, hy⟩
lemma fixingSubgroup_jointField (x : ι → K) :
    (jointField x).fixingSubgroup = MulAction.stabilizer Gal(K/ℚ) x := by
  ext
  rw [mem_fixingSubgroup_jointField, MulAction.mem_stabilizer_iff, funext_iff]
  rfl
open scoped Pointwise in
lemma ncard_conjugateRanges_le (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) :
    (conjugateRanges x).ncard ≤ H.index := by
  have horb : conjugateRanges x = MulAction.orbit Gal(K/ℚ) (Set.range x) := by
    apply congrArg Set.range
    exact funext fun g ↦ Set.range_comp g x
  rw [horb, ← MulAction.index_stabilizer]
  apply Subgroup.index_antitone
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  show (g : Gal(K/ℚ)) '' Set.range x = _
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h g hg i
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, h _ (H.inv_mem hg) i, g.apply_symm_apply _⟩
variable [Normal ℚ K]
lemma ncard_conjugateTuples (x : ι → K) :
    (conjugateTuples x).ncard = jointDegree x := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index, fixingSubgroup_jointField,
    MulAction.index_stabilizer]
  rfl
lemma finite_conjugateTuples (hx : (Set.range x).Finite) : (conjugateTuples x).Finite :=
  Set.finite_of_ncard_pos (by rw [ncard_conjugateTuples]; exact jointDegree_pos hx)
lemma finite_conjugateRanges (hx : (Set.range x).Finite) : (conjugateRanges x).Finite := by
  rw [conjugateRanges_eq]
  exact (finite_conjugateTuples hx).image _
lemma finiteRange_allConjugates (hx : (Set.range x).Finite) :
    (Set.range (allConjugates x)).Finite := by
  rw [range_allConjugates]
  refine (finite_conjugateRanges hx).sUnion ?_
  rintro _ ⟨g, rfl⟩
  exact finiteRange_map hx g
lemma affineHeight_allConjugates (hx : (Set.range x).Finite) :
    affineHeight (allConjugates x) ≤ (conjugateRanges x).ncard * affineHeight x := by
  classical
  let := (finite_conjugateRanges hx).fintype
  choose g hg using (fun s : conjugateRanges x ↦
    show ∃ g : Gal(K/ℚ), Set.range (fun i ↦ g (x i)) = s.val from s.property)
  calc
    _ ≤ ∑ s, affineHeight (fun i ↦ g s (x i)) := by
      refine affineHeight_le_sum_of_cover (fun s _ ↦ finiteRange_map hx (g s)) ?_
      rintro ⟨f, i⟩
      refine ⟨⟨_, f, rfl⟩, Finset.mem_univ _, ?_⟩
      rw [hg]
      exact ⟨i, rfl⟩
    _ = _ := by simp [affineHeight_map]
namespace Emb
lemma exists_comap_eq (v w : Emb K) (h : v.base = w.base) :
    ∃ g : Gal(K/ℚ), v.comap (g : K →+* K) = w := by
  rcases v with ⟨p, κ⟩
  rcases w with ⟨q, σ⟩
  change p = q at h
  subst q
  let := κ.toAlgebra
  exact ⟨σ.toRatAlgHom.restrictNormal' K, congrArg (mk p)
    (RingHom.ext (σ.toRatAlgHom.restrictNormal_commutes K))⟩
lemma logsAff_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) :
    v.logsAff x ≤ (conjugateRanges x).ncard * affineHeight x := by
  have hf := finiteRange_allConjugates hx
  have h (w : Emb K) (hw : w.base = v.base) : v.logsAff x ≤ w.logsAff (allConjugates x) := by
    obtain ⟨g, rfl⟩ := exists_comap_eq w v hw
    exact logsAff_le _ (w.logsAff_nonneg hf) fun i ↦ w.abv_le_exp_logsAff hf (g, i)
  refine le_trans ?_ (affineHeight_allConjugates hx)
  rw [← mean_logsAff hf]
  refine le_trans ?_ (contribution_le_mean v.base (light_logsAff hf)
    (fun w ↦ w.logsAff_nonneg hf))
  obtain ⟨b, hb⟩ := (light_logsAff hf).bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (fun σ ↦ ⟨h ⟨_, σ⟩ rfl,
    (le_abs_self _).trans (hb ⟨_, σ⟩)⟩)).1
lemma abv_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp ((conjugateRanges x).ncard * affineHeight x) :=
  (v.abv_le_exp_logsAff hx i).trans (Real.exp_le_exp.mpr (v.logsAff_le_conjugateRanges hx))
end Emb
lemma Emb.abv_le_index (v : Emb K) (hx : (Set.range x).Finite)
    (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (H.index * affineHeight x) :=
  (v.abv_le_conjugateRanges hx i).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_conjugateRanges_le H h))
      (affineHeight_nonneg _)))
section Complex
end Complex
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  abv : P → AbsoluteValue K ℝ
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  mean : (P → ℝ) → ℝ
  light : (P → ℝ) → Prop
export System (abv IsArch mean)
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
abbrev Light (f : P → ℝ) : Prop := System.light f
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f
structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g
structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x
structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x
def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)
variable {ι : Type*}
def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a
def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)
def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)
def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})
def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)
def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
instance : System (Emb K) K where
  abv := Emb.abv
  IsArch v := v.base = none
  nonarch := Emb.isNonarchimedean
  mean := Emb.mean K
  light := Emb.light
@[simp] theorem abv_emb (v : Emb K) : abv v = v.abv := rfl
@[simp] theorem isArch_emb (v : Emb K) : IsArch v ↔ v.base = none := Iff.rfl
@[simp] theorem arch_emb (v : Emb K) (c : ℝ) : arch v c = v.arch c := by
  simp [arch, Emb.arch]
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι : Type*}
instance : Laws (Emb K) where
  light_arch c := by simp only [arch_emb]; exact Emb.light_arch c
  light_log := Emb.light_log
  light_of_le hg := Emb.light.mono hg
  light_add hf hg := Emb.light.add hf hg
  light_mul c _ hf := Emb.light.const_mul hf c
  mean_arch c := by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula := Emb.product_formula
  mean_mono hf hg := Emb.mean_mono hf hg
  mean_add _ _ := Emb.mean_add ..
  mean_mul _ _ _ := Emb.mean_const_mul ..
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}
lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := if_pos h
lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := if_neg h
@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]
lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)
export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)
section
variable [Laws P] {f g : P → ℝ}
lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)
lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h
lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg
lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf
lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩
lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)
lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)
lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf
end
structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m
theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩
section
variable [Laws P] {f g : P → ℝ} {a b : ℝ}
theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h
theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩
theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩
theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩
theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩
theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩
theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light
lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v
variable {v : P}
namespace IsSeminorm
variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg
theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0
theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x
theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _
theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc
theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)
theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h
theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)
end IsSeminorm
theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc
theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)
end IsGauge
namespace Good
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩
theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x
theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx
theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero
theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)
theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective
variable [Laws P]
theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x
theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean
theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)
theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)
theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i
theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)
theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩
theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩
theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)
theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc
theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _
theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies
theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies
@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x
theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i
theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h
theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f
theorem isGauge_test [Finite ι] (v : P) {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : IsGauge v (test v f) :=
  (isGauge_sup v).comp hf
theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf
theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]
theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)
theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))
theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)
theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord
theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}
def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)
@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl
theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]
section
variable {L : Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]
theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl
private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α : AbsoluteValue L ℝ}
theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1
theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))
end
theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h
theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}
theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H
end
section
variable {g : V → ℝ}
theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a
theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)
theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H
@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩
theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a
theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..
theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)
end IsGauge
end
section
variable (v : P) (g : V → ℝ) (h : W → ℝ)
theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring
variable [Fintype κ] [DecidableEq κ]
theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp
theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)
end
theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)
section
variable {g h : V → ℝ}
lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf
end IsGauge
end
namespace Good
variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg
theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b
theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dif_pos this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]
theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩
variable [FiniteDimensional K V]
theorem cost_le_add (hh : Good h) {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v x ≤ exp (E v) * h v x) : cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)
end Good
theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]
theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]
theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring
theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl
theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)
theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h
omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P := P) (ι := ι)) ≤ 0 := by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero
omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P := P) (ι := ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup
open Function (update)
theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]
theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩
theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e
def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem auerbach {b a : Basis ι K V} {ε : ℝ}
    (h : frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε := by
  intro x i
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  by_cases hd : a.repr x i = 0
  · rw [hd, map_zero, zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a', -, e⟩ := frame_update v g b a hd
  have h' := hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp, exp_add, exp_add, exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)), exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'
theorem exists_auerbach [FiniteDimensional K V] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin (finrank K V)) K V, Auerbach v g a ε := by
  obtain ⟨a, ha⟩ := exists_frame v g (Module.finBasis K V) hε
  exact ⟨a, hg.auerbach ha⟩
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl
end IsGauge
omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g : V → ℝ} {a : Basis ι K V} {ε : ℝ}
    (h : Auerbach v g a ε) (hg : IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x := by
  rw [exp_sub, exp_log (hg.pos (a.ne_zero _)), div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
open scoped TensorProduct in
private theorem z7TensorInd41 {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}
open Function (Surjective)
section
variable {p : V →ₗ[K] W} {g : V → ℝ}
theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)
namespace IsSeminorm
variable (hg : IsSeminorm v g)
include hg
theorem quotient_le (p : V →ₗ[K] W) (x) : quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩
theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))
end IsSeminorm
theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x
theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩
theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x
end
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
end IsGauge
section
variable {g : V → ℝ} {h : W → ℝ}
private abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}
private lemma tensor_eq : tensor v g h = fun z => ⨆ r : Candidates v g h, r.val z := by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r, h₁, h₂, ha⟩; exact ⟨⟨r,h₁,h₂⟩, ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩, ha⟩; exact ⟨r,h₁,h₂,ha⟩
private lemma tensor_bdd (z : V ⊗[K] W) :
    BddAbove (Set.range (fun r : Candidates v g h => r.val z)) := by
  induction z using z7TensorInd41 with
  | tmul x y => exact ⟨g x * h y, by rintro _ ⟨r, rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
theorem isSeminorm_tensor (v : P) (g : V → ℝ) (h : W → ℝ) : IsSeminorm v (tensor v g h) := by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd
theorem tensor_nonneg (v : P) (g : V → ℝ) (h : W → ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _
namespace IsSeminorm
theorem tensor_tmul_le (hg : IsSeminorm v g) (hh : IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y := by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
theorem le_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    (hb : ∀ x y, r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z := by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩
theorem le_mul_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z := by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z using z7TensorInd41 with
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
theorem map_le_mul_tensor
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V ⊗[K] W →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z
variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
end IsSeminorm
variable {ι κ : Type*}
theorem tensor_repr_le (b : Basis ι K V) (c : Basis κ K W)
    {i : ι} {j : κ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, abv v (b.repr x i) ≤ C * g x)
    (hc : ∀ y, abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_comm (c.repr y j), map_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
end
theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) :
    Good (fun v => tensor v (g v) (h v)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨D, hD, hd⟩ := hg.lower_basis b
  obtain ⟨E, hE, he⟩ := hh.lower_basis c
  obtain ⟨B, hB, hb⟩ := hg.upper_finite b
  obtain ⟨F, hF, hf⟩ := hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i, j⟩
    rw [exp_add, Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i, j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z
def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]
@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]
theorem evalLeft_right (f : V →ₗ[K] K) (l : W →ₗ[K] K) (z : V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z) := by
  induction z using z7TensorInd41 with
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem sum_evalLeft {ι : Type*} [Fintype ι] (b : Basis ι K V) (z : V ⊗[K] W) :
    ∑ i, (b i ⊗ₜ evalLeft (b.coord i) z) = z := by
  induction z using z7TensorInd41 with
  | tmul =>
    simp only [evalLeft_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
theorem sum_evalRight {ι : Type*} [Fintype ι] (b : Basis ι K W) (z : V ⊗[K] W) :
    ∑ i, (evalRight (b.coord i) z ⊗ₜ b i) = z := by
  induction z using z7TensorInd41 with
  | tmul =>
    simp only [evalRight_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
variable {g : V → ℝ} {h : W → ℝ}
theorem IsSeminorm.evalRight_le (hg : IsSeminorm v g) (f : W →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z := by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul, hg.smul, mul_comm (g x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
theorem map_le_tensor_quotient
    (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p : V →ₗ[K] V'} {q : W →ₗ[K] W'}
    (hp : Surjective p) (hq : Surjective q)
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V' ⊗[K] W' →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z := by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'), ← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}
section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)
theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}
theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'
private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca
theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem cost_exact_le (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)
theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)
theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
variable {h : P → W → ℝ} {r : P → U → ℝ} {E F : P → ℝ}
theorem le_cost_exact_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, r v x ≤ exp (E v) * g v (i x))
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  have hf' (v) (z) : h v z ≤ exp (F v) * Gauge.quotient (g v) p z := by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip
theorem cost_exact_le_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v (i x) ≤ exp (E v) * r v x)
    (hf : ∀ v z, Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip
end Good
variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}
private lemma nonbot_map {p : W →ₗ[K] V} (hp : Injective p)
    {S : Submodule K W} (hS : S ≠ ⊥) : S.map p ≠ ⊥ := by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace Detect
variable (d : Detect g E)
include d
theorem comp {p : W →ₗ[K] V} (hp : Injective p) : Detect (fun v x => g v (p x)) E := by
  intro S hS
  obtain ⟨f, ⟨_, ⟨x,hx,rfl⟩, hf⟩, hb⟩ := d _ (nonbot_map hp hS)
  exact ⟨f.comp p, ⟨x,hx,hf⟩, fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
theorem submodule (S : Submodule K V) : Detect (fun v (x : S) => g v x) E :=
  d.comp S.subtype_injective
theorem neg_le_height [Laws P] (hg : Good g) (hE : Light E) {x : V} (hx : x ≠ 0) :
    - mean E ≤ height g x := by
  obtain ⟨f, ⟨y,hy,hyf⟩, hf⟩ := d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne : f x ≠ 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul, h, smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end Detect
namespace Detect
variable [FiniteDimensional K V]
theorem exists_line [Nontrivial V] (d : Detect g E) :
    ∃ S : Submodule K V, finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E := by
  let P' (S : Submodule K V) := ∀ T : Submodule K V, ¬ T ≤ S →
    ∃ f : V →ₗ[K] K, S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v, ∀ x ∈ T, abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S, ⟨hS, hP⟩, hmin⟩ := (measure (fun S : Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤, top_ne_bot, fun _ h => (h le_top).elim⟩
  refine ⟨S, le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS), ?_⟩
  · obtain ⟨f, ⟨x,hx,hxf⟩, hf⟩ := d S hS
    let R := S ⊓ LinearMap.ker f
    have hRS : R < S := lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot : R = ⊥ := by
      by_contra hn
      refine hmin R ⟨hn, ?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht : T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h), fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩ := hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin : Injective (f.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy' : y.val ∈ R := ⟨y.prop, hy⟩
      rw [hbot, Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn : ¬ T.comap S.mkQ ≤ S := by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      have hx : x ∈ LinearMap.ker S.mkQ := by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩ := hP _ hn
    refine ⟨S.liftQ f hS, ?_, ?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy
open scoped QuotientGroup
private theorem bound_aux [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E)
    (N : ℕ) (hN : finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g := by
  induction n : finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton, ← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩ := d.exists_line
    have hr := S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq := ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have hx' := (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he := hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx, hS, Nat.cast_one, one_mul] at he
    have hl := Real.log_le_log (by exact_mod_cast Module.finrank_pos (R := K) (M := V))
      (Nat.cast_le (α := ℝ) |>.mpr hN)
    rw [← n, ← hr, Nat.cast_add, Nat.cast_one]
    linear_combination hq + hx' + he + hl
theorem le_cost [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl
end Detect
lemma le_of_le_all_exp_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ε, 0 < ε → x ≤ exp ε * y) : x ≤ y := by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h' := h 1 one_pos
    rw [← e, mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl := le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g : V → ℝ} {h : W → ℝ} (hg : IsSeminorm v g) (hh : IsGauge v h)
    (f : V →ₗ[K] K) {C : ℝ} (hC : 0 ≤ C)
    (z : V ⊗[K] W) (hf : ∀ l : W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z) := by
  have h0 := mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply, evalLeft_right]
  have hi := hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi, mul_left_comm, mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb := hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub, exp_log hi, div_mul_eq_mul_div] at hb
theorem Detect.tensor [FiniteDimensional K W] (d : Detect g E) (d' : Detect h F)
    (hg : Good g) (hh : Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))) := by
  intro S hS
  let T := ⨆ l : W →ₗ[K] K, S.map (evalRight l)
  have hT' (l : W →ₗ[K] K) (z) (hz : z ∈ S) : evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l : W →ₗ[K] K) : evalRight l z = 0 := by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩ := d _ hT
  have hn : S.map (evalLeft f) ≠ ⊥ := by
    intro he
    have ht : T ≤ LinearMap.ker f := by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0 : evalLeft f z = 0 := by
        have : evalLeft f z ∈ S.map (evalLeft f) := ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker, ← evalLeft_right, h0, map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩ := d' _ hn
  refine ⟨l.comp (evalLeft f), ⟨z,hz,hzl⟩, fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy' := evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add, exp_add]
  ring
variable [Fintype ι] [DecidableEq ι]
def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t
theorem IsGauge.framed {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    Framed v g b (logDet v g b) := by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have : Nonempty (Basis ι K V) := ⟨b⟩
    exact ⟨b,0, isEmptyElim, fun _ => isEmptyElim, by simp [logDet, frameCost]⟩
  obtain ⟨a, ha⟩ := exists_frame v g b hε
  let c := (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn' := zero_lt_one.trans_le hn
  have hc0 := sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc : 0 ≤ c := div_nonneg hc0 hn'.le
  have hc' : c ≤ ε := (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a, fun i => log (g (a i)) - c, fun i => ?_, fun x i => ?_, ?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne', frameCost]
    ring
theorem IsGauge.logDet_of_framed {g : V → ℝ} (hg : IsGauge v g)
    {b : Basis ι K V} {t} (h : Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)) := by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩ := h ε hε
    have h' := hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩ := h ε hε
    have h' := le_logDet_of_repr (g := g) (v := v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he
theorem Good.cost_of_framed [Laws P] (hg : Good g) {b : Basis ι K V}
    {T : P → ℝ} {t} (hm : HasMean T t)
    (h : ∀ v, Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V) := by
  have h' v := (hg.isGauge v).logDet_of_framed (h v)
  have hc := hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
theorem det_tensorProduct (b a : Basis ι K V) (c d : Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl
theorem Framed.tensor {g : V → ℝ} {h : W → ℝ}
    {b : Basis ι K V} {c : Basis κ K W}
    {s t} (hs : Framed v g b s) (ht : Framed v h c t)
    (hg : IsSeminorm v g) (hh : IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t) := by
  intro ε hε
  obtain ⟨a, u, ha, hr, rfl⟩ := hs _ (half_pos hε)
  obtain ⟨d, w, hd, hd', rfl⟩ := ht _ (half_pos hε)
  refine ⟨a.tensorProduct d, fun i => u i.1 + w i.2, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring, exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring, exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct, map_mul, map_pow, map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow, log_pow, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : Good g) (hh : Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))
theorem det_pi_basis (b a : Basis ι K V) :
    (Pi.basis (fun _ : κ => b)).det (Pi.basis (fun _ : κ => a)) =
      b.det a ^ Fintype.card κ := by
  let e := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he : (Pi.basis (fun _ : κ => b)).toMatrix (Pi.basis (fun _ : κ => a)) =
      (Matrix.blockDiagonal (fun _ : κ => b.toMatrix a)).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l) : κ → V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Matrix.blockDiagonal_apply_eq, Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, map_zero, Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply, he, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, Basis.det_apply]
theorem Framed.copies {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _ : κ => b)) (Fintype.card κ * t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨Pi.basis (fun _ : κ => a), fun i => w i.2, fun i => ?_, fun x i => ?_, ?_⟩
  · rw [Pi.basis_apply, hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis, map_pow, log_pow, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]
omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.copies (ι := κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι := κ) (g v)) +
      finrank K (κ → V) * log (finrank K (κ → V)) := by
  let b := Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
open scoped TensorProduct in
private theorem z7TensorInd42 {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}
def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
  ∀ i, ∃ j, ∀ x, f x j = b.repr x i
variable [Fintype I] [DecidableEq I]
private theorem basis_exchange (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (i : I) (j : J) (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V,
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  let t (k : I) := (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k : I) := b k - t k • b i
  have ho (k) (hk : k ≠ i) (l) : b.repr (A l) k = b.repr (b l) k := by
    simp [A, Finsupp.single_apply, Ne.symm hk]
  have hd : b.det A = (f (b i) j)⁻¹ := by
    have hm : b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i) := by
      ext k l
      rw [Matrix.updateRow_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply, hm, ← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one, A, t]
    field_simp; ring
  obtain ⟨a, ha⟩ := exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a, ?_, ?_, by rw [ha, hd], fun k => by simp [ha, A, t]⟩
  · have he : (LinearMap.proj j).comp f = a.coord i := by
      apply a.ext
      intro k
      rw [Basis.coord_apply, Basis.repr_self_apply, ha]
      simp [A, t, div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he : b.coord k = a.coord k := by
      apply a.ext
      intro l
      rw [Basis.coord_apply, Basis.coord_apply, a.repr_self_apply, ha,
        ho _ hk, b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x
variable {f : V →ₗ[K] (J → K)} {b : Basis I K V}
theorem Pivot.exchange (hb : Pivot f b) {i : I} {j : J} (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V, Pivot f a ∧
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  obtain ⟨a, ha, ho, hm⟩ := basis_exchange b f i j h
  refine ⟨a, fun k => ?_, ha, ho, hm⟩
  by_cases hk : k = i
  · subst k; exact ⟨_, ha⟩
  · obtain ⟨l, hl⟩ := hb k
    exact ⟨l, fun x => (hl x).trans (ho k hk x)⟩
omit [DecidableEq I] in
theorem exists_pivot (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a := by
  suffices ∀ s : Finset I, ∃ a : Basis I K V, ∀ i ∈ s, ∃ j, ∀ x, f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b', hb⟩ := ih
    have : ∃ j, f (b' i) j ≠ 0 := by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j, h⟩ := this
    obtain ⟨a, ha, ho, -⟩ := basis_exchange b' f i j h
    refine ⟨a, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_, ha⟩
    obtain ⟨l, hl⟩ := hb k hk
    exact ⟨l, fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩
omit [DecidableEq I] in
theorem finite_pivot [Finite J] : Set.Finite {b : Basis I K V | Pivot f b} := by
  let T := {b : Basis I K V // Pivot f b}
  choose j hj using (fun b : T => b.property)
  have hin : Function.Injective j := by
    intro b c h
    have he (x) (i) : b.val.repr x i = c.val.repr x i := by rw [← hj, ← hj, h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply, he, c.val.repr_self_apply])
  exact Finite.of_injective _ hin
omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α : AbsoluteValue K ℝ)
    (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i j, α (f (a i) j) ≤ 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun a : Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a, ha, fun i j => ?_⟩
  by_cases h : f (a i) j = 0
  · rw [h, map_zero]; exact zero_le_one
  obtain ⟨c, hc, -, -, hd, -⟩ := ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c, hd, map_mul, map_inv₀, ← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)
theorem exists_retraction [Finite J] [DecidableEq J] (α : AbsoluteValue K ℝ)
    (f : V →ₗ[K] (J → K)) (hf : Function.Injective f) :
    ∃ p : (J → K) →ₗ[K] V, (∀ x, p (f x) = x) ∧
      (∀ j i, α (f (p (Pi.single j 1)) i) ≤ 1) ∧
      (∀ j i, α ((Pi.single j (1 : K) : J → K) i - f (p (Pi.single j 1)) i) ≤ 1) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_small α (Module.finBasis K V) hf
  choose j hj using ha
  have hin : Function.Injective j := by
    intro i k h
    by_contra hik
    have he := hj i (a i)
    rw [h, hj, Basis.repr_self_apply, Basis.repr_self_apply, if_neg hik, if_pos rfl] at he
    exact zero_ne_one he
  let p : (J → K) →ₗ[K] V := a.equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.proj (φ := fun _ => K) (j i)))
  have hp x i : a.repr (p x) i = x (j i) := by
    rw [← Basis.equivFun_apply]
    change a.equivFun (a.equivFun.symm (fun k => x (j k))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hr x : p (f x) = x := a.ext_elem (fun i => by rw [hp, hj])
  refine ⟨p, hr, ?_⟩
  rw [← forall_and]
  intro k
  rw [← forall_and]
  intro l
  by_cases h : k ∈ Set.range j
  · obtain ⟨i, rfl⟩ := h
    have he : p (Pi.single (j i) 1) = a i := by
      apply a.ext_elem
      intro m
      rw [hp, Basis.repr_self_apply]
      by_cases him : i = m
      · simp [him]
      rw [Pi.single_eq_of_ne (hin.ne (Ne.symm him)), if_neg him]
    rw [he]
    refine ⟨hs i l, ?_⟩
    by_cases hl : l = j i
    · rw [hl, Pi.single_eq_same, hj, Basis.repr_self_apply, if_pos rfl, sub_self, map_zero]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hl, zero_sub, α.map_neg]
      exact hs ..
  · have he : p (Pi.single k 1) = 0 := by
      apply a.ext_elem
      intro i
      rw [hp, Pi.single_eq_of_ne (show j i ≠ k from fun e => h ⟨i,e⟩)]
      simp
    rw [he, map_zero, Pi.zero_apply, map_zero, sub_zero]
    refine ⟨zero_le_one, ?_⟩
    by_cases hl : l = k
    · simp [hl]
    rw [Pi.single_eq_of_ne hl, map_zero]
    exact zero_le_one
omit [Fintype I] [DecidableEq I] in
theorem Pivot.le_test [Finite J] (hb : Pivot f b) (v : P) (x : V) (i) :
    abv v (b.repr x i) ≤ test v f x := by
  obtain ⟨j, hj⟩ := hb i
  rw [← hj]
  exact Gauge.le_test ..
omit [Fintype I] [DecidableEq I] in
theorem Pivot.injective (hb : Pivot f b) : Function.Injective f := by
  intro x y h
  apply b.ext_elem
  intro i
  obtain ⟨j, hj⟩ := hb i
  rw [← hj, ← hj, h]
variable [Finite J]
theorem Pivot.logDet_lower (hb : Pivot f b) (v : P) :
    0 ≤ logDet v (test v f) b + finrank K V * arch v (log (finrank K V)) := by
  have h := le_logDet_of_repr_const (v := v) (g := test v f) b 0
    (fun x i => by rw [exp_zero, one_mul]; exact hb.le_test ..)
  linear_combination h
theorem Pivot.entry_le (hb : Pivot f b) (v : P) (i j) :
    abv v (f (b i) j) ≤
      exp (logDet v (test v f) b + finrank K V * arch v (log (finrank K V))) := by
  by_cases h : f (b i) j = 0
  · rw [h, map_zero]; exact (exp_pos _).le
  obtain ⟨c, hc, -, -, hd, -⟩ := hb.exchange h
  have h' := hc.logDet_lower v
  rw [(isGauge_test v hb.injective).logDet_change b c, hd, map_inv₀, log_inv] at h'
  rw [← log_le_iff_le_exp ((abv v).pos h)]
  linear_combination h'
omit [DecidableEq I] in
theorem exists_pivot_unit (v : P) (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i, test v f (a i) ≤ 1 := by
  obtain ⟨a, ha, hs⟩ := exists_pivot_small (abv v) b hf
  exact ⟨a, ha, fun i => test_le zero_le_one (hs i)⟩
omit [DecidableEq I] in
theorem Pivot.exists_height_bound [Laws P] (hb : Pivot f b) :
    ∃ E : P → ℝ,
      HasMean E (cost (fun v : P => test v f) + finrank K V * log (finrank K V)) ∧
      (∀ v, 0 ≤ E v) ∧ ∀ v i j, abv v (f (b i) j) ≤ exp (E v) := by
  exact ⟨_, ((good_test hb.injective).hasMean_logDet b).add
    ((hasMean_arch _).const_mul _), hb.logDet_lower, hb.entry_le⟩
theorem tensor_test_le (hf : Function.Injective f) {v : P} {h : W → ℝ}
    (hh : IsSeminorm v h) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ j, h (evalLeft ((LinearMap.proj j).comp f) z) ≤ C) :
    tensor v (test v f) h z ≤ exp (arch v (log (finrank K V))) * C := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_unit v (Module.finBasis K V) hf
  conv_lhs => rw [← sum_evalLeft a z]
  conv_rhs => rw [Module.finrank_eq_card_basis a]
  apply (isSeminorm_tensor ..).sum_bound' hC
  intro i
  refine ((isSeminorm_test v f).tensor_tmul_le hh ..).trans ?_
  obtain ⟨j, hj⟩ := ha i
  rw [← show (LinearMap.proj j).comp f = a.coord i from LinearMap.ext hj]
  exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)
variable {L : Type*} [Finite L]
theorem tensor_test_test_le (hf : Function.Injective f) (g : W →ₗ[K] (L → K))
    (t : J → L → V ⊗[K] W →ₗ[K] K)
    (ht : ∀ j k x y, t j k (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C) (hz : ∀ j k, abv v (t j k z) ≤ C) :
    tensor v (test v f) (test v g) z ≤ exp (arch v (log (finrank K V))) * C := by
  refine tensor_test_le hf (isSeminorm_test ..) z hC (fun j => test_le hC fun k => ?_)
  have h (u : V ⊗[K] W) : g (evalLeft ((LinearMap.proj j).comp f) u) k = t j k u := by
    induction u using z7TensorInd42 with
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hz ..
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IsLocalRing
def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring
abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)
variable (p : ℕ) [Fact p.Prime]
abbrev Qpbar := PadicAlgCl p
section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)
scoped instance : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y
end IntermediateField
scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)
section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)
scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩
scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F
end IntermediateField
section Padic
variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]
scoped instance (priority := 100) [ProperSpace K] : FiniteDimensional ℚ_[p] K :=
  FiniteDimensional.of_locallyCompactSpace ℚ_[p]
include p in
theorem charZero : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
scoped instance (priority := 100) [NormedAlgebra K L] : IsScalarTower ℚ_[p] K L :=
  IsScalarTower.of_algebraMap_eq <| by
    let := charZero p K
    let := charZero p L
    exact fun x => congrFun ((Padic.denseRange_ratCast p).equalizer
      (continuous_algebraMap ℚ_[p] L)
      ((continuous_algebraMap K L).comp (continuous_algebraMap ℚ_[p] K))
      (funext fun y => by simp)) x
section Zp
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem norm_algebraMap_zp (x : ℤ_[p]) : ‖algebraMap ℤ_[p] K x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, norm_algebraMap']
  rfl
scoped instance (priority := 100) : IsBoundedSMul ℤ_[p] K :=
  IsBoundedSMul.of_norm_smul_le fun x y => by rw [Algebra.smul_def, norm_mul, norm_algebraMap_zp]
scoped instance (priority := 100) [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [NormedAlgebra K L] : IsScalarTower ℤ_[p] K L :=
  IsScalarTower.to₁₃₄ ℤ_[p] ℚ_[p] K L
end Zp
scoped instance : UniformContinuousConstSMul ℤ_[p] (Qpbar p) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _
scoped instance : IsScalarTower ℤ_[p] ℚ_[p] ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap (Qpbar p) ℂ_[p])
      (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qpbar p) x)
end Padic
section Inclusion
variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}
end Inclusion
variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]
@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop
theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop
theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _
theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le
theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]
theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit
theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩
theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm
theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]
variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp
variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall
instance [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe
instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)
section Proper
open scoped NormedField
variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
private theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2
instance : IsDiscreteValuationRing (integers F) := (proper_arithmetic F).1
instance : Finite (res F) := (proper_arithmetic F).2
end Proper
section Algebras
variable [NormedAlgebra K L]
theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']
instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)
@[simp]
theorem coe_algebraMap_integers (x : integers K) :
    (algebraMap (integers K) (integers L) x : L) = algebraMap K L x := rfl
@[simp]
theorem coe_smul_integers (x : integers K) (y : integers L) :
    (↑(x • y) : L) = (x : K) • (y : L) := rfl
theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)
instance : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩
instance : IsBoundedSMul (integers K) (integers L) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) (y : L)
instance : IsBoundedSMul (integers K) L :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : K) y
instance : Module.IsTorsionFree (integers K) (integers L) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]
instance : IsScalarTower (integers K) (integers L) M :=
  IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply K L M (x : K)
instance : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))
end Algebras
section Padic
variable [NormedAlgebra ℚ_[p] K]
def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]
@[simp] theorem coe_equivZp (x : ℤ_[p]) :
    (equivZp p x : ℚ_[p]) = x := rfl
@[simp] theorem coe_equivZp_symm (x : integers ℚ_[p]) :
    ((equivZp p).symm x : ℚ_[p]) = x := rfl
instance : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom
@[simp] theorem coe_algebraMap_zp_integers (x : ℤ_[p]) :
    (algebraMap ℤ_[p] (integers K) x : K) = algebraMap ℚ_[p] K x := rfl
@[simp] theorem coe_smul_zp_integers (x : ℤ_[p]) (y : integers K) :
    (↑(x • y) : K) = (x : ℚ_[p]) • (y : K) := rfl
theorem norm_algebraMap_zp_integers (x : ℤ_[p]) :
    ‖algebraMap ℤ_[p] (integers K) x‖ = ‖x‖ := norm_algebraMap' K (x : ℚ_[p])
instance : IsLocalHom (algebraMap ℤ_[p] (integers K)) :=
  ⟨fun _ h => PadicInt.isUnit_iff.mpr
    ((norm_algebraMap_zp_integers _ _).symm.trans (isUnit_iff_norm.mp h))⟩
instance : IsBoundedSMul ℤ_[p] (integers K) :=
  IsBoundedSMul.of_norm_smul_le fun x y => norm_smul_le (x : ℚ_[p]) (y : K)
instance : Module.IsTorsionFree ℤ_[p] (integers K) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h =>
    Subtype.ext ((algebraMap ℚ_[p] K).injective (congrArg Subtype.val h))
variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]
instance : IsScalarTower ℤ_[p] (integers K) (integers L) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    IsScalarTower ℤ_[p] (integers K) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L x).trans
      (IsScalarTower.algebraMap_apply ℚ_[p] K L (x : ℚ_[p]))
def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField
@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
scoped instance : CharP (ResidueField ℤ_[p]) p :=
  CharP.of_ringHom_of_ne_zero PadicInt.residueField.symm.toRingHom p
    (Fact.out : p.Prime).ne_zero
variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K
variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K
variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)
variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K
instance : CharP (res ℚ_[p]) p := charP_res p _
instance : CharP (res (Qpbar p)) p := charP_res p _
instance : CharP (res ℂ_[p]) p := charP_res p _
instance (F : IntermediateField ℚ_[p] K) : CharP (res F) p := charP_res p _
end Padic
def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)
@[simp]
theorem coe_mapInt (f : K →+* L) (hf : Isometry f) (x : integers K) :
    (mapInt f hf x : L) = f x := rfl
instance (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)
def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)
@[simp]
theorem mapRes_residue (f : K →+* L) (hf : Isometry f) (x : integers K) :
    mapRes f hf (residue _ x) = residue _ (mapInt f hf x) := rfl
@[simp]
theorem mapRes_id :
    mapRes (RingHom.id K) isometry_id = RingHom.id (res K) :=
  ResidueField.map_id
section
variable (K L) [NormedAlgebra K L]
theorem mapInt_algebraMap :
    mapInt (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (integers K) (integers L) := rfl
theorem mapRes_algebraMap :
    mapRes (algebraMap K L) (algebraMap_isometry K L) =
      algebraMap (res K) (res L) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [mapRes_residue, ResidueField.algebraMap_residue, mapInt_algebraMap]
end
scoped instance (priority := 2000) : SMul ℚ ℂ_[p] :=
  DivisionRing.toRatAlgebra.toSMul
open scoped NNRat in
scoped instance (priority := 2000) : SMul ℚ≥0 ℂ_[p] :=
  DivisionSemiring.toNNRatAlgebra.toSMul
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
abbrev GQp := Gal(Qpbar p/ℚ_[p])
section Spectral
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [NormedField M] [NormedAlgebra K M]
theorem norm_eq_spectralNorm {x : L} (hx : IsAlgebraic K x) :
    ‖x‖ = spectralNorm K L x := by
  let E := IntermediateField.adjoin K {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  exact (NormedAlgebra.norm_eq_spectralNorm K y).trans (spectralNorm.eq_of_tower y)
theorem norm_algHom_of_isAlgebraic (f : L →ₐ[K] M) {x : L} (hx : IsAlgebraic K x) :
    ‖f x‖ = ‖x‖ := by
  rw [norm_eq_spectralNorm hx, norm_eq_spectralNorm (hx.algHom f)]
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq f f.injective]
theorem isometry_algHom [Algebra.IsAlgebraic K L] (f : L →ₐ[K] M) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f fun x =>
    norm_algHom_of_isAlgebraic f (Algebra.IsAlgebraic.isAlgebraic x)
scoped instance [Algebra.IsAlgebraic K L] : IsIsometricSMul Gal(L/K) L :=
  ⟨fun g => isometry_algHom g.toAlgHom⟩
end Spectral
section Completion
open UniformSpace Completion
theorem continuousSMul_of_denseRange {G X I : Type*} [TopologicalSpace G]
    [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    {f : I → X} (hd : DenseRange f)
    (hc : ∀ i, Continuous (fun g : G => g • f i)) :
    ContinuousSMul G X := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := hd.exists_dist_lt x.2 (show 0 < ε / 3 by positivity)
  filter_upwards [
    Metric.tendsto_nhds.mp (((hc i).comp continuous_fst).tendsto x) (ε / 3) (by positivity),
    (continuous_snd.tendsto x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))]
    with y hy hy'
  apply (dist_triangle4 _ (y.1 • f i) (x.1 • f i) _).trans_lt
  rw [(isometry_smul X y.1).dist_eq, (isometry_smul X x.1).dist_eq, dist_comm (f i)]
  exact (add_lt_add (add_lt_add hy' hy) hi).trans_le (by linarith)
variable (G X : Type*)
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X] :
    IsIsometricSMul G (Completion X) :=
  ⟨fun g => (isometry_smul X g).completion_map⟩
scoped instance [PseudoMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    [TopologicalSpace G] [ContinuousSMul G X] : ContinuousSMul G (Completion X) := by
  refine continuousSMul_of_denseRange denseRange_coe fun x => ?_
  let : UniformContinuousConstSMul G X :=
    ⟨fun g => (isometry_smul X g).uniformContinuous⟩
  simp_rw [← coe_smul]
  exact (continuous_coe X).comp (continuous_id'.smul continuous_const)
scoped instance [Monoid G] [NormedRing X] [MulSemiringAction G X]
    [UniformContinuousConstSMul G X] :
    MulSemiringAction G (Completion X) where
  smul_one g := by rw [← coe_one, ← coe_smul, smul_one]
  smul_mul g x y := by
    refine induction_on₂ x y ?_ (fun x y => ?_)
    · exact isClosed_eq ((continuous_fst.mul continuous_snd).const_smul g)
        ((continuous_fst.const_smul g).mul (continuous_snd.const_smul g))
    rw [← coe_mul, ← coe_smul, smul_mul', coe_mul, coe_smul, coe_smul]
end Completion
section
variable (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
scoped instance : UniformContinuousConstSMul Gal(L/K) L :=
  ⟨fun g => (isometry_smul L g).uniformContinuous⟩
scoped instance : ContinuousSMul Gal(L/K) L :=
  continuousSMul_of_denseRange (f := id) (denseRange_id) fun x =>
    continuous_iff_continuousAt.mpr fun g =>
      tendsto_const_nhds.congr'
        (EventuallyEq.symm (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g))
theorem norm_gal_apply (g : Gal(L/K)) (x : L) : ‖g x‖ = ‖x‖ :=
  (isometry_smul L g).norm_map_of_map_zero (smul_zero g) x
end
variable {p}
@[simp]
theorem norm_gqp_apply (g : GQp p) (x : Qpbar p) : ‖g x‖ = ‖x‖ :=
  norm_gal_apply _ _ g x
@[simp]
theorem coe_gqp_apply (g : GQp p) (x : Qpbar p) :
    (g x : ℂ_[p]) = g • (x : ℂ_[p]) :=
  UniformSpace.Completion.coe_smul g x
@[simp]
theorem algebraMap_gqp_apply (g : GQp p) (x : Qpbar p) :
    algebraMap (Qpbar p) ℂ_[p] (g x) = g • algebraMap (Qpbar p) ℂ_[p] x :=
  coe_gqp_apply ..
scoped instance {G X : Type*} [Group G] [PseudoEMetricSpace X] [SMul G X] [IsIsometricSMul G X]
    (H : Subgroup G) : IsIsometricSMul H X :=
  ⟨fun g => isometry_smul X (g : G)⟩
section Integers
variable {G K : Type*} [Group G] [NormedField K] [IsUltrametricDist K]
  [MulSemiringAction G K] [IsIsometricSMul G K]
scoped instance : MulSemiringAction G (integers K) where
  smul g x := ⟨g • x.1,
    ((isometry_smul K g).norm_map_of_map_zero (smul_zero g) x.val).le.trans (norm_coe_le_one x)⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val)
scoped instance : IsIsometricSMul G (integers K) :=
  ⟨fun g x y => isometry_smul K g x.val y.val⟩
scoped instance [TopologicalSpace G] [ContinuousSMul G K] : ContinuousSMul G (integers K) :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := integers K) continuous_id (fun {_ _} => rfl)
scoped instance {R : Type*} [NormedField R] [IsUltrametricDist R] [NormedAlgebra R K]
    [SMulCommClass G R K] : SMulCommClass G (integers R) (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g r.val x.val)⟩
scoped instance [NormedAlgebra ℚ_[p] K] [SMulCommClass G ℚ_[p] K] :
    SMulCommClass G ℤ_[p] (integers K) :=
  ⟨fun g r x => Subtype.ext (smul_comm g (r : ℚ_[p]) x.val)⟩
theorem eventually_smul_res [TopologicalSpace G] [ContinuousSMul G K] (g : G) (x : res K) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  filter_upwards [
    Metric.tendsto_nhds.mp ((continuous_id.smul (continuous_const (y := x))).tendsto g) 1
      zero_lt_one]
    with h hh
  rw [← ResidueField.residue_smul, ← ResidueField.residue_smul, residue_eq_iff_norm,
    ← dist_eq_norm]
  exact hh
end Integers
variable (p) in
def inertia : Subgroup (GQp p) :=
  (MulAction.toPermHom (GQp p) (res (Qpbar p))).ker
theorem mem_inertia {g : GQp p} :
    g ∈ inertia p ↔ ∀ x : res (Qpbar p), g • x = x := by
  rw [inertia, MonoidHom.mem_ker, Equiv.ext_iff]
  rfl
instance : (inertia p).Normal := by unfold inertia; infer_instance
def IsGeoFrob (g : GQp p) (q : ℕ) : Prop :=
  ∀ x : Qpbar p, ‖x‖ ≤ 1 → ‖g x ^ q - x‖ < 1
variable {g h : GQp p} {q r : ℕ}
theorem isGeoFrob_iff_res :
    IsGeoFrob g q ↔ ∀ x : res (Qpbar p), (g • x) ^ q = x := by
  rw [residue_surjective.forall]
  simp_rw [← ResidueField.residue_smul, ← map_pow, residue_eq_iff_norm]
  exact ⟨fun h x => h x x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem isGeoFrob_one : IsGeoFrob g 1 ↔ g ∈ inertia p := by
  simp [isGeoFrob_iff_res, mem_inertia]
theorem isClosed_setOf_isGeoFrob (p : ℕ) [Fact p.Prime] (q : ℕ) :
    IsClosed {g : GQp p | IsGeoFrob g q} := by
  refine isClosed_iff_frequently.mpr fun g hg => isGeoFrob_iff_res.mpr fun x => ?_
  obtain ⟨h, hh, he⟩ := (hg.and_eventually (eventually_smul_res g x)).exists
  rw [← he]
  exact isGeoFrob_iff_res.mp hh x
variable (p) in
theorem isClosed_inertia : IsClosed (inertia p : Set (GQp p)) := by
  simpa using isClosed_setOf_isGeoFrob p 1
namespace IsGeoFrob
end IsGeoFrob
section Completed
variable (F : IntermediateField ℚ_[p] (Qpbar p))
def completed : IntermediateField ℚ_[p] ℂ_[p] :=
  let S := (IsScalarTower.toAlgHom ℚ_[p] F ℂ_[p]).fieldRange
  let T := S.toSubfield.topologicalClosure
  { T with
    algebraMap_mem' := fun x => S.toSubfield.le_topologicalClosure (S.algebraMap_mem x)
    inv_mem' := fun _ hx => T.inv_mem hx }
theorem coe_completed :
    (completed F : Set ℂ_[p]) = closure (Set.range (algebraMap F ℂ_[p])) := rfl
theorem algebraMap_mem_completed (x : F) : algebraMap F ℂ_[p] x ∈ completed F :=
  subset_closure (Set.mem_range_self x)
theorem isClosed_completed : IsClosed (completed F : Set ℂ_[p]) := by
  rw [coe_completed]
  exact isClosed_closure
instance : CompleteSpace (completed F) :=
  letI := isClosed_completed F
  IsClosed.completeSpace_coe
scoped instance : NormedAlgebra F (completed F) where
  algebraMap := (algebraMap F ℂ_[p]).codRestrict (completed F) (algebraMap_mem_completed F)
  smul x y := ⟨x • y.1, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_completed F x) y.prop⟩
  smul_def' x y := Subtype.ext (Algebra.smul_def x y.1)
  commutes' _ _ := mul_comm ..
  norm_smul_le x y := norm_smul_le x y.1
scoped instance : IsScalarTower F (completed F) ℂ_[p] :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
@[simp]
theorem coe_algebraMap_completed (x : F) :
    (algebraMap F (completed F) x : ℂ_[p]) = algebraMap F ℂ_[p] x := rfl
theorem denseRange_completed : DenseRange (algebraMap F (completed F)) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.prop
end Completed
section Action
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [MulSemiringAction (GQp p) L] (F : IntermediateField ℚ_[p] L)
  [IsInvariantSubfield (GQp p) F.toSubfield]
scoped instance : MulSemiringAction (GQp p) F :=
  IsInvariantSubfield.toMulSemiringAction (GQp p) F.toSubfield
scoped instance [IsIsometricSMul (GQp p) L] : IsIsometricSMul (GQp p) F :=
  ⟨fun g x y => isometry_smul L g x.1 y.1⟩
scoped instance [ContinuousSMul (GQp p) L] : ContinuousSMul (GQp p) F :=
  Topology.IsInducing.subtypeVal.continuousSMul (Y := F) continuous_id (fun {_ _} => rfl)
scoped instance [SMulCommClass (GQp p) ℚ_[p] L] : SMulCommClass (GQp p) ℚ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
scoped instance [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L]
    [SMulCommClass (GQp p) ℤ_[p] L] : SMulCommClass (GQp p) ℤ_[p] F :=
  ⟨fun g r x => Subtype.ext (smul_comm g r x.1)⟩
end Action
section
variable (F : IntermediateField ℚ_[p] (Qpbar p))
scoped instance [Normal ℚ_[p] F] : IsInvariantSubfield (GQp p) F.toSubfield where
  smul_mem g x hx := by
    change g (algebraMap F (Qpbar p) ⟨x, hx⟩) ∈ F
    rw [← AlgEquiv.restrictNormal_commutes]
    exact Subtype.property _
variable [IsInvariantSubfield (GQp p) F.toSubfield]
theorem algebraMap_cp_smul (x : F) (g : GQp p) :
    algebraMap F ℂ_[p] (g • x) = g • algebraMap F ℂ_[p] x :=
  algebraMap_gqp_apply g x
scoped instance : IsInvariantSubfield (GQp p) (completed F).toSubfield where
  smul_mem g := by
    have h : Set.MapsTo (g • ·) (Set.range (algebraMap F ℂ_[p])) (Set.range (algebraMap F ℂ_[p])) :=
      by rintro _ ⟨x, rfl⟩; exact ⟨g • x, algebraMap_cp_smul F x g⟩
    exact h.closure (continuous_const_smul g)
end
open IntermediateField
variable (p)
def unram : IntermediateField ℚ_[p] (Qpbar p) :=
  fixedField (inertia p)
@[simp]
theorem fixingSubgroup_unram : (unram p).fixingSubgroup = inertia p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_inertia p⟩
instance : IsGalois ℚ_[p] (unram p) :=
  (InfiniteGalois.normal_iff_isGalois _).mp (by rw [fixingSubgroup_unram]; infer_instance)
abbrev completedUnram := completed (unram p)
theorem cyclotomicCharacter_eq {K L : Type*} [Field K] [Field L]
    [∀ i, HasEnoughRootsOfUnity K (p ^ i)]
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)]
    (ι : K →+* L) (g : K ≃+* K) (h : L ≃+* L) (H : ∀ x, ι (g x) = h (ι x)) :
    cyclotomicCharacter K p g = cyclotomicCharacter L p h := by
  refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_)
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ n)
  have hy := hx.map_of_injective ι.injective
  apply hy.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← cyclotomicCharacter.spec _ _ _ hy.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec _ _ _ hx.pow_eq_one, H]
def cyc : GQp p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (Qpbar p) p).comp (MulSemiringAction.toRingAut _ _)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open Filter IsLocalRing
open scoped Topology
section Adic
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {I : Ideal (integers K)} {x : integers K}
theorem coe_span_eq_closedBall (x : integers K) :
    (Ideal.span {x} : Set (integers K)) = Metric.closedBall 0 ‖x‖ := by
  ext y
  rw [SetLike.mem_coe, mem_span_iff_norm_le, Metric.mem_closedBall, dist_zero_right]
theorem isOpen_ideal (hI : I ≠ ⊥) : IsOpen (I : Set (integers K)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine I.toAddSubgroup.isOpen_of_mem_nhds
    (mem_of_superset (Metric.closedBall_mem_nhds 0 (norm_pos_iff.mpr hx0)) ?_)
  rw [← coe_span_eq_closedBall]
  exact (Ideal.span_singleton_le_iff_mem ..).mpr hx
theorem isAdic_of_le_span (hI : I ≠ ⊥) (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdic I := by
  refine isAdic_iff.mpr ⟨fun n => isOpen_ideal (pow_ne_zero n hI), fun s hs => ?_⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hx
  refine ⟨n, Set.Subset.trans (Ideal.pow_right_mono h n) ?_⟩
  rw [Ideal.span_singleton_pow, coe_span_eq_closedBall, norm_pow]
  exact (Metric.closedBall_subset_closedBall hn.le).trans hs
theorem isAdic_span (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    IsAdic (Ideal.span {x}) :=
  isAdic_of_le_span (by simpa using hx0) hx le_rfl
theorem isAdic_maximalIdeal [IsDiscreteValuationRing (integers K)] :
    IsAdic (maximalIdeal (integers K)) := by
  obtain ⟨x, hx⟩ := (inferInstance : (maximalIdeal (integers K)).IsPrincipal).principal
  exact isAdic_of_le_span (IsDiscreteValuationRing.not_a_field _)
    (mem_maximalIdeal_iff_norm.mp ((Ideal.span_singleton_le_iff_mem ..).mp hx.ge)) hx.le
variable [CompleteSpace K]
theorem isAdicComplete_of_le_span (hx : ‖x‖ < 1) (h : I ≤ Ideal.span {x}) :
    IsAdicComplete I (integers K) := by
  obtain rfl | hI := eq_or_ne I ⊥
  · infer_instance
  · exact (isAdic_of_le_span hI hx h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem isAdicComplete_span (hx : ‖x‖ < 1) :
    IsAdicComplete (Ideal.span {x}) (integers K) :=
  isAdicComplete_of_le_span hx le_rfl
instance [IsDiscreteValuationRing (integers K)] :
    IsAdicComplete (maximalIdeal (integers K)) (integers K) :=
  isAdic_maximalIdeal.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
theorem henselianRing (hI : I ≠ ⊤) : HenselianRing (integers K) I := by
  have him := le_maximalIdeal hI
  have hj : I ≤ Ideal.jacobson ⊥ := him.trans (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  refine ⟨hj, fun f hf a ha hu => ?_⟩
  have : IsAdicComplete (Ideal.span {f.eval a}) (integers K) :=
    isAdicComplete_span (mem_maximalIdeal_iff_norm.mp (him ha))
  have hl := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨x, hx, hx'⟩ := HenselianRing.is_henselian f hf a
    (Ideal.mem_span_singleton_self _) ((IsUnit.of_map (Ideal.Quotient.mk I) _ hu).map _)
  exact ⟨x, hx, ((Ideal.span_singleton_le_iff_mem ..).mpr ha) hx'⟩
instance : HenselianLocalRing (integers K) where
  is_henselian f hf a ha hu :=
    have := henselianRing (I := maximalIdeal (integers K)) (maximalIdeal.isMaximal _).ne_top
    HenselianRing.is_henselian f hf a ha (hu.map _)
end Adic
variable (p : ℕ) [Fact p.Prime]
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem isAdic_p :
    IsAdic (Ideal.span {(p : integers K)}) :=
  have hp := (Fact.out : p.Prime).pos
  isAdic_span (norm_ne_zero_iff.mp (by rw [norm_p_integers]; positivity))
    (norm_p_integers_lt_one p K)
instance : IsHausdorff (Ideal.span {(p : integers K)}) (integers K) :=
  (isAdic_p p K).isHausdorff_iff.mpr inferInstance
instance : IsHausdorff (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsHausdorff.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
variable [CompleteSpace K]
instance : IsAdicComplete (Ideal.span {(p : integers K)}) (integers K) :=
  isAdicComplete_span (norm_p_integers_lt_one p K)
instance : IsAdicComplete (maximalIdeal ℤ_[p]) (integers K) := by
  rw [← IsAdicComplete.map_algebraMap_iff (S := integers K),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  infer_instance
instance : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) (integers K) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  infer_instance
end Padic
section Integral
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
open Polynomial
theorem isIntegral_iff_norm_le {x : L} (hx : IsAlgebraic K x) :
    IsIntegral (integers K) x ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => valuation_integers.mem_of_integral (h.tower_top), fun h => ?_⟩
  have hm := minpoly.monic hx.isIntegral
  rw [norm_eq_spectralNorm hx, spectralNorm, spectralValue_le_one_iff hm] at h
  have hl : minpoly K x ∈ lifts (algebraMap (integers K) K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨f, hfm, by rw [← aeval_def, ← aeval_map_algebraMap K, hf, minpoly.aeval]⟩
instance [Algebra.IsAlgebraic K L] :
    IsIntegralClosure (integers L) (integers K) L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_iff_norm_le (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
scoped instance [Algebra.IsAlgebraic K L] :
    Algebra.IsIntegral (integers K) (integers L) :=
  IsIntegralClosure.isIntegral_algebra _ L
scoped instance [IsNoetherianRing (integers K)] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    Module.Finite (integers K) (integers L) :=
  IsIntegralClosure.finite _ K L _
end Integral
section Padic
variable (K : Type*) [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
scoped instance [Algebra.IsAlgebraic ℚ_[p] K] :
    Algebra.IsIntegral ℤ_[p] (integers K) :=
  (inferInstance : Algebra.IsIntegral (integers ℚ_[p]) (integers K))
scoped instance [FiniteDimensional ℚ_[p] K] :
    Module.Finite ℤ_[p] (integers K) :=
  (inferInstance : Module.Finite (integers ℚ_[p]) (integers K))
variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
theorem isIntegral_zp_iff {x : K} (hx : IsAlgebraic ℚ_[p] x) :
    IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  rw [← isIntegral_iff_norm_le hx]
  unfold IsIntegral
  rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] K]
  rfl
instance [Algebra.IsAlgebraic ℚ_[p] K] :
    IsIntegralClosure (integers K) ℤ_[p] K where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    rw [isIntegral_zp_iff _ _ (Algebra.IsAlgebraic.isAlgebraic x)]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
end Padic
section Orthogonal
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {ι : Type*} {x : ι → integers L}
  (hx : LinearIndependent (res K) (fun i => residue _ (x i)))
include hx
theorem le_norm_sum_of_res (s : Finset ι) (a : ι → K) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • (x j : L)‖ := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => ‖a j‖) ⟨i, hi⟩
  apply (hmax i hi).trans
  by_contra! h
  have hpos := (norm_nonneg _).trans_lt h
  let b (j : ι) : integers K :=
    if h : j ∈ s then ⟨(a k)⁻¹ * a j, by
      rw [mem_integers, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax _ h⟩ else 0
  have hb j (hj : j ∈ s) : (b j : K) = (a k)⁻¹ * a j := by simp [b, hj]
  have hz : residue _ (∑ j ∈ s, b j • x j) = 0 := by
    have eq : algebraMap (integers L) L (∑ j ∈ s, b j • x j) =
        (a k)⁻¹ • (∑ j ∈ s, a j • (x j : L)) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_smul, ← hb j hj]; rfl
    apply residue_eq_zero_iff_norm.mpr
    change ‖algebraMap (integers L) L _‖ < 1
    rwa [eq, norm_smul, norm_inv, inv_mul_lt_iff₀ hpos, mul_one]
  have hz' : (∑ j ∈ s, residue _ (b j) • residue _ (x j)) = 0 := by
    simp only [Algebra.smul_def, ResidueField.algebraMap_residue, ← map_mul, ← map_sum]
    simpa only [Algebra.smul_def] using hz
  have hb1 : b k = 1 := Subtype.ext <| (hb k hk).trans <| inv_mul_cancel₀ (norm_pos_iff.mp hpos)
  have := linearIndependent_iff'.mp hx s (fun j => residue _ (b j)) hz' k hk
  rw [hb1, map_one] at this
  exact one_ne_zero this
theorem linearIndependent_of_res :
    LinearIndependent K (fun i => (x i : L)) := by
  refine linearIndependent_iff'.mpr fun s a h i hi => ?_
  have := le_norm_sum_of_res hx s a i hi
  simpa [h] using this
variable [FiniteDimensional K L]
theorem exists_sum_int_of_res [Fintype ι] (he : Fintype.card ι = Module.finrank K L)
    (y : integers L) :
    ∃ c : ι → integers K, ∑ i, c i • x i = y ∧ ∀ i, ‖c i‖ ≤ ‖y‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (he.symm ▸ Module.finrank_pos)
  obtain ⟨a, ha⟩ : ∃ a : ι → K, ∑ i, a i • (x i : L) = (y : L) := by
    rw [← Submodule.mem_span_range_iff_exists_fun,
      (linearIndependent_of_res hx).span_eq_top_of_card_eq_finrank he]
    trivial
  have hn i : ‖a i‖ ≤ ‖y‖ :=
    (le_norm_sum_of_res hx _ a i (Finset.mem_univ i)).trans (by rw [ha]; exact le_rfl)
  refine ⟨fun i => ⟨a i, (hn i).trans (norm_le_one y)⟩, ?_, hn⟩
  apply Subtype.ext
  change algebraMap (integers L) L _ = _
  rw [map_sum]
  exact ha
omit hx
variable (K L)
omit [FiniteDimensional K L] in
private theorem exists_lifted_basis :
    ∃ x : Module.Free.ChooseBasisIndex (res K) (res L) → integers L,
      LinearIndependent (res K) (fun i => residue _ (x i)) := by
  choose x hx using fun i => residue_surjective (Module.Free.chooseBasis (res K) (res L) i)
  exact ⟨x, by simpa only [hx] using (Module.Free.chooseBasis (res K) (res L)).linearIndependent⟩
scoped instance : FiniteDimensional (res K) (res L) := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  have := (linearIndependent_of_res hx).finite
  exact Module.Finite.of_basis (Module.Free.chooseBasis (res K) (res L))
theorem finrank_res_le : Module.finrank (res K) (res L) ≤ Module.finrank K L := by
  obtain ⟨x, hx⟩ := exists_lifted_basis K L
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))]
  exact (linearIndependent_of_res hx).fintype_card_le_finrank
theorem map_maximalIdeal_of_finrank_res_eq
    (he : Module.finrank (res K) (res L) = Module.finrank K L) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) := by
  apply le_antisymm
  · exact map_maximalIdeal_le _
  · obtain ⟨x, hx⟩ := exists_lifted_basis K L
    rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis (res K) (res L))] at he
    intro y hy
    obtain ⟨c, hc, hn⟩ := exists_sum_int_of_res hx he y
    rw [← hc]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_maximalIdeal_iff_norm.mpr
      ((hn i).trans_lt (mem_maximalIdeal_iff_norm.mp hy))))
end Orthogonal
section Residue
variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]
open IntermediateField
scoped instance (priority := 100) [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (res K) (res L) := by
  constructor
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  let E := adjoin K {(x : L)}
  have : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (x : L)).isIntegral
  let y : integers E := ⟨⟨x, mem_adjoin_simple_self K (x : L)⟩, x.prop⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := res K) (residue _ y)).algHom
    (IsScalarTower.toAlgHom _ _ (res L))
open Polynomial
theorem splits_of_monic [IsAlgClosed K] {f : Polynomial (integers K)} (hf : f.Monic) :
    f.Splits := by
  let σ := algebraMap (integers K) K
  refine Splits.of_splits_map_of_injective (i := σ) Subtype.val_injective
    (IsAlgClosed.splits _) (fun x hx => ?_)
  have hx' : IsIntegral (integers K) x :=
    ⟨f, hf, (eval_map _ _).symm.trans ((mem_roots (hf.map σ).ne_zero).mp hx)⟩
  exact ⟨⟨x, valuation_integers.mem_of_integral hx'⟩, rfl⟩
instance [IsAlgClosed K] : IsAlgClosed (res K) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hs : f.Splits := by
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ residue_surjective f) hf
    exact (splits_of_monic hg).map _
  exact hs.exists_eval_eq_zero hi.degree_pos.ne'
theorem exists_lift_of_monic [IsAlgClosed K] {f : Polynomial (integers K)}
    (hf : f.Monic) (x : integers K) (hx : f.eval x ∈ maximalIdeal _) :
    ∃ y, f.eval y = 0 ∧ y - x ∈ maximalIdeal _ := by
  have hr : residue _ x ∈ (f.map (residue _)).roots := by
    rwa [mem_roots (hf.map _).ne_zero, Polynomial.IsRoot, eval_map_apply,
      IsLocalRing.residue_eq_zero_iff]
  rw [(splits_of_monic hf).roots_map_of_ne_zero (hf.map _).ne_zero,
    Multiset.mem_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  exact ⟨y, (mem_roots hf.ne_zero).mp hy,
    (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])⟩
instance (priority := 100) [IsAlgClosed K] : HenselianLocalRing (integers K) where
  is_henselian _ hf x hx _ := exists_lift_of_monic hf x hx
lemma approximation {f : K →+* L} (hf : Isometry f) (hd : DenseRange f)
    (x : integers L) {ε : ℝ} (hε : 0 < ε) : ∃ y, ‖x - mapInt f hf y‖ < ε := by
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (x : L) (lt_min hε zero_lt_one)
  have hy' : y ∈ integers K := by
    rw [mem_integers, ← hf.norm_map_of_map_zero (map_zero f)]
    rw [← dist_zero_left]
    apply (IsUltrametricDist.dist_triangle_max _ (x : L) _).trans
    rw [dist_zero_left]
    exact max_le x.prop (lt_min_iff.mp hy).2.le
  exact ⟨⟨y, hy'⟩, (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hy).1)⟩
lemma surjective_mapRes {f : K →+* L} (hf : Isometry f) (hd : DenseRange f) :
    Function.Surjective (mapRes f hf) := by
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, hy⟩ := approximation hf hd x zero_lt_one
  exact ⟨residue _ y, (residue_eq_iff_norm.mpr hy).symm⟩
variable [NormedAlgebra K L]
lemma surjective_algebraMap_res (hd : DenseRange (algebraMap K L)) :
    Function.Surjective (algebraMap (res K) (res L)) := by
  rw [← mapRes_algebraMap]
  exact surjective_mapRes _ hd
omit [IsUltrametricDist K] in
lemma exists_norm_eq (hd : DenseRange (algebraMap K L)) (x : L) :
    ∃ y : K, ‖y‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (norm_pos_iff.mpr hx)
  exact ⟨y, by
    rw [← dist_zero_left x] at hy ⊢
    rw [← norm_algebraMap' L, ← dist_zero_left,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne', max_eq_left hy.le]⟩
end Residue
section Discrete
open IsDiscreteValuationRing
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem dvr_of_maximalIdeal {π : integers K}
    (hπ : π ≠ 0) (hm : maximalIdeal (integers K) = Ideal.span {π}) :
    IsDiscreteValuationRing (integers K) := by
  refine ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_of_span_eq_maximalIdeal _ hπ hm, fun {x} hx => ?_⟩
  have hlt : ‖π‖ < 1 := mem_maximalIdeal_iff_norm.mp (hm.symm ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
  have hf : FiniteMultiplicity π x := by
    refine ⟨n, fun h => ?_⟩
    have hd := dvd_trans (pow_dvd_pow π (Nat.le_succ n)) h
    rw [dvd_iff_norm_le, norm_pow] at hd
    exact hn.not_ge hd
  obtain ⟨c, hc, hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit c := by
    rwa [← notMem_maximalIdeal, hm, Ideal.mem_span_singleton]
  exact ⟨_, hu.unit, hc.symm⟩
theorem exists_norm_zpow [IsDiscreteValuationRing (integers K)] {π : integers K}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ hx
  refine ⟨n, ?_⟩
  change ‖(↑(u : integers K) : K) * (π : K) ^ n‖ = _
  rw [norm_mul, norm_coe_unit, one_mul, norm_zpow]
  rfl
end Discrete
def UnramNorm (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n
section UnramNorm
variable {p} {K L : Type*} [NormedField K] [NormedField L]
omit [Fact p.Prime] in
theorem UnramNorm.of_dense [NormedAlgebra K L] [IsUltrametricDist L]
    (h : UnramNorm p K) (hd : DenseRange (algebraMap K L)) :
    UnramNorm p L := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_norm_eq hd x
  rw [← hy]
  exact h y (norm_ne_zero_iff.mp (hy.trans_ne (norm_ne_zero_iff.mpr hx)))
variable [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (p K) in
theorem p_int_ne_zero : (p : integers K) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_p_integers]
  have := (Fact.out : p.Prime).pos
  positivity
theorem unramNorm_iff_maximalIdeal :
    UnramNorm p K ↔ maximalIdeal (integers K) = Ideal.span {(p : integers K)} := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem ..).mpr (p_mem_maximalIdeal p K))
    intro x hx
    rw [mem_span_iff_norm_le, norm_p_integers]
    by_cases hx' : (x : K) = 0
    · change ‖(x : K)‖ ≤ _
      rw [hx', norm_zero]
      positivity
    obtain ⟨n, hn : ‖x‖ = _⟩ := h x hx'
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [mem_maximalIdeal_iff_norm, hn, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hx
    rw [hn, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
    omega
  · intro hm x hx
    have := dvr_of_maximalIdeal (p_int_ne_zero p K) hm
    obtain ⟨n, hn⟩ := exists_norm_zpow
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ..).mpr hm) hx
    exact ⟨-n, by rw [hn, norm_p_integers, zpow_neg, inv_zpow]⟩
theorem UnramNorm.maximalIdeal_eq (h : UnramNorm p K) :
    maximalIdeal (integers K) = Ideal.span {(p : integers K)} :=
  unramNorm_iff_maximalIdeal.mp h
theorem UnramNorm.dvr (h : UnramNorm p K) :
    IsDiscreteValuationRing (integers K) :=
  dvr_of_maximalIdeal (p_int_ne_zero p K) h.maximalIdeal_eq
variable (p) in
theorem unramNorm_qp : UnramNorm p ℚ_[p] :=
  unramNorm_iff_maximalIdeal.mpr (PadicInt.maximalIdeal_eq_span_p ..)
theorem unramNorm_of_finrank_res [FiniteDimensional ℚ_[p] K]
    (he : Module.finrank (res ℚ_[p]) (res K) = Module.finrank ℚ_[p] K) :
    UnramNorm p K := by
  rw [unramNorm_iff_maximalIdeal, ← map_maximalIdeal_of_finrank_res_eq _ _ he,
    (unramNorm_qp p).maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast]
end UnramNorm
section Hensel
variable {R : Type*} [CommRing R] [IsLocalRing R]
open Polynomial
lemma eq_of_simple {f : R[X]} {x y : R} (hx : f.eval x = 0) (hy : f.eval y = 0)
    (he : residue _ x = residue _ y) (hu : IsUnit (f.derivative.eval x)) : x = y :=
  eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
    ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, he, sub_self])) hu
lemma root_of_unity_ext {n : ℕ} (hn : IsUnit (n : R)) {x y : R}
    (hx : x ^ n = 1) (hy : y ^ n = 1) (he : residue _ x = residue _ y) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  exact eq_of_simple (f := X ^ n - 1) (by simp [hx]) (by simp [hy]) he (by
    simpa [derivative_X_pow] using hn.mul (hu.pow (n - 1)))
end Hensel
section Lift
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
open Polynomial
lemma exists_simple_lift {f : R[X]} (hf : f.Monic) (x : ResidueField R)
    (hx : aeval x f = 0) (hu : aeval x f.derivative ≠ 0) :
    ∃ y : R, f.eval y = 0 ∧ residue _ y = x :=
  ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp
    (inferInstance : HenselianLocalRing R) f hf x hx hu
lemma exists_root_of_unity_lift {n : ℕ} (hn : IsUnit (n : R)) (x : ResidueField R)
    (hx : x ^ n = 1) :
    ∃ y : R, y ^ n = 1 ∧ residue _ y = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn0
  have h := exists_simple_lift (R := R) (monic_X_pow_sub_C 1 hn0) x (by simp [hx])
    (by simpa [derivative_X_pow] using
      ((hn.map (residue R)).mul (hu.pow (n - 1))).ne_zero)
  simpa [sub_eq_zero] using h
end Lift
section Padic
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable (K) in
lemma isUnit_natCast (n : ℕ) : IsUnit (n : integers K) ↔ ¬ p ∣ n := by
  have := charP_res p K
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero_iff _ p]
variable {p}
variable (p)
lemma exists_pow_eq_one_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] {x : res K}
    (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1 := by
  let E := IntermediateField.adjoin (res ℚ_[p]) {x}
  have : FiniteDimensional (res ℚ_[p]) E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (res ℚ_[p])
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hp : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]), card_res_qp]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  refine ⟨Nat.card E - 1, fun hd => ?_, ?_⟩
  · have := Nat.dvd_sub hp hd
    rw [Nat.sub_sub_self Nat.card_pos] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  · let := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
lemma exists_teich_res [Algebra.IsAlgebraic (res ℚ_[p]) (res K)] [HenselianLocalRing (integers K)]
    {x : res K} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : integers K), ¬ p ∣ n ∧ y ^ n = 1 ∧ residue _ y = x := by
  obtain ⟨n, hn, he⟩ := exists_pow_eq_one_res p hx
  obtain ⟨y, hy⟩ := exists_root_of_unity_lift ((isUnit_natCast p K n).mpr hn) x he
  exact ⟨n, y, hn, hy⟩
instance : Algebra.IsAlgebraic (res ℚ_[p]) (res ℂ_[p]) := by
  constructor
  intro x
  obtain ⟨y, rfl⟩ := surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
    UniformSpace.Completion.denseRange_coe x
  exact (Algebra.IsAlgebraic.isAlgebraic y).algHom
    (IsScalarTower.toAlgHom (res ℚ_[p]) (res (Qpbar p)) (res ℂ_[p]))
end Padic
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
section
variable (ι : qbar →+* Qpbar p)
def resQ : GQp p →* GQ :=
  letI := ι.toAlgebra
  (AlgEquiv.restrictNormalHom qbar).comp (AlgEquiv.restrictScalarsHom ℚ)
@[simp]
theorem resQ_apply (g : GQp p) (x : qbar) : ι (resQ ι g x) = g (ι x) :=
  letI := ι.toAlgebra
  AlgEquiv.restrictNormal_commutes (g.restrictScalars ℚ) qbar x
theorem continuous_resQ : Continuous (resQ ι) := by
  refine continuous_krull_iff.mpr fun x _ g => ?_
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (ι x)) g] with h hh
  apply ι.injective
  rwa [resQ_apply, resQ_apply]
scoped instance : Nonempty (qbar →+* Qpbar p) :=
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩
variable (p)
def cycQ : GQ →* ℤ_[p]ˣ :=
  (cyclotomicCharacter qbar p).comp (MulSemiringAction.toRingAut _ _)
variable {p}
@[simp]
theorem cycQ_resQ (g : GQp p) : cycQ p (resQ ι g) = cyc p g :=
  cyclotomicCharacter_eq p ι (MulSemiringAction.toRingAut _ _ (resQ ι g))
    (MulSemiringAction.toRingAut _ _ g) (resQ_apply ι g)
end
scoped instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Complex
open scoped Real
def tateChar (n : ℕ) : AddChar (ZMod n) qbar :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    { toFun := fun a => ⟨ZMod.stdAddChar a, by
        change IsIntegral ℚ _
        apply IsIntegral.of_pow (NeZero.pos n)
        rw [← AddChar.map_nsmul_eq_pow]
        simp [isIntegral_one]⟩
      map_zero_eq_one' := Subtype.ext ZMod.stdAddChar.map_zero_eq_one
      map_add_eq_mul' := fun a b => Subtype.ext (ZMod.stdAddChar.map_add_eq_mul a b) }
def tateRoot (n : ℕ) : qbar := tateChar n 1
@[simp] theorem tateChar_one (n : ℕ) : tateChar n 1 = tateRoot n := rfl
theorem coe_tateChar {n : ℕ} [NeZero n] (a : ZMod n) :
    (tateChar n a : ℂ) = ZMod.stdAddChar a := by
  rw [tateChar, dif_neg (NeZero.ne n)]
  rfl
theorem coe_tateChar_intCast (n : ℕ) (a : ℤ) :
    (tateChar n (a : ZMod n) : ℂ) = exp (2 * π * I * a / n) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [coe_tateChar, ZMod.stdAddChar_coe]
theorem coe_tateRoot (n : ℕ) :
    (tateRoot n : ℂ) = exp (2 * π * I / n) := by
  simpa using coe_tateChar_intCast n 1
theorem isPrimitiveRoot_tateRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (tateRoot n) n := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (tateRoot n : ℂ) n
  rw [coe_tateRoot]
  exact Complex.isPrimitiveRoot_exp n (NeZero.ne _)
theorem injective_tateChar (n : ℕ) [NeZero n] : Function.Injective (tateChar n) := by
  intro x y h
  apply ZMod.injective_stdAddChar
  rw [← coe_tateChar, ← coe_tateChar, h]
theorem tateChar_natCast (n a : ℕ) :
    tateChar n (a : ZMod n) = tateRoot n ^ a := by
  simpa using (tateChar n).map_nsmul_eq_pow a 1
@[simp] theorem tateChar_ne_zero {n : ℕ} (a : ZMod n) : tateChar n a ≠ 0 := by
  intro h
  simpa [h] using (tateChar n).map_add_eq_mul a (-a)
@[simp] theorem tateRoot_ne_zero (n : ℕ) : tateRoot n ≠ 0 := tateChar_ne_zero _
@[simp] theorem tateChar_pow {n : ℕ} (a : ZMod n) : tateChar n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp
@[simp] theorem tateRoot_pow (n : ℕ) : tateRoot n ^ n = 1 := tateChar_pow _
theorem tateRoot_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) :
    tateRoot n ^ (n / m) = tateRoot m := by
  apply Subtype.ext
  change (tateRoot n : ℂ) ^ (n / m) = _
  rw [coe_tateRoot, coe_tateRoot, ← Complex.exp_nat_mul, Nat.cast_div h]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp
  exact_mod_cast (ne_zero_of_dvd_ne_zero (NeZero.ne n) h)
theorem tateChar_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    tateChar n a ^ (n / m) = tateChar m (a.cast : ZMod m) := by
  rw [← ZMod.natCast_zmod_val a, ZMod.cast_natCast h,
    tateChar_natCast, pow_right_comm, tateRoot_pow_div h, tateChar_natCast]
def modCyc (n : ℕ) : GQ →* (ZMod n)ˣ :=
  if h : n = 0 then 1 else
    have : NeZero n := ⟨h⟩
    (modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity).comp
      (MulSemiringAction.toRingAut GQ qbar)
theorem modCyc_apply (n : ℕ) [NeZero n] (σ : GQ) :
    modCyc n σ =
      modularCyclotomicCharacter qbar (isPrimitiveRoot_tateRoot n).card_rootsOfUnity
        σ.toRingEquiv := by
  rw [modCyc, dif_neg (NeZero.ne n)]
  rfl
theorem modCyc_spec (σ : GQ) {n : ℕ} [NeZero n] {z : qbar} (hz : z ^ n = 1) :
    σ z = z ^ (modCyc n σ).val.val := by
  rw [modCyc_apply]
  exact modularCyclotomicCharacter.spec qbar
    (isPrimitiveRoot_tateRoot n).card_rootsOfUnity σ.toRingEquiv
    (rootsOfUnity.mkOfPowEq z hz).property
theorem gal_tateChar (σ : GQ) {n : ℕ} (a : ZMod n) :
    σ (tateChar n a) = tateChar n ((modCyc n σ).val * a) := by
  by_cases h : n = 0
  · subst n
    simp [tateChar]
  · have : NeZero n := ⟨h⟩
    rw [modCyc_spec _ (tateChar_pow _), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
theorem gal_tateRoot (σ : GQ) (n : ℕ) :
    σ (tateRoot n) = tateChar n (modCyc n σ).val := by
  simpa using gal_tateChar σ (1 : ZMod n)
theorem cast_modCyc {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GQ) :
    ((modCyc n σ).val.cast : ZMod m) = (modCyc m σ).val := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  apply injective_tateChar
  rw [← tateChar_pow_div h, ← gal_tateRoot, ← gal_tateRoot, ← map_pow, tateRoot_pow_div h]
theorem isLocallyConstant_modCyc (n : ℕ) : IsLocallyConstant (modCyc n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n
    simp [modCyc]
  have : NeZero n := ⟨h⟩
  filter_upwards [eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (tateRoot n)) σ] with τ hτ
  exact Units.ext (injective_tateChar _ (by rwa [← gal_tateRoot, ← gal_tateRoot]))
end OAI.NumberTheory.Transcendence
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Arith.Local
lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
section
section
namespace IsPrimitiveRoot
open Polynomial
variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L] {ζ η : L}
variable {p n : ℕ} [hp : Fact p.Prime]
omit [IsUltrametricDist L] in
lemma norm_is_one (h : IsPrimitiveRoot ζ n) (hn : n ≠ 0) : ‖ζ‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
  rw [← norm_pow, h.pow_eq_one, one_pow, norm_one]
lemma ultra_sub_one_le [NeZero n] (h : IsPrimitiveRoot ζ n) (hη : η ^ n = 1) :
    ‖η - 1‖ ≤ ‖ζ - 1‖ := by
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one hη
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow, h.norm_is_one (NeZero.ne _), one_pow]))
theorem ultra_norm_sub_one_pow (h : IsPrimitiveRoot ζ (p ^ (n+1))) :
    ‖ζ - 1‖ ^ Nat.totient (p ^ (n+1)) = ‖(p : L)‖ := by
  classical
  rw [← eval_one_cyclotomic_prime_pow n, cyclotomic_eq_prod_X_sub_primitiveRoots h,
    eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun η hη => ?_
  rw [eval_sub, eval_X, eval_C, norm_sub_rev 1]
  have hη' := isPrimitiveRoot_of_mem_primitiveRoots hη
  exact le_antisymm (hη'.ultra_sub_one_le h.pow_eq_one) (h.ultra_sub_one_le hη'.pow_eq_one)
end IsPrimitiveRoot
namespace OAI.NumberTheory.Transcendence.Ultrametric
open Polynomial
variable {K L : Type*} [NormedField K] [NormedField L] [IsUltrametricDist L]
variable [NormedAlgebra K L]
variable {q : ℝ} (hq : 1 < q)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = q ^ m)
include hq hd
lemma discrete_scale_le {x y : K} (h : ‖x‖ < ‖y‖) :
    ‖x‖ * q ≤ ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, ha⟩ := hd x hx
  obtain ⟨b, hb⟩ := hd y (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
  rw [ha,hb] at h ⊢
  rw [← zpow_add_one₀ (zero_lt_one.trans hq).ne', zpow_le_zpow_iff_right₀ hq]
  exact (zpow_lt_zpow_iff_right₀ hq).mp h
variable {π : L} {d : ℕ} (hd₀ : 0 < d) (he : ‖π‖^d = q⁻¹)
include hd₀ he
omit hd [IsUltrametricDist L] in
private lemma size (i : ℕ) (hi : i < d) :
    0 < ‖π‖ ∧ ‖π‖ < 1 ∧ q⁻¹ < ‖π‖ ^ i := by
  have hπ₀ : 0 < ‖π‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    apply (inv_pos.mpr (zero_lt_one.trans hq)).ne
    rw [← he, ← h, zero_pow hd₀.ne']
  have hπ₁ : ‖π‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ hq).not_ge (he ▸ one_le_pow₀ h)
  exact ⟨hπ₀,hπ₁,he ▸ pow_lt_pow_right_of_lt_one₀ hπ₀ hπ₁ hi⟩
omit [NormedAlgebra K L] [IsUltrametricDist L] in
private lemma apart (x y : K) (hx : x ≠ 0)
    {i j : ℕ} (hij : i < j) (hj : j < d) :
    ‖x‖ * ‖π‖^i ≠ ‖y‖ * ‖π‖^j := by
  obtain ⟨h₀,h₁,h₂⟩ := size hq hd₀ he j hj
  rcases lt_or_ge ‖x‖ ‖y‖ with h | h
  · refine ne_of_lt ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h₀.le h₁.le)).trans_lt ?_)
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left h₂ ((norm_nonneg _).trans_lt h))
    rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans hq)]
    exact discrete_scale_le hq hd h
  · exact ne_of_gt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h
      (pow_lt_pow_right_of_lt_one₀ h₀ h₁ hij) (pow_nonneg h₀.le _) (norm_pos_iff.mpr hx))
lemma norm_term_le_norm_aeval (f : K[X]) (hf : f.natDegree < d) (i : ℕ) :
    ‖f.coeff i‖ * ‖π‖^i ≤ ‖aeval π f‖ := by
  rcases eq_or_ne (f.coeff i) 0 with hi | hi
  · simp [hi]
  have hii := mem_support_iff.mpr hi
  rw [aeval_def, eval₂_eq_sum, sum_def,
    IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i,hii⟩]
  · simp_rw [norm_mul, norm_algebraMap', norm_pow]
    exact Finset.le_sup' (f := fun j => ‖f.coeff j‖ * ‖π‖^j) hii
  · intro j hj k hk hjk
    simp only [norm_mul, norm_algebraMap', norm_pow]
    rcases hjk.lt_or_gt with h|h
    · exact apart hq hd hd₀ he _ _ (mem_support_iff.mp hj) h
        ((le_natDegree_of_mem_supp k hk).trans_lt hf)
    · exact (apart hq hd hd₀ he _ _ (mem_support_iff.mp hk) h
        ((le_natDegree_of_mem_supp j hj).trans_lt hf)).symm
lemma norm_coeff_lt (f : K[X]) (hf : f.natDegree < d) (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval π f‖ * q := by
  have hii := (le_natDegree_of_mem_supp i (mem_support_iff.mpr hi)).trans_lt hf
  rw [← div_lt_iff₀ (zero_lt_one.trans hq), div_eq_mul_inv]
  exact (mul_lt_mul_of_pos_left (size hq hd₀ he i hii).2.2 (norm_pos_iff.mpr hi)).trans_le
    (norm_term_le_norm_aeval hq hd hd₀ he f hf i)
end OAI.NumberTheory.Transcendence.Ultrametric
namespace IsPrimitiveRoot
open OAI.NumberTheory.Transcendence.Ultrametric Polynomial
variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]
variable [IsUltrametricDist K] [IsUltrametricDist L]
private lemma exists_coeff_taylor (g : K[X]) (i : ℕ) :
    ∃ j, ‖(taylor (-1) g).coeff i‖ ≤ ‖g.coeff j‖ := by
  rw [taylor_coeff, eval_eq_sum_range]
  obtain ⟨j,_,hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le
    (Finset.range ((hasseDeriv i g).natDegree + 1))
    (fun j => (hasseDeriv i g).coeff j * (-1)^j)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, hasseDeriv_coeff, norm_mul] at hj
  exact ⟨_, hj.trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))⟩
variable {p n : ℕ} [hp : Fact p.Prime]
variable {ζ : L} (h : IsPrimitiveRoot ζ (p^(n+1)))
  (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹)
  (hd : ∀ x : K, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ)^m)
include h hpn hd
theorem ultra_norm_coeff_lt (f : K[X]) (hf : f.natDegree < Nat.totient (p^(n+1)))
    (i : ℕ) (hi : f.coeff i ≠ 0) :
    ‖f.coeff i‖ < ‖aeval ζ f‖ * p := by
  obtain ⟨j, hj⟩ := exists_coeff_taylor (taylor 1 f) i
  simp only [taylor_taylor, neg_add_cancel, taylor_zero] at hj
  have e : ‖ζ - 1‖^Nat.totient (p^(n+1)) = (p : ℝ)⁻¹ := by
    rw [h.ultra_norm_sub_one_pow, ← map_natCast (algebraMap K L), norm_algebraMap', hpn]
  refine hj.trans_lt ?_
  have ht := norm_coeff_lt (by exact_mod_cast hp.1.one_lt) hd
    (Nat.totient_pos.mpr (pow_pos hp.1.pos _)) e (taylor 1 f) (by rwa [natDegree_taylor]) j
    (norm_pos_iff.mp ((norm_pos_iff.mpr hi).trans_le hj))
  simpa [taylor_apply, aeval_comp] using ht
omit [IsUltrametricDist K] [IsUltrametricDist L] hpn hd in
private theorem cyclo_zero : aeval ζ (cyclotomic (p^(n+1)) K) = 0 := by
  rw [aeval_def, ← eval_map, map_cyclotomic]
  exact h.isRoot_cyclotomic (pow_pos hp.1.pos _)
theorem ultra_minpoly : minpoly K ζ = cyclotomic (p^(n+1)) K := by
  have he := cyclo_zero (K := K) h
  have hm := cyclotomic.monic (p^(n+1)) K
  have hm' := minpoly.monic (show IsIntegral K ζ from ⟨_,hm,he⟩)
  refine (eq_of_monic_of_dvd_of_natDegree_le hm' hm (minpoly.dvd _ _ he) ?_).symm
  rw [natDegree_cyclotomic]
  by_contra! hb
  have := h.ultra_norm_coeff_lt hpn hd _ hb _ (hm'.coeff_natDegree ▸ one_ne_zero)
  simp [hm'.coeff_natDegree, minpoly.aeval] at this
  exact this.not_ge zero_le_one
open IntermediateField
variable [FiniteDimensional K L]
end IsPrimitiveRoot
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))
abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))
def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x
theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl
scoped instance : T2Space (ResidueGal p) := krullTopology_t2
scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩
variable {p}
variable (F : IntermediateField ℚ_[p] (Qpbar p))
def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange
theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl
def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _
theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩
theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm
theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq
variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos
variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩
theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]
variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)
variable {K ι}
variable {ι' : qbar →+* Qpbar p}
section BaseChange
variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}
end BaseChange
theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz
theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]
section
variable (K) [NumberField K] (ι)
variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]
end
open NumberField
variable (p K) [NumberField K]
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
namespace IsGeoFrob
variable {g : GQp p} {q : ℕ}
end IsGeoFrob
section Norm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
variable [FiniteDimensional ℚ_[p] K]
end Norm
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]
end
variable {F : IntermediateField ℚ_[p] (Qpbar p)}
theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..
theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']
variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))
variable (p)
theorem surjective_res_unram :
    Function.Surjective (algebraMap (res (unram p)) (res (Qpbar p))) := by
  intro x
  apply (mem_residueImage _).mp
  rw [residueImage_eq_fixedField, fixingSubgroup_unram, mem_fixedField_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact mem_inertia.mp hg x
instance : IsAlgClosed (res (unram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective, surjective_res_unram p⟩).symm
instance : IsAlgClosed (res (completedUnram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective (algebraMap (res (unram p)) (res (completedUnram p)))
      ⟨(algebraMap (res (unram p)) (res (completedUnram p))).injective,
      surjective_algebraMap_res (denseRange_completed (unram p))⟩)
instance : IsDiscreteValuationRing (integers (unram p)) :=
  (unramNorm_unram p).dvr
theorem unramNorm_completedUnram : UnramNorm p (completedUnram p) :=
  (unramNorm_unram p).of_dense (denseRange_completed _)
instance : IsDiscreteValuationRing (integers (completedUnram p)) :=
  (unramNorm_completedUnram p).dvr
variable {p} {q : ℕ} {g : GQp p}
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
section Split
variable (K : Type*) [Field K] [NumberField K]
variable {K}
end Split
section Split
variable (K : IntermediateField ℚ ℂ) [NumberField K]
variable {K}
end Split
theorem continuous_modCyc (n : ℕ) : Continuous (modCyc n) :=
  (isLocallyConstant_modCyc n).continuous
theorem modCyc_eq_iff {n : ℕ} [NeZero n] {z : qbar} (hz : IsPrimitiveRoot z n)
    (σ : GQ) (u : (ZMod n)ˣ) :
    modCyc n σ = u ↔ σ z = z ^ u.val.val := by
  rw [modCyc_spec σ hz.pow_eq_one]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
theorem exists_inertia_of_primitive {n : ℕ} {x y : Qpbar p}
    (hx : IsPrimitiveRoot x (p ^ n)) (hy : IsPrimitiveRoot y (p ^ n)) :
    ∃ g ∈ inertia p, g x = y := by
  cases n with
  | zero =>
      have hx' : x = 1 := by simpa using hx.pow_eq_one
      have hy' : y = 1 := by simpa using hy.pow_eq_one
      exact ⟨1, one_mem _, hx'.trans hy'.symm⟩
  | succ n =>
      have hn := norm_p p (unram p)
      have hd := unramNorm_unram p
      have h : IsConjRoot (unram p) y x :=
        (hy.ultra_minpoly hn hd).trans (hx.ultra_minpoly hn hd).symm
      obtain ⟨g, hg⟩ := h.exists_algEquiv
      refine ⟨g.restrictScalars ℚ_[p], ?_, hg⟩
      rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => g.commutes ⟨z, hz⟩
variable (ι : qbar →+* Qpbar p)
theorem modCyc_inertia_surjective (n : ℕ) (u : (ZMod (p ^ n))ˣ) :
    ∃ g ∈ inertia p, modCyc (p ^ n) (resQ ι g) = u := by
  have hz := isPrimitiveRoot_tateRoot (p ^ n)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨g, hg, he⟩ := exists_inertia_of_primitive hz'
    (hz'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  refine ⟨g, hg, (modCyc_eq_iff hz ..).mpr (ι.injective ?_)⟩
  rw [resQ_apply, he, map_pow]
instance inertiaCompactSpace : CompactSpace (inertia p) :=
  isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact
variable (p)
theorem cyc_inertia_surjective (u : ℤ_[p]ˣ) :
    ∃ g ∈ inertia p, cyc p g = u := by
  let i : qbar →+* Qpbar p := Classical.arbitrary _
  let s (n : ℕ) :=
    {g : inertia p | (modCyc (p ^ n) (resQ i g)).val = PadicInt.toZModPow n u.val}
  have hc (n : ℕ) : IsClosed (s n) :=
    isClosed_eq (Units.continuous_val.comp
      ((continuous_modCyc _).comp ((continuous_resQ i).comp continuous_subtype_val))) continuous_const
  have hd (n : ℕ) : s (n + 1) ⊆ s n := by
    intro g hg
    simp only [s, Set.mem_ofPred] at hg ⊢
    rw [← cast_modCyc (pow_dvd_pow p (Nat.le_succ n)), hg,
      PadicInt.cast_toZModPow _ _ (Nat.le_succ n)]
  have hne (n : ℕ) : (s n).Nonempty := by
    obtain ⟨g, hg, he⟩ := modCyc_inertia_surjective i n
      (Units.map (PadicInt.toZModPow n).toMonoidHom u)
    exact ⟨⟨g, hg⟩, congrArg Units.val he⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd hne (hc 0).isCompact hc
  refine ⟨g, g.prop, Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)⟩
  rw [← cycQ_resQ i, cycQ_toZModPow]
  exact Set.mem_iInter.mp hg n
theorem cyc_surjective : Function.Surjective (cyc p) := by
  intro u
  obtain ⟨g, _, h⟩ := cyc_inertia_surjective p u
  exact ⟨g, h⟩
theorem cycQ_surjective : Function.Surjective (cycQ p) := by
  intro u
  obtain ⟨g, rfl⟩ := cyc_surjective p u
  exact ⟨_, cycQ_resQ (Classical.arbitrary _) g⟩
variable {p}
namespace IsGeoFrob
variable {q : ℕ} {g : GQp p} {n : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime]
end IsGeoFrob
variable {ι} {K : IntermediateField ℚ ℂ}
namespace IsGeoFrobK
variable {σ : GK K} {n : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime]
end IsGeoFrobK
end OAI.NumberTheory.Transcendence.Arith.Local
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Curves
abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ
@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl
lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl
end OAI.NumberTheory.Transcendence.Curves
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
def R : Type := Localization.Away L.d
instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d
instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance
def t : L.R := algebraMap k[X] L.R X
variable {M : Type*} [CommRing M] (ι : k →+* M)
def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩
@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp
variable {ι}
theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f
theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this
theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p
def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset
theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]
def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩
end Line
structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]
namespace Cover
variable {L : Line k}
instance : type_of% @ring := @ring
instance : type_of% @alg := @alg
instance : type_of% @poly := @poly
instance : type_of% @base := @base
instance : type_of% @towerPoly := @towerPoly
instance : type_of% @tower := @tower
instance : type_of% @finite := @finite
instance : type_of% @etale := @etale
instance : CoeSort (Cover L) Type := ⟨carrier⟩
variable (A : Cover L)
instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]
instance : Module.Free L.R A := by infer_instance
def deg : ℕ := Module.finrank L.R A
def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _
def t : A := algebraMap L.R A L.t
theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M : Type*} [CommRing M]
abbrev Pt (ι : k →+* M) := Sol ι A
def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t
abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}
def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)
theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)
theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero
theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _
variable {A} {B : Cover L}
def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)
@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl
@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]
def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }
variable (A) {ι : k →+* M}
def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
open scoped TensorProduct in
private theorem z7TensorInd120 {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct Module
variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]
def Sol.pre (σ : R →+* S) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r))
    {g : S →+* K} (x : Sol g B) : Sol (g.comp σ) A :=
  ⟨x.toRingHom.comp f, fun r => by simp [hf]⟩
structure IsChange (σ : R →+* S) (f : A →+* B) : Prop where
  commutes (r : R) : f (algebraMap R A r) = algebraMap S B (σ r)
  bijective {K : Type} [CommRing K] (g : S →+* K) :
    Function.Bijective (Sol.pre σ f commutes (g := g))
namespace IsChange
variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)
def sol (g : S →+* K) : Sol g B ≃ Sol (g.comp σ) A :=
  Equiv.ofBijective _ (h.bijective g)
@[simp] theorem sol_apply (g : S →+* K) (x : Sol g B) (a : A) :
    h.sol g x a = x (f a) := rfl
@[simp] theorem sol_symm_apply (g : S →+* K) (x : Sol (g.comp σ) A) (a : A) :
    (h.sol g).symm x (f a) = x a :=
  DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a
def lift (g : S →+* K) (p : A →+* K) (hp : ∀ r, p (algebraMap R A r) = g (σ r)) : B →+* K :=
  ((h.sol g).symm ⟨p,hp⟩).toRingHom
@[simp] theorem lift_algebraMap (g : S →+* K) (p : A →+* K) (hp) (s : S) :
    h.lift g p hp (algebraMap S B s) = g s := Sol.commutes' _ _
@[simp] theorem lift_apply (g : S →+* K) (p : A →+* K) (hp) (a : A) :
    h.lift g p hp (f a) = p a := h.sol_symm_apply g ⟨p,hp⟩ _
section
include h
theorem sol_ext {g : S →+* K} {x y : Sol g B} (e : ∀ a, x (f a) = y (f a)) : x = y :=
  (h.sol g).injective <| Sol.ext e
theorem hom_ext {x y : B →+* K}
    (e₁ : ∀ s, x (algebraMap S B s) = y (algebraMap S B s))
    (e₂ : ∀ a, x (f a) = y (f a)) : x = y := by
  let g := y.comp (algebraMap S B)
  have : (⟨x,e₁⟩ : Sol g B) = ⟨y, fun _ => rfl⟩ := h.sol_ext e₂
  exact congrArg Sol.toRingHom this
theorem smul (r : R) (a : A) : f (r • a) = σ r • f a := by
  simp [Algebra.smul_def, h.commutes]
end
theorem comp {τ : S →+* T} {f' : B →+* C} (h' : IsChange τ f') (h : IsChange σ f) :
    IsChange (τ.comp σ) (f'.comp f) :=
  ⟨by simp [h.commutes, h'.commutes], fun g =>
    (h.bijective (g.comp τ)).comp (h'.bijective g)⟩
theorem ofEquiv {B' : Type} [CommRing B'] [Algebra R B'] (e : A ≃ₐ[R] B') :
    IsChange (RingHom.id R) e.toAlgHom.toRingHom := by
  refine ⟨e.commutes, fun g => ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun x => x.comp e.symm.toAlgHom), ?_, ?_⟩ <;>
    intro x <;> apply Sol.ext <;> intro a <;> simp [Sol.pre]
section Vertical
variable {D E : Type} [CommRing D] [CommRing E]
  [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
  [IsScalarTower R A D] [IsScalarTower S B E]
  {p : D →+* E}
include h
theorem vertical (hp : IsChange f p) : IsChange σ p := by
  refine ⟨fun r => ?_, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply R A D, hp.commutes, h.commutes,
      IsScalarTower.algebraMap_apply S B E]
  · have e₁ : ∀ a, x (p a) = y (p a) := DFunLike.congr_fun e
    apply Sol.ext
    change ∀ a, x.toRingHom a = y.toRingHom a
    refine DFunLike.congr_fun (hp.hom_ext (x := x.toRingHom) (y := y.toRingHom) ?_ e₁)
    change ∀ b, (x.toRingHom.comp (algebraMap B E)) b = (y.toRingHom.comp (algebraMap B E)) b
    refine DFunLike.congr_fun
      (h.hom_ext (x := x.toRingHom.comp (algebraMap B E)) (y := y.toRingHom.comp (algebraMap B E)) ?_ ?_)
    · intro s
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Sol.coe_toRingHom, Sol.commutes]
    · intro a
      simp only [RingHom.comp_apply, ← hp.commutes, Sol.coe_toRingHom, e₁]
  · let y := (h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
    have u (a : A) : x.toRingHom (algebraMap A D a) = y.toRingHom (f a) := by simp [y]
    refine ⟨⟨hp.lift y.toRingHom x.toRingHom u, fun s => ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    rw [IsScalarTower.algebraMap_apply S B E, hp.lift_algebraMap, y.commutes']
theorem of_vertical (hp : IsChange σ p)
    (hp' : ∀ a, p (algebraMap A D a) = algebraMap B E (f a)) : IsChange f p := by
  refine ⟨hp', fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have u := hp.sol_ext (x := x.restrictScalars S) (y := y.restrictScalars S) (DFunLike.congr_fun e)
    exact Sol.ext fun a => by exact DFunLike.congr_fun u a
  · let t := g.comp (algebraMap S B)
    have ec (r : R) : x.toRingHom (algebraMap R D r) = t (σ r) := by
      rw [IsScalarTower.algebraMap_apply R A D, x.commutes', RingHom.comp_apply, h.commutes]; rfl
    let y := hp.lift t x.toRingHom ec
    refine ⟨⟨y, ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    change ∀ b, (y.comp (algebraMap B E)) b = g b
    refine DFunLike.congr_fun (h.hom_ext ?_ ?_)
    · intro s
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hp.lift_algebraMap]
      rfl
    · intro a
      rw [RingHom.comp_apply, ← hp', hp.lift_apply, x.commutes']
      rfl
end Vertical
section Unique
variable {B' : Type} [CommRing B'] [Algebra S B'] {f' : A →+* B'} (h' : IsChange σ f')
def compareHom : B →ₐ[S] B' where
  __ := h.lift (algebraMap S B') f' h'.commutes
  commutes' _ := h.lift_algebraMap ..
@[simp] theorem compareHom_apply (a : A) : h.compareHom h' (f a) = f' a := h.lift_apply ..
theorem compareHom_inv :
    (h'.compareHom h).comp (h.compareHom h') = AlgHom.id S B := by
  suffices ((h'.compareHom h).comp (h.compareHom h')).toRingHom = RingHom.id B from
    DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
  apply h.hom_ext <;> simp
def compare : B ≃ₐ[S] B' :=
  AlgEquiv.ofAlgHom (h.compareHom h') (h'.compareHom h)
    (h'.compareHom_inv h) (h.compareHom_inv h')
@[simp] theorem compare_apply (a : A) : h.compare h' (f a) = f' a := h.compareHom_apply ..
@[simp] theorem compare_symm : (h.compare h').symm = h'.compare h := rfl
end Unique
section Tensor
variable [Algebra R S]
theorem tensor (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    IsChange (algebraMap R S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom :=
  ⟨by intro; simp [← IsScalarTower.algebraMap_apply],
    fun _ => Sol.tensorEquiv.bijective⟩
variable (h : IsChange (algebraMap R S) f)
def tensorEquiv : S ⊗[R] A ≃ₐ[S] B :=
  (tensor R S A).compare h
@[simp] theorem tensorEquiv_tmul (s : S) (a : A) :
    h.tensorEquiv (s ⊗ₜ[R] a) = s • f a := by
  have : h.tensorEquiv (1 ⊗ₜ[R] a) = f a := (tensor R S A).compare_apply h a
  rw [← this, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
theorem of_tensorEquiv (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    IsChange (algebraMap R S) f := by
  have : f = e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
    DFunLike.ext _ _ fun a => (he a).symm
  rw [this]
  exact (ofEquiv e).comp (tensor R S A)
end Tensor
include h in
theorem induction {motive : B → Prop}
    (smul : ∀ s : S, ∀ a : A, motive (s • f a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  obtain ⟨b,rfl⟩ := h.tensorEquiv.surjective b
  induction b using z7TensorInd120 with
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul => rw [h.tensorEquiv_tmul]; apply smul
section Basis
variable {ι : Type*}
def basis (b : Basis ι R A) : Basis ι S B := by
  letI := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv
@[simp] theorem basis_apply (b : Basis ι R A) (i : ι) :
    h.basis b i = f (b i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  exact (tensor R S A).compare_apply h' _
theorem basis_repr (b : Basis ι R A) (a : A) (i : ι) :
    (h.basis b).repr (f a) i = σ (b.repr a i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have : h'.tensorEquiv.toLinearEquiv.symm (f a) = 1 ⊗ₜ[R] a := by
    apply h'.tensorEquiv.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor R S A).compare_apply h' _).symm
  rw [this, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl
theorem of_basis (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r)) (hc : ∀ i, f (b i) = c i) :
    IsChange σ f := by
  let := σ.toAlgebra
  let u : S ⊗[R] A →ₐ[S] B :=
    { (tensor R S A).lift (algebraMap S B) f comm with
      commutes' := (tensor R S A).lift_algebraMap _ _ _ }
  have hu (a : A) : u (1 ⊗ₜ[R] a) = f a := (tensor R S A).lift_apply _ _ comm a
  have e : u.toLinearMap = ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap := by
    refine (b.baseChange S).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.baseChange_apply]
    exact (hu _).trans (hc _)
  have bij : Function.Bijective u := by
    change Function.Bijective u.toLinearMap
    rw [e]
    exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
  exact of_tensorEquiv (AlgEquiv.ofBijective u bij) hu
end Basis
include h in
theorem injective [Module.Free R A] (hi : Function.Injective σ) :
    Function.Injective f := by
  let b := Module.Free.chooseBasis R A
  intro x y e
  apply b.repr.injective
  ext i
  apply hi
  rw [← h.basis_repr, ← h.basis_repr, e]
include h in
theorem surjective (hs : Function.Surjective σ) : Function.Surjective f := by
  intro b
  induction b using h.induction with
  | smul s a =>
    obtain ⟨r,rfl⟩ := hs s
    exact ⟨_, h.smul r a⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_, map_add f x y⟩
def solHomeomorph [TopologicalSpace K] [IsTopologicalRing K] (g : S →+* K) :
    Sol g B ≃ₜ Sol (g.comp σ) A where
  toEquiv := h.sol g
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  continuous_invFun := by
    change Continuous (h.sol g).symm
    refine (Sol.continuous_iff _).mpr fun b => ?_
    induction b using h.induction with
    | smul =>
      simp only [Sol.map_smul, sol_symm_apply]
      exact continuous_const.mul (Sol.continuous_apply _)
    | add _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy
end IsChange
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module TensorProduct
variable {k K E : Type} [Field k] [Field K] [Field E]
  {S : Type} [CommRing S]
namespace Line
theorem ext {L M : Line k} (h : L.d = M.d) : L = M := by
  cases L; cases M; cases h; rfl
structure Change (σ : k →+* K) (L : Line k) (M : Line K) : Prop where
  d : M.d = L.d.map σ
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
theorem change (L : Line k) (σ : k →+* K) : Change σ L (L.map σ) := ⟨rfl⟩
namespace Change
theorem id (L : Line k) : Change (RingHom.id k) L L := ⟨by simp⟩
theorem comp (h' : Change τ M N) (h : Change σ L M) : Change (τ.comp σ) L N :=
  ⟨by rw [h'.d, h.d, Polynomial.map_map]⟩
variable (h : Change σ L M)
include h
theorem eq : M = L.map σ := ext h.d
theorem eval₂_d (g : K →+* S) (z : S) : M.d.eval₂ g z = L.d.eval₂ (g.comp σ) z := by
  rw [h.d, eval₂_map]
theorem poles (ι : K →+* ℂ) : M.poles ι = L.poles (ι.comp σ) := by
  ext z
  rw [M.mem_poles, L.mem_poles, h.eval₂_d]
def sol : Sol ((algebraMap K M.R).comp σ) L.R :=
  L.eval _ M.t (by
    rw [← h.eval₂_d]
    exact M.eval_isUnit ⟨RingHom.id _, fun _ => rfl⟩)
def hom : L.R →+* M.R := h.sol.toRingHom
@[simp] theorem hom_t : h.hom L.t = M.t := L.eval_t ..
@[simp] theorem hom_base (a : k) : h.hom (algebraMap k L.R a) = algebraMap K M.R (σ a) :=
  h.sol.commutes _
@[simp] theorem hom_poly (p : k[X]) :
    h.hom (algebraMap k[X] L.R p) = algebraMap K[X] M.R (p.map σ) := by
  let y : Sol (algebraMap K M.R) M.R := ⟨RingHom.id _, fun _ => rfl⟩
  change h.sol _ = y (algebraMap K[X] M.R (p.map σ))
  rw [L.sol_poly, M.sol_poly, eval₂_map, show h.sol L.t = M.t from h.hom_t]
  rfl
theorem isChange : IsChange σ h.hom := by
  refine ⟨h.hom_base, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · apply M.sol_ext
    rw [← h.hom_t]
    exact DFunLike.congr_fun e L.t
  · refine ⟨M.eval g (x L.t) (by rw [h.eval₂_d]; exact L.eval_isUnit x), L.sol_ext ?_⟩
    simp [Sol.pre]
theorem injective : Function.Injective h.hom := h.isChange.injective σ.injective
end Change
theorem hom_ext (L : Line k) {f g : L.R →+* S}
    (hb : ∀ r, f (algebraMap k L.R r) = g (algebraMap k L.R r)) (ht : f L.t = g L.t) :
    f = g := by
  have : (⟨f,hb⟩ : Sol (g.comp (algebraMap k L.R)) L.R) = ⟨g, fun _ => rfl⟩ :=
    L.sol_ext ht
  exact congrArg Sol.toRingHom this
theorem Change.hom_id (L : Line k) : (Change.id L).hom = RingHom.id L.R :=
  L.hom_ext (by simp) (by simp)
@[simp] theorem poles_map (L : Line k) (σ : k →+* K) (ι : K →+* ℂ) :
    (L.map σ).poles ι = L.poles (ι.comp σ) :=
  (L.change σ).poles ι
@[simp] theorem map_id (L : Line k) : L.map (RingHom.id k) = L := (Change.id L).eq.symm
end Line
variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}
namespace Cover
structure Change (σ : k →+* K) (A : Cover L) (B : Cover M) extends A →+* B where
  line : Line.Change σ L M
  isChangeR : IsChange line.hom toRingHom
variable {A : Cover L} {B : Cover M} {C : Cover N}
namespace Change
instance : FunLike (Change σ A B) A B where
  coe e := e.toRingHom
  coe_injective := by
    rintro ⟨e,_⟩ ⟨f,_⟩ h
    have : e = f := DFunLike.coe_injective h
    cases this; rfl
instance : RingHomClass (Change σ A B) A B where
  map_zero e := map_zero e.toRingHom
  map_add e := map_add e.toRingHom
  map_one e := map_one e.toRingHom
  map_mul e := map_mul e.toRingHom
variable (e : Change σ A B)
@[simp] theorem coe_toRingHom : ⇑e.toRingHom = e := rfl
theorem isChange : IsChange σ e.toRingHom := e.line.isChange.vertical e.isChangeR
@[simp] theorem map_L (r : L.R) :
    e (algebraMap L.R A r) = algebraMap M.R B (e.line.hom r) :=
  e.isChangeR.commutes r
@[simp] theorem map_t : e A.t = B.t := by simp [t]
@[simp] theorem map_base (r : k) : e (algebraMap k A r) = algebraMap K B (σ r) :=
  e.isChange.commutes r
@[simp] theorem map_poly (p : k[X]) :
    e (algebraMap k[X] A p) = algebraMap K[X] B (p.map σ) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, map_L, e.line.hom_poly,
    ← IsScalarTower.algebraMap_apply]
theorem smul (r : k) (a : A) : e (r • a) = σ r • e a := e.isChange.smul r a
theorem injective : Function.Injective e := e.isChange.injective σ.injective
theorem surjective (h : Function.Surjective σ) : Function.Surjective e :=
  e.isChange.surjective h
def basis {ι : Type*} (b : Basis ι L.R A) : Basis ι M.R B := e.isChangeR.basis b
@[simp] theorem basis_apply {ι : Type*} (b : Basis ι L.R A) (i : ι) :
    e.basis b i = e (b i) := e.isChangeR.basis_apply b i
theorem basis_repr {ι : Type*} (b : Basis ι L.R A) (a : A) (i : ι) :
    (e.basis b).repr (e a) i = e.line.hom (b.repr a i) :=
  e.isChangeR.basis_repr b a i
include e in theorem deg : B.deg = A.deg := by
  change finrank M.R B = A.deg
  simpa using finrank_eq_card_basis (e.basis A.basis)
def pt (ι : K →+* S) : B.Pt ι ≃ A.Pt (ι.comp σ) := e.isChange.sol ι
@[simp] theorem pt_apply (ι : K →+* S) (p : B.Pt ι) (a : A) : e.pt ι p a = p (e a) := rfl
@[simp] theorem pt_symm_apply (ι : K →+* S) (p : A.Pt (ι.comp σ)) (a : A) :
    (e.pt ι).symm p (e a) = p a :=
  e.isChange.sol_symm_apply ι p a
@[simp] theorem z_pt (ι : K →+* S) (p : B.Pt ι) : A.z (e.pt ι p) = B.z p := by simp [z]
@[simp] theorem z_pt_symm (ι : K →+* S) (p : A.Pt (ι.comp σ)) :
    B.z ((e.pt ι).symm p) = A.z p := by
  rw [← e.z_pt, Equiv.apply_symm_apply]
def fiber (ι : K →+* S) (z : S) : B.Fiber ι z ≃ A.Fiber (ι.comp σ) z :=
  Equiv.subtypeEquiv (e.pt ι) (by simp)
@[simp] theorem fiber_apply (ι : K →+* S) (z : S) (p : B.Fiber ι z) :
    (e.fiber ι z p).val = e.pt ι p.val := rfl
@[simp] theorem fiber_symm_apply (ι : K →+* S) (z : S) (p : A.Fiber (ι.comp σ) z) :
    ((e.fiber ι z).symm p).val = (e.pt ι).symm p.val := rfl
section Homeomorph
variable [TopologicalSpace S] [IsTopologicalRing S] {ι : K →+* S} {ι₀ : k →+* S}
def homeo (h : ι.comp σ = ι₀) : B.Pt ι ≃ₜ A.Pt ι₀ :=
  (e.isChange.solHomeomorph ι).trans
    { toFun := fun p => p.ofEq h
      invFun := fun p => p.ofEq h.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
      continuous_invFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _ }
@[simp] theorem homeo_apply (h : ι.comp σ = ι₀) (p : B.Pt ι) (a : A) :
    e.homeo h p a = p (e a) := rfl
@[simp] theorem homeo_symm_apply (h : ι.comp σ = ι₀) (p : A.Pt ι₀) (a : A) :
    (e.homeo h).symm p (e a) = p a :=
  DFunLike.congr_fun ((e.homeo h).apply_symm_apply p) _
@[simp] theorem z_homeo (h : ι.comp σ = ι₀) (p : B.Pt ι) :
    A.z (e.homeo h p) = B.z p := by simp [z]
@[simp] theorem z_homeo_symm (h : ι.comp σ = ι₀) (p : A.Pt ι₀) :
    B.z ((e.homeo h).symm p) = A.z p := by
  rw [← e.z_homeo h, Homeomorph.apply_symm_apply]
end Homeomorph
section Tensor
variable [Algebra k K]
def tensorEquiv (e : Change (algebraMap k K) A B) : K ⊗[k] A ≃ₐ[K] B :=
  e.isChange.tensorEquiv
@[simp] theorem tensorEquiv_tmul (e : Change (algebraMap k K) A B) (x : K) (a : A) :
    e.tensorEquiv (x ⊗ₜ[k] a) = x • e a :=
  e.isChange.tensorEquiv_tmul _ _
end Tensor
def ofIsChange (h : Line.Change σ L M) (f : A →+* B) (hf : IsChange σ f)
    (ht : f A.t = B.t) : Change σ A B where
  toRingHom := f
  line := h
  isChangeR := by
    refine h.isChange.of_vertical hf ?_
    change ∀ r, (f.comp (algebraMap L.R A)) r = ((algebraMap M.R B).comp h.hom) r
    refine DFunLike.congr_fun (L.hom_ext ?_ ?_)
    · intro r
      simp [← IsScalarTower.algebraMap_apply, hf.commutes]
    · simpa [t] using ht
def comp (d : Change τ B C) (e : Change σ A B) : Change (τ.comp σ) A C :=
  ofIsChange (d.line.comp e.line) _ (d.isChange.comp e.isChange) (by simp)
@[simp] theorem comp_apply (d : Change τ B C) (e : Change σ A B) (a : A) :
    d.comp e a = d (e a) := rfl
def ofEquiv {A' : Cover L} (f : A ≃ₐ[L.R] A') : Change (RingHom.id k) A A' where
  toRingHom := f.toAlgHom.toRingHom
  line := Line.Change.id L
  isChangeR := by
    rw [Line.Change.hom_id]
    exact .ofEquiv f
@[simp] theorem ofEquiv_apply {A' : Cover L} (f : A ≃ₐ[L.R] A') (a : A) :
    ofEquiv f a = f a := rfl
def id (A : Cover L) : Change (RingHom.id k) A A := ofEquiv (AlgEquiv.refl)
@[simp] theorem id_apply (a : A) : id A a = a := rfl
def ofEq {σ' : k →+* K} (h : σ = σ') : Change σ' A B where
  toRingHom := e.toRingHom
  line := h ▸ e.line
  isChangeR := by subst σ'; exact e.isChangeR
@[simp] theorem ofEq_apply {σ' : k →+* K} (h : σ = σ') (a : A) :
    e.ofEq h a = e a := rfl
variable {A' : Cover L} {B' : Cover M}
theorem hom_ext {f g : B →ₐ[M.R] B'} (h : ∀ a, f (e a) = g (e a)) : f = g := by
  have p : f.toRingHom = g.toRingHom := e.isChangeR.hom_ext (by simp) h
  exact DFunLike.ext _ _ fun _ => by exact DFunLike.congr_fun p _
def lift (f : A →+* B')
    (hf : ∀ r, f (algebraMap L.R A r) = algebraMap M.R B' (e.line.hom r)) :
    B →ₐ[M.R] B' where
  __ := e.isChangeR.lift (algebraMap M.R B') f hf
  commutes' := e.isChangeR.lift_algebraMap _ _ _
@[simp] theorem lift_apply (f : A →+* B') (hf) (a : A) :
    e.lift f hf (e a) = f a := e.isChangeR.lift_apply _ f hf a
def hom (e' : Change σ A' B') (f : A →ₐ[L.R] A') : B →ₐ[M.R] B' :=
  e.lift (e'.toRingHom.comp f.toRingHom) (by simp)
@[simp] theorem hom_apply (e' : Change σ A' B') (f : A →ₐ[L.R] A') (a : A) :
    e.hom e' f (e a) = e' (f a) := by simp [hom]
def equiv (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') : B ≃ₐ[M.R] B' :=
  AlgEquiv.ofAlgHom (e.hom e' f.toAlgHom) (e'.hom e f.symm.toAlgHom)
    (e'.hom_ext (by simp)) (e.hom_ext (by simp))
@[simp] theorem equiv_apply (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') (a : A) :
    e.equiv e' f (e a) = e' (f a) :=
  e.hom_apply e' f.toAlgHom a
@[simp] theorem equiv_symm (e' : Change σ A' B') (f : A ≃ₐ[L.R] A') :
    (e.equiv e' f).symm = e'.equiv e f.symm := rfl
def compare (e' : Change σ A B') : B ≃ₐ[M.R] B' := e.equiv e' .refl
@[simp] theorem compare_apply (e' : Change σ A B') (a : A) :
    e.compare e' (e a) = e' a := e.equiv_apply _ _ _
@[simp] theorem compare_symm (e' : Change σ A B') :
    (e.compare e').symm = e'.compare e := rfl
@[simp] theorem pt_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : B'.Pt ι) :
    e.pt ι (pull (e.hom e' f) p) = pull f (e'.pt ι p) := by
  apply Sol.ext; intro a; simp
@[simp] theorem pt_symm_pull (e' : Change σ A' B') (f : A →ₐ[L.R] A')
    (ι : K →+* S) (p : A'.Pt (ι.comp σ)) :
    (e.pt ι).symm (pull f p) = pull (e.hom e' f) ((e'.pt ι).symm p) := by
  apply (e.pt ι).injective; simp
end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.IsChange
open TensorProduct
variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] {f : A →+* B}
theorem finite (h : IsChange σ f) [Module.Finite R A] : Module.Finite S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .equiv h.tensorEquiv.toLinearEquiv
theorem etale (h : IsChange σ f) [Algebra.Etale R A] : Algebra.Etale S B := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv
end OAI.NumberTheory.Transcendence.IsChange
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial TensorProduct
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {M : Line K} {σ : k →+* K} (A : Cover L)
section OfChange
variable (h : Line.Change σ L M)
  {B : Type} [CommRing B] [Algebra K B] {f : A →+* B} (hf : IsChange σ f)
def ofChangeHom : M.R →+* B :=
  h.isChange.lift (algebraMap K B) (f.comp (algebraMap L.R A)) fun r => by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hf.commutes]
theorem ofChangeHom_base (r : K) :
    A.ofChangeHom h hf (algebraMap K M.R r) = algebraMap K B r :=
  h.isChange.lift_algebraMap ..
theorem ofChangeHom_hom (r : L.R) :
    A.ofChangeHom h hf (h.hom r) = f (algebraMap L.R A r) :=
  h.isChange.lift_apply ..
def ofChange : Cover M := by
  letI := (A.ofChangeHom h hf).toAlgebra
  letI : IsScalarTower K M.R B :=
    .of_algebraMap_eq fun r => (A.ofChangeHom_base h hf r).symm
  have hb : IsChange h.hom f :=
    h.isChange.of_vertical hf (fun r => (A.ofChangeHom_hom h hf r).symm)
  letI := Algebra.compHom B (algebraMap K[X] M.R)
  exact {
    carrier := B
    towerPoly := .of_algebraMap_eq fun _ => rfl
    finite := hb.finite
    etale := hb.etale }
def ofChangeChange : Change σ A (A.ofChange h hf) :=
  Change.ofIsChange h f hf (by
    change f (algebraMap L.R A L.t) = A.ofChangeHom h hf M.t
    rw [← h.hom_t, ofChangeHom_hom])
end OfChange
section Tensor
variable (K) [Algebra k K]
end Tensor
def mapTo (h : Line.Change σ L M) : Cover M :=
  letI := σ.toAlgebra
  A.ofChange h (IsChange.tensor k K A)
def changeTo (h : Line.Change σ L M) : Change σ A (A.mapTo h) :=
  letI := σ.toAlgebra
  A.ofChangeChange h (IsChange.tensor k K A)
def map (σ : k →+* K) : Cover (L.map σ) := A.mapTo (L.change σ)
def change (σ : k →+* K) : Change σ A (A.map σ) := A.changeTo (L.change σ)
@[simp] theorem deg_map (σ : k →+* K) : (A.map σ).deg = A.deg := (A.change σ).deg
section Restrict
variable [Algebra k K]
theorem isChange_base (h : Line.Change (algebraMap k K) L M) :
    letI := h.hom.toAlgebra
    IsChange (algebraMap k L.R) (algebraMap K M.R) := by
  let := h.hom.toAlgebra
  refine ⟨fun r => (h.hom_base r).symm, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have : x.toRingHom = y.toRingHom := h.isChange.hom_ext
      (DFunLike.congr_fun e) fun r => (x.commutes r).trans (y.commutes r).symm
    exact Sol.ext fun _ => by exact DFunLike.congr_fun this _
  · exact ⟨⟨h.isChange.lift x.toRingHom g (fun r => (x.commutes r).symm),
       fun r => h.isChange.lift_apply ..⟩, Sol.ext fun a => h.isChange.lift_algebraMap ..⟩
variable [CharZero k] [FiniteDimensional k K]
theorem finite_etale_extension : Algebra.Etale k K := by
  have : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  have : Algebra.FinitePresentation k K :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}
variable (h : Line.Change (algebraMap k K) L M)
  (B : Cover M)
def restrict : Cover L := by
  letI := h.hom.toAlgebra
  letI := Algebra.compHom B h.hom
  have : IsScalarTower L.R M.R B := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale k K := finite_etale_extension
  have hb : IsChange (algebraMap k L.R) (algebraMap K M.R) := isChange_base h
  have : Module.Finite L.R M.R := hb.finite
  have : Algebra.Etale L.R M.R := hb.etale
  have : Module.Finite L.R B := .trans M.R _
  have : Algebra.Etale L.R B := .comp _ M.R _
  exact Cover.ofRing L B
theorem restrict_algebraMap (a : k) :
    (algebraMap k (B.restrict h) a : B) = algebraMap K B (algebraMap k K a) := by
  change algebraMap M.R B (h.hom (algebraMap k L.R a)) = _
  rw [h.hom_base, ← IsScalarTower.algebraMap_apply]
theorem restrict_t : ((B.restrict h).t : B) = B.t :=
  congrArg (algebraMap M.R B) h.hom_t
variable {S : Type} [CommRing S] {ι : K →+* S}
def restrictPt (p : B.Pt ι) : (B.restrict h).Pt (ι.comp (algebraMap k K)) :=
  ⟨p.toRingHom, fun r => by rw [restrict_algebraMap]; exact p.commutes _⟩
theorem z_restrictPt (p : B.Pt ι) :
    (B.restrict h).z (B.restrictPt h p) = B.z p :=
  congrArg p (B.restrict_t h)
theorem injective_restrictPt : Function.Injective (B.restrictPt h (ι := ι)) :=
  fun _ _ e => Sol.ext fun b => DFunLike.congr_fun e (show B.restrict h from b)
theorem continuous_restrictPt [TopologicalSpace S] :
    Continuous (B.restrictPt h (ι := ι)) :=
  (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
end Restrict
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Module Polynomial
variable {R A S B K : Type} [CommRing R] [CommRing A] [CommRing S]
  [CommRing B] [Field K] [Algebra R A] [Algebra S B]
  {σ : R →+* S} {τ : R →+* K}
namespace IsChange
variable {f : A →+* B} (h : IsChange σ f)
theorem leftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) (a : A) :
    Algebra.leftMulMatrix (h.basis b) (f a) = (Algebra.leftMulMatrix b a).map σ := by
  ext i j
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, h.basis_apply, ← map_mul,
    h.basis_repr, Algebra.leftMulMatrix_eq_repr_mul]
include h
variable [Module.Free R A] [Module.Finite R A]
theorem trace (a : A) : σ (Algebra.trace R A a) = Algebra.trace S B (f a) := by
  classical
  let b := Free.chooseBasis R A
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (h.basis b),
    h.leftMulMatrix]
  simp [Matrix.trace]
theorem charpoly [Module.Free S B] [Module.Finite S B] (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = (Algebra.lmul S B (f a)).charpoly := by
  classical
  let b := Free.chooseBasis R A
  rw [← LinearMap.charpoly_toMatrix _ b,
    ← LinearMap.charpoly_toMatrix _ (h.basis b),
    ← Algebra.leftMulMatrix_apply, ← Algebra.leftMulMatrix_apply,
    h.leftMulMatrix, Matrix.charpoly_map]
end IsChange
namespace Sol
variable {I J : Type}
def evalMap (x : I → Sol σ A) : A →+* (I → S) :=
  RingHom.pi fun i => (x i).toRingHom
@[simp] theorem evalMap_apply (x : I → Sol σ A) (a : A) (i : I) :
    evalMap x a i = x i a := rfl
def IsSplitting (x : I → Sol σ A) : Prop := IsChange σ (evalMap x)
namespace IsSplitting
variable {x : I → Sol σ A} (h : IsSplitting x)
theorem isChange (h : IsSplitting x) : IsChange σ (evalMap x) := h
def basis (b : Basis J R A) : Basis J S (I → S) := h.isChange.basis b
@[simp] theorem basis_apply (b : Basis J R A) (j : J) (i : I) :
    h.basis b j i = x i (b j) := by simp [basis]
theorem of_basis (b : Basis J R A) (c : Basis J S (I → S))
    (hc : ∀ j i, c j i = x i (b j)) : IsSplitting x :=
  IsChange.of_basis b c (by intro; ext; exact Sol.commutes ..) (fun j => funext fun i => (hc j i).symm)
include h in
theorem reindex (e : J ≃ I) : IsSplitting (fun j => x (e j)) := by
  have he := IsChange.ofEquiv (AlgEquiv.piCongrLeft' S (fun _ : I => S) e.symm)
  exact he.comp h.isChange
include h in
theorem injective [Nontrivial S] : Function.Injective x := by
  classical
  intro i j hij
  have H (b : I → S) : b i = b j := by
    induction b using h.isChange.induction with
    | smul => simp [hij]
    | add _ _ h₁ h₂ => simp [h₁,h₂]
  by_contra hne
  simpa [hne] using H (Pi.single j 1)
variable [Fintype I]
theorem leftMulMatrix_pi [DecidableEq I] (a : I → S) :
    Algebra.leftMulMatrix (Pi.basisFun S I) a = Matrix.diagonal a := by
  ext
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.single_apply, Matrix.diagonal_apply]
theorem iff_isUnit_det [DecidableEq I] (b : Basis I R A) :
    IsSplitting x ↔ IsUnit (Matrix.of fun i j => x i (b j)).det := by
  let v : I → I → S := fun j i => x i (b j)
  let c := Pi.basisFun S I
  have hv : Matrix.of (fun i j => x i (b j)) = c.toMatrix v := by
    ext; simp [c, Basis.toMatrix_apply, v]
  rw [hv]
  change IsSplitting x ↔ IsUnit (c.det v)
  constructor
  · intro h'
    have : v = h'.basis b := by ext; simp [v]
    rw [this]
    exact c.isUnit_det _
  · intro h'
    obtain ⟨hl, hs⟩ := c.is_basis_iff_det.mpr h'
    exact of_basis b (.mk hl hs.ge) (by simp [v])
variable [Module.Free R A] [Module.Finite R A]
include h
theorem trace (a : A) : σ (Algebra.trace R A a) = ∑ i, x i a := by
  classical
  rw [h.isChange.trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  rfl
theorem charpoly (a : A) :
    (Algebra.lmul R A a).charpoly.map σ = ∏ i, (X - C (x i a)) := by
  classical
  rw [h.isChange.charpoly,
    ← LinearMap.charpoly_toMatrix _ (Pi.basisFun S I),
    ← Algebra.leftMulMatrix_apply, leftMulMatrix_pi, Matrix.charpoly_diagonal]
  rfl
theorem card [Nontrivial S] : Fintype.card I = finrank R A := by
  have : Nontrivial R := σ.domain_nontrivial
  simpa using finrank_eq_card_basis (h.basis (Module.finBasis R A))
end IsSplitting
theorem linearIndependent (b : Basis J R A) :
    LinearIndependent K (fun x : Sol τ A => (fun j => x (b j))) := by
  let := τ.toAlgebra
  change LinearIndependent K (fun x : Sol (algebraMap R K) A => (fun j => x (b j)))
  let f : (A →ₗ[R] K) →ₗ[K] J → K := ⟨⟨fun u j => u (b j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := fun _ _ e => b.ext (congrFun e)
  exact ((linearIndependent_algHom_toLinearMap R A K).map' f
    (LinearMap.ker_eq_bot.mpr hf)).comp equivAlgHom equivAlgHom.injective
section Field
variable [Module.Free R A] [Module.Finite R A]
theorem finite (τ : R →+* K) : Finite (Sol τ A) :=
  (linearIndependent (Free.chooseBasis R A)).finite
theorem card_le (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) ≤ finrank R A := by
  have : Nontrivial R := τ.domain_nontrivial
  simpa using (linearIndependent (τ := τ) (Module.finBasis R A)).fintype_card_le_finrank
namespace IsSplitting
variable {x : I → Sol τ A} [Fintype I]
theorem of_injective (hi : Function.Injective x) (hc : Fintype.card I = finrank R A) :
    IsSplitting x := by
  classical
  have : Nontrivial R := τ.domain_nontrivial
  let b := (Module.finBasis R A).reindex (Fintype.equivFinOfCardEq hc).symm
  rw [iff_isUnit_det b, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (linearIndependent b).comp x hi
theorem bijective (h : IsSplitting x) : Function.Bijective x := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective)
      (h.card.symm ▸ card_le τ)⟩
theorem card_sol (h : IsSplitting x) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A :=
  (Fintype.card_congr (Equiv.ofBijective x h.bijective).symm).trans h.card
end IsSplitting
open TensorProduct
theorem card_of_finiteSplit [Algebra R K] [Algebra.IsFiniteSplit K (K ⊗[R] A)]
    [Fintype (Sol (algebraMap R K) A)] :
    Fintype.card (Sol (algebraMap R K) A) = finrank R A := by
  obtain ⟨n,⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K (K ⊗[R] A)
  have h := (IsChange.ofEquiv e).comp (IsChange.tensor R K A)
  let f := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  let x (i : Fin n) : Sol (algebraMap R K) A :=
    ⟨(Pi.evalRingHom (fun _ => K) i).comp f, fun r => congrFun (h.commutes r) i⟩
  have : IsSplitting x := h
  exact this.card_sol
variable [Algebra.Etale R A] [IsAlgClosed K]
theorem card (τ : R →+* K) [Fintype (Sol τ A)] :
    Fintype.card (Sol τ A) = finrank R A := by
  let := τ.toAlgebra
  change Fintype.card (Sol (algebraMap R K) A) = _
  exact card_of_finiteSplit
theorem isSplitting (τ : R →+* K) : IsSplitting (fun x : Sol τ A => x) := by
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact .of_injective (fun _ _ h => h) (card τ)
theorem exists_isSplitting [Fintype I] (b : Basis I R A) (τ : R →+* K) :
    ∃ x : I → Sol τ A, IsSplitting x := by
  have : Nontrivial R := τ.domain_nontrivial
  have : Finite (Sol τ A) := finite τ
  let := Fintype.ofFinite (Sol τ A)
  exact ⟨_, (isSplitting τ).reindex (Fintype.equivOfCardEq
    (by rw [card τ, finrank_eq_card_basis b]))⟩
end Field
end Sol
open scoped Matrix
variable {I J : Type}
theorem Sol.IsSplitting.discr [Fintype I] [DecidableEq I]
    [Module.Free R A] [Module.Finite R A]
    {x : I → Sol σ A} (h : Sol.IsSplitting x) (v : I → A) :
    σ (Algebra.discr R v) = (Matrix.of fun i j => x i (v j)).det ^ 2 := by
  rw [Algebra.discr_def, RingHom.map_det, sq]
  let M := Matrix.of fun i j => x i (v j)
  have : σ.mapMatrix (Algebra.traceMatrix R v) = Mᵀ * M := by
    ext i j
    change σ (Algebra.traceMatrix R v i j) = _
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h.trace, Matrix.mul_apply, M]
  rw [this, Matrix.det_mul, Matrix.det_transpose]
namespace EtaleTrace
theorem isUnit_of_map_ne_zero (r : R)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (τ : R →+* K), τ r ≠ 0) :
    IsUnit r := by
  by_contra hn
  obtain ⟨m,hm,le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {r}) (mt Ideal.span_singleton_eq_top.mp hn)
  let := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  apply h K ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m))
  have : Ideal.Quotient.mk m r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span rfl))
  simp [this]
theorem isUnit_discr [Algebra.Etale R A] [Fintype I] [DecidableEq I] (b : Basis I R A) :
    IsUnit (Algebra.discr R b) := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  refine isUnit_of_map_ne_zero _ fun K _ _ τ => ?_
  obtain ⟨x,h⟩ := Sol.exists_isSplitting b τ
  rw [h.discr]
  exact ((Sol.IsSplitting.iff_isUnit_det b).mp h).pow 2 |>.ne_zero
def Dual (b c : Basis I R A) : Prop :=
  ∀ a i, Algebra.trace R A (a * c i) = b.repr a i
theorem dual_iff [DecidableEq I] (b c : Basis I R A) :
    Dual b c ↔ ∀ i j, Algebra.trace R A (b i * c j) = if i = j then 1 else 0 := by
  constructor
  · intro h i j; rw [h (b i) j, Basis.repr_self, Finsupp.single_apply]
  · intro h a i
    have H : Algebra.traceForm R A (c i) = b.coord i := by
      refine b.ext fun j => ?_
      rw [Algebra.traceForm_apply, mul_comm, h]
      simp [Finsupp.single_apply]
    rw [mul_comm, ← Algebra.traceForm_apply, H]
    rfl
theorem exists_dual_of_discr [Fintype I] [DecidableEq I]
    (b : Basis I R A) (h : IsUnit (Algebra.discr R b)) :
    ∃ c : Basis I R A, Dual b c := by
  have hM : IsUnit (LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A)).det := by
    have eq : LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R A) =
        Algebra.traceMatrix R b := by
      ext i j
      rw [LinearMap.toMatrix_apply, Algebra.traceMatrix_apply]
      simp [Algebra.traceForm_apply, mul_comm]
    rw [eq, ← Algebra.discr_def]
    exact h
  let e := LinearEquiv.ofIsUnitDet hM
  refine ⟨b.dualBasis.map e.symm, fun a i => ?_⟩
  rw [mul_comm, ← Algebra.traceForm_apply, Basis.map_apply]
  change e _ a = _
  rw [LinearEquiv.apply_symm_apply]
  simp
theorem exists_dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    ∃ c : Basis I R A, Dual b c := by
  classical
  let := Fintype.ofFinite I
  exact exists_dual_of_discr b (isUnit_discr b)
def dual [Finite I] [Algebra.Etale R A] (b : Basis I R A) : Basis I R A :=
  (exists_dual b).choose
theorem dual_spec [Finite I] [Algebra.Etale R A] (b : Basis I R A) :
    Dual b (dual b) :=
  (exists_dual b).choose_spec
namespace Dual
variable {b c : Basis I R A} (d : Dual b c)
include d
theorem symm : Dual c b := by
  classical
  rw [dual_iff] at *
  intro i j
  rw [mul_comm, d, eq_comm (a := j)]
theorem trace (a : A) (i : I) : Algebra.trace R A (a * c i) = b.repr a i := d _ _
theorem ext {a a' : A} (h : ∀ y, Algebra.trace R A (a * y) = Algebra.trace R A (a' * y)) :
    a = a' :=
  b.repr.injective <| Finsupp.ext fun i => by rw [← d.trace, ← d.trace]; exact h _
theorem unique {c' : Basis I R A} (d' : Dual b c') : c = c' := by
  ext i
  exact d.ext fun y => by rw [mul_comm, d.trace, mul_comm, d'.trace]
theorem transpose (a : A) (i j : I) :
    b.repr (a * b i) j = c.repr (a * c j) i := by
  rw [← d.trace, ← d.symm.trace, mul_right_comm]
theorem change {f : A →+* B} (h : IsChange σ f) [Finite I] :
    Dual (h.basis b) (h.basis c) := by
  classical
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [dual_iff] at *
  intro i j
  rw [h.basis_apply, h.basis_apply, ← map_mul, ← h.trace, d]
  split <;> simp
variable [Fintype I]
theorem sum_mul : ∑ i, b i * c i = 1 := by
  classical
  refine d.ext fun y => ?_
  rw [one_mul]
  conv_lhs =>
    rw [Finset.sum_mul, map_sum]
    arg 2; ext i
    rw [mul_comm, ← mul_assoc, d.trace]
  rw [Algebra.trace_eq_matrix_trace b y]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]
theorem casimir {V : Type} [AddCommMonoid V] [Module R V]
    (f : A →ₗ[R] A →ₗ[R] V) (a : A) :
    ∑ i, f (a * b i) (c i) = ∑ i, f (b i) (a * c i) := by
  conv_lhs =>
    arg 2; ext i
    rw [← b.sum_repr (a * b i)]
  conv_rhs =>
    arg 2; ext i
    rw [← c.sum_repr (a * c i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d.transpose]
  rw [Finset.sum_comm]
open KaehlerDifferential
theorem eq_mul (x y : Sol σ A) (a : A) :
    (∑ i, x (b i) * y (c i)) * x a = (∑ i, x (b i) * y (c i)) * y a := by
  let := σ.toAlgebra
  let f : A →ₗ[R] A →ₗ[R] S := LinearMap.mk₂ R (fun a b => x a * y b)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by rw [Sol.map_smul, mul_assoc, Algebra.smul_def]; rfl)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by rw [Sol.map_smul, mul_left_comm, Algebra.smul_def]; rfl)
  have e : ∑ i, x (a * b i) * y (c i) = ∑ i, x (b i) * y (a * c i) := d.casimir f a
  simpa only [Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc, mul_comm, mul_left_comm] using e
theorem dot_self (x : Sol σ A) : ∑ i, x (b i) * x (c i) = 1 := by
  simp only [← map_mul, ← map_sum, d.sum_mul, map_one]
theorem dot_zero [IsDomain S] {x y : Sol σ A} (h : x ≠ y) :
    ∑ i, x (b i) * y (c i) = 0 :=
  by_contra fun hn => h (Sol.ext fun a => mul_left_cancel₀ hn (d.eq_mul x y a))
end Dual
end EtaleTrace
namespace Sol.IsSplitting
variable [Fintype I] {x : I → Sol σ A} (h : Sol.IsSplitting x)
  {b c : Basis J R A} (d : EtaleTrace.Dual b c)
include h d
theorem repr (v : I → S) (j : J) [Finite J] :
    (h.basis b).repr v j = ∑ i, v i * x i (c j) := by
  classical
  rw [basis,
    ← (d.change h.isChange).trace, Algebra.trace_eq_matrix_trace (Pi.basisFun S I),
    leftMulMatrix_pi, Matrix.trace_diagonal]
  simp [Pi.mul_apply, evalMap_apply]
theorem coord [DecidableEq J] [Finite J] (j j' : J) :
    ∑ i, x i (b j) * x i (c j') = if j = j' then 1 else 0 := by
  simp only [← h.basis_apply b]
  rw [← h.repr d, Basis.repr_self, Finsupp.single_apply]
theorem dot [DecidableEq I] [Fintype J] (i i' : I) :
    ∑ j, x i (b j) * x i' (c j) = if i = i' then 1 else 0 := by
  have e := congrFun ((h.basis b).sum_repr (Pi.single i' 1)) i
  simp [Finset.sum_apply, h.repr d, Pi.single_apply] at e
  simpa only [mul_comm] using e
theorem matrix_mul [DecidableEq I] [Fintype J] :
    (Matrix.of fun i j => x i (b j)) * (Matrix.of fun j i => x i (c j)) = 1 := by
  ext i i'
  simp [Matrix.mul_apply, h.dot d, Matrix.one_apply]
end Sol.IsSplitting
variable [Module.Free R A] [Module.Finite R A]
namespace Sol.IsSplitting
variable {x : I → Sol σ A} (h : Sol.IsSplitting x)
include h
end Sol.IsSplitting
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Module Polynomial
variable {k K : Type} [Field k] [Field K] {L : Line k} (A : Cover L)
  {S : Type} [CommRing S] {ι : k →+* S} {z : S}
  {I J : Type}
def charpoly (a : A) : L.R[X] := (Algebra.lmul L.R A a).charpoly
def traceDual (b : Basis J L.R A) : Basis J L.R A :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual b
theorem dual (b : Basis J L.R A) : EtaleTrace.Dual b (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  EtaleTrace.dual_spec b
theorem trace_traceDual (b : Basis J L.R A) (a : A) (i : J) :
    Algebra.trace L.R A (a * A.traceDual b i) = b.repr a i :=
  A.dual b a i
theorem fiber_algebraMap (p : A.Fiber ι z) (hz : IsUnit (L.d.eval₂ ι z)) (r : L.R) :
    p.val (algebraMap L.R A r) = L.eval ι z hz r :=
  (A.fiberEquiv _ hz p).commutes _
structure IsSplitting (x : I → A.Fiber ι z) : Prop where
  good : IsUnit (L.d.eval₂ ι z)
  sol : Sol.IsSplitting (fun i => A.fiberEquiv z good (x i))
variable {A}
namespace IsSplitting
variable {x : I → A.Fiber ι z} (h : A.IsSplitting x)
def basis (b : Basis J L.R A) : Basis J S (I → S) := h.sol.basis b
@[simp] theorem basis_apply (b : Basis J L.R A) (j : J) (i : I) :
    h.basis b j i = (x i).val (b j) := h.sol.basis_apply ..
theorem iff_isUnit_det [Fintype I] [DecidableEq I] (b : Basis I L.R A)
    (hz : IsUnit (L.d.eval₂ ι z)) :
    A.IsSplitting x ↔ IsUnit (Matrix.of fun i j => (x i).val (b j)).det :=
  ⟨fun h => (Sol.IsSplitting.iff_isUnit_det b).mp h.sol,
    fun hm => ⟨hz,(Sol.IsSplitting.iff_isUnit_det b).mpr hm⟩⟩
include h
theorem injective [Nontrivial S] : Function.Injective x :=
  fun _ _ e => h.sol.injective (congrArg _ e)
variable [Fintype I]
theorem card [Nontrivial S] : Fintype.card I = A.deg := h.sol.card
theorem trace (a : A) :
    L.eval ι z h.good (Algebra.trace L.R A a) = ∑ i, (x i).val a :=
  h.sol.trace a
theorem charpoly (a : A) :
    (A.charpoly a).map (L.eval ι z h.good).toRingHom = ∏ i, (X - C ((x i).val a)) :=
  h.sol.charpoly a
theorem coord [DecidableEq J] (b : Basis J L.R A) (j j' : J) :
    ∑ i, (x i).val (b j) * (x i).val (A.traceDual b j') =
      if j = j' then 1 else 0 :=
  letI := Module.Finite.finite_basis b
  h.sol.coord (A.dual b) _ _
theorem dot [DecidableEq I] [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, (x i).val (b j) * (x i').val (A.traceDual b j) =
      if i = i' then 1 else 0 :=
  h.sol.dot (A.dual b) i i'
theorem matrix_mul [DecidableEq I] [Fintype J] (b : Basis J L.R A) :
    (Matrix.of fun i j => (x i).val (b j)) * (Matrix.of fun j i => (x i).val (A.traceDual b j)) = 1 :=
  h.sol.matrix_mul (A.dual b)
end IsSplitting
section Field
variable (A) (τ : k →+* K) (z : K)
theorem finite_fiber : Finite (A.Fiber τ z) := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => infer_instance
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    exact @Finite.of_equiv _ _ (Sol.finite _) e.symm
instance : Fintype (A.Fiber τ z) :=
  letI := A.finite_fiber τ z
  Fintype.ofFinite _
theorem card_fiber_le : Fintype.card (A.Fiber τ z) ≤ A.deg := by
  cases isEmpty_or_nonempty (A.Fiber τ z) with
  | inl => simp
  | inr h =>
    obtain ⟨⟨p,rfl⟩⟩ := h
    let e := A.fiberEquiv _ (A.eval_isUnit p)
    let := Fintype.ofEquiv _ e
    rw [Fintype.card_congr e]
    exact Sol.card_le _
variable {A τ z}
theorem IsSplitting.of_injective [Fintype I] {x : I → A.Fiber τ z}
    (hz : L.d.eval₂ τ z ≠ 0)
    (hi : Function.Injective x) (hc : Fintype.card I = A.deg) :
    A.IsSplitting x :=
  ⟨hz.isUnit, .of_injective ((A.fiberEquiv z hz.isUnit).injective.comp hi) hc⟩
theorem IsSplitting.bijective [Fintype I] {x : I → A.Fiber τ z}
    (h : A.IsSplitting x) : Function.Bijective x := by
  refine (Fintype.bijective_iff_injective_and_card x).mpr ⟨h.injective,
    le_antisymm (Fintype.card_le_of_injective x h.injective) ?_⟩
  rw [h.card]; exact A.card_fiber_le ..
theorem isSplitting_of_card (hz : L.d.eval₂ τ z ≠ 0)
    (hc : Fintype.card (A.Fiber τ z) = A.deg) :
    A.IsSplitting (fun p : A.Fiber τ z => p) :=
  .of_injective hz (fun _ _ h => h) hc
variable (A) [IsAlgClosed K]
theorem card_fiber (hz : L.d.eval₂ τ z ≠ 0) : Fintype.card (A.Fiber τ z) = A.deg := by
  let e := A.fiberEquiv _ hz.isUnit
  let := Fintype.ofEquiv _ e
  rw [Fintype.card_congr e]
  exact Sol.card _
theorem isSplitting (hz : L.d.eval₂ τ z ≠ 0) : A.IsSplitting (fun p : A.Fiber τ z => p) :=
  isSplitting_of_card hz (A.card_fiber hz)
end Field
namespace Change
variable {σ : k →+* K} {M : Line K} {B : Cover M} (e : Change σ A B)
theorem charpoly (a : A) :
    B.charpoly (e a) = (A.charpoly a).map e.line.hom :=
  (e.isChangeR.charpoly a).symm
theorem trace (a : A) :
    Algebra.trace M.R B (e a) = e.line.hom (Algebra.trace L.R A a) :=
  (e.isChangeR.trace a).symm
theorem traceDual (b : Basis J L.R A) :
    B.traceDual (e.basis b) = e.basis (A.traceDual b) :=
  letI := Module.Finite.finite_basis b
  (B.dual _).unique ((A.dual b).change e.isChangeR)
end Change
variable (A)
theorem monic_charpoly (a : A) : (A.charpoly a).Monic :=
  LinearMap.charpoly_monic _
theorem aeval_charpoly (a : A) : aeval a (A.charpoly a) = 0 := by
  have h : Algebra.lmul L.R A (aeval a (A.charpoly a)) = 0 := by
    rw [← aeval_algHom_apply]
    exact LinearMap.aeval_self_charpoly _
  simpa using DFunLike.congr_fun h 1
@[simp] theorem natDegree_charpoly (a : A) : (A.charpoly a).natDegree = A.deg :=
  LinearMap.charpoly_natDegree _
theorem eval₂_charpoly (p : A.Pt ι) (a : A) :
    (A.charpoly a).eval₂ (A.res p).toRingHom (p a) = 0 := by
  have := congrArg p.toRingHom (A.aeval_charpoly a)
  rw [aeval_def, hom_eval₂, map_zero] at this
  exact this
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
variable {k K : Type} [Field k] [Field K]
  {L : Line k} {U : Set K}
theorem Line.zero_of_eval (L : Line k) (τ : k →+* K) {a : L.R}
    (hU : U.Infinite)
    (h : ∀ z ∈ U, ∀ hz, L.eval τ z hz a = 0) : a = 0 := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d a
  have H : (f * L.d).map τ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hU.mono
    intro z hz
    rw [Set.mem_ofPred, IsRoot, eval_map, eval₂_mul]
    by_cases he : L.d.eval₂ τ z = 0
    · rw [he, mul_zero]
    have u := congrArg (L.eval τ z (Ne.isUnit he)) hf
    rw [map_mul, h z hz, zero_mul, L.sol_poly, L.eval_t] at u
    rw [← u, zero_mul]
  have : f = 0 := by simpa [L.ne] using H
  rw [this, map_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right (L.d_unit.pow _).ne_zero
namespace Cover
variable (A : Cover L) (τ : k →+* K) [IsAlgClosed K]
theorem eq_of_eval (hU : U.Infinite) {a b : A}
    (h : ∀ p : A.Pt τ, A.z p ∈ U → p a = p b) : a = b := by
  refine (A.dual A.basis).ext fun y => sub_eq_zero.mp
    (L.zero_of_eval τ hU (fun z hz hu => ?_))
  rw [map_sub, (A.isSplitting hu.ne_zero).trace, (A.isSplitting hu.ne_zero).trace,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_mul, map_mul, h p.val (p.property.symm ▸ hz)]
theorem pt_ext {a b : A} (h : ∀ p : A.Pt τ, p a = p b) : a = b :=
  A.eq_of_eval τ Set.infinite_univ (fun p _ => h p)
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}
def proj (A : Cover L) (ι : k →+* ℂ) (p : A.Pt ι) : U (L.poles ι) :=
  ⟨A.z p, A.z_notMem_poles p⟩
section
variable (A : Cover L) (ι : k →+* ℂ)
@[simp] theorem coe_proj (p : A.Pt ι) : (A.proj ι p : ℂ) = A.z p := rfl
variable {A ι}
variable {B : Cover L}
@[simp] theorem proj_pull (f : A →ₐ[L.R] B) (p : B.Pt ι) :
    A.proj ι (pull f p) = B.proj ι p :=
  Subtype.ext (z_pull f p)
end
class Clopen : Prop where
  exists_idempotent {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) (S : Set (A.Pt ι)) (h : IsClopen S) :
    ∃ a : A, IsIdempotentElem a ∧ ∀ p : A.Pt ι, p a = 1 ↔ p ∈ S
class RET : Prop where
  full {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A B : Cover L}
    {ι : k →+* ℂ}
    (g : B.Pt ι → A.Pt ι) (hc : Continuous g) (hg : ∀ p, A.z (g p) = B.z p) :
    ∃! f : A →ₐ[L.R] B, pull f = g
  ess_surj_finite {k : Type} [Field k] [Algebra k ℂ]
    (L : Line k) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles (algebraMap k ℂ))) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ K : IntermediateField k ℂ, FiniteDimensional k K ∧
    ∃ A : Cover (L.map (algebraMap k K)), ∃ e : X ≃ₜ A.Pt (algebraMap K ℂ),
      ∀ x, A.z (e x) = p x
namespace RET
variable [RET]
theorem cofinal
    (L : Line k) (ι : k →+* ℂ) {X : Type} [TopologicalSpace X]
    (p : X → U (L.poles ι)) (hp : IsCoveringMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ A : Cover L, ∃ f : X → A.Pt ι, Continuous f ∧ Function.Injective f ∧
      ∀ x, A.proj ι (f x) = p x := by
  let := ι.toAlgebra
  obtain ⟨K,hK,A,e,he⟩ := ess_surj_finite L p hp hf
  have : CharZero k := ι.charZero
  let hL := L.change (algebraMap k K)
  exact ⟨A.restrict hL, A.restrictPt hL (ι := algebraMap K ℂ) ∘ e,
    (A.continuous_restrictPt hL).comp e.continuous,
    (A.injective_restrictPt hL).comp e.injective,
    fun x => Subtype.ext ((A.z_restrictPt hL _).trans (he x))⟩
end RET
section
variable {A B C : Cover L} {ι : k →+* ℂ}
private theorem pull_id (p : A.Pt ι) : pull (AlgHom.id L.R A) p = p := rfl
private theorem pull_comp (f : B →ₐ[L.R] C) (g : A →ₐ[L.R] B) (p : C.Pt ι) :
    pull (f.comp g) p = pull g (pull f p) := rfl
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
abbrev Cn (n : ℕ) := Fin n → ℂ
inductive Reg where
| smooth
| hol
deriving DecidableEq
namespace Reg
instance : PartialOrder Reg where
  le i j := i = smooth ∨ j = hol
  le_refl i := by cases i <;> simp
  le_trans i j k := by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j := by cases i <;> cases j <;> simp
@[simp] lemma smooth_le (k : Reg) : smooth ≤ k := .inl rfl
@[simp] lemma le_hol (k : Reg) : k ≤ hol := .inr rfl
@[simp] lemma not_hol_le_smooth : ¬ hol ≤ smooth := by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k : Reg} : k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)), le_of_eq⟩
@[simp] lemma hol_le {k : Reg} : hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm, fun h => le_of_eq h.symm⟩
end Reg
variable {k l : Reg}
def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y
namespace SmoothNear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f' : E → F} {g : F → G} {x : E}
protected lemma contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h
protected lemma eventually (h : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.contDiffAt.continuousAt
protected lemma congr (h : SmoothNear f x) (he : f =ᶠ[𝓝 x] f') : SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2
protected lemma comp (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1
lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)
lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h : AnalyticAt ℂ f x) : SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
end SmoothNear
section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f' : E → F} {g : F → G} {x : E}
def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x
namespace ModelRegAt
protected lemma congr (h : ModelRegAt k f x) (he : f =ᶠ[𝓝 x] f') : ModelRegAt k f' x := by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he
protected lemma comp (hg : ModelRegAt k g (f x)) (hf : ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x := by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf
protected lemma const {y : F} : ModelRegAt k (fun _ => y) x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const
protected lemma id : ModelRegAt k id x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id
variable [CompleteSpace F]
protected lemma smoothNear (h : ModelRegAt k f x) : SmoothNear f x := by
  cases k
  · exact h
  · exact .of_analyticAt h
protected lemma mono (h : ModelRegAt k f x) (le : l ≤ k) : ModelRegAt l f x := by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h
protected lemma continuousAt (h : ModelRegAt k f x) : ContinuousAt f x :=
  h.smoothNear.continuousAt
protected lemma eventually (h : ModelRegAt k f x) : ∀ᶠ y in 𝓝 x, ModelRegAt k f y := by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h
end ModelRegAt
end
class Plots (X : Type*) [TopologicalSpace X] where
  PlotAt (k : Reg) {n : ℕ} : (Cn n → X) → Cn n → Prop
  congr {k : Reg} {n : ℕ} {f g : Cn n → X} {x : Cn n} :
    PlotAt k f x → f =ᶠ[𝓝 x] g → PlotAt k g x
  eventually {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ∀ᶠ y in 𝓝 x, PlotAt k f y
  continuousAt {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ContinuousAt f x
  const {k : Reg} {n : ℕ} {x : Cn n} {c : X} : PlotAt k (fun _ => c) x
  mono {k l : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → l ≤ k → PlotAt l f x
  precomp {k : Reg} {m n : ℕ} {f : Cn n → X} {g : Cn m → Cn n} {x : Cn m} :
    PlotAt k f (g x) → ModelRegAt k g x → PlotAt k (f ∘ g) x
export Plots (PlotAt)
namespace Plots.PlotAt
alias congr := Plots.congr
alias eventually := Plots.eventually
alias continuousAt := Plots.continuousAt
alias mono := Plots.mono
alias precomp := Plots.precomp
end Plots.PlotAt
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]
def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t
def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x
variable {f f' : X → Y} {x : X} {g : Y → Z}
namespace RegAt
protected lemma eventually (h : RegAt k f x) : ∀ᶠ y in 𝓝 x, RegAt k f y :=
  eventually_eventually_nhds.mpr h
protected lemma continuousAt (h : RegAt k f x) : ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1
lemma comp_plot_of_le {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (le : l ≤ k) (hp : PlotAt l p t) : PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp
lemma comp_plot {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (hp : PlotAt k p t) : PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp
protected lemma mono (h : RegAt k f x) (le : l ≤ k) : RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1, fun _ hl' => hy.2 (hl'.trans le)⟩
lemma smoothAt (h : RegAt k f x) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .smooth) f x := h.mono (Reg.smooth_le k)
lemma of_holAt (h : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x) : RegAt k f x := h.mono (Reg.le_hol k)
protected lemma congr (h : RegAt k f x) (he : f =ᶠ[𝓝 x] f') : RegAt k f' x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he', ?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')
protected lemma comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt, ?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p := f ∘ p) le (hf'.comp_plot_of_le le hp)
end RegAt
lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩
lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩
variable {s t : Set X} {u : Set Y}
namespace RegOn
protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt
protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)
protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le
end RegOn
lemma regOn_id : RegOn k id s := fun _ _ => regAt_id
section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)
def Plots.initial : Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t, ContinuousAt p b ∧ ∀ i, p b ∈ d i → PlotAt k (pr i ∘ p) b
  congr h he := by
    filter_upwards [h, he, eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'', fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually := eventually_eventually_nhds.mpr
  continuousAt h := (Eventually.self_of_nhds h).1
  const := Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ => Plots.const⟩
  mono h le := h.mono fun _ hb => ⟨hb.1, fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg := by
    filter_upwards [hg.continuousAt.tendsto.eventually hp, hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt, fun i hi => (hb.2 i hi).precomp hg'⟩
lemma regOn_initial (i : I) (hd : IsOpen (d i)) (hc : ContinuousOn (pr i) (d i)) :
    letI := Plots.initial pr d
    RegOn k (pr i) (d i) := by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb), ?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb
lemma regAt_initial {h : X → A}
    (hreg : ∀ᶠ y in 𝓝 x, ContinuousAt h y ∧
      ∀ i, h y ∈ d i → RegAt k (pr i ∘ h) y) :
    letI := Plots.initial pr d
    RegAt k h x := by
  filter_upwards [hreg, eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1, ?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy', hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt, fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩
end Initial
section Induced
variable {A : Type*} [TopologicalSpace A] (j : A → Y)
def Plots.induced : Plots A :=
  Plots.initial (fun _ : Unit => j) (fun _ => univ)
lemma regAt_induced (hj : Continuous j) {a : A} :
    letI := Plots.induced j
    RegAt k j a :=
  regOn_initial (k := k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)
lemma regAt_induced_of_comp {h : X → A} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y)
    (hreg : RegAt k (j ∘ h) x) :
    letI := Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _ : Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1, fun _ _ => hy.2⟩)
lemma regAt_induced_iff (hj : IsInducing j) {h : X → A} :
    letI := Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x := by
  let := Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh, fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt
end Induced
section Subtype
instance {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val
lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))
lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val
lemma RegAt.restrict (hf : RegAt k f x) (hx : x ∈ s) :
    RegAt k (s.domRestrict f) ⟨x, hx⟩ :=
  hf.comp (f := Subtype.val) regAt_subtype_val
end Subtype
instance : Plots (X × Y) where
  PlotAt k _ p t := PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he := ⟨h.1.congr (he.fun_comp _), h.2.congr (he.fun_comp _)⟩
  eventually h := h.1.eventually.and h.2.eventually
  continuousAt h := h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le := ⟨h.1.mono le, h.2.mono le⟩
  precomp hp hg := ⟨hp.1.precomp hg, hp.2.precomp hg⟩
  const := ⟨Plots.const, Plots.const⟩
lemma plotAt_prod {n : ℕ} {p : Cn n → X × Y} {t : Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t := Iff.rfl
lemma regAt_fst {xy : X × Y} : RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt, fun _ _ _ _ _ _ hp => hp.1⟩
lemma regAt_snd {xy : X × Y} : RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt, fun _ _ _ _ _ _ hp => hp.2⟩
lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩
section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}
instance : Plots (∀ i, T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)
lemma regAt_apply (i : I) {a : ∀ i, T i} : RegAt k (fun u => u i) a :=
  regOn_initial (k := k) (fun i (h : ∀ i, T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)
lemma RegAt.apply (hh : RegAt k h x) (i : I) : RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh
lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x, ∀ i, RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h : ∀ i, T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt, fun i _ => hy i⟩)⟩
lemma regAt_pi [Finite I] :
    RegAt k h x ↔ ∀ i, RegAt k (fun x => h x i) x :=
  ⟨fun hh => hh.apply,
    fun hh => regAt_pi'.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩
lemma RegAt.pi [Finite I] (hh : ∀ i, RegAt k (fun x => h x i) x) :
    RegAt k (fun x i => h x i) x :=
  regAt_pi.mpr hh
lemma plotAt_pi [Finite I] {n : ℕ} {p : Cn n → ∀ i, T i} {t : Cn n} :
    PlotAt k p t ↔ ∀ i, PlotAt k (fun t => p t i) t := by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp, fun hp => ?_⟩
  have he : ∀ᶠ b in 𝓝 t, ∀ i, PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt), fun i _ => hb i⟩
end Pi
class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x
class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x
export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)
section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
def Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear
instance : @IsSmoothModel E _ _ (Plots.ofReal E) := by
  let := Plots.ofReal E
  exact { plotAt_smooth := .rfl }
variable [NormedSpace ℂ E] [CompleteSpace E]
def Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp
instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }
end
instance : Plots ℂ := Plots.ofComplex ℂ
instance : IsHolModel ℂ := isHolModel_ofComplex ℂ
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol
instance [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩
instance [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intros
    rw [plotAt_prod, plotAt_hol, plotAt_hol]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨analyticAt_fst.comp h, analyticAt_snd.comp h⟩⟩
section
variable {I : Type*} [Fintype I] {T : I → Type*}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)] [∀ i, Plots (T i)]
instance [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]
instance [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
    IsHolModel (∀ i, T i) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f := fun i t => p t i)).symm
end
lemma regAt_cn {n : ℕ} {p : Cn n → X} {t : Cn n} :
    RegAt k p t ↔ PlotAt k p t := by
  constructor
  · intro h
    have hid : PlotAt k id t := plotAt_model.mpr .id
    exact h.comp_plot (p := id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt, ?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)
alias ⟨RegAt.plotAt, Plots.PlotAt.regAt⟩ := regAt_cn
instance : Plots ℝ := Plots.induced Complex.ofReal
lemma regAt_ofReal_iff {h : X → ℝ} :
    RegAt k (fun x => (h x : ℂ)) x ↔ RegAt k h x :=
  (regAt_induced_iff _ Complex.isometry_ofReal.isEmbedding.isInducing).symm
lemma RegAt.ofReal {h : X → ℝ} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : ℂ)) x := regAt_ofReal_iff.mpr hh
instance : IsSmoothModel ℝ where
  plotAt_smooth := by
    intro n p t
    rw [← regAt_cn, ← regAt_ofReal_iff, regAt_cn, plotAt_smooth]
    exact ⟨fun h => (SmoothNear.of_contDiff Complex.reCLM.contDiff).comp h,
      fun h => (SmoothNear.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩
lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .smooth) f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))
lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .smooth) f x :=
  (SmoothNear.of_contDiff h).smoothAt
section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}
lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))
lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x :=
  ModelRegAt.regAt h
end
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
section
section
noncomputable section
open Topology Filter OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  {ι : R →+* ℂ}
  {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {k : Reg}
instance : Plots (Sol ι A) :=
  Plots.induced (fun y => (y : A → ℂ))
theorem regAt_coe_iff {f : X → Sol ι A} :
    RegAt k (fun x => (f x : A → ℂ)) x ↔ RegAt k f x :=
  (regAt_induced_iff _ isEmbedding.isInducing).symm
theorem regAt_iff {f : X → Sol ι A} :
    RegAt k f x ↔ ∀ᶠ y in 𝓝 x, ∀ a : A, RegAt k (fun x => f x a) y :=
  regAt_coe_iff.symm.trans regAt_pi'
theorem regAt_apply (p : Sol ι A) (a : A) : RegAt k (fun y => y a) p :=
  (regAt_coe_iff.mpr regAt_id).apply a
theorem regAt_comp (p : Sol ι B) (f : A →ₐ[R] B) :
    RegAt k (fun y => y.comp f) p :=
  regAt_iff.mpr <| Eventually.of_forall fun _ a => regAt_apply _ (f a)
end OAI.NumberTheory.Transcendence.Sol
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
variable {k : Reg}

section Model
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}
section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]
variable [FiniteDimensional ℝ E]
end Smooth
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
lemma holAt_of_smooth_analytic (hs : (OAI.NumberTheory.Transcendence.Analytic.RegAt .smooth) f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))
lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
variable [FiniteDimensional ℂ E]
lemma RegAt.analyticAt (hf : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x) : AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf' : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f (e.symm (e x)) := by simpa using hf
  have h : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))
variable [CompleteSpace F]
lemma holAt_iff : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt, holAt_of_analyticAt⟩
end Model
class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y
class RegNeg (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Neg Y] : Prop where
  regAt_neg {y : Y} : RegAt k Neg.neg y
class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y
class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y
class RegSMul (k : Reg) (R Y : Type*) [TopologicalSpace R] [Plots R]
    [TopologicalSpace Y] [Plots Y] [SMul R Y] : Prop where
  regAt_smul {y : R × Y} : RegAt k (fun z => z.1 • z.2) y
variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}
namespace RegAt
variable {f g : X → Y}
protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)
protected lemma neg [Neg Y] [RegNeg k Y] (hf : RegAt k f x) :
    RegAt k (fun x => - f x) x :=
  RegNeg.regAt_neg.comp hf
protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)
protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf
protected lemma smul {R : Type*} [TopologicalSpace R] [Plots R] [SMul R Y] [RegSMul k R Y]
    {c : X → R} (hc : RegAt k c x) (hf : RegAt k f x) :
    RegAt k (fun x => c x • f x) x :=
  RegSMul.regAt_smul.comp (hc.prodMk hf)
end RegAt
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]
section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]
instance : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd
instance : RegNeg k E where
  regAt_neg := regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg
instance : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd
instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E] : RegSMul k A E where
  regAt_smul := regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd
end Complex
variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]
instance : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)
instance : RegNeg .smooth E where
  regAt_neg := smoothAt_of_contDiff contDiff_id.neg
instance : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)
instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] : RegSMul .smooth A E where
  regAt_smul := smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)
end
instance : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt
instance : RegAdd k ℝ where
  regAt_add := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal
instance : RegNeg k ℝ where
  regAt_neg := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg
instance : RegMul k ℝ where
  regAt_mul := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal
instance : RegInv₀ k ℝ where
  regAt_inv h := by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)
instance : RegSMul k ℝ ℝ where
  regAt_smul := RegMul.regAt_mul
instance (priority := 900) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] : RegSMul k ℝ E where
  regAt_smul := by
    intro y
    have h : RegAt k (fun z : ℝ × E => (z.1 : ℂ) • z.2) y := regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic
open Set Topology Filter
open scoped ContDiff
structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target
abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y
variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}
namespace RegChart
variable (e : RegChart k X Y)
def coeFn : X → Y := e.toOpenPartialHomeomorph
instance : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩
protected def symm : RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm, e.regOn_symm, e.regOn⟩
@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma symm_source : e.symm.source = e.target := rfl
@[simp] lemma symm_target : e.symm.target = e.source := rfl
@[simp] lemma coe_toOpenPartialHomeomorph : ⇑e.toOpenPartialHomeomorph = e := rfl
@[simp] lemma coe_toOpenPartialHomeomorph_symm : ⇑e.toOpenPartialHomeomorph.symm = e.symm := rfl
@[simp] lemma map_source (hx : x ∈ e.source) : e x ∈ e.target := e.map_source' hx
@[simp] lemma map_target (hy : y ∈ e.target) : e.symm y ∈ e.source := e.map_target' hy
@[simp] lemma left_inv (hx : x ∈ e.source) : e.symm (e x) = x := e.left_inv' hx
@[simp] lemma right_inv (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv' hy
lemma eventually_left_inv (hx : x ∈ e.source) : ∀ᶠ z in 𝓝 x, e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz
lemma eventually_right_inv (hy : y ∈ e.target) : ∀ᶠ z in 𝓝 y, e (e.symm z) = z :=
  e.symm.eventually_left_inv hy
lemma regAt (hx : x ∈ e.source) : RegAt k (fun x => e x) x := e.regOn hx
lemma symm_regAt (hy : y ∈ e.target) : RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy
lemma smoothAt (hx : x ∈ e.source) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .smooth) e x := (e.regAt hx).smoothAt
lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)
def ofLE (le : l ≤ k) : RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph, e.regOn.of_le le, e.regOn_symm.of_le le⟩
@[simp] lemma ofLE_source (le : l ≤ k) : (e.ofLE le).source = e.source := rfl
@[simp] lemma ofLE_target (le : l ≤ k) : (e.ofLE le).target = e.target := rfl
@[simp] lemma coe_ofLE (le : l ≤ k) : ⇑(e.ofLE le) = e := rfl
@[simp] lemma coe_ofLE_symm (le : l ≤ k) : ⇑(e.ofLE le).symm = e.symm := rfl
section
variable (k X)
protected def refl : RegChart k X X :=
  ⟨.refl _, regOn_id, regOn_id⟩
@[simp] lemma refl_source : (RegChart.refl k X).source = univ := rfl
@[simp] lemma refl_target : (RegChart.refl k X).target = univ := rfl
@[simp] lemma refl_symm : (RegChart.refl k X).symm = RegChart.refl k X := rfl
@[simp] lemma coe_refl : ⇑(RegChart.refl k X) = id := rfl
end
section
variable (e' : RegChart k Y Z)
protected def trans : RegChart k X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)
@[simp] lemma trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _
@[simp] lemma trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _
@[simp] lemma coe_trans : ⇑(e.trans e') = e' ∘ e := rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm = e.symm ∘ e'.symm := rfl
end
section
variable (s : Set X)
protected def restr : RegChart k X Y where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restr s
  regOn := by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm := by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left
@[simp] lemma restr_source : (e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _
@[simp] lemma restr_target : (e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _
@[simp] lemma coe_restr : ⇑(e.restr s) = e := rfl
@[simp] lemma coe_restr_symm : ⇑(e.restr s).symm = e.symm := rfl
end
section
variable (e' : RegChart k Z W)
protected def prod : RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h := ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h := ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)
@[simp] lemma prod_source : (e.prod e').source = e.source ×ˢ e'.source := rfl
@[simp] lemma prod_target : (e.prod e').target = e.target ×ˢ e'.target := rfl
@[simp] lemma prod_apply (x : X × Z) : e.prod e' x = (e x.1, e' x.2) := rfl
@[simp] lemma prod_symm_apply (y : Y × W) :
    (e.prod e').symm y = (e.symm y.1, e'.symm y.2) := rfl
end
section
variable (h : X ≃ₜ Y) (h₁ : ∀ x, RegAt k h x) (h₂ : ∀ y, RegAt k h.symm y)
def ofHomeomorph : RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph, fun _ _ => h₁ _, fun _ _ => h₂ _⟩
@[simp] lemma ofHomeomorph_source : (ofHomeomorph h h₁ h₂).source = univ := rfl
@[simp] lemma ofHomeomorph_target : (ofHomeomorph h h₁ h₂).target = univ := rfl
@[simp] lemma coe_ofHomeomorph : ⇑(ofHomeomorph h h₁ h₂) = h := rfl
@[simp] lemma coe_ofHomeomorph_symm : ⇑(ofHomeomorph h h₁ h₂).symm = h.symm := rfl
end
end RegChart
section
variable (e : PartialEquiv X Y) (hs : IsOpen e.source) (ht : IsOpen e.target)
  (hf : RegOn k e e.source) (hg : RegOn k e.symm e.target)
def RegChart.ofPartialEquiv : RegChart k X Y where
  toPartialEquiv := e
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
  open_source := hs
  open_target := ht
  regOn := hf
  regOn_symm := hg
end
section
variable (s : Set X) (hs : s.Nonempty)
def Chart.subtype : Chart s X := by
  classical
  let g : X → s := fun x => if h : x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg : ∀ x ∈ interior s, (g x : X) = x :=
    fun x hx => by simp [g, interior_subset hx]
  let e : PartialEquiv s X := {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior s
    target := interior s
    map_source' := fun _ hx => hx
    map_target' := fun x hx => show (g x : X) ∈ interior s by rwa [hg x hx]
    left_inv' := fun _ hx => Subtype.ext (hg _ hx)
    right_inv' := fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))
@[simp] lemma Chart.subtype_source : (Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl
@[simp] lemma Chart.subtype_target : (Chart.subtype s hs).target = interior s := rfl
@[simp] lemma Chart.coe_subtype : ⇑(Chart.subtype s hs) = Subtype.val := rfl
end
namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))
end Plots
section
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]
namespace RegChart
section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  (e : RegChart k E F) {x : E}
lemma leftInverse_fderiv (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) :
    Function.LeftInverse (fderiv 𝕜 e.symm (e x)) (fderiv 𝕜 e x) := by
  have h := (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inv hx))
  exact fun v => DFunLike.congr_fun h v
def fderivEquivOf (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) : E ≃L[𝕜] F :=
  .equivOfInverse (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
    (e.leftInverse_fderiv hx hf hg)
    (by simpa only [Function.RightInverse, symm_symm, e.left_inv hx] using
      e.symm.leftInverse_fderiv (e.map_source hx) hg (by simpa [e.left_inv hx] using hf))
end
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {x : E}
section
variable [IsSmoothModel E] [IsSmoothModel F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : RegChart k E F)
end
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e : Chart E F)
def fderivEquivC (hx : x ∈ e.source) : E ≃L[ℂ] F :=
  e.fderivEquivOf hx (e.regAt hx).analyticAt.differentiableAt
    (e.symm_regAt (e.map_source hx)).analyticAt.differentiableAt
end RegChart
namespace Chart
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)
def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)
@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl
end Chart
end
def HasDim (x : X) (n : ℕ) : Prop :=
  ∃ e : Chart X (Cn n), x ∈ e.source
class CManifold (X : Type*) [TopologicalSpace X] [Plots X] : Prop where
  exists_dim (x : X) : ∃ n, HasDim x n
def PureDim (X : Type*) [TopologicalSpace X] [Plots X] (n : ℕ) : Prop :=
  ∀ x : X, HasDim x n
def cdim (x : X) : ℕ :=
  open scoped Classical in
  if h : ∃ n, HasDim x n then h.choose else 0
variable {n m : ℕ}
lemma PureDim.cManifold (h : PureDim X n) : CManifold X :=
  ⟨fun x => ⟨n, h x⟩⟩
lemma RegChart.hasDim_iff (e : Chart X Y) (hx : x ∈ e.source) :
    HasDim (e x) n ↔ HasDim x n := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e.trans f, ?_⟩
    rw [e.trans_source]
    exact ⟨hx,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    rw [RegChart.trans_source]
    exact ⟨e.map_source hx, mem_preimage.mpr (by rwa [e.left_inv hx])⟩
lemma HasDim.unique (hn : HasDim x n) (hm : HasDim x m) : n = m := by
  obtain ⟨e,hx⟩ := hn
  obtain ⟨f,hf⟩ := (e.hasDim_iff hx).mpr hm
  simpa only [Cn, Module.finrank_pi, Fintype.card_fin] using
    (f.fderivEquivC hf).toLinearEquiv.finrank_eq
lemma HasDim.cdim_eq (h : HasDim x n) : cdim x = n := by
  have he : ∃ n, HasDim x n := ⟨n,h⟩
  rw [cdim, dif_pos he]
  exact he.choose_spec.unique h
lemma hasDim_cdim [CManifold X] (x : X) : HasDim x (cdim x) := by
  obtain ⟨n,hn⟩ := CManifold.exists_dim x
  rwa [hn.cdim_eq]
lemma hasDim_iff [CManifold X] : HasDim x n ↔ cdim x = n :=
  ⟨HasDim.cdim_eq, fun h => h ▸ hasDim_cdim x⟩
section Model
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
lemma pureDim_model : PureDim E (Module.finrank ℂ E) :=
  fun x => ⟨Chart.ofCLE (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv, mem_univ x⟩
instance (priority := 100) : CManifold E :=
  (pureDim_model E).cManifold
end Model
lemma HasDim.prod (hx : HasDim x n) (hy : HasDim y m) : HasDim (x,y) (n+m) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨f,hy⟩ := hy
  apply ((e.prod f).hasDim_iff (x := (x,y)) ⟨hx,hy⟩).mp
  have hd : PureDim (Cn n × Cn m) (n + m) := by
    simpa only [Cn, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using
      pureDim_model (Cn n × Cn m)
  exact hd _
instance [CManifold X] [CManifold Y] : CManifold (X × Y) :=
  ⟨fun z => ⟨_, (hasDim_cdim z.1).prod (hasDim_cdim z.2)⟩⟩
lemma hasDim_subtype {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) :
    HasDim x n ↔ HasDim (x : X) n :=
  ((Chart.subtype s ⟨_,x.2⟩).hasDim_iff (x := x) (mem_interior_iff_mem_nhds.mpr hs)).symm
lemma cManifold_subtype [CManifold X] {s : Set X} (hs : IsOpen s) : CManifold s :=
  ⟨fun x => ⟨_, (hasDim_subtype (hs.mem_nhds x.2)).mpr (hasDim_cdim _)⟩⟩
instance [CManifold X] (s : TopologicalSpace.Opens X) : CManifold s :=
  cManifold_subtype s.isOpen
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
section Restrict
variable {ι : R →+* L}
variable (A) in
def restrict (q : Sol ι B) : Sol ι A := q.comp (IsScalarTower.toAlgHom R A B)
@[simp] theorem restrict_apply (q : Sol ι B) (a : A) :
    q.restrict A a = q (algebraMap _ _ a) := rfl
variable (A) in
theorem continuous_restrict [TopologicalSpace L] : Continuous (restrict A (ι := ι) (B := B)) :=
  continuous_comp _
variable (A) in
def restrictC [TopologicalSpace L] : C(Sol ι B, Sol ι A) :=
  ⟨_, continuous_restrict A⟩
@[simp] theorem coe_restrictC [TopologicalSpace L] :
    ⇑(restrictC A (ι := ι) (B := B)) = (restrict A : _ → Sol ι A) := rfl
theorem restrict_injective (S : Submonoid A) [IsLocalization S B] :
    Function.Injective (restrict A (ι := ι) (B := B)) := by
  intro q r h
  apply Sol.ext
  apply DFunLike.congr_fun (f := q.toRingHom) (g := r.toRingHom)
  apply IsLocalization.ringHom_ext S
  exact congrArg toRingHom h
end Restrict
section Away
variable (B) {ι : R →+* L} (s : A) [IsLocalization.Away s B]
def liftAway (q : Sol ι A) (h : IsUnit (q s)) : Sol ι B :=
  ⟨IsLocalization.Away.lift s (g := q.toRingHom) h, fun a => by
    rw [IsScalarTower.algebraMap_apply R A B, IsLocalization.Away.lift_eq]
    exact q.commutes a⟩
@[simp] theorem liftAway_apply (q : Sol ι A) (h) (a : A) :
    q.liftAway B s h (algebraMap A B a) = q a :=
  IsLocalization.Away.lift_eq s (g := q.toRingHom) h a
@[simp] theorem restrict_liftAway (q : Sol ι A) (h) :
    (q.liftAway B s h).restrict A = q :=
  Sol.ext (liftAway_apply B s q h)
variable {B}
theorem restrict_isUnit (q : Sol ι B) : IsUnit (q.restrict A s) :=
  (IsLocalization.Away.algebraMap_isUnit (S := B) s).map q
end Away
open Analytic
variable (A) in
theorem regAt_restrict {k : Reg} {ι : R →+* ℂ} (q : Sol ι B) :
    RegAt k (restrict A) q :=
  q.regAt_comp _
theorem regAt_restrict_iff (S : Submonoid A) [IsLocalization S B] {ι : R →+* ℂ}
    {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {f : X → Sol ι B} {k : Reg} :
    RegAt k (restrict A ∘ f) x ↔ RegAt k f x := by
  refine ⟨fun h => ?_, fun h => (regAt_restrict _ _).comp h⟩
  rw [regAt_iff] at h ⊢
  filter_upwards [h] with y hy b
  obtain ⟨⟨a,s⟩,hb⟩ := IsLocalization.surj S b
  have hn (z : X) : (restrict A ∘ f) z s ≠ 0 :=
    ((IsLocalization.map_units B s).map (f z)).ne_zero
  have eq : (fun z => f z b) =
      (fun z => (restrict A ∘ f) z a / (restrict A ∘ f) z s) := by
    funext z
    rw [eq_div_iff (hn z)]
    change _ * f z _ = f z _
    rw [← map_mul]
    exact congrArg (f z) hb
  rw [eq]
  exact (hy a).div (hy s) (hn y)
section AwayComplex
variable (B) {ι : R →+* ℂ} (s : A) [IsLocalization.Away s B]
def awayHomeo : Sol ι B ≃ₜ {x : Sol ι A | x s ≠ 0} where
  toFun q := ⟨q.restrict A, (q.restrict_isUnit s).ne_zero⟩
  invFun x := x.val.liftAway B s (isUnit_iff_ne_zero.mpr x.property)
  left_inv _ := restrict_injective (Submonoid.powers s) (restrict_liftAway ..)
  right_inv _ := Subtype.ext (restrict_liftAway ..)
  continuous_toFun := (continuous_restrict _).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    apply RegAt.continuousAt (k := .hol)
    rw [← regAt_restrict_iff (Submonoid.powers s)]
    simpa only [Function.comp_def, restrict_liftAway] using
      (regAt_subtype_val (k := .hol) (x := x))
@[simp]
theorem val_awayHomeo (q : Sol ι B) : (awayHomeo B s q).val = q.restrict A := rfl
@[simp]
theorem restrict_awayHomeo_symm (x : {x : Sol ι A | x s ≠ 0}) :
    ((awayHomeo B s).symm x).restrict A = x.val := restrict_liftAway ..
end AwayComplex
section Proper
variable {ι : R →+* L}
open Polynomial
theorem isRoot_restrict {b : B} {p : A[X]} (h : aeval b p = 0) (q : Sol ι B) :
    (p.map (q.restrict A).toRingHom).IsRoot (q b) := by
  change (p.map (q.toRingHom.comp (algebraMap A B))).IsRoot (q.toRingHom b)
  rw [IsRoot, ← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map,
    ← aeval_def, h, map_zero]
open scoped NNReal
private theorem continuous_cb {A R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : R →+* ℂ} {p : A[X]} (hp : p.Monic) :
    Continuous (fun q : Sol ι A => (p.map q.toRingHom).cauchyBound) := by
  simp only [cauchyBound, (hp.map _).leadingCoeff, nnnorm_one, div_one, hp.natDegree_map,
    coeff_map, coe_toRingHom]
  exact Continuous.add (Continuous.finset_sup_apply (fun i _ =>
    (continuous_apply (p.coeff i)).nnnorm)) continuous_const
variable (A) in
theorem isProperMap_restrict [Algebra.IsIntegral A B] {σ : R →+* ℂ} :
    IsProperMap (restrict A (ι := σ) (B := B)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_restrict _, ?_⟩
  intro 𝒰 x hx
  have hcoord (b : B) : ∃ z : ℂ, Tendsto (fun q => q b) (𝒰 : Filter (Sol σ B)) (𝓝 z) := by
    obtain ⟨p, hp, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    obtain ⟨d,hd⟩ := exists_gt (p.map x.toRingHom).cauchyBound
    have hd' : ∀ᶠ q in (𝒰 : Filter (Sol σ B)), (p.map (q.restrict A).toRingHom).cauchyBound < d :=
      ((continuous_cb hp).continuousAt.tendsto.comp hx).eventually (gt_mem_nhds hd)
    have hlim : ↑(𝒰.map fun q => q b) ≤ 𝓟 (Metric.closedBall (0 : ℂ) d) := by
      apply le_principal_iff.mpr
      change ∀ᶠ q in (𝒰 : Filter (Sol σ B)), dist (q b) 0 ≤ d
      filter_upwards [hd'] with q hq
      rw [dist_zero_right]
      exact NNReal.coe_le_coe.mpr
        (((isRoot_restrict hb q).norm_lt_cauchyBound (hp.map _).ne_zero).trans hq).le
    obtain ⟨z,-,hz⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ hlim
    exact ⟨z,hz⟩
  choose z hz using hcoord
  let q : Sol σ B :=
    { toFun := z
      map_add' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).add (hz b))
        (.of_forall fun q => map_add q _ _)
      map_mul' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).mul (hz b))
        (.of_forall fun q => map_mul q _ _)
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_zero q)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_one q)
      commutes' := fun _ => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => q.commutes _) }
  refine ⟨q, Sol.ext fun a => tendsto_nhds_unique (hz (algebraMap A B a))
    ((continuous_apply a).continuousAt.tendsto.comp hx), ?_⟩
  exact tendsto_id'.mp (isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hz))
end Proper
section Fiber
variable (B) {ι : R →+* L}
def restrictFiberEquiv (p : Sol ι A) :
    {q : Sol ι B // q.restrict A = p} ≃ Sol p.toRingHom B where
  toFun q := ⟨q.val.toRingHom, fun a => DFunLike.congr_fun q.property a⟩
  invFun q := ⟨⟨q.toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply R A B, q.commutes']
    exact p.commutes r⟩, Sol.ext fun a => q.commutes a⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem finite_restrictFiber [Module.Finite A B] {K : Type*} [Field K]
    {σ : R →+* K} (p : Sol σ A) :
    {q : Sol σ B | q.restrict A = p}.Finite := by
  let := p.toRingHom.toAlgebra
  exact Set.finite_coe_iff.mp (Finite.of_equiv (B →ₐ[A] K)
    ((restrictFiberEquiv B p).trans equivAlgHom).symm)
end Fiber
section Poly
open Polynomial
def polynomialEquiv (ι : R →+* L) : Sol ι R[X] ≃ L where
  toFun p := p X
  invFun z := ⟨eval₂RingHom ι z, fun a => by rw [Polynomial.algebraMap_eq]; simp⟩
  right_inv z := eval₂_X ..
  left_inv p := by
    apply Sol.ext
    change ∀ a, (eval₂RingHom ι (p X)) a = p.toRingHom a
    apply DFunLike.congr_fun
    apply Polynomial.ringHom_ext
    · intro a; simpa [Polynomial.algebraMap_eq] using (p.commutes a).symm
    · simp
@[simp] theorem polynomialEquiv_apply (ι : R →+* L) (p) : polynomialEquiv ι p = p X := rfl
@[simp] theorem polynomialEquiv_symm_apply (ι : R →+* L) (z) (a : R[X]) :
    (polynomialEquiv ι).symm z a = a.eval₂ ι z := rfl
theorem regAt_polynomialEquiv_symm {k : Reg} (ι : R →+* ℂ) (z) :
    RegAt k (polynomialEquiv ι).symm z := by
  refine regAt_iff.mpr <| .of_forall fun w a => ?_
  induction a using Polynomial.induction_on' with
  | monomial =>
    simp only [polynomialEquiv_symm_apply, eval₂_monomial]
    exact regAt_const.mul (regAt_id.pow _)
  | add a b ha hb => simp only [map_add]; exact ha.add hb
def polynomialHomeo (ι : R →+* ℂ) : Sol ι R[X] ≃ₜ ℂ where
  toEquiv := polynomialEquiv ι
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (regAt_polynomialEquiv_symm (k := .hol) ι z).continuousAt
@[simp] theorem polynomialHomeo_apply (ι : R →+* ℂ) (p) : polynomialHomeo ι p = p X := rfl
@[simp] theorem polynomialHomeo_symm_apply (ι : R →+* ℂ) (z) (a : R[X]) :
    (polynomialHomeo ι).symm z a = a.eval₂ ι z := rfl
end Poly
end OAI.NumberTheory.Transcendence.Sol
end
end
end
section
section
noncomputable section
open Filter Topology Function
namespace OAI.NumberTheory.Transcendence.Analytic
variable {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
structure HolImmersionAt (f : X → Y) (x : X) : Prop where
  holAt : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x
  exists_retract : ∃ g, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id
def HolImmersion (f : X → Y) : Prop :=
  ∀ x, HolImmersionAt f x
structure HolEmbedding (f : X → Y) : Prop where
  holImmersion : HolImmersion f
  isEmbedding : IsEmbedding f
structure HolIsoAt (f : X → Y) (x : X) : Prop where
  holAt : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x
  exists_inverse : ∃ g, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id
variable {f f' : X → Y} {g : Y → Z} {x : X} {y : Y} {z : Z}
namespace HolImmersionAt
theorem congr (h : HolImmersionAt f x) (e : f =ᶠ[𝓝 x] f') : HolImmersionAt f' x :=
  ⟨h.holAt.congr e, let ⟨r,hr,he⟩ := h.exists_retract
                    ⟨r,e.self_of_nhds ▸ hr,(e.symm.fun_comp r).trans he⟩⟩
theorem comp (hg : HolImmersionAt g (f x)) (hf : HolImmersionAt f x) :
    HolImmersionAt (g ∘ f) x := by
  obtain ⟨r,hr,er⟩ := hf.exists_retract
  obtain ⟨s,hs,es⟩ := hg.exists_retract
  refine ⟨hg.holAt.comp hf.holAt, r ∘ s, RegAt.comp ?_ hs,
    ((es.comp_tendsto hf.holAt.continuousAt).fun_comp r).trans er⟩
  rwa [show s ((g ∘ f) x) = _ from es.self_of_nhds]
theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolImmersionAt f (p z))
    (hp : ContinuousAt p z) : RegAt k (f ∘ p) z ↔ RegAt k p z := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  exact ⟨fun h' => (hr.of_holAt.comp (f := f ∘ p) h').congr (e.comp_tendsto hp),
    fun h' => h.holAt.of_holAt.comp h'⟩
end HolImmersionAt
namespace HolImmersion
theorem holAt (h : HolImmersion f) (x : X) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x := (h x).holAt
theorem continuous (h : HolImmersion f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.holAt x).continuousAt
end HolImmersion
namespace HolEmbedding
theorem continuous (h : HolEmbedding f) : Continuous f := h.isEmbedding.continuous
theorem injective (h : HolEmbedding f) : Injective f := h.isEmbedding.injective
end HolEmbedding
namespace HolIsoAt
theorem holImmersionAt (h : HolIsoAt f x) : HolImmersionAt f x :=
  ⟨h.holAt, let ⟨_,hr,e,_⟩ := h.exists_inverse; ⟨_,hr,e⟩⟩
theorem map_nhds_eq (h : HolIsoAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  have eg : Tendsto g (𝓝 (f x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg nhds e.self_of_nhds)
  refine le_antisymm h.holAt.continuousAt ?_
  simpa only [map_map, map_congr e', map_id] using map_mono (m := f) eg
theorem of_map_nhds (h : HolImmersionAt f x) (hm : 𝓝 (f x) ≤ map f (𝓝 x)) :
    HolIsoAt f x := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  refine ⟨h.holAt,g,hg,e,?_⟩
  apply Eventually.filter_mono hm
  exact eventually_map.mpr (e.fun_comp f)
theorem congr (h : HolIsoAt f x) (e : f =ᶠ[𝓝 x] f') : HolIsoAt f' x :=
  of_map_nhds (h.holImmersionAt.congr e)
    (by rw [← e.self_of_nhds, ← map_congr e, h.map_nhds_eq])
theorem comp (hg : HolIsoAt g (f x)) (hf : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x :=
  of_map_nhds (hg.holImmersionAt.comp hf.holImmersionAt)
    (by rw [← map_map, hf.map_nhds_eq, hg.map_nhds_eq]; exact le_rfl)
theorem exists_chart_subset {s : Set X} (h : HolIsoAt f x) (hs : s ∈ 𝓝 x) :
    ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f ∧ e.source ⊆ s := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (inter_mem hs (e.and h.holAt.eventually))
  obtain ⟨V,hV,oV,hy⟩ := mem_nhds_iff.mp (e'.and hg.eventually)
  refine ⟨RegChart.ofPartialEquiv {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun _ h => ⟨h.2, show (g ∘ f) _ ∈ U by rw [(hU h.1).2.1]; exact h.1⟩
    map_target' := fun _ h => ⟨h.2, show (f ∘ g) _ ∈ V by rw [(hV h.1).1]; exact h.1⟩
    left_inv' := fun _ h => (hU h.1).2.1
    right_inv' := fun _ h => (hV h.1).1
  } ?_ ?_ (fun _ h => (hU h.1).2.2) (fun _ h => (hV h.1).2), ⟨hx,hy⟩,rfl,
    fun _ h => (hU h.1).1⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hU h).2.2.continuousAt.continuousWithinAt) oU oV
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hV h).2.continuousAt.continuousWithinAt) oV oU
theorem exists_chart (h : HolIsoAt f x) : ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f :=
  let ⟨e,a,b,_⟩ := h.exists_chart_subset univ_mem
  ⟨e,a,b⟩
end HolIsoAt
theorem RegChart.holIsoAt (e : Chart X Y) (hx : x ∈ e.source) : HolIsoAt e x :=
  ⟨e.regAt hx, e.symm, e.symm_regAt (e.map_source hx), e.eventually_left_inv hx,
    e.eventually_right_inv (e.map_source hx)⟩
namespace HolIsoAt
theorem hasDim_iff {n : ℕ} (h : HolIsoAt f x) : HasDim x n ↔ HasDim (f x) n := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.hasDim_iff hx).symm
theorem symm {r : Y → X} (h : HolIsoAt f x) (hr : r ∘ f =ᶠ[𝓝 x] id) :
    HolIsoAt r (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  refine (e.symm.holIsoAt (e.map_source hx)).congr ?_
  rw [← h.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [e.eventually_left_inv hx, hr] with _ a b using a.trans b.symm
theorem exists_symm (h : HolIsoAt f x) :
    ∃ r, HolIsoAt r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id ∧ f ∘ r =ᶠ[𝓝 (f x)] id :=
  let ⟨r,_,l,t⟩ := h.exists_inverse
  ⟨r,h.symm l,l,t⟩
theorem holImmersionAt_comp_iff (h : HolIsoAt f x) :
    HolImmersionAt (g ∘ f) x ↔ HolImmersionAt g (f x) := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  have lr : r (f x) = x := l.self_of_nhds
  refine ⟨fun hg => (HolImmersionAt.comp (g := g ∘ f) ?_ hr.holImmersionAt).congr (t.fun_comp g),
    fun hg => hg.comp h.holImmersionAt⟩
  rwa [lr]
theorem comp_iff (h : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt g (f x) :=
  ⟨fun hg => of_map_nhds (h.holImmersionAt_comp_iff.mp hg.holImmersionAt)
    (by rw [← h.map_nhds_eq, map_map, hg.map_nhds_eq]; exact le_rfl),
   fun hg => hg.comp h⟩
theorem postcomp_iff (h : HolIsoAt g (f x)) (hf : ContinuousAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt f x := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  exact ⟨fun hg => (hr.comp (f := g ∘ f) hg).congr (l.comp_tendsto hf), h.comp⟩
theorem isLocalHomeomorph (h : ∀ x, HolIsoAt f x) : IsLocalHomeomorph f := by
  intro x
  obtain ⟨e,hx,rfl⟩ := (h x).exists_chart
  exact ⟨e.toOpenPartialHomeomorph,hx,rfl⟩
theorem subtype_val {s : Set X} {p : s} (h : s ∈ 𝓝 (p : X)) :
    HolIsoAt Subtype.val p :=
  (Chart.subtype s ⟨_,p.2⟩).holIsoAt (mem_interior_iff_mem_nhds.mpr h)
theorem ofHomeomorph (e : X ≃ₜ Y) (he : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) e x) (hs : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) e.symm (e x)) :
    HolIsoAt e x :=
  ⟨he, e.symm, hs, .of_forall (e.symm_apply_apply), .of_forall (e.apply_symm_apply)⟩
end HolIsoAt
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)
def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)
structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X
theorem Scheme.pt.ext {x y : X.pt A} (h0 : x.hom = y.hom) : x = y := by
  cases x; cases y; congr <;> assumption
def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨x.hom ≫ f⟩
def Scheme.pt.map (x : X.pt A) (f : A →+* B) : X.pt B :=
  ⟨Sp.map f ≫ x.hom⟩
namespace Sp
@[simp] theorem map_id : map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _
theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = map g ≫ map f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom
@[simp] theorem pre_map (f : A →+* B) : pre (map f) = f :=
  congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))
@[simp] theorem map_pre (f : Sp B ⟶ Sp A) : map (pre f) = f :=
  Spec.map_preimage f
end Sp
namespace Scheme.pt
lemma hom_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).hom = x.hom ≫ f := rfl
lemma hom_map (x : X.pt A) (g : A →+* B) :
    (x.map g).hom = Sp.map g ≫ x.hom := rfl
@[simp] lemma pt_id (x : X.pt A) : Scheme.Hom.pt (𝟙 X) x = x := by
  apply Scheme.pt.ext
  rw [hom_pt, Category.comp_id]
@[simp] lemma pt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pt A) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm
@[simp] lemma pt_map (f : X ⟶ Y) (x : X.pt A) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)
@[simp] lemma map_id (x : X.pt A) : x.map (RingHom.id A) = x := by
  apply Scheme.pt.ext
  rw [hom_map, Sp.map_id, Category.id_comp]
@[simp] lemma map_map (x : X.pt A) (f : A →+* B) (g : B →+* C) :
    (x.map f).map g = x.map (g.comp f) := by
  apply Scheme.pt.ext
  rw [hom_map, hom_map, hom_map, Sp.map_comp, Category.assoc]
end Scheme.pt
def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩
def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom
namespace Sp
lemma hom_pt (f : R →+* A) : (pt f).hom = map f := rfl
@[simp] lemma pt_toRingHom (x : (Sp R).pt A) : pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)
@[simp] lemma toRingHom_pt (f : R →+* A) : (pt f).toRingHom = f :=
  pre_map _
@[simp] lemma pt_map (f : R →+* A) (g : A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm
@[simp] lemma map_pt (g : R →+* S) (x : (Sp S).pt A) :
    (map g).pt x = pt (x.toRingHom.comp g) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt, hom_pt, map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]
@[simp] lemma toRingHom_map (x : (Sp R).pt A) (g : A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom := by
  rw [← pt_toRingHom x, pt_map, toRingHom_pt, toRingHom_pt]
def ptEquiv : (Sp R).pt A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt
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
variable {X Y Z S S' : Scheme.{0}}
namespace Scheme.pt
abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance
instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)
private theorem isOpen_aux_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : (Sp R).pt ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom
theorem isOpen_complex_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (g.pt ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]
end Scheme.pt
theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) : Continuous (f.pt : X.pt ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : f.pt ∘ g.pt = ((g ≫ f).pt : (Sp R).pt ℂ → _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (g ≫ f)
namespace Sp
variable (R : Type) [CommRing R]
theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : (Sp R).pt ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)
theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : (Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous
variable {R}
end Sp
namespace Scheme.Hom
abbrev An (π : X ⟶ S) (s : S.pt ℂ) : Type := {x : X.pt ℂ // π.pt x = s}
variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}
def anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') : π.An s → π'.An s' :=
  fun x => ⟨f.pt x.1, h x⟩
section Square
variable {π' : Y ⟶ S'} {s' : S'.pt ℂ}
  (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s')
@[simp]
theorem anOf_val (x : π.An s) : (f.anOf h x).1 = f.pt x.1 := rfl
theorem continuous_anOf : Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _
variable (k : S ⟶ S') (w : CategoryStruct.comp f π' = CategoryStruct.comp π k) (hs : k.pt s = s')
def anSq (w : CategoryStruct.comp f π' = CategoryStruct.comp π k) (hs : k.pt s = s') : π.An s → π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, pt.pt_comp, x.2, hs])
@[simp]
theorem anSq_val (x : π.An s) : (f.anSq k w hs x).1 = f.pt x.1 := rfl
end Square
section Triangle
variable {π' : Y ⟶ S} (w : CategoryStruct.comp f π' = π)
def an (w : CategoryStruct.comp f π' = π) : π.An s → π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, x.2])
@[simp]
theorem an_val (x : π.An s) : (f.an w x).1 = f.pt x.1 := rfl
theorem continuous_an : Continuous (f.an (s := s) w) :=
  f.continuous_anOf _
end Triangle
end Scheme.Hom
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic
namespace AlgebraicGeometry
variable {X Y S S' : Scheme.{0}} {k : Reg}
namespace Scheme.pt
instance complexPlots : Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩
end Scheme.pt
namespace Scheme.Hom
theorem regAt_pt (f : X ⟶ Y) (x : X.pt ℂ) : RegAt k f.pt x := by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, g ≫ f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]
variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}
theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)
theorem regAt_an {π' : Y ⟶ S} (w : CategoryStruct.comp f π' = π) (x : π.An s) :
    RegAt k (f.an w) x := f.regAt_anOf _ x
end Scheme.Hom
namespace Sp
variable {R : Type} [CommRing R]
theorem regAt_toRingHom_apply (x : (Sp R).pt ℂ) (r : R) :
    RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl
theorem regAt_toRingHom (x : (Sp R).pt ℂ) :
    RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)
variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
theorem regAt_point_iff {x : T → (Sp R).pt ℂ} :
    RegAt k x t ↔ RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩
theorem regAt_pt_iff {x : T → R →+* ℂ} :
    RegAt k (fun t => Sp.pt (x t)) t ↔ RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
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
variable (X : Scheme.{u})
def Os (x : X) : Type u := X.presheaf.stalk x
instance (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)
instance (x : X) : IsLocalRing (X.Os x) := by
  exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)
def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom
abbrev Raw : Type u := (x : X) → X.Os x
def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t
def RegOn (U : Set X) (s : X.Raw) : Prop :=
  ∀ x ∈ U, X.RegAt x s
open Classical in
def rawOf (U : X.Opens) (t : Γ(X, U)) : X.Raw :=
  fun x ↦ if h : x ∈ U then X.germOs U x h t else 0
variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom
def Hom.mapOs' (x : X) (y : Y) (h : f x = y) : Y.Os y →+* X.Os x :=
  h ▸ f.mapOs x
def Hom.rawMap : Y.Raw →+* X.Raw where
  toFun s x := f.mapOs x (s (f x))
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
namespace Hom
instance (x : X) : IsLocalHom (f.mapOs x) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom
instance (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)
lemma mapOs_germOs (U : Y.Opens) (x : X) (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s
lemma rawMap_apply (s : Y.Raw) (x : X) :
    f.rawMap s x = f.mapOs x (s (f x)) := rfl
lemma id_mapOs (x : X) : (𝟙 X : X ⟶ X).mapOs x = RingHom.id (X.Os x) :=
  CommRingCat.hom_ext_iff.mp (stalkMap_id X x)
lemma comp_mapOs (x : X) :
    (f ≫ g).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)
@[simp] lemma id_rawMap (X : Scheme.{u}) : (𝟙 X : X ⟶ X).rawMap = RingHom.id X.Raw := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_mapOs x) _
@[simp] lemma comp_rawMap : (f ≫ g).rawMap = f.rawMap.comp g.rawMap := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _
end Hom
variable (X)
lemma germOs_res {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    X.germOs U x hx (X.presheaf.map i.op s) =
      X.germOs V x (i.le hx) s :=
  X.presheaf.germ_res_apply i x hx s
lemma exists_germOs_eq {x : X} (a : X.Os x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)), X.germOs U x hx s = a :=
  X.presheaf.exists_germ_eq a
lemma rawOf_apply {U : X.Opens} (t : Γ(X, U)) {x : X} (hx : x ∈ U) :
    X.rawOf U t x = X.germOs U x hx t := dif_pos hx
lemma regOn_rawOf (U : X.Opens) (t : Γ(X, U)) : X.RegOn U (X.rawOf U t) :=
  fun _ hx ↦ ⟨U, hx, t, fun _ hy ↦ X.rawOf_apply t hy⟩
lemma germOs_ext {U : X.Opens} {s t : Γ(X, U)}
    (h : ∀ y hy, X.germOs U y hy s = X.germOs U y hy t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t h
lemma exists_regAt {x : X} (a : X.Os x) : ∃ s : X.Raw, X.RegAt x s ∧ s x = a := by
  obtain ⟨U, hx, t, rfl⟩ := X.exists_germOs_eq a
  exact ⟨_, X.regOn_rawOf U t x hx, X.rawOf_apply t hx⟩
variable {X} {x : X} {s t : X.Raw}
lemma RegAt.eventually (h : X.RegAt x s) : ∀ᶠ y in 𝓝 x, X.RegAt y s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U, hy, a, ha⟩
lemma RegAt.exists_mem (h : X.RegAt x s) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : ∀ y ∈ U, P y) (a : Γ(X, U)),
      ∀ y hy, s y = X.germOs U y hy a := by
  obtain ⟨V, hx, a, ha⟩ := h
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i : (⟨U, op⟩ : X.Opens) ⟶ V := homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U, op⟩, hx, fun _ hy ↦ (hU hy).2, X.presheaf.map i.op a, fun y hy ↦
    (ha y (i.le hy)).trans (X.germOs_res i y hy a).symm⟩
lemma RegAt.eventuallyEq (hs : X.RegAt x s) (ht : X.RegAt x t) (h : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  rw [ha x hxU, hb x hxV] at h
  obtain ⟨W, hx, i, j, h'⟩ := X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy), hb y (j.le hy), ← X.germOs_res i y hy, ← X.germOs_res j y hy, h']
lemma RegOn.exists_section {U : X.Opens} (h : X.RegOn U s) :
    ∃ a : Γ(X, U), ∀ y hy, X.germOs U y hy a = s y := by
  choose V hx hV b hb using fun x : U ↦
    (h x x.2).exists_mem (P := (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x : U) : V x ⟶ U := homOfLE fun _ hy ↦ hV x _ hy
  have cov : U ≤ ⨆ x, V x := fun y hy ↦
    le_iSup V (⟨y,hy⟩ : U) (hx ⟨y,hy⟩)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply X.germOs_ext
    intro z hz
    refine (X.germOs_res (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.germOs_res (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a, fun y hy ↦ ?_⟩
  let x : U := ⟨y,hy⟩
  erw [← X.germOs_res (i x) y (hx x)]
  exact (congrArg _ (ha x)).trans (hb x y _).symm
def RegOn.sectionOf {U : X.Opens} (h : X.RegOn U s) : Γ(X, U) :=
  h.exists_section.choose
@[simp]
lemma RegOn.germOs_sectionOf {U : X.Opens} (h : X.RegOn U s) (y : X) (hy : y ∈ U) :
    X.germOs U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy
lemma RegAt.map (x : X) {s : Y.Raw} (h : Y.RegAt (f x) s) : X.RegAt x (f.rawMap s) := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨f ⁻¹ᵁ U, hx, f.app U a, fun y hy ↦ by
    rw [f.rawMap_apply, ha (f y) hy]
    erw [f.mapOs_germOs]⟩
lemma RegAt.exists_regOn (h : X.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ X.RegOn U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩
lemma RegAt.exists₂ (hs : X.RegAt x s) (ht : X.RegAt x t) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a b : Γ(X, U)),
      (∀ y hy, s y = X.germOs U y hy a) ∧ ∀ y hy, t y = X.germOs U y hy b := by
  obtain ⟨U, hx, h, a, ha⟩ := hs.exists_mem ht.eventually
  have h : X.RegOn U t := h
  exact ⟨U, hx, a, h.sectionOf, ha, fun y hy ↦ (h.germOs_sectionOf y hy).symm⟩
variable {U : Set X}
lemma RegAt.mul (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s * t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a * b, fun y hy ↦ by rw [Pi.mul_apply, ha y hy, hb y hy, map_mul]⟩
variable (X)
@[simp] lemma regAt_zero (x : X) : X.RegAt x 0 :=
  ⟨⊤, trivial, 0, fun _ _ ↦ (map_zero _).symm⟩
@[simp] lemma regAt_one (x : X) : X.RegAt x 1 :=
  ⟨⊤, trivial, 1, fun _ _ ↦ (map_one _).symm⟩
@[simp] lemma regOn_zero (U : Set X) : X.RegOn U 0 := fun y _ ↦ X.regAt_zero y
@[simp] lemma regOn_one (U : Set X) : X.RegOn U 1 := fun y _ ↦ X.regAt_one y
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
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
namespace Scheme
lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] : Function.Injective (f.pt : X.pt A → _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)
def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩
instance (y : X) : Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))
lemma ptOs_map_injective (y : X) :
    Function.Injective ((X.ptOs y).map : (X.Os y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this
lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm
namespace pt
variable [IsLocalRing A] [IsLocalRing B]
def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)
@[simp] lemma support_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).support = f x.support := rfl
@[simp] lemma support_ptOs (y : X) : (X.ptOs y).support = y :=
  fromSpecStalk_closedPoint
lemma specializes_support (x : X.pt A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous
def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom
instance (x : X.pt A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom
def evalOs' (x : X.pt A) (y : X) (h : x.support = y) : X.Os y →+* A :=
  h ▸ x.evalOs
lemma evalOs'_rfl (x : X.pt A) : x.evalOs' _ rfl = x.evalOs := rfl
instance (x : X.pt A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y; rw [evalOs'_rfl]; infer_instance
@[simp] lemma ptOs_map_evalOs (x : X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)
@[simp] lemma ptOs_map_evalOs' (x : X.pt A) (y : X) (h : x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x
@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.Os y →+* A)
    (h : ((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)
@[simp] lemma evalOs'_ptOs (y : X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)
lemma evalOs'_pt (f : X ⟶ Y) (x : X.pt A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k) := by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x := ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs) := congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _
def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)
lemma eval_def' (x : X.pt A) (y : X) (h : x.support = y) (s : X.Raw) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl
lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h
lemma eval_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s) := by
  rw [eval_def' (f.pt x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl
@[simp] lemma eval_ptOs (y : X) (s : X.Raw) : (X.ptOs y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]
def lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Y.pt A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i, rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩
@[simp] lemma pt_lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : f.pt (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)
lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩
def restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) : U.toScheme.pt A :=
  x.lift U.ι (by rwa [U.range_ι])
@[simp] lemma pt_restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) :
    U.ι.pt (x.restrict U h) = x :=
  x.pt_lift _ _
end pt
end Scheme
namespace Sp
def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom
lemma raw_apply (r : R) (x : Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r := rfl
def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r) := by
  let φ := ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h : (Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl
lemma regAt_raw (r : R) (x : Sp R) : (Sp R).RegAt x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩
@[simp] lemma eval_raw [IsLocalRing A] (x : (Sp R).pt A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl
end Sp
namespace Scheme.Hom
def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw
@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)
lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)
lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    (f ≫ Sp.map g).spCoord a = f.spCoord (g a) := by
  funext x
  rw [spCoord_apply, spCoord_apply, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
    RingHom.comp_apply]
lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s := by
  have h : X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]
lemma exists_spCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    ∃ f : X ⟶ Sp R, f.spCoord = r := by
  have h' (a : R) : ∃ s, X.toSpecΓ.spCoord s = r a := by
    obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (h a)
    exact ⟨s, funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi : Function.Injective X.toSpecΓ.spCoord := by
    intro s t e
    apply X.germOs_ext
    intro x _
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ, e]
  choose s hs using h'
  let g : R →+* Γ(X, ⊤) :=
    { toFun := s
      map_zero' := hi (by simp only [hs, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hs])
      map_one' := hi (by simp only [hs, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hs]) }
  exact ⟨X.toSpecΓ ≫ Sp.map g,
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩
def ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) : X ⟶ Sp R :=
  (exists_spCoord r h).choose
@[simp] lemma spCoord_ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    (ofSpCoord r h).spCoord = r :=
  (exists_spCoord r h).choose_spec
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
open CategoryTheory Topology Filter OAI.NumberTheory.Transcendence.Analytic
namespace AlgebraicGeometry
variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
namespace Sp
theorem complex_support_mem (x : (Sp R).pt ℂ) (r : R) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0 := by
  rw [← pt_toRingHom x, toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp
theorem continuous_support :
    Continuous (fun x : (Sp R).pt ℂ => x.support) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r,rfl⟩
  have e : ((fun x : (Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum _)))
      = {x | x.toRingHom r ≠ 0} := Set.ext fun x => complex_support_mem x r
  erw [e]
  exact isOpen_ne_fun (continuous_toRingHom_apply R r) continuous_const
end Sp
theorem Scheme.pt.continuous_support :
    Continuous (fun x : X.pt ℂ => x.support) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact hU.preimage (g.continuous.comp Sp.continuous_support)
namespace Sp
private lemma exists_fraction (x : Sp R) (a : (Sp R).Os x) :
    ∃ r s : R, IsUnit (raw s x) ∧ a * raw s x = raw r x := by
  let p : PrimeSpectrum R := x
  let B := (Spec.structureSheaf R).presheaf.stalk p
  have h (r) : raw r x = algebraMap R B r := raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e
theorem regAt_eval {x : (Sp R).pt ℂ} {f : (Sp R).Raw}
    (h : (Sp R).RegAt x.support f) :
    RegAt k (fun y => y.eval f) x := by
  obtain ⟨r,s,u,e⟩ := exists_fraction _ (f x.support)
  have hs : x.toRingHom s ≠ 0 := by
    rw [← eval_raw]
    exact (u.map x.evalOs).ne_zero
  have he := (h.mul (regAt_raw s _)).eventuallyEq (regAt_raw r _) e
  apply ((regAt_toRingHom_apply x r).div (regAt_toRingHom_apply x s) hs).congr
  filter_upwards [continuous_support.continuousAt.tendsto.eventually he,
      (continuous_toRingHom_apply R s).continuousAt.eventually_ne hs] with y ey hy
  apply (div_eq_iff hy).mpr
  rw [← eval_raw, ← eval_raw, ← map_mul]
  exact y.eval_congr ey.symm
end Sp
section Final
variable {Z : Type*} [TopologicalSpace Z] {f : X.pt ℂ → Z} {U : Set (X.pt ℂ)}
theorem Scheme.pt.continuousOn_iff (hU : IsOpen U) :
    ContinuousOn f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h R _ g => h.comp g.continuous_pt.continuousOn (fun _ => id), fun h => ?_⟩
  rw [continuousOn_open_iff hU]
  intro V hV
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact (h R g).isOpen_inter_preimage (hU.preimage g.continuous_pt) hV
variable [Plots Z]
theorem regOn_pt_iff (hU : IsOpen U) :
    RegOn k f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      RegOn k (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h _ _ g _ hx => (h hx).comp (g.regAt_pt _), fun h => ?_⟩
  have hc := (Scheme.pt.continuousOn_iff hU).mpr
    (fun R _ g => (h R g).continuousOn)
  intro x hx
  filter_upwards [hU.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (hU.mem_nhds hy), ?_⟩
  rintro l le _ p s rfl ⟨R, _, g, q, e, hq⟩
  rw [e.eq_of_nhds] at hy
  exact (((h R g hy).mono le).comp (Sp.regAt_point_iff.mpr hq)).plotAt.congr (e.symm.fun_comp f)
end Final
theorem Scheme.pt.regAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun y => y.eval f) x := by
  obtain ⟨U,hx,hU⟩ := h.exists_regOn
  have ho := U.isOpen.preimage continuous_support
  refine (regOn_pt_iff ho).mpr ?_ hx
  intro R _ g
  simp only [Function.comp_def, eval_pt]
  intro y hy
  exact Sp.regAt_eval ((hU _ hy).map g _)
theorem Scheme.RegAt.holAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun y => y.eval f) x := pt.regAt_eval h
theorem Scheme.pt.continuousAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ContinuousAt (fun y => y.eval f) x :=
  h.holAt_eval.continuousAt
namespace Scheme.pt
variable {I : Type*} {l : Filter I}
theorem exists_affine (x : X.pt ℂ) :
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (_ : IsOpenImmersion g)
      (y : (Sp R).pt ℂ), g.pt y = x := by
  let f := X.affineCover.f (X.affineCover.idx x.support)
  have h : x.support ∈ Set.range f := X.affineCover.covers _
  have : IsOpenImmersion f := by unfold f; infer_instance
  have e := x.pt_lift f h
  exact ⟨_, _, f, this, _, e⟩
theorem eventually_range_pt (g : X ⟶ Y) [IsOpenImmersion g] (x : X.pt ℂ)
    {v : I → Y.pt ℂ}
    (h : Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
    ∀ᶠ i in l, v i ∈ Set.range g.pt := by
  have := g.isOpenEmbedding.isOpen_range.eventually_mem
    (show (g.pt x).support ∈ Set.range g from ⟨_,rfl⟩)
  exact (h.eventually this).mono fun _ => (mem_range_pt_iff _ _).mpr
theorem pull_eval (g : X ⟶ Y) [SurjectiveOnStalks g]
    {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ∃ s : Y.Raw, Y.RegAt (g.pt x).support s ∧
      ∀ᶠ z in 𝓝 x.support, g.rawMap s z = f z := by
  obtain ⟨a,e⟩ := g.stalkMap_surjective x.support (f x.support)
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩
section Limit
def EvalLimit (u : I → X.pt ℂ) (l : Filter I) (x : X.pt ℂ) : Prop :=
  Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
  ∀ f : X.Raw, X.RegAt x.support f →
    Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))
variable {u : I → X.pt ℂ} {x : X.pt ℂ}
theorem EvalLimit.of_preimmersion
    (g : X ⟶ Y) [IsPreimmersion g] {v : I → Y.pt ℂ}
    (h : EvalLimit v l (g.pt x)) (e : v =ᶠ[l] g.pt ∘ u) :
    EvalLimit u l x := by
  have hc : Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
    g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  have ht := h.2 s hs
  rw [eval_pt, x.eval_congr es.self_of_nhds] at ht
  apply ht.congr'
  filter_upwards [e,hc.eventually es] with i ei hi
  rw [ei, Function.comp_apply, eval_pt]
  exact (u i).eval_congr hi
theorem EvalLimit.tendsto_affine {u : I → (Sp R).pt ℂ} {x : (Sp R).pt ℂ}
    (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  rw [(Sp.isEmbedding_toRingHom R).tendsto_nhds_iff,tendsto_pi_nhds]
  intro r
  simpa only [Sp.eval_raw] using! h.2 _ (Sp.regAt_raw r _)
theorem EvalLimit.tendsto (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  classical
  obtain ⟨R,_,g,_,z,rfl⟩ := exists_affine x
  let v : I → (Sp R).pt ℂ := fun i =>
    if h : u i ∈ Set.range g.pt then h.choose else z
  have e : g.pt ∘ v =ᶠ[l] u := by
    filter_upwards [eventually_range_pt g z h.1] with i hi
    simp only [Function.comp_apply,v,dif_pos hi]
    exact hi.choose_spec
  have hv := (EvalLimit.of_preimmersion g h e.symm).tendsto_affine
  exact (g.continuous_pt.continuousAt.tendsto.comp hv).congr' e
theorem tendsto_iff : Tendsto u l (𝓝 x) ↔
    Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
    ∀ f : X.Raw, X.RegAt x.support f →
      Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
  ⟨fun h => ⟨continuous_support.continuousAt.tendsto.comp h,
    fun _ hf => (continuousAt_eval hf).tendsto.comp h⟩,
   EvalLimit.tendsto⟩
end Limit
section Regular
def EvalReg (k : Reg) (u : T → X.pt ℂ) (t : T) : Prop :=
  ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
    ∀ f : X.Raw, X.RegAt (u z).support f → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).eval f) z
variable {u : T → X.pt ℂ}
theorem EvalReg.of_preimmersion (g : X ⟶ Y) [IsPreimmersion g]
    {v : T → Y.pt ℂ} (h : EvalReg k v t) (e : v =ᶠ[𝓝 t] g.pt ∘ u) :
    EvalReg k u t := by
  unfold EvalReg
  filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
  have hc : ContinuousAt (fun w => (u w).support) z :=
    g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  apply (hz.2 s (by rw [ez.eq_of_nhds]; exact hs)).congr
  filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
  rw [ew, Function.comp_apply, eval_pt]
  exact (u w).eval_congr hw
theorem EvalReg.affine {u : T → (Sp R).pt ℂ} (h : EvalReg k u t) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [Sp.regAt_point_iff, regAt_pi']
  filter_upwards [h] with z hz
  intro r
  simpa only [Sp.eval_raw] using! hz.2 _ (Sp.regAt_raw r _)
theorem EvalReg.regAt (h : EvalReg k u t) : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  classical
  obtain ⟨R,_,g,_,x,hx⟩ := exists_affine (u t)
  let v : T → (Sp R).pt ℂ := fun z =>
    if h : u z ∈ Set.range g.pt then h.choose else x
  have he : ∀ᶠ z in 𝓝 t, u z ∈ Set.range g.pt :=
    eventually_range_pt g x (by rw [hx]; exact h.self_of_nhds.1)
  have e : g.pt ∘ v =ᶠ[𝓝 t] u := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,v,dif_pos hz]
    exact hz.choose_spec
  have hv := (EvalReg.of_preimmersion g h e.symm).affine
  exact ((g.regAt_pt _).comp hv).congr e
theorem regAt_iff : (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
      ∀ f : X.Raw, X.RegAt (u z).support f → (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun w => (u w).eval f) z :=
  ⟨fun h => h.eventually.mono (fun _ hz =>
      ⟨continuous_support.continuousAt.comp hz.continuousAt,
       fun _ hf => (regAt_eval hf).comp hz⟩),
    EvalReg.regAt⟩
end Regular
end Scheme.pt
namespace Scheme.Hom
variable (f : X ⟶ Y)
theorem range_pt_support [SurjectiveOnStalks f] {K : Type} [Field K] :
    Set.range (f.pt : X.pt K → _) = pt.support ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g := y.evalOs' _ hz.symm
    have hk : RingHom.ker (f.mapOs z) ≤ RingHom.ker g := by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu := (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map (f.mapOs z)).ne_zero ha
    let h := (f.mapOs z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e : h.comp (f.mapOs z) = g := RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h, ?_⟩
    rw [pt.pt_map, pt_ptOs, pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _
theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_), f.pt_injective⟩
  have ht : Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u := id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto
theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support
theorem isClosedEmbedding_pt [IsClosedImmersion f] :
    IsClosedEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isClosedEmbedding.isClosed_range.preimage pt.continuous_support
theorem regAt_pt_comp_iff [IsPreimmersion f] {u : T → X.pt ℂ} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => f.pt (u z)) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩
variable {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
def anSupport (π : X ⟶ S) (s : S.pt ℂ) : C(π.An s, X) :=
  ⟨fun x => x.1.support, pt.continuous_support.comp continuous_subtype_val⟩
theorem isEmbedding_an [IsPreimmersion f] (w : CategoryStruct.comp f π' = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)
theorem regAt_an_comp_iff [IsPreimmersion f] (w : CategoryStruct.comp f π' = π) {u : T → π.An s} :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt) k (fun z => f.an w (u z)) t ↔ (OAI.NumberTheory.Transcendence.Analytic.RegAt) k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff
theorem range_an_support [SurjectiveOnStalks f] (w : CategoryStruct.comp f π' = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩
theorem isOpenEmbedding_an [IsOpenImmersion f] (w : CategoryStruct.comp f π' = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩
def chartOpenAux {U V : Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g : U → V) (h : IsOpenEmbedding g) (hg : ∀ u, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g u)
    (hi : ∀ (v : V → U) (x : V), (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => g (v z)) x → (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) v x) :
    Chart U V where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph g
  regOn _ _ := hg _
  regOn_symm := by
    let e := h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))
def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)
def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : CategoryStruct.comp f π' = π) :
    Chart (π.An s) (π'.An s) :=
  chartOpenAux (f.an w) (f.isOpenEmbedding_an w) (f.regAt_an w)
    (fun _ _ => (f.regAt_an_comp_iff w).mp)
variable [IsOpenImmersion f]
section
variable [Nonempty (X.pt ℂ)]
@[simp] theorem ptOpenChart_source : f.ptOpenChart.source = Set.univ := rfl
@[simp] theorem ptOpenChart_target : f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _
@[simp] theorem coe_ptOpenChart : (f.ptOpenChart : X.pt ℂ → Y.pt ℂ) = f.pt := rfl
end
section
variable [Nonempty (π.An s)] (w : CategoryStruct.comp f π' = π)
@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s := s) w).source = Set.univ := rfl
@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s := s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _
@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w : π.An s → π'.An s) = f.an w := rfl
end
end Scheme.Hom
namespace Scheme.pt
open CategoryTheory.Limits
def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩
lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)
lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))
private lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) p z}
      algebraMap_mem' := fun _ _ => regAt_const
      add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]
lemma holPair (w : X.pt ℂ × Y.pt ℂ) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)
def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt
end Scheme.pt
open CategoryTheory.Limits
section Pullback
variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)
include h
theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.snd) e)
    · intro _ u v e
      have e₁ : CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp v prod.fst) f = u := by simpa [prod.lift_fst] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.fst) e.symm
      have e₂ : CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp v prod.snd) g = u := by simpa [prod.lift_snd] using congrArg (fun v => CategoryTheory.CategoryStruct.comp v prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance
open Scheme
theorem _root_.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt
theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩
variable {y : Y.pt ℂ} {s : S.pt ℂ} (e : g.pt y = s)
section
variable {π : P ⟶ S} (w : CategoryStruct.comp a f = π)
end
end Pullback
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry
variable {P X Y S : Scheme.{0}}
section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)
def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)
theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl
variable {k : Reg}
end Pullback
namespace Scheme.Hom
variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl
section
variable [AlgebraicGeometry.IsSeparated f]
theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)
instance t2Space_an (y : Y.pt ℂ) : T2Space (f.An y) where
  t2 x x' := f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x x'
    (x.2.trans x'.2.symm)
end
instance _root_.AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
    T2Space (X.pt ℂ) where
  t2 x x' := (terminal.from X).isSeparatedMap_pt x x' (pt.ext (Subsingleton.elim ..))
section
variable [IsOpenImmersion (pullback.diagonal f)]
theorem isLocallyInjective_pt : IsLocallyInjective (f.pt : X.pt ℂ → _) := by
  rw [IsLocallyInjective_iff_isOpenEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isOpenEmbedding _).comp (isOpenEmbedding_pt _)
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
variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}
def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth
def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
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
variable {X S : Scheme.{u}} {ι : Type*}
def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)
structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth
structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallyEtale
structure Coord (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalCoord z
structure Chart (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalChart z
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
variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}
lemma formallyEtale_iff :
    f.FormallyEtale ↔ f.FormallySmooth ∧ f.FormallyUnramified := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm
lemma FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth :=
  (formallyEtale_iff.mp hf).1
lemma FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified :=
  (formallyEtale_iff.mp hf).2
lemma FormallyEtale.of_bijective (hf : Bijective f) : f.FormallyEtale :=
  formallyEtale_iff.mpr ⟨.of_bijective hf, .of_surjective hf.2⟩
lemma FormallyEtale.localization [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).FormallyEtale :=
  formallyEtale_algebraMap.mpr (.of_isLocalization M)
lemma FormallySmooth.of_comp (hf : f.FormallyUnramified)
    (h : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  algebraize [f, g, g.comp f]
  exact Algebra.FormallySmooth.of_restrictScalars R A B
lemma FormallySmooth.lift (hf : f.FormallySmooth)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  algebraize [f, r, p.comp r]
  let q : B →ₐ[R] C := ⟨p, fun _ ↦ rfl⟩
  let x : A →ₐ[R] C := ⟨a, RingHom.congr_fun h.symm⟩
  let y := Algebra.FormallySmooth.liftOfSurjective x q surj nilp
  exact ⟨y.toRingHom, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
    x q surj nilp), RingHom.ext y.commutes⟩
lemma FormallyUnramified.ext (hf : f.FormallyUnramified) {p : B →+* C}
    (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f) : a = b := by
  algebraize [f, b.comp f]
  let x : A →ₐ[R] B := ⟨a, RingHom.congr_fun hh⟩
  let y : A →ₐ[R] B := ⟨b, fun _ ↦ rfl⟩
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)
lemma FormallySmooth.of_lift (h : ∀ ⦃D : Type max u v⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r) :
    f.FormallySmooth := by
  let := f.toAlgebra
  let P := Algebra.Generators.self R A
  let a := IsScalarTower.toAlgHom R P.Ring A
  let p := a.kerSquareLift
  have surj : Surjective p :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨b, h1, h2⟩ := h p.toRingHom surj sq _ p.comp_algebraMap
  exact Algebra.FormallySmooth.of_split a ⟨b, RingHom.congr_fun h2⟩
    (AlgHom.ext (RingHom.congr_fun h1))
lemma FormallyUnramified.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f → a = b) :
    f.FormallyUnramified := by
  let := f.toAlgebra
  let p := (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  constructor
  by_contra! hn
  obtain ⟨a, b, ne⟩ := (KaehlerDifferential.endEquiv R A).injective.nontrivial
  exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
    (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
    (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))
variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial
def UnramCoord (f : R →+* A) (z : ι → A) : Prop :=
  (eval₂Hom f z).FormallyUnramified
lemma formalChart_iff : f.FormalChart z ↔ f.FormalCoord z ∧ f.UnramCoord z :=
  formallyEtale_iff
lemma FormalChart.formalCoord (h : f.FormalChart z) : f.FormalCoord z :=
  (formalChart_iff.mp h).1
lemma FormalCoord.formallySmooth (h : f.FormalCoord z) : f.FormallySmooth := by
  have : (eval₂Hom f z).comp (algebraMap R _) = f := RingHom.ext (eval₂Hom_C _ _)
  rw [← this]
  exact .comp (formallySmooth_algebraMap.mpr inferInstance) h
lemma FormalCoord.lift (hf : f.FormalCoord z)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨b, hp, hb⟩ := FormallySmooth.lift hf surj nilp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  refine ⟨b, hp, RingHom.ext fun x ↦ ?_, fun i ↦ ?_⟩
  · simpa using RingHom.congr_fun hb (MvPolynomial.C x)
  · simpa using RingHom.congr_fun hb (X i)
lemma UnramCoord.ext (hf : f.UnramCoord z)
    {p : B →+* C} (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom, comp_eval₂Hom, hh, funext hz])
lemma FormalCoord.of_lift (h : ∀ ⦃D : Type max u v w⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq (r.comp MvPolynomial.C)
    (by rw [← RingHom.comp_assoc, hr]; exact RingHom.ext (eval₂Hom_C _ _))
    (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
  refine ⟨b, hp, ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact RingHom.congr_fun hb x
  · simpa using hz i
lemma UnramCoord.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f →
    (∀ i, a (z i) = b (z i)) → a = b) :
    f.UnramCoord z :=
  FormallyUnramified.of_ext fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
    (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
    (fun i ↦ by simpa using RingHom.congr_fun hab (X i))
lemma FormalCoord.restrict (h : f.FormalCoord z) {e : κ → ι} (he : Injective e) :
    f.FormalCoord (z ∘ e) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  choose w hw using fun i ↦ surj (z i)
  obtain ⟨b, hp, hb, hz⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr (extend e v w) (by
    intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hv j
    · rw [extend_apply' _ _ _ hi]
      exact hw i)
  exact ⟨b, hp, hb, fun j ↦ (hz (e j)).trans (he.extend_apply _ _ _)⟩
lemma formalCoord_empty [IsEmpty ι] : f.FormalCoord z ↔ f.FormallySmooth := by
  refine ⟨FormalCoord.formallySmooth, fun h ↦ FormalCoord.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
  obtain ⟨b, hp, hb⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr
  exact ⟨b, hp, hb, isEmptyElim⟩
lemma FormallyUnramified.unramCoord (h : f.FormallyUnramified) (z : ι → A) : f.UnramCoord z :=
  UnramCoord.of_ext fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab
lemma unramCoord_empty [IsEmpty ι] : f.UnramCoord z ↔ f.FormallyUnramified :=
  ⟨fun h ↦ .of_ext fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab isEmptyElim,
   fun h ↦ h.unramCoord _⟩
lemma formalChart_empty [IsEmpty ι] : f.FormalChart z ↔ f.FormallyEtale := by
  rw [formalChart_iff, formallyEtale_iff, formalCoord_empty, unramCoord_empty]
lemma FormalCoord.postcomp (hf : f.FormalCoord z) (hg : g.FormallySmooth) :
    (g.comp f).FormalCoord (g ∘ z) := by
  unfold FormalCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
  rw [← comp_eval₂Hom]
  exact .comp hf hg
lemma FormalChart.postcomp (hf : f.FormalChart z) (hg : g.FormallyEtale) :
    (g.comp f).FormalChart (g ∘ z) := by
  unfold FormalChart
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
  rw [← comp_eval₂Hom]
  exact .comp hf hg
section Quotient
variable {w : κ → A}
end Quotient
section BaseChange
variable {S : Type*} [CommRing S] [Algebra R S] [Algebra R A]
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
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
lemma locallyOfFinitePresentation_of_comp_ft (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    ((RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left)).mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show g (f x) ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ g ⁻¹ᵁ U from hxU)
  obtain ⟨W, hW, hxW, leW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ V from hxV)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, leW,
    RingHom.FinitePresentation.of_comp_finiteType _ ?_ (g.finiteType_appLE hU hV leV)⟩
  rw [← CommRingCat.hom_comp]
  erw [f.appLE_comp_appLE]
  exact (f ≫ g).finitePresentation_appLE hU hW _
namespace Scheme.Hom
variable {x : X}
lemma fpAt (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) : f.FPAt x :=
  ⟨⊤, trivial, inferInstance⟩
lemma fp_iff_forall_fpAt : LocallyOfFinitePresentation f ↔ ∀ x, f.FPAt x := by
  refine ⟨fun _ ↦ fpAt f, fun h ↦ ?_⟩
  choose U hx hU using h
  letI : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation) (Q := RingHom.FinitePresentation)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) U
    (top_le_iff.mp ?_) hU
  exact fun x _ ↦ le_iSup U x (hx x)
lemma FPAt.shrink (h : f.FPAt x) {U : X.Opens} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ LocallyOfFinitePresentation (V.ι ≫ f) := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  rw [← X.homOfLE_ι (inf_le_right (a := U) (b := V)), Category.assoc]
  infer_instance
lemma FPAt.comp (hf : f.FPAt x) (hg : g.FPAt (f x)) : (f ≫ g).FPAt x := by
  obtain ⟨U, hx, hU⟩ := hg
  obtain ⟨V, leV, hxV, hV⟩ := hf.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  have : LocallyOfFinitePresentation (f.resLE U V leV ≫ U.ι) := by rwa [f.resLE_comp_ι]
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) U.ι
  refine ⟨V, hxV, ?_⟩
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc]
  infer_instance
lemma FPAt.of_comp_ft (h : (f ≫ g).FPAt x) {U : Y.Opens} (hx : f x ∈ U)
    [LocallyOfFiniteType (U.ι ≫ g)] : f.FPAt x := by
  obtain ⟨V, leV, hxV, hV⟩ := h.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc] at hV
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) (U.ι ≫ g)
  refine ⟨V, hxV, ?_⟩
  rw [← f.resLE_comp_ι leV]
  infer_instance
lemma FPAt.of_comp (h : (f ≫ g).FPAt x) (hg : g.FPAt (f x)) : f.FPAt x :=
  let ⟨_U, hx, _hU⟩ := hg
  h.of_comp_ft hx
lemma FPAt.of_open (h : (f ≫ g).FPAt x) [IsOpenImmersion f] : g.FPAt (f x) := by
  obtain ⟨U, hx, hU⟩ := h
  rw [← Category.assoc] at hU
  refine ⟨(U.ι ≫ f).opensRange, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rw [← isoOpensRange_inv_comp, Category.assoc]
  infer_instance
variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}
lemma smoothAt (f : X ⟶ Y) [Smooth f] (x : X) : f.SmoothAt x :=
  ⟨f.fpAt x, mem_smoothLocus.mp ((f.smoothLocus_eq_top).ge (show x ∈ (⊤ : X.Opens) from trivial))⟩
lemma etaleAt (f : X ⟶ Y) [AlgebraicGeometry.Etale f] (x : X) : f.EtaleAt x :=
  ⟨f.fpAt x, RingHom.formallyEtale_iff.mpr
    ⟨(f.smoothAt x).formal, FormallyUnramified.stalkMap _ _⟩⟩
lemma EtaleAt.smoothAt (h : f.EtaleAt x) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩
lemma smooth_iff_forall_smoothAt : Smooth f ↔ ∀ x, f.SmoothAt x := by
  refine ⟨fun _ ↦ f.smoothAt, fun h ↦ ?_⟩
  have := fp_iff_forall_fpAt.mpr (fun x ↦ (h x).fpAt)
  exact smoothLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦ mem_smoothLocus.mpr (h x).formal)
variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}
lemma Coord.smoothAt (h : f.Coord x z) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩
lemma Chart.coord (h : f.Chart x z) : f.Coord x z :=
  ⟨h.fpAt, h.formal.formalCoord⟩
lemma Chart.smoothAt (h : f.Chart x z) : f.SmoothAt x :=
  h.coord.smoothAt
lemma Coord.restrict (h : f.Coord x z) {e : κ → ι} (he : Function.Injective e) :
    f.Coord x (z ∘ e) :=
  ⟨h.fpAt, h.formal.restrict he⟩
lemma coord_empty [IsEmpty ι] : f.Coord x z ↔ f.SmoothAt x :=
  ⟨Coord.smoothAt, fun h ↦ ⟨h.fpAt, RingHom.formalCoord_empty.mpr h.formal⟩⟩
lemma chart_empty [IsEmpty ι] : f.Chart x z ↔ f.EtaleAt x :=
  ⟨fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mp h.formal⟩,
   fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mpr h.formal⟩⟩
lemma SmoothAt.comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).SmoothAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
lemma SmoothAt.of_comp (h : (f ≫ g).SmoothAt x) (hg : g.EtaleAt (f x)) :
    f.SmoothAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩
lemma EtaleAt.comp (hf : f.EtaleAt x) (hg : g.EtaleAt (f x)) :
    (f ≫ g).EtaleAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩
section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : A →+* B} {w : ι → A}
lemma _root_.RingHom.FormalCoord.of_postcomp_bijective
    (h : (b.comp a).FormalCoord (b ∘ w)) (hb : Function.Bijective b) : a.FormalCoord w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)
lemma _root_.RingHom.FormalChart.of_postcomp_bijective
    (h : (b.comp a).FormalChart (b ∘ w)) (hb : Function.Bijective b) : a.FormalChart w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)
end
private lemma bijective_stalk_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)
lemma Coord.of_open (h : (f ≫ g).Coord x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Coord (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma SmoothAt.of_open (h : (f ≫ g).SmoothAt x) [IsOpenImmersion f] :
    g.SmoothAt (f x) :=
  (coord_empty (z := Empty.elim)).mp (Coord.of_open (coord_empty.mpr h))
lemma Chart.of_open (h : (f ≫ g).Chart x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Chart (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩
lemma EtaleAt.of_open (h : (f ≫ g).EtaleAt x) [IsOpenImmersion f] :
    g.EtaleAt (f x) :=
  (chart_empty (z := Empty.elim)).mp (Chart.of_open (chart_empty.mpr h))
lemma SmoothAt.eventually (h : f.SmoothAt x) : ∀ᶠ y in 𝓝 x, f.SmoothAt y := by
  obtain ⟨U, hx, hU⟩ := h.fpAt
  let a : U := ⟨x, hx⟩
  have ha : a ∈ (U.ι ≫ f).smoothLocus :=
    mem_smoothLocus.mpr (((U.ι.smoothAt a).comp h).formal)
  have hop := U.ι.isOpenEmbedding.isOpenMap _ (U.ι ≫ f).smoothLocus.isOpen
  apply mem_of_superset (hop.mem_nhds (show x ∈ _ from ⟨a, ha, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  exact SmoothAt.of_open ⟨Hom.fpAt _ _, mem_smoothLocus.mp hy⟩
lemma SmoothAt.nhds (h : f.SmoothAt x) : ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, smooth_iff_forall_smoothAt.mpr fun y ↦
    (smoothAt _ y).comp (hU y.property)⟩
section affine
variable {U : Y.Opens} {V : X.Opens}
lemma _root_.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs
    (hV : IsAffineOpen V) (hx : x ∈ V) : (X.germOs V x hx).FormallyEtale := by
  let := (X.germOs V x hx).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  exact RingHom.FormallyEtale.localization (R := Γ(X, V)) (A := X.Os x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
lemma comp_germOs_appLE (f : X ⟶ Y) (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (f.mapOs x).comp (Y.germOs U (f x) (e hx)) =
      (X.germOs V x hx).comp (f.appLE U V e).hom :=
  RingHom.ext fun a ↦ (f.mapOs_germOs _ _ _ _).trans
    (X.germOs_res (CategoryTheory.homOfLE e) x hx (f.app U a)).symm
lemma exists_affine_pair_nhds (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      V ≤ f ⁻¹ᵁ U ∧ x ∈ V := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨U, V, hU, hV, e, hxV⟩
lemma formallyUnramified_mapOs_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V e).hom.toAlgebra
    (f.mapOs x).FormallyUnramified ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V e).hom.toAlgebra
  let := (X.germOs V x hx).toAlgebra
  let := ((X.germOs V x hx).comp (f.appLE U V e).hom).toAlgebra
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.Os x) p := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsScalarTower Γ(Y, U) Γ(X, V) (X.Os x) := .of_algebraMap_eq' rfl
  refine Iff.trans (b := ((f.mapOs x).comp (Y.germOs U (f x) (e hx))).FormallyUnramified)
    ⟨(hU.formallyEtale_germOs _).formallyUnramified.comp, .of_comp⟩ ?_
  rw [comp_germOs_appLE f e hx]
  exact Algebra.FormallyUnramified.iff_of_equiv ((IsLocalization.algEquiv
    p.primeCompl (X.Os x) (Localization.AtPrime p)).restrictScalars Γ(Y, U))
lemma formallyUnramified_iff_forall_mapOs :
    FormallyUnramified f ↔ ∀ x, (f.mapOs x).FormallyUnramified := by
  refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _, fun h ↦
    ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
  let := (f.appLE U V e).hom.toAlgebra
  refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
  have hs : Function.Surjective hV.primeIdealOf := fun q ↦
    ⟨hV.isoSpec.inv q, congrArg (fun (g : Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs q
  exact (formallyUnramified_mapOs_iff hU hV e hx).mp (h x)
lemma eventually_formallyUnramified_mapOs [LocallyOfFiniteType f]
    (h : (f.mapOs x).FormallyUnramified) :
    ∀ᶠ y in 𝓝 x, (f.mapOs y).FormallyUnramified := by
  obtain ⟨U, V, hU, hV, e, hx⟩ := f.exists_affine_pair_nhds x
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  have op : IsOpen (hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y, U) Γ(X, V)) :=
    Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
  apply mem_of_superset ((V.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds
    ⟨⟨x, hx⟩, (formallyUnramified_mapOs_iff hU hV e hx).mp h, rfl⟩)
  rintro _ ⟨⟨y, hy⟩, h', rfl⟩
  exact (formallyUnramified_mapOs_iff hU hV e hy).mpr h'
end affine
lemma etaleAt_iff :
    f.EtaleAt x ↔ f.SmoothAt x ∧ (f.mapOs x).FormallyUnramified :=
  ⟨fun h ↦ ⟨h.smoothAt, h.formal.formallyUnramified⟩,
    fun ⟨s, u⟩ ↦ ⟨s.fpAt, RingHom.formallyEtale_iff.mpr ⟨s.formal, u⟩⟩⟩
lemma etale_iff_forall_etaleAt : AlgebraicGeometry.Etale f ↔ ∀ x, f.EtaleAt x := by
  refine ⟨fun _ ↦ f.etaleAt, fun h ↦ ?_⟩
  have := smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt)
  have := formallyUnramified_iff_forall_mapOs.mpr (fun x ↦ (h x).formal.formallyUnramified)
  exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _
lemma EtaleAt.eventually (h : f.EtaleAt x) : ∀ᶠ y in 𝓝 x, f.EtaleAt y := by
  obtain ⟨U, hx, hU⟩ := h.smoothAt.nhds
  letI : CommRing ((U : Scheme).Os ⟨x,hx⟩) := Scheme.instCommRingOs _ _
  have atU := ((U.ι.etaleAt ⟨x, hx⟩).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)
lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩
end Scheme.Hom
end AlgebraicGeometry
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open IsLocalRing
class StrictHenselian (R : Type*) [CommRing R] : Prop extends HenselianLocalRing R where
  sepClosed : IsSepClosed (ResidueField R)
instance : type_of% @StrictHenselian.sepClosed := @StrictHenselian.sepClosed
lemma isSepClosed_transfer {K L : Type*} [Field K] [Field L] [IsSepClosed L]
    (e : K ≃+* L) : IsSepClosed K := by
  refine IsSepClosed.of_exists_root K fun p _ hp hs => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero e.toRingHom p hp.degree_pos.ne' hs
  obtain ⟨y, rfl⟩ := (show Function.Surjective e.toRingHom from e.surjective) x
  rw [Polynomial.eval₂_at_apply, map_eq_zero] at hx
  exact ⟨y, hx⟩
instance (priority := 100) (K : Type*) [Field K] [IsSepClosed K] : StrictHenselian K where
  sepClosed := isSepClosed_transfer
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩).symm
namespace Hensel
open Polynomial
variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
section
variable [Algebra A R]
private theorem stdEtale_pair_lift (P : StandardEtalePair A)
    (f : P.Ring →ₐ[A] ResidueField R) :
    ∃ g : P.Ring →ₐ[A] R, (IsScalarTower.toAlgHom A R (ResidueField R)).comp g = f := by
  have h := P.hasMap_X.map f
  obtain ⟨a, ha, ha'⟩ := ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mp (show HenselianLocalRing R from ‹_›)
    (P.f.map (algebraMap A R)) (P.monic_f.map _) (f P.X)
    (by rw [aeval_map_algebraMap]; exact h.1)
    (by rw [derivative_map, aeval_map_algebraMap]; exact h.isUnit_derivative_f.ne_zero)
  have ha'' : algebraMap R (ResidueField R) a = f P.X := ha'
  have hmap : P.HasMap a := by
    rw [Polynomial.IsRoot, eval_map_algebraMap] at ha
    refine ⟨ha, IsUnit.of_map (residue R) _ ?_⟩
    rw [← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply, ha'']
    exact h.2
  refine ⟨P.lift a hmap, P.hom_ext ?_⟩
  rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
  exact ha''
private theorem stdEtale_lift [Algebra.IsStandardEtale A S]
    (f : S →ₐ[A] ResidueField R) : ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation A S) := inferInstance
  obtain ⟨g, hg⟩ := stdEtale_pair_lift P.P (f.comp P.equivRing.symm.toAlgHom)
  refine ⟨g.comp P.equivRing.toAlgHom, fun s => ?_⟩
  simpa using DFunLike.congr_fun hg (P.equivRing s)
private theorem changeBase {B : Type*} [CommRing B] [Algebra A B] [Algebra B S]
    [IsScalarTower A B S] [Algebra.IsStandardEtale B S]
    (f : S →ₐ[A] ResidueField R) (g : B →ₐ[A] R)
    (hw : ∀ b, residue R (g b) = f (algebraMap B S b)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  let := g.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq fun a => (g.commutes a).symm
  let F : S →ₐ[B] ResidueField R :=
    { f with
      commutes' := by
        intro b
        rw [IsScalarTower.algebraMap_apply B R (ResidueField R)]
        exact (hw b).symm }
  obtain ⟨g', hg'⟩ := stdEtale_lift F
  exact ⟨g'.restrictScalars A, hg'⟩
private theorem mv_surjective {ι : Type*} (f : MvPolynomial ι A →ₐ[A] ResidueField R) :
    ∃ g : MvPolynomial ι A →ₐ[A] R, ∀ p, residue R (g p) = f p := by
  choose r hr using fun i => residue_surjective (f (MvPolynomial.X i))
  have h : (IsScalarTower.toAlgHom A R (ResidueField R)).comp (MvPolynomial.aeval r) = f := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hr i
  exact ⟨MvPolynomial.aeval r, DFunLike.congr_fun h⟩
theorem smooth_lift [Algebra.Smooth A S] (f : S →ₐ[A] ResidueField R) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := RingHom.ker_isPrime f.toRingHom
  obtain ⟨x, hx, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := RingHom.ker f.toRingHom)
  have hx : IsUnit (f x) := isUnit_iff_ne_zero.mpr hx
  let f' : Localization.Away x →ₐ[A] ResidueField R := IsLocalization.Away.liftAlgHom x hx
  obtain ⟨g, hg⟩ := mv_surjective
    (f'.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) _))
  obtain ⟨g', hg'⟩ := changeBase f' g hg
  refine ⟨g'.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg']
  simp [f']
end
variable {ι σ : Type*}
end Hensel
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
open CategoryTheory Filter Topology
universe u
namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} {f : X ⟶ Y}
theorem SmoothAt.exists_affine_pair {x : X} (h : f.SmoothAt x) :
    ∃ (R S : Type u) (_ : CommRing R) (_ : CommRing S)
      (i : Sp R ⟶ Y) (_ : IsOpenImmersion i)
      (j : Sp S ⟶ X) (_ : IsOpenImmersion j)
      (g : R →+* S),
      x ∈ Set.range j ∧ CategoryStruct.comp (Sp.map g) i = CategoryStruct.comp j f ∧ g.Smooth := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨W,hW,oW,hxW⟩ := mem_nhds_iff.mp h.eventually
  obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U ⊓ (⟨W,oW⟩ : X.Opens) from ⟨hxU,hxW⟩)
  have e := hU.SpecMap_appLE_fromSpec f hV (hVW.trans inf_le_left)
  refine ⟨Γ(Y,U), Γ(X,V), inferInstance, inferInstance, hU.fromSpec,inferInstance,
    hV.fromSpec,inferInstance,(f.appLE U V (hVW.trans inf_le_left)).hom,
    hV.range_fromSpec.ge hxV,e, (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ?_⟩
  rw [smooth_iff_forall_smoothAt]
  intro z
  refine .of_comp ?_ (etaleAt hU.fromSpec _)
  rw [e]
  exact (smoothAt hV.fromSpec z).comp (hW (hVW (hV.range_fromSpec.le ⟨z,rfl⟩)).2)
end AlgebraicGeometry.Scheme.Hom
open IsLocalRing in
theorem RingHom.Smooth.exists_lift_henselian {R S A k : Type*}
    [CommRing R] [CommRing S] [CommRing A] [HenselianLocalRing A] [Field k]
    {f : R →+* S} (h : f.Smooth)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {x : S →+* k} {y : R →+* A} (he : x.comp f = p.comp y) :
    ∃ z : S →+* A, p.comp z = x ∧ z.comp f = y := by
  let := f.toAlgebra
  let := y.toAlgebra
  have : Algebra.Smooth R S := h
  have hpres (a : A) : ResidueField.lift p (residue A a) = p a := rfl
  let e := RingEquiv.ofBijective (ResidueField.lift p)
    ⟨(ResidueField.lift p).injective, fun z => by
      obtain ⟨a,rfl⟩ := hp z; exact ⟨_,hpres a⟩⟩
  have hc (r : R) : e (algebraMap R (ResidueField A) r) = x (f r) :=
    DFunLike.congr_fun he.symm r
  obtain ⟨g,hg⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_lift (A := R)
    (.mk (e.symm.toRingHom.comp x) (fun r => e.symm_apply_eq.mpr (hc r).symm))
  exact ⟨g.toRingHom, RingHom.ext fun s =>
    (e.eq_symm_apply.mp (hg s)), g.comp_algebraMap⟩
namespace AlgebraicGeometry.Scheme.Hom
end AlgebraicGeometry.Scheme.Hom
end
end
end
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Transcendence.Analytic
class HolRing (A : Type*) [CommRing A] [Algebra ℂ A] where
  value : A →ₐ[ℂ] ℂ
  op {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) : A
  op_undefined {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : ¬AnalyticAt ℂ f (value ∘ v)) :
    op f v = 0
  value_op {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) :
    value (op f v) = f (value ∘ v)
  op_congr {ι : Type} [Fintype ι] {f g} {v : ι → A}
      (h : f =ᶠ[𝓝 (value ∘ v)] g) : op f v = op g v
  op_const {ι : Type} [Fintype ι] (c : ℂ) (v : ι → A) :
    op (fun _ => c) v = algebraMap ℂ A c
  op_coord {ι : Type} [Fintype ι] (i : ι) (v : ι → A) :
    op (fun z => z i) v = v i
  op_add {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z + g z) v = op f v + op g v
  op_mul {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z * g z) v = op f v * op g v
  op_comp {ι κ : Type} [Fintype ι] [Fintype κ]
      {f : (κ → ℂ) → ℂ} {g : (ι → ℂ) → (κ → ℂ)} {v : ι → A}
      (hf : AnalyticAt ℂ f (g (value ∘ v))) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f (g z)) v = op f (fun j => op (fun z => g z j) v)
namespace HolRing
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [HolRing A] [HolRing B] [HolRing C]
  {ι κ : Type} [Fintype ι] [Fintype κ]
@[simp] theorem zeta11simpop_const : type_of% @op_const := @op_const
@[simp] theorem zeta11simpop_coord : type_of% @op_coord := @op_coord
theorem analyticAt_coord {z : ι → ℂ} (i : ι) :
    AnalyticAt ℂ (fun v => v i) z :=
  (analyticAt_pi_iff (Fm := fun (_ : ι) => ℂ) (f := fun j (v : ι → ℂ) => v j)).mp analyticAt_id i
theorem isUnit_iff {x : A} : IsUnit x ↔ value x ≠ 0 := by
  refine ⟨fun hx => (hx.map value).ne_zero, fun h => isUnit_iff_exists_inv.mpr ?_⟩
  let v : Unit → A := fun _ => x
  refine ⟨op (fun z => (z ())⁻¹) v, ?_⟩
  have ha := analyticAt_coord (z := value ∘ v) ()
  have hb : AnalyticAt ℂ (fun z => (z ())⁻¹) (value ∘ v) := ha.inv h
  have he : (fun z => z () * (z ())⁻¹) =ᶠ[𝓝 (value ∘ v)] fun _ => (1 : ℂ) :=
    (ha.continuousAt.eventually_ne h).mono fun _ hz => mul_inv_cancel₀ hz
  simpa [op_mul ha hb] using op_congr he
theorem isLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    IsLocalRing A := by
  let := (value (A := A)).toRingHom.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [isUnit_iff, isUnit_iff]
  by_cases h : value x = 0
  · right; rw [map_sub, h, sub_zero, map_one]; exact one_ne_zero
  · exact Or.inl h
instance : IsLocalHom (value (A := A)) where
  map_nonunit _ hu := isUnit_iff.mpr hu.ne_zero
structure Hom (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [HolRing A] [HolRing B] extends A →ₐ[ℂ] B where
  value' (x : A) : value (toAlgHom x) = value x
  op' {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) :
    toAlgHom (op f v) = op f (fun i => toAlgHom (v i))
namespace Hom
theorem toAlgHom_injective : Function.Injective (toAlgHom (A := A) (B := B)) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl
instance : FunLike (Hom A B) A B where
  coe φ := φ.toAlgHom
  coe_injective := DFunLike.coe_injective.comp toAlgHom_injective
instance : AlgHomClass (Hom A B) ℂ A B where
  map_add φ := map_add φ.toAlgHom
  map_mul φ := map_mul φ.toAlgHom
  map_one φ := map_one φ.toAlgHom
  map_zero φ := map_zero φ.toAlgHom
  commutes φ := φ.toAlgHom.commutes
@[simp]
theorem coe_toAlgHom (φ : Hom A B) : (φ.toAlgHom : A → B) = φ := rfl
@[simp]
theorem value_apply (φ : Hom A B) (x : A) : value (φ x) = value x := φ.value' x
@[simp]
theorem map_op (φ : Hom A B) (f : (ι → ℂ) → ℂ) (v : ι → A) :
    φ (op f v) = op f (fun i => φ (v i)) := φ.op' f v
instance (φ : Hom A B) : IsLocalHom φ where
  map_nonunit x h := isUnit_iff.mpr (by simpa using isUnit_iff.mp h)
def id (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A A where
  toAlgHom := .id _ _
  value' _ := rfl
  op' _ _ := rfl
@[simp]
theorem id_apply (x : A) : id A x = x := rfl
def comp (φ : Hom B C) (ψ : Hom A B) : Hom A C where
  toAlgHom := φ.toAlgHom.comp ψ.toAlgHom
  value' _ := by simp
  op' _ _ := by simp
@[simp]
theorem comp_apply (φ : Hom B C) (ψ : Hom A B) (x : A) :
    φ.comp ψ x = φ (ψ x) := rfl
def ofAlgHom (φ : A →ₐ[ℂ] B) (hv : ∀ x, value (φ x) = value x)
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A),
      AnalyticAt ℂ f (value ∘ v) → φ (op f v) = op f (φ ∘ v)) : Hom A B where
  toAlgHom := φ
  value' := hv
  op' f v := by
    by_cases h : AnalyticAt ℂ f (value ∘ v)
    · exact ho f v h
    · rw [op_undefined h, map_zero, op_undefined]
      simpa only [Function.comp_def, hv] using h
end Hom
open scoped Classical in
instance : HolRing ℂ where
  value := AlgHom.id ℂ ℂ
  op f v := if AnalyticAt ℂ f v then f v else 0
  op_undefined h := if_neg h
  value_op h := if_pos h
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f v
    · rw [if_pos hf, if_pos (hf.congr h)]
      exact h.eq_of_nhds
    · rw [if_neg hf, if_neg]
      exact fun hg => hf (hg.congr h.symm)
  op_const c v := if_pos analyticAt_const
  op_coord i v := if_pos (analyticAt_coord i)
  op_add hf hg := by
    simp at hf hg
    rw [if_pos hf, if_pos hg, if_pos]
    exact hf.add hg
  op_mul hf hg := by
    simp at hf hg
    rw [if_pos hf, if_pos hg, if_pos]
    exact hf.mul hg
  op_comp := by
    intro ι κ _ _ f g v hf hg
    simp at hf hg
    have hh (j : κ) : AnalyticAt ℂ (fun z => g z j) v := (analyticAt_coord j).fun_comp hg
    simp only [if_pos (hh _)]
    rw [if_pos, if_pos hf]
    exact hf.fun_comp hg
@[simp]
theorem value_complex (z : ℂ) : value z = z := rfl
theorem op_complex {f : (ι → ℂ) → ℂ} {v : ι → ℂ} (hf : AnalyticAt ℂ f v) :
    op f v = f v :=
  value_op (v := v) hf
def residue (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A ℂ :=
  Hom.ofAlgHom value (fun _ => rfl)
    (fun _ _ hf => (value_op hf).trans (op_complex hf).symm)
@[simp]
theorem residue_apply (a : A) : residue A a = value a := rfl
end HolRing
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
section
noncomputable section
open Filter Topology
open scoped Polynomial ContDiff
namespace OAI.NumberTheory.Transcendence.Analytic.HolRing
variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {ι : Type} [Fintype ι]
theorem op_sum {J : Type*} {s : Finset J} {f : J → (ι → ℂ) → ℂ} {v : ι → A}
    (hf : ∀ j ∈ s, AnalyticAt ℂ (f j) (value ∘ v)) :
    op (fun z => ∑ j ∈ s, f j z) v = ∑ j ∈ s, op (f j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    have hs := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    simp only [Finset.sum_insert h]
    rw [op_add (hf j (Finset.mem_insert_self ..)) (Finset.analyticAt_fun_sum s hs), ih hs]
theorem op_pow {f : (ι → ℂ) → ℂ} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) (n : ℕ) :
    op (fun z => f z ^ n) v = op f v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    rw [op_mul (f := fun z => f z ^ n) (hf.pow _) hf, ih]
private theorem implicit_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E × ℂ → ℂ} {p : E} {a b : ℂ} (h : AnalyticAt ℂ f (p,a)) (hz : f (p,a) = 0)
    (hd : HasDerivAt (fun t => f (p,t)) b a) (hb : b ≠ 0) :
    ∃ g, AnalyticAt ℂ g p ∧ g p = a ∧ ∀ᶠ x in 𝓝 p, f (x,g x) = 0 := by
  have hi : (fderiv ℂ f (p,a) ∘L .inr ℂ E ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right p a)).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 b hb), rfl⟩
  have hc := h.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, (hc.contDiffAt_implicitFunction pn hi).analyticAt,
    hc.implicitFunction_apply_self pn hi, (hc.eventually_apply_implicitFunction pn hi).mono
      fun _ he => he.trans hz⟩
theorem lift_root (P : A[X]) (a : ℂ)
    (ha : (P.map value.toRingHom).eval a = 0)
    (hd : (P.map value.toRingHom).derivative.eval a ≠ 0) :
    ∃ x, P.eval x = 0 ∧ value x = a := by
  let J := Fin (P.natDegree + 1)
  let v : J → A := fun i => P.coeff i
  let p := value ∘ v
  let f : (J → ℂ) × ℂ → ℂ := fun z => ∑ i : J, z.1 i * z.2 ^ (i : ℕ)
  have hf : AnalyticAt ℂ f (p,a) :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      ((analyticAt_coord i).comp analyticAt_fst).mul (analyticAt_snd.pow _)
  have hpa (t) : f (p,t) = (P.map value.toRingHom).eval t := by
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rfl
  obtain ⟨g,hg,hga,he⟩ := implicit_root hf ((hpa a).trans ha)
    (by simp only [hpa]; exact Polynomial.hasDerivAt ..) hd
  refine ⟨op g v, ?_, (value_op hg).trans hga⟩
  rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hz := op_congr (v := v) (f := fun z => f (z,g z)) (g := fun _ => 0) he
  dsimp only [f] at hz
  rw [op_const, map_zero,
    op_sum (f := fun i z => z i * g z ^ (i : ℕ)) (fun i _ => (analyticAt_coord i).mul (hg.pow _))] at hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  rw [op_mul (g := fun z => g z ^ (i : ℕ)) (analyticAt_coord i) (hg.pow _), op_coord, op_pow hg]
theorem mem_maximalIdeal_iff [IsLocalRing A] (x : A) :
    x ∈ IsLocalRing.maximalIdeal A ↔ value x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_ne_iff]
theorem henselianLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    HenselianLocalRing A := by
  have := isLocalRing A
  constructor
  intro P _ a ha hd
  obtain ⟨x,hx,e⟩ := lift_root P (value.toRingHom a)
    (by rw [Polynomial.eval_map_apply]; exact (mem_maximalIdeal_iff _).mp ha)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact isUnit_iff.mp hd)
  exact ⟨x,hx, (mem_maximalIdeal_iff _).mpr (by rw [map_sub, sub_eq_zero]; exact e)⟩
end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Analytic.HolRing
variable {T : Type*} [TopologicalSpace T]
structure Family (A : T → Type*) [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] (x : T) where
  allowed : Subalgebra ℂ (∀ t, A t)
  cont (u) (h : u ∈ allowed) : ContinuousAt (fun t => value (u t)) x
  op_mem {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → ∀ t, A t)
      (h : ∀ i, u i ∈ allowed)
      (hf : AnalyticAt ℂ f (fun i => value (u i x))) :
    (fun t => op f (fun i => u i t)) ∈ allowed
namespace Family
variable {A : T → Type*} [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] {x : T} (F : Family A x)
def nullIdeal : Ideal F.allowed where
  carrier := {u | ∀ᶠ t in 𝓝 x, u.1 t = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro u v hu hv
    exact (Eventually.and hu hv).mono fun _ h => add_eq_zero_iff_eq_neg.mpr
      (by rw [h.1, h.2, neg_zero])
  smul_mem' c u hu := Eventually.mono hu fun _ h => mul_eq_zero_of_right _ h
def Stalk := F.allowed ⧸ F.nullIdeal
instance : CommRing F.Stalk := inferInstanceAs (CommRing (_ ⧸ F.nullIdeal))
instance : Algebra ℂ F.Stalk := inferInstanceAs (Algebra ℂ (_ ⧸ F.nullIdeal))
def germ : F.allowed →ₐ[ℂ] F.Stalk := Ideal.Quotient.mkₐ _ _
theorem germ_surjective : Function.Surjective F.germ :=
  Ideal.Quotient.mkₐ_surjective _ _
def repr (a : F.Stalk) : F.allowed := (F.germ_surjective a).choose
@[simp]
theorem germ_repr (a : F.Stalk) : F.germ (F.repr a) = a :=
  (F.germ_surjective a).choose_spec
theorem germ_eq_iff {u v : F.allowed} :
    F.germ u = F.germ v ↔ ∀ᶠ t in 𝓝 x, u.1 t = v.1 t := by
  refine Ideal.Quotient.eq.trans ?_
  change (∀ᶠ t in 𝓝 x, u.1 t - v.1 t = 0) ↔ _
  simp only [sub_eq_zero]
def lift {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0) :
    F.Stalk →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ φ h
@[simp]
theorem lift_germ {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B) (h) (u : F.allowed) : F.lift φ h (F.germ u) = φ u :=
  rfl
def atCenter : F.Stalk →ₐ[ℂ] A x :=
  F.lift ((Pi.evalAlgHom _ _ x).comp F.allowed.val) (fun _ h => h.self_of_nhds)
@[simp]
theorem atCenter_germ (u : F.allowed) : F.atCenter (F.germ u) = u.1 x := rfl
def res : F.Stalk →ₐ[ℂ] ℂ := value.comp F.atCenter
@[simp]
theorem res_germ (u : F.allowed) : F.res (F.germ u) = value (u.1 x) := rfl
section Represents
def valAt (t : T) (a : F.Stalk) : A t := (F.repr a).1 t
theorem ext_eventually {a b : F.Stalk} (h : ∀ᶠ t in 𝓝 x, F.valAt t a = F.valAt t b) :
    a = b := by simpa using F.germ_eq_iff.mpr h
theorem valAt_germ (u : F.allowed) : ∀ᶠ t in 𝓝 x, F.valAt t (F.germ u) = u.1 t :=
  F.germ_eq_iff.mp (F.germ_repr _)
theorem valAt_center (a : F.Stalk) : F.valAt x a = F.atCenter a :=
  congrArg F.atCenter (F.germ_repr a)
theorem value_valAt_center (a : F.Stalk) : value (F.valAt x a) = F.res a :=
  congrArg value (F.valAt_center a)
theorem valAt_add (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a + b) = F.valAt t a + F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a + F.repr b)).mp (by simp)
theorem valAt_mul (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a * b) = F.valAt t a * F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a * F.repr b)).mp (by simp)
theorem valAt_algebraMap (c : ℂ) :
    ∀ᶠ t in 𝓝 x, F.valAt t (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  (F.germ_eq_iff (v := algebraMap ℂ _ c)).mp (by simp)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
omit [Fintype ι] in
theorem tendsto_value_valAt (v : ι → F.Stalk) :
    Tendsto (fun t => value ∘ (F.valAt t ∘ v)) (𝓝 x) (𝓝 (F.res ∘ v)) := by
  rw [tendsto_pi_nhds]
  intro i
  dsimp only [Function.comp_apply]
  rw [← F.value_valAt_center]
  exact F.cont _ (F.repr (v i)).2
theorem eventually_analyticAt {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, AnalyticAt ℂ f (value ∘ (F.valAt t ∘ v)) :=
  (F.tendsto_value_valAt v).eventually hf.eventually_analyticAt
open scoped Classical in
def germOp (f : (ι → ℂ) → ℂ) (v : ι → F.Stalk) : F.Stalk :=
  if hf : AnalyticAt ℂ f (F.res ∘ v) then
    F.germ ⟨(fun t => op f (F.valAt t ∘ v)), F.op_mem f
      (fun i t => F.valAt t (v i)) (fun i => (F.repr (v i)).2)
      (by simp only [value_valAt_center]; exact hf)⟩
  else 0
theorem valAt_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (F.germOp f v) = op f (F.valAt t ∘ v) := by
  rw [germOp, dif_pos hf]
  exact F.valAt_germ _
theorem res_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    F.res (F.germOp f v) = f (F.res ∘ v) := by
  rw [← F.value_valAt_center, (F.valAt_germOp hf).self_of_nhds,
    value_op (F.eventually_analyticAt hf).self_of_nhds]
  exact congrArg f (funext fun i => F.value_valAt_center (v i))
end Represents
instance : HolRing F.Stalk where
  value := F.res
  op := F.germOp
  op_undefined h := dif_neg h
  value_op := F.res_germOp
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f (F.res ∘ v)
    · apply F.ext_eventually
      filter_upwards [F.valAt_germOp hf, F.valAt_germOp (hf.congr h),
        (F.tendsto_value_valAt v).eventually (eventually_eventually_nhds.mpr h)] with _ e e' H
      rw [e, e']
      exact op_congr H
    · have hg : ¬AnalyticAt ℂ g (F.res ∘ v) := fun hg => hf (hg.congr h.symm)
      simp only [germOp, dif_neg hf, dif_neg hg]
  op_const c v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_algebraMap c,
      F.valAt_germOp (f := fun _ => c) (v := v) analyticAt_const] with _ h e
    rw [e, h, op_const]
  op_coord i v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_germOp (v := v) (analyticAt_coord i)] with _ e
    rw [e, op_coord]; rfl
  op_add := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z + g z) (F.res ∘ v) := hf.add hg
    filter_upwards [F.valAt_germOp ha, F.valAt_add (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_add f' g']
  op_mul := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z * g z) (F.res ∘ v) := hf.mul hg
    filter_upwards [F.valAt_germOp ha, F.valAt_mul (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_mul f' g']
  op_comp := by
    intro ι κ _ _ f g v hf hg
    apply F.ext_eventually
    let b : κ → F.Stalk := fun j => F.germOp (fun z => g z j) v
    change ∀ᶠ t in 𝓝 x, _ = F.valAt t (F.germOp f b)
    have hj (j : κ) : AnalyticAt ℂ (fun z => g z j) (F.res ∘ v) :=
      (analyticAt_coord j).fun_comp hg
    have hb : AnalyticAt ℂ f (F.res ∘ b) := by
      rw [show F.res ∘ b = g (F.res ∘ v) from funext fun j => F.res_germOp (hj j)]
      exact hf
    filter_upwards [F.valAt_germOp (hf.fun_comp hg), F.valAt_germOp hb,
      eventually_all.mpr (fun j => F.valAt_germOp (hj j)),
      (F.tendsto_value_valAt v).eventually hg.eventually_analyticAt,
      (hg.continuousAt.tendsto.comp (F.tendsto_value_valAt v)).eventually
        hf.eventually_analyticAt] with t e e' h hg' hf'
    rw [e, e', show F.valAt t ∘ b =
      (fun j => op (fun z => g z j) (F.valAt t ∘ v)) from funext h]
    exact op_comp hf' hg'
@[simp]
theorem value_germ (u : F.allowed) : value (F.germ u) = value (u.1 x) := rfl
variable {ι : Type} [Fintype ι]
theorem valAt_op {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (value ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (op f v) = op f (F.valAt t ∘ v) :=
  F.valAt_germOp hf
theorem op_germ (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
    (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))) :
    op f (fun i => F.germ (u i)) =
      F.germ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ := by
  let b : F.allowed := ⟨_, F.op_mem f _ (fun i => (u i).2) hf⟩
  change _ = F.germ b
  apply F.ext_eventually
  filter_upwards [F.valAt_op (v := fun i => F.germ (u i)) hf, F.valAt_germ b,
    eventually_all.mpr (fun i => F.valAt_germ (u i))] with _ e e' h
  rw [e, e']
  exact congrArg (op f) (funext h)
def liftHom {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0)
    (hv : ∀ u, value (φ u) = value (u.1 x))
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
      (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))),
      φ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ = op f (φ ∘ u)) : Hom F.Stalk B :=
  .ofAlgHom (F.lift φ h)
    (by intro a; obtain ⟨u, rfl⟩ := F.germ_surjective a; exact hv u)
    (by
      intro _ _ f v hf
      let u := F.repr ∘ v
      have he : (fun i => F.germ (u i)) = v := funext fun _ => F.germ_repr _
      rw [← he] at hf ⊢
      rw [F.op_germ f u hf]
      exact ho f u hf)
@[simp]
theorem liftHom_germ {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B) (h hv ho) (u : F.allowed) :
    F.liftHom φ h hv ho (F.germ u) = φ u := rfl
end Family
end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end
end
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Analytic
open HolRing
variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
def holFamily (x : X) : HolRing.Family (fun _ => ℂ) x where
  allowed :=
    { carrier := {f | (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x}
      mul_mem' := fun h g => RegAt.mul h g
      add_mem' := fun h g => RegAt.add h g
      algebraMap_mem' := fun _ => regAt_const }
  cont _ h := RegAt.continuousAt h
  op_mem f u h hf := by
    have hu : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun y i => u i y) x := regAt_pi.mpr h
    change AnalyticAt ℂ f (fun i => u i x) at hf
    apply ((holAt_of_analyticAt hf).comp hu).congr
    filter_upwards [hu.continuousAt.tendsto.eventually hf.eventually_analyticAt] with _ hy
    exact (op_complex hy).symm
def HolOs (x : X) := (holFamily x).Stalk
variable {x : X}
instance : CommRing (HolOs x) := inferInstanceAs (CommRing (holFamily x).Stalk)
instance : Algebra ℂ (HolOs x) := inferInstanceAs (Algebra ℂ (holFamily x).Stalk)
instance : HolRing (HolOs x) := inferInstanceAs (HolRing (holFamily x).Stalk)
instance : IsLocalRing (HolOs x) := HolRing.isLocalRing _
open scoped Classical in
def holGerm (x : X) (f : X → ℂ) : HolOs x :=
  if h : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x then (holFamily x).germ ⟨f, h⟩ else 0
variable {f g : X → ℂ}
theorem holGerm_of_holAt (h : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x) :
    holGerm x f = (holFamily x).germ ⟨f, h⟩ := dif_pos h
def HolOs.rep (a : HolOs x) : X → ℂ := ((holFamily x).repr a).1
theorem HolOs.holAt_rep (a : HolOs x) : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) a.rep x := ((holFamily x).repr a).2
@[simp]
theorem HolOs.holGerm_rep (a : HolOs x) : holGerm x a.rep = a := by
  rw [holGerm_of_holAt a.holAt_rep]
  exact (holFamily x).germ_repr a
theorem holGerm_eq_iff (hf : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x) (hg : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g x) :
    holGerm x f = holGerm x g ↔ f =ᶠ[𝓝 x] g := by
  rw [holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact (holFamily x).germ_eq_iff
theorem holGerm_congr (h : f =ᶠ[𝓝 x] g) : holGerm x f = holGerm x g := by
  by_cases hf : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x
  · exact (holGerm_eq_iff hf (hf.congr h)).mpr h
  · have hg : ¬ (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g x := fun hg => hf (hg.congr h.symm)
    simp [holGerm, hf, hg]
theorem HolOs.ext_rep {a b : HolOs x} (h : a.rep =ᶠ[𝓝 x] b.rep) : a = b := by
  simpa using holGerm_congr h
theorem value_holGerm (hf : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x) : value (holGerm x f) = f x := by
  rw [holGerm_of_holAt hf]
  rfl
@[simp]
theorem HolOs.rep_self (a : HolOs x) : a.rep x = value a := by
  simpa using (value_holGerm a.holAt_rep).symm
@[simp]
theorem holGerm_const (c : ℂ) : holGerm x (fun _ => c) = algebraMap ℂ _ c := by
  rw [holGerm_of_holAt regAt_const]
  exact (holFamily x).germ.commutes c
theorem holGerm_add (hf : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x) (hg : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g x) :
    holGerm x (fun y => f y + g y) = holGerm x f + holGerm x g := by
  have h : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun y => f y + g y) x := hf.add hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_add (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
theorem holGerm_mul (hf : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) f x) (hg : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g x) :
    holGerm x (fun y => f y * g y) = holGerm x f * holGerm x g := by
  have h : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun y => f y * g y) x := hf.mul hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_mul (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩
variable {ι : Type} [Fintype ι]
namespace HolOs
def preAux {s : X → Y} (hs : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) s x) :
    (holFamily (s x)).allowed →ₐ[ℂ] (holFamily x).allowed where
  toFun g := ⟨g.1 ∘ s, (show (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g.1 (s x) from g.2).comp hs⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
def pull (s : X → Y) (hs : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) s x) : Hom (HolOs (s x)) (HolOs x) :=
  (holFamily _).liftHom ((holFamily x).germ.comp (preAux hs))
    (fun _ hu => Eq.trans
      (((holFamily x).germ_eq_iff (v := 0)).mpr (hs.continuousAt.tendsto.eventually hu))
      (map_zero (holFamily x).germ))
    (fun _ => rfl)
    (fun p u hp => ((holFamily x).op_germ p (preAux hs ∘ u) hp).symm)
theorem pull_holGerm (s : X → Y) (hs : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) s x)
    {p : Y → ℂ} (hp : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) p (s x)) :
    pull s hs (holGerm (s x) p) = holGerm x (p ∘ s) := by
  rw [holGerm_of_holAt hp, holGerm_of_holAt (hp.comp hs)]
  rfl
theorem rep_pull (s : X → Y) (hs : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) s x) (a : HolOs (s x)) :
    (pull s hs a).rep =ᶠ[𝓝 x] a.rep ∘ s := by
  apply (holGerm_eq_iff (holAt_rep _) (a.holAt_rep.comp hs)).mp
  rw [← pull_holGerm s hs a.holAt_rep, holGerm_rep, holGerm_rep]
@[simp]
theorem pull_id (a : HolOs x) : pull id regAt_id a = a :=
  ext_rep (rep_pull id regAt_id a)
theorem pull_comp (s : X → Y) (hs : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) s x)
    (t : Y → Z) (ht : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) t (s x)) (a : HolOs (t (s x))) :
    pull (fun x => t (s x)) (ht.comp hs) a = pull s hs (pull t ht a) := by
  rw [← holGerm_rep a, pull_holGerm (fun x => t (s x)) _ a.holAt_rep,
    pull_holGerm _ _ a.holAt_rep,
    pull_holGerm _ _ (a.holAt_rep.comp ht)]
  rfl
end HolOs
namespace HolOs
variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {c : ι → ℂ}
def coord (c : ι → ℂ) (i : ι) : HolOs c :=
  holGerm c (fun z => z i)
omit [Fintype ι] in
@[simp]
theorem value_coord (i : ι) : value (coord c i) = c i :=
  value_holGerm (regAt_apply _)
variable (v : ι → A) (h : value ∘ v = c)
def evalAux : (holFamily c).allowed →ₐ[ℂ] A := by
  have hf (a : (holFamily c).allowed) : AnalyticAt ℂ a.1 (value ∘ v) := by
    rw [h]
    exact holAt_iff.mp a.2
  exact
    { toFun := fun a => op a.1 v
      map_one' := (op_const 1 v).trans (map_one _)
      map_zero' := (op_const 0 v).trans (map_zero _)
      map_mul' := fun a b => op_mul (hf a) (hf b)
      map_add' := fun a b => op_add (hf a) (hf b)
      commutes' := fun _ => op_const _ _ }
def eval : Hom (HolOs c) A :=
  (holFamily c).liftHom (evalAux v h)
    (by
      intro a e
      change op a.1 v = 0
      refine (op_congr (g := fun _ => 0) (by rw [h]; exact e)).trans ?_
      rw [op_const, map_zero])
    (by
      intro a
      change value (op a.1 v) = a.1 c
      rw [value_op, h]
      rw [h]
      exact holAt_iff.mp a.2)
    (by
      intro κ _ f u hf
      let g : (ι → ℂ) → κ → ℂ := fun t i => (u i).1 t
      have hg : AnalyticAt ℂ g (value ∘ v) := by
        rw [h]
        exact AnalyticAt.pi fun i => holAt_iff.mp (u i).2
      have hf' : AnalyticAt ℂ f (g (value ∘ v)) := by rw [h]; exact hf
      refine Eq.trans (op_congr ?_) (op_comp hf' hg)
      filter_upwards [hg.continuousAt.tendsto.eventually hf'.eventually_analyticAt] with _ ht
      exact op_complex ht)
theorem eval_holGerm {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f c) :
    eval v h (holGerm c f) = op f v := by
  rw [holGerm_of_holAt (holAt_iff.mpr hf)]
  rfl
@[simp]
theorem eval_coord (i : ι) :
    eval v h (coord c i) = v i :=
  (eval_holGerm v h (analyticAt_coord i)).trans (HolRing.op_coord _ _)
end HolOs
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
section
section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Transcendence.Analytic
variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]
namespace RegAt
theorem mvEval₂Hom (P : MvPolynomial σ R)
    {f : T → R →+* ℂ} (hf : ∀ r, RegAt k (fun x => f x r) t)
    {v : T → σ → ℂ} (hv : ∀ i, RegAt k (fun x => v x i) t) :
    RegAt k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval₂Hom_C]; exact hf _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hP.mul (hv i)
end RegAt
open AlgebraicGeometry
theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : RegAt k (fun x => (f x : R → ℂ)) t) (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)
end OAI.NumberTheory.Transcendence.Analytic
end
end
end
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory
namespace AlgebraicGeometry
namespace Sp
variable {R S : Type} [CommRing R] [CommRing S]
  {T : Type} [TopologicalSpace T] [Plots T] {t : T}
private def holGermHom {u : T → R →+* ℂ} (hu : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => (u z : R → ℂ)) t) :
    R →+* HolOs t where
  toFun a := holGerm t fun z => u z a
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; exact holGerm_add (hu.apply a) (hu.apply b)
  map_mul' a b := by simp only [map_mul]; exact holGerm_mul (hu.apply a) (hu.apply b)
private theorem factor {u : T → R →+* ℂ} (hu : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => (u z : R → ℂ)) t)
    (f : R →+* S) (hf : Function.Surjective f) (hfg : (RingHom.ker f).FG)
    (v : S →+* HolOs t) (he : holGermHom hu = v.comp f) :
    ∃ w : T → S →+* ℂ, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => (w z : S → ℂ)) t ∧
      w t = HolRing.value.toRingHom.comp v ∧
      ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  obtain ⟨s,hs⟩ := hfg
  have hz : ∀ᶠ z in 𝓝 t, ∀ r ∈ s, u z r = 0 := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    have hr0 : f r = 0 := RingHom.mem_ker.mp (hs.le <| Submodule.subset_span hr)
    apply (holGerm_eq_iff (hu.apply r) regAt_const).mp
    change holGermHom hu r = _
    rw [he, RingHom.comp_apply, hr0, holGerm_const, map_zero, map_zero]
  classical
  let w := fun z => if h : RingHom.ker f ≤ RingHom.ker (u z) then
      f.liftOfSurjective hf ⟨u z,h⟩ else HolRing.value.toRingHom.comp v
  have hw : ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
    filter_upwards [hz] with z hz'
    have h : RingHom.ker f ≤ RingHom.ker (u z) := by rw [← hs]; exact Ideal.span_le.mpr hz'
    simp only [w, dif_pos h, RingHom.liftOfSurjective_comp]
  refine ⟨w, ?_, ?_, hw⟩
  · rw [regAt_pi']
    filter_upwards [eventually_eventually_nhds.mpr hw, hu.eventually] with z h hz b
    obtain ⟨r,rfl⟩ := hf b
    exact (hz.apply r).congr (h.mono fun _ e => DFunLike.congr_fun e.symm r)
  · apply (RingHom.cancel_right hf).mp
    rw [hw.self_of_nhds, RingHom.comp_assoc, ← he]
    exact RingHom.ext fun r => (value_holGerm (hu.apply r)).symm
open MvPolynomial in
private theorem exists_lift {u : T → R →+* ℂ} (hu : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => (u z : R → ℂ)) t)
    {f : R →+* S} (hf : f.Smooth) {x : S →+* ℂ} (hx : x.comp f = u t) :
    ∃ w : T → S →+* ℂ, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => (w z : S → ℂ)) t ∧
      w t = x ∧ ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  have := HolRing.henselianLocalRing (HolOs t)
  have surj : Function.Surjective (HolRing.value (A := HolOs t)).toRingHom :=
    fun c => ⟨algebraMap ℂ _ c, HolRing.value.commutes c⟩
  have : IsLocalHom (HolRing.value (A := HolOs t)).toRingHom :=
    ⟨fun _ hx => HolRing.isUnit_iff.mpr hx.ne_zero⟩
  obtain ⟨v,rfl,hv⟩ := hf.exists_lift_henselian surj (y := holGermHom hu)
    (hx.trans (RingHom.ext fun r => (value_holGerm (hu.apply r)).symm))
  let := f.toAlgebra
  have : Algebra.Smooth R S := hf
  obtain ⟨n,P,hP,hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let y := fun z => eval₂Hom (u z) (fun i => (v (P (X i))).rep z)
  have hy : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) (fun z => (y z : _ → ℂ)) t := Sp.regAt_pt_iff.mp
    (regAt_pt_mvEval₂Hom hu (RegAt.pi fun _ => HolOs.holAt_rep _))
  have yc (z) : (y z).comp C = u z := eval₂Hom_comp_C ..
  have Pc : P.toRingHom.comp C = f := P.comp_algebraMap
  have he : holGermHom hy = v.comp P.toRingHom := by
    refine ringHom_ext' ?_ fun i => ?_
    · rw [RingHom.comp_assoc, Pc, hv]
      exact RingHom.ext fun r => holGerm_congr (.of_forall fun z => DFunLike.congr_fun (yc z) r)
    · change holGerm t (fun z => y z (X i)) = v (P (X i))
      simp [y]
  obtain ⟨w,hw,hw0,e⟩ := factor hy P.toRingHom hP hfg v he
  exact ⟨w,hw,hw0, e.mono fun z h => by rw [← Pc, ← RingHom.comp_assoc, h, yc]⟩
private theorem lift_pt {f : R →+* S} (hf : f.Smooth)
    {u : T → (Sp R).pt ℂ} (hu : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) u t)
    {x : (Sp S).pt ℂ} (hx : (Sp.map f).pt x = u t) :
    ∃ w, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) w t ∧ w t = x ∧ (Sp.map f).pt ∘ w =ᶠ[𝓝 t] u := by
  have h : x.toRingHom.comp f = (u t).toRingHom := by rw [← hx, Sp.map_pt, Sp.toRingHom_pt]
  obtain ⟨w,hw,hw0,e⟩ := exists_lift (Sp.regAt_point_iff.mp hu) hf h
  refine ⟨fun z => Sp.pt (w z), Sp.regAt_pt_iff.mpr hw,
    by simp only [hw0,Sp.pt_toRingHom], e.mono fun z he => ?_⟩
  rw [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, he, Sp.pt_toRingHom]
end Sp
namespace Scheme.Hom
variable {X Y : Scheme.{0}} {f : X ⟶ Y}
section
variable {x : X.pt ℂ}
theorem holIsoAt_pt_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (x : X.pt ℂ) :
    HolIsoAt f.pt x :=
  letI := Nonempty.intro x
  f.ptOpenChart.holIsoAt (by simp)
theorem SmoothAt.exists_ptSection (h : f.SmoothAt x.support) :
    ∃ g : Y.pt ℂ → X.pt ℂ, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g (f.pt x) ∧ g (f.pt x) = x ∧
      f.pt ∘ g =ᶠ[𝓝 (f.pt x)] id := by
  obtain ⟨R,S,_,_,i,_,j,_,p,hx,e,hp⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp]
  obtain ⟨u,hu,l,r⟩ := (i.holIsoAt_pt_of_isOpenImmersion ((Sp.map p).pt x)).exists_inverse
  obtain ⟨w,hw,hw0,hew⟩ := Sp.lift_pt hp hu l.self_of_nhds.symm
  refine ⟨j.pt ∘ w, (j.regAt_pt _).comp hw, congrArg j.pt hw0, ?_⟩
  refine EventuallyEq.trans ?_ r
  filter_upwards [hew] with z he
  rw [Function.comp_apply, Function.comp_apply, ← pt.pt_comp, ← e, pt.pt_comp,
    Function.comp_apply, ← he]
  rfl
theorem holIsoAt_pt (f : X ⟶ Y) [Etale f] (x : X.pt ℂ) :
    HolIsoAt f.pt x := by
  obtain ⟨g,hg,l,r⟩ := (f.smoothAt x.support).exists_ptSection
  refine ⟨f.regAt_pt _,g,hg,?_,r⟩
  obtain ⟨U,hU,hx,hi⟩ := f.isLocallyInjective_pt x
  have hc := f.continuous_pt.continuousAt (x := x)
  have ht : Tendsto (g ∘ f.pt) (𝓝 x) (𝓝 x) :=
    (hg.continuousAt.comp hc).tendsto.trans_eq (congrArg nhds l)
  filter_upwards [hc.tendsto.eventually r, hU.eventually_mem hx,
    ht.eventually (hU.eventually_mem hx)] with z e hz hz'
  exact hi hz' hz e
theorem EtaleAt.holIsoAt_pt (h : f.EtaleAt x.support) : HolIsoAt f.pt x := by
  obtain ⟨U,hx,he⟩ := h.nhds
  obtain ⟨x,rfl⟩ : ∃ z, U.ι.pt z = x :=
    ⟨_, x.pt_lift U.ι (by rwa [U.range_ι])⟩
  exact (U.ι.holIsoAt_pt_of_isOpenImmersion x).comp_iff.mp
    (((U.ι ≫ f).holIsoAt_pt x).congr (.of_forall fun _ => pt.pt_comp ..))
end
variable {S : Scheme.{0}} {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
  {x : π.An s}
private theorem anSectionAux {g : Y.pt ℂ → X.pt ℂ}
    (w : CategoryStruct.comp f π' = π)
    (hg : (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) g (f.pt x.1)) (l : g (f.pt x.1) = x.1)
    (r : f.pt ∘ g =ᶠ[𝓝 (f.pt x.1)] id) :
    ∃ h, (OAI.NumberTheory.Transcendence.Analytic.RegAt .hol) h (f.an w x) ∧ h (f.an w x) = x ∧
      f.an w ∘ h =ᶠ[𝓝 (f.an w x)] id ∧
      ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
  classical
  let h := fun y : π'.An s => if hy : π.pt (g y.1) = s then (⟨_,hy⟩ : π.An s) else x
  have er : ∀ᶠ y in 𝓝 (f.an w x), f.pt (g y.1) = y.1 :=
    (continuous_subtype_val.continuousAt (x := f.an w x)).tendsto.eventually r
  have eh : ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
    filter_upwards [er] with y he
    have hy : π.pt (g y.1) = s := by rw [← w, pt.pt_comp, he]; exact y.2
    simp [h,hy]
  refine ⟨h,regAt_subtype.mpr ((hg.comp (f := Subtype.val) (x := f.an w x) regAt_subtype_val).congr
      (eh.mono fun _ e => e.symm)),
    Subtype.ext (eh.self_of_nhds.trans l), ?_,eh⟩
  filter_upwards [er,eh] with y er e
  exact Subtype.ext ((congrArg f.pt e).trans er)
theorem EtaleAt.holIsoAt_an (h : f.EtaleAt x.1.support)
    (w : CategoryStruct.comp f π' = π) : HolIsoAt (f.an w) x := by
  obtain ⟨g,hg,l,r⟩ := h.holIsoAt_pt.exists_inverse
  obtain ⟨a,ha,_,r',e⟩ := anSectionAux (x := x) w hg l.self_of_nhds r
  refine ⟨f.regAt_an w _,a,ha,?_,r'⟩
  filter_upwards [(f.continuous_an w).continuousAt.tendsto.eventually e,
    continuous_subtype_val.continuousAt.tendsto.eventually l] with _ he hl
  exact Subtype.ext (he.trans hl)
variable (f)
theorem holIsoAt_an [Etale f] (w : CategoryStruct.comp f π' = π) (x : π.An s) :
    HolIsoAt (f.an w) x :=
  (f.etaleAt _).holIsoAt_an w
end Scheme.Hom
end AlgebraicGeometry
end
end
section
section
noncomputable section
open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
universe u
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] {ι : R →+* C}
def pt (x : Sol ι A) : (Sp A).pt C := Sp.pt x.toRingHom
@[simp]
theorem toRingHom_pt (x : Sol ι A) : x.pt.toRingHom = x.toRingHom :=
  Sp.toRingHom_pt _
theorem pt_over (x : Sol ι A) : (Sp.map (algebraMap R A)).pt x.pt = Sp.pt ι := by
  have h : x.toRingHom.comp (algebraMap R A) = ι := RingHom.ext x.commutes
  rw [Sp.map_pt, toRingHom_pt, h]
@[simp]
theorem pt_map (x : Sol ι A) (σ : C →+* D) :
    (x.map σ).pt = x.pt.map σ :=
  (Sp.pt_map x.toRingHom σ).symm
theorem pt_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).pt = (Sp.map f.toRingHom).pt x.pt := by
  rw [Sp.map_pt, toRingHom_pt]
  rfl
theorem pt_injective : Function.Injective (pt : Sol ι A → _) := by
  intro x y h
  have he : x.toRingHom = y.toRingHom := by rw [← toRingHom_pt, h, toRingHom_pt]
  exact Sol.ext fun a => DFunLike.congr_fun he a
def ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    Sol ι A where
  toRingHom := x.toRingHom
  commutes' := by
    have he := congrArg Scheme.pt.toRingHom h
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at he
    exact fun r => DFunLike.congr_fun he r
@[simp]
theorem ofPt_apply (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) (a : A) :
    ofPt x h a = x.toRingHom a := rfl
@[simp]
theorem pt_ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    (ofPt x h).pt = x := Sp.pt_toRingHom x
@[simp]
theorem ofPt_pt (x : Sol ι A) : ofPt x.pt x.pt_over = x :=
  pt_injective (pt_ofPt _ _)
def ptEquiv (ι : R →+* C) (A : Type u) [CommRing A] [Algebra R A] :
    Sol ι A ≃ {x : (Sp A).pt C // (Sp.map (algebraMap R A)).pt x = Sp.pt ι} where
  toFun x := ⟨x.pt, x.pt_over⟩
  invFun x := ofPt x.1 x.2
  left_inv := ofPt_pt
  right_inv _ := Subtype.ext (pt_ofPt _ _)
end OAI.NumberTheory.Transcendence.Sol
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : R →+* ℂ} {k : Reg}
theorem regAt_pt (x : Sol ι A) : RegAt k pt x :=
  Sp.regAt_pt_iff.mpr (regAt_coe_iff.mpr regAt_id)
theorem regAt_ptEquiv (x : Sol ι A) : RegAt k (ptEquiv ι A) x :=
  regAt_subtype.mpr (regAt_pt _)
theorem regAt_ptEquiv_symm
    (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    RegAt k (ptEquiv ι A).symm x :=
  regAt_coe_iff.mp ((Sp.regAt_toRingHom _).comp regAt_subtype_val)
def ptHomeo (ι : R →+* ℂ) (A : Type) [CommRing A] [Algebra R A] :
    Sol ι A ≃ₜ (Sp.map (algebraMap R A)).An (Sp.pt ι) where
  toEquiv := ptEquiv ι A
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv (k := .hol) _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv_symm (k := .hol) _).continuousAt
theorem regAt_ptHomeo (x : Sol ι A) : RegAt k (ptHomeo ι A) x := regAt_ptEquiv _
theorem regAt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    RegAt k (ptHomeo ι A).symm x := regAt_ptEquiv_symm _
@[simp]
theorem ptHomeo_apply_val (x : Sol ι A) :
    (ptHomeo ι A x).val = x.pt := rfl
@[simp]
theorem pt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    ((ptHomeo ι A).symm x).pt = x.val :=
  pt_ofPt x.val x.property
@[simp]
theorem ptHomeo_symm_apply_apply (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) (a : A) :
    (ptHomeo ι A).symm x a = x.val.toRingHom a := rfl
end OAI.NumberTheory.Transcendence.Sol
end
end
end
section
section
noncomputable section
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
namespace OAI.NumberTheory.Transcendence.Sol
open AlgebraicGeometry
theorem holIsoAt_restrict {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] {ι : R →+* ℂ} (p : Sol ι B) :
    HolIsoAt (restrict A) p := by
  have : Etale (Sp.map (algebraMap A B)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have w : CategoryTheory.CategoryStruct.comp (Sp.map (algebraMap A B))
      (Sp.map (algebraMap R A)) = Sp.map (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R A B, Sp.map_comp]
  have hb : HolIsoAt (ptHomeo ι B) p :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  have ha : HolIsoAt (ptHomeo ι A) (restrict A p) :=
    .ofHomeomorph _ (regAt_ptHomeo _) (regAt_ptHomeo_symm _)
  rw [← ha.postcomp_iff (continuous_restrict A).continuousAt]
  refine (((Sp.map _).holIsoAt_an w _).comp hb).congr (.of_forall fun q => ?_)
  apply Subtype.ext
  exact (pt_comp q (IsScalarTower.toAlgHom R A B)).symm
theorem isCoveringMap_restrict {R : Type} [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] [Module.Finite A B] {ι : R →+* ℂ} :
    IsCoveringMap (restrict A (ι := ι) (B := B)) :=
  fun x => (isProperMap_restrict A).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_restrictFiber B y)
    (HolIsoAt.isLocalHomeomorph (holIsoAt_restrict A)).isLocalHomeomorphOn x (Set.mem_univ x)
end OAI.NumberTheory.Transcendence.Sol
namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]
namespace Line
variable (L : Line k) (ι : k →+* ℂ)
lemma eval_isUnit_coe (z : U (L.poles ι)) : IsUnit (L.d.eval₂ ι z.val) :=
  isUnit_iff_ne_zero.mpr (mt (L.mem_poles ..).mpr z.property)
lemma regAt_eval_coe {r : Reg} (z : U (L.poles ι)) :
    RegAt r (fun w => L.eval ι w.val (L.eval_isUnit_coe ι w)) z := by
  rw [← Sol.regAt_restrict_iff (Submonoid.powers L.d)]
  refine ((Sol.regAt_polynomialEquiv_symm ι _).comp regAt_subtype_val).congr ?_
  exact .of_forall fun w => Sol.ext fun f => by
    rw [Function.comp_apply, Sol.polynomialEquiv_symm_apply, Function.comp_apply,
      Sol.restrict_apply, L.sol_poly, L.eval_t]
def solEquiv : Sol ι L.R ≃ₜ U (L.poles ι) where
  toFun p := ⟨p L.t, mt (L.mem_poles ..).mp (L.eval_isUnit p).ne_zero⟩
  invFun w := L.eval ι w.val (L.eval_isUnit_coe ι w)
  left_inv _ := L.sol_ext (L.eval_t ..)
  right_inv _ := Subtype.ext (L.eval_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (L.regAt_eval_coe (r := .hol) ι z).continuousAt
@[simp] lemma coe_solEquiv (p : Sol ι L.R) : (L.solEquiv ι p : ℂ) = p L.t := rfl
lemma regAt_solEquiv {r : Reg} (p : Sol ι L.R) : RegAt r (L.solEquiv ι) p :=
  regAt_subtype.mpr (Sol.regAt_apply _ _)
lemma regAt_solEquiv_symm {r : Reg} (z : U (L.poles ι)) :
    RegAt r (L.solEquiv ι).symm z :=
  L.regAt_eval_coe _ _
lemma holIsoAt_solEquiv (p : Sol ι L.R) : HolIsoAt (L.solEquiv ι) p :=
  .ofHomeomorph _ (L.regAt_solEquiv ..) (L.regAt_solEquiv_symm ..)
end Line
namespace Cover
variable {L : Line k} (A : Cover L) (ι : k →+* ℂ)
lemma holIsoAt_proj (p : A.Pt ι) : HolIsoAt (A.proj ι) p :=
  (L.holIsoAt_solEquiv ι _).comp (Sol.holIsoAt_restrict L.R p)
lemma holIsoAt_z (p : A.Pt ι) : HolIsoAt A.z p :=
  (HolIsoAt.subtype_val ((isOpen_U _).mem_nhds (A.proj ι p).property)).comp (A.holIsoAt_proj ι p)
theorem isCoveringMap : IsCoveringMap (A.proj ι) :=
  (Sol.isCoveringMap_restrict L.R).homeomorph_comp (L.solEquiv ι)
def chart (x : A.Pt ι) : Chart (A.Pt ι) ℂ :=
  (A.holIsoAt_z ι x).exists_chart.choose
lemma coe_chart (x : A.Pt ι) : ⇑(A.chart ι x) = A.z :=
  (A.holIsoAt_z ι x).exists_chart.choose_spec.2
lemma chart_apply (x y : A.Pt ι) : A.chart ι x y = A.z y :=
  congrFun (A.coe_chart ι x) y
variable {ι}
lemma regAt_z_iff {X : Type*} [TopologicalSpace X] [Plots X]
    {s : X → A.Pt ι} {x : X} (hs : ContinuousAt s x) {r : Reg} :
    RegAt r (A.z ∘ s) x ↔ RegAt r s x :=
  (A.holIsoAt_z ι _).holImmersionAt.regAt_comp_iff hs
lemma analyticAt_eval {s : ℂ → A.Pt ι} {x : ℂ} (hs : ContinuousAt s x)
    (hz : AnalyticAt ℂ (A.z ∘ s) x) (a : A) :
    AnalyticAt ℂ (fun w => s w a) x :=
  ((Sol.regAt_apply _ a).comp ((A.regAt_z_iff hs).mp (holAt_iff.mpr hz))).analyticAt
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial Module
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
abbrev emb : k[X] →ₐ[k] L.R := IsScalarTower.toAlgHom _ _ _
def Bdd (n : ℤ) : Submodule k L.R :=
  (degreeLT k (n+1).toNat).map L.emb.toLinearMap
theorem mem_Bdd {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔
      ∃ p : k[X], (p ≠ 0 → (p.natDegree : ℤ) ≤ n) ∧ algebraMap k[X] L.R p = a := by
  apply exists_congr
  intro p
  apply and_congr_left'
  by_cases hp : p = 0
  · simp [hp]
  rw [SetLike.mem_coe, mem_degreeLT, degree_eq_natDegree hp, Nat.cast_lt, imp_iff_right hp]
  omega
@[simp] theorem algebraMap_mem_Bdd {n : ℤ} {p : k[X]} :
    algebraMap k[X] L.R p ∈ L.Bdd n ↔ (p ≠ 0 → (p.natDegree : ℤ) ≤ n) := by
  simp [L.mem_Bdd, L.injective.eq_iff]
theorem Bdd_mono : Monotone L.Bdd := fun _ _ h _ ha => by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  exact L.algebraMap_mem_Bdd.mpr fun e => (hp e).trans h
theorem Bdd_neg {n : ℤ} (hn : n < 0) : L.Bdd n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  have : p = 0 := by_contra fun h => by specialize hp h; omega
  simp [this]
theorem mul_mem_Bdd {m n : ℤ} {a b : L.R} (ha : a ∈ L.Bdd m) (hb : b ∈ L.Bdd n) :
    a * b ∈ L.Bdd (m+n) := by
  obtain ⟨p, hp, rfl⟩ := L.mem_Bdd.mp ha
  obtain ⟨q, hq, rfl⟩ := L.mem_Bdd.mp hb
  rw [← map_mul, L.algebraMap_mem_Bdd]
  intro h
  specialize hp (left_ne_zero_of_mul h)
  specialize hq (right_ne_zero_of_mul h)
  have := natDegree_mul_le (p := p) (q := q)
  omega
theorem exists_poly :
    ∃ g, g ∘ₗ L.emb.toLinearMap = LinearMap.id :=
  L.emb.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.injective)
def poly : L.R →ₗ[k] k[X] := L.exists_poly.choose
@[simp] theorem poly_algebraMap (p : k[X]) :
    L.poly (algebraMap k[X] L.R p) = p :=
  DFunLike.congr_fun L.exists_poly.choose_spec p
theorem mem_Bdd_poly {n : ℤ} {a : L.R} :
    a ∈ L.Bdd n ↔ algebraMap k[X] L.R (L.poly a) = a ∧ L.poly a ∈ degreeLT k (n+1).toNat := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [show L.emb.toLinearMap p = algebraMap k[X] L.R p from rfl, L.poly_algebraMap]
    exact ⟨rfl,hp⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,h₂,h₁⟩
theorem algebraMap_poly {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) :
    algebraMap k[X] L.R (L.poly a) = a := (L.mem_Bdd_poly.mp h).1
theorem poly_degree {n : ℤ} {a : L.R} (h : a ∈ L.Bdd n) (ha : L.poly a ≠ 0) :
    ((L.poly a).natDegree : ℤ) ≤ n :=
  L.algebraMap_mem_Bdd.mp (by rw [L.algebraMap_poly h]; exact h) ha
end Line
namespace Cover
variable {L : Line k} (A : Cover L)
def reg : Subalgebra k[X] A := integralClosure k[X] A
open HahnSeries
open scoped LaurentSeries
def W (n : ℤ) : Submodule k A where
  carrier := {a | a ∈ A.reg ∧ ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+)
    (p : A.Pt ((HahnSeries.C : K →+* K⸨X⸩).comp ι)),
    A.z p = single (-(e : ℤ)) 1 → ((-n * e : ℤ) : WithTop ℤ) ≤ (p a).orderTop}
  zero_mem' := ⟨A.reg.zero_mem, by intros; rw [map_zero, orderTop_zero]; exact le_top⟩
  add_mem' := fun ha hb => ⟨A.reg.add_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_add]
    exact le_trans (le_min (ha.2 K ι e p hp) (hb.2 K ι e p hp)) min_orderTop_le_orderTop_add⟩
  smul_mem' := fun c _ ha =>
    ⟨(A.reg.restrictScalars k).smul_mem ha.1 c, fun K _ ι e p hp => by
      rw [Sol.map_smul, orderTop_mul]
      exact (ha.2 K ι e p hp).trans (le_add_of_nonneg_left orderTop_single_le)⟩
theorem W_mono : Monotone A.W := fun _ _ h _ ha =>
  ⟨ha.1, fun K _ ι e p hp => le_trans (WithTop.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))) (ha.2 K ι e p hp)⟩
variable {A} {m n : ℤ} {a b : A}
theorem mul_mem_W (ha : a ∈ A.W m) (hb : b ∈ A.W n) : a*b ∈ A.W (m+n) :=
  ⟨A.reg.mul_mem ha.1 hb.1, fun K _ ι e p hp => by
    rw [map_mul, orderTop_mul, neg_add, add_mul, WithTop.coe_add]
    exact add_le_add (ha.2 K ι e p hp) (hb.2 K ι e p hp)⟩
variable (A)
theorem one_mem_W : (1 : A) ∈ A.W 0 :=
  ⟨A.reg.one_mem, by intros; simp⟩
theorem t_mem_W : A.t ∈ A.W 1 :=
  ⟨by rw [t_eq]; exact A.reg.algebraMap_mem _, fun K _ ι e p hp => by
    rw [← z, hp, orderTop_single one_ne_zero]
    simp⟩
theorem t_pow_mem_W (i : ℕ) : A.t^i ∈ A.W i := by
  induction i with
  | zero => simpa using A.one_mem_W
  | succ i ih => simpa [pow_succ] using mul_mem_W ih A.t_mem_W
theorem polynomial_mem_W {f : k[X]} (h : f ≠ 0 → (f.natDegree : ℤ) ≤ n) :
    algebraMap k[X] A f ∈ A.W n := by
  by_cases hf : f = 0
  · simp [hf]
  specialize h hf
  rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine (A.W n).sum_mem fun i hi => ?_
  rw [map_mul, map_pow, ← A.t_eq, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  exact (A.W n).smul_mem _ (A.W_mono
    (show (i : ℤ) ≤ n by rw [Finset.mem_range] at hi; omega) (A.t_pow_mem_W i))
theorem algebraMap_mem_W {r : L.R} (hr : r ∈ L.Bdd n) :
    algebraMap L.R A r ∈ A.W n := by
  obtain ⟨f,h,rfl⟩ := L.mem_Bdd.mp hr
  rw [← IsScalarTower.algebraMap_apply]
  exact A.polynomial_mem_W h
variable {A}
theorem smul_mem_W {r : L.R} (hr : r ∈ L.Bdd m) (ha : a ∈ A.W n) :
    r • a ∈ A.W (m+n) := by
  rw [Algebra.smul_def]
  exact mul_mem_W (A.algebraMap_mem_W hr) ha
theorem map_mem_reg {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.reg) :
    f a ∈ B.reg := IsIntegral.map f ha
theorem map_mem_W {B : Cover L} (f : A →ₐ[L.R] B) (ha : a ∈ A.W n) :
    f a ∈ B.W n :=
  ⟨map_mem_reg f ha.1, fun K _ ι e p hp =>
    ha.2 K ι e (pull f p) (by simpa only [z_pull])⟩
variable (A)
structure Frame (ι : Type) extends Basis ι L.R A where
  wt : ι → ℕ
  mem_reg_iff {a : A} :
    a ∈ A.reg ↔ ∀ i, ∃ p : k[X], algebraMap k[X] L.R p = toBasis.repr a i
  mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ ∀ i, toBasis.repr a i ∈ L.Bdd (n - wt i)
namespace Frame
variable {A} {ι : Type} (F : A.Frame ι)
instance : CoeFun (A.Frame ι) (fun _ => ι → A) := ⟨fun F => F.toBasis⟩
@[simp] theorem coe_toBasis : ⇑F.toBasis = F := rfl
@[simp] theorem repr_self (i : ι) : F.repr (F i) = Finsupp.single i 1 := F.toBasis.repr_self _
theorem mem_W (i : ι) : F i ∈ A.W (F.wt i) := by
  refine F.mem_W_iff.mpr fun j => ?_
  by_cases hij : i = j
  · simp [hij, L.mem_Bdd]
    exact ⟨1, by simp⟩
  · simp [hij]
theorem mem_reg (i : ι) : F i ∈ A.reg := (F.mem_W i).1
def coordPoly (i : ι) : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (F.coord i).restrictScalars k
theorem algebraMap_coordPoly (ha : a ∈ A.reg) (i : ι) :
    algebraMap k[X] L.R (F.coordPoly i a) = F.repr a i := by
  obtain ⟨p,h⟩ := F.mem_reg_iff.mp ha i
  change algebraMap k[X] L.R (L.poly (F.repr a i)) = _
  rw [← h, L.poly_algebraMap]
theorem coordPoly_mem (ha : a ∈ A.W n) (i : ι) :
    F.coordPoly i a ∈ degreeLT k (n - F.wt i + 1).toNat :=
  (L.mem_Bdd_poly.mp (F.mem_W_iff.mp ha i)).2
include F in
theorem W_neg (hn : n < 0) : A.W n = ⊥ := by
  refine le_bot_iff.mp fun a ha => ?_
  change a = 0
  apply F.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have := F.mem_W_iff.mp ha i
  rwa [L.Bdd_neg (by omega), Submodule.mem_bot] at this
theorem sum_coordPoly [Fintype ι] (ha : a ∈ A.reg) :
    ∑ i, F.coordPoly i a • F i = a := by
  simp_rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, F.algebraMap_coordPoly ha]
  exact F.toBasis.sum_repr _
theorem coordPoly_smul_self [DecidableEq ι] (p : k[X]) (i j : ι) :
    F.coordPoly i (p • F j) = if j = i then p else 0 := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  change L.poly (F.repr _ i) = _
  simp only [map_smul, repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split <;> simp
namespace BuildBasis
section
open scoped Classical
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Finite ι] (b : ι → M) (c : M →ₗ[R] (ι → R))
  (hc : Function.Injective c) (h : ∀ i, c (b i) = Pi.single i 1)
include hc h
def basis : Basis ι R M :=
  Basis.ofEquivFun <| .ofBijective c ⟨hc, by
    let := Fintype.ofFinite ι
    intro v
    refine ⟨∑ i, v i • b i, ?_⟩
    simp only [map_sum, map_smul, h]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]⟩
theorem basis_repr (x : M) (i : ι) : (basis b c hc h).repr x i = c x i := by
  rw [← Basis.equivFun_apply, basis, Basis.equivFun_ofEquivFun]
  rfl
theorem basis_apply (i : ι) : basis b c hc h i = b i := by
  apply (basis b c hc h).repr.injective
  ext j
  rw [Basis.repr_self, Finsupp.single_apply, basis_repr, h, Pi.single_apply]
  rw [eq_comm (a := i)]
end
end BuildBasis
include F in theorem finiteIndex : Finite ι := Module.Finite.finite_basis F.toBasis
theorem coordPoly_injective {a b : A} (ha : a ∈ A.reg) (hb : b ∈ A.reg)
    (h : ∀ i, F.coordPoly i a = F.coordPoly i b) : a = b := by
  let := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [← F.sum_coordPoly ha, ← F.sum_coordPoly hb]
  simp_rw [h]
def regCoord : A.reg →ₗ[k[X]] (ι → k[X]) where
  toFun x i := F.coordPoly i x
  map_add' x y := funext fun i => map_add (F.coordPoly i) x.val y.val
  map_smul' p x := by
    ext i : 1
    change F.coordPoly i (p • (x:A)) = p * F.coordPoly i x
    apply L.injective
    rw [map_mul, F.algebraMap_coordPoly x.2, F.algebraMap_coordPoly (A.reg.smul_mem x.2 p)]
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R p (x:A), map_smul]
    rfl
def regBasis : Basis ι k[X] A.reg :=
  letI := F.finiteIndex
  BuildBasis.basis (fun i => ⟨F i, F.mem_reg i⟩) F.regCoord
    (fun x y h => Subtype.ext <| F.coordPoly_injective x.2 y.2 (congrFun h))
    (by
      classical
      intro i
      funext j
      change F.coordPoly j (F i) = _
      simpa [Pi.single_apply, eq_comm] using F.coordPoly_smul_self 1 j i)
@[simp] theorem regBasis_apply (i : ι) : (F.regBasis i : A) = F i := by
  let := F.finiteIndex
  erw [regBasis, BuildBasis.basis_apply]
variable (n)
abbrev WIdx := Σ i : ι, Fin (n - F.wt i + 1).toNat
def WVec (s : F.WIdx n) : A.W n :=
  ⟨A.t ^ (s.2 : ℕ) * F s.1, by
    have h := s.2.isLt
    exact A.W_mono (show (s.2.val : ℤ) + F.wt s.1 ≤ n by omega)
      (mul_mem_W (A.t_pow_mem_W _) (F.mem_W _))⟩
def WCoord : A.W n →ₗ[k] (F.WIdx n → k) :=
  LinearMap.pi fun s =>
    (Polynomial.lcoeff k s.2 ∘ₗ F.coordPoly s.1) ∘ₗ (A.W n).subtype
theorem WCoord_injective : Function.Injective (F.WCoord n) := by
  intro a b h
  refine Subtype.ext (F.coordPoly_injective a.property.1 b.property.1 fun i => ?_)
  ext j
  by_cases hj : j < (n - F.wt i + 1).toNat
  · exact congrFun h ⟨i,j,hj⟩
  have hzero (a : A.W n) : (F.coordPoly i a).coeff j = 0 :=
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (F.coordPoly_mem a.2 i))
      (Nat.cast_le.mpr (not_lt.mp hj)))
  rw [hzero, hzero]
open scoped Classical in
theorem WCoord_WVec (s : F.WIdx n) :
    F.WCoord n (F.WVec n s) = Pi.single s 1 := by
  rcases s with ⟨i,j⟩
  funext ⟨i',j'⟩
  change (F.coordPoly i' (A.t ^ (j : ℕ) * F i)).coeff j' = _
  rw [A.t_eq, ← map_pow, ← Algebra.smul_def, F.coordPoly_smul_self]
  by_cases h : i = i'
  · subst i'
    simp [coeff_X_pow, Pi.single_apply, Fin.ext_iff]
  · simp [h, Ne.symm h]
def WBasis : Basis (F.WIdx n) k (A.W n) :=
  letI := F.finiteIndex
  BuildBasis.basis (F.WVec n) _ (F.WCoord_injective n) fun s => by
    rw [F.WCoord_WVec]
    funext i
    simp only [Pi.single_apply]
    congr
@[simp] theorem WBasis_apply (s : F.WIdx n) :
    (F.WBasis n s : A) = A.t ^ (s.2 : ℕ) * F s.1 := by
  let := F.finiteIndex
  rw [WBasis, BuildBasis.basis_apply]
  rfl
include F in theorem finite_W : Module.Finite k (A.W n) :=
  letI := F.finiteIndex
  Module.Finite.of_basis (F.WBasis n)
theorem finrank_W [Fintype ι] :
    finrank k (A.W n) = ∑ i, (n - F.wt i + 1).toNat := by
  rw [finrank_eq_card_basis (F.WBasis n)]
  simp [WIdx]
variable {κ : Type}
def reindex (e : ι ≃ κ) : A.Frame κ where
  toBasis := F.toBasis.reindex e
  wt i := F.wt (e.symm i)
  mem_reg_iff := by
    intro a
    rw [F.mem_reg_iff, ← e.forall_congr_right]
    simp
  mem_W_iff := by
    intro a n
    rw [F.mem_W_iff, ← e.forall_congr_right]
    simp
@[simp] theorem reindex_toBasis (e : ι ≃ κ) :
    (F.reindex e).toBasis = F.toBasis.reindex e := rfl
@[simp] theorem reindex_apply (e : ι ≃ κ) (j : κ) : F.reindex e j = F (e.symm j) :=
  F.toBasis.reindex_apply e j
@[simp] theorem reindex_wt (e : ι ≃ κ) (j : κ) :
    (F.reindex e).wt j = F.wt (e.symm j) := rfl
variable {n}
include F in
theorem mul_mem_W_iff {p : k[X]} (hp : p ≠ 0) (ha : a ∈ A.reg) :
    algebraMap k[X] A p * a ∈ A.W n ↔ a ∈ A.W (n - p.natDegree) := by
  rw [F.mem_W_iff, F.mem_W_iff]
  apply forall_congr'
  intro i
  obtain ⟨f,hf⟩ := F.mem_reg_iff.mp ha i
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, ← Algebra.smul_def,
    map_smul, Finsupp.smul_apply, smul_eq_mul, ← hf, ← map_mul,
    L.algebraMap_mem_Bdd, L.algebraMap_mem_Bdd]
  by_cases h : f = 0
  · simp [h]
  rw [imp_iff_right (mul_ne_zero hp h), imp_iff_right h, natDegree_mul hp h]
  omega
include F in
theorem mem_reg_iff_exists_mem_W : a ∈ A.reg ↔ ∃ n, a ∈ A.W n := by
  constructor
  · intro ha
    let := F.finiteIndex
    choose p hp using F.mem_reg_iff.mp ha
    obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (p i).natDegree + F.wt i)).bddAbove
    refine ⟨n, F.mem_W_iff.mpr fun i => ?_⟩
    have : (p i).natDegree + F.wt i ≤ n := hn ⟨i,rfl⟩
    rw [← hp i, L.algebraMap_mem_Bdd]
    omega
  · rintro ⟨n,h⟩
    exact h.1
end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace LaurentSeries
scoped instance (priority := high) {S R : Type*} [CommSemiring S] [Semiring R] [Algebra S R] :
    Algebra S (HahnSeries ℤ R) := HahnSeries.instAlgebra
end LaurentSeries
namespace LaurentSeries
open scoped PowerSeries
open HahnSeries
variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]
section Algebra
open scoped Polynomial RatFunc
scoped instance [Algebra S R] : IsScalarTower S R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm
scoped instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun _ => rfl
scoped instance [Algebra S R] : IsScalarTower S R[X] R⸨X⸩ :=
  .of_algebraMap_eq fun s =>
    show C (algebraMap S R s) =
      (ofPowerSeries ℤ R) (Polynomial.C (algebraMap S R s) : R[X]) from by
        rw [Polynomial.coe_C, ofPowerSeries_C]
scoped instance [Algebra S K] : IsScalarTower S K⟮X⟯ K⸨X⸩ :=
  .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩
scoped instance : FaithfulSMul R R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective
scoped instance [CharZero R] : CharZero R⸨X⸩ :=
  charZero_of_injective_ringHom (C_injective (R := R))
scoped instance (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (C_injective (R := R)) _
end Algebra
def HasOrder (x : R⸨X⸩) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ x.orderTop
variable {x y : R⸨X⸩} {m n : ℤ}
lemma hasOrder_iff : HasOrder x n ↔ ∀ i, i < n → x.coeff i = 0 := by
  simp only [HasOrder, le_orderTop_iff_forall, WithTop.coe_lt_coe]
lemma HasOrder.coeff_eq_zero (hx : HasOrder x n) {i : ℤ} (h : i < n) :
    x.coeff i = 0 := hasOrder_iff.mp hx i h
lemma HasOrder.le (hx : HasOrder x n) {i : ℤ} (hi : x.coeff i ≠ 0) :
    n ≤ i := le_of_not_gt fun h => hi (hx.coeff_eq_zero h)
lemma HasOrder.mono (hx : HasOrder x n) (h : m ≤ n) :
    HasOrder x m := (WithTop.coe_le_coe.mpr h).trans hx
lemma hasOrder_iff_of_ne_zero (hx : x ≠ 0) :
    HasOrder x n ↔ n ≤ x.order := by
  rw [HasOrder, ← order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]
lemma hasOrder_order (x : R⸨X⸩) : HasOrder x x.order :=
  hasOrder_iff.mpr fun _ => coeff_eq_zero_of_lt_order
lemma exists_forall_hasOrder {ι : Type*} [Finite ι] (f : ι → R⸨X⸩) :
    ∃ n, ∀ i, HasOrder (f i) n := by
  obtain ⟨n, h⟩ := (Set.finite_range fun i => (f i).order).bddBelow
  exact ⟨n, fun i => (hasOrder_order _).mono (h (Set.mem_range_self i))⟩
lemma eq_zero_of_forall_hasOrder (h : ∀ n, HasOrder x n) : x = 0 := by
  ext i; exact (h (i+1)).coeff_eq_zero (by omega)
@[simp]
lemma hasOrder_zero (n : ℤ) : HasOrder (0 : R⸨X⸩) n := by
  simp [HasOrder]
lemma hasOrder_single (n : ℤ) (r : R) : HasOrder (single n r) n :=
  orderTop_single_le
lemma hasOrder_C (r : R) : HasOrder (C r) 0 :=
  hasOrder_single 0 r
lemma hasOrder_one : HasOrder (1 : R⸨X⸩) 0 :=
  hasOrder_C 1
lemma HasOrder.add (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x+y) n :=
  le_trans (le_min hx hy) min_orderTop_le_orderTop_add
lemma HasOrder.neg (hx : HasOrder x n) : HasOrder (-x) n := by
  rwa [HasOrder, orderTop_neg]
lemma HasOrder.sub (hx : HasOrder x n) (hy : HasOrder y n) :
    HasOrder (x-y) n := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma HasOrder.mul (hx : HasOrder x m) (hy : HasOrder y n) :
    HasOrder (x*y) (m+n) := by
  rw [HasOrder, WithTop.coe_add]
  exact (add_le_add hx hy).trans orderTop_add_le_mul
lemma HasOrder.pow (hx : HasOrder x n) (k : ℕ) :
    HasOrder (x ^ k) (k * n) := by
  induction k with
  | zero => simpa using (hasOrder_one (R := R))
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
lemma hasOrder_sum {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩}
    (h : ∀ i ∈ s, HasOrder (f i) n) : HasOrder (∑ i ∈ s, f i) n :=
  Finset.sum_induction f (HasOrder · n) (fun _ _ hx hy => hx.add hy) (hasOrder_zero _) h
lemma HasOrder.coeff_mul (hx : HasOrder x m) (hy : HasOrder y n) (i : ℤ) :
    (x*y).coeff i = ∑ j ∈ Finset.Icc m (i-n), x.coeff j * y.coeff (i-j) := by
  let e : ℤ ↪ (ℤ × ℤ) := ⟨fun j => (j,i-j), fun _ _ h => congrArg Prod.fst h⟩
  rw [HahnSeries.coeff_mul, Finset.sum_subset (s₂ := (Finset.Icc m (i-n)).map e), Finset.sum_map]
  · rfl
  · rintro ⟨j,k⟩ h
    obtain ⟨hj,hk,he⟩ := Finset.mem_antidiagonal.mp h
    have hk' := hy.le hk
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨hx.le hj, by omega⟩,
      Prod.ext rfl (show i-j = k by omega)⟩
  · intro p hp h
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hp
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, add_sub_cancel ..⟩)
lemma HasOrder.coeff_mul_add (hx : HasOrder x m) (hy : HasOrder y n) :
    (x*y).coeff (m+n) = x.coeff m * y.coeff n := by
  simp [hx.coeff_mul hy]
@[simp]
lemma hasOrder_coe (f : R⟦X⟧) : HasOrder (f : R⸨X⸩) 0 :=
  hasOrder_iff.mpr fun i hi => by rw [PowerSeries.coeff_coe, if_pos hi]
def regularPart (x : R⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n => x.coeff n
@[simp]
lemma coeff_regularPart (x : R⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (regularPart x) = x.coeff n :=
  PowerSeries.coeff_mk ..
@[simp]
lemma constantCoeff_regularPart (x : R⸨X⸩) :
    PowerSeries.constantCoeff (regularPart x) = x.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regularPart, Nat.cast_zero]
@[simp]
lemma regularPart_coe (f : R⟦X⟧) : regularPart (f : R⸨X⸩) = f := by
  ext i; rw [coeff_regularPart, coeff_coe_powerSeries]
lemma HasOrder.coe_regularPart (hx : HasOrder x 0) :
    (regularPart x : R⸨X⸩) = x := by
  ext i; rw [PowerSeries.coeff_coe]; split
  · exact (hx.coeff_eq_zero ‹_›).symm
  · rw [coeff_regularPart, Int.natAbs_of_nonneg (by omega)]
lemma hasOrder_zero_iff :
    HasOrder x 0 ↔ ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  ⟨fun h => ⟨_, h.coe_regularPart⟩, by rintro ⟨f,rfl⟩; exact hasOrder_coe _⟩
lemma HasOrder.exists_coe_eq (hx : HasOrder x 0) :
    ∃ f : R⟦X⟧, (f : R⸨X⸩) = x :=
  hasOrder_zero_iff.mp hx
lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)
lemma HasOrder.exists_single_mul_eq (hx : HasOrder x m) :
    ∃ f : R⟦X⟧, single m 1 * (f : R⸨X⸩) = x := by
  obtain ⟨f,h⟩ := (((hasOrder_single (-m) 1).mul hx).mono (m := 0) (by omega)).exists_coe_eq
  exact ⟨f, by rw [h, ← mul_assoc]; simp⟩
def mkOfBound (a : ℤ → R) (n : ℤ) (h : ∀ i < n, a i = 0) : R⸨X⸩ :=
  ofSuppBddBelow a ⟨n, fun _ hi => le_of_not_gt fun h' => hi (h _ h')⟩
@[simp]
lemma coeff_mkOfBound (a : ℤ → R) (n : ℤ) (h) (i : ℤ) :
    (mkOfBound a n h).coeff i = a i := rfl
variable (f : R →+* S)
private lemma hasOrder_map (hx : HasOrder x m) : HasOrder (x.map f) m :=
  hasOrder_iff.mpr fun i hi =>
    show f (x.coeff i) = 0 by rw [hx.coeff_eq_zero hi, map_zero]
def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _
  map_one' := by
    ext i
    change f ((1 : R⸨X⸩).coeff i) = _
    simp [coeff_one, apply_ite f]
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    change f ((x*y).coeff i) = _
    rw [hx.coeff_mul hy, map_sum, (hasOrder_map f hx).coeff_mul (hasOrder_map f hy)]
    exact Finset.sum_congr rfl fun _ _ => map_mul f _ _
@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) :
    (mapHom f x).coeff i = f (x.coeff i) := rfl
@[simp]
lemma mapHom_single (i : ℤ) (r : R) :
    mapHom f (single i r) = single i (f r) := by
  ext; rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp
lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  mapHom_single ..
@[simp]
lemma mapHom_id (x : R⸨X⸩) : mapHom (RingHom.id R) x = x := rfl
variable {f}
lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]
def mapAlgHom [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) :
    R⸨X⸩ →ₐ[T] S⸨X⸩ where
  __ := mapHom φ.toRingHom
  commutes' r := (mapHom_C _ (algebraMap T R r)).trans (congrArg C (φ.commutes r))
@[simp]
lemma mapAlgHom_apply [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (x : R⸨X⸩) :
    mapAlgHom φ x = mapHom φ.toRingHom x := rfl
def expand (e : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  embDomainAlgHom (.mulLeft (e : ℤ))
    (mul_right_injective₀ (by positivity : (e : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ)))
variable (e d : ℕ+)
@[simp]
lemma coeff_expand_mul (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff ((e : ℤ) * i) = x.coeff i := by
  unfold expand; exact embDomain_coeff
lemma coeff_expand_of_not_dvd (x : R⸨X⸩) {i : ℤ} (hi : ¬ (e : ℤ) ∣ i) :
    (expand e x).coeff i = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j,h⟩
  exact hi ⟨j,h.symm⟩
lemma coeff_expand (x : R⸨X⸩) (i : ℤ) :
    (expand e x).coeff i = if (e : ℤ) ∣ i then x.coeff (i / (e : ℤ)) else 0 := by
  split
  · rename_i h; obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, Int.mul_ediv_cancel_left _ (by positivity)]
  · exact coeff_expand_of_not_dvd e x ‹_›
@[simp]
lemma expand_single (i : ℤ) (r : R) :
    expand e (single i r) = single ((e : ℤ)*i) r :=
  embDomain_single
lemma expand_injective : Function.Injective (expand (R := R) e) :=
  embDomain_injective
lemma orderTop_expand (x : R⸨X⸩) :
    (expand e x).orderTop = WithTop.map ((e : ℤ) * ·) x.orderTop :=
  orderTop_embDomain
lemma order_expand (x : R⸨X⸩) :
    (expand e x).order = (e : ℤ) * x.order := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hx', orderTop_expand, ← order_eq_orderTop_of_ne_zero hx,
      WithTop.map_coe]
lemma hasOrder_expand_iff :
    HasOrder (expand e x) ((e : ℤ)*n) ↔ HasOrder x n := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero_iff _ (expand_injective e)).mpr hx
  rw [hasOrder_iff_of_ne_zero hx', hasOrder_iff_of_ne_zero hx, order_expand,
    mul_le_mul_iff_right₀ (by positivity : 0 < (e : ℤ))]
lemma HasOrder.expand (hx : HasOrder x n) :
    HasOrder (expand e x) ((e : ℤ)*n) :=
  (hasOrder_expand_iff _).mpr hx
@[simp]
lemma expand_one (x : R⸨X⸩) : expand 1 x = x := by
  ext; simp [coeff_expand]
lemma expand_coe (g : R⟦X⟧) :
    expand e (g : R⸨X⸩) = PowerSeries.expand e e.pos.ne' g := by
  ext i
  by_cases hi : i < 0
  · rw [PowerSeries.coeff_coe, if_pos hi]
    exact ((hasOrder_coe g).expand e).coeff_eq_zero (by simpa)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coeff_expand, ← Int.natCast_ediv, coeff_coe_powerSeries, coeff_coe_powerSeries,
      PowerSeries.coeff_expand]
  simp only [Int.natCast_dvd_natCast]
def contract (e : ℕ+) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => x.coeff ((e : ℤ)*i)) (min 0 x.order) (by
    intro i hi
    obtain ⟨hi0,hix⟩ := lt_min_iff.mp hi
    apply coeff_eq_zero_of_lt_order
    have he : 1 ≤ (e : ℤ) := by have := e.pos; omega
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_right he hi0.le) hix)
@[simp]
lemma coeff_contract (x : R⸨X⸩) (i : ℤ) :
    (contract e x).coeff i = x.coeff ((e : ℤ)*i) := rfl
@[simp]
lemma contract_expand (x : R⸨X⸩) : contract e (expand e x) = x := by
  ext; rw [coeff_contract, coeff_expand_mul]
namespace RescaleAux
def aux (u : Rˣ) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => ↑(u ^ i) * x.coeff i) x.order
    (fun _ h => by rw [coeff_eq_zero_of_lt_order h, mul_zero])
lemma coeff_aux (u : Rˣ) (x : R⸨X⸩) (i : ℤ) :
    (aux u x).coeff i = ↑(u ^ i) * x.coeff i := rfl
lemma hasOrder_aux (u : Rˣ) (hx : HasOrder x n) :
    HasOrder (aux u x) n :=
  hasOrder_iff.mpr fun _ h => by rw [coeff_aux, hx.coeff_eq_zero h, mul_zero]
lemma aux_C (u : Rˣ) (r : R) : aux u (C r) = C r := by
  ext i; rw [coeff_aux, C_apply, coeff_single]
  split <;> simp [*]
end RescaleAux
open RescaleAux in
def rescale (u : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := aux u
  map_zero' := by ext; rw [coeff_aux, coeff_zero, mul_zero]
  map_one' := aux_C u 1
  map_add' _ _ := by ext; simp only [coeff_add, coeff_aux, mul_add]
  commutes' := aux_C u
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    rw [coeff_aux, hx.coeff_mul hy, (hasOrder_aux u hx).coeff_mul (hasOrder_aux u hy),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_aux, coeff_aux, mul_mul_mul_comm _ (x.coeff j), ← Units.val_mul,
      ← zpow_add, add_sub_cancel]
variable (u v : Rˣ)
@[simp]
lemma coeff_rescale (x : R⸨X⸩) (i : ℤ) :
    (rescale u x).coeff i = ↑(u ^ i) * x.coeff i := rfl
@[simp]
lemma rescale_single (i : ℤ) (r : R) :
    rescale u (single i r) = single i (↑(u ^ i) * r) := by
  ext; rw [coeff_rescale, coeff_single, coeff_single]
  split <;> simp [*]
@[simp]
lemma hasOrder_rescale_iff : HasOrder (rescale u x) n ↔ HasOrder x n := by
  simp only [hasOrder_iff, coeff_rescale, Units.mul_right_eq_zero]
lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx
@[simp]
lemma rescale_one (x : R⸨X⸩) : rescale 1 x = x := by
  ext; simp
lemma rescale_mul (x : R⸨X⸩) :
    rescale (u*v) x = rescale u (rescale v x) := by
  ext; simp [mul_zpow, mul_assoc]
def rescaleEquiv (u : Rˣ) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
  __ := rescale u
  invFun := rescale u⁻¹
  left_inv x := by change rescale u⁻¹ (rescale u x) = x; simp [← rescale_mul]
  right_inv x := by change rescale u (rescale u⁻¹ x) = x; simp [← rescale_mul]
@[simp]
lemma rescaleEquiv_apply (x : R⸨X⸩) :
    rescaleEquiv u x = rescale u x := rfl
@[simp]
lemma rescaleEquiv_symm : (rescaleEquiv u).symm = rescaleEquiv u⁻¹ :=
  AlgEquiv.ext fun _ => rfl
lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective
end LaurentSeries
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
open PowerSeries Function
open scoped LaurentSeries
private lemma mulAux {S : Type*} [CommRing S] (a x b y s : S) :
    (a+s*x)*(b+s*y) = a*b + s*(a*y + x*(b+s*y)) := by ring
theorem exists_expansion {k R : Type*} [CommRing k] [CommRing R] (i : k →+* R)
    (r : R →+* k) (hri : ∀ a, r (i a) = a)
    {t : R} (ht : IsLeftRegular t) (hr : ∀ x, r x = 0 ↔ t ∣ x) :
    ∃ f : R →+* k⟦X⟧, (∀ a, f (i a) = C a) ∧ (∀ x, constantCoeff (f x) = r x) ∧ f t = X := by
  have h (x : R) : ∃ y, x = i (r x) + t * y := by
    obtain ⟨y, hy⟩ := (hr (x - i (r x))).mp (by rw [map_sub, hri, sub_self])
    exact ⟨y, by rw [← hy, add_sub_cancel]⟩
  have decomp (x : R) : ∃ a y, x = i a + t * y := ⟨r x, h x⟩
  choose D hD using h
  let f (x : R) := mk fun n => r (D^[n] x)
  have cc (x : R) : constantCoeff (f x) = r x :=
    by rw [← coeff_zero_eq_constantCoeff, coeff_mk, iterate_zero_apply]
  have step (a : k) (x : R) : f (i a + t * x) = C a + X * f x := by
    have rt : r (i a + t * x) = a :=
      by rw [map_add, hri, (hr _).mpr (dvd_mul_right t x), add_zero]
    have d : x = D (i a + t * x) := by
      have := hD (i a + t * x)
      rw [rt] at this
      exact ht (add_left_cancel this)
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff, cc, rt]
    · rw [coeff_mk, iterate_succ_apply, ← d, map_add, coeff_succ_X_mul, coeff_mk, coeff_C,
          if_neg (Nat.succ_ne_zero n), zero_add]
  have add (x y : R) : f (x+y) = f x + f y := by
    ext n; rw [map_add]
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, cc, cc, cc, map_add]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [add_add_add_comm, ← map_add, ← mul_add, step, step, step]
      simpa only [map_add, coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero n), zero_add]
        using ih x y
  have zero : f 0 = 0 := by simpa using add 0 0
  have const (a : k) : f (i a) = C a := by simpa [zero] using step a 0
  have one : f 1 = 1 := by simpa using const 1
  have mul (x y : R) : f (x*y) = f x * f y := by
    ext n
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, map_mul, cc, cc, cc, map_mul]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [step, step, mulAux, mulAux (C a), ← map_mul, step, map_mul]
      rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, add, map_add, map_add,
          ih, ih, const, step]
  refine ⟨{ toFun := f, map_zero' := zero, map_one' := one, map_add' := add,
            map_mul' := mul }, const, cc, ?_⟩
  change f t = X
  simpa [one] using step 0 1
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem exists_root_unit {u : K⟦X⟧} (hu : IsUnit u) {n : ℕ} (hn : 0 < n) :
    ∃ v, IsUnit v ∧ v ^ n = u := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
  have ha' : a ≠ 0 := by
    rintro rfl
    exact (hu.map constantCoeff).ne_zero (ha.symm.trans (zero_pow hn.ne'))
  obtain ⟨v, hv, h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C u hn.ne') (C a)
    (by simp [Ideal.mem_span_singleton, X_dvd_iff, ha])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, map_sub, Polynomial.derivative_X_pow]
      simp [ha', hn.ne'])
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, constantCoeff_C] at h'
  exact ⟨v, by rw [isUnit_iff_constantCoeff, h']; exact ha'.isUnit,
    by simpa [Polynomial.IsRoot, sub_eq_zero] using hv⟩
open IsDiscreteValuationRing IsLocalRing in
theorem exists_expansion_dvr {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    (i : K →+* D) (r : D →+* K) (hri : ∀ a, r (i a) = a)
    {x : D} (hx0 : x ≠ 0) (hx : r x = 0) :
    ∃ (e : ℕ+) (g : D →+* K⟦X⟧), Injective g ∧ (∀ a, g (i a) = C a) ∧ g x = X ^ (e : ℕ) := by
  have hk := ker_eq_maximalIdeal r (fun a => ⟨_, hri a⟩)
  obtain ⟨t, ht⟩ := exists_irreducible D
  obtain ⟨f, hf, -, hft⟩ := exists_expansion i r hri (t := t)
    (mul_right_injective₀ ht.ne_zero)
    (fun _ => by rw [← RingHom.mem_ker, hk, ht.maximalIdeal_eq, Ideal.mem_span_singleton])
  obtain ⟨e, u, he⟩ := eq_unit_mul_pow_irreducible hx0 ht
  have he0 : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl; rw [he, pow_zero, mul_one] at hx
    exact (u.isUnit.map r).ne_zero hx)
  obtain ⟨v, hv, hve⟩ := exists_root_unit (u.isUnit.map f) he0
  obtain ⟨g, hg, -, hgX⟩ := exists_expansion C constantCoeff constantCoeff_C (t := v * X)
    (mul_right_injective₀ (mul_ne_zero hv.ne_zero X_ne_zero))
    (fun _ => by rw [← Ideal.mem_span_singleton, Ideal.span_singleton_mul_left_unit hv,
      Ideal.mem_span_singleton, X_dvd_iff])
  have h : g.comp f x = X ^ e := by
    rw [he, RingHom.comp_apply, map_mul f, map_pow, hft, ← hve, ← mul_pow, map_pow, hgX]
  refine ⟨⟨e, he0⟩, g.comp f, ?_, fun a => by rw [RingHom.comp_apply, hf, hg], h⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hkm := eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)
  rw [← RingHom.mem_ker, hk, ← hkm, RingHom.mem_ker, h] at hx
  exact pow_ne_zero e X_ne_zero hx
set_option synthInstance.maxHeartbeats 300000 in
omit [CharZero K] in
theorem extends_point {R : Type*} [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (h : Injective (algebraMap R B)) (f : R →+* K) :
    ∃ g : B →+* K, ∀ x, g (algebraMap R B x) = f x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := P.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) (by
    change RingHom.ker _ ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (R ⧸ P) K := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let g : (B ⧸ Q) →ₐ[R ⧸ P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun x => g.commutes (Ideal.Quotient.mk P x)⟩
theorem series_ext {R S : Type*} [CommRing R] [CommRing S] (f g : R⟦X⟧ →+* S⟦X⟧)
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) (hg : X ∣ g X)
    (x : R⟦X⟧) : f x = g x := by
  have h (n : ℕ) : X ^ n ∣ f x - g x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      let a := constantCoeff x
      obtain ⟨y, hy⟩ : X ∣ x - C a := X_dvd_iff.mpr (by simp [a])
      rw [pow_succ', sub_eq_iff_eq_add.mp hy, map_add, map_add, hC, add_sub_add_right_eq_sub,
          map_mul, map_mul, hX, ← mul_sub]
      exact mul_dvd_mul hg (ih y)
  ext n
  have := X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this
theorem exists_expansion_integral (B : Type*) [CommRing B] [IsDedekindDomain B]
    [Algebra K⟦X⟧ B] [Algebra.IsIntegral K⟦X⟧ B] (hi : Injective (algebraMap K⟦X⟧ B)) :
    ∃ (e : ℕ+) (f : B →+* K⟦X⟧), Injective f ∧
      ∀ x, f (algebraMap K⟦X⟧ B x) = expand e e.pos.ne' x := by
  let i := algebraMap K⟦X⟧ B
  obtain ⟨r, hr⟩ := extends_point B hi constantCoeff
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime _
  have hx0 : i X ≠ 0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hx : r (i X) = 0 := (hr X).trans constantCoeff_X
  have hp : P ≠ ⊥ := by
    intro h
    have : i X ∈ P := hx
    rw [h] at this; exact hx0 this
  let D := Localization.AtPrime P
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
  let j := algebraMap B D
  have hj : Injective j := IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  let s : D →+* K := IsLocalization.lift (g := r)
    (fun y : P.primeCompl => isUnit_iff_ne_zero.mpr y.2)
  have hs (y) : s (j y) = r y := IsLocalization.lift_eq _ _
  obtain ⟨e, g, hg, hC, hX⟩ := exists_expansion_dvr (j.comp (i.comp C)) s
    (fun a => (hs _).trans ((hr _).trans (constantCoeff_C a)))
    ((map_ne_zero_iff j hj).mpr hx0) ((hs _).trans hx)
  refine ⟨e, g.comp j, hg.comp hj, series_ext ((g.comp j).comp i)
    (expand e e.pos.ne').toRingHom (fun a => (hC a).trans (expand_C ..).symm)
    (hX.trans (expand_X ..).symm) ?_⟩
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_X]
  exact dvd_pow_self _ e.pos.ne'
theorem exists_expand_lift (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L] :
    ∃ (e : ℕ+) (φ : L →+* K⸨X⸩), φ.comp (algebraMap K⸨X⸩ L) =
      (LaurentSeries.expand e).toRingHom := by
  let i := algebraMap K⟦X⟧ K⸨X⸩
  let j := algebraMap K⸨X⸩ L
  let : Algebra K⟦X⟧ L := (j.comp i).toAlgebra
  have : IsScalarTower K⟦X⟧ K⸨X⸩ L := .of_algebraMap_eq fun _ => rfl
  have hi : Injective i := IsFractionRing.injective ..
  let B := integralClosure K⟦X⟧ L
  have := IsIntegralClosure.isDedekindDomain K⟦X⟧ K⸨X⸩ L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension K⟦X⟧ K⸨X⸩ L B
  have hb : Injective (algebraMap K⟦X⟧ B) :=
    fun _ _ h => hi (j.injective (congrArg (algebraMap B L) h))
  obtain ⟨e, g, hg, h⟩ := exists_expansion_integral B hb
  have hg' : Injective (i.comp g) := hi.comp hg
  refine ⟨e, IsFractionRing.lift hg', IsLocalization.ringHom_ext
    (nonZeroDivisors K⟦X⟧) (RingHom.ext fun x => ?_)⟩
  change (IsFractionRing.lift hg') (algebraMap B L (algebraMap K⟦X⟧ B x)) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, h]
  exact (LaurentSeries.expand_coe e x).symm
theorem splits (P : Polynomial K⸨X⸩) :
    ∃ e : ℕ+, (P.map (LaurentSeries.expand e).toRingHom).Splits := by
  obtain ⟨e, φ, h⟩ := exists_expand_lift K P.SplittingField
  exact ⟨e, by rw [← h, ← Polynomial.map_map]; exact (Polynomial.SplittingField.splits P).map φ⟩
open Polynomial
open scoped TensorProduct
private theorem equiv_pi {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Algebra.FormallyUnramified k B]
    {s : Set B} (hs : Algebra.adjoin k s = ⊤) {P : Polynomial k}
    (hp : P ≠ 0) (hsplit : P.Splits) (h : ∀ x ∈ s, aeval x P = 0) :
    ∃ n : ℕ, Nonempty (B ≃ₐ[k] (Fin n → k)) := by
  have := Algebra.FormallyUnramified.isReduced_of_field k B
  have : IsArtinianRing B := isArtinian_of_tower k inferInstance
  have surj (i : MaximalSpectrum B) : Surjective (algebraMap k (B ⧸ i.asIdeal)) := by
    let q := Ideal.Quotient.mkₐ k i.asIdeal
    have hc : Algebra.adjoin k s ≤ (⊥ : Subalgebra k (B ⧸ i.asIdeal)).comap q := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      change q x ∈ (algebraMap k _).range
      apply hsplit.mem_range_of_isRoot hp
      rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, h x hx, map_zero]
    rw [hs] at hc
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hc (Algebra.mem_top (x := x))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (MaximalSpectrum B)
  let g (i : MaximalSpectrum B) :=
    (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ i.asIdeal))
      ⟨(algebraMap k _).injective, surj i⟩).symm
  exact ⟨n, ⟨((IsArtinianRing.equivPi B).restrictScalars k).trans <|
    (AlgEquiv.piCongrRight g).trans (AlgEquiv.piCongrLeft' k (fun _ => k) e)⟩⟩
theorem splits_tensor {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.FormallyUnramified R A] (f : R →+* K⸨X⸩) :
    ∃ e : ℕ+,
      letI := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
      ∃ n : ℕ, Nonempty ((K⸨X⸩ ⊗[R] A) ≃ₐ[K⸨X⸩] (Fin n → K⸨X⸩)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have : Nontrivial R := f.domain_nontrivial
  choose p hp hr using fun x : A => Algebra.IsIntegral.isIntegral (R := R) x
  let P := ∏ x ∈ s, p x
  have hm : P.Monic := monic_prod_of_monic _ _ (fun x _ => hp x)
  obtain ⟨e, he⟩ := splits (P.map f)
  refine ⟨e, ?_⟩
  let := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
  rw [map_map] at he
  change (P.map (algebraMap R K⸨X⸩)).Splits at he
  refine equiv_pi (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs)
    (hm.map _).ne_zero he ?_
  rintro _ ⟨x, hx, rfl⟩
  change aeval (Algebra.TensorProduct.includeRight (A := K⸨X⸩) (R := R) x) _ = 0
  rw [aeval_map_algebraMap, aeval_algHom_apply]
  have h : aeval x P = 0 := by
    unfold P; rw [map_prod]
    exact Finset.prod_eq_zero hx (hr x)
  rw [h, map_zero]
end OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open LaurentSeries HahnSeries
open Polynomial hiding C expand
variable {k K F : Type} [Field k] [Field K] [Field F]
namespace Line
def coord (x : Option K) (e : ℕ+) : K⸨X⸩ :=
  match x with
  | none => single (-(e : ℤ)) 1
  | some y => C y + single (e : ℤ) 1
variable (x : Option K) (e : ℕ+)
@[simp] theorem coord_none :
    coord (none : Option K) e = single (-(e : ℤ)) 1 := rfl
@[simp] theorem coord_some (y : K) :
    coord (some y) e = C y + single (e : ℤ) 1 := rfl
theorem expand_coord (d : ℕ+) :
    expand d (coord x e) = coord x (d*e) := by
  cases x <;> simp
theorem mapHom_coord (f : K →+* F) :
    mapHom f (coord x e) = coord (x.map f) e := by
  cases x <;> simp
theorem rescale_coord (u : Kˣ) (hu : u ^ (e : ℕ) = 1) :
    rescale u (coord x e) = coord x e := by
  cases x <;> simp [hu]
theorem eval₂_single_eq (f : K[X]) (n : ℤ) :
    f.eval₂ C (single n 1) =
      ∑ i ∈ Finset.range (f.natDegree + 1), single ((i : ℤ)*n) (f.coeff i) := by
  simp [eval₂_eq_sum_range, single_pow, C_apply, single_mul_single]
theorem coeff_eval₂_single (f : K[X]) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    (f.eval₂ C (single n 1)).coeff ((m : ℤ)*n) = f.coeff m := by
  rw [eval₂_single_eq]
  simp [coeff_single, mul_left_inj' hn]
  exact fun h => (coeff_eq_zero_of_natDegree_lt h).symm
theorem coeff_eval₂_single_ne (f : K[X]) {n j : ℤ} (h : ∀ m : ℕ, j ≠ (m : ℤ)*n) :
    (f.eval₂ C (single n 1)).coeff j = 0 := by
  simp [eval₂_single_eq, h]
theorem ne_zero_eval₂_single {f : K[X]} (hf : f ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    f.eval₂ C (single n 1) ≠ 0 := by
  intro h
  exact hf (Polynomial.ext fun m => by rw [← coeff_eval₂_single f hn m, h]; simp)
variable (ι : k →+* K)
theorem eval₂_coord_some (f : k[X]) (y : K) :
    f.eval₂ (C.comp ι) (coord (some y) e) =
      (taylor y (f.map ι)).eval₂ C (single (e : ℤ) 1) := by
  rw [← eval₂_map, taylor_apply, eval₂_comp]
  simp [add_comm]
theorem eval₂_coord_ne {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ (C.comp ι) (coord x e) ≠ 0 := by
  have hf' := Polynomial.map_ne_zero (f := ι) hf
  cases x with
  | none => rw [← eval₂_map]; exact ne_zero_eval₂_single hf' (neg_ne_zero.mpr (by positivity))
  | some y =>
    rw [eval₂_coord_some]
    exact ne_zero_eval₂_single (mt (taylor_eq_zero _ _).mp hf') (by positivity)
end Line
namespace Line
variable (L : Line k) (ι : k →+* K) (x : Option K) (e : ℕ+)
def subst : Sol ((C : K →+* K⸨X⸩).comp ι) L.R :=
  L.eval _ _ (eval₂_coord_ne x e ι L.ne).isUnit
@[simp] theorem subst_t : L.subst ι x e L.t = coord x e := L.eval_t ..
theorem subst_poly (f : k[X]) :
    L.subst ι x e (algebraMap k[X] L.R f) =
      f.eval₂ (C.comp ι) (coord x e) := by
  rw [L.sol_poly, subst_t]
theorem injective_subst : Function.Injective (L.subst ι x e) := by
  change Function.Injective (L.subst ι x e).toRingHom
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers L.d)]
  intro f g
  constructor
  · exact congrArg _
  · contrapose!
    intro h
    rw [← sub_ne_zero, ← map_sub, ← map_sub, Sol.coe_toRingHom, subst_poly]
    exact eval₂_coord_ne _ _ _ (sub_ne_zero.mpr fun he => h (congrArg _ he))
theorem expand_subst (d : ℕ+) (r : L.R) :
    expand d (L.subst ι x e r) = L.subst ι x (d*e) r := by
  have h : (expand d).toRingHom.comp (L.subst ι x e).toRingHom =
      (L.subst ι x (d*e)).toRingHom :=
    L.hom_ext (by simp) (by simp [expand_coord])
  exact DFunLike.congr_fun h r
variable (f : k[X])
theorem coeff_subst_some (y : K) (n : ℕ) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff ((n : ℤ) * e) =
      (taylor y (f.map ι)).coeff n := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single _ (by positivity)]
theorem coeff_subst_some_ne (y : K) {i : ℤ} (hi : ∀ n : ℕ, i ≠ (n : ℤ) * e) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, eval₂_coord_some, coeff_eval₂_single_ne _ hi]
theorem coeff_subst_none (n : ℕ) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff (-(n : ℤ) * e) = ι (f.coeff n) := by
  rw [subst_poly, coord_none, ← eval₂_map, neg_mul, ← mul_neg,
    coeff_eval₂_single _ (neg_ne_zero.mpr (by positivity)), coeff_map]
theorem coeff_subst_none_ne {i : ℤ} (hi : ∀ n : ℕ, i ≠ -(n : ℤ) * e) :
    (L.subst ι none e (algebraMap k[X] L.R f)).coeff i = 0 := by
  rw [subst_poly, coord_none, ← eval₂_map]
  exact coeff_eval₂_single_ne _ (by simpa only [mul_neg, neg_mul] using hi)
theorem subst_poly_eq_zero :
    L.subst ι x e (algebraMap k[X] L.R f) = 0 ↔ f = 0 := by
  simp [(L.injective_subst ι x e).eq_iff' (map_zero _), L.injective.eq_iff' (map_zero _)]
theorem order_of_coeff {s : K⸨X⸩} {j : ℤ} (h : s.coeff j ≠ 0)
    (h' : ∀ i < j, s.coeff i = 0) :
    s.order = j :=
  le_antisymm ((hasOrder_order s).le h) <|
    (hasOrder_iff_of_ne_zero (by rintro rfl; simp at h)).mp (hasOrder_iff.mpr h')
theorem order_subst_some (y : K) :
    (L.subst ι (some y) e (algebraMap k[X] L.R f)).order =
      (rootMultiplicity y (f.map ι) : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  apply order_of_coeff
  · rw [coeff_subst_some]
    exact trailingCoeff_nonzero_iff_nonzero.mpr
      (mt (taylor_eq_zero _ _).mp (Polynomial.map_ne_zero hf))
  · intro i hi
    by_cases he : ∃ n : ℕ, i = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_some]
      exact coeff_eq_zero_of_lt_natTrailingDegree <|
        Int.ofNat_lt.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_some_ne ι e f y (not_exists.mp he)
theorem order_subst_none :
    (L.subst ι none e (algebraMap k[X] L.R f)).order =
      -(f.natDegree : ℤ) * e := by
  by_cases hf : f = 0
  · simp [hf]
  apply order_of_coeff
  · rw [coeff_subst_none]
    exact (_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hf)
  · intro i hi
    by_cases he : ∃ n : ℕ, i = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := he
      rw [coeff_subst_none, coeff_eq_zero_of_natDegree_lt, map_zero]
      exact Int.ofNat_lt.mp <| neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ (by positivity)).mp hi)
    · exact L.coeff_subst_none_ne ι e f (not_exists.mp he)
theorem hasOrder_subst_some (y : K) :
    HasOrder (L.subst ι (some y) e (algebraMap k[X] L.R f)) 0 :=
  (hasOrder_order _).mono (by rw [order_subst_some]; positivity)
theorem hasOrder_subst_none_iff (n : ℤ) :
    HasOrder (L.subst ι none e (algebraMap k[X] L.R f)) (-n * e) ↔
      algebraMap k[X] L.R f ∈ L.Bdd n := by
  by_cases hf : f = 0
  · simp [hf, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ι none e f).mp hf),
    order_subst_none, algebraMap_mem_Bdd, imp_iff_right hf,
    mul_le_mul_iff_left₀ (by positivity), neg_le_neg_iff]
theorem hasOrder_subst_none {r : L.R} {n : ℤ} (h : r ∈ L.Bdd n) :
    HasOrder (L.subst ι none e r) (-n * e) := by
  obtain ⟨_,_,rfl⟩ := L.mem_Bdd.mp h
  exact (L.hasOrder_subst_none_iff ..).mpr h
theorem polynomial_of_subst {r : L.R} (hd : (L.d.map ι).Splits)
    (h : ∀ y : K, L.d.eval₂ ι y = 0 → ∃ e : ℕ+, HasOrder (L.subst ι (some y) e r) 0) :
    ∃ f : k[X], algebraMap k[X] L.R f = r := by
  classical
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  rw [← _root_.map_pow] at hf
  suffices L.d^n ∣ f by
    obtain ⟨g, rfl⟩ := this
    rw [_root_.map_mul, _root_.map_pow, mul_comm] at hf
    exact ⟨g, (mul_left_cancel₀ (pow_ne_zero _ L.d_unit.ne_zero) hf).symm⟩
  have hn := pow_ne_zero n L.ne
  have hn' := Polynomial.map_ne_zero (f := ι) hn
  rw [← Polynomial.map_dvd_map' ι]
  apply Splits.dvd_of_roots_le_roots (by rw [Polynomial.map_pow]; exact hd.pow _) hn'
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  by_cases hy : L.d.eval₂ ι y = 0
  · obtain ⟨e,he⟩ := h y hy
    rw [← Int.ofNat_le, ← mul_le_mul_iff_left₀ (show 0 < (e : ℤ) by positivity),
      ← L.order_subst_some, ← L.order_subst_some, ← hf, _root_.map_mul]
    have hr' : L.subst ι (some y) e r ≠ 0 := by
      rw [← map_zero (L.subst ..)]
      exact (L.injective_subst ..).ne hr
    rw [order_mul hr' (mt (L.subst_poly_eq_zero ..).mp hn)]
    exact le_add_of_nonneg_left ((hasOrder_iff_of_ne_zero hr').mp he)
  · refine le_trans (not_lt.mp (mt (rootMultiplicity_pos hn').mp ?_)) (Nat.zero_le _)
    rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hy
end Line
namespace Cover
variable {L : Line k} (A : Cover L)
  (ι : k →+* K) (x : Option K) (e : ℕ+)
def chi (a : A) (i : ℕ) : k[X] :=
  L.poly ((A.charpoly a).coeff (A.deg - i))
abbrev Branch :=
  A.Fiber (C.comp ι) (Line.coord x e)
def Unwinds : Prop :=
  Fintype.card (A.Branch ι x e) = A.deg
def branchEquiv :
    A.Branch ι x e ≃ Sol (L.subst ι x e).toRingHom A :=
  A.fiberEquiv _ (Line.eval₂_coord_ne x e ι L.ne).isUnit
open scoped TensorProduct in
theorem exists_unwinds [CharZero K] [IsAlgClosed K] :
    ∃ e, A.Unwinds ι x e := by
  obtain ⟨e,h⟩ := MumfordTate.Puiseux.splits_tensor A (L.subst ι x 1).toRingHom
  have E : (expand e).toRingHom.comp (L.subst ι x 1).toRingHom =
      (L.subst ι x e).toRingHom :=
    DFunLike.ext _ _ fun r => (L.expand_subst _ _ _ _ _).trans (by simp)
  rw [E] at h
  refine ⟨e, ?_⟩
  let := (L.subst ι x e).toRingHom.toAlgebra
  have : Algebra.IsFiniteSplit K⸨X⸩ (K⸨X⸩ ⊗[L.R] A) := ⟨h⟩
  let := Fintype.ofEquiv _ (A.branchEquiv ι x e)
  rw [Unwinds, Fintype.card_congr (A.branchEquiv ι x e)]
  exact Sol.card_of_finiteSplit
variable {A ι x e}
theorem Unwinds.card (h : A.Unwinds ι x e) :
    Fintype.card (A.Branch ι x e) = A.deg := h
theorem Unwinds.isSplitting (h : A.Unwinds ι x e) :
    A.IsSplitting (fun p : A.Branch ι x e => p) :=
  isSplitting_of_card (Line.eval₂_coord_ne x e ι L.ne) h
theorem IsSplitting.unwinds {I : Type} [Fintype I] {b : I → A.Branch ι x e}
    (h : A.IsSplitting b) : A.Unwinds ι x e := by
  rw [Unwinds, ← Fintype.card_congr (Equiv.ofBijective b h.bijective)]
  exact h.card
theorem Unwinds.charpoly (h : A.Unwinds ι x e) (a : A) :
    (A.charpoly a).map (L.subst ι x e).toRingHom =
      ∏ p : A.Branch ι x e, (X - Polynomial.C (p.val a)) :=
  h.isSplitting.charpoly a
namespace Branch
variable (p : A.Branch ι x e)
theorem t : p.val A.t = Line.coord x e := p.property
theorem algebraMap_apply (r : L.R) :
    p.val (algebraMap L.R A r) = L.subst ι x e r :=
  A.fiber_algebraMap p _ r
theorem poly (f : k[X]) :
    p.val (algebraMap k[X] A f) = f.eval₂ (C.comp ι) (Line.coord x e) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, p.algebraMap_apply, Line.subst_poly]
theorem smul (r : L.R) (a : A) :
    p.val (r • a) = L.subst ι x e r * p.val a := by
  rw [Algebra.smul_def, map_mul, algebraMap_apply]
theorem ext {p q : A.Branch ι x e} (h : ∀ a, p.val a = q.val a) : p = q :=
  Subtype.ext (DFunLike.ext _ _ h)
def map (f : K →+* F) : A.Branch (f.comp ι) (x.map f) e :=
  ⟨⟨(mapHom f).comp p.val.toRingHom, by simp⟩,
    show mapHom f (p.val A.t) = _ by rw [p.t, Line.mapHom_coord]⟩
@[simp] theorem map_apply (f : K →+* F) (a : A) :
    (p.map f).val a = mapHom f (p.val a) := rfl
def expand (d : ℕ+) : A.Branch ι x (d*e) :=
  ⟨⟨(LaurentSeries.expand d).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.expand d (p.val A.t) = _ by rw [p.t, Line.expand_coord]⟩
@[simp] theorem expand_apply (d : ℕ+) (a : A) :
    (p.expand d).val a = LaurentSeries.expand d (p.val a) := rfl
theorem expand_injective (d : ℕ+) :
    Function.Injective (fun p : A.Branch ι x e => p.expand d) := fun _ _ h =>
  ext fun a => LaurentSeries.expand_injective d
    (DFunLike.congr_fun (congrArg Subtype.val h) a)
def rescale (u : Kˣ) (hu : u ^ (e : ℕ) = 1) : A.Branch ι x e :=
  ⟨⟨(LaurentSeries.rescale u).toRingHom.comp p.val.toRingHom, by simp⟩,
    show LaurentSeries.rescale u (p.val A.t) = _ by rw [p.t, Line.rescale_coord _ _ u hu]⟩
@[simp] theorem rescale_apply (u : Kˣ) (hu) (a : A) :
    (p.rescale u hu).val a = LaurentSeries.rescale u (p.val a) := rfl
theorem rescale_bijective (u : Kˣ) (hu) :
    Function.Bijective (fun p : A.Branch ι x e => p.rescale u hu) :=
  (Finite.injective_iff_bijective).mp fun _ _ h =>
    ext fun a => LaurentSeries.rescale_injective u
      (DFunLike.congr_fun (congrArg Subtype.val h) a)
end Branch
theorem splitting_branches_of_injective {I : Type} [Fintype I]
    {b : I → A.Branch ι x e} (hb : Function.Injective b)
    (h : Fintype.card I = A.deg) : A.IsSplitting b :=
  .of_injective (Line.eval₂_coord_ne x e ι L.ne) hb h
namespace Unwinds
variable (h : A.Unwinds ι x e)
include h
theorem splitting_expand (d : ℕ+) :
    A.IsSplitting (fun p : A.Branch ι x e => p.expand d) :=
  splitting_branches_of_injective (Branch.expand_injective d) h
theorem expand (d : ℕ+) : A.Unwinds ι x (d*e) :=
  (h.splitting_expand d).unwinds
theorem of_dvd {d : ℕ+} (hd : e ∣ d) : A.Unwinds ι x d := by
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm]
  exact h.expand c
theorem ext {a b : A} (hab : ∀ p : A.Branch ι x e, p.val a = p.val b) : a = b :=
  h.isSplitting.sol.isChange.injective (L.injective_subst ι x e) (funext hab)
end Unwinds
namespace Change
variable {M : Line F} {B : Cover M}
  {σ : k →+* F} (u : Change σ A B)
  (τ : F →+* K)
def branch (x : Option K) (e : ℕ+) :
    B.Branch τ x e ≃ A.Branch (τ.comp σ) x e :=
  u.fiber (C.comp τ) (Line.coord x e)
@[simp] theorem branch_apply (p : B.Branch τ x e) (a : A) :
    (u.branch τ x e p).val a = p.val (u a) := rfl
@[simp] theorem branch_symm_apply (p : A.Branch (τ.comp σ) x e) (a : A) :
    ((u.branch τ x e).symm p).val (u a) = p.val a := by
  rw [← branch_apply, Equiv.apply_symm_apply]
include u in
theorem unwinds_iff :
    B.Unwinds τ x e ↔ A.Unwinds (τ.comp σ) x e := by
  rw [Unwinds, Unwinds, Fintype.card_congr (u.branch τ x e), u.deg]
end Change
theorem mem_W_iff {a : A} {n : ℤ} :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ (K : Type) [Field K] (ι : k →+* K) (e : ℕ+) (p : A.Branch ι none e),
      HasOrder (p.val a) (-n * e) :=
  ⟨fun h => ⟨h.1, fun K _ ι e p => h.2 K ι e p.val p.property⟩,
   fun h => ⟨h.1, fun K _ ι e p hp => h.2 K ι e ⟨p,hp⟩⟩⟩
end Cover
namespace Initial
variable {I : Type*}
theorem prod_aux (s : Finset I) {r : I → K⸨X⸩} {n : ℤ}
    (hr : ∀ i ∈ s, HasOrder (r i) n) (j : ℕ) :
    let a := (∏ i ∈ s, (X - Polynomial.C (r i))).coeff j
    let d := ((s.card : ℤ)-j)*n
    HasOrder a d ∧ a.coeff d =
      (∏ i ∈ s, (X - Polynomial.C ((r i).coeff n))).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [Polynomial.coeff_one,hasOrder_zero,hasOrder_one]
  | @insert i s hi ih =>
    dsimp only
    have h := hr i (Finset.mem_insert_self ..)
    specialize ih (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, sub_mul, sub_mul (a := (X : K[X])),
      Polynomial.coeff_sub, Polynomial.coeff_sub (R := K), coeff_C_mul, coeff_C_mul,
      Finset.card_insert_of_notMem hi]
    rw [show (((s.card + 1 : ℕ) : ℤ) - j) * n = n + ((s.card : ℤ)-j)*n by push_cast; ring]
    rw [HahnSeries.coeff_sub, h.coeff_mul_add (ih j).1, (ih j).2, sub_left_inj]
    constructor
    · refine HasOrder.sub ?_ (h.mul (ih j).1)
      cases j with
      | zero => simp [hasOrder_zero]
      | succ j =>
        rw [coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).1
    · cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul, coeff_X_mul]; push_cast
        rw [show n + ((s.card : ℤ)- (j+1))*n = ((s.card : ℤ)-j)*n by ring]
        exact (ih j).2
theorem bound_root {P : K⸨X⸩[X]} (hP : P.Monic) {d : ℕ} (hd : P.natDegree = d)
    {n : ℤ} (hc : ∀ i ≤ d, HasOrder (P.coeff (d-i)) ((i : ℤ) * n))
    {r : K⸨X⸩} (hr : P.eval r = 0) :
    HasOrder r n := by
  by_cases hz : r = 0
  · exact hz.symm ▸ hasOrder_zero n
  rw [hasOrder_iff_of_ne_zero hz]
  by_contra! hl
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, hd] at hr
  have h : HasOrder (r ^ d) ((d : ℤ)*r.order+1) := by
    rw [eq_neg_of_add_eq_zero_right hr]
    refine HasOrder.neg (hasOrder_sum fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have h := hc (d-j) (by omega)
    rw [Nat.sub_sub_self hj.le, Int.ofNat_sub hj.le] at h
    refine (h.mul ((hasOrder_order _).pow _)).mono ?_
    have := mul_lt_mul_of_pos_left hl (show 0 < (d : ℤ)-j by omega)
    rw [sub_mul] at this
    omega
  rw [hasOrder_iff_of_ne_zero (pow_ne_zero _ hz), order_pow, nsmul_eq_mul] at h
  omega
end Initial
namespace Cover
variable {L : Line k} {A : Cover L} {ι : k →+* K} {x : Option K} {e : ℕ+}
  {a : A} {n : ℤ}
theorem Unwinds.initial (h : A.Unwinds ι x e)
    (ha : ∀ p : A.Branch ι x e, HasOrder (p.val a) n)
    (i : ℕ) (hi : i ≤ A.deg) :
    let c := L.subst ι x e ((A.charpoly a).coeff (A.deg-i))
    HasOrder c ((i : ℤ) * n) ∧ c.coeff ((i : ℤ) * n) =
      (∏ p : A.Branch ι x e, (X - Polynomial.C ((p.val a).coeff n))).coeff (A.deg-i) := by
  have hf := Initial.prod_aux Finset.univ (fun p _ => ha p) (A.deg-i)
  rw [← h.charpoly, coeff_map, Finset.card_univ, h.card,
    Int.ofNat_sub hi, sub_sub_cancel] at hf
  exact hf
theorem Branch.hasOrder_of_charpoly (p : A.Branch ι x e)
    (hc : ∀ i ≤ A.deg,
      HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n)) :
    HasOrder (p.val a) n := by
  refine Initial.bound_root ((A.monic_charpoly a).map (L.subst ι x e).toRingHom)
    (d := A.deg) ?_ ?_ ?_
  · rw [(A.monic_charpoly a).natDegree_map, natDegree_charpoly]
  · simpa only [coeff_map, Sol.coe_toRingHom] using hc
  · rw [eval_map, ← show (A.res p.val) = L.subst ι x e from
      L.sol_ext (p.t.trans (L.subst_t ..).symm)]
    exact A.eval₂_charpoly p.val a
theorem Unwinds.hasOrder_iff (h : A.Unwinds ι x e) :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) n) ↔
      ∀ i ≤ A.deg,
        HasOrder (L.subst ι x e ((A.charpoly a).coeff (A.deg-i))) ((i : ℤ) * n) :=
  ⟨fun ha i hi => (h.initial ha i hi).1,
   fun hc p => p.hasOrder_of_charpoly hc⟩
theorem Branch.hasOrder_none (p : A.Branch ι none e) (ha : a ∈ A.W n) :
    HasOrder (p.val a) (-n * e) :=
  ((mem_W_iff).mp ha).2 K ι e p
theorem Branch.hasOrder_some {x : K} (p : A.Branch ι (some x) e) (ha : a ∈ A.reg) :
    HasOrder (p.val a) 0 := by
  obtain ⟨f,hf,h⟩ := ha
  let g := (L.subst ι (some x) e).toRingHom.comp (algebraMap k[X] L.R)
  refine Initial.bound_root (hf.map g) rfl ?_ ?_
  · intro i hi
    rw [mul_zero, coeff_map]
    exact L.hasOrder_subst_some ..
  · have hg : g = p.val.toRingHom.comp (algebraMap k[X] A) :=
      DFunLike.ext _ _ fun r => by
        simp [g, p.poly, Line.subst_poly]
    rw [eval_map, hg, ← Sol.coe_toRingHom, ← hom_eval₂, h, map_zero]
theorem reg_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range) :
    a ∈ A.reg := by
  have : A.charpoly a ∈ lifts (algebraMap k[X] L.R) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    by_cases hj : j ≤ A.deg
    · rw [← Nat.sub_sub_self hj]
      exact hc _ (Nat.sub_le ..)
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj)]
      exact ⟨0,map_zero _⟩
  obtain ⟨f,hf⟩ := this
  change f.map _ = _ at hf
  refine ⟨f, L.injective.monic_map_iff.mpr ?_, ?_⟩
  · rw [hf]
    exact A.monic_charpoly a
  · rw [← aeval_def, ← aeval_map_algebraMap L.R, hf]
    exact A.aeval_charpoly a
theorem mem_W_of_charpoly
    (hc : ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n)) :
    a ∈ A.W n := by
  refine mem_W_iff.mpr ⟨reg_of_charpoly (fun i hi => ⟨_,L.algebraMap_poly (hc i hi)⟩), ?_⟩
  intro K _ ι e p
  refine p.hasOrder_of_charpoly fun i hi => ?_
  rw [← mul_assoc, mul_neg]
  exact L.hasOrder_subst_none _ _ (hc i hi)
theorem charpoly_reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  intro i hi
  refine L.polynomial_of_subst ι hd fun y hy => ?_
  obtain ⟨e,he,h⟩ := h y hy
  exact ⟨e, by simpa using he.hasOrder_iff.mp h i hi⟩
theorem reg_of_branch
    (hd : (L.d.map ι).Splits)
    (h : ∀ y, L.d.eval₂ ι y = 0 → ∃ e, A.Unwinds ι (some y) e ∧
      ∀ p : A.Branch ι (some y) e, HasOrder (p.val a) 0) :
    a ∈ A.reg :=
  reg_of_charpoly (charpoly_reg_of_branch hd h)
variable [CharZero k]
theorem reg_iff_charpoly :
    a ∈ A.reg ↔
      ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ (algebraMap k[X] L.R).range := by
  refine ⟨fun ha => ?_, reg_of_charpoly⟩
  let ι := algebraMap k (AlgebraicClosure k)
  refine charpoly_reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y _ => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  exact ⟨e,he,fun p => p.hasOrder_some ha⟩
theorem algebraMap_chi (ha : a ∈ A.reg) (i : ℕ) :
    algebraMap k[X] L.R (A.chi a i) = (A.charpoly a).coeff (A.deg-i) := by
  obtain ⟨f,hf⟩ := reg_iff_charpoly.mp ha (min i A.deg) (min_le_right ..)
  rw [show A.deg - min i A.deg = A.deg - i by omega] at hf
  rw [chi, ← hf, Line.poly_algebraMap]
theorem Unwinds.bdd (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e)) :
    ∀ i ≤ A.deg, (A.charpoly a).coeff (A.deg-i) ∈ L.Bdd (i*n) := by
  intro i hi
  rw [← algebraMap_chi ha, ← L.hasOrder_subst_none_iff ι e, algebraMap_chi ha]
  rw [← mul_neg, mul_assoc]
  exact h.hasOrder_iff.mp hp i hi
theorem Unwinds.mem_W_iff (h : A.Unwinds ι none e) :
    a ∈ A.W n ↔ a ∈ A.reg ∧
      ∀ p : A.Branch ι none e, HasOrder (p.val a) (-n * e) :=
  ⟨fun ha => ⟨ha.1, fun p => p.hasOrder_none ha⟩,
   fun ha => mem_W_of_charpoly <| h.bdd ha.1 ha.2⟩
omit [CharZero k] in
@[simp] theorem chi_zero_index (a : A) : A.chi a 0 = 1 := by
  rw [chi, Nat.sub_zero, ← natDegree_charpoly A a, (A.monic_charpoly a).coeff_natDegree]
  simpa using L.poly_algebraMap 1
theorem Unwinds.zero (h : A.Unwinds ι none e) (ha : a ∈ A.reg)
    (hp : ∀ p : A.Branch ι none e, HasOrder (p.val a) 1) :
    a = 0 := by
  refine h.ext fun p => ?_
  rw [map_zero]
  refine eq_zero_of_forall_hasOrder fun n => p.hasOrder_of_charpoly fun i hi => ?_
  have h' := h.hasOrder_iff.mp hp i hi
  rcases i.eq_zero_or_pos with rfl | hi'
  · simpa using h'
  rw [← algebraMap_chi ha] at h' ⊢
  by_cases h₀ : A.chi a i = 0
  · simp [h₀, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero (mt (L.subst_poly_eq_zero ..).mp h₀),
    Line.order_subst_none, neg_mul] at h'
  have := show 0 ≤ ((A.chi a i).natDegree : ℤ)*e by positivity
  omega
theorem W_neg (A : Cover L) (hn : n < 0) :
    A.W n = ⊥ := by
  obtain ⟨e,h⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  exact le_bot_iff.mp fun a ha =>
    h.zero ha.1 fun p => (p.hasOrder_none ha).mono
      (Int.add_one_le_iff.mpr (mul_pos (by omega) (by positivity)))
theorem reg_iff_exists_W :
    a ∈ A.reg ↔ ∃ n : ℕ, a ∈ A.W n := by
  refine ⟨fun ha => ?_, by rintro ⟨n,hn⟩; exact hn.1⟩
  let ι := algebraMap k (AlgebraicClosure k)
  obtain ⟨e,h⟩ := A.exists_unwinds ι none
  obtain ⟨n,hn⟩ := exists_forall_hasOrder (fun p : A.Branch ι none e => p.val a)
  exact ⟨(-n).toNat, h.mem_W_iff.mpr ⟨ha, fun p => (hn p).mono (by
    rw [neg_mul, neg_le]
    exact le_trans (Int.self_le_toNat _)
      (le_mul_of_one_le_right (by positivity) (by have := e.pos; omega)))⟩⟩
omit [CharZero k] in
theorem exists_d_pow_smul_reg (a : A) :
    ∃ n : ℕ, L.d^n • a ∈ A.reg := by
  have h := Algebra.IsIntegral.isIntegral (R := L.R) a
  obtain ⟨⟨_,n,rfl⟩,ha⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers L.d) a h
  exact ⟨n,ha⟩
namespace Change
variable {M : Line K} {B : Cover M}
  (u : Change ι A B)
theorem reg_iff :
    u a ∈ B.reg ↔ a ∈ A.reg := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  constructor
  · intro ha
    refine reg_of_branch (ι := τ.comp ι) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := A.exists_unwinds (τ.comp ι) (some y)
    refine ⟨e,h,fun p => ?_⟩
    rw [← u.branch_symm_apply]
    exact Branch.hasOrder_some _ ha
  · intro ha
    refine reg_of_branch (ι := τ) (IsAlgClosed.splits _) fun y _ => ?_
    obtain ⟨e,h⟩ := B.exists_unwinds τ (some y)
    exact ⟨e,h,fun p => (u.branch τ _ _ p).hasOrder_some ha⟩
theorem W_iff :
    u a ∈ B.W n ↔ a ∈ A.W n := by
  have : CharZero K := charZero_of_injective_ringHom ι.injective
  let τ := algebraMap K (AlgebraicClosure K)
  obtain ⟨e,h⟩ := B.exists_unwinds τ none
  rw [h.mem_W_iff, ((u.unwinds_iff τ).mp h).mem_W_iff, u.reg_iff,
    ← (u.branch τ none e).forall_congr_right]
  rfl
end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
open scoped TensorProduct in
private theorem z7TensorInd335 {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct
universe u v w
variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x
namespace IsBC
variable {σ : R →+* S} {f : M → N}
section Algebra
variable [alg : Algebra R S]
theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩
def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (h.exists_equiv rfl).choose
theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x :=
  (h.exists_equiv rfl).choose_spec x
@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := by
  rw [← h.equiv_apply, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
variable [Module R N] [IsScalarTower R S N]
theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f :=
  IsBaseChange.of_equiv _ h.equiv_apply
theorem _root_.IsBaseChange.isBC {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))
end Algebra
protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]
protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl
def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul
@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R S) f := h
  obtain ⟨z, rfl⟩ := h'.equiv.surjective y
  induction z using z7TensorInd335 with
  | tmul s x => rw [equiv_tmul]; exact smul s x
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh
theorem ext {P : Type*} [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (h : IsBC σ f) {u v : N →ₛₗ[τ] P}
    (hEq : ∀ x, u (f x) = v (f x)) : u = v := by
  ext y
  induction y using h.induction with
  | smul => rw [u.map_smulₛₗ, v.map_smulₛₗ, hEq]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]
section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]
theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let f' : M →ₗ[R] N := ⟨⟨f, h.map_add⟩, h.map_smul⟩
  let g' : M →ₗ[R] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  have bc : IsBaseChange S f' := isBaseChange (f := f') h
  exact ⟨bc.lift g', bc.lift_eq g'⟩
def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (h.exists_lift g).choose
@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x :=
  (h.exists_lift g).choose_spec x
end Lift
section LiftSemi
variable {P : Type*} [AddCommMonoid P] [Module T P]
theorem exists_liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ u : N →ₛₗ[τ] P, ∀ x, u (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  obtain ⟨u, hu⟩ := h.exists_lift g'
  exact ⟨⟨⟨u, map_add u⟩, u.map_smulₛₗ⟩, hu⟩
def liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) : N →ₛₗ[τ] P :=
  (h.exists_liftₛₗ τ g).choose
@[simp] theorem liftₛₗ_apply (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x : M) :
    h.liftₛₗ τ g (f x) = g x :=
  (h.exists_liftₛₗ τ g).choose_spec x
end LiftSemi
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let f' : M →ₗ[R] N := ⟨⟨f, map_add f⟩, f.map_smulₛₗ⟩
  change IsBC (algebraMap R S) f'
  apply IsBaseChange.isBC
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩
section Comp
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {τ : S →+* T}
theorem comp {g : N → P} (hg : IsBC τ g) (hf : IsBC σ f) :
    IsBC (τ.comp σ) (fun x => g (f x)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  let F : M →ₛₗ[τ.comp σ] P := hg.linearMap.comp hf.linearMap
  apply of_lift_unique F
  intro Q _ _ k
  obtain ⟨a, ha⟩ := hf.exists_liftₛₗ τ k
  obtain ⟨b, hb⟩ := hg.exists_lift a
  refine ⟨b, fun x => (hb (f x)).trans (ha x), fun c hc => ?_⟩
  refine hg.ext fun y => ?_
  have eq : c.comp hg.linearMap = a := hf.ext fun x => (hc x).trans (ha x).symm
  exact (DFunLike.congr_fun eq y).trans (hb y).symm
theorem of_comp (hf : IsBC σ f) (g : N →ₛₗ[τ] P)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC τ g := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  apply of_lift_unique
  intro Q _ _ k
  obtain ⟨a, ha⟩ := h.exists_lift (k.comp hf.linearMap)
  have e : a.comp g = k := hf.ext ha
  refine ⟨a, DFunLike.congr_fun e, fun b hb => ?_⟩
  exact h.ext fun x => (hb (f x)).trans (ha x).symm
theorem comp_iff (hf : IsBC σ f) (g : N →ₛₗ[τ] P) :
    IsBC (τ.comp σ) (fun x => g (f x)) ↔ IsBC τ g :=
  ⟨of_comp hf g, fun h => h.comp hf⟩
end Comp
theorem surjective (h : IsBC σ f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using h.induction with
  | smul s x => obtain ⟨r, rfl⟩ := hσ s; exact ⟨_, h.map_smul r x⟩
  | add _ _ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨_, h.map_add x y⟩
theorem bijective (h : IsBC σ f) (hσ : Function.Bijective σ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective σ hσ
  let τ := e.symm.toRingHom
  let g : M →ₛₗ[τ.comp σ] M := ⟨⟨id, fun _ _ => rfl⟩, fun r x =>
    congrArg (· • x) (e.symm_apply_apply r).symm⟩
  obtain ⟨u, hu⟩ := h.exists_liftₛₗ τ g
  have hu' : Function.LeftInverse u f := hu
  exact ⟨hu'.injective, h.surjective hσ.2⟩
theorem of_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsBC σ f := by
  apply of_lift_unique
  intro P _ _ g
  let e := Equiv.ofBijective f hf
  let u : N → P := fun y => g (e.symm y)
  have hu (x : M) : u (f x) = g x := congrArg g (e.symm_apply_apply x)
  let U : N →ₗ[S] P := {
    toFun := u
    map_add' := by
      rintro x y
      obtain ⟨x, rfl⟩ := hf.2 x
      obtain ⟨y, rfl⟩ := hf.2 y
      rw [← map_add, hu, hu, hu, map_add]
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hσ s
      obtain ⟨x, rfl⟩ := hf.2 y
      change u (σ r • f x) = σ r • u (f x)
      rw [← f.map_smulₛₗ, hu, hu, g.map_smulₛₗ]
  }
  refine ⟨U, hu, fun v hv => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact (hv x).trans (hu x).symm
theorem iff_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Bijective σ) :
    IsBC σ f ↔ Function.Bijective f :=
  ⟨fun h => h.bijective hσ, of_bijective f hσ.2⟩
theorem iff_bijective_id {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P) :
    IsBC (RingHom.id R) f ↔ Function.Bijective f :=
  iff_bijective _ Function.bijective_id
theorem iff_lift_bijective {P : Type*} [AddCommMonoid P] [Module S P]
    (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    IsBC σ g ↔ Function.Bijective (h.lift g) := by
  rw [← iff_bijective_id, ← h.comp_iff]
  simp
section LiftEquiv
variable {P : Type*} [AddCommMonoid P] [Module S P] {g : M → P}
def liftEquiv (h : IsBC σ f) (h' : IsBC σ g) : N ≃ₗ[S] P :=
  LinearEquiv.ofBijective _ ((h.iff_lift_bijective h'.linearMap).mp h')
@[simp] theorem liftEquiv_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    h.liftEquiv h' (f x) = g x :=
  h.lift_apply _ _
@[simp] theorem liftEquiv_symm_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    (h.liftEquiv h').symm (g x) = f x := by
  rw [← h.liftEquiv_apply h' x, LinearEquiv.symm_apply_apply]
end LiftEquiv
end IsBC
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace Submodule
variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {σ : R →+* S} {τ : S →+* T}
def spanMap (f : M →ₛₗ[σ] N) (p : Submodule R M) : Submodule S N :=
  span S (f '' p)
lemma mem_spanMap_of_mem (f : M →ₛₗ[σ] N) {p : Submodule R M} {x} (hx : x ∈ p) :
    f x ∈ p.spanMap f :=
  subset_span ⟨x, hx, rfl⟩
lemma spanMap_le_iff_le_comap {f : M →ₛₗ[σ] N} {p : Submodule R M} {q : Submodule S N} :
    p.spanMap f ≤ q ↔ p ≤ q.comap f :=
  span_le.trans Set.image_subset_iff
lemma gc_spanMap_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (spanMap f) (comap f) :=
  fun _ _ => spanMap_le_iff_le_comap
variable (f : M →ₛₗ[σ] N)
@[simp]
lemma spanMap_bot : spanMap f ⊥ = ⊥ :=
  (gc_spanMap_comap f).l_bot
lemma spanMap_span (s : Set M) :
    (span R s).spanMap f = span S (f '' s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, span_le, span_le, Set.image_subset_iff]; rfl
variable {f}
end Submodule
namespace OAI.NumberTheory.Transcendence.IsBC
open Function Submodule
open scoped TensorProduct
section
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M →ₛₗ[σ] N}
variable [Algebra R S] {f : M → N}
def extract (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) : N →+ M :=
  let g := (TensorProduct.lid R M).toLinearMap.comp (l.rTensor M)
  g.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom
lemma extract_smul_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (s : S) (x : M) :
    h.extract l (s • f x) = l s • x := by
  change (TensorProduct.lid R M) ((l.rTensor M) (h.equiv.symm (s • f x))) = _
  rw [← h.equiv_tmul, LinearEquiv.symm_apply_apply]
  rfl
lemma extract_apply_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (x : M) :
    h.extract l (f x) = l 1 • x := by
  simpa only [one_smul] using h.extract_smul_apply l 1 x
variable {f : M →ₛₗ[algebraMap R S] N}
lemma extract_mem (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} (hy : y ∈ p.spanMap f)
    (l : S →ₗ[R] R) :
    h.extract l y ∈ p := by
  suffices ∀ s : S, h.extract l (s • y) ∈ p from (one_smul S y ▸ this 1)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    intro s
    rw [extract_smul_apply]
    exact p.smul_mem _ hx
  | zero => simp
  | add _ _ _ _ ih jh =>
    intro s
    rw [smul_add, _root_.map_add]
    exact p.add_mem (ih s) (jh s)
  | smul _ _ _ ih =>
    intro s
    rw [smul_smul]
    exact ih _
end
section
variable {K L : Type*} [Field K] [Field L]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {N : Type*} [AddCommGroup N] [Module L N]
variable {σ : K →+* L} {f : M →ₛₗ[σ] N}
lemma apply_mem_spanMap_iff (h : IsBC σ f) {p : Submodule K M} {x : M} :
    f x ∈ p.spanMap f ↔ x ∈ p := by
  refine ⟨fun hx => ?_, mem_spanMap_of_mem f⟩
  let := σ.toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have ex := h.extract_mem hx l
  rwa [extract_apply_apply, hl, one_smul] at ex
variable {M' : Type*} [AddCommGroup M'] [Module K M']
variable {N' : Type*} [AddCommGroup N'] [Module L N']
variable {g : M' →ₛₗ[σ] N'}
variable {a : M →ₗ[K] M'} {a' : N →ₗ[L] N'}
lemma apply_mem_span_image_iff {f : M → N} (h : IsBC σ f) {x} {s : Set M} :
    f x ∈ Submodule.span L (f '' s) ↔ x ∈ Submodule.span K s := by
  rw [show f = (h.linearMap : M → N) from rfl, ← spanMap_span]
  exact (show IsBC σ h.linearMap from h).apply_mem_spanMap_iff
end
end OAI.NumberTheory.Transcendence.IsBC
end
end
end
section
section
noncomputable section
universe u v w
open Set Function Cardinal
namespace IntermediateField
variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']
def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F
section
variable (K s)
theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]
@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]
@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]
@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]
end
section
variable {I J : Type*} {a : I → E} {b : J → E}
variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')
theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j
theorem _root_.AlgebraicIndependent.mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h
end
def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F
theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff
theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩
theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E
theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩
@[simp] theorem acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)
theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2
instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K
theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this
section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA
end
section
variable {ι : Type*} {a : ι → E}
end
open AlgebraicIndependent
def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))
variable {I : Type u} {a : I → E}
theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff
theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]
theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure
theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    #I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)
theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg
theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)
theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]
theorem relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h
theorem relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))
@[simp] theorem relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)
@[simp] theorem relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)
theorem relDegree_anti (h : K ≤ L.acl) : L.relDegree M ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)
@[simp] theorem acl_relDegree (K L : IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)
theorem relDegree_eq_zero : K.relDegree L = 0 ↔ L ≤ K.acl := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl
@[simp] theorem relDegree_self (K : IntermediateField F E) : K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl
theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩
end IntermediateField
end
end
end
section
section
noncomputable section
open Function Set IntermediateField Cardinal
universe u v
namespace OAI.NumberTheory.Transcendence.Fields
variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}
theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..
theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)
theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩
theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩
private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩
theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl
theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩
variable (F)
theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y
variable {F}
end OAI.NumberTheory.Transcendence.Fields
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
  {a : A} {n : ℤ}
open LaurentSeries
lemma cancel_order {K : Type} [Field K] {s t : K⸨X⸩} (hs : s ≠ 0)
    {n m : ℤ} (h : HasOrder (s*t) n) (h' : s.order + m ≤ n) :
    HasOrder t m := by
  by_cases ht : t = 0
  · simp [ht, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero ht]
  rw [hasOrder_iff_of_ne_zero (mul_ne_zero hs ht), HahnSeries.order_mul hs ht] at h
  exact le_of_add_le_add_left (h'.trans h)
theorem reg_of_smul {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d)
    (ha : f • a ∈ A.reg) : a ∈ A.reg := by
  let ι := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,h⟩ := A.exists_unwinds ι (some y)
  refine ⟨e,h,fun p => ?_⟩
  have hz : f.eval₂ ι y ≠ 0 := by
    have hh : IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y) := hf.map (eval₂RingHom ι y)
    rw [hy, isCoprime_zero_right] at hh
    exact hh.ne_zero
  have ho := p.hasOrder_some ha
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at ho
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp hne) ho ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero (by simpa [IsRoot, eval_map] using hz)]
  simp
omit [CharZero k] in
theorem smul_W_iff {f : k[X]} (hf : f ≠ 0) (ha : a ∈ A.reg) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  constructor
  · intro h
    refine mem_W_iff.mpr ⟨ha, fun K _ ι e p => ?_⟩
    have ho := p.hasOrder_none h
    rw [Branch.smul] at ho
    exact cancel_order (mt (L.subst_poly_eq_zero ..).mp hf) ho
      (by rw [Line.order_subst_none]; exact le_of_eq (by ring))
  · intro h
    simpa using smul_mem_W ((L.algebraMap_mem_Bdd (p := f)).mpr (fun _ => le_rfl)) h
theorem smul_coprime_W_iff {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) :=
  ⟨fun h => (smul_W_iff hne (reg_of_smul hne hf h.1)).mp h,
   fun h => (smul_W_iff hne h.1).mpr h⟩
theorem X_sub_C_W_iff {x : k} (hx : L.d.eval x ≠ 0) :
    (X - C x) • a ∈ A.W n ↔ a ∈ A.W (n-1) := by
  rw [smul_coprime_W_iff (X_sub_C_ne_zero _)
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
    natDegree_X_sub_C, Int.ofNat_one]
variable {I : Type}
section
variable (b : Basis I L.R A) (wt : I → ℕ)
  (hb : ∀ i, b i ∈ A.W (wt i))
  (h : ∀ n (a : A), a ∈ A.W n → ∀ i, b.repr a i ∈ L.Bdd (n-wt i))
def Frame.ofBasis : A.Frame I where
  toBasis := b
  wt := wt
  mem_reg_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a
    constructor
    · intro ha i
      obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
      exact ⟨_,L.algebraMap_poly (h _ a hn i)⟩
    · intro ha
      rw [← b.sum_repr a]
      refine A.reg.sum_mem fun i _ => ?_
      obtain ⟨p,hp⟩ := ha i
      rw [← hp, IsScalarTower.algebraMap_smul]
      exact A.reg.smul_mem (hb i).1 _
  mem_W_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a n
    refine ⟨h _ _, fun ha => ?_⟩
    rw [← b.sum_repr a]
    exact (A.W n).sum_mem fun i _ => by simpa using smul_mem_W (ha i) (hb i)
@[simp] theorem Frame.ofBasis_toBasis : (Frame.ofBasis b wt hb h).toBasis = b := rfl
@[simp] theorem Frame.ofBasis_wt : (Frame.ofBasis b wt hb h).wt = wt := rfl
end
variable [Fintype I]
theorem frame_of_generation (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ n (a : A), a ∈ A.W n →
      ∃ c : I → L.R, (∀ i, c i ∈ L.Bdd (n-wt i)) ∧ ∑ i, c i • g i = a) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  have hs : ⊤ ≤ Submodule.span L.R (Set.range g) := by
    intro a _
    obtain ⟨m,ha⟩ := exists_d_pow_smul_reg a
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
    obtain ⟨c,_,hc⟩ := h _ _ hn
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, _root_.map_pow] at hc
    rw [← Submodule.smul_mem_iff_of_isUnit _ (L.d_unit.pow m), ← hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := basisOfTopLeSpanOfCardEqFinrank g hs hcard
  have hb : ⇑b = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  rw [← hb] at hg h ⊢
  refine ⟨Frame.ofBasis b wt hg ?_, fun _ => rfl, rfl⟩
  intro n a ha i
  obtain ⟨c,hc,rfl⟩ := h n a ha
  classical
  simpa [Finsupp.single_apply] using hc i
theorem frame_of_specialization {x : k} (hx : L.d.eval x ≠ 0)
    (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ (n : ℕ) (a : A), a ∈ A.W n →
      ∃ c : I → k, (∀ i, n < wt i → c i = 0) ∧
        ∃ b : A, a - ∑ i, c i • g i = (X - C x) • b) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  refine frame_of_generation g wt hcard hg ?_
  intro n
  induction n using (measure (fun n : ℤ => (n+1).toNat)).wf.induction with
  | h n ih =>
    intro a ha
    rcases lt_or_ge n 0 with hn|hn
    · rw [A.W_neg hn, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
    lift n to ℕ using hn
    obtain ⟨c,hc,b,hb⟩ := h n a ha
    have hb' : b ∈ A.W ((n:ℤ)-1) := by
      rw [← X_sub_C_W_iff hx, ← hb]
      refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
      rcases le_or_gt (wt i) n with hi|hi
      · exact (A.W n).smul_mem _ (A.W_mono (Int.ofNat_le.mpr hi) (hg i))
      · simp [hc i hi]
    have lt : ((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat := by omega
    obtain ⟨d,hd,hd'⟩ := ih ((n:ℤ)-1) lt b hb'
    refine ⟨fun i => algebraMap k[X] L.R (X-C x) * d i + algebraMap k L.R (c i), fun i => ?_, ?_⟩
    · apply Submodule.add_mem
      · have hf : algebraMap k[X] L.R (X-C x) ∈ L.Bdd 1 := by simp [-map_sub]
        convert L.mul_mem_Bdd hf (hd i) using 2
        omega
      · rcases le_or_gt (wt i) n with hi|hi
        · rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq]
          simp [hi]
        · simp [hc i hi]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, IsScalarTower.algebraMap_smul]
      rw [← Finset.smul_sum, hd', ← hb, sub_add_cancel]
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype I]
theorem exists_basis_weighted (s : ℕ → Set V)
    (hs : Submodule.span k (⋃ n, s n) = ⊤)
    (hI : Fintype.card I = finrank k V) :
    ∃ (b : Basis I k V) (w : I → ℕ), (∀ i, b i ∈ s (w i)) ∧
      ∀ n, ∀ x ∈ s n, ∀ i, n < w i → b.repr x i = 0 := by
  classical
  have hex : ∃ N, ∃ (b : Basis I k V) (w : I → ℕ),
      (∀ i, b i ∈ s (w i)) ∧ ∑ i, w i = N := by
    obtain ⟨t,ht,hsp,hli⟩ := exists_linearIndependent k (⋃ n, s n)
    let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite t
    let e : I ≃ t := Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
    choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
    exact ⟨_,b.reindex e.symm,w, by simpa [b], rfl⟩
  obtain ⟨b,w,hb,hw⟩ := Nat.find_spec hex
  refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
  by_contra hne
  have : Nonempty I := ⟨i⟩
  have hli := b.linearIndependent.update i x
    ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hne, by simp⟩
  have hlt : ∑ j, Function.update w i n j < ∑ j, w j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa⟩
    by_cases hj : j = i
    · simpa [hj] using hi.le
    · simp [hj]
  rw [hw] at hlt
  refine Nat.find_min hex hlt ⟨Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank hI).ge, Function.update w i n, fun j => ?_, rfl⟩
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hb j
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
namespace Eval
variable {x : k} (hx : L.d.eval x ≠ 0)
def point : Sol (RingHom.id k) L.R :=
  L.eval _ _ hx.isUnit
theorem point_poly (f : k[X]) :
    point hx (algebraMap k[X] L.R f) = f.eval x := by
  erw [point, Line.sol_poly, Line.eval_t]
  rfl
theorem dvd_of_point {r : L.R} (h : point hx r = 0) :
    algebraMap k[X] L.R (X - C x) ∣ r := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  have hd : X - C x ∣ f :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, ← point_poly hx, ← hf, _root_.map_mul, h, zero_mul])
  rw [← (L.d_unit.pow n).dvd_mul_right, hf]
  exact _root_.map_dvd _ hd
def eval : A →ₗ[k] (Fin A.deg → k) where
  toFun a i := point hx (A.basis.repr a i)
  map_add' a b := funext fun i => by simp
  map_smul' r a := funext fun i => by
    simp only [← IsScalarTower.algebraMap_smul (R := k) L.R r a, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    simp
theorem eval_poly_smul (f : k[X]) (a : A) :
    eval A hx (f • a) = f.eval x • eval A hx a := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  funext i
  change point hx (A.basis.repr (_ • a) i) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.map_mul, point_poly]
  rfl
theorem surj : Function.Surjective (eval A hx) := by
  intro v
  exact ⟨∑ i, algebraMap k L.R (v i) • A.basis i, funext fun j => by
    change point hx (A.basis.repr (∑ i, algebraMap k L.R (v i) • A.basis i) j) = _
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp [Finsupp.single_apply, apply_ite (point hx)]⟩
theorem kernel {a : A} (h : eval A hx a = 0) :
    ∃ b : A, a = (X - C x) • b := by
  choose r hr using fun i => dvd_of_point hx (r := A.basis.repr a i) (congrFun h i)
  exact ⟨∑ i, r i • A.basis i, by
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Finset.smul_sum]
    simp_rw [← mul_smul, ← hr]
    rw [Basis.sum_repr]⟩
variable [CharZero k]
theorem exists_lift (v : Fin A.deg → k) :
    ∃ n : ℕ, ∃ a ∈ A.W n, eval A hx a = v := by
  obtain ⟨a,ha⟩ := surj A hx v
  obtain ⟨m,hm⟩ := exists_d_pow_smul_reg a
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hm
  exact ⟨n,_, (A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn, by
    rw [map_smul, eval_poly_smul, ha, eval_pow, inv_smul_smul₀ (pow_ne_zero _ hx)]⟩
end Eval
variable [CharZero k]
theorem exists_frame_mem (s : ℕ → Set A)
    (hs : ∀ n : ℕ, Submodule.span k (s n) = A.W n) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, F i ∈ s (F.wt i) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n, E '' s n) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨n,a,ha,rfl⟩ := Eval.exists_lift A hx v
    apply Submodule.span_mono (Set.subset_iUnion _ n)
    rw [← Submodule.map_span, hs]
    exact ⟨a,ha,rfl⟩
  obtain ⟨b,w,hb,hmin⟩ := exists_basis_weighted (I := Fin A.deg) _ hall (by simp)
  choose g hg hg' using hb
  have hw (i) : g i ∈ A.W (w i) := by
    rw [← hs]
    exact Submodule.subset_span (hg i)
  obtain ⟨F,hF,hwt⟩ := frame_of_specialization hx g w (by simp) hw (by
    intro n a ha
    refine ⟨b.repr (E a), fun i hi => ?_, Eval.kernel A hx ?_⟩
    · have hk : A.W n ≤ LinearMap.ker (b.coord i ∘ₗ E) := by
        rw [← hs, Submodule.span_le]
        exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
      exact hk ha
    · change E _ = _
      simp [hg'])
  exact ⟨F,by simpa only [hF,hwt]⟩
theorem exists_frame : Nonempty (A.Frame (Fin A.deg)) :=
  (A.exists_frame_mem (fun n => A.W n) (by simp)).nonempty
def frame : A.Frame (Fin A.deg) := A.exists_frame.some
theorem finite_W (n : ℤ) : Module.Finite k (A.W n) :=
  A.frame.finite_W n
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}
theorem exists_basis_pivot (f : I → Dual K V)
    (h : ∀ x : V, (∀ i, f i x = 0) → x = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → I),
      ∀ x j, b.repr x j = f (p j) x := by
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨d,w,hd,-⟩ := exists_basis_weighted (k := K) (I := Fin (finrank K V))
    (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
  choose p hp using hd
  refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hp]
  rfl
theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  obtain ⟨b,p,hp⟩ := exists_basis_pivot f h
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩ s i
  obtain ⟨y,hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y, ← hy, ← hp]
    simp [Finsupp.single_apply]
  rw [hy,this]
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence
open scoped TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {f : A →+* B}
theorem IsChange.isBC (h : IsChange σ f) : IsBC σ f := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}
theorem Line.Change.of_factor
    (u : Change σ L M) (v : Change τ L N)
    (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ M N :=
  ⟨by rw [u.d, Polynomial.map_map, h, v.d]⟩
namespace Cover.Change
variable {A : Cover L} {B : Cover M} {D : Cover N}
  (u : Change σ A B)
def ofFactor (v : Change τ A D) (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ B D :=
  let g := B.changeTo (u.line.of_factor v.line ρ h)
  (ofEquiv (((g.comp u).ofEq h).compare v)).comp g
@[simp] theorem ofFactor_apply (v : Change τ A D) (ρ : K →+* E) (h) (a : A) :
    u.ofFactor v ρ h (u a) = v a :=
  compare_apply ..
def kBasis {I : Type*} (b : Basis I k A) : Basis I K B := u.isChange.basis b
@[simp] theorem kBasis_apply {I : Type*} (b : Basis I k A) (i : I) :
    u.kBasis b i = u (b i) := u.isChange.basis_apply ..
theorem kBasis_repr {I : Type*} (b : Basis I k A) (a : A) (i : I) :
    (u.kBasis b).repr (u a) i = σ (b.repr a i) := u.isChange.basis_repr ..
theorem ofFactor_repr {I : Type*} (b : Basis I k A)
    (v : Change τ A D) (ρ : K →+* E) (h) (z : B) (i : I) :
    (v.kBasis b).repr (u.ofFactor v ρ h z) i = ρ ((u.kBasis b).repr z i) := by
  have he : (u.ofFactor v ρ h).kBasis (u.kBasis b) = v.kBasis b :=
    DFunLike.ext _ _ (by simp)
  rw [← he, kBasis_repr]
theorem mem_range_iff {I : Type*} (b : Basis I k A) (z : B) :
    z ∈ Set.range u ↔ ∀ i, (u.kBasis b).repr z i ∈ Set.range σ := by
  constructor
  · rintro ⟨a,rfl⟩ i; exact ⟨_,(u.kBasis_repr b a i).symm⟩
  · intro h
    choose c hc using h
    let d := (u.kBasis b).repr z
    refine ⟨∑ i ∈ d.support, c i • b i, ?_⟩
    simp only [map_sum, u.smul, hc, ← u.kBasis_apply]
    exact (u.kBasis b).linearCombination_repr z
variable [CharZero k] (n : ℤ)
theorem span_W_of_closed [IsAlgClosed K] :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let := σ.toAlgebra
  have := charZero_of_injective_ringHom σ.injective
  have := B.finite_W n
  let b := Basis.ofVectorSpace k A
  let c := u.kBasis b
  let g (s : K ≃ₐ[k] K) : K →+* K := s.toAlgHom.toRingHom
  let f := fun i => (c.coord i) ∘ₗ (B.W n).subtype
  have h := span_fixed_coordinates g f (fun x hx =>
    Subtype.ext (c.repr.injective (by ext i; simpa [f] using hx i))) (by
      intro s x
      let v := u.ofFactor u (g s) (DFunLike.ext _ _ s.commutes)
      exact ⟨⟨v x.val, v.W_iff.mpr x.property⟩, fun i => (u.ofFactor_repr ..).symm⟩)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact u.W_iff.mpr hx
  rw [← Submodule.map_subtype_top (B.W n), ← h, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := (u.mem_range_iff b x).mpr
    fun i => (Fields.fixed_iff k _).mp fun s => hx s i
  exact ⟨a, u.W_iff.mp (ha.symm ▸ x.property), ha⟩
omit [CharZero k] in
theorem isBC : IsBC σ u := u.isChange.isBC
theorem span_W :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let v := B.change (algebraMap K (AlgebraicClosure K))
  have := charZero_of_injective_ringHom σ.injective
  ext b
  rw [← v.isBC.apply_mem_span_image_iff, ← Set.image_comp]
  change _ ∈ Submodule.span _ ((v.comp u) '' _) ↔ _
  rw [(v.comp u).span_W_of_closed, v.W_iff]
def WMap : A.W n →ₛₗ[σ] B.W n :=
  u.isBC.linearMap.restrict fun _ h => u.W_iff.mpr h
@[simp] theorem WMap_apply (a : A.W n) : (u.WMap n a : B) = u a := rfl
def frame {I : Type} (F : A.Frame I) : B.Frame I :=
  haveI := charZero_of_injective_ringHom σ.injective
  .ofBasis (u.basis F.toBasis) F.wt
    (fun i => by rw [u.basis_apply, u.W_iff]; exact F.mem_W _)
    (by
      intro m z hz i
      rw [← u.span_W m] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,ha,rfl⟩ := hx
        rw [u.basis_repr]
        obtain ⟨p,hp,he⟩ := L.mem_Bdd.mp (F.mem_W_iff.mp ha i)
        rw [← he, u.line.hom_poly, M.algebraMap_mem_Bdd, natDegree_map]
        exact fun h => hp fun hz => h (by simp [hz])
      | zero => simp
      | add => simp only [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ ‹_› ‹_›
      | smul c x _ ih =>
        rw [← IsScalarTower.algebraMap_smul M.R c x, map_smul, Finsupp.smul_apply,
          IsScalarTower.algebraMap_smul]
        exact Submodule.smul_mem _ _ ih)
variable {I : Type} (F : A.Frame I)
@[simp] theorem frame_toBasis : (u.frame F).toBasis = u.basis F.toBasis := rfl
@[simp] theorem frame_apply (i : I) : u.frame F i = u (F i) := u.basis_apply ..
@[simp] theorem frame_wt : (u.frame F).wt = F.wt := rfl
theorem WBasis_frame (s : F.WIdx n) :
    (u.frame F).WBasis n s = u.WMap n (F.WBasis n s) := by
  apply Subtype.ext
  erw [Frame.WBasis_apply, WMap_apply, Frame.WBasis_apply]
  simp
include u in
theorem finrank_W :
    finrank K (B.W n) = finrank k (A.W n) := by
  rw [(u.frame A.frame).finrank_W, A.frame.finrank_W, frame_wt]
def regHom : A.reg →+* B.reg where
  toFun a := ⟨u a,u.reg_iff.mpr a.2⟩
  map_zero' := Subtype.ext (map_zero u)
  map_one' := Subtype.ext (map_one u)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)
@[simp] theorem regHom_apply (a : A.reg) :
    (u.regHom a : B) = u a := rfl
end Cover.Change
namespace Cover
open LaurentSeries
variable {A : Cover L} {a : A}
theorem divide_reg {f : k[X]} (hf : IsUnit (algebraMap k[X] L.R f))
    (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (f.map σ) : ℤ) * e)) :
    ∃ b ∈ A.reg, f • b = a := by
  have hu : IsUnit (algebraMap k[X] A f) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    exact hf.map _
  obtain ⟨b,hb⟩ := hu.dvd (a := a)
  refine ⟨b, reg_of_branch hd (fun y hy => ?_), (Algebra.smul_def ..).trans hb.symm⟩
  obtain ⟨e,he,ho⟩ := h y hy
  refine ⟨e,he,fun p => ?_⟩
  specialize ho p
  rw [hb, IsScalarTower.algebraMap_apply k[X] L.R A, _root_.map_mul,
    p.algebraMap_apply] at ho
  exact cancel_order (hf.map _ |>.ne_zero) ho (by rw [Line.order_subst_some, add_zero])
variable [CharZero k]
theorem divide_d {n : ℤ} (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (L.d.map σ) : ℤ) * e))
    {e : ℕ+} (he : A.Unwinds σ none e)
    (hi : ∀ p : A.Branch σ none e, HasOrder (p.val a) (-n * e)) :
    ∃ b ∈ A.W (n - L.d.natDegree), L.d • b = a := by
  obtain ⟨b,hb,rfl⟩ := divide_reg L.d_unit hd h
  exact ⟨b,(smul_W_iff L.ne hb).mp (he.mem_W_iff.mpr ⟨A.reg.smul_mem hb _, hi⟩),rfl⟩
variable [IsAlgClosed k] {x : k} {e : ℕ+}
theorem divide_at_puncture (hx : L.d.eval x = 0) (he : A.Unwinds (.id k) (some x) e)
    (ha : a ∈ A.reg) (h : ∀ p : A.Branch (.id k) (some x) e, HasOrder (p.val a) e) :
    ∃ b ∈ A.reg, (X-C x) • b = a := by
  have hu : IsUnit (algebraMap k[X] L.R (X-C x)) :=
    isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.d_unit
  refine divide_reg (σ := RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
  classical
  rw [Polynomial.map_id, rootMultiplicity_X_sub_C]
  split
  · subst y
    exact ⟨e,he,by simpa using h⟩
  · obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) (some y)
    exact ⟨d,hd,fun p => by simpa using p.hasOrder_some ha⟩
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Taylor
open PowerSeries
variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]
private theorem mk_iff {f g : S⟦X⟧} :
    Ideal.Quotient.mk (.span {X}) f = Ideal.Quotient.mk (.span {X}) g ↔
    constantCoeff f = constantCoeff g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_dvd_iff,
    map_sub, sub_eq_zero]
section
variable [Algebra.FormallySmooth R A]
    (base : R →+* S⟦X⟧) (init : A →+* S)
    (h : ∀ r : R, constantCoeff (base r) = init (algebraMap R A r))
include h in
theorem exists_lift :
    ∃ f : A →+* S⟦X⟧,
    (∀ r, f (algebraMap R A r) = base r) ∧ ∀ a, constantCoeff (f a) = init a := by
  let := base.toAlgebra
  let I : Ideal S⟦X⟧ := .span {X}
  let q : A →ₐ[R] S⟦X⟧ ⧸ I :=
    { ((Ideal.Quotient.mk I).comp C).comp init with
        commutes' := by
          intro r
          apply mk_iff.mpr
          exact (constantCoeff_C _).trans (h r).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  exact ⟨f.toRingHom, f.commutes,
    fun a => (mk_iff.mp (AlgHom.congr_fun hf a)).trans (constantCoeff_C _)⟩
def lift : A →+* S⟦X⟧ :=
  (exists_lift base init h).choose
@[simp] theorem lift_algebraMap (r : R) : lift base init h (algebraMap R A r) = base r :=
  (exists_lift base init h).choose_spec.1 r
@[simp] theorem constantCoeff_lift (a : A) : constantCoeff (lift base init h a) = init a :=
  (exists_lift base init h).choose_spec.2 a
end
variable (R) in
theorem ext [Algebra.FormallyUnramified R A] {f g : A →+* S⟦X⟧}
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r))
    (h0 : ∀ a, constantCoeff (f a) = constantCoeff (g a)) : f = g := by
  let := (g.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] S⟦X⟧ := { f with commutes' := h }
  let g' : A →ₐ[R] S⟦X⟧ := { g with commutes' := fun _ => rfl }
  suffices f' = g' from congrArg AlgHom.toRingHom this
  let I : Ideal S⟦X⟧ := .span {X}
  apply Algebra.FormallyUnramified.ext_of_iInf I _ (fun a => mk_iff.mpr (h0 a))
  simpa using (inferInstance : IsHausdorff I S⟦X⟧).iInf_pow_smul
end OAI.NumberTheory.Transcendence.Curves.Taylor
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open scoped Polynomial
open PowerSeries
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {M : Type*} [CommRing M] {ι : k →+* M}
theorem etale_poly : Algebra.Etale k[X] A := by
  have := Algebra.Etale.of_isLocalizationAway (A := L.R) L.d
  exact Algebra.Etale.comp _ L.R _
local instance : type_of% @etale_poly := @etale_poly
section Taylor
variable (p : A.Pt ι)
private theorem taylor_exists :
    ∃ g : A.Pt (C.comp ι),
      (∀ f : k[X], g (algebraMap _ _ f) =
        (Polynomial.taylor (A.z p) (f.map ι) : M⟦X⟧)) ∧
      ∀ x, constantCoeff (g x) = p x := by
  let base := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom (A.z p)).toRingHom.comp (Polynomial.mapRingHom ι))
  have hb (f : k[X]) : base f = Polynomial.taylor (A.z p) (f.map ι) := rfl
  have hc (f : k[X]) : constantCoeff (base f) = p.toRingHom (algebraMap _ _ f) := by
    rw [hb, ← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
        Polynomial.taylor_coeff_zero, Polynomial.eval_map,
        IsScalarTower.algebraMap_apply _ L.R]
    exact (L.sol_poly (A.res p) f).symm
  obtain ⟨g, hg, hg0⟩ := Taylor.exists_lift _ _ hc
  have hm (c : k) : g (algebraMap k A c) = (C.comp ι) c := by
    rw [IsScalarTower.algebraMap_apply k k[X], hg, hb]
    simp
  exact ⟨⟨g, hm⟩, hg, hg0⟩
def taylor : A.Pt (C.comp ι) := (taylor_exists A p).choose
theorem taylor_poly (f : k[X]) :
    A.taylor p (algebraMap _ _ f) = Polynomial.taylor (A.z p) (f.map ι) :=
  (taylor_exists A p).choose_spec.1 f
@[simp] theorem constantCoeff_taylor (x : A) :
    constantCoeff (A.taylor p x) = p x :=
  (taylor_exists A p).choose_spec.2 x
theorem coeff_zero_taylor (x : A) :
    coeff 0 (A.taylor p x) = p x := by simp
@[simp] theorem taylor_t : A.taylor p A.t = C (A.z p) + X := by
  rw [A.t_eq, taylor_poly, add_comm]
  simp
theorem taylor_algebraMap (c : k) :
    A.taylor p (algebraMap k A c) = C (ι c) :=
  Sol.commutes _ _
theorem taylor_smul (c : k) (x : A) :
    A.taylor p (c • x) = ι c • A.taylor p x := by
  rw [Algebra.smul_def, map_mul, taylor_algebraMap, smul_eq_C_mul]
theorem taylor_eq (f : A →+* M⟦X⟧)
    (hk : ∀ c : k, f (algebraMap k A c) = C (ι c))
    (ht : f A.t = C (A.z p) + X)
    (h0 : ∀ x, constantCoeff (f x) = p x)
    (x : A) : A.taylor p x = f x := by
  suffices (A.taylor p).toRingHom = f from DFunLike.congr_fun this x
  apply Taylor.ext k[X] _ (fun x => (constantCoeff_taylor ..).trans (h0 x).symm)
  suffices (A.taylor p).toRingHom.comp (algebraMap k[X] A) =
      f.comp (algebraMap k[X] A) from DFunLike.congr_fun this
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, hk]
    exact taylor_algebraMap ..
  · simp only [RingHom.comp_apply, ← t_eq, ht, Sol.coe_toRingHom, taylor_t]
@[simp] theorem taylor_map {N : Type*} [CommRing N] (σ : M →+* N) (x : A) :
    A.taylor (p.map σ) x = PowerSeries.map σ (A.taylor p x) := by
  apply taylor_eq _ _ ((PowerSeries.map σ).comp (A.taylor p).toRingHom) _ _ _ x <;>
    simp [z]
  intro y
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_taylor]
@[simp] theorem taylor_ofEq {ι' : k →+* M} (e : ι = ι') (x : A) :
    A.taylor (p.ofEq e) x = A.taylor p x := by
  subst e; rfl
variable {A}
@[simp] theorem taylor_pull {B : Cover L} (f : A →ₐ[L.R] B) (q : B.Pt ι) (x : A) :
    A.taylor (pull f q) x = B.taylor q (f x) := by
  apply taylor_eq _ _ ((B.taylor q).toRingHom.comp f.toRingHom) _ _ _ x
  · intro c
    rw [RingHom.comp_apply,
        show f.toRingHom (algebraMap _ _ c) = _ from (f.restrictScalars k).commutes c]
    exact taylor_algebraMap ..
  · rw [RingHom.comp_apply,
        show f.toRingHom A.t = B.t from f.commutes _, z_pull]
    exact taylor_t ..
  · simp
end Taylor
section Hasse
def τ : A.Pt (C.comp (algebraMap k A)) :=
  A.taylor ⟨RingHom.id A, fun _ => rfl⟩
@[simp] theorem τ_t : A.τ A.t = C A.t + X := taylor_t _ _
theorem τ_poly (f : k[X]) :
    A.τ (algebraMap _ _ f) = Polynomial.taylor A.t (f.map (algebraMap _ _)) :=
  taylor_poly _ _ _
@[simp] theorem constantCoeff_τ (x : A) : constantCoeff (A.τ x) = x :=
  constantCoeff_taylor _ _ _
theorem taylor_eq_map_τ (p : A.Pt ι) (x : A) :
    A.taylor p x = PowerSeries.map p.toRingHom (A.τ x) := by
  let gen : A.Pt (algebraMap k A) := ⟨RingHom.id _, fun _ => rfl⟩
  have e : p.toRingHom.comp (algebraMap k A) = ι := RingHom.ext p.commutes
  calc
    _ = A.taylor ((gen.map p.toRingHom).ofEq e) x := rfl
    _ = _ := (taylor_ofEq ..).trans (taylor_map ..)
def hasse (n : ℕ) : A →ₗ[k] A where
  toFun x := coeff n (A.τ x)
  map_add' _ _ := by simp
  map_smul' c x := by
    simp [Algebra.smul_def]
theorem coeff_τ (n : ℕ) (x : A) : coeff n (A.τ x) = A.hasse n x := by rfl
theorem coeff_taylor (n : ℕ) (p : A.Pt ι) (x : A) :
    coeff n (A.taylor p x) = p (A.hasse n x) := by
  rw [taylor_eq_map_τ, coeff_map]; rfl
@[simp] theorem hasse_zero (x : A) : A.hasse 0 x = x := by
  rw [← coeff_τ, coeff_zero_eq_constantCoeff, constantCoeff_τ]
theorem aeval_t (f : k[X]) : Polynomial.aeval A.t f = algebraMap _ _ f := by
  have : Polynomial.aeval A.t = IsScalarTower.toAlgHom k k[X] A :=
    Polynomial.algHom_ext (by simp [A.t_eq])
  rw [this]; rfl
theorem hasse_poly (n : ℕ) (f : k[X]) :
    A.hasse n (algebraMap _ _ f) = algebraMap _ _ (Polynomial.hasseDeriv n f) := by
  have e : Polynomial.hasseDeriv n (f.map (algebraMap k A)) =
      (Polynomial.hasseDeriv n f).map (algebraMap k A) := by
    ext i
    simp [Polynomial.hasseDeriv_coeff]
  rw [← coeff_τ, τ_poly, Polynomial.coeff_coe, Polynomial.taylor_coeff, e,
      Polynomial.eval_map, ← Polynomial.aeval_def, aeval_t]
theorem hasse_naturality {k' : Type} [Field k'] {L' : Line k'} (B : Cover L')
    (σ : k →+* k') (f : A →+* B)
    (hk : ∀ c, f (algebraMap k A c) = algebraMap k' B (σ c)) (ht : f A.t = B.t)
    (n : ℕ) (x : A) : B.hasse n (f x) = f (A.hasse n x) := by
  let p : A.Pt ((algebraMap k' B).comp σ) := ⟨f, hk⟩
  have : A.taylor p x = B.τ (f x) := by
    apply taylor_eq _ _ (B.τ.toRingHom.comp f) _ _ _ x
    · simp [hk]
    · simp [z, p, ht]
    · simp [p]
  rw [← coeff_τ, ← this, coeff_taylor]; rfl
end Hasse
section Derivation
def δ : Derivation k A A :=
  Derivation.mk' (A.hasse 1) fun x y => by
    rw [← coeff_τ, map_mul, coeff_one_mul, constantCoeff_τ, constantCoeff_τ,
        coeff_τ, coeff_τ, smul_eq_mul, smul_eq_mul, add_comm]
    exact congrArg₂ _ (mul_comm ..) (mul_comm ..)
theorem hasse_one (x : A) : A.hasse 1 x = A.δ x := by rfl
theorem δ_poly (f : k[X]) :
    A.δ (algebraMap _ _ f) = algebraMap _ _ (Polynomial.derivative f) := by
  rw [← hasse_one, hasse_poly, Polynomial.hasseDeriv_one]
@[simp] theorem δ_t : A.δ A.t = 1 := by
  rw [A.t_eq, δ_poly, Polynomial.derivative_X, map_one]
open KaehlerDifferential
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
omit [IsScalarTower k A N] in
private theorem derivation_zero (d : Derivation k A N) (ht : d A.t = 0)
    (x : A) : d x = 0 := by
  let := Module.compHom N (algebraMap k[X] A)
  let : IsScalarTower k[X] A N := .of_algebraMap_smul fun _ _ => rfl
  let d' : Derivation k[X] A N := {
    toFun := d
    map_add' := map_add d
    map_smul' := by
      intro f a
      have : d (algebraMap k[X] A f) = 0 := by
        rw [← aeval_t, Derivation.map_aeval, ht, smul_zero]
      rw [Algebra.smul_def, d.leibniz, this, smul_zero, add_zero]
      rfl
    leibniz' := d.leibniz
    map_one_eq_zero' := d.map_one_eq_zero }
  change d' x = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D]
  rw [Subsingleton.elim (D _ _ x) 0, map_zero]
theorem derivation_apply (d : Derivation k A N) (x : A) :
    d x = A.δ x • d A.t := by
  let d' := (LinearMap.toSpanSingleton A N (d A.t)).compDer A.δ
  have ht : (d - d') A.t = 0 := by
    change d A.t - A.δ A.t • d A.t = 0
    rw [δ_t, one_smul, sub_self]
  exact sub_eq_zero.mp (derivation_zero A _ ht x)
def ω : A ≃ₗ[A] Ω[A⁄k] := by
  refine LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton A _ (D k A A.t))
    A.δ.liftKaehlerDifferential ?_ ?_
  · ext x
    change A.δ.liftKaehlerDifferential (D k A x) • D k A A.t = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact (derivation_apply A (D k A) x).symm
  · apply LinearMap.ext
    intro x
    change A.δ.liftKaehlerDifferential (x • D k A A.t) = x
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, δ_t, smul_eq_mul, mul_one]
theorem ω_apply (x : A) : A.ω x = x • D k A A.t := by rfl
@[simp] theorem ω_δ (x : A) : A.ω (A.δ x) = D k A x := by
  rw [ω_apply]; exact (derivation_apply ..).symm
@[simp] theorem ω_symm_D (x : A) : A.ω.symm (D k A x) = A.δ x := by
  rw [← ω_δ, LinearEquiv.symm_apply_apply]
end Derivation
section Jets
variable (a : k) (l : ℕ)
def jets : A →ₗ[k] (A.Fiber (.id k) a × Fin l → k) where
  toFun x i := coeff (i.2 : ℕ) (A.taylor i.1.1 x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [taylor_smul]
theorem jets_apply (x : A) (i) :
    A.jets a l x i = coeff (i.2 : ℕ) (A.taylor i.1.1 x) := rfl
theorem jets_zero_iff (x : A) :
    A.jets a l x = 0 ↔
      ∀ (p : A.Fiber (.id k) a) (n : ℕ), n < l → coeff n (A.taylor p.1 x) = 0 := by
  constructor
  · intro h p n hn
    exact congrFun h (p, ⟨n, hn⟩)
  · intro h
    ext i
    exact h _ _ i.2.2
theorem fiber_taylor_poly (p : A.Fiber (.id k) a) (f : k[X]) :
    A.taylor p.1 (algebraMap _ _ f) = Polynomial.taylor a f := by
  rw [taylor_poly, Polynomial.map_id, p.2]
theorem fiber_taylor_sub (p : A.Fiber (.id k) a) :
    A.taylor p.1 (A.t - algebraMap k A a) = X := by
  rw [map_sub, taylor_t, taylor_algebraMap, p.2, RingHom.id_apply, add_sub_cancel_left]
theorem jets_shift (x : A) (m : ℕ) (i) :
    A.jets a l ((A.t - algebraMap k A a)^m * x) i =
      if m ≤ i.2 then
        A.jets a l x (i.1, ⟨i.2 - m, lt_of_le_of_lt (Nat.sub_le ..) i.2.2⟩)
      else 0 := by
  simp only [jets_apply, map_mul, map_pow, fiber_taylor_sub, coeff_X_pow_mul']
end Jets
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}
private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]
variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred
theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)
theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero
end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}
theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame
variable (F : A.Frame I) {x : Option K} {e : ℕ+}
def shift (x : Option K) (i : I) : ℤ :=
  match x with
  | some _ => 0
  | none => F.wt i
def localEntry (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (F.shift x i * e) 1 * p.val (F i)
theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)
theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp
def localDual (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (-(F.shift x i * e)) 1 * p.val (A.traceDual F.toBasis i)
theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]
private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed
variable [CharZero k] [IsAlgClosed k] [Fintype I]
private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [_root_.map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _
omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))
private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh
end Closed
variable [CharZero k]
theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]
theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i
theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))
theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega
theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))
theorem d_traceDual_W (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.W ((L.d.natDegree : ℤ)+1-F.wt i) :=
  Cover.mem_W_iff.mpr ⟨F.d_traceDual_reg i,
    fun _ _ _ _ p => (F.d_traceDual_none p i).mono (by omega)⟩
theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))
variable [Fintype I]
end Frame
open TensorProduct Module
variable {e : ℕ+}
namespace Cusp
def overfield (ι : k →+* K) (e : ℕ+) : k⸨X⸩ →+* K⸨X⸩ :=
  (expand e).toRingHom.comp (mapHom ι)
@[simp] theorem overfield_apply (v : k⸨X⸩) :
    overfield ι e v = expand e (mapHom ι v) := rfl
end Cusp
namespace Frame
variable [CharZero k] (F : A.Frame I)
end Frame
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace LaurentSeries
open HahnSeries
variable {R : Type*} [CommRing R]
def euler : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R
theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl
@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]
@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]
@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp
end LaurentSeries
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {x : Option K} {e : ℕ+}
variable [CharZero K] {a : A} {q : k[X]}
variable {n : ℤ}
variable [CharZero k] (A)
open Module
variable [IsAlgClosed k] [Nontrivial A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Function
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
def pullFiber (f : A →ₐ[L.R] T) {K : Type*} [CommRing K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x) : A.Fiber ι x :=
  ⟨pull f p.1, (z_pull ..).trans p.2⟩
@[simp]
theorem pullFiber_apply (f : A →ₐ[L.R] T) {K : Type*} [CommRing K]
    {ι : k →+* K} {x : K} (p : T.Fiber ι x) (a : A) :
    (pullFiber f p).1 a = p.1 (f a) := rfl
def Splits {I : Type*} (f : I → A →ₐ[L.R] T) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {x : K}
    (p : T.Fiber ι x), Bijective (fun i => pullFiber (f i) p)
def SplitBy (A T : Cover L) : Prop :=
  ∃ f : Fin A.deg → A →ₐ[L.R] T, Splits f
def Regular (T : Cover L) : Prop := T.SplitBy T ∧ T.deg ≠ 0
theorem Splits.splitBy {I : Type*} {f : I → A →ₐ[L.R] T} (h : Splits f)
    (hi : I ≃ Fin A.deg) : A.SplitBy T :=
  ⟨fun i => f (hi.symm i), fun p => (h p).comp hi.symm.bijective⟩
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Arith
def jetCost {L : Line qbar} (A : Cover L) (c : qbar) (n l : ℕ) : ℝ :=
  Gauge.cost (P := Emb qbar) (fun v (x : A.W n) => Gauge.sup v (A.jets c l x))
class DetCost : Prop where
  spec (L : Line qbar) (c : qbar) (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ A T : Cover L, A.SplitBy T → T.Regular →
    ∀ n : ℕ, L.d.natDegree + 1 ≤ n → n ≤ 4 * (L.d.natDegree + 1) →
    ∀ l : ℕ, n + 1 ≤ l → l ≤ 4 * (L.d.natDegree + 1) + 2 →
    jetCost A c n l ≤ C * A.deg * Real.log (A.deg + T.deg + 2)
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
open scoped TensorProduct in
private theorem z7TensorInd205 {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
namespace Cover
section Casimir
variable {J : Type} [Fintype J] (b : Basis J L.R A)
def casimir (g g' : A →ₐ[L.R] T) : T :=
  ∑ j, g (b j) * g' (A.traceDual b j)
theorem casimir_self (g : A →ₐ[L.R] T) : casimir b g g = 1 :=
  (A.dual b).dot_self (Sol.equivAlgHom.symm g)
theorem point_casimir_zero_iff {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} (p : T.Fiber ι z) (g g' : A →ₐ[L.R] T) :
    p.val (casimir b g g') = 0 ↔ pullFiber g p ≠ pullFiber g' p := by
  have hz : IsUnit (L.d.eval₂ ι z) := p.property ▸ T.eval_isUnit p.val
  let e := A.fiberEquiv z hz
  rw [← e.injective.ne_iff]
  simp only [casimir, map_sum, map_mul]
  change ∑ j, (e (pullFiber g p)) (b j) * (e (pullFiber g' p)) (A.traceDual b j)
    = 0 ↔ _
  constructor
  · intro h h'
    rw [h', (A.dual b).dot_self] at h
    exact one_ne_zero h
  · exact (A.dual b).dot_zero
end Casimir
variable {I : Type*} {f : I → A →ₐ[L.R] T}
theorem Splits.casimir [DecidableEq I] (h : Splits f)
    {J : Type} [Fintype J] (b : Basis J L.R A) (i i' : I) :
    ∑ j, f i (b j) * f i' (A.traceDual b j) = if i = i' then 1 else 0 := by
  split
  next e => subst i'; exact casimir_self ..
  next e =>
    apply T.pt_ext (algebraMap k (AlgebraicClosure k))
    intro p
    rw [map_zero]
    exact (point_casimir_zero_iff b ⟨p,rfl⟩ ..).mpr ((h ⟨p,rfl⟩).injective.ne e)
variable [Fintype I]
end Cover
namespace RCost.Short
open Polynomial
abbrev D (L : Line k) : ℕ := L.d.natDegree + 1
abbrev B (L : Line k) : ℕ := D L + D L
abbrev pred (L : Line k) : ℕ := D L + L.d.natDegree
abbrev top (L : Line k) : ℕ := B L + B L
abbrev mid (L : Line k) : ℕ := B L + D L
abbrev TW (A T : Cover L) (b : ℕ) := A.W b ⊗[k] T.W b
section Mult
variable (A) {m n : ℕ}
abbrev punct : A := algebraMap k[X] A L.d
theorem punct_unit : IsUnit (punct A) := by
  rw [punct, IsScalarTower.algebraMap_apply k[X] L.R A]
  exact L.d_unit.map _
theorem map_punct (f : A →ₐ[L.R] T) : f (punct A) = punct T :=
  (f.restrictScalars k[X]).commutes _
def mulPunct (h : m + D L ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (punct A)).restrict fun _ hx =>
    A.W_mono (show (D L : ℤ) + (m : ℤ) ≤ n by omega)
      (Cover.mul_mem_W (A.polynomial_mem_W (by intro; dsimp [D]; omega)) hx)
@[simp] theorem mulPunct_apply (h : m + D L ≤ n) (x : A.W m) :
    (mulPunct A h x).val = punct A * x.val := rfl
theorem mulPunct_injective (h : m + D L ≤ n) : Injective (mulPunct A h) :=
  fun _ _ e => Subtype.ext ((punct_unit A).mul_right_inj.mp (congrArg Subtype.val e))
abbrev mulLow : A.W (D L) →ₗ[k] A.W (B L) := mulPunct A le_rfl
abbrev mulHigh : A.W (mid L) →ₗ[k] A.W (top L) :=
  mulPunct A (by unfold mid top B; omega)
abbrev H := (A.W (B L)) ⧸ LinearMap.range (mulLow A)
abbrev toH : A.W (B L) →ₗ[k] H A := Submodule.mkQ _
theorem toH_surjective : Surjective (toH A) := Submodule.mkQ_surjective _
abbrev centered (c : k) : A := A.t - algebraMap k A c
theorem centered_mem (c : k) : centered A c ∈ A.W 1 :=
  (A.W _).sub_mem A.t_mem_W (by
    simpa [Algebra.smul_def] using (A.W 1).smul_mem c
      (A.W_mono (show (0:ℤ) ≤ 1 by decide) A.one_mem_W))
theorem centered_pow_mem (c : k) (j : ℕ) : centered A c ^ j ∈ A.W j := by
  induction j with
  | zero => simpa using A.one_mem_W
  | succ _ ih => simpa [pow_succ] using Cover.mul_mem_W ih (centered_mem A c)
def shift (c : k) (j : ℕ) (h : m + j ≤ n) : A.W m →ₗ[k] A.W n :=
  (LinearMap.mulLeft k (centered A c ^ j)).restrict fun _ hx =>
    A.W_mono (show (j:ℤ) + m ≤ n by omega) (Cover.mul_mem_W (centered_pow_mem ..) hx)
@[simp] theorem shift_apply (c : k) (j : ℕ) (h : m + j ≤ n) (x : A.W m) :
    (shift A c j h x).val = centered A c ^ j * x.val := rfl
theorem map_centered (f : A →ₐ[L.R] T) (c : k) : f (centered A c) = centered T c := by
  rw [centered, centered, map_sub,
    show f A.t = T.t from f.commutes _,
    show f (algebraMap k A c) = _ from (f.restrictScalars k).commutes c]
abbrev raise (c : k) (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  shift A c 1 le_rfl
abbrev up (b : ℕ) : A.W b →ₗ[k] A.W (b+1 : ℕ) :=
  Submodule.inclusion (A.W_mono (by omega))
@[simp] theorem up_apply (b : ℕ) (x : A.W b) : (up A b x).val = x.val := rfl
variable (T)
abbrev subtractMaps (F M N : Type) [Field F] [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N]
    (g h : M →ₗ[F] N) : M →ₗ[F] N := g - h
def diff (c : k) (b : ℕ) : TW A T b →ₗ[k] TW A T (b+1) :=
  subtractMaps k (TW A T b) (TW A T (b+1))
    (TensorProduct.map (raise A c b) (up T b)) (TensorProduct.map (up A b) (raise T c b))
set_option maxHeartbeats 1200000 in
theorem diff_tmul (c : k) (b : ℕ) (x : A.W b) (y : T.W b) :
    diff A T c b (x ⊗ₜ y) = raise A c b x ⊗ₜ up T b y - up A b x ⊗ₜ raise T c b y := by
  rfl
end Mult
section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)
def diag (b : ℕ) : TW A T b →ₗ[k] (I → T.W (b+b : ℕ)) :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x y i => ⟨f i x * y, by
      rw [Nat.cast_add]
      exact Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property⟩)
    (by intros; ext; simp [add_mul])
    (fun r x y => funext fun i => Subtype.ext <| by
      change f i (r • x.val) * y.val = r • _
      rw [show f i (r • x.val) = _ from map_smul ((f i).restrictScalars k) r x.val]
      exact smul_mul_assoc ..)
    (by intros; ext; simp [mul_add])
    (fun r x y => funext fun i => Subtype.ext <| mul_smul_comm ..))
theorem diag_tmul (b : ℕ) (x : A.W b) (y : T.W b) (i) :
    (diag f b (x ⊗ₜ y) i).val = f i x * y := by
  rw [diag, TensorProduct.lift.tmul]; rfl
theorem diag_diff (c : k) (b : ℕ) (x : TW A T b) :
    diag f (b+1) (diff A T c b x) = 0 := by
  induction x using z7TensorInd205 with
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', add_zero]
  | tmul x y =>
    rw [diff_tmul, map_sub, sub_eq_zero]
    ext i
    rw [diag_tmul, diag_tmul, up_apply, up_apply, raise, raise, shift_apply, shift_apply,
      pow_one, pow_one, map_mul, map_centered]
    ac_rfl
abbrev Image := LinearMap.range (diag f (B L))
abbrev onto : TW A T (B L) →ₗ[k] Image f := LinearMap.rangeRestrict _
theorem diag_sum {S : Type} (b : ℕ) (s : Finset S)
    (z : S → TW A T b) (i) :
    (diag f b (∑ j ∈ s, z j) i).val = ∑ j ∈ s, (diag f b (z j) i).val := by
  rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
theorem exists_diag_mul {S : Type} (G : T.Frame S)
    (b : ℕ) (hw : ∀ s, G.wt s ≤ b)
    {m : ℕ} (hm : m ≤ b) {a : A} (ha : a ∈ A.W m)
    {y : T} (hy : y ∈ T.W ((b:ℤ)+b-m)) :
    ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * y := by
  let n := (b:ℤ)+b-m
  have := G.finiteIndex
  let := Fintype.ofFinite S
  let e := G.WBasis n
  have monomial (s : G.WIdx n) :
      ∃ z : TW A T b, ∀ i, (diag f b z i).val = f i a * (e s).val := by
    obtain ⟨s,j⟩ := s
    let l := min j.val (b-m)
    let r := j.val - l
    have hl : (l:ℤ) + m ≤ b := by unfold l; omega
    have hr : (r:ℤ) + G.wt s ≤ b := by
      have := hw s
      have hj := j.isLt
      unfold r l
      unfold n at *
      omega
    have hj : l+r = j.val := by unfold r l; omega
    let u : A.W b := ⟨A.t ^ l * a, A.W_mono hl
      (Cover.mul_mem_W (A.t_pow_mem_W l) ha)⟩
    let v : T.W b := ⟨T.t ^ r * G s, T.W_mono hr
      (Cover.mul_mem_W (T.t_pow_mem_W r) (G.mem_W s))⟩
    refine ⟨u ⊗ₜ v, fun i => ?_⟩
    rw [diag_tmul, G.WBasis_apply]
    change f i (A.t ^ l * a) * (T.t ^ r * G s) = f i a * (T.t ^ j.val * G s)
    rw [map_mul, map_pow, show f i A.t = T.t from (f i).commutes _, ← hj, pow_add]
    ac_rfl
  choose z hz using monomial
  let c := e.repr ⟨y,hy⟩
  refine ⟨∑ s, c s • z s, fun i => ?_⟩
  rw [diag_sum]
  calc
    _ = f i a * (∑ s, c s • e s).val := by
      rw [Submodule.coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower, hz,
        Submodule.coe_smul_of_tower, mul_smul_comm]
    _ = _ := by rw [e.sum_repr]
structure GoodFrame {S : Type} (F : A.Frame S) : Prop where
  weight (s) : F.wt s ≤ D L
  dual (s) : punct A * A.traceDual F.toBasis s ∈ A.W ((D L:ℤ) - F.wt s)
def Contains : Prop := ∀ y : I → T.W (mid L), (fun i => mulHigh T (y i)) ∈ Image f
theorem contains_of_splits [Fintype I] (hf : Cover.Splits f)
    {S R : Type} {F : A.Frame S} {G : T.Frame R} (hF : GoodFrame F) (hG : GoodFrame G) :
    Contains f := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite S
  have hdb : D L ≤ B L := Nat.le_add_right ..
  intro y
  let a := A.traceDual F.toBasis
  let v (j : I) (s : S) := f j (punct A * a s) * (y j).val
  have hv j s : v j s ∈ T.W ((B L:ℤ) + B L - F.wt s) :=
    T.W_mono (by show (D L:ℤ) - F.wt s + mid L ≤ _; unfold mid B; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f j) (hF.dual s)) (y j).property)
  choose z hz using fun j s => exists_diag_mul f G (B L)
    (fun r => (hG.weight r).trans hdb) ((hF.weight s).trans hdb) (F.mem_W s) (hv j s)
  refine ⟨∑ j, ∑ s, z j s, ?_⟩
  ext i
  simp_rw [diag_sum, hz]
  calc
    _ = ∑ j, (if i = j then 1 else 0) * (punct T * (y j).val) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hf.casimir F.toBasis i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold v a
      rw [map_mul, map_punct]
      ac_rfl
    _ = _ := by simp [mulHigh]; rfl
namespace Contains
variable {f} (hc : Contains f)
def bulk : (I → T.W (mid L)) →ₗ[k] Image f :=
  (LinearMap.pi fun i => (mulHigh T).comp (LinearMap.proj i)).codRestrict _ hc
theorem bulk_apply (y : I → T.W (mid L)) (i) :
    (hc.bulk y).val i = mulHigh T (y i) := rfl
theorem bulk_injective : Injective hc.bulk :=
  fun _ _ e => funext fun i => mulPunct_injective _ (by unfold mid top B; omega)
    (congrFun (congrArg Subtype.val e) i)
abbrev modRange (F V : Type) [Field F] [AddCommGroup V] [Module F V] (N : Submodule F V) := V ⧸ N
abbrev Edge := modRange k (Image f) (LinearMap.range hc.bulk)
abbrev toEdge : Image f →ₗ[k] hc.Edge := Submodule.mkQ _
theorem toEdge_surjective : Surjective hc.toEdge := Submodule.mkQ_surjective _
theorem zero_left (x : A.W (D L)) (y : T.W (B L)) :
    hc.toEdge (onto f (mulLow A x ⊗ₜ y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (D L:ℤ)+B L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  change _ = f i (punct A * x.val) * _
  rw [map_mul, map_punct, mul_assoc]
theorem zero_right (x : A.W (B L)) (y : T.W (D L)) :
    hc.toEdge (onto f (x ⊗ₜ mulLow T y)) = 0 := by
  rw [toEdge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let z : I → T.W (mid L) := fun i => ⟨f i x * y,
    T.W_mono (show (B L:ℤ)+D L ≤ mid L by unfold mid; omega)
      (Cover.mul_mem_W (Cover.map_mem_W (f i) x.property) y.property)⟩
  refine ⟨z, Subtype.ext ?_⟩
  ext i
  rw [bulk_apply]
  change punct T * (f i x.val * y.val) = (diag f _ _ i).val
  rw [diag_tmul]
  exact mul_left_comm _ _ _
theorem descent_tensor
    {U V X Y Z : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (u : U →ₗ[k] X) (v : V →ₗ[k] Y)
    (g : X ⊗[k] Y →ₗ[k] Z) (hs : Surjective g)
    (hl : ∀ a y, g (u a ⊗ₜ y) = 0) (hr : ∀ x b, g (x ⊗ₜ v b) = 0) :
    ∃ e : (X ⧸ LinearMap.range u) ⊗[k] (Y ⧸ LinearMap.range v) →ₗ[k] Z,
      Surjective e ∧ ∀ x y, e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
  let g₁ := (LinearMap.range u).liftQ (TensorProduct.curry g) (by
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => hl a y))
  let g₂ := (LinearMap.range v).liftQ g₁.flip (by
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    exact hr x b)
  let e := TensorProduct.lift g₂.flip
  have he (x y) : e (Submodule.mkQ _ x ⊗ₜ Submodule.mkQ _ y) = g (x ⊗ₜ y) := by
    unfold e
    rw [TensorProduct.lift.tmul]
    rfl
  refine ⟨e, fun z => ?_, he⟩
  obtain ⟨q,rfl⟩ := hs z
  refine ⟨TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _) q, ?_⟩
  induction q using z7TensorInd205 with
  | tmul => rw [TensorProduct.map_tmul, he]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']
theorem edge_descent :
    ∃ e : H A ⊗[k] H T →ₗ[k] hc.Edge, Surjective e ∧
      ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)) :=
  descent_tensor (mulLow A) (mulLow T) (hc.toEdge.comp (onto f))
    (hc.toEdge_surjective.comp (LinearMap.surjective_rangeRestrict _))
    hc.zero_left hc.zero_right
end Contains
end Diagonal
class Frameable (A : Cover L) : Prop where
  exists_good : ∃ F : A.Frame (Fin A.deg), GoodFrame F
abbrev twistCap (L : Line k) := 8 * D L
abbrev cap (A : Cover L) := twistCap L * A.deg
variable (A) [Frameable A]
scoped instance (n : ℤ) : Module.Finite k (A.W n) := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  exact F.finite_W n
theorem dim_bound {n : ℕ} (hn : n < twistCap L) :
    finrank k (A.W n) ≤ cap A := by
  obtain ⟨F,_⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W]
  calc
    _ ≤ ∑ _ : Fin A.deg, twistCap L := Finset.sum_le_sum fun _ _ => by omega
    _ = _ := by simp [cap, mul_comm]
theorem dim_jump (n j : ℕ) (hn : D L ≤ n) :
    finrank k (A.W (n+j : ℕ)) = finrank k (A.W n) + j*A.deg := by
  obtain ⟨F,hF⟩ := Frameable.exists_good (A := A)
  rw [F.finrank_W, F.finrank_W, show j*A.deg = ∑ _ : Fin A.deg, j by simp [mul_comm],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by have := hF.weight i; omega
theorem dim_H : finrank k (H A) ≤ cap A :=
  le_trans (Submodule.finrank_quotient_le _) (dim_bound A (by unfold twistCap B D; omega))
variable (T) [Frameable T]
theorem dim_TW {n : ℕ} (hn : n < twistCap L) :
    finrank k (TW A T n) ≤ cap A * cap T := by
  unfold TW
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_bound A hn) (dim_bound T hn)
theorem dim_H_tensor : finrank k (H A ⊗[k] H T) ≤ cap A * cap T := by
  rw [finrank_tensorProduct]
  exact Nat.mul_le_mul (dim_H A) (dim_H T)
variable {A T} {I : Type} (f : I → A →ₐ[L.R] T)
theorem dim_image : finrank k (Image f) ≤ cap A * cap T :=
  (LinearMap.finrank_range_le _).trans (dim_TW A T (by unfold B twistCap D; omega))
theorem contains [Fintype I] (hf : Cover.Splits f) : Contains f :=
  contains_of_splits f hf Frameable.exists_good.choose_spec Frameable.exists_good.choose_spec
end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
def tracePoly : A →ₗ[k] k[X] :=
  L.poly ∘ₗ (Algebra.trace L.R A).restrictScalars k
namespace Frame
variable {A} {ι : Type} (F : A.Frame ι)
include F
theorem trace_mem {u : A} {n : ℤ} (hu : u ∈ A.W n) : Algebra.trace L.R A u ∈ L.Bdd n := by
  classical
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [Algebra.trace_eq_matrix_trace F.toBasis]
  apply (L.Bdd n).sum_mem
  intro i _
  simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using F.mem_W_iff.mp (mul_mem_W hu (F.mem_W i)) i
theorem algebraMap_tracePoly {u : A} (hu : u ∈ A.reg) :
    algebraMap k[X] L.R (A.tracePoly u) = Algebra.trace L.R A u := by
  obtain ⟨_, hn⟩ := F.mem_reg_iff_exists_mem_W.mp hu
  exact L.algebraMap_poly (F.trace_mem hn)
theorem tracePoly_degree {u : A} {n : ℤ} (hu : u ∈ A.W n) (h : A.tracePoly u ≠ 0) :
    ((A.tracePoly u).natDegree : ℤ) ≤ n :=
  L.poly_degree (F.trace_mem hu) h
variable {R : Type*} [CommRing R] {σ : k →+* R}
theorem eval₂_tracePoly (p : Sol σ L.R) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ (p L.t) = p (Algebra.trace L.R A u) := by
  rw [← L.sol_poly, F.algebraMap_tracePoly hu]
end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]
theorem IsSplitting.eval₂_tracePoly {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (F : A.Frame ι) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ z = ∑ i, (x i).1 u := by
  rw [← h.trace, ← F.eval₂_tracePoly _ hu]
  simp
variable {K : Type} [Field K] {M : Line K} {B : Cover M} {τ : k →+* K}
theorem Change.tracePoly (e : Change τ A B) (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) : B.tracePoly (e u) = (A.tracePoly u).map τ := by
  change M.poly (Algebra.trace M.R B (e u)) = _
  rw [e.trace, ← F.algebraMap_tracePoly hu, e.line.hom_poly, M.poly_algebraMap]
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open scoped Polynomial
open PowerSeries
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]
def fiberTaylor (p : A.Fiber σ z) : A.Fiber (C.comp σ) (C z + X) :=
  ⟨A.taylor p.1, by change A.taylor p.1 A.t = _; rw [A.taylor_t, p.2]⟩
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
include h
variable [Nontrivial R]
theorem taylor : A.IsSplitting (fun i => fiberTaylor (x i)) := by
  classical
  have hz : IsUnit (L.d.eval₂ (C.comp σ) (C z + X)) := by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, ← RingHom.comp_assoc]
    simpa using h.good
  let b := (Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
  rw [iff_isUnit_det b hz, isUnit_iff_constantCoeff, RingHom.map_det]
  convert (iff_isUnit_det b h.good).mp h using 2
  ext i j
  exact A.constantCoeff_taylor _ _
end IsSplitting
theorem coe_taylor_map (f : k[X]) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) = f.eval₂ (C.comp σ) (C z + X) := by
  suffices Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom z).toRingHom.comp
      (Polynomial.mapRingHom σ)) = Polynomial.eval₂RingHom (C.comp σ) (C z + X) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext <;> simp [add_comm]
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
variable [Nontrivial R]
include h
theorem trace_taylor_poly {u : A} {f : k[X]}
    (hf : algebraMap k[X] L.R f = Algebra.trace L.R A u) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  have := h.taylor.trace u
  rw [← hf, L.sol_poly, L.eval_t, ← coe_taylor_map] at this
  exact this
theorem coordPoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (j : ι) :
    (Polynomial.taylor z ((F.coordPoly j u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u * A.taylor (x i).1 (A.traceDual F.toBasis j) := by
  simp_rw [← map_mul]
  apply h.trace_taylor_poly
  rw [A.trace_traceDual, F.algebraMap_coordPoly hu]
end IsSplitting
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
variable {m n : ℤ} {u : A}
section scalar
variable (A)
def Wpoly (m n : ℤ) (f : k[X]) (hf : f.natDegree + m ≤ n) :
    A.W m →ₗ[k] A.W n where
  toFun u := ⟨algebraMap k[X] A f * (u : A), A.W_mono hf <|
    mul_mem_W (A.polynomial_mem_W (fun _ => le_rfl)) u.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)
@[simp] theorem Wpoly_val {f : k[X]} (hf : f.natDegree + m ≤ n)
    (u : A.W m) :
    (A.Wpoly m n f hf u : A) = algebraMap k[X] A f * (u : A) := rfl
theorem mul_poly_injective {f : k[X]} (hne : f ≠ 0) :
    Function.Injective ((algebraMap k[X] A f) * ·) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A]
  simp_rw [← Algebra.smul_def]
  exact smul_right_injective A ((map_ne_zero_iff _ L.injective).mpr hne)
theorem Wpoly_injective {f : k[X]} (hf : f.natDegree + m ≤ n)
    (hne : f ≠ 0) :
    Function.Injective (A.Wpoly m n f hf) :=
  fun _ _ h => Subtype.ext <| A.mul_poly_injective hne (congrArg Subtype.val h)
def Wshift (c : k) (l : ℕ) (hlt : l + m ≤ n) : A.W m →ₗ[k] A.W n :=
  A.Wpoly m n ((X - C c)^l) (by simpa using hlt)
theorem algebraMap_shift (c : k) (l : ℕ) :
    algebraMap k[X] A ((X - C c)^l) =
      (A.t - algebraMap k A c)^l := by
  rw [map_pow, map_sub, ← t_eq, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
theorem shift_mem (c : k) (l : ℕ) :
    (A.t - algebraMap k A c)^l ∈ A.W l := by
  rw [← A.algebraMap_shift]
  exact A.polynomial_mem_W (fun _ => by simp)
@[simp] theorem Wshift_val (c : k) (l : ℕ) (hlt : l + m ≤ n)
    (u : A.W m) :
    (A.Wshift c l hlt u : A) = (A.t - algebraMap k A c)^l * (u : A) := by
  rw [Wshift, Wpoly_val, algebraMap_shift]
theorem Wshift_injective (c : k) (l : ℕ) (hlt : l + m ≤ n) :
    Function.Injective (A.Wshift c l hlt) :=
  A.Wpoly_injective _ (pow_ne_zero l (X_sub_C_ne_zero _))
end scalar
def Wjets (A : Cover L) (m : ℤ) (c : k) (l : ℕ) :
    A.W m →ₗ[k] (A.Fiber (.id k) c × Fin l → k) :=
  A.jets c l ∘ₗ (A.W m).subtype
theorem Wjets_apply (c : k) (l : ℕ) (x : A.W m) :
    A.Wjets m c l x = A.jets c l x := rfl
variable {ι : Type} {c : k} {l : ℕ}
theorem jets_shift_zero (c : k) (l : ℕ) (u : A) :
    A.jets c l ((A.t - algebraMap k A c)^l * u) = 0 := by
  ext i
  rw [jets_shift, if_neg (not_le.mpr i.2.isLt)]
  rfl
namespace Frame
variable (F : A.Frame ι) (hs : A.IsSplitting (fun p : A.Fiber (.id k) c => p))
include hs
theorem dvd_coordPoly_of_jets_zero (hu : u ∈ A.reg) (hz : A.jets c l u = 0) (i : ι) :
    (X - C c)^l ∣ F.coordPoly i u := by
  have hd : PowerSeries.X ^ l ∣ (Polynomial.taylor c (F.coordPoly i u) : PowerSeries k) := by
    rw [← Polynomial.map_id (p := F.coordPoly i u), hs.coordPoly_taylor F hu]
    exact Finset.dvd_sum (fun p _ => dvd_mul_of_dvd_left
      (PowerSeries.X_pow_dvd_iff.mpr ((A.jets_zero_iff ..).mp hz p)) _)
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  simpa [taylor_apply] using PowerSeries.X_pow_dvd_iff.mp hd
include F
theorem jets_zero_iff (hu : u ∈ A.W m) :
    A.jets c l u = 0 ↔
      ∃ v ∈ A.W (m - l), u = (A.t - algebraMap k A c)^l * v := by
  constructor
  · intro hz
    have := F.finiteIndex
    let := Fintype.ofFinite ι
    choose f hf using F.dvd_coordPoly_of_jets_zero hs hu.1 hz
    let v := ∑ i, f i • F i
    have hv : v ∈ A.reg :=
      A.reg.sum_mem (fun i _ => A.reg.smul_mem (F.mem_reg i) _)
    have h : algebraMap k[X] A ((X - C c)^l) * v = u := by
      simp only [v, ← Algebra.smul_def, Finset.smul_sum, smul_smul, ← hf]
      exact F.sum_coordPoly hu.1
    refine ⟨v, ?_, (A.algebraMap_shift c l ▸ h.symm)⟩
    have := (F.mul_mem_W_iff (pow_ne_zero l (X_sub_C_ne_zero c)) hv).mp (h.symm ▸ hu)
    simpa using this
  · rintro ⟨v, _, rfl⟩; exact jets_shift_zero ..
theorem zero_of_jets_zero (hlt : m < l) (hu : u ∈ A.W m) (hz : A.jets c l u = 0) :
    u = 0 := by
  obtain ⟨v, hv, rfl⟩ := (F.jets_zero_iff hs hu).mp hz
  rw [F.W_neg (by omega), Submodule.mem_bot] at hv
  rw [hv, mul_zero]
theorem Wjets_injective (hlt : m < l) :
    Function.Injective (A.Wjets m c l) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    Subtype.ext (F.zero_of_jets_zero hs hlt x.property hx)
theorem ker_Wjets (he : l + n = m) :
    LinearMap.ker (A.Wjets m c l) =
      LinearMap.range (A.Wshift c l he.le) := by
  ext x : 1
  rw [LinearMap.mem_ker, Wjets_apply, F.jets_zero_iff hs x.property,
    show m - l = n by omega, LinearMap.mem_range]
  simp only [Subtype.ext_iff, Wshift_val, Subtype.exists]
  simp [eq_comm]
theorem finrank_range_Wjets (m : ℤ) (l : ℕ) :
    finrank k (LinearMap.range (A.Wjets m c l)) + finrank k (A.W (m - l)) =
      finrank k (A.W m) := by
  have := F.finite_W m
  have := (A.Wjets m c l).finrank_range_add_finrank_ker
  rwa [F.ker_Wjets hs (n := m - l) (by omega),
    LinearMap.finrank_range_of_inj (A.Wshift_injective ..)] at this
omit hs in
theorem finrank_add_deg (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    finrank k (A.W (m - l)) + A.deg * l = finrank k (A.W m) := by
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  have e : A.deg * l = ∑ _i : ι, l := by
    simp [deg, finrank_eq_card_basis F.toBasis]
  rw [F.finrank_W, F.finrank_W, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize hlt i
  omega
theorem Wjets_surjective (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    Function.Surjective (A.Wjets m c l) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hs.card]
  have := F.finrank_add_deg hlt
  have := F.finrank_range_Wjets hs m l
  omega
omit hs in
theorem finrank_W_le (m : ℤ) :
    finrank k (A.W m) ≤ A.deg * (m + 1).toNat := by
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [F.finrank_W, deg, finrank_eq_card_basis F.toBasis]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show (m - F.wt i + 1).toNat ≤ (m + 1).toNat by omega))
end Frame
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
abbrev D (L : Line k) := L.d.natDegree + 1
abbrev Sheet (A : Cover L) (c : k) := A.Fiber (.id k) c
abbrev J (A : Cover L) (c : k) (l : ℕ) := Sheet A c × Fin l
abbrev Ordinary (A : Cover L) (c : k) :=
  A.IsSplitting (fun p : Sheet A c => p)
def Framed (A : Cover L) : Prop :=
  ∃ F : A.Frame (Fin A.deg), (∀ i, F.wt i ≤ D L) ∧
    ∀ i, L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ))
def jet (p : Sheet A c) (i : ℕ) : A →ₗ[k] k where
  toFun f := coeff i (A.taylor p.val f)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [taylor_smul]
theorem jet_apply (p : Sheet A c) (i : ℕ) (f : A) :
    jet p i f = coeff i (A.taylor p.val f) := rfl
theorem jet_shift (p : Sheet A c) (i j : ℕ) (f : A) :
    jet p i ((A.t - algebraMap k A c)^j * f) =
      if j ≤ i then jet p (i-j) f else 0 := by
  simp only [jet_apply, map_mul, map_pow, A.fiber_taylor_sub, coeff_X_pow_mul']
def tail (c : k) (l j : ℕ) (f : A) : J A c l → k :=
  fun i => jet i.1 (j + i.2.val) f
structure Witness (g : A) : Prop where
  clear : L.d • g ∈ A.W (D L)
  test {f : A} {n : ℤ} (hf : f ∈ A.W n) :
    Algebra.trace L.R A (f * g) ∈ L.Bdd n
section Formula
variable {ι : Type} [Fintype ι] (F : A.Frame ι) (r : ι → k[X])
theorem witness_sum (hd : ∀ i,
      L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ)))
    (hr : ∀ i, (r i).natDegree ≤ F.wt i) :
    Witness (∑ i, r i • A.traceDual F.toBasis i) where
  clear := by
    rw [Finset.smul_sum]
    refine (A.W _).sum_mem (fun i _ => ?_)
    rw [smul_comm, Algebra.smul_def]
    exact A.W_mono (show F.wt i + (D L - (F.wt i : ℤ)) ≤ D L by omega)
      (mul_mem_W (A.polynomial_mem_W (fun _ => by exact_mod_cast hr i)) (hd i))
  test {f n} hf := by
    rw [Finset.mul_sum, map_sum]
    refine (L.Bdd _).sum_mem (fun i _ => ?_)
    rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (R := k[X]) L.R,
      map_smul, smul_eq_mul, trace_traceDual]
    exact L.Bdd_mono (show F.wt i + (n - F.wt i) ≤ n by omega)
      (L.mul_mem_Bdd
        (L.algebraMap_mem_Bdd.mpr (fun _ => by exact_mod_cast hr i))
        (F.mem_W_iff.mp hf i))
private theorem reconstruct (hs : Ordinary A c)
    (z : Sheet A c → k⟦X⟧) (p : Sheet A c) :
    ∑ i, (∑ q : Sheet A c, z q * A.taylor q.1 (F i)) *
      A.taylor p.1 (A.traceDual F.toBasis i) = z p := by
  classical
  have h (q : Sheet A c) :
      ∑ i, A.taylor q.1 (F i) * A.taylor p.1 (A.traceDual F.toBasis i) =
        if q = p then 1 else 0 :=
    hs.taylor.dot F.toBasis q p
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp
end Formula
theorem witnesses (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} {z : Sheet A c → k⟦X⟧}
    (h : ∀ f ∈ A.W (m - 1 : ℤ),
      coeff m (∑ p, z p * A.taylor p.1 f) = 0) :
    ∃ g : A, Witness g ∧ ∀ p i, i ≤ m → jet p i g = coeff i (z p) := by
  obtain ⟨F, _, hd⟩ := hF
  let b (i : Fin A.deg) := ∑ p, z p * A.taylor p.1 (F i)
  let r (i : Fin A.deg) := Polynomial.taylor (-c) (trunc (m+1) (b i))
  refine ⟨_, witness_sum F r hd ?_, ?_⟩
  · intro i
    rw [Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_trunc]
    split
    · have e := h _ (A.W_mono (by omega)
        (mul_mem_W (A.shift_mem c (m-n)) (F.mem_W i)))
      simp_rw [map_mul, map_pow, A.fiber_taylor_sub,
        mul_left_comm (z _) (X ^ _), ← Finset.mul_sum] at e
      rwa [coeff_X_pow_mul', if_pos (by omega), show m-(m-n) = n by omega] at e
    · rfl
  · intro p j hj
    rw [← reconstruct F hs z p, jet_apply, ← sub_eq_zero, ← map_sub]
    refine (X_pow_dvd_iff (n := m+1)).mp ?_ j (by omega)
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, ← sub_mul, fiber_taylor_poly]
    apply dvd_mul_of_dvd_left
    change X ^ (m+1) ∣ (Polynomial.taylor c (r i) : k⟦X⟧) - b i
    refine X_pow_dvd_iff.mpr (fun k hk => ?_)
    simp [r, Polynomial.taylor_taylor, coeff_trunc, hk]
theorem Witness.zero_coeff (hs : Ordinary A c) {g : A} (hg : Witness g)
    {f : A} {n : ℕ} (hf : f ∈ A.W (n - 1 : ℤ)) :
    coeff n (∑ p : Sheet A c, A.taylor p.1 f * A.taylor p.1 g) = 0 := by
  obtain ⟨r, hr, e⟩ := L.mem_Bdd.mp (hg.test hf)
  simp_rw [← map_mul]
  rw [← hs.trace_taylor_poly e, Polynomial.map_id, Polynomial.coeff_coe]
  by_cases hz : r = 0
  · simp [hz]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  specialize hr hz
  omega
def row (c : k) (m : ℕ) (g : A) : J A c (m+1) → k :=
  fun i => jet i.1 (m-i.2.val) g
private theorem coeff_mul_split (f g : k⟦X⟧) (m j : ℕ) :
    coeff (j+m) (f*g) =
      (∑ i : Fin j, coeff (j+m-i.val) g * coeff i.val f) +
        (∑ i : Fin (m+1), coeff (m-i.val) g * coeff (j+i.val) f) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (j+m).succ = j+(m+1) from rfl, Finset.sum_range_add _ j (m+1), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm, show ∀ i, j+m-(j+i) = m-i by omega]
theorem Witness.pair (hs : Ordinary A c) {g : A} (hg : Witness g)
    {m j : ℕ} {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) :
    row c m g ⬝ᵥ tail c (m+1) j f =
      -∑ i : J A c j, jet i.1 (j + m - i.2.val) g * A.jets c j f i := by
  have h := hg.zero_coeff hs (n := j + m)
    (A.W_mono (by omega) hf)
  simp_rw [map_sum, coeff_mul_split, Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h
theorem witness_row (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} (r : J A c (m+1) → k)
    (h : ∀ f ∈ A.W (m - 1 : ℤ), r ⬝ᵥ A.jets c (m+1) f = 0) :
    ∃ g : A, Witness g ∧ row c m g = r := by
  let z (p : Sheet A c) :=
    mk (fun n => r (p, ⟨m-n, by omega⟩))
  have hz (p : Sheet A c) (i : Fin (m+1)) :
      coeff (m-i.val) (z p) = r (p, i) := by
    rw [coeff_mk]
    congr
    omega
  obtain ⟨g, hg, e⟩ := witnesses hs hF (m := m) (z := z) (by
    intro f hf
    rw [map_sum, ← h f hf, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm]
    simpa [hz, jets_apply] using coeff_mul_split (A.taylor p.1 f) (z p) m 0)
  refine ⟨g, hg, ?_⟩
  funext ⟨p, i⟩
  exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
variable {k : Type} [Field k]
structure Carry (α : AbsoluteValue k ℝ) (N : ℕ) (r : ℝ) : Prop where
  one : 1 ≤ r
  size : IsNonarchimedean α ∨ (N : ℝ) ≤ r
variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}
namespace Carry
variable (h : Carry α N r)
include h
theorem nonneg : 0 ≤ r := zero_le_one.trans h.one
theorem mono {N' : ℕ} {r' : ℝ} (hN : N' ≤ N) (hr : r ≤ r') :
    Carry α N' r' :=
  ⟨h.one.trans hr, h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩
theorem sum {ι : Type*} {s : Finset ι} {f : ι → k} (hs : s.card ≤ N)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, α (f i) ≤ M) :
    α (∑ i ∈ s, f i) ≤ r*M := by
  rcases h.size with hv | hN
  · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
    rcases Finset.eq_empty_or_nonempty s with rfl | ht
    · simpa using hM
    exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
  · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM
theorem add {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x + y) ≤ r*M := by
  simpa using h.sum (f := ![x,y]) (s := Finset.univ) (by simpa using hN)
    ((α.nonneg _).trans hx) (by intro i _; fin_cases i <;> assumption)
theorem sub {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x - y) ≤ r*M := by
  rw [sub_eq_add_neg]
  exact h.add hN hx (by rwa [α.map_neg])
end Carry
def ShortPS (α : AbsoluteValue k ℝ) (l : ℕ) (f : k⟦X⟧) (M : ℝ) : Prop :=
  ∀ i, i < l → α (coeff i f) ≤ M
variable {l : ℕ}
namespace ShortPS
theorem mono {l' : ℕ} {M' : ℝ} {f : k⟦X⟧} (hf : ShortPS α l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortPS α l' f M' :=
  fun i hi => (hf i (hi.trans_le hl)).trans hM
theorem mul {f g : k⟦X⟧} {m : ℝ}
    (hf : ShortPS α l f m) (hg : ShortPS α l g M) (h : Carry α N r) (hl : l ≤ N) :
    ShortPS α l (f*g) (r*(m*M)) := by
  intro i hi
  have hm := (α.nonneg _).trans (hf i hi)
  have hM := (α.nonneg _).trans (hg i hi)
  rw [coeff_mul]
  apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
  rintro ⟨a,b⟩ hab
  have : a+b = i := by simpa using hab
  rw [map_mul]
  exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm
end ShortPS
variable {L : Line k} {A : Cover L} {c : k} {f : A}
def ShortJet (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (f : A) (M : ℝ) : Prop :=
  ∀ p : Sheet A c, ∀ i, i < l → α (jet p i f) ≤ M
namespace ShortJet
theorem mono {l' : ℕ} {M' : ℝ} (hf : ShortJet α c l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortJet α c l' f M' :=
  fun p i hi => (hf p i (hi.trans_le hl)).trans hM
theorem jets (hf : ShortJet α c l f M) (i : J A c l) :
    α (A.jets c l f i) ≤ M :=
  hf i.1 _ i.2.isLt
theorem of_jets (hf : ∀ i, α (A.jets c l f i) ≤ M) : ShortJet α c l f M :=
  fun p i hi => hf (p, ⟨i, hi⟩)
theorem of_row {m : ℕ} (hf : ∀ i, α (row c m f i) ≤ M) : ShortJet α c (m+1) f M := by
  intro p i hi
  rw [← show m - (m-i) = i by omega]
  exact hf (p, ⟨m-i, by omega⟩)
theorem ps (hf : ShortJet α c l f M) (p : Sheet A c) :
    ShortPS α l (A.taylor p.1 f) M :=
  hf p
theorem shift {l' : ℕ} (hf : ShortJet α c l f M) (hM : 0 ≤ M) (j : ℕ)
    (hl : l' ≤ j + l) :
    ShortJet α c l' ((A.t - algebraMap k A c)^j * f) M := by
  intro p i hi
  rw [jet_shift]
  split
  · exact hf p _ (by omega)
  · simpa
theorem of_shift {l' : ℕ} {j : ℕ}
    (hf : ShortJet α c l ((A.t - algebraMap k A c)^j * f) M)
    (hl : j + l' ≤ l) : ShortJet α c l' f M := by
  intro p i hi
  simpa [jet_shift] using hf p (i+j) (by omega)
end ShortJet
def boundary (L : Line k) (c a : k) : k⟦X⟧ :=
  C a * (Polynomial.taylor c L.d : k⟦X⟧)
theorem taylor_boundary (p : Sheet A c) (a : k) (f : A) :
    A.taylor p.1 (a • L.d • f) = boundary L c a * A.taylor p.1 f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    taylor_algebraMap, fiber_taylor_poly, RingHom.id_apply, ← mul_assoc]
  rfl
structure Boundary (α : AbsoluteValue k ℝ) (L : Line k) (c a : k) (l : ℕ)
    (r : ℝ) : Prop where
  unit : IsUnit (boundary L c a)
  short : ShortPS α l (boundary L c a) r
  inv : ShortPS α l (boundary L c a)⁻¹ r
namespace Boundary
variable {a : k} (hb : Boundary α L c a l r)
include hb
theorem mono {l' : ℕ} {r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    Boundary α L c a l' r' :=
  ⟨hb.unit, hb.short.mono hl hr, hb.inv.mono hl hr⟩
theorem forward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l f M) :
    ShortJet α c l (a • L.d • f) (r*(r*M)) := by
  intro p i hi
  rw [jet_apply, taylor_boundary]
  exact hb.short.mul (hf.ps p) h hl i hi
theorem backward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l (a • L.d • f) M) :
    ShortJet α c l f (r*(r*M)) := by
  intro p i hi
  have := hb.inv.mul (hf.ps p) h hl i hi
  rwa [taylor_boundary, ← mul_assoc, PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
    one_mul] at this
end Boundary
structure Local (α : AbsoluteValue k ℝ) (A : Cover L) (c : k)
    (l : ℕ) (r : ℝ) : Prop where
  ord : Ordinary A c
  frame : Framed A
  carry : Carry α (l*(A.deg+1)) r
  boundary : ∃ a, Boundary α L c a l r
  grow {n : ℕ} (hn : n < l) {f : A} (hf : f ∈ A.W n) {M : ℝ}
    (hM : 0 ≤ M) (hs : ShortJet α c (n+1) f M) :
    ShortJet α c l f (r*M)
namespace Local
variable (h : Local α A c l r)
include h
theorem one : 1 ≤ r := h.carry.one
theorem nonneg : 0 ≤ r := h.carry.nonneg
theorem carry_l : Carry α l r :=
  h.carry.mono (by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl
theorem carry_j {j : ℕ} (hj : j ≤ l) :
    Carry α (Fintype.card (J A c j)) r := by
  refine h.carry.mono ?_ le_rfl
  rw [Fintype.card_prod, Fintype.card_fin, h.ord.card, Nat.mul_comm]
  exact Nat.mul_le_mul hj (by omega)
theorem witness (hl : D L < l) {g : A} (hg : Witness g) (hM : 0 ≤ M)
    (hs : ShortJet α c (D L + 1) g M) :
    ShortJet α c l g (r^5*M) := by
  obtain ⟨a, hb⟩ := h.boundary
  have := (hb.mono hl le_rfl).forward h.carry_l hl hs
  have hr := h.nonneg
  have := h.grow hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
  exact (hb.backward h.carry_l le_rfl this).mono le_rfl (by apply le_of_eq; ring)
theorem dual_tail {m j : ℕ} (hm : D L ≤ m) (hl : j + m < l)
    (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    {t : J A c (m+1) → k}
    (ht : ∀ x ∈ A.W (m-1 : ℤ), t ⬝ᵥ A.jets c (m+1) x = 0)
    (hb : ∀ i, α (t i) ≤ 1) :
    α (t ⬝ᵥ tail c (m+1) j f) ≤ r^6*M := by
  obtain ⟨g, hg, rfl⟩ := witness_row h.ord h.frame t ht
  have hgs : ShortJet α c l g (r^5) := by
    simpa only [mul_one] using h.witness (by omega) hg zero_le_one
      ((ShortJet.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
  rw [hg.pair h.ord hf, α.map_neg, show r^6*M = r*(r^5*M) by ring]
  have hr := h.nonneg
  refine (h.carry_j (j := j) (by omega)).sum (by simp) (by positivity)
    (fun i _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hgs _ _ (by omega)) (hs.jets i) (α.nonneg _) (by positivity)
end Local
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {α : AbsoluteValue k ℝ} {l : ℕ} {r : ℝ}
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover
open scoped Classical
section Retraction
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
structure Retraction (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k)) where
  back : (I → k) →ₗ[k] V
  left : ∀ x, back (f x) = x
  bound : ∀ j i, α (f (back (Pi.single j 1)) i) ≤ 1
  diff : ∀ j i, α ((Pi.single j 1 : I → k) i - f (back (Pi.single j 1)) i) ≤ 1
namespace Retraction
theorem exists_of_injective [Finite I] (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k))
    (hf : Function.Injective f) : Nonempty (Retraction α f) := by
  obtain ⟨p, hp, hb, hd⟩ := Arith.Gauge.exists_retraction α f hf
  exact ⟨p, hp, hb, hd⟩
variable {α : AbsoluteValue k ℝ} {f : V →ₗ[k] (I → k)} (p : Retraction α f)
def mat (i j : I) : k :=
  f (p.back (Pi.single j 1)) i
def diffMat (i j : I) : k :=
  (Pi.single j 1 : I → k) i - p.mat i j
variable [Fintype I]
theorem mul (x : I → k) (i : I) :
    p.mat i ⬝ᵥ x = f (p.back x) i := by
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j (1:k) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp [Finset.sum_apply, mat, dotProduct, mul_comm]
theorem diff_mul (x : I → k) (i : I) :
    p.diffMat i ⬝ᵥ x = x i - f (p.back x) i := by
  rw [← p.mul]
  simp [diffMat, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
theorem kill (x : V) (i : I) :
    p.diffMat i ⬝ᵥ f x = 0 := by
  rw [p.diff_mul, p.left, sub_self]
theorem error_le {x y : I → k} {r M : ℝ}
    (h : Carry α (Fintype.card I) r) (hM : 0 ≤ M)
    (hy : ∀ i, α (x i - y i) ≤ M) (i : I) :
    α (f (p.back x) i - f (p.back y) i) ≤ r*M := by
  rw [← p.mul, ← p.mul, ← dotProduct_sub, dotProduct]
  apply h.sum (by simp) hM
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)
end Retraction
end Retraction
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
abbrev window (A : Cover L) (c : k) (m : ℕ) :
    A.W (m-1 : ℤ) →ₗ[k] (J A c (m+1) → k) :=
  A.Wjets (m-1 : ℤ) c (m+1)
theorem Framed.window_injective (hF : Framed A) (hs : Ordinary A c) (m : ℕ) :
    Function.Injective (window A c m) := by
  obtain ⟨F, _⟩ := hF
  exact F.Wjets_injective hs (by omega)
namespace Local
variable {α : AbsoluteValue k ℝ} {l m j : ℕ} {r M : ℝ}
variable (h : Local α A c l r)
include h
theorem tail_error (p : Retraction α (window A c m)) (hm : D L ≤ m) (hl : j + m < l)
    {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    (i : J A c (m+1)) :
    α (tail c (m+1) j f i - window A c m (p.back (tail c (m+1) j f)) i) ≤ r^6*M := by
  rw [← p.diff_mul]
  exact h.dual_tail hm hl hf hM hs (fun x hx => p.kill ⟨x, hx⟩ i) (fun k => p.diff k i)
private theorem lift_core (p : Retraction α (window A c m))
    (hm : D L ≤ m) (hl : j + m < l)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W (m - 1 + (j : ℤ)), A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨F, hw, _⟩ := h.frame
  obtain ⟨f, he⟩ := F.Wjets_surjective (m := m - 1 + (j : ℤ)) h.ord
    (by intro i; have := hw i; omega) y
  rw [Wjets_apply] at he
  have hs : ShortJet α c j (f : A) M := ShortJet.of_jets (by rwa [he])
  let g := p.back (tail c (m+1) j (f : A))
  let x := (f : A) - (A.t - algebraMap k A c)^j * (g : A)
  have hx : x ∈ A.W (m - 1 + (j : ℤ)) :=
    Submodule.sub_mem _ f.property (A.W_mono (by omega)
      (mul_mem_W (A.shift_mem c j) g.property))
  have he' : A.jets c j x = y := by
    simp [x, jets_shift_zero, he]
  refine ⟨x, hx, he', ?_⟩
  rw [show r^7*M = r*(r^6*M) by ring]
  refine h.grow hl (A.W_mono (by omega) hx) (by have := h.nonneg; positivity) ?_
  intro q i hi
  dsimp [x]
  rw [map_sub, jet_shift]
  split
  · have := h.tail_error p hm hl f.property hM hs (q, ⟨i-j, by omega⟩)
    change α (jet q (j + (i-j)) f - jet q (i-j) g) ≤ _ at this
    rwa [show j + (i-j) = i by omega] at this
  · rw [sub_zero]
    exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))
theorem retraction (m : ℕ) : Nonempty (Retraction α (window A c m)) :=
  Retraction.exists_of_injective α _ (h.frame.window_injective h.ord m)
theorem lift {n : ℤ} (hl : j + D L < l)
    (hn : L.d.natDegree + (j : ℤ) ≤ n)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W n, A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨p⟩ := h.retraction (D L)
  obtain ⟨x, hx, hxx⟩ := h.lift_core p le_rfl hl y hM hy
  exact ⟨x, A.W_mono (by unfold D; omega) hx, hxx⟩
end Local
end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end
section
open scoped TensorProduct in
private theorem z7TensorInd199 {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa only [TensorProduct.zero_tmul] using tmul 0 0) tmul add
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost.Short
open Cover
open scoped TensorProduct
variable {k : Type} [Field k] {L : Line k} {A T : Cover L} {c : k} {b : ℕ}
def column (A : Cover L) (b : ℕ) (q : Sheet T c) (j : ℕ) :
    TW A T b →ₗ[k] A.W b :=
  (TensorProduct.rid k _).toLinearMap.comp <|
    TensorProduct.map LinearMap.id ((jet q j).comp (T.W b).subtype)
def bi (p : Sheet A c) (q : Sheet T c) (i j : ℕ) :
    TW A T b →ₗ[k] k :=
  (jet p i).comp ((A.W b).subtype.comp (column A b q j))
section
variable (p : Sheet A c) (q : Sheet T c)
theorem bi_eq_column (i j : ℕ) (z : TW A T b) :
    bi p q i j z = jet p i (column A b q j z) := rfl
theorem bi_tmul (i j : ℕ) (x : A.W b) (y : T.W b) :
    bi p q i j (x ⊗ₜ y) = jet p i x * jet q j y := by
  simp [bi, column, mul_comm]
def flip (z : TW A T b) : TW T A b :=
  TensorProduct.comm k _ _ z
theorem bi_flip (i j : ℕ) (z : TW A T b) :
    bi q p j i (flip z) = bi p q i j z := by
  unfold flip
  induction z using z7TensorInd199 with
  | tmul => simp [bi_tmul, mul_comm]
  | add _ _ ih ih' => simp [ih, ih']
theorem bi_diff (i j : ℕ) (w : TW A T b) :
    bi p q i j (diff A T c b w) =
      (if 1 ≤ i then bi p q (i-1) j w else 0) -
      (if 1 ≤ j then bi p q i (j-1) w else 0) := by
  induction w using z7TensorInd199 with
  | tmul =>
    simp only [diff_tmul, map_sub, bi_tmul, up_apply, raise, shift_apply, centered, jet_shift]
    split_ifs <;> simp
  | add _ _ ih ih' =>
    simp only [map_add, ih, ih']
    split_ifs <;> abel
theorem bi_zero_of_diff {w : TW A T b} (hw : diff A T c b w = 0) (i j : ℕ) :
    bi p q i j w = 0 := by
  have h (i j : ℕ) := bi_diff p q (i+1) j w
  simp [hw] at h
  induction j generalizing i with
  | zero => simpa using (h i 0).symm
  | succ j ih => simpa [ih] using (h i (j+1)).symm
def db (z : TW A T b) (n : ℕ) : k :=
  ∑ j ∈ Finset.range (n+1), bi p q (n-j) j z
def part (z : TW A T b) (i j : ℕ) : k :=
  ∑ v ∈ Finset.range (j+1), bi p q (i+j+1-v) v z
theorem db_flip (z : TW A T b) (n : ℕ) :
    db q p (flip z) n = db p q z n := by
  unfold db
  simp_rw [bi_flip]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [show n+1-1-v = n-v by omega, show n-(n-v)=v by omega]
theorem part_add_flip (z : TW A T b) (i j : ℕ) :
    part p q z i j + part q p (flip z) j i = db p q z (i+j+1) := by
  unfold part db
  rw [show i+j+1+1 = (j+1)+(i+1) by omega, Finset.sum_range_add _ (j+1) (i+1)]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [bi_flip]
  congr 2 <;> omega
theorem part_succ (z : TW A T b) (i j : ℕ) :
    bi p q (i+1) (j+1) z = part p q z i (j+1) - part p q z (i+1) j := by
  rw [part, Finset.sum_range_succ, part,
    show i+(j+1)+1 - (j+1) = i+1 by omega,
    show i+(j+1) = i+1+j by omega, add_sub_cancel_left]
theorem part_zero (z : TW A T b) (i : ℕ) :
    bi p q (i+1) 0 z = part p q z i 0 := by simp [part]
theorem part_last (z : TW A T b) (j : ℕ) :
    bi p q 0 (j+1) z = db p q z (j+1) - part p q z 0 j := by
  rw [db, Finset.sum_range_succ, part, zero_add, Nat.sub_self, add_sub_cancel_left]
def stack (z : TW A T b) (j : ℕ) : A :=
  ∑ v ∈ Finset.range (j+1), centered A c ^ v * (column A b q v z : A)
theorem stack_mem (z : TW A T b) (j : ℕ) :
    stack q z j ∈ A.W (b - 1 + ((j+1 : ℕ) : ℤ)) := by
  refine (A.W _).sum_mem (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  exact A.W_mono (by omega)
    (mul_mem_W (A.shift_mem c v) (column A b q v z).property)
theorem jet_stack_head (z : TW A T b) (j : ℕ) {n : ℕ} (hn : n < j+1) :
    jet p n (stack q z j) = db p q z n := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, db]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp; omega
theorem jet_stack_tail (z : TW A T b) (i j : ℕ) :
    jet p (j+1+i) (stack q z j) = part p q z i j := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, part]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [if_pos (by omega), show j+1+i=i+j+1 by omega]
end
section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)
theorem jet_diag (z : TW A T b) (q : Sheet T c) (s : I) (n : ℕ) :
    jet q n (diag f b z s) = db (pullFiber (f s) q) q z n := by
  induction z using z7TensorInd199 with
  | add _ _ ih ih' =>
    simp only [map_add, Pi.add_apply, Submodule.coe_add, ih, ih', db,
      Finset.sum_add_distrib]
  | tmul x y =>
    rw [diag_tmul, jet_apply, map_mul, ← A.taylor_pull, mul_comm,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [bi_tmul]
    exact mul_comm ..
variable {f} {α : AbsoluteValue k ℝ} {l : ℕ} {M : ℝ}
def DiagSmall (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (z : TW A T b) (M : ℝ) : Prop :=
  ∀ (p : Sheet A c) (q : Sheet T c) n, n < l → α (db p q z n) ≤ M
theorem DiagSmall.flip' {z : TW A T b} (h : DiagSmall α c l z M) :
    DiagSmall α c l (flip z) M := by
  intro q p n hn
  rw [db_flip]
  exact h p q n hn
theorem diagSmall_of_splits [IsAlgClosed k] (hf : Cover.Splits f)
    {z : TW A T b} (h : ∀ s, ShortJet α c l (diag f b z s : T) M) :
    DiagSmall α c l z M := by
  intro p q n hn
  obtain ⟨s, hs⟩ := (hf q).surjective p
  change pullFiber _ _ = _ at hs
  rw [← hs, ← jet_diag]
  exact h s q n hn
end Diagonal
abbrev testLow (A : Cover L) (c : k) (b : ℕ) :=
  A.Wjets b c (b+1+1)
section Estimate
variable {α : AbsoluteValue k ℝ} {l : ℕ} {r M : ℝ}
theorem exists_retLow (hA : Local α A c l r) (b : ℕ) :
    Nonempty (Retraction α (testLow A c b)) := by
  have := hA.retraction (b+1)
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
def table (z : TW A T b) (p : J A c (b+1)) (q : J T c (b+1)) :=
  part p.1 q.1 z p.2 q.2
theorem column_error (hA : Local α A c l r) (hm : D L ≤ b) (hl : b+b+1 < l)
    {z : TW A T b} (hM : 0 ≤ M) (hz : DiagSmall α c l z M)
    (p : Retraction α (window A c b)) (i : J A c (b+1)) (j : J T c (b+1)) :
    α (table z i j - window A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have et : tail c (b+1) (j.2.val+1) (stack j.1 z j.2) = (table z · j) :=
    funext fun _ => jet_stack_tail ..
  have := hA.tail_error p hm (by omega) (stack_mem j.1 z j.2) hM
    (fun q n hn => by rw [jet_stack_head _ _ _ _ hn]; exact hz q j.1 n (by omega)) i
  rwa [et] at this
theorem column_error' (hA : Local α A c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∀ (p : Retraction α (testLow A c b)) i j,
    α (table z i j - testLow A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have := column_error hA hm hl hM hz
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
open scoped Classical
def byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b) : TW A T b :=
  letI : DecidableEq (J A c (b+1+1)) := fun _ _ => Classical.propDecidable _
  ∑ i, p.back (Pi.single i 1) ⊗ₜ x i
theorem bi_byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b)
    (i : J A c (b+1+1)) (j : J T c (b+1+1)) :
    bi i.1 j.1 i.2 j.2 (byRows p x) =
      testLow A c b (p.back (fun u => testLow T c b (x u) j)) i := by
  rw [byRows, map_sum, ← p.mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [bi_tmul]
  rfl
theorem rows_exist (hT : Local α T c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) (i : J A c (b+1+1)) :
    ∃ x : T.W b, ∀ j, α (table z i j - testLow T c b x j) ≤ r^7*M := by
  obtain ⟨p⟩ := exists_retLow hT b
  refine ⟨-p.back (table (flip z) · i), fun j => ?_⟩
  have hh := column_error' hT hm hl hM hz.flip' p j i
  have e : table z i j + table (flip z) j i = db i.1 j.1 z (i.2.val+j.2.val+1) :=
    part_add_flip ..
  rw [map_neg, Pi.neg_apply, eq_sub_of_add_eq e, sub_neg_eq_add,
    show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel, show r^7*M = r*(r^6*M) by ring]
  exact hT.carry_l.sub (by omega) ((hz _ _ _ (by omega)).trans
    (le_mul_of_one_le_left hM (one_le_pow₀ hT.one))) hh
theorem close_table (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (i : J A c (b+1+1)) (j : J T c (b+1+1)),
      α (table z i j - bi i.1 j.1 i.2 j.2 w) ≤ r^9*M := by
  choose x hx using rows_exist hT hm hl hM hz
  obtain ⟨p⟩ := exists_retLow hA b
  refine ⟨byRows p x, fun i j => ?_⟩
  let y := (table z · j)
  let y' := fun u => testLow T c b (x u) j
  have hr := hA.nonneg
  have hh : α (testLow A c b (p.back y) i - testLow A c b (p.back y') i) ≤ r^8*M := by
    rw [show r^8*M = r*(r^7*M) by ring]
    exact p.error_le (hA.carry_j (by omega)) (by positivity) (fun i => hx i j) _
  rw [bi_byRows, ← sub_add_sub_cancel (table z i j) (testLow A c b (p.back y) i),
    show r^9*M = r*(r^8*M) by ring]
  exact hA.carry_l.add (by omega) ((column_error' hA hm hl hM hz p i j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.one (by decide)) hM)) hh
theorem division (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1) (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (p : Sheet A c) (q : Sheet T c) i j,
      i ≤ b+1 → j ≤ b+1 →
      α (bi p q i j (z - diff A T c b w)) ≤ r^10*M := by
  obtain ⟨w,hw⟩ := close_table hA hT hm hl hM hz
  refine ⟨w, fun p q i j hi hj => ?_⟩
  have hp (u v : ℕ) (hu : u ≤ b+1) (hv : v ≤ b+1) :
      α (part p q z u v - bi p q u v w) ≤ r^9*M :=
    hw (p, ⟨u, by omega⟩) (q, ⟨v, by omega⟩)
  have hd (n : ℕ) (hn : n < l) : α (db p q z n) ≤ r^9*M :=
    (hz p q n hn).trans (le_mul_of_one_le_left hM (one_le_pow₀ hA.one))
  have hm' := le_mul_of_one_le_left
    (mul_nonneg (pow_nonneg hA.nonneg 9) hM) hA.one
  rw [map_sub, bi_diff, show r^10*M = r*(r^9*M) by ring]
  cases i <;> cases j <;> simp
  · simpa [db] using (hd 0 (by omega)).trans hm'
  · rw [part_last, show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel]
    exact hA.carry_l.sub (by omega) (hd _ (by omega)) (hp _ _ hi (by omega))
  · rw [part_zero]
    exact (hp _ _ (by omega) hj).trans hm'
  · rw [part_succ, sub_sub_sub_comm]
    exact hA.carry_l.sub (by omega) (hp _ _ (by omega) hj) (hp _ _ hi (by omega))
end Estimate
open Arith.Gauge
variable {P : Type} [System P k]
abbrev len (L : Line k) := top L + 2
structure Station (v : P) (A : Cover L) (c : k) (r : ℝ) : Prop
    extends Local (abv v) A c (len L) r where
  bdry : Boundary (abv v) L c 1 (len L) r
  size : ∀ m : ℕ, m ≤ twistCap L * (A.deg + 1) →
    Real.exp (arch v (Real.log m)) ≤ r
def jetGauge (A : Cover L) (c : k) (n l : ℕ) (v : P) : A.W n → ℝ :=
  test v (A.Wjets n c l)
abbrev gw (A : Cover L) (c : k) (n : ℕ) (v : P) :=
  jetGauge A c n (n+1) v
abbrev gtw (A T : Cover L) (c : k) (n : ℕ) (v : P) : TW A T n → ℝ :=
  tensor v (gw A c n v) (gw T c n v)
abbrev gh (A : Cover L) (c : k) (v : P) : H A → ℝ :=
  quotient (gw A c (B L) v) (toH A)
variable {I : Type}
def gi (f : I → A →ₐ[L.R] T) (c : k) (v : P) (z : Image f) : ℝ :=
  copies (gw T c (top L) v) z.val
variable {f : I → A →ₐ[L.R] T}
abbrev Contains.ge (hc : Contains f) (c : k) (v : P) : hc.Edge → ℝ :=
  quotient (gi f c v) hc.toEdge
variable {n l : ℕ} {v : P}
theorem gw_semi : IsSeminorm v (gw A c n v) := isSeminorm_test ..
theorem imageSemi [Finite I] (v : P) (c : k) (f : I → A →ₐ[L.R] T) : IsSeminorm v (gi f c v) := by
  have h := IsSeminorm.copies (ι := I) (gw_semi (A := T) (c := c) (n := top L) (v := v))
  refine ⟨fun z => h.nonneg z.val,fun z w => h.add_le z.val w.val,fun a z => h.smul a z.val,?_⟩
  exact fun hv z w => h.nonarch hv z.val w.val
theorem short_jetGauge (c : k) (l : ℕ) (v : P) (x : A.W n) :
    ShortJet (abv v) c l x.val (jetGauge A c n l v x) :=
  ShortJet.of_jets (fun i => le_test v (A.Wjets n c l) x i)
theorem short_gw (c : k) (v : P) (x : A.W n) :
    ShortJet (abv v) c (n+1) x.val (gw A c n v x) :=
  short_jetGauge c _ v x
theorem jetGauge_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c l x.val M) :
    jetGauge A c n l v x ≤ M :=
  test_le hM hx.jets
theorem gw_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c (n+1) x.val M) :
    gw A c n v x ≤ M := jetGauge_le hM hx
theorem jets_inj [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Function.Injective (A.Wjets n c l) := by
  obtain ⟨F, _⟩ := Frameable.exists_good (A := A)
  exact F.Wjets_injective hA (by omega)
section Good
variable (P) [Laws P]
theorem jetGauge_good [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Good (P := P) (jetGauge A c n l) :=
  good_test (jets_inj hA hl)
theorem gw_good [Frameable A] (hA : Ordinary A c) (n : ℕ) :
    Good (P := P) (gw A c n) :=
  jetGauge_good P hA (by omega)
theorem gh_good [Frameable A] (hA : Ordinary A c) :
    Good (P := P) (gh A c) :=
  (gw_good P hA _).quotient (toH_surjective _)
theorem gtw_good [Frameable A] [Frameable T] (hA : Ordinary A c)
    (hT : Ordinary T c) (n : ℕ) :
    Good (P := P) (gtw A T c n) :=
  (gw_good P hA n).tensor (gw_good P hT n)
variable [Frameable T] [Finite I]
theorem gi_good (f : I → A →ₐ[L.R] T) (hT : Ordinary T c) :
    Good (P := P) (gi f c) :=
  (gw_good P hT _).copies.submodule (Image f)
theorem Contains.ge_good (hc : Contains f) (hT : Ordinary T c) :
    Good (P := P) (hc.ge c) :=
  (gi_good P f hT).quotient hc.toEdge_surjective
end Good
theorem gw_shift (v : P) {j m : ℕ} (he : j + m = n) (x : A.W m) :
    gw A c n v (A.Wshift c j (by omega) x) = gw A c m v x := by
  apply le_antisymm
  · refine gw_le (gw_semi.nonneg _) ?_
    rw [Wshift_val]
    exact (short_gw c v x).shift (gw_semi.nonneg _) _ (by omega)
  · refine gw_le (gw_semi.nonneg _) ?_
    have := short_gw c v (n := n) (A.Wshift c j (by omega) x)
    rw [Wshift_val] at this
    exact this.of_shift (by omega)
theorem gw_jets (v : P) {j : ℕ} (hj : j ≤ n+1) (x : A.W n) :
    Arith.Gauge.sup v (A.Wjets n c j x) ≤ gw A c n v x :=
  jetGauge_le (gw_semi.nonneg _) ((short_gw c v x).mono hj le_rfl)
namespace Station
variable {r : ℝ} (hA : Station v A c r)
include hA
theorem expand (hn : n < len L) (x : A.W n) :
    ShortJet (abv v) c (len L) x.val (r*gw A c n v x) :=
  hA.grow hn x.property (gw_semi.nonneg _) (short_gw c v x)
theorem gw_long (hn : n < len L) (hl : l ≤ len L) (x : A.W n) :
    jetGauge A c n l v x ≤ r*gw A c n v x :=
  jetGauge_le (mul_nonneg hA.nonneg (gw_semi.nonneg _)) ((hA.expand hn x).mono hl le_rfl)
theorem jets_lift (hn : n < len L) {j : ℕ} (hj : j + D L ≤ n)
    (y : J A c j → k) :
    ∃ x : A.W n, A.Wjets n c j x = y ∧
      gw A c n v x ≤ r^7*Arith.Gauge.sup v y := by
  obtain ⟨x, hx, he, hs⟩ := hA.lift (lt_of_le_of_lt hj hn)
    (n := n) (by unfold D at hj; omega) y (sup_nonneg v y)
    (Arith.Gauge.le_sup v y)
  exact ⟨⟨x, hx⟩, he, gw_le
    (mul_nonneg (pow_nonneg hA.nonneg _) (sup_nonneg ..)) (hs.mono hn le_rfl)⟩
theorem punct_le {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c n v (mulPunct A h x) ≤ r^3 * gw A c m v x := by
  have ht := hA.bdry.forward hA.carry_l le_rfl (hA.expand (by omega) x)
  rw [one_smul, Algebra.smul_def] at ht
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact ht.mono hn (le_of_eq (by ring))
theorem le_punct {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c m v x ≤ r^3 * gw A c n v (mulPunct A h x) := by
  have ht : ShortJet (abv v) c (len L) ((1:k) • L.d • x.val)
      (r*gw A c n v (mulPunct A h x)) := by
    rw [one_smul, Algebra.smul_def]
    exact hA.expand hn (mulPunct A h x)
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact (hA.bdry.backward hA.carry_l le_rfl ht).mono (by omega)
    (le_of_eq (by ring))
omit hA in
theorem bulk_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (x : I → T.W (mid L)) :
    gi f c v (hc.bulk x) ≤ r^3 * copies (gw T c (mid L) v) x := by
  have hr := pow_nonneg hT.nonneg 3
  refine copies_le (mul_nonneg hr (gw_semi.copies.nonneg x)) (fun i => ?_)
  rw [hc.bulk_apply]
  exact (hT.punct_le _ (show top L < len L by unfold len; omega) _).trans
    (mul_le_mul_of_nonneg_left (le_copies _ _ i) hr)
theorem onto_tmul (hT : Station v T c r) (f : I → A →ₐ[L.R] T)
    (x : A.W (B L)) (y : T.W (B L)) :
    gi f c v (onto f (x ⊗ₜ y)) ≤
      r^3 * (gw A c (B L) v x * gw T c (B L) v y) := by
  have hr := mul_nonneg (pow_nonneg hA.nonneg 3)
    (mul_nonneg ((gw_semi (c := c) (v := v)).nonneg x)
      ((gw_semi (c := c) (v := v)).nonneg y))
  refine copies_le hr (fun i => gw_le hr (fun q n hn => ?_))
  change abv v (jet q n (diag f _ (x ⊗ₜ y) i)) ≤ _
  rw [diag_tmul, jet_apply, map_mul, ← taylor_pull]
  have hl : B L < len L := by unfold len top; omega
  exact (((hA.expand hl x).ps (pullFiber (f i) q)).mul ((hT.expand hl y).ps q)
    hA.carry_l le_rfl n (by unfold len; omega)).trans (le_of_eq (by ring))
set_option maxHeartbeats 450000 in
theorem descent_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (e : H A ⊗[k] H T →ₗ[k] hc.Edge)
    (he : ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)))
    (z : H A ⊗[k] H T) :
    hc.ge c v (e z) ≤ r^3 * tensor v (gh A c v) (gh T c v) z := by
  have hg : IsSeminorm v (gi f c v) :=
    imageSemi v c f
  refine map_le_tensor_quotient gw_semi gw_semi (toH_surjective A)
    (toH_surjective T) (hg.quotient hc.toEdge_surjective) e (pow_nonneg hA.nonneg _)
    (fun x y => ?_) z
  rw [he]
  exact (hg.quotient_le _ _).trans (hA.onto_tmul hT f ..)
theorem sub_le {V : Type} [AddCommGroup V] [Module k V] {g : V → ℝ}
    (hg : IsSeminorm v g) {x y : V} {M : ℝ} (hx : g x ≤ M) (hy : g y ≤ M) :
    g (x-y) ≤ r*M := by
  have hM := (hg.nonneg x).trans hx
  have := hg.sum_bound' (f := ![x,-y]) hM (by
    intro i
    fin_cases i <;> simpa [hg.map_neg])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA.size 2 ?_) hM)
  · simpa [sub_eq_add_neg]
  · rw [Nat.mul_add, Nat.mul_one]; unfold twistCap D; omega
theorem up_le (hn : n+1 < len L) (x : A.W n) :
    gw A c (n+1) v (up A n x) ≤ r*gw A c n v x :=
  gw_le (mul_nonneg hA.nonneg (gw_semi.nonneg _))
    ((hA.expand (by omega) x).mono hn le_rfl)
omit hA in
theorem raise_eq (c : k) (v : P) (x : A.W n) :
    gw A c (n+1) v (raise A c n x) = gw A c n v x := by
  have e : raise A c n x = A.Wshift c 1 (by omega) x := by
    ext; rw [raise, shift_apply, Wshift_val]
  rw [e, gw_shift _ (by omega)]
theorem diff_le (hT : Station v T c r) (hn : n+1 < len L)
    (w : TW A T n) :
    gtw A T c (n+1) v (diff A T c n w) ≤ r^2 * gtw A T c n v w := by
  have hg : IsSeminorm v (gtw A T c (n+1) v) := isSeminorm_tensor ..
  refine hg.map_le_mul_tensor _ (sq_nonneg r) (fun x y => ?_) w
  rw [diff_tmul, sq, mul_assoc]
  apply hA.sub_le hg
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hT.up_le hn y) (gw_semi.nonneg x)
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA.up_le hn x) (gw_semi.nonneg y)
theorem gtw_le [Frameable A] (hn : n < twistCap L)
    {z : TW A T n} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ (p : Sheet A c) (q : Sheet T c) i j, i ≤ n → j ≤ n →
      abv v (bi p q i j z) ≤ M) :
    gtw A T c n v z ≤ r*M := by
  refine (tensor_test_test_le (jets_inj hA.ord (lt_add_one n)) (T.Wjets n c (n+1))
    (fun i j => bi i.1 j.1 i.2 j.2) (fun i j x y => bi_tmul _ _ _ _ x y)
    v z hM (fun i j => hz _ _ _ _ (by omega) (by omega))).trans ?_
  refine mul_le_mul_of_nonneg_right (hA.size _ ((dim_bound A hn).trans ?_)) hM
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
section Strict
variable [IsAlgClosed k] [Finite I] [Frameable A]
variable (hT : Station v T c r) (hf : Cover.Splits f)
include hT hf
set_option maxHeartbeats 450000 in
theorem approx (z : TW A T (B L)) :
    ∃ w : TW A T (pred L),
      gtw A T c (B L) v (z - diff A T c (pred L) w)
      ≤ r^12 * gi f c v (onto f z) := by
  have hi : IsSeminorm v (gi f c v) := imageSemi v c f
  have hm := mul_nonneg hA.nonneg (hi.nonneg (onto f z))
  have hz : DiagSmall (abv v) c (len L) z (r * gi f c v (onto f z)) := by
    refine diagSmall_of_splits hf (fun s => ?_)
    have htop : top L < len L := by unfold len; omega
    exact (hT.expand htop _).mono le_rfl (mul_le_mul_of_nonneg_left
      (le_copies _ (diag f (B L) z) s) hA.nonneg)
  obtain ⟨w, hw⟩ := division (b := pred L) hA.toLocal hT.toLocal
    (by change D L ≤ B L; unfold B; omega)
    (by change top L + 1 < top L + 2; omega) hm hz
  have hl : B L < twistCap L := by unfold B twistCap D; omega
  exact ⟨w, (hA.gtw_le hl (mul_nonneg (pow_nonneg hA.nonneg _) hm) hw).trans
    (le_of_eq (by ring))⟩
omit hA hT hf [IsAlgClosed k] [Finite I] [Frameable A] in
theorem onto_diff (w : TW A T (pred L)) :
    onto f (diff A T c (pred L) w) = 0 :=
  Subtype.ext (diag_diff ..)
theorem onto_lift (y : Image f) :
    ∃ x, onto f x = y ∧
      gtw A T c (B L) v x ≤ r^12 * gi f c v y := by
  have hs : Function.Surjective (onto f) := LinearMap.surjective_rangeRestrict _
  obtain ⟨z,rfl⟩ := hs y
  obtain ⟨w, hw⟩ := hA.approx hT hf z
  exact ⟨_, by rw [map_sub, onto_diff]; exact sub_zero (onto f z), hw⟩
variable [Laws P] [Frameable T]
omit hf [IsAlgClosed k] [Finite I] in
theorem diff_injective :
    Function.Injective (diff A T c (pred L)) := by
  refine (injective_iff_map_eq_zero _).mpr (fun w hw => ?_)
  have hg := (gtw_good P hA.ord hT.ord (pred L)).isGauge v
  apply (hg.zero_iff _).mp
  refine le_antisymm ?_ (hg.nonneg _)
  simpa using hA.gtw_le (n := pred L) (z := w)
    (by unfold pred twistCap D; omega) (le_refl 0) (by
      intros; rw [bi_zero_of_diff _ _ hw, map_zero])
theorem ker_onto :
    LinearMap.ker (onto f) = LinearMap.range (diff A T c (pred L)) := by
  ext z : 1
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := hA.approx hT hf z
    rw [hz, (gi_good P f hT.ord).map_zero, mul_zero] at hw
    have hg := (gtw_good P hA.ord hT.ord (B L)).isGauge v
    exact ⟨w, (sub_eq_zero.mp ((hg.zero_iff _).mp (le_antisymm hw (hg.nonneg _)))).symm⟩
  · rintro ⟨w,rfl⟩; exact onto_diff w
end Strict
end Station
end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial
open scoped NNReal
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type*} [NormedField Ω] (ι : k →+* Ω) (c : Ω) (r : ℝ)
def spectralAt (x : A) : ℝ :=
  max 0 (⨆ p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r}, ‖p.1 x‖)
def spectral : A → ℝ := A.spectralAt ι 0 1
theorem spectralAt_nonneg (x : A) : 0 ≤ A.spectralAt ι c r x := le_max_left ..
theorem spectral_nonneg (x : A) : 0 ≤ A.spectral ι x := spectralAt_nonneg ..
private theorem poly_bdd (f : k[X]) :
    ∃ M : ℝ≥0, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p (algebraMap _ _ f)‖ ≤ M := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨M,hM⟩ := hf; obtain ⟨N,hN⟩ := hg
    refine ⟨M+N, fun p hp => ?_⟩
    rw [_root_.map_add, _root_.map_add]
    exact (norm_add_le ..).trans (add_le_add (hM p hp) (hN p hp))
  | monomial n a =>
    refine ⟨‖ι a‖₊ * (r.toNNReal + ‖c‖₊)^n, fun p hp => ?_⟩
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, ← A.t_eq,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, _root_.map_mul,
        _root_.map_pow, Sol.commutes, norm_mul, norm_pow]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, coe_nnnorm]
    gcongr
    calc
      ‖A.z p‖ = ‖(A.z p - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (hp.trans (le_max_left ..)) le_rfl)
private theorem pt_bdd {x : A} (hx : x ∈ A.reg) :
    ∃ M : ℝ, ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M := by
  obtain ⟨f,hf,hx⟩ := hx
  choose M hM using poly_bdd A ι c r
  let m := (Finset.range f.natDegree).sup fun i => M (f.coeff i)
  refine ⟨(m : ℝ) + 1, fun p hp => ?_⟩
  let g := p.toRingHom.comp (algebraMap k[X] A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  have h : (f.map g).cauchyBound ≤ m + 1 := by
    rw [cauchyBound, (hf.map g).leadingCoeff, nnnorm_one, div_one, hf.natDegree_map]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact le_trans (show ‖g (f.coeff i)‖₊ ≤ M (f.coeff i) from hM _ p hp)
      (Finset.le_sup (f := fun i => M (f.coeff i)) hi)
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound (hf.map g).ne_zero).le.trans h)
variable {A ι c r}
theorem spectralAt_le {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) :
    A.spectralAt ι c r x ≤ M :=
  max_le hM (Real.iSup_le (fun p => h p.1 p.2) hM)
theorem le_spectralAt {x : A} (hx : x ∈ A.reg)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r) : ‖p x‖ ≤ A.spectralAt ι c r x := by
  refine le_max_of_le_right (le_ciSup
    (f := fun p : {p : A.Pt ι // ‖A.z p - c‖ ≤ r} => ‖p.1 x‖) ?_ ⟨p,hp⟩)
  obtain ⟨M,hM⟩ := pt_bdd A ι c r hx
  exact ⟨M, by rintro _ ⟨q,rfl⟩; exact hM q.1 q.2⟩
theorem spectralAt_mono {x : A} (hx : x ∈ A.reg) {r' : ℝ} (h : r ≤ r') :
    A.spectralAt ι c r x ≤ A.spectralAt ι c r' x :=
  spectralAt_le (spectralAt_nonneg ..) fun p hp => le_spectralAt hx p (hp.trans h)
section
variable (A ι c r)
@[simp] theorem spectralAt_zero : A.spectralAt ι c r 0 = 0 :=
  le_antisymm (spectralAt_le le_rfl fun _ _ => by simp) (spectralAt_nonneg ..)
@[simp] theorem spectral_zero : A.spectral ι 0 = 0 :=
  spectralAt_zero ..
@[simp] theorem spectralAt_neg (x : A) : A.spectralAt ι c r (-x) = A.spectralAt ι c r x := by
  simp [spectralAt]
@[simp] theorem spectral_neg (x : A) : A.spectral ι (-x) = A.spectral ι x :=
  spectralAt_neg ..
end
section
variable (ι c r) {x y : A} (hx : x ∈ A.reg) (hy : y ∈ A.reg)
include hx hy
omit hy
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Polynomial
namespace Gauss
open scoped NNReal
section Fractions
variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
include hv in
def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b
@[simp] theorem coe_toValuation (a : A) : (toValuation v hv a : ℝ) = v a := rfl
theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))
variable {L : Type*} [Field L]
def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := w x
  map_mul' _ _ := congrArg NNReal.toReal (w.map_mul _ _)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := NNReal.coe_eq_zero.trans w.zero_iff
  add_le' x y := NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))
theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)
variable (L) [Algebra A L] [IsFractionRing A L]
def fracAbs : AbsoluteValue L ℝ :=
  ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)
theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _
@[simp] theorem fracAbs_algebraMap (a : A) :
    fracAbs v hv L (algebraMap A L a) = v a :=
  congrArg NNReal.toReal
    ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)
end Fractions
section Polynomial
variable {A : Type*} [CommRing A]
variable (v : AbsoluteValue A ℝ)
theorem gaussNorm_le_iff {f : A[X]} {r : ℝ} :
    f.gaussNorm v 1 ≤ r ↔ ∀ n, v (f.coeff n) ≤ r := by
  constructor
  · intro h n
    simpa only [one_pow, mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
  · intro h
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    exact h i
variable (hv : IsNonarchimedean v)
def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)
theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one
end Polynomial
end Gauss
variable {k : Type*} [Field k]
section
variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)
theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _
@[simp] theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _
@[simp] theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]
@[simp] theorem gaussAbs_algebraMap (a : k) :
    gaussAbs v hv (algebraMap k (RatFunc k) a) = v a :=
  gaussAbs_C v hv a
@[simp] theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp
@[simp] theorem gaussAbs_coe (f : k[X]) : gaussAbs v hv f = f.gaussNorm v 1 :=
  gaussAbs_polynomial v hv f
end
variable {Ω : Type*} [NormedField Ω]
structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖
namespace Gauss
variable {ι : k →+* Ω} {x : Ω}
def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ where
  toFun a := ‖ι a‖
  map_mul' a b := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp
  add_le' a b := by simpa using norm_add_le (ι a) (ι b)
@[simp] theorem pullAbs_apply (a : k) : pullAbs ι a = ‖ι a‖ := rfl
variable [IsUltrametricDist Ω]
theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)
theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)
end Gauss
namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx
theorem eval_injective : Function.Injective (eval₂RingHom ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  change f.eval₂ ι x = 0 at hf
  ext i
  have := hx.norm_coeff_le f i
  simpa [hf] using this
def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective
@[simp] theorem evalRat_polynomial (f : k[X]) :
    hx.evalRat (algebraMap k[X] (RatFunc k) f) = f.eval₂ ι x :=
  IsFractionRing.lift_algebraMap _ _
@[simp] theorem evalRat_C (a : k) : hx.evalRat (RatFunc.C a) = ι a := by
  rw [← RatFunc.algebraMap_C, evalRat_polynomial, eval₂_C]
@[simp] theorem evalRat_X : hx.evalRat RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, evalRat_polynomial, eval₂_X]
@[simp] theorem evalRat_algebraMap (a : k) :
    hx.evalRat (algebraMap k (RatFunc k) a) = ι a :=
  hx.evalRat_C a
variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']
theorem restrict (j : k' →+* k) : IsGauss (ι.comp j) x := by
  refine ⟨hx.norm_eq_one, fun f i ↦ ?_⟩
  simpa only [coeff_map, eval₂_map, RingHom.comp_apply] using hx.norm_coeff_le (f.map j) i
omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩
theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx
variable [IsUltrametricDist Ω]
theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩
end IsGauss
theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i
namespace Gauss
end Gauss
namespace IsGauss
variable [IsUltrametricDist Ω] {ι : k →+* Ω} {x : Ω} {n : ℕ}
end IsGauss
theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX
theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {Ω : Type} [NormedField Ω] (ι : k →+* Ω)
structure SpectralBounds (traceLoss : ℝ) : Prop where
  posAt {x : A} (hx : x ∈ A.reg) (hne : x ≠ 0) (c : Ω) {r : ℝ} (hr : 0 < r) :
    0 < A.spectralAt ι c r x
  testAt {x : A} (hx : x ∈ A.reg) {c : Ω} {r : ℝ} (hr : 0 < r)
      {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔
      ∀ m i : ℕ, ‖(Polynomial.taylor c
        ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ traceLoss * M^m
  growthAt {n : ℕ} {x : A} (hx : x ∈ A.W n)
      (c : Ω) {r : ℝ} (hr : 0 < r) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectralAt ι c r x * (max 1 (‖A.z p - c‖ / r)) ^ n
namespace SpectralBounds
variable {A ι} {loss : ℝ} (h : SpectralBounds A ι loss)
include h
theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n) (p : A.Pt ι) :
    ‖p x‖ ≤ A.spectral ι x * (max 1 ‖A.z p‖) ^ n := by
  simpa [spectral] using h.growthAt hx 0 zero_lt_one p
theorem compare {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {c c' : Ω} {r r' s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hsub : ∀ z, ‖z - c'‖ ≤ r' → ‖z - c‖ ≤ s * r) :
    A.spectralAt ι c' r' x ≤ A.spectralAt ι c r x * s ^ n := by
  refine spectralAt_le (mul_nonneg (spectralAt_nonneg ..) (pow_nonneg (by linarith) _))
    fun p hp => (h.growthAt hx c hr p).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le hs ((div_le_iff₀ hr).mpr (hsub _ hp))) _) (spectralAt_nonneg ..)
theorem radial {n : ℕ} {x : A} (hx : x ∈ A.W n)
    (c : Ω) {r r' : ℝ} (hr : 0 < r) (hr' : r ≤ r') :
    A.spectralAt ι c r' x ≤ A.spectralAt ι c r x * (r'/r) ^ n := by
  refine h.compare hx hr ((one_le_div hr).mpr hr') ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact fun _ => id
end SpectralBounds
open PowerSeries
def SplittingBudget (g : ℕ) : Prop :=
  (∃ T : Cover L, A.SplitBy T ∧ T.Regular ∧ T.deg = g) ∨ g = A.deg.factorial
theorem SplitBy.budget {A T : Cover L} (h : A.SplitBy T) (hT : T.Regular) :
    A.SplittingBudget T.deg :=
  Or.inl ⟨T,h,hT,rfl⟩
theorem SplittingBudget.ne_zero {A : Cover L} {g : ℕ} (h : A.SplittingBudget g) :
    g ≠ 0 := by
  rcases h with ⟨T,_,hT,rfl⟩|rfl
  · exact hT.2
  · exact Nat.factorial_ne_zero _
structure DiskBounds (c : Ω) (R S W : ℝ) (loss : ℕ → ℝ) : Prop where
  cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
      (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ M
  coeff_le {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * S ^ i ≤ A.spectralAt ι c S x
  window {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.1 x)‖ * W ^ i ≤ M) :
    A.spectralAt ι c W x ≤ loss n * M
class SpectralKit : Prop where
  complex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg
  finite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1
  gauss {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {A : Cover L} {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
      {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.1 x‖ ≤ M
  diskComplex {k : Type} [Field k] [CharZero k] {L : Line k}
      (A : Cover L) (ι : k →+* ℂ) {c : ℂ} {R : ℝ} (hR : 0 < R)
      (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R R (R / 4) (fun n ↦ 2 * (n+1 : ℝ))
  diskFinite {k : Type} [Field k] [CharZero k] {L : Line k}
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
      {c : Ω} {R : ℝ} (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1)
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K K' : Type} [Field K] [Field K']
variable {ι : k →+* K} {x : K}
def pushFiber (σ : K →+* K') (p : A.Fiber ι x) : A.Fiber (σ.comp ι) (σ x) :=
  ⟨p.val.map σ, congrArg σ p.property⟩
@[simp]
theorem pushFiber_val (σ : K →+* K') (p : A.Fiber ι x) :
    (A.pushFiber σ p).val = p.val.map σ := rfl
theorem injective_pushFiber (σ : K →+* K') :
    Function.Injective (A.pushFiber σ (ι := ι) (x := x)) := by
  intro p q h
  exact Subtype.ext (Sol.ext fun a => σ.injective <|
    congrArg (fun p' : A.Fiber _ _ => p'.val a) h)
section
variable [IsAlgClosed K]
theorem bijective_pushFiber (σ : K →+* K') :
    Function.Bijective (A.pushFiber σ (ι := ι) (x := x)) := by
  apply (A.injective_pushFiber σ).bijective_of_nat_card_le
  cases isEmpty_or_nonempty (A.Fiber (σ.comp ι) (σ x))
  · simp
  next h =>
    obtain ⟨p⟩ := h
    have hp := (A.eval_isUnit p.val).ne_zero
    rw [p.property, ← Polynomial.hom_eval₂] at hp
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      A.card_fiber ((map_ne_zero_iff σ σ.injective).mp hp)]
    exact A.card_fiber_le _ _
def mapFiber (σ : K →+* K') :
    A.Fiber ι x ≃ A.Fiber (σ.comp ι) (σ x) :=
  Equiv.ofBijective _ (A.bijective_pushFiber σ)
@[simp]
theorem mapFiber_val (σ : K →+* K') (p : A.Fiber ι x) :
    (A.mapFiber σ p).val = p.val.map σ := rfl
theorem mapFiber_symm_apply (σ : K →+* K')
    (p : A.Fiber (σ.comp ι) (σ x)) (a : A) :
    σ (((A.mapFiber σ).symm p).val a) = p.val a :=
  congrArg (fun p' => p'.val a) ((A.mapFiber σ).apply_symm_apply p)
variable {ι' : k →+* K'} {x' : K'}
def mapFiberOf (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x') :
    A.Fiber ι x ≃ A.Fiber ι' x' := h ▸ hx ▸ A.mapFiber σ
@[simp]
theorem mapFiberOf_apply (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x')
    (p : A.Fiber ι x) (a : A) :
    (A.mapFiberOf σ h hx p).val a = σ (p.val a) := by
  subst ι' x'
  rfl
theorem mapFiberOf_symm_apply (σ : K →+* K') (h : σ.comp ι = ι') (hx : σ x = x')
    (p : A.Fiber ι' x') (a : A) :
    σ (((A.mapFiberOf σ h hx).symm p).val a) = p.val a := by
  subst ι' x'
  exact A.mapFiber_symm_apply σ p a
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open PowerSeries LaurentSeries Arith Real
variable {L : Line qbar}
structure Window (A : Cover L) (c : qbar) (v : Emb qbar) (loss : ℝ) : Prop where
  nonneg : 0 ≤ loss
  clearing {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
      (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + r + 1) * loss) * A.spectral v.hom (L.d ^ r • x)
  bound {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {M : ℝ} (hM : 0 ≤ M) (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M) :
    A.spectral v.hom x ≤ exp (((n : ℝ) + 1) * loss) * M
  puncture {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
      {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
      (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
      (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp (((n : ℝ) + 1) * loss) * A.spectral v.hom x
namespace Window
variable {A : Cover L} {c : qbar} {v : Emb qbar} {loss : ℝ}
variable (h : A.Window c v loss) {n : ℕ} {x : A}
include h
theorem coeff_le (hx : x ∈ A.W n) (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + 1) * loss) * A.spectral v.hom x := by
  simpa using h.clearing (r := 0) (x := x) (n := n) (by simpa) p i
theorem jets_le (hx : x ∈ A.W n) (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp (((n : ℝ) + m) * loss) * A.spectral v.hom x := by
  refine (h.coeff_le hx i.1 i.2.val).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ h.nonneg)) (spectral_nonneg ..))
  exact_mod_cast (show n + i.2.val + 1 ≤ n + m by omega)
theorem extend (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp ((2 * (n : ℝ) + m + 1) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + m) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.jets_le hx m i).trans (mul_le_mul_of_nonneg_left (h.bound hx hM hj) (exp_nonneg _))
theorem leading (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
    {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
    (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
    (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp ((2 * (n : ℝ) + 2) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + 1) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.puncture hx hz he hj p).trans
    (mul_le_mul_of_nonneg_left (h.bound hx hM hm) (exp_nonneg _))
end Window
class WindowKit : Prop where
  family (L : Line qbar) (Z : Finset qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ {A : Cover L}, A.SplittingBudget g →
        ∀ v, A.Window c v (loss v)
theorem WindowKit.bound [WindowKit] (L : Line qbar) (c : qbar)
    (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ {A : Cover L}, A.SplittingBudget g → ∀ v, A.Window c v (loss v) := by
  obtain ⟨C,hC,h⟩ := WindowKit.family L {c}
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨l,b,a,e⟩ := h g
  exact ⟨l,b,a,e c (by simp) hc⟩
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover
section
variable {k : Type} [Field k] [CharZero k] {L : Line k} (A : Cover L)
theorem framed : Framed A := by
  refine ⟨A.frame, fun i => (A.frame.wt_le i).trans (Nat.le_succ _), fun i => ?_⟩
  simpa [D] using A.frame.d_traceDual_W i
namespace Short
scoped instance : Frameable A := by
  obtain ⟨F,hw,hd⟩ := framed A
  exact ⟨F,hw,fun i => by simpa only [Algebra.smul_def] using hd i⟩
end Short
end
namespace Short
open LaurentSeries Arith Arith.Gauge
variable {L : Line qbar} {A : Cover L} {c : qbar}
def threshold (L : Line qbar) (e : ℕ+) : Option qbar → ℤ
  | none => -(pred L : ℤ) * e
  | some z => Polynomial.rootMultiplicity z L.d * (e : ℤ)
variable {z : Option qbar} {e : ℕ+} {j : ℤ}
theorem order_mulLow (x : A.W (D L)) (p : A.Branch (.id _) z e) :
    HasOrder (p.val (mulLow A x)) (threshold L e z) := by
  rw [mulLow, mulPunct_apply]
  cases z with
  | none =>
    apply p.hasOrder_none
    refine A.W_mono (show (L.d.natDegree : ℤ) + D L ≤ pred L by unfold pred; omega)
      (mul_mem_W (A.polynomial_mem_W fun _ => le_rfl) x.property)
  | some z =>
    rw [map_mul, punct, IsScalarTower.algebraMap_apply (Polynomial qbar) L.R A,
      p.algebraMap_apply]
    simpa [threshold, Line.order_subst_some] using
      (hasOrder_order (L.subst (.id _) (some z) e (algebraMap _ L.R L.d))).mul
        (p.hasOrder_some x.property.1)
theorem zero_H {x : A.W (B L)}
    (h : ∀ z : Option qbar, (∀ w ∈ z, L.d.eval w = 0) →
      ∀ e, A.Unwinds (.id _) z e → ∀ p : A.Branch (.id _) z e,
        HasOrder (p.val x) (threshold L e z)) :
    toH A x = 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (.id _) none
  obtain ⟨y,hy,hx⟩ := divide_d (n := pred L) (a := x.val) (IsAlgClosed.splits _)
    (fun z hz => by
      obtain ⟨e,he⟩ := A.exists_unwinds (.id _) (some z)
      exact ⟨e,he,by simpa [threshold] using h (some z) (by simpa using hz) e he⟩)
    he (h none (by simp) e he)
  rw [toH, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨⟨y,by simpa [pred] using hy⟩, Subtype.ext ((Algebra.smul_def ..).symm.trans hx)⟩
def testH (hj : j < threshold L e z) (p : A.Branch (.id _) z e) :
    H A →ₗ[qbar] qbar :=
  Submodule.liftQ _
    { toFun := fun x => (p.val x).coeff j
      map_add' := by intro x y; rw [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := by
        intro r x
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul, p.val.commutes]
        change (algebraMap _ _ r * p.val x).coeff j = _
        rw [← Algebra.smul_def, HahnSeries.coeff_smul, RingHom.id_apply] }
    (by
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (hasOrder_iff.mp (order_mulLow x p) j hj))
abbrev Place := Emb qbar
open Real
theorem detect {loss E : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (2 * B L + 2 : ℝ) * loss v ≤ E v) :
    Detect (gh A c) E := by
  intro S hS
  obtain ⟨x0,hx0,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨x,rfl⟩ := toH_surjective A x0
  have := mt (zero_H (x := x)) hne
  simp only [hasOrder_iff] at this
  push Not at this
  obtain ⟨z,hz,e,he,p0,j0,hj0,hc⟩ := this
  let P (j : ℤ) := ∃ p : A.Branch (.id _) z e,
    ∃ x, toH A x ∈ S ∧ (p.val x).coeff j ≠ 0
  have hb : ∃ b, ∀ j, P j → b ≤ j := by
    cases z with
    | none =>
      exact ⟨- (B L : ℤ) * e, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_none y.property) j hj)⟩
    | some z =>
      exact ⟨0, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_some y.property.1) j hj)⟩
  have hp0 : P j0 := ⟨p0,x,hx0,hc⟩
  obtain ⟨j,⟨p,y,hy,hc'⟩,min⟩ := Int.exists_least_of_bdd hb ⟨j0,hp0⟩
  refine ⟨testH ((min j0 hp0).trans_lt hj0) p, ⟨_,hy,hc'⟩, fun v a ha => ?_⟩
  apply le_mul_quotient (toH_surjective A) (exp_nonneg _)
  rintro b rfl
  have hm := (gw_semi (c := c) (v := v)).nonneg b
  refine ((h v).leading (j := j) b.property hm (short_gw c v b).jets hz he ?_ p).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl v)) hm)
  exact fun q => hasOrder_iff.mpr fun i hi => by
    by_contra hn
    exact hi.not_ge (min i ⟨q,b,ha,hn⟩)
abbrev wide (A : Cover L) := twistCap L * (A.deg+1)
theorem cap_lt_wide (A : Cover L) : cap A < wide A := by
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by unfold twistCap D; omega)
structure Book (E : Place → ℝ) (n : ℕ) : Prop where
  light : Light E
  arch_le (v) : arch v (log (n+1)) ≤ E v
variable {E : Place → ℝ} {n : ℕ}
namespace Book
variable (h : Book E n)
include h
theorem nonneg (v) : 0 ≤ E v :=
  (arch_nonneg v (log_nonneg (show 1 ≤ (n:ℝ)+1 by simp))).trans (h.arch_le v)
theorem mono {m : ℕ} (hm : m ≤ n) : Book E m :=
  ⟨h.light, fun v => le_trans (arch_mono _ (log_le_log (by positivity) (by gcongr))) (h.arch_le v)⟩
theorem arch_lt (v) {m : ℕ} (hm : m ≤ n+1) : arch v (log m) ≤ E v := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simpa using h.nonneg v
  exact le_trans (arch_mono _ (log_le_log (by positivity) (by exact_mod_cast hm))) (h.arch_le v)
theorem mean_nonneg : 0 ≤ mean E := Gauge.mean_nonneg h.light h.nonneg
end Book
structure Deck (A : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A) where
  ord : Ordinary A c
  station (v) : Station v A c (exp (E v))
  detect : Detect (gh A c) E
theorem fixed (hc : L.d.eval c ≠ 0) :
    ∃ F : Place → ℝ, Light F ∧ (∀ v, 0 ≤ F v) ∧
      ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (F v)) := by
  let d := boundary L c 1
  let x (i : Bool × Fin (len L)) := PowerSeries.coeff i.2.val (if i.1 then d else d⁻¹)
  have hx := Emb.budget_logsAff (Set.finite_range x)
  refine ⟨_, hx.light, hx.nonneg, fun v => ⟨?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · simpa [boundary, PowerSeries.isUnit_iff_constantCoeff, Polynomial.taylor_coeff_zero] using hc
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (true, ⟨i,hi⟩)
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (false, ⟨i,hi⟩)
theorem makeDeck (hc : L.d.eval c ≠ 0) (b : Book E (wide A))
    (hf : ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (E v)))
    {loss : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (3 * len L) * loss v ≤ E v) :
    Deck A c E := by
  have ord := A.isSplitting (τ := .id _) hc
  refine ⟨b.mono (cap_lt_wide A).le, ord, fun v => {
    ord
    frame := framed A
    carry := ?_
    boundary := ⟨_,hf v⟩
    grow := ?_
    bdry := hf v
    size := fun m hm => exp_le_exp.mpr (b.arch_lt v (Nat.le_succ_of_le hm))
  }, detect h ?_⟩
  · refine ⟨one_le_exp (b.nonneg v), ?_⟩
    by_cases hv : IsArch v
    · right
      have hv' := b.arch_le v
      rw [arch_eq hv] at hv'
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp hv')
      norm_cast
      apply Nat.le_succ_of_le
      exact Nat.mul_le_mul_right _ (by unfold len top B twistCap D; omega)
    · exact Or.inl (System.nonarch v hv)
  · intro n hn x hx M hm hs
    refine ShortJet.of_jets (fun i => ((h v).extend hx hm hs.jets _ i).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_trans
        (mul_le_mul_of_nonneg_right ?_ (h v).nonneg) (hl v))) hm))
    exact_mod_cast show 2*n+len L+1 ≤ 3*len L by omega
  · exact fun v => le_trans (mul_le_mul_of_nonneg_right (by unfold len top; push_cast; linarith)
      (h v).nonneg) (hl v)
structure Joint (A T : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A * cap T) where
  lhs : Deck A c E
  rhs : Deck T c E
theorem log_wide (A T : Cover L) :
    log (↑(wide A * wide T) + 1) ≤
      2 * log (twistCap L + 1) + 2 * log (A.deg + T.deg + 2) := by
  let s := (twistCap L : ℝ) + 1
  let r := (A.deg : ℝ) + T.deg + 2
  have ha : (wide A : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ht : (wide T : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  rw [← mul_add, ← log_mul hs.ne' hr.ne', two_mul, ← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) (le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity)))
  push_cast; nlinarith
theorem exists_joint [WindowKit] (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ E, Joint A T c E ∧ mean E ≤ C * log (A.deg + T.deg + 2) := by
  obtain ⟨F,hF,hF0,hFv⟩ := fixed hc
  obtain ⟨C,hC,win⟩ := WindowKit.bound L c hc
  let K := (3 : ℝ) * len L
  have hK : 0 ≤ K := by unfold K; positivity
  let a := mean F + 2 * log (twistCap L + 1)
  have ha : 0 ≤ a := add_nonneg (mean_nonneg hF hF0)
    (mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_left (by positivity))))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 + a / log 2 + K*C, by
    have := div_nonneg ha h2.le
    have := mul_nonneg hK (zero_le_one.trans hC)
    linarith, fun A T hA hT => ?_⟩
  obtain ⟨loss,b,_,hw⟩ := win T.deg
  let W := wide A * wide T
  let s := log (W+1)
  have hs (v : Place) : 0 ≤ arch v s := arch_nonneg v (log_nonneg (by simp))
  let E (v : Place) := F v + K * loss v + arch v s
  have hkl := Light.const_mul K (show Light loss from b.light)
  have boo : Book E W :=
    ⟨(hF.add hkl).add (light_arch s), fun v => le_add_of_nonneg_left
      (add_nonneg (hF0 v) (mul_nonneg hK (b.nonneg v)))⟩
  have deck (S : Cover L) (hS : S.SplitBy T) (hle : wide S ≤ W) :
      Deck S c E := by
    refine makeDeck hc (boo.mono hle) (fun v => (hFv v).mono le_rfl
      (exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hK (b.nonneg v))).trans
        (le_add_of_nonneg_right (hs v))))) (hw (hS.budget hT))
      (fun v => (le_add_of_nonneg_left (hF0 v)).trans (le_add_of_nonneg_right (hs v)))
  have pos (S : Cover L) : 1 ≤ wide S := (cap_lt_wide S).trans_le' (Nat.zero_le _)
  refine ⟨E, ⟨boo.mono (Nat.mul_le_mul (cap_lt_wide A).le (cap_lt_wide T).le),
    deck A hA (Nat.le_mul_of_pos_right _ (pos T)),
    deck T hT.left (Nat.le_mul_of_pos_left _ (pos A))⟩, ?_⟩
  let z := log (A.deg + T.deg + 2)
  have hz : a ≤ a / log 2 * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))) ha
  have hl : mean loss ≤ C*z :=
    b.cost.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by simp)) (zero_le_one.trans hC))
  unfold E
  rw [mean_add (hF.add hkl) (light_arch s), mean_arch, mean_add hF hkl, mean_mul _ (show Light loss from b.light)]
  unfold s W
  unfold a z at *
  linear_combination hz + K * hl + log_wide A T
open Module Function
open scoped TensorProduct
abbrev rankOf (V : Type) [AddCommGroup V] [Module qbar V] := finrank qbar V
def err (E : Place → ℝ) (n : ℕ) := n * mean E
abbrev costOf {V : Type} [AddCommGroup V] [Module qbar V]
    (v : Place → V → ℝ) := cost v
namespace Book
variable (b : Book E n)
include b
theorem scaled {m : ℕ} (hm : m ≤ n) {p x : ℝ} (hp : 0 ≤ p) (hx : x ≤ p * mean E) :
    m * x ≤ p * err E n := by
  unfold err
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hp b.mean_nonneg))
theorem scale_exp {m : ℕ} (hm : m ≤ n) (p : ℕ) :
    m * mean (fun v => (p : ℝ)*E v) ≤ p * err E n := by
  rw [mean_mul _ b.light]
  exact b.scaled hm (by positivity) le_rfl
theorem log_small {m : ℕ} (hm : m ≤ n) : log m ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) b.light
    (fun v => b.arch_lt v (Nat.le_succ_of_le hm))
theorem sized {m : ℕ} (hm : m ≤ n) {x : ℝ} (hx : x ≤ mean E) :
    m*x ≤ err E n := by simpa using b.scaled hm zero_le_one (by simpa using hx)
variable {U V W : Type} [AddCommGroup U] [Module qbar U]
  [AddCommGroup V] [Module qbar V] [FiniteDimensional qbar V]
  [AddCommGroup W] [Module qbar W]
  {i : U →ₗ[qbar] V} {j : V →ₗ[qbar] W}
  {f : Place → U → ℝ} {g : Place → V → ℝ} {h : Place → W → ℝ}
section
variable (d : rankOf V ≤ n) (hf : Good f) (hg : Good g) (hh : Good h)
  (hi : Function.Injective i) (hj : Surjective j) (he : LinearMap.ker j = LinearMap.range i)
  (p q : ℕ)
include d hf hg hh hi hj he
theorem middle_le
    (hp : ∀ v x, g v (i x) ≤ exp (E v)^p * f v x)
    (hq : ∀ v y, quotient (g v) j y ≤ exp (E v)^q * h v y) :
    cost g ≤ cost f + cost h + (p+q : ℝ)*err E n := by
  refine (hg.cost_exact_le_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  linear_combination
    b.scale_exp ((LinearMap.finrank_le_finrank_of_injective hi).trans d) p +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
theorem le_middle
    (hp : ∀ v x, f v x ≤ exp (E v)^p * g v (i x))
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^q * g v y) :
    cost f + cost h ≤ cost g + (p+q+1 : ℝ)*err E n := by
  refine (hg.le_cost_exact_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  have di := (LinearMap.finrank_le_finrank_of_injective hi).trans d
  linear_combination
    b.scale_exp di p + b.sized di (b.log_small d) +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
end
theorem middle_quot {B : ℝ} (d : rankOf V ≤ n) (hf : Good f) (hg : Good g)
    (hi : Function.Injective i)
    (hp : ∀ v x, g v (i x) ≤ exp (E v)^3 * f v x)
    (hB : cost (fun v => quotient (g v) i.range.mkQ) ≤ B) :
    cost g ≤ cost f + B + 3 * err E n := by
  have hj := Submodule.mkQ_surjective i.range
  have h := b.middle_le (i := i) (j := i.range.mkQ) d hf hg (hg.quotient hj) hi hj
    (Submodule.ker_mkQ i.range) 3 0 hp (fun v y => by rw [pow_zero, one_mul])
  simp only [Nat.cast_ofNat, Nat.cast_zero, add_zero] at h
  exact h.trans (add_le_add (add_le_add le_rfl hB) le_rfl)
theorem detected (d : rankOf V ≤ n) (hg : Good g) (hh : Good h)
    (hj : Surjective j)
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^3 * g v y)
    {D : Place → ℝ} (det : Detect g D) (bd : Light D) (hd : mean D ≤ 3 * mean E) :
    cost h ≤ cost g + 8 * err E n := by
  let S := LinearMap.ker j
  have hs := hg.submodule S
  have h1 := b.le_middle d hs hg hh S.subtype_injective hj
    (Submodule.range_subtype _).symm 0 3 (by simp) hq
  have ds := S.finrank_le.trans d
  push_cast at h1
  linear_combination h1 + (det.submodule S).le_cost hs bd +
    b.scaled ds (by norm_num) hd + b.sized ds (b.log_small ds)
end Book
theorem swap_err {d m n : ℕ} (hd : d ≤ m) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E n) :
    d*x ≤ p*err E (m*n) := by
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold err
  rw [Nat.cast_mul, mul_left_comm, ← mul_assoc (d:ℝ)]
  gcongr
theorem swap_err' {d m n : ℕ} (hd : d ≤ n) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E m) :
    d*x ≤ p*err E (m*n) :=
  Nat.mul_comm n m ▸ swap_err hd h hp hx
theorem len_twist (L : Line qbar) : len L ≤ twistCap L := by
  unfold len top B twistCap D
  omega
abbrev wc (A : Cover L) (c : qbar) (n : ℕ) := costOf (gw A c n)
abbrev base (A : Cover L) (c : qbar) := wc A c (D L)
namespace Deck
variable (a : Deck A c E)
include a
theorem good (n) : Good (P := Place) (gw A c n) := gw_good Place a.ord n
theorem hgood : Good (P := Place) (gh A c) := gh_good Place a.ord
theorem transport (hn : D L ≤ n) (hl : n < len L) :
    wc A c n - base A c ≤ 7 * err E (cap A) ∧
    base A c - wc A c n ≤ 2 * err E (cap A) := by
  let j := n - D L
  have e : j + D L = n := Nat.sub_add_cancel hn
  have ez : (j : ℤ) + D L = n := by omega
  have hi := A.Wshift_injective c j ez.le
  have he := A.frame.ker_Wjets a.ord ez
  have hj : Surjective (A.Wjets n c j) := A.frame.Wjets_surjective a.ord fun i => by
    have := A.frame.wt_le i
    unfold D at e; omega
  have dn := dim_bound A (hl.trans_le (len_twist L))
  have dj := (LinearMap.finrank_le_finrank_of_surjective hj).trans dn
  rw [finrank_fintype_fun_eq_card] at dj
  unfold base wc costOf
  constructor
  · have h := a.middle_le dn (a.good _) (a.good _) good_sup hi hj he 0 7
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v y => by
        obtain ⟨x,rfl,hx⟩ := (a.station v).jets_lift hl e.le y
        exact (gw_semi.quotient_le _ _).trans hx)
    simp only [Nat.cast_zero, Nat.cast_ofNat] at h
    linear_combination h + cost_sup_le_zero (P := Place) (ι := J A c j)
  · have h := a.le_middle dn (a.good _) (a.good _) good_sup hi hj he 0 0
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v x => by rw [pow_zero, one_mul]; exact gw_jets v (by omega) x)
    simp only [Nat.cast_zero] at h
    linear_combination h + le_cost_sup (P := Place) (ι := J A c j) + a.sized dj (a.log_small dj)
theorem longer (hn : D L ≤ n) (hl : n < len L) {l : ℕ}
    (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ base A c + 8 * err E (cap A) := by
  refine ((jetGauge_good Place a.ord hl₁).cost_le_add (a.good _) a.light
    (fun v => (a.station v).gw_long hl hl₂)).trans ?_
  linear_combination (a.transport hn hl).1 +
    a.sized (dim_bound A (hl.trans_le (len_twist L))) le_rfl
end Deck
theorem b_len (L : Line qbar) : B L < len L := by unfold len top; omega
theorem d_b (L : Line qbar) : D L ≤ B L := Nat.le_add_right ..
theorem b_cap (L : Line qbar) : B L < twistCap L := (b_len L).trans_le (len_twist L)
theorem Deck.boundary_cost (a : Deck A c E) :
    costOf (gh A c) ≤ 11 * err E (cap A) := by
  have h := a.le_middle (dim_bound A (b_cap L)) (a.good (D L)) (a.good _) a.hgood
    (mulPunct_injective A le_rfl) (toH_surjective A) (Submodule.ker_mkQ _) 3 0
    (fun v => (a.station v).le_punct _ (b_len L))
    (fun v x => by rw [pow_zero, one_mul]; exact gw_semi.quotient_le _ _)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  linear_combination h + (a.transport (d_b L) (b_len L)).1
namespace Joint
variable {T : Cover L} {f : Fin A.deg → A →ₐ[L.R] T}
variable (b : Joint A T c E)
include b
theorem igood (f : Fin A.deg → A →ₐ[L.R] T) : Good (P := Place) (gi f c) :=
  gi_good Place f b.rhs.ord
theorem egood (hc : Contains f) : Good (P := Place) (hc.ge c) :=
  hc.ge_good Place b.rhs.ord
theorem edge_cost (hc : Contains f) :
    costOf (hc.ge c) ≤ 30 * err E (cap A * cap T) := by
  obtain ⟨e,s,he⟩ := hc.edge_descent
  have ha := b.lhs.hgood
  have ht := b.rhs.hgood
  have d := b.lhs.detect.tensor b.rhs.detect ha ht
  refine (b.detected (dim_H_tensor A T) (ha.tensor ht) (b.egood hc) s
    (fun v => (b.lhs.station v).descent_le (b.rhs.station v) hc e he)
    d ((b.light.add b.light).add (light_arch _)) ?_).trans ?_
  · rw [mean_add (b.light.add b.light) (light_arch _), mean_add b.light b.light, mean_arch]
    linear_combination b.rhs.log_small (dim_H T)
  · linear_combination (ha.cost_tensor ht).1 +
      swap_err' (dim_H T) b.mean_nonneg (by norm_num) b.lhs.boundary_cost +
      swap_err (dim_H A) b.mean_nonneg (by norm_num) b.rhs.boundary_cost
theorem image_bulk (hc : Contains f) (v : Place) (x : Fin A.deg → T.W (mid L)) :
    gi f c v (hc.bulk x) ≤ exp (E v)^3 * copies (gw T c (mid L) v) x :=
    Station.bulk_le (P := Place) (k := qbar) (L := L) (A := A) (T := T) (c := c)
      (I := Fin A.deg) (f := f) (v := v) (r := exp (E v)) (b.rhs.station v) hc x
set_option maxHeartbeats 500000 in
theorem image_bound (hc : Contains f) :
    costOf (gi f c) ≤ costOf (fun v => copies (ι := Fin A.deg) (gw T c (mid L) v)) +
      30 * err E (cap A * cap T) + 3 * err E (cap A * cap T) := by
  have gm := b.rhs.good (mid L)
  refine b.middle_quot (U := Fin A.deg → T.W (mid L)) (V := Image f)
    (g := gi f c) (f := fun v => copies (ι := Fin A.deg) (gw T c (mid L) v)) (i := hc.bulk) (B := 30 * err E (cap A * cap T))
    (dim_image f) (gm.copies (ι := Fin A.deg)) (b.igood f) hc.bulk_injective
    ?_ ?_
  · intro v x
    have ht := b.image_bulk hc v x
    exact ht
  · have he := b.edge_cost hc
    exact he
theorem image_cost (hc : Contains f) :
    costOf (gi f c) ≤ A.deg * base T c + 40 * err E (cap A * cap T) := by
  have gm := b.rhs.good (mid L)
  have h := b.image_bound hc
  have hh := (gm.cost_copies (κ := Fin A.deg)).1
  rw [Fintype.card_fin] at hh
  have t := (b.rhs.transport (n := mid L) (Nat.le_add_left ..)
    (by unfold mid len top B; omega)).1
  have hd : A.deg ≤ cap A := Nat.le_mul_of_pos_left _ (by unfold twistCap D; omega)
  linear_combination h + hh + swap_err hd b.mean_nonneg (by norm_num) t
theorem tw_good (n : ℕ) : Good (P := Place) (gtw A T c n) :=
  gtw_good Place b.lhs.ord b.rhs.ord n
theorem along (hf : Splits f) :
    costOf (gtw A T c (B L)) ≤
      costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T) := by
  let u := Classical.ofNonempty (α := Place)
  have h := b.middle_le (dim_TW A T (b_cap L)) (b.tw_good (pred L)) (b.tw_good (B L)) (b.igood f)
    ((b.lhs.station u).diff_injective (b.rhs.station u))
    (show Surjective (onto f) from LinearMap.surjective_rangeRestrict _)
    ((b.lhs.station u).ker_onto (b.rhs.station u) hf) 2 12
    (fun v => (b.lhs.station v).diff_le (b.rhs.station v) (b_len L))
    (fun v y => by
      obtain ⟨x,rfl,hx⟩ := (b.lhs.station v).onto_lift (b.rhs.station v) hf y
      exact (((b.tw_good (B L)).seminorm v).quotient_le _ _).trans hx)
  simp only [Nat.cast_ofNat] at h
  linear_combination h + b.image_cost (contains f hf)
def term (A T : Cover L) (c : qbar) (n : ℕ) :=
  rankOf (T.W n) * base A c + rankOf (A.W n) * base T c
theorem approx_term (hn : D L ≤ n) (hl : n < len L) :
    costOf (gtw A T c n) - term A T c n ≤ 14 * err E (cap A * cap T) ∧
    term A T c n - costOf (gtw A T c n) ≤ 5 * err E (cap A * cap T) := by
  have a := b.lhs.transport hn hl
  have t := b.rhs.transport hn hl
  have l := hl.trans_le (len_twist L)
  have d := dim_TW A T l
  have h := (b.lhs.good n).cost_tensor (b.rhs.good n)
  unfold term
  constructor
  · linear_combination h.1 +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.1 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.1
  · linear_combination h.2 + b.sized d (b.log_small d) +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.2 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.2
theorem diagonal (hf : Splits f) :
    T.deg * base A c ≤ 73 * err E (cap A * cap T) := by
  have hp : D L ≤ pred L := Nat.le_add_right ..
  have jump (A : Cover L) : rankOf (A.W (B L)) = rankOf (A.W (pred L)) + A.deg := by
    have := dim_jump A (pred L) 1 hp
    rw [one_mul] at this
    exact this
  have e : term A T c (B L) - term A T c (pred L) =
      T.deg * base A c + A.deg * base T c := by
    rw [term, term, jump, jump]
    simp only [Nat.cast_add]
    ring
  linear_combination b.along hf + (b.approx_term (d_b L) (b_len L)).2 +
    (b.approx_term hp ((Nat.lt_succ_self _).trans (b_len L))).1 - e
end Joint
theorem joint_bound {T : Cover L} (b : Joint A T c E) (hf : A.SplitBy T) (hT : T.Regular)
    (hn : D L ≤ n) (hl : n < len L) {l : ℕ} (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ ((73 * twistCap L + 8) * twistCap L) * A.deg * mean E := by
  obtain ⟨f,hf⟩ := hf
  have d := b.diagonal hf
  have t := b.lhs.longer hn hl hl₁ hl₂
  have ht : 0 < (T.deg : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT.right
  unfold err cap at d t
  simp only [Nat.cast_mul] at d t ⊢
  apply le_of_mul_le_mul_left _ ht
  linear_combination d + (T.deg : ℝ) * t
theorem assemblyStepHeight [WindowKit] : DetCost where
  spec L c hc := by
    obtain ⟨C,hC,h⟩ := exists_joint hc
    let K := ((73 : ℝ) * twistCap L + 8) * twistCap L
    have ht : 1 ≤ (twistCap L : ℝ) := by
      exact_mod_cast show 1 ≤ twistCap L by unfold twistCap D; omega
    have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) ht
    refine ⟨K*C, one_le_mul_of_one_le_of_one_le hk hC, ?_⟩
    intro A T hf hT n hn hn' l hl hl'
    obtain ⟨E,b,hE⟩ := h A T hf hT
    have e : len L = 4 * (L.d.natDegree + 1) + 2 := by unfold len top B D; omega
    refine (joint_bound b hf hT hn (by omega) hl (by omega)).trans ?_
    have hk' : 0 ≤ K := zero_le_one.trans hk
    change K * _ * _ ≤ _
    linear_combination (K * A.deg) * hE
end Short
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover
open Function
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
variable {K : Type} [Field K] {M : Line K} {B S : Cover M}
variable {I : Type*} {f : I → A →ₐ[L.R] T} {σ : k →+* K}
theorem Splits.change (h : Splits f) (e : Change σ A B) (d : Change σ T S) :
    Splits (fun i => e.hom d (f i)) := by
  intro E _ _ ι x p
  apply (Bijective.of_comp_iff' (e.fiber ι x).bijective _).mp
  convert h (d.fiber ι x p) using 1
  funext i
  exact Subtype.ext (e.pt_pull d (f i) ι p.val)
theorem SplitBy.change (h : A.SplitBy T) (e : Change σ A B) (d : Change σ T S) :
    B.SplitBy S := by
  obtain ⟨_, hf⟩ := h
  exact Splits.splitBy (hf.change e d) (finCongr e.deg.symm)
theorem Regular.change (h : A.Regular) (e : Change σ A B) : B.Regular :=
  ⟨h.1.change e e, e.deg.trans_ne h.2⟩
theorem SplitBy.map (h : A.SplitBy T) (σ : k →+* K) :
    (A.map σ).SplitBy (T.map σ) := h.change (A.change σ) (T.change σ)
theorem Regular.map (h : A.Regular) (σ : k →+* K) :
    (A.map σ).Regular := h.change (A.change σ)
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter PowerSeries Metric
open scoped Topology
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial
variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}
lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..
@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp
@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]
lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]
@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]
@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)
@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp
@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x
lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]
lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f
lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]
lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]
@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]
lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]
lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]
lemma taylorSeries_fun_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g := taylorSeries_add hf hg
lemma taylorSeries_fun_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g := taylorSeries_mul hf hg
lemma taylorSeries_fun_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g := taylorSeries_sub hf hg
lemma taylorSeries_fun_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  rw [← taylorSeries_sum h]; congr 1; funext z; rw [Finset.sum_apply]
def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const
@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl
variable {r C₀ : ℝ}
lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC
lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz
open scoped NNReal ENNReal
variable {a : ℕ → ℂ}
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
end OAI.NumberTheory.Transcendence
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Filter PowerSeries
open scoped Topology
variable {k : Type} [Field k] {L : Line k} (A : Cover L) {ι : k →+* ℂ}
variable {z₀ : ℂ} {p : ℂ → A.Pt ι}
    (hz : ∀ᶠ z in 𝓝 z₀, A.z (p z) = z)
    (h : ∀ a, AnalyticAt ℂ (fun z => p z a) z₀)
include hz h
theorem taylorSeries_eq_taylor (a : A) :
    taylorSeries z₀ (fun z => p z a) = A.taylor (p z₀) a := by
  let T : A →+* PowerSeries ℂ := {
    toFun a := taylorSeries z₀ fun z => p z a
    map_zero' := by simp
    map_one' := by simp
    map_add' := by
      intro a b
      simp only [map_add]
      exact taylorSeries_fun_add (h a) (h b)
    map_mul' := by
      intro a b
      simp only [map_mul]
      exact taylorSeries_fun_mul (h a) (h b) }
  refine (A.taylor_eq (p z₀) T ?_ ?_ ?_ a).symm
  · simp [T]
  · rw [hz.self_of_nhds, add_comm, ← taylorSeries_id]
    exact taylorSeries_congr hz
  · exact fun _ => constantCoeff_taylorSeries ..
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Change
variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)
@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a
@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a
section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}
theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]
end
variable {R : Type} [CommRing R] {ι' : k' →+* R}
@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _
end OAI.NumberTheory.Transcendence.Curves.Cover.Change
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Echelon
open Function Module Real
open scoped Classical
variable {K V J S T : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]
section
variable (key : J → S) (f : V →ₗ[K] J → K)
def poles : Set J :=
  {j | ∃ x : V, f x j ≠ 0 ∧ ∀ i, key i < key j → f x i = 0}
def select : V →ₗ[K] poles key f → K where
  toFun x j := f x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
variable {key f} [Fintype J]
theorem vanishes {x : V} {Z : Set J}
    (h : ∀ j ∈ Z, ∀ i, key i < key j → i ∈ Z)
    (hp : ∀ j ∈ poles key f, j ∈ Z → f x j = 0) :
    ∀ j ∈ Z, f x j = 0 := by
  by_contra! hn
  let bad := Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩ := bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩ := Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))
theorem bijective (hk : Injective key) (hf : Injective f) :
    Bijective (select key f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key := key) (Z := Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z : Finset (poles key f), ∃ x, ∀ i ∈ Z, f x i = v i by
    obtain ⟨x,hx⟩ := this Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j : poles key f) => key j.val) with
  | empty => exact ⟨0, by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,hy'⟩ := j.property
    refine ⟨x + ((v j - f x j) / f y j) • y, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy, add_sub_cancel]
    · have ne : key i ≠ key j := fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne), mul_zero, add_zero, hx i hi]
variable (hk : Injective key) (hf : Injective f)
def eqv : V ≃ₗ[K] poles key f → K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)
def interpolate : (J → K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)
theorem interp_at (w : J → K) (i : poles key f) :
    f (interpolate hk hf w) i = w i :=
  congrFun ((eqv hk hf).apply_symm_apply (fun j => w j)) i
theorem interp_eq (x : V) : interpolate hk hf (f x) = x :=
  (eqv hk hf).symm_apply_apply x
include hk hf in
theorem card : Fintype.card (poles key f) = finrank K V :=
  (finrank_eq_card_basis (Basis.ofEquivFun (eqv hk hf))).symm
theorem compatible {key' : J → S} (hk' : Injective key')
    (e : Equiv.Perm J) (he : ∀ j, key' (e j) = key j)
    (σ : K →+* K) (hσ : ∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j))
    (w : J → K) (hw : ∀ j, σ (w j) = w (e j)) (j : J) :
    σ (f (interpolate hk hf w) j) = f (interpolate hk' hf w) (e j) := by
  have hm : Set.MapsTo e (poles key f) (poles key' f) := by
    rintro i ⟨x,ne,hx⟩
    obtain ⟨y,hy⟩ := hσ x
    refine ⟨y, by simpa [← hy], fun j hj => ?_⟩
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [← hy, hx j (by simpa [he] using hj), map_zero]
  have hb := (Fintype.bijective_iff_injective_and_card (Set.MapsTo.restrict _ _ _ hm)).mpr
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      (card hk hf).trans (card hk' hf).symm⟩
  obtain ⟨y,hy⟩ := hσ (interpolate hk hf w)
  suffices y = interpolate hk' hf w from this ▸ hy j
  apply (eqv hk' hf).injective
  funext i
  change f y i = f _ i
  rw [interp_at]
  obtain ⟨i,rfl⟩ := hb.2 i
  change f y (e i) = w (e i)
  rw [← hy, interp_at, hw]
theorem bounds [CharZero K] [Algebra.IsAlgebraic ℚ K] {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N) :
    ∃ l, Emb.Budget l (N + (N + N*N)) ∧
      ∀ (v : Emb K) (w : J → K) (b : ℝ),
        (∀ j, v.abv (w j) ≤ exp b) →
        ∀ j, v.abv (f (interpolate hk hf w) j) ≤ exp (l v + b) := by
  let a := Basis.ofEquivFun (eqv hk hf)
  have hr (i) (x) : a.repr x i = f x i := Basis.ofEquivFun_repr_apply ..
  have p : Gauge.Pivot f a := fun i => ⟨i, fun x => (hr i x).symm⟩
  obtain ⟨u,m,nn,hu⟩ := p.exists_height_bound (P := Emb K)
  have hn := (Nat.cast_nonneg _).trans hd
  have bu : Emb.Budget u (N + N*N) :=
    ⟨m.1,nn,m.2.le.trans (add_le_add hc (mul_le_mul_of_nonneg
      hd ((log_le_self (by positivity)).trans hd) (by positivity) hn))⟩
  refine ⟨_,(Emb.budget_arch hn).add bu, fun v w b hw j => ?_⟩
  rw [← a.sum_repr (interpolate hk hf w), map_sum, Finset.sum_apply, add_assoc]
  refine v.abv_sum_le_of_card ?_ fun i _ => ?_
  · rw [Finset.card_univ, card hk hf]; linarith [add_one_le_exp N]
  rw [map_smul, Pi.smul_apply, hr, interp_at, smul_eq_mul, mul_comm]
  exact v.abv_mul_le (hu v i j) (hw i)
end
def expense (N : ℝ) := N + (N + N * (N + (N + N*N)))
theorem exists_projection [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] [Fintype T] [Nonempty T]
    (key : T → J → S) (hk : ∀ t, Injective (key t))
    (f : V →ₗ[K] J → K) (hf : Injective f) {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N)
    (ht : (Fintype.card T : ℝ) ≤ N) :
    ∃ P : (J → K) →ₗ[K] (J → K),
      (∀ w, ∃ x, f x = P w) ∧
      (∀ x, P (f x) = f x) ∧
      (∀ Z : Set J, (∀ t, ∀ j ∈ Z, ∀ i, key t i < key t j → i ∈ Z) →
        ∀ w : J → K, (∀ j ∈ Z, w j = 0) → ∀ j ∈ Z, P w j = 0) ∧
      (∀ (e : Equiv.Perm J) (s : Equiv.Perm T), (∀ t j, key (s t) (e j) = key t j) →
        ∀ σ : K →+* K, (∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j)) →
          ∀ w : J → K, (∀ j, σ (w j) = w (e j)) → ∀ j, σ (P w j) = P w (e j)) ∧
      ∃ l, Emb.Budget l (expense N) ∧
        ∀ (v : Emb K) (w : J → K) (b : ℝ),
          (∀ j, v.abv (w j) ≤ exp b) → ∀ j, v.abv (P w j) ≤ exp (l v + b) := by
  let g := (Fintype.card T : K)
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let F := g⁻¹ • (∑ t, interpolate (hk t) hf)
  let P := f ∘ₗ F
  have app (w j) :
      P w j = g⁻¹ * ∑ t, f (interpolate (hk t) hf w) j := by
    simp [P,F,Finset.sum_apply]
  refine ⟨P, fun w => ⟨F w,rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    funext j
    simp_rw [app, interp_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hg _
  · intro Z hz w hw j hj
    rw [app, Finset.sum_eq_zero, mul_zero]
    intro t _
    exact vanishes (hz t) (fun i hi hi' =>
      (interp_at _ _ w ⟨i,hi⟩).trans (hw i hi')) j hj
  · intro e s he σ hσ w hw j
    rw [app, app, map_mul, map_inv₀, map_sum, show σ g = g by simp [g]]
    congr 1
    exact Fintype.sum_equiv s _ _ fun t =>
      compatible (hk t) hf (hk (s t)) e (he t) σ hσ w hw j
  choose u bu hu using (fun t => bounds (hk t) hf hc hd)
  have hone : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have hn : 0 ≤ N := zero_le_one.trans (hone.trans ht)
  let y (_ : Unit) := g⁻¹
  have hy : affineHeight y ≤ N := by
    change height _ ≤ _
    rw [height_inv]
    have h := height_intCast K (Fintype.card T : ℤ)
    rw [Int.cast_natCast, Int.norm_natCast, max_eq_right hone] at h
    exact h.le.trans ((log_le_self (by positivity)).trans ht)
  have fin := Set.finite_range y
  have bs := Emb.Budget.sum (s := Finset.univ) (fun t _ => bu t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bs
  refine ⟨_, ((Emb.budget_logsAff fin).mono hy).add ((Emb.budget_arch hn).add
    (bs.mono (mul_le_mul_of_nonneg_right ht (by positivity)))), fun v w b hw j => ?_⟩
  rw [app, add_assoc]
  refine v.abv_mul_le (v.abv_le_exp_logsAff fin ()) ?_
  rw [add_assoc]
  refine v.abv_sum_le_of_card (by rw [Finset.card_univ]; linarith [add_one_le_exp N])
    fun t h => (hu t v w b hw j).trans ?_
  exact exp_le_exp.mpr (add_le_add_left
    (Finset.single_le_sum (f := fun t => u t v) (fun a _ => (bu a).nonneg v) h) b)
end OAI.NumberTheory.Transcendence.Arith.Echelon
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Economy
open Arith Real
variable {M : Line qbar} {B : Cover M} {c : qbar} {D : ℕ}
abbrev Slot (B : Cover M) (c : qbar) := B.Fiber (.id qbar) c
abbrev Vec (B : Cover M) (c : qbar) := Slot B c → qbar
abbrev Idx (B : Cover M) (c : qbar) (D : ℕ) := Slot B c × Fin (D+1)
abbrev Jet (B : Cover M) (c : qbar) (D : ℕ) := Idx B c D → qbar
def val (c : qbar) : B →ₗ[qbar] Vec B c where
  toFun x p := p.val x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Sol.map_smul]
abbrev j (c : qbar) (D : ℕ) : B →ₗ[qbar] Jet B c D := B.jets c (D+1)
def head : Jet B c D →ₗ[qbar] Vec B c := LinearMap.pi fun p => LinearMap.proj (p,0)
theorem head_j (x : B) : head (j c D x) = val c x := by
  funext p
  change B.jets c _ x (p,0) = p.val x
  simp [jets_apply]
structure Symm (B : Cover M) (c : qbar) where
  σ : qbar →+* qbar
  e : Equiv.Perm (Slot B c)
namespace Symm
variable (s : Symm B c)
def idx (D : ℕ) : Equiv.Perm (Idx B c D) := s.e.prodCongr (Equiv.refl _)
def fixed (x : Vec B c) := ∀ p, s.σ (x p) = x (s.e p)
def preserved (x : Jet B c D) := ∀ i, s.σ (x i) = x (s.idx D i)
def preserves (P : Jet B c D →ₗ[qbar] Jet B c D) :=
  ∀ w, s.preserved w → s.preserved (P w)
end Symm
def cheap (v : Emb qbar) (b : ℝ) {I : Type} (x : I → qbar) :=
  ∀ i, v.abv (x i) ≤ exp b
theorem cheap.mono {v : Emb qbar} {a b : ℝ} {I : Type} {x : I → qbar}
    (h : cheap v a x) (hab : a ≤ b) : cheap v b x :=
  fun i => (h i).trans (exp_le_exp.mpr hab)
section Combining
abbrev Proj (B : Cover M) (c : qbar) (D : ℕ) :=
  Jet B c (2*D) →ₗ[qbar] Jet B c (2*D)
structure Good (P : Proj B c D) (l : Emb qbar → ℝ) : Prop where
  ok : M.d.eval c ≠ 0
  nonneg : ∀ v, 0 ≤ l v
  image w : ∃ x ∈ B.W D, j c (2*D) x = P w
  id {x} : x ∈ B.W D → P (j c (2*D) x) = j c (2*D) x
  tri (k : ℕ) (u w : Jet B c (2*D)) :
    (∀ i : Idx B c (2*D), i.2.val < k → u i = w i) →
    ∀ i : Idx B c (2*D), i.2.val < k → P u i = P w i
  cost v b w : cheap v b w → cheap v (l v + b) (P w)
abbrev Lift (B : Cover M) (c : qbar) (D : ℕ) :=
  Vec B c →ₗ[qbar] Jet B c D
structure Partial (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ)
    (H : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W m, j c D x = H w
  lead {x} : x ∈ B.W m → head (H (val c x)) = val c x
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (H w)
  cost v b w : cheap v b w → cheap v (l v + b) (H w)
def inject (k : ℕ) : Vec B c →ₗ[qbar] Jet B c D where
  toFun w i := if i.2.val = k then w i.1 else 0
  map_add' _ _ := by funext i; by_cases h : i.2.val = k <;> simp [h]
  map_smul' _ _ := by ext; simp
variable {P : Proj B c D} {l : Emb qbar → ℝ} (h : Good P l)
include h
theorem partial_lift {m : ℕ} (hm : m ≤ D) :
    ∃ H, Partial P m l H := by
  let k := D-m
  let e (i : Idx B c D) : Idx B c (2*D) := (i.1, ⟨k+i.2, by omega⟩)
  refine ⟨LinearMap.pi (fun i => (LinearMap.proj (e i)).comp (P.comp (inject k))),
    ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨y,hy,eq⟩ := h.image (inject k w)
    have hz : B.jets c k y = 0 := by
      funext i
      change j c (2*D) y (i.1, ⟨i.2,by omega⟩) = 0
      rw [eq, h.tri k (inject k w) 0 (fun u hu => if_neg hu.ne), map_zero]
      rfl
      exact i.2.2
    obtain ⟨x,hx,rfl⟩ := (B.frame.jets_zero_iff (B.isSplitting h.ok) hy).mp hz
    rw [show (D : ℤ)-k = m by omega] at hx
    refine ⟨x,hx,funext fun i => ?_⟩
    change _ = P (inject k w) (e i)
    rw [← eq]
    dsimp only [j]
    rw [jets_shift]
    simp [e, jets_apply]
  · intro x hx
    let y := (B.t-algebraMap qbar B c)^k * x
    have hy : y ∈ B.W D :=
      B.W_mono (by omega : (k:ℤ)+m ≤ D) (mul_mem_W (B.shift_mem c k) hx)
    have hs : ∀ i : Idx B c (2*D), i.2.val < k+1 →
        inject k (val c x) i = j c (2*D) y i := by
      rintro ⟨p,n⟩ hn
      dsimp only [j,y]
      rw [jets_shift]
      change (if n.val = k then p.val x else 0) = if k ≤ n.val then _ else _
      change n.val < k+1 at hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | hi
      · rw [if_neg hl.ne, if_neg (not_le.mpr hl)]
      · rw [if_pos hi, if_pos hi.ge]
        simp [jets_apply, hi]
    funext p
    change P (inject k (val c x)) (e (p,0)) = _
    have hi : (e (p,0)).2.val < k+1 := by simp [e]
    rw [h.tri _ _ _ hs _ hi, h.id hy, ← hs _ hi]
    exact if_pos (by simp [e])
  · intro s hp w hw i
    refine hp (inject k w) ?_ (e i)
    intro u
    change s.σ (if u.2.val = k then w u.1 else 0) =
      if u.2.val = k then w (s.e u.1) else 0
    split
    · exact hw _
    · exact map_zero _
  · intro v b w hw i
    refine h.cost _ _ (inject k w) ?_ (e i)
    intro u
    change v.abv (if u.2.val = k then w u.1 else 0) ≤ _
    split
    · exact hw _
    · rw [map_zero]; exact exp_nonneg _
def running (l : Emb qbar → ℝ) (m : ℕ) (v : Emb qbar) :=
  m * (l v + 2*v.arch (log 2))
structure Fit (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ) (J : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W ((m : ℤ) - 1), j c D x = J w
  filtered (i : ℕ) (hi : i < m) (x : B) (hx : x ∈ B.W i) :
    head (J (val c x)) = val c x ∧ ∃ y ∈ B.W i, j c D y = J (val c x)
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (J w)
  cost v w : cheap v 0 w → cheap v (running l m v) (J w)
theorem fit (m : ℕ) (hm : m ≤ D+1) : ∃ J, Fit P m l J := by
  induction m with
  | zero =>
    refine ⟨0, fun w => ⟨0, Submodule.zero_mem _, by simp⟩, fun i hi => by omega, ?_, ?_⟩
    · exact fun s _ w _ i => map_zero _
    · intro v w _ i; simp; exact (exp_pos _).le
  | succ m ih =>
    obtain ⟨J,hJ⟩ := ih (by omega)
    obtain ⟨H,hH⟩ := partial_lift h (by omega : m ≤ D)
    let F := J + H.comp (LinearMap.id - head.comp J)
    have app (w) : F w = J w + H (w - head (J w)) := rfl
    have step (w) : ∃ x ∈ B.W m, j c D x = J w := by
      obtain ⟨x,hx,e⟩ := hJ.image w
      exact ⟨x, B.W_mono (by omega) hx, e⟩
    have img (w) : ∃ x ∈ B.W m, j c D x = F w := by
      obtain ⟨x,hx,e⟩ := step w
      obtain ⟨y,hy,e'⟩ := hH.image (w - head (J w))
      exact ⟨x+y, (B.W _).add_mem hx hy, by rw [map_add,e,e',app]⟩
    refine ⟨F, by simpa using img, ?_, ?_, ?_⟩
    · intro i hi x hx
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
      · have hs := hJ.filtered _ hi' x hx
        rw [app, hs.1, sub_self, map_zero, add_zero]
        exact hs
      · refine ⟨?_, img _⟩
        obtain ⟨y,hy,e⟩ := step (val c x)
        rw [app, ← e, map_add, head_j, ← map_sub, hH.lead ((B.W _).sub_mem hx hy),
          map_sub, add_sub_cancel]
    · intro s hp w hw i
      have u := hJ.fixed s hp w hw
      rw [app, Pi.add_apply, Pi.add_apply, map_add, u i]
      congr 1
      refine hH.fixed s hp _ ?_ i
      intro p
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, hw p]
      exact congrArg (_ - ·) (u (p,0))
    · intro v w hw i
      have u := hJ.cost v w hw
      have t := v.arch_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      have := h.nonneg v
      have hw' := hw.mono (by unfold running; positivity : 0 ≤ running l m v)
      have diff : cheap v (v.arch (log 2) + running l m v) (w - head (J w)) :=
        fun p => v.abv_sub_le (hw' p) (u (p,0))
      rw [app, Pi.add_apply, show running l (m+1) v =
        v.arch (log 2) + (l v + (v.arch (log 2) + running l m v)) by
          unfold running; push_cast; ring]
      exact v.abv_add_le (u.mono (by linarith) i) (hH.cost _ _ _ diff i)
end Combining
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
  {ρ : k →+* qbar} (u : Change ρ A B)
abbrev Fix (ρ : k →+* qbar) :=
  {σ : qbar →+* qbar // σ.comp ρ = ρ}
section Galois
theorem rational [CharZero k] {x : qbar} (h : ∀ σ : Fix ρ, σ.val x = x) :
    ∃ a, ρ a = x := by
  let := ρ.toAlgebra
  have : Algebra.IsAlgebraic k qbar := .tower_top (K := ℚ) k
  have : Normal k qbar := ⟨fun _ => IsAlgClosed.splits _⟩
  have : IsGalois k qbar := ⟨⟩
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) x).mpr fun σ =>
    h ⟨σ.toAlgHom.toRingHom, RingHom.ext (fun a => σ.commutes a)⟩
variable (a : k) (σ : Fix ρ)
def labels : Slot B (ρ a) ≃ A.Fiber ρ (ρ a) := u.fiber (.id _) (ρ a)
def act (A : Cover L) : Equiv.Perm (A.Fiber ρ (ρ a)) :=
  A.mapFiberOf σ.val σ.property (RingHom.congr_fun σ.property a)
theorem act_apply (p : A.Fiber ρ (ρ a)) (x : A) :
    (act a σ A p).val x = σ.val (p.val x) := mapFiberOf_apply ..
def action : Symm B (ρ a) where
  σ := σ.val
  e := labels u a |>.trans (act a σ A) |>.trans (labels u a).symm
theorem action_e (p : Slot B (ρ a)) :
    labels u a ((action u a σ).e p) = act a σ A (labels u a p) :=
  Equiv.apply_symm_apply ..
theorem fixed_val (x : A) : (action u a σ).fixed (val (ρ a) (u x)) := by
  intro p
  change σ.val ((labels u a p).val x) = (labels u a _).val x
  rw [action_e, act_apply]
variable [CharZero k] (m : ℕ)
def basis : Module.Basis (A.frame.WIdx m) qbar (B.W m) :=
  (u.frame A.frame).WBasis m
theorem basis_image (i) : basis u m i = u.WMap m (A.frame.WBasis m i) :=
  u.WBasis_frame ..
abbrev wj (c : qbar) (m D : ℕ) : B.W m →ₗ[qbar] Jet B c D :=
  B.Wjets m c (D+1)
theorem preserved_basis (i) : (action u a σ).preserved
    (wj (ρ a) m D (basis u m i)) := by
  intro z
  rw [basis_image]
  change σ.val (B.jets _ _ (u _) z) = B.jets _ _ (u _) ((action u a σ).idx D z)
  simp only [jets_apply, coeff_taylor, Change.hasse_map]
  exact fixed_val u a σ _ z.1
theorem moved (x : B.W m) :
    ∃ y : B.W m,
      (∀ z, σ.val (wj (ρ a) m D x z) = wj (ρ a) m D y ((action u a σ).idx D z)) ∧
      ∀ i, σ.val ((basis u m).repr x i) = (basis u m).repr y i := by
  let b := basis u m
  let y := b.equivFun.symm (fun i => σ.val (b.repr x i))
  have yc (i) : σ.val (b.repr x i) = b.repr y i :=
    congrFun (b.equivFun.apply_symm_apply (fun i => σ.val (b.repr x i))).symm i
  refine ⟨y, fun z => ?_, yc⟩
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr y]
  rw [map_sum, Finset.sum_apply, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, yc, show σ.val (wj _ _ _ (b i) z) = _ from preserved_basis u a σ m i z]
theorem wj_inj (hc : M.d.eval c ≠ 0) (hm : m ≤ D) :
    Function.Injective (wj (B := B) c m D) :=
  B.frame.Wjets_injective (B.isSplitting hc) (by omega)
theorem descend (hc : M.d.eval (ρ a) ≠ 0) (hm : m ≤ D)
    (x : B.W m)
    (h : ∀ σ, (action u a σ).preserved (wj (ρ a) m D x)) :
    ∃ x' ∈ A.W m, u x' = x := by
  have fixed (i) (σ : Fix ρ) :
      σ.val ((basis u m).repr x i) = (basis u m).repr x i := by
    obtain ⟨y, hy, yc⟩ := moved (D := D) u a σ m x
    have e : x = y := (wj_inj m hc hm) (by
      funext z
      obtain ⟨z,rfl⟩ := ((action u a σ).idx D).surjective z
      exact (h σ z).symm.trans (hy z))
    rw [yc, ← e]
  choose s hs using (fun i => rational (fixed i))
  let x' := ∑ i, s i • A.frame.WBasis m i
  have e : u.WMap m x' = x := by
    simp only [x', map_sum, LinearMap.map_smulₛₗ, hs, ← basis_image]
    exact (basis u m).sum_repr x
  exact ⟨_, x'.property, congrArg Subtype.val e⟩
end Galois
variable (a : k)
section Extract
variable [CharZero k]
theorem choose_frame {P : Proj B (ρ a) D} {l : Emb qbar → ℝ} {J : Lift B (ρ a) D}
    (hc : M.d.eval (ρ a) ≠ 0) (hD : M.d.natDegree ≤ D)
    (hp : ∀ σ, (action u a σ).preserves P) (hj : Fit P (D+1) l J) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, j (ρ a) D (u (F i)) = J (val (ρ a) (u (F i))) := by
  let S (n : ℕ) := {x : A | x ∈ A.W n ∧ (n ≤ D → val (ρ a) (u x) ≠ 0 →
    j (ρ a) D (u x) = J (val (ρ a) (u x)))}
  have span (n) : Submodule.span k (S n) = A.W n := by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) fun x hx => ?_
    by_cases hn : n ≤ D
    swap
    · exact Submodule.subset_span ⟨hx, fun h => (hn h).elim⟩
    obtain ⟨lead,y,hy,eq⟩ := hj.filtered n (by omega) (u x) (u.W_iff.mpr hx)
    have inv (σ) : (action u a σ).preserved (j (ρ a) D y) := by
      rw [eq]
      exact hj.fixed _ (hp σ) _ (fixed_val u a σ x)
    obtain ⟨z,hz,hzy⟩ := descend u a n hc hn ⟨y,hy⟩ inv
    change u z = y at hzy
    subst y
    rw [← eq, head_j] at lead
    have h1 : z ∈ S n := ⟨hz,fun _ _ => by rw [eq,lead]⟩
    have h2 : x-z ∈ S n := ⟨(A.W _).sub_mem hx hz,fun _ h =>
      (h (by rw [map_sub,map_sub,lead,sub_self])).elim⟩
    rw [← sub_add_cancel x z]
    exact Submodule.add_mem _ (Submodule.subset_span h2) (Submodule.subset_span h1)
  obtain ⟨F,hF⟩ := A.exists_frame_mem S span
  refine ⟨F, fun i => (hF i).2 (((u.frame F).wt_le i).trans hD) ?_⟩
  let b := (B.isSplitting hc).basis (u.frame F).toBasis
  have e : b i = val (ρ a) (u (F i)) := by
    funext p
    change b i p = p.val _
    simp only [b,IsSplitting.basis_apply]
    rw [Change.frame_apply]
  rw [← e]
  exact b.ne_zero i
end Extract
variable [CharZero k]
theorem project (hs : A.SplitBy T) (hT : T.Regular)
    (hc : M.d.eval (ρ a) ≠ 0)
    {N : ℝ} (cost : RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim : (Module.finrank qbar (B.W D) : ℝ) ≤ N)
    (deg : (T.deg : ℝ) ≤ N) :
    ∃ (P : Proj B (ρ a) D), ∃ l,
      Good P l ∧ (∀ σ, (action u a σ).preserves P) ∧ Emb.Budget l (Echelon.expense N) := by
  obtain ⟨f,hf⟩ := hs
  have ha : L.d.eval₂ ρ (ρ a) ≠ 0 :=
    (u.line.eval₂_d (.id _) _).symm.trans_ne hc
  have : Nonempty (T.Fiber ρ (ρ a)) :=
    Fintype.card_pos_iff.mp (by rw [T.card_fiber ha]; exact Nat.pos_of_ne_zero hT.2)
  let enum (t : T.Fiber ρ (ρ a)) : Fin A.deg ≃ A.Fiber ρ (ρ a) :=
    Equiv.ofBijective _ (hf t)
  let label t := (labels u a).trans (enum t).symm
  let key t (z : Idx B (ρ a) (2*D)) := toLex (z.2.val, label t z.1)
  have hk (t) : Function.Injective (key t) := by
    intro i j e
    obtain ⟨a,b⟩ := Prod.mk.inj (toLex.injective e)
    exact Prod.ext ((label t).injective b) (Fin.ext a)
  obtain ⟨P,img,retr,tri,fixed,l,b,cheap⟩ := Echelon.exists_projection key hk
    (wj (ρ a) D (2*D)) (wj_inj D hc (by omega)) cost dim
    (by rwa [T.card_fiber ha])
  refine ⟨P,l,⟨hc,b.nonneg, fun w => ?_, fun hx => retr ⟨_,hx⟩, ?_, fun v b w => cheap v w b⟩, ?_,b⟩
  · obtain ⟨x,hx⟩ := img w
    exact ⟨x,x.property,hx⟩
  · intro m v w h i hi
    rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    refine tri {i | i.2.val < m} ?_ _ (fun j hj => sub_eq_zero.mpr (h j hj)) i hi
    intro t j hj i hij
    rcases Prod.Lex.toLex_lt_toLex.mp hij with hij | ⟨hij,_⟩
    · exact lt_trans hij hj
    · exact lt_of_eq_of_lt hij hj
  · intro σ
    refine fixed ((action u a σ).idx _) (act a σ T) ?_ σ.val ?_
    · have h (t p) : label (act a σ T t) ((action u a σ).e p) = label t p := by
        dsimp only [label]
        rw [Equiv.trans_apply, action_e, Equiv.trans_apply]
        obtain ⟨i,he⟩ := (enum t).surjective (labels u a p)
        rw [← he, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
        apply Subtype.ext
        refine Sol.ext fun x => ?_
        rw [act_apply]
        exact (act_apply a σ t (f i x)).symm
      intro t i
      exact congrArg (fun x => toLex (i.2.val,x)) (h t i.1)
    · intro x
      obtain ⟨y,hy,_⟩ := moved (D:=2*D) u a σ D x
      exact ⟨y,hy⟩
theorem economical (hs : A.SplitBy T) (hT : T.Regular)
    (hc : M.d.eval (ρ a) ≠ 0) (hD : M.d.natDegree ≤ D)
    {N : ℝ} (cost : RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim : (Module.finrank qbar (B.W D) : ℝ) ≤ N)
    (deg : (T.deg : ℝ) ≤ N) :
    ∃ F : A.Frame (Fin A.deg), ∃ l,
      Emb.Budget l ((D+1) * (Echelon.expense N + 2 * log 2)) ∧
      ∀ (v : Emb qbar) (b : Fin A.deg → qbar),
        let x := ∑ i, b i • u (F i)
        (∀ p : B.Fiber (.id _) (ρ a), v.abv (p.val x) ≤ 1) →
        ∀ j, v.abv (B.jets (ρ a) (D+1) x j) ≤ exp (l v) := by
  obtain ⟨P,l,h,p,b⟩ := project u a hs hT hc cost dim deg
  obtain ⟨J,hj⟩ := fit h _ le_rfl
  obtain ⟨F,hF⟩ := choose_frame u a hc hD p hj
  refine ⟨F,running l (D+1),?_,?_⟩
  · rw [← Nat.cast_add_one]
    exact (b.add ((Emb.budget_arch (log_nonneg (by norm_num))).mul
      (by norm_num))).mul (Nat.cast_nonneg _)
  · intro v b x hx
    change cheap _ _ (j (ρ a) D x)
    have e : j (ρ a) D x = J (val (ρ a) x) := by
      simp only [x, map_sum, map_smul, hF]
    rw [e]
    exact hj.cost v _ (fun p => (hx p).trans (exp_zero).ge)
end OAI.NumberTheory.Transcendence.Curves.Cover.Economy
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K : Type} [Field K] (ι : k →+* K) (x : K) (E : Type) [Field E] [Algebra K E]
abbrev FiberOver :=
  A.Fiber ((algebraMap K E).comp ι) (algebraMap K E x)
def fiberField : IntermediateField K E :=
  IntermediateField.adjoin K {c | ∃ (p : A.FiberOver ι x E) (a : A), p.val a = c}
theorem fiberField_le_iff (M : IntermediateField K E) :
    A.fiberField ι x E ≤ M ↔ ∀ (p : A.FiberOver ι x E) (a : A), p.val a ∈ M := by
  rw [fiberField, IntermediateField.adjoin_le_iff]
  exact ⟨fun h p a => h ⟨p, a, rfl⟩, by rintro h _ ⟨p, a, rfl⟩; exact h p a⟩
variable {A ι x E}
theorem mem_fiberField (p : A.FiberOver ι x E) (a : A) :
    p.val a ∈ A.fiberField ι x E :=
  (A.fiberField_le_iff ι x E _).mp le_rfl p a
variable {E' : Type} [Field E'] [Algebra K E']
def pushFiberOver (σ : E →ₐ[K] E') (p : A.FiberOver ι x E) : A.FiberOver ι x E' :=
  ⟨⟨σ.toRingHom.comp p.val.toRingHom, fun r => by simp⟩,
    (congrArg σ p.property).trans (σ.commutes _)⟩
@[simp]
theorem pushFiberOver_apply (σ : E →ₐ[K] E') (p : A.FiberOver ι x E) (a : A) :
    (pushFiberOver σ p).val a = σ (p.val a) :=
  rfl
variable (A ι x)
theorem bijective_pushFiberOver [IsAlgClosed E] (σ : E →ₐ[K] E') :
    Function.Bijective (pushFiberOver σ : A.FiberOver ι x E → _) := by
  have h : σ.toRingHom.comp ((algebraMap K E).comp ι) = (algebraMap K E').comp ι :=
    DFunLike.ext _ _ fun _ => σ.commutes _
  let e := A.mapFiberOf σ.toRingHom h (σ.commutes x)
  have he : ∀ p, pushFiberOver σ p = e p := fun _ =>
    Subtype.ext (Sol.ext fun _ => (A.mapFiberOf_apply ..).symm)
  rw [funext he]
  exact e.bijective
theorem map_fiberField_le (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ ≤ A.fiberField ι x E' := by
  rw [IntermediateField.map_le_iff_le_comap, fiberField_le_iff]
  exact fun p a => mem_fiberField (pushFiberOver σ p) a
theorem map_fiberField [IsAlgClosed E] (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ = A.fiberField ι x E' := by
  refine (A.map_fiberField_le ι x σ).antisymm ?_
  rw [fiberField_le_iff]
  intro p a
  obtain ⟨p, rfl⟩ := (A.bijective_pushFiberOver ι x σ).2 p
  exact ⟨_, mem_fiberField p a, rfl⟩
variable (E)
instance normal_fiberField [IsAlgClosed E] : Normal K (A.fiberField ι x E) := by
  let σ : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have h : Normal K (A.fiberField ι x (AlgebraicClosure K)) :=
    IntermediateField.normal_iff_forall_map_le.mpr fun _ => A.map_fiberField_le ι x _
  rw [← A.map_fiberField ι x σ]
  exact Normal.of_algEquiv ((A.fiberField ι x (AlgebraicClosure K)).equivMap σ)
instance isGalois_fiberField [IsAlgClosed E] [CharZero K] :
    IsGalois K (A.fiberField ι x E) := by
  exact .mk
section Action
variable {A ι x E}
def lowerFiberOver (p : A.FiberOver ι x E) :
    A.FiberOver ι x (A.fiberField ι x E) :=
  ⟨⟨p.val.toRingHom.codRestrict (A.fiberField ι x E) (mem_fiberField p),
      fun a => Subtype.ext (p.val.commutes a)⟩,
    Subtype.ext p.property⟩
@[simp]
theorem lowerFiberOver_apply (p : A.FiberOver ι x E) (a : A) :
    ((lowerFiberOver p).val a : E) = p.val a :=
  rfl
@[simp]
theorem push_lowerFiberOver (p : A.FiberOver ι x E) :
    pushFiberOver ((A.fiberField ι x E)).val (lowerFiberOver p) = p :=
  rfl
variable (A ι x E)
abbrev fiberAction : MulAction ((A.fiberField ι x E) ≃ₐ[K] (A.fiberField ι x E)) (A.FiberOver ι x E) where
  smul σ p := pushFiberOver (((A.fiberField ι x E)).val.comp σ.toAlgHom) (lowerFiberOver p)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def fiberPerm : ((A.fiberField ι x E) ≃ₐ[K] (A.fiberField ι x E)) →* Equiv.Perm (A.FiberOver ι x E) :=
  letI := fiberAction A ι x E
  MulAction.toPermHom _ _
variable {A ι x E}
variable (A ι x E)
theorem fiberPerm_injective : Function.Injective (A.fiberPerm ι x E) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨p, a, rfl⟩
  exact Subtype.ext <| congrArg (fun π : Equiv.Perm (A.FiberOver ι x E) => (π p).val a) h
instance finiteDimensional_fiberField [IsAlgClosed E] [CharZero K] :
    FiniteDimensional K (A.fiberField ι x E) := by
  have : Finite ((A.fiberField ι x E) ≃ₐ[K] (A.fiberField ι x E)) := Finite.of_injective _ (A.fiberPerm_injective ι x E)
  exact IsGalois.finiteDimensional_of_finite ..
end Action
theorem finrank_fiberField_dvd_factorial [IsAlgClosed E] [CharZero K] :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg.factorial := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  refine (Subgroup.card_dvd_of_injective _ (A.fiberPerm_injective ι x E)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  exact Nat.factorial_dvd_factorial (A.card_fiber_le ..)
theorem card_fiberOver [IsAlgClosed E] (hx : L.d.eval₂ ι x ≠ 0) :
    Fintype.card (A.FiberOver ι x E) = A.deg :=
  A.card_fiber (by rw [← Polynomial.hom_eval₂]; simpa using hx)
private theorem dvd_of_free (G X : Type*) [Group G] [MulAction G X]
    (h : ∀ x : X, ∀ g g' : G, g • x = g' • x → g = g') :
    Nat.card G ∣ Nat.card X := by
  let s := MulAction.orbitRel G X
  let f : G × Quotient s → X := fun (g, q) => g • q.out
  have hf (g : G) (q : Quotient s) : Quotient.mk s (f (g, q)) = q :=
    Eq.trans (Quotient.sound (show s (f (g, q)) q.out from ⟨g, rfl⟩)) (Quotient.out_eq q)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨g, q⟩ ⟨g', q'⟩ e
      have hq : q = q' := (hf g q).symm.trans ((congrArg (Quotient.mk s) e).trans (hf _ _))
      subst q'
      exact Prod.ext (h _ _ _ e) rfl
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
      exact ⟨(g, Quotient.mk s x), hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]
  exact dvd_mul_right _ _
variable {A} {T : Cover L}
theorem fiberPerm_pull
    (f : A →ₐ[L.R] A)
    (σ : A.fiberField ι x E ≃ₐ[K] A.fiberField ι x E) (p : A.FiberOver ι x E) :
    A.fiberPerm ι x E σ (pullFiber f p) =
      pullFiber f (A.fiberPerm ι x E σ p) :=
  rfl
variable [IsAlgClosed E]
theorem Regular.finrank_fiberField_dvd [CharZero K]
    (h : A.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg := by
  rw [← IsGalois.card_aut_eq_finrank, ← A.card_fiberOver ι x E hx, ← Nat.card_eq_fintype_card]
  let := A.fiberAction ι x E
  refine dvd_of_free _ _ ?_
  intro p σ τ he
  change A.fiberPerm ι x E σ p = A.fiberPerm ι x E τ p at he
  apply A.fiberPerm_injective
  apply Equiv.ext
  intro q
  obtain ⟨f, hf⟩ := h.1
  obtain ⟨i, rfl⟩ := (hf p).2 q
  rw [fiberPerm_pull, fiberPerm_pull, he]
variable {ι x E}
theorem SplitBy.fiberField_le_adjoin
    (hs : A.SplitBy T) (p : T.FiberOver ι x E) :
    A.fiberField ι x E ≤ IntermediateField.adjoin K (Set.range p.val) := by
  rw [fiberField_le_iff]
  intro q a
  obtain ⟨f, hf⟩ := hs
  obtain ⟨i, rfl⟩ := (hf p).2 q
  exact IntermediateField.subset_adjoin K _ ⟨f i a, rfl⟩
theorem Regular.fiberField_eq
    (h : A.Regular) (p : A.FiberOver ι x E) :
    A.fiberField ι x E = IntermediateField.adjoin K (Set.range p.val) := by
  refine (h.1.fiberField_le_adjoin p).antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨a, rfl⟩
  exact mem_fiberField p a
variable (ι x E)
theorem SplitBy.fiberField_le
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    A.fiberField ι x E ≤ T.fiberField ι x E := by
  have hp : Nonempty (T.FiberOver ι x E) := by
    rw [← Fintype.card_pos_iff, T.card_fiberOver ι x E hx]
    exact Nat.pos_of_ne_zero hT.2
  obtain ⟨p⟩ := hp
  rw [hT.fiberField_eq p]
  exact hs.fiberField_le_adjoin p
theorem SplitBy.finrank_fiberField_dvd [CharZero K]
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ T.deg :=
  (IntermediateField.finrank_dvd_of_le_right (hs.fiberField_le ι x E hT hx)).trans
    (hT.finrank_fiberField_dvd ι x E hx)
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates
open Polynomial Filter
open scoped Topology
section
variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]
theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩
end
theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim
def Averaging (K : Type*) [NormedField K] : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 0 < ‖(n : K)‖ ∧
    ∀ (M : ℝ) (f : ℕ → K), (∀ j, ‖f j‖ ≤ M) →
      ‖∑ j ∈ Finset.range n, f j‖ ≤ M * ‖(n : K)‖
theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)
theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])
theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs
section
variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]
theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)
theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i
end
section
variable {K : Type*} [NormedField K]
theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]
end
end DiskEstimates
namespace Line
open DiskEstimates Polynomial
variable {k : Type} [Field k] (L : Line k) (ι : k →+* ℂ)
theorem inv_norm_eval_d_le {R : ℝ} (hR : 0 < R) (t : ℂ)
    (h : ∀ a ∈ L.poles ι, 1/R ≤ dist t a) :
    ‖L.d.eval₂ ι t‖⁻¹ ≤ ‖ι L.d.leadingCoeff‖⁻¹ * R^L.d.natDegree := by
  have hb := norm_eval_ge (IsAlgClosed.splits (L.d.map ι))
    (show 0 ≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
  rw [eval_map, leadingCoeff_map, natDegree_map] at hb
  have hl : 0 < ‖ι L.d.leadingCoeff‖ :=
    norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le (by positivity) hb
end Line
open Polynomial
namespace Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
open Filter
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open DiskEstimates
open Polynomial hiding taylor
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
namespace Growth
variable {x : A}
theorem degree {n : ℕ} (hx : x ∈ A.W n) (m : ℕ) :
    (A.tracePoly (x^m)).natDegree ≤ n*m := by
  by_cases h : A.tracePoly (x^m) = 0
  · simp [h]
  have hp (i : ℕ) : x^i ∈ A.W (n*i) := by
    induction i with
    | zero => simpa using A.one_mem_W
    | succ i ih => simpa [pow_succ, mul_add] using mul_mem_W ih hx
  obtain ⟨F⟩ := A.exists_frame
  exact_mod_cast F.tracePoly_degree (hp m) h
variable {Ω : Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {r : ℝ}
theorem eval (hx : x ∈ A.reg) (m : ℕ) {z : Ω} (hz : L.d.eval₂ ι z ≠ 0) :
    (A.tracePoly (x^m)).eval₂ ι z = ∑ p : A.Fiber ι z, (p.val x)^m := by
  obtain ⟨F⟩ := A.exists_frame
  simpa using (A.isSplitting hz).eval₂_tracePoly F (A.reg.pow_mem hx m)
theorem growth_of_coeff {n : ℕ} (hx : x ∈ A.W n) (hr : 0 < r)
    {M C : ℝ} (hM : 0 ≤ M)
    (h : ∀ m i, ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r * s) :
    ‖p x‖ ≤ M * s^n := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  refine norm_le_of_power_sum_polynomials
    (x := fun q : A.Fiber ι (A.z p) => q.val x) _ ?_ ?_ hr hM h hs hp ⟨p,rfl⟩
  · intro m
    rw [natDegree_taylor, natDegree_map]
    exact degree hx m
  · intro m
    rw [taylor_eval, sub_add_cancel, eval_map, eval hx.1 m (A.eval_isUnit p).ne_zero]
def SumLoss (A : Cover L) (ι : k →+* Ω) (C : ℝ) : Prop :=
  ∀ {z : Ω}, L.d.eval₂ ι z ≠ 0 → ∀ {M : ℝ}, 0 ≤ M →
    ∀ f : A.Fiber ι z → Ω, (∀ p, ‖f p‖ ≤ M) → ‖∑ p, f p‖ ≤ C*M
variable {C : ℝ} (av : Averaging Ω) (hs : SumLoss A ι C)
include av hs
theorem coeff_est (hx : x ∈ A.reg) (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (h : A.spectralAt ι c r x ≤ M) (m i : ℕ) :
    ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m := by
  refine norm_coeff_mul_pow_le av _ hr (fun t ht => ?_) i
  rw [taylor_eval]
  have hS := finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := ι) L.ne)
  have ht' : t + c ∈ Metric.ball c r := by simpa [dist_eq_norm] using ht
  refine norm_eval_le_of_exclusions Metric.isOpen_ball _ hS ?_ ht'
  intro z hz hd
  have hd : L.d.eval₂ ι z ≠ 0 := by
    rw [← eval_map]
    exact hd
  rw [eval_map, eval hx m hd]
  refine hs hd (pow_nonneg hM m) _ fun p => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_spectralAt hx p.val (by rw [p.property, ← dist_eq_norm]; exact le_of_lt hz)).trans h) m
theorem bounds : A.SpectralBounds ι C where
  growthAt hx _ _ hr p :=
    growth_of_coeff hx hr (spectralAt_nonneg ..)
      (coeff_est av hs hx.1 hr (spectralAt_nonneg ..) le_rfl)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
  testAt hx _ _ hr _ hM := by
    refine ⟨coeff_est av hs hx hr hM, fun h => spectralAt_le hM ?_⟩
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    intro p hp
    simpa using growth_of_coeff hn hr hM h (s := 1) le_rfl p (by simpa)
  posAt {x} hx hne c _ hr := by
    contrapose! hne
    apply A.pt_ext ι
    intro p
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    have h := growth_of_coeff hn hr le_rfl (coeff_est av hs hx hr le_rfl hne)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
    simpa using h
end Growth
theorem spectralBounds_complex (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg := by
  refine Growth.bounds complex_averaging ?_
  intro z hz M _ f h
  simpa [A.card_fiber hz] using norm_sum_le_of_le Finset.univ (fun p _ => h p)
variable {Ω : Type} [NontriviallyNormedField Ω]
theorem spectralBounds_ultra [IsAlgClosed Ω] [IsUltrametricDist Ω]
    (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1 := by
  refine Growth.bounds (ultra_averaging _) ?_
  intro z _ M hm f h
  rw [one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun p _ => h p)
section Leading
open LaurentSeries
variable {K : Type} [Field K] {ρ : k →+* K} {σ : K →+* Ω}
omit [CharZero k] in
theorem growth_subst (z : Option K) (e : ℕ+) (f : k[X]) {b : ℝ}
    (h : ∀ i, ‖(Polynomial.taylor (σ (z.getD 0)) (f.map (σ.comp ρ))).coeff i‖ ≤ b)
    (j : ℤ) :
    ‖σ ((L.subst ρ z e (algebraMap k[X] L.R f)).coeff j)‖ ≤ b := by
  have hb := (norm_nonneg _).trans (h 0)
  cases z with
  | none =>
    by_cases hj : ∃ n : ℕ, j = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_none]
      simpa using h n
    · rw [L.coeff_subst_none_ne _ _ _ (not_exists.mp hj)]
      simpa
  | some z =>
    by_cases hj : ∃ n : ℕ, j = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_some, ← coeff_map, map_taylor, Polynomial.map_map]
      exact h n
    · rw [L.coeff_subst_some_ne _ _ _ _ (not_exists.mp hj)]
      simpa
theorem coeff_pow0 {x : K⸨X⸩} {j : ℤ} (h : HasOrder x j) (m : ℕ) :
    (x^m).coeff (m*j) = x.coeff j ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      (h.pow m).coeff_mul_add h, ih, pow_succ]
theorem Unwinds.initial_bound {z : Option K} {e : ℕ+} (h : A.Unwinds ρ z e)
    {loss : ℝ} (hs : A.SpectralBounds (σ.comp ρ) loss)
    {x : A} (hx : x ∈ A.reg) {j : ℤ}
    (hj : ∀ p : A.Branch ρ z e, HasOrder (p.val x) j)
    (p : A.Branch ρ z e) :
    ‖σ ((p.val x).coeff j)‖ ≤ A.spectralAt (σ.comp ρ) (σ (z.getD 0)) 1 x := by
  have : CharZero Ω := charZero_of_injective_ringHom (σ.comp ρ).injective
  refine le_of_norm_power_sums
    (x := fun q : A.Branch ρ z e => σ ((q.val x).coeff j)) (b := loss)
    (spectralAt_nonneg ..) ?_ p
  intro m
  obtain ⟨F⟩ := A.exists_frame
  have hb := (hs.testAt hx (c := σ (z.getD 0)) zero_lt_one (spectralAt_nonneg ..)).mp le_rfl m
  simp only [one_pow, mul_one] at hb
  have hb := growth_subst (L := L) z e _ hb (m*j)
  rw [F.algebraMap_tracePoly (A.reg.pow_mem hx m), Line.subst,
      h.isSplitting.trace, HahnSeries.coeff_sum, map_sum] at hb
  simpa only [_root_.map_pow, coeff_pow0 (hj _)] using hb
end Leading
section
variable {E : Type} [NormedField E]
structure ReadsDisk (ι : k →+* Ω) (c : Ω) (r : ℝ)
    (τ : k →+* E) (z : E) : Prop where
  pos : 0 < r
  eval (f : k[X]) {M : ℝ} :
    ‖f.eval₂ τ z‖ ≤ M ↔
      ∀ i, ‖(Polynomial.taylor c (f.map ι)).coeff i‖ * r^i ≤ M
namespace ReadsDisk
variable {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
omit [CharZero k] in
theorem standard [IsUltrametricDist Ω] {z : Ω} (hz : IsGauss ι z) :
    ReadsDisk ι 0 1 ι z where
  pos := zero_lt_one
  eval f := by simp [hz.norm_eval_le_iff]
omit [CharZero k] in
theorem scaled [IsUltrametricDist E] {σ : Ω →+* E}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hz : IsGauss σ z)
    (c : Ω) {s : Ω} (hs : 0 < ‖s‖) :
    ReadsDisk ι c ‖s‖ (σ.comp ι) (σ c + σ s * z) where
  pos := hs
  eval f := by
    have he : ((Polynomial.taylor c (f.map ι)).comp (C s * X)).eval₂ σ z =
        f.eval₂ (σ.comp ι) (σ c + σ s * z) := by
      rw [taylor_apply, eval₂_comp, eval₂_comp, eval₂_map]
      simp [add_comm]
    intro M
    rw [← he, hz.norm_eval_le_iff]
    simp only [comp_C_mul_X_coeff, hσ, norm_mul, norm_pow]
omit [CharZero k] in
theorem ne (h : ReadsDisk ι c r τ z) {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ τ z ≠ 0 := by
  intro he
  have hc := (h.eval f).mp (show ‖_‖ ≤ 0 by simp [he])
  have : Polynomial.taylor c (f.map ι) = 0 := by
    ext i
    specialize hc i
    rw [← zero_mul (r^i), mul_le_mul_iff_left₀ (pow_pos h.pos i)] at hc
    simpa using hc
  exact hf (by simpa [taylor_eq_zero] using this)
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
theorem spectral_split [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {I : Type} [Fintype I] {p : I → A.Fiber τ z} (hp : A.IsSplitting p)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ i, ‖(p i).val x‖ ≤ M := by
  obtain ⟨F⟩ := A.exists_frame
  rw [(A.spectralBounds_ultra ι).testAt hx h.pos hM]
  simp_rw [← h.eval, hp.eval₂_tracePoly F (A.reg.pow_mem hx _), _root_.map_pow]
  have : CharZero E := charZero_of_injective_ringHom τ.injective
  constructor
  · exact fun ht => le_of_norm_power_sums hM ht
  · intro hm m
    rw [one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM m) ?_
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm i) m
theorem spectral [IsAlgClosed E] [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M :=
  h.spectral_split (A.isSplitting (h.ne L.ne)) hx hM
omit [CharZero k] in
theorem norm_const (h : ReadsDisk ι c r τ z)
    (f : k[X]) {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → f.eval₂ ι w ≠ 0)
    {w : Ω} (hw : ‖w - c‖ ≤ r) :
    ‖f.eval₂ ι w‖ = ‖f.eval₂ τ z‖ := by
  simp_rw [← eval_map] at hd
  have hs := IsAlgClosed.splits (f.map ι)
  rw [← eval_map, norm_eval_eq hs hd (hw.trans_lt hr)]
  apply le_antisymm
  · simpa [taylor_coeff_zero] using (h.eval f).mp le_rfl 0
  · refine (h.eval f).mpr (norm_coeff_mul_pow_le (ultra_averaging _) _ h.pos ?_)
    intro t ht
    rw [taylor_eval, norm_eval_eq hs hd (by simpa using ht.trans hr)]
end ReadsDisk
omit [CharZero k] in
theorem norm_pow_poly_smul {τ : k →+* E} (p : A.Pt τ)
    (f : k[X]) (n : ℕ) (x : A) :
    ‖p (f^n • x)‖ = ‖f.eval₂ τ (A.z p)‖^n * ‖p x‖ := by
  rw [Algebra.smul_def, _root_.map_mul, _root_.map_pow, _root_.map_pow, norm_mul, norm_pow,
    IsScalarTower.algebraMap_apply k[X] L.R A]
  congr 3
  exact L.sol_poly (A.res p) f
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
theorem ReadsDisk.bound_iff [IsAlgClosed E] [IsUltrametricDist E]
    {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
    (h : ReadsDisk ι c r τ z)
    {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
    (x : A) {M : ℝ} (hM : 0 ≤ M) :
    (∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) ↔
      ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hn0 : 0 < ‖L.d.eval₂ τ z‖^n :=
    pow_pos (norm_pos_iff.mpr (h.ne L.ne)) n
  trans A.spectralAt ι c r (L.d^n • x) ≤ ‖L.d.eval₂ τ z‖^n * M
  · constructor
    · intro hm
      refine spectralAt_le (mul_nonneg hn0.le hM) (fun p hp => ?_)
      rw [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0]
      exact hm p hp
    · intro hm p hp
      have hb := (le_spectralAt hn p hp).trans hm
      rwa [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0] at hb
  · rw [h.spectral hn (mul_nonneg hn0.le hM)]
    refine forall_congr' fun p => ?_
    rw [norm_pow_poly_smul, p.property, mul_le_mul_iff_right₀ hn0]
theorem gauss_iff {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.val x‖ ≤ M :=
  (ReadsDisk.standard hz).spectral hx hM
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Ultrametric
open Module
def DiscreteValues (V : Type*) [Norm V] : Prop :=
  ∀ d : ℝ, 0 < d → ∃ r > d, ∀ x : V, ‖x‖ < r → ‖x‖ ≤ d
variable {K V : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
private theorem extend_one {P : Submodule K V} (ht : P ≠ ⊤) (hc : IsClosed (P : Set V))
    (c : ℝ) (hc₁ : 1 ≤ c) (hd : c = 1 → DiscreteValues P) :
    ∃ y : V, y ≠ 0 ∧ ∀ z ∈ P, ∀ a : K,
      max ‖a • y‖ ‖z‖ ≤ c * ‖a • y + z‖ := by
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ P := by
    by_contra! h
    exact ht (top_unique fun x _ => h x)
  let d := Metric.infDist x (P : Set V)
  have hne : (P : Set V).Nonempty := ⟨_, P.zero_mem⟩
  have hpos : 0 < d := (Metric.infDist_pos_iff_notMem_closure hne).mp (by rw [hc.closure_eq]; exact hx)
  obtain ⟨w, hwP, hw⟩ : ∃ w ∈ P, dist x w ≤ c * d := by
    rcases hc₁.eq_or_lt with rfl | h
    · obtain ⟨r, hr, hr'⟩ := hd rfl d hpos
      obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp hr
      refine ⟨w, hwP, ?_⟩
      rw [one_mul]
      by_contra! h
      obtain ⟨u, huP, hu⟩ := (Metric.infDist_lt_iff hne).mp h
      have hw' : dist u w < r :=
        (IsUltrametricDist.dist_triangle_max u x w).trans_lt
          (max_lt (by rw [dist_comm]; exact hu.trans hw) hw)
      have hs : dist u w ≤ d := by
        rw [dist_eq_norm] at hw' ⊢
        exact hr' ⟨_, P.sub_mem huP hwP⟩ hw'
      exact lt_irrefl _ ((IsUltrametricDist.dist_triangle_max x u w).trans_lt
        (max_lt hu (hs.trans_lt h)))
    · obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp (show d < c * d from lt_mul_of_one_lt_left hpos h)
      exact ⟨_, hwP, hw.le⟩
  refine ⟨x - w, sub_ne_zero.mpr (by rintro rfl; contradiction), ?_⟩
  intro z hz a
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  have hb : ‖a • (x - w)‖ ≤ c * ‖a • (x - w) + z‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul, norm_zero]; exact mul_nonneg hc₀ (norm_nonneg _)
    rw [norm_smul, ← dist_eq_norm, show a • (x - w) + z = a • (x - (w - a⁻¹ • z)) by
         rw [← sub_add, smul_add, smul_inv_smul₀ ha],
        norm_smul, mul_left_comm c, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_dist_of_mem (show _ ∈ (P : Set V) from P.sub_mem hwP (P.smul_mem _ hz))) hc₀))
      (norm_nonneg _)
  refine max_le hb ?_
  have h := IsUltrametricDist.norm_add_le_max (-(a • (x - w))) (a • (x - w) + z)
  rw [neg_add_cancel_left, norm_neg] at h
  exact h.trans (max_le hb (le_mul_of_one_le_left (norm_nonneg _) hc₁))
variable {ι : Type*} [Fintype ι]
def IsFrame (K : Type*) [NontriviallyNormedField K] [NormedSpace K V] (e : ι → V) (c : ℝ) : Prop :=
  (∀ i, e i ≠ 0) ∧ ∀ (a : ι → K) (i : ι),
    ‖a i • e i‖ ≤ c * ‖∑ j, a j • e j‖
variable {e : ι → V} {c : ℝ}
omit [IsUltrametricDist V] in
theorem IsFrame.linearIndependent (h : IsFrame K e c) : LinearIndependent K e := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  simpa [ha, h.1] using h.2 a i
theorem IsFrame.discrete (h : IsFrame K e 1) (hd : DiscreteValues K) :
    DiscreteValues (Submodule.span K (Set.range e)) := by
  intro d hp
  have he i : 0 < ‖e i‖ := norm_pos_iff.mpr (h.1 i)
  choose r hr hr' using fun i => hd _ (div_pos hp (he i))
  obtain ⟨y, hy, hy'⟩ : ∃ y > d, ∀ i, y ≤ r i * ‖e i‖ := by
    cases isEmpty_or_nonempty ι
    · exact ⟨d + 1, lt_add_one d, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => r i * ‖e i‖
      exact ⟨_, (div_lt_iff₀ (he i)).mp (hr i), hi⟩
  refine ⟨_, hy, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  change ‖∑ i, a i • e i‖ < y → ‖∑ i, a i • e i‖ ≤ d
  intro hx'
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le
  intro i _
  have hbound := h.2 a i
  rw [norm_smul, one_mul] at hbound
  rw [norm_smul, ← le_div_iff₀ (he i)]
  apply hr'
  apply lt_of_mul_lt_mul_right _ (he i).le
  exact hbound.trans_lt (hx'.trans_le (hy' i))
theorem exists_frame [CompleteSpace K] [FiniteDimensional K V] {n : ℕ} (hn : n ≤ finrank K V)
    (hc : 1 ≤ c) (hd : c = 1 → DiscreteValues K) :
    ∃ e : Fin n → V, IsFrame K e c := by
  induction n generalizing c with
  | zero => exact ⟨0, isEmptyElim, fun _ => isEmptyElim⟩
  | succ n ih =>
    have hroot := Real.one_le_sqrt.mpr hc
    have hmul := Real.mul_self_sqrt (zero_le_one.trans hc)
    have hd' : √c = 1 → DiscreteValues K :=
      fun h => hd (by rw [← hmul, h, one_mul])
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hn) hroot hd'
    let P := Submodule.span K (Set.range e)
    have ht : P ≠ ⊤ := by
      have : finrank K P = n := (finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _)
      intro h
      rw [h, finrank_top] at this
      omega
    have hdP : √c = 1 → DiscreteValues P := by
      intro h
      rw [h] at he
      exact he.discrete (hd' h)
    obtain ⟨y, hy, hy'⟩ := extend_one ht P.closed_of_finiteDimensional _ hroot hdP
    refine ⟨Fin.cons y e, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using he.1 i
    · intro a i
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      let b := fun j : Fin n => a j.succ
      have hz : (∑ j, b j • e j) ∈ P :=
        (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨b, rfl⟩
      obtain ⟨h1, h2⟩ := max_le_iff.mp (hy' _ hz (a 0))
      rw [← hmul, mul_assoc]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact h1.trans (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hroot)
      | succ j =>
        rw [Fin.cons_succ]
        exact (he.2 b j).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
variable (K V)
theorem exists_basis [CompleteSpace K] [FiniteDimensional K V] (hc : 1 ≤ c)
    (hd : c = 1 → DiscreteValues K) :
    ∃ e : Basis (Fin (finrank K V)) K V, IsFrame K e c := by
  obtain ⟨e, he⟩ := exists_frame (K := K) (V := V) le_rfl hc hd
  have htop := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _))
  refine ⟨Basis.mk he.linearIndependent htop.ge, ?_⟩
  rwa [Basis.coe_mk]
variable {K V} {b : Basis ι K V}
omit [IsUltrametricDist V] in
theorem IsFrame.repr_bound (h : IsFrame K b c) (v : V) (i : ι) :
    ‖b.repr v i‖ * ‖b i‖ ≤ c * ‖v‖ := by
  have hv := h.2 (b.repr v) i
  rwa [norm_smul, b.sum_repr] at hv
end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Ultrametric
open Module
open scoped Classical
section Dual
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {ι : Type*} [Fintype ι]
variable [DecidableEq ι]
theorem repr_eq_trace (b : Basis ι K L) (x : L) (i : ι) :
    b.repr x i = Algebra.trace K L (b.traceDual i * x) := by
  have h := b.traceDual.traceDual_repr_apply x i
  rw [b.traceDual_traceDual] at h
  rw [mul_comm]
  exact h
variable {C : Type*} [Field C] [Algebra K C] [IsAlgClosed C]
theorem traceDual_diagonal (b : Basis ι K L) (τ σ : L →ₐ[K] C) :
    ∑ i, τ (b i) * σ (b.traceDual i) = if σ = τ then 1 else 0 := by
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K L C)
    (fun g => (∑ i, τ (b i) * g (b.traceDual i)) - if g = τ then 1 else 0) ?_ σ
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ i, τ (b.repr x i • b i) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum, ← map_mul, ← trace_eq_sum_embeddings]
      rw [repr_eq_trace, map_smul, Algebra.smul_def, mul_comm (τ _)]
    _ = _ := by rw [← map_sum, b.sum_repr]; simp
theorem sum_mul_traceDual (b : Basis ι K L) :
    ∑ i, b i * b.traceDual i = 1 := by
  let τ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply (show Function.Injective τ from τ.injective)
  simp only [map_sum, map_mul, map_one, traceDual_diagonal, ite_true]
end Dual
section Gap
variable (K L : Type*) [Field K] [NormedField L] [Algebra K L]
def traceGap : ℝ :=
  sInf (norm '' {x | Algebra.trace K L x = 1})
private theorem traceGap_bddBelow : BddBelow (norm '' {x | Algebra.trace K L x = 1}) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩
theorem traceGap_le {x : L} (hx : Algebra.trace K L x = 1) :
    traceGap K L ≤ ‖x‖ :=
  csInf_le (traceGap_bddBelow K L) ⟨x, hx, rfl⟩
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
theorem le_traceGap {r : ℝ} (h : ∀ x : L, Algebra.trace K L x = 1 → r ≤ ‖x‖) :
    r ≤ traceGap K L := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective K L 1
  refine le_csInf ⟨‖x‖, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy
theorem traceGap_nonneg : 0 ≤ traceGap K L :=
  le_traceGap _ _ fun _ _ => norm_nonneg _
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Gap
section Norm
variable (K L : Type*) [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
theorem traceGap_mul_norm_trace_le (x : L) :
    traceGap K L * ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  by_cases e : Algebra.trace K L x = 0
  · simp [e]
  rw [← le_div_iff₀ (norm_pos_iff.mpr e), div_eq_inv_mul, ← norm_inv, ← norm_smul]
  exact traceGap_le _ _ (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e])
theorem traceGap_mul_norm_finrank_le_one :
    traceGap K L * ‖(finrank K L : K)‖ ≤ 1 := by
  have h := traceGap_mul_norm_trace_le K L (algebraMap K L 1)
  rwa [Algebra.trace_algebraMap, map_one, norm_one, nsmul_one] at h
variable {K L}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] {b : Basis ι K L}
theorem IsFrame.mul_traceDual_le {c : ℝ} (h : IsFrame K b c) (hc : 0 < c) (i : ι) :
    ‖b i‖ * ‖b.traceDual i‖ ≤ c * traceGap K L := by
  rw [← div_le_iff₀' hc]
  apply le_traceGap
  intro x hx
  rw [div_le_iff₀' hc, ← le_div_iff₀ (norm_pos_iff.mpr (b.traceDual.ne_zero i))]
  have hy := h.repr_bound (x / b.traceDual i) i
  rwa [repr_eq_trace, mul_div_cancel₀ _ (b.traceDual.ne_zero i), hx, norm_one, one_mul,
    norm_div, ← mul_div_assoc] at hy
variable (K L)
private theorem le_of_slack {a b : ℝ} (h : ∀ c : ℝ, 1 < c → a ≤ c * b) : a ≤ b := by
  have he : a ≤ 1 * b := by
    apply ge_of_tendsto (f := fun c => c * b) (x := nhdsWithin (1 : ℝ) (Set.Ioi 1))
    · exact (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    · exact Filter.eventually_of_mem self_mem_nhdsWithin h
  simpa using he
theorem one_le_traceGap [CompleteSpace K] [IsUltrametricDist L] : 1 ≤ traceGap K L := by
  apply le_of_slack
  intro c hc
  obtain ⟨e, he⟩ := exists_basis K L hc.le (by intro h; exact (hc.ne' h).elim)
  have hc₀ := zero_lt_one.trans hc
  rw [← norm_one (α := L), ← sum_mul_traceDual e]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hc₀.le (traceGap_nonneg _ _))
  intro i _
  rw [norm_mul]
  exact he.mul_traceDual_le hc₀ i
end Norm

end OAI.NumberTheory.Transcendence.Ultrametric
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Ultrametric
open Module PowerSeries
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem sum_repr_mul_traceDual (b : Basis ι K L) (x : L) (j : ι) :
    ∑ i, (b.repr (x * b i) j) • b.traceDual i = x * b.traceDual j := by
  convert b.traceDual.sum_repr (x * b.traceDual j) using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq_trace, repr_eq_trace, b.traceDual_traceDual]
  congr 2
  ring
private theorem defect_eq (b : Basis ι K L) (D : L →+ L) (x : L) :
    D x =
      ∑ i, ((D x * b i + x * D (b i) - D (x * b i)) +
        ∑ j, (D ((b.repr (x * b i) j) • b j) - (b.repr (x * b i) j) • D (b j)))
        * b.traceDual i := by
  simp_rw [Finset.sum_sub_distrib, ← map_sum, b.sum_repr,
    ← add_sub_assoc, sub_add_cancel]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_mul_traceDual, mul_one]
  rw [eq_sub_iff_add_eq, add_right_inj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [smul_mul_assoc, ← mul_smul_comm _ (D (b j)), ← Finset.mul_sum,
    sum_repr_mul_traceDual]
  ring
end
variable [CompleteSpace K] [IsUltrametricDist L]
open Filter Topology
theorem derivation_bound (D : L →+ L) {M : ℝ} (hM : 0 ≤ M)
    (d : ∀ x y, ‖D x * y + x * D y - D (x * y)‖ ≤ M * (‖x‖ * ‖y‖))
    (hd : ∀ a, ‖D (algebraMap K L a)‖ ≤ M * ‖a‖)
    (x : L) :
    ‖D x‖ ≤ M * ‖x‖ * traceGap K L := by
  have s (a : K) (y : L) : ‖D (a • y) - a • D y‖ ≤ M * (‖a‖ * ‖y‖) := by
    simp only [Algebra.smul_def]
    set z := algebraMap K L a
    rw [show _ - z * D y =
        D z * y - (D z * y + z * D y - D (z * y)) by ring]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd a) (norm_nonneg _)
    · simpa only [norm_neg, z, norm_algebraMap'] using d z y
  rw [← one_mul (M * _), ← one_mul (traceGap _ _)]
  refine ge_of_tendsto (show Tendsto (fun c => c * (M * ‖x‖) * (c * traceGap K L))
    (𝓝[>] (1 : ℝ)) (𝓝 _) from
    (continuousWithinAt_id.mul continuousWithinAt_const).mul
      (continuousWithinAt_id.mul continuousWithinAt_const)) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 1 < c)
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨b,hb⟩ := exists_basis K L hc.le (fun e => (hc.ne' e).elim)
  have := traceGap_nonneg K L
  rw [defect_eq b D x]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.mul_traceDual_le hc0 i) (by positivity))
  rw [← mul_assoc _ ‖b i‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [mul_assoc, mul_assoc]
    exact (d ..).trans (le_mul_of_one_le_left (by positivity) hc.le)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) (fun j _ => (s ..).trans ?_)
    rw [mul_left_comm c M, mul_assoc, mul_assoc, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (hb.repr_bound _ j) hM
theorem coeff_bound_of_base (f : L →+* L⟦X⟧)
    (hf : ∀ x, constantCoeff (f x) = x)
    (hd : ∀ (n : ℕ) a, ‖coeff n (f (algebraMap K L a))‖ ≤ ‖a‖)
    (n : ℕ) (x : L) :
    ‖coeff n (f x)‖ ≤ ‖x‖ * traceGap K L ^ (2 * n - 1) := by
  have hG := one_le_traceGap K L
  set G := traceGap K L
  have hGp : 0 ≤ G := zero_le_one.trans hG
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hf]
    rw [show 2*n-1 = 2*n-2+1 by omega, pow_succ, ← mul_assoc, mul_comm ‖x‖]
    let D := (coeff (R := L) n).toAddMonoidHom.comp f.toAddMonoidHom
    refine derivation_bound D (by positivity) ?_
      (fun a => (hd n a).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hG))) x
    intro a b
    change ‖coeff n (f a) * b + a * coeff n (f b) - coeff n (f (a*b))‖ ≤ _
    rw [norm_sub_rev, map_mul]
    have h : coeff n (f a * f b) - (coeff n (f a) * b + a * coeff n (f b)) =
        coeff n ((f a - C a) * (f b - C b)) := by
      simp [mul_sub, sub_mul, coeff_C, hn]
      ring
    rw [h, coeff_mul]
    have hn0 : 0 ≤ G ^ (2*n-2) * (‖a‖ * ‖b‖) := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn0 ?_
    rintro ⟨i,j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    change i + j = n at hij
    by_cases hi : i = 0
    · simpa [hi,hf] using hn0
    by_cases hj : j = 0
    · simpa [hj,hf] using hn0
    simp only [map_sub, coeff_C, hi, hj, ite_false, sub_zero]
    rw [norm_mul]
    refine (mul_le_mul (ih i (by omega) a) (ih j (by omega) b)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add,
      show 2*i-1+(2*j-1) = 2*n-2 by omega, mul_comm]
theorem lift_norm (t : K →+* K⟦X⟧)
    (ht : ∀ x, constantCoeff (t x) = x)
    (hd : ∀ (n : ℕ) x, ‖coeff n (t x)‖ ≤ ‖x‖)
    {g : ℕ} (hg : finrank K L ∣ g) :
    ∃ f : L →+* L⟦X⟧, (∀ x, constantCoeff (f x) = x) ∧
      (∀ a, f (algebraMap K L a) = map (algebraMap K L) (t a)) ∧
      (∀ (n : ℕ) x, ‖coeff n (f x)‖ * (‖(g : L)‖ ^ 2)^n ≤ ‖x‖) := by
  have := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨f,he,hf⟩ := Curves.Taylor.exists_lift
    ((PowerSeries.map (algebraMap K L)).comp t) (.id L) (fun a => by
      rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, ht]; rfl)
  refine ⟨f,hf,he, fun n x => ?_⟩
  have hb := coeff_bound_of_base (K := K) f hf
    (by simpa only [he, RingHom.comp_apply, coeff_map, norm_algebraMap']) n x
  have hG := traceGap_nonneg K L
  have hg' : traceGap K L * ‖(g : L)‖ ≤ 1 := by
    obtain ⟨m,rfl⟩ := hg
    rw [Nat.cast_mul, norm_mul, ← mul_assoc]
    have hm : traceGap K L * ‖(finrank K L : L)‖ ≤ 1 := by
      simpa only [← map_natCast (algebraMap K L), norm_algebraMap'] using
        traceGap_mul_norm_finrank_le_one K L
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
      (IsUltrametricDist.norm_natCast_le_one ..)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_traceGap K L) (Nat.sub_le _ _)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  rw [← pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hg')
end OAI.NumberTheory.Transcendence.Ultrametric
namespace OAI.NumberTheory.Transcendence.IsGauss
open PowerSeries
open scoped Polynomial
variable {k K : Type*} [Field k] [NormedField K] [IsUltrametricDist K]
  {ι : k →+* K} {z : K}
private theorem taylor_bound (hz : IsGauss ι z) (p : k[X]) (n : ℕ) :
    ‖(Polynomial.taylor z (p.map ι)).coeff n‖ ≤ ‖p.eval₂ ι z‖ := by
  rw [Polynomial.taylor_coeff]
  refine Gauss.norm_eval_le (ι := .id K) hz.norm_eq_one.le _ fun i => ?_
  rw [RingHom.id_apply, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (hz.norm_coeff_le ..)
private theorem quot_bound (x y : K⟦X⟧) (hy : constantCoeff y ≠ 0)
    (h : ∀ i, ‖coeff i y‖ ≤ ‖constantCoeff y‖)
    {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i, ‖coeff i (x * y)‖ ≤ M * ‖constantCoeff y‖) (i : ℕ) :
    ‖coeff i x‖ ≤ M := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy), ← norm_mul, ← coeff_mul_C]
    have he : x * C (constantCoeff y) = x * y + x * (C (constantCoeff y) - y) := by ring
    rw [he, map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx i) ?_)
    rw [coeff_mul]
    have hb : 0 ≤ M * ‖constantCoeff y‖ := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb ?_
    rintro ⟨a,b⟩ hab
    have hn : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h0 : b = 0
    · simpa [h0] using hb
    rw [norm_mul]
    refine mul_le_mul (ih a (by omega)) ?_ (norm_nonneg _) hM
    simpa [coeff_C,h0] using h b
open scoped nonZeroDivisors
private theorem exists_rat (hz : IsGauss ι z) :
    ∃ f : RatFunc k →+* K⟦X⟧,
      (∀ p : k[X], f (algebraMap _ _ p) = (Polynomial.taylor z (p.map ι) : K[X])) ∧
      (∀ a, constantCoeff (f a) = hz.evalRat a) ∧
      (∀ a i, ‖coeff i (f a)‖ ≤ ‖hz.evalRat a‖) := by
  let g := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom z).toRingHom.comp (Polynomial.mapRingHom ι))
  have hg (p : k[X]) : constantCoeff (g p) = p.eval₂ ι z := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (Polynomial.taylor z (p.map ι) : K⟦X⟧) = _
    rw [Polynomial.coeff_coe, Polynomial.taylor_coeff_zero, Polynomial.eval_map]
  have hu (p : k[X]⁰) : IsUnit (g p) := by
    rw [isUnit_iff_constantCoeff, hg]
    exact ((map_ne_zero_iff _ hz.eval_injective).mpr (nonZeroDivisors.ne_zero p.prop)).isUnit
  let f : RatFunc k →+* K⟦X⟧ := IsLocalization.lift hu
  have hf (p : k[X]) : f (algebraMap _ _ p) = g p := IsLocalization.lift_eq _ _
  have he : constantCoeff.comp f = hz.evalRat := by
    apply IsLocalization.ringHom_ext k[X]⁰
    exact RingHom.ext fun p => by simp [hf,hg]
  refine ⟨f,hf,DFunLike.congr_fun he,fun a => ?_⟩
  have hb (p : k[X]) (i : ℕ) : ‖coeff i (g p)‖ ≤ ‖constantCoeff (g p)‖ := by
    rw [hg]
    change ‖coeff i (Polynomial.taylor z (p.map ι) : K⟦X⟧)‖ ≤ _
    rw [Polynomial.coeff_coe]
    exact taylor_bound hz p i
  obtain ⟨⟨p,q⟩,h⟩ := IsLocalization.surj k[X]⁰ a
  refine quot_bound (f a) (g q) ((hu q).map _).ne_zero (hb q) (norm_nonneg _) (fun i => ?_)
  rw [← he, RingHom.comp_apply _ f, ← norm_mul, ← map_mul, ← hf q, ← map_mul, h, hf]
  exact hb p i
variable [CompleteSpace K]
open PowerSeries.WithPiTopology
omit [IsUltrametricDist K] in
private theorem extendBounded {σ : k →+* K} (hd : DenseRange σ)
    (f : k →+* K⟦X⟧) (hb : ∀ a i, ‖coeff i (f a)‖ ≤ ‖σ a‖) :
    ∃ g : K →+* K⟦X⟧, Continuous g ∧ ∀ a, g (σ a) = f a := by
  let := NormedField.induced k K σ σ.injective
  have hu := (AddMonoidHomClass.isometry_of_norm σ (fun _ => rfl)).isUniformInducing
  have hc : UniformContinuous f := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, tendsto_iff_coeff_tendsto]
    intro i
    rw [map_zero]
    apply squeeze_zero_norm (fun a => hb a i)
    change Filter.Tendsto (fun a => ‖a‖) _ _
    simpa using (continuous_norm.tendsto (0 : k))
  exact ⟨IsDenseInducing.extendRingHom hu hd hc,
    (uniformContinuous_uniformly_extend hu hd hc).continuous,
    (hu.isDenseInducing hd).extend_eq hc.continuous⟩
theorem exists_taylor (hz : IsGauss ι z) (hd : DenseRange hz.evalRat) :
    ∃ g : K →+* K⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧
      (∀ n a, ‖coeff n (g a)‖ ≤ ‖a‖) ∧
      (∀ c, g (ι c) = C (ι c)) ∧ g z = C z + X := by
  obtain ⟨f,hp,hf,hb⟩ := exists_rat hz
  obtain ⟨g,hc,hg⟩ := extendBounded hd f hb
  have hp' (p : k[X]) :
      g (p.eval₂ ι z) = (Polynomial.taylor z (p.map ι) : K[X]) := by
    rw [← hz.evalRat_polynomial, hg, hp]
  refine ⟨g,fun a => hd.induction_on a ?_ ?_, fun n a => hd.induction_on a ?_ ?_,
    fun c => by simpa using hp' (Polynomial.C c),
    by simpa [add_comm] using hp' Polynomial.X⟩
  · exact isClosed_eq ((continuous_constantCoeff _).comp hc) continuous_id
  · intro a
    rw [hg, hf]
  · exact isClosed_le ((continuous_coeff _ n).comp hc).norm continuous_norm
  · intro a
    rw [hg]
    exact hb a n
end OAI.NumberTheory.Transcendence.IsGauss
end
end
section
section
noncomputable section
universe u
namespace OAI.NumberTheory.Transcendence.Gauss
open Topology UniformSpace
variable {k : Type u} [Field k]
theorem exists_completion (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K), (∀ a, ‖ι a‖ = v a) ∧ DenseRange ι := by
  let := v.toNormedField
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv
  let : NontriviallyNormedField (Completion k) :=
    { non_trivial := by
        obtain ⟨a, ha⟩ := hnt
        exact ⟨a, by rwa [Completion.norm_coe]⟩ }
  exact ⟨Completion k, inferInstance, IsUltrametricDist.of_normedAlgebra k,
    inferInstance, algebraMap _ _, Completion.norm_coe, Completion.denseRange_coe⟩
abbrev normedAlgebra {K L : Type*} [NormedField K] [NormedField L]
    (j : K →+* L) (hj : ∀ a, ‖j a‖ = ‖a‖) : NormedAlgebra K L :=
  letI := j.toAlgebra
  { norm_smul_le := fun a x ↦ le_of_eq (by
      change ‖j a * x‖ = _
      rw [norm_mul, hj]) }
theorem exists_closure (K : Type u) [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  let A := AlgebraicClosure K
  let := spectralNorm.normedField K A
  let := spectralNorm.normedAlgebra K A
  have := IsUltrametricDist.of_normedAlgebra K (L := A)
  have hnt : ∃ a : A, 1 < ‖a‖ := by
    obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K A a, by rwa [norm_algebraMap']⟩
  obtain ⟨Ω, n, ult, cp, j, hj, hd⟩ := exists_completion
    (NormedField.toAbsoluteValue A) IsUltrametricDist.norm_add_le_max hnt
  change ∀ a, ‖j a‖ = ‖a‖ at hj
  let := normedAlgebra (j.comp (algebraMap K A))
    (fun a ↦ (hj _).trans (norm_algebraMap' A a))
  let := j.toAlgebra
  have := (RingHom.charZero_iff (algebraMap K Ω).injective).mp inferInstance
  refine ⟨Ω, n, ult, cp, IsAlgClosed.of_denseRange (K := A) hd, inferInstance, Dense.mono ?_ hd⟩
  rintro _ ⟨a, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algHom
    ({ j with commutes' := fun _ ↦ rfl } : A →ₐ[K] Ω)
theorem exists_algClosed_of_nontrivial [CharZero k] (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨K, _, _, _, j, hj, _⟩ := exists_completion v hv hnt
  have := (RingHom.charZero_iff j.injective).mp inferInstance
  obtain ⟨Ω, n, ult, cp, ac, alg, _⟩ := exists_closure K
  exact ⟨Ω, n, ult, cp, ac, (algebraMap K Ω).comp j,
    fun a ↦ (norm_algebraMap' Ω _).trans (hj a)⟩
variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
theorem gaussAbs_nontrivial (hnt : ∃ a, 1 < v a) : ∃ f, 1 < gaussAbs v hv f := by
  obtain ⟨a, ha⟩ := hnt
  exact ⟨RatFunc.C a, by rwa [gaussAbs_C]⟩
include hv in
theorem exists_completedGauss (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K) (x : K) (hx : IsGauss ι x),
      (∀ a, ‖ι a‖ = v a) ∧ DenseRange hx.evalRat := by
  obtain ⟨K, n, ult, cp, j, hj, hd⟩ := exists_completion
    (gaussAbs v hv) (nonarch_gaussAbs v hv) (gaussAbs_nontrivial v hv hnt)
  refine ⟨K, n, ult, cp, _, _, IsGauss.of_evalRat v hv j hj,
    fun a ↦ (hj _).trans (gaussAbs_C v hv a), ?_⟩
  rwa [IsGauss.evalRat_eq]
open Polynomial in
include hv in
theorem exists_rat_abs {r : ℝ} (hr : 0 < r) :
    ∃ w : AbsoluteValue (RatFunc k) ℝ, IsNonarchimedean w ∧
      (∀ a, w (RatFunc.C a) = v a) ∧ w RatFunc.X = r := by
  let := gaussNorm_isAbsoluteValue hv hr
  let g := IsAbsoluteValue.toAbsoluteValue (gaussNorm v r)
  have hg : IsNonarchimedean g := isNonarchimedean_gaussNorm v hv hr.le
  refine ⟨fracAbs g hg (RatFunc k), nonarch_fracAbs g hg (RatFunc k), fun a ↦ ?_, ?_⟩
  · rw [← RatFunc.algebraMap_C, fracAbs_algebraMap]
    exact gaussNorm_C v r a
  · rw [← RatFunc.algebraMap_X, fracAbs_algebraMap]
    change gaussNorm v r X = r
    rw [← monomial_one_one_eq_X, gaussNorm_monomial]
    simp
include hv in
theorem exists_algClosed [CharZero k] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨w, hw, he, hx⟩ := exists_rat_abs v hv zero_lt_two
  obtain ⟨Ω, n, ult, cp, ac, j, hj⟩ := exists_algClosed_of_nontrivial w hw
    ⟨RatFunc.X, one_lt_two.trans_eq hx.symm⟩
  exact ⟨Ω, n, ult, cp, ac, j.comp RatFunc.C, fun a ↦ (hj _).trans (he a)⟩
end OAI.NumberTheory.Transcendence.Gauss
namespace OAI.NumberTheory.Transcendence.IsGauss
variable {k K Ω : Type*} [Field k] [NormedField K] [NormedField Ω]
variable {ι : k →+* K} {x : K} {j : k →+* Ω} {y : Ω}
variable (hx : IsGauss ι x) (hd : DenseRange hx.evalRat)
variable [IsUltrametricDist K] [IsUltrametricDist Ω] [CompleteSpace Ω]
end OAI.NumberTheory.Transcendence.IsGauss
namespace OAI.NumberTheory.Transcendence.Gauss
variable {L : Type*} [Field L]
private structure GraphStep (s : Set (L × ℝ)) (x y : L) (a b : ℝ) : Prop where
  unique : x = y → a = b
  nonneg : 0 ≤ a
  zero : a = 0 ↔ x = 0
  neg : (-x, a) ∈ s
  inv : (x⁻¹, a⁻¹) ∈ s
  mul : (x * y, a * b) ∈ s
  add : ∃ c ≤ max a b, (x + y, c) ∈ s
private structure IsGraph (s : Set (L × ℝ)) : Prop where
  zero : (0, 0) ∈ s
  one : (1, 1) ∈ s
  step {x y : L} {a b : ℝ} : (x, a) ∈ s → (y, b) ∈ s → GraphStep s x y a b
private theorem isGraph_range {K : Type*} [Field K] (j : K →+* L)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    IsGraph (Set.range fun x ↦ (j x, v x)) := by
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
  rintro _ _ _ _ ⟨x, h⟩ ⟨y, h'⟩
  cases h; cases h'
  exact ⟨fun e ↦ congrArg v (j.injective e), v.nonneg x, by simp,
    ⟨-x, by simp⟩, ⟨x⁻¹, by simp⟩, ⟨x * y, by simp⟩, _, hv x y, x + y, by simp⟩
private theorem IsGraph.maximal {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ t, s ⊆ t ∧ Maximal IsGraph t := by
  refine zorn_subset_nonempty {t | IsGraph t} ?_ s h
  rintro C hC hch ⟨u, hu⟩
  change ∀ ⦃t⦄, t ∈ C → IsGraph t at hC
  refine ⟨⋃₀ C, ⟨⟨u, hu, (hC hu).zero⟩, ⟨u, hu, (hC hu).one⟩, ?_⟩,
    fun _ ht ↦ Set.subset_sUnion_of_mem ht⟩
  rintro x y a b ⟨r, hr, hx⟩ ⟨r', hr', hy⟩
  obtain ⟨t, ht, hrt, hr't⟩ := hch.directedOn r hr r' hr'
  obtain ⟨he, hn, hz, hn', hi, hm, c, hc, hp⟩ := (hC ht).step (hrt hx) (hr't hy)
  exact ⟨he, hn, hz, ⟨t, ht, hn'⟩, ⟨t, ht, hi⟩, ⟨t, ht, hm⟩, c, hc, t, ht, hp⟩
private theorem IsGraph.range {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ (K : Subfield L) (v : AbsoluteValue K ℝ),
      IsNonarchimedean v ∧ s = Set.range (fun x : K ↦ ((x : L), v x)) := by
  let K : Subfield L := {
    carrier := {x | ∃ a, (x, a) ∈ s}
    zero_mem' := ⟨_, h.zero⟩
    one_mem' := ⟨_, h.one⟩
    mul_mem' := by rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, (h.step hx hy).mul⟩
    neg_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).neg⟩
    inv_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).inv⟩
    add_mem' := by
      rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩
      obtain ⟨c, _, hc⟩ := (h.step hx hy).add
      exact ⟨c, hc⟩ }
  choose f hf using show ∀ x : K, ∃ a, ((x : L), a) ∈ s from fun x ↦ x.2
  have st (x y : K) := h.step (hf x) (hf y)
  have he (x : K) {a : ℝ} (ha : ((x : L), a) ∈ s) : f x = a :=
    (h.step (hf x) ha).unique rfl
  have hn (x : K) := (st x x).nonneg
  have hadd : IsNonarchimedean f := by
    intro x y
    obtain ⟨c, hc, hp⟩ := (st x y).add
    rwa [he (x + y) hp]
  let v : AbsoluteValue K ℝ := {
    toFun := f
    map_mul' x y := he _ (st x y).mul
    nonneg' := hn
    eq_zero' x := by simpa using (st x x).zero
    add_le' x y := (hadd x y).trans (max_le_add_of_nonneg (hn x) (hn y)) }
  refine ⟨K, v, hadd, Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr hf)⟩
  rintro ⟨x, a⟩ ha
  exact ⟨⟨x, a, ha⟩, Prod.ext rfl (he _ ha)⟩
open Polynomial in
private theorem IsGraph.isAlgebraic (K : Subfield L) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v)
    (hmax : Maximal IsGraph (Set.range fun x : K ↦ ((x : L), v x))) :
    Algebra.IsAlgebraic K L := by
  constructor
  intro x
  by_contra hx
  have hinj : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let j : RatFunc K →+* L := IsFractionRing.lift hinj
  have he (p : K[X]) : j (algebraMap _ _ p) = aeval x p :=
    IsFractionRing.lift_algebraMap hinj p
  have hs : Set.range (fun y : K ↦ ((y : L), v y)) ⊆
      Set.range (fun f ↦ (j f, gaussAbs v hv f)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨RatFunc.C y, ?_⟩
    dsimp only
    rw [gaussAbs_C, ← RatFunc.algebraMap_C, he, aeval_C]
    rfl
  obtain ⟨y, hy⟩ := hmax.2 (isGraph_range j _ (nonarch_gaussAbs v hv)) hs
    (Set.mem_range_self RatFunc.X)
  have hyx : (y : L) = j RatFunc.X := congrArg Prod.fst hy
  rw [← RatFunc.algebraMap_X, he, aeval_X] at hyx
  exact hx (hyx ▸ isAlgebraic_algebraMap y)
theorem exists_abs_extension {R : Type*} [CommRing R] (i : R →+* L)
    (hi : Function.Injective i) (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    [CharZero L] :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (i a) = v a := by
  have : IsDomain R := hi.isDomain i
  let F := FractionRing R
  obtain ⟨s, hs, hmax⟩ := (isGraph_range (IsFractionRing.lift hi) _ (nonarch_fracAbs v hv F)).maximal
  obtain ⟨K, u, hu, rfl⟩ := hmax.1.range
  have := IsGraph.isAlgebraic K u hu hmax
  obtain ⟨Ω, _, _, _, _, j, hj⟩ := exists_algClosed u hu
  let := j.toAlgebra
  let J : L →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨pullAbs J.toRingHom, nonarch_pullAbs, fun a ↦ ?_⟩
  change ‖J (i a)‖ = v a
  obtain ⟨x, hx⟩ := hs (Set.mem_range_self (algebraMap R F a))
  dsimp only at hx
  rw [IsFractionRing.lift_algebraMap, fracAbs_algebraMap] at hx
  obtain ⟨hxa, huv⟩ := Prod.mk.inj hx
  rw [← show algebraMap K L x = i a from hxa, J.commutes]
  exact (hj x).trans huv
end OAI.NumberTheory.Transcendence.Gauss
namespace OAI.NumberTheory.Transcendence.IsGauss
open Polynomial Topology
variable {k Ω : Type*} [Field k] [NormedField Ω] {ι : k →+* Ω} {x : Ω}
variable (hx : IsGauss ι x)
def closedField : Subfield Ω :=
  hx.evalRat.fieldRange.topologicalClosure
theorem mem_closedField {a : Ω} :
    a ∈ hx.closedField ↔ a ∈ closure (Set.range hx.evalRat) := Iff.rfl
theorem isClosed_closedField : IsClosed (hx.closedField : Set Ω) :=
  Subfield.isClosed_topologicalClosure _
instance [CompleteSpace Ω] : CompleteSpace hx.closedField :=
  hx.isClosed_closedField.completeSpace_coe
theorem evalRat_mem (f : RatFunc k) : hx.evalRat f ∈ hx.closedField :=
  hx.mem_closedField.mpr (subset_closure (Set.mem_range_self _))
def evalClosed : RatFunc k →+* hx.closedField :=
  hx.evalRat.codRestrict _ hx.evalRat_mem
@[simp] theorem coe_evalClosed (f : RatFunc k) : (hx.evalClosed f : Ω) = hx.evalRat f := rfl
variable [IsUltrametricDist Ω]
variable {n : ℕ} (hn : 0 < n)
open IntermediateField
end OAI.NumberTheory.Transcendence.IsGauss
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
universe u
open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries
variable {k : Type u} [Field k]
def LaurentBounded (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : Prop :=
  ∃ R, ∀ i, v (s.coeff i) ≤ R
def laurentNorm (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : ℝ :=
  ⨆ i, v (s.coeff i)
variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}
theorem laurentBounded_iff :
    LaurentBounded v s ↔ BddAbove (Set.range fun i ↦ v (s.coeff i)) :=
  by simp [LaurentBounded, BddAbove, upperBounds, Set.Nonempty]
theorem LaurentBounded.le (h : LaurentBounded v s) (i : ℤ) :
    v (s.coeff i) ≤ laurentNorm v s :=
  le_ciSup (laurentBounded_iff.mp h) i
theorem LaurentBounded.nonneg (h : LaurentBounded v s) : 0 ≤ laurentNorm v s :=
  (v.nonneg _).trans (h.le 0)
theorem LaurentBounded.norm_le_iff (h : LaurentBounded v s) {R : ℝ} :
    laurentNorm v s ≤ R ↔ ∀ i, v (s.coeff i) ≤ R :=
  ⟨fun hR i ↦ (h.le i).trans hR, ciSup_le⟩
namespace Gauss
variable (v)
theorem le_single (i j : ℤ) (a : k) :
    v ((single i a).coeff j) ≤ v a := by
  rw [coeff_single]
  split
  · exact le_rfl
  · rw [map_zero]
    exact v.nonneg _
end Gauss
namespace LaurentBounded
variable (v)
theorem single (i : ℤ) (a : k) : LaurentBounded v (HahnSeries.single i a) :=
  ⟨_, fun j ↦ Gauss.le_single v i j a⟩
theorem C (a : k) : LaurentBounded v (HahnSeries.C a) := single v 0 a
theorem algebraMap (a : k) : LaurentBounded v (algebraMap k k⸨X⸩ a) := C v a
end LaurentBounded
@[simp] theorem laurentNorm_single (i : ℤ) (a : k) :
    laurentNorm v (single i a) = v a := by
  refine le_antisymm (ciSup_le fun j ↦ Gauss.le_single v i j a) ?_
  simpa using (LaurentBounded.single v i a).le i
@[simp] theorem laurentNorm_zero : laurentNorm v 0 = 0 := by simp [laurentNorm]
theorem LaurentBounded.norm_zero_iff (h : LaurentBounded v s) :
    laurentNorm v s = 0 ↔ s = 0 := by
  constructor
  · intro hz
    ext i
    exact v.eq_zero.mp (le_antisymm ((h.le i).trans_eq hz) (v.nonneg _))
  · rintro rfl; exact laurentNorm_zero
theorem laurentBounded_single_mul_iff (n : ℤ) :
    LaurentBounded v (single n 1 * s) ↔ LaurentBounded v s := by
  simp only [LaurentBounded, coeff_single_mul, one_mul]
  exact exists_congr fun _ ↦
    ⟨fun h i ↦ by simpa only [add_sub_cancel_right] using h (i + n), fun h i ↦ h _⟩
theorem laurentNorm_single_mul (n : ℤ) :
    laurentNorm v (single n 1 * s) = laurentNorm v s := by
  simp only [laurentNorm, coeff_single_mul, one_mul]
  exact (Equiv.subRight n).surjective.iSup_comp (fun i ↦ v (s.coeff i))
theorem coeff_coe_le_iff (f : k⟦X⟧) {R : ℝ} :
    (∀ i : ℤ, v ((f : k⸨X⸩).coeff i) ≤ R) ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  constructor
  · intro h n
    simpa only [LaurentSeries.coeff_coe_powerSeries] using h n
  · intro h i
    rw [PowerSeries.coeff_coe]
    split
    · rw [map_zero]; exact (v.nonneg _).trans (h 0)
    · exact h _
theorem laurentBounded_coe_iff (f : k⟦X⟧) :
    LaurentBounded v (f : k⸨X⸩) ↔ ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R :=
  exists_congr fun _ ↦ coeff_coe_le_iff f
theorem LaurentBounded.norm_coe (f : k⟦X⟧) (h : LaurentBounded v (f : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) = PowerSeries.gaussNorm v 1 f := by
  simp only [PowerSeries.gaussNorm_eq, one_pow, mul_one]
  have hb : BddAbove (Set.range fun n ↦ v (PowerSeries.coeff n f)) := by
    obtain ⟨R, hR⟩ := (laurentBounded_coe_iff f).mp h
    exact ⟨R, Set.forall_mem_range.mpr hR⟩
  exact eq_of_forall_ge_iff fun _ ↦ by rw [h.norm_le_iff, ciSup_le_iff hb, coeff_coe_le_iff]
namespace Gauss
theorem abs_sum_le (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → k)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i ∈ s, v (f i) ≤ R) :
    v (∑ i ∈ s, f i) ≤ R := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem coeff_mul_le (hv : IsNonarchimedean v) {R S : ℝ}
    (h : ∀ i, v (s.coeff i) ≤ R) (g : ∀ i, v (t.coeff i) ≤ S) (i : ℤ) :
    v ((s * t).coeff i) ≤ R * S := by
  have hR := (v.nonneg _).trans (h 0)
  rw [HahnSeries.coeff_mul]
  apply abs_sum_le hv _ _ (mul_nonneg hR ((v.nonneg _).trans (g 0)))
  intro j _
  rw [map_mul]
  exact mul_le_mul (h _) (g _) (v.nonneg _) hR
end Gauss
namespace LaurentBounded
theorem add (h : LaurentBounded v s) (g : LaurentBounded v t) :
    LaurentBounded v (s + t) :=
  ⟨laurentNorm v s + laurentNorm v t,
    fun i ↦ by rw [coeff_add]; exact (v.add_le _ _).trans (add_le_add (h.le i) (g.le i))⟩
theorem mul (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    LaurentBounded v (s * t) :=
  ⟨_, Gauss.coeff_mul_le hv h.le g.le⟩
theorem norm_add (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    laurentNorm v (s + t) ≤ max (laurentNorm v s) (laurentNorm v t) := by
  refine ciSup_le fun i ↦ ?_
  rw [coeff_add]
  exact (hv _ _).trans (max_le_max (h.le i) (g.le i))
end LaurentBounded
namespace Gauss
open PowerSeries Filter Topology
variable {f g : k⟦X⟧} {R S T : ℝ}
private theorem trunc_norm_le (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (n : ℕ) :
    Polynomial.gaussNorm v 1 (trunc n f) ≤ R := by
  refine (gaussNorm_le_iff v).mpr fun i ↦ ?_
  rw [coeff_trunc]
  split
  · exact hf _
  · rw [map_zero]; exact (v.nonneg _).trans (hf i)
theorem powerSeries_cross (hv : IsNonarchimedean v)
    (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (hg : ∀ n, v (PowerSeries.coeff n g) ≤ S)
    (h : ∀ n, v (PowerSeries.coeff n (f * g)) ≤ T) (i j : ℕ) :
    v (PowerSeries.coeff i f) * v (PowerSeries.coeff j g) ≤ T := by
  suffices ∀ r : ℝ, 0 < r → r < 1 →
      v (PowerSeries.coeff i f) * r ^ i * (v (PowerSeries.coeff j g) * r ^ j) ≤ T by
    have idt : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [one_pow, mul_one] using le_of_tendsto
      (((idt.pow i).const_mul _).mul ((idt.pow j).const_mul _))
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).mono (fun r hr ↦ this r hr.1 hr.2))
  intro r hr hr1
  have hT := (v.nonneg _).trans (h 0)
  have hR := (v.nonneg _).trans (hf 0)
  have hRS := mul_nonneg hR ((v.nonneg _).trans (hg 0))
  have ht : Tendsto (fun n : ℕ ↦ max T (R * S * r ^ n)) atTop (𝓝 T) := by
    simpa only [mul_zero, max_eq_left hT] using
      (tendsto_const_nhds (x := T)).max
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (R * S))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  have hf' := (trunc n f).le_gaussNorm v hr.le i
  have hg' := (trunc n g).le_gaussNorm v hr.le j
  rw [coeff_trunc, if_pos hi] at hf'
  rw [coeff_trunc, if_pos hj] at hg'
  apply le_trans (mul_le_mul hf' hg'
    (mul_nonneg (v.nonneg _) (pow_nonneg hr.le _)) (Polynomial.gaussNorm_nonneg _ _ hr.le))
  rw [← Polynomial.gaussNorm_mul hv hr]
  obtain ⟨d, hd⟩ := (trunc n f * trunc n g).exists_eq_gaussNorm v r
  rw [hd]
  rcases lt_or_ge d n with hlo | hhi
  · apply le_max_of_le_left
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul,
      ← coeff_mul_eq_coeff_trunc_mul_trunc _ _ hlo]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hr.le hr1.le)).trans (h d)
  · apply le_max_of_le_right
    refine mul_le_mul ((gaussNorm_le_iff v).mp ?_ d)
      (pow_le_pow_of_le_one hr.le hr1.le hhi) (pow_nonneg hr.le _) hRS
    rw [Polynomial.gaussNorm_mul hv zero_lt_one]
    exact mul_le_mul (trunc_norm_le hf _) (trunc_norm_le hg _)
      (Polynomial.gaussNorm_nonneg _ _ zero_le_one) hR
private theorem le_mul_coe (hv : IsNonarchimedean v)
    (hf : LaurentBounded v (f : k⸨X⸩)) (hg : LaurentBounded v (g : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) * laurentNorm v (g : k⸨X⸩) ≤
      laurentNorm v ((f : k⸨X⸩) * (g : k⸨X⸩)) := by
  have h := (hf.mul hg hv).le
  rw [← PowerSeries.coe_mul] at h ⊢
  have hfg := (coeff_coe_le_iff _).mp h
  have hf' := (coeff_coe_le_iff _).mp hf.le
  have hg' := (coeff_coe_le_iff _).mp hg.le
  rw [hg.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.mul_iSup_of_nonneg hf.nonneg]
  refine ciSup_le fun j ↦ ?_
  rw [hf.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.iSup_mul_of_nonneg (v.nonneg _)]
  exact ciSup_le fun i ↦ powerSeries_cross hv hf' hg' hfg i j
end Gauss
theorem LaurentBounded.norm_mul (h : LaurentBounded v s) (g : LaurentBounded v t)
    (hv : IsNonarchimedean v) :
    laurentNorm v (s * t) = laurentNorm v s * laurentNorm v t := by
  refine le_antisymm (ciSup_le (Gauss.coeff_mul_le hv h.le g.le)) ?_
  obtain ⟨a, ha⟩ := (LaurentSeries.hasOrder_order s).exists_single_mul_eq
  obtain ⟨b, hb⟩ := (LaurentSeries.hasOrder_order t).exists_single_mul_eq
  rw [← ha, laurentBounded_single_mul_iff] at h
  rw [← hb, laurentBounded_single_mul_iff] at g
  rw [← ha, ← hb, laurentNorm_single_mul, laurentNorm_single_mul,
    mul_mul_mul_comm, single_mul_single, mul_one, laurentNorm_single_mul]
  exact Gauss.le_mul_coe hv h g
namespace Gauss
variable (v) (hv : IsNonarchimedean v)
def boundedLaurent : Subalgebra k k⸨X⸩ where
  carrier := {s | LaurentBounded v s}
  algebraMap_mem' := LaurentBounded.algebraMap v
  add_mem' := LaurentBounded.add
  mul_mem' h g := LaurentBounded.mul h g hv
def boundedAbs : AbsoluteValue (boundedLaurent v hv) ℝ where
  toFun s := laurentNorm v s
  map_mul' s t := LaurentBounded.norm_mul s.prop t.prop hv
  nonneg' s := LaurentBounded.nonneg s.prop
  eq_zero' s := (LaurentBounded.norm_zero_iff s.prop).trans
    (show (s : k⸨X⸩) = 0 ↔ s = 0 by simp)
  add_le' s t := (LaurentBounded.norm_add s.prop t.prop hv).trans
    (max_le_add_of_nonneg (LaurentBounded.nonneg s.prop) (LaurentBounded.nonneg t.prop))
theorem boundedAbs_nonarch : IsNonarchimedean (boundedAbs v hv) :=
  fun s t ↦ LaurentBounded.norm_add s.prop t.prop hv
end Gauss
variable {Ω : Type*} [NormedField Ω]
def IsLaurentGauss (v : AbsoluteValue k ℝ) (σ : k⸨X⸩ →+* Ω) : Prop :=
  ∀ ⦃s⦄, LaurentBounded v s → ‖σ s‖ = laurentNorm v s
theorem Gauss.exists_laurent [CharZero k] (v : AbsoluteValue k ℝ)
    (hv : IsNonarchimedean v) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (σ : k⸨X⸩ →+* Ω),
      IsLaurentGauss v σ := by
  obtain ⟨w, hw, he⟩ := Gauss.exists_abs_extension (Gauss.boundedLaurent v hv).val.toRingHom
    Subtype.val_injective _ (Gauss.boundedAbs_nonarch v hv)
  obtain ⟨Ω, n, u, c, a, σ, hσ⟩ := Gauss.exists_algClosed w hw
  exact ⟨Ω, n, u, c, a, σ, fun s hs ↦ (hσ s).trans (he ⟨s, hs⟩)⟩
theorem Gauss.laurent_X :
    algebraMap k[X] k⸨X⸩ Polynomial.X = single 1 1 := by
  change ofPowerSeries ℤ k ((Polynomial.X : k[X]) : k⟦X⟧) = _
  rw [Polynomial.coe_X, PowerSeries.coe_X]
theorem Gauss.map_laurent_poly {R : Type*} [CommSemiring R]
    (σ : k⸨X⸩ →+* R) (p : k[X]) :
    σ (algebraMap k[X] k⸨X⸩ p) =
      p.eval₂ (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  suffices σ.comp (algebraMap k[X] k⸨X⸩) =
    Polynomial.eval₂RingHom (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1))
    from DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp
  · rw [RingHom.comp_apply, Gauss.laurent_X]
    simp
theorem laurentBounded_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    LaurentBounded v (algebraMap k[X] k⸨X⸩ p) := by
  refine (laurentBounded_coe_iff (p : k⟦X⟧)).mpr ⟨p.gaussNorm v 1, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _
theorem laurentNorm_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    laurentNorm v (algebraMap k[X] k⸨X⸩ p) = p.gaussNorm v 1 :=
  (LaurentBounded.norm_coe (p : k⟦X⟧) (laurentBounded_poly v p)).trans
    (p.gaussNorm_coe_powerSeries v zero_le_one)
namespace IsLaurentGauss
variable {σ : k⸨X⸩ →+* Ω} (h : IsLaurentGauss v σ)
include h
theorem norm_le_iff (hs : LaurentBounded v s) {R : ℝ} :
    ‖σ s‖ ≤ R ↔ ∀ i, v (s.coeff i) ≤ R := by rw [h hs, hs.norm_le_iff]
theorem coeff_le (hs : LaurentBounded v s) (i : ℤ) : v (s.coeff i) ≤ ‖σ s‖ :=
  (h.norm_le_iff hs).mp le_rfl i
theorem norm_coe_le_iff (f : k⟦X⟧) (hf : ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R) {R : ℝ} :
    ‖σ (f : k⸨X⸩)‖ ≤ R ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  rw [h.norm_le_iff ((laurentBounded_coe_iff f).mpr hf), coeff_coe_le_iff]
theorem norm_single (i : ℤ) (a : k) : ‖σ (single i a)‖ = v a := by
  rw [h (LaurentBounded.single _ _ _), laurentNorm_single]
theorem norm_C (a : k) : ‖σ (C a)‖ = v a := h.norm_single 0 a
theorem norm_algebraMap (a : k) : ‖σ (algebraMap k k⸨X⸩ a)‖ = v a := h.norm_C a
theorem norm_poly (p : k[X]) :
    ‖σ (algebraMap k[X] k⸨X⸩ p)‖ = p.gaussNorm v 1 := by
  rw [h (laurentBounded_poly _ _), laurentNorm_poly]
theorem isGauss : IsGauss (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  refine ⟨by rw [h.norm_single, map_one], fun f i ↦ ?_⟩
  rw [RingHom.comp_apply, h.norm_algebraMap, ← Gauss.map_laurent_poly, h.norm_poly]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _
end IsLaurentGauss
section Change
variable {k' : Type*} [Field k'] {w : AbsoluteValue k' ℝ}
variable (φ : k⸨X⸩ →+* k'⸨X⸩)
variable (he : ∀ (s : k⸨X⸩) (R : ℝ),
  (∀ i, w ((φ s).coeff i) ≤ R) ↔ ∀ i, v (s.coeff i) ≤ R)
include he in
theorem laurentBounded_map_iff :
    LaurentBounded w (φ s) ↔ LaurentBounded v s :=
  exists_congr (he s)
include he in
theorem IsLaurentGauss.comp {σ : k'⸨X⸩ →+* Ω} (h : IsLaurentGauss w σ) :
    IsLaurentGauss v (σ.comp φ) :=
  fun s hs ↦ eq_of_forall_ge_iff fun _ ↦ by
    rw [RingHom.comp_apply, h.norm_le_iff ((laurentBounded_map_iff φ he).mpr hs), he,
      hs.norm_le_iff]
open LaurentSeries
theorem IsLaurentGauss.restrict {σ : k'⸨X⸩ →+* Ω} (h : IsLaurentGauss w σ)
    (j : k →+* k') (hj : ∀ a, w (j a) = v a) :
    IsLaurentGauss v (σ.comp (mapHom j)) :=
  h.comp _ (fun s R ↦ by simp only [coeff_mapHom, hj])
variable {σ : k⸨X⸩ →+* Ω}
end Change
end OAI.NumberTheory.Transcendence
end
end
end
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
open PowerSeries
namespace UltraDisk
section
local instance : type_of% @etale_poly := @etale_poly
open scoped Polynomial
variable {F : Type} [Field F]
@[local simp] theorem rescale_C0 (s a : F) : rescale s (C a) = C a := by
  ext i
  by_cases h : i = 0 <;> simp [coeff_rescale, coeff_C, h]
@[local simp] theorem rescale_zero (s : F) (f : F⟦X⟧) :
    constantCoeff (rescale s f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul]
theorem rescale_id {τ : k →+* F} {y : F} (p : A.Fiber τ y)
    (t : F →+* F⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
    (hk : ∀ c, t (τ c) = C (τ c))
    {s : F} (hy : t y = C y + C s * X)
    (i : ℕ) (x : A) :
    coeff i (t (p.val x)) = s ^ i * p.val (A.hasse i x) := by
  rw [← coeff_taylor, ← coeff_rescale]
  suffices t.comp p.val.toRingHom = (rescale s).comp (A.taylor p.val).toRingHom from
    congrArg _ (DFunLike.congr_fun this x)
  refine Taylor.ext k[X] ?_ (fun _ => by simp [ht])
  apply DFunLike.congr_fun (f := (t.comp p.val.toRingHom).comp (algebraMap k[X] A))
    (g := ((rescale s).comp (A.taylor p.val).toRingHom).comp (algebraMap k[X] A))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [hk]
  · simp only [RingHom.comp_apply, ← t_eq, Sol.coe_toRingHom]
    have h : p.val A.t = y := p.property
    rw [h, hy, taylor_t, p.property]
    simp [rescale_X]
end
variable {g : ℕ} (hg : A.SplittingBudget g)
section Field
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  {τ : k →+* K} {s y : K}
  (t : K →+* K⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
  (hb : ∀ i a, ‖coeff i (t a)‖ ≤ ‖a‖)
  (hk : ∀ c, t (τ c) = C (τ c))
  (hy : t y = C y + C s * X)
include ht hb hk hy
theorem field_aux
    {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
    [FiniteDimensional K F] (d : Module.finrank K F ∣ g)
    (p : A.FiberOver τ y F) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  obtain ⟨f,hf,he,h⟩ := Ultrametric.lift_norm t ht hb d
  have b := h i (p.val x)
  rw [rescale_id p f hf _ (s := algebraMap K F s)] at b
  · simpa only [mul_pow, norm_mul, norm_pow, norm_algebraMap',
      ← map_natCast (algebraMap K F) g, mul_comm, mul_left_comm, mul_assoc] using b
  · simp [he,hy]
  · intro c
    rw [RingHom.comp_apply, he, hk]
    simp
include hg in
theorem field_bound (hd : L.d.eval₂ τ y ≠ 0)
    {E : Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E] [IsAlgClosed E]
    (p : A.FiberOver τ y E) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  have d : Module.finrank K (A.fiberField τ y E) ∣ g := by
    rcases hg with ⟨T,h,hT,rfl⟩ | rfl
    · exact h.finrank_fiberField_dvd τ y E hT hd
    · exact A.finrank_fiberField_dvd_factorial ..
  exact field_aux t ht hb hk hy d (lowerFiberOver p) i x
end Field
variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
open DiskEstimates
include hg hd
include hR in
theorem cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * (R * ‖(g : Ω)‖ ^ 2) ^ i ≤ M := by
  rw [coeff_taylor]
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne_zero)
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul
      ((Filter.tendsto_id.mul_const _).pow _)) tendsto_const_nhds
  apply (frequently_norm Ω hR).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  obtain ⟨K,_,_,_,σ,z,hz,hσ,hden⟩ := Gauss.exists_completedGauss
    (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs (NormedField.exists_one_lt_norm Ω)
  change ∀ a, ‖σ a‖ = ‖a‖ at hσ
  let y := σ c + σ s * z
  have hk := ReadsDisk.scaled (ι := ι) hσ hz c hs
  have : CharZero K := charZero_of_injective_ringHom σ.injective
  obtain ⟨E,_,_,_,_,_,-⟩ := Gauss.exists_closure K
  have he : ReadsDisk ι c ‖s‖ ((algebraMap K E).comp (σ.comp ι)) (algebraMap K E y) := by
    rw [show y = _ from rfl, map_add, map_mul]
    exact ReadsDisk.scaled (by simp [hσ]) (hz.map _ (norm_algebraMap' E)) c hs
  have ht : 0 < (‖s‖ * ‖(g : Ω)‖ ^ 2) ^ i := by positivity
  refine (le_div_iff₀ ht).mp
    ((he.bound_iff hs' hd _ (div_nonneg hM ht.le)).mpr ?_ p.val (by simp [p.property]))
  intro q
  rw [le_div_iff₀ ht]
  refine le_trans ?_ ((he.bound_iff hs' hd _ hM).mp
    (fun p hp => h p (hp.trans_lt hs')) q)
  obtain ⟨t,h0,hb,hk',hz'⟩ := hz.exists_taylor hden
  rw [← hσ s, ← hσ (g : Ω), map_natCast]
  apply field_bound hg t h0 hb (fun a => hk' (ι a)) _ (hk.ne L.ne) q
  simp only [map_add, map_mul, hk', hz']
  ring
include hR
open scoped LaurentSeries
theorem exact_iff {s : Ω} (hs : 0 < ‖s‖) (hr : ‖s‖ ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c ‖s‖ x ≤ M ↔
      ∀ (p : A.Fiber ι c) (i : ℕ), ‖coeff i (A.taylor p.val x)‖ * ‖s‖ ^ i ≤ M := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  obtain ⟨E,_,_,_,_,σ,hσ⟩ :=
    Gauss.exists_laurent (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs
  let f := σ.comp (HahnSeries.ofPowerSeries ℤ Ω)
  let τ := σ.comp (algebraMap Ω Ω⸨X⸩)
  let y := σ (HahnSeries.single 1 1)
  have hX : f X = y := by simp [f,y,HahnSeries.ofPowerSeries_X]
  have hC (a : Ω) : f (C a) = τ a := by
    dsimp only [f, RingHom.comp_apply]
    rw [HahnSeries.ofPowerSeries_C]
    rfl
  have hy : IsGauss τ y := hσ.isGauss
  have read := ReadsDisk.scaled (ι := ι) hσ.norm_algebraMap hy c hs
  let lift (p : A.Fiber ι c) : A.Fiber (τ.comp ι) (τ c + τ s * y) :=
    ⟨⟨f.comp ((rescale s).comp (A.taylor p.val).toRingHom), by simp [rescale_C0,hC]⟩,
      by
        change f (rescale s (A.taylor p.val A.t)) = _
        simp [p.property,rescale_C0,rescale_X,hC,hX]⟩
  have inj : Function.Injective f := σ.injective.comp HahnSeries.ofPowerSeries_injective
  have hlift : A.IsSplitting lift := by
    refine .of_injective (read.ne L.ne) ?_ (A.card_fiber (hd _ (by simpa)))
    intro p q h
    refine Subtype.ext (DFunLike.ext _ _ (fun a => ?_))
    have he : rescale s (A.taylor p.val a) = rescale s (A.taylor q.val a) :=
      inj (DFunLike.congr_fun (congrArg Subtype.val h) a)
    simpa [rescale_zero] using congrArg constantCoeff he
  rw [read.spectral_split hlift hx hM]
  refine forall_congr' fun p => ?_
  have hb (i : ℕ) :
      ‖coeff i (rescale s (A.taylor p.val x))‖ ≤ A.spectralAt ι c R x := by
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm]
    refine le_trans ?_ (cauchy hg hR hd (spectralAt_nonneg ..)
      (fun p hp => le_spectralAt hx p hp.le) p i)
    gcongr
  simpa [coeff_rescale, mul_comm] using!
    hσ.norm_coe_le_iff (rescale s (A.taylor p.val x)) ⟨_,hb⟩ (R := M)
theorem coeff_le {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ A.spectralAt ι c S x := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (Filter.tendsto_id.pow i)) tendsto_const_nhds
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  exact (exact_iff hg hR hd hs (hs'.le.trans hle) hx
    (spectralAt_nonneg ..)).mp (spectralAt_mono hx hs'.le) p i
theorem window {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ M) :
    A.spectralAt ι c S x ≤ M := by
  rw [← show M * (S/S)^n = M by simp [hS.ne']]
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div Filter.tendsto_id hS.ne').pow n))
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  let q := S / ‖s‖
  have hq : 1 < q := (one_lt_div hs).mpr hs'
  have hqp := zero_lt_one.trans hq
  let m := A.spectralAt ι c ‖s‖ x
  have radial : A.spectralAt ι c S x ≤ m * q ^ n :=
    (A.spectralBounds_ultra ι).radial hx c hs hs'.le
  suffices m ≤ M from radial.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hqp.le _))
  have hm : m ≤ max M (m / q) := by
    refine (exact_iff hg hR hd hs (hs'.le.trans hle) hx.1
      (hM.trans (le_max_left ..))).mpr ?_
    intro p i
    by_cases hi : i ≤ n
    · refine le_max_of_le_left (le_trans ?_ (h p i hi))
      gcongr
    · refine le_max_of_le_right ((le_div_iff₀ hqp).mpr ?_)
      rw [← mul_le_mul_iff_left₀ (pow_pos hqp n), mul_assoc, ← pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
        (show n+1 ≤ i by omega)) (by positivity))
      rw [mul_assoc, ← mul_pow, show ‖s‖ * q = S from mul_div_cancel₀ _ hs.ne']
      exact (coeff_le hg hR hd hS hle hx.1 p i).trans radial
  by_contra! ht
  exact not_lt_of_ge hm (max_lt ht
    ((div_lt_iff₀ hqp).mpr (lt_mul_of_one_lt_right (hM.trans_lt ht) hq)))
end UltraDisk
theorem ultraDiskBounds
    [CharZero k]
    {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
    {c : Ω} {R : ℝ} (hR : 0 < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1) := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hg0 := norm_pos_iff.mpr (Nat.cast_ne_zero (R := Ω) |>.mpr hg.ne_zero)
  have hS := mul_pos hR (pow_pos hg0 2)
  exact
    { cauchy := UltraDisk.cauchy hg hR hd
      coeff_le := UltraDisk.coeff_le hg hR hd hS le_rfl
      window := fun hx _ hM h => (UltraDisk.window hg hR hd hS le_rfl hx hM h).trans
        (one_mul _).symm.le }
section
variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
include hR hd
variable {g : ℕ} (hg : A.SplittingBudget g)
include hg
end
end OAI.NumberTheory.Transcendence.Curves.Cover
end
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Metric Filter PowerSeries
open scoped Topology
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {ι : k →+* ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0)
include hR hd
private theorem diskBranch {z : ℂ} (hz : z ∈ ball c R)
    (p : A.Pt ι) (hp : A.z p = z) :
    ∃ s : ℂ → A.Pt ι,
      s z = p ∧ (∀ w ∈ ball c R, A.z (s w) = w) ∧
      ∀ x : A, DifferentiableOn ℂ (fun w => s w x) (ball c R) ∧
        taylorSeries c (fun w => s w x) = A.taylor (s c) x := by
  classical
  let f : C(ball c R, U (L.poles ι)) :=
    ⟨fun w => ⟨w.1, mt (L.mem_poles ..).mp (hd _ (mem_ball_iff_norm.mp w.2))⟩, by fun_prop⟩
  let := (convex_ball c R).contractibleSpace ⟨_, hz⟩
  let := (convex_ball c R).locallyPathConnectedSpace
  obtain ⟨F, hp', hF⟩ := ((A.isCoveringMap ι).existsUnique_continuousMap_lifts
    f ⟨z, hz⟩ p (Subtype.ext hp)).exists
  let s (w : ℂ) := if h : w ∈ ball c R then F ⟨w,h⟩ else p
  have he : (ball c R).domRestrict s = F := by
    funext w; exact dif_pos w.2
  have hcont : ContinuousOn s (ball c R) := by
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact F.continuous
  have hs (w) (hw : w ∈ ball c R) : A.z (s w) = w := by
    simp only [s, dif_pos hw]
    exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
  have hn (w) (hw : w ∈ ball c R) : A.z ∘ s =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => hs v hv)
  have ha (x : A) : AnalyticOnNhd ℂ (fun w => s w x) (ball c R) := fun w hw =>
    A.analyticAt_eval (hcont.continuousAt (isOpen_ball.mem_nhds hw))
      (analyticAt_id.congr (hn w hw).symm) x
  have hc := mem_ball_self (x:=c) hR
  exact ⟨s, by simpa only [s, dif_pos hz], hs, fun x => ⟨(ha x).differentiableOn,
    A.taylorSeries_eq_taylor (p := s) (hn c hc) (fun x => ha x _ hc) x⟩⟩
private theorem cauchy_complex {x : A} {M : ℝ}
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ M := by
  obtain ⟨s,hsc,hs,ha⟩ := diskBranch hR hd (mem_ball_self hR) p.val p.property
  rw [← hsc, ← (ha x).2]
  have ht : Tendsto (fun r => r ^ i) (𝓝[<] R) (𝓝 (R ^ i)) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.pow i)
  refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  rw [← le_div_iff₀ (pow_pos hr.1 i)]
  refine norm_coeff_taylorSeries_le hr.1 (DifferentiableOn.diffContOnCl
    ((ha x).1.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)))) ?_ i
  intro z hz
  have hz' := closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)
  exact h (s z) (by rw [hs z hz']; exact mem_ball_iff_norm.mp hz')
private theorem coeff_le_complex {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ A.spectralAt ι c R x :=
  cauchy_complex hR hd (fun q hq => le_spectralAt hx q hq.le) p i
private theorem disk_complex [CharZero k] :
    A.DiskBounds ι c R R (R / 4) (fun n => 2 * (n+1 : ℝ)) := by
  refine ⟨fun _ => cauchy_complex hR hd, coeff_le_complex hR hd, ?_⟩
  intro n x hx M hM hj
  let S := A.spectralAt ι c (R/4) x
  have hS : 0 ≤ S := spectralAt_nonneg ..
  suffices S ≤ S / 3 + (n+1 : ℝ) * M by
    change S ≤ _
    linarith
  have h4 : R / 4 < R := by linarith
  have hg := (A.spectralBounds_complex ι).radial hx c (by positivity) h4.le
  rw [show R / (R/4) = 4 by field_simp] at hg
  refine spectralAt_le (by positivity) fun p hp => ?_
  have hz := mem_ball_iff_norm.mpr (hp.trans_lt h4)
  obtain ⟨s,hsp,hs,ha⟩ := diskBranch hR hd hz p rfl
  have ht := hasSum_taylorSeries (ha x).1 hz
  rw [(ha x).2, hsp] at ht
  let q : A.Fiber ι c := ⟨s c, hs c (mem_ball_self hR)⟩
  let f (i : ℕ) := coeff i (A.taylor q.1 x) * (A.z p - c)^i
  change HasSum f (p x) at ht
  have hf (i : ℕ) : ‖f i‖ ≤ ‖coeff i (A.taylor q.1 x)‖ * (R/4)^i := by
    simp only [f, norm_mul, norm_pow]
    gcongr
  refine (norm_le_norm_sub_add (p x) (∑ i ∈ Finset.range (n+1), f i)).trans
    (add_le_add ?_ ?_)
  ·
    have high (i : ℕ) : ‖f (i + (n+1))‖ ≤ S / 4 * (1/4)^i := by
      refine (hf _).trans ?_
      rw [div_pow, ← mul_div_assoc]
      have hb := (coeff_le_complex hR hd hx.1 q (i + (n+1))).trans hg
      refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
      change S * 4^n / _ ≤ _
      apply le_of_eq
      rw [pow_add, pow_succ, div_pow, one_pow]; field_simp
    have geom : HasSum (fun i => S / 4 * (1/4)^i) (S/3) := by
      convert! (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num)
        (by norm_num)).mul_left (S/4) using 1
      ring
    exact ((hasSum_nat_add_iff' (n+1)).mpr ht).norm_le_of_bounded geom high
  · simpa using norm_sum_le_of_le (Finset.range (n+1))
      (fun i hi => (hf i).trans (hj q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
omit hR hd
theorem SpectralKit.assemblyStep : SpectralKit where
  complex := spectralBounds_complex
  finite := spectralBounds_ultra
  gauss := gauss_iff
  diskComplex _ _ _ _ hr h := disk_complex hr h
  diskFinite := ultraDiskBounds
end OAI.NumberTheory.Transcendence.Curves.Cover
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k}
open PowerSeries Arith Filter
open scoped Classical Topology
structure Transfer (A : Cover L) where
  u : Bool → Fin A.deg → A
  dual {E : Type} [Field E] [IsAlgClosed E] (ι : k →+* E) {x : E}
      (hx : L.d.eval₂ ι x ≠ 0) (b : Bool) (i j : Fin A.deg) :
    ∑ p : A.Fiber ι x, p.val (u b i) * p.val (u (!b) j) = if i = j then 1 else 0
namespace Transfer
variable {A : Cover L} (T : A.Transfer)
section Ring
variable {R : Type} [CommRing R] {ι : k →+* R}
def K (b : Bool) (p q : A.Pt ι) : R :=
  ∑ i, p (T.u b i) * q (T.u (!b) i)
theorem K_swap (b : Bool) (p q : A.Pt ι) :
    T.K b p q = T.K (!b) q p := by
  simp [K, mul_comm]
def series (b : Bool) (p q : A.Pt ι) : PowerSeries R :=
  ∑ i, A.taylor p (T.u b i) * C (q (T.u (!b) i))
theorem coeff_series (b : Bool) (p q : A.Pt ι) (n : ℕ) :
    coeff n (T.series b p q) =
      ∑ i, p (A.hasse n (T.u b i)) * q (T.u (!b) i) := by
  simp [series, coeff_taylor]
@[simp]
theorem constantCoeff_series (b : Bool) (p q : A.Pt ι) :
    constantCoeff (T.series b p q) = T.K b p q := by
  simpa [K] using T.coeff_series b p q 0
variable {R' : Type} [CommRing R'] (σ : R →+* R') {ι' : k →+* R'}
theorem map_series_of (b : Bool) (p q : A.Pt ι) (p' q' : A.Pt ι')
    (hp : ∀ a, σ (p a) = p' a) (hq : ∀ a, σ (q a) = q' a) :
    PowerSeries.map σ (T.series b p q) = T.series b p' q' := by
  ext
  simp [coeff_series, hp, hq]
end Ring
section Point
variable {E : Type} [Field E] [IsAlgClosed E] {ι : k →+* E} {x : E}
def evalMat (b : Bool) (ι : k →+* E) (x : E) : Matrix (A.Fiber ι x) (Fin A.deg) E :=
  Matrix.of fun p i => p.val (T.u b i)
theorem transpose_mul_evalMat (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) :
    (T.evalMat b ι x).transpose * T.evalMat (!b) ι x = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact T.dual _ hx b i j
theorem evalMat_mul_transpose (b : Bool) (hx : L.d.eval₂ ι x ≠ 0) :
    T.evalMat b ι x * (T.evalMat (!b) ι x).transpose = 1 := by
  rw [Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq (A.card_fiber hx))]
  simpa using T.transpose_mul_evalMat (!b) hx
theorem K_same (b : Bool) (p q : A.Fiber ι x) :
    T.K b p.val q.val = if p = q then 1 else 0 := by
  have hx := (A.eval_isUnit p.val).ne_zero
  rw [p.property] at hx
  change (T.evalMat b ι x * (T.evalMat (!b) ι x).transpose) p q = _
  rw [T.evalMat_mul_transpose b hx, Matrix.one_apply]
end Point
section Complex
variable {ι : k →+* ℂ} {p : ℂ → A.Pt ι} {x : ℂ}
theorem analyticAt_K (hp : ∀ a, AnalyticAt ℂ (fun z => p z a) x)
    (b : Bool) (q : A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (p z) q) x := by
  unfold K
  fun_prop
theorem taylorSeries_K (hz : ∀ᶠ z in 𝓝 x, A.z (p z) = z)
    (hp : ∀ a, AnalyticAt ℂ (fun z => p z a) x) (b : Bool) (q : A.Pt ι) :
    taylorSeries x (fun z => T.K b (p z) q) = T.series b (p x) q := by
  unfold K series
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylorSeries_fun_mul (hp _) analyticAt_const, taylorSeries_const,
      A.taylorSeries_eq_taylor hz hp]
  · exact fun i _ => (hp _).mul analyticAt_const
end Complex
abbrev Idx (A : Cover L) (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :=
  (Σ x : Z, A.Fiber ρ x.val) × A.Fiber ρ (ρ a) × Bool × Fin (m+1)
def coeffs (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :
    Idx A ρ a Z m → qbar
  | (⟨_,p⟩,q,b,i) => coeff i.val (T.series b p.val q.val)
structure Controlled (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (c g : ℕ) (H : ℝ) : Prop where
  height (m : ℕ) :
    affineHeight (T.coeffs ρ a Z m) ≤ H + (c : ℝ) * m * Real.log (A.deg + g + 2)
  arch (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
      {R : ℝ} (hR : 0 ≤ R)
      (hp : ‖A.z p‖ ≤ Real.exp R)
      (hd : ∀ z ∈ L.poles ι, Real.exp (-R) ≤ ‖A.z p - z‖) :
    ‖T.K b p q.val‖ ≤ Real.exp (H + (c : ℝ) * R)
end Transfer
def HasTransfer (Q : Prop) : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    (L : Line k) (ρ : k →+* qbar) (a : k) (_ : L.d.eval a ≠ 0) (Z : Finset qbar),
  ∃ c : ℕ, 1 ≤ c ∧ ∀ {A T : Cover L}, A.SplitBy T → T.Regular →
    ∃ H : ℝ, 1 ≤ H ∧ (Q → H ≤ (A.deg + T.deg + 2 : ℝ) ^ c) ∧
      ∃ K : A.Transfer, K.Controlled ρ a Z c T.deg H
theorem HasTransfer.mono {Q Q' : Prop} (h : HasTransfer Q) (imp : Q' → Q) :
    HasTransfer Q' := by
  intro k _ _ L ρ a ha Z
  obtain ⟨c,hc,h⟩ := h L ρ a ha Z
  refine ⟨c,hc,fun hs hT => ?_⟩
  obtain ⟨H,hH,hb,k⟩ := h hs hT
  exact ⟨H,hH,hb ∘ imp,k⟩
abbrev HasTransferQual : Prop := HasTransfer False
abbrev HasTransferQuant : Prop := HasTransfer True
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
open Arith Real PowerSeries
open scoped Classical
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
abbrev Frames (A : Cover L) := A.Frame (Fin A.deg)
def mk (F : Frames A) : A.Transfer where
  u b i := if b then A.traceDual F.toBasis i else F i
  dual ι _ hx b i j := by
    cases b
    · exact (A.isSplitting hx).coord F.toBasis i j
    · simpa [mul_comm, eq_comm] using (A.isSplitting hx).coord F.toBasis j i
variable {ρ : k →+* qbar} {c : qbar}
abbrev degree (M : Line qbar) := M.d.natDegree + 1
def factor (M : Line qbar) (c : qbar) : PowerSeries qbar := Polynomial.taylor c M.d
def core (T : A.Transfer) (b : Bool) (p q : A.Fiber ρ c) : PowerSeries qbar :=
  factor (L.map ρ) c ^ b.toNat * T.series b p.val q.val
def seed (T : A.Transfer) (ρ : k →+* qbar) (c : qbar) :
    Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1) → qbar :=
  fun (b,p,q,i) => coeff i (core T b p q)
theorem inverse (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0) (p r : A.Fiber ρ c) :
    (∑ q, core (mk F) false p q * core (mk F) true r q) =
      if p = r then factor (L.map ρ) c else 0 := by
  simp only [core, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
    show ∀ x y, x * (factor (L.map ρ) c * y) = _ from fun x y => mul_left_comm .., ← Finset.mul_sum]
  let X (b) := Matrix.of fun (s : A.Fiber ρ c) i => A.taylor s.val ((mk F).u b i)
  let E (b) := (mk F).evalMat b ρ c
  let Y b := (E b).map C
  have e : (E true).transpose * E false = 1 := (mk F).transpose_mul_evalMat true hc
  have y : (Y true).transpose * Y false = 1 := by
    change (E true).transpose.map C * (E false).map C = 1
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have x : X false * (X true).transpose = 1 :=
    (A.isSplitting hc).taylor.matrix_mul F.toBasis
  change _ * ((X false * (Y true).transpose) *
    (X true * (Y false).transpose).transpose) p r = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Y false), y, Matrix.one_mul, x, Matrix.one_apply]
  simp
theorem recurrence (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0)
    (v : Emb qbar) {a : ℝ} (ha : 0 ≤ a) (D : ℕ)
    (hf : ∀ i, i ≤ D → v.abv (coeff i (factor (L.map ρ) c)) ≤ Real.exp a)
    (h : ∀ p q : A.Fiber ρ c, ∀ i, i ≤ D →
      v.abv (coeff i (core (mk F) false p q)) ≤ Real.exp a)
    (b : Bool) (r p : A.Fiber ρ c) (i : ℕ) (hi : i ≤ D) :
    v.abv (coeff i (core (mk F) b r p)) ≤
      Real.exp ((D+1) * (v.arch (log 2 + ((D+1) + A.deg)) + a)) := by
  let s := v.arch (log 2 + ((D+1) + A.deg)) + a
  have has : a ≤ s :=
    le_add_of_nonneg_left (v.arch_nonneg (add_nonneg (log_nonneg (by norm_num)) (by positivity)))
  have hs := ha.trans has
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hi) 1) hs))
  cases b
  · exact (h r p i hi).trans (exp_le_exp.mpr
      (has.trans (le_mul_of_one_le_left hs (by simp))))
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    have e := congrArg (coeff i) (inverse F hc p r)
    simp_rw [map_sum, coeff_mul] at e
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (a := (0,i)) (by simp)] at e
    have lead (q : A.Fiber ρ c) :
        coeff 0 (core (mk F) false p q) = if p=q then 1 else 0 := by
      simp [core, Transfer.K_same]
    simp only [lead, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
    rw [eq_sub_of_add_eq e, show (i+1:ℝ)*s =
      v.arch (log 2) + (v.arch (D+1) + (v.arch A.deg + (a + i * s))) by
        rw [add_mul, one_mul]; dsimp only [s]; rw [Emb.arch_add, Emb.arch_add]; ring]
    refine v.abv_sub_le ?_ (v.abv_sum_le_of_card ?_ ?_)
    · split
      · refine (hf i hi).trans (exp_le_exp.mpr ?_)
        linarith only [v.arch_nonneg (show 0 ≤ (D:ℝ)+1 by positivity),
          v.arch_nonneg (Nat.cast_nonneg A.deg),
          mul_nonneg (Nat.cast_nonneg i) hs]
      · rw [map_zero, map_zero]; positivity
    · simp; linarith only [show (i:ℝ) ≤ D by exact_mod_cast hi, add_one_le_exp ((D:ℝ)+1)]
    · rintro ⟨j,k⟩ hjk
      obtain ⟨ne,sum⟩ := Finset.mem_erase.mp hjk
      simp at sum ne
      have hk : k < i := by omega
      refine v.abv_sum_le_of_card (by rw [Finset.card_univ, A.card_fiber hc]
                                      linarith [add_one_le_exp A.deg]) fun q _ =>
        v.abv_mul_le (h _ _ _ (by omega)) ((ih k hk q (by omega)).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs)))
def col (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  ∑ i, q (T.u (!b) i) • A.change ρ (T.u b i)
def cleared (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  (L.map ρ).d ^ b.toNat • col T b q
theorem series_eq (T : A.Transfer) (b : Bool) (q : A.Pt ρ)
    (p : (A.map ρ).Pt (.id qbar)) :
    (A.map ρ).taylor p (col T b q) =
      T.series b ((A.change ρ).pt (.id _) p) q := by
  simp [col, Transfer.series, taylor_smul, smul_eq_C_mul, mul_comm]
theorem core_eq (T : A.Transfer) (b : Bool) (q : A.Fiber ρ c)
    (p : (A.map ρ).Fiber (.id qbar) c) :
    (A.map ρ).taylor p.val (cleared T b q.val) =
      core T b ((A.change ρ).fiber (.id _) c p) q := by
  rw [cleared, Algebra.smul_def, map_pow, map_mul, map_pow,
    fiber_taylor_poly, series_eq]; rfl
theorem membership [CharZero k] (F : Frames A) (b : Bool) (q : A.Pt ρ) :
    cleared (mk F) b q ∈ (A.map ρ).W (degree (L.map ρ)) := by
  let u := A.change ρ
  rw [cleared, col, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  cases b
  · simp only [Bool.toNat_false, pow_zero, one_smul]
    change u (F i) ∈ _
    rw [← u.frame_apply]
    refine (A.map ρ).W_mono ?_ ((u.frame F).mem_W i)
    have := (u.frame F).wt_le i
    unfold degree; omega
  · have h := (u.frame F).d_traceDual_W i
    rw [u.frame_toBasis, u.traceDual, u.basis_apply] at h
    rw [Bool.toNat_true, pow_one]
    exact (A.map ρ).W_mono (by unfold degree; omega) h
def fk (M : Line qbar) (c : qbar) (i : Fin (degree M+1)) :=
  coeff i.val (factor M c)
def primary (M : Line qbar) (c : qbar) (N : ℝ) : ℝ :=
  let d : ℝ := degree M + 1
  d * (log 2 + (d + N) +
    (d * (Echelon.expense N + 2 * log 2) + affineHeight (fk M c)))
theorem cheap_seed [CharZero k] {T : Cover L} (hs : A.SplitBy T) (hT : T.Regular)
    (a : k) (ha : L.d.eval₂ ρ (ρ a) ≠ 0)
    {N : ℝ}
    (cost : RCost.jetCost (A.map ρ) (ρ a) (degree (L.map ρ)) (2*degree (L.map ρ)+1) ≤ N)
    (dim : (Module.finrank qbar ((A.map ρ).W (degree (L.map ρ))) : ℝ) ≤ N)
    (da : (A.deg : ℝ) ≤ N) (dt : (T.deg : ℝ) ≤ N) :
    ∃ F : Frames A, affineHeight (seed (mk F) ρ (ρ a)) ≤ primary (L.map ρ) (ρ a) N := by
  let M := L.map ρ
  let c := ρ a
  let d := degree M
  have hc : M.d.eval c ≠ 0 := (Polynomial.eval_map _ _).trans_ne ha
  obtain ⟨F,l,bl,hl⟩ := Economy.economical (A.change ρ) a hs hT hc (Nat.le_succ _) cost dim dt
  have fin := Set.finite_range (fk M c)
  have arch := Emb.budget_arch (K := qbar)
    (show 0 ≤ log 2 + (((d : ℝ)+1) + A.deg) from
      add_nonneg (log_nonneg (by norm_num)) (by positivity))
  refine ⟨F, ((arch.add (bl.add (Emb.budget_logsAff fin))).mul
    (by positivity : 0 ≤ (d : ℝ)+1)).mono ?_ |>.aff ?_⟩
  · dsimp [primary]; gcongr
  rintro v ⟨b,r,p,i⟩
  have nl := bl.nonneg v
  have na := v.logsAff_nonneg fin
  refine recurrence F ha v (add_nonneg nl na) d ?_ ?_ b r p _ (Nat.le_of_lt_succ i.isLt)
  · exact fun n hn => (v.abv_le_exp_logsAff fin ⟨n, Nat.lt_succ_of_le hn⟩).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left nl))
  · intro p q n hn
    obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) c).surjective p
    rw [← core_eq, cleared, Bool.toNat_false, pow_zero, one_smul]
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right na))
    refine hl v _ ?_ (p, ⟨n,Nat.lt_succ_of_le hn⟩)
    intro s
    change v.abv (s.val (col (mk F) false q.val)) ≤ 1
    rw [← (A.map ρ).constantCoeff_taylor, series_eq, Transfer.constantCoeff_series]
    change v.abv ((mk F).K false ((A.change ρ).fiber (.id _) c s).val q.val) ≤ _
    rw [Transfer.K_same]
    split <;> simp
variable [NumberField k]
def bill (F : Frames A) (ρ : k →+* qbar) (a : k) :=
  affineHeight (seed (mk F) ρ (ρ a))
theorem orbit (F : Frames A) (a : k) (v : Emb qbar) (i) :
    v.abv (seed (mk F) ρ (ρ a) i) ≤ Real.exp ((Module.finrank ℚ k : ℝ) * bill F ρ a) := by
  let E := ρ.toRatAlgHom.fieldRange
  have he : Module.finrank ℚ k = E.fixingSubgroup.index :=
    ρ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq.trans
      E.finrank_eq_fixingSubgroup_index
  have : E.fixingSubgroup.FiniteIndex := ⟨by rw [← he]; exact Module.finrank_pos.ne'⟩
  rw [he]
  refine v.abv_le_index (Set.finite_range _) _ ?_ i
  rintro g hg ⟨b,p,q,j⟩
  let σ := g.toAlgHom.toRingHom
  have fix (x) : σ (ρ x) = ρ x :=
    (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ ⟨x,rfl⟩
  have comp : σ.comp ρ = ρ := RingHom.ext fix
  let e := A.mapFiberOf σ comp (fix a)
  refine ⟨⟨b,e p,e q,j⟩,?_⟩
  dsimp only [seed]
  change _ = σ _
  have fm : PowerSeries.map σ (factor (L.map ρ) (ρ a)) = factor (L.map ρ) (ρ a) := by
    ext n : 1
    simp only [factor, coeff_map, Polynomial.coeff_coe]
    change σ ((Polynomial.taylor _ (L.d.map ρ)).coeff _) = _
    rw [← Polynomial.coeff_map, Polynomial.map_taylor, fix, Polynomial.map_map, comp]
    rfl
  rw [← coeff_map]
  unfold core
  rw [map_mul (PowerSeries.map σ), map_pow (PowerSeries.map σ), fm,
    Transfer.map_series_of _ σ b _ _ (e p).val (e q).val]
    <;> exact fun _ => (mapFiberOf_apply ..).symm
variable (F : Frames A) (ρ) (a : k)
theorem norm_bound {v : Emb qbar} {l : ℝ} (wa : (A.map ρ).Window (ρ a) v l)
    {m : ℝ} (h : ∀ i, v.abv (seed (mk F) ρ (ρ a) i) ≤ Real.exp m)
    (b : Bool) (q : A.Fiber ρ (ρ a)) :
    (A.map ρ).spectral v.hom (cleared (mk F) b q.val) ≤
      Real.exp ((degree (L.map ρ)+1) * l + m) := by
  rw [exp_add]
  refine wa.bound (membership F b _) (exp_nonneg _) ?_
  rintro ⟨p,j⟩
  rw [jets_apply, core_eq]
  exact h ⟨b,_,q,j⟩
theorem height_bound (Z : Finset qbar) {l : Emb qbar → ℝ} {H : ℝ}
    (bud : Emb.Budget l H)
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (w : ∀ x ∈ Z, (L.map ρ).d.eval x ≠ 0 → ∀ v, (A.map ρ).Window x v (l v))
    (m : ℕ) :
    affineHeight ((mk F).coeffs ρ a Z m) ≤
      (2*degree (L.map ρ)+3+m)*H + bill F ρ a := by
  have fin := Set.finite_range (seed (mk F) ρ (ρ a))
  refine ((bud.mul (by positivity : 0 ≤ 2*(degree (L.map ρ) : ℝ)+3+m)).add
    (Emb.budget_logsAff fin)).aff ?_
  rintro v ⟨⟨x,p⟩,q,b,i⟩
  obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) x.val).surjective p
  have ord := ((A.map ρ).eval_isUnit p.val).ne_zero
  rw [p.property] at ord
  change v.abv (coeff _ ((mk F).series b ((A.change ρ).pt _ p.val) q.val)) ≤ _
  rw [← series_eq]
  refine ((w _ x.property ord v).clearing (membership F b q.val) p i).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_bound ρ F a (wa v)
    (v.abv_le_exp_logsAff fin) b q) (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp, ← add_assoc, ← add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (bud.nonneg v)) le_rfl
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  cases b <;> simp <;> linarith
def front (L : Line k) : ℝ :=
  let x := L.d.leadingCoeff⁻¹
  (minpoly ℚ x).natDegree * height x
lemma front_nonneg : 0 ≤ front L :=
  mul_nonneg (Nat.cast_nonneg _) (height_nonneg _)
theorem arch_bound {l : Emb qbar → ℝ} {C : ℝ}
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (wl : ∀ v, v.base = none → l v ≤ C)
    (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
    {R : ℝ} (hR : 0 ≤ R)
    (hp : ‖A.z p‖ ≤ Real.exp R)
    (hd : ∀ z ∈ L.poles ι, Real.exp (-R) ≤ ‖A.z p - z‖) :
    ‖(mk F).K b p q.val‖ ≤
      Real.exp (front L + (degree (L.map ρ)+1)*C + Module.finrank ℚ k * bill F ρ a +
        (degree (L.map ρ)+(L.d.natDegree : ℝ)) * R) := by
  have den : (‖L.d.eval₂ ι (A.z p)‖^b.toNat)⁻¹ ≤ Real.exp (front L + L.d.natDegree * R) := by
    cases b
    · simp only [Bool.toNat_false, pow_zero, inv_one]
      exact one_le_exp (add_nonneg front_nonneg (by positivity))
    · rw [Bool.toNat_true, pow_one, exp_add, exp_nat_mul]
      refine (L.inv_norm_eval_d_le ι (exp_pos R) _
        (by simpa [dist_eq_norm, exp_neg] using hd)).trans ?_
      rw [← norm_inv, ← map_inv₀]
      exact mul_le_mul_of_nonneg_right (norm_map_le ..) (by positivity)
  have ne := norm_ne_zero_iff.mpr (A.eval_isUnit p).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero b.toNat ne) ‖(mk F).K b p q.val‖]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq ρ ι
  obtain ⟨q,rfl⟩ := (A.mapFiber (ι := ρ) (x := ρ a) σ).surjective q
  obtain ⟨p,rfl⟩ := ((A.change ρ).pt σ).surjective p
  have eq : (mk F).K b ((A.change ρ).pt σ p) (A.mapFiber σ q).val =
      p (col (mk F) b q.val) := by
    simp [Transfer.K,col,Sol.map_smul,mul_comm]
  refine (mul_le_mul_of_nonneg_right den (by positivity)).trans ?_
  rw [eq, Change.z_pt, ← (A.change ρ).line.eval₂_d, ← norm_pow_poly_smul]
  let v : Emb qbar := ⟨none,σ⟩
  have y := ((A.map ρ).spectralBounds_complex σ).growth (membership F b q.val) p
  rw [Change.z_pt] at hp
  have z := y.trans (mul_le_mul (norm_bound ρ F a (wa v) (orbit F a v) b q)
    (pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hR) hp) _) (by positivity)
    (exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left z (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (wl v rfl)
    (show 0 ≤ (degree (L.map ρ):ℝ) + 1 by positivity)]
def Poly (f : ℝ → ℝ) := ∃ n : ℕ, ∀ x, 2 ≤ x → |f x| ≤ x^n
namespace Poly
variable {f g : ℝ → ℝ}
theorem const (a : ℝ) : Poly (fun _ => a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ) < 2)
  exact ⟨n, fun _ h => hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩
theorem id : Poly (fun x => x) :=
  ⟨1, fun x hx => by rw [pow_one, abs_of_pos (by linarith)]⟩
theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n+1, fun x hx => ?_⟩
  have h : 1 ≤ x := by linarith
  rw [pow_succ']
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (pow_nonneg (zero_le_one.trans h) (m+n))))
  rw [two_mul]
  exact add_le_add ((hm x hx).trans (pow_le_pow_right₀ h (by omega)))
    ((hn x hx).trans (pow_le_pow_right₀ h (by omega)))
theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n, fun x hx => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (hm x hx) (hn x hx) (abs_nonneg _) (pow_nonneg (by linarith) _)
end Poly
def size (A T : Cover L) := A.deg + (T.deg : ℝ) + 2
lemma seed_poly [RCost.DetCost] (ha : L.d.eval₂ ρ (ρ a) ≠ 0) :
    ∃ f, Poly f ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ F : Frames A, bill F ρ a ≤ f (size A T) := by
  obtain ⟨C,hC,h⟩ := RCost.DetCost.spec (L.map ρ) (ρ a)
    ((Polynomial.eval_map _ _).trans_ne ha)
  let D := degree (L.map ρ)
  let N (x : ℝ) := C * x * x + x * (D+1)
  have pn : Poly N := ((Poly.const C).mul Poly.id |>.mul Poly.id).add
    (Poly.id.mul (Poly.const _))
  refine ⟨fun x => primary (L.map ρ) (ρ a) (N x), ?_, ?_⟩
  · dsimp only [primary, Echelon.expense]
    repeat' first | exact pn | exact Poly.const _ | apply Poly.add | apply Poly.mul
  intro A T hs hT
  specialize h _ _ (hs.map ρ) (hT.map ρ) D le_rfl (by unfold D degree; omega)
    (2*D+1) (by omega) (by unfold D degree; omega)
  rw [(A.change ρ).deg, (T.change ρ).deg] at h
  have hd := (A.map ρ).frame.finrank_W_le D
  rw [(A.change ρ).deg, show ((D : ℤ)+1).toNat = D+1 by omega] at hd
  let x := size A T
  have da : (A.deg : ℝ) ≤ x := by unfold x size; linarith
  have dt : (T.deg : ℝ) ≤ x := by unfold x size; linarith
  have hx : 1 ≤ x := by unfold x size; linarith
  have x0 := zero_le_one.trans hx
  have C0 := zero_le_one.trans hC
  have dim : x * (D+1) ≤ N x := le_add_of_nonneg_left (by positivity)
  have xn : x ≤ N x := (le_mul_of_one_le_right x0 (by simp : (1:ℝ) ≤ D+1)).trans dim
  refine cheap_seed hs hT a ha ?_ ?_ (da.trans xn) (dt.trans xn)
  · exact h.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left da C0) (log_le_self x0) (log_nonneg hx)
      (mul_nonneg C0 x0)).trans (le_add_of_nonneg_right (by positivity)))
  · exact le_trans (by exact_mod_cast hd)
      ((mul_le_mul_of_nonneg_right da (by positivity : (0:ℝ) ≤ D+1)).trans dim)
end OAI.NumberTheory.Transcendence.Curves.Cover.TransferProof
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open TransferProof Arith Real
theorem HasTransferQuant.assemblyStep [WindowKit] [RCost.DetCost] :
    HasTransferQuant := by
  classical
  intro k _ _ L ρ a ha Z
  have ha' : L.d.eval₂ ρ (ρ a) ≠ 0 := by simpa using ha
  obtain ⟨f,pf,cheap⟩ := seed_poly ρ a ha'
  obtain ⟨C,hC,w⟩ := WindowKit.family (L.map ρ) (insert (ρ a) Z)
  let D : ℝ := degree (L.map ρ)
  let arch (x) := front L + (D+1)*C + Module.finrank ℚ k * f x
  let fee (x) := (2*D+3) * (C*x) + f x
  let H x := 1 + arch x + fee x
  have poly : Poly H := by
    dsimp only [H, arch, fee]
    repeat' first | exact pf | exact TransferProof.Poly.const _ | exact TransferProof.Poly.id | apply TransferProof.Poly.add | apply TransferProof.Poly.mul
  obtain ⟨n,p⟩ := poly
  obtain ⟨t,ht⟩ := exists_nat_gt (max C (D+L.d.natDegree))
  let b := n+t
  have hb : max C (D+L.d.natDegree) ≤ b := ht.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  obtain ⟨cb,db⟩ := max_le_iff.mp hb
  refine ⟨b, by exact_mod_cast hC.trans cb, ?_⟩
  intro A T hs hT
  let x := size A T
  have x2 : 2 ≤ x := by unfold x size; linarith
  have x1 : 1 ≤ x := by linarith
  have x0 := zero_le_one.trans x1
  obtain ⟨F,hF⟩ := cheap _ _ hs hT
  have f0 : 0 ≤ f x := (affineHeight_nonneg _).trans hF
  have budget := (hs.map ρ).budget (hT.map ρ)
  rw [(T.change ρ).deg] at budget
  obtain ⟨l,cost,loss,win⟩ := w T.deg
  have C0 := zero_le_one.trans hC
  have cost' := cost.mono (mul_le_mul_of_nonneg_left (show log (T.deg+2) ≤ log x by
    apply log_le_log (by positivity); unfold x size; linarith) C0)
  have wa := win (ρ a) (Finset.mem_insert_self ..)
    ((Polynomial.eval_map _ _).trans_ne ha') budget
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have fL : 0 ≤ front L := front_nonneg
  have h1 : 0 ≤ arch x := by unfold arch; positivity
  have h2 : 0 ≤ fee x := by unfold fee; positivity
  refine ⟨H x, by unfold H; linarith,
    fun _ => (le_abs_self _).trans ((p _ x2).trans (pow_le_pow_right₀ x1 (Nat.le_add_right ..))),
    TransferProof.mk F, ?_, ?_⟩
  · intro m
    refine (height_bound ρ F a Z cost' wa (fun y hy hz =>
      win y (Finset.mem_insert_of_mem hy) hz budget) m).trans ?_
    rw [add_mul, add_right_comm]
    refine add_le_add ?_ ?_
    · refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (log_le_self x0) C0) (by positivity)) hF).trans ?_
      exact le_add_of_nonneg_left (add_nonneg zero_le_one h1)
    · rw [← mul_assoc, mul_comm _ C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _))
        (log_nonneg x1)
  · intro ι side p q R hR hp hd
    refine (arch_bound ρ F a wa loss ι side p q hR hp hd).trans (exp_le_exp.mpr
      (add_le_add ?_ (mul_le_mul_of_nonneg_right db hR)))
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans ?_
    change arch x ≤ 1 + arch x + fee x
    linarith only [h2]
theorem HasTransferQual.assemblyStep (h : HasTransferQuant) : HasTransferQual :=
  HasTransfer.mono h (fun _ => trivial)
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof
open Arith Real
variable {L : Line qbar} {g : ℕ} {c : qbar} {v : Emb qbar} {E : ℝ}
structure Enough (L : Line qbar) (g : ℕ) (c : qbar) (v : Emb qbar) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  arch : v.base = none → 4 ≤ exp E
  center : v.abv c ≤ exp E
  puncture : ∀ w ∈ L.d.roots, v.abv w ≤ exp E
  gap : ∀ w ∈ L.d.roots, exp (-E) ≤ v.abv (c - w)
  lead : exp (-E) ≤ v.abv L.d.leadingCoeff
  degree : exp (-E) ≤ v.abv g
def K (L : Line qbar) : ℝ := 7 + 2 * L.d.natDegree
lemma K_ge (L : Line qbar) : 7 ≤ K L := by unfold K; simp
namespace Enough
variable (h : Enough L g c v E)
include h
theorem scale (x : ℝ) (hx : x ≤ 7) : x * E ≤ K L * E :=
  mul_le_mul_of_nonneg_right (hx.trans (K_ge L)) h.nonneg
theorem loss_nonneg : 0 ≤ K L * E :=
  (zero_mul E).symm.le.trans (h.scale 0 (by norm_num))
theorem add (x y : closureAt v.base) :
    ‖x + y‖ ≤ exp E * max ‖x‖ ‖y‖ := by
  by_cases hv : v.base = none
  · exact (norm_add_le ..).trans (((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
      (two_mul _).symm).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 4).trans (h.arch hv)) (by positivity)))
  · have := closureAt.isUltrametricDist hv
    exact (IsUltrametricDist.norm_add_le_max ..).trans (le_mul_of_one_le_left
      (by positivity) (one_le_exp h.nonneg))
theorem close (t : qbar) (ht : v.abv t ≤ exp E)
    {z : closureAt v.base} (hz : ‖z - v.hom t‖ ≤ 1) :
    ‖z‖ ≤ exp (2*E) := by
  rw [two_mul, exp_add, ← sub_add_cancel z (v.hom t)]
  exact (h.add ..).trans (mul_le_mul_of_nonneg_left
    (max_le (hz.trans (one_le_exp h.nonneg)) ht) (exp_nonneg _))
theorem radius : exp (-(2*E)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) h.nonneg))
open Polynomial in
theorem lower {z : closureAt v.base} (hz : ‖z - v.hom c‖ < exp (-(2*E))) :
    exp (-(K L * E)) ≤ ‖L.d.eval₂ v.hom z‖ := by
  have gap (w) (hw : w ∈ (L.d.map v.hom).roots) : exp (-(2*E)) ≤ dist z w := by
    rw [(IsAlgClosed.splits _).roots_map] at hw
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
    rw [dist_eq_norm]
    by_contra! he
    refine not_lt_of_ge (h.gap _ hu) ?_
    rw [← Emb.norm_hom, _root_.map_sub, ← sub_add_sub_cancel (v.hom c) z (v.hom u),
      show -E = E + -(2*E) by ring, exp_add]
    refine (h.add ..).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ he) (exp_pos _))
    rwa [norm_sub_rev]
  have hb := DiskEstimates.norm_eval_ge (IsAlgClosed.splits _) (exp_nonneg _) gap
  rw [eval_map, natDegree_map, leadingCoeff_map] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.lead
    (pow_nonneg (exp_nonneg _) _)).trans hb)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  unfold K; linarith only [h.nonneg]
variable {A : Cover L}
theorem disk [SpectralKit] (hg : A.SplittingBudget g) :
    ∃ S W loss,
      A.DiskBounds v.hom (v.hom c) (exp (-(2*E))) S W loss ∧
      exp (-(4*E)) ≤ W ∧ W ≤ 1 ∧ W ≤ S ∧
      ∀ n : ℕ, loss n ≤ exp ((n+1:ℝ)*E) := by
  have hd : ∀ z, ‖z - v.hom c‖ < exp (-(2*E)) → L.d.eval₂ v.hom z ≠ 0 :=
    fun _ hz => norm_pos_iff.mp ((exp_pos _).trans_le (h.lower hz))
  by_cases hv : v.base = none
  · have ha := h.arch hv
    obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    refine ⟨_, _, _, SpectralKit.diskComplex A σ (exp_pos _) hd, ?_,
      by linarith only [h.radius], by linarith [exp_pos (-(2*E))], fun n => ?_⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_left ha (exp_nonneg _)).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith only [h.nonneg]
    · rw [add_mul, one_mul, add_comm _ E, exp_add, exp_nat_mul]
      have h2 : 2 ≤ exp E := by linarith only [ha]
      exact mul_le_mul h2
        ((show (n:ℝ)+1 ≤ 2^n by exact_mod_cast Nat.lt_two_pow_self).trans
          (pow_le_pow_left₀ (by norm_num) h2 n)) (by positivity) (exp_nonneg _)
  · have := closureAt.isUltrametricDist hv
    refine ⟨_, _, _, SpectralKit.diskFinite A v.hom hg (exp_pos _) hd, ?_, ?_, le_rfl,
      fun n => one_le_exp (mul_nonneg (by positivity) h.nonneg)⟩
    · have hm := h.degree
      rw [← Emb.norm_hom, map_natCast] at hm
      rw [show -(4*E) = -(2*E) + (-E + -E) by ring, exp_add, exp_add, ← sq]
      gcongr
    · exact (mul_le_of_le_one_left (by positivity) h.radius).trans (pow_le_one₀ (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one _ _))
variable {B : ℝ} (hs : A.SpectralBounds v.hom B)
include hs
theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {t : qbar} (ht : v.abv t ≤ exp E) (p : A.Pt v.hom)
    (hp : ‖A.z p - v.hom t‖ ≤ 1) :
    ‖p x‖ ≤ exp (((n : ℝ)+1) * (K L * E)) * A.spectral v.hom x := by
  rw [mul_comm]
  refine (hs.growth hx p).trans (mul_le_mul_of_nonneg_left ?_ (spectral_nonneg ..))
  refine (pow_le_pow_left₀ (by positivity)
    (max_le (one_le_exp h.loss_nonneg)
      ((h.close t ht hp).trans (exp_le_exp.mpr (h.scale 2 (by norm_num))))) n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) h.loss_nonneg
omit h hs in
lemma pay {l a x s y : ℝ} {i : ℕ} (hx : 0 ≤ x) (hs' : exp (-l) ≤ s)
    (hb : s ^ i * x ≤ exp (a * l) * y) :
    x ≤ exp ((a + i) * l) * y := by
  rw [add_comm a, add_mul, exp_add, mul_assoc, ← inv_mul_le_iff₀ (exp_pos _),
    ← exp_neg, ← mul_neg, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hs' i) hx).trans hb
open PowerSeries
omit h hs in
theorem abv_coeff (p : A.Fiber (.id _) c) (x : A) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) =
      ‖coeff i (A.taylor (A.pushFiber v.hom p).val x)‖ := by
  rw [coeff_taylor, coeff_taylor]
  rfl
theorem window' [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  obtain ⟨S,W,loss,d,lo,up,ws,loss_le⟩ := h.disk hg
  have pos := (exp_pos _).trans_le lo
  refine ⟨h.loss_nonneg, ?_, ?_, ?_⟩
  · intro n r x hx p i
    rw [abv_coeff, show (n:ℝ)+i+r+1 = n+1+r+i by ring]
    refine pay (norm_nonneg _) ((exp_le_exp.mpr (neg_le_neg
      (h.scale 4 (by norm_num)))).trans (lo.trans ws)) ?_
    rw [mul_comm]
    refine d.cauchy (mul_nonneg (exp_nonneg _) (spectral_nonneg ..)) (fun q hq => ?_)
      (A.pushFiber v.hom p) i
    refine pay (norm_nonneg _) (h.lower hq) ?_
    rw [← norm_pow_poly_smul]
    exact h.growth hs hx h.center q (hq.le.trans h.radius)
  · intro n x hx M hM hj
    have ht : A.spectralAt v.hom (v.hom c) W x ≤ loss n * M := by
      refine d.window hx hM fun p i hi => ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pos.le up)).trans ?_
      obtain ⟨q,rfl⟩ := (A.bijective_pushFiber (ι:=.id _) v.hom).2 p
      exact (abv_coeff q x i).symm.le.trans (hj (q, ⟨i, by omega⟩))
    refine (hs.compare hx (c := v.hom c) pos (s := exp (6*E))
      (one_le_exp (mul_nonneg (by norm_num) h.nonneg)) ?_).trans ?_
    · intro z hz
      rw [sub_zero] at hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_nonneg (6*E)))
      rw [← exp_add, show 6*E + -(4*E) = E+E by ring, exp_add, sub_eq_add_neg]
      refine (h.add ..).trans (mul_le_mul_of_nonneg_left
        (max_le (hz.trans (one_le_exp h.nonneg)) ?_) (exp_nonneg _))
      rw [norm_neg]
      exact h.center
    · rw [mul_comm, ← exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_right (loss_le _) hM)) (exp_nonneg _)).trans ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.scale 7 le_rfl) (by positivity))
      linarith only [h.nonneg]
  · intro n x hx z hz e he j hj p
    refine (he.initial_bound (σ := v.hom) hs hx.1 hj p).trans
      (spectralAt_le (mul_nonneg (exp_nonneg _) (spectral_nonneg ..))
        (h.growth hs hx (t := z.getD 0) ?_))
    cases z with
    | none => simpa using exp_nonneg E
    | some w => exact h.puncture w ((Polynomial.mem_roots L.ne).mpr (hz w rfl))
omit hs
theorem window [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  by_cases hv : v.base = none
  · obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    exact h.window' (SpectralKit.complex A σ) hg
  · have := closureAt.isUltrametricDist hv
    exact h.window' (SpectralKit.finite ..) hg
end Enough
lemma floor_inv {x : qbar} (hx : x ≠ 0) (h : v.abv x⁻¹ ≤ exp E) :
    exp (-E) ≤ v.abv x := by
  rw [exp_neg]
  rw [map_inv₀] at h
  simpa using (inv_anti₀ (inv_pos.mpr (v.abv.pos hx)) h)
theorem degreeCost (g : ℕ) :
    ∃ f : Emb qbar → ℝ,
      Emb.Budget f (log (g + 2)) ∧ (∀ v, v.base = none → f v ≤ 0) ∧
      (g ≠ 0 → ∀ v, exp (-(f v)) ≤ v.abv g) := by
  let d (_ : Unit) := (g : qbar)⁻¹
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range d)).mono ?_, ?_, ?_⟩
  · change height _ ≤ _
    have h := height_intCast qbar (g:ℤ)
    simp only [Int.cast_natCast, Int.norm_natCast] at h
    rw [height_inv, h]
    exact log_le_log (by positivity) (max_le (by linarith) (by linarith))
  · intro v hv
    refine v.logsAff_le le_rfl fun _ => ?_
    have h : v.abv g = (g : ℝ) := by
      simpa using v.abv_intCast_of_base hv (g:ℤ)
    dsimp [d]
    rw [map_inv₀, h, exp_zero]
    cases g
    · norm_num
    · exact inv_le_one_of_one_le₀ (by simp)
  · exact fun hg v => floor_inv (by exact_mod_cast hg)
      (v.abv_le_exp_logsAff (Set.finite_range d) ())
theorem fixedCost (L : Line qbar) (Z : Finset qbar) :
    ∃ (b : ℝ) (f : Emb qbar → ℝ), 0 ≤ b ∧ Emb.Budget f b ∧
      (∀ v, v.base = none → f v ≤ b) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ (g : ℕ) v E, f v ≤ E → exp (-E) ≤ v.abv g →
        Enough L g c v E := by
  classical
  let P := L.d.roots.toFinset
  let d : Z ⊕ P ⊕ (Z × P) ⊕ Unit → qbar := Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim
      (fun p => (p.1.val - p.2.val)⁻¹) (fun _ => L.d.leadingCoeff⁻¹)))
  have hd := Set.finite_range d
  have a : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hb := (Emb.budget_logsAff hd).add (Emb.budget_arch a)
  obtain ⟨s, _, hs⟩ := hb.light
  refine ⟨max _ (s none), _, le_max_of_le_left (add_nonneg (affineHeight_nonneg d) a),
    hb.mono (le_max_left ..), ?_, ?_⟩
  · exact fun v hv => le_max_of_le_right (((le_abs_self _).trans (hs v)).trans_eq
      (congrArg s hv))
  intro c hc hz g v E he hdeg
  have h (i) : v.abv (d i) ≤ exp E :=
    (v.abv_le_exp_logsAff hd i).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_right (v.arch_nonneg a)).trans he))
  refine ⟨(hb.nonneg v).trans he, ?_, h (.inl ⟨c,hc⟩), fun w hw =>
    h (.inr (.inl ⟨w,Multiset.mem_toFinset.mpr hw⟩)), ?_, ?_, hdeg⟩
  · intro hv
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]
    simpa [Emb.arch,hv] using (le_add_of_nonneg_left (v.logsAff_nonneg hd)).trans he
  · intro w hw
    have ne : c ≠ w := fun e => hz (e.symm ▸ (Polynomial.mem_roots L.ne).mp hw)
    exact floor_inv (sub_ne_zero.mpr ne)
      (h (.inr (.inr (.inl (⟨c,hc⟩,⟨w,Multiset.mem_toFinset.mpr hw⟩)))))
  · exact floor_inv (Polynomial.leadingCoeff_ne_zero.mpr L.ne)
      (h (.inr (.inr (.inr ()))))
end OAI.NumberTheory.Transcendence.Curves.Cover.WindowProof
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open WindowProof Real
theorem WindowKit.assemblyStep [SpectralKit] : WindowKit := by
  constructor
  intro L Z
  obtain ⟨b,f,b0,hf,fa,h⟩ := fixedCost L Z
  have K1 := (by norm_num : (1:ℝ) ≤ 7).trans (K_ge L)
  have K0 := zero_le_one.trans K1
  refine ⟨K L * (2*b+1), one_le_mul_of_one_le_of_one_le K1 (by linarith), fun g => ?_⟩
  obtain ⟨d,hd,da,dg⟩ := degreeCost g
  refine ⟨_, ((hf.add hd).mul K0).mono ?_, ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K0
    have l : (1:ℝ) - (2:ℝ)⁻¹ ≤ log (g+2) :=
      (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
        (log_le_log (by norm_num) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left l b0]
  · intro v hv
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (fa v hv) (da v hv)).trans (by linarith)) K0
  · intro c hc hz A hg v
    exact (h c hc hz g v _ (le_add_of_nonneg_right (hd.nonneg v))
      ((exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
        (hf.nonneg v)))).trans (dg hg.ne_zero v))).window hg
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
section
section
theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep
theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)
end
end
end
open scoped Classical Kronecker
open Filter
open OMA.R_RiemannZetaValues_irrational_eleven_R3_H3_R1_H2_R1
open OAI.NumberTheory.Transcendence
open Curves Arith
noncomputable section
variable {k : Type} [Field k] {L : Line k} (A T : Cover L)
variable {E : Type} [Field E] (ι : k →+* E) (x : E)

private abbrev Pt (A : Cover L) (ι : k →+* E) :=
  {p : A →+* E // ∀ r, p (algebraMap k A r) = ι r}
private abbrev Fib (A : Cover L) (ι : k →+* E) (x : E) :=
  {p : Pt A ι // p.1 A.t = x}
private def asPt : Pt A ι ≃ A.Pt ι where
  toFun p := ⟨p.1,p.2⟩
  invFun p := ⟨p.toRingHom,p.commutes'⟩
  left_inv _ := rfl
  right_inv _ := rfl
private def asFiber : Fib A ι x ≃ A.Fiber ι x where
  toFun p := ⟨asPt A ι p.1,p.2⟩
  invFun p := ⟨(asPt A ι).symm p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem split_equiv : A.SplitBy T ↔
    ∃ f : Fin A.deg → A →ₐ[L.R] T,
      ∀ (E : Type) [Field E] [IsAlgClosed E] (ι : k →+* E) (x : E)
        (p : Fib T ι x) (q : Fib A ι x), ∃! i, p.1.1.comp (f i).toRingHom = q.1.1 := by
  apply exists_congr
  intro f
  have eq (E : Type) [Field E] (ι : k →+* E) (x : E) (p : Fib T ι x) (q : Fib A ι x)
      (i : Fin A.deg) :
      Cover.pullFiber (f i) (asFiber T ι x p) = asFiber A ι x q ↔
        p.1.1.comp (f i).toRingHom = q.1.1 :=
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

private abbrev Keys (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :=
  (Σ x : Z, Fib A ρ x.val) × Fib A ρ (ρ a) × Bool × Fin (m+1)
private def asKey (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (m : ℕ) :
    Keys A ρ a Z m ≃ Cover.Transfer.Idx A ρ a Z m :=
  Equiv.prodCongr (Equiv.sigmaCongrRight fun x => asFiber A ρ x.val)
    (Equiv.prodCongr (asFiber A ρ (ρ a)) (Equiv.refl _))

set_option maxHeartbeats 3200000 in
theorem toBound (h : Cover.HasTransferQual) : ∀ (k : Type) [Field k] [NumberField k] (d : Polynomial k),
  d ≠ 0 → ∀ (ρ : k →+* algebraicClosure ℚ ℂ) (a : k), d.eval a ≠ 0 →
  ∀ Z : Finset (algebraicClosure ℚ ℂ), (transferOrder d ρ a Z).choose ≠ ⊤ := by
  intro k _ _ d hd ρ a ha Z he
  let L : Line k := ⟨d,hd⟩
  obtain ⟨c,hc,H⟩ := h L ρ a ha Z
  have hl := (transferOrder d ρ a Z).choose_spec.1 c
  rw [he] at hl
  apply (WithTop.coe_lt_top c).not_ge
  apply hl
  refine ⟨hc,?_⟩
  intro A₀ T₀ ra aa pa ba ta ka fa ea rt at' pt bt tt kt ft et ss st nz idx z
  let A : Cover L := @Cover.mk k _ L A₀ ra aa pa ba ta ka fa ea
  let T : Cover L := @Cover.mk k _ L T₀ rt at' pt bt tt kt ft et
  obtain ⟨v,hv,_,u,hu⟩ := H ((split_equiv A T).mpr ss) ⟨(split_equiv T T).mpr st,nz⟩
  refine ⟨v,hv,u.u,?_,?_,?_⟩
  · intro E _ _ ι x fin hi b i j
    letI : Fintype (Fib A ι x) := fin
    refine Eq.trans ?_ (u.dual ι hi b i j)
    letI : Fintype (A.Fiber ι x) := Cover.instFintypeFiber A ι x
    exact Fintype.sum_equiv (asFiber A ι x) _ _ (fun _ => rfl)
  · intro τ hk ht h0 m I y F
    let g : Keys A ρ a Z m → qbar := fun (⟨_,p⟩,q,b,i) =>
      PowerSeries.coeff i.val (∑ j, τ p.1 (u.u b j) * PowerSeries.C (q.1.1 (u.u (!b) j)))
    change affineHeight g ≤ _
    refine le_trans (le_of_eq ?_) (hu.height m)
    rw [← affineHeight_comp_surjective (u.coeffs ρ a Z m) (asKey A ρ a Z m).surjective]
    apply congrArg affineHeight
    funext i
    obtain ⟨⟨x,p⟩,q,b,i⟩ := i
    have f := A.taylor_eq (asPt A ρ p.1) (τ p.1) (hk _) (ht _) (h0 _)
    change PowerSeries.coeff i.val (∑ j, τ p.1 (u.u b j) * PowerSeries.C (q.1.1 (u.u (!b) j))) = _
    simp_rw [← f]
    rfl
  · intro ι b p q r
    exact hu.arch ι b (asPt A ι p) (asFiber A ι (ι a) q)

end
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R3_H3_R1_H2_R1.H2 :=
  ⟨toBound Cover.HasTransferQual.assembled,Arith.Local.cycQ_surjective 2⟩
