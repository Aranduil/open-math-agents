import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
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
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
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
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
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
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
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
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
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
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
variable {K L : Type*} [Field K] [Field L]
section
variable [CharZero K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma base_surjective : Function.Surjective (base (K := L)) :=
  fun p ↦ ⟨⟨p, Classical.ofNonempty⟩, rfl⟩
public instance : Nonempty (Emb L) := base_surjective.nonempty
lemma comap_surjective (i : K →+* L) : Function.Surjective (comap i) := by
  rintro ⟨p, σ⟩
  obtain ⟨τ, ht⟩ := exists_comp_eq i σ
  exact ⟨⟨p, τ⟩, congrArg (mk p) ht⟩
end
section
variable {ι : Type*} {f g : Emb K → ℝ}
lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩
lemma light.of_nonneg_of_le (hg : light g) (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) :
    light f :=
  hg.mono fun v ↦ ((abs_of_nonneg (hf v)).trans_le (h v)).trans (le_abs_self _)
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
lemma light.abs (hf : light f) : light (fun v ↦ |f v|) :=
  hf.mono fun _ ↦ (abs_abs _).le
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
lemma light_squeeze {h : Emb K → ℝ} (hf : light f) (hg : light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  exact le_trans (abs_le'.mpr ⟨(hr v).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))),
    (neg_le_neg (hl v)).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩)
    (le_abs_self _)
lemma light.max (hf : light f) (hg : light g) : light (fun v ↦ max (f v) (g v)) :=
  light_squeeze hf (hf.abs.add hg.abs) (fun _ ↦ le_max_left ..)
    (fun _ ↦ max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
lemma light.indicator (hf : light f) (s : Set (Emb K)) : light (s.indicator f) := by
  exact hf.mono (fun v ↦ norm_indicator_le_norm_self (s := s) f v)
lemma light.comap (hf : light f) (i : K →+* L) : light (fun w ↦ f (w.comap i)) := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨F, hF, fun w ↦ hb (w.comap i)⟩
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
lemma localMean_mono (hf : ∃ a, ∀ σ, a ≤ f σ) (hg : ∃ b, ∀ σ, g σ ≤ b)
    (h : ∀ σ, f σ ≤ g σ) :
    localMean K p f ≤ localMean K p g := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  rw [← sub_nonneg, ← map_sub]
  exact (localMean_mem_Icc (b := b - a) (fun σ ↦
    ⟨sub_nonneg.mpr (h σ), sub_le_sub (hb σ) (ha σ)⟩)).1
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
lemma mean_neg (f : Emb K → ℝ) : mean K (fun v ↦ -f v) = -mean K f := map_neg _ f
lemma mean_sub (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v - g v) = mean K f - mean K g := map_sub _ f g
lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f
lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Emb K → ℝ) :
    mean K (fun v ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, mean K (f i) := by
  simp only [← map_sum, ← Finset.sum_apply]
end
section
open scoped BigOperators
variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]
lemma localMean_eq_expect (p : Option Nat.Primes) (f : (K →+* closureAt p) → ℝ) :
    localMean K p f = 𝔼 σ, f σ := localMean_comp (RingHom.id K) f
lemma contribution_comap (i : K →+* L) (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p (fun w ↦ f (w.comap i)) = contribution p f := by
  rw [contribution_apply _ f, localMean_eq_expect]
  exact localMean_comp i (fun σ ↦ f ⟨p, σ⟩)
lemma mean_comap (i : K →+* L) {f : Emb K → ℝ} (hf : light f) :
    mean L (fun w ↦ f (w.comap i)) = mean K f := by
  apply mean_eq_of_hasSum
  simp only [contribution_comap]
  exact hf.hasSum
end
section
variable [CharZero K] [Algebra.IsAlgebraic ℚ K] (p : Option Nat.Primes)
public def completedEquiv : (K →+* closureAt p) ≃ (K →+* completedAt p) :=
  (RingHom.equivRatAlgHom K (closureAt p)).trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits _ _ (fun _ ↦ IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom K (completedAt p)).symm)
public abbrev ofCompleted (κ : K →+* completedAt p) : Emb K :=
  ⟨p, (completedEquiv p).symm κ⟩
lemma completedEquiv_eq (σ : K →+* closureAt p) :
    completedEquiv p σ = (mk p σ).cHom := by
  ext x
  rfl
lemma cHom_ofCompleted (κ : K →+* completedAt p) : (ofCompleted p κ).cHom = κ := by
  unfold ofCompleted
  rw [← completedEquiv_eq, Equiv.apply_symm_apply]
lemma ofCompleted_cHom (v : Emb K) : ofCompleted v.base v.cHom = v := by
  obtain ⟨p, σ⟩ := v
  unfold ofCompleted
  rw [← completedEquiv_eq]
  change mk p ((completedEquiv p).symm _) = _
  rw [Equiv.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree ===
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
lemma finiteRange_comp (hx : (Set.range x).Finite) (f : κ → ι) :
    (Set.range (fun i ↦ x (f i))).Finite :=
  hx.subset (Set.range_comp_subset_range _ _)
lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _
lemma finiteRange_sumElim {y : κ → α} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    (Set.range (Sum.elim x y)).Finite := by
  rw [Set.Sum.elim_range]
  exact hx.union hy
lemma finiteRange_map₂ {y : ι → β} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite)
    (f : α → β → γ) :
    (Set.range (fun i ↦ f (x i) (y i))).Finite := by
  refine (hx.image2 f hy).subset ?_
  rintro _ ⟨i, rfl⟩
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)
end
open IntermediateField
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}
public def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)
lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl
lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩
lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff
lemma jointField_mono (h : Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h
public def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩
@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl
lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h
lemma jointField_sumElim (x : ι → K) (y : κ → K) :
    jointField (Sum.elim x y) = jointField x ⊔ jointField y := by
  rw [jointField, Set.Sum.elim_range, adjoin_union]
  rfl
lemma jointDegree_sumElim_le (x : ι → K) (y : κ → K) :
    jointDegree (Sum.elim x y) ≤ jointDegree x * jointDegree y := by
  rw [jointDegree_eq, jointField_sumElim]
  exact finrank_sup_le _ _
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
lemma jointDegree_le_of_mem (F : IntermediateField ℚ K) [NumberField F]
    (h : ∀ i, x i ∈ F) :
    jointDegree x ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right (jointField_le.mpr h)
lemma jointDegree_le [NumberField K] (x : ι → K) :
    jointDegree x ≤ Module.finrank ℚ K := by
  rw [jointDegree_eq, ← finrank_top' (E := K)]
  exact finrank_le_of_le_right le_top
lemma jointDegree_mono_of_pos (hy : 0 < jointDegree y) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  have := jointDegree_pos_iff.mp hy
  jointDegree_le_of_mem (jointField y) h
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)
lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)
lemma jointDegree_mono (hy : (Set.range y).Finite) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono_of_pos (jointDegree_pos hy) h
lemma jointDegree_le_of_subset (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono hy (jointField_le.mp (jointField_mono h))
lemma jointDegree_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    jointDegree (fun i ↦ x (f i)) ≤ jointDegree x :=
  jointDegree_mono hx fun i ↦ mem_jointField x (f i)
lemma minpoly_degree_le_jointDegree (hx : (Set.range x).Finite) (i : ι) :
    (minpoly ℚ (x i)).natDegree ≤ jointDegree x := by
  rw [← jointDegree_const (ι := Unit)]
  exact jointDegree_comp_le hx (fun _ ↦ i)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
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
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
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
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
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
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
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
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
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
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
public instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Value ===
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
public def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
public def valToReal : ℤᵐ⁰ → ℝ :=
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
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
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
public instance : Subsingleton (PPlace ℚ p) :=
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
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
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
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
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
public instance : Fintype (PPlace K p) :=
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
public instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Padic ===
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
public def ofHom (σ : K →+* F) : PPlace K p :=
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
public abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
public instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
public instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
public instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
public instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
public def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
public def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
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
lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Product ===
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
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall; rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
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
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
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
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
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
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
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
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs ===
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
lemma abv_pow_le (hx : v.abv x ≤ exp a) (n : ℕ) :
    v.abv (x ^ n) ≤ exp (n * a) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) hx _
lemma abv_prod_le {s : Finset ι} {f : ι → K} {g : ι → ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp (g i)) :
    v.abv (∏ i ∈ s, f i) ≤ exp (∑ i ∈ s, g i) := by
  rw [map_prod, exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ v.abv.nonneg _) h
lemma abv_prod_le_const {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∏ i ∈ s, f i) ≤ exp (s.card * a) := by
  simpa using v.abv_prod_le (g := fun _ ↦ a) h
lemma abv_div_le (hx : v.abv x ≤ exp a) (y : K) :
    v.abv (x / y) ≤ exp (a - log (v.abv y)) := by
  rw [map_div₀, div_eq_mul_inv, sub_eq_add_neg, ← log_inv, exp_add]
  exact mul_le_mul hx (le_exp_log _) (inv_nonneg.mpr (v.abv.nonneg _)) (exp_pos _).le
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
lemma abv_sum_le {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp a) :
    v.abv (∑ i ∈ s, f i) ≤ exp (v.arch (log s.card) + a) :=
  v.abv_sum_le_of_card (le_exp_log _) h
lemma abv_intCast_of_base (hv : v.base = none) (z : ℤ) : v.abv z = |(z : ℝ)| := by
  rcases v with ⟨_ | p, σ⟩
  · change ‖(σ z : ℂ)‖ = _
    rw [map_intCast]
    exact Complex.norm_intCast z
  · cases hv
lemma abv_intCast_le {z : ℤ} (hz : |(z : ℝ)| ≤ exp a) : v.abv z ≤ exp (v.arch a) := by
  unfold arch
  split <;> rename_i hv
  · rwa [v.abv_intCast_of_base hv]
  · rw [exp_zero]
    exact (v.isNonarchimedean hv).apply_intCast_le_one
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
lemma isIntegral_iff (a : K) :
    IsIntegral ℤ a ↔ ∀ v : Emb K, v.base ≠ none → v.abv a ≤ 1 := by
  refine ⟨fun ha v hv ↦ abv_le_one_of_isIntegral (v.isNonarchimedean hv) ha, fun h ↦ ?_⟩
  let x : Unit → K := fun _ ↦ a
  let F := jointField x
  have : NumberField F := numberField_jointField (Set.finite_range x)
  let y : F := jointRep x ()
  let i := algebraMap F K
  suffices hy : IsIntegral ℤ y from hy.map i.toIntAlgHom
  refine (FinPlace.isIntegral_iff y).mpr fun w ↦ ?_
  obtain ⟨v, hv⟩ := place_surjective (Place.fin w)
  obtain ⟨v, rfl⟩ := comap_surjective i v
  rw [← Place.abv_fin, ← hv, place_abv]
  apply h v
  rw [← base_comap i, ← base_place, hv]
  exact Option.some_ne_none _
end
public def logs (x : ι → K) : ℝ := log (⨆ i, v.abv (x i))
public def logsAff (x : ι → K) : ℝ := v.logs (fun o ↦ Option.elim o 1 x)
lemma logs_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logs x = w.logs (fun i ↦ f (x i)) := rfl
lemma logsAff_comap (w : Emb L) (f : K →+* L) (x : ι → K) :
    (w.comap f).logsAff x = w.logsAff (fun i ↦ f (x i)) := by
  rw [logsAff, logs_comap]
  refine congrArg w.logs (funext ?_)
  rintro (_ | i)
  · exact map_one _
  · rfl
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Budget ===
section
section
noncomputable section
open NumberField Function Filter
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
variable (v : Place K)
public def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)
lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)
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
lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)
namespace FinPlace
variable (w : FinPlace K)
lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩
lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'
lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)
end FinPlace
namespace Place
lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))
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
lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _
lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)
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
lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)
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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic ===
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
lemma height_le {a : K}
    {f : Emb K → ℝ} (hf : light f) (hn : ∀ v, 0 ≤ f v)
    (h : ∀ v : Emb K, v.abv a ≤ exp (f v)) :
    height a ≤ mean K f :=
  affineHeight_le Set.finite_range_const hf hn (fun v _ ↦ h v)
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
lemma exists_nat_denom (hx : (Set.range x).Finite) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d, hd, hd', hd''⟩ := Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d, hd, hd', fun i ↦ ?_⟩
  have h := (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul, map_natCast] at h
  exact h
lemma exists_nat_denom_single (a : K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp ((minpoly ℚ a).natDegree * height a) ∧
      IsIntegral ℤ ((d : K) * a) := by
  obtain ⟨d, hd, hd', hd''⟩ := exists_nat_denom (Set.finite_range (fun _ : Unit ↦ a))
  rw [jointDegree_const] at hd'
  exact ⟨d, hd, hd', hd'' ()⟩
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations ===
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
lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)
lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)
lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _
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
lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb
lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹
lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)
end Scaling
section Powers
@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]
lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]
lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)
end Powers
namespace Emb
public structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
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
lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))
lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)
lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))
lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)
lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const
lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _
lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const
@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const
lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _
lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i
lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))
lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)
lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)
lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))
lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)
lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)
lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)
end Arithmetic
section
variable (v : Emb K)
lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)
lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩
lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)
lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha
lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a
end
lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, if_pos rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, if_neg ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne
lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Often ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
namespace Often
scoped instance measurableSpaceGQ : MeasurableSpace GQ := borel GQ
scoped instance : BorelSpace GQ := ⟨rfl⟩
end Often
open scoped Often
public abbrev haarGQ : Measure GQ := Measure.haarMeasure ⊤
public instance : IsProbabilityMeasure haarGQ :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
public def Often (δ : ℝ) (P : GQ → Prop) : Prop :=
  ∃ s : Set GQ, IsClopen s ∧ δ ≤ haarGQ.real s ∧ ∀ g ∈ s, P g
namespace Often
variable {δ δ' : ℝ} {P P' : GQ → Prop}
lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩
lemma of_forall (h : ∀ g, P g) : Often 1 P :=
  ⟨Set.univ, isClopen_univ, by simp, fun g _ => h g⟩
lemma exists_of_pos (h : Often δ P) (hδ : 0 < δ) : ∃ g, P g := by
  obtain ⟨s, -, hle, h⟩ := h
  rcases Set.eq_empty_or_nonempty s with h0|⟨g,hg⟩
  · simpa [h0] using hδ.trans_le hle
  · exact ⟨g, h g hg⟩
lemma comp_mul_left (h : Often δ P) (g : GQ) : Often δ (fun x => P (g*x)) := by
  obtain ⟨s, hs, hδ, h⟩ := h
  refine ⟨(g * ·) ⁻¹' s, hs.preimage (continuous_const.mul continuous_id'), ?_, fun _ hy => h _ hy⟩
  rwa [Measure.real_def, measure_preimage_mul]
lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    infer_instance
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)
lemma subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    Often ((H.index : ℝ)⁻¹) (· ∈ H) :=
  ⟨H, ⟨H.isClosed_of_isOpen hH, hH⟩, (mass_subgroup H hH).ge, fun _ => id⟩
lemma fixing (K : IntermediateField ℚ ℂ) [NumberField K] :
    Often ((Module.finrank ℚ K : ℝ)⁻¹) (· ∈ GK K) := by
  rw [← index_GK]
  exact subgroup _ (isOpen_GK K)
end Often
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  apply Matrix.ext; intro i k
  change ∑ j : {j // P j}, A.submatrix id Subtype.val i j * V j k = A i k
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Det ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {n K : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K} {h : ℝ}
section
variable [NormedCommRing K] [NormMulClass K] [Nontrivial K]
theorem MatSmall.norm_det_le (ha : MatSmall h A) :
    ‖A.det‖ ≤ exp (Fintype.card n * (log (Fintype.card n) + h)) := by
  refine le_trans (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue
    (norm : K → ℝ)) ha) ?_
  rw [nsmul_eq_mul, Real.exp_nat_mul, Real.exp_add, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.le_exp_log _) _)
  exact_mod_cast Nat.factorial_le_pow _
theorem MatSmall.adjugate (ha : MatSmall h A) (h0 : 0 ≤ h) :
    MatSmall (Fintype.card n * (log (Fintype.card n) + h)) A.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply MatSmall.norm_det_le
  intro k l
  by_cases hk : k = j
  · rw [hk, updateRow_self, Pi.single_apply]
    split
    · have h1 := (IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)).map_one
      exact le_trans h1.le (Real.one_le_exp h0)
    · simpa only [norm_zero] using Real.exp_nonneg h
  · rw [updateRow_ne hk]
    exact ha k l
end
theorem MatSmall.inv [NormedField K] (ha : MatSmall h A) (h0 : 0 ≤ h) {b : ℝ}
    (hd : exp (-b) ≤ ‖A.det‖) :
    MatSmall (b + Fintype.card n * (log (Fintype.card n) + h)) A⁻¹ := by
  rw [Matrix.inv_def]
  apply (ha.adjugate h0).smul
  rw [Ring.inverse_eq_inv, norm_inv]
  simpa only [one_div, Real.exp_neg, inv_inv] using one_div_le_one_div_of_le (Real.exp_pos _) hd
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Kalman ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix
irreducible_def alphabet (s : ℕ) : ℕ := 2 ^ (s ^ 10000)
irreducible_def digits (s : ℕ) : ℕ := s ^ 20000
public def primary (s : ℕ) (p : Nat.Primes) : ℕ := p.val ^ digits s
irreducible_def extra (s : ℕ) : ℕ := 2 ^ (s ^ 5000) + 1
public def level (s : ℕ) (p : Nat.Primes) : ℕ := primary s p * extra s
theorem primary_dvd_level (s : ℕ) (p : Nat.Primes) : primary s p ∣ level s p :=
  dvd_mul_right ..
public instance (s : ℕ) : NeZero (alphabet s) :=
  ⟨by rw [alphabet_def]; positivity⟩
public instance (s : ℕ) (p : Nat.Primes) : NeZero (primary s p) :=
  ⟨pow_ne_zero _ p.2.ne_zero⟩
public instance (s : ℕ) : NeZero (extra s) :=
  ⟨by rw [extra_def]; exact Nat.succ_ne_zero _⟩
public instance (s : ℕ) (p : Nat.Primes) : NeZero (level s p) :=
  ⟨mul_ne_zero (NeZero.ne (primary s p)) (NeZero.ne (extra s))⟩
irreducible_def lastWidth (s : ℕ) : ℕ := 2 ^ (s ^ 6000)
irreducible_def precision (s : ℕ) : ℝ := Real.exp ((s:ℝ) ^ 30000)
variable (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
public def Win (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    ℕ → Set (ι → ZMod (level s p)) → Prop
  | 0, W => W.ncard ≤ lastWidth s
  | d+1, W =>
      Often (Real.exp (-((s:ℝ)^2))) fun g =>
        ∃ hg : g ∈ GK K, ∃ W', Win gal e d W' ∧
          ∀ x ∈ W, ∃ c : ℕ, c ≤ primary s p ∧
            (gal ⟨g, hg⟩).val *ᵥ x + (fun i => c * (e i : ZMod (level s p))) ∈ W'
public structure Test (P : GL ι ℂ) (B : ℝ) (f : ι → qbar) (e v : ι → ℤ) : Prop where
  dim_le : Fintype.card ι ^ 2 ≤ s
  prime_le : p.val ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : ι) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : ι) : ‖e i‖ ≤ 2 ^ s
  tiny : ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))‖ ≤
    Real.exp (-(precision s * B))
  lift_le (i : ι) : ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p
  separation : Real.exp (-B) ≤
    ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ)))‖
public def Obstacle (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  ∀ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) →
  ∀ W, (∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) →
  ¬ Win s p K gal e d W
public def project (s : ℕ) (p : Nat.Primes) : ZMod (level s p) →+* ZMod (primary s p) :=
  ZMod.castHom (primary_dvd_level s p) _
public def reachable (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    Submodule (ZMod (primary s p)) (ι → ZMod (primary s p)) :=
  Submodule.span _ (Set.range fun g =>
    ((gal g).val.map (project s p)) *ᵥ (fun i => (e i : ZMod (primary s p))))
public def Rigid (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  (fun i => (v i : ZMod (primary s p))) ∉ reachable s p K gal e
public def ControlLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (_ : Continuous gal)
    (B : ℝ), Obstacle s p K P gal B → Rigid s p K P gal B
end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Kalman.Reach ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix
public def ReachLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes), p.val ≤ s →
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Module.finrank ℚ K ≤ 2 ^ s →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ^ 2 ≤ s →
  ∀ (gal : GK K →* GL ι (ZMod (level s p))), Continuous gal →
  ∀ e, ∃ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) ∧
    Win s p K gal e d {x | (fun i => project s p (x i)) ∈ reachable s p K gal e}
variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {gal : GK K →* GL ι (ZMod (level s p))} {e : ι → ℤ}
lemma self_mem_reachable :
    (fun i => (e i : ZMod (primary s p))) ∈ reachable s p K gal e := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  simp
lemma project_mul_mem {v : ι → ℤ}
    (h : (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K gal e) (t : ℕ) :
    (fun i => project s p (t * (v i : ZMod (level s p)))) ∈ reachable s p K gal e := by
  simp only [map_mul, map_natCast, map_intCast]
  exact Submodule.smul_mem _ (t : ZMod (primary s p)) h
end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

namespace OAI.MT
public def M1 : Prop := OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw → OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw
end OAI.MT

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
public structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d
variable {σ τ : Type*} {d : ℕ}
namespace Mon
public instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩
@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl
theorem ext {x y : Mon σ d} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl
theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext
public def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩
public instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
public instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq
public instance : Inhabited (Mon σ d) := ⟨0⟩
theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
public def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial
variable {R : Type*} [CommSemiring R]
public def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
public def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)
public def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} {d : ℕ}
private lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)
public def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]
@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl
theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]
variable {R S : Type*}
section
variable [CommMonoid R] [CommMonoid S]
lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]
lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]
lemma evalVec_smul (a : R) (x : σ → R) (m : Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m := by
  simp only [evalVec, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
end
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
public def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
lemma coeffVec_map (f : R →+* S) (p : MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m) := by
  funext m
  exact coeff_map_apply f p m.val
variable [Finite σ]
public def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le
@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
lemma map_fromCoeffs (f : R →+* S) (c : Mon σ d → R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)) := by
  simp only [fromCoeffs_apply, map_sum, map_monomial]
lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]
lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c
lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c
lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]
lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero', eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}
section
variable [CommMonoid R] [CommMonoid S]
public def monoEval (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun i n => x i ^ n)
lemma evalVec_eq (x : σ → R) (m : Mon σ d) : evalVec d x m = monoEval m.val x :=
  rfl
lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)
@[simp] lemma monoEval_zero (x : σ → R) : monoEval 0 x = 1 := by
  simp [monoEval]
lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp] lemma monoEval_single (i : σ) (n : ℕ) (x : σ → R) :
    monoEval (Finsupp.single i n) x = (x i) ^ n := by
  simp [monoEval]
lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
lemma monoEval_mapDomain (f : σ → τ) (m : σ →₀ ℕ) (x : τ → R) :
    monoEval (Finsupp.mapDomain f m) x = monoEval m (x ∘ f) := by
  unfold monoEval
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma map_monoEval {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (m : σ →₀ ℕ) (x : σ → R) :
    f (monoEval m x) = monoEval m (fun i => f (x i)) := by
  simp [monoEval, map_finsuppProd]
end
open MvPolynomial
open scoped Matrix
variable [CommSemiring R] [CommSemiring S]
lemma monoEval_X (m : σ →₀ ℕ) :
    monoEval m X = monomial m (1 : R) := by
  rw [monomial_eq, map_one, one_mul, monoEval]
lemma bind₁_monomial_eq (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) (c : R) :
    bind₁ f (monomial m c) = C c * monoEval m f :=
  bind₁_monomial f m c
lemma bind₁_monomial_one (f : τ → MvPolynomial σ R) (m : τ →₀ ℕ) :
    bind₁ f (monomial m 1) = monoEval m f := by
  rw [bind₁_monomial_eq, map_one, one_mul]
lemma sum_monomial_coeff_on [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    rw [coeff_sum]
    simp [coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    rw [coeff_sum, hz]
    exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, hne i]
section subMat
variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)
lemma subMat_apply (i : I) (j : J) :
    subMat out inp f i j = coeff (inp j) (monoEval (out i) f) :=
  rfl
lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]
lemma subMat_X [DecidableEq J] (hi : Function.Injective inp) :
    subMat inp inp X = (1 : Matrix J J R) := by
  classical
  ext i j
  simp [subMat_apply, monoEval_X, coeff_monomial, hi.eq_iff, Matrix.one_apply]
public def ClosedOn : Prop :=
  ∀ i, ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp
lemma closedOn_X : ClosedOn (R := R) inp inp X := by
  classical
  intro i m hm
  rw [monoEval_X, mem_support_iff, coeff_monomial] at hm
  exact ⟨i, of_not_not fun h => hm (if_neg h)⟩
variable {out inp f}
lemma ClosedOn.map (h : ClosedOn out inp f) (φ : R →+* S) :
    ClosedOn out inp (fun i => map φ (f i)) := by
  intro i m hm
  rw [← map_monoEval] at hm
  exact h i m (support_map_subset _ _ hm)
lemma ClosedOn.bind (h : ClosedOn out inp f) {p : MvPolynomial τ R}
    (hp : ∀ m ∈ p.support, m ∈ Set.range out) :
    ∀ m ∈ (bind₁ f p).support, m ∈ Set.range inp := by
  intro m hm
  rw [p.as_sum, map_sum, mem_support_iff, coeff_sum] at hm
  obtain ⟨n, hn, hnm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨i, rfl⟩ := hp n hn
  rw [bind₁_monomial_eq, coeff_C_mul] at hnm
  exact h i m (mem_support_iff.mpr (right_ne_zero_of_mul hnm))
lemma ClosedOn.comp (h : ClosedOn out inp f) {inp' : K → υ →₀ ℕ}
    {g : σ → MvPolynomial υ R} (hg : ClosedOn inp inp' g) :
    ClosedOn out inp' (fun i => bind₁ g (f i)) := by
  intro i
  rw [← map_monoEval]
  exact hg.bind (h i)
lemma coeff_bind₁_of_support [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (f : τ → MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (bind₁ f p) = ∑ i, coeff (out i) p * coeff m (monoEval (out i) f) := by
  conv_lhs => rw [← sum_monomial_coeff_on out hi p hp]
  simp_rw [map_sum, coeff_sum, bind₁_monomial_eq, coeff_C_mul]
lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm
variable [Fintype J]
lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)
lemma subMat_mul_apply_of_support (hi : Function.Injective inp) {i : I}
    (h : ∀ m ∈ (monoEval (out i) f).support, m ∈ Set.range inp)
    (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) (j : K) :
    (subMat out inp f * subMat inp inp' g) i j =
      subMat out inp' (fun k => bind₁ g (f k)) i j := by
  rw [subMat_apply, ← map_monoEval]
  exact (coeff_bind₁_of_support hi h g (inp' j)).symm
lemma subMat_mul_of_closed (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (inp' : K → υ →₀ ℕ) (g : σ → MvPolynomial υ R) :
    subMat out inp f * subMat inp inp' g = subMat out inp' (fun k => bind₁ g (f k)) := by
  ext i j
  exact subMat_mul_apply_of_support hi (h i) inp' g j
lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl
lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x
end subMat
section affine
variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)
lemma affine_eq :
    affine M b = M.map C *ᵥ X + C ∘ b :=
  rfl
lemma eval₂Hom_affine (φ : R →+* S) (x : σ → S) (i : τ) :
    eval₂Hom φ x (affine M b i) = (M.map φ *ᵥ x + φ ∘ b) i := by
  simp [affine, Matrix.mulVec, dotProduct]
lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i
lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]
lemma bind₁_affine (g : σ → MvPolynomial υ R) (i : τ) :
    bind₁ g (affine M b i) = (M.map C *ᵥ g) i + C (b i) :=
  eval₂Hom_affine M b C g i
lemma bind₁_affine_affine [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (i : τ) :
    bind₁ (affine N c) (affine M b i) =
      affine (M * N) (M *ᵥ c + b) i := by
  rw [bind₁_affine]
  simp [affine_eq, Matrix.mulVec_add, Matrix.map_mul, RingHom.map_mulVec,
    add_assoc]
lemma bind₁_affine_comp [Fintype υ] (N : Matrix σ υ R) (c : σ → R) (p : MvPolynomial τ R) :
    bind₁ (affine N c) (bind₁ (affine M b) p) =
      bind₁ (affine (M * N) (M *ᵥ c + b)) p := by
  simp_rw [bind₁_bind₁, bind₁_affine_affine]
@[simp] lemma affine_one [DecidableEq σ] :
    affine (1 : Matrix σ σ R) 0 = X := by
  funext i
  simp [affine, Matrix.one_apply]
lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]
lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]
@[simp] lemma coeff_zero_affine (i : τ) :
    coeff 0 (affine M b i) = b i := by
  classical
  simp only [affine, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Function.comp_apply, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C, if_pos rfl]
  have hz : ∀ j : σ, Finsupp.single j (1 : ℕ) ≠ 0 := fun j => by simp
  simp [hz]
@[simp] lemma coeff_single_affine (i : τ) (j : σ) :
    coeff (Finsupp.single j 1) (affine M b i) = M i j := by
  classical
  have ne : (0 : σ →₀ ℕ) ≠ Finsupp.single j (1 : ℕ) := Ne.symm (by simp)
  simp only [affine, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Function.comp_apply, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C,
    if_neg ne, add_zero]
  simp [(Finsupp.single_left_injective (one_ne_zero (α := ℕ))).eq_iff]
lemma mem_support_affine (i : τ) (m : σ →₀ ℕ) :
    m ∈ (affine M b i).support ↔
      (∃ j, m = Finsupp.single j 1 ∧ M i j ≠ 0) ∨ (m = 0 ∧ b i ≠ 0) := by
  classical
  rw [mem_support_iff]
  change coeff m (affine M b i) ≠ 0 ↔ _
  constructor
  · intro h
    by_cases hz : 0 = m
    · subst m
      rw [coeff_zero_affine] at h
      exact .inr ⟨rfl, h⟩
    by_cases hs : ∃ j, Finsupp.single j 1 = m
    · obtain ⟨j, rfl⟩ := hs
      rw [coeff_single_affine] at h
      exact .inl ⟨j, rfl, h⟩
    push Not at hs
    simp only [affine, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Function.comp_apply, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C,
      if_neg hz, add_zero] at h
    have hsum : ∑ j : σ, M i j * (if Finsupp.single j 1 = m then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hs j]
    exact absurd hsum h
  · rintro (⟨j, rfl, hj⟩ | ⟨rfl, hb⟩)
    · rwa [coeff_single_affine]
    · rwa [coeff_zero_affine]
lemma totalDegree_affine_le (i : τ) :
    (affine M b i).totalDegree ≤ 1 := by
  refine totalDegree_le_iff.mpr fun m hm => ?_
  rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩ <;> simp
lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p
end affine
lemma totalDegree_monoEval_le {f : τ → MvPolynomial σ R}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : τ →₀ ℕ) :
    (monoEval m f).totalDegree ≤ m.degree * d := by
  rw [← bind₁_monomial_one]
  exact (totalDegree_bind₁_le hf _).trans
    (Nat.mul_le_mul_right d (totalDegree_monomial_le _ _))
lemma totalDegree_le_iff_Mon {p : MvPolynomial σ R} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m ∈ Set.range (@Mon.val σ d) := by
  rw [totalDegree_le_iff]
  constructor
  · exact fun h m hm => ⟨⟨m, h m hm⟩, rfl⟩
  · intro h m hm
    obtain ⟨j, rfl⟩ := h m hm
    exact j.le
section affMat
variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)
lemma totalDegree_monoEval_affine_le (m : τ →₀ ℕ) :
    (monoEval m (affine M b)).totalDegree ≤ m.degree := by
  simpa using totalDegree_monoEval_le (totalDegree_affine_le M b) m
lemma closedOn_affine :
    ClosedOn (@Mon.val τ d) (@Mon.val σ d) (affine M b) :=
  fun m => totalDegree_le_iff_Mon.mp ((totalDegree_monoEval_affine_le M b m.val).trans m.le)
lemma affMat_apply (m : Mon τ d) (n : Mon σ d) :
    affMat d M b m n = coeff n.val (monoEval m.val (affine M b)) :=
  rfl
@[simp] lemma affMat_one [DecidableEq σ] :
    affMat d (1 : Matrix σ σ R) 0 = 1 := by
  rw [affMat, affine_one, subMat_X _ Mon.val_injective]
lemma affMat_mul [Fintype υ] (N : Matrix σ υ R) (c : σ → R) :
    affMat d M b * affMat d N c = affMat d (M * N) (M *ᵥ c + b) := by
  unfold affMat
  rw [subMat_mul_of_closed Mon.val_injective (closedOn_affine d M b)]
  simp_rw [bind₁_affine_affine]
lemma affMat_mul_linear [Fintype υ] (N : Matrix σ υ R) :
    affMat d (M * N) 0 = affMat d M 0 * affMat d N 0 := by
  simp [affMat_mul]
lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]
lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp
lemma map_affMat_apply {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (m : Mon τ d) (n : Mon σ d) :
    φ (affMat d M b m n) = affMat d (M.map φ) (φ ∘ b) m n :=
  congrFun (congrFun (map_affMat d M b (φ : R →+* S)) m) n
lemma affMat_diagonal [DecidableEq σ] (a : σ → R) :
    affMat d (Matrix.diagonal a) 0 = Matrix.diagonal (evalVec d a) := by
  ext m n
  simp [affMat_apply, monoEval_affine_diagonal, coeff_monomial, Matrix.diagonal_apply,
    evalVec_eq, Mon.val_injective.eq_iff]
lemma affMat_mulVec_evalVec (x : σ → R) :
    affMat d M b *ᵥ evalVec d x = evalVec d (M *ᵥ x + b) := by
  have h := subMat_mulVec_monoEval Mon.val_injective (closedOn_affine d M b) x
  simp_rw [eval_affine] at h
  exact h
lemma affMat_mulVec_evalVec_linear (x : σ → R) :
    affMat d M 0 *ᵥ evalVec d x = evalVec d (M *ᵥ x) := by
  rw [affMat_mulVec_evalVec, add_zero]
lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m
variable {d} [Finite τ]
lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm
lemma bind₁_affine_fromCoeffs (c : Mon τ d → R) :
    bind₁ (affine M b) (fromCoeffs c) = fromCoeffs (c ᵥ* affMat d M b) := by
  apply coeffVec_ext ((totalDegree_bind₁_affine_le M b _).trans (totalDegree_fromCoeffs c))
    (totalDegree_fromCoeffs _)
  rw [coeffVec_bind₁_affine M b (totalDegree_fromCoeffs c),
    coeffVec_fromCoeffs, coeffVec_fromCoeffs]
end affMat
section Weight
lemma mem_support_monoEval_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i, ∀ n ∈ (f i).support, r (Finsupp.single i 1) n)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m f).support) :
    r m n := by
  rw [← bind₁_monomial_one] at h
  obtain ⟨k, hk, hk'⟩ := mem_support_bind₁_rel r h0 hadd hf h
  rwa [← eq_of_mem_support_monomial hk]
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma mem_support_monoEval_affine_rel
    (r : (τ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    (hM : ∀ i j, M i j ≠ 0 → r (Finsupp.single i 1) (Finsupp.single j 1))
    (hb : ∀ i, b i ≠ 0 → r (Finsupp.single i 1) 0)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ} (h : n ∈ (monoEval m (affine M b)).support) :
    r m n := by
  refine mem_support_monoEval_rel r h0 hadd (fun i k hk => ?_) h
  rcases (mem_support_affine ..).mp hk with ⟨j, rfl, hj⟩|⟨rfl, h⟩
  · exact hM i j hj
  · exact hb i h
variable {W : Type*} [AddCommMonoid W] (w : τ → W) (v : σ → W)
lemma weight_eq_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n = Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n = Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact congrArg₂ (· + ·) h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_eq_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j = w i)
    (hb : ∀ i, b i ≠ 0 → 0 = w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val = Finsupp.weight w m.val :=
  weight_eq_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
variable [Preorder W] [IsOrderedAddMonoid W]
lemma weight_le_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≤ Finsupp.weight w m :=
  mem_support_monoEval_affine_rel (fun m n => Finsupp.weight v n ≤ Finsupp.weight w m)
    (by simp) (fun h h' => by rw [map_add, map_add]; exact add_le_add h h')
    (fun i j h => by simpa [Finsupp.weight_single] using hM i j h)
    (fun i h => by simpa [Finsupp.weight_single] using hb i h) h
lemma weight_le_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≤ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≤ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≤ Finsupp.weight w m.val :=
  weight_le_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma weight_ge_of_mem_support_monoEval_affine
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : τ →₀ ℕ} {n : σ →₀ ℕ}
    (h : n ∈ (monoEval m (affine M b)).support) :
    Finsupp.weight v n ≥ Finsupp.weight w m :=
  weight_le_of_mem_support_monoEval_affine (W := Wᵒᵈ) w v hM hb h
lemma weight_ge_of_affMat
    (hM : ∀ i j, M i j ≠ 0 → v j ≥ w i)
    (hb : ∀ i, b i ≠ 0 → 0 ≥ w i)
    {m : Mon τ d} {n : Mon σ d} (h : affMat d M b m n ≠ 0) :
    Finsupp.weight v n.val ≥ Finsupp.weight w m.val :=
  weight_ge_of_mem_support_monoEval_affine w v hM hb (mem_support_iff.mpr h)
lemma degree_le_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M b m n ≠ 0) : n.val.degree ≤ m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_le_of_affMat _ _ (by simp) (by simp) h
lemma degree_eq_of_affMat {m : Mon τ d} {n : Mon σ d}
    (h : affMat d M 0 m n ≠ 0) : n.val.degree = m.val.degree := by
  simp only [Finsupp.degree_eq_weight_one]
  exact weight_eq_of_affMat _ _ (by simp) (by simp) h
end Weight
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open Matrix PolyAction
variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)
public def sym : AGL ι R →* GL (Mon ι d) R :=
  MonoidHom.toHomUnits {
    toFun := fun g => affMat d g.lin.val g.offset
    map_one' := affMat_one d
    map_mul' := fun g h => (affMat_mul d g.lin.val g.offset h.lin.val h.offset).symm
  }
lemma val_sym (g : AGL ι R) :
    (sym d g).val = affMat d g.lin.val g.offset := rfl
lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)
lemma map_val_sym (φ : R →+* S) (g : AGL ι R) :
    (sym d g).val.map φ = (sym d (map φ g)).val :=
  map_affMat d g.lin.val g.offset φ
lemma sym_mulVec_evalVec (g : AGL ι R) (x : ι → R) :
    (sym d g).val *ᵥ evalVec d x = evalVec d (g.act x) :=
  affMat_mulVec_evalVec d g.lin.val g.offset x
open MvPolynomial (aeval X)
variable (ι) in
public def symPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.lin i j)) (fun i => X (.offset i))
lemma aeval_symPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symPoly ι d m n) = (sym d g).val m n := by
  simp only [symPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symPoly (g : AGL ι R) :
    (symPoly ι d).map (aeval g.coord) = (sym d g).val :=
  Matrix.ext (aeval_symPoly d g)
variable (ι) in
public def symInvPoly (d : ℕ) : Matrix (Mon ι d) (Mon ι d) (MvPolynomial (Coord ι) ℤ) :=
  affMat d (.of fun i j => X (.linInv i j)) (fun i => X (.offsetInv i))
lemma aeval_symInvPoly (g : AGL ι R) (m n : Mon ι d) :
    aeval g.coord (symInvPoly ι d m n) = (sym d g⁻¹).val m n := by
  simp only [symInvPoly, map_affMat_apply, val_sym]
  congr 1 <;> ext <;> simp
lemma map_symInvPoly (g : AGL ι R) :
    (symInvPoly ι d).map (aeval g.coord) = (sym d g⁻¹).val :=
  Matrix.ext (aeval_symInvPoly d g)
end OAI.NumberTheory.Transcendence.AGL
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Rep ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix Groups PolyAction
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
public def rep : AGL ι R →* GL (Mon ι d) R :=
  glDual.comp (AGL.sym d)
public def lin : GL ι R →* GL (Mon ι d) R :=
  (rep d).comp AGL.linear
public def rho : GL ι R →* GL (Mon (ι × ι) d) R :=
  (lin d).comp (glCopies ι)
lemma lin_eq (g : GL ι R) : lin d g = rep d (AGL.linear g) := rfl
lemma rho_eq (g : GL ι R) : rho d g = lin d (glCopies ι g) := rfl
lemma val_rep (g : AGL ι R) :
    (rep d g).val = (AGL.sym d g⁻¹).valᵀ := by
  rw [map_inv]; rfl
lemma val_lin (g : GL ι R) :
    (lin d g).val = (affMat d g⁻¹.val 0)ᵀ := by
  rw [lin_eq, val_rep, ← map_inv]
  rfl
lemma val_rho (g : GL ι R) :
    (rho d g).val = (affMat d (glCopies ι g⁻¹).val 0)ᵀ := by
  rw [rho_eq, val_lin, map_inv]
lemma map_rep (σ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map σ (rep d g) = rep d (AGL.map σ g) := by
  simp only [rep, MonoidHom.comp_apply, map_glDual, AGL.map_sym]
lemma map_lin (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (lin d g) = lin d (GeneralLinearGroup.map σ g) := by
  rw [lin_eq, lin_eq, map_rep, AGL.map_linear]
lemma map_rho (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (rho d g) = rho d (GeneralLinearGroup.map σ g) := by
  rw [rho_eq, rho_eq, map_lin, map_glCopies]
omit [Fintype ι] in
lemma evalVec_zero :
    evalVec d (0 : ι → R) = Pi.single 0 1 := by
  funext m
  by_cases h : m = 0
  · simp [h]
  have hm : m.val.degree ≠ 0 := fun e => h (Mon.ext ((Finsupp.degree_eq_zero_iff _).mp e))
  rw [Pi.single_apply, if_neg h]
  simpa only [zero_smul, zero_pow hm, zero_mul] using evalVec_smul (0 : R) 0 m
lemma rep_read (g : AGL ι R) :
    (rep d g).val 0 = evalVec d g⁻¹.offset := by
  rw [val_rep]
  have h := AGL.sym_mulVec_evalVec d g⁻¹ 0
  rw [evalVec_zero, mulVec_single_one, AGL.act_zero] at h
  exact h
lemma rep_shift_read (x : ι → R) :
    (rep d (AGL.shift (-x))).val 0 = evalVec d x := by
  rw [rep_read, AGL.shift_neg, inv_inv, AGL.offset_shift]
lemma lin_reader (g : GL ι R) (v : Mon ι d → R) :
    ((lin d g).val *ᵥ v) 0 = v 0 := by
  change (rep d (AGL.linear g)).val 0 ⬝ᵥ v = _
  rw [rep_read, ← map_inv, AGL.offset_linear, evalVec_zero, single_dotProduct, one_mul]
open MvPolynomial (bind₁)
lemma rep_mulVec_coeffVec (g : AGL ι R) {p : MvPolynomial ι R}
    (hp : p.totalDegree ≤ d) :
    (rep d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine g⁻¹.lin.val g⁻¹.offset) p) := by
  rw [val_rep, AGL.val_sym, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]
lemma rho_mulVec_coeffVec (g : GL ι R) {p : MvPolynomial (ι × ι) R}
    (hp : p.totalDegree ≤ d) :
    (rho d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine (glCopies ι g⁻¹).val 0) p) := by
  rw [val_rho, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Lower ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith MixedTate.Kalman Matrix
open Real (exp)
variable {b : Type} [Fintype b]
public structure Admissible (s : ℕ) (K : IntermediateField ℚ ℂ)
    (B : ℝ) (f : b → qbar) (e : b → ℤ) : Prop where
  dim_le : Fintype.card b ^ 2 ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : b) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : b) : ‖e i‖ ≤ 2 ^ s
variable [DecidableEq b]
public def reading (P : GL b ℂ) (f : b → qbar) (e : b → ℤ) : ℂ :=
  (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))
public def Lower (s : ℕ) (K : IntermediateField ℚ ℂ) (P : GL b ℂ) (B : ℝ) : Prop :=
  ∀ f e, Admissible s K B f e → reading P f e ≠ 0 →
    exp (-(precision s * B)) < ‖reading P f e‖
variable {s : ℕ} {K : IntermediateField ℚ ℂ}
variable {P : GL b ℂ} {B : ℝ} {f : b → qbar} {e : b → ℤ}
theorem admissible_of_test {p : Nat.Primes} {v : b → ℤ}
    (t : Test s p K P B f e v) : Admissible s K B f e :=
  { t with }
omit [DecidableEq b] in
theorem Admissible.mono (a : Admissible s K B f e)
    {B' : ℝ} (h : B ≤ B') : Admissible s K B' f e :=
  { a with
    height_ge := a.height_ge.trans h
    height_le := a.height_le.trans h }
theorem lower_of_ne
    (ne : ∀ B' ≥ B, ∀ f e, Admissible s K B' f e →
      ‖reading P f e‖ ≠ exp (-(precision s * B'))) :
    Lower s K P B := by
  intro f e a h
  by_contra! hle
  have hx : 0 < ‖reading P f e‖ := norm_pos_iff.mpr h
  have hp : 0 < precision s := by rw [precision_def]; positivity
  let B' := -Real.log ‖reading P f e‖ / precision s
  have hb : B ≤ B' := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    simpa only [neg_neg] using neg_le_neg ((Real.log_le_iff_le_exp hx).mpr hle)
  apply ne B' hb f e (a.mono hb)
  rw [mul_comm]
  unfold B'
  rw [div_mul_cancel₀ _ hp.ne', neg_neg, Real.exp_log hx]
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Drive ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Drive MixedTate.Kalman
public def DRigid : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι),
    V.Ready False → Continuous V.gal →
    ∀ (d : ℕ) (p : Nat.Primes),
      ∀ᶠ s in Filter.atTop, ∀ᶠ B in Filter.atTop,
        Rigid s p K (rho d V.P) ((rho d).comp (V.galMod (level s p))) B
public def DAmp : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι)
    (Q : Prop), V.Ready Q → Continuous V.gal →
    ∃ c : ℕ, ∀ d s : ℕ, (d+2)^c ≤ s →
      ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧
      ∀ B ≥ B₀, ∀ (L : IntermediateField ℚ ℂ) [NumberField L],
        K ≤ L → Lower s L (rho d V.P) B
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox
public structure Config where
  s : ℕ
  k : ℕ
  n : ℕ
  ℓ : ℝ
namespace Config
variable (c : Config)
public structure Valid (B : Type) [Fintype B] : Prop where
  b_pos : 0 < Fintype.card B
  b_le : Fintype.card B ≤ c.s
  k_ge : exp ((c.s:ℝ)^1000) ≤ c.k
  n_ge : exp ((c.s:ℝ)^250) ≤ c.n
  n_le : (c.n:ℝ) ≤ exp c.ℓ
  ell_ge : (c.k:ℝ) ^ (Fintype.card B + 10) ≤ c.ℓ
public def D (B : Type) [Fintype B] : ℕ :=
  200 * Fintype.card B * c.k
public def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ
public def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H
public def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))
public def mass : ℝ := exp (- ((c.s:ℝ)^2))
public def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)
public def frameBound : ℝ := (c.s:ℝ)^200
public def tiny : ℝ := exp (- ((c.s:ℝ)^250))
public def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)
end Config
public abbrev Joint (B : Type) [Fintype B] (c : Config) :=
  Mon (B ⊕ B ⊕ B) (c.D B)
public abbrev Sample (B : Type) [Fintype B] (c : Config) :=
  B → Fin (c.D B)
public structure World (B : Type) [Fintype B] [DecidableEq B] (c : Config) (J : Type) where
  P : Bool → GL B ℂ
  r : B
  handle : Bool → J → GL B (ZMod c.n)
  Param : Type
  move : Bool → B → Matrix (J × Joint B c) (J × Joint B c) (MvPolynomial Param qbar)
  H : ℝ
public structure Samples (B : Type) [Fintype B] (c : Config) where
  label : Sample B c → B → ZMod c.n
  Param : Type
  η : Sample B c → B → MvPolynomial Param qbar
variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}
public def World.atPlace (w : World B c J) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : w.Param → K) (v : Bool) (a : B) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  (w.move v a).map (MvPolynomial.eval₂Hom σ u)
public def Samples.atPlace (z : Samples B c) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : z.Param → K) (s : Sample B c) (i : B) : K :=
  MvPolynomial.eval₂Hom σ u (z.η s i)
public def UnitBound {ι K : Type} [Norm K] (u : ι → K) : Prop :=
  ∀ i, ‖u i‖ ≤ 1
public abbrev refHom : qbar →+* ℂ := qbar.val.toRingHom
public def conjHom (g : GQ) : qbar →+* ℂ :=
  refHom.comp g.toRingEquiv.toRingHom
public def GLBound {K : Type} [CommRing K] [Norm K] (r : ℝ) (g : GL B K) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ exp r) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ exp r)
public abbrev glCast (K : Type) [CommRing K] : GL B ℤ →* GL B K :=
  GeneralLinearGroup.map (Int.castRingHom K)
public def reduce (n : ℕ) (v : B → ℤ) : B → ZMod n :=
  fun i => (v i : ZMod n)
public def frac (n : ℕ) (v : B → ℤ) : B → ℂ :=
  fun i => (v i : ℂ) / n
public def registerMat (c : Config) {K : Type} [CommRing K] (T : Matrix B B K) :
    Matrix (Joint B c) (Joint B c) K :=
  affMat (c.D B) (Matrix.fromBlocks T 0 0 1) 0
public def World.action (w : World B c J) (v : Bool) (T : GL B ℤ) : GL B ℂ :=
  w.P (!v) * glCast ℂ T * (w.P v)⁻¹
public def Config.moveRank (c : Config) (B : Type) [Fintype B] [DecidableEq B]
    (J : Type) [Fintype J] : ℝ :=
  c.rankRatio * Fintype.card (J × Joint B c)
public def World.ideal [DecidableEq J] (w : World B c J) (v : Bool) (T : GL B ℤ) (p : Equiv.Perm J) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j => if i.1 = p j.1 then
    registerMat c (w.action v T).val i.2 j.2 else 0
public def reads (r : B) (T : B → GL B ℤ) : Matrix B B ℂ :=
  .of fun a i => ((T a).val r i : ℂ)
public def World.Good [DecidableEq J] [Fintype J] (w : World B c J) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J) (u : w.Param → ℂ),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))
public def SumPoint (P : GL B ℂ) (n : ℕ) (η : B → ℂ) (x : B → ℤ) : B → ℂ :=
  (P⁻¹).val *ᵥ η + frac n x
public def Samples.Good (z : Samples B c) (P : GL B ℂ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : Matrix B B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.s) ∧
    MatSmall c.ℓ M ∧
    (∀ s i, (M *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-c.ℓ) ≤ ‖grid i j - grid i j'‖)
public def World.fromFrames (w : World B c J) (v : Bool)
    (F : Bool → J → GL B ℤ) (U : Matrix J J ℂ) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j =>
    U i.1 j.1 * registerMat c (w.action v (F (!v) i.1 * (F v j.1)⁻¹)).val i.2 j.2
public def World.Localizes [Fintype J] (w : World B c J) : Prop :=
  ∀ u, UnitBound u → ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound c.frameBound (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-c.stepPrec w.H) (w.atPlace refHom u v a)
        (w.fromFrames v F U)
public def HandleMatch (w w' : World B c J) (g : GL B (ZMod c.n))
    (p : Bool → Equiv.Perm J) : Prop :=
  ∃ g' h : GL B (ZMod c.n),
    (∀ i, w'.handle false (p false i) * h = g * w.handle false i) ∧
    (∀ i, w'.handle true (p true i) * h = g' * w.handle true i) ∧
    ∀ x : B → ZMod c.n, (g'.val *ᵥ x) w'.r = x w.r
public def reindexed {K : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (A : Matrix (J × Joint B c) (J × Joint B c) K) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  Matrix.of fun i j => A (p (!v) i.1, i.2) (p v j.1, j.2)
public def World.Remarks (w : World B c J) (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∃ p : Bool → Equiv.Perm J,
    HandleMatch w w g p ∧
    ∀ u, UnitBound u → ∃ u', UnitBound u' ∧
      ∀ v a, w.atPlace (conjHom σ) u v a =
        reindexed p v (w.atPlace refHom u' v a)
public def Terminal (z : Samples B c) (P : GL B ℂ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u →
    ∃ (x : Sample B c → B → ℤ) (f : B → ℂ) (values : Finset ℂ),
      (∀ s, reduce c.n (x s) = g.val *ᵥ z.label s) ∧
      (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.frameBound) ∧
      f ≠ 0 ∧ (values.card : ℝ) ≤ c.planeCount ∧
      ∀ s, f ⬝ᵥ SumPoint P c.n (z.atPlace (conjHom σ) u s) (x s) ∈ values
public def Tiny (z z' : Samples B c) (P : GL B ℂ) (H : ℝ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u → ∃ (u' : z'.Param → ℂ) (d : Sample B c → B → ℤ),
    (∀ s, g.val *ᵥ z.label s + reduce c.n (d s) = z'.label s) ∧
    (∀ s i, ‖frac c.n (d s) i‖ ≤ c.tiny) ∧
    ∀ s i,
      ‖z'.atPlace refHom u' s i -
        (z.atPlace (conjHom σ) u s i - (P.val *ᵥ frac c.n (d s)) i)‖ ≤
        exp (-c.stepPrec H)
section
variable {K : Type} [NormedField K]
open scoped Kronecker
public def MoveBridge [DecidableEq J] [Fintype J] (w w' : World B c J) (σ τ : qbar →+* K)
    (D : Bool → GL B K) (g : GL B (ZMod c.n)) : Prop :=
  (∀ v, GLBound c.ℓ (D v)) ∧
  (∀ x : B → K, ((D true).val *ᵥ x) w'.r = x w.r) ∧
  ∃ p : Bool → Equiv.Perm J, HandleMatch w w' g p ∧
    ∀ u, UnitBound u → ∃ u', ∀ v a,
      MatSmall (-c.stepPrec w.H)
        (((1 : Matrix J J K) ⊗ₖ registerMat c (D (!v)).val) *
            w.atPlace σ u v a -
          reindexed p v (w'.atPlace τ u' v a) *
            ((1 : Matrix J J K) ⊗ₖ registerMat c (D v).val))
public def SampleBridge (z z' : Samples B c) (σ τ : qbar →+* K)
    (D : GL B K) (g : GL B (ZMod c.n)) (H : ℝ) : Prop :=
  (∀ s, z'.label s = g.val *ᵥ z.label s) ∧
  ∀ u, UnitBound u → ∃ u', ∀ s i,
    ‖z'.atPlace τ u' s i - (D.val *ᵥ z.atPlace σ u s) i‖ ≤
      exp (-c.stepPrec H)
public def Bridge [DecidableEq J] [Fintype J] (w w' : World B c J) (z z' : Samples B c)
    (σ : qbar →+* K) : Prop :=
  ∃ (τ : qbar →+* K) (D : Bool → GL B K) (g : GL B (ZMod c.n)),
    MoveBridge w w' σ τ D g ∧ SampleBridge z z' σ τ (D false) g w.H
end
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open Arith
open MatrixApprox
variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}
public def Charge (H : ℝ) (Bound : Emb qbar → ℝ → Prop) : Prop :=
  ∃ h : Emb qbar → ℝ, Emb.light h ∧ (∀ v, 0 ≤ h v) ∧ Emb.mean qbar h ≤ H ∧
    ∀ v, Bound v (h v)
public structure World.Valid [Fintype J] (w : World B c J) : Prop where
  P_bound : ∀ v, GLBound c.s (w.P v)
  reader : ∀ x : B → ℂ, ((w.P true).val *ᵥ x) w.r = x w.r
  H_ge : c.goodPrec ≤ w.H
  height : Charge w.H fun v h =>
    ∀ u, UnitBound u → ∀ p a, MatSmall h (w.atPlace v.cHom u p a)
public def Samples.Valid (z : Samples B c) : Prop :=
  Charge c.ℓ fun v h =>
    ∀ u, UnitBound u → ∀ s i, ‖z.atPlace v.cHom u s i‖ ≤ exp h
variable [Fintype J] [DecidableEq J]
public def Collapse (w : World B c J) (z : Samples B c) : ℕ → Prop
  | 0 => w.Valid ∧ z.Valid ∧ w.Localizes ∧ Often c.mass fun σ =>
      ∃ g, w.Remarks σ g ∧ Terminal z (w.P false) σ g
  | d+1 => w.Valid ∧ z.Valid ∧ (
      (w.Localizes ∧ Often c.mass (fun σ =>
        ∃ g z', w.Remarks σ g ∧ Tiny z z' (w.P false) w.H σ g ∧ Collapse w z' d))
      ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (σ : qbar →+* ℂ_[p]), Often c.mass fun a =>
        ∃ w' z', Bridge w w' z z' (σ.comp a.toRingEquiv.toRingHom) ∧ Collapse w' z' d)
public def MobilePrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.Good → z.Good (w.P false) →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d
public def World.GoodAt (w : World B c J) (u : w.Param → ℂ) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))
public def World.LocalAt (w : World B c J) (u : w.Param → ℂ) (frame precision : ℝ) : Prop :=
  ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound frame (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-precision) (w.atPlace refHom u v a)
        (w.fromFrames v F U)
public def World.GoodAmp (w : World B c J) (F U : ℝ) : Prop :=
  ∃ u : w.Param → ℂ, w.GoodAt u ∧
    (∀ v a, MatSmall U (w.atPlace refHom u v a)) ∧
    w.LocalAt u F ((c.k:ℝ)^100 * U)
public def Samples.GoodAmp (z : Samples B c) (P : GL B ℂ) (F U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp (-100 * F)) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)
public structure Config.ValidAmp (c : Config) (F U : ℝ) : Prop where
  frame : (c.s:ℝ)^250 ≤ F
  level : exp (100 * F) ≤ c.n
  ample : c.goodPrec ≤ U
public def AmpPrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ F U, c.ValidAmp F U →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.GoodAmp F U → z.GoodAmp (w.P false) F U →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.World ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith Mobile MixedTate.Kalman Matrix
open Real (exp)
irreducible_def overhead (s : ℕ) (B : ℝ) : ℝ :=
  exp ((s:ℝ)^25000) * B
public abbrev cfg (s : ℕ) (p : Nat.Primes) (B : ℝ) : Config where
  s
  k := alphabet s
  n := level s p
  ℓ := overhead s B
lemma cfg_s (s p B) : (cfg s p B).s = s := rfl
lemma cfg_k (s p B) : (cfg s p B).k = alphabet s := rfl
lemma cfg_n (s p B) : (cfg s p B).n = level s p := rfl
lemma cfg_ell (s p B) : (cfg s p B).ℓ = overhead s B := rfl
irreducible_def hcap (s : ℕ) (B : ℝ) : ℝ :=
  precision s * B / exp ((s:ℝ)^90)
public structure WorldInputs {s p B}
    {K : IntermediateField ℚ ℂ}
    {b : Type} [Fintype b] [DecidableEq b]
    {J : Type} [Fintype J] [DecidableEq J]
    (w : World b (cfg s p B) J) (gal : GK K →* GL b (ZMod (level s p))) : Prop where
  card_le : (Fintype.card J : ℝ) ≤ exp (overhead s B)
  valid : w.Valid
  capped : w.H ≤ hcap s B
  localizes : w.Localizes
  remarks : ∀ σ : GK K, w.Remarks σ (gal σ)
public def WorldLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    WorldInputs w gal → w.Good → Obstacle s p K (w.P false) gal B
irreducible_def ampFrame (s : ℕ) : ℝ := (s:ℝ)^12000
public def ampU (s : ℕ) (B : ℝ) : ℝ := 2 * (precision s * B)
public def AmpLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (B : ℝ) (K : IntermediateField ℚ ℂ) [NumberField K]
    (b : Type) [Fintype b] [DecidableEq b]
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (w : World b (cfg s p B) J)
    (gal : GK K →* GL b (ZMod (level s p))),
    p.val ≤ s → Continuous gal →
    WorldInputs w gal → w.GoodAmp (ampFrame s) (ampU s B) →
    ∀ f e, Admissible s K B f e →
      ‖reading (w.P false) f e‖ ≠ exp (-(precision s * B))
end OAI.NumberTheory.Transcendence.LoopD
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Graph ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)
variable {B : Type} [Fintype B]
section Skew
variable {R S : Type*} [CommRing R] [CommRing S]
public def skew (f x y : B → R) : B → R :=
  (f ⬝ᵥ x) • y - (f ⬝ᵥ y) • x
theorem dotProduct_skew (f x y : B → R) : f ⬝ᵥ skew f x y = 0 := by
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mul_comm, sub_self]
theorem map_skew (σ : R →+* S) (f x y : B → R) :
    σ ∘ (skew f x y) = skew (σ ∘ f) (σ ∘ x) (σ ∘ y) := by
  funext i
  simp [skew, dotProduct]
theorem exists_skew_eq {K : Type*} [Field K] {f : B → K} (hf : f ≠ 0)
    {v : B → K} (hv : f ⬝ᵥ v = 0) : ∃ x y, skew f x y = v := by
  classical
  obtain ⟨i, hi : f i ≠ 0⟩ := Function.ne_iff.mp hf
  exact ⟨Pi.single i (f i)⁻¹, v, by simp [skew, hi, hv]⟩
end Skew
section Norm
variable {K : Type} [NormedField K] {r s : ℝ}
theorem norm_dot_le_exp {x y : B → K} (hx : ∀ i, ‖x i‖ ≤ exp r)
    (hy : ∀ i, ‖y i‖ ≤ exp s) :
    ‖x ⬝ᵥ y‖ ≤ exp (r + s + log (Fintype.card B)) :=
  norm_sum_le_exp fun i => norm_mul_le_exp (hx i) (hy i)
theorem norm_sub_le_exp {x y : K} (hx : ‖x‖ ≤ exp r) (hy : ‖y‖ ≤ exp s) :
    ‖x - y‖ ≤ exp (max r s + 1) :=
  sub_eq_add_neg x y ▸ norm_add_le_exp hx (by simpa only [norm_neg] using hy)
private theorem norm_mul_of_unit {x y : K} (hx : ‖x‖ ≤ exp r)
    (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ exp r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx
theorem norm_skew {f x y : B → K} (hf : ∀ i, ‖f i‖ ≤ exp r)
    (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp (r + log (Fintype.card B) + 1) := by
  have h {z : B → K} (hz : UnitBound z) :=
    norm_sum_le_exp fun i => norm_mul_of_unit (hf i) (hz i)
  simpa only [max_self] using!
    norm_sub_le_exp (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))
theorem norm_skew_ultra [IsUltrametricDist K] {f x y : B → K}
    (hf : ∀ i, ‖f i‖ ≤ exp r) (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp r := by
  have h {z : B → K} (hz : UnitBound z) : ‖f ⬝ᵥ z‖ ≤ exp r :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun i _ =>
      norm_mul_of_unit (hf i) (hz i)
  rw [skew, Pi.sub_apply, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg]
  exact max_le (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))
end Norm
variable {τ : Type} [Fintype τ]
public abbrev Labels (B : Type) [Fintype B] (c : Config) :=
  Sample B c → B → ZMod c.n
public def family (c : Config) (F : Matrix τ B qbar) (l : Labels B c) : Samples B c where
  label := l
  Param := τ ⊕ (Sample B c × Bool × B)
  η s := skew
    ((fun i => X (Sum.inl i)) ᵥ* F.map C)
    (fun i => X (Sum.inr (s, false, i))) (fun i => X (Sum.inr (s, true, i)))
variable {c : Config} {l : Labels B c}
section Formula
variable {F : Matrix τ B qbar} {K : Type} [Field K]
variable (σ : qbar →+* K)
@[simp] theorem family_label (F : Matrix τ B qbar) (l : Labels B c) :
    (family c F l).label = l := rfl
private theorem family_apply (u : (family c F l).Param → K) (s : Sample B c) :
    (family c F l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* F.map σ)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change τ ⊕ (Sample B c × Bool × B) → K at u
  change eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
theorem family_dot (hF : F ≠ 0) (u : (family c F l).Param → K) :
    ∃ t : τ → K, t ᵥ* F.map σ ≠ 0 ∧ ∀ s,
      (t ᵥ* F.map σ) ⬝ᵥ ((family c F l).atPlace σ u s) = 0 := by
  classical
  simp only [family_apply]
  by_cases h : (fun i => u (Sum.inl i)) ᵥ* F.map σ ≠ 0
  · exact ⟨_, h, fun s => dotProduct_skew ..⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, F i j ≠ 0 := by
    by_contra! h0
    exact hF (Matrix.ext h0)
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · rw [single_vecMul, one_smul]
    exact Function.ne_iff.mpr ⟨j, (map_ne_zero σ).mpr hij⟩
  · simp [not_ne_iff.mp h, skew]
theorem family_surj (l : Labels B c)
    {t : τ → K} (ht : t ᵥ* F.map σ ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (t ᵥ* F.map σ) ⬝ᵥ v s = 0) :
    ∃ u, (family c F l).atPlace σ u = v := by
  choose x y h using fun s => exists_skew_eq ht (hv s)
  use Sum.elim t (fun i => cond i.2.1 (y i.1 i.2.2) (x i.1 i.2.2))
  funext s
  erw [family_apply]
  exact h s
end Formula
section Size
variable {F : Matrix τ B qbar} {K : Type} [NormedField K]
variable (σ : qbar →+* K)
variable {u : (family c F l).Param → K} {r : ℝ}
theorem family_bound (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤
      exp (r + log (Fintype.card τ) + log (Fintype.card B) + 1) := by
  rw [family_apply]
  refine norm_skew ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact norm_sum_le_exp fun j => norm_mul_of_unit (hF _ _) (hu _)
theorem family_bound_ultra [IsUltrametricDist K]
    (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤ exp r := by
  rw [family_apply]
  refine norm_skew_ultra ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun j _ =>
    norm_mul_of_unit (hF _ _) (hu _)
end Size
public abbrev graph (c : Config) (f : B → qbar) : Labels B c → Samples B c :=
  family c (replicateRow Unit f)
variable {f : B → qbar}
section Graph
variable {K : Type} [Field K]
variable (σ : qbar →+* K)
theorem graph_dot (u : (graph c f l).Param → K) (s : Sample B c) :
    (σ ∘ f) ⬝ᵥ (graph c f l).atPlace σ u s = 0 := by
  rw [family_apply, show
      (fun i => u (Sum.inl i)) ᵥ* (replicateRow Unit f).map σ =
        u (Sum.inl ()) • (σ ∘ f)
      by ext; simp [vecMul, dotProduct]]
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  ring
omit [Fintype B] in
theorem postcomp_ne_zero (hf : f ≠ 0) : σ ∘ f ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩
theorem graph_surj (l : Labels B c) (hf : f ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (σ ∘ f) ⬝ᵥ v s = 0) :
    ∃ u, (graph c f l).atPlace σ u = v := by
  have e : (1 : Unit → K) ᵥ* (replicateRow Unit f).map σ = σ ∘ f := by
    ext; simp [vecMul, dotProduct]
  refine family_surj (t := 1) σ l ?_ ?_
  · exact e ▸ postcomp_ne_zero σ hf
  · exact e ▸ hv
end Graph
section Projection
variable {K : Type} [NormedField K] {g : B → K}
theorem correct (w : B → K) {i : B} (hi : g i ≠ 0) :
    ∃ v, g ⬝ᵥ v = 0 ∧ (∀ j, j ≠ i → v j = w j) ∧
      ∀ j, ‖v j - w j‖ ≤ ‖(g ⬝ᵥ w) / g i‖ := by
  classical
  refine ⟨w - Pi.single i ((g ⬝ᵥ w) / g i), ?_, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_single, mul_div_cancel₀ _ hi, sub_self]
  · intro j h
    simp [h]
  · intro j
    by_cases h : j = i <;> simp [h]
    positivity
end Projection
variable [DecidableEq B]
theorem P_sumPoint (P : GL B ℂ) (n : ℕ) (z : B → ℂ) (x : B → ℤ) :
    P.val *ᵥ SumPoint P n z x = z + P.val *ᵥ frac n x := by
  rw [SumPoint, mulVec_add, mulVec_mulVec, Units.mul_inv, one_mulVec]
private theorem reflection {f : B → ℂ} (hf : f ≠ 0) :
    ∃ (i : B) (T : GL B ℂ), GLBound 0 T ∧
      ∀ v, f ⬝ᵥ v = (-f i) * (T.val *ᵥ v) i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hf
  have : Nonempty B := ⟨k⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖f i‖) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_implies] at hi
  have hpos : 0 < ‖f i‖ := (norm_pos_iff.mpr (show f k ≠ 0 from hk)).trans_le (hi k)
  have hn := norm_pos_iff.mp hpos
  let g := (-f i)⁻¹ • f
  have he : g i = -1 := by simp [g, hn]
  let T := updateRow 1 i g
  have ht (x) : T *ᵥ x = x + Pi.single i (g ⬝ᵥ x - x i) := by
    unfold T
    rw [updateRow_mulVec, one_mulVec]
    ext j
    by_cases h : j = i <;> simp [h]
  have ht2 : T * T = 1 := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec, one_mulVec]
    unfold T at ht ⊢
    rw [updateRow_mulVec, one_mulVec, ht, dotProduct_add, dotProduct_single, he]
    ext j
    by_cases h : j = i <;> simp [h]
  have hb : MatSmall 0 T := by
    intro j k
    unfold T
    rw [Real.exp_zero]
    rcases eq_or_ne j i with rfl|h
    · rw [updateRow_self]
      simp only [g, Pi.smul_apply, smul_eq_mul, norm_div, norm_neg, ← div_eq_inv_mul]
      exact (div_le_one hpos).mpr (hi k)
    · rw [updateRow_ne h, Matrix.one_apply]
      split <;> simp
  refine ⟨i, ⟨T, T, ht2, ht2⟩, ⟨hb, hb⟩, fun v => ?_⟩
  change _ = (-f i) * (T i ⬝ᵥ v)
  unfold T g
  rw [updateRow_self, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ (neg_ne_zero.mpr hn)]
public def Samples.GridAligned (z : Samples B c) (P : GL B ℂ) (r U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp r) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)
theorem Samples.GridAligned.good {z : Samples B c} {P : GL B ℂ}
    (h : z.GridAligned P c.s c.ℓ) : z.Good P := by
  obtain ⟨u, x, M, g, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨u, x, M.val, g, h1, h2, h3, h4.1, h5, h6, h7⟩
theorem exists_good_graph {R r U : ℝ} {P : GL B ℂ}
    (hr : r ≤ R) (hR : 1 ≤ R) (hb : log (Fintype.card B) ≤ R)
    (hell : 10 * R ≤ c.ℓ)
    (hP : GLBound R P)
    (hf : f ≠ 0) (hfr : ∀ i, ‖refHom (f i)‖ ≤ exp R)
    (x : Fin (c.D B) → B → ℤ) (hx : ∀ j i, ‖frac c.n (x j) i‖ ≤ exp r)
    (hsep : ∀ j k, j ≠ k → exp (R - U) ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x j)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x k))‖) :
    ∃ l : Labels B c,
      (∀ s, ∃ j, l s = reduce c.n (x j)) ∧ (graph c f l).GridAligned P r U := by
  obtain ⟨i, T, hT, ht⟩ := reflection (postcomp_ne_zero refHom hf)
  let z j := P.val *ᵥ frac c.n (x j)
  let a j := (T.val *ᵥ z j) i
  let grid (s : Sample B c) (k : B) := a (s k)
  let v s := (T⁻¹).val *ᵥ grid s - z (s i)
  have hv (s) : (refHom ∘ f) ⬝ᵥ v s = 0 := by
    rw [ht]
    simp [v, mulVec_sub, grid, a]
  have hz j k : ‖z j k‖ ≤ exp (3 * R) :=
    (norm_dot_le_exp (hP.1 k) (hx j)).trans (Real.exp_le_exp.mpr (by linarith only [hr, hb]))
  have ha j : ‖a j‖ ≤ exp (4 * R) :=
    (norm_dot_le_exp (hT.1 i) (hz j)).trans (Real.exp_le_exp.mpr (by linarith only [hb]))
  let l (s : Sample B c) := reduce c.n (x (s i))
  obtain ⟨u, hu⟩ := graph_surj refHom l hf hv
  refine ⟨l, (fun s => ⟨s i, rfl⟩), u, (fun s => x (s i)), T * P, (fun _ => a),
    ?_, (fun _ => rfl), (fun s => hx (s i)), ?_, ?_, ?_, ?_⟩
  · intro s k
    rw [hu]
    have h : ‖((T⁻¹).val *ᵥ grid s) k‖ ≤ exp (5 * R) :=
      (norm_dot_le_exp (y := grid s) (hT.2 k) (fun i => ha _)).trans
        (Real.exp_le_exp.mpr (by linarith only [hb]))
    refine (norm_sub_le_exp h (hz _ _)).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left (by linarith only [hR])]
    linarith only [hR, hell]
  · constructor
    · exact (MatSmall.mul hT.1 hP.1).mono (by linarith only [hR, hb, hell])
    · rw [_root_.mul_inv_rev]
      exact (MatSmall.mul hP.2 hT.2).mono (by linarith only [hR, hb, hell])
  · intro s k
    rw [hu, Units.val_mul, ← mulVec_mulVec, P_sumPoint]
    change (T.val *ᵥ (v s + z (s i))) k = _
    simp [v, grid]
  · intro _ j
    exact (ha _).trans (Real.exp_le_exp.mpr (by linarith only [hR, hell]))
  · intro _ j k hj
    have h := hsep j k hj
    rw [ht, ht, ← mul_sub, norm_mul, norm_neg, sub_eq_add_neg R, Real.exp_add] at h
    exact le_of_mul_le_mul_left (h.trans
      (mul_le_mul_of_nonneg_right (hfr i) (norm_nonneg _))) (Real.exp_pos _)
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Machine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open PolyAction
public structure Layout extends Config where
  B : Type
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ
namespace Layout
public instance _mtInst_118 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.finB
public instance _mtInst_119 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype.{0} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.finJ
public instance _mtInst_120 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → DecidableEq.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.decB
public instance _mtInst_121 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → DecidableEq.{1} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.decJ
public instance _mtInst_122 : ∀ (self : OAI.NumberTheory.Transcendence.Mobile.Layout), Nonempty.{1} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.nonemptyJ
variable (e : Layout)
public instance : Nonempty e.B := Fintype.card_pos_iff.mp e.valid.b_pos
public instance : NeZero e.n := by
  have hn : 0 < (e.n : ℝ) := (Real.exp_pos _).trans_le e.valid.n_ge
  exact ⟨by exact_mod_cast hn.ne'⟩
public instance : Coe Layout Config := ⟨Layout.toConfig⟩
public abbrev Z := ZMod e.n
public abbrev SampleIdx := Sample e.B e
public abbrev Memory := e.B ⊕ e.B
public abbrev JointIdx := e.B ⊕ e.Memory
public abbrev deg := e.D e.B
public abbrev MonIdx := Mon e.JointIdx e.deg
public def carryRadius : ℤ := ⌈exp (5 * e.s : ℝ)⌉
public abbrev Carry := ↥(Finset.Icc (-e.carryRadius) e.carryRadius)
public abbrev Clock := Matrix e.B e.B e.Z
public structure Slot where
  tag : e.SampleIdx
  u : e.B → e.Z
  S : e.Clock
  guess : Bool → e.B → e.Carry
deriving DecidableEq
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {x y : e.Slot}, Eq.{1} x.tag y.tag → Eq.{1} x.u y.u → Eq.{1} x.S y.S → Eq.{1} x.guess y.guess → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2 _h3 _h4; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {x y : e.Slot}, Eq.{1} x y ↔ Eq.{1} x.tag y.tag ∧ Eq.{1} x.u y.u ∧ Eq.{1} x.S y.S ∧ Eq.{1} x.guess y.guess := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1, _h2, _h3⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext _h0 _h1 _h2 _h3⟩
public abbrev Guess := Bool → e.B → e.Carry
public def slotEquiv :
    e.Slot ≃ e.SampleIdx × (e.B → e.Z) × e.Clock × e.Guess where
  toFun s := (s.tag, s.u, s.S, s.guess)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
public instance : Fintype e.Slot := Fintype.ofEquiv _ e.slotEquiv.symm
public abbrev Sector := e.Slot × e.J
public abbrev Full := e.Sector × e.MonIdx
public structure Control (R : Type) where
  speed : Bool → e.B → e.Memory → R
  pen : Matrix e.B e.B R
public structure Machine (R : Type) where
  tagLabel : e.SampleIdx → e.B → e.Z
  handle : Bool → e.J → GL e.B e.Z
  r : e.B
  η : e.SampleIdx → e.B → R
  move : Bool → e.B → Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
  ctl : e.Control R
public inductive Inst
  | step (src : Bool) (a : e.B)
  | scan (phase : Bool) (a : e.B)
  | pulse (reverse : Bool)
  | write
variable {e} {R : Type}
@[simp]
public def Inst.src : e.Inst → Bool
  | .step v _ => v
  | .scan .. => true
  | .pulse .. => false
  | .write => false
@[simp]
public def Inst.dst : e.Inst → Bool
  | .step v _ => !v
  | .scan .. => true
  | .pulse .. => false
  | .write => false
public def scanList (phase : Bool) (a : e.B) : List e.Inst :=
  [.step true a, .scan phase a, .step false a]
variable (e)
public def sweepList (phase : Bool) : List e.Inst :=
  (Finset.univ : Finset e.B).toList.flatMap (scanList phase)
public def recipe : List e.Inst :=
  [.write, .pulse true] ++ e.sweepList true ++
  [.pulse false] ++ e.sweepList false ++ [.write]
variable {e}
public def signed {X : Type*} [Neg X] (b : Bool) (x : X) : X :=
  if b then -x else x
namespace Machine
variable (m : e.Machine R)
public def position (v : Bool) (i : e.Sector) : e.B → e.Z :=
  (m.handle v i.2).val *ᵥ i.1.u
public def pulseFn (b : Bool) (i : e.Sector) : e.Sector :=
  let g := (m.handle false i.2)⁻¹.val
  let x := m.tagLabel i.1.tag
  ({ i.1 with
     u := i.1.u + signed b (g *ᵥ x)
     S := i.1.S + signed b g }, i.2)
public def pulsePerm (b : Bool) : Equiv.Perm e.Sector where
  toFun := m.pulseFn b
  invFun := m.pulseFn (!b)
  left_inv i := by cases b <;> simp [pulseFn, signed]
  right_inv i := by cases b <;> simp [pulseFn, signed]
end Machine
public def routed {S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0
public def copied {S I V U : Type} [DecidableEq S] [Zero R]
    (A : Matrix (I × V) (I × U) R) : Matrix ((S × I) × V) ((S × I) × U) R :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then A (i.1.2, i.2) (j.1.2, j.2) else 0
variable [CommRing R]
public def shiftMat (b : e.B → R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg 1 (Sum.elim b 0)
public def readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 0 M 1) (Sum.elim 0 b)
public def writeMat (P : Matrix e.B e.B R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 (Matrix.fromCols 0 P) 0 1) 0
namespace Machine
variable (m : e.Machine R)
public def scanM (b : Bool) (a : e.B) : Matrix e.Memory e.B R :=
  Matrix.of fun i j => if j = m.r then m.ctl.speed b a i * e.n else 0
public def scanCarry (b : Bool) (a : e.B) (s : e.Sector) : R :=
  (m.position true s m.r).val - (e.n : R) * (s.1.guess b a).val
public def scanMat (b : Bool) (a : e.B) (s : e.Sector) : Matrix e.MonIdx e.MonIdx R :=
  readMat (m.scanM b a) (m.scanCarry b a s • m.ctl.speed b a)
public def op : e.Inst → Matrix e.Full e.Full R
  | .step v a => copied (m.move v a)
  | .scan b a => routed 1 (m.scanMat b a)
  | .pulse b => routed (m.pulsePerm b) fun s => shiftMat (signed b (m.η s.1.tag))
  | .write => routed 1 fun _ => writeMat m.ctl.pen
public def run (li : List e.Inst) : Matrix e.Full e.Full R :=
  (li.map m.op).prod
public def full : Matrix e.Full e.Full R := m.run e.recipe
end Machine
variable (e)
public abbrev WorldData := World e.B e e.J
public abbrev SampleData := Samples e.B e
variable {e}
public def load (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* R)
    (u : w.Param → R) (v : z.Param → R) (ctl : e.Control R) : e.Machine R where
  tagLabel := z.label
  handle := w.handle
  r := w.r
  η := z.atPlace σ v
  move := w.atPlace σ u
  ctl := ctl
section
variable (w : e.WorldData) (z : e.SampleData)
public inductive Param where
  | move (a : w.Param)
  | sample (a : z.Param)
  | speed (b : Bool) (a : e.B) (i : e.Memory)
  | pen (i j : e.B)
public def family (σ : qbar →+* R) (t : Param w z → R) : e.Machine R :=
  load w z σ (fun a => t (.move a)) (fun a => t (.sample a))
    ⟨fun b a i => t (.speed b a i), Matrix.of fun i j => t (.pen i j)⟩
public def polyMachine : e.Machine (MvPolynomial (Param w z) qbar) :=
  family w z MvPolynomial.C MvPolynomial.X
end
@[simp] lemma signed_false {X : Type*} [Neg X] (x : X) : signed false x = x := rfl
@[simp] lemma signed_true {X : Type*} [Neg X] (x : X) : signed true x = -x := rfl
lemma signed_add {X : Type*} [AddCommGroup X] (b) (x y : X) :
    signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [add_comm]
lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]
namespace Machine
section
omit [CommRing R]
variable (m : e.Machine R) (b : Bool) (i : e.Sector)
@[simp] lemma pulsePerm_tag : (m.pulsePerm b i).1.tag = i.1.tag := rfl
@[simp] lemma pulsePerm_guess : (m.pulsePerm b i).1.guess = i.1.guess := rfl
@[simp] lemma pulsePerm_j : (m.pulsePerm b i).2 = i.2 := rfl
lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl
@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]
lemma pulsePerm_symm : (m.pulsePerm b).symm = m.pulsePerm (!b) := by
  ext j : 1
  rfl
lemma pulsePerm_cancel : m.pulsePerm true (m.pulsePerm false i) = i :=
  (m.pulsePerm false).symm_apply_apply i
end
variable (m : e.Machine R)
@[simp] lemma run_nil : m.run [] = 1 := rfl
lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl
lemma run_append (l l' : List e.Inst) : m.run (l ++ l') = m.run l * m.run l' := by
  simp [run]
end Machine
public inductive Walk : Bool → Bool → List e.Inst → Prop
  | nil (v : Bool) : Walk v v []
  | cons {v : Bool} {l : List e.Inst} (a : e.Inst) (h : Walk v a.src l) :
      Walk v a.dst (a :: l)
lemma Walk.append {v w z : Bool} {l l' : List e.Inst}
    (h : Walk w z l) (h' : Walk v w l') : Walk v z (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact Walk.cons a ih
lemma walk_scanList (b : Bool) (i : e.B) : Walk false false (scanList b i) :=
  Walk.cons (.step true i) (Walk.cons (.scan b i) (Walk.cons (.step false i) (Walk.nil false)))
lemma walk_sweepList (b : Bool) : Walk false false (e.sweepList b) := by
  suffices ∀ l : List e.B, Walk false false (l.flatMap (scanList b)) from this _
  intro l
  induction l with
  | nil => exact Walk.nil _
  | cons i _ ih => exact (walk_scanList b i).append ih
lemma walk_recipe : Walk false false e.recipe := by
  unfold recipe
  refine Walk.append ?_ (Walk.cons .write (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList false)
  refine Walk.append ?_ (Walk.cons (.pulse false) (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList true)
  exact Walk.cons .write (Walk.cons (.pulse true) (Walk.nil false))
lemma sweepList_length (b : Bool) :
    (e.sweepList b).length = Fintype.card e.B * 3 := by
  have h (l : List e.B) : (l.flatMap (scanList b)).length = l.length * 3 := by
    induction l with
    | nil => rfl
    | cons a _ ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp [scanList, Nat.add_mul, Nat.add_comm]
  simp only [sweepList, h, Finset.length_toList, Finset.card_univ]
lemma recipe_length : e.recipe.length = 6 * Fintype.card e.B + 4 := by
  simp only [recipe, List.length_append, List.length_cons, List.length_nil, sweepList_length]
  omega
end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Mobile.Carry ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
section Saw
variable {n : ℕ}
public def saw (k : ℕ) (x : ZMod n) : ℤ := ((k*x).val : ℤ) / k
@[simp] lemma saw_one (x : ZMod n) : saw 1 x = x.val := by simp [saw]
variable [NeZero n]
lemma abs_saw_mul_lt {k : ℕ} (hk : 0 < k) (x : ZMod n) :
    |saw k x| * k < (n : ℤ) := by
  rw [saw, abs_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))]
  apply (Int.ediv_mul_le _ (by positivity)).trans_lt
  exact_mod_cast ZMod.val_lt _
private def potential (t : ℤ) (x : ZMod n) : ℤ :=
  if 0 ≤ t then x.val else - (x.val : ℤ)
private lemma potential_est {x y : ZMod n} {t : ℤ} (h : y = x + t) :
    let charge := |t| + potential t x - potential t y
    (charge = 0 ∧ (y.val : ℤ) = x.val + t) ∨ (n : ℤ) ≤ charge := by
  have hx := x.val_lt
  have hy := y.val_lt
  intro charge
  have hdiv : (n : ℤ) ∣ charge := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold charge potential
    split
    · rw [abs_of_nonneg ‹_›]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
    · rw [abs_of_neg (by omega)]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
  rcases lt_trichotomy charge 0 with hc | hc | hc
  · have hle := Int.le_of_dvd (neg_pos.mpr hc) (dvd_neg.mpr hdiv)
    have := abs_nonneg t
    unfold charge potential at hle; split at hle <;> omega
  · left; refine ⟨hc, ?_⟩
    unfold charge potential at hc; split at hc
    · rw [abs_of_nonneg ‹_›] at hc; omega
    · rw [abs_of_neg (by omega)] at hc; omega
  · exact .inr (Int.le_of_dvd hc hdiv)
variable {I : Type*} [Fintype I]
public def Mostly (δ : ℝ) (P : I → Prop) : Prop :=
  ∃ s : Finset I, (s.card : ℝ) ≤ δ * Fintype.card I ∧ ∀ i ∉ s, P i
lemma Mostly.imp {δ : ℝ} {P Q : I → Prop} (h : Mostly δ P) (hp : ∀ i, P i → Q i) :
    Mostly δ Q := by
  obtain ⟨s, hc, hm⟩ := h
  exact ⟨s, hc, fun i hi => hp i (hm i hi)⟩
lemma Mostly.mono {δ ε : ℝ} {P : I → Prop} (h : Mostly δ P) (hδε : δ ≤ ε) :
    Mostly ε P := by
  obtain ⟨s, hs, hm⟩ := h
  exact ⟨s, hs.trans (by gcongr), hm⟩
lemma mostly_all {δ : ℝ} (hδ : 0 ≤ δ) {P : I → Prop} (h : ∀ i, P i) : Mostly δ P :=
  ⟨∅, by simp; positivity, fun i _ => h i⟩
lemma mostly_forall {J : Type*} [Fintype J] {δ : ℝ} {P : J → I → Prop}
    (h : ∀ j, Mostly δ (P j)) : Mostly (Fintype.card J * δ) (fun i => ∀ j, P j i) := by
  classical
  choose s hs hm using h
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum (fun j _ => hs j))
    simp [mul_assoc]
  · exact fun i hi j => hm j i fun hj => hi (Finset.mem_biUnion.mpr ⟨j, by simp, hj⟩)
lemma mostly_val {δ : ℝ} (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly δ (fun i => ((x (p i)).val : ℤ) = (x i).val + t i) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let bad i := ((x (p i)).val : ℤ) ≠ (x i).val + t i
  refine ⟨Finset.univ.filter bad, ?_, by simp [bad]⟩
  let w i : ℝ := potential (t i) (x i)
  have bound (i) : (if bad i then (1:ℝ) else 0) * n ≤
      δ * n + w i - w (p i) := by
    have aux : (if bad i then (1:ℤ) else 0) * n ≤
        |t i| + potential (t i) (x i) - potential (t (p i)) (x (p i)) := by
      rw [ht]
      rcases potential_est (hx i) with ⟨he, hg⟩|hle
      · rw [he, if_neg (not_not.mpr hg), zero_mul]
      · apply le_trans _ hle; split <;> simp
    calc
      _ ≤ |(t i : ℝ)| + w i - w (p i) := by unfold w; exact_mod_cast aux
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hn).mp (hb i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.sum_mul, Finset.sum_boole, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Equiv.sum_comp p w, add_sub_cancel_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h
  rw [mul_comm]
  exact le_of_mul_le_mul_right h hn
lemma mostly_saw {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly (k * δ) (fun i => saw k (x (p i)) = saw k (x i) + t i) := by
  refine Mostly.imp (mostly_val p (fun i => (k : ZMod n) * x i) (fun i => k * t i)
    (by simp [hx, mul_add]) (by simp [ht]) ?_) ?_
  · intro i
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)
  · intro i hi
    unfold saw
    rw [hi, Int.add_mul_ediv_left _ _ (by positivity)]
end Saw
open Matrix
open Real (exp log)
open MatrixApprox
variable {B : Type} {r s : ℝ}
public def VecSmall {R : Type} [Norm R] (r : ℝ) (x : B → R) : Prop :=
  ∀ i, ‖x i‖ ≤ exp r
namespace VecSmall
lemma mono {R : Type} [Norm R] {x : B → R}
    (hx : VecSmall r x) (hrs : r ≤ s) : VecSmall s x :=
  fun i => (hx i).trans (Real.exp_le_exp.mpr hrs)
variable {K : Type} [NormedField K] {x y : B → K}
lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le
lemma add (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x + y) :=
  fun i => norm_add_le_exp (hx i) (hy i)
lemma neg (hx : VecSmall r x) : VecSmall r (-x) :=
  fun i => by simpa using hx i
lemma sub (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma smul (hx : VecSmall r x) {a : K} (ha : ‖a‖ ≤ exp s) : VecSmall (s+r) (a • x) :=
  fun i => norm_mul_le_exp ha (hx i)
lemma signed (hx : VecSmall r x) (b : Bool) : VecSmall r (Layout.signed b x) := by
  cases b
  · exact hx
  · exact hx.neg
lemma mulVec {I : Type} [Fintype B] (hx : VecSmall r x) {M : Matrix I B K} (hM : MatSmall s M) :
    VecSmall (s + r + log (Fintype.card B)) (M *ᵥ x) := by
  intro i
  exact norm_sum_le_exp (fun j => norm_mul_le_exp (hM i j) (hx j))
end VecSmall
lemma glCast_apply [Fintype B] [DecidableEq B] (R : Type) [CommRing R]
    (g : GL B ℤ) (i j) :
    (glCast R g).val i j = (g.val i j : R) := rfl
namespace GLBound
variable [Fintype B] [DecidableEq B]
section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}
lemma mat (h : GLBound r g) : MatSmall r g.val := h.1
lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩
lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩
end
variable {K : Type} [NormedField K]
lemma one : GLBound 0 (1 : GL B K) :=
  ⟨MatSmall.one, by rw [inv_one]; exact MatSmall.one⟩
lemma mul {g h : GL B K} (hg : GLBound r g) (hh : GLBound s h) :
    GLBound (r + s + log (Fintype.card B)) (g * h) := by
  refine ⟨hg.mat.mul hh.mat, ?_⟩
  rw [_root_.mul_inv_rev, add_comm r]
  exact hh.inv.mat.mul hg.inv.mat
lemma complex {g : GL B ℤ} (h : GLBound r g) : GLBound r (glCast ℂ g) := by
  constructor
  · intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.1 i j
  · rw [← _root_.map_inv]
    intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.2 i j
end GLBound
namespace Layout
lemma gsmul {R : Type} [CommRing R] [Fintype B] [DecidableEq B]
    (g : GL B R) (x : B → R) : g • x = g.val *ᵥ x := rfl
lemma smul_signed {G X : Type} [Group G] [AddGroup X] [DistribMulAction G X]
    (g : G) (b) (x : X) : g • signed b x = signed b (g • x) := by cases b <;> simp
end Layout
lemma VecSmall.gsmul {K : Type} [NormedField K] [Fintype B] [DecidableEq B] {x : B → K}
    (hx : VecSmall r x) {g : GL B K} (hg : GLBound s g) :
    VecSmall (s + r + log (Fintype.card B)) (g • x) :=
  hx.mulVec hg.mat
section Reduce
variable (n : ℕ) (x y : B → ℤ)
lemma reduce_add : reduce n (x+y) = reduce n x + reduce n y := by ext; simp [reduce]
lemma reduce_neg : reduce n (-x) = - reduce n x := by ext; simp [reduce]
lemma reduce_sub : reduce n (x-y) = reduce n x - reduce n y := by ext; simp [reduce]
lemma reduce_zero : reduce n (0 : B → ℤ) = 0 := by ext; simp [reduce]
lemma reduce_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    reduce n (g • x) = glCast (ZMod n) g • reduce n x := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom _) g.val x i
lemma frac_add : frac n (x+y) = frac n x + frac n y := by ext; simp [frac, add_div]
lemma frac_neg : frac n (-x) = - frac n x := by ext; simp [frac, neg_div]
lemma frac_sub : frac n (x-y) = frac n x - frac n y := by ext; simp [frac, sub_div]
lemma frac_zero : frac n (0 : B → ℤ) = 0 := by ext; simp [frac]
lemma frac_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    frac n (g • x) = glCast ℂ g • frac n x := by
  have e (t : B → ℤ) : frac n t = (n : ℂ)⁻¹ • (Int.castRingHom ℂ ∘ t) := by
    ext
    simp [frac, div_eq_inv_mul]
  rw [e, e, Layout.gsmul, Layout.gsmul, mulVec_smul]
  congr 1
  exact funext (RingHom.map_mulVec (Int.castRingHom ℂ) g.val x)
lemma norm_frac (i) : ‖frac n x i‖ = |(x i : ℝ)| / n := by simp [frac]
lemma cast_mul_frac [NeZero n] (i) : (n : ℂ) * frac n x i = x i := by
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)
open Layout
lemma reduce_signed (b) : reduce n (signed b x) = signed b (reduce n x) := by
  cases b <;> simp [reduce_neg]
lemma frac_signed (b) : frac n (signed b x) = signed b (frac n x) := by
  cases b <;> simp [frac_neg]
end Reduce
namespace Layout
variable {n : ℕ}
public def vals (x : B → ZMod n) : B → ℤ := fun i => (x i).val
public def excess (n : ℕ) (x : B → ℤ) (i : B) : ℤ :=
  (vals (reduce n x) i - x i) / n
variable [NeZero n]
@[simp] lemma reduce_vals (x : B → ZMod n) : reduce n (vals x) = x := by
  ext i; exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
lemma vals_bound (x : B → ZMod n) : VecSmall 0 (frac n (vals x)) := by
  intro i
  rw [Real.exp_zero, norm_frac, div_le_one (by exact_mod_cast NeZero.pos n)]
  unfold vals
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (x i).val_lt.le
lemma excess_eq (x : B → ℤ) (i) :
    n * excess n x i = vals (reduce n x) i - x i := by
  unfold excess
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact congrFun (reduce_vals (reduce n x)) i
lemma cast_excess (x : B → ℤ) (i) :
    (excess n x i : ℂ) = frac n (vals (reduce n x)) i - frac n x i := by
  apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 from by exact_mod_cast NeZero.ne n)
  rw [mul_sub, cast_mul_frac, cast_mul_frac]
  exact_mod_cast excess_eq x i
lemma excess_bound {x : B → ℤ} (hx : VecSmall r (frac n x)) :
    VecSmall (max 0 r + 1) (excess n x) := by
  intro i
  change |((excess n x i : ℤ) : ℝ)| ≤ _
  rw [← Complex.norm_intCast, cast_excess]
  exact (vals_bound _).sub hx i
variable {e : Layout}
lemma scan_read (m : e.Machine ℂ) (b a) {P : GL e.B ℂ}
    (h : ∀ y : e.B → ℂ, (P • y) m.r = y m.r) {t : e.Sector} {x : e.B → ℤ}
    (hx : reduce e.n x = m.position true t) (z : e.B → ℂ) :
    e.n * z m.r + m.scanCarry b a t =
      (e.n : ℂ) * (SumPoint P e.n z x m.r +
        (excess e.n x m.r - (t.1.guess b a).val)) := by
  have hz : (P⁻¹ • z) m.r = z m.r := by rw [← h (P⁻¹ • z), smul_inv_smul]
  rw [Machine.scanCarry, SumPoint, Pi.add_apply, ← gsmul, hz,
    cast_excess, hx]
  have he : (e.n : ℂ) * frac e.n (vals (m.position true t)) m.r =
      ((m.position true t m.r).val : ℂ) := by
    rw [cast_mul_frac, vals, Int.cast_natCast]
  rw [← he]
  ring
lemma sumPoint_def [Fintype B] [DecidableEq B] (P : GL B ℂ) (l : ℕ) (z x) :
    SumPoint P l z x = P⁻¹ • z + frac l x := rfl
lemma sumPoint_action (w : e.WorldData) (v) (T : GL e.B ℤ) (z x) :
    SumPoint (w.P (!v)) e.n (w.action v T • z) (T • x) =
      glCast ℂ T • SumPoint (w.P v) e.n z x := by
  simp [sumPoint_def, World.action, mul_smul, frac_gsmul, smul_add]
public abbrev Box (r : ℝ) := ↥(Finset.Icc (-⌈exp r⌉) ⌈exp r⌉)
public def box {x : ℤ} (h : ‖x‖ ≤ exp r) : Box r :=
  ⟨x, Finset.mem_Icc.mpr (abs_le.mp (by
    have h' : |(x:ℝ)| ≤ (⌈exp r⌉ : ℤ) := h.trans (Int.le_ceil _)
    exact_mod_cast h'))⟩
lemma card_box (hr : 0 ≤ r) : (Fintype.card (Box r) : ℝ) ≤ exp (r + 5) := by
  have h1 : 0 ≤ ⌈exp r⌉ := by positivity
  rw [Fintype.card_coe, ← Int.cast_natCast (R := ℝ),
    Int.card_Icc_of_le _ _ (by omega), Real.exp_add]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 5) (Real.exp_pos r).le
  linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]
lemma box_bound (hr : 0 ≤ r) (x : Box r) : ‖x.val‖ ≤ exp (r+1) := by
  have h := abs_le.mpr (Finset.mem_Icc.mp x.property)
  change |(x.val : ℝ)| ≤ _
  apply le_trans (b := (⌈exp r⌉ : ℝ))
  · exact_mod_cast h
  · rw [Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
    linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]
lemma card_carry (e : Layout) : (Fintype.card e.Carry : ℝ) ≤ exp (5 * e.s + 5) :=
  card_box (by positivity)
lemma carry_bound (x : e.Carry) : ‖x.val‖ ≤ exp (5 * e.s + 1) :=
  box_bound (by positivity) x
public def mkCarry (e : Layout) {x : ℤ} (h : ‖x‖ ≤ exp (5 * e.s)) : e.Carry :=
  box h
public instance : Nonempty e.Carry := ⟨mkCarry e (x := 0) (by rw [norm_zero]; positivity)⟩
public structure Tile (e : Layout) (r : ℝ) where
  frame : GL e.B ℤ
  carry : e.B → ℤ
  guess : e.Carry
  frame_bnd : GLBound r frame
  carry_bnd : VecSmall r carry
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Tile.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {r : ℝ} {x y : e.Tile r}, Eq.{1} x.frame y.frame → Eq.{1} x.carry y.carry → Eq.{1} x.guess y.guess → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2 _h3; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Tile.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {r : ℝ} {x y : e.Tile r}, Eq.{1} x y ↔ Eq.{1} x.frame y.frame ∧ Eq.{1} x.carry y.carry ∧ Eq.{1} x.guess y.guess := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1, _h2⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Tile.ext _h0 _h1 _h2⟩
public def tileEmb (e : Layout) (r) :
    e.Tile r ↪ ((e.B × e.B) ⊕ e.B → Box r) × e.Carry where
  toFun t := (Sum.elim (fun ij => box (t.frame_bnd.mat ij.1 ij.2))
    (fun i => box (t.carry_bnd i)), t.guess)
  inj' _ _ h :=
    Tile.ext (Units.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inl (i,j)))))
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inr i)))
    (congrArg Prod.snd h)
public instance : Fintype (e.Tile r) := Fintype.ofInjective _ (tileEmb e r).injective
lemma card_tile (e : Layout) (hr : 0 ≤ r) :
    (Fintype.card (e.Tile r) : ℝ) ≤
      exp (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (r+5) + (5 * e.s + 5)) := by
  apply le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (tileEmb e r).injective))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_pow, Real.exp_add, sq, ← Nat.cast_mul, ← Nat.cast_add,
    Real.exp_nat_mul]
  gcongr
  · exact card_box hr
  · exact card_carry _
end Layout
section SawVec
variable {n : ℕ}
public def sawVec (r : ℝ) (x : B → ZMod n) (i : B) : ℤ :=
  saw ⌈exp r⌉₊ (x i)
variable [NeZero n]
lemma sawVec_bound (r : ℝ) (x : B → ZMod n) :
    VecSmall (-r) (frac n (sawVec r x)) := by
  intro i
  rw [norm_frac, Real.exp_neg, div_le_iff₀ (by exact_mod_cast NeZero.pos n),
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (abs_nonneg _))
  exact_mod_cast (abs_saw_mul_lt (k := ⌈exp r⌉₊) (by positivity) (x i)).le
lemma mostly_sawVec [Fintype B] [Nonempty B] {I : Type*} [Fintype I] (hr : 0 ≤ r)
    (p : Equiv.Perm I) (x : I → B → ZMod n) (t : I → B → ℤ)
    (hx : ∀ i, x (p i) = x i + reduce n (t i)) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, VecSmall s (frac n (t i))) :
    Mostly (exp (log (Fintype.card B) + (r + 1 + s)))
      (fun i => sawVec r (x (p i)) = sawVec r (x i) + t i) := by
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_add]
  suffices ∀ j : B, Mostly (exp (r+1) * exp s)
      (fun i => sawVec r (x (p i)) j = sawVec r (x i) j + t i j) from
    (mostly_forall this).imp (fun _ h => funext h)
  intro j
  refine (mostly_saw (k := ⌈exp r⌉₊) (by positivity) p (fun i => x i j) (fun i => t i j)
    (fun i => congrFun (hx i) j) (by simp [ht])
    (δ := exp s) (fun i => by simpa only [norm_frac] using hb i j)).mono ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
  linarith [Nat.ceil_lt_add_one (Real.exp_pos r).le, Real.one_le_exp hr]
end SawVec
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.WorldProof ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)
public def bits (s : ℕ) (B : ℝ) : ℝ := 2 ^ s * B
public structure WorldBounds (s : ℕ) (p : Nat.Primes) (B : ℝ)
    (b : Type) [Fintype b] : Prop where
  valid : (cfg s p B).Valid b
  validAmp : (cfg s p B).ValidAmp (ampFrame s) (ampU s B)
  cap_margin : exp ((s:ℝ)^40) * (cfg s p B).goodPrec ≤ hcap s B
  log_alphabet : log (alphabet s) ≤ exp s
  log_level : log (level s p) ≤ exp s
  fixed_lift : (2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s p
  ell : 10 * bits s B + log (level s p) ≤ overhead s B
  ample : overhead s B ≤ precision s * B
  plane : (lastWidth s:ℝ) ≤ (cfg s p B).planeCount
  tiny : (primary s p:ℝ) * 2^s / level s p ≤ (cfg s p B).tiny
  step : (cfg s p B).stepPrec (hcap s B) + bits s B ≤ precision s * B
  grid : ((cfg s p B).D b : ℝ) ≤ (alphabet s:ℝ)^100
  ampLift : ((cfg s p B).D b : ℝ) * 2^s / level s p ≤ exp (-100 * ampFrame s)
public def WorldScales : Prop :=
  ∀ᶠ s in Filter.atTop,
    ∀ (p : Nat.Primes), p.val ≤ s →
    ∀ B : ℝ, 1 ≤ B →
    ∀ (b : Type) [Fintype b] [Nonempty b], Fintype.card b ≤ s →
      WorldBounds s p B b
end OAI.NumberTheory.Transcendence.LoopD
end
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Arith
open Real (exp log)
theorem Charge.of_tuple_arch {ι : Type*} [Finite ι] (x : ι → qbar)
    {H C : ℝ} (hC : 0 ≤ C) (hH : affineHeight x + C ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v (r + v.arch C)) :
    Charge H Bound := by
  have hx := Set.finite_range x
  refine ⟨fun v => v.logsAff x + v.arch C,
    (Emb.light_logsAff hx).add (Emb.light_arch C),
    fun v => add_nonneg (v.logsAff_nonneg hx) (v.arch_nonneg hC), ?_, ?_⟩
  · rwa [Emb.mean_add, Emb.mean_logsAff hx, Emb.mean_arch]
  intro v
  exact h v _ (v.logsAff_nonneg hx)
    (fun i => (v.norm_cHom _).le.trans (v.abv_le_exp_logsAff hx i))
theorem Charge.of_tuple {ι : Type*} [Finite ι] (x : ι → qbar)
    {H : ℝ} (hH : affineHeight x ≤ H)
    {Bound : Emb qbar → ℝ → Prop}
    (h : ∀ (v : Emb qbar) (r : ℝ), 0 ≤ r →
      (∀ i, ‖v.cHom (x i)‖ ≤ exp r) → Bound v r) :
    Charge H Bound := by
  apply Charge.of_tuple_arch x (le_refl 0) (by simpa using hH)
  intro v r hr hx
  simpa using h v r hr hx
variable {τ b : Type} [Fintype τ] [Fintype b]
    {c : Config} {F : Matrix τ b qbar} {l : Labels b c}
theorem family_valid_tuple {ι : Type} [Finite ι] (x : ι → qbar)
    (idx : τ → b → ι) (hF : ∀ i j, F i j = x (idx i j))
    (h : affineHeight x + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid := by
  have hC : 0 ≤ log (Fintype.card τ) + log (Fintype.card b) + 1 :=
    add_nonneg (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      zero_le_one
  apply Charge.of_tuple_arch x hC (by simpa only [← add_assoc] using h)
  intro v r _ hx u hu s j
  have hF' : ∀ i j, ‖v.cHom (F i j)‖ ≤ exp r := by
    simpa only [hF] using fun i j => hx (idx i j)
  by_cases hv : v.base = none
  · simpa only [Emb.arch, if_pos hv, ← add_assoc] using family_bound v.cHom hF' hu s j
  · have := completedAt.isUltrametricDist hv
    simpa only [Emb.arch, if_neg hv, add_zero] using family_bound_ultra v.cHom hF' hu s j
theorem family_valid
    (h : affineHeight (fun i : τ × b => F i.1 i.2)
      + log (Fintype.card τ) + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (family c F l).Valid :=
  family_valid_tuple _ Prod.mk (fun _ _ => rfl) h
theorem graph_valid {f : b → qbar}
    (h : affineHeight f + log (Fintype.card b) + 1 ≤ c.ℓ) :
    (graph c f l).Valid := by
  apply family_valid_tuple f (fun _ j => j) (fun _ _ => rfl)
  simpa using h
end OAI.NumberTheory.Transcendence.Mobile
namespace OAI.NumberTheory.Transcendence.LoopD
open Arith Mobile MixedTate.Kalman Matrix
open Real (exp log)
variable {s : ℕ} {p : Nat.Primes} {B : ℝ} {b : Type}
lemma le_bits (s : ℕ) (hB : 1 ≤ B) : B ≤ bits s B :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
lemma s_le_bits (s : ℕ) (hB : 1 ≤ B) : (s:ℝ) ≤ bits s B := by
  have h : (s:ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  exact h.trans (le_mul_of_one_le_right (by positivity) hB)
lemma log_card_le [Fintype b] (h : Fintype.card b ≤ s)
    (hpos : 0 < Fintype.card b) : log (Fintype.card b) ≤ s :=
  (Real.log_le_self (by positivity)).trans (Nat.cast_le.mpr h)
lemma WorldBounds.ten [Fintype b] (h : WorldBounds s p B b) :
    10 * bits s B ≤ (cfg s p B).ℓ := by
  have : 1 ≤ (level s p : ℝ) := by exact_mod_cast NeZero.one_le
  exact (le_add_of_nonneg_right (Real.log_nonneg this)).trans h.ell
lemma mass_degree {d : ℕ} (hd : 0 < d) (hds : d ≤ 2^s) :
    (cfg s p B).mass ≤ (d : ℝ)⁻¹ := by
  change exp (-((s:ℝ)^2)) ≤ _
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  calc
    (d:ℝ) ≤ 2 ^ s := by exact_mod_cast hds
    _ ≤ exp 1 ^ s := by
      gcongr
      linarith only [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) s
lemma primary_le : primary s p ≤ level s p :=
  Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)
section Multiples
public def multiple (t : ℕ) (v : b → ℤ) : b → ℤ :=
  fun i => t * v i
lemma reduce_multiple (n t : ℕ) (v : b → ℤ) :
    reduce n (multiple t v) = fun i => t * (v i : ZMod n) := by
  funext i
  simp only [reduce, multiple, Int.cast_mul, Int.cast_natCast]
lemma norm_frac_multiple (n t : ℕ) (v : b → ℤ) (i : b) :
    ‖frac n (multiple t v) i‖ = t * ‖v i‖ / n := by
  simp [frac, multiple, Int.norm_eq_abs]
variable [Fintype b] [DecidableEq b]
    (P : GL b ℂ) (f : b → qbar) (v : b → ℤ)
lemma read_frac (n t : ℕ) :
    (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple t v)) =
      (t / (n : ℂ)) * reading P f v := by
  have hf : frac n (multiple t v) = (t / (n : ℂ)) • (fun i => (v i : ℂ)) := by
    funext i
    simp only [frac, multiple, Int.cast_mul, Int.cast_natCast,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf, mulVec_smul, dotProduct_smul]
  rfl
lemma separation {n : ℕ} [NeZero n] {j k : ℕ} (h : j ≠ k) {a q : ℝ}
    (ha : a + log n ≤ q)
    (hr : exp q ≤ ‖reading P f v‖) :
    exp a ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple j v)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac n (multiple k v))‖ := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [read_frac, read_frac, ← sub_mul, ← sub_div, div_mul_eq_mul_div,
    norm_div, norm_mul, Complex.norm_natCast]
  apply (le_div_iff₀ hn).mpr
  have h1 := Real.exp_le_exp.mpr ha
  rw [Real.exp_add, Real.exp_log hn] at h1
  refine h1.trans (hr.trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
  have hd : 1 ≤ |(j : ℤ) - k| := by rw [le_abs]; omega
  rw [← Complex.ofReal_natCast j, ← Complex.ofReal_natCast k,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hd
end Multiples
variable [Fintype b] [DecidableEq b]
    {P : GL b ℂ} {f : b → qbar} {e : b → ℤ}
lemma WorldBounds.graph_tiny (h : WorldBounds s p B b)
    {H : ℝ} (hH : H ≤ hcap s B)
    {σ : GQ} (hσ : conjHom σ ∘ f = refHom ∘ f)
    {i : b} (hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖)
    (he : ∀ i, ‖e i‖ ≤ 2 ^ s)
    (htiny : ‖reading P f e‖ ≤ exp (-(precision s * B)))
    {g : GL b (ZMod ((cfg s p B)).n)}
    {l l' : Labels b (cfg s p B)}
    (t : Sample b (cfg s p B) → ℕ) (ht : ∀ a, t a ≤ primary s p)
    (ht' : ∀ a, g.val *ᵥ l a + reduce ((cfg s p B)).n (multiple (t a) e) = l' a) :
    Tiny (graph (cfg s p B) f l) (graph (cfg s p B) f l') P H σ g := by
  have hin : (refHom ∘ f) i ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hi)
  have hf : f ≠ 0 := Function.ne_iff.mpr ⟨i, (map_ne_zero refHom).mp hin⟩
  intro u _
  let desired (a : Sample b (cfg s p B)) :=
    (graph (cfg s p B) f l).atPlace (conjHom σ) u a - P.val *ᵥ frac ((cfg s p B)).n (multiple (t a) e)
  choose v hv _ hnorm using fun a => correct (desired a) hin
  obtain ⟨u', hu'⟩ := graph_surj refHom l' hf hv
  refine ⟨u', fun a => multiple (t a) e, ht', ?_, ?_⟩
  · intro a j
    rw [norm_frac_multiple]
    apply le_trans _ h.tiny
    rw [cfg_n]
    gcongr
    · exact ht a
    · exact he j
  intro a j
  rw [hu']
  apply (hnorm a j).trans
  have hz := graph_dot (conjHom σ) u a
  rw [hσ] at hz
  unfold desired
  rw [dotProduct_sub, hz, zero_sub, read_frac,
      norm_div, norm_neg, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hn : 0 < (((cfg s p B)).n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (level s p))
  have ht1 : (t a : ℝ) / ((cfg s p B)).n ≤ 1 :=
    (div_le_one hn).mpr (Nat.cast_le.mpr ((ht a).trans primary_le))
  calc
    _ ≤ (1 * exp (-(precision s * B))) / exp (-(bits s B)) := by gcongr
    _ ≤ _ := by
      rw [one_mul, ← Real.exp_sub, Real.exp_le_exp]
      have hstep : ((cfg s p B)).stepPrec H ≤ ((cfg s p B)).stepPrec (hcap s B) := by
        unfold Config.stepPrec
        gcongr
      linarith only [hstep, h.step]
lemma functional_ne {q : ℝ} (h : exp q ≤ ‖reading P f e‖) : f ≠ 0 := by
  intro hf
  have : reading P f e = 0 := by simp [reading, hf, dotProduct]
  rw [this, norm_zero] at h
  exact (Real.exp_pos q).not_ge h
variable {K : IntermediateField ℚ ℂ}
section
omit [DecidableEq b]
lemma Admissible.dim (a : Admissible s K B f e) : Fintype.card b ≤ s :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans a.dim_le
lemma Admissible.conj (a : Admissible s K B f e) {σ : GQ} (h : σ ∈ GK K) :
    conjHom σ ∘ f = refHom ∘ f := by
  funext i
  exact congrArg refHom ((mem_GK K).mp h _ (a.defined_over i))
lemma Admissible.valid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (l : Labels b (cfg s p B)) : (graph (cfg s p B) f l).Valid :=
  graph_valid (by
    linarith only [le_bits s a.height_ge, s_le_bits s a.height_ge, h.ten,
      a.height_ge, a.height_le, log_card_le a.dim h.valid.b_pos])
end
variable [NumberField K]
section
omit [DecidableEq b]
lemma Admissible.joint (a : Admissible s K B f e) :
    jointDegree f * affineHeight f ≤ bits s B := by
  have h : jointDegree f ≤ 2 ^ s := by
    rw [← jointDegree_map refHom f]
    exact (jointDegree_le_of_mem K a.defined_over).trans a.field_le
  exact mul_le_mul (by exact_mod_cast h) a.height_le (affineHeight_nonneg _) (by positivity)
lemma Admissible.norm_le (a : Admissible s K B f e) (i : b) :
    ‖refHom (f i)‖ ≤ exp (bits s B) :=
  (Emb.abv_le_affineHeight ⟨none, refHom⟩ (Set.finite_range f) i).trans
    (Real.exp_le_exp.mpr a.joint)
end
lemma Admissible.grid (a : Admissible s K B f e) (h : WorldBounds s p B b)
    (hP : GLBound (bits s B) P) {r U q : ℝ}
    (hr : r ≤ bits s B)
    (hq : (bits s B - U) + log (level s p) ≤ q)
    {v : b → ℤ}
    (hlift : ∀ i, ((cfg s p B)).D b * ‖v i‖ / level s p ≤ exp r)
    (hread : exp q ≤ ‖reading P f v‖)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).GridAligned P r U := by
  obtain ⟨l, hm, hg⟩ := exists_good_graph hr
    (a.height_ge.trans (le_bits s a.height_ge))
    ((log_card_le a.dim h.valid.b_pos).trans (s_le_bits s a.height_ge))
    h.ten hP (functional_ne hread) a.norm_le (fun j => multiple j.val v)
    (fun j i => by
      rw [norm_frac_multiple]
      apply le_trans _ (hlift i)
      rw [cfg_n]
      gcongr
      exact j.isLt.le)
    (fun _ _ hj => separation _ _ _ (Fin.val_ne_of_ne hj) hq hread)
  refine ⟨l, fun x => ?_, hg⟩
  obtain ⟨j, hj⟩ := hm x
  rw [hj, reduce_multiple]
  exact hW _
lemma ordinary_grid {v : b → ℤ} (test : Test s p K P B f e v)
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧ (graph (cfg s p B) f l).Good P := by
  obtain ⟨l, hm, hg⟩ := (admissible_of_test test).grid h hP
    (s_le_bits s test.height_ge) (U := ((cfg s p B)).ℓ) (q := -B) (by
      rw [cfg_ell]
      linarith only [le_bits s test.height_ge, test.height_ge, h.ell])
    (fun i => by
      have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos (level s p))
      apply le_trans _ (Real.one_le_exp (by positivity))
      rw [div_le_one hn, mul_comm]
      exact (mul_le_mul_of_nonneg_left h.grid (norm_nonneg _)).trans (test.lift_le i))
    test.separation hW
  exact ⟨l, hm, hg.good⟩
lemma Admissible.amp_grid (a : Admissible s K B f e)
    (hread : ‖reading P f e‖ = exp (-(precision s * B)))
    (h : WorldBounds s p B b) (hP : GLBound (bits s B) P)
    {W : Set (b → ZMod (level s p))}
    (hW : ∀ t : ℕ, (fun i => t * (e i : ZMod (level s p))) ∈ W) :
    ∃ l : Labels b (cfg s p B), (∀ x, l x ∈ W) ∧
      (graph (cfg s p B) f l).GoodAmp P (ampFrame s) (ampU s B) := by
  change ∃ l : Labels b (cfg s p B), _ ∧
    (graph (cfg s p B) f l).GridAligned P (-100 * ampFrame s) (ampU s B)
  have h0 : 0 ≤ bits s B := le_trans zero_le_one (a.height_ge.trans (le_bits s a.height_ge))
  apply a.grid h hP _ _ _ hread.ge hW
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (le_trans (by positivity) h.validAmp.frame)) h0
  · unfold ampU
    linarith only [h0, h.ample, h.ell]
  · intro i
    apply le_trans _ h.ampLift
    gcongr
    exact a.impulse_le i
lemma WorldBounds.terminal (h : WorldBounds s p B b)
    (hf : f ≠ 0)
    {W : Set (b → ZMod (level s p))} (hw : W.ncard ≤ lastWidth s)
    {l : Labels b (cfg s p B)} (hm : ∀ a, l a ∈ W)
    (σ : GQ) (g : GL b (ZMod ((cfg s p B)).n)) :
    Terminal (graph (cfg s p B) f l) P σ g := by
  classical
  intro u _
  let normal := conjHom σ ∘ f
  let lift x := Layout.vals (g.val *ᵥ x)
  let response x := normal ⬝ᵥ (P.val *ᵥ frac ((cfg s p B)).n (lift x))
  refine ⟨fun a => lift (l a), normal ᵥ* P.val, W.toFinset.image response,
    fun a => Layout.reduce_vals _,
    fun a => (Layout.vals_bound _).mono (by unfold Config.frameBound; positivity), ?_, ?_, ?_⟩
  · intro h0
    apply postcomp_ne_zero (conjHom σ) hf
    have h1 := congrArg (· ᵥ* P⁻¹.val) h0
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one, zero_vecMul] using h1
  · rw [Set.ncard_eq_toFinset_card'] at hw
    exact (Nat.cast_le.mpr (Finset.card_image_le.trans hw)).trans h.plane
  · intro a
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add]
    unfold normal
    rw [graph_dot, zero_add]
    exact Finset.mem_image.mpr ⟨l a, Set.mem_toFinset.mpr (hm a), rfl⟩
variable {J : Type} [Fintype J] [DecidableEq J]
lemma WorldBounds.collapse (h : WorldBounds s p B b)
    {w : World b (cfg s p B) J} {gal : GK K →* GL b (ZMod (level s p))}
    (input : WorldInputs w gal)
    (a : Admissible s K B f e) (hf : f ≠ 0)
    (htiny : ‖reading (w.P false) f e‖ ≤ exp (-(precision s * B)))
    {d : ℕ} {W} (win : Win s p K gal e d W)
    {l : Labels b (cfg s p B)} (hm : ∀ x, l x ∈ W) :
    Collapse w (graph (cfg s p B) f l) d := by
  obtain ⟨i, hne : f i ≠ 0⟩ := Function.ne_iff.mp hf
  have hi : exp (-(bits s B)) ≤ ‖(refHom ∘ f) i‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg a.joint)).trans
      (Emb.le_abv_affineHeight ⟨none, refHom⟩ (Set.finite_range f) hne)
  induction d generalizing W l with
  | zero =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, input.localizes,
      (Often.fixing K).mono (mass_degree Module.finrank_pos a.field_le)
        (fun σ hσ => ⟨_, input.remarks ⟨σ, hσ⟩, h.terminal hf win hm σ _⟩)⟩
  | succ d ih =>
    rw [Win] at win
    rw [Collapse]
    refine ⟨input.valid, a.valid h _, .inl ⟨input.localizes, win.mono le_rfl ?_⟩⟩
    rintro σ ⟨hσ, W', win', hall⟩
    choose t ht ht' using fun x => hall (l x) (hm x)
    let l' : Labels b (cfg s p B) :=
      fun x => (gal ⟨σ, hσ⟩).val *ᵥ l x + reduce ((cfg s p B)).n (multiple (t x) e)
    have hm' (x) : l' x ∈ W' := by simpa only [l', reduce_multiple] using ht' x
    exact ⟨_, _, input.remarks ⟨σ, hσ⟩,
      h.graph_tiny input.capped (a.conj hσ) hi a.impulse_le htiny t ht (fun _ => rfl),
      ih win' hm'⟩
lemma depth_le {x : ℝ} (h : x ≤ exp ((s:ℝ)^2)) : x ≤ ((cfg s p B)).maxDepth := by
  change x ≤ exp (2 * (s:ℝ)^2)
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (s:ℝ)]))
theorem WorldLaw.assemblyStep (m : MobilePrinciple)
    (scales : WorldScales) : WorldLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [scales, Filter.eventually_ge_atTop S] with s scale hs
  intro p B K _ b _ _ J _ _ _ w gal input good f e v test d hd W contain win
  have : Nonempty b := ⟨w.r⟩
  have a := admissible_of_test test
  have h := scale p test.prime_le B a.height_ge b a.dim
  obtain ⟨l, hm, hg⟩ := ordinary_grid test h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) contain
  exact obstruction b _ hs h.valid J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne test.separation) test.tiny win hm)
theorem AmpLaw.assemblyStep (m : AmpPrinciple)
    (reach : ReachLaw) (scales : WorldScales) : AmpLaw := by
  obtain ⟨S, obstruction⟩ := m
  filter_upwards [reach, scales, Filter.eventually_ge_atTop S] with s control scale hs
  intro p B K _ b _ _ J _ _ _ w gal hp cont input good f e a heq
  have : Nonempty b := ⟨w.r⟩
  have h := scale p hp B a.height_ge b a.dim
  obtain ⟨d, hd, win⟩ := control p hp K a.field_le b a.dim_le gal cont e
  let W := {x : b → ZMod (level s p) |
    (fun i => project s p (x i)) ∈ reachable s p K gal e}
  obtain ⟨l, hm, hg⟩ := a.amp_grid heq h
    ((input.valid.P_bound false).mono (s_le_bits s a.height_ge)) (W := W)
    (fun t => project_mul_mem self_mem_reachable t)
  exact obstruction b _ hs h.valid _ _ h.validAmp J input.card_le w _ good hg d (depth_le hd)
    (h.collapse input a (functional_ne heq.ge) heq.le win hm)
end OAI.NumberTheory.Transcendence.LoopD
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
public def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
public def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
public def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}
section Graded
variable [CommSemiring R]
lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))
lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb
lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n
lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _
lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)
end Graded
section Seminorm
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}
lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n
lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)
open scoped NNReal
lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl
lemma sum_le_l1 (v : F) (r : σ → ℝ≥0) [Fintype I]
    {idx : I → σ →₀ ℕ} (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) ≤ l1 v r p := by
  classical
  let s := Finset.univ.image idx
  rw [l1_apply_of_support_subset v r (show p.support ⊆ s ∪ p.support from Finset.subset_union_right)]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => mul_nonneg (apply_nonneg ..) (radiusWeight_nonneg ..)))
  rw [Finset.sum_image hi.injOn]
lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩
lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))
lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)
lemma sum_seminorm_subMat_le [Fintype J] (h1 : v 1 ≤ 1)
    {f : τ → MvPolynomial σ R}
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} (hf : ∀ i, l1 v r (f i) ≤ s i)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, v (subMat out inp f i j) * radiusWeight r (inp j) ≤ radiusWeight s (out i) :=
  (sum_le_l1 v r hi (monoEval (out i) f)).trans
    (seminorm_monoEval_le (by simpa) hf (out i))
lemma sum_seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    {r : σ → ℝ≥0} {s : τ → ℝ≥0} {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j) * r j) + v (b i) ≤ s i) (m : Mon τ d) :
    ∑ n, v (affMat d M b m n) * radiusWeight r n.val ≤ radiusWeight s m.val :=
  sum_seminorm_subMat_le h1 (f := affine M b)
    (by simpa only [l1_affine] using h) Mon.val Mon.val_injective m
lemma seminorm_affMat_le [Fintype σ] (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (h : ∀ i, (∑ j, v (M i j)) + v (b i) ≤ B) (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (coeff_le_l1 v n.val (monoEval m.val (affine M b))).trans <|
    (seminorm_monoEval_le_pow (by simpa) (zero_le_one.trans hB)
      (fun i => by simpa [l1_affine] using h i) _).trans
      (pow_le_pow_right₀ hB m.le)
end Seminorm
section Norm
variable [SeminormedCommRing R]
lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]
lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp
lemma sum_norm_coeff_le [Fintype I] {idx : I → σ →₀ ℕ}
    (hi : Function.Injective idx) (p : MvPolynomial σ R) :
    ∑ i, ‖coeff (idx i) p‖ ≤ ‖p‖ := by
  rw [norm_eq_l1]
  simpa using sum_le_l1 (SeminormedRing.toRingSeminorm R) 1 hi p
lemma sum_norm_coeffVec_le [Finite σ] (d : ℕ) (p : MvPolynomial σ R) :
    ∑ m, ‖coeffVec d p m‖ ≤ ‖p‖ :=
  sum_norm_coeff_le Mon.val_injective p
lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]
lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]
lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
lemma norm_affine_linear_le [Fintype σ] {M : Matrix τ σ R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (i : τ) :
    ‖affine M 0 i‖ ≤ Fintype.card σ * B := by
  rw [norm_affine]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)
variable [NormOneClass R]
lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m
lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)
lemma norm_subMat_le (hB : 0 ≤ B)
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (i : I) (j : J) :
    ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (norm_coeff_le ..).trans (norm_monoEval_le hB hf _)
lemma sum_norm_subMat_le (hB : 0 ≤ B) [Fintype J]
    {f : τ → MvPolynomial σ R} (hf : ∀ i, ‖f i‖ ≤ B)
    (out : I → τ →₀ ℕ) {inp : J → σ →₀ ℕ} (hi : Function.Injective inp) (i : I) :
    ∑ j, ‖subMat out inp f i j‖ ≤ B ^ (out i).degree :=
  (sum_norm_coeff_le hi _).trans (norm_monoEval_le hB hf _)
variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m
lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m
lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m
lemma sum_norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  sum_norm_affMat_le_of_affine
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hB)
    (norm_affine_linear_le hM) m
lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)
lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)
lemma norm_affMat_linear_le [Nonempty σ] (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M 0 m n‖ ≤ (Fintype.card σ * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_linear_le hB hM m)
end Norm
end OAI.NumberTheory.Transcendence.PolyAction
namespace MvPolynomial
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ R S : Type*} {d : ℕ} {B E : ℝ}
section Seminorm
variable [CommRing R] [CommRing S] {F G : Type*}
variable [FunLike F R ℝ] [RingSeminormClass F R ℝ] [FunLike G S ℝ] [RingSeminormClass G S ℝ]
variable {v : F} {w : G} {φ : R →+* S} {x y : σ → S}
lemma eval₂Hom_sub_le_l1 {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ r i) (hy : ∀ i, w (y i) ≤ r i)
    (hxy : ∀ i, w (x i - y i) ≤ r i * E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v r p * d * E := by
  conv_lhs => rw [p.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [l1_apply, Finset.sum_mul, Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  have hd : (m.degree : ℝ) ≤ d := by exact_mod_cast (degree_le_totalDegree hm).trans hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r m))) hE)
  clear hd hm hp
  change w (eval₂Hom φ x (monomial m (p.coeff m)) - eval₂Hom φ y
    (monomial m (p.coeff m))) ≤ v (p.coeff m) * radiusWeight r m * m.degree * E
  generalize p.coeff m = a
  induction m using Finsupp.induction_single_one with
  | zero =>
    change w (eval₂Hom φ x (C a) - eval₂Hom φ y (C a)) ≤ _
    simp
  | step m i ih =>
    have hh : w (eval₂Hom φ y (monomial m a)) ≤ v a * radiusWeight r m := by
      simpa using eval₂Hom_le_l1 hφ hy (monomial m a)
    rw [monomial_add_single, pow_one, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      ← sub_add_sub_cancel _ (eval₂Hom φ y (monomial m a) * x i), ← sub_mul, ← mul_sub]
    refine (map_add_le_add w ..).trans ?_
    refine (add_le_add
      ((map_mul_le_mul ..).trans (mul_le_mul ih (hx i) (apply_nonneg ..)
        ((apply_nonneg ..).trans ih)))
      ((map_mul_le_mul ..).trans (mul_le_mul hh (hxy i) (apply_nonneg ..)
        ((apply_nonneg ..).trans hh)))).trans ?_
    apply le_of_eq
    simp only [radiusWeight_add, radiusWeight_single, pow_one, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one]
    ring
lemma eval₂Hom_sub_le_pow
    (hφ : ∀ a, w (φ a) ≤ v a) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, w (x i) ≤ B) (hy : ∀ i, w (y i) ≤ B)
    (hxy : ∀ i, w (x i - y i) ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    w (eval₂Hom φ x p - eval₂Hom φ y p) ≤ l1 v 1 p * (d * B ^ (d - 1)) * E := by
  have hpos : 0 < B := by positivity
  let b : ℝ≥0 := ⟨B, hpos.le⟩
  have he : 0 ≤ E / B := by positivity
  calc
    _ ≤ l1 v (fun _ => b) p * d * (E / B) :=
      eval₂Hom_sub_le_l1 (r := fun _ => b) hφ he hx hy
        (fun i => (hxy i).trans_eq (mul_div_cancel₀ E hpos.ne').symm) hp
    _ ≤ (l1 v 1 p * B ^ d) * d * (E / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((l1_const_le v (r := b) hB p).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hp) (apply_nonneg ..)))
        (Nat.cast_nonneg _)) he
    _ = _ := by
      cases d with
      | zero => simp
      | succ d =>
        rw [Nat.succ_sub_one, pow_succ]
        linear_combination (l1 v 1 p * B ^ d * (d.succ : ℝ)) * mul_div_cancel₀ E hpos.ne'
end Seminorm
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_eval₂Hom_sub_le_pow {φ : R →+* S} {x y : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval₂Hom φ x p - eval₂Hom φ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  eval₂Hom_sub_le_pow (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) hφ hB hE hx hy hxy hp
lemma norm_eval_sub_le_pow {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖eval x p - eval y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hE hx hy hxy hp
lemma norm_bind₁_sub_le_pow {x y : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    ‖bind₁ x p - bind₁ y p‖ ≤ ‖p‖ * (d * B ^ (d - 1)) * E :=
  norm_eval₂Hom_sub_le_pow (φ := C) (by simp) hB hE hx hy hxy hp
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
open scoped MvPolynomialNorm
variable {σ τ I J : Type*} {R : Type*} {d : ℕ} {B E : ℝ}
lemma affine_sub [CommRing R] [Fintype σ]
    (M N : Matrix τ σ R) (b c : τ → R) (i : τ) :
    affine M b i - affine N c i = affine (M - N) (b - c) i := by
  simp [affine, sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]
variable [SeminormedCommRing R] [NormOneClass R]
lemma norm_monoEval_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ‖monoEval m x - monoEval m y‖ ≤ d * B ^ (d - 1) * E := by
  have hp : (monomial m (1 : R)).totalDegree ≤ d :=
    (totalDegree_monomial_le ..).trans hm
  simpa [monoEval, eval_monomial] using norm_eval_sub_le_pow hB hE hx hy hxy hp
lemma norm_evalVec_sub_le {x y : σ → R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B)
    (hxy : ∀ i, ‖x i - y i‖ ≤ E)
    (m : Mon σ d) :
    ‖evalVec d x m - evalVec d y m‖ ≤ d * B ^ (d - 1) * E :=
  norm_monoEval_sub_le hB hE hx hy hxy m.le
lemma sum_norm_subMat_sub_le [Fintype J] {f g : τ → MvPolynomial σ R}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B)
    (hfg : ∀ i, ‖f i - g i‖ ≤ E)
    {out : I → τ →₀ ℕ} {inp : J → σ →₀ ℕ} (hi : Function.Injective inp)
    {i : I} (ho : (out i).degree ≤ d) :
    ∑ j, ‖subMat out inp f i j - subMat out inp g i j‖ ≤ d * B ^ (d - 1) * E := by
  simp only [subMat_apply, ← coeff_sub]
  exact (sum_norm_coeff_le hi _).trans (norm_monoEval_sub_le hB hE hf hg hfg ho)
variable [Fintype σ] {M N : Matrix τ σ R} {b c : τ → R}
lemma sum_norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E := by
  apply sum_norm_subMat_sub_le hB hE _ _ _ Mon.val_injective m.le
  · simpa only [norm_affine]
  · simpa only [norm_affine]
  · simpa only [affine_sub, norm_affine]
lemma norm_affMat_sub_le_of_sum
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hM : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B)
    (hN : ∀ i, (∑ j, ‖N i j‖) + ‖c i‖ ≤ B)
    (h : ∀ i, (∑ j, ‖M i j - N i j‖) + ‖b i - c i‖ ≤ E)
    (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n - affMat d N c m n‖ ≤ d * B ^ (d - 1) * E :=
  le_trans (Finset.single_le_sum (f := fun n => ‖affMat d M b m n - affMat d N c m n‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_sub_le_of_sum hB hE hM hN h m)
end OAI.NumberTheory.Transcendence.PolyAction
namespace OAI.NumberTheory.Transcendence.AGL
open PolyAction MvPolynomial
open scoped MvPolynomialNorm
variable {ι : Type*} [Fintype ι] {d : ℕ}
lemma totalDegree_symPoly_le (m n : Mon ι d) :
    (symPoly ι d m n).totalDegree ≤ d := by
  unfold symPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symPoly_le (m n : Mon ι d) :
    ‖symPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
lemma totalDegree_symInvPoly_le (m n : Mon ι d) :
    (symInvPoly ι d m n).totalDegree ≤ d := by
  unfold symInvPoly
  exact (totalDegree_affMat_le (k := 1) (by simp) (by simp) m n).trans (by simp)
lemma norm_symInvPoly_le (m n : Mon ι d) :
    ‖symInvPoly ι d m n‖ ≤ (Fintype.card ι + 1 : ℝ) ^ d := by
  unfold symInvPoly
  exact (norm_affMat_le (B := 1) le_rfl (by simp) (by simp) m n).trans (by simp)
variable {R : Type*} [SeminormedCommRing R] [NormOneClass R]
variable [DecidableEq ι] {g : AGL ι R} {B : ℝ}
lemma norm_sym_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.lin i j)) (fun i => h (.offset i)) m n
lemma norm_sym_inv_le (hB : 1 ≤ B) (h : ∀ j, ‖g.coord j‖ ≤ B)
    (m n : Mon ι d) :
    ‖(sym d g⁻¹).val m n‖ ≤ ((Fintype.card ι + 1 : ℝ) * B) ^ d :=
  norm_affMat_le hB (fun i j => h (.linInv i j)) (fun i => h (.offsetInv i)) m n
end OAI.NumberTheory.Transcendence.AGL
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Span ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Engine ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix MatrixApprox Mobile Arith PolyAction Drive MixedTate.Kalman Filter
open Real (exp log)
open Fintype (card)
namespace Engine
section
irreducible_def small (s : ℕ) : ℕ := 2^(s^120)
irreducible_def large (s : ℕ) : ℕ := 2^(s^11000)
irreducible_def jets (s : ℕ) (B : ℝ) : ℕ :=
  ⌈precision s * B / exp ((s:ℝ)^100)⌉₊
public def cost (ι : Type) [Fintype ι] (d : ℕ) (H : ℝ) : ℝ :=
  d * (card ι + H)
public def regCost (ι : Type) [Fintype ι] (c : Config) (H : ℝ) : ℝ :=
  cost (ι ⊕ ι ⊕ ι) (c.D ι) H
public def actionCost (ι : Type) [Fintype ι] (s : ℕ) : ℝ :=
  (s:ℝ) + s + log (card ι) + s + log (card ι)
public structure Bounds (ι : Type) [Fintype ι] (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) : Prop where
  n_ge : 2 ≤ level s p
  lo_ge : 2 ≤ small s
  lo_ge' : d ≤ small s
  hi_ge : small s ≤ large s
  comparison : cost ι d C ≤ s
  probe : cost ι d d ≤ s
  reads_inv : card (Mon ι d) * (log (card (Mon ι d)) + cost ι d d) ≤ s
  degree : (cfg s p B).D (Mon ι d) * d ≤ large s
  complexity : regCost (Mon ι d) (cfg s p B) (cost ι d 0) ≤ large s
  jets_ge : B ≤ jets s B
  jets_poly : (level s p * large s * large s)^c ≤ jets s B
  aux : ((level s p : ℝ) * large s)^c * jets s B ≤ exp (overhead s B)
  h_ge : (cfg s p B).goodPrec ≤ hcap s B
  height : (c:ℝ) * jets s B * log ((level s p : ℝ) * large s * large s) ≤ hcap s B
  good : (cfg s p B).goodPrec ≤ jets s B
  action : regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) + 1 ≤ ampU s B
  rank : (small s : ℝ)⁻¹ ≤ (cfg s p B).rankRatio
  lo_frame : cost ι d (c * log (small s)) ≤ (cfg s p B).frameBound
  lo_loc : (cfg s p B).stepPrec (hcap s B) ≤ (small s : ℝ) * jets s B
  hi_frame : cost ι d (c * log (large s)) ≤ ampFrame s
  hi_loc : (alphabet s : ℝ)^100 * ampU s B ≤ (large s : ℝ) * jets s B
public def EngineScales : Prop :=
  ∀ (ι : Type) [Fintype ι] (C c S : ℕ),
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s → S ≤ s ∧
      ∀ p : Nat.Primes, p.val ≤ s → ∀ B : ℝ, 1 ≤ B → Bounds ι C c d s p B
end
variable {ι : Type} [Fintype ι] {d : ℕ} {H : ℝ}
lemma cost_nonneg (h : 0 ≤ H) : 0 ≤ cost ι d H := by
  unfold cost
  positivity
lemma card_le_cost (h : 0 ≤ H) :
    (card (Mon ι d) : ℝ) ≤ exp (cost ι d H) := by
  have h' : (d + 1 : ℝ) ^ card ι ≤ exp ((card ι : ℝ)*d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  refine le_trans (by exact_mod_cast Mon.card_le ι d) (h'.trans (Real.exp_le_exp.mpr ?_))
  unfold cost
  rw [mul_comm]
  gcongr
  exact le_add_of_nonneg_right h
lemma le_cost :
    ((card ι + 1) * exp H)^d ≤ exp (cost ι d H) := by
  rw [cost, Real.exp_nat_mul, Real.exp_add]
  gcongr
  exact Real.add_one_le_exp _
variable [DecidableEq ι]
lemma rep_bound {R : Type} [SeminormedCommRing R] [NormOneClass R] {g : AGL ι R}
    (h : 0 ≤ H) (hg : ∀ j, ‖g.coord j‖ ≤ exp H) :
    GLBound (cost ι d H) (rep d g) := by
  constructor <;> intro i j
  · rw [val_rep]
    exact (AGL.norm_sym_inv_le (Real.one_le_exp h) hg j i).trans le_cost
  · rw [← map_inv, val_rep, inv_inv]
    exact (AGL.norm_sym_le (Real.one_le_exp h) hg j i).trans le_cost
lemma shift_bound {x : ι → ℤ} (hx : ∀ i, (x i).natAbs ≤ d) :
    GLBound (cost ι d d) (rep d (AGL.shift x)) := by
  have h (i) : ‖x i‖ ≤ exp d := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact (Nat.cast_le.mpr (hx i)).trans
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  apply rep_bound (by positivity)
  rintro (⟨i, j⟩ | ⟨i, j⟩ | ⟨i⟩ | ⟨i⟩)
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · by_cases hij : i = j <;> simp [AGL.coord, one_apply, hij, Real.exp_nonneg]
  · exact h _
  · simpa [AGL.coord, ← AGL.shift_neg] using h i
section
variable {c : Config}
omit [Fintype ι] in
lemma blocks {R : Type} [CommRing R] (P : R → Prop) (p0 : P 0) (p1 : P 1)
    {M : Matrix ι ι R} (hM : ∀ i j, P (M i j)) :
    ∀ i j : ι ⊕ ι ⊕ ι, P (fromBlocks M 0 0 1 i j)
  | .inl i, .inl j => hM i j
  | .inl _, .inr _ => p0
  | .inr _, .inl _ => p0
  | .inr i, .inr j => by
    by_cases h : i = j
    · simpa [h] using p1
    · simpa [one_apply, h] using p0
lemma reg_bound {R : Type} [SeminormedCommRing R] [NormOneClass R]
    {M : Matrix ι ι R} (h : 0 ≤ H) (hM : MatSmall H M) :
    MatSmall (regCost ι c H) (registerMat c M) := by
  have h0 : ‖(0:R)‖ ≤ exp H := by rw [norm_zero]; positivity
  have h1 : ‖(1:R)‖ ≤ exp H := by rw [norm_one]; exact Real.one_le_exp h
  intro i j
  refine le_trans ?_ le_cost
  apply norm_affMat_le (Real.one_le_exp h) _ (fun _ => h0)
  exact blocks (fun x => ‖x‖ ≤ exp H) h0 h1 hM
lemma reg_degree {σ : Type} {k : ℕ} {M : Matrix ι ι (MvPolynomial σ ℤ)}
    (hM : ∀ i j, (M i j).totalDegree ≤ k) (i j) :
    (registerMat c M i j).totalDegree ≤ c.D ι * k :=
  totalDegree_affMat_le
    (blocks (fun p : MvPolynomial σ ℤ => p.totalDegree ≤ k) (by simp) (by simp) hM)
    (by simp) i j
lemma map_reg {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix ι ι R) :
    (registerMat c M).map φ = registerMat c (M.map φ) := by
  simp [registerMat, map_affMat_linear, fromBlocks_map]
public def request (d : ℕ) (c : Config) :
    AGL ι ℂ →* Matrix (Joint (Mon ι d) c) (Joint (Mon ι d) c) ℂ where
  toFun g := registerMat c (rep d g).val
  map_one' := by simp [registerMat, fromBlocks_one]
  map_mul' g h := by simp [registerMat, ← affMat_mul_linear, fromBlocks_multiply]
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma request_small {A : ℕ} (hd : c.D (Mon ι d) * d ≤ A)
    (h : regCost (Mon ι d) c (cost ι d 0) ≤ A) : SmallRep A (request (ι := ι) d c) := by
  have h0 : 0 ≤ cost ι d 0 := cost_nonneg le_rfl
  have h' := Real.exp_le_exp.mpr h
  refine ⟨(card_le_cost h0).trans h', ?_⟩
  intro i j
  refine ⟨registerMat c (AGL.symInvPoly ι d)ᵀ i j, ?_, ?_, ?_⟩
  · refine (reg_degree ?_ i j).trans hd
    exact fun i j => AGL.totalDegree_symInvPoly_le j i
  · rw [← MvPolynomial.norm_eq_sum]
    refine (reg_bound h0 ?_ i j).trans h'
    intro i j
    refine (AGL.norm_symInvPoly_le j i).trans ?_
    simpa only [Real.exp_zero, mul_one] using le_cost (ι := ι) (d := d) (H := 0)
  · intro g
    change ((registerMat c (AGL.symInvPoly ι d)ᵀ).map
      (MvPolynomial.aeval g.coord).toRingHom) i j = registerMat c (rep d g).val i j
    rw [map_reg, transpose_map, val_rep]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AGL.map_symInvPoly]
end
public def paths (x : Mon ι d → ι → ℤ) (a : Mon ι d) : GL (Mon ι d) ℤ :=
  rep d (AGL.shift (x a))
lemma exists_probes :
    ∃ x : Mon ι d → ι → ℤ, (∀ a i, (x a i).natAbs ≤ d) ∧
      IsUnit (reads 0 (paths x)).det := by
  let G : Finset ℂ := (Finset.range (d+1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hd (i : ι) : MvPolynomial.degreeOf i (1 : MvPolynomial ι ℂ) + d < G.card := by
    simp [G]
  obtain ⟨y, hy, b, hb⟩ := exists_basis_evalVec
    (span_evalVec_grid {y : ι → ℂ | ∀ i, y i ∈ G} (fun _ => G) 1 one_ne_zero hd
      (fun _ h _ => h))
  have h (a : Mon ι d) (i : ι) : ∃ z : ℤ, z.natAbs ≤ d ∧ (z:ℂ) = y a i := by
    obtain ⟨m, hm, e⟩ := Finset.mem_map.mp (hy a i)
    refine ⟨m, ?_, ?_⟩
    · simpa using hm
    · simpa using e
  choose z hz ez using h
  refine ⟨fun a => -(z a), ?_, ?_⟩
  · simpa using hz
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
  convert b.linearIndependent using 1
  ext a i
  change Int.castRingHom ℂ ((rep d (AGL.shift (-z a))).val 0 i) = b a i
  rw [hb, rep_shift_read, map_evalVec]
  simp [ez]
lemma reads_inverse {T : ι → GL ι ℤ} {r : ι}
    (h : 0 ≤ H) (hT : ∀ a, GLBound H (T a)) (hu : IsUnit (reads r T).det) :
    MatSmall (card ι * (log (card ι) + H)) (reads r T)⁻¹ := by
  have hm : MatSmall H (reads r T) := fun a i => (hT a).complex.mat r i
  have hd : exp (-0) ≤ ‖(reads r T).det‖ := by
    let det := (Matrix.of (fun a i => (T a).val r i)).det
    have e : (det : ℂ) = (reads r T).det :=
      (Int.castRingHom ℂ).map_det _
    have hne : det ≠ 0 := by
      intro h
      rw [h, Int.cast_zero] at e
      exact hu.ne_zero e.symm
    rw [← e, neg_zero, Real.exp_zero, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  simpa only [zero_add] using hm.inv h hd
variable {K : IntermediateField ℚ ℂ}
public structure Kit (V : Vertex K ι) (C c d s : ℕ) (p : Nat.Primes) (B : ℝ) where
  bounds : Bounds ι C c d s p B
  comparison : GLBound s (lin d V.P)
  x : Mon ι d → ι → ℤ
  hx : ∀ a i, (x a i).natAbs ≤ d
  unit : IsUnit (reads 0 (paths x)).det
  D : Deck K ι (level s p)
  good : D.Good V c (large s)
  gate : Gate V D (request d (cfg s p B)) 1 c (large s) (large s) (jets s B)
variable {V : Vertex K ι} {C c s : ℕ} {p : Nat.Primes} {B : ℝ}
namespace Kit
variable (t : Kit V C c d s p B)
public abbrev Aux := t.D.H × Fin (jets s B)
public def y (v : Bool) (a : (Mon ι d)) : ι → ℤ :=
  if v then -t.x a else t.x a
lemma y_bound (v a i) : (t.y v a i).natAbs ≤ d := by
  cases v <;> simpa [y] using t.hx a i
public def cube (v : Bool) (a : (Mon ι d)) : Cube ι (large s) :=
  ⟨t.y v a, fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans t.bounds.hi_ge⟩
public def w : World (Mon ι d) (cfg s p B) t.Aux where
  P _ := lin d V.P
  r := 0
  handle _ i := rep d (t.D.frame i.1)
  Param := Unit
  move v a := (t.gate.mat (t.cube v a)).map MvPolynomial.C
  H := hcap s B
lemma atPlace {R : Type} [CommRing R] (σ : qbar →+* R) (u v a) :
    t.w.atPlace σ u v a = (t.gate.mat (t.cube v a)).map σ := by
  ext i j
  exact MvPolynomial.eval₂Hom_C σ u _
lemma valid : t.w.Valid where
  P_bound _ := t.comparison
  reader := lin_reader d V.P
  H_ge := t.bounds.h_ge
  height := by
    apply Charge.of_tuple _ (t.gate.height.trans t.bounds.height)
    intro v h _ hv u _ v' a
    rw [t.atPlace]
    exact fun i j => hv (t.cube v' a, i, j)
lemma card_le : (card t.Aux : ℝ) ≤ exp (overhead s B) := by
  simp only [Aux, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  refine le_trans ?_ t.bounds.aux
  gcongr
  exact_mod_cast t.good.card
lemma remarks (σ : GK K) :
    t.w.Remarks σ (lin d (V.galMod (level s p) σ)) := by
  let g := V.galMod (level s p) σ
  let π : Equiv.Perm t.Aux := (t.D.gal σ).prodCongr (Equiv.refl _)
  have hh (v i) : t.w.handle v (π i) * 1 = lin d g * t.w.handle v i := by
    rw [mul_one]
    change rep d (t.D.frame (t.D.gal σ i.1)) =
      rep d (AGL.linear g) * rep d (t.D.frame i.1)
    rw [t.good.frame_gal, map_mul]
  refine ⟨fun _ => π, ⟨lin d g, 1, hh _, hh _, lin_reader d g⟩, ?_⟩
  intro u hu
  refine ⟨u, hu, fun v a => ?_⟩
  rw [atPlace, atPlace]
  ext i j
  exact congrArg refHom (t.gate.invariant (t.cube v a) σ
    i.1.1 i.1.2 i.2 j.1.1 j.1.2 j.2)
lemma action (v) (g : AGL ι ℤ) :
    request d (cfg s p B) (V.dR g) =
      registerMat (cfg s p B) (t.w.action v (rep d g)).val := by
  refine congrArg (fun a : GL (Mon ι d) ℂ => registerMat (cfg s p B) a.val)
    (show rep d (V.dR g) = t.w.action v (rep d g) from ?_)
  have e : V.dR g =
      AGL.linear V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear V.P)⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, ← map_rep]
  rfl
public def T (v : Bool) (a : (Mon ι d)) := rep d (AGL.shift (t.y v a))
public def perm (v : Bool) (a : (Mon ι d)) : Equiv.Perm t.Aux :=
  (t.D.move (t.y v a)).prodCongr (Equiv.refl _)
lemma T_true (a) : t.T true a = (t.T false a)⁻¹ := by
  simp [T, y, AGL.shift_neg]
lemma perm_true (a) : t.perm true a = (t.perm false a).symm := by
  have h0 := t.good.move_add 0 0
  rw [add_zero] at h0
  have h0' : t.D.move 0 = 1 := mul_left_cancel (h0.symm.trans (mul_one _).symm)
  have h : t.D.move (t.y true a) = (t.D.move (t.y false a))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← t.good.move_add]
    simpa [y] using h0'
  unfold perm
  rw [h]
  rfl
lemma T_bound (v a) : GLBound s (t.T v a) :=
  (shift_bound (t.y_bound v a)).mono t.bounds.probe
lemma handle (v a i) :
    t.w.handle (!v) (t.perm v a i) = glCast _ (t.T v a) * t.w.handle v i := by
  change rep d (t.D.frame (t.D.move (t.y v a) i.1)) =
    glCast _ (rep d (AGL.shift (t.y v a))) * rep d (t.D.frame i.1)
  rw [t.good.frame_move, map_mul, glCast, map_rep, AGL.map_shift]
  rfl
lemma ref (u v a) :
    MatSmall (-((jets s B) : ℝ)) (t.w.atPlace refHom u v a - t.w.ideal v (t.T v a) (t.perm v a)) := by
  have e : t.D.ideal V (request d (cfg s p B)) (jets s B) (t.y v a) =
      t.w.ideal v (t.T v a) (t.perm v a) := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    simp [Deck.ideal, World.ideal, perm, t.action v, T]
  rw [← e, t.atPlace]
  simpa only [Nat.cast_one, one_mul] using! t.gate.ref (t.cube v a)
lemma goodAt (u) : t.w.GoodAt u := by
  have rk : 0 ≤ ((cfg s p B)).moveRank (Mon ι d) t.Aux := by
    unfold Config.moveRank Config.rankRatio
    positivity
  have near := fun v a => (t.ref u v a).near.mono rk (neg_le_neg t.bounds.good)
  refine ⟨t.T false, t.perm false, t.T_bound false, ?_, t.handle false, near false, ?_⟩
  · have hT (a) : GLBound (cost ι d d) (paths t.x a) := shift_bound (t.hx a)
    have h0 : 0 ≤ cost ι d d := cost_nonneg (by positivity)
    exact ⟨_, (reads_inverse h0 hT t.unit).mono t.bounds.reads_inv, nonsing_inv_mul _ t.unit⟩
  · intro a
    rw [← t.T_true, ← t.perm_true]
    exact near true a
lemma smallAt (u v a) :
    MatSmall (ampU s B) (t.w.atPlace refHom u v a) := by
  have ha : GLBound (actionCost (Mon ι d) s) (t.w.action v (t.T v a)) :=
    (t.comparison.mul (t.T_bound v a).complex).mul t.comparison.inv
  have ha0 : 0 ≤ actionCost (Mon ι d) s := by
    have hl : 0 ≤ log (card (Mon ι d)) := Real.log_natCast_nonneg _
    unfold actionCost
    positivity
  have hi : MatSmall (regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s)) (t.w.ideal v (t.T v a) (t.perm v a)) := by
    intro i j
    simp only [World.ideal, of_apply]
    split
    · exact reg_bound ha0 ha.mat _ _
    · rw [norm_zero]
      positivity
  have h := (t.ref u v a).add hi
  rw [sub_add_cancel, max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    (show 0 ≤ regCost (Mon ι d) (cfg s p B) (actionCost (Mon ι d) s) from cost_nonneg ha0))] at h
  exact h.mono t.bounds.action
public def frames (R : ℕ) (_v : Bool) (i : t.Aux) : GL (Mon ι d) ℤ := rep d (t.D.tile R i.1)
lemma frames_handle {R : ℕ} (v : Bool) (i j : t.Aux)
    (h : t.D.center R i.1 = t.D.center R j.1) :
    glCast _ (t.frames R (!v) i * (t.frames R v j)⁻¹) =
      t.w.handle (!v) i * (t.w.handle v j)⁻¹ := by
  unfold frames glCast
  rw [map_mul, map_inv, map_rep, map_rep]
  change _ = rep d (t.D.frame i.1) * (rep d (t.D.frame j.1))⁻¹
  unfold Deck.center at h
  rw [inv_mul_eq_iff_eq_mul] at h
  rw [h, map_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel_right]
lemma localAt {R : ℕ} (hl : small s ≤ R) (hu : R ≤ large s) {F P : ℝ}
    (hf : cost ι d (c * log R) ≤ F) (hp : P ≤ (R:ℝ)*(jets s B)) (u) : t.w.LocalAt u F P := by
  have hrs : 0 < (small s : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) t.bounds.lo_ge
  have hr := t.bounds.lo_ge.trans hl
  have hl' : (small s : ℝ) ≤ R := by exact_mod_cast hl
  refine ⟨t.frames R, ?_, ?_⟩
  · intro v i
    have hh : 0 ≤ (c:ℝ)*log R :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    refine (rep_bound hh ?_).mono hf
    intro j
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
      Real.exp_nat_mul, Real.exp_log (hrs.trans_le hl')]
    exact_mod_cast t.good.small hr hu _ _
  intro v a
  obtain ⟨M, hm, near⟩ := t.gate.loc (t.cube v a) hr hu
    (fun i => ((t.y_bound v a i).trans t.bounds.lo_ge').trans hl)
  choose z hz he using hm
  let U : Matrix t.Aux t.Aux ℂ := .of fun i j => z i.1 i.2 j.1 j.2
  refine ⟨U, fun i j h => t.frames_handle v i j (hz i.1 i.2 j.1 j.2 h), ?_⟩
  have e : M = t.w.fromFrames v (t.frames R) U := by
    ext ⟨⟨i,r⟩,i'⟩ ⟨⟨j,r'⟩,j'⟩
    rw [he, t.action v, map_mul, map_inv]
    rfl
  rw [← e, t.atPlace]
  refine near.mono ?_ (neg_le_neg hp)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_anti₀ hrs hl').trans t.bounds.rank) (by positivity)
lemma inputs : WorldInputs t.w ((lin d).comp (V.galMod (level s p))) where
  card_le := t.card_le
  valid := t.valid
  capped := le_rfl
  localizes u _ := t.localAt le_rfl t.bounds.hi_ge t.bounds.lo_frame t.bounds.lo_loc u
  remarks := t.remarks
lemma goodAmp : t.w.GoodAmp (ampFrame s) (ampU s B) :=
  ⟨0, t.goodAt 0, t.smallAt 0,
    t.localAt t.bounds.hi_ge le_rfl t.bounds.hi_frame t.bounds.hi_loc 0⟩
end Kit
public def Supported (s : ℕ) (p : Nat.Primes) (B : ℝ) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (w : World ι (cfg s p B) J), w.P false = P ∧ WorldInputs w gal ∧
      w.GoodAmp (ampFrame s) (ampU s B)
lemma Kit.supported (t : Kit V C c d s p B) (hb : 1 ≤ B) :
    Supported s p B (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  have hm : 1 ≤ jets s B := by exact_mod_cast hb.trans t.bounds.jets_ge
  have : NeZero (jets s B) := ⟨Nat.ne_of_gt hm⟩
  exact ⟨t.Aux, inferInstance, inferInstance, inferInstance, t.w, rfl, t.inputs, t.goodAmp⟩
variable {Q : Prop}
public def Supply (Q : Prop) (P : GL ι ℂ)
    (gal : GK K →* GL ι (ZMod (level s p))) : Prop :=
  ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧ ∀ B ≥ B₀, Supported s p B P gal
lemma supply_lin (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (lin d V.P) ((lin d).comp (V.galMod (level s p))) := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ j, ‖(AGL.linear V.P).coord j‖ ≤ exp C := by
    obtain ⟨b, hb⟩ := (Set.finite_range (fun j => ‖(AGL.linear V.P).coord j‖)).bddAbove
    refine ⟨⌈log b⌉₊, fun j => ?_⟩
    exact (hb (Set.mem_range_self j)).trans (Real.le_exp_of_log_le (Nat.le_ceil _))
  obtain ⟨c, _, decks⟩ := hv 1
  obtain ⟨k, hk⟩ := sc ι C c (max S p.val)
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, bd⟩ := hk d s hs
  obtain ⟨hs, hp⟩ := max_le_iff.mp hs
  have h₀ := bd p hp 1 le_rfl
  have hi := h₀.lo_ge.trans h₀.hi_ge
  obtain ⟨D, hD⟩ := decks h₀.n_ge hi
  refine ⟨hs, hp, max 1 D.threshold, le_max_left _ _, ?_, ?_⟩
  · intro hQ
    simp [hD.quant hQ]
  intro B hb
  obtain ⟨hb, ht⟩ := max_le_iff.mp hb
  have h := bd p hp B hb
  have ht' : D.threshold ≤ jets s B := by exact_mod_cast ht.trans h.jets_ge
  obtain ⟨g⟩ := hD.gate hi h.jets_poly ht' (request_small h.degree h.complexity)
  obtain ⟨x, hx, hu⟩ := exists_probes (ι := ι) (d := d)
  have cmp := (rep_bound (Nat.cast_nonneg _) hC).mono h.comparison
  exact Kit.supported ⟨h, cmp, x, hx, hu, D, hD.toGood, g⟩ hb
lemma supply_rho [Closure] (sc : EngineScales) (hv : V.Ready Q) (p : Nat.Primes) (S : ℕ) :
    ∃ k : ℕ, ∀ d s : ℕ, (d+2)^k ≤ s →
      S ≤ s ∧ p.val ≤ s ∧ Supply Q (rho d V.P) ((rho d).comp (V.galMod (level s p))) := by
  obtain ⟨k, hk⟩ := supply_lin sc (hv.copies ι) p S
  refine ⟨k, fun d s hs => ?_⟩
  have e : (rho d).comp (V.galMod (level s p)) =
      (lin d).comp ((V.copies ι).galMod (level s p)) := by
    refine MonoidHom.ext (fun σ => ?_)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Vertex.copies_galMod]
    rfl
  rw [e]
  exact hk d s hs
lemma continuous_rho (hv : Continuous V.gal) (d s : ℕ) (p : Nat.Primes) :
    Continuous ((rho d).comp (V.galMod (level s p))) :=
  Continuous.comp (g := rho d) continuous_of_discreteTopology (V.continuous_galMod hv _)
end Engine
open Engine
theorem DAmp.assemblyStep [Closure] (sc : EngineScales)
    (law : AmpLaw) : DAmp := by
  obtain ⟨S, hl⟩ := eventually_atTop.mp law
  intro K _ ι _ _ V Q hv hc
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨k, hk⟩ := supply_rho sc hv p S
  refine ⟨k, fun d s hs => ?_⟩
  obtain ⟨hs, hp, B₀, h₀, hQ, sup⟩ := hk d s hs
  refine ⟨B₀, h₀, hQ, ?_⟩
  intro B hB L _ hL
  apply lower_of_ne
  intro B' hB'
  obtain ⟨J, _, _, _, w, e, input, good⟩ := sup B' (hB.trans hB')
  rw [← e]
  let inc := Subgroup.inclusion (GK_antitone hL)
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  exact hl s hs p B' L _ _ w (((rho d).comp (V.galMod (level s p))).comp inc)
    hp ((continuous_rho hc d s p).comp hinc)
    { input with remarks := fun σ => input.remarks (inc σ) } good
end OAI.NumberTheory.Transcendence.LoopD
end
end

namespace OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1_H3_R1

def H1 : Prop := OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales ∧
  OAI.NumberTheory.Transcendence.LoopD.WorldScales
def H2 : Prop := OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw
def H3 : Prop := OAI.NumberTheory.Transcendence.Drive.Closure →
  OAI.NumberTheory.Transcendence.LoopD.Engine.EngineScales →
  OAI.NumberTheory.Transcendence.LoopD.WorldScales →
  OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple →
  OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw →
  OAI.NumberTheory.Transcendence.LoopD.DQual
def H4 : Prop := OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1.H3 :=
  fun h1 h2 h3 h4 hClos => h3 hClos h1.1 h1.2 h4 h2

end OMA.R_RiemannZetaValues_transcendental_three_R2_H1_R1_H1_R1_H3_R1
