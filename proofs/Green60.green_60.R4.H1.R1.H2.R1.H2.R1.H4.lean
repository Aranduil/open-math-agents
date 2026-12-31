import OMAReductions.R_Green60_green_60_R4_H1_R1_H2_R1_H2_R1
 
/-!
以下引理改编自 OpenAI, openai/math（Apache-2.0），版本 0a7d702ba75db81ba09de7600adeefcd637588c1。
合并原模块并展开局部记号，适配 Lean 4.33.1。每段前附原模块名。
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
-/

-- OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
public structure GloballyValuedField (K : Type) [Field K] (V : Type) [MeasurableSpace V] where
  μ : Measure V
  abs : V → AbsoluteValue K ℝ
  nonarch (v) : IsNonarchimedean (abs v)
  integrable (x : K) : Integrable (fun v => Real.log (abs v x)) μ
  prod_eq (x : K) : ∫ v, Real.log (abs v x) ∂μ = 0
  small : Countable K ∨ ∀ s : Set V, MeasurableSet s
variable {K : Type} [Field K]
public structure UltrametricSeminorm (v : AbsoluteValue K ℝ) (E : Type) [AddCommGroup E] [Module K E] where
  toFun : E → ℝ
  nonneg' (x) : 0 ≤ toFun x
  add_le' (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)
  smul' (a : K) (x) : toFun (a • x) = v a * toFun x
namespace UltrametricSeminorm
variable {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
public instance : FunLike (UltrametricSeminorm v E) E ℝ where
  coe := toFun
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ h; cases h; rfl

lemma ext (p q : UltrametricSeminorm v E) (h : ∀ x, p x = q x) : p = q := DFunLike.ext p q h
lemma nonneg (p : UltrametricSeminorm v E) (x) : 0 ≤ p x := p.nonneg' x
lemma add_le (p : UltrametricSeminorm v E) (x y) : p (x+y) ≤ max (p x) (p y) := p.add_le' ..
lemma smul (p : UltrametricSeminorm v E) (a : K) (x) : p (a • x) = v a * p x := p.smul' ..
@[simp]
lemma zero (p : UltrametricSeminorm v E) : p 0 = 0 := by simpa using p.smul 0 0
public def comp {F : Type} [AddCommGroup F] [Module K F] (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) : UltrametricSeminorm v F where
  toFun x := p (f x)
  nonneg' _ := p.nonneg _
  add_le' _ _ := by rw [map_add]; apply p.add_le
  smul' _ _ := by rw [map_smul]; apply p.smul
public def det {ι : Type} [Fintype ι] (p : UltrametricSeminorm v E) (x : ι → E) : ℝ := by
  classical
  exact ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i)
public def Nondegenerate (p : UltrametricSeminorm v E) : Prop :=
  ∀ f : E →ₗ[K] K, ∃ C : ℝ, ∀ x, v (f x) ≤ C * p x
end UltrametricSeminorm
variable {V : Type} [MeasurableSpace V]
public def AdelicMetric (G : GloballyValuedField K V) (E : Type) [AddCommGroup E] [Module K E] :=
  ∀ v : V, UltrametricSeminorm (G.abs v) E
namespace AdelicMetric
variable {G : GloballyValuedField K V} {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
example (m : AdelicMetric G E) (v : V) (x : E) : ℝ := m v x
public structure Good (m : AdelicMetric G E) : Prop where
  measurable (x : E) : AEMeasurable (fun v => m v x) G.μ
  bounded (x : E) : ∃ g : V → ℝ, Integrable g G.μ ∧ ∀ᵐ v ∂G.μ, m v x ≤ Real.exp (g v)
  lower (f : E →ₗ[K] K) : ∃ g : V → ℝ, Integrable g G.μ ∧
    ∀ᵐ v ∂G.μ, ∀ x, G.abs v (f x) ≤ Real.exp (g v) * m v x
public def comp (m : AdelicMetric G E) (f : F →ₗ[K] E) : AdelicMetric G F := fun v => (m v).comp f
public def sub (m : AdelicMetric G E) (S : Submodule K E) : AdelicMetric G S := m.comp S.subtype
variable [FiniteDimensional K E]
public def deg (m : AdelicMetric G E) : ℝ :=
  - ∫ v, Real.log ((m v).det (finBasis K E)) ∂G.μ
public def MaxLE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, (m.sub S).deg ≤ r * finrank K S
public def MinGE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, r * ((finrank K E : ℝ) - finrank K S) ≤ m.deg - (m.sub S).deg
end AdelicMetric
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.JacobianControl
section
section
noncomputable section
open MeasureTheory Module
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {K V : Type} [Field K] [MeasurableSpace V]
public structure Steps (G : GloballyValuedField K V) (τ : V → ℝ) : Prop where
  meas : AEMeasurable τ G.μ
  nonneg : ∀ᵐ v ∂G.μ, 0 ≤ τ v
  discrete : ∀ᵐ v ∂G.μ, ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ τ v ≤ Real.log (G.abs v x)
public def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v
public def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
section
section
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι F K : Type} [Field F] [Field K]
namespace ArithmeticLimit
public def Controlled (u : Ultrafilter ι) {α : ι → Type} (ρ c : (Σ i, α i) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in u, ∀ x, |c ⟨i, x⟩| ≤ C * ρ ⟨i, x⟩
public def step {L : Type} [Field L] [NumberField L] (w : Place L) : ℝ :=
  w.base.elim 0 fun p ↦ Real.log p.val
public def restrict {V : Type} [MeasurableSpace V] (G : GloballyValuedField F V) (σ : K →+* F) :
    GloballyValuedField K V where
  μ := G.μ
  abs v := (G.abs v).comp σ.injective
  nonarch v x y := by
    change G.abs v (σ (x + y)) ≤ _
    rw [map_add]
    exact G.nonarch v _ _
  integrable x := G.integrable (σ x)
  prod_eq x := G.prod_eq (σ x)
  small := G.small.imp (fun (_hc : Countable F) ↦ σ.injective.countable) id
public def RationalImage (u : Ultrafilter ι) {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) (σ : K →+* F) : Prop :=
  ∀ x, ∃ y : ι → ℚ, Ultrafield.mk (fun i ↦ (y i : N i)) = φ (σ x)
end ArithmeticLimit
open ArithmeticLimit
public structure ArithmeticLimit (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N) where
  V : Type
  [meas : MeasurableSpace V]
  G : GloballyValuedField F V
  spot : V → Ultrafilter (Σ i, Place (N i))
  proj (v) : Tendsto (fun z : Σ i, Place (N i) ↦ z.1) (spot v) u
  scl : (Σ i, Place (N i)) → ℝ
  scl_pos (z) : 0 < scl z
  τ : V → ℝ
  τ_nonneg (v) : 0 ≤ τ v
  τ_meas : Measurable τ
  τ_lim (v) :
    Tendsto (fun z ↦ step z.2 / scl z) (spot v) (𝓝 (τ v)) ∨
    τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / scl z) (spot v) atTop
  ρ : (Σ i, Place (N i)) → ℝ
  ρ_nonneg (z) : 0 ≤ ρ z
  ctrl {x X} (hX : Ultrafield.mk X = φ x) :
    Controlled u ρ (fun z ↦ Real.log (z.2.abv (X z.1)))
  val_lim (v) {x X} (hX : Ultrafield.mk X = φ x) :
    Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / scl z) (spot v) (𝓝 (Real.log (G.abs v x)))
  trivial_nat (v) (n : ℕ) (hn : n ≠ 0) : G.abs v (n : F) = 1
  integral {c} (hc : Controlled u ρ c) :
    ∃ g, Integrable g G.μ ∧ (∀ v, Tendsto (fun z ↦ c z / scl z) (spot v) (𝓝 (g v))) ∧
      Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
        (𝓝 (∫ v, g v ∂G.μ))
public instance arMeas {u : Ultrafilter ι} {h : ι → ℝ} {N : ι → Type} [∀ i, Field (N i)]
    [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N} (L : ArithmeticLimit u h N φ) :
    MeasurableSpace L.V := L.meas
public def ArithmeticLimit.Jacobian {u : Ultrafilter ι} {h : ι → ℝ} {N : ι → Type} [∀ i, Field (N i)]
    [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N} (L : ArithmeticLimit u h N φ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : K →+* F), RationalImage u φ σ →
    (restrict L.G σ).Steps L.τ ∧ (restrict L.G σ).LogJac ℚ L.τ
public def ArithmeticLimitTheorem : Prop :=
  ∀ {ι F : Type} [Field F] [Countable F] (u : Ultrafilter ι) (h : ι → ℝ)
    (N : ι → Type) [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (φ : F →+* Ultrafield u N),
    Tendsto h u atTop →
    (∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) →
    ∃ L : ArithmeticLimit u h N φ, L.Jacobian
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorCriterion
section
open MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
public def TensorBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∀ (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ Derivation k K K) K), t ≠ 0 →
    ∀ (g : V → ℝ), Integrable g G.μ →
    (∀ᵐ v ∂G.μ, ∀ d : ι → Derivation k K K,
      (∀ i x, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d i x / x) ≤ 1) →
      G.abs v (t d) ≤ Real.exp (g v)) →
    0 ≤ ∫ v, g v ∂G.μ
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Geometry.Boundary.LogarithmicJacobian
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith
open Filter
public def charge {I : Type} (v : Place ℚ) (y : I → ℚ) : ℝ := by
  classical
  exact match v with
  | .inf _ => 0
  | .fin v => if ∀ i, v.abv (y i) = 1 then 0 else Real.log (v.resPrime.val : ℝ)
public def RationalLogJacobianBound : Prop :=
  ∀ (S : Type) (u : Ultrafilter S) (H : S → ℝ), Tendsto H (u : Filter S) atTop →
  ∀ (E : Type) [Field E] [Algebra ℚ E]
    (φ : E →+* Germ (u : Filter S) ℚ) (ev : E → S → ℚ),
    (∀ a, φ a = (ev a : Germ (u : Filter S) ℚ)) →
    (∀ a, ∃ C : ℝ, ∀ᶠ s in (u : Filter S), height (ev a s) ≤ C * H s) →
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → E),
    AlgebraicIndependent ℚ x →
    IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  ∀ (b : Module.Basis I E Ω[E⁄ℚ]) (A : Type) [Fintype A] [Nonempty A]
    (y : A → I → E) (j : A → E),
    (∀ a, j a = b.det (fun i => dlog ℚ (y a i))) →
    (∀ a, j a ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in (u : Filter S), ∀ c : Place ℚ → A,
      ∑ᶠ v : Place ℚ, (Real.log (v.abv (ev (j (c v)) s)) -
        charge v (fun i => ev (y (c v) i) s)) ≤ ε * H s
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

open OAI.NumberTheory.Vojta.Geometry


 
/-!
以下引理改编自 OpenAI, openai/math（Apache-2.0），版本 0a7d702ba75db81ba09de7600adeefcd637588c1。
合并原模块并展开局部记号，适配 Lean 4.33.1。每段前附原模块名。
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
-/

private lemma finsum_le_finsum {α : Type*} {f g : α → ℝ}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (h : ∀ x, f x ≤ g x) : ∑ᶠ x, f x ≤ ∑ᶠ x, g x := by
  classical
  let S := (hf.union hg).toFinset
  have hs : Function.support f ⊆ ↑S := fun x hx => ((hf.union hg).mem_toFinset).mpr (Or.inl hx)
  have ht : Function.support g ⊆ ↑S := fun x hx => ((hf.union hg).mem_toFinset).mpr (Or.inr hx)
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum_of_support_subset _ ht]
  exact Finset.sum_le_sum fun x _ => h x

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith Module
variable {K : Type} [Field K] [NumberField K]
variable {I : Type}
public def Marks (r : ℕ) (x : I → K) : Prop :=
  ∀ v : FinPlace K,
    (v.abv r = 1 ∧ ∀ i, x i ≠ 0 → v.abv (x i) = 1) ∨
    v.abv r = (v.resPrime.val : ℝ)⁻¹
private lemma abv_one (v : FinPlace K) {n : ℕ} (h : ¬ v.resPrime.val ∣ n) :
    v.abv n = 1 := by
  refine le_antisymm (v.isNonarchimedean.apply_natCast_le_one)
    (le_of_not_gt fun hv => h ?_)
  rw [← v.natCast_mem, ← v.abv_lt_one_iff, NumberField.RingOfIntegers.coe_eq_algebraMap,
    map_natCast]
  exact hv
private lemma marks_of_denom {x : I → K} {D : ℕ} (hd : 0 < D)
    (h : ∀ j, IsIntegral ℤ (D * Sum.elim x (fun i => (x i)⁻¹) j)) :
    Marks (∏ p ∈ D.primeFactors, p) x := by
  intro v
  by_cases hv : v.resPrime.val ∣ D
  · right
    rw [Nat.cast_prod, map_prod]
    rw [Finset.prod_eq_single_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, hv, hd.ne'⟩)]
    · exact v.abv_resPrime
    · intro q hq hne
      exact abv_one v fun e => hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property
        (Nat.prime_of_mem_primeFactors hq)).mp e).symm
  left
  refine ⟨abv_one v (fun e => hv (dvd_trans e (Nat.prod_primeFactors_dvd D))), ?_⟩
  intro i hi
  have h' j := (FinPlace.isIntegral_iff _).mp (h j) v
  simp only [map_mul, abv_one v hv, one_mul] at h'
  refine le_antisymm (h' (.inl i)) ?_
  have h'' : v.abv ((x i)⁻¹) ≤ 1 := h' (.inr i)
  rwa [map_inv₀, inv_le_one_iff₀, or_iff_right (v.abv.pos hi).not_ge] at h''
public lemma exists_marker [Fintype I] (x : I → K) :
    ∃ r, 0 < r ∧ Marks r x ∧
      height (r : K) ≤ finrank ℚ K * (2 * ∑ i, height (x i)) := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  obtain ⟨D, hd, hd₁, hd₂⟩ := Place.exists_denominator y (Set.finite_range _)
  let r := ∏ p ∈ D.primeFactors, p
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd D) hd
  refine ⟨r, hr, marks_of_denom hd hd₂, ?_⟩
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
  have hr₂ : (r : ℝ) ≤ D :=
    Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd D))
  rw [← Int.cast_natCast r, height_intCast, Int.norm_natCast, max_eq_right hr₁]
  refine ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hr₁)).mpr (hr₂.trans hd₁)).trans ?_
  rw [← div_le_iff₀' (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K))),
    ← affineHeight_eq (Set.finite_range _)]
  refine (affineHeight_le_sum y).trans_eq ?_
  rw [Fintype.sum_sum_type, two_mul]
  simp only [y, Sum.elim_inl, Sum.elim_inr, height_inv]
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
section
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith Filter
public def tests {G I K : Type} [Sub K] (x : G → I → K) :
    G × I ⊕ G × G × I → K
  | .inl (g, j) => x g j
  | .inr (g, h, j) => x g j - x h j
variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]
public structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →+* N i
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)
namespace Witness
variable {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ}
  {I : Type} {x : I → K} (W : Witness u eval H x)
public instance wfieldN : ∀ i, Field (W.N i) := W.fieldN
public instance wnfN : ∀ i, NumberField (W.N i) := W.nfN
public instance wgroup : Group W.G := W.group
public instance wfin : Fintype W.G := W.fin
public instance wfieldE : Field W.E := W.fieldE
public instance wcharE : CharZero W.E := W.charE
public instance wfgE : Algebra.EssFiniteType ℚ W.E := W.fgE
public instance wact : MulSemiringAction W.G W.E := W.act
public instance wfieldL : Field W.L := W.fieldL
public instance wcharL : CharZero W.L := W.charL
public instance walg : Algebra W.L W.E := W.alg
public instance wfinite : FiniteDimensional W.L W.E := W.finite
end Witness
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Polynomial
section Normed
variable {K : Type*} [NormedField K] {P : K[X]} {x : K}
lemma norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, ‖P.coeff i‖ ≤ a * ‖P.leadingCoeff‖) :
    ‖x‖ ≤ 2 * a := by
  have hl : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  have hc : ‖x‖ < (P.cauchyBound : ℝ) := hx.norm_lt_cauchyBound hp
  refine hc.le.trans ?_
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, two_mul]
  refine add_le_add ((div_le_iff₀ hl).mpr ?_) ha
  have hnn := mul_nonneg (zero_le_one.trans ha) hl.le
  exact (NNReal.coe_le_coe (r₂ := ⟨_, hnn⟩)).mpr
    (Finset.sup_le (fun i _ ↦ h i))
private lemma log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    log ‖x‖ ≤ 2 * a + log 2 := by
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hx0), add_comm, exp_add, exp_log (by norm_num)]
  refine norm_root_le hp hx fun i ↦ ?_
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← exp_log (norm_pos_iff.mpr hl), ← exp_add]
  by_cases hi : P.coeff i = 0
  · simp [hi, (exp_pos _).le]
  · rw [← log_le_iff_le_exp (norm_pos_iff.mpr hi)]
    refine (abs_le.mp (h i hi)).2.trans ?_
    have h' : -a ≤ log ‖P.leadingCoeff‖ := (abs_le.mp (h _ hl)).1
    linarith
lemma abs_log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    |log ‖x‖| ≤ 2 * a + log 2 := by
  refine abs_le.mpr ⟨?_, log_norm_root_le hp hx hx0 h⟩
  rw [neg_le, ← log_inv, ← norm_inv]
  refine log_norm_root_le (mt reverse_eq_zero.mp hp) ?_ (inv_ne_zero hx0) ?_
  · let := invertibleOfNonzero hx0
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (RingHom.id K) x P).mpr hx
  · simp_rw [coeff_reverse]
    exact fun i ↦ h _
end Normed
variable {K ι : Type*} [Field K] {P : K[X]}
lemma abv_root_le (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, v (P.coeff i) ≤ a * v P.leadingCoeff) :
    v x ≤ a := by
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  by_contra! hxgt
  have hxone := ha.trans hxgt.le
  have hxpos := zero_lt_one.trans_le hxone
  have he : v (P.eval x) = v (P.leadingCoeff * x ^ P.natDegree) := by
    rw [eval_eq_sum_range]
    refine hv.apply_sum_eq_of_lt (fun z => (v.map_neg z).symm)
      (k := P.natDegree) (by simp) ?_
    intro i hi hne
    simp only [map_mul, map_pow]
    calc
      _ < (v x * v P.leadingCoeff) * v x ^ i :=
        (mul_lt_mul_iff_left₀ (pow_pos hxpos _)).mpr
          ((h i).trans_lt ((mul_lt_mul_iff_left₀ hl).mpr hxgt))
      _ = v P.leadingCoeff * v x ^ (i + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hxone (by rw [Finset.mem_range] at hi; omega)) hl.le
  rw [show P.eval x = 0 from hx, map_zero, map_mul, map_pow] at he
  exact (mul_pos hl (pow_pos hxpos _)).ne he
lemma Emb.abv_root_le (v : Emb K) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x)
    {a : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ exp a * v.abv P.leadingCoeff) :
    v.abv x ≤ exp (v.arch (log 2) + a) := by
  unfold Emb.arch
  split
  · rw [exp_add, exp_log (by norm_num), ← v.norm_hom]
    refine norm_root_le (P := P.map v.hom) (by simpa using hp) hx.map (fun i ↦ ?_)
    rw [coeff_map, leadingCoeff_map]
    exact h i
  · rename_i hv
    rw [zero_add]
    exact Arith.abv_root_le _ (v.isNonarchimedean hv) hp hx h
variable [CharZero K]
section Height
open Emb
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_roots_le (hp : P ≠ 0) {x : ι → K} (hx : ∀ i, P.IsRoot (x i)) :
    affineHeight x ≤ log 2 + projectiveHeight P.coeff := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have h := finiteRange_map P.finite_range_coeff (· / P.leadingCoeff)
  rw [← affineHeight_ratios P.finite_range_coeff (i := P.natDegree) hl]
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add (budget_logsAff h)).aff
    (fun v i ↦ v.abv_root_le hp (hx i) (fun j ↦ ?_))
  rw [← div_le_iff₀ (v.abv.pos hl), ← map_div₀]
  exact v.abv_le_exp_logsAff h j
lemma height_root_le (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    height x ≤ log 2 + projectiveHeight P.coeff :=
  affineHeight_roots_le hp (fun _ ↦ hx)
end Height
open IntermediateField
private lemma via_field (E F : Type*) [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
  Module.finrank_mul_finrank ℚ E F
lemma exists_numberField_root (E : IntermediateField ℚ K) [NumberField E]
    (h : ∀ i, P.coeff i ∈ E) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    ∃ F : IntermediateField ℚ K, NumberField F ∧ E ≤ F ∧ x ∈ F ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ E * P.natDegree := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial E, Q.map (algebraMap E K) = P :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i ↦ ⟨⟨_, h i⟩, rfl⟩)
  have hQ : Q ≠ 0 := by simpa using hp
  have hx' : aeval x Q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have hxalg : IsAlgebraic E x := ⟨Q, hQ, hx'⟩
  let F := E⟮x⟯
  have : FiniteDimensional E F := adjoin.finiteDimensional hxalg.isIntegral
  have : NumberField F := NumberField.of_module_finite E F
  refine ⟨F.restrictScalars ℚ, this,
    fun y hy ↦ F.algebraMap_mem (⟨y, hy⟩ : E), mem_adjoin_simple_self E x, ?_⟩
  change Module.finrank ℚ F ≤ _
  refine (via_field E F).ge.trans ?_
  rw [natDegree_map,
    show Module.finrank E F = _ from adjoin.finrank hxalg.isIntegral]
  exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ hx') hQ)
lemma root_bounds (hp : P ≠ 0) (h : ∀ i, IsAlgebraic ℚ (P.coeff i))
    {x : K} (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧
      (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree ∧
      height x ≤ log 2 + projectiveHeight P.coeff := by
  have hE := jointDegree_pos_iff.mp ((jointDegree_pos_iff_of_finite P.finite_range_coeff).mpr h)
  obtain ⟨F, _, hF, hxF, hd⟩ := exists_numberField_root _ (mem_jointField P.coeff) hp hx
  let y : F := ⟨x, hxF⟩
  have hy := (Algebra.IsAlgebraic.isAlgebraic y).algHom F.val
  refine ⟨hy, ?_, ?_⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (show IsAlgebraic ℚ x from hy)]
    exact (jointDegree_le_of_mem F (fun _ ↦ hxF)).trans hd
  · obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial F, Q.map (algebraMap F K) = P :=
      (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
        fun i ↦ ⟨⟨_, hF (mem_jointField P.coeff i)⟩, rfl⟩)
    have he : Q.IsRoot y := by
      unfold Polynomial.IsRoot
      apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_apply, hQ]
      exact hx
    have hc : P.coeff = fun i ↦ algebraMap F K (Q.coeff i) := by
      rw [← hQ]
      exact funext fun _ ↦ coeff_map ..
    have hQne : Q ≠ 0 := by
      rw [← hQ] at hp
      simpa using hp
    rw [show x = algebraMap F K y from rfl, height_map, hc, projectiveHeight_map]
    exact height_root_le hQne he
lemma minpoly_degree_root_le [Algebra.IsAlgebraic ℚ K] (hp : P ≠ 0)
    {x : K} (hx : P.IsRoot x) :
    (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree :=
  (root_bounds hp (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) hx).2.1
section
variable [Algebra.IsAlgebraic ℚ K]
open Emb
lemma affineHeight_coeff_one : affineHeight (1 : K[X]).coeff = 0 := by
  refine le_antisymm ((budget_arch (le_refl (0 : ℝ))).aff ?_) (affineHeight_nonneg _)
  rintro v (_|n) <;> simp [coeff_one]
lemma affineHeight_coeff_mul_X_sub_C_le (P : K[X]) (x : K) :
    affineHeight (P * (X - C x)).coeff ≤ log 2 + (affineHeight P.coeff + height x) := by
  have hp := P.finite_range_coeff
  have hx := Set.finite_range (fun _ : Unit ↦ x)
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hp).add (budget_logsAff hx))).aff fun v i ↦ ?_
  rw [mul_sub, coeff_sub, coeff_mul_C]
  refine v.abv_sub_le ?_ (v.abv_mul_le (v.abv_le_exp_logsAff hp i) (v.abv_le_exp_logsAff hx ()))
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, map_zero]
    exact (exp_pos _).le
  | succ j =>
    rw [coeff_mul_X]
    exact (v.abv_le_exp_logsAff hp j).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hx)))
lemma affineHeight_coeff_prod_X_sub_C_le (s : Multiset K) :
    affineHeight ((s.map (fun x ↦ X - C x)).prod).coeff ≤
      s.card * log 2 + (s.map height).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_comm (X - C x)]
    exact (affineHeight_coeff_mul_X_sub_C_le _ x).trans (by linarith)
lemma affineHeight_coeff_le_of_splits (hs : P.Splits) (hm : P.Monic) :
    affineHeight P.coeff ≤ P.natDegree * log 2 + (P.roots.map height).sum := by
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact affineHeight_coeff_prod_X_sub_C_le _
end
lemma affineHeight_coeff_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (P : K[X]) :
    affineHeight (P.map f).coeff = affineHeight P.coeff := by
  rw [show (P.map f).coeff = fun i ↦ f (P.coeff i) from funext (fun _ ↦ coeff_map ..)]
  exact affineHeight_map ..
lemma affineHeight_minpoly_le [Normal ℚ K] (x : K) :
    affineHeight (minpoly ℚ x).coeff ≤
      (minpoly ℚ x).natDegree * (log 2 + height x) := by
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hs : P.Splits := Normal.splits' x
  have he : P.roots.map height = P.roots.map (fun _ ↦ height x) := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy).exists_algEquiv
    exact (height_map g y).symm.trans (congrArg height hg)
  rw [← affineHeight_coeff_map (algebraMap ℚ K), ← natDegree_map (algebraMap ℚ K)]
  refine (affineHeight_coeff_le_of_splits hs ((minpoly.monic hx).map _)).trans_eq ?_
  change _ = (P.natDegree : ℝ) * _
  rw [he, hs.natDegree_eq_card_roots, mul_add]
  simp
lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)
lemma jointDegree_le_prod_of_mem {κ : Type*} {x : κ → K} (s : Finset ι)
    (f : ι → IntermediateField ℚ K) (hf : ∀ i ∈ s, NumberField (f i))
    (h : ∀ j, x j ∈ ⨆ i ∈ s, f i) :
    jointDegree x ≤ ∏ i ∈ s, Module.finrank ℚ (f i) := by
  have : NumberField ↥(⨆ i ∈ s, f i) := by
    have : FiniteDimensional ℚ ↥(⨆ i ∈ s, f i) :=
      finiteDimensional_iSup_of_finset' (fun i hi ↦ by have := hf i hi; infer_instance)
    exact NumberField.of_module_finite ℚ _
  exact (jointDegree_le_of_mem _ h).trans (finrank_iSup_le _ _)
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_le_prod [Fintype ι] (x : ι → K) :
    jointDegree x ≤ ∏ i, (minpoly ℚ (x i)).natDegree := by
  simp_rw [← jointDegree_const (ι := Unit), jointDegree_eq]
  refine jointDegree_le_prod_of_mem _ _
    (fun _ _ ↦ numberField_jointField Set.finite_range_const) (fun j ↦ ?_)
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun _ : Unit ↦ x i))
    j (Finset.mem_univ j)) (mem_jointField _ ())
lemma jointDegree_sigma_le [Fintype ι] {J : ι → Type*} {x : (Σ i, J i) → K}
    (hx : (Set.range x).Finite) :
    jointDegree x ≤ ∏ i, jointDegree (fun j ↦ x ⟨i, j⟩) := by
  refine jointDegree_le_prod_of_mem _ (fun i ↦ jointField (fun j ↦ x ⟨i, j⟩))
    (fun i _ ↦ numberField_jointField (finiteRange_comp hx (Sigma.mk i))) ?_
  rintro ⟨i, j⟩
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun j ↦ x ⟨i, j⟩))
    i (Finset.mem_univ i)) (mem_jointField _ j)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Module
section Closure
open IntermediateField
variable (F : Type) [Field F] [NumberField F]
private lemma bound_closure :
    finrank ℚ (normalClosure ℚ F ℂ) ≤ finrank ℚ F ^ finrank ℚ F := by
  have hr (σ : F →ₐ[ℚ] ℂ) : finrank ℚ σ.fieldRange = finrank ℚ F :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm
  have hi : normalClosure ℚ F ℂ =
      ⨆ σ ∈ Finset.univ, (σ : F →ₐ[ℚ] ℂ).fieldRange := by
    simp [normalClosure]
  rw [hi]
  simpa only [hr, Finset.prod_const, Finset.card_univ, AlgHom.card] using
    OAI.NumberTheory.Transcendence.Arith.finrank_iSup_le Finset.univ (fun σ : F →ₐ[ℚ] ℂ => σ.fieldRange)
public structure Closure where
  N : Type
  [field : Field N]
  [nf : NumberField N]
  [galois : IsGalois ℚ N]
  emb : F →+* N
  bound : finrank ℚ N ≤ finrank ℚ F ^ finrank ℚ F
public instance cloField (c : Closure F) : Field c.N := c.field
public instance cloNf (c : Closure F) : NumberField c.N := c.nf
public instance cloGal (c : Closure F) : IsGalois ℚ c.N := c.galois
public lemma exists_closure : Nonempty (Closure F) := by
  let N := normalClosure ℚ F ℂ
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : IsNormalClosure ℚ F N :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have hn : Normal ℚ N := IsNormalClosure.normal (K := F)
  have := NumberField.of_module_finite ℚ (↥N)
  exact ⟨{
    N := N
    galois := { to_normal := hn }
    emb :=
      (σ.codRestrict N.toSubalgebra (fun x => σ.fieldRange_le_normalClosure ⟨x, rfl⟩)).toRingHom
    bound := bound_closure F
  }⟩
end Closure
variable {ι : Type} (u : Ultrafilter ι) (N : ι → Type)
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

public structure Symmetry where
  G : Type
  [group : Group G]
  [fin : Fintype G]
  [act : MulSemiringAction G (Ultrafield u N)]
  rep : G → ∀ i, N i →+* N i
  smul_mk (g : G) (x) : g • (Ultrafield.mk x : (Ultrafield u N)) = Ultrafield.mk (fun i => rep g i (x i))
  inv {F : ι → Type} [∀ i, Field (F i)] [∀ i, CharZero (F i)] (e : ∀ i, F i →+* N i)
    (x : (Ultrafield u N)) :
    (∀ g : G, (∀ a : Ultrafield u F, g • Ultrafield.map e a = Ultrafield.map e a) → g • x = x) →
    x ∈ Set.range (Ultrafield.map e)
public instance symGrp (c : Symmetry u N) : Group c.G := c.group
public instance symFin (c : Symmetry u N) : Fintype c.G := c.fin
public instance symAct (c : Symmetry u N) : MulSemiringAction c.G (Ultrafield u N) := c.act
noncomputable section
private abbrev galPi := ∀ i, N i ≃ₐ[ℚ] N i

private def pointwise (f : (galPi N)) : (Ultrafield u N) →+* (Ultrafield u N) :=
  Ultrafield.map fun i => (f i).toAlgHom.toRingHom
private def hom : (galPi N) →* ((Ultrafield u N) ≃+* (Ultrafield u N)) :=
  letI : MulSemiringAction (galPi N) (Ultrafield u N) := {
    smul := fun f => pointwise u N f
    one_smul := by
      rintro x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise _ _ 1 _ = _
      rw [pointwise, Ultrafield.map_mk]
      rfl
    mul_smul := by
      intro f g x
      obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
      change pointwise u N _ _ = pointwise u N f (pointwise u N g _)
      simp only [pointwise, Ultrafield.map_mk]
      rfl
    smul_zero := fun f => map_zero (pointwise u N f)
    smul_add := fun f => map_add (pointwise u N f)
    smul_one := fun f => map_one (pointwise u N f)
    smul_mul := fun f => map_mul (pointwise u N f)
  }
  MulSemiringAction.toRingAut (galPi N) _
private lemma hom_apply (f : (galPi N)) (x) :
    hom u N f (Ultrafield.mk x) = Ultrafield.mk (fun i => f i (x i)) :=
  Ultrafield.map_mk _ _

private lemma hom_congr {f g : (galPi N)} (h : ∀ᶠ i in u, f i = g i) :
    hom u N f = hom u N g := by
  ext x
  obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective x
  rw [hom_apply, hom_apply]
  exact Ultrafield.mk_eq_mk.mpr (h.mono fun i hi => by rw [hi])
variable [∀ i, IsGalois ℚ (N i)]
private lemma finite_range {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) : Finite (MonoidHom.range (hom u N)) := by
  by_contra! h
  let a (k : Fin (r + 1)) : (MonoidHom.range (hom u N)) := Infinite.natEmbedding _ k
  choose f hf using fun k => (a k).property
  have : ∀ᶠ i in u, Function.Injective (fun k => f k i) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases he : k = l
    · exact .of_forall fun _ _ => he
    have hn : ¬ ∀ᶠ i in u, f k i = f l i := by
      intro h
      have hm := hom_congr u N h
      rw [hf, hf] at hm
      exact he (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hm)))
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
    exact hn.mono fun _ h e => False.elim (h e)
  obtain ⟨i, hi⟩ := this.exists
  have h := Nat.card_le_card_of_injective _ hi
  rw [IsGalois.card_aut_eq_finrank, Nat.card_fin] at h
  exact (Nat.not_succ_le_self _ (h.trans (hr i)))
private lemma test_fixing {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [CharZero F] (e : F →+* K) (x : K) :
    ∃ σ : K ≃ₐ[ℚ] K, ∃ y, (∀ z, σ (e z) = e z) ∧ (σ x = x → e y = x) := by
  let T := e.toRatAlgHom.fieldRange
  by_cases hx : x ∈ T
  · obtain ⟨y, hy⟩ := hx
    exact ⟨1, y, fun _ => rfl, fun _ => hy⟩
  rw [← IsGalois.fixedField_fixingSubgroup T] at hx
  change ¬ ∀ σ : T.fixingSubgroup, σ.val x = x at hx
  obtain ⟨σ, hσ⟩ := not_forall.mp hx
  exact ⟨σ, 0, fun z => (T.mem_fixingSubgroup_iff _).mp σ.property _ ⟨z, rfl⟩,
    fun h => False.elim (hσ h)⟩
public lemma exists_symmetry {r : ℕ} (hr : ∀ i, finrank ℚ (N i) ≤ r) :
    Nonempty (Symmetry u N) := by
  have := finite_range u N hr
  choose f hf using fun g : (MonoidHom.range (hom u N)) => g.property
  refine ⟨{
    G := (MonoidHom.range (hom u N))
    fin := Fintype.ofFinite _
    rep := fun g i => (f g i).toAlgHom.toRingHom
    smul_mk := ?_
    inv := ?_
  }⟩
  · intro g x
    change g.val _ = _
    rw [← hf, hom_apply]
    rfl
  · intro F _ _ e x h
    obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
    choose σ y hσ hy using fun i => test_fixing (e i) (x i)
    have hx : hom u N σ (Ultrafield.mk x) = Ultrafield.mk x := by
      refine h ⟨hom u N σ, σ, rfl⟩ (fun a => ?_)
      change hom u N σ _ = _
      obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective a
      simp only [Ultrafield.map_mk, hom_apply, hσ]
    rw [hom_apply, Ultrafield.mk_eq_mk] at hx
    refine ⟨Ultrafield.mk y, ?_⟩
    rw [Ultrafield.map_mk, Ultrafield.mk_eq_mk]
    exact hx.mono hy
end
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
section Stable
open IntermediateField
private lemma stable {U G : Type} [Field U] [CharZero U] [Group G] [Finite G]
    [MulSemiringAction G U] (θ : G → K →+* U)
    (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (r : U) (hr : ∀ g : G, g • r = r)
    (B : Subfield U) (hθB : ∀ g x, θ g x ∈ B) (hrB : r ∈ B) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      (∀ g x, θ g x ∈ E) ∧ r ∈ E ∧ E ≤ B := by
  let σ g := (θ g).toRatAlgHom
  let F := (⨆ g, (σ g).fieldRange) ⊔ adjoin ℚ {r}
  have hfg : F.FG := by
    refine fg_sup (fg_iSup fun g => ?_) (fg_adjoin_of_finite (Set.finite_singleton r))
    rw [← essFiniteType_iff]
    let e : K ≃ₐ[ℚ] (σ g).fieldRange := AlgEquiv.ofInjectiveField (σ g)
    exact Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  let E := F.toSubfield
  have hθE g x : θ g x ∈ E := by
    have : (σ g).fieldRange ≤ F := (le_iSup (fun g => (σ g).fieldRange) g).trans le_sup_left
    exact this ⟨x, rfl⟩
  have hrE : r ∈ E := by
    have : adjoin ℚ {r} ≤ F := le_sup_right
    exact this (subset_adjoin _ _ rfl)
  have least (C : Subfield U) (h : ∀ g x, θ g x ∈ C) (hc : r ∈ C) : E ≤ C := by
    have hq (q : ℚ) : algebraMap ℚ U q ∈ C := by
      change (q : U) ∈ C
      rw [← map_ratCast C.subtype]
      exact (q : C).property
    change F ≤ C.toIntermediateField hq
    refine sup_le (iSup_le fun g => ?_)
      (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hc))
    rintro _ ⟨x, rfl⟩
    exact h _ _
  refine ⟨E, essFiniteType_iff.mpr hfg, ⟨?_⟩, hθE, hrE, least B hθB hrB⟩
  intro g y hy
  refine least (E.comap (MulSemiringAction.toRingHom G U g)) ?_ ?_ hy
  · intro h x
    change g • θ h x ∈ E
    rw [hθ]
    apply hθE
  · change g • r ∈ E
    rw [hr]
    exact hrE
end Stable
variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]

private lemma marking {G : Type} [Finite G] [Finite I] (x : ∀ i, G → I → N i)
    {h : Tendsto H u atTop}
    (hx : ∀ g j, Ultrafield.mk (fun i => x i g j) ∈ Ultrafield.bddHeight h)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) :
    ∃ r : ι → ℕ, (∀ i, 0 < r i) ∧ (∀ i, Marks (r i) (tests (x i))) ∧
      Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite I
  have hb a : Ultrafield.mk (fun i => tests (x i) a) ∈ Ultrafield.bddHeight h := by
    rcases a with (⟨g, j⟩ | ⟨g, g', j⟩)
    · exact hx g j
    · change Ultrafield.mk ((fun i => x i g j) - fun i => x i g' j) ∈ _
      rw [map_sub]
      exact sub_mem (hx _ _) (hx _ _)
  choose C hC using fun a => Ultrafield.mk_mem_bddHeight.mp (hb a)
  choose r hr hm hh using fun i => exists_marker (tests (x i))
  refine ⟨r, hr, hm, Ultrafield.mk_mem_bddHeight.mpr ⟨d * (2 * ∑ a, C a), ?_⟩⟩
  filter_upwards [eventually_all.mpr hC] with i hi
  refine (hh i).trans ?_
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  refine mul_le_mul (Nat.cast_le.mpr (hd i))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hi a) (by norm_num))
    ?_ (Nat.cast_nonneg _)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => height_nonneg _)
variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {eval : K → ∀ i, F i}
private noncomputable def ultrahom (heval : IsEval u eval) : K →+* Ultrafield u F where
  toFun x := Ultrafield.mk (eval x)
  map_one' := (Ultrafield.mk_eq_mk (y := 1) |>.mpr heval.one).trans (map_one _)
  map_zero' := Ultrafield.mk_eq_zero.mpr heval.zero
  map_add' x y :=
    (Ultrafield.mk_eq_mk (y := eval x + eval y) |>.mpr (heval.add x y)).trans (map_add ..)
  map_mul' x y :=
    (Ultrafield.mk_eq_mk (y := eval x * eval y) |>.mpr (heval.mul x y)).trans (map_mul ..)
variable (eval H)
private lemma of_data (x : I → K)
    (S : Symmetry u N) (h : Tendsto H u atTop)
    (θ : S.G → K →+* (Ultrafield u N)) (hθ : ∀ g h z, g • θ h z = θ (g * h) z)
    (hB : ∀ g z, θ g z ∈ Ultrafield.bddHeight h)
    (emb : S.G → ∀ i, F i →+* N i)
    (rep : ∀ g z, Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z)
    (r : ι → ℕ) (r_pos : ∀ i, 0 < r i)
    (marks : ∀ i, Marks (r i) (tests (fun g j => emb g i (eval (x j) i))))
    (hrB : Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h) :
    Nonempty (Witness u eval H x) := by
  let t : (Ultrafield u N) := Ultrafield.mk (fun i => (r i : N i))
  have ht (g : S.G) : g • t = t := by simp only [t, S.smul_mk, map_natCast]
  obtain ⟨E, hfg, hact, hθE, htE, hE⟩ := stable θ hθ t ht _ hB hrB
  let L := FixedPoints.subfield S.G (↥E)
  refine ⟨{
    N := N
    G := S.G
    emb := emb
    r := r
    r_pos := r_pos
    marks := marks
    E := E
    φ := E.subtype
    small z := Ultrafield.mem_bddHeight.mp (hE z.property)
    θ g := (θ g).codRestrict E (hθE g)
    smul_θ g h z := Subtype.ext (hθ g h z)
    rep_θ := rep
    rel_inv := ?_
    L := L
    fixed z := ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
    rat := ?_
    t := ⟨⟨t, htE⟩, fun g => Subtype.ext (ht g)⟩
    marker := rfl
  }⟩
  · intro g z hz
    have hi (h : S.G) (hh : ∀ a : Ultrafield u F,
        h • Ultrafield.map (emb g) a = Ultrafield.map (emb g) a) : h • z.val = z.val := by
      refine congrArg Subtype.val (hz h fun y => Subtype.ext ?_)
      change h • θ g y = θ g y
      simpa only [Ultrafield.map_mk, rep] using hh (Ultrafield.mk (eval y))
    obtain ⟨a, ha⟩ := S.inv (emb g) z.val hi
    obtain ⟨b, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨b, (Ultrafield.map_mk _ _).symm.trans ha⟩
  · intro z
    obtain ⟨a, ha⟩ := S.inv (fun i => Rat.castHom (N i)) z.val.val
      (fun g _ => congrArg Subtype.val (z.property g))
    obtain ⟨q, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨q, (Ultrafield.map_mk _ _).symm.trans ha⟩
variable {eval H} [Finite I]
private lemma of_closure [∀ i, IsGalois ℚ (N i)] (e : ∀ i, F i →+* N i)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) (heval : IsEval u eval)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨S⟩ := exists_symmetry u N hd
  let θ₀ := (Ultrafield.map e).comp (ultrahom heval)
  let θ g := (MulSemiringAction.toRingHom S.G (Ultrafield u N) g).comp θ₀
  let emb g i := (S.rep g i).comp (e i)
  have rep (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z := by
    change _ = g • Ultrafield.map e (Ultrafield.mk (eval z))
    rw [Ultrafield.map_mk, S.smul_mk]
    rfl
  have hB (g z) : θ g z ∈ Ultrafield.bddHeight h := by
    simpa only [← rep, Ultrafield.mk_mem_bddHeight, height_map] using hb z
  obtain ⟨r, hr, hm, hrB⟩ := marking (fun i g j => emb g i (eval (x j) i))
    (fun g j => (rep g (x j)).symm ▸ hB g (x j)) hd
  exact of_data _ _ x S h θ (fun g k z => (mul_smul g k (θ₀ z)).symm)
    hB emb rep r hr hm hrB
public lemma exists_witness (heval : IsEval u eval)
    (hd : ∃ d, ∀ i, Module.finrank ℚ (F i) ≤ d)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨d, hd⟩ := hd
  let c i := (exists_closure (F i)).some
  refine of_closure (fun i => (c i).emb) (d := d ^ d) (fun i => ?_) heval h hb x
  exact (c i).bound.trans <| (Nat.pow_le_pow_left (hd i) _).trans
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le (hd i)) (hd i))
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith Filter Function Module
variable {K : Type} [Field K] [NumberField K]
section
lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl
lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')
lemma weight_mul_step (v : FinPlace K) :
    v.place.weight * step v.place =
      Real.log (v.asIdeal.absNorm : ℝ) / finrank ℚ K := by
  rw [Place.weight, step_eq_log, ← v.step_pow_deg, Real.log_pow]
  exact div_mul_eq_mul_div _ _ _
lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step
lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl
section Penalty
variable {I A : Type}
lemma penalty_nonneg (v : Place K) (f : I → K) : 0 ≤ penalty v f := by
  unfold penalty
  split
  · exact le_rfl
  · exact step_nonneg v
lemma penalty_le (v : Place K) (f : I → K) : penalty v f ≤ step v := by
  unfold penalty
  split
  · exact step_nonneg v
  · exact le_rfl
lemma penalty_of_unit {v : Place K} {f : I → K} (h : ∀ i, v.abv (f i) = 1) :
    penalty v f = 0 := if_pos h
lemma penalty_of_nonunit {v : Place K} {f : I → K} (h : ¬ ∀ i, v.abv (f i) = 1) :
    penalty v f = step v := if_neg h
lemma finiteSupport_penalty [Finite I] [Finite A] {f : A → I → K}
    (hf : ∀ a i, f a i ≠ 0) (sel : Place K → A) :
    HasFiniteSupport (fun v => penalty v (f (sel v))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a i, v.abv (f a i) = 1 :=
    eventually_all.2 fun a => eventually_all.2 fun i => Place.eventually_one (hf a i)
  exact eventually_cofinite.mp (h.mono fun v hv => penalty_of_unit (hv (sel v)))
lemma finiteSupport_log [Finite A] (f : A → K) (sel : Place K → A) :
    HasFiniteSupport (fun v : Place K => Real.log (v.abv (f (sel v)))) := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ a, Real.log (v.abv (f a)) = 0 :=
    eventually_all.2 fun a => Place.eventually_log (f a)
  exact eventually_cofinite.mp (h.mono fun v hv => hv (sel v))
end Penalty

public def ram : Place K → ℝ
  | .inf _ => 0
  | .fin v => (v.e - 1 : ℕ) * step v.place
lemma ram_nonneg : ∀ v : Place K, 0 ≤ ram v
  | .inf _ => le_rfl
  | .fin v => mul_nonneg (Nat.cast_nonneg _) (step_nonneg v.place)
lemma ram_add_step (v : FinPlace K) :
    ram v.place + step v.place = Real.log (v.resPrime.val : ℝ) := by
  change (v.e - 1 : ℕ) * step v.place + _ = _
  rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel v.e_pos, step_eq_log,
    ← Real.log_pow, v.step_pow_e]
end 
section Different
open NumberField FractionalIdeal

private lemma diff_ne : ((differentIdeal ℤ (𝓞 K)) : FracIdeal K) ≠ 0 :=
  coeIdeal_ne_zero.2 differentIdeal_ne_bot
private lemma diff_le (v : FinPlace K) : (differentIdeal ℤ (𝓞 K)) ≤ v.asIdeal ^ (v.e - 1) := by
  have hp := Ideal.under_ne_bot ℤ v.ne_bot
  apply Ideal.dvd_iff_le.1
  apply pow_sub_one_dvd_differentIdeal ℤ _ _ hp
  rw [Ideal.dvd_iff_le, FinPlace.e, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
  exact Ideal.le_pow_ramificationIdx'
private lemma ram_le (v : FinPlace K) : ram v.place ≤ -Real.log (v.radius (differentIdeal ℤ (𝓞 K))) := by
  have hd := Real.log_le_log (v.radius_pos diff_ne)
    (v.radius_mono ((coeIdeal_le_coeIdeal K).mpr (diff_le v)))
  have hn : (v.asIdeal : FracIdeal K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  rw [coeIdeal_pow, map_pow, Real.log_pow, v.radius_eq hn, count_self, zpow_neg, zpow_one,
    Real.log_inv, mul_neg, ← step_eq_log] at hd
  exact (neg_neg _).symm.le.trans (neg_le_neg hd)
private lemma ram_zero_cofinite :
    ∀ᶠ v : FinPlace K in cofinite, ram v.place = 0 := by
  filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
  exact le_antisymm (by simpa only [hv, Real.log_one, neg_zero] using ram_le v)
    (ram_nonneg _)
public lemma finiteSupport_ram : HasFiniteSupport (ram (K := K)) :=
  eventually_cofinite.mp (Place.eventually_iff_fin.mpr ram_zero_cofinite)
public lemma ram_sum_le :
    ∑ᶠ v : Place K, v.weight * ram v ≤ Real.log |discr K| / finrank ℚ K := by
  have hf : HasFiniteSupport (fun v : Place K => v.weight * ram v) :=
    finiteSupport_ram.mul_right _
  rw [Place.finsum_split hf, Finset.sum_eq_zero (fun _ _ => mul_zero _), zero_add]
  have hd := FinPlace.log_absNorm (diff_ne (K := K))
  rw [coeIdeal_absNorm, absNorm_differentIdeal K, Rat.cast_natCast, Nat.cast_natAbs,
    Int.cast_abs] at hd
  rw [hd, div_eq_mul_inv, finsum_mul]
  apply finsum_le_finsum
  · exact eventually_cofinite.mp <| ram_zero_cofinite.mono fun v hv => mul_eq_zero_of_right _ hv
  · apply eventually_cofinite.mp
    filter_upwards [FinPlace.eventually_radius (diff_ne (K := K))] with v hv
    simp only [hv, Real.log_one, mul_zero, neg_zero, zero_mul]
  · intro v
    refine (mul_le_mul_of_nonneg_left (ram_le v) v.place.weight_pos.le).trans_eq ?_
    rw [Place.weight, div_mul_eq_mul_div, mul_neg, div_eq_mul_inv]
    rfl
end Different
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
section
section
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
variable {ι : Type} {u : Ultrafilter ι}
namespace Controlled
variable {α : ι → Type} {ρ c d : (Σ i, α i) → ℝ}
lemma zero : Controlled u ρ (fun _ ↦ 0) :=
  ⟨0, le_rfl, by simp⟩
lemma mono (hc : Controlled u ρ c)
    (h : ∀ᶠ i in u, ∀ x, |d ⟨i, x⟩| ≤ |c ⟨i, x⟩|) :
    Controlled u ρ d := by
  obtain ⟨C, nC, hC⟩ := hc
  exact ⟨C, nC, (h.and hC).mono fun _ hi x ↦ (hi.1 x).trans (hi.2 x)⟩
lemma abs (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ |c z|) :=
  hc.mono (by simp)
lemma neg (hc : Controlled u ρ c) : Controlled u ρ (fun z ↦ - c z) :=
  hc.mono (by simp)
lemma add (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z + d z) := by
  obtain ⟨C, nC, hC⟩ := hc
  obtain ⟨D, nD, hD⟩ := hd
  refine ⟨C + D, add_nonneg nC nD, ?_⟩
  filter_upwards [hC, hD] with i hc hd x
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hc _) (hd _))
lemma sub (hc : Controlled u ρ c) (hd : Controlled u ρ d) :
    Controlled u ρ (fun z ↦ c z - d z) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg
lemma const_mul (a : ℝ) (hc : Controlled u ρ c) :
    Controlled u ρ (fun z ↦ a * c z) := by
  obtain ⟨C, nC, hC⟩ := hc
  refine ⟨|a| * C, mul_nonneg (abs_nonneg _) nC, hC.mono fun i hi x ↦ ?_⟩
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hi _) (abs_nonneg _)
variable {J : Type*} [Fintype J] {f : J → (Σ i, α i) → ℝ}
lemma sum (hf : ∀ j, Controlled u ρ (f j)) : Controlled u ρ (fun z ↦ ∑ j, f j z) := by
  choose C nC hC using hf
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ nC j), ?_⟩
  filter_upwards [eventually_all.mpr hC] with i hi x
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ ↦ hi j x)
lemma cases (hf : ∀ j, Controlled u ρ (f j))
    (h : ∀ᶠ i in u, ∀ x, d ⟨i, x⟩ = 0 ∨ ∃ j, |d ⟨i, x⟩| ≤ |f j ⟨i, x⟩|) :
    Controlled u ρ d := by
  apply (sum fun j ↦ (hf j).abs).mono
  filter_upwards [h] with i hi x
  rcases hi x with hz|⟨j, hj⟩
  · rw [hz, abs_zero]
    exact abs_nonneg _
  · exact hj.trans ((Finset.single_le_sum (f := fun j ↦ |f j ⟨i, x⟩|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_abs_self _))
lemma select (hf : ∀ j, Controlled u ρ (f j)) (g : (Σ i, α i) → J) :
    Controlled u ρ (fun z ↦ f (g z) z) :=
  cases hf (Eventually.of_forall fun _ _ ↦ Or.inr ⟨_, le_rfl⟩)
lemma iSup [Nonempty J] (hf : ∀ j, Controlled u ρ (f j)) :
    Controlled u ρ (fun z ↦ ⨆ j, f j z) := by
  apply cases hf
  exact Eventually.of_forall fun i x ↦ Or.inr
    ((exists_eq_ciSup_of_finite (f := fun j ↦ f j ⟨i, x⟩)).imp fun j hj ↦ by rw [hj])
end Controlled
public def Ticks (d x : ℝ) : Prop :=
  0 < d → ∃ n : ℤ, Real.log x = n * d
namespace Ticks
variable {d x : ℝ}
lemma le_abs_log (h : Ticks d x) (hx : 0 < x) (hne : x ≠ 1) : d ≤ |Real.log x| := by
  by_cases hd : 0 < d
  · obtain ⟨n, hn⟩ := h hd
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hne (by rw [← Real.exp_log hx, hn]; simp)
    rw [hn, abs_mul, abs_of_pos hd]
    refine le_mul_of_one_le_left hd.le ?_
    exact_mod_cast show (1 : ℤ) ≤ |n| from Int.add_one_le_iff.mpr (abs_pos.mpr h0)
  · exact (le_of_not_gt hd).trans (abs_nonneg _)
end Ticks
section NumberField
variable {K : Type} [Field K] [NumberField K]
lemma step_nonneg (w : Place K) : 0 ≤ step w := by
  cases w with
  | inf _ => exact le_rfl
  | fin v => exact Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le)
lemma step_comap {L : Type} [Field L] [NumberField L] (f : K →+* L) (w : Place L) :
    step (w.comap f) = step w := by simp [step]
lemma ticks_fin (w : FinPlace K) (x : K) :
    Ticks (Real.log w.resPrime.val / w.e) (w.abv x) := by
  intro _
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
  rw [w.abv_eq_step hx, Real.log_zpow, FinPlace.step, Real.log_rpow hp,
    mul_comm ((w.e : ℝ)⁻¹), ← div_eq_mul_inv]
  exact ⟨_, rfl⟩
lemma ticks_rat (w : Place ℚ) (x : ℚ) : Ticks (step w) (w.abv x) := by
  cases w with
  | inf _ => exact fun h ↦ (lt_irrefl (0 : ℝ) h).elim
  | fin v =>
    have he : v.e = 1 := (mul_eq_one.mp (Place.fin v).rat_deg).1
    exact (show Real.log v.resPrime.val / v.e = step (.fin v) by rw [he]; simp [step]) ▸
      ticks_fin v x
lemma ticks_ratCast (w : Place K) (x : ℚ) : Ticks (step w) (w.abv (x : K)) := by
  have h := ticks_rat (w.comap (algebraMap ℚ K)) x
  rw [step_comap, Place.abv_comap] at h
  exact h
end NumberField
variable {F : Type} [Field F] {h : ι → ℝ} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)] {φ : F →+* Ultrafield u N}
    (L : ArithmeticLimit u h N φ)

lemma step_lim {v : L.V} (hv : 0 < L.τ v) :
    Tendsto (fun z ↦ step z.2 / L.scl z) (L.spot v) (𝓝 (L.τ v)) :=
  (L.τ_lim v).resolve_right (fun h ↦ hv.ne' h.1)
lemma eventual_fin {v : L.V} (hv : 0 < L.τ v) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, ¬ z.2.IsInf := by
  filter_upwards [(L.step_lim hv).eventually (lt_mem_nhds hv)] with z hz h
  simp [step, show z.2.base = none from h] at hz
lemma ticks_of_limit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t))
    (htick : ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    Ticks t (L.G.abs v x) := by
  intro ht
  obtain ⟨n, hn⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto
    ((L.val_lim v hX).div hd ht.ne') (by
      filter_upwards [hd.eventually (lt_mem_nhds ht), htick] with z hz hi
      obtain ⟨n, hn⟩ := hi ((div_pos_iff_of_pos_right (L.scl_pos z)).mp hz)
      exact ⟨n, (eq_div_iff hz.ne').mpr (by dsimp only; rw [hn, mul_div_assoc])⟩)
  exact ⟨n, (div_eq_iff ht.ne').mp hn.symm⟩
lemma ticks_rational {K : Type} [Field K] {σ : K →+* F}
    (hσ : RationalImage u φ σ) (v : L.V) (x : K) :
    Ticks (L.τ v) (L.G.abs v (σ x)) := by
  obtain ⟨X, hX⟩ := hσ x
  exact fun ht ↦ L.ticks_of_limit v hX (d := fun z ↦ step z.2) (L.step_lim ht)
    (Eventually.of_forall fun _ ↦ ticks_ratCast _ _) ht
lemma eventual_pos (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, 0 < z.2.abv (X z.1) :=
  ((L.proj v).eventually (Ultrafield.mk_ne_zero.mp
    (hX ▸ (map_ne_zero φ).mpr hx))).mono fun z hz ↦ z.2.abv.pos hz
lemma eventual_unit_of_lt (v : L.V) {x X} (hX : Ultrafield.mk X = φ x) (hx : x ≠ 0)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (ht : |Real.log (L.G.abs v x)| < t)
    (hd : ∀ᶠ z in L.spot v, t ≤ d z / L.scl z)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) = 1 := by
  filter_upwards [L.eventual_pos v hX hx, hd, htick,
    (L.val_lim v hX).abs.eventually (gt_mem_nhds ht)] with z hp hz hi h
  rw [abs_div, abs_of_pos (L.scl_pos z)] at h
  exact not_not.mp fun hn ↦ ((div_lt_div_iff_of_pos_right (L.scl_pos z)).mp
    (h.trans_le hz)).not_ge (hi.le_abs_log hp hn)
lemma eventual_nonunit (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    (hne : L.G.abs v x ≠ 1) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) ≠ 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, Ultrafield.mk_eq_zero] at hX
    filter_upwards [(L.proj v).eventually hX] with z hz
    simp [hz]
  have hl : Real.log (L.G.abs v x) ≠ 0 :=
    fun e ↦ hne (by rw [← Real.exp_log ((L.G.abs v).pos hx), e, Real.exp_zero])
  filter_upwards [(L.val_lim v hX).eventually (compl_singleton_mem_nhds hl)] with z hz h
  exact hz (by simp [h])
lemma eventual_unit_iff (v : L.V) {x X} (hX : Ultrafield.mk X = φ x)
    {d : ((Σ i, Place (N i))) → ℝ} {t : ℝ}
    (hd : Tendsto (fun z ↦ d z / L.scl z) (L.spot v) (𝓝 t)) (ht : 0 < t)
    (htick : ∀ᶠ z in L.spot v, Ticks (d z) (z.2.abv (X z.1))) :
    ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v, z.2.abv (X z.1) = 1 ↔ L.G.abs v x = 1 := by
  by_cases he : L.G.abs v x = 1
  · have hx : x ≠ 0 := by rintro rfl; simp at he
    simp only [he, iff_true]
    obtain ⟨r, rp, hr⟩ := exists_between ht
    exact L.eventual_unit_of_lt v hX hx (by simpa [he] using rp)
      (hd.eventually (le_mem_nhds hr)) htick
  · simpa only [he, iff_false] using L.eventual_nonunit v hX he
lemma total_limit {c} (hc : Controlled u L.ρ c) {g : L.V → ℝ}
    (hg : ∀ v, Tendsto (fun z ↦ c z / L.scl z) (L.spot v) (𝓝 (g v))) :
    Integrable g L.G.μ ∧
    Tendsto (fun i ↦ (∑ᶠ w : Place (N i), w.weight * c ⟨i, w⟩) / h i) u
      (𝓝 (∫ v, g v ∂L.G.μ)) := by
  obtain ⟨g', hint, hg', ht⟩ := L.integral hc
  have he : g = g' := funext fun v ↦ tendsto_nhds_unique (hg v) (hg' v)
  exact he.symm ▸ And.intro hint ht
end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Module Function OAI.NumberTheory.Transcendence.Arith
section Stage
variable {K I A : Type} [Field K] [NumberField K]
public def price (v : Place K) (r : ℕ) (x : I → K) : ℝ :=
  min (ram v + penalty v x) |Real.log (v.abv r)|
public lemma price_nonneg (v : Place K) (r : ℕ) (x : I → K) : 0 ≤ price v r x :=
  le_min (add_nonneg (ram_nonneg _) (penalty_nonneg _ _)) (abs_nonneg _)
private lemma price_support (r : ℕ) (x : Place K → I → K) :
    HasFiniteSupport (fun v => price v r (x v)) :=
  eventually_cofinite.mp <| (Place.eventually_log (r : K)).mono fun v hv =>
    le_antisymm ((min_le_right _ _).trans_eq (by rw [hv, abs_zero])) (price_nonneg _ _ _)
public def income (f : A → I → K) (J : A → K) (sel : Place K → A) : ℝ :=
  ∑ᶠ v : Place K, v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))
private def cost (r : ℕ) (f : A → I → K) (J : A → K) (sel : Place K → A) (v : Place K) : ℝ :=
  price v r (f (sel v)) - Real.log (v.abv (J (sel v)))
private lemma cost_le [Finite A] [Finite I] {N : Type} [Field N] [NumberField N]
    (e : K →+* N) (r : ℕ) (f : A → I → K) (hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (sel : Place K → A) :
    (∑ᶠ v : Place N, v.weight * cost r f J sel (v.comap e)) + income f J sel ≤
      Real.log |NumberField.discr K| / finrank ℚ K := by
  have hs : HasFiniteSupport (cost r f J sel) :=
    (price_support r (fun v => f (sel v))).sub (finiteSupport_log J sel)
  have hc : HasFiniteSupport (fun v : Place K => v.weight * cost r f J sel v) :=
    hs.mul_right _
  have hi : HasFiniteSupport (fun v : Place K =>
      v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))) :=
    ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel)).mul_right _
  rw [Place.weighted_comap e hs, income, ← finsum_add_distrib hc hi]
  refine le_trans ?_ ram_sum_le
  refine finsum_le_finsum (hc.add hi) (finiteSupport_ram.mul_right _) ?_
  intro v
  rw [← mul_add, cost, sub_add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (min_le_left _ _)) v.weight_pos.le
end Stage
namespace Witness
open MeasureTheory Topology
open _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (Controlled)
variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
public abbrev Site := Σ i, Place (W.N i)
include W in
public lemma eventual_eval_ne {y : K} (hy : y ≠ 0) :
    ∀ᶠ i in u, eval y i ≠ 0 := by
  have h : W.φ (W.θ 1 y) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hy)
  rw [← W.rep_θ, Ultrafield.mk_ne_zero] at h
  exact h.mono fun _ hi => (map_ne_zero _).mp hi
variable [∀ i, NumberField (F i)]
public def base (g : W.G) (z : W.Site) : Place (F z.1) :=
  z.2.comap (W.emb g z.1)
public lemma abv_base (g : W.G) (z : W.Site) (y : F z.1) :
    (W.base g z).abv y = z.2.abv (W.emb g z.1 y) :=
  Place.abv_comap ..
variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)
public def Pays (v : ℓ.V) (g : W.G) (y : D → K) (p : ℝ) : Prop :=
  Tendsto (fun z : W.Site =>
    price (W.base g z) (W.r z.1) (fun j => eval (y j) z.1) / ℓ.scl z)
    (ℓ.spot v) (𝓝 p)
variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)
private def charge (z : W.Site) : ℝ :=
  cost (W.r z.1) (fun a j => eval (f a j) z.1)
    (fun a => eval (J a) z.1) (sel z.1) (W.base g z)
private lemma control [Fintype A] : Controlled u ℓ.ρ (W.charge f J sel g) := by
  unfold charge cost
  apply Controlled.sub
  · apply (ℓ.ctrl W.marker).mono
    refine .of_forall fun i v => ?_
    rw [abs_of_nonneg (price_nonneg _ _ _)]
    refine (min_le_right _ _).trans_eq ?_
    rw [abv_base, map_natCast]
  · simp_rw [abv_base]
    exact Controlled.select (fun a => ℓ.ctrl (W.rep_θ g (J a)))
      (fun z => sel z.1 (W.base g z))
private lemma charge_lim [Finite A] (v : ℓ.V) {c : ℝ}
    (hc : Tendsto (fun z => W.charge f J sel g z / ℓ.scl z) (ℓ.spot v) (𝓝 c)) :
    ∃ a, W.Pays ℓ v g (f a) (c + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  have ha : ∃ a, ∀ᶠ z : W.Site in ℓ.spot v, sel z.1 (W.base g z) = a :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, (hc.add (ℓ.val_lim v (W.rep_θ g (J a)))).congr' ?_⟩
  filter_upwards [ha] with z hz
  rw [charge, cost, hz, abv_base, sub_div, sub_add_cancel]
variable [Fintype A] [Finite D]
public lemma negative (hf : ∀ a j, f a j ≠ 0)
    (h : Tendsto H u atTop) {ε : ℝ} (hε : 0 < ε)
    (bad : ∀ᶠ i in u, Real.log |NumberField.discr (F i)| / finrank ℚ (F i) + ε * H i <
      income (fun a j => eval (f a j) i) (fun a => eval (J a) i) (sel i)) :
    ∃ C, Integrable C ℓ.G.μ ∧ (∫ v, C v ∂ℓ.G.μ) < 0 ∧
      ∀ v, ∃ a, W.Pays ℓ v g (f a) (C v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  obtain ⟨C, hint, hspot, hglobal⟩ := ℓ.integral (W.control ℓ f J sel g)
  refine ⟨C, hint, ?_, fun v => W.charge_lim ℓ f J sel g v (hspot v)⟩
  have hne : ∀ᶠ i in u, ∀ a j, eval (f a j) i ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => W.eventual_eval_ne (hf a j)
  refine lt_of_le_of_lt ?_ (neg_lt_zero.mpr hε)
  apply le_of_tendsto hglobal
  filter_upwards [hne, bad, h.eventually (eventually_gt_atTop 0)] with i hi hb hpos
  rw [div_le_iff₀ hpos, neg_mul]
  have hcost := cost_le (W.emb g i) (W.r i) (fun a j => eval (f a j) i)
    hi (fun a => eval (J a) i) (sel i)
  exact (le_sub_iff_add_le.mpr hcost).trans <| by linarith only [hb]
end Witness
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
lemma span_dlog_eq (s : Set K) :
    Submodule.span K (dlog k '' s) = dSpan k s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ (D_mem_dSpan hx)
  · rw [dSpan_le]
    intro x hx
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
lemma dlog_mem_dSpan_iff {x : K} {s : Set K} :
    dlog k x ∈ dSpan k s ↔ D k K x ∈ dSpan k s := by
  constructor
  · intro h
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ h
  · intro h
    exact Submodule.smul_mem _ _ h
variable {k}
variable {ι : Type*}
lemma li_dlog_iff [CharZero K] {x : ι → K} :
    LinearIndependent K (dlog k ∘ x) ↔ AlgebraicIndependent k x := by
  constructor
  · intro h
    have hne (i) : x i ≠ 0 := by
      intro hn
      exact h.ne_zero i (by simp [hn])
    rw [ai_iff_li_differential]
    let u := fun i => Units.mk0 _ (hne i)
    have he : (D k K) ∘ x = u • (dlog k ∘ x) :=
      funext fun _ => (self_smul_dlog _ _).symm
    rw [he]
    exact h.units_smul u
  · intro h
    exact (ai_iff_li_differential.mp h).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (h.ne_zero i)))
variable (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharZero L]
lemma exists_extend_dual (f : Ω[K⁄k] →ₗ[K] L) :
    ∃ g : Ω[L⁄k] →ₗ[L] L, ∀ w, g (KaehlerDifferential.map k k K L w) = f w := by
  obtain ⟨d, hd⟩ := extend_derivation (E := L) (f.compDer (D k K))
  refine ⟨d.liftKaehlerDifferential, fun w => ?_⟩
  have htop : w ∈ Submodule.span K (Set.range (D k K)) := by
    rw [span_range_derivation]
    trivial
  induction htop using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨x, rfl⟩ := hw
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact DFunLike.congr_fun hd x
  | zero => simp
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul, LinearMap.map_smul_of_tower]
lemma li_map_iff {x : ι → Ω[K⁄k]} :
    LinearIndependent L (KaehlerDifferential.map k k K L ∘ x) ↔ LinearIndependent K x := by
  constructor
  · intro h
    refine LinearIndependent.of_comp (KaehlerDifferential.map k k K L) (h.restrict_scalars ?_)
    simpa [Algebra.smul_def] using (algebraMap K L).injective
  · intro h
    rw [li_iff_dual]
    intro y
    obtain ⟨f, hf⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap h y
    obtain ⟨g, hg⟩ := exists_extend_dual L f
    exact ⟨g, fun i => (hg _).trans (hf i)⟩
omit [CharZero L] in
lemma ker_relative :
    (KaehlerDifferential.map k K L L).ker = dSpan k (Set.range (algebraMap K L)) := by
  refine le_antisymm ?_ (dSpan_le.mpr ?_)
  · let S := dSpan k (Set.range (algebraMap K L))
    have H : (⊤ : Submodule K Ω[K⁄k]) ≤
        (S.restrictScalars K).comap (KaehlerDifferential.map k k K L) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (s := Set.range (algebraMap K L)) (Set.mem_range_self _)
    rw [← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul _ y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@H y trivial)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_D]
    exact (D K L).map_algebraMap x
lemma dlog_mem_span_iff {x : L} :
    dlog k x ∈ Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) ↔
    IsAlgebraic K x := by
  change _ ∈ Submodule.span _ (Set.range (dlog k ∘ (algebraMap K L))) ↔ _
  rw [Set.range_comp, span_dlog_eq, dlog_mem_dSpan_iff, ← ker_relative, LinearMap.mem_ker, map_D]
  exact OAI.NumberTheory.Transcendence.Fields.D_eq_zero
variable (k K)
lemma span_dlog_of_algebraic [Algebra.IsAlgebraic K L] :
    Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) = ⊤ := by
  apply top_unique
  rw [← span_dlog, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (dlog_mem_span_iff L).mpr (Algebra.IsAlgebraic.isAlgebraic _)
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.TangentExtension
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry
variable (k K N : Type*) [Field k] [Field K] [Field N]
    [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    [Algebra.IsAlgebraic K N] [CharZero N]
lemma dual_ext {M : Type*} [AddCommGroup M] [Module N M] {f g : Ω[N⁄k] →ₗ[N] M}
    (h : ∀ x, f (dlog k (algebraMap K N x)) = g (dlog k (algebraMap K N x))) :
    f = g := by
  apply LinearMap.ext_on (span_dlog_of_algebraic k K N)
  rintro _ ⟨x, rfl⟩
  exact h x
open Module
omit [Algebra.IsAlgebraic K N] in
private theorem exists_dual (f : Dual K Ω[K⁄k]) :
    ∃ g : Dual N Ω[N⁄k], ∀ x, g (dlog k (algebraMap K N x)) =
      algebraMap K N (f (dlog k x)) := by
  obtain ⟨g, hg⟩ := exists_extend_dual N ((Algebra.linearMap K N).comp f)
  exact ⟨g, fun x => by rw [← map_dlog, hg]; rfl⟩
public def extendDual : Dual K Ω[K⁄k] →ₗ[K] Dual N Ω[N⁄k] where
  toFun f := (exists_dual k K N f).choose
  map_add' f g := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.add_apply, (exists_dual k K N _).choose_spec]
  map_smul' r f := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.smul_apply, (exists_dual k K N _).choose_spec, Algebra.smul_def]
lemma extendDual_dlog (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (dlog k (algebraMap K N x)) = algebraMap K N (f (dlog k x)) :=
  (exists_dual k K N f).choose_spec x
lemma extendDual_D (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (KaehlerDifferential.D k N (algebraMap K N x)) =
      algebraMap K N (f (KaehlerDifferential.D k K x)) := by
  simp only [← self_smul_dlog, map_smul, extendDual_dlog, smul_eq_mul, map_mul]
variable {k K N} {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]
lemma extendDual_natural (σ : N →ₐ[K] L) (f : Dual K Ω[K⁄k]) (x : N) :
    extendDual k K L f (dlog k (σ x)) = σ (extendDual k K N f (dlog k x)) := by
  let : Algebra N L := σ.toRingHom.toAlgebra
  have : IsScalarTower K N L := .of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsScalarTower k N L := .of_algebraMap_eq fun y => by
    rw [IsScalarTower.algebraMap_apply k K N, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
  have h : ((extendDual k K L f).restrictScalars N).comp (KaehlerDifferential.map k k N L) =
      (Algebra.linearMap N L).comp (extendDual k K N f) := by
    apply dual_ext k K N
    intro y
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      map_dlog, ← IsScalarTower.algebraMap_apply, extendDual_dlog]
  change extendDual k K L f (dlog k (algebraMap N L x)) = _
  rw [← map_dlog]
  exact DFunLike.congr_fun h (dlog k x)
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateTensor
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Module
variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

section
open KaehlerDifferential
variable (E)
public def extend : (Derivation ℚ L L) →ₗ[L] Dual E Ω[E⁄ℚ] :=
  (extendDual ℚ L E).comp (linearMapEquivDerivation ℚ L).symm.toLinearMap
lemma extend_D (d : (Derivation ℚ L L)) (x : L) :
    extend E d (D ℚ E (algebraMap L E x)) = algebraMap L E (d x) := by
  refine (extendDual_D ℚ _ _ d.liftKaehlerDifferential x).trans ?_
  rw [Derivation.liftKaehlerDifferential_comp_D]
lemma extend_dlog (d : (Derivation ℚ L L)) (x : L) :
    extend E d (dlog ℚ (algebraMap L E x)) = algebraMap L E (d x / x) := by
  rw [dlog, map_smul, smul_eq_mul, extend_D, div_eq_inv_mul, map_mul, map_inv₀]
variable {E}
public def logdet (d : I → (Derivation ℚ L L)) (x : I → E) : E :=
  (Matrix.of fun i j => extend E (d i) (dlog ℚ (x j))).det
lemma logdet_map (σ : E →ₐ[L] E) (d : I → (Derivation ℚ L L)) (x : I → E) :
    σ (logdet d x) = logdet d (fun j => σ (x j)) := by
  rw [logdet, σ.map_det, logdet]
  apply congrArg Matrix.det
  ext i j
  exact (extendDual_natural σ (d i).liftKaehlerDifferential (x j)).symm
end
section Determinant
variable {K : Type} [Field K] [CharZero K]
private lemma dual_expand {J : Type} [Fintype J] (b : Basis J L E) (f : Dual E Ω[E⁄ℚ]) :
    ∃ d : J → (Derivation ℚ L L), (∑ j, b j • extend E (d j)) = f := by
  let u := KaehlerDifferential.map ℚ ℚ L E
  let g (j : J) : Dual L Ω[L⁄ℚ] :=
    (b.coord j).comp ((f.restrictScalars L).comp u)
  let D := KaehlerDifferential.linearMapEquivDerivation ℚ L (M := L)
  refine ⟨fun j => D (g j), dual_ext ℚ L E fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (b.sum_repr _)
  rw [LinearMap.smul_apply]
  change b j * (extendDual ℚ L E (D.symm (D (g j)))) _ = _
  rw [D.symm_apply_apply, extendDual_dlog]
  rw [Algebra.smul_def, mul_comm _ (b j)]
  rw [← map_dlog]
  rfl
private lemma detect (m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E)
    (f : I → Dual E Ω[E⁄ℚ]) (hf : m f ≠ 0) :
    ∃ d : I → (Derivation ℚ L L), m (fun i => extend E (d i)) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis L E
  choose d hd using fun i => dual_expand b (f i)
  apply hf
  rw [← funext hd, m.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [m.map_smul_univ, h (fun i => d i (r i)), smul_zero]
variable [Algebra K E]
omit [CharZero E] in
private lemma eval_det (b : Basis I K Ω[K⁄ℚ]) (P : I → Ω[K⁄ℚ] →ₗ[K] E)
    (x : I → Ω[K⁄ℚ]) :
    (Matrix.of fun i j => P i (b j)).det * algebraMap K E (b.det x) =
      (Matrix.of fun i j => P i (x j)).det := by
  rw [Basis.det_apply, (algebraMap K E).map_det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  conv_rhs => rw [← b.sum_repr (x j), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.of_apply, map_smul, Algebra.smul_def, mul_comm]
  rfl
end Determinant
variable {K : Type} [Field K] [CharZero K]
private lemma reference (θ : K →+* E) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ s : MultilinearMap L (fun _ : I => (Derivation ℚ L L)) E, (∃ d, s d ≠ 0) ∧
      ∀ d (x : I → K), s d * θ (b.det (fun j => dlog ℚ (x j))) =
        logdet d (fun j => θ (x j)) := by
  let := θ.toAlgebra
  let u := KaehlerDifferential.map ℚ ℚ K E
  let m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ =>
      LinearMap.pi fun j => LinearMap.applyₗ (u (b j)))
  refine ⟨(m.restrictScalars L).compLinearMap (fun _ => extend E), ?_, ?_⟩
  · choose f hf using fun i =>
      exists_extend_dual E ((Algebra.linearMap K E).comp (b.coord i))
    refine detect m f ?_
    change (Matrix.of fun i j => f i (u (b j))).det ≠ 0
    have : Matrix.of (fun i j => f i (u (b j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, hf, LinearMap.comp_apply, Algebra.linearMap_apply]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · intro d x
    let P i := ((extend E (d i)).restrictScalars K).comp u
    refine (eval_det b P (fun j => dlog ℚ (x j))).trans (congrArg Matrix.det ?_)
    ext i j
    exact congrArg (extend E (d i)) (map_dlog ..)
variable {G : Type} [Group G] [Fintype G] [MulSemiringAction G E]
section Trace
variable (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
public def conjugate (g : G) : E →ₐ[L] E where
  __ := MulSemiringAction.toRingHom G E g
  commutes' x := (fixed _).mpr ⟨x, rfl⟩ g
include fixed in
omit [CharZero L] [CharZero E] [FiniteDimensional L E] in
private lemma trace : ∃ t : E →ₗ[L] L, ∀ z, algebraMap L E (t z) = ∑ g : G, g • z := by
  let f : E →ₗ[L] E := ∑ g : G, (conjugate fixed g).toLinearMap
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L E)
    (LinearMap.ker_eq_bot.mpr (algebraMap L E).injective)
  refine ⟨p.comp f, fun z => ?_⟩
  have hf : f z = ∑ g : G, g • z := LinearMap.sum_apply _ _ _
  rw [LinearMap.comp_apply, ← hf]
  have hfix (g : G) : g • f z = f z := by
    rw [hf, Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • z)
  obtain ⟨x, hx⟩ := (fixed _).mp hfix
  rw [← hx]
  exact congrArg _ (DFunLike.congr_fun hp x)
include fixed in
omit [CharZero L] [FiniteDimensional L E] [Fintype I] [DecidableEq I] in
private lemma tensor_norm {P : Type} [AddCommGroup P] [Module L P]
    (s : MultilinearMap L (fun _ : I => P) E) (hs : ∃ d, s d ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => P) L, m ≠ 0 ∧
      ∀ d, algebraMap L E (m d) =
        ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
  obtain ⟨t, ht⟩ := trace fixed
  let m : MultilinearMap L (fun _ : Σ _ : G, I => P) L :=
    t.compMultilinearMap ((MultilinearMap.mkPiAlgebra L G E).compMultilinearMap
      fun g => (conjugate fixed g).toLinearMap.compMultilinearMap s)
  have hm d : algebraMap L E (m d) =
      ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
    change algebraMap L E (t (∏ g : G, g • s (fun i => d ⟨g, i⟩))) = _
    rw [ht]
    simp only [Finset.smul_prod', mul_smul]
  refine ⟨m, ?_, hm⟩
  intro h
  obtain ⟨d, hd⟩ := hs
  have eq (h : G) : (∏ g : G, (h * g) • s d) = ∏ g : G, g • s d :=
    Equiv.prod_comp (Equiv.mulLeft h) (fun g => g • s d)
  have hm' := hm (fun p => d p.2)
  simp only [h, zero_apply, map_zero, eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hm'
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Finset.prod_ne_zero_iff.mpr ?_) hm'.symm
  exact fun g _ => (map_ne_zero (conjugate fixed g)).mpr hd
end Trace
public lemma exists_tensor
    (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
    (θ : G → K →+* E)
    (heq : ∀ g h x, g • θ h x = θ (g * h) x)
    (b : Basis I K Ω[K⁄ℚ])
    {A : Type} (f : A → I → K) (J : A → K)
    (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j))) (hne : ∀ a, J a ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => (Derivation ℚ L L)) L, m ≠ 0 ∧
      ∀ (w : AbsoluteValue E ℝ), IsNonarchimedean w →
        ∀ (ball : Set (Derivation ℚ L L)) (C : G → ℝ),
        (∀ g, ∃ a, ∀ d : I → (Derivation ℚ L L), (∀ i, d i ∈ ball) →
          w (logdet d (fun j => θ g (f a j))) ≤ Real.exp (C g) * w (θ g (J a))) →
        ∀ d, (∀ p, d p ∈ ball) → w (algebraMap L E (m d)) ≤ Real.exp (∑ g, C g) := by
  obtain ⟨s, hs, hdet⟩ := reference (L := L) (θ 1) b
  obtain ⟨m, hm, hm'⟩ := tensor_norm fixed s hs
  refine ⟨m, hm, ?_⟩
  intro w hw ball C hc d hd
  have bound (g : G) (d : I → (Derivation ℚ L L)) (hd : ∀ i, d i ∈ ball) :
      w (g • s d) ≤ Real.exp (C g) := by
    obtain ⟨a, ha⟩ := hc g
    have heq' x : conjugate fixed g (θ 1 x) = θ g x := by
      change g • θ 1 x = _
      rw [heq, mul_one]
    have hd' := congrArg (conjugate fixed g) (hdet d (f a))
    rw [← hJ, map_mul, logdet_map] at hd'
    simp only [heq'] at hd'
    apply le_of_mul_le_mul_right _ (w.pos ((map_ne_zero (θ g)).mpr (hne a)))
    rw [← map_mul]
    exact (congrArg w hd').le.trans (ha d hd)
  rw [hm']
  refine (hw.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun h _ => ?_)
  rw [map_prod, ← Equiv.sum_comp (Equiv.mulLeft h) C, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => w.nonneg _) fun _ _ =>
    bound _ _ (fun _ => hd _)
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Transcendence.Deep.Gauss.Core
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
public def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b
@[simp] theorem coe_toValuation (a : A) : (toValuation v hv a : ℝ) = v a := rfl
theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))
variable {L : Type*} [Field L]
public def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := w x
  map_mul' _ _ := congrArg NNReal.toReal (w.map_mul _ _)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := NNReal.coe_eq_zero.trans w.zero_iff
  add_le' x y := NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))
theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)
variable (L) [Algebra A L] [IsFractionRing A L]
public def fracAbs : AbsoluteValue L ℝ :=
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
public def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)
theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one
end Polynomial
end Gauss
variable {k : Type*} [Field k]
section
variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
public def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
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
public structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖
namespace Gauss
variable {ι : k →+* Ω} {x : Ω}
public def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ where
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
omit hx in
theorem transcendental [Algebra k Ω] (hx : IsGauss (algebraMap k Ω) x) :
    Transcendental k x :=
  transcendental_iff_injective.2 hx.eval_injective
theorem ne_zero : x ≠ 0 := norm_pos_iff.mp (hx.norm_eq_one.symm ▸ zero_lt_one)
public def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective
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
theorem norm_eval (f : k[X]) (v : AbsoluteValue k ℝ) (he : ∀ a, ‖ι a‖ = v a) :
    ‖f.eval₂ ι x‖ = f.gaussNorm v 1 :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [hx.norm_eval_le_iff, Gauss.gaussNorm_le_iff, he]
theorem norm_evalRat (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (he : ∀ a, ‖ι a‖ = v a) (f : RatFunc k) : ‖hx.evalRat f‖ = gaussAbs v hv f := by
  rw [← f.num_div_denom]
  simp only [map_div₀, evalRat_polynomial, gaussAbs_polynomial, norm_div, hx.norm_eval _ v he]
omit hx in
theorem of_multiples (h : ‖x‖ = 1)
    (hgood : ∀ f : k[X], f ≠ 0 → ∃ g : k[X], g ≠ 0 ∧ f ∣ g ∧
      ∀ i, ‖ι (g.coeff i)‖ ≤ ‖g.eval₂ ι x‖) :
    IsGauss ι x := by
  refine ⟨h, fun f i ↦ ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨_, hne, ⟨g, rfl⟩, hfg⟩ := hgood f hf
  let v := Gauss.polyAbs (Gauss.pullAbs ι) Gauss.nonarch_pullAbs
  have hv (p : k[X]) := (Gauss.gaussNorm_le_iff (Gauss.pullAbs ι) (f := p)).mp le_rfl
  apply le_trans (hv f i)
  apply le_of_mul_le_mul_right _ (v.pos (right_ne_zero_of_mul hne))
  change v f * v g ≤ _
  rw [← map_mul]
  apply le_trans ((Gauss.gaussNorm_le_iff (Gauss.pullAbs ι)).mpr hfg)
  rw [eval₂_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (Gauss.norm_eval_le h.le g (hv g)) (norm_nonneg _)
theorem extend [Algebra k k'] [Algebra.IsAlgebraic k k']
    (j : k' →+* Ω) (hj : j.comp (algebraMap k k') = ι) : IsGauss j x := by
  subst ι
  apply of_multiples hx.norm_eq_one
  intro f hf
  obtain ⟨g, hg, h⟩ := exists_dvd_map_of_isAlgebraic (R := k) hf
  refine ⟨_, ?_, h, fun i ↦ ?_⟩
  · exact Polynomial.map_ne_zero hg
  · rw [coeff_map, eval₂_map]
    exact hx.norm_coeff_le g i
omit [IsUltrametricDist Ω] in
theorem pow {n : ℕ} (hn : 0 < n) : IsGauss ι (x ^ n) := by
  refine ⟨by simp [norm_pow, hx.norm_eq_one], fun f i ↦ ?_⟩
  have h := hx.norm_coeff_le (expand k n f) (i * n)
  rw [coeff_expand hn, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hn] at h
  change ‖ι _‖ ≤ ‖(f.comp (X ^ n)).eval₂ ι x‖ at h
  rwa [eval₂_comp, eval₂_pow, eval₂_X] at h
omit hx in
theorem of_pow {n : ℕ} (hx : IsGauss ι (x ^ n)) (hn : 0 < n) : IsGauss ι x := by
  have h := hx.norm_eq_one
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at h
  apply of_multiples h
  intro f hf
  have ha : IsAlgebraic k (AdjoinRoot.root f) :=
    ⟨f, hf, (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self⟩
  obtain ⟨g, hg, hĝ⟩ := ha.pow n
  refine ⟨expand k n g, (expand_ne_zero hn).2 hg, ?_, fun i ↦ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    change (aeval (AdjoinRoot.root f)) (g.comp (X ^ n)) = 0
    rwa [aeval_comp, map_pow, aeval_X]
  · rw [coeff_expand hn]
    split
    · change ‖ι _‖ ≤ ‖(g.comp (X ^ n)).eval₂ ι x‖
      rw [eval₂_comp, eval₂_pow, eval₂_X]
      exact hx.norm_coeff_le _ _
    · simp
omit [IsUltrametricDist Ω] in
theorem inv : IsGauss ι x⁻¹ := by
  refine ⟨by simp [hx.norm_eq_one], fun f i ↦ ?_⟩
  let := invertibleOfNonzero (inv_ne_zero hx.ne_zero)
  rw [← eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, norm_mul, norm_pow, norm_inv,
    hx.norm_eq_one, inv_one, one_pow, mul_one]
  simpa only [coeff_reverse, revAt_invol] using
    hx.norm_coeff_le f.reverse (revAt f.natDegree i)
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
theorem coeff_interleave {A : Type*} [CommSemiring A] {n : ℕ} (f : Fin n → A[X])
    (i : Fin n) (m : ℕ) :
    (∑ j, expand A n (f j) * X ^ (j : ℕ)).coeff (m * n + i) = (f i).coeff m := by
  have hn : 0 < n := i.pos
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow, coeff_expand hn, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hn]
  · intro j _ h
    rw [coeff_mul_X_pow']
    split
    case isTrue hj =>
      rw [coeff_expand hn, if_neg]
      rintro ⟨q, hq⟩
      have h' : m * n + (i : ℕ) = q * n + j := by
        rw [Nat.mul_comm q, ← hq, Nat.sub_add_cancel hj]
      have := congrArg (· % n) h'
      simp [Nat.mod_eq_of_lt] at this
      exact h (Fin.ext this.symm)
    case isFalse => rfl
  · simp
end Gauss
namespace IsGauss
variable [IsUltrametricDist Ω] {ι : k →+* Ω} {x : Ω} {n : ℕ}
theorem norm_component_polynomial_le
    (hx : IsGauss ι x) (g : Fin n → k[X]) (i : Fin n) :
    ‖(g i).eval₂ ι (x ^ n)‖ ≤ ‖∑ j, (g j).eval₂ ι (x ^ n) * x ^ (j : ℕ)‖ := by
  rw [(hx.pow i.pos).norm_eval_le_iff]
  intro m
  rw [← Gauss.coeff_interleave g]
  refine le_trans (hx.norm_coeff_le _ _) (le_of_eq (congrArg norm ?_))
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval₂_mul, eval₂_pow, eval₂_X]
  congr 1
  change ((g j).comp (X ^ n)).eval₂ ι x = _
  rw [eval₂_comp, eval₂_pow, eval₂_X]
theorem norm_component_rat_le
    (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → RatFunc k) (i : Fin n) :
    ‖(hx.pow hn).evalRat (g i)‖ ≤
      ‖∑ j, (hx.pow hn).evalRat (g j) * x ^ (j : ℕ)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) g
  choose f hf using hb
  have hmul (j : Fin n) :
      b.1.eval₂ ι (x ^ n) * (hx.pow hn).evalRat (g j) = (f j).eval₂ ι (x ^ n) := by
    rw [← (hx.pow hn).evalRat_polynomial, ← (hx.pow hn).evalRat_polynomial,
      hf, Algebra.smul_def, map_mul]
  have hpos : 0 < ‖b.1.eval₂ ι (x ^ n)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (hx.pow hn).eval_injective).mpr
      (nonZeroDivisors.ne_zero b.property))
  apply le_of_mul_le_mul_left _ hpos
  rw [← norm_mul, ← norm_mul, hmul, Finset.mul_sum]
  simp_rw [← mul_assoc, hmul]
  exact hx.norm_component_polynomial_le f i
theorem norm_component_le (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → Ω)
    (hg : ∀ j, g j ∈ closure (Set.range (hx.pow hn).evalRat)) (i : Fin n) :
    ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖ := by
  have h : g ∈ closure (Set.univ.pi fun _ ↦ Set.range (hx.pow hn).evalRat) := by
    rw [closure_pi_set]
    exact fun j _ ↦ hg j
  refine closure_minimal
    (t := {g : Fin n → Ω | ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖})
    ?_ (isClosed_le (continuous_apply i).norm
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const).norm) h
  rintro c hc
  choose u hu using fun j ↦ hc j trivial
  show ‖c i‖ ≤ _
  simp_rw [← hu]
  exact hx.norm_component_rat_le hn u i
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

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.UnitCriterion
section
section
namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog
variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}
public structure OrderMap (O : ValuationSubring K) (ord : K → κ) : Prop where
  vanishes : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0
  mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
lemma val_eq_one_iff (x : K) (hx : x ≠ 0) :
    O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  have h : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [inv_le_one₀ h, le_antisymm_iff.symm]
private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CharZero κ] (f : A →+ B) (g : A →+ κ) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ e : B →+ κ, ∀ a, e (f a) = g a := by
  let p := f.toIntLinearMap
  let q := p.ker.liftQ g.toIntLinearMap (fun a ha => h a ha)
  have : Module.Injective ℤ κ := (Module.Baer.of_divisible κ).injective
  obtain ⟨e, he⟩ := Module.Injective.out
    (p.range.subtype ∘ₗ p.quotKerEquivRange.toLinearMap)
    (p.range.subtype_injective.comp p.quotKerEquivRange.injective) q
  refine ⟨e.toAddMonoidHom, fun a => ?_⟩
  exact he (p.ker.mkQ a)
open Additive in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dif_neg (Units.ne_zero _), Units.mk0_val]
    exact he a
open Additive in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this
lemma residue_char_zero (k : Type) [Field k] [CharZero k] [Algebra k K]
    (hk : ∀ x, algebraMap k K x ∈ O) (red : O →+* κ) : CharZero κ := by
  let f := red.comp ((algebraMap k K).codRestrict O hk)
  constructor
  intro a b h
  exact Nat.cast_injective (R := k) (f.injective (by rwa [map_natCast, map_natCast]))
end Dlog
lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalDeterminant
section
section
open KaehlerDifferential
namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry
variable {N : Type} [Field N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue N ℝ) (hw : IsNonarchimedean w)
include hw
private theorem det_integral (M : Matrix ι ι N) (h : ∀ i j, w (M i j) ≤ 1) :
    w M.det ≤ 1 ∧ (∀ i, (∀ j, w (M i j) < 1) → w M.det < 1) := by
  let v := OAI.NumberTheory.Transcendence.Gauss.toValuation w hw
  let O := v.valuationSubring
  let A : Matrix ι ι O := Matrix.of fun i j => ⟨M i j, h i j⟩
  let red := IsLocalRing.residue O
  have zero (x : O) : red x = 0 ↔ w x < 1 :=
    (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff N v)
  have he : (A.det : N) = M.det := (algebraMap O N).map_det A
  rw [← he]
  refine ⟨A.det.property, fun i hi => ?_⟩
  rw [← zero, red.map_det]
  exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => (zero (A i j)).mpr (hi j))
private theorem det_rank_one
    (M : Matrix ι ι N) (d c : ι → N) (t : N) (ht : 0 < w t) (hlt : w t < 1)
    (hd : ∀ i, w (d i) ≤ 1) (hc : ∀ j, w (c j) ≤ 1)
    (hM : ∀ i j, w (M i j - c j * (t⁻¹ * d i)) ≤ 1) :
    w M.det ≤ (w t)⁻¹ ∧ ((∀ j, w (c j) < 1) → w M.det < (w t)⁻¹) := by
  have ht0 : t ≠ 0 := fun h => (ne_of_gt ht) (by rw [h, map_zero])
  let A := Matrix.of fun i j => M i j - c j * (t⁻¹ * d i)
  let B := Matrix.of fun i (_ : Unit) => -d i
  let C := Matrix.of fun (_ : Unit) j => c j
  let T := Matrix.of fun (_ _ : Unit) => t
  let : Invertible T := {
    invOf := Matrix.of fun _ _ => t⁻¹
    invOf_mul_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
    mul_invOf_self := by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, T, ht0]
  }
  have he : A - B * ⅟ T * C = M := by
    rw [show ⅟ T = Matrix.of (fun _ _ => t⁻¹) from rfl]
    ext i j
    simp [Matrix.mul_apply, A, B, C, mul_comm]
  have h := det_integral w hw (Matrix.fromBlocks A B C T) (by
    rintro (i|i) (j|j)
    · exact hM i j
    · change w (-d i) ≤ _
      rw [w.map_neg]
      exact hd _
    · exact hc _
    · exact hlt.le)
  have ht' : T.det = t := Matrix.det_unique T
  rw [Matrix.det_fromBlocks₂₂, ht', he, map_mul] at h
  rw [← one_div, le_div_iff₀' ht, lt_div_iff₀' ht]
  refine ⟨h.1, fun hstrict => h.2 (.inr ()) ?_⟩
  rintro (j|j)
  · exact hstrict _
  · exact hlt
variable {k : Type} [Field k] [Algebra k N]
private theorem bound_span (f : Ω[N⁄k] →ₗ[N] N) (S : Set Ω[N⁄k])
    (hf : ∀ v ∈ S, w (f v) ≤ 1) {v : Ω[N⁄k]}
    (hv : v ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring S) :
    w (f v) ≤ 1 := by
  induction hv using Submodule.span_induction with
  | mem x h => exact hf x h
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact (hw _ _).trans (max_le ha hb)
  | smul a _ _ hx =>
    rw [← IsScalarTower.algebraMap_smul N, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) a.property).trans hx
variable (K : Type) [Field K] [Algebra k K] [Algebra K N] [IsScalarTower k K N]
    [CharZero N] [Algebra.IsAlgebraic K N]
private theorem mem_span (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1) (y : N) :
    dlog k y ∈ Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
      (Set.range (fun x => dlog k (algebraMap K N x))) := by
  have : CharZero k := CharZero.of_module N
  exact h.restrict k K _ hk _ (dlog_mem k _ _) (by rw [span_dlog_of_algebraic]; trivial)
theorem det_log (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (f i (dlog k (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  exact (det_integral w hw _ fun i j =>
    bound_span w hw _ _
      (by rintro _ ⟨x, rfl⟩; exact hf _ _) (mem_span w hw K h hk (a j))).1
omit hw [CharZero N] in
private theorem dlog_zpow_aux {x : N} (hx : x ≠ 0) (n : ℤ) :
    dlog k (x ^ n) = n • dlog k x := by
  unfold dlog
  rw [Derivation.leibniz_zpow, smul_comm _ n, smul_smul, zpow_sub₀ hx, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx), one_mul]
private theorem split_pole (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (y : N) :
    ∃ c : N, w c ≤ 1 ∧ (w y = 1 → w c < 1) ∧
      dlog k y - c • dlog k (algebraMap K N π) ∈
        Submodule.span (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
          ((fun x => dlog k (algebraMap K N x)) '' {x | w (algebraMap K N x) = 1}) := by
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  let e := algebraMap K N
  let S := Submodule.span O ((fun x => dlog k (e x)) '' {x | w (e x) = 1})
  have h0 : e π ≠ 0 := (map_ne_zero w).mp hπ.ne'
  have hy : dlog k y ∈ S ⊔ Submodule.span O {dlog k (e π)} := by
    refine Submodule.span_le.mpr ?_ (mem_span w hw K h hk y)
    rintro _ ⟨x, rfl⟩
    change dlog k (e x) ∈ _
    by_cases hx : x = 0
    · rw [hx, map_zero, dlog_zero]; exact zero_mem _
    obtain ⟨n, hn : w (e x) = w (e π) ^ _⟩ := hd x hx
    refine Submodule.mem_sup.mpr ⟨dlog k (e (x / π ^ n)),
      Submodule.subset_span ⟨_, ?_, rfl⟩, dlog k (e π ^ n), ?_, ?_⟩
    · change w (e _) = 1
      rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, div_self (zpow_ne_zero _ hπ.ne')]
    · rw [dlog_zpow_aux h0]
      exact zsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
    · rw [map_div₀, map_zpow₀, dlog_div _ ((map_ne_zero e).mpr hx) (zpow_ne_zero _ h0),
        sub_add_cancel]
  obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hdif : dlog k y - (c : N) • dlog k (e π) ∈ S := by
    rw [← he, show (c : N) = algebraMap O N c from rfl, IsScalarTower.algebraMap_smul,
      add_sub_cancel_right]
    exact hz
  refine ⟨c, c.property, fun hy1 => ?_, hdif⟩
  by_contra! hge
  have hc : w (c : N) = 1 := le_antisymm c.property hge
  have hc0 : (c : N) ≠ 0 := (map_ne_zero w).mp (hc ▸ one_ne_zero)
  let U := Submodule.span O (dlog k '' {y : N | y ∈ O ∧ y⁻¹ ∈ O})
  have hgen {x : N} (hx : w x = 1) : dlog k x ∈ U :=
    Submodule.subset_span ⟨_, ⟨hx.le, (show w x⁻¹ ≤ 1 by rw [map_inv₀, hx, inv_one])⟩, rfl⟩
  have hs : S ≤ U := Submodule.span_le.mpr (by rintro _ ⟨_, ha, rfl⟩; exact hgen ha)
  have hpi : dlog k (e π) ∈ U := by
    have hm := U.sub_mem (hgen hy1) (hs hdif)
    rw [sub_sub_cancel] at hm
    let b : O := ⟨(c : N)⁻¹, show w _ ≤ 1 by rw [map_inv₀, hc, inv_one]⟩
    have hm' := U.smul_mem b hm
    rw [← IsScalarTower.algebraMap_smul N, smul_smul, show algebraMap O N b = (c : N)⁻¹ from rfl,
      inv_mul_cancel₀ hc0, one_smul] at hm'
    exact hm'
  have : CharZero k := CharZero.of_module N
  have hh : w ((algebraMap K N π)⁻¹) ≤ 1 := (h.unit k O hk _ hpi).2
  rw [map_inv₀, inv_le_one₀ hπ] at hh
  exact hlt.not_ge hh
theorem det_discrete (h : DlogIsometry) (hk : ∀ x, w (algebraMap k N x) ≤ 1)
    (π : K) (hπ : 0 < w (algebraMap K N π)) (hlt : w (algebraMap K N π) < 1)
    (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, w (algebraMap K N x) = w (algebraMap K N π) ^ n)
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ (w (algebraMap K N π))⁻¹ ∧
    ((∀ j, w (a j) = 1) →
      w (Matrix.of fun i j => f i (dlog k (a j))).det < (w (algebraMap K N π))⁻¹) := by
  choose c hc using (fun j => split_pole w hw K h hk π hπ hlt hd (a j))
  have hh := det_rank_one w hw (Matrix.of fun i j => f i (dlog k (a j)))
    (fun i => f i (D k N (algebraMap K N π))) c _ hπ hlt
    (fun i => hf i _ hlt.le) (fun j => (hc j).1) (by
      intro i j
      have hb := bound_span w hw (f i) _ (by
        rintro _ ⟨x, hx, rfl⟩
        change w (f i (dlog k (algebraMap K N x))) ≤ _
        change w (algebraMap K N x) = 1 at hx
        rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, hx, inv_one, one_mul]
        exact hf i x hx.le) (hc j).2.2
      simpa only [Matrix.of_apply, dlog, map_sub, map_smul, smul_eq_mul] using hb)
  exact ⟨hh.1, fun hu => hh.2 fun j => (hc j).2.1 (hu j)⟩
open Polynomial in
omit [CharZero N] [Algebra.IsAlgebraic K N] in
theorem det_etale
    (f : ι → Ω[N⁄k] →ₗ[N] N)
    (hf : ∀ i x, w (algebraMap K N x) ≤ 1 → w (f i (D k N (algebraMap K N x))) ≤ 1)
    (a : ι → N)
    (ha : ∀ j, w (a j) = 1)
    (het : ∀ j, ∃ p : K[X], aeval (a j) p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧
      w (aeval (a j) (derivative p)) = 1) :
    w (Matrix.of fun i j => f i (dlog k (a j))).det ≤ 1 := by
  refine (det_integral w hw _ ?_).1
  intro i j
  rw [Matrix.of_apply, dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, ha, inv_one, one_mul]
  obtain ⟨p, hp, hc, hd⟩ := het j
  let d := (f i).compDer (D k N)
  have h := d.apply_aeval_eq (a j) p
  rw [hp, map_zero, smul_eq_mul] at h
  change w (d (a j)) ≤ 1
  rw [← one_mul (w _), ← hd, ← map_mul, eq_neg_of_add_eq_zero_right h.symm, w.map_neg, hd]
  rw [p.as_sum_support, map_sum, map_sum, map_sum]
  let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
  change (∑ _ ∈ _, _) ∈ O
  apply sum_mem
  intro n _
  rw [Derivation.mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
    smul_eq_mul]
  exact mul_mem (pow_mem (show a j ∈ O from (ha j).le) _) (hf _ _ (hc n))
end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.EtaleOrbits
section
section
namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry
open MulAction Polynomial
theorem orbit_etale {N : Type*} [Field N] (w : AbsoluteValue N ℝ)
    (hw : IsNonarchimedean w) (K : Type*) [Field K] [Algebra K N]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G N]
    (hfix : ∀ x, (∀ g : G, g • x = x) → x ∈ Set.range (algebraMap K N))
    (a : N) (ha : ∀ g : G, w (g • a) ≤ 1)
    (hunit : ∀ g : G, a ≠ g • a → w (a - g • a) = 1) :
    ∃ p : K[X], aeval a p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧ w (aeval a (derivative p)) = 1 := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨p, hp : p.map _ = prodXSubSMul G N a⟩ :=
    (mem_map_range (p := prodXSubSMul G N a) (algebraMap K N)).mpr (fun n =>
      hfix _ (fun g => prodXSubSMul.coeff G N a g n))
  let x := ofQuotientStabilizer G a
  have eq : prodXSubSMul G N a = ∏ g, (X - C (x g)) := rfl
  refine ⟨p, by rw [aeval_def, ← eval_map, hp, prodXSubSMul.eval], ?_, ?_⟩
  · let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
    have hx (g) : x g ∈ O := QuotientGroup.induction_on g ha
    let q : O[X] := ∏ g, (X - C (⟨x g, hx g⟩ : O))
    have hq : q.map (algebraMap O N) = prodXSubSMul G N a := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eq]
      rfl
    intro n
    rw [← coeff_map, hp, ← hq, coeff_map]
    exact (q.coeff n).property
  · rw [aeval_def, ← eval_map, ← derivative_map, hp, eq]
    let e : G ⧸ stabilizer G a := QuotientGroup.mk (1 : G)
    have he : x e = a := one_smul G a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod, map_prod]
    apply Finset.prod_eq_one
    intro g hg
    have hn : g ≠ e := (Finset.mem_erase.mp hg).1
    have hn' : a ≠ x g := he ▸ ((injective_ofQuotientStabilizer G a).ne hn.symm)
    obtain ⟨h, hh : h • a = x g⟩ := ofQuotientStabilizer_mem_orbit G a g
    rw [← hh] at hn' ⊢
    exact hunit h hn'
end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.LocalCost
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Topology OAI.NumberTheory.Transcendence.Arith

section Stage
variable {K I : Type} [Field K] [NumberField K]
private lemma ram_step : ∀ v : Place K, ram v + step v = (ArithmeticLimit.step) v
  | .inf _ => add_zero _
  | .fin v => ram_add_step v
private lemma price_eq {v : Place K} {r : ℕ} (hm : Real.log (v.abv r) = -(ArithmeticLimit.step) v)
    (x : I → K) :
    price v r x = ram v + penalty v x := by
  apply min_eq_left
  rw [hm, abs_neg, abs_of_nonneg (ArithmeticLimit.step_nonneg v), ← ram_step]
  exact add_le_add le_rfl (penalty_le _ _)
private lemma round_ram {v : Place K} {x : K} (h : Real.log (v.abv x) < (ArithmeticLimit.step) v) :
    Real.log (v.abv x) ≤ ram v := by
  cases v with
  | inf _ => exact h.le
  | fin v =>
    obtain ⟨n, hn : Real.log (v.place.abv x) = n * step v.place⟩ :=
      ArithmeticLimit.ticks_fin v x (step_fin_pos v)
    rw [← ram_step, hn] at h
    rw [hn]
    let m := v.e - 1
    change (n : ℝ) * step v.place < m * step v.place + step v.place at h
    rw [← add_one_mul, mul_lt_mul_iff_left₀ (step_fin_pos v)] at h
    have : n < m + 1 := by exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (step_nonneg _)
    exact_mod_cast Int.le_of_lt_add_one this
end Stage
namespace Witness
variable {ι K I : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)
  (ℓ : ArithmeticLimit u H W.N W.φ)
  (v : ℓ.V)



public lemma trivial_rat (q : ℚ) : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (algebraMap ℚ W.E q) ≤ 1 := by
  change (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (q : W.E) ≤ 1
  rw [Rat.cast_def, map_div₀, ℓ.trivial_nat _ _ q.den_ne_zero, div_one]
  exact (ℓ.G.nonarch v).apply_intCast_le_one
public def ball : Set (Derivation ℚ W.L W.L) :=
  {d | ∀ z, ((ArithmeticLimit.τ ℓ v) = 0 ∨ (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) = 1) → (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (d z / z)) ≤ 1}
private lemma ball_integral {d} (hd : d ∈ W.ball ℓ v)
    (z) (hz : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) ≤ 1) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (extend W.E d (KaehlerDifferential.D ℚ W.E ((algebraMap (Witness.L W) (Witness.E W)) z))) ≤ 1 := by
  rw [extend_D]
  have unit y (hy : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) y) = 1) : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (d y)) ≤ 1 := by
    have h := hd y (Or.inr hy)
    rwa [map_div₀, map_div₀, hy, div_one] at h
  rcases hz.eq_or_lt with h|h
  · exact unit z h
  have h1 : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) (z + 1)) = 1 := by
    rw [map_add, map_one, (ℓ.G.nonarch v).add_eq_right_of_lt, map_one]
    rwa [map_one]
  simpa only [map_add, d.map_one_eq_zero, add_zero] using unit _ h1
private def Clean : Prop :=
  ∀ a, tests (fun g j => W.θ g (x j)) a ≠ 0 → (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (tests (fun g j => W.θ g (x j)) a) = 1
private def Marked : Prop :=
  ∀ᶠ z : W.Site in ℓ.spot v, Real.log (z.2.abv (W.r z.1)) = -(ArithmeticLimit.step) z.2
private lemma test_rep (a : W.G × I ⊕ W.G × W.G × I) :
    Ultrafield.mk (fun i => tests (fun g j => W.emb g i (eval (x j) i)) a) =
      W.φ (tests (fun g j => W.θ g (x j)) a) := by
  rcases a with (⟨g, j⟩ | ⟨g, h, j⟩)
  · exact W.rep_θ _ _
  · simp only [tests, map_sub W.φ, ← W.rep_θ, ← map_sub Ultrafield.mk]
    rfl
private lemma dichotomy (hv : 0 < (ArithmeticLimit.τ ℓ v)) : W.Clean ℓ v ∨ W.Marked ℓ v := by
  refine or_iff_not_imp_left.mpr ?_
  intro h
  unfold Clean at h
  push Not at h
  obtain ⟨a, hne, hbad⟩ := h
  filter_upwards [ℓ.eventual_fin hv, ℓ.eventual_pos v (W.test_rep a) hne,
    ℓ.eventual_nonunit v (W.test_rep a) hbad]
  rintro ⟨i, u⟩ hu hpos hfail
  cases u with
  | inf _ => exact False.elim (hu rfl)
  | fin u =>
    rcases W.marks i u with hm | hm
    · exact False.elim (hfail (hm.2 a ((map_ne_zero _).mp hpos.ne')))
    · rw [Place.abv_fin, hm, Real.log_inv]
      rfl
private lemma uniformizer (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) = Real.exp (-(ArithmeticLimit.τ ℓ v)) := by
  have he : Real.log ((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t)) = -(ArithmeticLimit.τ ℓ v) := by
    refine tendsto_nhds_unique (ℓ.val_lim v W.marker) ((ℓ.step_lim hv).neg.congr' ?_)
    filter_upwards [hm] with z hz
    simp only [hz, neg_div]
  have hpos : 0 < (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) := by
    refine lt_of_le_of_ne (((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)).nonneg _) (fun hw => ?_)
    rw [← hw, Real.log_zero] at he
    exact (neg_neg_of_pos hv).ne he.symm
  rw [← he, Real.exp_log hpos]
private lemma powers (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (z : W.L) (hz : z ≠ 0) :
    ∃ n : ℤ, (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) z) = (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) ((algebraMap (Witness.L W) (Witness.E W)) W.t) ^ n := by
  obtain ⟨n, hn⟩ := ℓ.ticks_rational W.rat v z hv
  refine ⟨-n, ?_⟩
  rw [W.uniformizer ℓ v hv hm]
  apply Real.log_injOn_pos (((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v)).pos ((map_ne_zero _).mpr hz)) (zpow_pos (Real.exp_pos _) _)
  rw [Real.log_zpow, Real.log_exp, Int.cast_neg, neg_mul_neg, hn]
variable {D : Type} (g : W.G)
section Price
variable [∀ i, NumberField (F i)] {y : D → K} {p : ℝ}
private lemma marked_price (hm : W.Marked ℓ v) :
    ∀ᶠ z : W.Site in ℓ.spot v, Real.log ((W.base g z).abv (W.r z.1)) =
      -(ArithmeticLimit.step) (W.base g z) := by
  filter_upwards [hm] with z hz
  rw [abv_base, map_natCast, hz, base, ArithmeticLimit.step_comap]
private lemma pays_nonunit (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {j : D} (hj : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ g (y j)) ≠ 1) :
    p = (ArithmeticLimit.τ ℓ v) := by
  refine tendsto_nhds_unique hp ((ℓ.step_lim hv).congr' ?_)
  filter_upwards [W.marked_price ℓ v g hm, ℓ.eventual_nonunit v (W.rep_θ g (y j)) hj]
    with z hz hbad
  have : ¬ ∀ i, (W.base g z).abv (eval (y i) z.1) = 1 := by
    intro he
    exact hbad ((W.abv_base g z _).symm.trans (he j))
  rw [price_eq hz, penalty_of_nonunit this, ram_step, base, ArithmeticLimit.step_comap]
private lemma pays_round (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    (hp : W.Pays ℓ v g y p) {a : W.E}
    (ha : ∀ h : W.G, (∀ z, h • W.θ g z = W.θ g z) → h • a = a)
    (hlt : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a < Real.exp (ArithmeticLimit.τ ℓ v)) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a ≤ Real.exp p := by
  rcases le_or_gt ((GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) a) 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  obtain ⟨b, hb⟩ := W.rel_inv g a ha
  have hl := ℓ.val_lim v hb
  rw [← Real.log_lt_iff_lt_exp h] at hlt
  rw [← Real.log_le_iff_le_exp h]
  apply le_of_tendsto_of_tendsto hl hp
  filter_upwards [hl.eventually_lt (ℓ.step_lim hv) hlt, W.marked_price ℓ v g hm] with z hz hm'
  have hb' : Real.log ((W.base g z).abv (b z.1)) < (ArithmeticLimit.step) (W.base g z) := by
    rw [abv_base, base, ArithmeticLimit.step_comap]
    exact (div_lt_div_iff_of_pos_right (ℓ.scl_pos z)).mp hz
  rw [← abv_base, price_eq hm']
  exact div_le_div_of_nonneg_right
    ((round_ram hb').trans (le_add_of_nonneg_right (penalty_nonneg _ _)))
    (ℓ.scl_pos z).le
end Price
variable [Fintype D] [DecidableEq D]
private lemma clean_bound (hc : W.Clean ℓ v) (hx : ∀ i, x i ≠ 0) (j : D → I)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (x (j k)))) ≤ 1 := by
  have unit h i : (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ h (x i)) = 1 :=
    hc (.inl (h, i)) ((map_ne_zero _).mpr (hx i))
  apply DlogIsometry.det_etale (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L _
    (fun i => W.ball_integral ℓ v (hd i)) _ (fun k => unit g (j k))
  intro k
  apply DlogIsometry.orbit_etale (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L W.G (fun z => (W.fixed z).mp)
  · intro h
    rw [W.smul_θ, unit]
  · intro h
    rw [W.smul_θ]
    exact fun hne => hc (.inr (g, h * g, j k)) (sub_ne_zero.mpr hne)
variable [∀ i, NumberField (F i)]
private lemma marked_bound (h : DlogIsometry) (hv : 0 < (ArithmeticLimit.τ ℓ v)) (hm : W.Marked ℓ v)
    {y : D → K} {p} (hp : W.Pays ℓ v g y p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (y k))) ≤ Real.exp p := by
  have ht := W.uniformizer ℓ v hv hm
  have bounds := DlogIsometry.det_discrete (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L h
    (W.trivial_rat ℓ v) W.t (by rw [ht]; exact Real.exp_pos _)
    (by rw [ht, Real.exp_lt_one_iff, neg_lt_zero]; exact hv)
    (W.powers ℓ v hv hm)
    (fun k => extend W.E (d k))
    (fun k => W.ball_integral ℓ v (hd k))
    (fun k => W.θ g (y k))
  rw [ht, Real.exp_neg, inv_inv] at bounds
  by_cases hu : ∀ k, (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (W.θ g (y k)) = 1
  · refine W.pays_round ℓ v g hv hm hp ?_ (bounds.2 hu)
    intro h he
    change conjugate W.fixed h _ = _
    rw [logdet_map]
    exact congrArg (logdet d) (funext fun k => he (y k))
  · obtain ⟨k, hk⟩ := not_forall.mp hu
    rw [W.pays_nonunit ℓ v g hv hm hp hk]
    exact bounds.1
public lemma spot_bound (h : DlogIsometry) (hx : ∀ i, x i ≠ 0) (j : D → I)
    {p} (hp : W.Pays ℓ v g (fun k => x (j k)) p)
    (d : D → Derivation ℚ W.L W.L) (hd : ∀ k, d k ∈ W.ball ℓ v) :
    (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (logdet d (fun k => W.θ g (x (j k)))) ≤ Real.exp p := by
  have hnonneg : 1 ≤ Real.exp p :=
    Real.one_le_exp (ge_of_tendsto' hp fun z => div_nonneg (price_nonneg ..) (ℓ.scl_pos z).le)
  rcases (ℓ.τ_nonneg v).eq_or_lt with hv | hv
  · refine le_trans ?_ hnonneg
    apply DlogIsometry.det_log (GloballyValuedField.abs (ArithmeticLimit.G ℓ) v) (ℓ.G.nonarch v) W.L h (W.trivial_rat ℓ v)
    intro k z
    rw [extend_dlog]
    exact hd k z (Or.inl hv.symm)
  · rcases W.dichotomy ℓ v hv with hc | hm
    · exact (W.clean_bound ℓ v g hc hx j d hd).trans hnonneg
    · exact W.marked_bound ℓ v g h hv hm hp d hd
end Witness
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter MeasureTheory Module OAI.NumberTheory.Transcendence.Arith
section Dimension
variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField
private lemma countable : Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
include E in
private lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]
end Dimension
private lemma no_bad {ι : Type} {A : ι → Type} [∀ i, Nonempty (A i)] {u : Ultrafilter ι}
    {f : ∀ i, A i → ℝ} {B : ι → ℝ}
    (h : ∀ a : ∀ i, A i, ¬ ∀ᶠ i in u, B i < f i (a i)) :
    ∀ᶠ i in u, ∀ x, f i x ≤ B i := by
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  exact h (fun i => Classical.epsilon fun x => B i < f i x)
    (bad.mono fun _ => Classical.epsilon_spec)
public theorem boundedDegreeJacobianBound (hiso : DlogIsometry) (hlim : ArithmeticLimitTheorem)
    (htensor : TensorBound) : BoundedDegreeJacobianBound := by
  intro ι K F _ _ _ _ _ u eval heval hdeg H hH hsmall I _ _ b A _ _ f hf J hJ hn ε hε
  apply no_bad
  intro sel bad
  obtain ⟨W⟩ := exists_witness heval hdeg hH hsmall (fun p : A × I => f p.1 p.2)
  have := countable W.E
  have : Countable W.L := (algebraMap W.L W.E).injective.countable
  have := finite_der W.L W.E
  obtain ⟨ℓ, hj⟩ := hlim u H W.N W.φ hH W.small
  obtain ⟨steps, jac⟩ := hj (algebraMap W.L W.E) W.rat
  let G := ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)
  have triv v q : G.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change ℓ.G.abs v (algebraMap W.L W.E _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.trivial_rat ℓ v q
  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  choose C hint hneg hpays using fun g => W.negative ℓ f J sel g hf hH hε bad
  have neg : (∫ v, ∑ g, C g v ∂ℓ.G.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => hneg g) Finset.univ_nonempty
  refine neg.not_ge (htensor W.L ℓ.V ℚ G ℓ.τ (.of_forall triv) steps jac _ m hm _
    (integrable_finsetSum _ (fun g _ => hint g)) (.of_forall fun v => ?_))
  refine localBound (ℓ.G.abs v) (ℓ.G.nonarch v) (W.ball ℓ v) (fun g => C g v) (fun g => ?_)
  obtain ⟨a, hp⟩ := hpays g v
  refine ⟨a, fun d hd => ?_⟩
  refine (W.spot_bound ℓ v g hiso (fun p => hf p.1 p.2) (fun i => (a, i)) hp d hd).trans_eq ?_
  rw [Real.exp_add, Real.exp_log ((ℓ.G.abs v).pos ((map_ne_zero _).mpr (hn a)))]
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.MeasureTheory.WeakLimit
section
noncomputable section
namespace OAI.MeasureTheory.WeakLimit
open _root_.MeasureTheory Filter Topology
section
variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y, ℝ))
    (cone_pos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)
include cone_pos cone_some
variable [CompactSpace Y]
private lemma extend :
    ∃ F : C(Y, ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y, _⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y, ℝ) := {
    carrier := {f | ∀ z, f z = f y}
    zero_mem' := fun _ => rfl
    add_mem' := fun p q z => congrArg₂ (· + ·) (p z) (q z)
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c), h.2⟩
  · rintro ⟨f, m⟩ h
    obtain ⟨z, h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1
variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported
private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F, c, p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y, ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]
end
variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]
section
public structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z, ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z
public def PointwiseLimit (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))
public def HasWeakLimit (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)), PointwiseLimit U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))
end
variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)
private def cone : PointedCone ℝ C(Y, ℝ) where
  carrier := {f | ∃ g : ∀ i, C(X i, ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
    ∀ x, (∀ i, x i ∈ (A i).good) →
      ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}
  zero_mem' := ⟨fun _ => 0, by simp, fun _ _ => ⟨0, le_rfl, tendsto_const_nhds⟩⟩
  add_mem' := by
    rintro a b ⟨g, m, r⟩ ⟨h, n, s⟩
    refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
    · filter_upwards [m, n] with i p q
      rw [map_add]
      exact add_nonneg p q
    · obtain ⟨_, p, t⟩ := r x hx
      obtain ⟨_, q, u⟩ := s x hx
      exact ⟨_, add_le_add p q, t.add u⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨g, m, r⟩
    refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
    · filter_upwards [m] with i p
      rw [map_smul]
      exact mul_nonneg hc p
    · obtain ⟨_, p, t⟩ := r x hx
      exact ⟨_, mul_le_mul_of_nonneg_left p hc, t.const_mul c⟩
private lemma cone_pos {f : C(Y, ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0, h x hx, tendsto_const_nhds⟩⟩
private lemma cone_some {f : C(Y, ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g, m, r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_, p, t⟩ := r x hx
  exact ⟨_, le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩
variable [CompactSpace Y]
variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
omit [T2Space Y] in
private lemma int (f : C(Y, ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
public theorem exists_measure {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ HasWeakLimit A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ, hμ, p⟩ := represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : PointwiseLimit U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_, le_rfl, (r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f, z, o, r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h
end OAI.MeasureTheory.WeakLimit
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Places
section
section
noncomputable section
open Filter Set MeasureTheory Topology
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
variable {ι : Type} (u : Ultrafilter ι) (α : ι → Type)
public structure Weights (X : Type) where
  val : X → ℝ
  fin : Function.HasFiniteSupport val
  nn : ∀ x, 0 ≤ val x
  total : ∑ᶠ x, val x = 1
public abbrev Spot := {v : Ultrafilter (Σ i, α i) // v.map Sigma.fst = u}
variable {u α}
lemma Spot.tendsto_fst (v : Spot u α) : Tendsto (Sigma.fst (β := α)) v.val u :=
  le_of_eq (congrArg (fun w : Ultrafilter ι ↦ (w : Filter ι)) v.prop)
private lemma map_cont {X Y : Type} (f : X → Y) : Continuous (Ultrafilter.map f) := by
  refine (continuous_ultrafilter_extend (pure ∘ f)).congr fun v ↦ ?_
  exact ultrafilter_extend_eq_iff.mpr ((v.map f).tendsto_pure_self.comp tendsto_map)
local instance : CompactSpace (Spot u α) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (map_cont _) continuous_const).isCompact
open OAI.MeasureTheory
private lemma Weights.mul_fin {X : Type} (w : Weights X) (f : X → ℝ) :
    Function.HasFiniteSupport (fun x ↦ w.val x * f x) :=
  w.fin.subset (Function.support_mul_subset_left ..)
private def Weights.stage {X : Type} [TopologicalSpace X] (w : Weights X) : WeakLimit.Stage X where
  mean :=
   { toFun := fun f ↦ ∑ᶠ x, w.val x * f x
     map_add' := fun f g ↦ by
       rw [← finsum_add_distrib (w.mul_fin f) (w.mul_fin g)]
       exact finsum_congr fun x ↦ mul_add ..
     map_smul' := fun r f ↦ by
       change (∑ᶠ x, w.val x * (r * f x)) = r * _
       rw [mul_finsum]
       exact finsum_congr fun x ↦ mul_left_comm .. }
  const c := by
    change ∑ᶠ x, w.val x * c = _
    rw [← finsum_mul, w.total, one_mul]
  good := Set.univ
  upper f := by
    let y := ∑ᶠ x, w.val x * f x
    change ∃ x ∈ Set.univ, y ≤ f x
    by_contra! h
    have : 0 < ∑ᶠ x, w.val x * (y - f x) := by
      have : ∃ x, 0 < w.val x := by
        by_contra! h'
        have := w.total
        simp_rw [show ∀ x, w.val x = 0 from fun x ↦ (h' x).antisymm (w.nn x)] at this
        simp at this
      exact finsum_pos (fun x ↦ mul_nonneg (w.nn x) (sub_nonneg.mpr (h x trivial).le))
        (this.imp fun x hx ↦ mul_pos hx (sub_pos.mpr (h x trivial))) (w.mul_fin _)
    simp only [mul_sub] at this
    rw [finsum_sub_distrib (w.mul_fin _) (w.mul_fin _), ← finsum_mul, w.total, one_mul] at this
    exact lt_irrefl y (sub_pos.mp this)
private lemma exists_continuous_limit (f : (Σ i, α i) → ℝ) (C : ℝ)
    (h : ∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) :
    ∃ g : C(Spot u α, ℝ), ∀ v : Spot u α, Tendsto f v.val (𝓝 (g v)) := by
  let X := Icc (-|C|) |C|
  let f' : _ → X := fun a ↦ ⟨max (-|C|) (min |C| (f a)), le_max_left ..,
    max_le ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)) (min_le_left ..)⟩
  let g : C(Spot u α, ℝ) := ⟨fun v ↦ (Ultrafilter.extend f' v.val).val,
    continuous_subtype_val.comp ((continuous_ultrafilter_extend f').comp continuous_subtype_val)⟩
  refine ⟨g, fun v ↦ ((continuous_subtype_val.tendsto _).comp
    (show Tendsto f' v.val (𝓝 (Ultrafilter.extend f' v.val)) from
      ultrafilter_extend_eq_iff.mp rfl)).congr' ?_⟩
  filter_upwards [v.tendsto_fst.eventually h] with a ha
  have ⟨h1, h2⟩ := abs_le.mp ((ha a.snd).trans (le_abs_self C))
  change max _ (min _ (f a)) = f a
  rw [min_eq_right h2, max_eq_right h1]
theorem exists_spot_measure [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (w : ∀ i, Weights (α i)) :
    ∃ μ : Measure (Spot u α), IsProbabilityMeasure μ ∧
      ∀ (f : (Σ i, α i) → ℝ) (C : ℝ), (∀ᶠ i in u, ∀ x, |f ⟨i, x⟩| ≤ C) →
      ∃ g : Spot u α → ℝ, Continuous g ∧ Integrable g μ ∧
        (∀ v : Spot u α, Tendsto f v.val (𝓝 (g v))) ∧
        Tendsto (fun i ↦ ∑ᶠ x, (w i).val x * f ⟨i, x⟩) u (𝓝 (∫ v, g v ∂μ)) := by
  let : ∀ i, TopologicalSpace (α i) := fun _ ↦ ⊥
  let : ∀ i, DiscreteTopology (α i) := fun _ ↦ ⟨rfl⟩
  let L : (∀ i, α i) → Spot u α := fun x ↦ ⟨u.map fun i ↦ ⟨i, x i⟩,
    (Ultrafilter.map_map ..).trans (Ultrafilter.map_id _)⟩
  obtain ⟨μ, hμ, ht, -⟩ := WeakLimit.exists_measure (fun i ↦ (w i).stage) u L isClosed_univ (by simp)
  refine ⟨μ, hμ, fun f C h ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_continuous_limit f C h
  refine ⟨g, g.continuous, ?_, hg, ?_⟩
  · refine (integrable_const C).mono' g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ ?_)
    exact le_of_tendsto (hg v).norm ((v.tendsto_fst.eventually h).mono fun a ha ↦ ha a.snd)
  exact ht g (fun i ↦ ⟨fun x ↦ f ⟨i, x⟩, continuous_of_discreteTopology⟩)
    (fun x ↦ (hg (L x)).comp tendsto_map)
private def Weights.mix {X : Type} (p q : Weights X) : Weights X where
  val x := (p.val x + q.val x) / 2
  fin := (p.fin.union q.fin).subset (by
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, Set.mem_union, ne_eq, not_not, not_or] at *
    simp [hx])
  nn x := div_nonneg (add_nonneg (p.nn x) (q.nn x)) (by norm_num)
  total := by
    simp only [div_eq_mul_inv, ← finsum_mul, finsum_add_distrib p.fin q.fin, p.total, q.total]
    norm_num
private lemma Weights.exists_mix {X : Type} (p : ℕ → Weights X) (n : ℕ) :
    ∃ q : Weights X, ∀ m < n, ∀ x, (p m).val x ≤ 2 ^ (m+1) * q.val x := by
  induction n generalizing p with
  | zero => exact ⟨p 0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (fun i ↦ p (i+1))
    refine ⟨(p 0).mix q, fun m hm x ↦ ?_⟩
    cases m with
    | zero => simp only [mix, zero_add, pow_one]; linarith [q.nn x]
    | succ m =>
      refine (hq m (by omega) x).trans ?_
      rw [pow_succ _ (m+1), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mix]
      linarith [(p 0).nn x]
private lemma Weights.exists_normalize {X : Type} [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : Function.HasFiniteSupport f) :
    ∃ p : Weights X, ∀ x, f x = (∑ᶠ y, f y) * p.val x := by
  classical
  by_cases h : ∃ x, 0 < f x
  · let t := ∑ᶠ y, f y
    have ht : 0 < t := finsum_pos hf h hf'
    refine ⟨⟨fun x ↦ f x * t⁻¹, hf'.subset (Function.support_mul_subset_left ..),
      fun x ↦ mul_nonneg (hf x) (by positivity), ?_⟩, ?_⟩
    · rw [← finsum_mul, mul_inv_cancel₀ ht.ne']
    intro x
    change f x = t * (f x * t⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ ht.ne', mul_one]
  · have he : ∀ x, f x = 0 := fun x ↦ le_antisymm (le_of_not_gt (fun hx ↦ h ⟨x, hx⟩)) (hf x)
    let x := Classical.arbitrary X
    exact ⟨⟨fun y ↦ if y = x then 1 else 0,
      (Set.finite_singleton x).subset (by simp [Set.subset_def]), fun y ↦ by split <;> norm_num,
      by rw [finsum_eq_single _ x (fun y hy ↦ if_neg hy), if_pos rfl]⟩, by simp [he]⟩
private lemma exists_density [∀ i, Nonempty (α i)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (w : ∀ i, Weights (α i)) (ρ : (Σ i, α i) → ℝ), (∀ z, 0 ≤ ρ z) ∧
      (∀ᶠ i in u, ∀ x, (w i).val x = b ⟨i, x⟩ * ρ ⟨i, x⟩ / h i) ∧
      ∀ j, Controlled u ρ (c j) := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  let f i j (x : α i) := b ⟨i, x⟩ * |c j ⟨i, x⟩|
  have fn i j x : 0 ≤ f i j x := mul_nonneg (pos _).le (abs_nonneg _)
  have ff i j : Function.HasFiniteSupport (f i j) :=
    (fin j i).subset fun x hx hz ↦ hx (by simp [f, hz])
  choose q hq using fun i j ↦ Weights.exists_normalize (f i j) (fn i j) (ff i j)
  choose w hw using fun i ↦ Weights.exists_mix (fun m ↦ q i (e m)) ⌊h i⌋₊
  let ρ (z : Σ i, α i) := |h z.fst| * (w z.fst).val z.snd / b z
  refine ⟨w, ρ, fun z ↦ div_nonneg (mul_nonneg (abs_nonneg _) ((w _).nn _)) (pos _).le, ?_, ?_⟩
  · filter_upwards [hlim.eventually (eventually_gt_atTop 0)] with i hi x
    simp only [ρ, mul_div_cancel₀ _ (pos ⟨i, x⟩).ne', abs_of_pos hi]
    field_simp
  intro j
  obtain ⟨m, rfl⟩ := he j
  obtain ⟨C, hC⟩ := bd (e m)
  refine ⟨2^(m+1) * |C|, by positivity, ?_⟩
  filter_upwards [hC, (tendsto_nat_floor_atTop.comp hlim).eventually
    (eventually_gt_atTop m)] with i hCi hi x
  apply (mul_le_mul_iff_right₀ (pos ⟨i, x⟩)).mp
  calc
    _ = _ := hq i (e m) x
    _ ≤ (|C| * |h i|) * (2^(m+1) * (w i).val x) := by
      exact mul_le_mul (hCi.trans (by rw [← abs_mul]; exact le_abs_self _))
        (hw i m hi x) ((q _ _).nn _) (by positivity)
    _ = _ := by
      simp only [ρ]
      field_simp [(pos ⟨i, x⟩).ne']
theorem exists_scaled_measure [∀ i, Nonempty (α i)]
    [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]
    (h : ι → ℝ) (hlim : Tendsto h u atTop)
    (b : (Σ i, α i) → ℝ) (pos : ∀ z, 0 < b z)
    {J : Type} [Nonempty J] [Countable J] (c : J → (Σ i, α i) → ℝ)
    (fin : ∀ j i, Function.HasFiniteSupport (fun x ↦ c j ⟨i, x⟩))
    (bd : ∀ j, ∃ C : ℝ, ∀ᶠ i in u, ∑ᶠ x, b ⟨i, x⟩ * |c j ⟨i, x⟩| ≤ C * h i) :
    ∃ (ρ s : (Σ i, α i) → ℝ) (μ : Measure (Spot u α)), IsProbabilityMeasure μ ∧
      (∀ z, 0 ≤ ρ z) ∧ (∀ z, ρ z ≤ s z) ∧ (∀ z, 0 < s z) ∧
      (∀ j, Controlled u ρ (c j)) ∧
      ∀ d, Controlled u ρ d →
        ∃ g : Spot u α → ℝ, Integrable g μ ∧
          (∀ v : Spot u α, Tendsto (fun z ↦ d z / s z) v.val (𝓝 (g v))) ∧
          Tendsto (fun i ↦ (∑ᶠ x, b ⟨i, x⟩ * d ⟨i, x⟩) / h i) u
            (𝓝 (∫ v, g v ∂μ)) := by
  obtain ⟨w, ρ, nρ, hw, ctrl⟩ := exists_density h hlim b pos c fin bd
  let s z := if 0 < ρ z then ρ z else 1
  have ge z : ρ z ≤ s z := by unfold s; split <;> linarith
  have gt z : 0 < s z := by unfold s; split <;> linarith
  obtain ⟨μ, hμ, ht⟩ := exists_spot_measure (u := u) w
  refine ⟨ρ, s, μ, hμ, nρ, ge, gt, ctrl, ?_⟩
  rintro d ⟨C, nC, hC⟩
  obtain ⟨g, -, hint, hlim, hglobal⟩ := ht (fun z ↦ d z / s z) C (by
    filter_upwards [hC] with i hi x
    rw [abs_div, abs_of_pos (gt _), div_le_iff₀ (gt _)]
    exact (hi x).trans (mul_le_mul_of_nonneg_left (ge _) nC))
  refine ⟨g, hint, hlim, hglobal.congr' ?_⟩
  filter_upwards [hC, hw] with i hi hm
  rw [div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun x ↦ ?_
  rw [hm]
  rcases (nρ ⟨i, x⟩).eq_or_lt with hz|hp
  · have hd := hi x
    rw [← hz, mul_zero, abs_nonpos_iff] at hd
    simp [hd]
  · rw [show s ⟨i, x⟩ = ρ ⟨i, x⟩ from if_pos hp, div_eq_mul_inv]
    field_simp
end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction
section
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
section NumberField
variable {K : Type} [Field K] [NumberField K]
public lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
private lemma rpow_add (w : Place K) (x y : K) {p : ℝ} (hp : 0 ≤ p) :
    (w.abv (x + y)) ^ p ≤ max (1 ^ p : ℝ) (w.abv ((2 : ℕ) : K) ^ p) *
      max (w.abv x ^ p) (w.abv y ^ p) := by
  rw [← Real.rpow_max zero_le_one (w.abv.nonneg _) hp,
    ← Real.rpow_max (w.abv.nonneg _) (w.abv.nonneg _) hp]
  have hm : 0 ≤ max (w.abv x) (w.abv y) := le_max_of_le_left (w.abv.nonneg _)
  rw [← Real.mul_rpow (le_max_of_le_left zero_le_one) hm]
  refine Real.rpow_le_rpow (w.abv.nonneg _) ?_ hp
  cases w with
  | inf v =>
    rw [show (Place.inf v).abv ((2 : ℕ) : K) = 2 by exact (v.map_natCast _).trans (by norm_num),
      max_eq_right (by norm_num), two_mul]
    exact ((Place.inf v).abv.add_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | fin v => exact (v.isNonarchimedean _ _).trans (le_mul_of_one_le_left hm (le_max_left ..))
end NumberField
variable {ι F : Type} [Field F] {u : Ultrafilter ι} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)]


private lemma makeAbs (φ : F →+* Ultrafield u N)
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) (v : (Spot u (fun i ↦ Place (N i)))) (l : F → ℝ)
    (h : ∀ {x X}, Ultrafield.mk X = φ x →
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x)))
    (hn : ∀ n : ℕ, l n = 0) :
    ∃ a : AbsoluteValue F ℝ, IsNonarchimedean a ∧
      (∀ x, Real.log (a x) = l x) ∧ ∀ n : ℕ, n ≠ 0 → a (n : F) = 1 := by
  classical
  let f x := if x = 0 then 0 else Real.exp (l x)
  have ht {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ z.2.abv (X z.1) ^ (s z)⁻¹) v.val (𝓝 (f x)) := by
    unfold f
    split
    next hx =>
      subst x
      rw [map_zero, Ultrafield.mk_eq_zero] at hX
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [v.tendsto_fst.eventually hX] with z hz
      rw [hz, map_zero, Real.zero_rpow (inv_ne_zero (hs z).ne')]
    next hx =>
      refine (h hX).rexp.congr' ?_
      have : Ultrafield.mk (u := u) X ≠ 0 := hX ▸ (map_ne_zero φ).mpr hx
      filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_ne_zero.mp this)] with z hz
      rw [Real.rpow_def_of_pos (z.2.abv.pos hz), div_eq_mul_inv]
  let := φ.charZero
  have nneg x : 0 ≤ f x := by unfold f; split <;> positivity
  have trivial (n : ℕ) (hne : n ≠ 0) : f (n : F) = 1 := by simp [f, hn, hne]
  have hrep x := ht (Ultrafield.mk_rep (φ x))
  have nonarch : IsNonarchimedean f := by
    intro x y
    have h2 := ht (show Ultrafield.mk ((2 : ℕ) : ∀ i, N i) = φ ((2 : ℕ) : F) by
      rw [map_natCast, map_natCast])
    rw [trivial 2 (by decide)] at h2
    have hr := ((tendsto_const_nhds (x := (1 : ℝ))).max h2).mul ((hrep x).max (hrep y))
    rw [max_self, one_mul] at hr
    refine le_of_tendsto_of_tendsto' (ht (X := (φ x).rep + (φ y).rep) (by simp))
      hr (fun z ↦ ?_)
    exact (rpow_add _ _ _ (inv_nonneg.mpr (hs z).le)).trans (by rw [Real.one_rpow]; rfl)
  refine ⟨⟨⟨f, ?_⟩, nneg, fun x ↦ by simp [f], fun _ _ ↦ nonarch.add_le nneg⟩,
    nonarch, ?_, trivial⟩
  · intro x y
    refine tendsto_nhds_unique (ht (X := (φ x).rep * (φ y).rep) (by simp))
      (((hrep x).mul (hrep y)).congr fun z ↦ ?_)
    rw [Pi.mul_apply, map_mul, Real.mul_rpow (z.2.abv.nonneg _) (z.2.abv.nonneg _)]
  · intro x
    change Real.log (f x) = _
    by_cases hx : x = 0
    · simpa [hx, f] using (hn 0).symm
    simp [f, hx]
private lemma makeTau [MeasurableSpace (Spot u (fun i ↦ Place (N i)))] [BorelSpace (Spot u (fun i ↦ Place (N i)))]
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) :
    ∃ τ : (Spot u (fun i ↦ Place (N i))) → ℝ, (∀ v, 0 ≤ τ v) ∧ Measurable τ ∧
      ∀ v : (Spot u (fun i ↦ Place (N i))),
        Tendsto (fun z ↦ step z.2 / s z) v.val (𝓝 (τ v)) ∨
        τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / s z) v.val atTop := by
  let f z := ENNReal.ofReal (step z.2 / s z)
  let g (v : (Spot u (fun i ↦ Place (N i)))) := Ultrafilter.extend f v.val
  refine ⟨fun v ↦ (g v).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ENNReal.measurable_toReal.comp ((continuous_ultrafilter_extend f).comp
      continuous_subtype_val).measurable, fun v ↦ ?_⟩
  have h : Tendsto f v.val (𝓝 (g v)) := ultrafilter_extend_eq_iff.mp rfl
  by_cases ht : g v = ⊤
  · simp only [ht] at h ⊢
    refine Or.inr ⟨rfl, tendsto_atTop.2 fun r ↦ ?_⟩
    filter_upwards [h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with z hz
    exact le_of_not_gt fun hr ↦ (ENNReal.ofReal_le_ofReal hr.le).not_gt hz
  · exact Or.inl (((ENNReal.tendsto_toReal ht).comp h).congr fun z ↦
      ENNReal.toReal_ofReal (div_nonneg (step_nonneg _) (hs z).le))
public theorem construct [Countable F] (h : ι → ℝ) (φ : F →+* Ultrafield u N)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) :
    Nonempty (ArithmeticLimit u h N φ) := by
  let := borel (Spot u (fun i ↦ Place (N i)))
  have : BorelSpace (Spot u (fun i ↦ Place (N i))) := ⟨rfl⟩
  have : ∀ i, Nonempty (Place (N i)) := fun i ↦ ⟨.inf (Classical.arbitrary _)⟩
  let c : F ⊕ ℕ → ((Σ i, Place (N i))) → ℝ := Sum.elim
    (fun x z ↦ Real.log (z.2.abv ((φ x).rep z.1)))
    (fun n z ↦ h z.1 * Real.log (z.2.abv (n : N z.1)))
  have fin : ∀ j i, Function.HasFiniteSupport (fun w ↦ c j ⟨i, w⟩) := by
    rintro (x|n) i
    · exact Place.hasFiniteSupport_log ((φ x).rep i)
    · exact (Place.hasFiniteSupport_log (n : N i)).subset (Function.support_mul_subset_right ..)
  obtain ⟨ρ, s, μ, -, nρ, -, hs, ctrl, integral⟩ :=
    exists_scaled_measure h hl (fun z : ((Σ i, Place (N i))) ↦ z.2.weight) (fun _ ↦ Place.weight_pos _) c fin (by
      rintro (x|n)
      · obtain ⟨C, hC⟩ := bd x
        refine ⟨2*C, ?_⟩
        filter_upwards [hC] with i hi
        simp only [c, Sum.elim_inl, mul_assoc]
        rw [abs_log_sum ((φ x).rep i)]
        exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · refine ⟨2 * height (n : ℚ), ?_⟩
        filter_upwards [hl.eventually (eventually_ge_atTop 0)] with i hi
        simp only [c, Sum.elim_inr, abs_mul, abs_of_nonneg hi,
          mul_left_comm _ (h i), ← mul_finsum]
        rw [abs_log_sum (n : N i), ← height_map (algebraMap ℚ (N i)) (n : ℚ),
          map_natCast, mul_comm])
  choose l hint hlog hglob using fun x ↦ integral _ (ctrl (.inl x))
  have hlog' (v : (Spot u (fun i ↦ Place (N i)))) {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x v)) := by
    refine (hlog x v).congr' ?_
    filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_eq_iff.mp hX)] with z hz
    rw [hz]
    rfl
  have hn (v : (Spot u (fun i ↦ Place (N i)))) (n : ℕ) : l n v = 0 := by
    obtain ⟨_, -, ht, -⟩ := integral _ (ctrl (.inr n))
    refine tendsto_nhds_unique (hlog' v (X := (n : ∀ i, N i)) (by simp))
      (((ht v).div_atTop (hl.comp v.tendsto_fst)).congr' ?_)
    filter_upwards [(hl.comp v.tendsto_fst).eventually (eventually_gt_atTop 0)] with z hz
    simp only [Function.comp_apply, c, Sum.elim_inr, Pi.natCast_apply] at hz ⊢
    rw [div_right_comm, mul_div_cancel_left₀ _ hz.ne']
  choose a hna ha hat using fun v ↦ makeAbs φ s hs v (fun x ↦ l x v) (hlog' v) (hn v)
  obtain ⟨τ, hτ, hm, ht⟩ := makeTau (u := u) s hs
  have hint' x : Integrable (fun v ↦ Real.log (a v x)) μ := by simpa only [ha] using hint x
  have prod x : ∫ v, Real.log (a v x) ∂μ = 0 := by
    simp only [ha]
    exact tendsto_nhds_unique (hglob x) (by
      refine tendsto_const_nhds.congr fun i ↦ ?_
      simp only [c, Sum.elim_inl]
      rw [Place.product_formula ((φ x).rep i), zero_div])
  refine ⟨⟨(Spot u (fun i ↦ Place (N i))), ⟨μ, a, hna, hint', prod, .inl inferInstance⟩, Subtype.val,
    fun v ↦ v.tendsto_fst, s, hs, τ, hτ, hm, ht, ρ, nρ, ?_, ?_, hat, fun hc ↦ integral _ hc⟩⟩
  · intro x X hX
    obtain ⟨C, nC, hC⟩ := ctrl (.inl x)
    refine ⟨C, nC, ?_⟩
    filter_upwards [Ultrafield.mk_eq_iff.mp hX, hC] with i hi hi' w
    simpa only [hi, c, Sum.elim_inl] using hi' w
  · intro v x X hX
    change Tendsto _ _ (𝓝 (Real.log (a v x)))
    rw [ha]
    exact hlog' v hX
end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
section
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry
namespace ArithmeticLimit
open Boundary
variable {ι F K : Type} [Field F] [Field K] {u : Ultrafilter ι} {h : ι → ℝ}
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    {φ : F →+* Ultrafield u N}

private lemma weighted_rat [NumberField K] (f : Place ℚ → ℝ) :
    (∑ᶠ w : Place K, w.weight * f (w.comap (algebraMap ℚ K))) = ∑ᶠ w, f w := by
  by_cases hf : Function.HasFiniteSupport f
  · simpa only [Place.rat_weight, one_mul] using Place.weighted_comap (algebraMap ℚ K) hf
  rw [finsum_of_infinite_support hf]
  refine finsum_of_infinite_support fun hg ↦ hf
    ((hg.image (Place.comap (algebraMap ℚ K))).subset ?_)
  intro v hv
  obtain ⟨w, rfl⟩ := Place.comap_surjective (algebraMap ℚ K) v
  exact ⟨w, mul_ne_zero w.weight_pos.ne' hv, rfl⟩
private def under (z : ((Σ i, Place (N i)))) : Place ℚ := z.2.comap (algebraMap ℚ _)
variable (L : ArithmeticLimit u h N φ)
private lemma max_transfer (hl : Tendsto h u atTop)
    {A : Type} [Fintype A] [Nonempty A]
    (c : ι → Place ℚ → A → ℝ) (g : L.V → A → ℝ)
    (glob : ∀ ε, 0 < ε → ∀ᶠ i in u, ∀ sel : Place ℚ → A, ∑ᶠ w, c i w (sel w) ≤ ε * h i)
    (ctrl : ∀ a, Controlled u L.ρ (fun z ↦ c z.1 (under z) a))
    (hlim : ∀ v a, Tendsto (fun z ↦ c z.1 (under z) a / L.scl z)
      (L.spot v) (𝓝 (g v a))) :
    ∫ v, (⨆ a, g v a) ∂L.G.μ ≤ 0 := by
  have ht v : Tendsto (fun z ↦ (⨆ a, c z.1 (under z) a) / L.scl z)
      (L.spot v) (𝓝 (⨆ a, g v a)) := by
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := g v)
    refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← ha] at hr
      exact ((hlim v a).eventually (lt_mem_nhds hr)).mono fun z hz ↦
        hz.trans_le (div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range _).bddAbove _) (L.scl_pos _).le)
    · filter_upwards [eventually_all.mpr fun a ↦ (hlim v a).eventually
        (gt_mem_nhds ((le_ciSup (Set.finite_range _).bddAbove a).trans_lt hr))] with z hz
      obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := c z.1 (under z))
      rw [← hb]
      exact hz b
  refine le_of_forall_gt_imp_ge_of_dense fun ε he ↦ le_of_tendsto
    (L.total_limit (Controlled.iSup ctrl) ht).2 ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0), glob ε he] with i hi hi'
  simp only [under]
  rw [div_le_iff₀ hi, weighted_rat (fun w ↦ ⨆ a, c i w a)]
  choose sel hs using fun w ↦ exists_eq_ciSup_of_finite (f := c i w)
  exact (finsum_congr (fun w ↦ (hs w).symm)).trans_le (hi' sel)
section Charge
variable {I : Type} [Fintype I]
private lemma under_abv (z : ((Σ i, Place (N i)))) (x : ℚ) :
    (under z).abv x = z.2.abv (x : N z.1) :=
  Place.abv_comap ..
private lemma charge_under (z : ((Σ i, Place (N i)))) (y : I → ℚ) :
    charge (under z) y =
      if ∀ j, z.2.abv (y j : N z.1) = 1 then 0 else step z.2 := by
  have eq (w : Place ℚ) : charge w y = if ∀ j, w.abv (y j) = 1 then 0 else step w := by
    cases w with
    | inf _ => exact (ite_self 0).symm
    | fin _ => simp [charge, step]; congr
  simp only [eq, under_abv]
  rw [under, step_comap]
variable {y : I → F} {Y : I → ι → ℚ}
    (hY : ∀ j, Ultrafield.mk (fun i ↦ (Y j i : N i)) = φ (y j))
    (hy : ∀ j, y j ≠ 0)
include hY hy
private lemma charge_ctrl :
    Controlled u L.ρ (fun z ↦ charge (under z) (fun j ↦ Y j z.1)) := by
  apply Controlled.cases (fun j ↦ L.ctrl (hY j))
  have : ∀ᶠ i in u, ∀ j, (Y j i : N i) ≠ 0 := eventually_all.mpr fun j ↦
    Ultrafield.mk_ne_zero.mp ((hY j) ▸ (map_ne_zero φ).mpr (hy j))
  filter_upwards [this] with i hi w
  rw [charge_under]
  split
  · exact Or.inl rfl
  next hn =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [abs_of_nonneg (step_nonneg _)]
    exact Or.inr ⟨j, (ticks_ratCast _ _).le_abs_log (w.abv.pos (hi j)) hj⟩
private lemma charge_lim (v : L.V) :
    Tendsto (fun z ↦ charge (under z) (fun j ↦ Y j z.1) / L.scl z) (L.spot v)
      (𝓝 (if ∀ j, L.G.abs v (y j) = 1 then 0 else L.τ v)) := by
  simp only [charge_under]
  have htick j : ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v,
      Ticks (step z.2) (z.2.abv (Y j z.1 : N z.1)) :=
    Eventually.of_forall fun _ ↦ ticks_ratCast _ _
  rcases L.τ_lim v with ht|⟨hz, ht⟩
  · rcases (L.τ_nonneg v).eq_or_lt with hz|hp
    · rw [← hz] at ht ⊢
      rw [ite_self]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun z ↦ ?_) (fun z ↦ ?_)
      · refine div_nonneg ?_ (L.scl_pos _).le
        split
        · exact le_rfl
        · exact step_nonneg _
      · refine div_le_div_of_nonneg_right ?_ (L.scl_pos _).le
        split
        · exact step_nonneg _
        · exact le_rfl
    · have he := eventually_all.mpr fun j ↦ L.eventual_unit_iff v (hY j) ht hp (htick j)
      by_cases hall : ∀ j, L.G.abs v (y j) = 1
      · rw [if_pos hall]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [he] with z hz
        rw [if_pos (fun j ↦ (hz j).mpr (hall j)), zero_div]
      · rw [if_neg hall]
        refine ht.congr' ?_
        filter_upwards [he] with z hz
        rw [if_neg (fun h ↦ hall (fun j ↦ (hz j).mp (h j)))]
  · rw [hz, ite_self]
    have he := eventually_all.mpr fun j ↦ L.eventual_unit_of_lt v (hY j) (hy j)
      (lt_add_one _) (ht.eventually (eventually_ge_atTop _)) (htick j)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with z hz
    rw [if_pos hz, zero_div]
end Charge
private lemma exists_germ_hom (σ : K →+* F) (ev : K → ι → ℚ)
    (he : ∀ x, Ultrafield.mk (fun i ↦ (ev x i : N i)) = φ (σ x)) :
    ∃ ψ : K →+* Germ (u : Filter ι) ℚ, ∀ x, ψ x = (ev x : Germ (u : Filter ι) ℚ) := by
  let f := Ultrafield.map (u := u) (fun i ↦ algebraMap ℚ (N i))
  let g (x : K) := Ultrafield.mk (u := u) (ev x)
  have hg x : f (g x) = φ (σ x) := (Ultrafield.map_mk ..).trans (he x)
  let r : K →+* Ultrafield u (fun _ ↦ ℚ) :=
    { toFun := g
      map_zero' := f.injective (by simp [hg])
      map_one' := f.injective (by simp [hg])
      map_add' := fun _ _ ↦ f.injective (by simp [hg])
      map_mul' := fun _ _ ↦ f.injective (by simp [hg]) }
  exact ⟨(Ultrafield.germEquiv u ℚ).toRingHom.comp r, fun x ↦ Ultrafield.germEquiv_mk ..⟩
private lemma steps (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).Steps L.τ := by
  refine ⟨L.τ_meas.aemeasurable, Eventually.of_forall L.τ_nonneg,
    Eventually.of_forall fun v x ↦ ?_⟩
  change Real.log (L.G.abs v (σ x)) ≤ 0 ∨ L.τ v ≤ Real.log (L.G.abs v (σ x))
  rcases le_or_gt (Real.log (L.G.abs v (σ x))) 0 with hn|hp
  · exact Or.inl hn
  · right
    rw [← abs_of_pos hp]
    have h := (Real.log_pos_iff ((L.G.abs v).nonneg _)).mp hp
    exact (L.ticks_rational hσ v x).le_abs_log (one_pos.trans h) h.ne'
private lemma logJac [CharZero K] (r : RationalLogJacobianBound)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i)
    (σ : K →+* F) (hσ : RationalImage u φ σ) :
    (restrict L.G σ).LogJac ℚ L.τ := by
  intro E I _ _ x hx hx' b A _ _ y hy hj
  let j a := b.det (fun k ↦ dlog ℚ (y a k))
  let s := σ.comp E.val.toRingHom
  have hs : RationalImage u φ s := fun e ↦ hσ (e : K)
  choose ev he using hs
  obtain ⟨ψ, hψ⟩ := exists_germ_hom s ev he
  have bd' (e : E) : ∃ C : ℝ, ∀ᶠ i in u, height (ev e i) ≤ C * h i := by
    obtain ⟨C, hC⟩ := bd (s e)
    refine ⟨C, ?_⟩
    filter_upwards [hC, Ultrafield.mk_eq_iff.mp (he e)] with i hi hi'
    rw [← height_map (algebraMap ℚ (N i))]
    rwa [← hi'] at hi
  let c i (w : Place ℚ) a := Real.log (w.abv (ev (j a) i)) -
    charge w (fun k ↦ ev (y a k) i)
  let g v a := Real.log (L.G.abs v (s (j a))) -
    if (∀ k, L.G.abs v (s (y a k)) = 1) then 0 else L.τ v
  have hy' a k : s (y a k) ≠ 0 := (map_ne_zero s).mpr (hy a k)
  refine L.max_transfer hl c g
    (r ι u h hl E ψ ev hψ bd' I x hx hx' b A y j (fun _ ↦ rfl) hj) ?_ ?_
  · intro a
    simp only [c, under_abv]
    exact (L.ctrl (he (j a))).sub (L.charge_ctrl (fun k ↦ he (y a k)) (hy' a))
  · intro v a
    simp only [c, under_abv, sub_div]
    exact (L.val_lim v (he (j a))).sub (L.charge_lim (fun k ↦ he (y a k)) (hy' a) v)
end ArithmeticLimit
public theorem arithLimitTheorem (r : Boundary.RationalLogJacobianBound) : ArithmeticLimitTheorem := by
  intro ι F _ _ u h N _ _ φ hl bd
  obtain ⟨L⟩ := ArithmeticLimit.construct h φ hl bd
  exact ⟨L, fun σ hσ ↦ ⟨L.steps σ hσ, L.logJac r hl bd σ hσ⟩⟩
end OAI.NumberTheory.Vojta.Geometry
end
end

open OAI.NumberTheory.Vojta.Geometry


section
 
/-!
以下引理改编自 OpenAI, openai/math（Apache-2.0），版本 0a7d702ba75db81ba09de7600adeefcd637588c1。
合并原模块并展开局部记号，适配 Lean 4.33.1。每段前附原模块名。
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
-/

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
section
section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Module
variable {K : Type} [Field K]
public def Upper {n : ℕ} {E : Type} [AddCommGroup E] [Module K E] (e : Basis (Fin n) K E)
    (b : Fin n → E) : Prop :=
  ∀ j k, j < k → e.repr (b j) k = 0
public structure Certificate {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (n : ι → ℕ) (t : MultilinearMap K E K) where
  basis (i : ι) : Basis (Fin (n i)) K (E i)
  w (i : ι) : Fin (n i) → ℕ
  m : ℕ
  m_pos : 0 < m
  w_mono (i : ι) : Monotone (w i)
  w_sum (i : ι) : ∑ j, w i j = m
  q : K
  q_ne : q ≠ 0
  mem (O : ValuationSubring K)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (c : K)
    (_ : ∀ j : ∀ i, Fin (n i), c * t (fun i => b i (j i)) ∈ O) :
    c^m * q * ∏ i, ∏ j, ((basis i).repr (b i j) j)^w i j ∈ O
  le (v : AbsoluteValue K ℝ) (_ : IsNonarchimedean v)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (d : ∀ i, Fin (n i) → ℝ)
    (c : ℝ)
    (_ : ∀ j : ∀ i, Fin (n i), v (t (fun i => b i (j i))) ≤ c * ∏ i, d i (j i)) :
    v q * ∏ i, ∏ j, v ((basis i).repr (b i j) j)^w i j ≤
      c^m * ∏ i, ∏ j, (d i j)^w i j
public structure TensorPrinciple : Prop where
  exists_cert {K ι : Type} [Field K] [CharZero K] [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    (n : ι → ℕ) (hdim : ∀ i, finrank K (E i) = n i)
    {t : MultilinearMap K E K} (ht : t ≠ 0) :
    Nonempty (Certificate n t)
  triangulate {K : Type} [Field K]
    {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
    (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O)
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.LinearAlgebra.GeneralLinear.Basic
section
section
noncomputable section
open Matrix
namespace OAI.LinearAlgebra.GeneralLinear
public abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
public abbrev Gn (n : ℕ) (R : Type) [CommRing R] := GL (Fin n) R
namespace Gn
variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]
public abbrev map (f : R →+* S) : Gn n R →* Gn n S := GeneralLinearGroup.map f
public abbrev det : Gn n R →* Rˣ := GeneralLinearGroup.det
public abbrev scalar (n : ℕ) : Rˣ →* Gn n R := GeneralLinearGroup.scalar _
public def perm (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* Gn n R :=
  Matrix.permMatrixHom.toHomUnits
lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl
lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]
public def w0 (n : ℕ) (R : Type) [CommRing R] : Gn n R :=
  perm R Fin.revPerm
@[simp] lemma inv_w0 : (w0 n R)⁻¹ = w0 n R := by
  rw [w0, ← map_inv]
  rfl
public def diag : (Fin n → Rˣ) →* Gn n R := MonoidHom.toHomUnits {
  toFun a := diagonal fun i => (a i).val
  map_one' := diagonal_one
  map_mul' _ _ := (diagonal_mul_diagonal _ _).symm
}
@[simp] lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = diagonal (fun i => (a i).val) := rfl
@[simp] lemma det_diag (a : Fin n → Rˣ) : det (diag a) = ∏ i, a i := by
  apply Units.ext
  simp [det]
public def tinv : Gn n R ≃* Gn n R :=
  let t (g : Gn n R) : Gn n R := {
    val := g.invᵀ
    inv := g.valᵀ
    val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
    inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]
  }
  { toFun := t, invFun := t
    left_inv := fun _ => rfl, right_inv := fun _ => rfl
    map_mul' := fun g h => Units.ext <| transpose_mul h.inv g.inv }
@[simp] lemma val_tinv (g : Gn n R) : (tinv g).val = (g⁻¹).valᵀ := rfl
@[simp] lemma tinv_symm : tinv.symm = (tinv : Gn n R ≃* Gn n R) := rfl
@[simp] lemma tinv_tinv (g : Gn n R) : tinv (tinv g) = g := rfl
@[simp] theorem det_tinv (g : Gn n R) : det (tinv g) = (det g)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  exact Matrix.det_transpose _
@[simp] theorem det_scalar (x : Rˣ) : det (scalar n x) = x ^ n := by
  simp [scalar, det, GeneralLinearGroup.det_scalar]
@[simp] theorem tinv_scalar (x : Rˣ) : tinv (scalar n x) = scalar n x⁻¹ := by
  rw [map_inv]
  apply Units.ext
  rw [val_tinv, ← map_inv]
  exact diagonal_transpose _
variable (f : R →+* S)
theorem val_map (g : Gn n R) : (map f g).val = g.val.map f := rfl
theorem det_map (g : Gn n R) :
    det (map f g) = Units.map f.toMonoidHom (det g) := GeneralLinearGroup.map_det f g
theorem map_tinv (g : Gn n R) : map f (tinv g) = tinv (map f g) := rfl
theorem map_scalar (x : Rˣ) :
    map f (scalar n x) = scalar n (Units.map f.toMonoidHom x) := by
  ext i j
  simp [scalar, diagonal_apply, apply_ite f]
theorem map_diag (a : Fin n → Rˣ) :
    map f (diag a) = diag (fun i => Units.map f.toMonoidHom (a i)) := by
  ext i j
  simp [diagonal_apply, apply_ite f]
theorem map_perm (w : Equiv.Perm (Fin n)) :
    map f (perm R w) = perm S w := by
  ext i j
  simp [perm_apply, apply_ite f]
theorem map_w0 : map f (w0 n R) = w0 n S := map_perm _ _
end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

-- OAI.LinearAlgebra.GeneralLinear.Unitriangular
section
section
noncomputable section
open Matrix
namespace OAI.LinearAlgebra.GeneralLinear
public structure Pattern (n : ℕ) where
  lt : Fin n → Fin n → Prop
  irrefl (i) : ¬lt i i
  trans {i j k} : lt i j → lt j k → lt i k
namespace Pattern
variable {m n : ℕ} (r : Pattern n)
lemma ext_lt {r s : Pattern n} (h : ∀ i j, r.lt i j ↔ s.lt i j) : r = s :=
  by
    have e : r.lt = s.lt := funext fun i => funext fun j => propext (h i j)
    cases r; cases s; cases e; rfl
lemma ne {i j} (h : r.lt i j) : i ≠ j := by rintro rfl; exact r.irrefl _ h
lemma asymm {i j} (h : r.lt i j) (h' : r.lt j i) : False :=
  r.irrefl _ (r.trans h h')
public def ofLT {ι : Type*} [Preorder ι] (f : Fin n → ι) : Pattern n where
  lt i j := f i < f j
  irrefl _ := lt_irrefl _
  trans := lt_trans
@[simp] lemma ofLT_lt {ι : Type*} [Preorder ι] (f : Fin n → ι) (i j) :
    (ofLT f).lt i j ↔ f i < f j := .rfl
public def full (n : ℕ) : Pattern n := ofLT id
@[simp] lemma full_lt (i j) : (full n).lt i j ↔ i < j := .rfl
public def op : Pattern n where
  lt i j := r.lt j i
  irrefl := r.irrefl
  trans h h' := r.trans h' h
@[simp] lemma op_lt (i j) : r.op.lt i j ↔ r.lt j i := .rfl
@[simp] lemma op_op : r.op.op = r := rfl
public def rank (i) := ({j | r.lt j i} : Set (Fin n)).ncard
lemma rank_lt {i j} (h : r.lt i j) : r.rank i < r.rank j :=
  Set.ncard_lt_ncard ⟨fun _ h' => r.trans h' h, fun e => r.irrefl _ (e h)⟩
lemma wellFounded : WellFounded r.lt :=
  Subrelation.wf (fun {_ _} => r.rank_lt) (measure r.rank).wf
open Classical in
public def between (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => r.lt i k ∧ r.lt k j
@[simp] lemma mem_between (i j k) : k ∈ r.between i j ↔ r.lt i k ∧ r.lt k j := by simp [between]
lemma between_empty {i j} (h : ¬r.lt i j) : r.between i j = ∅ := by
  ext k; simp; exact fun x y => h (r.trans x y)
variable {R : Type} [CommRing R]
public def Fits (A : Mat n n R) : Prop :=
  ∀ ⦃i j⦄, ¬r.lt i j → A i j = (1 : Mat n n R) i j
lemma fits_one : r.Fits (1 : Mat n n R) := fun _ _ _ => rfl
namespace Fits
variable {r} {A B : Mat n n R}
lemma diag (ha : r.Fits A) (i) : A i i = 1 := by rw [ha (r.irrefl i), one_apply_eq]
lemma transpose (ha : r.Fits A) : r.op.Fits Aᵀ := by
  intro i j e; rw [transpose_apply, ha e]; simp [one_apply, eq_comm]
lemma ext_mat (ha : r.Fits A) (hb : r.Fits B) (h : ∀ i j, r.lt i j → A i j = B i j) :
    A = B := by
  ext i j
  by_cases l : r.lt i j
  · exact h i j l
  · rw [ha l, hb l]
private lemma prod_aux (ha : r.Fits A) (i j)
    (hb : ∀ k, r.lt i k → ¬r.lt k j → B k j = (1 : Mat n n R) k j) :
    (A * B) i j =
    A i j + B i j - (1 : Mat n n R) i j + ∑ k ∈ r.between i j, A i k * B k j := by
  have : A * B = A + B - 1 + (A - 1) * (B - 1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [this, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  classical
  rw [between, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  split
  next h => simp [r.ne h.1, r.ne h.2]
  next h =>
    by_cases l : r.lt i k
    · rw [hb k l (fun l' => h ⟨l, l'⟩), sub_self, mul_zero]
    · rw [ha l, sub_self, zero_mul]
lemma mul_apply_of_lt (ha : r.Fits A) (hb : r.Fits B) {i j} (h : r.lt i j) :
    (A * B) i j = A i j + B i j + ∑ k ∈ r.between i j, A i k * B k j := by
  rw [ha.prod_aux i j (fun _ _ l => hb l), one_apply_ne (r.ne h), sub_zero]
lemma mul (ha : r.Fits A) (hb : r.Fits B) : r.Fits (A * B) := by
  intro i j h
  rw [ha.prod_aux i j (fun _ _ l => hb l), ha h, hb h, r.between_empty h]; simp
lemma of_mul (ha : r.Fits A) (hab : r.Fits (A * B)) : r.Fits B := by
  intro i j
  induction i using r.op.wellFounded.induction with
  | h i ih =>
    intro hij
    have t := ha.prod_aux (B := B) i j ih
    rw [hab hij, ha hij, r.between_empty hij] at t
    simpa using t.symm
lemma det (ha : r.Fits A) : A.det = 1 := by
  have h : BlockTriangular A r.rank := by
    intro i j hij
    rw [ha (fun l => lt_asymm hij (r.rank_lt l))]
    exact one_apply_ne (ne_of_apply_ne _ hij.ne')
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : A.toSquareBlock r.rank a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change r.rank i = a at hi; change r.rank j = a at hj
    rw [one_apply]
    change A i j = _
    rw [ha (fun l => (r.rank_lt l).ne (hi.trans hj.symm))]
    simp [one_apply]
  rw [this, det_one]
end Fits
public def grp (R : Type) [CommRing R] : Subgroup (Gn n R) where
  carrier := {g | r.Fits g.val}
  one_mem' := r.fits_one
  mul_mem' := Fits.mul
  inv_mem' {g} h := Fits.of_mul h (by rw [Units.mul_inv]; exact r.fits_one)
lemma mem_grp (g : Gn n R) : g ∈ r.grp R ↔ r.Fits g.val := .rfl
lemma fits (g : r.grp R) : r.Fits g.val.val := g.prop
end Pattern
section Conjugation
variable {m n : ℕ} {R : Type} [CommRing R]
namespace Gn
variable (w : Equiv.Perm (Fin n))
lemma perm_mul (A : Mat n m R) (i j) :
    ((perm R w).val * A) i j = A (w.symm i) j := by
  simp [Matrix.mul_apply, perm_apply, ← Equiv.symm_apply_eq]
lemma mul_perm (A : Mat m n R) (i j) :
    (A * (perm R w).val) i j = A i (w j) := by
  simp [Matrix.mul_apply, perm_apply]
lemma perm_inv_mul_mul (g : Gn n R) (i j) :
    ((perm R w)⁻¹ * g * perm R w) i j = g (w i) (w j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, mul_perm, perm_mul]; rfl
lemma perm_mul_mul_inv (g : Gn n R) (i j) :
    (perm R w * g * (perm R w)⁻¹) i j = g (w.symm i) (w.symm j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, mul_perm, perm_mul]; rfl
lemma diag_conj (a : Fin n → Rˣ) (g : Gn n R) (i j) :
    (diag a * g * (diag a)⁻¹) i j = (a i / a j).val * g i j := by
  rw [← map_inv, Units.val_mul, Units.val_mul, val_diag, val_diag, mul_diagonal, diagonal_mul]
  rw [div_eq_mul_inv, Units.val_mul, Pi.inv_apply, mul_right_comm]
end Gn
end Conjugation
namespace Gn
variable {m n : ℕ} {R : Type} [CommRing R]
public abbrev N (n : ℕ) (R : Type) [CommRing R] := (Pattern.full n).grp R
lemma mem_N (g : Gn n R) :
    g ∈ N n R ↔ ∀ ⦃i j⦄, j ≤ i → g i j = (1 : Mat n n R) i j := by
  simp [N, Pattern.mem_grp, Pattern.Fits]
@[simp] lemma tinv_perm (w : Equiv.Perm (Fin n)) :
    tinv (perm R w) = perm R w := by
  apply Units.ext; ext
  rw [val_tinv, ← map_inv, transpose_apply, perm_apply, perm_apply]
  simp [Equiv.eq_symm_apply, eq_comm]
@[simp] lemma tinv_w0 : tinv (w0 n R) = w0 n R := tinv_perm _
end Gn
end OAI.LinearAlgebra.GeneralLinear
end
end
end

-- OAI.LinearAlgebra.GeneralLinear.Bruhat
section
section
noncomputable section
open Matrix
namespace OAI.LinearAlgebra.GeneralLinear.Elimination
variable {F : Type} [Field F] {m n : ℕ}
public def op (i : Fin m) (z : Fin m → F) : Mat m m F :=
  of fun r c => if c = i ∧ r ≠ i then z r else 0
lemma op_apply (i : Fin m) (z : Fin m → F) (r c : Fin m) :
    op i z r c = if c = i ∧ r ≠ i then z r else 0 := rfl
lemma op_mul (i : Fin m) (z : Fin m → F) (A : Mat m n F) (r c) :
    (op i z * A) r c = if r = i then 0 else z r * A i c := by
  by_cases h : r = i <;> simp [Matrix.mul_apply, op_apply, h]
lemma op_sq (i : Fin m) (z : Fin m → F) : op i z * op i z = 0 := by
  ext; simp [op_mul, op_apply]
public def left (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn m F :=
  let x := op i (fun r => A r j / A i j)
  ⟨1 - x, 1 + x, by simp [mul_add, sub_mul, x, op_sq], by simp [mul_sub, add_mul, x, op_sq]⟩
public def right (A : Mat m n F) (i : Fin m) (j : Fin n) : Gn n F :=
  Gn.tinv ((left Aᵀ j i)⁻¹)
lemma val_left (A : Mat m n F) (i j) :
    (left A i j).val = 1 - op i (fun r => A r j / A i j) := rfl
lemma val_left_inv (A : Mat m n F) (i j) :
    ((left A i j)⁻¹).val = 1 + op i (fun r => A r j / A i j) := rfl
lemma val_right (A : Mat m n F) (i j) :
    (right A i j).val = 1 - (op j fun c => A i c / A i j)ᵀ := by
  simp only [right, Gn.val_tinv, inv_inv, val_left, transpose_sub, transpose_one, transpose_apply]
public def clearPivot (A : Mat m n F) (i : Fin m) (j : Fin n) : Mat m n F :=
  (left A i j).val * A * (right A i j).val
lemma mul_transpose_op (A : Mat m n F) (j : Fin n) (z : Fin n → F) (r c) :
    (A * (op j z)ᵀ) r c = if c = j then 0 else z c * A r j := by
  rw [← transpose_apply (A * (op j z)ᵀ) c r, transpose_mul, transpose_transpose, op_mul, transpose_apply]
lemma clearPivot_apply {A : Mat m n F} {i j} (h : A i j ≠ 0) (r c) :
    clearPivot A i j r c =
    if r = i ∧ c = j then A i j else A r c - (A r j * A i c / A i j) := by
  rw [clearPivot, val_left, val_right, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one]
  simp only [Matrix.sub_apply, op_mul, mul_transpose_op]
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, h]
  field_simp
public structure Isolated (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  row : ∀ ⦃c⦄, c ≠ j → A i c = 0
  col : ∀ ⦃r⦄, r ≠ i → A r j = 0
public structure Bad (A : Mat m n F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  not_iso : ¬ Isolated A i j
variable {A : Mat m n F} {i r : Fin m} {j c : Fin n}
lemma Bad.row (h : Bad A i j) (hc : A i c ≠ 0) : Bad A i c :=
  if e : j = c then e ▸ h else ⟨hc, fun hi => h.ne (hi.row e)⟩
lemma Bad.col (h : Bad A i j) (hr : A r j ≠ 0) : Bad A r j :=
  if e : i = r then e ▸ h else ⟨hr, fun hi => h.ne (hi.col e)⟩
lemma isolated_clearPivot (h : A i j ≠ 0) : Isolated (clearPivot A i j) i j :=
  ⟨by simpa [clearPivot_apply h], fun _ hc => by simp [clearPivot_apply h, hc, h],
    fun _ hr => by simp [clearPivot_apply h, hr, h]⟩
lemma clearPivot_preserves (h : Bad A i j) (hrc : Isolated A r c) :
    Isolated (clearPivot A i j) r c := by
  have hr : i ≠ r := by
    rintro rfl; exact (h.row hrc.ne).not_iso hrc
  have hc : j ≠ c := by
    rintro rfl; exact (h.col hrc.ne).not_iso hrc
  constructor
  · simpa [clearPivot_apply h.ne, hr.symm, hrc.row hc] using hrc.ne
  · intro c' hc'
    simp [clearPivot_apply h.ne, hr.symm, hrc.row hc, hrc.row hc']
  · intro r' hr'
    simp [clearPivot_apply h.ne, hc.symm, hrc.col hr, hrc.col hr']
public def Reduced (A : Mat m n F) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → Isolated A i j
public def Pivotable (H : Subgroup (Gn m F)) (K : Subgroup (Gn n F)) : Prop :=
  ∀ A : Mat m n F, (∃ i j, Bad A i j) →
    ∃ i j, Bad A i j ∧ left A i j ∈ H ∧ right A i j ∈ K
lemma Pivotable.exists_reduced {H : Subgroup (Gn m F)} {K : Subgroup (Gn n F)}
    (h : Pivotable H K) (A : Mat m n F) :
    ∃ x ∈ H, ∃ y ∈ K, Reduced (x.val * A * y.val) := by
  let s (B : Mat m n F) : Set (Fin m × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ K, t = s (x.val * A * y.val)}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, K.one_mem, rfl⟩
  let B := x.val * A * y.val
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := h B ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, K.mul_mem hy hR, by
      simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B i j) ⊆ s B :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))
lemma exists_perm_term (g : Gn n F) : ∃ w : Equiv.Perm (Fin n), ∀ j, g (w j) j ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, fun j h0 => hw ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => g (w i) i) (Finset.mem_univ j) h0, smul_zero]
lemma Reduced.monomial {g : Gn n F} (h : Reduced g.val) :
    ∃ a w, g = Gn.diag a * Gn.perm F w := by
  obtain ⟨w, hw⟩ := exists_perm_term g
  refine ⟨fun i => Units.mk0 _ (hw (w.symm i)), w, Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, Gn.val_diag, diagonal_mul, Gn.perm_apply]
  split
  next e => simp [e]
  next e => rw [mul_zero]; exact (h (hw j)).col e
lemma Pivotable.decomp {H K : Subgroup (Gn n F)} (h : Pivotable H K) (g : Gn n F) :
    ∃ x ∈ H, ∃ y ∈ K, ∃ a w, g = x * Gn.diag a * Gn.perm F w * y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_reduced g.val
  obtain ⟨a, w, he⟩ := Reduced.monomial (g := x*g*y) hxy
  exact ⟨_, H.inv_mem hx, _, K.inv_mem hy, a, w, by rw [mul_assoc _ (Gn.diag a), ← he]; simp [mul_assoc]⟩
lemma left_mem_N (hi : ∀ r, i < r → A r j = 0) : left A i j ∈ Gn.N m F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_left, Matrix.sub_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hi r (lt_of_le_of_ne hs h.symm)]
  · simp
lemma right_mem_N (hj : ∀ c, c < j → A i c = 0) : right A i j ∈ Gn.N n F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_right, Matrix.sub_apply, transpose_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hj s (lt_of_le_of_ne hs h)]
  · simp
lemma exists_best {α : Type} [LinearOrder α] (f : Fin m → Fin n → α)
    (h : ∃ i j, Bad A i j) :
    ∃ i j, Bad A i j ∧
      (∀ r, A r j ≠ 0 → f r j ≤ f i j) ∧ (∀ c, A i c ≠ 0 → f i c ≤ f i j) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨⟨i, j⟩, hij, hb⟩ := Set.exists_max_image {ij : Fin m × Fin n | Bad A ij.1 ij.2}
    (fun ij => f ij.1 ij.2) (Set.toFinite _) ⟨(i, j), h⟩
  change Bad A i j at hij
  exact ⟨i, j, hij, fun r h => hb (r, j) (hij.col h), fun c h => hb (i, c) (hij.row h)⟩
lemma pivotable_N {K : Subgroup (Gn n F)} {α : Type} [LinearOrder α]
    (f : Mat m n F → Fin m → Fin n → α)
    (hf : ∀ A i j, A i j ≠ 0 → (∀ c, A i c ≠ 0 → f A i c ≤ f A i j) → right A i j ∈ K) :
    Pivotable (Gn.N m F) K := by
  intro A h
  obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => toLex (i, f A i j)) h
  refine ⟨i, j, hij, left_mem_N ?_, hf _ _ _ hij.ne ?_⟩
  · intro r hr
    by_contra hn
    rcases Prod.Lex.le_iff.mp (hL r hn) with h|⟨h, -⟩
    · exact hr.not_gt h
    · exact hr.ne' h
  · intro c hc
    simpa [Prod.Lex.le_iff] using hR c hc
lemma pivotable_bruhat : Pivotable (Gn.N m F) (Gn.N n F) :=
  pivotable_N (fun _ _ j => OrderDual.toDual j) fun _ _ _ _ h =>
    right_mem_N fun c hc => by_contra fun hn => hc.not_ge (h c hn)
end OAI.LinearAlgebra.GeneralLinear.Elimination
namespace OAI.LinearAlgebra.GeneralLinear.Gn
variable {F : Type} [Field F] {n : ℕ}
theorem bruhat (g : Gn n F) :
    ∃ x ∈ N n F, ∃ y ∈ N n F, ∃ a w, g = x * diag a * perm F w * y :=
  Elimination.pivotable_bruhat.decomp g
lemma perm_weight_eq {ι α : Type} [Finite ι] [PartialOrder α] (w : Equiv.Perm ι)
    (f : ι → α) (h : ∀ i, f (w i) ≤ f i) (i : ι) : f (w i) = f i := by
  apply (h i).antisymm
  have e := w.perm_symm_on_of_perm_on_finite (p := fun j => f j ≤ f (w i))
    (fun j hj => (h j).trans hj) (x := w i) le_rfl
  simpa using e
theorem bruhat_unique {x y : Gn n F} (hx : x ∈ N n F) (hy : y ∈ N n F)
    {a b : Fin n → Fˣ} {w v : Equiv.Perm (Fin n)}
    (h : x * (diag a * perm F w) = diag b * perm F v * y) :
    w = v ∧ a = b := by
  have e (i : Fin n) :
      (a i).val = (b i).val * y (v.symm i) (w.symm i) := by
    rw [← mul_assoc, mul_assoc (diag b)] at h
    have h' := congrArg (fun g : Gn n F => g i (w.symm i)) h
    simpa only [Units.val_mul, mul_perm, val_diag, Equiv.apply_symm_apply, mul_diagonal,
      mem_N x |>.mp hx le_rfl, Matrix.one_apply_eq, one_mul, diagonal_mul, perm_mul] using h'
  have hl (i) : v.symm i ≤ w.symm i := by
    by_contra! hn
    have hi := e i
    rw [(mem_N y).mp hy hn.le, Matrix.one_apply_ne hn.ne', mul_zero] at hi
    exact Units.ne_zero _ hi
  have hw : w = v := by
    apply Equiv.ext
    intro j
    exact v.symm_apply_eq.mp <| perm_weight_eq (w.trans v.symm) id
      (fun k => (hl (w k)).trans_eq (w.symm_apply_apply k)) j
  subst v
  refine ⟨rfl, funext fun i => Units.ext ?_⟩
  rw [e, (mem_N y).mp hy le_rfl, Matrix.one_apply_eq, mul_one]
theorem perm_double_unique {ι κ : Type} [PartialOrder ι] [PartialOrder κ]
    (r : Fin n → ι) (s : Fin n → κ) {x y : Gn n F}
    (hx : ∀ i j, x i j ≠ 0 → r i ≤ r j) (hy : ∀ i j, y i j ≠ 0 → s i ≤ s j)
    {w v : Equiv.Perm (Fin n)} (h : x * perm F w = perm F v * y) :
    ∃ a b : Equiv.Perm (Fin n), a * w = v * b ∧
      (∀ i, r (a i) = r i) ∧ (∀ i, s (b i) = s i) := by
  obtain ⟨a, ha⟩ := Elimination.exists_perm_term x
  refine ⟨a, v⁻¹ * (a*w), by rw [mul_inv_cancel_left],
    perm_weight_eq _ _ (fun i => hx _ _ (ha i)), perm_weight_eq _ _ ?_⟩
  intro j
  apply hy
  have e := congrArg (fun g : Gn n F => g (a (w j)) j) h
  simp only [Units.val_mul, mul_perm, perm_mul] at e
  exact e ▸ ha (w j)
end OAI.LinearAlgebra.GeneralLinear.Gn
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.Matrices
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Matrix Module OAI.LinearAlgebra.GeneralLinear
variable {n : ℕ}
variable {α : Type} [LinearOrder α]
public def par (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) where
  carrier := {g | g.val.BlockTriangular w}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' := by
    intro g h
    change BlockTriangular g⁻¹.val w
    simpa using blockTriangular_inv_of_blockTriangular (M := g.val) h
public def levi (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) :=
  par R w ⊓ par R (OrderDual.toDual ∘ w)
section
variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}
lemma mem_par : g ∈ par R w ↔ ∀ ⦃i j⦄, w j < w i → g i j = 0 := Iff.rfl
lemma mem_levi : g ∈ levi R w ↔ ∀ ⦃i j⦄, w i ≠ w j → g i j = 0 :=
  ⟨fun ⟨h, k⟩ _ _ hij => hij.lt_or_gt.elim (fun h' => mem_par.mp k h') (fun h' => mem_par.mp h h'),
    fun h => ⟨mem_par.mpr fun _ _ h' => h h'.ne', mem_par.mpr fun _ _ h' => h h'.ne'⟩⟩
lemma diag_mem_levi (u : Fin n → Rˣ) : Gn.diag u ∈ levi R w :=
  mem_levi.mpr fun _ _ h => diagonal_apply_ne _ (ne_of_apply_ne _ h)
lemma map_mem_par (h : g ∈ par R w) (f : R →+* S) : Gn.map f g ∈ par S w :=
  BlockTriangular.map f h
lemma map_mem_levi (h : g ∈ levi R w) (f : R →+* S) : Gn.map f g ∈ levi S w :=
  ⟨map_mem_par h.1 f, map_mem_par h.2 f⟩
lemma N_le_par (hw : Monotone w) : Gn.N n R ≤ par R w := by
  intro g hg
  refine mem_par.mpr fun i j hij => ?_
  have h := hw.reflect_lt hij
  exact ((Gn.mem_N g).mp hg h.le).trans (Matrix.one_apply_ne h.ne')
end
lemma mem_range_gn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : Gn n S) :
    g ∈ (Gn.map f).range ↔
      (∀ i j, g i j ∈ Set.range f) ∧ (∀ i j, g⁻¹ i j ∈ Set.range f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨_, rfl⟩, fun i j => ⟨_, rfl⟩⟩
  · rintro ⟨h, h'⟩
    choose x hx using h
    choose y hy using h'
    have X : (of x).map f = g.val := Matrix.ext hx
    have Y : (of y).map f = g⁻¹.val := Matrix.ext hy
    have XY : of x * of y = 1 := map_injective hf (by simp [X, Y])
    have YX : of y * of x = 1 := map_injective hf (by simp [X, Y])
    exact ⟨⟨_, _, XY, YX⟩, Units.ext X⟩
variable {K : Type} [Field K]
public def glInt (n : ℕ) (O : ValuationSubring K) : Subgroup (Gn n K) :=
  (Gn.map O.subtype).range
lemma mem_glInt {O : ValuationSubring K} {g : Gn n K} :
    g ∈ glInt n O ↔ (∀ i j, g i j ∈ O) ∧ (∀ i j, g⁻¹ i j ∈ O) := by
  simpa [glInt] using mem_range_gn_map O.subtype Subtype.val_injective g
lemma tinv_mem_glInt {O : ValuationSubring K} {g : Gn n K} (h : g ∈ glInt n O) :
    Gn.tinv g ∈ glInt n O := by
  rw [mem_glInt] at *
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩
lemma perm_mem_glInt (O : ValuationSubring K) (p : Equiv.Perm (Fin n)) :
    Gn.perm K p ∈ glInt n O := by
  have a (q : Equiv.Perm (Fin n)) (i j) : Gn.perm K q i j ∈ O := by
    rw [Gn.perm_apply]
    split <;> simp
  rw [mem_glInt, ← map_inv]
  exact ⟨a _, a _⟩
open Elimination
private lemma left_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ r, A r j ≠ 0 → O.valuation (A r j) ≤ O.valuation (A i j)) :
    left A i j ∈ glInt n O := by
  have h1 (a b : Fin n) : (1 : Mat n n K) a b ∈ O := by simp [one_apply]; split <;> simp
  have h2 (a b) : op i (fun r => A r j / A i j) a b ∈ O := by
    rw [op_apply]
    split
    · by_cases h' : A a j = 0
      · simp [h']
      rw [← O.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h0))]
      exact h _ h'
    · simp
  rw [mem_glInt, val_left, val_left_inv]
  exact ⟨fun a b => O.sub_mem (h1 ..) (h2 ..), fun a b => add_mem (h1 ..) (h2 ..)⟩
private lemma right_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ c, A i c ≠ 0 → O.valuation (A i c) ≤ O.valuation (A i j)) :
    right A i j ∈ glInt n O :=
  tinv_mem_glInt ((glInt n O).inv_mem (left_mem_glInt O (A := Aᵀ) (i := j) (j := i) h0 h))
lemma iwasawa (O : ValuationSubring K) (g : Gn n K) :
    ∃ x ∈ par K id, ∃ y ∈ glInt n O, g = x * y := by
  have piv : Pivotable (Gn.N n K) (glInt n O) :=
    pivotable_N (fun A i j => O.valuation (A i j)) (fun _ _ _ => right_mem_glInt O)
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := piv.decomp g
  exact ⟨_, (par K id).mul_mem (N_le_par monotone_id hx) (diag_mem_levi u).1,
    _, (glInt n O).mul_mem (perm_mem_glInt O p) hy, mul_assoc ..⟩
private lemma elim_mem_levi {w : Fin n → α} {g : Gn n K} (h : g ∈ levi K w)
    {i j : Fin n} (hij : g i j ≠ 0) :
    left g.val i j ∈ levi K w ∧ right g.val i j ∈ levi K w := by
  rw [mem_levi] at h
  have e : w i = w j := by_contra fun hn => hij (h hn)
  constructor <;> refine mem_levi.mpr fun a b hne => ?_
  · rw [val_left, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), op_apply]
    split
    · rename_i hb
      have ha : w a ≠ w j := by simpa [hb.1, e] using hne
      rw [h ha, zero_div, sub_zero]
    · exact sub_zero _
  · rw [val_right, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), transpose_apply, op_apply]
    split
    · rename_i ha
      have hb : w i ≠ w b := by simpa [ha.1, e] using hne
      rw [h hb, zero_div, sub_zero]
    · exact sub_zero _
private lemma reduced_inside (G H : Subgroup (Gn n K)) (hHG : H ≤ G)
    (piv : ∀ A ∈ G, (∃ i j, Bad A.val i j) →
      ∃ i j, Bad A.val i j ∧ left A.val i j ∈ H ∧ right A.val i j ∈ H)
    {g : Gn n K} (hg : g ∈ G) :
    ∃ x ∈ H, ∃ y ∈ H, Reduced (x * g * y).val := by
  let s (B : Mat n n K) : Set (Fin n × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ H, t = s (x * g * y).val}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  let B := x * g * y
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := piv B (G.mul_mem (G.mul_mem (hHG hx) hg) (hHG hy))
    ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B.val i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, H.mul_mem hy hR, by simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B.val i j) ⊆ s B.val :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))
lemma cartan {w : Fin n → α} (O : ValuationSubring K)
    {g : Gn n K} (h : g ∈ levi K w) :
    ∃ x ∈ levi K w ⊓ glInt n O, ∃ y ∈ levi K w ⊓ glInt n O,
      ∃ u, g = x * Gn.diag u * y := by
  let G := levi K w
  let H := G ⊓ glInt n O
  obtain ⟨x, hx, y, hy, r⟩ := reduced_inside G H inf_le_left (by
    intro A hA bad
    obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => O.valuation (A i j)) bad
    have l := elim_mem_levi hA hij.ne
    exact ⟨i, j, hij, ⟨l.1, left_mem_glInt _ hij.ne hL⟩, ⟨l.2, right_mem_glInt _ hij.ne hR⟩⟩) h
  obtain ⟨u, p, e⟩ := r.monomial
  have hP : Gn.perm K p ∈ G := (G.mul_mem_cancel_left (diag_mem_levi u)).mp
    (e ▸ G.mul_mem (G.mul_mem hx.1 h) hy.1)
  exact ⟨_, H.inv_mem hx, _, H.mul_mem ⟨hP, perm_mem_glInt ..⟩ (H.inv_mem hy), u, by
    rw [mul_assoc, ← mul_assoc (Gn.diag _), ← e, mul_inv_cancel_right, inv_mul_cancel_left]⟩
section
variable {E : Type} [AddCommGroup E] [Module K E]
public def changeMatrix (e b : Basis (Fin n) K E) : Gn n K :=
  ⟨e.toMatrix b, b.toMatrix e,
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩
lemma changeMatrix_apply (e b : Basis (Fin n) K E) (i j) :
    changeMatrix e b i j = e.repr (b j) i := rfl
lemma changeMatrix_mul (a b c : Basis (Fin n) K E) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  Units.ext (Basis.toMatrix_mul_toMatrix ..)
lemma changeMatrix_inv (a b : Basis (Fin n) K E) :
    (changeMatrix a b)⁻¹ = changeMatrix b a := rfl
lemma changeMatrix_surj (e : Basis (Fin n) K E) (g : Gn n K) :
    ∃ b, changeMatrix e b = g := by
  let A := g.val
  have h : IsUnit A.det := g.isUnit.map Matrix.detMonoidHom
  refine ⟨e.map (Matrix.toLinearEquiv e A h), Units.ext ?_⟩
  change e.toMatrix _ = A
  refine Eq.trans ?_ (LinearMap.toMatrix_toLin e e A)
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
  rfl
lemma triangulate (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O) := by
  obtain ⟨x, hx, y, hy, he⟩ := iwasawa O (changeMatrix e b)
  obtain ⟨c, rfl⟩ := changeMatrix_surj e x
  obtain rfl : changeMatrix c b = y :=
    mul_left_cancel ((changeMatrix_mul e c b).trans he)
  rw [mem_glInt] at hy
  exact ⟨c, fun _ _ h => mem_par.mp hx h, fun j k => hy.1 k j, fun j k => hy.2 k j⟩
end
lemma flag_normal_form {w : Fin n → α} (hw : Monotone w) (g : Gn n K) :
    ∃ x ∈ Gn.N n K, ∃ p, ∃ y ∈ par K w,
      g = x * Gn.perm K p * y := by
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := Gn.bruhat g
  let v : Fin n → Kˣ := u ∘ p
  have e : Gn.diag u * Gn.perm K p = Gn.perm K p * Gn.diag v := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Gn.val_diag, Gn.val_diag, diagonal_mul, mul_diagonal,
      Gn.perm_apply]
    split
    · subst i
      rw [mul_one, one_mul]
      rfl
    · rw [mul_zero, zero_mul]
  refine ⟨x, hx, p, _, (par K w).mul_mem (diag_mem_levi v).1 (N_le_par hw hy), ?_⟩
  rw [mul_assoc x _ (Gn.perm K p), e, ← mul_assoc x _ (Gn.diag v), mul_assoc]
section
variable {R S : Type} [CommRing R] [CommRing S]
public def atWeight (w : Fin n → ℕ) (A : Mat n n R) (k : ℕ) :
    Matrix {i // w i = k} {i // w i = k} R :=
  A.submatrix Subtype.val Subtype.val
lemma atWeight_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) (k : ℕ) :
    atWeight w (g.val * B) k = atWeight w g.val k * atWeight w B k := by
  ext i j
  rw [atWeight, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have h : w i ≠ w l := fun he => hl ⟨⟨l, he.symm.trans i.2⟩, rfl⟩
    rw [mem_levi.mp hg h, zero_mul]
  · intro
    rfl
public def charOne (w : Fin n → ℕ) (A : Mat n n R) : R :=
  ∏ k ∈ Finset.univ.image w, (atWeight w A k).det ^ k
lemma charOne_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) :
    charOne w (g.val * B) = charOne w g.val * charOne w B := by
  simp only [charOne, atWeight_mul hg, det_mul, mul_pow, Finset.prod_mul_distrib]
lemma charOne_of_upper (w : Fin n → ℕ) {A : Mat n n R}
    (h : A.BlockTriangular id) :
    charOne w A = ∏ i, (A i i) ^ w i := by
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to
    (g := w) (t := Finset.univ.image w) (fun i hi => Finset.mem_image_of_mem w hi) _)
  unfold charOne
  refine Finset.prod_congr rfl fun k _ => ?_
  have h' : (atWeight w A k).BlockTriangular id := fun _ _ hij => h hij
  rw [det_of_isUpperTriangular h', ← Finset.prod_pow,
    Finset.prod_subtype _ (p := fun i => w i = k) (by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun e : ℕ => (A i i) ^ e) i.2.symm
lemma charOne_one (w : Fin n → ℕ) : charOne w (1 : Mat n n R) = 1 := by
  simp [charOne_of_upper w blockTriangular_one]
lemma charOne_diag (w : Fin n → ℕ) (u : Fin n → Rˣ) :
    charOne w (Gn.diag u).val = ∏ i, (u i).val ^ w i := by
  simp [charOne_of_upper w (blockTriangular_diagonal _)]
lemma charOne_transpose (w : Fin n → ℕ) (A : Mat n n R) :
    charOne w Aᵀ = charOne w A := by
  unfold charOne
  exact Finset.prod_congr rfl fun k _ => congrArg (· ^ k) (det_transpose (atWeight w A k))
lemma map_charOne (f : R →+* S) (w : Fin n → ℕ) (A : Mat n n R) :
    f (charOne w A) = charOne w (A.map f) := by
  simp only [charOne, map_prod, map_pow, RingHom.map_det]
  rfl
end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

-- OAI.NumberTheory.Transcendence.Shared.TensorPower
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.TPower
open Matrix Function MatrixApprox
export MatrixApprox (piKVec piKVec_apply)
variable {R S d β ι κ μ : Type*}
public def tmat (d : Type*) [Fintype d] [CommMonoid R] (A : Matrix ι κ R) :
    Matrix (d → ι) (d → κ) R := piKronecker fun _ => A
public def tspace (d : Type*) [Fintype d] [CommSemiring R] (V : Submodule R (ι → R)) :
    Submodule R ((d → ι) → R) := Submodule.span R
      {x | ∃ v : d → ι → R, (∀ k, v k ∈ V) ∧ piKVec v = x}
public def slot [Fintype d] [DecidableEq d] [DecidableEq ι] [CommSemiring R]
    (k : d) : Matrix ι ι R →ₗ[R] Matrix (d → ι) (d → ι) R :=
  (piKroneckerMulti (μ := fun _ => ι) (ν := fun _ => ι) (R := R)).toLinearMap (fun _ => 1) k
public def tLie (d : Type*) [Fintype d] [DecidableEq d] [DecidableEq ι] [CommSemiring R] :
    Matrix ι ι R →ₗ[R] Matrix (d → ι) (d → ι) R := ∑ k, slot k
section
variable (d) [Fintype d] [CommMonoid R]
theorem tmat_apply (A : Matrix ι κ R) (i : d → ι) (j : d → κ) :
    tmat d A i j = ∏ k, A (i k) (j k) := rfl
theorem tmat_transpose (A : Matrix ι κ R) :
    tmat d (Aᵀ) = (tmat d A)ᵀ := rfl
theorem tmat_smul (a : R) (A : Matrix ι κ R) :
    tmat d (a • A) = a ^ Fintype.card d • tmat d A :=
  piKronecker_smul_const a (fun _ => A)
theorem tmat_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : Matrix ι κ R) (f : F) :
    tmat d (A.map f) = (tmat d A).map f :=
  piKronecker_map (fun _ => A) f
end
variable [Fintype d]
section
variable [CommSemiring R]
@[simp] theorem tmat_one [DecidableEq ι] : tmat d (1 : Matrix ι ι R) = 1 :=
  piKronecker_one
theorem tmat_diagonal [DecidableEq ι] (x : ι → R) :
    tmat d (diagonal x) = diagonal (piKVec (fun _ => x)) :=
  piKronecker_diagonal _
variable [DecidableEq d]
theorem tmat_mul [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ μ R) :
    tmat d (A * B) = tmat d A * tmat d B :=
  piKronecker_mul (fun _ => A) (fun _ => B)
theorem tmat_mulVec_piKVec [Fintype κ] (A : Matrix ι κ R) (v : d → κ → R) :
    tmat d A *ᵥ piKVec v = piKVec (fun k => A *ᵥ v k) :=
  piKronecker_mulVec (fun _ => A) v
variable [Fintype ι] [DecidableEq ι]
theorem isUnit_tmat {A : Matrix ι ι R} (h : IsUnit A) : IsUnit (tmat d A) :=
  isUnit_piKronecker (fun _ => h)
end
theorem tmat_inv [CommRing R] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (h : IsUnit A) :
    tmat d (A⁻¹) = (tmat d A)⁻¹ :=
  piKronecker_inv (fun _ => h)
section
variable [CommSemiring R] [DecidableEq d] [DecidableEq ι]
theorem tLie_apply (A : Matrix ι ι R) :
    tLie d A = ∑ k : d, slot k A := LinearMap.sum_apply _ _ _
theorem slot_apply (k : d) (A : Matrix ι ι R) :
    slot k A = piKronecker (update (fun _ => 1) k A) := rfl
theorem slot_apply' (k : d) (A : Matrix ι ι R) (i j : d → ι) :
    slot k A i j = A (i k) (j k) *
      ∏ t ∈ Finset.univ.erase k, (1 : Matrix ι ι R) (i t) (j t) := by
  rw [slot_apply, piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), update_self]
  congr 1
  exact Finset.prod_congr rfl (fun t ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])
theorem tLie_transpose (A : Matrix ι ι R) :
    tLie d (Aᵀ) = (tLie d A)ᵀ := by
  ext i j
  simp [tLie_apply, Matrix.sum_apply, slot_apply', Matrix.one_apply, eq_comm]
theorem tLie_map [CommSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (A : Matrix ι ι R) (f : F) :
    tLie d (A.map f) = (tLie d A).map f := by
  ext
  simp [tLie_apply, Matrix.sum_apply, slot_apply', Matrix.one_apply, apply_ite f]
theorem slot_one (k : d) : slot k (1 : Matrix ι ι R) = 1 := by
  rw [slot_apply, update_eq_self, piKronecker_one]
variable [Fintype ι]
theorem slot_mulVec_piKVec (k : d) (A : Matrix ι ι R) (v : d → ι → R) :
    slot k A *ᵥ piKVec v = piKVec (update v k (A *ᵥ v k)) := by
  rw [slot_apply, piKronecker_mulVec]
  congr 1
  funext t
  by_cases h : t = k <;> simp [h]
theorem tLie_mulVec_piKVec (A : Matrix ι ι R) (v : d → ι → R) :
    tLie d A *ᵥ piKVec v = ∑ k, piKVec (update v k (A *ᵥ v k)) := by
  simp_rw [tLie_apply, sum_mulVec, slot_mulVec_piKVec]
theorem slot_mul (k : d) (A B : Matrix ι ι R) :
    slot k (A * B) = slot k A * slot k B := by
  simp only [slot_apply, ← piKronecker_mul]
  congr 1
  funext t
  by_cases h : t = k <;> simp [h]
theorem slot_comm {k l : d} (h : k ≠ l) (A B : Matrix ι ι R) :
    Commute (slot k A) (slot l B) := by
  simp only [Commute, SemiconjBy, slot_apply, ← piKronecker_mul]
  congr 1
  funext t
  rcases eq_or_ne t k with rfl | h'
  · simp [h]
  · simp [h']
theorem tmat_mul_tLie [Fintype κ] [DecidableEq κ]
    {g : Matrix κ ι R} {A : Matrix ι ι R} {B : Matrix κ κ R}
    (h : g * A = B * g) :
    tmat d g * tLie d A = tLie d B * tmat d g := by
  rw [tLie_apply, tLie_apply, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [slot_apply, slot_apply, tmat, ← piKronecker_mul, ← piKronecker_mul]
  congr 1
  funext t
  by_cases ht : t = k <;> simp [ht, h]
end
theorem tLie_comm [CommRing R] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) :
    tLie d (A * B - B * A) = tLie d A * tLie d B - tLie d B * tLie d A := by
  rw [tLie_apply, tLie_apply A, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [tLie_apply, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single k, map_sub, slot_mul, slot_mul]
  · exact fun l _ h => sub_eq_zero.mpr (slot_comm h.symm A B)
  · simp
section
variable [CommSemiring R] {V : Submodule R (ι → R)}
theorem piKVec_mem {v : d → ι → R} (hv : ∀ k, v k ∈ V) :
    piKVec v ∈ tspace d V := Submodule.subset_span ⟨v, hv, rfl⟩
theorem tspace_le {W : Submodule R ((d → ι) → R)}
    (h : ∀ v : d → ι → R, (∀ k, v k ∈ V) → piKVec v ∈ W) :
    tspace d V ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)
theorem tspace_mono {V' : Submodule R (ι → R)} (h : V ≤ V') :
    tspace d V ≤ tspace d V' := tspace_le (fun _ hv => piKVec_mem (fun k => h (hv k)))
@[simp] theorem tspace_top [Finite ι] : tspace d (⊤ : Submodule R (ι → R)) = ⊤ := by
  apply top_unique
  nth_rw 1 [← span_piKVec]
  exact Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; exact piKVec_mem (fun _ => trivial))
theorem tspace_induction {motive : ∀ x, x ∈ tspace d V → Prop}
    (pure : ∀ v : d → ι → R, ∀ hv : ∀ k, v k ∈ V, motive (piKVec v) (piKVec_mem hv))
    (zero : motive 0 (tspace d V).zero_mem)
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x+y) ((tspace d V).add_mem hx hy))
    (smul : ∀ (a : R) x hx, motive x hx → motive (a • x) ((tspace d V).smul_mem a hx))
    {x} (hx : x ∈ tspace d V) : motive x hx :=
  Submodule.span_induction (p := motive) (by rintro _ ⟨v,hv,rfl⟩; exact pure v hv)
    zero add smul hx
theorem tspace_map_coeff [CommSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    {f : F} {W : Submodule S (ι → S)} (h : ∀ v ∈ V, f ∘ v ∈ W)
    {x} (hx : x ∈ tspace d V) :
    f ∘ x ∈ tspace d W := by
  induction hx using tspace_induction with
  | pure v hv => rw [← piKVec_map]; exact piKVec_mem (fun k => h _ (hv k))
  | zero => convert (tspace d W).zero_mem; ext; exact map_zero f
  | add _ _ _ _ i j => convert (tspace d W).add_mem i j; ext; exact map_add f _ _
  | smul a _ _ i => convert (tspace d W).smul_mem (f a) i; ext; exact map_mul f _ _
theorem tspace_span_le {s : Set (ι → R)} {W : Submodule R ((d → ι) → R)}
    (h : ∀ v : d → ι → R, (∀ k, v k ∈ s) → piKVec v ∈ W) :
    tspace d (Submodule.span R s) ≤ W := by
  classical
  refine tspace_le (fun v hv => ?_)
  suffices ∀ t : Finset d, ∀ v : d → ι → R,
      (∀ k, v k ∈ Submodule.span R s) → (∀ k ∉ t, v k ∈ s) → piKVec v ∈ W from
    this .univ v hv (by simp)
  intro t
  induction t using Finset.induction with
  | empty => exact fun v _ h' => h v (fun k => h' k (by simp))
  | @insert k t _ ih =>
    intro v hv h'
    suffices Submodule.span R s ≤ W.comap (piKVecMulti.toLinearMap v k) by
      have := (Submodule.mem_comap.mp (this (hv k)))
      change piKVec (update v k (v k)) ∈ W at this
      simpa using this
    refine Submodule.span_le.mpr (fun y hy => ih (update v k y) ?_ ?_)
    · intro j; rcases eq_or_ne j k with rfl | h
      · simpa using (Submodule.subset_span (R := R) hy)
      · simpa [h] using hv j
    · intro j hj; rcases eq_or_ne j k with rfl | h
      · simpa using hy
      · simpa [h] using h' j (by simp [h,hj])
variable [DecidableEq d]
public def slice (k : d) (i : d → ι) :
    ((d → ι) → R) →ₗ[R] (ι → R) :=
  LinearMap.funLeft R R (update i k)
omit [Fintype d] in
theorem slice_apply (k : d) (i : d → ι) (x : (d → ι) → R) (j : ι) :
    slice k i x j = x (update i k j) := rfl
theorem slice_mem (k : d) (i : d → ι) {x} (hx : x ∈ tspace d V) :
    slice k i x ∈ V := by
  suffices tspace d V ≤ V.comap (slice k i) from this hx
  refine tspace_le (fun v hv => Submodule.mem_comap.mpr ?_)
  convert V.smul_mem (∏ t ∈ Finset.univ.erase k, v t (i t)) (hv k) using 1
  ext j
  simp only [slice_apply, piKVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), update_self]
  congr 1
  exact Finset.prod_congr rfl (fun _ ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1])
variable [Fintype ι]
theorem tmat_mem {W : Submodule R (κ → R)} {A : Matrix κ ι R}
    (h : ∀ v ∈ V, A *ᵥ v ∈ W) {x} (hx : x ∈ tspace d V) :
    tmat d A *ᵥ x ∈ tspace d W := by
  suffices tspace d V ≤ (tspace d W).comap (tmat d A).mulVecLin from this hx
  apply tspace_le
  intro v hv
  rw [Submodule.mem_comap, mulVecLin_apply, tmat_mulVec_piKVec]
  exact piKVec_mem (fun k => h _ (hv k))
theorem tspace_map (A : Matrix κ ι R) :
    tspace d (V.map A.mulVecLin) = (tspace d V).map (tmat d A).mulVecLin := by
  apply le_antisymm
  · refine tspace_le (fun v hv => ?_)
    choose w hw ew using hv
    exact ⟨piKVec w, piKVec_mem hw, by
      rw [mulVecLin_apply, tmat_mulVec_piKVec, show (fun k => A *ᵥ w k) = v from funext ew]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact tmat_mem (A := A) (W := V.map A.mulVecLin) (fun v hv => ⟨v,hv,rfl⟩) hx
theorem tmat_congr {A B : Matrix κ ι R} (h : ∀ v ∈ V, A *ᵥ v = B *ᵥ v)
    {x} (hx : x ∈ tspace d V) :
    tmat d A *ᵥ x = tmat d B *ᵥ x := by
  induction hx using tspace_induction with
  | pure v hv =>
    rw [tmat_mulVec_piKVec, tmat_mulVec_piKVec]
    exact congrArg _ (funext fun k => h _ (hv k))
  | zero => simp
  | add _ _ _ _ i j => simp [mulVec_add, i,j]
  | smul _ _ _ i => simp [mulVec_smul, i]
theorem tmat_fixed {A : Matrix ι ι R} (h : ∀ v ∈ V, A *ᵥ v = v)
    {x} (hx : x ∈ tspace d V) :
    tmat d A *ᵥ x = x := by
  classical
  rw [tmat_congr (B := 1) (fun v hv => by rw [h v hv, one_mulVec]) hx,
    tmat_one, one_mulVec]
variable [DecidableEq ι]
theorem tLie_mem {A : Matrix ι ι R}
    (h : ∀ v ∈ V, A *ᵥ v ∈ V) {x} (hx : x ∈ tspace d V) :
    tLie d A *ᵥ x ∈ tspace d V := by
  suffices tspace d V ≤ (tspace d V).comap (tLie d A).mulVecLin from this hx
  apply tspace_le
  intro v hv
  rw [Submodule.mem_comap, mulVecLin_apply, tLie_mulVec_piKVec]
  refine Submodule.sum_mem _ (fun k _ => piKVec_mem (fun t => ?_))
  rcases eq_or_ne t k with rfl | ht
  · simpa using h _ (hv t)
  · simpa [ht] using hv t
theorem tLie_congr {A B : Matrix ι ι R} (h : ∀ v ∈ V, A *ᵥ v = B *ᵥ v)
    {x} (hx : x ∈ tspace d V) :
    tLie d A *ᵥ x = tLie d B *ᵥ x := by
  induction hx using tspace_induction with
  | pure v hv =>
    rw [tLie_mulVec_piKVec, tLie_mulVec_piKVec]
    exact Finset.sum_congr rfl (fun k _ => by rw [h _ (hv k)])
  | zero => simp
  | add _ _ _ _ i j => simp [mulVec_add, i,j]
  | smul _ _ _ i => simp [mulVec_smul, i]
end
section
variable [CommSemiring R]
public def flatten :
    ((β → d → ι) → R) ≃ₗ[R] ((β × d → ι) → R) :=
  LinearEquiv.funCongrLeft R R (Equiv.curry ..)
omit [Fintype d] in
theorem flatten_apply (x : (β → d → ι) → R) (i : β × d → ι) :
    flatten x i = x (curry i) := rfl
variable [Fintype β]
theorem flatten_piKVec (v : β → d → ι → R) :
    flatten (piKVec (fun b => piKVec (v b))) = piKVec (uncurry v) := by
  ext i
  simp only [flatten_apply, piKVec_apply, Fintype.prod_prod_type, curry_apply, uncurry_apply_pair]
theorem flatten_mem {V : Submodule R (ι → R)} {x}
    (hx : x ∈ tspace β (tspace d V)) :
    flatten x ∈ tspace (β × d) V := by
  suffices tspace β (tspace d V) ≤ (tspace (β × d) V).comap flatten.toLinearMap from this hx
  apply tspace_span_le
  intro v hv
  choose w hw ew using hv
  obtain rfl := funext ew
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, flatten_piKVec]
  exact piKVec_mem fun ⟨b,k⟩ => hw b k
variable [DecidableEq d] [DecidableEq β]
private theorem mulVec_flatten [Fintype ι] {A : Matrix (β × d → κ) (β × d → ι) R}
    {B : Matrix (β → d → κ) (β → d → ι) R}
    (h : ∀ i j, A i j = B (curry i) (curry j)) (x : (β → d → ι) → R) :
    A *ᵥ flatten x = flatten (B *ᵥ x) := by
  ext i
  simp only [flatten_apply, mulVec, dotProduct, h]
  exact Fintype.sum_equiv (Equiv.curry ..) _ _ (fun _ => rfl)
theorem tmat_mulVec_flatten [Fintype ι] (A : Matrix κ ι R) (x : (β → d → ι) → R) :
    tmat (β × d) A *ᵥ flatten x = flatten (tmat β (tmat d A) *ᵥ x) :=
  mulVec_flatten (fun _ _ => Fintype.prod_prod_type _) x
variable [DecidableEq ι]
theorem slot_prod_apply (A : Matrix ι ι R) (b : β) (k : d) (i j : β × d → ι) :
    slot (b,k) A i j = slot b (slot k A) (curry i) (curry j) := by
  rw [slot_apply, piKronecker_apply, Fintype.prod_prod_type, slot_apply (k := b), piKronecker_apply]
  apply Finset.prod_congr rfl
  intro a _
  rcases eq_or_ne a b with rfl | h
  · rw [update_self, slot_apply, piKronecker_apply]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rcases eq_or_ne t k with rfl | ht
    · simp
    · simp [ht]
  · rw [update_of_ne h, ← tmat_one, tmat_apply]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rw [update_of_ne (show (a,t) ≠ (b,k) by simp [h])]
    rfl
theorem tLie_mulVec_flatten [Fintype ι] (A : Matrix ι ι R) (x : (β → d → ι) → R) :
    tLie (β × d) A *ᵥ flatten x = flatten (tLie β (tLie d A) *ᵥ x) := by
  refine mulVec_flatten (fun i j => ?_) x
  rw [tLie_apply (d := β)]
  simp only [tLie_apply, Fintype.sum_prod_type, map_sum, Matrix.sum_apply, slot_prod_apply]
end
end OAI.NumberTheory.Transcendence.TPower
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCoordinates
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Matrix Module OAI.LinearAlgebra.GeneralLinear OAI.NumberTheory.Transcendence.MatrixApprox
variable {ι : Type}
public abbrev Tup (n : ι → ℕ) := ∀ i, Fin (n i)
public abbrev Cell (n : ι → ℕ) := Σ i, Fin (n i)
public abbrev Matrices (n : ι → ℕ) (R : Type) := ∀ i, Mat (n i) (n i) R
public abbrev GLs (n : ι → ℕ) (R : Type) [CommRing R] := ∀ i, Gn (n i) R
public abbrev Perms (n : ι → ℕ) := ∀ i, Equiv.Perm (Fin (n i))
public abbrev Weight (n : ι → ℕ) := Cell n → ℚ
variable {n : ι → ℕ}
public def permCell (p : Perms n) : Equiv.Perm (Cell n) := Equiv.sigmaCongrRight p
public def permTup (p : Perms n) : Equiv.Perm (Tup n) := Equiv.piCongrRight p
public def slot {A : Type} (w : Cell n → A) (i : ι) (j : Fin (n i)) : A := w ⟨i, j⟩
public def Increasing {α : Type} [Preorder α] (w : Cell n → α) : Prop :=
  ∀ i, Monotone (slot w i)
variable {R S : Type} [CommRing R] [CommRing S]
public def mats : GLs n R →* Matrices n R :=
  MonoidHom.piMap fun _ => Units.coeHom _
lemma mats_apply (g : GLs n R) (i : ι) : mats g i = (g i).val := rfl
public def permG (R : Type) [CommRing R] : Perms n →* GLs n R :=
  MonoidHom.piMap fun _ => Gn.perm R
lemma permG_apply (p : Perms n) (i : ι) : permG R p i = Gn.perm R (p i) := rfl
public def mapG (f : R →+* S) : GLs n R →* GLs n S :=
  MonoidHom.piMap fun _ => Gn.map f
lemma mapG_apply (f : R →+* S) (g : GLs n R) (i : ι) :
    mapG f g i = Gn.map f (g i) := rfl
public def diagG (u : Cell n → Rˣ) : GLs n R :=
  fun i => Gn.diag (slot u i)
public def trG (g : GLs n R) : GLs n R :=
  fun i => Gn.tinv ((g i)⁻¹)
lemma trG_val (g : GLs n R) (i : ι) : (trG g i).val = (g i).valᵀ := rfl
public def subgroups (H : ∀ i, Subgroup (Gn (n i) R)) : Subgroup (GLs n R) :=
  (Subgroup.pi Set.univ H).copy {g | ∀ i, g i ∈ H i} (by ext; simp [Subgroup.mem_pi])
section
variable {α : Type} [LinearOrder α]
public def Par (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => par R (slot w i)
public def Levi (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => levi R (slot w i)
variable {w : Cell n → α} {g : GLs n R}
lemma Levi_le_Par : Levi R w ≤ Par R w := fun _ h i => (h i).1
lemma diagG_mem_Levi (u : Cell n → Rˣ) : diagG u ∈ Levi R w :=
  fun _ => diag_mem_levi _
lemma trG_mem_Levi (hg : g ∈ Levi R w) : trG g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => mem_levi.mp (hg i) h.symm
lemma mapG_mem_Par (hg : g ∈ Par R w) (f : R →+* S) :
    mapG f g ∈ Par S w := fun i => map_mem_par (hg i) f
lemma mapG_mem_Levi (hg : g ∈ Levi R w) (f : R →+* S) :
    mapG f g ∈ Levi S w := fun i => map_mem_levi (hg i) f
lemma mem_Levi_of_mapG (f : R →+* S) (hf : Function.Injective f)
    (hg : mapG f g ∈ Levi S w) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => hf ((mem_levi.mp (hg i) h).trans (map_zero f).symm)
end
variable [Fintype ι]
public def wt {A : Type} [AddCommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∑ i, w ⟨i, j i⟩
lemma wt_perm {A : Type} [AddCommMonoid A] (w : Cell n → A) (p : Perms n) (j : Tup n) :
    wt (w ∘ permCell p) j = wt w (permTup p j) := rfl
public def wtProd {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) : A :=
  ∏ i, w ⟨i, j i⟩
omit [Fintype ι] in
public def count (j : Tup n) (a : Cell n) : ℕ := if a.snd = j a.fst then 1 else 0
omit [Fintype ι] in
public def mark (j : Tup n) : Weight n := fun a => (count j a : ℚ)
lemma wtProd_count {A : Type} [CommMonoid A] (w : Cell n → A) (j : Tup n) :
    wtProd w j = ∏ a, w a ^ count j a := by
  simp [wtProd, Fintype.prod_sigma, count, pow_ite]
lemma dotProduct_mark (w : Weight n) (j : Tup n) :
    w ⬝ᵥ mark j = wt w j := by
  simp [dotProduct, wt, Fintype.sum_sigma, mark, count]
public def character (w : Cell n → ℕ) (g : GLs n R) : R :=
  ∏ i, charOne (slot w i) (g i).val
section
variable {w : Cell n → ℕ} {g : GLs n R}
lemma character_mul (hg : g ∈ Levi R w) (h : GLs n R) :
    character w (g * h) = character w g * character w h := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => charOne_mul (hg i) _
lemma character_one (w : Cell n → ℕ) : character w (1 : GLs n R) = 1 := by
  simp [character, charOne_one]
lemma character_isUnit (hg : g ∈ Levi R w) : IsUnit (character w g) := by
  rw [isUnit_iff_exists_inv]
  exact ⟨_, by rw [← character_mul hg g⁻¹, mul_inv_cancel, character_one]⟩
lemma map_character (f : R →+* S) (w : Cell n → ℕ) (g : GLs n R) :
    f (character w g) = character w (mapG f g) := by
  simp only [character, map_prod, map_charOne]
  rfl
lemma character_trG (w : Cell n → ℕ) (g : GLs n R) :
    character w (trG g) = character w g := by
  simp [character, trG_val, charOne_transpose]
lemma character_diagG (w : Cell n → ℕ) (u : Cell n → Rˣ) :
    character w (diagG u) = ∏ a, (u a).val ^ w a := by
  simp only [character, diagG, charOne_diag, Fintype.prod_sigma]
  rfl
end
public def kron (g : GLs n R) : Matrix (Tup n) (Tup n) R := piKronecker (mats g)
lemma kron_apply (g : GLs n R) (j k : Tup n) :
    kron g j k = ∏ i, g i (j i) (k i) := rfl
lemma kron_trG (g : GLs n R) : kron (trG g) = (kron g)ᵀ := rfl
lemma kron_mapG (f : R →+* S) (g : GLs n R) :
    kron (mapG f g) = (kron g).map f :=
  piKronecker_map (mats g) f
lemma kron_Par_ne {A : Type} [LinearOrder A] {w : Cell n → A} {g : GLs n R}
    (hg : g ∈ Par R w) {j k : Tup n} (h : kron g j k ≠ 0) (i : ι) :
    w ⟨i, j i⟩ ≤ w ⟨i, k i⟩ :=
  le_of_not_gt fun hn => h (Finset.prod_eq_zero (Finset.mem_univ i) (mem_par.mp (hg i) hn))
lemma wt_le_Par {w : Weight n} {g : GLs n R} (hg : g ∈ Par R w)
    {j k : Tup n} (h : kron g j k ≠ 0) :
    wt w j ≤ wt w k := Finset.sum_le_sum fun i _ => kron_Par_ne hg h i
lemma kron_diagG (u : Cell n → Rˣ) :
    kron (diagG u) = diagonal (wtProd (fun a => (u a).val)) :=
  piKronecker_diagonal (slot (fun a => (u a).val))
lemma kron_one : kron (1 : GLs n R) = 1 := piKronecker_one
section
variable [DecidableEq ι]
lemma kron_mul (g h : GLs n R) : kron (g * h) = kron g * kron h :=
  piKronecker_mul (mats g) (mats h)
public def act (x : Tup n → R) (g : GLs n R) : Tup n → R :=
  x ᵥ* kron g
lemma act_apply (x : Tup n → R) (g : GLs n R) (k : Tup n) :
    act x g k = ∑ j, x j * kron g j k := rfl
lemma act_one (x : Tup n → R) : act x 1 = x := by simp [act, kron_one]
lemma act_mul (x : Tup n → R) (g h : GLs n R) :
    act x (g * h) = act (act x g) h := by rw [act, act, act, kron_mul, vecMul_vecMul]
lemma act_ne {x : Tup n → R} (hx : x ≠ 0) (g : GLs n R) : act x g ≠ 0 := by
  intro hn
  apply hx
  rw [← act_one x, ← mul_inv_cancel g, act_mul, hn, act, zero_vecMul]
lemma comp_act (f : R →+* S) (x : Tup n → R) (g : GLs n R) :
    f ∘ act x g = act (f ∘ x) (mapG f g) := by
  funext j
  simp only [Function.comp_apply, act, kron_mapG, RingHom.map_vecMul]
lemma act_diagG (x : Tup n → R) (u : Cell n → Rˣ) (j : Tup n) :
    act x (diagG u) j = x j * wtProd (fun a => (u a).val) j := by
  rw [act, kron_diagG, vecMul_diagonal]
lemma act_smul (c : R) (x : Tup n → R) (g : GLs n R) :
    act (c • x) g = c • act x g := smul_vecMul ..
lemma act_permG (x : Tup n → R) (p : Perms n) (k : Tup n) :
    act x (permG R p) k = x (permTup p k) := by
  rw [act_apply]
  have (j : Tup n) : kron (permG R p) j k = if j = permTup p k then 1 else 0 := by
    simp only [kron_apply, permG_apply, Gn.perm_apply, Fintype.prod_ite_zero,
      Finset.prod_const_one, funext_iff]
    rfl
  simp [this]
lemma lower_act_Par {w : Weight n} {x : Tup n → R} {r : ℚ} {g : GLs n R}
    (hg : g ∈ Par R w)
    (h : ∀ j, x j ≠ 0 → r ≤ wt w j)
    (k : Tup n) (hne : act x g k ≠ 0) : r ≤ wt w k := by
  rw [act_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h j (left_ne_zero_of_mul hj)).trans (wt_le_Par hg (right_ne_zero_of_mul hj))
end
section
variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
variable (e : ∀ i, Basis (Fin (n i)) K (E i))
public def coords (t : MultilinearMap K E K) (j : Tup n) : K :=
  t fun i => e i (j i)
lemma coords_ne {t : MultilinearMap K E K} (ht : t ≠ 0) : coords e t ≠ 0 :=
  fun h => ht (Basis.ext_multilinear e (fun j => congrFun h j))
lemma act_coords [DecidableEq ι] (t : MultilinearMap K E K)
    (b : ∀ i, Basis (Fin (n i)) K (E i)) :
    act (coords e t) (fun i => changeMatrix (e i) (b i)) = coords b t := by
  funext k
  symm
  have h := t.map_sum (fun i j => (e i).repr (b i (k i)) j • e i j)
  simp only [Basis.sum_repr, MultilinearMap.map_smul_univ, smul_eq_mul] at h
  rw [coords, h, act_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end
open OAI.NumberTheory.Transcendence.TPower hiding slot
section
variable {J A : Type} [CommMonoid A]
public def monos (m : ℕ) (x : J → A) : (Fin m → J) → A :=
  piKVec (fun _ => x)
lemma monos_apply (m : ℕ) (x : J → A) (w : Fin m → J) :
    monos m x w = ∏ l, x (w l) := rfl
lemma monos_vecMul [Fintype J] (m : ℕ) (x : J → R) (B : Matrix J J R) :
    monos m (x ᵥ* B) = monos m x ᵥ* tmat (Fin m) B :=
  (piKronecker_vecMul (fun _ => x) (fun _ => B)).symm
lemma monos_smul (m : ℕ) (c : R) (x : J → R) :
    monos m (c • x) = c ^ m • monos m x := by
  simpa only [monos, Fintype.card_fin] using piKVec_smul_const c (fun _ : Fin m => x)
end
public abbrev Word (n : ι → ℕ) (m : ℕ) := Fin m → Tup n
variable {m : ℕ}
public def counts (w : Word n m) (a : Cell n) : ℕ :=
  ∑ l, count (w l) a
omit [Fintype ι] in
lemma counts_sum (w : Word n m) (i : ι) : ∑ j, counts w ⟨i, j⟩ = m := by
  unfold counts
  rw [Finset.sum_comm]
  simp [count]
omit [Fintype ι] in
lemma counts_cast (w : Word n m) :
    (fun a => (counts w a : ℚ)) = ∑ l, mark (w l) := by
  funext a
  rw [counts, Nat.cast_sum, Finset.sum_apply]
  rfl
lemma monos_wtProd {A : Type} [CommMonoid A] (d : Cell n → A) (w : Word n m) :
    monos m (wtProd d) w = ∏ a, d a ^ counts w a := by
  simp only [monos_apply, wtProd_count, counts]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
lemma tmat_kron_diagG (d : Cell n → Rˣ) (m : ℕ) :
    tmat (Fin m) (kron (diagG d)) = diagonal (fun w => ∏ a, (d a).val ^ counts w a) := by
  rw [kron_diagG, tmat_diagonal]
  exact congrArg diagonal (funext (monos_wtProd _))
lemma monos_act [DecidableEq ι] (m : ℕ) (x : Tup n → R) (g : GLs n R) :
    monos m (act x g) = monos m x ᵥ* tmat (Fin m) (kron g) :=
  monos_vecMul ..
section
variable {v : Weight n} {g g' : GLs n R}
lemma kron_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {j k : Tup n} (hle : wt v k ≤ wt v j) :
    kron g j k = kron g' j k := by
  by_cases h : ∀ i, v ⟨i, j i⟩ ≤ v ⟨i, k i⟩
  · have eqs := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => h i) hle)
    exact Finset.prod_congr rfl fun i hi => he i _ _ (eqs i hi)
  · have aux {g} (hg : g ∈ Par R v) : kron g j k = 0 :=
      by_contra fun hn => h (kron_Par_ne hg hn)
    rw [aux hg, aux hg']
variable [DecidableEq ι] {x : Tup n → R}
lemma act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {k : Tup n} (hle : ∀ j, x j ≠ 0 → wt v k ≤ wt v j) :
    act x g k = act x g' k := by
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j = 0
  · simp [h]
  rw [kron_congr_blocks hg hg' he (hle j h)]
lemma monos_act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    (hle : ∀ j, x j ≠ 0 → v ⬝ᵥ v ≤ wt v j)
    {w : Word n m} (hw : ∀ a, (counts w a : ℚ) = m * v a) :
    monos m (act x g) w = monos m (act x g') w := by
  by_cases h : ∀ l, v ⬝ᵥ v ≤ wt v (w l)
  · have hc : ∑ l, mark (w l) = (m : ℚ) • v :=
      (counts_cast w).symm.trans (funext hw)
    have eq : ∑ _l : Fin m, v ⬝ᵥ v = ∑ l, wt v (w l) := by
      simp [← dotProduct_mark, ← dotProduct_sum, hc, dotProduct_smul]
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp eq
    exact Finset.prod_congr rfl fun l hl => act_congr_blocks hg hg' he fun j hj =>
      (eqs l hl).ge.trans (hle j hj)
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have aux {g} (hg : g ∈ Par R v) : monos m (act x g) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by_contra fun hn =>
        hl (lower_act_Par hg hle (w l) hn))
    rw [aux hg, aux hg']
end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.StatePolytope
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Module Filter Topology
open scoped RealInnerProductSpace
public theorem positive_retraction {I : Type} [Finite I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (x i) := by
  let b := Free.chooseBasis ℚ ℝ
  choose s hs using fun j =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b j)
  let f (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ fun j => s j n
  have lim (y : ℝ) : Tendsto (fun n => (f n y : ℝ)) atTop (𝓝 y) := by
    nth_rw 2 [← b.linearCombination_repr y]
    simp only [f, Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum,
      smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hs j).2.2
  have pos (y : ℝ) (hy : 0 < y) : ∀ᶠ n in atTop, 0 < f n y := by
    simpa using (lim y).eventually (lt_mem_nhds hy)
  have nn : ∀ᶠ n in atTop, ∀ i, 0 ≤ f n (x i) := by
    rw [eventually_all]
    intro i
    rcases (hx i).eq_or_lt with h|h
    · simp [← h]
    exact (pos _ h).mono fun _ h' => h'.le
  obtain ⟨n, hn, h⟩ := ((pos 1 one_pos).and nn).exists
  exact ⟨(f n 1)⁻¹ • f n, inv_mul_cancel₀ hn.ne', fun i =>
    mul_nonneg (inv_nonneg.mpr hn.le) (h i)⟩
section
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
lemma nearest_real (v : I → J → ℝ) :
    ∃ y : J → ℝ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  classical
  let u (i : I) : EuclideanSpace ℝ J := WithLp.toLp 2 (v i)
  have sub := subset_convexHull ℝ (Set.range u)
  have conv := convex_convexHull ℝ (Set.range u)
  obtain ⟨x, hx, h⟩ := exists_norm_eq_iInf_of_complete_convex
    ((Set.range_nonempty u).mono sub)
    ((Set.finite_range u).isCompact_convexHull ℝ).isComplete conv 0
  refine ⟨x.ofLp, fun i => ?_, ?_⟩
  · have hi := (norm_eq_iInf_iff_real_inner_le_zero conv hx).mp h (u i) (sub ⟨i, rfl⟩)
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg,
      ← real_inner_comm x (u i)] at hi
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    exact hi
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, nn, total, e⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at e
  refine ⟨fun i => if i ∈ s then w i else 0,
    fun i => by by_cases hi : i ∈ s <;> simp [hi, nn], ?_, ?_⟩
  · simp [total]
  · rw [← e]
    simp [ite_smul, u]
public theorem nearest_rat (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  let u (i : I) (j : J) : ℝ := v i j
  obtain ⟨x, hx, w, nn, total, e⟩ := nearest_real u
  obtain ⟨f, f1, pos⟩ := positive_retraction
    (Sum.elim w (fun i => x ⬝ᵥ u i - x ⬝ᵥ x))
    (fun i => by cases i with | inl i => exact nn i | inr i => exact sub_nonneg.mpr (hx i))
  have mul (a : ℝ) (q : ℚ) : f (a * q) = f a * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  let y := f ∘ x
  have ftotal : ∑ i, f (w i) = 1 := by rw [← map_sum, total, f1]
  have fy : ∑ i, f (w i) • v i = y := by
    funext j
    simp [y, ← e, u, mul, Finset.sum_apply]
  refine ⟨y, ?_, f ∘ w, fun i => pos (.inl i), ftotal, fy⟩
  have dot (i : I) : y ⬝ᵥ v i = f (x ⬝ᵥ u i) := by simp [y, u, dotProduct, mul]
  have hxs : ∑ i, w i * (x ⬝ᵥ x) = ∑ i, w i * (x ⬝ᵥ u i) := by
    rw [← Finset.sum_mul, total, one_mul]
    simpa [dotProduct_sum, dotProduct_smul] using congrArg (x ⬝ᵥ ·) e.symm
  have each := (Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (hx i) (nn i))).mp hxs
  have yy : y ⬝ᵥ y = f (x ⬝ᵥ x) := calc
    _ = ∑ i, f (w i) * (y ⬝ᵥ v i) := by
      simpa [dotProduct_sum, dotProduct_smul] using congrArg (y ⬝ᵥ ·) fy.symm
    _ = ∑ i, f (w i) * f (x ⬝ᵥ x) := Finset.sum_congr rfl fun i hi => by
      by_cases wi : w i = 0
      · simp [wi]
      rw [dot, mul_left_cancel₀ wi (each i hi)]
    _ = _ := by rw [← Finset.sum_mul, ftotal, one_mul]
  intro i
  rw [yy, dot, ← sub_nonneg, ← map_sub]
  exact pos (.inr i)
end
section
lemma integer_multiple {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℤ, ∀ i, (c i : ℚ) = m * x i := by
  classical
  let d i := (x i).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun _ _ => Rat.den_pos _),
    (fun i => ((Finset.univ.erase i).prod d : ℕ) * (x i).num), fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num,
    ← Finset.prod_erase_mul _ d (Finset.mem_univ i), Nat.cast_mul, mul_assoc]
lemma natural_multiple {I : Type} [Fintype I] {x : I → ℚ} (hx : ∀ i, 0 ≤ x i) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℕ, ∀ i, (c i : ℚ) = m * x i := by
  obtain ⟨m, hm, c, e⟩ := integer_multiple x
  refine ⟨m, hm, fun i => (c i).toNat, fun i => ?_⟩
  have nn : 0 ≤ (c i : ℚ) := (e i).symm ▸ mul_nonneg (by positivity) (hx i)
  rw [← e i]
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ c i by exact_mod_cast nn)
lemma nearest_uniform {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ a : Fin m → I, ∑ l, v (a l) = (m : ℚ) • y := by
  obtain ⟨y, hy, w, nn, total, e⟩ := nearest_rat v
  obtain ⟨m, hm, c, hc⟩ := natural_multiple nn
  have h : ∑ i, (c i : ℚ) = m := by simp [hc, ← Finset.mul_sum, total]
  have hm' : ∑ i, c i = m := by exact_mod_cast h
  let f : (Σ i, Fin (c i)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm'])
  refine ⟨y, hy, m, hm, fun l => (f.symm l).fst, ?_⟩
  rw [← f.sum_comp, Fintype.sum_sigma, ← e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← hc i, Nat.cast_smul_eq_nsmul]
  simp
variable {ι : Type} {n : ι → ℕ}
public structure Scale (w : Weight n) (m : ℕ) (c : Cell n → ℕ) : Prop where
  pos : 0 < m
  cast : ∀ a, (c a : ℚ) = m * w a
namespace Scale
variable {w : Weight n} {m : ℕ} {c : Cell n → ℕ} (h : Scale w m c)
include h
lemma le_iff {a b} : c a ≤ c b ↔ w a ≤ w b := by
  rw [← Nat.cast_le (α := ℚ), h.cast, h.cast,
    mul_le_mul_iff_right₀ (by exact_mod_cast h.pos)]
lemma eq_iff {a b} : c a = c b ↔ w a = w b := by
  rw [le_antisymm_iff, h.le_iff, h.le_iff, ← le_antisymm_iff]
lemma increasing (hw : Increasing w) : Increasing c :=
  fun i _ _ h' => h.le_iff.mpr (hw i h')
lemma mul_swap {m' : ℕ} {c' : Cell n → ℕ} (h' : Scale w m' c') (a : Cell n) :
    m' * c a = m * c' a := by
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, Nat.cast_mul, h.cast, h'.cast,
    mul_left_comm]
lemma levi_to_weight {R : Type} [CommRing R] {g : GLs n R}
    (hg : g ∈ Levi R c) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ ne => mem_levi.mp (hg i) (h.eq_iff.not.mpr ne)
end Scale
public def Centered (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∃ m, ∃ a : Word n m, (∀ l, a l ∈ s) ∧ Scale w m (counts a)
variable [Fintype ι]
public def score (w : Weight n) : ℚ := w ⬝ᵥ w
lemma score_perm (w : Weight n) (p : Perms n) :
    score (w ∘ permCell p) = score w :=
  Equiv.sum_comp (permCell p) fun a => w a * w a
public def Feasible (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∀ j ∈ s, score w ≤ wt w j
variable {s : Set (Tup n)} {v w : Weight n}
lemma best_weight (hs : s.Nonempty) : ∃ w, Feasible s w ∧ Centered s w := by
  classical
  have : Nonempty s := hs.to_subtype
  obtain ⟨w, hw, m, hm, a, ha⟩ := nearest_uniform fun j : s => mark j.val
  let b : Word n m := fun l => a l
  exact ⟨w, fun j hj => (hw ⟨j, hj⟩).trans_eq (dotProduct_mark w j),
    m, b, fun l => (a l).prop, hm, congrFun ((counts_cast b).trans ha)⟩
lemma Feasible.le_dotProduct (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ v ⬝ᵥ w := by
  obtain ⟨m, a, ha, h⟩ := hw
  have he : ∑ l, mark (a l) = (m : ℚ) • w :=
    (counts_cast a).symm.trans (funext h.cast)
  have := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hv (a l) (ha l))
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℚ) by exact_mod_cast h.pos)
  simpa [← dotProduct_mark, ← dotProduct_sum, he, dotProduct_smul] using this
lemma Feasible.eq_centered (hv : Feasible s v) (hw : Centered s w)
    (h : score w ≤ score v) : v = w := by
  have h' := hv.le_dotProduct hw
  unfold score at h h'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v]
  linarith
lemma Feasible.le_centered (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ score w := by
  by_contra! hn
  exact hn.ne' (congrArg score (hv.eq_centered hw hn.le))
lemma Feasible.centered (hw : Feasible s w) (hs : s.Nonempty)
    (h : ∀ v, Feasible s v → score v ≤ score w) : Centered s w := by
  obtain ⟨v, hv, hc⟩ := best_weight hs
  exact (hw.eq_centered hc (h v hv)).symm ▸ hc
lemma exists_max_feasible (S : Set (Set (Tup n))) (hS : S.Nonempty)
    (hne : ∀ s ∈ S, Set.Nonempty s) :
    ∃ s ∈ S, ∃ w, Feasible s w ∧
      ∀ t ∈ S, ∀ v, Feasible t v → score v ≤ score w := by
  have : Nonempty S := hS.to_subtype
  choose b f c using fun s : S => best_weight (hne s.val s.prop)
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s => score (b s))
  exact ⟨s, s.prop, b s, f s, fun t ht _ h => (h.le_centered (c ⟨t, ht⟩)).trans (hs _)⟩
variable {R S : Type} [CommRing R] [CommRing S] {x : Tup n → R}
open Function (support)
lemma Feasible.comp (h : Feasible (support x) w) (f : R →+* S) :
    Feasible (support (f ∘ x)) w :=
  fun j hj => h j (fun h0 => hj ((congrArg f h0).trans (map_zero f)))
lemma Feasible.of_comp (f : R →+* S) (hf : Function.Injective f)
    (h : Feasible (support (f ∘ x)) w) : Feasible (support x) w :=
  fun j hj => h j (fun h0 => hj (hf (h0.trans (map_zero f).symm)))
variable [DecidableEq ι]
lemma Feasible.act_Par (h : Feasible (support x) w)
    {g : GLs n R} (hg : g ∈ Par R w) :
    Feasible (support (act x g)) w :=
  lower_act_Par hg h
lemma Feasible.permute (h : Feasible (support x) w) (p : Perms n) :
    Feasible (support (act x (permG R p))) (w ∘ permCell p) := by
  intro j hj
  rw [score_perm, wt_perm]
  apply h
  change x _ ≠ 0
  rwa [← act_permG x]
end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.OptimalWeight
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open OAI.LinearAlgebra.GeneralLinear Matrix
open Function (support)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K L : Type} [Field K] [Field L]
public def Bound (x : Tup n → K) (r : ℚ) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L) (g : GLs n L) (w : Weight n),
    Feasible (support (act (f ∘ x) g)) w → score w ≤ r
public structure Optimal (x : Tup n → K) (w : Weight n) : Prop where
  ne : x ≠ 0
  feasible : Feasible (support x) w
  bound : Bound x (score w)
variable {x : Tup n → K} {w : Weight n}
lemma Bound.comp {r : ℚ} (h : Bound x r) (f : K →+* L) :
    Bound (f ∘ x) r :=
  fun _ _ f' => h _ (f'.comp f)
lemma Bound.after_act {r : ℚ} (h : Bound x r) (g : GLs n K) :
    Bound (act x g) r := by
  intro L _ f g' w hw
  rw [comp_act, ← act_mul] at hw
  exact h _ _ _ _ hw
omit [Fintype ι] [DecidableEq ι] in
lemma comp_ne (hx : x ≠ 0) (f : K →+* L) : f ∘ x ≠ 0 :=
  fun h => hx (funext fun j => (map_eq_zero f).mp (congrFun h j))
namespace Optimal
public lemma comp (h : Optimal x w) (f : K →+* L) :
    Optimal (f ∘ x) w :=
  ⟨comp_ne h.ne f, h.feasible.comp f, h.bound.comp f⟩
public lemma act_Par (h : Optimal x w) {g : GLs n K} (hg : g ∈ Par K w) :
    Optimal (act x g) w :=
  ⟨act_ne h.ne _, h.feasible.act_Par hg, h.bound.after_act _⟩
public lemma centered (h : Optimal x w) : Centered (support x) w := by
  apply h.feasible.centered (Function.support_nonempty_iff.mpr h.ne)
  intro v hv
  apply h.bound _ (RingHom.id K) 1
  rw [act_one]
  exact hv
lemma permute (h : Optimal x w) (p : Perms n) :
    Optimal (act x (permG K p)) (w ∘ permCell p) :=
  ⟨act_ne h.ne _, h.feasible.permute p,
    by rw [score_perm]; exact h.bound.after_act _⟩
end Optimal
omit [Fintype ι] [DecidableEq ι] in
lemma flag_decomp (hw : Increasing w) (g : GLs n K) :
    ∃ a : GLs n K, (∀ i, a i ∈ Gn.N _ K) ∧
      ∃ p, ∃ b ∈ Par K w, g = a * permG K p * b := by
  choose a ha p b hb e using fun i => flag_normal_form (hw i) (g i)
  exact ⟨a, ha, p, b, hb, funext e⟩
lemma undo_Par {g b : GLs n K} (hb : b ∈ Par K w)
    (h : Feasible (support (act x (g * b))) w) :
    Feasible (support (act x g)) w := by
  have := h.act_Par ((Par K w).inv_mem hb)
  rwa [← act_mul, mul_inv_cancel_right] at this
public lemma Optimal.unique (h : Optimal x w) (hw : Increasing w) {g : GLs n K}
    (h' : Feasible (support (act x g)) w) : g ∈ Par K w := by
  obtain ⟨a, ha, p, b, hb, rfl⟩ := flag_decomp hw g
  have hpa : a ∈ Par K w := fun i => N_le_par (hw i) (ha i)
  have hop := (h.act_Par hpa).permute p
  rw [← act_mul] at hop
  have he := (undo_Par hb h').eq_centered hop.centered (score_perm w p).le
  refine (Par K w).mul_mem ((Par K w).mul_mem hpa ?_) hb
  refine fun i => mem_par.mpr fun j k hjk => ?_
  rw [permG_apply, Gn.perm_apply, if_neg]
  rintro rfl
  exact hjk.ne (congrFun he ⟨i, k⟩)
lemma optimal_sum {I : Type} [Fintype I] [Nonempty I]
    (hw : Increasing w) (a : I → GLs n K)
    (ha : ∀ j, Optimal (act x (a j)) w) {g : GLs n K}
    (he : ∀ i, (g i).val = ∑ j, (a j i).val) :
    Optimal (act x g) w := by
  inhabit I
  have rel (j : I) : (a default)⁻¹ * a j ∈ Par K w := by
    apply (ha default).unique hw
    rw [← act_mul, mul_inv_cancel_left]
    exact (ha j).feasible
  rw [← mul_inv_cancel_left (a default) g, act_mul]
  apply (ha default).act_Par
  refine fun i => mem_par.mpr fun k l hkl => ?_
  rw [Pi.mul_apply, Units.val_mul, he, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => mem_par.mp (rel j i) hkl
lemma comp_act_alg {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (g : GLs n R) :
    f.toRingHom ∘ act (algebraMap K R ∘ x) g =
    act (algebraMap K S ∘ x) (mapG f.toRingHom g) := by
  have : f.toRingHom ∘ (algebraMap K R ∘ x) = algebraMap K S ∘ x :=
    funext fun _ => f.commutes _
  rw [comp_act, this]
omit [DecidableEq ι] in
lemma finite_model [Algebra K L] (g : GLs n L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∃ a : GLs n A, mapG A.val.toRingHom a = g := by
  let entries (g : GLs n L) (t : Σ i, Fin (n i) × Fin (n i)) := g t.1 t.2.1 t.2.2
  let A := Algebra.adjoin K (Set.range (entries g) ∪ Set.range (entries g⁻¹))
  refine ⟨A, A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩), ?_⟩
  choose a ha using fun i =>
    (mem_range_gn_map A.val.toRingHom Subtype.val_injective (g i)).mpr
      ⟨fun j k => ⟨⟨_, Algebra.subset_adjoin (.inl ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩,
       fun j k => ⟨⟨_, Algebra.subset_adjoin (.inr ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩⟩
  exact ⟨a, funext ha⟩
lemma finite_witness (f : K →+* L) (g : GLs n L)
    (h : Feasible (support (act (f ∘ x) g)) w) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let := f.toAlgebra
  obtain ⟨A, hA, a, rfl⟩ := finite_model (K := K) g
  have ha : Feasible (support (act (algebraMap K A ∘ x) a)) w := by
    apply Feasible.of_comp A.val.toRingHom Subtype.val_injective
    rw [comp_act_alg]
    exact h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ K M
  refine ⟨A ⧸ M, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K _, mapG q.toRingHom a, ?_⟩
  rw [← comp_act_alg]
  exact ha.comp _
lemma exists_bound_witness (hx : x ≠ 0) :
    ∃ w : Weight n, Increasing w ∧ Bound x (score w) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let S : Set (Set (Tup n)) :=
    {s | ∃ (L : Type) (_ : Field L) (f : K →+* L) (g : GLs n L), support (act (f ∘ x) g) = s}
  obtain ⟨_, ⟨L, _, f, g, rfl⟩, w, hw, hmax⟩ := exists_max_feasible S
    ⟨_, K, inferInstance, RingHom.id K, 1, rfl⟩ (by
      rintro _ ⟨L, _, f, g, rfl⟩
      exact Function.support_nonempty_iff.mpr (act_ne (comp_ne hx f) g))
  let p : Perms n := fun i => Tuple.sort (slot w i)
  have hop := hw.permute p
  rw [← act_mul] at hop
  refine ⟨w ∘ permCell p, fun i => Tuple.monotone_sort (slot w i), ?_,
    finite_witness f _ hop⟩
  rw [score_perm]
  exact fun L' _ f' g' => hmax _ ⟨L', _, f', g', rfl⟩
variable [CharZero K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
lemma descent_sum (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    {m : ℕ} {a : Gn m E} (ha : a ∈ Gn.N m E) (p : Equiv.Perm (Fin m)) :
    ∃ g : Gn m K, (Gn.map (algebraMap K L) g).val =
      ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom (a * Gn.perm E p)).val := by
  let B := a.val.map (Algebra.trace K E)
  rw [Gn.mem_N] at ha
  have ht : B.BlockTriangular id := by
    intro i j (h : j < i)
    simp [B, ha h.le, Matrix.one_apply_ne h.ne']
  have hu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular ht, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    rw [show B i i = Algebra.trace K E (a i i) from rfl, ha le_rfl, Matrix.one_apply_eq,
      ← map_one (algebraMap K E), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let b := hu.unit
  have e : (Gn.map (algebraMap K L) b).val = ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom a).val := by
    ext i j
    rw [Matrix.sum_apply]
    exact trace_eq_sum_embeddings L (x := a i j)
  exact ⟨b * Gn.perm K p, by simp only [map_mul, Gn.map_perm, Units.val_mul, e, Matrix.sum_mul]⟩
lemma descent_optimal (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (hx : x ≠ 0) (hw : Increasing w) (hb : Bound x (score w))
    (g : GLs n E)
    (h : Feasible (support (act (algebraMap K E ∘ x) g)) w) :
    ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨a, ha, p, b, hbp, rfl⟩ := flag_decomp hw g
  let c := a * permG E p
  have hc : Optimal (act (algebraMap K E ∘ x) c) w :=
    ⟨act_ne (comp_ne hx _) _, undo_Par hbp h, (hb.comp _).after_act _⟩
  have conjugate (σ : E →ₐ[K] L) :
      Optimal (act (algebraMap K L ∘ x) (mapG σ.toRingHom c)) w := by
    rw [← comp_act_alg]
    exact hc.comp _
  choose g hg using fun i => descent_sum (K := K) L (ha i) (p i)
  refine ⟨g, act_ne hx _, ?_, hb.after_act _⟩
  apply Feasible.of_comp (algebraMap K L) (algebraMap K L).injective
  rw [comp_act]
  have : Nonempty (E →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  exact (optimal_sum hw _ conjugate hg).feasible
public theorem exists_optimal (hx : x ≠ 0) :
    ∃ w, Increasing w ∧ ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨w, hw, hb, E, _, _, _, g, hg⟩ := exists_bound_witness hx
  exact ⟨w, hw, descent_optimal (AlgebraicClosure K) hx hw hb g hg⟩
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.Separation
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open Matrix OAI.NumberTheory.Transcendence.TPower
variable {K R I : Type} [Field K] [CommRing R]
lemma valuation_center {A : Type} [CommRing A] (f : A →+* R)
    (hf : Function.Injective f) (p : Ideal A) [p.IsPrime] :
    ∃ (L : Type) (_ : Field L) (φ : R →+* L) (O : ValuationSubring L),
      (∀ x, φ (f x) ∈ O) ∧ ∀ x ∈ p, O.valuation (φ (f x)) < 1 := by
  obtain ⟨q, -, _, hle⟩ := p.exists_ideal_comap_le_prime (f := f) ⊥ (by
    intro x (h : f x = 0)
    rw [(map_eq_zero_iff f hf).mp h]; exact p.zero_mem)
  let φ := algebraMap R q.ResidueField
  have hu (x : p.primeCompl) : IsUnit ((φ.comp f) x.val) :=
    isUnit_iff_ne_zero.mpr fun h =>
      x.prop (hle (show f x.val ∈ q from Ideal.algebraMap_residueField_eq_zero.mp h))
  let B := Localization.AtPrime p
  let g : B →+* q.ResidueField := IsLocalization.lift hu
  obtain ⟨O, h, hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  have eq (x : A) : g (algebraMap A B x) = φ (f x) := IsLocalization.lift_eq hu x
  refine ⟨_, _, φ, O, fun x => by rw [← eq]; exact h _, ?_⟩
  intro x hx
  rw [← eq]
  have hx' := (IsLocalization.AtPrime.to_map_mem_maximal_iff B p x).mpr hx
  apply (O.valuation_lt_one_iff ⟨_, h _⟩).mp
  exact fun u => hx' (hlocal.1 _ u)
section
variable (K) [Algebra K R]
public def NoZeroLimit (y : I → R) : Prop :=
  ∀ (L : Type) [Field L] (φ : R →+* L) (O : ValuationSubring L),
    (∀ x, φ (algebraMap K R x) ∈ O) → ¬ ∀ i, O.valuation (φ (y i)) < 1
public def positiveSpan (y : I → R) : Submodule K R :=
  Submodule.span K {r | ∃ m : ℕ, 0 < m ∧ ∃ w, monos m y w = r}
variable {K}
lemma positiveSpan_mul {y : I → R} {a : R} (ha : a ∈ Algebra.adjoin K (Set.range y)) :
    ∀ b ∈ positiveSpan K y, a * b ∈ positiveSpan K y := by
  let W := positiveSpan K y
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, -, w, rfl⟩ := h
      exact Submodule.subset_span ⟨m + 1, Nat.succ_pos _, Fin.cons i w,
        by simp [monos_apply, Fin.prod_univ_succ]⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ h h' => rw [mul_add]; exact W.add_mem h h'
    | smul _ _ _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  | algebraMap => intro b hb; rw [← Algebra.smul_def]; exact W.smul_mem _ hb
  | add x z _ _ h k => intro b hb; rw [add_mul]; exact W.add_mem (h b hb) (k b hb)
  | mul x z _ _ h k => intro b hb; rw [mul_assoc]; exact h _ (k b hb)
lemma one_mem_positiveSpan {y : I → R} (h : NoZeroLimit K y) :
    1 ∈ positiveSpan K y := by
  by_contra hn
  let A := Algebra.adjoin K (Set.range y)
  let W := positiveSpan K y
  let q : Ideal A :=
    { carrier := {r | r.val ∈ W}
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := fun a _ hb => positiveSpan_mul a.prop _ hb }
  have : 1 ∉ q := hn
  obtain ⟨p, hp, hle⟩ := q.exists_le_maximal (fun eq => this (eq.symm ▸ Submodule.mem_top))
  obtain ⟨L, _, φ, O, mem, lt⟩ := valuation_center A.val.toRingHom Subtype.val_injective p
  refine h L φ O (fun x => mem (algebraMap K A x)) fun i =>
    lt ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ (hle ?_)
  exact (show y i ∈ W from Submodule.subset_span
    ⟨1, one_pos, fun _ => i, by simp [monos_apply]⟩)
end
lemma orthogonal_choice [Fintype I] (V : Submodule ℚ (I → ℚ)) (a : I → ℚ) :
    ∃ b : I → ℚ, a - b ∈ V ∧ ∀ x ∈ V, x ⬝ᵥ b = 0 := by
  let B : LinearMap.BilinForm ℚ (I → ℚ) := dotProductBilin ℚ ℚ
  have h : IsCompl V (B.orthogonal V) := by
    have reflB : B.IsRefl := by
      intro x y h
      exact (dotProduct_comm y x).trans h
    apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint reflB).mpr
    exact Submodule.disjoint_def.mpr fun x hx h' =>
      dotProduct_self_eq_zero.mp (LinearMap.BilinForm.mem_orthogonal_iff.mp h' x hx)
  have : a ∈ V ⊔ B.orthogonal V := by rw [h.sup_eq_top]; trivial
  obtain ⟨x, hx, b, hb, rfl⟩ := Submodule.mem_sup.mp this
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hb
  exact ⟨b, by simpa, hb⟩
variable [CharZero K] {G : Type} [Monoid G]
public def shift (g : G) : (G → K) →ₗ[ℚ] (G → K) :=
  LinearMap.funLeft ℚ K (· * g)
public structure Good (W : Submodule ℚ (G → K)) : Prop where
  avoids : 1 ∉ W
  stable : ∀ g, ∀ f ∈ W, shift g f ∈ W
lemma enlarge [Fintype I] (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (L : (I → ℚ) →ₗ[ℚ] (G → K))
    (equiv : ∀ g x, shift g (L x) = L (A g *ᵥ x))
    (vanish : ∀ x, (∀ g, A g *ᵥ x = x) → L x = 0)
    {W : Submodule ℚ (G → K)} (h : Good W) :
    Good (W ⊔ LinearMap.range L) where
  stable := by
    intro g f hf
    obtain ⟨u, hu, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add, equiv]
    exact Submodule.mem_sup.mpr ⟨_, h.stable g u hu, _, ⟨_, rfl⟩, rfl⟩
  avoids := by
    intro hn
    obtain ⟨f, hf, _, ⟨a, rfl⟩, he⟩ := Submodule.mem_sup.mp hn
    let V := W.comap L
    obtain ⟨b, hb, orth⟩ := orthogonal_choice V a
    have hb' : 1 - L b ∈ W := by
      rw [← he, add_sub_assoc, ← map_sub]
      exact W.add_mem hf hb
    have fixed (g : G) : A g *ᵥ b = b := by
      have hb'' : 1 - L (A g *ᵥ b) ∈ W := by
        have z := h.stable g _ hb'
        rw [map_sub, equiv] at z
        exact z
      let d := A g *ᵥ b - b
      have hd : d ∈ V := by
        change L (_ - _) ∈ W
        rw [map_sub]
        simpa using W.sub_mem hb' hb''
      obtain ⟨g', hg'⟩ := trans g
      have hd' : d ᵥ* A g ∈ V := by
        rw [← mulVec_transpose, ← hg']
        change L _ ∈ W
        rw [← equiv]
        exact h.stable _ _ hd
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      change d ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, dotProduct_mulVec, orth d hd, orth _ hd', sub_zero]
    rw [vanish b fixed, sub_zero] at hb'
    exact h.avoids hb'
variable [Fintype I]
public def expr (y : G → I → K) (m : ℕ) (c : K) :
    ((Fin m → I) → ℚ) →ₗ[ℚ] (G → K) where
  toFun a g := c * (monos m (y g) ⬝ᵥ (Rat.castHom K ∘ a))
  map_add' a b := by
    have : Rat.castHom K ∘ (a + b) = Rat.castHom K ∘ a + Rat.castHom K ∘ b :=
      funext fun _ => map_add _ _ _
    funext
    simp only [this, Pi.add_apply, dotProduct_add, mul_add]
  map_smul' r a := by
    have : Rat.castHom K ∘ (r • a) = r • (Rat.castHom K ∘ a) :=
      funext fun _ => map_rat_smul _ _ _
    funext
    simp only [this, Pi.smul_apply, RingHom.id_apply, dotProduct_smul, mul_smul_comm]
omit [Monoid G] in
lemma expr_single (y : G → I → K) (m : ℕ) (c : K) [DecidableEq I] (w : Fin m → I) :
    expr y m c (Pi.single w 1) = c • monos m (Function.swap y) w := by
  have : Rat.castHom K ∘ Pi.single w 1 = Pi.single w 1 := by
    funext x
    by_cases h : x = w <;> simp [h]
  funext g
  change c * (_ ⬝ᵥ _) = c * _
  rw [this, dotProduct_single, mul_one, monos_apply, monos_apply, Finset.prod_apply]
lemma expr_shift (y : G → I → K) (A : G → Matrix I I ℚ)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (m : ℕ) (c : K) (h : G) (a : (Fin m → I) → ℚ) :
    shift h (expr y m c a) = expr y m c (tmat (Fin m) (A h) *ᵥ a) := by
  let f := Rat.castHom K
  let B := tmat (Fin m) (A h)
  have : f ∘ (B *ᵥ a) = B.map f *ᵥ (f ∘ a) := funext (f.map_mulVec B a)
  funext g
  change c * (monos m (y (g * h)) ⬝ᵥ _) = c * (_ ⬝ᵥ (f ∘ (B *ᵥ a)))
  rw [hy, monos_vecMul, tmat_map, this, dotProduct_mulVec]
public def absorbable (K : Type) [Field K] [CharZero K] (G : Type) [Monoid G] : Submodule K (G → K) where
  carrier := {x | ∀ (c : K) W, Good W → ∃ V ≥ W, Good V ∧ c • x ∈ V}
  zero_mem' := fun _ W h => ⟨W, le_rfl, h, by simp⟩
  add_mem' hx hy c W h := by
    obtain ⟨V, i, hv, u⟩ := hx c W h
    obtain ⟨U, j, hu, v⟩ := hy c V hv
    exact ⟨U, i.trans j, hu, by rw [smul_add]; exact U.add_mem (j u) v⟩
  smul_mem' r _ hx c W h := by rw [smul_smul]; exact hx _ W h
lemma one_not_absorbable : 1 ∉ absorbable K G := by
  have h : Good (⊥ : Submodule ℚ (G → K)) := ⟨by simp, by simp⟩
  intro hn
  obtain ⟨V, -, hv, u⟩ := hn 1 ⊥ h
  rw [one_smul] at u
  exact hv.avoids u
public theorem exists_invariant (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (y : G → I → K)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (hlim : NoZeroLimit K (Function.swap y)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : (Fin m → I) → ℚ,
      (∀ g, tmat (Fin m) (A g) *ᵥ a = a) ∧
      monos m (y 1) ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  classical
  by_contra! hn
  suffices positiveSpan K (Function.swap y) ≤ absorbable K G from
    one_not_absorbable (this (one_mem_positiveSpan hlim))
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, w, rfl⟩ c W hW
  refine ⟨W ⊔ (expr y m c).range, le_sup_left, ?_,
    Submodule.mem_sup_right ⟨_, expr_single y m c w⟩⟩
  refine enlarge _ ?_ _ (expr_shift y A hy m c) ?_ hW
  · intro g
    obtain ⟨h, e⟩ := trans g
    exact ⟨h, (congrArg _ e).trans (tmat_transpose ..)⟩
  · intro x hx
    funext g
    rw [← one_mul g]
    change shift g (expr y m c x) 1 = 0
    rw [expr_shift y A hy, hx]
    exact mul_eq_zero_of_right c (hn m hm x hx)
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.LeviInvariant
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open OAI.LinearAlgebra.GeneralLinear Matrix
open OAI.NumberTheory.Transcendence.TPower hiding slot
variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}
section Valuation
variable {L : Type} [Field L] (O : ValuationSubring L)
omit [Fintype ι] in
lemma lift_integral (g : GLs n L) (hg : g ∈ Levi L p)
    (hi : ∀ i, g i ∈ glInt _ O) :
    ∃ a ∈ Levi O p, mapG O.subtype a = g := by
  choose a ha using hi
  have h : mapG O.subtype a = g := funext ha
  exact ⟨a, mem_Levi_of_mapG O.subtype Subtype.val_injective (h.symm ▸ hg), h⟩
omit [Fintype ι] in
lemma cartan_Levi (g : GLs n L) (hg : g ∈ Levi L p) :
    ∃ a ∈ Levi O p, ∃ b ∈ Levi O p, ∃ u,
      g = mapG O.subtype a * diagG u * mapG O.subtype b := by
  choose h hh k hk u e using fun i => cartan O (hg i)
  obtain ⟨a, ha, ea⟩ := lift_integral O (p := p) h (fun i => (hh i).1) (fun i => (hh i).2)
  obtain ⟨b, hb, eb⟩ := lift_integral O (p := p) k (fun i => (hk i).1) (fun i => (hk i).2)
  exact ⟨a, ha, b, hb, fun z => u z.1 z.2, by rw [ea, eb]; exact funext e⟩
lemma val_char {a : GLs n O} (ha : a ∈ Levi O p) :
    O.valuation (character p (mapG O.subtype a)) = 1 := by
  rw [← map_character]
  exact (O.valuation_eq_one_iff _).mp (character_isUnit ha)
variable {w : Weight n}
lemma weighted_word {m : ℕ} (hp : Scale w d p)
    {z : Word n m} (hz : Scale w m (counts z)) (c : L) (u : Cell n → Lˣ) :
    (∏ l, (c * wtProd (fun a => (u a).val) (z l))) ^ d =
      (c ^ d * character p (diagG u)) ^ m := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, character_diagG, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm m d, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul', ← pow_mul', hz.mul_swap hp]
variable [DecidableEq ι]
lemma act_integral_small (x : Tup n → L) (hx : ∀ j, O.valuation (x j) < 1)
    (a : GLs n O) (k : Tup n) :
    O.valuation (act x (mapG O.subtype a) k) < 1 := by
  rw [act_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul, kron_mapG, Matrix.map_apply]
  have : O.valuation (O.subtype (kron a j k)) ≤ 1 := (O.valuation_le_one_iff _).mpr (kron a j k).2
  exact lt_of_le_of_lt (mul_le_of_le_one_right' this) (hx j)
lemma diag_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Centered (Function.support (IsLocalRing.residue O ∘ x)) w)
    (u : Cell n → Lˣ) (c : L)
    (hc : O.valuation (c ^ d * character p (diagG u)) = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) (diagG u) j) < 1 := by
  intro hn
  obtain ⟨m, z, hs, hz⟩ := hx
  have lt (l : Fin m) : O.valuation (c * wtProd (fun a => (u a).val) (z l)) < 1 := by
    have e : O.valuation (O.subtype (x (z l))) = 1 :=
      (O.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hs l))
    have := hn (z l)
    rwa [act_diagG, Function.comp_apply, mul_left_comm, map_mul, e, one_mul] at this
  have hlt : O.valuation ((c ^ d * character p (diagG u)) ^ m) < 1 := by
    rw [← weighted_word hp hz, map_pow, map_prod]
    refine pow_lt_one₀ zero_le ?_ hp.pos.ne'
    let l : Fin m := ⟨0, hz.pos⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right'
      (Finset.prod_le_one' (fun i _ => (lt i).le))) (lt l)
  rw [map_pow, hc, one_pow] at hlt
  exact lt_irrefl _ hlt
lemma levi_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Optimal (IsLocalRing.residue O ∘ x) w)
    {g : GLs n L} (hg : g ∈ Levi L p) (c : L)
    (hc : c ^ d * character p g = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) g j) < 1 := by
  intro hn
  obtain ⟨a, ha, b, hb, u, rfl⟩ := cartan_Levi O g hg
  have hc' : O.valuation (c ^ d * character p (diagG u)) = 1 := by
    have := congrArg O.valuation hc
    rwa [mul_assoc (mapG _ a), character_mul (mapG_mem_Levi ha O.subtype),
      character_mul (diagG_mem_Levi u), map_mul, map_mul, map_mul,
      val_char O ha, val_char O hb, one_mul, mul_one, map_one, ← map_mul] at this
  have hxa : Optimal (IsLocalRing.residue O ∘ act x a) w := by
    rw [comp_act]
    exact hx.act_Par (mapG_mem_Par (Levi_le_Par (hp.levi_to_weight ha)) _)
  apply diag_nonsmall O hp (act x a) hxa.centered u c hc'
  intro j
  rw [comp_act]
  have ht := act_integral_small O (c • act (O.subtype ∘ x)
    (mapG O.subtype a * diagG u * mapG O.subtype b)) hn b⁻¹ j
  rw [act_smul, ← act_mul, map_inv, mul_inv_cancel_right, act_mul] at ht
  exact ht
end Valuation
variable {K : Type} [Field K] {w : Weight n}
lemma noZeroLimit_twist [DecidableEq ι] {R : Type} [CommRing R] [Algebra K R]
    (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w)
    {g : GLs n R} (hg : g ∈ Levi R p) (c : R) (hc : c ^ d * character p g = 1) :
    NoZeroLimit K (c • act (algebraMap K R ∘ x) g) := by
  intro L _ φ O mem lt
  let f : K →+* O := (φ.comp (algebraMap K R)).codRestrict O mem
  apply levi_nonsmall O hp (f ∘ x) (hx.comp ((IsLocalRing.residue O).comp f))
    (mapG_mem_Levi hg φ) (φ c)
    (by rw [← map_character, ← map_pow, ← map_mul, hc, map_one])
  intro j
  have := lt j
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← Function.comp_apply (f := φ) (g := act _ _),
    comp_act] at this
  exact this
lemma noZeroLimit_family [DecidableEq ι] (hp : Scale w d p) {x : Tup n → K}
    (hx : Optimal x w)
    {I : Type} (g : I → GLs n K) (hg : ∀ i, g i ∈ Levi K p)
    (c : I → K) (hc : ∀ i, (c i) ^ d * character p (g i) = 1) :
    NoZeroLimit K (Function.swap (fun i => c i • act x (g i))) := by
  let e (i : I) := Pi.evalRingHom (fun _ => K) i
  let unpack (k : ℕ) : Gn k (I → K) ≃* (I → Gn k K) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  let G : GLs n (I → K) := fun j => (unpack _).symm (fun i => g i j)
  have hG : G ∈ Levi (I → K) p := fun j => mem_levi.mpr fun _ _ h =>
    funext fun i => mem_levi.mp (hg i j) h
  have hchar : c ^ d * character p G = 1 := by
    funext i
    change e i (_ * _) = 1
    rw [map_mul, map_pow, map_character]
    exact hc i
  have he : Function.swap (fun i => c i • act x (g i)) =
      c • act (algebraMap K (I → K) ∘ x) G := by
    funext j i
    change c i * _ = c i * _
    exact congrArg (c i * ·) (congrFun (comp_act (e i) (algebraMap K (I → K) ∘ x) G).symm j)
  rw [he]
  exact noZeroLimit_twist hp hx hG c hchar
public def twists (d : ℕ) (p : Cell n → ℕ) : Submonoid (ℚ × GLs n ℚ) where
  carrier := {z | z.2 ∈ Levi ℚ p ∧ z.1 ^ d * character p z.2 = 1}
  one_mem' := ⟨(Levi ℚ p).one_mem, by simp [character_one]⟩
  mul_mem' := by
    rintro ⟨c, g⟩ ⟨b, h⟩ ⟨hg, eg⟩ ⟨hh, eh⟩
    refine ⟨(Levi ℚ p).mul_mem hg hh, ?_⟩
    change (c * b) ^ d * character p (g * h) = 1
    change g ∈ Levi ℚ p at hg
    rw [mul_pow, character_mul hg, mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) eg eh).trans (one_mul _)
variable [DecidableEq ι]
public def Fixed (d : ℕ) (p : Cell n → ℕ) {m : ℕ} (a : Word n m → ℚ) : Prop :=
  ∀ (c : ℚ) (g : GLs n ℚ), g ∈ Levi ℚ p → c ^ d * character p g = 1 →
    tmat (Fin m) (c • kron g) *ᵥ a = a
lemma exists_fixed [CharZero K] (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℚ,
      Fixed d p a ∧ monos m x ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  let A (z : twists d p) := z.val.1 • kron z.val.2
  let f := Rat.castHom K
  let c (z : twists d p) := f z.val.1
  let g (z : twists d p) := mapG f z.val.2
  let y (z : twists d p) := c z • act x (g z)
  have trans (z : twists d p) : ∃ u, A u = (A z)ᵀ := by
    have ht : (z.val.1, trG z.val.2) ∈ twists d p :=
      ⟨trG_mem_Levi z.prop.1, by simpa only [character_trG] using z.prop.2⟩
    exact ⟨⟨_, ht⟩, rfl⟩
  have equiv (z u : twists d p) : y (z * u) = y z ᵥ* (A u).map f := by
    have e : (A u).map f = c u • kron (g u) := by
      unfold g
      rw [kron_mapG]
      ext
      exact map_mul f _ _
    rw [e, vecMul_smul]
    change f (_ * _) • act x (mapG f (_ * _)) = c u • act (c z • act x (g z)) (g u)
    rw [map_mul, map_mul, act_mul, act_smul, mul_comm, mul_smul]
  have hlim : NoZeroLimit K (Function.swap y) := by
    apply noZeroLimit_family hp hx g (fun z => mapG_mem_Levi z.prop.1 f) c
    intro z
    unfold c g
    rw [← map_character, ← map_pow, ← map_mul, z.prop.2, map_one]
  have ey : y 1 = x := by
    change f 1 • act x (mapG f 1) = x
    rw [map_one, map_one, act_one, one_smul]
  obtain ⟨m, hm, a, ha, hne⟩ := exists_invariant A trans y equiv hlim
  rw [ey] at hne
  exact ⟨m, hm, a, fun c g h k => ha ⟨(c, g), h, k⟩, hne⟩
public def ivec (R : Type) [CommRing R] {J : Type} (a : J → ℤ) (j : J) : R :=
  a j
public theorem exists_fixed_int [CharZero K] (hp : Scale w d p)
    {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℤ,
      Fixed d p (ivec ℚ a) ∧ monos m x ⬝ᵥ ivec K a ≠ 0 := by
  obtain ⟨m, hm, b, hb, hne⟩ := exists_fixed hp hx
  obtain ⟨D, hD, a, e⟩ := integer_multiple b
  have eK : ivec K a = (D : K) • (Rat.castHom K ∘ b) := by
    funext i
    simpa [ivec] using congrArg (Rat.castHom K) (e i)
  refine ⟨m, hm, a, ?_, ?_⟩
  · rw [show ivec ℚ a = (D : ℚ) • b from funext e]
    intro c g hg hc
    rw [mulVec_smul, hb c g hg hc]
  · rw [eK, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hne
public lemma Fixed.scale_counts (hp : Scale w d p)
    {m : ℕ} (hm : 0 < m) {a : Word n m → ℚ} (ha : Fixed d p a)
    {z : Word n m} (hz : a z ≠ 0) :
    Scale w m (counts z) := by
  refine ⟨hm, fun i => ?_⟩
  let c : ℚ := 2 ^ p i
  let u (j : Cell n) : ℚˣ := if j = i then Units.mk0 (2 ^ d) (by positivity) else 1
  have eu (f : Cell n → ℕ) : ∏ j, (u j).val ^ f j = ((2 : ℚ) ^ d) ^ f i := by
    simp [u, apply_ite Units.val, ite_pow]
  have hu : (c⁻¹) ^ d * character p (diagG u) = 1 := by
    rw [character_diagG, eu]
    unfold c
    rw [inv_pow, pow_right_comm, inv_mul_cancel₀ (by positivity)]
  have eq := congrFun (ha c⁻¹ (diagG u) (diagG_mem_Levi u) hu) z
  rw [tmat_smul, Fintype.card_fin, tmat_kron_diagG, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal, eu, inv_pow, inv_mul_eq_iff_eq_mul₀ (by unfold c; positivity)] at eq
  unfold c at eq
  rw [← pow_mul, ← pow_mul] at eq
  have h := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective (mul_right_cancel₀ hz eq)
  have := congrArg (Nat.cast (R := ℚ)) h
  rw [Nat.cast_mul, Nat.cast_mul, hp.cast, mul_assoc, mul_comm (w i)] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.pos.ne') this
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory
open OAI.LinearAlgebra.GeneralLinear Module Matrix
open OAI.NumberTheory.Transcendence.TPower hiding slot
variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : Weight n} {m d : ℕ} {p : Cell n → ℕ}
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
section
variable [DecidableEq ι] {a : Word n m → ℤ}
public def transport (a : Word n m → ℤ) (g : GLs n R) : Word n m → R :=
  tmat (Fin m) (kron g) *ᵥ ivec R a
lemma map_transport (f : R →+* S) (a : Word n m → ℤ) (g : GLs n R) (z : Word n m) :
    f (transport a g z) = transport a (mapG f g) z := by
  unfold transport
  have h : f ∘ ivec R a = ivec S a := funext fun z => map_intCast f (a z)
  rw [RingHom.map_mulVec, h, kron_mapG, tmat_map]
lemma Fixed.interpolate (ha : Fixed d p (ivec ℚ a))
    {J : Type} (f : MvPolynomial J ℚ →+* S) (g : GLs n (MvPolynomial J ℚ))
    (hg : g ∈ Levi _ p) (hc : character p g = 1) :
    transport a (mapG f g) = ivec S a := by
  funext z
  have : transport a g z = (a z : MvPolynomial J ℚ) := by
    apply MvPolynomial.funext
    intro x
    let e := MvPolynomial.eval x
    have h := ha 1 _ (mapG_mem_Levi hg e) (by rw [← map_character, hc]; simp)
    rw [one_smul] at h
    rw [map_transport, map_intCast]
    exact congrFun h z
  rw [← map_transport, this, map_intCast]
  rfl
end
public def diagVals (g : GLs n R) (a : Cell n) : R := g a.1 a.2 a.2
public def Tri (g : GLs n R) : Prop := ∀ i, g i ∈ par R id
omit [Fintype ι] in
lemma Tri.par {g : GLs n R} (hg : Tri g) (hw : Increasing w) :
    g ∈ Par R w :=
  fun i => mem_par.mpr fun _ _ h => mem_par.mp (hg i) ((hw i).reflect_lt h)
omit [Fintype ι] in
lemma Tri.unit {g : GLs n K} (hg : Tri g) (a : Cell n) :
    IsUnit (diagVals g a) := by
  have h := (g a.1).isUnit
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular (hg a.1), IsUnit.prod_iff] at h
  exact h _ (Finset.mem_univ a.2)
public abbrev Entries (n : ι → ℕ) := Σ i, Fin (n i) × Fin (n i)
lemma generic_unipotent (p : Cell n → ℕ) :
    ∃ g ∈ Levi (MvPolynomial (Entries n) ℚ) p, character p g = 1 ∧
      ∀ i j k, slot p i j = slot p i k →
        g i j k = if j < k then MvPolynomial.X ⟨i, j, k⟩ else (1 : Mat (n i) (n i) _) j k := by
  let A : Matrices n (MvPolynomial (Entries n) ℚ) := fun i => of fun j k =>
    if j < k ∧ slot p i j = slot p i k then MvPolynomial.X ⟨i, j, k⟩
    else (1 : Mat (n i) (n i) _) j k
  have fits (i) : (Pattern.full _).Fits (A i) :=
    fun _ _ h => if_neg fun h' => h h'.1
  let g := fun i => Matrix.GeneralLinearGroup.mk'' (A i) (by rw [(fits i).det]; exact isUnit_one)
  refine ⟨g, ?_, Finset.prod_eq_one ?_, ?_⟩
  · refine fun i => mem_levi.mpr fun j k h => ?_
    change A i j k = 0
    simp [A, h, ne_of_apply_ne _ h]
  · intro i _
    have upper : (A i).BlockTriangular id :=
      N_le_par monotone_id (show g i ∈ Gn.N _ _ from fits i)
    change charOne (slot p i) (A i) = 1
    simp [charOne_of_upper _ upper, (fits i).diag]
  · intro i j k h
    change A i j k = _
    simp [A, h]
variable [DecidableEq ι] {a : Word n m → ℤ}
lemma Fixed.replace [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    {g : GLs n K} (hg : Tri g) :
    ∃ h ∈ Levi K w, transport a h = ivec K a ∧
      ∃ u : Cell n → Kˣ, (∀ i, (u i).val = diagVals g i) ∧
        ∀ i j k, slot w i j = slot w i k → g i j k = (h * diagG u) i j k := by
  let u := fun i => (hg.unit i).unit
  obtain ⟨b, hb, hc, he⟩ := generic_unipotent p
  let f := MvPolynomial.eval₂Hom (Rat.castHom K)
    (fun z : Entries n => g z.1 z.2.1 z.2.2 / (u ⟨z.1, z.2.2⟩).val)
  refine ⟨mapG f b, mapG_mem_Levi (hp.levi_to_weight hb) f, ha.interpolate f b hb hc,
    u, fun _ => rfl, fun i j k hjk => ?_⟩
  rw [Pi.mul_apply, Units.val_mul, diagG, Gn.val_diag, mul_diagonal]
  change g i j k = f (b i j k) * (u ⟨i, k⟩).val
  rw [he i j k (hp.eq_iff.mpr hjk)]
  rcases lt_trichotomy j k with h|rfl|h
  · simp [h, f]
  · rw [if_neg (lt_irrefl _), one_apply_eq, map_one, one_mul]
    rfl
  · rw [if_neg h.not_gt, one_apply_ne h.ne', map_zero, zero_mul]
    exact mem_par.mp (hg i) h
public def contract (a : Word n m → ℤ) (x : Tup n → R) : R :=
  monos m x ⬝ᵥ ivec R a
public def WithCounts (a : Word n m → ℤ) (c : Cell n → ℕ) : Prop :=
  ∀ z, a z ≠ 0 → counts z = c
variable {c : Cell n → ℕ}
lemma contract_act (x : Tup n → R) (g : GLs n R) :
    contract a (act x g) = monos m x ⬝ᵥ transport a g := by
  rw [contract, transport, monos_act, dotProduct_mulVec]
lemma contract_diagG (hc : WithCounts a c) (x : Tup n → R) (u : Cell n → Rˣ) :
    contract a (act x (diagG u)) = contract a x * ∏ i, (u i).val ^ c i := by
  rw [contract_act, transport, tmat_kron_diagG, contract, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal]
  by_cases hz : a z = 0
  · simp [ivec, hz]
  rw [hc z hz, mul_comm _ (ivec R a z), mul_assoc]
lemma Fixed.equivariant [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    (hm : 0 < m) (hc : WithCounts a c)
    (hw : Increasing w) {x : Tup n → K} (hx : Feasible (Function.support x) w)
    {g : GLs n K} (hg : Tri g) :
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i := by
  obtain ⟨h, hh, htr, u, hu, he⟩ := ha.replace hp hg
  have hpar := Levi_le_Par ((Levi K w).mul_mem hh (diagG_mem_Levi u))
  trans contract a (act x (h * diagG u))
  · unfold contract dotProduct
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : a z = 0
    · simp [ivec, hz]
    have hscale := ha.scale_counts hp hm (show ivec ℚ a z ≠ 0 by simpa [ivec])
    rw [monos_act_congr_blocks (hg.par hw) hpar he hx hscale.cast]
  rw [act_mul, contract_diagG hc, contract_act, htr]
  simp [hu, contract]
public structure GoodContract (x : Tup n → K) where
  m : ℕ
  positive : 0 < m
  a : Word n m → ℤ
  c : Cell n → ℕ
  counts_eq : WithCounts a c
  increasing : Increasing c
  total : ∀ i, ∑ j, slot c i j = m
  ne : contract a x ≠ 0
  equivariant : ∀ g : GLs n K, Tri g →
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i
lemma goodContract_exists [CharZero K] (hw : Increasing w)
    {x : Tup n → K} (hx : Optimal x w) : Nonempty (GoodContract x) := by
  obtain ⟨d, _, _, hp⟩ := hx.centered
  obtain ⟨m, hm, a, ha, hne⟩ := exists_fixed_int hp hx
  have scale (z : Word n m) (hz : a z ≠ 0) : Scale w m (counts z) :=
    ha.scale_counts hp hm (by simpa [ivec])
  obtain ⟨z, hz⟩ : ∃ z, a z ≠ 0 := by
    by_contra! hn
    exact hne (by simp [dotProduct, ivec, hn])
  have hc : WithCounts a (counts z) := fun b hb =>
    funext fun i =>
      Nat.cast_injective (R := ℚ) (((scale b hb).cast i).trans ((scale z hz).cast i).symm)
  exact ⟨⟨m, hm, a, counts z, hc, (scale z hz).increasing hw, counts_sum z, hne,
    fun _ => ha.equivariant hp hm hc hw hx.feasible⟩⟩
lemma contract_mem (a : Word n m → ℤ) (O : ValuationSubring K)
    (x : Tup n → K) (r : K) (h : ∀ j, r * x j ∈ O) :
    r ^ m * contract a x ∈ O := by
  rw [contract, ← smul_eq_mul, ← smul_dotProduct, ← monos_smul, dotProduct]
  simp only [monos_apply, Pi.smul_apply, smul_eq_mul, ivec]
  exact sum_mem fun z _ => mul_mem (prod_mem fun _ _ => h _) (intCast_mem O _)
lemma GoodContract.bound {x : Tup n → K} (b : GoodContract x)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (y : Tup n → K) (d : Cell n → ℝ) (r : ℝ)
    (h : ∀ j, v (y j) ≤ r * wtProd d j) :
    v (contract b.a y) ≤ r ^ b.m * ∏ i, d i ^ b.c i := by
  let s := Finset.univ.filter fun z => b.a z ≠ 0
  have eq (y : Tup n → K) : ∑ z ∈ s, monos b.m y z * ivec K b.a z = contract b.a y :=
    Finset.sum_subset (Finset.subset_univ _) (by
      intro z _ hn; simp [s] at hn; simp [ivec, hn])
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    b.ne (by rw [← eq, he, Finset.sum_empty])
  obtain ⟨z, hz, hle⟩ := hv.finset_image_add_of_nonempty
    (fun z => monos b.m y z * ivec K b.a z) hs
  rw [← eq]
  refine hle.trans ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _)
    (hv.apply_intCast_le_one)).trans ?_
  rw [monos_apply, map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => h _)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, b.counts_eq z (Finset.mem_filter.mp hz).2]
variable {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {t : MultilinearMap K E K} (e : ∀ i, Basis (Fin (n i)) K (E i))
lemma GoodContract.change (b : GoodContract (coords e t))
    (f : ∀ i, Basis (Fin (n i)) K (E i)) (hf : ∀ i, Upper (e i) (f i)) :
    contract b.a (coords e t) *
      (∏ i, ∏ j, ((e i).repr (f i j) j) ^ slot b.c i j) =
      contract b.a (coords f t) := by
  rw [← act_coords e t f, b.equivariant _ (fun i => mem_par.mpr fun _ _ h => hf i _ _ h),
    Fintype.prod_sigma]
  rfl
public def GoodContract.cert (b : GoodContract (coords e t)) : Certificate n t where
  basis := e
  w := slot b.c
  m := b.m
  m_pos := b.positive
  w_mono := b.increasing
  w_sum := b.total
  q := contract b.a (coords e t)
  q_ne := b.ne
  mem O f hf r h := by
    rw [mul_assoc, b.change e f hf]
    exact contract_mem _ _ _ _ h
  le v hv f hf d r h := by
    have eq := congrArg v (b.change e f hf)
    rw [map_mul] at eq
    simp only [map_prod, map_pow] at eq
    rw [eq]
    have := b.bound v hv (coords f t) (fun a => d a.1 a.2) r h
    rw [Fintype.prod_sigma] at this
    exact this
public theorem tensorPrinciple : TensorPrinciple where
  exists_cert := by
    intro K ι _ _ _ E _ _ _ n hdim t ht
    classical
    let e := fun i => Module.finBasisOfFinrankEq K (E i) (hdim i)
    obtain ⟨w, hw, g, h⟩ := exists_optimal (coords_ne e ht)
    choose f hf using fun i => changeMatrix_surj (e i) (g i)
    rw [← funext hf, act_coords] at h
    obtain ⟨b⟩ := goodContract_exists hw h
    exact ⟨b.cert f⟩
  triangulate := triangulate
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.Elimination
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Dlog
open Polynomial
variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]
public structure IsLog (O : ValuationSubring K) [Module O M] (l : K → M) : Prop where
  zero : l 0 = 0
  mul {x y} : x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y
  add (x y : O) : (x + y) • l (x + y : O) = x • l x + y • l y
variable {O : ValuationSubring K} [Module O M] {l : K → M}
namespace IsLog
variable (hl : IsLog O l)
include hl
private lemma one : l 1 = 0 := by
  simpa using hl.mul one_ne_zero one_ne_zero
private lemma pow {x} (hx : x ≠ 0) (i : ℕ) : l (x ^ i) = i • l x := by
  induction i with
  | zero => rw [pow_zero, hl.one, zero_smul]
  | succ i ih => rw [pow_succ, hl.mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]
private def scaled (hl : IsLog O l) (t : K) : O →+ M where
  toFun x := x • l x + x • l t
  map_zero' := by simp
  map_add' x y := by rw [hl.add, add_smul, add_add_add_comm]
private lemma scaled_apply {t} (ht : t ≠ 0) (x) :
    hl.scaled t x = x • l ((x : K) * t) := by
  by_cases hx : x = 0
  · rw [hx, zero_smul, map_zero]
  · rw [hl.mul (by simpa using hx) ht, smul_add]
    rfl
private lemma mem_step (S : Submodule O M) (x y : K)
    (h : O.valuation y ≤ O.valuation x)
    (hy : l y ∈ S) (hr : l (x - y) ∈ S) : l x ∈ S := by
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := (O.valuation_le_iff _ _).mp h
  have e := map_add (hl.scaled x) a (1 - a)
  rw [add_sub_cancel, hl.scaled_apply hx, hl.scaled_apply hx, hl.scaled_apply hx] at e
  simp only [OneMemClass.coe_one, one_mul, one_smul, AddSubgroupClass.coe_sub, sub_mul] at e
  rw [e]
  exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hr)
private lemma mem_mul {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x * y) ∈ S := by
  by_cases h : x * y = 0
  · rw [h, hl.zero]
    exact zero_mem _
  rw [hl.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact S.add_mem hx hy
private lemma mem_div {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x / y) ∈ S := by
  rw [div_eq_mul_inv]
  apply hl.mem_mul hx
  by_cases h : y = 0
  · rw [h, inv_zero, hl.zero]
    exact zero_mem _
  have he : l y⁻¹ = -l y := by
    rw [eq_neg_iff_add_eq_zero, ← hl.mul (inv_ne_zero h) h, inv_mul_cancel₀ h, hl.one]
  rw [he]
  exact S.neg_mem hy
omit hl in

private lemma split_induction [IsAlgClosed K] {motive : K[X] → Prop}
    (constant : ∀ c, motive (C c)) (step : ∀ p z, motive p → motive (p * (X - C z)))
    (p) : motive p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  induction p.roots using Multiset.induction with
  | empty => simpa using constant p.leadingCoeff
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - _), ← mul_assoc]
    exact step _ _ ih
omit hl in
private lemma coeff_bound [IsAlgClosed K] (p : K[X]) (r : K)
    (h : ∀ z, p.eval z = 0 → O.valuation r ≤ O.valuation (r - z)) (i : ℕ) :
    O.valuation (p.coeff i * r ^ i) ≤ O.valuation (p.eval r) := by
  induction p using split_induction generalizing i with
  | constant c => cases i <;> simp
  | step p z ih =>
    have hr := h z (by simp)
    have hz : O.valuation z ≤ O.valuation (r - z) := by
      simpa only [sub_sub_cancel] using O.valuation.map_sub_le hr le_rfl
    specialize ih (fun y hy => h y (by rw [eval_mul, hy, zero_mul]))
    rw [eval_mul, eval_sub, eval_X, eval_C, map_mul _ (eval r p)]
    cases i with
    | zero =>
      simpa [O.valuation.map_neg] using mul_le_mul' (ih 0) hz
    | succ i =>
      rw [coeff_mul_X_sub_C, sub_mul]
      apply O.valuation.map_sub_le
      · rw [pow_succ, ← mul_assoc, map_mul]
        exact mul_le_mul' (ih i) hr
      · rw [mul_right_comm, map_mul]
        exact mul_le_mul' (ih _) hz
private lemma implicit_step [IsAlgClosed K] (S : Submodule O M)
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    (p : K[X]) (r : K) (hr : r ≠ 0) (hp : p.eval r = 0)
    (hd : (derivative p).eval r ≠ 0)
    (hc : ∀ z, (derivative p).eval z = 0 → O.valuation r ≤ O.valuation (r - z))
    (hs : ∀ i, l (p.coeff i) ∈ S) :
    l r ∈ S := by
  let t := (derivative p).eval r * r
  have ht : t ≠ 0 := mul_ne_zero hd hr
  let a (i) := p.coeff i * r ^ i / t
  have h0 : ∑ i ∈ p.support, a i = 0 := by
    unfold a
    rw [eval_eq_sum, sum_def] at hp
    rw [← Finset.sum_div, hp, zero_div]
  have ha (i : ℕ) (hi : i ≠ 0) : a i ∈ O := by
    obtain _ | i := i
    · contradiction
    have h := coeff_bound (derivative p) r hc i
    rw [coeff_derivative, mul_right_comm _ (_ + 1), map_mul, hv, mul_one] at h
    rw [← O.valuation_le_one_iff]
    unfold a
    rw [map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr ht), pow_succ, ← mul_assoc, map_mul,
      map_mul _ _ r]
    exact mul_le_mul' h le_rfl
  have hb (i) : a i ∈ O := by
    by_cases hi : i ≠ 0
    · exact ha _ hi
    push Not at hi
    subst i
    by_cases hn : p.coeff 0 = 0
    · simp [a, hn]
    rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hn)] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem (sum_mem (fun _ h => ha _ (Finset.mem_erase.mp h).1))
  let b (i) : O := ⟨a i, hb i⟩
  have hb0 : ∑ i ∈ p.support, b i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h0
  have hb1 : ∑ i ∈ p.support, b i * (i : O) = 1 := by
    apply (show Function.Injective (algebraMap O K) from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast, map_one]
    change ∑ i ∈ p.support, a i * (i : K) = 1
    unfold a
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq ht]
    unfold t
    rw [derivative_eval, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases i with
    | zero => simp
    | succ i => rw [mul_right_comm _ (r ^ _), pow_succ, Nat.add_sub_cancel, ← mul_assoc _ _ r]
  have he : (∑ i ∈ p.support, b i • l (p.coeff i)) + l r = 0 := by
    conv_lhs =>
      rhs
      rw [← one_smul O (l r), ← hb1, Finset.sum_smul]
    rw [← Finset.sum_add_distrib, ← map_zero (hl.scaled t), ← hb0, map_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hei : (b i : K) * t = p.coeff i * r ^ i := div_mul_cancel₀ _ ht
    rw [hl.scaled_apply ht, hei, hl.mul (mem_support_iff.mp hi) (pow_ne_zero _ hr),
      hl.pow hr, smul_add, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [eq_neg_of_add_eq_zero_right he]
  exact S.neg_mem (sum_mem (fun _ _ => S.smul_mem _ (hs _)))
open IntermediateField
variable [IsAlgClosed K] {E : Type*} [Field E] [Algebra E K]
variable (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
omit hl [IsAlgClosed K] in
private lemma adjoin_alg {y z : K} (hy : IsAlgebraic E y) (hz : z ∈ E⟮y⟯) :
    IsAlgebraic E z := by
  have := isAlgebraic_adjoin_simple hy.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E⟮y⟯)).algHom E⟮y⟯.val
include hv
private lemma center_step (S : Submodule O M) (p : E[X]) (x : K)
    (hp : aeval x p = 0) (hd : aeval x (derivative p) ≠ 0)
    (h : ∀ y : K, y = 0 ∨ aeval y (derivative p) = 0 → ∀ z ∈ E⟮y⟯, l z ∈ S) :
    l x ∈ S := by
  classical
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  let q := (derivative p).map (algebraMap E K)
  have hq : q ≠ 0 := by
    unfold q
    exact fun e => hd (by rw [aeval_def, ← eval_map, e, eval_zero])
  let t := insert (0 : K) q.roots.toFinset
  have ht (y) : y ∈ t ↔ y = 0 ∨ aeval y (derivative p) = 0 := by
    rw [Finset.mem_insert, Multiset.mem_toFinset, mem_roots hq, aeval_def, ← eval_map]
    rfl
  obtain ⟨y, hy, hmin⟩ := t.exists_min_image (fun y => O.valuation (x - y)) (by simp [t])
  have hy' := (ht y).mp hy
  have hr : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hy'.elim hx hd)
  have hyb : O.valuation y ≤ O.valuation x := by
    have hm := hmin 0 ((ht _).mpr (.inl rfl))
    rw [sub_zero] at hm
    simpa only [sub_sub_cancel] using O.valuation.map_sub_le le_rfl hm
  specialize h _ hy'
  refine hl.mem_step S x y hyb (h _ (mem_adjoin_simple_self E y)) ?_
  let u := (p.map (algebraMap E K)).comp (X + C y)
  have hdu (z : K) : (derivative u).eval z = aeval (z + y) (derivative p) := by
    rw [derivative_comp, derivative_map, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def]
  apply hl.implicit_step S hv u (x - y) hr
  · rwa [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map, ← aeval_def]
  · rwa [hdu, sub_add_cancel]
  · intro z hz
    rw [hdu] at hz
    rw [sub_right_comm, sub_sub]
    exact hmin _ ((ht _).mpr (.inr hz))
  · intro i
    let w := (p.map (algebraMap E E⟮y⟯)).comp (X + C (AdjoinSimple.gen E y))
    have he : w.map (algebraMap E⟮y⟯ K) = u := by
      rw [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        Polynomial.map_add, map_X, map_C]
      rfl
    rw [← he, coeff_map]
    exact h _ (w.coeff i).property
variable [CharZero K]
private lemma mem_alg (S : Submodule O M)
    (hs : ∀ z, l (algebraMap E K z) ∈ S) {x : K} (hx : IsAlgebraic E x) :
    l x ∈ S := by
  have : CharZero E := CharZero.of_module K
  induction hn : (minpoly E x).natDegree using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hd := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval E x)
    refine hl.center_step hv S _ x (minpoly.aeval E x) hd ?_
    rintro y (rfl | hy) z hz
    · rw [adjoin_zero, IntermediateField.mem_bot] at hz
      obtain ⟨z, rfl⟩ := hz
      exact hs _
    have hd0 : derivative (minpoly E x) ≠ 0 := fun e => hd (by rw [e, map_zero])
    have hy' : IsAlgebraic E y := ⟨_, hd0, hy⟩
    have hz' := adjoin_alg hy' hz
    have := adjoin.finiteDimensional hy'.isIntegral
    refine ih _ ?_ hz' rfl
    calc
      (minpoly E z).natDegree ≤ (minpoly E y).natDegree := by
        rw [← adjoin.finrank hz'.isIntegral, ← adjoin.finrank hy'.isIntegral]
        exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)
      _ ≤ _ := natDegree_le_of_dvd (minpoly.dvd _ _ hy) hd0
      _ < _ := hn ▸ natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne'
omit hv [CharZero K] in
private lemma simple_aux (x : K) (U : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ U)
    (hy : ∀ y, IsAlgebraic E y → l (x - y) ∈ U) :
    Submodule.span O (l '' (E⟮x⟯ : Set K)) ≤ U := by
  have heval (p : E[X]) : l (aeval x p) ∈ U := by
    rw [aeval_def, ← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map]
    refine hl.mem_mul (he _) (Multiset.prod_induction (fun z => l z ∈ U) _
      (fun _ _ => hl.mem_mul) (by rw [hl.one]; exact zero_mem _) ?_)
    intro _ hz
    obtain ⟨y, hr, rfl⟩ := Multiset.mem_map.mp hz
    rw [mem_roots', IsRoot, eval_map, ← aeval_def] at hr
    exact hy y ⟨p, fun e => hr.1 (by rw [e, Polynomial.map_zero]), hr.2⟩
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hz
  exact hl.mem_div (heval p) (heval q)
private lemma simple_rep (x : K) (S : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ S)
    {m : M} (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K))) :
    ∃ w : K, m ∈ S ⊔ O ∙ l w := by
  let I := {y : K // IsAlgebraic E y}
  let y0 : I := ⟨0, isAlgebraic_zero⟩
  have : Nonempty I := ⟨y0⟩
  let T (y : I) := S ⊔ O ∙ l (x - y)
  have hle (y) : S ≤ T y := le_sup_left
  have ht (y : I) : l (x - y) ∈ T y :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hd : Directed (· ≤ ·) T := by
    have comp (y z : I) (h : O.valuation (x - y) ≤ O.valuation (x - z)) : T z ≤ T y := by
      refine sup_le (hle _) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      refine hl.mem_step _ _ _ h (ht _) ?_
      rw [sub_sub_sub_cancel_left]
      exact hle _ (hl.mem_alg hv S he (y.property.sub z.property))
    intro y z
    rcases le_total (O.valuation (x - y)) (O.valuation (x - z)) with h|h
    · exact ⟨y, le_rfl, comp _ _ h⟩
    · exact ⟨z, comp _ _ h, le_rfl⟩
  have hu := hl.simple_aux x (iSup T)
    (fun z => le_iSup T y0 (hle y0 (he z)))
    (fun y hy => le_iSup T ⟨y, hy⟩ (ht _)) hm
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_of_directed T hd).mp hu
  exact ⟨_, hy⟩
variable {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k E K]
private lemma simple_eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (x : K) (m : M) (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K)))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  have hs y : l (algebraMap E K y) ∈ S := Submodule.subset_span ⟨y, rfl⟩
  let V := Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))
  have hle : S ≤ (V.restrictScalars O).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨w, hw⟩ := hl.simple_rep hv x S hs hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine S.add_mem hy ?_
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  have hd := V.sub_mem he (show f y ∈ V from hle hy)
  have hc' : algebraMap O K c ≠ 0 := show (c : K) ≠ 0 by simpa using hc
  rw [map_add, add_sub_cancel_left, map_smul, hf, ← IsScalarTower.algebraMap_smul K,
    V.smul_mem_iff hc'] at hd
  exact S.smul_mem _ (hl.mem_alg hv S hs ((dlog_mem_span_iff K).mp hd))
theorem eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (m : M) (hm : m ∈ Submodule.span O (Set.range l))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  rw [← Set.image_univ] at hm
  obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hm
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  refine induction_on_adjoin_finset t
    (fun F : IntermediateField E K => m ∈ Submodule.span O (l '' (F : Set K)) → m ∈ S)
    ?_ ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, rfl⟩
  · intro F x _ ih hx
    apply ih
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    have h := hl.simple_eliminate (E := F) hv f hf x m hx
      (Submodule.span_mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨_, F.algebraMap_mem y⟩, rfl⟩) he)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y.property, rfl⟩
  · exact (Submodule.mem_span_image_iff_exists_fun O).mpr
      ⟨t, IntermediateField.subset_adjoin _ _, c, hc⟩
end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
section
section
noncomputable section
open Topology TopologicalSpace Set Filter
namespace OAI.NumberTheory.Transcendence.Spectral
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
public def IsLimit (u : Ultrafilter X) (x : X) : Prop :=
  ∀ ⦃s : Set X⦄, IsOpen s → IsCompact s → (x ∈ s ↔ s ∈ u)
theorem isLimit_iff {u : Ultrafilter X} {x : X} :
    IsLimit u x ↔ (u : Filter X) ≤ @nhds X (constructibleTopology X) x := by
  rw [constructibleTopology, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff, Ultrafilter.mem_coe]
  constructor
  · rintro h s ⟨hx, (⟨ho, hc⟩|⟨ho, hc⟩)⟩
    · exact (h ho hc).1 hx
    · simpa using Ultrafilter.compl_mem_iff_notMem.mpr ((h ho.isOpen_compl hc).not.mp (not_not.mpr hx))
  · intro h s ho hc
    refine ⟨fun hx => h s ⟨hx, .inl ⟨ho, hc⟩⟩, not_imp_not.mp fun hx => ?_⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (h _ ⟨hx, .inr ⟨ho.isClosed_compl, by rwa [compl_compl]⟩⟩)
theorem IsLimit.le_nhds [PrespectralSpace X] {u : Ultrafilter X} {x : X}
    (h : IsLimit u x) : (u : Filter X) ≤ 𝓝 x :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => (h ho hc).mp hx
theorem IsLimit.specializes [PrespectralSpace X] {u : Ultrafilter X} {x y : X}
    (h : IsLimit u x) (hy : (u : Filter X) ≤ 𝓝 y) : x ⤳ y :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => ho.mem_nhds ((h ho hc).mpr (hy (ho.mem_nhds hx)))
theorem IsLimit.unique [PrespectralSpace X] [T0Space X] {u : Ultrafilter X} {x y : X}
    (hx : IsLimit u x) (hy : IsLimit u y) : x = y :=
  ((hx.specializes hy.le_nhds).antisymm (hy.specializes hx.le_nhds)).eq
theorem IsLimit.map {u : Ultrafilter X} {x : X} (h : IsLimit u x) {f : X → Y}
    (hf : IsSpectralMap f) : IsLimit (u.map f) (f x) :=
  fun _ ho hc => h (ho.preimage hf.continuous) (hf.isCompact_preimage_of_isOpen ho hc)
theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)
public def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u
theorem isLimit_lim [SpectralSpace X] (u : Ultrafilter X) : IsLimit u (lim u) :=
  isLimit_iff.mpr (@Ultrafilter.le_nhds_lim _ (constructibleTopology X) compactSpace_constructibleTopology u)
theorem lim_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) (u : Ultrafilter X) : lim (u.map f) = f (lim u) :=
  (isLimit_lim _).unique ((isLimit_lim _).map hf)
theorem irreducible_ultrafilter {S : Set X} (h : IsIrreducible S) :
    ∃ u : Ultrafilter X, S ∈ u ∧ ∀ x ∈ S, (u : Filter X) ≤ 𝓝 x := by
  have hn : (S ∩ univ).Nonempty := by simpa using h.1
  let F : Filter X :=
    { sets := {s | ∃ V, IsOpen V ∧ (S ∩ V).Nonempty ∧ S ∩ V ⊆ s}
      univ_sets := ⟨_, isOpen_univ, hn, subset_univ _⟩
      sets_of_superset := fun ⟨_, ho, hV, hsub⟩ hh => ⟨_, ho, hV, hsub.trans hh⟩
      inter_sets := fun ⟨_, ho, hV, hs⟩ ⟨_, ho', hV', hs'⟩ =>
        ⟨_, ho.inter ho', h.2 _ _ ho ho' hV hV', fun _ ⟨hx, hx₁, hx₂⟩ =>
          ⟨hs ⟨hx, hx₁⟩, hs' ⟨hx, hx₂⟩⟩⟩ }
  have : F.NeBot := ⟨fun h => by
    obtain ⟨_, _, ⟨_, hx⟩, hsub⟩ := empty_mem_iff_bot.mpr h
    exact hsub hx⟩
  refine ⟨Ultrafilter.of F, Ultrafilter.of_le F ⟨_, isOpen_univ, hn, inter_subset_left⟩,
    fun x hx _ hs => ?_⟩
  obtain ⟨t, ht, ho, hxt⟩ := mem_nhds_iff.mp hs
  exact Ultrafilter.of_le F ⟨_, ho, ⟨_, hx, hxt⟩, inter_subset_right.trans ht⟩
theorem spectralSpace_of_prespectral [T0Space X] [PrespectralSpace X]
    (h : ∀ u : Ultrafilter X, ∃ x, IsLimit u x) : SpectralSpace X where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr fun u _ =>
    let ⟨x, hx⟩ := h u
    ⟨x, trivial, hx.le_nhds⟩
  inter_isCompact _ _ hU hc hV hc' :=
    isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
      let ⟨x, hx⟩ := h u
      let ⟨h₁, h₂⟩ := inter_mem_iff.mp (le_principal_iff.mp hu)
      ⟨x, ⟨(hx hU hc).mpr h₁, (hx hV hc').mpr h₂⟩, hx.le_nhds⟩
  sober hw hc := by
    obtain ⟨u, hu, hwu⟩ := irreducible_ultrafilter hw
    obtain ⟨x, hx⟩ := h u
    have hmem := isClosed_iff_ultrafilter.mp hc x u hx.le_nhds hu
    exact ⟨x, isGenericPoint_iff_specializes.mpr fun y =>
      ⟨fun hs => hs.mem_closed hc hmem, fun hy => hx.specializes (hwu _ hy)⟩⟩
theorem isLimit_of_generic {u : Ultrafilter X} {x : X}
    (h : (u : Filter X) ≤ 𝓝 x) (h' : ∀ y, (u : Filter X) ≤ 𝓝 y → x ⤳ y) :
    IsLimit u x := by
  intro s ho hc
  refine ⟨fun hx => h (ho.mem_nhds hx), fun hs => ?_⟩
  obtain ⟨y, hy, hh⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc u (le_principal_iff.mpr hs)
  exact (h' y hh).mem_open ho hy
section subbasis
variable {B : Set (Set X)}
theorem le_nhds_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x : X} {F : Filter X} :
    F ≤ 𝓝 x ↔ ∀ s ∈ B, x ∈ s → s ∈ F := by
  rw [hB, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff]
  exact ⟨fun h s hs hx => h s ⟨hx, hs⟩, fun h s ⟨hx, hs⟩ => h s hs hx⟩
theorem specializes_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x y : X} :
    x ⤳ y ↔ ∀ s ∈ B, y ∈ s → x ∈ s :=
  ⟨fun h s hs => h.mem_open (by rw [hB]; exact isOpen_generateFrom_of_mem hs),
   fun h => (le_nhds_iff_subbasis hB).mpr fun s hs hy =>
    (le_nhds_iff_subbasis hB).mp le_rfl s hs (h s hs hy)⟩
theorem isLimit_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {u : Ultrafilter X} {x : X} (h : ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    IsLimit u x :=
  isLimit_of_generic ((le_nhds_iff_subbasis hB).mpr fun s hs => (h s hs).mp)
    fun _ hy => (specializes_iff_subbasis hB).mpr fun s hs hym =>
      (h s hs).mpr ((le_nhds_iff_subbasis hB).mp hy s hs hym)
theorem isCompact_sInter_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {f : Set (Set X)} (hf : f ⊆ B) : IsCompact (⋂₀ f) :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    let ⟨x, hx⟩ := h u
    ⟨x, mem_sInter.mpr fun s hs => (hx s (hf hs)).mpr
      (mem_of_superset (le_principal_iff.mp hu) (sInter_subset_of_mem hs)),
      (le_nhds_iff_subbasis hB).mpr fun s hs => (hx s hs).mp⟩
theorem isCompact_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {s : Set X} (hs : s ∈ B) : IsCompact s := by
  simpa using isCompact_sInter_of_subbasis hB h (singleton_subset_iff.mpr hs)
theorem spectralSpace_of_subbasis [T0Space X]
    (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    SpectralSpace X := by
  have : PrespectralSpace X :=
    .of_isTopologicalBasis (isTopologicalBasis_of_subbasis hB) (by
      rintro _ ⟨_, ⟨-, hf⟩, rfl⟩
      exact isCompact_sInter_of_subbasis hB h hf)
  exact spectralSpace_of_prespectral fun u =>
    let ⟨x, hx⟩ := h u
    ⟨x, isLimit_of_subbasis hB hx⟩
end subbasis
theorem isSpectralMap_of_basis {f : X → Y} {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f :=
  ⟨hB.continuous_iff.mpr fun s hs => (h s hs).1, fun t ho hc => by
    obtain ⟨F, hF, rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (Subtype.val : B → Set Y) (by simpa) t hc ho
    rw [preimage_iUnion₂]
    exact hF.isCompact_biUnion fun s _ => (h _ s.2).2⟩
theorem isSpectralMap_of_subbasis [CompactSpace X] [QuasiSeparatedSpace X]
    {f : X → Y} {B : Set (Set Y)} (hB : ‹TopologicalSpace Y› = generateFrom B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f := by
  refine isSpectralMap_of_basis (isTopologicalBasis_of_subbasis hB) ?_
  rintro _ ⟨F, ⟨hf, hF⟩, rfl⟩
  change IsOpen (f ⁻¹' ⋂₀ F) ∧ _
  rw [preimage_sInter]
  refine ⟨hf.isOpen_biInter fun s hs => (h _ (hF hs)).1, ?_⟩
  rw [← sInter_image]
  apply QuasiSeparatedSpace.isCompact_sInter (hf.image _)
  · rintro _ ⟨_, hs, rfl⟩; exact .inl (h _ (hF hs)).1
  · rintro _ ⟨_, hs, rfl⟩; exact (h _ (hF hs)).2
theorem isSpectralMap_of_comp [PrespectralSpace Z] {f : X → Y} {g : Y → Z}
    (hg : IsInducing g) (h : IsSpectralMap (g ∘ f)) : IsSpectralMap f := by
  refine isSpectralMap_of_basis (TopologicalSpace.IsTopologicalBasis.isInducing hg PrespectralSpace.isTopologicalBasis) ?_
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  exact ⟨ho.preimage h.continuous, h.isCompact_preimage_of_isOpen ho hc⟩
public def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s
theorem isPatchClosed_iff {s : Set X} :
    IsPatchClosed s ↔ ∀ (x : X) (u : Ultrafilter X), IsLimit u x → s ∈ u → x ∈ s := by
  simp only [isLimit_iff]
  exact @isClosed_iff_ultrafilter _ _ (constructibleTopology X)
theorem isPatchClosed_iff_lim [SpectralSpace X] {s : Set X} :
    IsPatchClosed s ↔ ∀ u : Ultrafilter X, s ∈ u → lim u ∈ s := by
  rw [isPatchClosed_iff]
  exact ⟨fun h u => h _ _ (isLimit_lim u),
    fun h x u hx => hx.unique (isLimit_lim u) ▸ h u⟩
theorem isPatchClosed_of_isClosed [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsPatchClosed s :=
  isPatchClosed_iff.mpr fun x u hx => isClosed_iff_ultrafilter.mp hs x u hx.le_nhds
theorem isPatchClosed_of_isOpen {s : Set X} (ho : IsOpen s) (hc : IsCompact s) :
    IsPatchClosed s := isPatchClosed_iff.mpr fun _ _ hx => (hx ho hc).mpr
theorem isPatchClosed_univ : IsPatchClosed (univ : Set X) :=
  @isClosed_univ _ (constructibleTopology X)
theorem isPatchClosed_empty : IsPatchClosed (∅ : Set X) :=
  @isClosed_empty _ (constructibleTopology X)
theorem isPatchClosed_iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, IsPatchClosed (s i)) :
    IsPatchClosed (⋂ i, s i) :=
  @isClosed_iInter _ _ (constructibleTopology X) _ h
theorem IsPatchClosed.inter {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∩ t) :=
  @IsClosed.inter _ _ _ (constructibleTopology X) hs ht
theorem IsPatchClosed.union {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∪ t) :=
  @IsClosed.union _ _ _ (constructibleTopology X) hs ht
theorem IsPatchClosed.preimage {s : Set Y} (hs : IsPatchClosed s) {f : X → Y}
    (hf : IsSpectralMap f) : IsPatchClosed (f ⁻¹' s) :=
  isPatchClosed_iff.mpr fun _ _ hx hu => isPatchClosed_iff.mp hs _ _ (hx.map hf) hu
theorem IsPatchClosed.isCompact [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsCompact s :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    ⟨lim u, isPatchClosed_iff_lim.mp hs u (le_principal_iff.mp hu), (isLimit_lim u).le_nhds⟩
theorem t2Space_constructibleTopology [PrespectralSpace X] [T0Space X] :
    @T2Space X (constructibleTopology X) := by
  apply (@t2Space_iff_disjoint_nhds X (constructibleTopology X)).mpr
  intro x y h F hx hy
  by_cases hb : F = ⊥
  · exact le_of_eq hb
  · have : F.NeBot := ⟨hb⟩
    have hu := Ultrafilter.of_le F
    exact (h ((isLimit_iff.mpr (hu.trans hx)).unique
      (isLimit_iff.mpr (hu.trans hy)))).elim
theorem continuous_patch {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  (@continuous_iff_isClosed _ _ (constructibleTopology X) (constructibleTopology Y) _).mpr
    fun _ h => IsPatchClosed.preimage h hf
theorem IsPatchClosed.isCompact_patch [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    @IsCompact X (constructibleTopology X) s :=
  @IsClosed.isCompact _ (constructibleTopology X) _ compactSpace_constructibleTopology hs
theorem IsPatchClosed.image [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {s : Set X} (hs : IsPatchClosed s) {f : X → Y} (hf : IsSpectralMap f) :
    IsPatchClosed (f '' s) :=
  @IsCompact.isClosed _ (constructibleTopology Y) t2Space_constructibleTopology _ <|
    @IsCompact.image _ _ (constructibleTopology X) (constructibleTopology Y) _ _
      hs.isCompact_patch (continuous_patch hf)
theorem isPatchClosed_range [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {f : X → Y} (hf : IsSpectralMap f) : IsPatchClosed (range f) :=
  image_univ ▸ isPatchClosed_univ.image hf
theorem isPatchClosed_eq [PrespectralSpace Y] [T0Space Y] {f g : X → Y}
    (hf : IsSpectralMap f) (hg : IsSpectralMap g) :
    IsPatchClosed {x | f x = g x} :=
  @isClosed_eq _ _ (constructibleTopology Y) (constructibleTopology X)
    t2Space_constructibleTopology _ _ (continuous_patch hf) (continuous_patch hg)
theorem isSpectralMap_of_isInducing [SpectralSpace Y] {f : X → Y}
    (hf : IsInducing f) (hr : IsPatchClosed (range f)) : IsSpectralMap f :=
  ⟨hf.continuous, fun _ ho hc => by
    rw [hf.isCompact_iff, image_preimage_eq_inter_range]
    exact ((isPatchClosed_of_isOpen ho hc).inter hr).isCompact⟩
theorem spectralSpace_of_isEmbedding [SpectralSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (hr : IsPatchClosed (range f)) : SpectralSpace X := by
  have := hf.t0Space
  refine spectralSpace_of_subbasis
    (TopologicalSpace.IsTopologicalBasis.isInducing hf.isInducing PrespectralSpace.isTopologicalBasis).eq_generateFrom fun u => ?_
  obtain ⟨x, hx⟩ := isPatchClosed_iff_lim.mp hr (u.map f) range_mem_map
  refine ⟨x, ?_⟩
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  change f x ∈ s ↔ s ∈ u.map f
  rw [hx]
  exact isLimit_lim _ ho hc
theorem IsPatchClosed.isSpectralMap [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsSpectralMap (Subtype.val : s → X) :=
  isSpectralMap_of_isInducing .subtypeVal (by rwa [Subtype.range_val])
theorem IsPatchClosed.spectralSpace [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    SpectralSpace s :=
  spectralSpace_of_isEmbedding .subtypeVal (by rwa [Subtype.range_val])
theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)
theorem IsPatchClosed.isClosed [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    (hh : StableUnderSpecialization s) : IsClosed s := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨_, hy, h⟩ := hs.mem_closure_iff.mp hx
  exact hh h hy
theorem isPatchClosed_of_isCompact [PrespectralSpace X] {s : Set X} (hs : IsCompact s)
    (hh : StableUnderGeneralization s) : IsPatchClosed s := by
  refine isPatchClosed_iff.mpr fun x u hx hu => ?_
  obtain ⟨y, hy, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs u (le_principal_iff.mpr hu)
  exact hh (hx.specializes h) hy
theorem isPatchClosed_generalizations [PrespectralSpace X] (x : X) :
    IsPatchClosed {y | y ⤳ x} :=
  isPatchClosed_iff.mpr fun _ _ hy h => hy.specializes fun _ hs =>
    mem_of_superset h fun _ hz => mem_of_mem_nhds (hz hs)
theorem isEmbedding_of_specializes [SpectralSpace X] [PrespectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) (h : ∀ x y, f x ⤳ f y → x ⤳ y) :
    IsEmbedding f := by
  refine (isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp (hf.continuous.tendsto x))
    (le_iff_ultrafilter.mpr fun u hu => ?_)).isEmbedding
  exact (isLimit_lim u).le_nhds.trans (h _ _ (((isLimit_lim u).map hf).specializes
    (map_le_iff_le_comap.mpr hu)))
theorem subbasis_of_specializes [SpectralSpace X] {B : Set (Set X)}
    (hB : ∀ s ∈ B, IsOpen s ∧ IsCompact s)
    (h : ∀ x y, (∀ s ∈ B, y ∈ s → x ∈ s) → x ⤳ y) :
    ‹TopologicalSpace X› = generateFrom B := by
  refine ext_nhds fun x => ?_
  rw [nhds_generateFrom]
  refine le_antisymm (le_iInf₂ fun s ⟨hx, hs⟩ => le_principal_iff.mpr ((hB s hs).1.mem_nhds hx))
    (le_iff_ultrafilter.mpr fun u hu => (isLimit_lim u).le_nhds.trans (h _ _ fun s hs hx => ?_))
  exact (isLimit_lim u (hB s hs).1 (hB s hs).2).mpr
    (le_principal_iff.mp ((le_iInf₂_iff.mp hu) s ⟨hx, hs⟩))
end OAI.NumberTheory.Transcendence.Spectral
end
end
end

-- OAI.NumberTheory.Transcendence.Deep.RZ.Basic
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Set Filter Topology TopologicalSpace Spectral

public structure RZ (K : Type*) [Field K] where
  ring : ValuationSubring K
namespace RZ
variable {K L M : Type*} [Field K] [Field L] [Field M]
public def equiv : RZ K ≃ ValuationSubring K := ⟨ring, mk, fun _ => rfl, fun _ => rfl⟩
public def basic (x : K) : Set (RZ K) := {v | x ∈ v.1}
public instance : TopologicalSpace (RZ K) := generateFrom (range basic)
@[simp] theorem mem_basic {v : RZ K} {x : K} : v ∈ basic x ↔ x ∈ v.1 := Iff.rfl
theorem isOpen_basic (x : K) : IsOpen (basic x) :=
  isOpen_generateFrom_of_mem (mem_range_self _)
public def overSet (S : Set K) : Set (RZ K) := {v | S ⊆ v.1}
theorem mem_over {S : Set K} {v : RZ K} : v ∈ overSet S ↔ S ⊆ v.1 := Iff.rfl
theorem subbasis :
    (instTopologicalSpace : TopologicalSpace (RZ K)) = generateFrom (range basic) := rfl
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RZ K} :
    Continuous f ↔ ∀ x, IsOpen (f ⁻¹' basic x) := by
  rw [subbasis, continuous_generateFrom_iff, forall_mem_range]
theorem specializes_iff {v w : RZ K} : v ⤳ w ↔ w.1 ≤ v.1 := by
  rw [specializes_iff_subbasis subbasis, forall_mem_range]
  exact ⟨fun h x hx => h x hx, fun h _ hx => h hx⟩
public instance : T0Space (RZ K) := (t0Space_iff_inseparable _).mpr fun _ _ h =>
  equiv.injective (le_antisymm (specializes_iff.mp h.symm.specializes)
    (specializes_iff.mp h.specializes))
theorem basic_union_inv (x : K) : basic x ∪ basic (x⁻¹) = univ :=
  eq_univ_of_forall fun v => v.1.mem_or_inv_mem x
private theorem ufp (u : Ultrafilter (RZ K)) :
    ∃ v, ∀ s ∈ range basic, v ∈ s ↔ s ∈ u := by
  let V : ValuationSubring K :=
    { carrier := {x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}
      zero_mem' := show ∀ᶠ (v : RZ K) in u, (0 : K) ∈ v.1 from .of_forall fun v => v.1.zero_mem
      one_mem' := show ∀ᶠ (v : RZ K) in u, (1 : K) ∈ v.1 from .of_forall fun v => v.1.one_mem
      add_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.add_mem x y h.1 h.2
      mul_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.mul_mem x y h.1 h.2
      neg_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x} hx => hx.mono fun v h => v.1.neg_mem x h
      mem_or_inv_mem' := fun x => show basic x ∈ u ∨ basic x⁻¹ ∈ u from Ultrafilter.union_mem_iff.mp <| by
        rw [basic_union_inv]
        exact Filter.univ_mem }
  refine ⟨⟨V⟩, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact Iff.rfl
public instance : SpectralSpace (RZ K) := spectralSpace_of_subbasis subbasis ufp
theorem isCompact_basic (x : K) : IsCompact (basic x) :=
  isCompact_of_subbasis subbasis ufp (mem_range_self x)
theorem isPatchClosed_basic (x : K) : IsPatchClosed (basic x) :=
  isPatchClosed_of_isOpen (isOpen_basic x) (isCompact_basic x)
theorem isSpectralMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {f : X → RZ K} :
    IsSpectralMap f ↔ ∀ x, IsOpen (f ⁻¹' basic x) ∧ IsCompact (f ⁻¹' basic x) :=
  ⟨fun h x => ⟨(isOpen_basic x).preimage h.continuous,
      h.isCompact_preimage_of_isOpen (isOpen_basic x) (isCompact_basic x)⟩,
    fun h => isSpectralMap_of_subbasis subbasis (forall_mem_range.mpr h)⟩
theorem over_eq (S : Set K) : overSet S = ⋂ x ∈ S, basic x :=
  ext fun _ => by rw [mem_iInter₂]; exact Iff.rfl
theorem isPatchClosed_over (S : Set K) : IsPatchClosed (overSet S) := by
  rw [over_eq]
  exact isPatchClosed_iInter fun x => isPatchClosed_iInter fun _ => isPatchClosed_basic x
public instance (S : Set K) : SpectralSpace (overSet S) := (isPatchClosed_over S).spectralSpace
theorem isCompact_over (S : Set K) : IsCompact (overSet S) :=
  (isPatchClosed_over S).isCompact
theorem isOpen_over {S : Set K} (hS : S.Finite) : IsOpen (overSet S) := by
  rw [over_eq]
  exact hS.isOpen_biInter fun x _ => isOpen_basic x
@[simp] theorem over_empty : overSet (∅ : Set K) = univ :=
  ext fun _ => iff_of_true (empty_subset _) trivial
@[simp] theorem over_singleton (x : K) : overSet {x} = basic x :=
  ext fun _ => singleton_subset_iff
theorem over_union (S T : Set K) : overSet (S ∪ T) = overSet S ∩ overSet T :=
  ext fun _ => union_subset_iff
theorem over_insert (x : K) (S : Set K) : overSet (insert x S) = basic x ∩ overSet S :=
  ext fun _ => insert_subset_iff
theorem over_anti : Antitone (overSet (K := K)) :=
  fun _ _ h _ hv => subset_trans h hv
theorem over_stableUnderGeneralization (S : Set K) : StableUnderGeneralization (overSet S) :=
  fun _ _ h hv _ hx => specializes_iff.mp h (hv hx)
theorem basis : IsTopologicalBasis (overSet '' {S : Set K | S.Finite}) := by
  refine (isTopologicalBasis_of_subbasis (subbasis (K := K))).of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨_, h, rfl⟩; exact isOpen_over h
  · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    rw [← image_univ] at hf'
    obtain ⟨S, -, hS, rfl⟩ := hf.exists_subset_finite_image_eq hf'
    exact ⟨S, hS, (over_eq S).trans (sInter_image _ _).symm⟩
theorem hasBasis_nhds (v : RZ K) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v ∈ overSet S) overSet := by
  refine hasBasis_iff.mpr fun t => ?_
  rw [basis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hv, h⟩; exact ⟨S, ⟨hS, hv⟩, h⟩
  · rintro ⟨S, ⟨hS, hv⟩, h⟩; exact ⟨_, ⟨S, hS, rfl⟩, hv, h⟩
theorem hasBasis_nhds_sub {U : Set (RZ K)} (v : U) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v.1 ∈ overSet S) (fun S => Subtype.val ⁻¹' overSet S) := by
  rw [nhds_subtype]
  exact (hasBasis_nhds _).comap _
public def generic : RZ K := ⟨⊤⟩
theorem generic_spec (v : RZ K) : generic ⤳ v :=
  specializes_iff.mpr (show _ ≤ ⊤ from le_top)
public instance : IrreducibleSpace (RZ K) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (generic_spec v) (mem_univ v)).isIrreducible
public def genericOver (S : Set K) : overSet S := ⟨generic, fun _ _ => trivial⟩
theorem genericOver_spec {S : Set K} (v : overSet S) : genericOver S ⤳ v :=
  IsInducing.subtypeVal.specializes_iff.mp (generic_spec v.1)
public instance (S : Set K) : IrreducibleSpace (overSet S) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (genericOver_spec v) (mem_univ v)).isIrreducible
public def restrict (f : K →+* L) : C(RZ L, RZ K) where
  toFun v := ⟨v.1.comap f⟩
  continuous_toFun := continuous_iff.mpr (fun x => isOpen_basic (f x))
@[simp] theorem restrict_ring (f : K →+* L) (v : RZ L) :
    (restrict f v).1 = v.1.comap f := rfl
@[simp] theorem restrict_id : restrict (RingHom.id K) = ContinuousMap.id (RZ K) := rfl
@[simp] theorem restrict_comp (f : K →+* L) (g : L →+* M) :
    restrict (g.comp f) = (restrict f).comp (restrict g) := rfl
@[simp] theorem restrict_preimage_basic (f : K →+* L) (x : K) :
    restrict f ⁻¹' basic x = basic (f x) := rfl
@[simp] theorem restrict_preimage_over (f : K →+* L) (S : Set K) :
    restrict f ⁻¹' overSet S = overSet (f '' S) :=
  Set.ext fun _ => by
    rw [mem_preimage, mem_over, mem_over, image_subset_iff]
    exact Iff.rfl
theorem isSpectralMap_restrict (f : K →+* L) : IsSpectralMap (restrict f) :=
  isSpectralMap_iff.mpr fun x => ⟨isOpen_basic (f x), isCompact_basic (f x)⟩
public def map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    C(overSet T, overSet S) where
  toFun v := ⟨restrict f v.1, fun _ hx => v.2 (h hx)⟩
  continuous_toFun := ((restrict f).continuous.comp continuous_subtype_val).subtype_mk _
@[simp] theorem map_val {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T)
    (v : overSet T) : (map f h v).1 = restrict f v.1 := rfl
theorem isSpectralMap_map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    IsSpectralMap (map f h) :=
  isSpectralMap_of_comp .subtypeVal
    ((isSpectralMap_restrict f).comp (isPatchClosed_over T).isSpectralMap)
section
open ValuationSubring
variable {A : ValuationSubring K} {B : ValuationSubring L}
theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 0 3
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx
public def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.2)
@[simp] theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl
public instance (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl
theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩
end
theorem restrict_surjective (f : K →+* L) : Function.Surjective (restrict f) := fun v =>
  let ⟨W, h⟩ := exists_extension f v.1
  ⟨⟨W⟩, equiv.injective h⟩
theorem map_surjective (f : K →+* L) (S : Set K) :
    Function.Surjective (map f (mapsTo_image f S)) := by
  intro v
  obtain ⟨w, hw⟩ := restrict_surjective f v.1
  have : w ∈ overSet (f '' S) := by
    rw [← restrict_preimage_over, mem_preimage, hw]
    exact v.2
  exact ⟨⟨w, this⟩, Subtype.ext hw⟩
public def regular (U : Set (RZ K)) : Subring K where
  carrier := {x | ∀ v ∈ U, x ∈ v.1}
  zero_mem' v _ := v.1.zero_mem
  one_mem' v _ := v.1.one_mem
  add_mem' ha hb v hv := v.1.add_mem _ _ (ha v hv) (hb v hv)
  neg_mem' ha v hv := v.1.neg_mem _ (ha v hv)
  mul_mem' ha hb v hv := v.1.mul_mem _ _ (ha v hv) (hb v hv)
theorem mem_regular {U : Set (RZ K)} {x : K} :
    x ∈ regular U ↔ ∀ v ∈ U, x ∈ v.1 := Iff.rfl
theorem regular_anti : Antitone (regular (K := K)) :=
  fun _ _ h _ hx v hv => hx v (h hv)
theorem over_regular {U : Set (RZ K)} {S : Set K} :
    U ⊆ overSet S ↔ S ⊆ regular U :=
  ⟨fun h _ hx _ hv => h hv hx, fun h _ hv _ hx => h hx _ hv⟩
theorem subset_regular_over (S : Set K) : S ⊆ regular (overSet S) :=
  over_regular.mp subset_rfl
theorem over_regular_over (S : Set K) : overSet (regular (overSet S) : Set K) = overSet S :=
  (over_anti (subset_regular_over S)).antisymm (over_regular.mpr subset_rfl)
@[simp] theorem over_closure (S : Set K) :
    overSet (Subring.closure S : Set K) = overSet S :=
  Set.ext fun v => Subring.closure_le (t := v.1.toSubring)
theorem regular_over_eq (S : Set K) :
    regular (overSet S) = (integralClosure (Subring.closure S) K).toSubring := by
  rw [← iInf_valuationSubring_superset]
  refine SetLike.ext fun x => ?_
  rw [mem_regular, Subring.mem_iInf]
  exact ⟨fun h v => h ⟨v.1⟩ v.2, fun h v hv => h ⟨v.1, hv⟩⟩
theorem mem_regular_over {S : Set K} {x : K} :
    x ∈ regular (overSet S) ↔ IsIntegral (Subring.closure S) x := by
  rw [regular_over_eq]
  exact mem_integralClosure_iff _ _
theorem mem_regular_over_subring {S : Subring K} {x : K} :
    x ∈ regular (overSet (S : Set K)) ↔ IsIntegral S x := by
  rw [mem_regular_over, Subring.closure_eq]
@[simp] theorem regular_over_valuation (V : ValuationSubring K) :
    regular (overSet (V : Set K)) = V.toSubring :=
  le_antisymm (fun _ hx => hx ⟨V⟩ (fun _ h => h)) (subset_regular_over (V : Set K))
theorem regular_restrict (f : K →+* L) (U : Set (RZ L)) :
    regular (restrict f '' U) = (regular U).comap f := by
  refine SetLike.ext fun x => ?_
  rw [mem_regular, forall_mem_image]
  exact Iff.rfl
theorem regular_restrict_over (f : K →+* L) (S : Set K) :
    regular (overSet S) = (regular (overSet (f '' S))).comap f := by
  rw [← regular_restrict, ← restrict_preimage_over,
    image_preimage_eq _ (restrict_surjective f)]
end RZ
end OAI.NumberTheory.Transcendence
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
section
namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog
variable {K : Type} [Field K]
lemma dual_test (O : ValuationSubring K) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (hv : ∀ x, v x ≤ 1 → x ∈ O)
    {M : Type} [AddCommGroup M] [Module K M] [Module O M] [IsScalarTower O K M]
    (S : Submodule O M)
    {ι : Type} (s : Finset ι) (x : ι → M) (hx : ∀ i ∈ s, x i ∈ S)
    (m : M)
    (hm : ∀ (f : M →ₗ[K] K) (c : Γ), (∀ i ∈ s, v (f (x i)) ≤ c) → v (f m) ≤ c) :
    m ∈ S := by
  classical
  induction s using Finset.strongInductionOn generalizing x m with
  | _ s ih =>
    by_cases h : m = 0
    · exact h ▸ S.zero_mem
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K h
    have hpos := v.pos_iff.mpr hf
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      exact hpos.not_ge (hm f _ (by simp)))
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (f (x i))) hs
    have hfm := hm f _ hmax
    have hjpos := hpos.trans_le hfm
    let p := LinearMap.id - f.smulRight ((f (x j))⁻¹ • x j)
    have pe (a) : p a = a - (f a / f (x j)) • x j := by
      rw [div_eq_mul_inv, ← smul_smul]
      rfl
    have pj : p (x j) = 0 := by
      rw [pe, div_self (v.pos_iff.mp hjpos), one_smul, sub_self]
    have ps (a) (ha : v (f a) ≤ v (f (x j))) : p a ∈ S ↔ a ∈ S := by
      have hr : f a / f (x j) ∈ O :=
        hv _ (by rwa [map_div₀, div_le_one₀ hjpos])
      rw [pe, show f a / _ = algebraMap O K ⟨_, hr⟩ from rfl,
        IsScalarTower.algebraMap_smul, S.sub_mem_iff_left (S.smul_mem _ (hx j hj))]
    refine (ps m hfm).mp (ih _ (Finset.erase_ssubset hj) (p ∘ x) ?_ _ ?_)
    · intro i hi
      exact (ps _ (hmax _ (Finset.mem_of_mem_erase hi))).mpr
        (hx _ (Finset.mem_of_mem_erase hi))
    · intro g c hgc
      refine hm (g.comp p) c (fun i hi => ?_)
      by_cases hij : i = j
      · rw [LinearMap.comp_apply, hij, pj, map_zero, map_zero]
        exact zero_le
      exact hgc i (Finset.mem_erase.mpr ⟨hij, hi⟩)
open OAI.NumberTheory.Transcendence
variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

lemma map_sum_pull (P : ValuationSubring L) {ι : Type} (s : Finset ι)
    (a : ι → (ValuationSubring.comap P (algebraMap K L))) (x : ι → K) :
    (KaehlerDifferential.map k k K L) (∑ i ∈ s, a i • dlog k (x i)) =
      ∑ i ∈ s, (RZ.valuationMap (B := P) (algebraMap K L) le_rfl) (a i) • dlog k (algebraMap K L (x i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← IsScalarTower.algebraMap_smul K, map_smul, map_dlog,
    ← IsScalarTower.algebraMap_smul L, ← IsScalarTower.algebraMap_smul L ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl) _)]
  rfl
lemma dlog_isLog (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) :
    IsLog O (dlog k) where
  zero := dlog_zero k
  mul := dlog_mul k
  add x y := by
    have h (z : O) : z • dlog k (z : K) = KaehlerDifferential.D k K z := by
      rw [← IsScalarTower.algebraMap_smul K, ValuationSubring.algebraMap_apply, self_smul_dlog]
    rw [h, h, h, AddMemClass.coe_add, map_add]
variable [CharZero k]
lemma val_nat (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (i : ℕ) : O.valuation ((i : K) + 1) = 1 := by
  let f := (algebraMap k K).codRestrict O hk
  have hu : IsUnit (f (i.succ : k)) :=
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).map f
  have h : O.valuation (algebraMap k K i.succ) = 1 := (O.valuation_eq_one_iff _).mp hu
  rwa [map_natCast, Nat.cast_succ] at h
omit [CharZero k] in
lemma up_hyp (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (x) : algebraMap k L x ∈ P := by
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hk x
lemma descend (P : ValuationSubring L)
    {ι : Type} (x : ι → Ω[K⁄k]) (ω : Ω[K⁄k])
    (h : (KaehlerDifferential.map k k K L) ω ∈ Submodule.span P (Set.range ((KaehlerDifferential.map k k K L) ∘ x))) :
    ω ∈ Submodule.span ((ValuationSubring.comap P (algebraMap K L))) (Set.range x) := by
  rw [← Set.image_univ] at h
  obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun P).mp h
  refine dual_test _ (P.valuation.comap (algebraMap K L))
    (fun y => (P.valuation_le_one_iff _).mp) (Submodule.span _ (Set.range x)) t x
    (fun i _ => Submodule.subset_span ⟨_, rfl⟩) ω ?_
  intro f c hfc
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  obtain ⟨g, hg⟩ := exists_extend_dual L ((Algebra.linearMap K L).comp f)
  change ∀ z, g ((KaehlerDifferential.map k k K L) z) = algebraMap K L (f z) at hg
  change P.valuation (algebraMap K L (f ω)) ≤ _
  rw [← hg, ← ha, map_sum]
  refine P.valuation.map_sum_le (fun i _ => ?_)
  rw [Function.comp_apply, ← IsScalarTower.algebraMap_smul L, map_smul, hg, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans (hfc i i.property)
lemma restrict_aux [IsAlgClosed L] {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E L] [IsScalarTower k E K] [IsScalarTower E K L] [IsScalarTower k E L]
    (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k ((ValuationSubring.comap P (algebraMap K L))))
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span ((ValuationSubring.comap P (algebraMap K L))) (Set.range (fun x => dlog k (algebraMap E K x))) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  have eq : (KaehlerDifferential.map k k K L) ∘ (fun x => dlog k (algebraMap E K x)) =
      (fun x => dlog k (algebraMap E L x)) := by
    ext x
    rw [Function.comp_apply, map_dlog, ← IsScalarTower.algebraMap_apply]
  apply descend P
  rw [eq]
  refine (dlog_isLog k P).eliminate (val_nat P (up_hyp P hk))
    LinearMap.id (fun _ => rfl) _ ?_ ?_
  · rw [logLattice, ← Set.image_univ] at h
    obtain ⟨t, _, a, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
    rw [map_sum_pull P _ a Subtype.val]
    exact sum_mem (fun _ _ => Submodule.smul_mem _ _ (dlog_mem k P _))
  · rw [← eq, LinearMap.id_apply]
    let V := Submodule.span L (Set.range ((KaehlerDifferential.map k k K L) ∘ (fun x => dlog k (algebraMap E K x))))
    change ω ∈ (V.restrictScalars K).comap (KaehlerDifferential.map k k K L)
    refine Submodule.span_le.mpr ?_ h'
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩
open IsLocalRing
lemma OrderMap.zero {P : ValuationSubring L} {κ : Type} [Field κ] {ord : L → κ}
    (ho : OrderMap P ord) : ord 0 = 0 :=
  ho.vanishes _ P.zero_mem (by rw [inv_zero]; exact P.zero_mem)
lemma residue_closed [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k L x ∈ P)
    (ord : L → ResidueField P) (ho : OrderMap P ord)
    {ι : Type} (s : Finset ι) (a : ι → P) (x : ι → L)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, residue P (a i) * ord (x i) = 0 := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  let l (z) := (dlog k z, ord z)
  have van (z : P) : z • ord z = 0 := by
    rw [Algebra.smul_def]
    by_cases hz : z ∈ maximalIdeal P
    · exact mul_eq_zero.mpr (.inl ((residue_eq_zero_iff z).mpr hz))
    have he := (P.valuation_eq_one_iff z).mp (not_not.mp hz)
    exact mul_eq_zero.mpr (.inr (ho.vanishes _ z.property
      (by rw [← P.valuation_le_one_iff, map_inv₀, he, inv_one])))
  have hl : IsLog P l := by
    refine ⟨Prod.ext (dlog_zero k) ho.zero,
      fun hy hz => Prod.ext (dlog_mul k hy hz) (ho.mul _ _ hy hz),
      fun y z => Prod.ext ((dlog_isLog k P).add y z) ?_⟩
    change (y + z) • ord ((y + z : P) : L) = y • ord y + z • ord z
    rw [van, van, van, add_zero]
  let m := ∑ i ∈ s, a i • l (x i)
  have he := hl.eliminate (E := k) (val_nat P hk) (LinearMap.fst P _ _) (fun _ => rfl) m
    (sum_mem (fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (by
      unfold m
      rw [LinearMap.fst_apply, Prod.fst_sum]
      rw [show (∑ i ∈ s, (a i • l (x i)).1) = 0 from h]
      exact zero_mem _)
  have hz : m ∈ (LinearMap.snd P _ _).ker := by
    refine Submodule.span_le.mpr ?_ he
    rintro _ ⟨z, rfl⟩
    exact ho.vanishes _ (hk z) (by rw [← map_inv₀]; exact hk _)
  have : m.2 = 0 := hz
  unfold m at this
  simp only [Prod.snd_sum, Prod.smul_snd, l, Algebra.smul_def] at this
  exact this
variable {κ : Type} [Field κ]
open Additive in
lemma extend_order [CharZero κ] (P : ValuationSubring L)
    (ord : K → κ) (ho : OrderMap ((ValuationSubring.comap P (algebraMap K L))) ord) :
    ∃ ord', OrderMap P ord' ∧ ∀ x, ord' (algebraMap K L x) = ord x := by
  let f := MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)
  let g : Additive Kˣ →+ κ := {
    toFun := fun a => ord (toMul a : Kˣ)
    map_zero' := ho.vanishes 1 (one_mem _) (by rw [inv_one]; exact one_mem _)
    map_add' := fun a b => ho.mul _ _ (toMul a : Kˣ).ne_zero (toMul b).ne_zero
  }
  obtain ⟨ord', ho', he⟩ := order_extend (O := P) f g (by
    intro a ha
    obtain ⟨h1, h2⟩ := (val_eq_one_iff _ (toMul (f a)).ne_zero).mp ha
    refine ho.vanishes (toMul a : Kˣ) h1 ?_
    rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2)
  refine ⟨ord', ho', fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, ho'.zero, ho.zero]
  exact he (ofMul (Units.mk0 x hx))
lemma residue_aux [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k K x ∈ (ValuationSubring.comap P (algebraMap K L)))
    (red : ((ValuationSubring.comap P (algebraMap K L))) →+* κ) [IsLocalHom red]
    (ord : K → κ) (ho : OrderMap ((ValuationSubring.comap P (algebraMap K L))) ord)
    {ι : Type} (s : Finset ι) (a : ι → (ValuationSubring.comap P (algebraMap K L))) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0 := by
  by_contra hn
  let := (ResidueField.lift red).toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ResidueField ((ValuationSubring.comap P (algebraMap K L)))) hn
  let g := ResidueField.map ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl))
  have hfg b z : g (f (red b * z)) = residue P ((RZ.valuationMap (B := P) (algebraMap K L) le_rfl) b) * g (f z) := by
    have e : red b * z = residue ((ValuationSubring.comap P (algebraMap K L))) b • z := rfl
    rw [e, map_smul, smul_eq_mul, map_mul, ResidueField.map_residue]
  have := residue_char_zero k (up_hyp P hk) (residue P)
  obtain ⟨ord', ho', he⟩ := extend_order P (fun y => g (f (ord y))) (by
    constructor
    · intro y hy hy'
      rw [ho.vanishes y hy hy', map_zero, map_zero]
    · intro y z hy hz
      rw [ho.mul _ _ hy hz, map_add, map_add])
  have hr := residue_closed P (up_hyp P hk) ord' ho' s (fun i => (RZ.valuationMap (B := P) (algebraMap K L) le_rfl) (a i))
    (fun i => algebraMap K L (x i)) (by rw [← map_sum_pull P s a x, h, map_zero])
  apply hf
  apply g.injective
  simpa only [map_sum, hfg, map_zero, he] using hr
end Dlog
public theorem dlogIsometry : DlogIsometry := by
  constructor
  · intro k E K _ _ _ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    exact Dlog.restrict_aux P
  · intro k K κ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    intro hk red _ ord hz hm ι s a x h
    exact Dlog.residue_aux P hk red ord ⟨hz, hm⟩ s a x h
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.MultilinearForms
section
section
open MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
public def SlopeInequality : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, FiniteDimensional K (E i)]
    (m : ∀ i, AdelicMetric G (E i)), (∀ i, (m i).Good) →
  ∀ (r : ι → ℝ), (∀ i, (m i).MinGE (r i)) →
  ∀ (t : MultilinearMap K E K), t ≠ 0 →
  ∀ (g : V → ℝ), Integrable g G.μ →
  (∀ᵐ v ∂G.μ, ∀ x, G.abs v (t x) ≤ Real.exp (g v) * ∏ i, m i v (x i)) →
  ∑ i, r i ≤ ∫ v, g v ∂G.μ
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.Algebraicity
section
section
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K]
public def UltrametricSeminorm.Strict {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]
    (p : UltrametricSeminorm v E) : Prop :=
  ∀ x, x ≠ 0 → ∀ c : ℝ, 1 < c → ∃ a : K, p x ≤ v a ∧ v a < c * p x
public def Foliation.Transfer : Prop :=
  ∀ (k K V : Type) [Field k] [Field K] [Algebra k K] [CharZero K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (m : AdelicMetric G (Derivation k K K)),
    m.Good →
    (∀ᵐ v ∂G.μ, (m v).Strict ∧
      (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
      (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1)) →
    (∀ (I : Type) [Fintype I] (x : I → K), AlgebraicIndependent k x →
      ∀ S : Submodule K (Derivation k K K),
        (∀ D : Derivation k K K, D ∈ S ↔ ∀ i, D (x i) = 0) →
        (m.sub S).deg ≤ m.deg) →
    m.MinGE 0
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeCriterion
section
section
open MeasureTheory Module
namespace OAI.NumberTheory.Vojta.Geometry
public def TangentBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∃ m : AdelicMetric G (Derivation k K K), m.Good ∧ m.MinGE 0 ∧
      ∀ᵐ v ∂G.μ, (∀ D, D ≠ 0 → ∀ c : ℝ, 1 < c →
        ∃ a, m v D ≤ G.abs v a ∧ G.abs v a < c * m v D) ∧
        ∀ D c, m v D ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.Wronskian
section
noncomputable section
open Module Function
namespace OAI.NumberTheory.Vojta.Geometry.Foliation
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {P : Submodule K (Derivation k K K)} {ι : Type}
public def constants (P : Submodule K (Derivation k K K)) :
    IntermediateField k K where
  carrier := {x | ∀ d : P, d.1 x = 0}
  add_mem' hx hy d := by rw [map_add, hx d, hy d, add_zero]
  mul_mem' hx hy d := by rw [Derivation.leibniz, hx d, hy d]; simp
  algebraMap_mem' x d := by simp
  inv_mem' x hx d := by rw [Derivation.leibniz_inv, hx d]; simp
public def Involutive (P : Submodule K (Derivation k K K)) : Prop :=
  ∀ d e : P, ⁅d.1, e.1⁆ ∈ P
section Multi
variable [Finite ι] {E : Type} [AddCommGroup E] [Module K E]
public lemma exists_on_generators (m : MultilinearMap K (fun _ : ι ↦ E) K)
    (s : ι → Set E) (x : ι → E) (hx : ∀ i, x i ∈ Submodule.span K (s i))
    (h : m x ≠ 0) : ∃ y : ι → E, (∀ i, y i ∈ s i) ∧ m y ≠ 0 := by
  classical
  cases nonempty_fintype ι
  suffices ∀ S : Finset ι, ∃ y : ι → E, (∀ i ∈ S, y i ∈ s i) ∧
      (∀ i ∉ S, y i = x i) ∧ m y ≠ 0 by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp, h⟩
  | @insert i S hi ih =>
    obtain ⟨y, hy, hy', h⟩ := ih
    obtain ⟨z, hz, h⟩ : ∃ z ∈ s i, m (update y i z) ≠ 0 := by
      by_contra! bad
      have mem := Submodule.span_le (p := LinearMap.ker (m.toLinearMap y i)) |>.mpr
        (show s i ⊆ _ from fun z hz ↦ bad z hz)
      exact h (by simpa [← hy' i hi] using show m (update y i (x i)) = 0 from mem (hx i))
    refine ⟨_, ?_, ?_, h⟩ <;> intro j hj <;> by_cases hj' : j = i <;> simp_all [update_of_ne]
end Multi
variable (P)
public def row (f : ι → K) : List P → ι → K
| [] => f
| d :: l => fun i ↦ d.val (row f l i)
variable (f : ι → K)
private def lower (n : ℕ) :=
  Submodule.span K {x | ∃ l, x = row P f l ∧ l.length < n}
private lemma row_lower (l : List P) {n} (h : l.length < n) :
    row P f l ∈ lower P f n := Submodule.subset_span ⟨l, rfl, h⟩
private lemma lower_mono : Monotone (lower P f) := by
  intro n m h
  refine Submodule.span_mono ?_
  rintro _ ⟨l, rfl, hl⟩
  exact ⟨l, rfl, hl.trans_le h⟩
private lemma diff_lower (d : P) {n : ℕ} {x : ι → K} (hx : x ∈ lower P f n) :
    (fun i ↦ d.val (x i)) ∈ lower P f (n+1) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, rfl, hl⟩ := h
    exact row_lower P f (d :: l) (by simpa using hl)
  | zero => simp only [Pi.zero_apply, map_zero]; exact (lower P f _).zero_mem
  | add _ _ _ _ hx hy => simp only [Pi.add_apply, map_add]; exact add_mem hx hy
  | smul a x h hx =>
    have hy := Submodule.smul_mem (lower P f _) (d.val a) (lower_mono P f n.le_succ h)
    convert! add_mem (Submodule.smul_mem _ a hx) hy using 1
    ext; simp [Derivation.leibniz, mul_comm]
private lemma push (d : P) {n : ℕ} (a : K) {x y : ι → K}
    (hy : y ∈ lower P f (n+1)) (h : x - a • y ∈ lower P f n) :
    (fun i ↦ d.val (x i)) - a • (fun i ↦ d.val (y i)) ∈ lower P f (n+1) := by
  convert! add_mem (diff_lower P f d h) (Submodule.smul_mem _ (d.val a) hy) using 1
  ext; simp [Derivation.leibniz]; ring
private lemma row_smul_fun (a : K) (l : List P) :
    row P (a • f) l - a • row P f l ∈ lower P f l.length := by
  induction l with
  | nil => simp [row]
  | cons d l ih => exact push P f d a (row_lower P f l (Nat.lt_succ_self _)) ih
private lemma row_add (l r : List P) (x y : P) :
    row P f (l ++ (x+y) :: r) = row P f (l ++ x :: r) + row P f (l ++ y :: r) := by
  induction l with
  | nil => ext; simp [row]
  | cons d l ih => ext; simp [row, ih]
private lemma row_smul_dir (l r : List P) (a : K) (x : P) :
    row P f (l ++ (a • x) :: r) - a • row P f (l ++ x :: r) ∈
      lower P f (l ++ x :: r).length := by
  induction l with
  | nil =>
    simp only [List.nil_append, row]
    convert! (lower P f _).zero_mem using 1
    ext; simp
  | cons d l ih => exact push P f d a (row_lower P f _ (Nat.lt_succ_self _)) ih
private lemma row_perm (hP : Involutive P) {l r : List P} (h : l.Perm r) :
    row P f l - row P f r ∈ lower P f l.length := by
  induction h with
  | nil => simp
  | cons d h ih =>
    convert! diff_lower P f d ih using 1
    ext; simp [row]
  | swap x y l =>
    let b : P := ⟨_, hP y x⟩
    convert! row_lower P f (b :: l) (show (b :: l).length < (y :: x :: l).length by simp) using 1
  | trans h _ ih ij =>
    rw [← h.length_eq] at ij
    simpa only [sub_add_sub_cancel] using add_mem ih ij
variable [Fintype ι] [DecidableEq ι]
private abbrev det : MultilinearMap K (fun _ : ι ↦ ι → K) K :=
  Matrix.detRowAlternating.toMultilinearMap
public def wr (w : ι → List P) : K :=
  (Matrix.of fun i ↦ row P f (w i)).det
private def Vanish (n : ℕ) : Prop :=
  ∀ w : ι → List P, (∑ i, (w i).length) < n → wr P f w = 0
private lemma det_zero (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (j : ι) (hj : x j ∈ lower P f (n j)) :
    det x = 0 := by
  by_contra hn
  let m i := if i = j then n i else n i + 1
  have hx' (i) : x i ∈ lower P f (m i) := by
    by_cases he : i = j
    · simpa [m, he] using hj
    · simpa [m, he] using hx i
  obtain ⟨y, hy, hn⟩ := exists_on_generators det _ x hx' hn
  choose w hw hl using hy
  apply hn
  rw [funext hw]
  apply h
  refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, by simpa [m] using hl j⟩
  intro i _
  have := hl i
  unfold m at this
  split at this <;> omega
private lemma det_congr (n : ι → ℕ) (h : Vanish P f (∑ i, n i)) {x y : ι → ι → K}
    (hx : ∀ i, x i ∈ lower P f (n i + 1)) (hy : ∀ i, y i - x i ∈ lower P f (n i)) :
    det y = det x := by
  rw [← sub_add_cancel y x, MultilinearMap.map_add_univ, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    refine det_zero P f n h ?_ j (by simpa [hj] using hy j)
    intro i
    by_cases hi : i ∈ s
    · simpa [hi] using lower_mono P f (Nat.le_succ _) (hy i)
    · simpa [hi] using hx i
  · simp
private lemma split_word {α : Type} {n : ℕ} (v : Fin n → α) (i : Fin n) :
    ∃ l r, ∀ x, List.ofFn (update v i x) = l ++ x :: r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨[], List.ofFn (fun i ↦ v i.succ), fun x ↦ by simp [List.ofFn_succ]⟩
    | succ i =>
      obtain ⟨l, r, hr⟩ := ih (fun i ↦ v i.succ) i
      refine ⟨v 0 :: l, r, fun x ↦ ?_⟩
      rw [List.ofFn_succ, List.cons_append, ← hr]
      have : (fun j ↦ update v i.succ x j.succ) = update (fun i ↦ v i.succ) i x := by
        ext j
        by_cases e : j = i
        · simp [e]
        · simp [update_of_ne, e]
      rw [this]
      simp [update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
section
variable (n : ι → ℕ)
private def rows (v : (Σ i, Fin (n i)) → P) (i : ι) : ι → K :=
  row P f (List.ofFn (fun j ↦ v ⟨i, j⟩))
omit [Fintype ι] in
private lemma rows_update (v : (Σ i, Fin (n i)) → P) (j : Σ i, Fin (n i)) (x : P) :
    rows P f n (update v j x) = update (rows P f n v) j.1
      (row P f (List.ofFn (update (fun t ↦ v ⟨j.1, t⟩) j.2 x))) := by
  unfold rows
  funext i
  by_cases h : i = j.1
  · subst i
    rw [update_self]
    congr 2
    funext k
    cases j
    simp [update_apply]
  · rw [update_of_ne h]
    congr 2
    funext k
    exact update_of_ne (fun e ↦ h (congrArg Sigma.fst e)) _ _
private def tensor (h : Vanish P f (∑ i, n i)) :
    MultilinearMap K (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K := .mk'
  (fun v ↦ det (rows P f n v))
  (by
    intro v j x y
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    simp only [rows_update, hl, row_add, MultilinearMap.map_update_add])
  (by
    intro v j a x
    obtain ⟨l, r, hl⟩ := split_word (fun t ↦ v ⟨j.1, t⟩) j.2
    have hlen : (l ++ x :: r).length = n j.1 := by rw [← hl, List.length_ofFn]
    rw [rows_update, rows_update, hl, hl, ← det.map_update_smul]
    apply det_congr P f n h
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self]
        exact Submodule.smul_mem _ _ (row_lower _ _ _ (by rw [hlen]; omega))
      · rw [update_of_ne hi]
        exact row_lower _ _ _ (by simp)
    · intro i
      by_cases hi : i = j.1
      · rw [hi, update_self, update_self]
        rw [← hlen]
        exact row_smul_dir P f l r a x
      · rw [update_of_ne hi, update_of_ne hi, sub_self]
        exact Submodule.zero_mem _)
end
private lemma independent (hf : LinearIndependent (constants P) f)
    (s : Finset ι) (c : ι → K) (hc : ∀ i ∉ s, c i = 0)
    (h : ∀ l, ∑ i, c i * row P f l i = 0) : ∀ i, c i = 0 := by
  induction s using Finset.strongInductionOn generalizing c with | _ s ih =>
  intro i
  by_contra hi
  have hi' : i ∈ s := by_contra fun he ↦ hi (hc i he)
  let b j := (c i)⁻¹ * c j
  have bi : b i = 1 := inv_mul_cancel₀ hi
  have hb l : ∑ j, b j * row P f l j = 0 := by
    simp [b, mul_assoc, ← Finset.mul_sum, h]
  have db (d : P) : ∀ j, d.val (b j) = 0 := by
    apply ih _ (Finset.erase_ssubset hi')
    · intro j hj
      by_cases he : j = i
      · simp [he, bi]
      · have : j ∉ s := by simpa [he] using hj
        simp [b, hc j this]
    · intro l
      have := congrArg (d.val ·) (hb l)
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero,
        Finset.sum_add_distrib] at this
      change (∑ x, b x * row P f (d :: l) x) + _ = 0 at this
      rw [hb (d :: l), zero_add] at this
      simpa [mul_comm] using this
  let v (j) : constants P := ⟨b j, fun d ↦ db d j⟩
  have he : b i = 0 :=
    congrArg Subtype.val ((Fintype.linearIndependent_iff.mp hf) v (hb []) i)
  exact one_ne_zero (bi.symm.trans he)
public lemma exists_wr (hf : LinearIndependent (constants P) f) : ∃ w, wr P f w ≠ 0 := by
  have hs : Submodule.span K (Set.range (row P f)) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine le_bot_iff.mp ?_
    intro v hv
    let c i := v (Pi.basisFun K ι i)
    have eq (x : ι → K) : ∑ i, c i * x i = v x := by
      have := congrArg (v ·) ((Pi.basisFun K ι).sum_repr x)
      simpa [map_sum, c, mul_comm] using this
    have hc : ∀ i, c i = 0 := by
      apply independent P f hf Finset.univ c (by simp)
      intro l
      rw [eq]
      exact Submodule.mem_dualAnnihilator _ |>.mp hv _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [Submodule.mem_bot]
    ext x
    simp [← eq, hc]
  let x := (1 : Matrix ι ι K)
  have hx : det x ≠ 0 := show x.det ≠ 0 by simp [x]
  obtain ⟨y, hy, hn⟩ := exists_on_generators det (fun _ ↦ Set.range (row P f)) x (by simp [hs]) hx
  choose w hw using hy
  exact ⟨w, by rwa [← funext hw] at hn⟩
private lemma no_perm (hP : Involutive P) (w : ι → List P)
    (h : Vanish P f (∑ i, (w i).length)) (hn : wr P f w ≠ 0)
    (i j : ι) (hp : (w i).Perm (w j)) : i = j := by
  by_contra hij
  apply hn
  let x := row P f ∘ w
  change det x = 0
  calc
    _ = det (update x i (x j)) := by
      symm
      refine det_congr P f _ h (fun m ↦ row_lower _ _ _ (by exact Nat.lt_succ_self _)) ?_
      intro m
      by_cases hm : m = i
      · rw [hm, update_self, hp.length_eq]
        exact row_perm P f hP hp.symm
      · rw [update_of_ne hm, sub_self]
        exact Submodule.zero_mem _
    _ = 0 := Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [Ne.symm hij]) hij
private lemma count_low [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card {i // n i < m} ≤ m ^ finrank K P := by
  let b := Module.finBasis K P
  obtain ⟨y, hy, hny⟩ := exists_on_generators (tensor P f n h) (fun _ ↦ Set.range b) v
    (fun i ↦ by rw [b.span_eq]; trivial) hn
  choose c hc using hy
  rw [← funext hc] at hny
  let words i := List.ofFn fun t ↦ c ⟨i, t⟩
  let w i := List.ofFn fun t ↦ b (c ⟨i, t⟩)
  let labels (i : {i // n i < m}) (r : Fin (finrank K P)) : Fin m :=
    ⟨(words i.val).count r, lt_of_le_of_lt List.count_le_length (by simpa [words] using i.property)⟩
  have : Injective labels := by
    intro i j he
    refine Subtype.ext (no_perm P f hP w (by simpa [w] using h) hny _ _ ?_)
    have hp : (words i.val).Perm (words j.val) :=
      List.perm_iff_count.mpr fun r ↦ congrArg Fin.val (congrFun he r)
    simpa [words, w, Function.comp_def] using hp.map b
  simpa using Fintype.card_le_of_injective labels this
private lemma wr_smul (w : ι → List P) (h : Vanish P f (∑ i, (w i).length)) (a : K) :
    wr P (a • f) w = a ^ Fintype.card ι * wr P f w := by
  calc
    _ = det (fun i ↦ a • row P f (w i)) := by
      refine det_congr P f _ h ?_ (fun i ↦ row_smul_fun P f a (w i))
      intro i
      exact Submodule.smul_mem _ _ (row_lower _ _ _ (Nat.lt_succ_self _))
    _ = _ := Matrix.det_smul _ _
private lemma count_total [FiniteDimensional K P] (hP : Involutive P) (n : ι → ℕ)
    (h : Vanish P f (∑ i, n i)) (v : (Σ i, Fin (n i)) → P)
    (hn : tensor P f n h v ≠ 0) (m : ℕ) :
    Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m := by
  have hlo := count_low P f hP n h v hn m
  calc
    _ = ∑ _i : ι, m := by simp
    _ ≤ ∑ i, (n i + if n i < m then m else 0) :=
      Finset.sum_le_sum fun i _ ↦ by split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        ← Fintype.card_subtype]
      exact Nat.add_le_add (by simp [Fintype.card_sigma]) (Nat.mul_le_mul_right m hlo)
public theorem exists_tensor [FiniteDimensional K P] (hP : Involutive P)
    (hf : LinearIndependent (constants P) f) :
    ∃ (n : ι → ℕ) (t : MultilinearMap K (fun _ : (Σ i, Fin (n i)) ↦ ↥P) K),
      (∃ v, t v ≠ 0) ∧
      (∀ m, Fintype.card ι * m ≤ Fintype.card (Σ i, Fin (n i)) + m ^ finrank K P * m) ∧
      ∀ a : K, ∀ v, a ^ Fintype.card ι * t v =
        wr P (a • f) (fun i ↦ List.ofFn fun j ↦ v ⟨i, j⟩) := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_wr P f hf
  have hex : ∃ d, ∃ w, wr P f w ≠ 0 ∧ (∑ i, (w i).length) = d := ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hw'⟩ := Nat.find_spec hex
  let n i := (w i).length
  have hv : Vanish P f (∑ i, n i) := by
    unfold n
    rw [hw']
    intro w hlo
    by_contra hn
    exact Nat.find_min hex hlo ⟨w, hn, rfl⟩
  let v (s : Σ i, Fin (n i)) := (w s.1).get s.2
  have hn : tensor P f n hv v ≠ 0 := by
    change wr P f (fun i ↦ List.ofFn (w i).get) ≠ 0
    simpa only [List.ofFn_get]
  refine ⟨_, _, ⟨_, hn⟩, count_total P f hP n hv v hn, fun a v ↦ ?_⟩
  exact (wr_smul P f _ (by simpa using hv) a).symm
end OAI.NumberTheory.Vojta.Geometry.Foliation
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.UnitBall
section
open Filter Topology
namespace OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
  [∀ i, Module K (E i)] {p : ∀ i, UltrametricSeminorm v (E i)}
public lemma multilinear_bound (hs : ∀ i, (p i).Strict)
    {F : Type} [AddCommGroup F] [Module K F] (q : F → ℝ)
    (hz : q 0 = 0) (hsq : ∀ a : K, ∀ y, q (a • y) = v a * q y)
    (t : MultilinearMap K E F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → q (t x) ≤ C)
    (x) : q (t x) ≤ C * ∏ i, p i (x i) := by
  by_cases he : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := he
    rw [t.map_coord_zero i hi, hz]
    exact mul_nonneg hC (Finset.prod_nonneg fun i _ ↦ (p i).nonneg _)
  push Not at he
  have ht : Tendsto (fun c ↦ C * ∏ i, c * p i (x i))
      (𝓝[>] (1 : ℝ)) (𝓝 (C * ∏ i, p i (x i))) := by
    have : Continuous (fun c ↦ C * ∏ i, c * p i (x i)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      fun_prop
    simpa only [one_mul] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1) (this.tendsto 1)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 1 < c at hc
  choose a ha hb using fun i ↦ hs i _ (he i) c hc
  have pa i : 0 < v (a i) := by nlinarith [ha i, hb i]
  have hb' : q (t x) ≤ (∏ i, v (a i)) * C := by
    rw [← inv_mul_le_iff₀ (Finset.prod_pos fun i _ ↦ pa i),
      ← map_prod, ← map_inv₀, ← Finset.prod_inv_distrib, ← hsq, ← t.map_smul_univ]
    refine h _ (fun i ↦ ?_)
    rw [UltrametricSeminorm.smul, map_inv₀, inv_mul_le_iff₀ (pa i), mul_one]
    exact ha i
  refine hb'.trans ?_
  rw [mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ ↦ (pa i).le)
    (fun i _ ↦ (hb i).le)) hC
public lemma multilinear_bound_scalar (hs : ∀ i, (p i).Strict)
    (t : MultilinearMap K E K) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → v (t x) ≤ C)
    (x) : v (t x) ≤ C * ∏ i, p i (x i) :=
  multilinear_bound hs v (map_zero _) (map_mul _) t C hC h x
end OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm
end

-- OAI.NumberTheory.Transcendence.Fields.Disjoint
section
section
noncomputable section
universe u
namespace IntermediateField
open OAI.NumberTheory.Transcendence.Fields Set Module Cardinal
variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
    {K L A B C : IntermediateField F E} {ι : Type*} {a : ι → E}
public def AlgebraicDisjoint (A B : IntermediateField F E) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃x : I → E⦄, AlgebraicIndependent F x → (∀ i, x i ∈ A) →
    AlgebraicIndependent B x
theorem AlgebraicDisjoint.ai (h : A.AlgebraicDisjoint B) (ha : AlgebraicIndependent F a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent B a :=
  (h ha.coe_range (by rintro ⟨_, i, rfl⟩; exact hm i)).comp (Set.rangeFactorization a)
    (fun _ _ e => ha.injective (congrArg Subtype.val e))
theorem AlgebraicDisjoint.mono (h : A.AlgebraicDisjoint B) (hK : K ≤ A) (hL : L ≤ B) :
    K.AlgebraicDisjoint L :=
  fun _ _ ha hm => (h ha (fun i => hK (hm i))).mono_base hL
theorem LinearDisjoint.li (h : A.LinearDisjoint B) (ha : LinearIndependent F a)
    (hm : ∀ i, a i ∈ A) : LinearIndependent B a :=
  h.linearIndependent_left (a := fun i => ⟨_, hm i⟩)
    (LinearIndependent.of_comp A.val.toLinearMap ha)
open MvPolynomial in
theorem ai_iff_li_monomials :
    AlgebraicIndependent F a ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => a i ^ n) := by
  let f := (aeval a).toLinearMap (R := F)
  let b := basisMonomials ι F
  have he : f ∘ b = (fun m => m.prod fun i n => a i ^ n) := by
    ext m
    simp [b, f, coe_basisMonomials, aeval_monomial]
  rw [← he]
  refine ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h), fun h => ?_⟩
  have := Submodule.range_ker_disjoint h
  rw [b.span_eq, disjoint_iff, top_inf_eq] at this
  exact (LinearMap.ker_eq_bot.mp this)
theorem LinearDisjoint.algebraicDisjoint (h : A.LinearDisjoint B) : A.AlgebraicDisjoint B := by
  intro I x hx hm
  rw [ai_iff_li_monomials] at hx ⊢
  refine h.li hx fun m => ?_
  exact prod_mem fun i _ => pow_mem (hm i) _
section
variable [CharZero E]
theorem algebraicDisjoint_iff :
    A.AlgebraicDisjoint B ↔ Disjoint (dSpan F (A : Set E)) (dSpan F (B : Set E)) := by
  constructor
  · intro h
    obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
    have := (ai_field_iff.mp (h hi (fun x => ht x.2))).2
    rw [Subtype.range_coe] at this
    exact this.mono_left (dSpan_le_iff.mpr hs)
  intro h I x hx hm
  exact ai_field_iff.mpr ⟨hx, h.mono_left (dSpan_mono (range_subset_iff.mpr hm))⟩
namespace AlgebraicDisjoint
theorem symm (h : A.AlgebraicDisjoint B) : B.AlgebraicDisjoint A :=
  algebraicDisjoint_iff.mpr (algebraicDisjoint_iff.mp h).symm
theorem acl (h : A.AlgebraicDisjoint B) : A.acl.AlgebraicDisjoint B.acl := by
  simpa only [algebraicDisjoint_iff, dSpan_acl] using h
theorem of_ai (ha : AlgebraicIndependent B a) (hs : A ≤ (adjoin F (range a)).acl) :
    A.AlgebraicDisjoint B :=
  algebraicDisjoint_iff.mpr ((ai_field_iff.mp ha).2.mono_left (dSpan_le_iff.mpr hs))
theorem of_ai_adjoin (ha : AlgebraicIndependent B a) :
    (IntermediateField.adjoin F (range a)).AlgebraicDisjoint B :=
  of_ai ha (le_acl _)
theorem liftDeriv (h : A.AlgebraicDisjoint B) (d : Derivation F B B) :
    ∃ d' : Derivation F E E, (∀ x : B, d' x = d x) ∧ ∀ x ∈ A, d' x = 0 := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset F (A : Set E)
  obtain ⟨d', hd, hv⟩ := OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation
    (h hi (fun x => ht x.2)) d (fun _ => 0)
  exact ⟨d', hd, fun x hx => OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
    (mem_acl.mp (hs hx)) (fun y hy => hv ⟨y, hy⟩)⟩
theorem coeff_alg (h : A.AlgebraicDisjoint B) (ha : LinearIndependent B a)
    (hm : ∀ i, a i ∈ A) (s : Finset ι) (c : ι → B)
    (hc : ∑ i ∈ s, c i • a i ∈ A) :
    ∀ i ∈ s, IsAlgebraic F (c i) := by
  intro i hi
  refine OAI.NumberTheory.Transcendence.FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_
  obtain ⟨d', hB, hA⟩ := h.liftDeriv d
  apply linearIndependent_iff'.mp ha s (fun j => d (c j)) _ i hi
  rw [← hA _ hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (d (c j) : E) * a j = d' ((c j : E) * a j)
  rw [d'.leibniz, hB, hA _ (hm j)]
  simp [mul_comm]
theorem span_alg (h : A.AlgebraicDisjoint B) {s : Set E} (hs : s ⊆ A)
    {x : E} (hx : x ∈ A) (hxs : x ∈ Submodule.span B s) :
    x ∈ Submodule.span ↥(B ⊓ algebraicClosure F E) s := by
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent B s
  rw [← he, ← Subtype.range_coe (s := t)] at hxs
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxs
  refine Submodule.sum_mem _ fun i hi' => ?_
  have hc := (h.coeff_alg hi (fun j => hs (ht j.2)) _ _ hx i hi').isIntegral
  have hm : (c i : E) ∈ B ⊓ algebraicClosure F E :=
    ⟨(c i).2, mem_algebraicClosure_iff.mpr (hc.map B.val).isAlgebraic⟩
  exact (Submodule.span ↥(B ⊓ algebraicClosure F E) s).smul_mem ⟨_, hm⟩ (Submodule.subset_span (ht i.2))
theorem li_of_li_alg (h : A.AlgebraicDisjoint B)
    (ha : LinearIndependent ↥(B ⊓ algebraicClosure F E) a) (hm : ∀ i, a i ∈ A) :
    LinearIndependent B a := by
  rw [linearIndependent_iff_notMem_span] at ha ⊢
  refine fun i hx => ha i (h.span_alg ?_ (hm i) hx)
  rintro _ ⟨j, -, rfl⟩
  exact hm j
theorem ld_of_ld_alg (h : A.AlgebraicDisjoint B)
    (halg : A.LinearDisjoint ↥(B ⊓ algebraicClosure F E)) : A.LinearDisjoint B := by
  let b := Module.Free.chooseBasis F A
  apply LinearDisjoint.of_basis_left b
  exact h.li_of_li_alg (halg.linearIndependent_left b.linearIndependent) fun i => (b i).2
theorem linearDisjoint [IsAlgClosed F] (h : A.AlgebraicDisjoint B) : A.LinearDisjoint B := by
  apply h.ld_of_ld_alg
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E), inf_bot_eq]
  exact LinearDisjoint.bot_right _
end AlgebraicDisjoint
theorem linearDisjoint_iff_algPart :
    A.LinearDisjoint B ↔ A.AlgebraicDisjoint B ∧
      (A ⊓ algebraicClosure F E).LinearDisjoint ↥(B ⊓ algebraicClosure F E) :=
  ⟨fun h => ⟨h.algebraicDisjoint, h.of_le inf_le_left inf_le_left⟩, fun ⟨h, h'⟩ =>
    h.ld_of_ld_alg ((h.symm.mono inf_le_left le_rfl).ld_of_ld_alg h'.symm).symm⟩
theorem ad_iff_ld [IsAlgClosed F] : A.AlgebraicDisjoint B ↔ A.LinearDisjoint B :=
  ⟨AlgebraicDisjoint.linearDisjoint, LinearDisjoint.algebraicDisjoint⟩
theorem LinearDisjoint.acl [IsAlgClosed F] (h : A.LinearDisjoint B) :
    A.acl.LinearDisjoint B.acl :=
  h.algebraicDisjoint.acl.linearDisjoint
end
public def supOver (K A : IntermediateField F E) : IntermediateField K E :=
  extendScalars (show K ≤ K ⊔ A from le_sup_left)
theorem supOver_eq (K A : IntermediateField F E) :
    supOver K A = adjoin K (A : Set E) := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ K.adjoinSet _
  rw [adjoinSet_coe]
theorem supOver_of_le (h : K ≤ A) : supOver K A = extendScalars h := by
  ext x
  change x ∈ K ⊔ A ↔ x ∈ A
  rw [sup_of_le_right h]
public def RelAD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).AlgebraicDisjoint (supOver K B)
public def RelLD (K A B : IntermediateField F E) : Prop :=
  (supOver K A).LinearDisjoint (supOver K B)
theorem RelLD.symm (h : RelLD K A B) : RelLD K B A :=
  LinearDisjoint.symm h
theorem RelLD.li (h : RelLD K A B) (ha : LinearIndependent K a)
    (hm : ∀ i, a i ∈ K ⊔ A) : LinearIndependent ↥(K ⊔ B) a :=
  LinearDisjoint.li (B := supOver K B) h ha hm
theorem RelLD.ad (h : RelLD K A B) : RelAD K A B :=
  LinearDisjoint.algebraicDisjoint h
variable [CharZero E]
theorem RelAD.ld [IsAlgClosed K] (h : RelAD K A B) : RelLD K A B :=
  AlgebraicDisjoint.linearDisjoint h
theorem relAD_iff_dSpan :
    RelAD K A B ↔ Disjoint (dSpan K (A : Set E)) (dSpan K (B : Set E)) := by
  rw [RelAD, algebraicDisjoint_iff, supOver_eq, supOver_eq, dSpan_adjoin, dSpan_adjoin]
namespace RelAD
theorem symm (h : RelAD K A B) : RelAD K B A :=
  AlgebraicDisjoint.symm h
theorem ai' (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ (K ⊔ A).acl) : AlgebraicIndependent ↥(K ⊔ B) a := by
  change AlgebraicIndependent (supOver K B) _
  have h' := AlgebraicDisjoint.acl h
  apply ai_acl_iff.mp
  exact h'.ai ha hm
theorem ai (h : RelAD K A B) (ha : AlgebraicIndependent K a)
    (hm : ∀ i, a i ∈ A) : AlgebraicIndependent ↥(K ⊔ B) a :=
  h.ai' ha fun i => (le_sup_right.trans (le_acl _)) (hm i)
theorem of_ai (ha : AlgebraicIndependent ↥(K ⊔ B) a)
    (hm : A ≤ (K.adjoinSet (range a)).acl) : RelAD K A B := by
  change AlgebraicIndependent (supOver K B) _ at ha
  apply AlgebraicDisjoint.of_ai ha
  rw [supOver_eq]
  exact adjoin_le_iff.mpr hm
theorem mk (h : ∀ {I : Type u} {x : I → E}, AlgebraicIndependent K x →
    (∀ i, x i ∈ A) → AlgebraicIndependent ↥(K ⊔ B) x) : RelAD K A B := by
  obtain ⟨_, _, hi, hm, hs, _⟩ := exists_rel_basis K A
  exact of_ai (h hi hm) hs
theorem contract (h : RelAD K A B) (hK : K ≤ L.acl)
    (hB : L ⊔ C ≤ (K ⊔ B).acl) : RelAD L A C :=
  mk fun ha hm => (ai_acl_iff.mpr (h.ai ((ai_acl_iff.mpr ha).mono_base hK) hm)).mono_base hB
theorem mono_right (h : RelAD K A B) (hC : C ≤ (K ⊔ B).acl) : RelAD K A C :=
  h.contract K.le_acl (sup_le (le_sup_left.trans (le_acl _)) hC)
theorem mono' (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ (K ⊔ A).acl) (hB : B' ≤ (K ⊔ B).acl) : RelAD K A' B' :=
  ((h.mono_right hB).symm.mono_right hA).symm
theorem mono (h : RelAD K A B) {A' B' : IntermediateField F E}
    (hA : A' ≤ A) (hB : B' ≤ B) : RelAD K A' B' :=
  h.mono' (hA.trans (le_sup_right.trans (le_acl _)))
    (hB.trans (le_sup_right.trans (le_acl _)))
theorem sup_iff : RelAD K A (B ⊔ C) ↔ RelAD K A B ∧ RelAD (K ⊔ B) A C := by
  refine ⟨fun h => ⟨h.mono le_rfl le_sup_left, h.contract ?_ ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · exact le_sup_left.trans (le_acl _)
  · rw [sup_assoc]; exact le_acl _
  · refine mk fun ha hm => ?_
    rw [← sup_assoc]
    exact h'.ai (h.ai ha hm) hm
theorem of_le (h : B ≤ K.acl) : RelAD K A B :=
  mk fun ha _ => (ai_acl_iff.mpr ha).mono_base (sup_le K.le_acl h)
theorem inf_le (h : RelAD K A B) : (K ⊔ A).acl ⊓ (K ⊔ B).acl ≤ K.acl := by
  rintro x ⟨hx, hx'⟩
  rw [mem_acl]
  by_contra hn
  have hx0 : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hn
  exact algebraicIndependent_unique_type_iff.mp (h.ai' hx0 (fun _ => hx)) (mem_acl.mp hx')
theorem degree (h : RelAD K A B) : (K ⊔ B).relDegree A = K.relDegree A := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he]
  exact relDegree_of_basis (h.ai hi hm)
    (fun i => (le_sup_right.trans (le_acl _)) (hm i))
    (hs.trans (acl_mono (adjoinSet_mono le_sup_left subset_rfl)))
theorem of_degree (h : K.relDegree A ≤ (K ⊔ B).relDegree A) (fin : K.relDegree A < ℵ₀) :
    RelAD K A B := by
  obtain ⟨I, x, hi, hm, hs, he⟩ := exists_rel_basis K A
  rw [he] at fin h
  have := mk_lt_aleph0_iff.mp fin
  exact of_ai (ai_of_le_relDegree (h.trans (relDegree_le
    (hs.trans (acl_mono ((adjoinSet_mono le_sup_left subset_rfl).trans le_sup_right)))))) hs
end RelAD
theorem relAD_bot : RelAD ⊥ A B ↔ A.AlgebraicDisjoint B := by
  constructor
  · intro h I a ha hm
    rw [← bot_sup_eq B]
    exact h.ai (ai_bot.mpr ha) hm
  · intro h
    refine RelAD.mk fun ha hm => ?_
    rw [bot_sup_eq]
    exact h (ai_bot.mp ha) hm
theorem relAD_iSup {I : Type*} [Nonempty I] {B : I → IntermediateField F E}
    (hB : Directed (· ≤ ·) B) :
    RelAD K A (iSup B) ↔ ∀ i, RelAD K A (B i) := by
  refine ⟨fun h i => h.mono le_rfl (le_iSup ..), fun h => RelAD.mk fun ha hm => ?_⟩
  rw [sup_iSup, ai_iSup]
  · exact fun i => (h i).ai ha hm
  intro i j
  obtain ⟨k, hi, hj⟩ := hB i j
  exact ⟨k, sup_le_sup le_rfl hi, sup_le_sup le_rfl hj⟩
theorem relAD_map {E' : Type*} [Field E'] [Algebra F E'] (f : E →ₐ[F] E') :
    RelAD (K.map f) (A.map f) (B.map f) ↔ RelAD K A B := by
  have : CharZero E' := ⟨fun _ _ h =>
    (Nat.cast_injective (R := E)) (f.injective (by rw [map_natCast, map_natCast]; exact h))⟩
  constructor
  · intro h
    refine RelAD.mk fun ha hm => (ai_map_iff f).mp ?_
    rw [map_sup]
    exact h.ai ((ai_map_iff f).mpr ha) fun i => ⟨_, hm i, rfl⟩
  · intro h
    apply RelAD.mk
    intro I a ha hm
    choose x hx he using hm
    have he' : f ∘ x = a := funext he
    subst a
    rw [← map_sup]
    exact (ai_map_iff f).mpr (h.ai ((ai_map_iff f).mp ha) hx)
end IntermediateField
namespace MvPolynomial
theorem exists_basisExpansion {R S ι J : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (b : Module.Basis J R S) (p : MvPolynomial ι S) :
    ∃ (t : Finset J) (q : J → MvPolynomial ι R),
      p = ∑ j ∈ t, map (algebraMap R S) (q j) * C (b j) := by
  let : Algebra (MvPolynomial ι R) (MvPolynomial ι S) :=
    (map (algebraMap R S)).toAlgebra
  let U := Submodule.span (MvPolynomial ι R)
    (Set.range (fun j => C (b j) : J → MvPolynomial ι S))
  have hp : p ∈ U := by
    induction p using induction_on with
    | C x =>
      have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, ← map_C]
        exact U.smul_mem (C r) hx
    | add _ _ hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      rw [mul_comm, ← map_X (algebraMap R S)]
      exact U.smul_mem (X i) hp
  obtain ⟨q, h⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  exact ⟨q.support, q, h.symm⟩
end MvPolynomial
namespace IntermediateField
open MvPolynomial
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : IntermediateField F E} {ι : Type*} {a : ι → E}
theorem LinearDisjoint.ker_aeval {L : Type*} [Field L] [Algebra F L] [Algebra L E]
    [IsScalarTower F L E] (h : A.LinearDisjoint L) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := L) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (algebraMap F L)) := by
  let b := Module.Free.chooseBasis F L
  have he (p : MvPolynomial ι F) : aeval a p ∈ A := by
    let x : ι → A := fun i => ⟨_, hm i⟩
    change aeval (algebraMap A E ∘ x) p ∈ A
    rw [aeval_algebraMap_apply]
    exact (aeval x p).2
  apply le_antisymm
  · intro p hp
    obtain ⟨t, q, rfl⟩ := exists_basisExpansion b p
    simp only [RingHom.mem_ker, map_sum, map_mul, aeval_map_algebraMap, aeval_C] at hp
    have hq := linearIndependent_iff'.mp (h.linearIndependent_right' b.linearIndependent) t
      (fun j => ⟨_, he (q j)⟩) hp
    refine sum_mem fun j hj => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact congrArg Subtype.val (hq j hj)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hp
theorem RelLD.ld {K B : IntermediateField F E} (h : RelLD K A B)
    {A' B' : IntermediateField K E} (hA : A' ≤ supOver K A) (hB : B' ≤ supOver K B) :
    A'.LinearDisjoint B' :=
  LinearDisjoint.of_le h hA hB
theorem RelLD.ker_aeval {K B : IntermediateField F E}
    (h : RelLD K A B) (hK : K ≤ B) (hm : ∀ i, a i ∈ A) :
    RingHom.ker (aeval (R := B) a) =
      (RingHom.ker (aeval a)).map (MvPolynomial.map (inclusion hK).toRingHom) := by
  have hp := h.ld le_rfl (supOver_of_le hK).ge
  exact hp.ker_aeval (a := a) (fun i => (show A ≤ K ⊔ A from le_sup_right) (hm i))
end IntermediateField
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.AlgebraicityCriterion
section
open Module Function MeasureTheory
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Vojta.Geometry.Foliation
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (P : Submodule K (Derivation k K K))
public def HasFirst : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → K), AlgebraicIndependent k x ∧
    ∀ D : Derivation k K K, D ∈ P ↔ ∀ i, D (x i) = 0
private lemma select {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {X : Type} (l : X → Dual K E) :
    ∃ (I : Type) (_ : Fintype I) (x : I → X),
      (∀ u : I → K, ∃ e, ∀ i, l (x i) e = u i) ∧
      (∀ e : E, (∀ i, l (x i) e = 0) → ∀ z, l z e = 0) := by
  obtain ⟨s, hsub, hspan, hind⟩ := exists_linearIndependent K (Set.range l)
  let := hind.finite
  choose x hx using fun i : s ↦ hsub i.2
  refine ⟨s, Fintype.ofFinite _, x, ?_, ?_⟩
  · intro u
    obtain ⟨f, hf⟩ := Fields.exists_linearMap hind u
    obtain ⟨e, rfl⟩ := (evalEquiv K E).surjective f
    exact ⟨e, fun i ↦ by rw [hx]; exact hf i⟩
  · intro e he z
    have le : Submodule.span K (Set.range l) ≤ LinearMap.ker (evalEquiv K E e) := by
      rw [← hspan, Submodule.span_le]
      intro f hf
      change f e = 0
      simpa only [hx] using he ⟨f, hf⟩
    exact le (Submodule.subset_span ⟨z, rfl⟩)
private lemma of_not_first [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : ¬ HasFirst P) :
    ∃ (I : Type) (_ : Fintype I) (x : I → K),
      AlgebraicIndependent (constants P) x ∧ finrank K P < Fintype.card I := by
  let l (z : K) : Dual K (Derivation k K K) :=
    { toFun := fun D ↦ D z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨J, _, y, hy, hy'⟩ := select fun z : constants P ↦ l z
  let Q := LinearMap.ker (LinearMap.pi fun j ↦ l (y j))
  have mem (D : Derivation k K K) : D ∈ Q ↔ ∀ j, D (y j) = 0 :=
    LinearMap.mem_ker.trans funext_iff
  have hp : P < Q := by
    refine lt_of_le_of_ne (fun D hD ↦ (mem D).mpr fun j ↦ (y j).2 ⟨D, hD⟩) (fun eq ↦ h ?_)
    refine ⟨J, inferInstance, fun j ↦ y j, ?_, ?_⟩
    · exact FieldDerivation.algebraicIndependent_iff_deriv.mpr hy
    · exact fun D ↦ (iff_of_eq (congrArg (D ∈ ·) eq)).trans (mem D)
  obtain ⟨I, _, x, hx, hx'⟩ := select fun z ↦ (l z).comp Q.subtype
  refine ⟨I, inferInstance, x, FieldDerivation.algebraicIndependent_iff_deriv.mpr ?_,
    lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hp) ?_⟩
  · intro u
    obtain ⟨⟨D, hD⟩, he⟩ := hx u
    have halt (z : constants P) : D z = 0 := hy' D ((mem D).mp hD) z
    exact ⟨{
      toFun := D
      map_add' := map_add D
      map_smul' := by
        intro z a
        change D (z * a) = z * D a
        rw [D.leibniz, halt z, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz
    }, he⟩
  · rw [← finrank_pi K]
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.pi fun i ↦ (l (x i)).comp Q.subtype)
    rw [injective_iff_map_eq_zero]
    exact fun D he ↦ Subtype.ext (Derivation.ext (hx' D (congrFun he)))
private lemma independent_pow {I : Type} [Fintype I] {x : I → K}
    (hx : AlgebraicIndependent k x) (d : ℕ) :
    LinearIndependent k (fun e : I → Fin d ↦ ∏ i, x i ^ (e i).val) := by
  let f (e : I → Fin d) := Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val)
  have hf : Injective f :=
    fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have := (IntermediateField.ai_iff_li_monomials.mp hx).comp f hf
  convert! this using 1
  ext e
  simp [f, Finsupp.prod_fintype]
private lemma det_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) (hA : ∀ i j, v (A i j) ≤ 1) :
    v A.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
  intro σ _
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ v.nonneg _)
    (hv.apply_intCast_le_one)).trans
    (Finset.prod_le_one (fun _ _ ↦ v.nonneg _) (fun _ _ ↦ hA _ _))
private lemma wr_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (f : ι → K) (hf : ∀ i, v (f i) ≤ 1)
    (w : ι → List P)
    (hw : ∀ i, ∀ d ∈ w i, ∀ z, v z ≤ 1 → v (d.val z) ≤ 1) :
    v (wr P f w) ≤ 1 := by
  refine det_le hv _ (fun i j ↦ ?_)
  change v (row P f (w i) j) ≤ 1
  specialize hw i
  generalize w i = l at *
  induction l with
  | nil => exact hf j
  | cons d l ih =>
    exact hw d (List.mem_cons_self ..) _ (ih (fun d hd ↦ hw d (List.mem_cons_of_mem _ hd)))
private lemma clear {I : Type} [Fintype I] (x : I → K) (d : ℕ) (v : AbsoluteValue K ℝ) :
    ∃ b : K, 0 < v b ∧ v b ≤ Real.exp (d * ∑ i, |Real.log (v (x i))|) ∧
      ∀ e : I → Fin d, v (∏ i, x i ^ (e i).val) ≤ v b := by
  let y (i) := if 1 ≤ v (x i) then x i else 1
  have hy (i) : v (y i) = max (v (x i)) 1 := by
    by_cases h : 1 ≤ v (x i)
    · simp [y, h]
    · simp [y, h, le_of_not_ge h]
  refine ⟨∏ i, y i ^ d, ?_, ?_, ?_⟩
  · simp only [map_prod, map_pow, hy]
    exact Finset.prod_pos fun _ _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  · simp only [map_prod, map_pow, hy, Finset.mul_sum, Real.exp_sum, Real.exp_nat_mul]
    apply Finset.prod_le_prod
    · exact fun _ _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
    intro i _
    apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
    refine max_le ?_ (Real.one_le_exp (abs_nonneg _))
    rcases (v.nonneg (x i)).eq_or_lt with h|h
    · exact h ▸ Real.exp_nonneg _
    exact (Real.exp_log h).symm.trans_le (Real.exp_le_exp.mpr (le_abs_self _))
  · intro e
    simp only [map_prod, map_pow, hy]
    exact Finset.prod_le_prod (fun _ _ ↦ pow_nonneg (v.nonneg _) _)
      fun i _ ↦ (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ 1) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (e i).isLt.le)
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
  [CharZero K] [FiniteDimensional K (Derivation k K K)]
public lemma first (hP : Involutive P) (p : AdelicMetric G P)
    (hp : ∀ᵐ v ∂G.μ, ∀ d : P, p v d ≤ 1 → ∀ z, G.abs v z ≤ 1 → G.abs v (d.val z) ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ (I : Type) [Fintype I] (t : MultilinearMap K (fun _ : I ↦ ↥P) K), (∃ a, t a ≠ 0) →
      ∀ c : V → ℝ, Integrable c G.μ →
      (∀ᵐ v ∂G.μ, ∀ a, (∀ i, p v (a i) ≤ 1) → G.abs v (t a) ≤ Real.exp (c v)) →
        (Fintype.card I : ℝ) * r ≤ ∫ v, c v ∂G.μ) :
    HasFirst P := by
  classical
  by_contra bad
  obtain ⟨I, _, x, hx, hnum⟩ := of_not_first P bad
  let c v := ∑ i, |Real.log (G.abs v (x i))|
  have hc : Integrable c G.μ := integrable_finsetSum _ fun i _ ↦ (G.integrable (x i)).abs
  let C := ∫ v, c v ∂G.μ
  obtain ⟨b, hb⟩ := exists_nat_gt (2 * C / r)
  obtain ⟨d, hd⟩ := exists_gt (2 * b ^ finrank K P)
  have hd0 : 0 < d := Nat.zero_le _ |>.trans_lt hd
  let N := Fintype.card (I → Fin d)
  have lo : 2 * (b*d) ^ finrank K P < N := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, mul_pow, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right hd (pow_pos hd0 _)).trans_le ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd0 hnum
  let f (e : I → Fin d) := ∏ i, x i ^ (e i).val
  obtain ⟨n, t, hn, hcount, he⟩ := exists_tensor P f hP (independent_pow hx d)
  let L := Fintype.card (Σ i, Fin (n i))
  have count : N * (b*d) ≤ 2 * L := by
    have h1 : N * (b*d) ≤ L + (b*d) ^ finrank K P * (b*d) := hcount _
    have h2 := Nat.mul_le_mul_right (b*d) lo.le
    rw [Nat.mul_assoc 2] at h2
    omega
  have cost : L * r ≤ ∫ v, (N : ℝ)*(d*c v) ∂G.μ := by
    apply hs _ t hn _ ((hc.const_mul _).const_mul _)
    filter_upwards [hp] with v hv a ha
    let w := G.abs v
    obtain ⟨q, hq, hqexp, hqf⟩ := clear x d w
    rw [Real.exp_nat_mul]
    suffices w (q⁻¹ ^ N * t a) ≤ 1 by
      rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos hq _), mul_one] at this
      exact this.trans (pow_le_pow_left₀ hq.le hqexp _)
    rw [he]
    refine wr_le P (G.nonarch v) _ ?_ _ ?_
    · intro e
      change w (q⁻¹ * f e) ≤ 1
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ hq, mul_one]
      exact hqf e
    · intro i d hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      exact hv _ (ha _)
  rw [integral_const_mul, integral_const_mul] at cost
  rw [div_lt_iff₀ hr] at hb
  have : (2 : ℝ) * (N * (d * C)) < 2 * (N * (d * C)) := calc
    _ = (N * d : ℝ) * (2 * C) := by ring
    _ < (N * d : ℝ) * (b * r) := by
      have hN : 0 < N := Nat.zero_le _ |>.trans_lt lo
      exact mul_lt_mul_of_pos_left hb (by positivity)
    _ = (N * (b*d) : ℝ) * r := by ring
    _ ≤ (2 * L : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hr.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)
  exact lt_irrefl _ this
end OAI.NumberTheory.Vojta.Geometry.Foliation
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.Determinant
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
namespace UltrametricSeminorm
lemma nonarch (p : UltrametricSeminorm v E) : IsNonarchimedean p := p.add_le
lemma neg (p : UltrametricSeminorm v E) (x : E) : p (-x) = p x := by
  rw [← neg_one_smul K x, p.smul, AbsoluteValue.map_neg, map_one, one_mul]
lemma sub_le (p : UltrametricSeminorm v E) (x y : E) : p (x - y) ≤ max (p x) (p y) := by
  simpa only [sub_eq_add_neg, p.neg] using p.add_le x (-y)
lemma sum_le (p : UltrametricSeminorm v E) {s : Finset ι} {x : ι → E} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, p (x i) ≤ r) : p (∑ i ∈ s, x i) ≤ r := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simpa [hs] using hr
  · exact (p.nonarch.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
lemma comp_apply (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) (y) : p.comp f y = p (f y) := rfl
variable [Fintype ι]
lemma det_def [d : DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x = ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i) := by
  have h : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  subst_vars
  rfl
lemma det_nonneg (p : UltrametricSeminorm v E) (x : ι → E) : 0 ≤ p.det x := by
  classical
  exact Real.iInf_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)
lemma det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x ≤ v (b.det x) * ∏ i, p (b i) := by
  rw [det_def]
  refine ciInf_le ?_ b
  refine ⟨0, ?_⟩
  rintro r ⟨b, rfl⟩
  exact mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)
lemma det_basis_le (p : UltrametricSeminorm v E) (b : Basis ι K E) :
    p.det b ≤ ∏ i, p (b i) := by
  classical
  simpa only [Basis.det_self, map_one, one_mul] using p.det_le b b
lemma det_eq [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x = v (b.det x) * p.det b := by
  rw [det_def, det_def, Real.mul_iInf_of_nonneg (v.nonneg _)]
  refine iInf_congr fun c => ?_
  have h : c.det x = c.det b * b.det x :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b c.det) x
  rw [h, map_mul, mul_comm (v (c.det b)), mul_assoc]
lemma det_le_prod (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x ≤ ∏ i, p (x i) := by
  classical
  have h : 0 ≤ ∏ i, p (x i) := Finset.prod_nonneg fun _ _ => p.nonneg _
  cases isEmpty_or_nonempty (Basis ι K E)
  · simpa [det_def] using h
  let b : Basis ι K E := Classical.ofNonempty
  by_cases hx : b.det x = 0
  · rw [p.det_eq x b, hx, map_zero, zero_mul]; exact h
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hx)
  simpa using p.det_basis_le (Basis.mk li sp.ge)
lemma det_reindex [Fintype κ] (p : UltrametricSeminorm v E) (x : κ → E) (e : ι ≃ κ) :
    p.det (x ∘ e) = p.det x := by
  classical
  let r : Basis ι K E ≃ Basis κ K E := {
    toFun := (·.reindex e)
    invFun := (·.reindex e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp only [r, Equiv.coe_fn_mk, Basis.det_reindex, Basis.reindex_apply]
  rw [e.symm.prod_comp (fun i => p (b i))]
lemma det_comp_equiv (p : UltrametricSeminorm v F) (e : E ≃ₗ[K] F) (x : ι → E) :
    (p.comp e.toLinearMap).det x = p.det (e ∘ x) := by
  classical
  let r : Basis ι K E ≃ Basis ι K F := {
    toFun := (·.map e)
    invFun := (·.map e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp [r, Basis.det_map, Function.comp_def, comp_apply]
lemma det_mono {p q : UltrametricSeminorm v E} (h : ∀ x, p x ≤ q x) (x : ι → E) :
    p.det x ≤ q.det x := by
  classical
  cases isEmpty_or_nonempty (Basis ι K E)
  · simp [det_def]
  conv_rhs => rw [det_def]
  exact le_ciInf fun b => (p.det_le x b).trans
    (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => p.nonneg _) (fun _ _ => h _)) (v.nonneg _))
lemma det_bound_matrix [DecidableEq ι] (hv : IsNonarchimedean v)
    (a : Matrix ι ι K) (r c : ι → ℝ) (h : ∀ i j, v (a i j) ≤ r i * c j) :
    v a.det ≤ (∏ i, r i) * ∏ j, c j := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  refine Finset.sup'_le _ _ fun σ _ => ?_
  have h1 : v (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [map_mul, h1, one_mul, map_prod, ← Equiv.prod_comp σ r, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => h ..)
lemma det_bound [DecidableEq ι] (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (f : ι → Module.Dual K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (f i x) ≤ r i * p x)
    (b : Basis ι K E) :
    v (Matrix.det (.of fun i j => f i (b j))) ≤ (∏ i, r i) * p.det b := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  rw [det_def, Real.mul_iInf_of_nonneg (Finset.prod_nonneg fun i _ => hr i)]
  refine le_ciInf fun c => ?_
  let A := Matrix.of (fun i j => f i (c j))
  have he : Matrix.of (fun i j => f i (b j)) = A * c.toMatrix b := by
    ext i j
    simp only [Matrix.mul_apply, A, Matrix.of_apply, Basis.toMatrix_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (f i) (c.sum_repr (b j)).symm
  rw [he, Matrix.det_mul, map_mul, ← Basis.det_apply, mul_comm (v A.det), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (det_bound_matrix hv A r _ (fun i j => h i (c j))) (v.nonneg _)
lemma det_lower (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (b.repr x i) ≤ r i * p x) :
    1 ≤ (∏ i, r i) * p.det b := by
  classical
  have hm : Matrix.of (fun i j => b.coord i (b j)) = (1 : Matrix ι ι K) := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  simpa only [hm, Matrix.det_one, map_one] using p.det_bound hv b.coord r hr h b
lemma Nondegenerate.exists_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : Module.Dual K E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, v (f x) ≤ C * p x := by
  obtain ⟨C, h⟩ := hp f
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (p.nonneg x))⟩
lemma Nondegenerate.det_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v)
    (b : Basis ι K E) : 0 < p.det b := by
  choose r hr h using fun i => hp.exists_pos (b.coord i)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
    (p.det_lower hv b r (fun i => (hr i).le) h)) (Finset.prod_nonneg fun _ _ => (hr _).le)
lemma Nondegenerate.pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) {x : E} (hx : x ≠ 0) : 0 < p x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx
  obtain ⟨C, hC, hf'⟩ := hp.exists_pos f
  exact pos_of_mul_pos_right ((v.pos hf).trans_le (hf' x)) hC.le
lemma Nondegenerate.comp {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (p.comp f).Nondegenerate := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro l
  obtain ⟨C, h⟩ := hp (l.comp g)
  refine ⟨C, fun x => ?_⟩
  have hl : g (f x) = x := DFunLike.congr_fun hg x
  simpa [hl, comp_apply] using h (f x)
lemma nd_of_lower (p : UltrametricSeminorm v E) (b : Basis ι K E)
    (h : ∀ i, ∃ C : ℝ, ∀ x, v (b.repr x i) ≤ C * p x) : p.Nondegenerate := by
  choose C hC using h
  intro f
  refine ⟨∑ i, v (f (b i)) * C i, fun x => ?_⟩
  conv_lhs => rw [← b.sum_repr x, map_sum]
  rw [Finset.sum_mul]
  apply (v.sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i x) (v.nonneg _)
lemma coord_det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (b : Basis ι K E) (x : E) (i : ι) :
    v (b.repr x i) * p.det b ≤ p x * ∏ j ∈ Finset.univ \ {i}, p (b j) := by
  rw [← OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, ← p.det_eq]
  refine (p.det_le_prod _).trans_eq ?_
  rw [← Finset.prod_update_of_mem (Finset.mem_univ i) (fun j => p (b j)) (p x)]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
lemma nd_of_det_pos (p : UltrametricSeminorm v E) (b : Basis ι K E) (h : 0 < p.det b) : p.Nondegenerate := by
  classical
  refine p.nd_of_lower b fun i => ⟨(∏ j ∈ Finset.univ \ {i}, p (b j)) / p.det b,
    fun x => ?_⟩
  rw [mul_comm, ← mul_div_assoc]
  exact (le_div_iff₀ h).mpr (p.coord_det_le b x i)
lemma det_eq_prod (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (h : ∀ x i, v (b.repr x i) * p (b i) ≤ p x) :
    p.det b = ∏ i, p (b i) := by
  refine le_antisymm (p.det_basis_le b) ?_
  rcases (Finset.prod_nonneg (s := Finset.univ) (fun i _ => p.nonneg (b i))).eq_or_lt with he|he
  · rw [← he]; exact p.det_nonneg _
  have hp i : 0 < p (b i) := lt_of_le_of_ne (p.nonneg _) (Ne.symm
    (Finset.prod_ne_zero_iff.mp he.ne' i (Finset.mem_univ _)))
  have h' := p.det_lower hv b (fun i => (p (b i))⁻¹)
    (fun i => inv_nonneg.mpr (hp i).le) (fun i x =>
    (le_inv_mul_iff₀' (hp i)).mpr (h x i))
  rw [Finset.prod_inv_distrib] at h'
  simpa using (le_inv_mul_iff₀ he).mp h'
end UltrametricSeminorm
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.QuotientSeminorm
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
open OAI.NumberTheory.Transcendence.Arith
namespace UltrametricSeminorm
public structure Spot (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  hv : IsNonarchimedean v
public instance : Gauge.System (Spot K) K where
  abv := Spot.v
  IsArch _ := False
  nonarch s _ := s.hv
  mean _ := 0
  light _ := True
lemma isSeminorm (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) :
    Gauge.IsSeminorm (Spot.mk v hv) p where
  nonneg := p.nonneg
  smul := p.smul
  add_le _ _ := p.nonarch.add_le p.nonneg
  nonarch _ := p.nonarch
lemma Nondegenerate.isGauge {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v) :
    Gauge.IsGauge (Spot.mk v hv) p :=
  ⟨p.isSeminorm hv, hp⟩
public def quotient (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
    (hf : Function.Surjective f) : UltrametricSeminorm v F where
  toFun := Gauge.quotient p f
  nonneg' := ((p.isSeminorm hv).quotient hf).nonneg
  smul' := ((p.isSeminorm hv).quotient hf).smul
  add_le' := ((p.isSeminorm hv).quotient hf).nonarch id
section
variable (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
variable (hf : Function.Surjective f)
lemma quotient_le (x : E) : p.quotient hv f hf (f x) ≤ p x :=
  (p.isSeminorm hv).quotient_le f x
lemma le_quotient {y : F} {r : ℝ} (h : ∀ x, f x = y → r ≤ p x) :
    r ≤ p.quotient hv f hf y := Gauge.le_quotient hf h
lemma le_mul_quotient {y : F} {r c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x = y → r ≤ c * p x) :
    r ≤ c * p.quotient hv f hf y := Gauge.le_mul_quotient hf hc h
lemma quotient_eq_iInf (y : F) :
    p.quotient hv f hf y = ⨅ x : {x // f x = y}, p x := by
  have : Nonempty {x // f x = y} := by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨⟨x, hx⟩⟩
  apply le_antisymm
  · exact le_ciInf fun x => by simpa only [x.property] using p.quotient_le hv f hf x
  · refine p.le_quotient _ _ _ fun x hx => ?_
    apply ciInf_le _ (⟨x, hx⟩ : {x // f x = y})
    exact ⟨0, Set.forall_mem_range.mpr fun _ => p.nonneg _⟩
end
namespace Nondegenerate
variable {p : UltrametricSeminorm v E} (hp : p.Nondegenerate)
include hp
lemma quotient (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (p.quotient hv f hf).Nondegenerate := ((hp.isGauge hv).quotient hf).bound
lemma exists_lift (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f)
    (y : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x = y ∧ p x ≤ Real.exp ε * p.quotient hv f hf y :=
  (hp.isGauge hv).exists_lift hf y hε
variable [Fintype ι] [DecidableEq ι]
lemma logDet_eq (hv : IsNonarchimedean v) (b : Basis ι K E) :
    Gauge.logDet (Spot.mk v hv) p b = Real.log (p.det b) := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  apply Real.exp_injective
  rw [Real.exp_log (hp.det_pos hv b), det_def]
  rw [Gauge.logDet, Real.exp_monotone.map_ciInf_of_continuousAt
    Real.continuous_exp.continuousAt ((hp.isGauge hv).bddBelow b)]
  refine iInf_congr fun c => ?_
  have hmul : v (c.det b) * v (b.det c) = 1 := by
    rw [← map_mul, Basis.det_mul_det, Basis.det_self, map_one]
  unfold Gauge.frameCost
  rw [Real.exp_sub, Real.exp_sum, Finset.prod_congr rfl
    (fun i _ => Real.exp_log (hp.pos (c.ne_zero i)))]
  change _ / Real.exp (Real.log (v (b.det c))) = _
  have hpos := v.pos (b.isUnit_det c).ne_zero
  rw [Real.exp_log hpos, div_eq_iff hpos.ne', mul_right_comm, hmul, one_mul]
variable {A : Type} [AddCommGroup A] [Module K A] [Fintype κ] [DecidableEq κ]
lemma log_det_exact (hv : IsNonarchimedean v)
    {i : A →ₗ[K] E} {f : E →ₗ[K] F} (hi : Function.Injective i) (hf : Function.Surjective f)
    {a : Basis ι K A} {b : Basis κ K F} {d : Basis (ι ⊕ κ) K E}
    (hd : Gauge.CompatibleDet i f a b d) :
    Real.log (p.det d) =
      Real.log ((p.comp i).det a) + Real.log ((p.quotient hv f hf).det b) := by
  rw [← hp.logDet_eq hv, ← (hp.comp i hi).logDet_eq hv,
    ← (hp.quotient hv f hf).logDet_eq hv]
  refine le_antisymm ((hp.isGauge hv).logDet_exact_le hd hf) ?_
  have h := (hp.isGauge hv).le_logDet_exact hd hi hf
  rw [Gauge.arch_eq_zero (show ¬ Gauge.IsArch (Spot.mk v hv) from id), mul_zero, add_zero] at h
  exact h
end Nondegenerate
end UltrametricSeminorm
public def AdelicMetric.quotient {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V} (m : AdelicMetric G E)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) : AdelicMetric G F :=
  fun v => (m v).quotient (G.nonarch v) f hf
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.Admissibility
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
namespace GloballyValuedField
lemma aemeasurable (G : GloballyValuedField K V) (x : K) : AEMeasurable (fun v => G.abs v x) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa only [Real.exp_log (AbsoluteValue.pos _ hx)] using (G.integrable x).aemeasurable.exp
lemma ae_int (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ n : ℤ, (n : K) ≠ 0 → G.abs v n = 1 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
  have h : 0 ≤ -(fun v => Real.log (G.abs v n)) := fun v =>
    neg_nonneg.mpr <| Real.log_nonpos ((G.abs v).nonneg _)
      ((G.nonarch v).apply_intCast_le_one)
  have h0 := (integral_eq_zero_iff_of_nonneg h (G.integrable n).neg).mp
    (by simp [integral_neg, G.prod_eq])
  filter_upwards [h0] with v hv
  apply Real.log_injOn_pos ((G.abs v).pos hn) (by simp)
  simpa using hv
lemma ae_rat [CharZero K] (G : GloballyValuedField K V) :
    ∀ᵐ v ∂G.μ, ∀ r : ℚ, r ≠ 0 → G.abs v (r : K) = 1 := by
  filter_upwards [G.ae_int] with v hv r hr
  rw [Rat.cast_def, map_div₀]
  rw [hv _ (by exact_mod_cast Rat.num_ne_zero.mpr hr)]
  simpa using hv r.den (by exact_mod_cast Rat.den_ne_zero r)
lemma aemeasurable_of_countable (G : GloballyValuedField K V) {f : V → ℝ}
    (h : Countable K → AEMeasurable f G.μ) : AEMeasurable f G.μ := by
  rcases G.small with h'|h'
  · exact h h'
  · exact Measurable.aemeasurable (fun _ _ => h' _)
end GloballyValuedField
namespace AdelicMetric.Good
variable {m : AdelicMetric G E}
lemma comp (hm : m.Good) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (m.comp f).Good where
  measurable x := hm.measurable (f x)
  bounded x := hm.bounded (f x)
  lower l := by
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp g)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv x
    have hl : g (f x) = x := DFunLike.congr_fun hg x
    simpa only [AdelicMetric.comp, UltrametricSeminorm.comp_apply, LinearMap.comp_apply, hl] using hv (f x)
lemma sub (hm : m.Good) (S : Submodule K E) : (m.sub S).Good :=
  hm.comp _ S.injective_subtype
lemma ae_nd [FiniteDimensional K E] (hm : m.Good) :
    ∀ᵐ v ∂G.μ, (m v).Nondegenerate := by
  let b := Module.finBasis K E
  choose r _ h using fun i => hm.lower (b.coord i)
  filter_upwards [ae_all_iff.mpr h] with v hv
  exact (m v).nd_of_lower b fun i => ⟨_, hv i⟩
lemma quotient [FiniteDimensional K E] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (m.quotient f hf).Good where
  measurable y := by
    apply G.aemeasurable_of_countable
    intro h
    have : Countable E := (finBasis K E).equivFun.injective.countable
    simp only [AdelicMetric.quotient, UltrametricSeminorm.quotient_eq_iInf]
    exact AEMeasurable.iInf fun x => hm.measurable x
  bounded y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨r, hr, h⟩ := hm.bounded x
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv
    exact ((m v).quotient_le _ _ _ x).trans hv
  lower l := by
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp f)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv y
    apply (m v).le_mul_quotient _ _ _ (Real.exp_pos _).le
    rintro x rfl
    exact hv x
lemma integrable [FiniteDimensional K E] (hm : m.Good) (x : E) :
    Integrable (fun v => Real.log (m v x)) G.μ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨r, hr, h⟩ := hm.bounded x
  obtain ⟨s, hs, h'⟩ := hm.lower l
  refine integrable_of_le_of_le (hm.measurable x).log.aestronglyMeasurable ?_ ?_ hs.neg hr
  · filter_upwards [h', hm.ae_nd] with v hv hd
    apply (Real.le_log_iff_exp_le (hd.pos hx)).mpr
    simpa [hl, mul_comm, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] using hv x
  · filter_upwards [h, hm.ae_nd] with v hv hd
    exact (Real.log_le_iff_le_exp (hd.pos hx)).mpr hv
lemma aemeasurable_det [FiniteDimensional K E] [Fintype ι] (hm : m.Good)
    (x : ι → E) : AEMeasurable (fun v => (m v).det x) G.μ := by
  classical
  apply G.aemeasurable_of_countable
  intro h
  have : Countable E := (finBasis K E).equivFun.injective.countable
  have : Countable (Basis ι K E) :=
    Function.Injective.countable (f := fun b : Basis ι K E => (⇑b)) DFunLike.coe_injective
  simp only [UltrametricSeminorm.det_def]
  exact AEMeasurable.iInf fun b => (G.aemeasurable _).mul
    (Finset.aemeasurable_fun_prod _ fun i _ => hm.measurable _)
variable [FiniteDimensional K E] [Fintype ι]
lemma ae_det_pos (hm : m.Good) (b : Basis ι K E) :
    ∀ᵐ v ∂G.μ, 0 < (m v).det b := by
  filter_upwards [hm.ae_nd] with v hv
  exact hv.det_pos (G.nonarch v) b
lemma integrable_det (hm : m.Good) (b : Basis ι K E) :
    Integrable (fun v => Real.log ((m v).det b)) G.μ := by
  choose r hr h using fun i => hm.lower (b.coord i)
  have hi : Integrable (fun v => ∑ i, r i v) G.μ := integrable_finsetSum _ fun i _ => hr i
  have hj : Integrable (fun v => ∑ i, Real.log (m v (b i))) G.μ :=
    integrable_finsetSum _ fun _ _ => hm.integrable _
  refine integrable_of_le_of_le (hm.aemeasurable_det b).log.aestronglyMeasurable ?_ ?_ hi.neg hj
  · filter_upwards [ae_all_iff.mpr h, hm.ae_det_pos b] with v hv hd
    apply (Real.le_log_iff_exp_le hd).mpr
    rw [Pi.neg_apply, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm,
      Real.exp_sum]
    exact (m v).det_lower (G.nonarch v) b _ (fun _ => (Real.exp_pos _).le) hv
  · filter_upwards [hm.ae_nd, hm.ae_det_pos b] with v hv hd
    apply (Real.log_le_iff_le_exp hd).mpr
    exact ((m v).det_basis_le b).trans_eq (by simp [Real.exp_sum,
      Real.exp_log (hv.pos (b.ne_zero _))])
lemma deg_eq (hm : m.Good) (b : Basis ι K E) :
    m.deg = - ∫ v, Real.log ((m v).det b) ∂G.μ := by
  classical
  let c := finBasis K E
  let e := c.indexEquiv b
  let a := c.reindex e
  have hc (v) : (m v).det c = (m v).det a :=
    by simpa [a] using ((m v).det_reindex c e.symm).symm
  have h : (fun v => Real.log ((m v).det c)) =ᵐ[G.μ]
      fun v => Real.log (G.abs v (b.det a)) + Real.log ((m v).det b) := by
    filter_upwards [hm.ae_det_pos b] with v hv
    rw [hc, (m v).det_eq a b, Real.log_mul
      ((G.abs v).pos (b.isUnit_det a).ne_zero).ne' hv.ne']
  change - (∫ v, Real.log ((m v).det c) ∂G.μ) = _
  rw [integral_congr_ae h, integral_add (G.integrable _) (hm.integrable_det b), G.prod_eq,
    zero_add]
lemma deg_comp [FiniteDimensional K F] (hm : m.Good) (e : F ≃ₗ[K] E) :
    (m.comp e.toLinearMap).deg = m.deg := by
  let b := finBasis K F
  rw [hm.deg_eq (b.map e), AdelicMetric.deg]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun v => congrArg Real.log
    ((m v).det_comp_equiv e b))
lemma deg_le {n : AdelicMetric G E} (hm : m.Good) (hn : n.Good)
    (h : ∀ᵐ v ∂G.μ, ∀ x, m v x ≤ n v x) : n.deg ≤ m.deg := by
  unfold AdelicMetric.deg
  apply neg_le_neg
  apply integral_mono_ae (hm.integrable_det _) (hn.integrable_det _)
  filter_upwards [h, hm.ae_det_pos (finBasis K E)] with v hv hd
  exact Real.log_le_log hd (UltrametricSeminorm.det_mono hv _)
lemma deg_eq_of_equiv [FiniteDimensional K F] {n : AdelicMetric G F}
    (hm : m.Good) (hn : n.Good) (e : E ≃ₗ[K] F)
    (h : ∀ᵐ v ∂G.μ, ∀ x, n v (e x) = m v x) :
    m.deg = n.deg := by
  rw [← hn.deg_comp e]
  refine le_antisymm ((hn.comp e.toLinearMap e.injective).deg_le hm ?_)
    (hm.deg_le (hn.comp e.toLinearMap e.injective) ?_)
  · filter_upwards [h] with v hv x
    exact (hv x).le
  · filter_upwards [h] with v hv x
    exact (hv x).ge
lemma deg_sub_top (hm : m.Good) : (m.sub ⊤).deg = m.deg :=
  hm.deg_comp (Submodule.topEquiv ..)
lemma deg_zero [Subsingleton E] (hm : m.Good) : m.deg = 0 := by
  have : IsEmpty (Fin (finrank K E)) := by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  let b := finBasis K E
  rw [hm.deg_eq b]
  have h (v) : (m v).det b = 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b (fun _ i => isEmptyElim i)]
    simp
  simp [h]
omit [FiniteDimensional K E] in
lemma deg_sub_bot (hm : m.Good) : (m.sub ⊥).deg = 0 := (hm.sub _).deg_zero
open OAI.NumberTheory.Transcendence.Arith
lemma deg_exact {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [FiniteDimensional K F] (hm : m.Good)
    (i : A →ₗ[K] E) (f : E →ₗ[K] F)
    (hi : Function.Injective i) (hf : Function.Surjective f) (h : Function.Exact i f) :
    m.deg = (m.comp i).deg + (m.quotient f hf).deg := by
  obtain ⟨b, hb⟩ := Gauge.exists_compatibleDet hi hf h (finBasis K A) (finBasis K F)
  rw [hm.deg_eq b, AdelicMetric.deg, AdelicMetric.deg, ← neg_add, ← integral_add
    ((hm.comp i hi).integrable_det _) ((hm.quotient f hf).integrable_det _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.ae_nd] with v hv
  exact hv.log_det_exact (G.nonarch v) hi hf hb
lemma deg_ker_quotient [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    m.deg = (m.sub (LinearMap.ker f)).deg + (m.quotient f hf).deg :=
  hm.deg_exact _ _ (LinearMap.ker f).injective_subtype hf (fun x => by simp)
lemma deg_sub_quotient (hm : m.Good) (S : Submodule K E) :
    m.deg = (m.sub S).deg + (m.quotient S.mkQ S.mkQ_surjective).deg := by
  exact hm.deg_exact _ _ S.injective_subtype _ (fun x => by simp)
end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.MultilinearTarget
section
namespace OAI.NumberTheory.Vojta.Geometry
open MeasureTheory Module
variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
  {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
  {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [∀ i, FiniteDimensional K (E i)]
  {F : Type} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
public lemma SlopeInequality.spanning
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    (t : MultilinearMap K E F) (ht : Submodule.span K (Set.range t) = ⊤)
    (c : V → ℝ) (hc : MeasureTheory.Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    finrank K F * ((∑ i, r i) - ∫ v, c v ∂G.μ) ≤ n.deg := by
  let b := finBasis K F
  let d := finrank K F
  let t' := b.det.toMultilinearMap.compMultilinearMap (N := fun _ ↦ E) (fun _ ↦ t)
  have t'ne : t' ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := Foliation.exists_on_generators b.det.toMultilinearMap
      (fun _ ↦ Set.range t) b (by simp [ht])
      (by change b.det b ≠ 0; rw [b.det_self]; exact one_ne_zero)
    choose x hx using hy
    rw [← funext hx] at hy'
    intro e
    exact hy' (show t' (fun i ↦ x i.1 i.2) = 0 from by rw [e]; rfl)
  have bound : ∀ᵐ v ∂G.μ, ∀ x, G.abs v (t' x) ≤
      Real.exp (d * c v - Real.log ((n v).det b)) * ∏ i, m i.2 v (x i) := by
    filter_upwards [hc', hn.ae_det_pos b] with v hv pos
    intro x
    rw [Real.exp_sub, Real.exp_log pos, div_mul_eq_mul_div, le_div_iff₀ pos]
    let y j i := x ⟨j, i⟩
    change G.abs v (b.det (t ∘ y)) * _ ≤ _
    rw [← UltrametricSeminorm.det_eq]
    calc
      _ ≤ ∏ j, n v (t (y j)) := UltrametricSeminorm.det_le_prod _ _
      _ ≤ ∏ j, Real.exp (c v) * ∏ i, m i v (y j i) :=
        Finset.prod_le_prod (fun j _ ↦ (n v).nonneg _) (fun j _ ↦ hv _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
        simp [d, y, Real.exp_nat_mul]
  have h := hs (E := fun i : (Σ _ : Fin d, ι) ↦ E i.2)
    (fun i ↦ m i.2) (fun i ↦ hm _) _ (fun i ↦ hr _) t' t'ne _
    ((hc.const_mul _).sub (hn.integrable_det b)) bound
  simp only [Pi.sub_apply] at h
  rw [Fintype.sum_sigma, MeasureTheory.integral_sub (hc.const_mul _) (hn.integrable_det b), MeasureTheory.integral_const_mul]
    at h
  simp [d] at h
  rw [hn.deg_eq b]
  linarith
public lemma SlopeInequality.target
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    {s : ℝ} (hs' : n.MaxLE s)
    (t : MultilinearMap K E F) (ht : t ≠ 0)
    (c : V → ℝ) (hc : MeasureTheory.Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    (∑ i, r i) - (∫ v, c v ∂G.μ) ≤ s := by
  let S := Submodule.span K (Set.range t)
  let t' := t.codRestrict S (fun x ↦ Submodule.subset_span ⟨x, rfl⟩)
  have span : Submodule.span K (Set.range t') = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have h := hs.spanning hm hr (hn.sub S) t' span c hc hc'
  have hS : 0 < finrank K S := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro bad
    apply ht
    ext x
    exact Submodule.mem_bot K |>.mp (bad ▸ (t' x).property)
  exact le_of_mul_le_mul_left (a := (finrank K S : ℝ)) (h.trans ((hs' S).trans_eq (mul_comm ..)))
    (by exact_mod_cast hS)
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.PositivePart
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
namespace AdelicMetric.Good
variable {m : AdelicMetric G E} [FiniteDimensional K E]
lemma deg_sub_sub (hm : m.Good) (S : Submodule K E) (T : Submodule K S) :
    ((m.sub S).sub T).deg = (m.sub (T.map S.subtype)).deg :=
  ((hm.sub S).sub T).deg_eq_of_equiv (hm.sub _)
    (T.equivMapOfInjective S.subtype S.injective_subtype)
    (Filter.Eventually.of_forall fun _ _ => rfl)
lemma deg_quotient_sub [FiniteDimensional K F] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) (T : Submodule K F) :
    (m.sub (T.comap f)).deg =
      (m.sub (LinearMap.ker f)).deg + ((m.quotient f hf).sub T).deg := by
  let S := T.comap f
  have hi : LinearMap.ker f ≤ S := fun x hx => show f x ∈ T by simp [LinearMap.mem_ker.mp hx]
  let g : S →ₗ[K] T := f.restrict (fun _ hx => hx)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hex : Function.Exact (Submodule.inclusion hi) g := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x.1, show f x.1 = 0 from congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
  have hq : (m.sub S).quotient g hg = (m.quotient f hf).sub T := by
    funext v
    apply UltrametricSeminorm.ext
    intro y
    apply le_antisymm
    · rcases y with ⟨y, hy⟩
      apply (m v).le_quotient (G.nonarch v) f hf (y := y)
      rintro x rfl
      exact (m.sub S v).quotient_le (G.nonarch v) g hg ⟨x, hy⟩
    · apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) f hf x
  change (m.sub S).deg = _
  rw [(hm.sub S).deg_exact (Submodule.inclusion hi) g (Submodule.inclusion_injective _) hg hex,
    hq]
  rfl
lemma supermodular (hm : m.Good) (S T : Submodule K E) :
    (m.sub S).deg + (m.sub T).deg ≤ (m.sub (S ⊔ T)).deg + (m.sub (S ⊓ T)).deg := by
  let U := S.map T.mkQ
  let g : S →ₗ[K] U := T.mkQ.restrict (fun x hx => ⟨x, hx, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let i : ↥(S ⊓ T) →ₗ[K] S := Submodule.inclusion inf_le_left
  have hex : Function.Exact i g := by
    intro x
    constructor
    · intro h
      have hx : T.mkQ x.1 = 0 := congrArg Subtype.val h
      have hT : x.1 ∈ T := by simpa using hx
      exact ⟨⟨x.1, x.2, hT⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (show T.mkQ y.1 = 0 by simpa using y.2.2)
  have hd := hm.deg_quotient_sub T.mkQ T.mkQ_surjective U
  have hU : U.comap T.mkQ = S ⊔ T := by
    rw [show U = S.map T.mkQ from rfl, Submodule.comap_map_eq, T.ker_mkQ]
  let d (V : Submodule K E) := (m.sub V).deg
  change d _ = d _ + _ at hd
  rw [hU, T.ker_mkQ] at hd
  have hi := (hm.sub S).deg_exact i g (Submodule.inclusion_injective _) hg hex
  change d S = d (S ⊓ T) + _ at hi
  have hle := ((hm.quotient T.mkQ T.mkQ_surjective).sub U).deg_le
    ((hm.sub S).quotient g hg) (Filter.Eventually.of_forall fun v y => by
      apply (m.sub S v).le_quotient
      rintro x rfl
      exact (m v).quotient_le (G.nonarch v) T.mkQ T.mkQ_surjective x)
  change d S + d T ≤ d (S ⊔ T) + d (S ⊓ T)
  linarith
private lemma lattice {L : Type} [Lattice L] [OrderBot L]
    (hw : WellFounded (fun a b : L => a < b)) (hw' : WellFounded (fun a b : L => b < a))
    (d : L → ℝ) (h : ∀ a b, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) :
    ∃ a, (∀ b, d b ≤ d a) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b < a, d b + δ ≤ d a := by
  obtain ⟨a, ha, hmax⟩ := hw'.has_min
    {x | ∃ δ : ℝ, 0 < δ ∧ ∀ y < x, d y + δ ≤ d x}
    ⟨⊥, 1, zero_lt_one, fun _ hy => False.elim (not_lt_of_ge bot_le hy)⟩
  refine ⟨a, fun b => ?_, ha⟩
  obtain ⟨δ, hδ, ha⟩ := ha
  have ha' (y) (hy : y ≤ a) : d y ≤ d a := by
    rcases hy.eq_or_lt with rfl|hy
    · exact le_rfl
    · linarith [ha y hy]
  by_contra! hb
  have hne : d a < d (a ⊔ b) := by
    linarith [ha' (a ⊓ b) inf_le_left, h a b]
  obtain ⟨c, hc, hmin⟩ := hw.has_min
    {x | a ≤ x ∧ d a < d x} ⟨a ⊔ b, le_sup_left, hne⟩
  obtain ⟨hac, hdc⟩ := hc
  have hac' : a < c := hac.lt_of_ne (fun he => hdc.ne (congrArg d he))
  apply hmax c _ hac'
  refine ⟨min δ (d c - d a), lt_min hδ (sub_pos.mpr hdc), fun y hy => ?_⟩
  rcases (show a ⊔ y ≤ c from sup_le hac hy.le).eq_or_lt with he|he
  · have hm : a ⊓ y < a := inf_le_left.lt_of_ne fun hm => by
      rw [← he, sup_eq_right.mpr (hm ▸ inf_le_right)] at hy
      exact (lt_irrefl y) hy
    have hs := h a y
    rw [he] at hs
    linarith [min_le_left δ (d c - d a), ha _ hm]
  · have : d (a ⊔ y) ≤ d a := le_of_not_gt fun h' => hmin _ ⟨le_sup_left, h'⟩ he
    linarith [min_le_right δ (d c - d a), ha' (a ⊓ y) inf_le_left, h a y]
lemma posPart_exists (hm : m.Good) :
    ∃ S : Submodule K E, (∀ U : Submodule K E, (m.sub U).deg ≤ (m.sub S).deg) ∧
      (∃ r : ℝ, 0 < r ∧ (m.sub S).MinGE r) ∧
      (m.quotient S.mkQ S.mkQ_surjective).MaxLE 0 := by
  have hw : WellFounded (fun a b : Submodule K E => a < b) :=
    Subrelation.wf (r := fun a b : Submodule K E => finrank K a < finrank K b)
      (fun {_ _} => Submodule.finrank_lt_finrank_of_lt)
      (measure (fun a : Submodule K E => finrank K a)).wf
  obtain ⟨S, hmax, δ, hδ, hlt⟩ :=
    lattice hw wellFounded_gt (fun S => (m.sub S).deg) hm.supermodular
  refine ⟨S, hmax, ⟨δ / ((finrank K S : ℝ) + 1), by positivity, fun T => ?_⟩, fun U => ?_⟩
  · rw [hm.deg_sub_sub S T]
    rcases (S.map_subtype_le T).eq_or_lt with he|he
    · have hn := LinearEquiv.finrank_eq (T.equivMapOfInjective S.subtype S.injective_subtype)
      rw [he] at hn
      have hd : (m.sub (T.map S.subtype)).deg = (m.sub S).deg :=
        congrArg (fun z => (m.sub z).deg) he
      rw [hd, hn, sub_self, mul_zero, sub_self]
    · refine le_trans ?_ (show δ ≤ _ by linarith [hlt _ he])
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith [show (0 : ℝ) ≤ finrank K T by positivity]
  · have h := hm.deg_quotient_sub S.mkQ S.mkQ_surjective U
    have hd : (m.sub (LinearMap.ker S.mkQ)).deg = (m.sub S).deg :=
      congrArg (fun z => (m.sub z).deg) S.ker_mkQ
    rw [hd] at h
    rw [zero_mul]
    linarith [hmax (U.comap S.mkQ)]
end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Foliation.SlopeTransfer
section
noncomputable section
open MeasureTheory Module Function
namespace OAI.NumberTheory.Vojta.Geometry
section
variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
public lemma SlopeInequality.unit (h : SlopeInequality) (m : AdelicMetric G E)
    (hm : m.Good) (hst : ∀ᵐ v ∂G.μ, (m v).Strict) (r : ℝ) (hr : m.MinGE r)
    (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ E) K) (hne : ∃ x, t x ≠ 0)
    (c : V → ℝ) (hc : MeasureTheory.Integrable c G.μ)
    (hb : ∀ᵐ v ∂G.μ, ∀ x, (∀ i, m v (x i) ≤ 1) →
      G.abs v (t x) ≤ Real.exp (c v)) :
    (Fintype.card ι : ℝ)*r ≤ ∫ v, c v ∂G.μ := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply h (fun _ ↦ m) (fun _ ↦ hm) _ (fun _ ↦ hr) t (by rintro rfl; simp at hne) c hc
  filter_upwards [hst, hb] with v hv hb
  exact UltrametricSeminorm.multilinear_bound_scalar (fun _ ↦ hv) t _ (Real.exp_nonneg _) hb
end
namespace Foliation
variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (P : Submodule K (Derivation k K K))
private lemma br_right (d e : P) (a : K) :
    P.mkQ ⁅d.val, (a • e).val⁆ = a • P.mkQ ⁅d.val, e.val⁆ := by
  have h : ⁅d.val, (a • e).val⁆ = a • ⁅d.val, e.val⁆ + d.val a • e.val := by
    ext
    simp [Derivation.commutator_apply, Derivation.leibniz]
  have he : P.mkQ e.val = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact e.2
  rw [h, map_add, map_smul, map_smul, he, smul_zero, add_zero]
private def br : MultilinearMap K (fun _ : Bool ↦ ↥P) (Derivation k K K ⧸ P) := .mk'
  (fun d ↦ P.mkQ ⁅(d false).val, (d true).val⁆)
  (by
    intro d i x y
    cases i <;> simp [add_lie, lie_add])
  (by
    intro d i a x
    cases i <;> simp only [update_self, update_of_ne Bool.false_ne_true,
      update_of_ne Bool.false_ne_true.symm]
    · rw [← lie_skew (a • x).val, map_neg, br_right, ← lie_skew x.val, map_neg,
        smul_neg]
    · rw [br_right])
variable [CharZero K] [FiniteDimensional K (Derivation k K K)] {V : Type}
  [MeasurableSpace V] {G : GloballyValuedField K V} (h : SlopeInequality)
  (m : AdelicMetric G (Derivation k K K)) (hm : m.Good)
  (hv : ∀ᵐ v ∂G.μ, (m v).Strict ∧
    (∀ D, m v D ≤ 1 → ∀ x, G.abs v x ≤ 1 → G.abs v (D x) ≤ 1) ∧
    (∀ D E, m v D ≤ 1 → m v E ≤ 1 → m v ⁅D, E⁆ ≤ 1))
include h hm hv in
public lemma algebraic_of_gap (r : ℝ) (hr : 0 < r) (hp : (m.sub P).MinGE r)
    (hn : (m.quotient P.mkQ P.mkQ_surjective).MaxLE 0) :
    Involutive P ∧ HasFirst P := by
  have hst : ∀ᵐ v ∂G.μ, (m.sub P v).Strict := by
    filter_upwards [hv] with v hv x hx
    exact hv.1 x.val (fun e ↦ hx (Subtype.ext e))
  have hb : br P = 0 := by
    by_contra hne
    suffices (∑ _i : Bool, r) - (∫ _v, (0 : ℝ) ∂G.μ) ≤ 0 by
      simp at this
      linarith
    apply h.target (fun _ ↦ hm.sub P) (fun _ ↦ hp) (hm.quotient _ _) hn
      (br P) hne (fun _ ↦ 0) (integrable_zero _ _ _)
    filter_upwards [hv, hst] with v hv hst
    apply UltrametricSeminorm.multilinear_bound (fun _ ↦ hst) _ (UltrametricSeminorm.zero _) (UltrametricSeminorm.smul _) (br P)
      _ (Real.exp_nonneg _)
    rw [Real.exp_zero]
    intro x hx
    exact ((m v).quotient_le (G.nonarch v) P.mkQ P.mkQ_surjective
      ⁅(x false).val, (x true).val⁆).trans (hv.2.2 _ _ (hx false) (hx true))
  have hi : Involutive P := by
    intro d e
    apply (P.ker_mkQ.le)
    rw [LinearMap.mem_ker]
    let x (b : Bool) := if b then e else d
    exact show br P x = 0 by rw [hb]; rfl
  refine ⟨hi, first P hi (m.sub P) ?_ r hr (h.unit _ (hm.sub P) hst r hp)⟩
  filter_upwards [hv] with v hv d
  exact hv.2.1 d.val
end Foliation
open Foliation
public theorem foliationTransfer (h : SlopeInequality) : Transfer := by
  intro k K V _ _ _ _ _ _ G m hm hv hi
  obtain ⟨P, hp, ⟨r, hr, hr'⟩, hn⟩ := hm.posPart_exists
  obtain ⟨I, _, x, hx, hPx⟩ := (algebraic_of_gap P h m hm hv r hr hr' hn).2
  intro S
  rw [zero_mul, sub_nonneg]
  exact (hp S).trans (hi I x hx P hPx)
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TensorReduction
section
namespace OAI.NumberTheory.Vojta.Geometry
public theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TensorSlopeBound
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag
variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
lemma deg_scalar (m : AdelicMetric G K) (hm : m.Good) :
    m.deg = - ∫ v, Real.log (m v 1) ∂G.μ := by
  let b := Basis.singleton Unit K
  have h (v) : (m v).det b = m v 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b]
    · simp [b]
    · intro x i
      exact le_of_eq (by simpa [b] using ((m v).smul x 1).symm)
  simp only [hm.deg_eq b, h]
variable {n : ℕ} (b : Basis (Fin n) K E)
public def cut (j : ℕ) : Submodule K E where
  carrier := {x | ∀ i : Fin n, j ≤ i.val → b.coord i x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' _ _ hx i hi := by rw [map_smul, hx i hi, smul_zero]
lemma cut_n : cut b n = ⊤ :=
  top_unique (fun _ _ i hi => False.elim (not_le_of_gt i.isLt hi))
lemma cut_step (j : ℕ) : cut b j ≤ cut b (j + 1) :=
  fun _ hx i hi => hx i (le_of_lt hi)
public def proj (i : Fin n) : cut b (i.val + 1) →ₗ[K] K :=
  (b.coord i).comp (cut b (i.val + 1)).subtype
lemma proj_surj (i : Fin n) : Function.Surjective (proj b i) := by
  have hb : b i ∈ cut b (i.val + 1) := by
    intro j hj
    simp [(show i < j from hj).ne]
  intro a
  exact ⟨a • ⟨b i, hb⟩, by simp [proj]⟩
lemma proj_exact (i : Fin n) :
    Function.Exact (Submodule.inclusion (cut_step b i.val)) (proj b i) := by
  intro x
  constructor
  · intro h
    have hx : x.1 ∈ cut b i.val := by
      intro j hj
      rcases (show i ≤ j from hj).eq_or_lt with rfl|hj
      · exact h
      · exact x.2 j hj
    exact ⟨⟨x.1, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2 i le_rfl
lemma rank_step [FiniteDimensional K E] (i : Fin n) :
    finrank K (cut b (i.val + 1)) = 1 + finrank K (cut b i.val) := by
  rw [← (proj b i).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (proj_surj b i),
    (proj_exact b i).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]
  simp
variable (m : AdelicMetric G E)
public def line (i : Fin n) : AdelicMetric G K :=
  (m.sub (cut b (i.val + 1))).quotient (proj b i) (proj_surj b i)
public def cost (i : Fin n) (v : V) : ℝ := Real.log (line b m i v 1)
lemma adapted {v : V} (hm : (m v).Nondegenerate) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin n) K E,
      InvariantTheory.Upper b a ∧ (∀ i, b.repr (a i) i = 1) ∧
      ∀ i, m v (a i) ≤ Real.exp (ε + cost b m i v) := by
  have step (i : Fin n) :
      ∃ x : E, (∀ j, i < j → b.repr x j = 0) ∧ b.repr x i = 1 ∧
        m v x ≤ Real.exp (ε + cost b m i v) := by
    have h : (m.sub (cut b (i.val + 1)) v).Nondegenerate :=
      hm.comp _ (Submodule.injective_subtype _)
    have hpos : 0 < line b m i v 1 :=
      (h.quotient (G.nonarch v) _ (proj_surj b i)).pos one_ne_zero
    obtain ⟨x, hx, hle⟩ := h.exists_lift (G.nonarch v) _ (proj_surj b i) 1 hε
    refine ⟨x, x.2, hx, ?_⟩
    rw [Real.exp_add, cost, Real.exp_log hpos]
    exact hle
  choose x hx diag hle using step
  have hd : b.det x = 1 := by
    have ht : (b.toMatrix x).BlockTriangular id := fun _ _ h => hx _ _ h
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
    simp [Basis.toMatrix_apply, diag]
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (by rw [hd]; exact one_ne_zero))
  refine ⟨Basis.mk li sp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hx, diag, hle⟩
lemma weight_bound (d : ℕ → ℝ) (hd : ∀ j, d j ≤ d n)
    (w : Fin n → ℝ) (hw : Monotone w) (a : ℝ) (ha : ∀ i, a ≤ w i) :
    ∑ i, w i * (d i.val - d (i.val + 1)) ≤ a * (d 0 - d n) := by
  induction n generalizing d a with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ w 0 * (d 0 - d 1) + w 0 * (d 1 - d (n + 1)) :=
        add_le_add le_rfl <| ih (fun j => d (j + 1)) (fun _ => hd _) (fun i => w i.succ)
          (fun _ _ h => hw (Fin.succ_le_succ_iff.mpr h)) _ (fun _ => hw (Fin.zero_le _))
      _ = w 0 * (d 0 - d (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_right (ha 0) (sub_nonpos.mpr (hd 0))
variable [FiniteDimensional K E]
lemma good_line (hm : m.Good) (i : Fin n) : (line b m i).Good :=
  (hm.sub _).quotient _ _
lemma integrable (hm : m.Good) (i : Fin n) :
    Integrable (cost b m i) G.μ :=
  (good_line b m hm i).integrable _
lemma degree_step (hm : m.Good) (i : Fin n) :
    (m.sub (cut b (i.val + 1))).deg =
      (m.sub (cut b i.val)).deg - ∫ v, cost b m i v ∂G.μ := by
  change _ = _ - ∫ v, Real.log (line b m i v 1) ∂G.μ
  rw [sub_eq_add_neg, ← deg_scalar _ (good_line b m hm i)]
  exact (hm.sub _).deg_exact _ _ (Submodule.inclusion_injective _) _ (proj_exact b i)
lemma weight_le (hm : m.Good) {r : ℝ} (hr : m.MinGE r)
    (w : Fin n → ℕ) (hw : Monotone w) :
    ∑ i, (w i : ℝ) * (∫ v, cost b m i v ∂G.μ) ≤ - ↑(∑ i, w i) * r := by
  let D (S : Submodule K E) := (m.sub S).deg - finrank K S * r
  let d j := D (cut b j)
  have hd j : d j ≤ d n := by
    unfold d
    rw [cut_n]
    unfold D
    rw [hm.deg_sub_top, finrank_top]
    linarith only [hr (cut b j)]
  rw [Nat.cast_sum, neg_mul, ← zero_sub, le_sub_iff_add_le, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have we := weight_bound d hd (fun i => (w i : ℝ)) (fun _ _ h => Nat.cast_le.mpr (hw h))
    0 (fun _ => Nat.cast_nonneg _)
  rw [zero_mul] at we
  refine le_trans (le_of_eq ?_) we
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d D
  rw [rank_step, degree_step b m hm, Nat.cast_add, Nat.cast_one]
  ring
end Flag
open Filter Topology
lemma local_estimate
    {K : Type} [Field K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {n : ι → ℕ} {t : MultilinearMap K E K}
    (c : InvariantTheory.Certificate n t) (m : ∀ i, AdelicMetric G (E i))
    (v : V) (g : ℝ)
    (hm : ∀ i, (m i v).Nondegenerate)
    (hg : ∀ x, G.abs v (t x) ≤ Real.exp g * ∏ i, m i v (x i)) :
    Real.log (G.abs v c.q) ≤
      c.m * g + ∑ i, ∑ j, c.w i j * Flag.cost (c.basis i) (m i) j v := by
  let f i j := Flag.cost (c.basis i) (m i) j v
  let R (ε : ℝ) := c.m * g + ∑ i, ∑ j, c.w i j * (ε + f i j)
  have hR : Continuous R := by unfold R; fun_prop
  suffices Real.log (G.abs v c.q) ≤ R 0 by simpa [R, f]
  apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hR.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose a upper diag hle using fun i =>
    Flag.adapted (c.basis i) (m i) (hm i) (show 0 < ε from hε)
  apply (Real.log_le_iff_le_exp ((G.abs v).pos c.q_ne)).mpr
  have h := c.le (G.abs v) (G.nonarch v) a upper
    (fun i j => Real.exp (ε + f i j)) (Real.exp g)
    (fun j => (hg _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => (m _ v).nonneg _) (fun _ _ => hle _ _))
      (Real.exp_pos _).le))
  unfold R
  rw [Real.exp_add]
  simpa [diag, Real.exp_sum, Real.exp_nat_mul] using h
public theorem slopeInequality (git : InvariantTheory.TensorPrinciple) : SlopeInequality := by
  intro K _ _ V _ G ι _ E _ _ _ m hm r hr t ht g hg h
  obtain ⟨c⟩ := git.exists_cert (fun i => finrank K (E i)) (fun _ => rfl) ht
  let f i j v := c.w i j * Flag.cost (c.basis i) (m i) j v
  have hf i j : Integrable (f i j) G.μ := (Flag.integrable _ _ (hm i) j).const_mul _
  let F i v := ∑ j, f i j v
  have hF i : Integrable (F i) G.μ := integrable_finsetSum _ (fun j _ => hf i j)
  have hle i : (∫ v, F i v ∂G.μ) ≤ -(c.m : ℝ) * r i := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    simpa only [f, integral_const_mul, c.w_sum] using
      Flag.weight_le (c.basis i) _ (hm i) (hr i) _ (c.w_mono i)
  have hs : Integrable (fun v => ∑ i, F i v) G.μ := integrable_finsetSum _ (fun i _ => hF i)
  have key : 0 ≤ c.m * (∫ v, g v ∂G.μ) + ∑ i, ∫ v, F i v ∂G.μ := by
    rw [← G.prod_eq c.q, ← integral_const_mul, ← integral_finsetSum _ (fun i _ => hF i),
      ← integral_add (hg.const_mul _) hs]
    refine integral_mono_ae (G.integrable _) ((hg.const_mul _).add hs) ?_
    filter_upwards [ae_all_iff.mpr (fun i => (hm i).ae_nd), h] with v hm hg
    exact local_estimate c m v (g v) hm hg
  apply le_of_mul_le_mul_left _ (show 0 < (c.m : ℝ) by exact_mod_cast c.m_pos)
  rw [← sub_nonneg, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  exact key.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hle i)))
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.JacobianEnvelope
section
section
noncomputable section
open Module MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {V : Type} [MeasurableSpace V]
lemma upper_envelope {ι : Type} [Countable ι] {μ : Measure V} {f : ι → V → ℝ}
    (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ (s : Finset ι), ∀ hs : s.Nonempty, ∫ v, s.sup' hs f v ∂μ ≤ 0) :
    ∃ g : V → ℝ, Integrable g μ ∧ (∫ v, g v ∂μ) ≤ 0 ∧ ∀ᵐ v ∂μ, ∀ i, f i v ≤ g v := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, integrable_zero _ _ _, by simp, by simp⟩
  let a := Classical.ofNonempty (α := ι)
  let B := - ∫ v, f a v ∂μ
  have hB : 0 ≤ B := neg_nonneg.mpr <| by simpa using h {a} (by simp)
  let d (s : Finset ι) : V → ℝ := (insert a s).sup' (by simp) f - f a
  let e (s : Finset ι) v := ENNReal.ofReal (d s v)
  let u v := ⨆ s, e s v
  have hi (s : Finset ι) (hs : s.Nonempty) : Integrable (s.sup' hs f) μ :=
    Finset.sup'_induction hs f (p := fun g => Integrable g μ)
      (fun _ h₁ _ h₂ => h₁.sup h₂) (fun i _ => hf i)
  have hd s : Integrable (d s) μ := (hi _ _).sub (hf a)
  have he s : AEMeasurable (e s) μ := (hd s).aemeasurable.ennreal_ofReal
  have hm : Monotone e := by
    intro s t hst v
    apply ENNReal.ofReal_le_ofReal
    exact (sub_le_sub_right
      (Finset.sup'_mono f (Finset.insert_subset_insert a hst) (by simp)) (f a) v)
  have hub : (∫⁻ v, u v ∂μ) ≤ ENNReal.ofReal B := by
    dsimp [u]
    rw [lintegral_iSup_directed he hm.directed_le]
    refine iSup_le fun s => ?_
    have nn : 0 ≤ d s := sub_nonneg.mpr (Finset.le_sup' f (Finset.mem_insert_self ..))
    rw [← ofReal_integral_eq_lintegral_ofReal (hd s) (Filter.Eventually.of_forall nn)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub' (hi _ _) (hf a)]
    simpa only [B, zero_sub] using sub_le_sub_right (h (insert a s) (by simp)) (∫ v, f a v ∂μ)
  have fin := (hub.trans_lt ENNReal.ofReal_lt_top).ne
  have hu := AEMeasurable.iSup he
  have real := integrable_toReal_of_lintegral_ne_top hu fin
  refine ⟨fun v => (u v).toReal + f a v, real.add (hf a), ?_, ?_⟩
  · rw [integral_add real (hf a), integral_toReal hu (ae_lt_top' hu fin)]
    simpa [B] using add_le_add_left (ENNReal.toReal_le_of_le_ofReal hB hub) (∫ v, f a v ∂μ)
  filter_upwards [ae_lt_top' hu fin] with v hv i
  rw [← sub_le_iff_le_add]
  refine (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp ?_
  refine le_trans ?_ (le_iSup _ ({i} : Finset ι))
  exact ENNReal.ofReal_le_ofReal
    (sub_le_sub_right (Finset.le_sup' f (by simp : i ∈ insert a ({i} : Finset ι)) v) _)
variable {K ι : Type} [Field K] [Fintype ι]
  {G : GloballyValuedField K V} {τ : V → ℝ}
lemma Steps.cost (h : G.Steps τ) :
    ∀ᵐ v ∂G.μ, ∀ x : K, x ≠ 0 → G.abs v x ≠ 1 → τ v ≤ |Real.log (G.abs v x)| := by
  filter_upwards [h.discrete] with v hv x hx h1
  rcases hv x with hx₁ | hx₁
  · have hi := hv x⁻¹
    rw [map_inv₀, Real.log_inv] at hi
    rcases hi with hi | hi
    · exact (h1 (by
        rw [← Real.exp_log ((G.abs v).pos hx),
          le_antisymm hx₁ (neg_nonpos.mp hi), Real.exp_zero])).elim
    exact hi.trans (neg_le_abs _)
  exact hx₁.trans (le_abs_self _)
lemma Steps.integrable_charge (h : G.Steps τ) (y : ι → K) (hy : ∀ i, y i ≠ 0) :
    Integrable (fun v => if ∀ i, G.abs v (y i) = 1 then 0 else τ v) G.μ := by
  let s v := ∑ i, |Real.log (G.abs v (y i))|
  have hs : Integrable s G.μ := integrable_finsetSum _ fun _ _ => (G.integrable _).abs
  have hm : Integrable (fun v => min (s v) (τ v)) G.μ := by
    refine hs.mono' ((hs.aemeasurable.min h.meas).aestronglyMeasurable) ?_
    filter_upwards [h.nonneg] with v hv
    rw [Real.norm_of_nonneg (le_min (Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)]
    exact min_le_left ..
  apply hm.congr
  filter_upwards [h.nonneg, h.cost] with v hv hc
  split
  · rename_i h1; simp [s, h1, hv]
  · rename_i h1
    obtain ⟨i, hi⟩ := not_forall.mp h1
    exact min_eq_right ((hc _ (hy _) hi).trans
      (Finset.single_le_sum (f := fun j => |Real.log (G.abs v (y j))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
variable {k : Type} [Field k] [Algebra k K] [DecidableEq ι]
lemma LogJac.envelope_raw [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (E : IntermediateField k K) (x : ι → E)
    (hx : AlgebraicIndependent k x)
    (hgen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (b : Basis ι E Ω[E⁄k]) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ y : ι → E,
        G.abs v (b.det (fun i => dlog k (y i)) : K) ≤
          Real.exp (g v + if ∀ i, G.abs v (y i : K) = 1 then 0 else τ v) := by
  let Good (y : ι → E) := b.det (fun i => dlog k (y i)) ≠ 0
  have nz (y : Subtype Good) (i : ι) : y.val i ≠ 0 := by
    intro h
    exact y.2 (b.det.map_coord_zero i (by simp [h]))
  let f (y : Subtype Good) := G.logJacAt τ b y.val
  have hf y : Integrable (f y) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun i => by exact_mod_cast nz y i))
  have hs' (s : Finset (Subtype Good)) (h : s.Nonempty) :
      ∫ v, s.sup' h f v ∂G.μ ≤ 0 := by
    have : Nonempty s := h.coe_sort
    have ineq := hj E ι x hx hgen b s
      (fun y => y.val.val) (fun y => nz y.val) (fun y => y.val.property)
    have eq (v : V) : s.sup' h f v = ⨆ y : s, f y.val v := by
      rw [Finset.sup'_apply]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun y hy =>
          le_ciSup (f := fun y : s => f y.val v) (Set.finite_range _).bddAbove ⟨y, hy⟩)
      · exact ciSup_le (fun y => Finset.le_sup' (fun i => f i v) y.property)
    simp_rw [eq]
    exact ineq
  obtain ⟨g, hg, hi, hh⟩ := upper_envelope hf hs'
  refine ⟨g, hg, hi, ?_⟩
  filter_upwards [hh] with v hv y
  by_cases hy : b.det (fun i => dlog k (y i)) = 0
  · rw [hy]; simpa using Real.exp_nonneg _
  · exact (Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hy))).mp
      (sub_le_iff_le_add.mp (hv ⟨y, hy⟩))
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
open KaehlerDifferential
variable {V K k ι U : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  [AddCommGroup U] [Module K U]
public def localO (G : GloballyValuedField K V) (v : V) : ValuationSubring K :=
  (OAI.NumberTheory.Transcendence.Gauss.toValuation (G.abs v) (G.nonarch v)).valuationSubring
variable (k) in
public def lat (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) : Submodule (G.localO v) Ω[K⁄k] :=
  Submodule.span _ (dlog k '' {x | τ v = 0 ∨ G.abs v x = 1})
variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
lemma localO_mem {x : K} : x ∈ G.localO v ↔ G.abs v x ≤ 1 := Iff.rfl
lemma lat_mem {x : K} (hx : τ v = 0 ∨ G.abs v x = 1) :
    dlog k x ∈ G.lat k τ v :=
  Submodule.subset_span ⟨x, hx, rfl⟩
lemma abs_sum_le_max {s : Finset ι} {f : ι → K} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, G.abs v (f i) ≤ c) :
    G.abs v (∑ i ∈ s, f i) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact ((G.nonarch v).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
variable [Fintype ι]
lemma bound_span_range {E : Type} (u : E → U) (f : MultilinearMap K (fun _ : ι => U) K)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ι → E, G.abs v (f (u ∘ y)) ≤ c)
    (w : ι → U) (hw : ∀ i, w i ∈ Submodule.span (G.localO v) (Set.range u)) :
    G.abs v (f w) ≤ c := by
  classical
  rw [← Set.image_univ] at hw
  choose t _ a ha using fun i => (Submodule.mem_span_image_iff_exists_fun _).mp (hw i)
  change ∀ i, ∑ j, (a i j : K) • u j = w i at ha
  rw [← funext ha, f.map_sum]
  refine abs_sum_le_max hc fun r _ => ?_
  rw [f.map_smul_univ, smul_eq_mul, map_mul, map_prod]
  refine (mul_le_of_le_one_left ((G.abs v).nonneg _) ?_).trans (h _)
  exact Finset.prod_le_one (fun _ _ => (G.abs v).nonneg _) (fun _ _ => (a _ _).property)
variable [DecidableEq ι]
lemma cramer_bound (L : Submodule (G.localO v) U) (b : Basis ι K U)
    {c : ℝ} (hc : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ c)
    (a : Basis ι K U) (ha : ∀ i, a i ∈ L)
    {x : U} (hx : x ∈ L) (i : ι) :
    G.abs v (b.det a) * G.abs v (a.repr x i) ≤ c := by
  have h := hc (Function.update (⇑a) i x) (fun j => by
    rw [Function.update_apply]
    split
    · exact hx
    · exact ha _)
  rwa [b.det.eq_smul_basis_det a, AlternatingMap.smul_apply,
       OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul] at h
lemma sharpen {E : Type} (u : E → U) (L : Submodule (G.localO v) U) (b : Basis ι K U)
    (hL : L ≤ Submodule.span (G.localO v) (Set.range u))
    (c d : ℝ)
    (gap : ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ d ≤ Real.log (G.abs v x))
    (cheap : ∀ y : ι → E, G.abs v (b.det (u ∘ y)) ≤ Real.exp (c + d))
    (sharp : ∀ y : ι → E, (∀ i, u (y i) ∈ L) → G.abs v (b.det (u ∘ y)) ≤ Real.exp c)
    (w : ι → U) (hw : ∀ i, w i ∈ L) :
    G.abs v (b.det w) ≤ Real.exp c := by
  by_contra! bad
  obtain ⟨a, rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b
    ((map_ne_zero _).mp ((Real.exp_nonneg _).trans_lt bad).ne')
  let h := bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _) cheap
  have mem (y : E) : u y ∈ L := by
    rw [← a.sum_repr (u y)]
    refine L.sum_mem fun i _ => ?_
    let x := a.repr (u y) i
    suffices hx : G.abs v x ≤ 1 from L.smul_mem (⟨x, hx⟩ : G.localO v) (hw i)
    by_contra! hx
    have hlog := (gap x).resolve_left (Real.log_pos hx).not_ge
    apply not_lt_of_ge (cramer_bound _ b h a (fun j => hL (hw j))
      (Submodule.subset_span ⟨y, rfl⟩) i)
    rw [Real.exp_add]
    exact mul_lt_mul bad ((Real.le_log_iff_exp_le (zero_lt_one.trans hx)).mp hlog)
      (Real.exp_pos _) ((G.abs v).nonneg _)
  exact bad.not_ge <| bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _)
    (fun y => sharp y (fun _ => mem _)) a (fun i => hL (hw i))
variable {E : IntermediateField k K}
lemma chart_lift (f : U →ₗ[K] Ω[K⁄k]) (b : Basis ι K U) (b' : Basis ι E Ω[E⁄k])
    (hb : ∀ i, f (b i) = map k k E K (b' i)) :
    ∃ u : E → U, (∀ y, f (u y) = dlog k (y : K)) ∧
      ∀ y : ι → E, b.det (u ∘ y) = (b'.det (fun i => dlog k (y i)) : K) := by
  let u y := b.equivFun.symm (fun i => algebraMap E K (b'.repr (dlog k y) i))
  refine ⟨u, fun y => ?_, fun y => ?_⟩
  · rw [← IntermediateField.algebraMap_apply, ← map_dlog]
    unfold u
    rw [Basis.equivFun_symm_apply, map_sum]
    simp_rw [map_smul, hb, IsScalarTower.algebraMap_smul]
    have h := congrArg (map k k E K) (b'.sum_repr (dlog k y))
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact ((map k k E K).map_smul _ _).symm
  · rw [Basis.det_apply, Basis.det_apply, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, Function.comp_apply, ← Basis.equivFun_apply]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    rfl
variable [CharZero k]
omit [DecidableEq ι] in
lemma lat_comap_le (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (b : Basis ι K U) (x : ι → E) (hb : ∀ i, f (b i) = D k K (x i : K))
    (u : E → U) (hu : ∀ y, f (u y) = dlog k (y : K)) :
    (G.lat k τ v).comap (f.restrictScalars (G.localO v)) ≤
      Submodule.span (G.localO v) (Set.range u) := by
  let F := f.restrictScalars (G.localO v)
  have eq : F ∘ u = fun y => dlog k (algebraMap E K y) := funext hu
  apply (Submodule.map_le_map_iff_of_injective (f := F) hf ..).mp
  rw [Submodule.map_span, ← Set.range_comp, eq]
  rintro _ ⟨w, hw, rfl⟩
  apply iso.restrict k E (G.localO v) hk (f w)
  · exact (Submodule.span_mono (Set.image_subset_range _ _) : G.lat k τ v ≤ _) hw
  · rw [← b.sum_repr w, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hb, ← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x i, rfl⟩))
lemma unit_of_lat_mem (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (hτ : τ v ≠ 0) {y : K} (hy : y ≠ 0) (hw : dlog k y ∈ G.lat k τ v) :
    G.abs v y = 1 := by
  have h : G.lat k τ v ≤
      Submodule.span (G.localO v) (dlog k '' {x | x ∈ G.localO v ∧ x⁻¹ ∈ G.localO v}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    intro x (hx : τ v = 0 ∨ G.abs v x = 1)
    simp [localO_mem, hx.resolve_left hτ]
  have hu := iso.unit k (G.localO v) hk y (h hw)
  rw [localO_mem, localO_mem, map_inv₀, inv_le_one₀ ((G.abs v).pos hy)] at hu
  exact le_antisymm hu.1 hu.2
variable (k) in
public def DetBound (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ {ι U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup U] [Module K U]
    {t : ι → K}, AlgebraicIndependent k t →
    ∀ (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]), Function.Injective f →
    (∀ i, f (b i) = D k K (t i)) →
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) →
        G.abs v (b.det w) ≤ Real.exp (g v)
open IntermediateField OAI.NumberTheory.Transcendence.Fields in
lemma LogJac.detBound [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    (iso : DlogIsometry) :
    G.DetBound k τ := by
  intro I M _ _ _ _ t ht b f hf hb
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift f b b' (fun i => by
    rw [hb, kaehlerBasis_apply, map_D]; rfl)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap w hw
  refine sharpen u _ b (lat_comap_le iso hk' f hf b x hb u hu) _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add (le_refl _) ?_))
    split <;> first | assumption | exact le_refl _
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr ?_)
    by_cases h : τ v = 0
    · simp [h]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem iso hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [if_pos hu', add_zero]
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentMetric
section
section
noncomputable section
open MeasureTheory Module KaehlerDifferential
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {V k K ι : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
public def pair : Derivation k K K ≃ₗ[K] Dual K Ω[K⁄k] :=
  (linearMapEquivDerivation k K).symm
lemma pair_D (d : Derivation k K K) (x : K) :
    pair d (D k K x) = d x :=
  d.liftKaehlerDifferential_comp_D x
lemma pair_dlog (d : Derivation k K K) (x : K) :
    pair d (dlog k x) = d x / x := by
  rw [dlog, map_smul, smul_eq_mul, pair_D, div_eq_inv_mul]
variable (k K) in
lemma finite_differentials [FiniteDimensional K (Derivation k K K)] :
    FiniteDimensional K Ω[K⁄k] :=
  (finite_dual_iff K).mp (pair (k := k) (K := K)).finiteDimensional
variable (k K) in
lemma differential_basis [CharZero K] [FiniteDimensional K (Derivation k K K)] :
    ∃ (I : Type) (_ : Fintype I) (t : I → K), AlgebraicIndependent k t ∧
      ∃ b : Basis I K Ω[K⁄k], ∀ i, b i = D k K (t i) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  let b := OAI.NumberTheory.Transcendence.Fields.kaehlerBasis hs
  have := finite_differentials k K
  have := b.linearIndependent.finite
  exact ⟨s, Fintype.ofFinite _, _, hs.1, b, OAI.NumberTheory.Transcendence.Fields.kaehlerBasis_apply hs⟩
lemma lat_smul_mem {a : K} (ha : G.abs v a ≤ 1) {ω} (hω : ω ∈ G.lat k τ v) :
    a • ω ∈ G.lat k τ v :=
  (G.lat k τ v).smul_mem (⟨a, ha⟩ : G.localO v) hω
lemma lat_mem_D {x : K} (hx : G.abs v x ≤ 1) :
    D k K x ∈ G.lat k τ v := by
  have unit (y : K) (hy : G.abs v y = 1) : D k K y ∈ G.lat k τ v := by
    rw [← self_smul_dlog]
    exact lat_smul_mem hy.le (lat_mem (.inr hy))
  rcases hx.eq_or_lt with h|h
  · exact unit x h
  · have h1 : G.abs v (1 + x) = 1 := by
      rw [(G.nonarch v).add_eq_left_of_lt (by rwa [map_one]), map_one]
    simpa using unit (1+x) h1
lemma log_majorant (G : GloballyValuedField K V) [Fintype ι] (x : ι → K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v, 0 ≤ g v ∧ ∀ i, G.abs v (x i) ≤ Real.exp (g v) := by
  refine ⟨fun v => ∑ i, |Real.log (G.abs v (x i))|,
    integrable_finsetSum _ (fun _ _ => (G.integrable _).abs), fun v =>
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun i => ?_⟩⟩
  exact Real.le_exp_of_log_le ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (Real.log (G.abs v (x j)))) (Finset.mem_univ i)))
lemma scale_basis (G : GloballyValuedField K V) (τ : V → ℝ) [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) {t : ι → K}
    (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v i, ∃ a : K, Real.exp (-g v) ≤ G.abs v a ∧
        G.abs v a ≤ 1 ∧ a • b i ∈ G.lat k τ v := by
  obtain ⟨r, hr, hm⟩ := G.log_majorant t
  refine ⟨fun v => r v + r v, hr.add hr, fun v i => ?_⟩
  dsimp only
  rcases le_or_gt (G.abs v (t i)) 1 with h | h
  · refine ⟨1, ?_, (map_one _).le, ?_⟩
    · rw [map_one, Real.exp_le_one_iff, neg_nonpos]
      exact add_nonneg (hm v).1 (hm v).1
    rw [one_smul, hb]
    exact lat_mem_D h
  · have hi := inv_le_one_of_one_le₀ h.le
    refine ⟨-((t i)⁻¹ ^ 2), ?_, ?_, ?_⟩
    · rw [Real.exp_neg, Real.exp_add, AbsoluteValue.map_neg, map_pow, map_inv₀, inv_pow, sq]
      have hp := zero_lt_one.trans h
      exact inv_anti₀ (mul_pos hp hp) (mul_self_le_mul_self hp.le ((hm v).2 i))
    · rw [AbsoluteValue.map_neg, map_pow, map_inv₀]
      exact pow_le_one₀ (by positivity) hi
    · rw [hb, ← Derivation.leibniz_inv]
      exact lat_mem_D (by rwa [map_inv₀])
lemma DetBound.lat_coord [Fintype ι] (h : G.DetBound k τ)
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K Ω[K⁄k]) (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, ∀ i, G.abs v (b.repr ω i) ≤ Real.exp (g v) := by
  classical
  obtain ⟨f, hf, -, hdet⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
  refine ⟨fun v => f v - Fintype.card ι * (-r v), hf.sub (hr.neg.const_mul _), ?_⟩
  filter_upwards [hdet] with v hv ω hω i
  choose a hlo hup ha using hs v
  have hh := hv (fun j => a j • Function.update (⇑b) i ω j) (fun j => by
    rw [Function.update_apply]
    split
    · exact lat_smul_mem (hup j) hω
    · exact ha j)
  rw [b.det.map_smul_univ, OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul,
    map_prod] at hh
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((G.abs v).nonneg _)) hh
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _) (fun j _ => hlo j)
lemma pair_bound [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) (d : Derivation k K K) (ω : Ω[K⁄k])
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : ∀ i, G.abs v (pair d (b i)) ≤ Y)
    (hw : ∀ i, G.abs v (b.repr ω i) ≤ X) :
    G.abs v (pair d ω) ≤ X * Y := by
  rw [← b.sum_repr ω, map_sum]
  refine abs_sum_le_max (mul_nonneg hX hY) fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hw i) (hd i) ((G.abs v).nonneg _) hX
lemma DetBound.lat_eval [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (d : Derivation k K K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ Real.exp (g v) := by
  obtain ⟨_, _, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨f, hf, hw⟩ := h.lat_coord ht b hb
  obtain ⟨r, hr, hd⟩ := G.log_majorant (fun i => pair d (b i))
  refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
  filter_upwards [hw] with v hv ω hω
  rw [Real.exp_add]
  exact pair_bound b d ω (Real.exp_nonneg _) (Real.exp_nonneg _) (hd v).2 (hv _ hω)
public def IsPolar (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) (p : UltrametricSeminorm (G.abs v) (Derivation k K K)) : Prop :=
  ∀ d c, p d ≤ c ↔ ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c
lemma exists_polar
    (h : ∀ d : Derivation k K K, ∃ c, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c) :
    ∃ p : UltrametricSeminorm (G.abs v) (Derivation k K K), G.IsPolar τ v p := by
  let q (d : Derivation k K K) (ω : G.lat k τ v) := G.abs v (pair d ω)
  have hb d : BddAbove (Set.range (q d)) := by
    obtain ⟨c, hc⟩ := h d
    exact ⟨c, Set.forall_mem_range.mpr fun ω => hc _ ω.property⟩
  refine ⟨⟨fun d => iSup (q d), ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ => Real.iSup_nonneg fun _ => (G.abs v).nonneg _
  · intro d e
    refine ciSup_le fun ω => ?_
    unfold q
    rw [map_add, LinearMap.add_apply]
    exact (G.nonarch v _ _).trans (max_le_max (le_ciSup (hb d) ω) (le_ciSup (hb e) ω))
  · intro a d
    rw [Real.mul_iSup_of_nonneg ((G.abs v).nonneg _)]
    refine iSup_congr fun ω => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  · exact fun d c => (ciSup_le_iff (hb d)).trans Subtype.forall
lemma DetBound.exists_polar [CharZero K] [Countable K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∃ m : AdelicMetric G (Derivation k K K), ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v) := by
  have : Countable (Derivation k K K) := (finBasis K _).equivFun.injective.countable
  have : ∀ v, Nonempty (UltrametricSeminorm (G.abs v) (Derivation k K K)) := fun v =>
    ⟨⟨fun _ => 0, fun _ => le_rfl, fun _ _ => le_max_left _ _, fun _ _ => (mul_zero _).symm⟩⟩
  choose! m hm using fun v => GloballyValuedField.exists_polar (G := G) (τ := τ) (v := v) (k := k)
  choose r _ hr using h.lat_eval
  refine ⟨m, ?_⟩
  filter_upwards [ae_all_iff.mpr hr] with v hv
  exact hm v fun d => ⟨_, hv d⟩
variable {p : UltrametricSeminorm (G.abs v) (Derivation k K K)}
lemma IsPolar.test (hp : G.IsPolar τ v p) (d : Derivation k K K) (c : ℝ) :
    p d ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d x / x) ≤ c := by
  rw [hp d c]
  constructor
  · intro h x hx
    rw [← pair_dlog]
    exact h _ (lat_mem hx)
  · intro h ω hω
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨x, hx, rfl⟩ := hω
      rw [pair_dlog]; exact h x hx
    | zero => simpa using h 1 (.inr (map_one _))
    | add ω η _ _ h₁ h₂ =>
      rw [map_add]
      exact (G.nonarch v _ _).trans (max_le h₁ h₂)
    | smul a ω _ h₁ =>
      change G.abs v (pair d ((a : K) • ω)) ≤ c
      rw [map_smul, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) a.property).trans h₁
variable {m : AdelicMetric G (Derivation k K K)}
lemma measurable_polar [Countable K] (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    (hτ : AEMeasurable τ G.μ) (d : Derivation k K K) :
    AEMeasurable (fun v => m v d) G.μ := by
  let s (x : K) := {v | τ v = 0 ∨ G.abs v x = 1}
  have hs (x : K) : NullMeasurableSet (s x) G.μ :=
    (nullMeasurableSet_eq_fun hτ (aemeasurable_const (b := 0))).union
      (nullMeasurableSet_eq_fun (G.aemeasurable x) (aemeasurable_const (b := 1)))
  let f x := (s x).indicator (fun v => G.abs v (d x / x))
  have hf x : AEMeasurable (f x) G.μ := (G.aemeasurable _).indicator₀ (hs x)
  refine (AEMeasurable.iSup hf).congr ?_
  filter_upwards [hm] with v hp
  have h x : f x v ≤ m v d := by
    unfold f
    by_cases hv : v ∈ s x
    · rw [Set.indicator_of_mem hv]
      exact (hp.test d _).mp le_rfl x hv
    · rw [Set.indicator_of_notMem hv]
      exact (m v).nonneg _
  refine le_antisymm (ciSup_le h) ((hp.test d _).mpr fun x hx => ?_)
  have hx' : f x v = G.abs v (d x / x) := Set.indicator_of_mem (show v ∈ s x from hx) _
  rw [← hx']
  exact le_ciSup (f := fun y => f y v) ⟨_, Set.forall_mem_range.mpr h⟩ x
lemma DetBound.good_polar [CharZero K] [Countable K]
    [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (hτ : AEMeasurable τ G.μ)
    (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v)) :
    m.Good where
  measurable := measurable_polar hm hτ
  bounded d := by
    obtain ⟨g, hg, hw⟩ := h.lat_eval d
    refine ⟨g, hg, ?_⟩
    filter_upwards [hm, hw] with v hp hv using (hp d _).mpr hv
  lower l := by
    have := finite_differentials k K
    obtain ⟨ω, rfl⟩ := ((evalEquiv K Ω[K⁄k]).trans pair.dualMap).surjective l
    obtain ⟨_, _, _, _, b, hb⟩ := differential_basis k K
    obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
    obtain ⟨f, hf, hw⟩ := G.log_majorant (b.repr ω)
    refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
    filter_upwards [hm] with v hp d
    rw [Real.exp_add, mul_assoc]
    refine pair_bound b d ω (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) ((m v).nonneg _))
      (fun i => ?_) (hw v).2
    obtain ⟨a, ha, -, hx⟩ := hs v i
    have hy := (hp d _).mp le_rfl _ hx
    rw [map_smul, smul_eq_mul, map_mul] at hy
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right ha ((G.abs v).nonneg _)).trans hy
lemma IsPolar.strict (hp : G.IsPolar τ v p) (hnd : p.Nondegenerate) : p.Strict := by
  intro d hd c hc
  have pos := hnd.pos hd
  have near {s : ℝ} (hs : s < p d) : ∃ a, s < G.abs v a ∧ G.abs v a ≤ p d := by
    have hn := mt (hp d s).mpr hs.not_ge
    push Not at hn
    obtain ⟨ω, hω, ha⟩ := hn
    exact ⟨_, ha, (hp d _).mp le_rfl ω hω⟩
  obtain ⟨a, h₁, h₂⟩ := near (div_lt_self pos hc)
  rcases h₂.eq_or_lt with h|h
  · exact ⟨a, h.ge, h.trans_lt (lt_mul_of_one_lt_left pos hc)⟩
  obtain ⟨b, h₃, h₄⟩ := near h
  have hc' := zero_lt_one.trans hc
  have ha := (div_pos pos hc').trans h₁
  let r := b / a
  have hr : 1 < G.abs v r := by rw [map_div₀, one_lt_div ha]; exact h₃
  have hr' : G.abs v r < c := by
    rw [map_div₀, div_lt_iff₀ ha]
    exact h₄.trans_lt ((div_lt_iff₀' hc').mp h₁)
  obtain ⟨z, h₅, h₆⟩ := near (div_lt_self pos hr)
  refine ⟨r * z, ?_⟩
  rw [map_mul]
  exact ⟨((div_lt_iff₀' (zero_lt_one.trans hr)).mp h₅).le,
    (mul_le_mul_of_nonneg_left h₆ ((G.abs v).nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hr' pos)⟩
lemma IsPolar.preserve (hp : G.IsPolar τ v p) (d : Derivation k K K) (hd : p d ≤ 1)
    (x : K) (hx : G.abs v x ≤ 1) : G.abs v (d x) ≤ 1 := by
  rw [← pair_D]
  exact (hp d 1).mp hd _ (lat_mem_D hx)
lemma IsPolar.bracket (hp : G.IsPolar τ v p) (d e : Derivation k K K)
    (hd : p d ≤ 1) (he : p e ≤ 1) : p ⁅d, e⁆ ≤ 1 := by
  refine (hp.test _ 1).mpr fun x hx => ?_
  have comm : ⁅d, e⁆ x / x = d (e x / x) - e (d x / x) := by
    simp only [Derivation.commutator_apply, div_eq_mul_inv, Derivation.leibniz,
      Derivation.leibniz_inv, smul_eq_mul]
    ring
  rw [comm]
  exact (G.localO v).sub_mem
    (hp.preserve d hd _ ((hp.test e 1).mp he x hx))
    (hp.preserve e he _ ((hp.test d 1).mp hd x hx))
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

-- OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}
public def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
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
omit [DecidableEq I] in
theorem exists_pivot_with {S : Type*} [Finite S]
    (b : Basis I K V) (hf : Function.Injective f)
    (t : S → J) (ht : Function.Surjective (fun x s => f x (t s))) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ s, ∃ i, ∀ x, f x (t s) = a.repr x i := by
  cases nonempty_fintype S
  suffices ∀ u : Finset S, ∃ a : Basis I K V, Pivot f a ∧
      ∀ s ∈ u, ∃ i, ∀ x, f x (t s) = a.repr x i by simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using exists_pivot b hf
  | insert s u hs ih =>
    obtain ⟨a, ha, ho⟩ := ih
    obtain ⟨x, hx⟩ := ht (Pi.single s 1)
    have : ∃ i, a.repr x i ≠ 0 ∧ f (a i) (t s) ≠ 0 := by
      by_contra! hn
      have h := congrFun hx s
      dsimp only at h
      rw [← a.sum_repr x, map_sum, Finset.sum_apply, Pi.single_eq_same] at h
      exact zero_ne_one ((Finset.sum_eq_zero (by
        intro i _
        rw [map_smul, Pi.smul_apply]
        by_cases he : a.repr x i = 0
        · rw [he, zero_smul]
        · rw [hn i he, smul_zero])).symm.trans h)
    obtain ⟨i, hi, hn⟩ := this
    obtain ⟨a', ha', he, ho', -⟩ := ha.exchange hn
    refine ⟨a', ha', fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨_, he⟩
    obtain ⟨k, hk⟩ := ho r hr
    have ne : k ≠ i := by
      rintro rfl
      apply hi
      rw [← hk]
      exact (congrFun hx r).trans (Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
    exact ⟨k, fun y => (hk y).trans (ho' k ne y)⟩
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
theorem cost_test_lower [Laws P] (hf : Function.Injective f) :
    0 ≤ cost (fun v : P => test v f) + finrank K V * log (finrank K V) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨b, hb⟩ := exists_pivot (Module.finBasis K V) hf
  obtain ⟨E, he, h0, -⟩ := hb.exists_height_bound (P := P)
  exact hasMean_zero.le he h0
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
    induction u with
    | zero => simp
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hz ..
theorem le_tensor_test_test (f : V →ₗ[K] (J → K)) (g : W →ₗ[K] (L → K))
    (t : V ⊗[K] W →ₗ[K] K) (j : J) (k : L)
    (ht : ∀ x y, t (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) :
    abv v (t z) ≤ tensor v (test v f) (test v g) z := by
  refine ((isSeminorm_abv v).comp t).le_tensor (fun x y => ?_) z
  rw [ht, map_mul]
  exact mul_le_mul (le_test ..) (le_test ..) ((abv v).nonneg _) (test_nonneg ..)
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeBound
section
noncomputable section
open MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
variable {V k K ι J U : Type} [MeasurableSpace V] [Field k] [Field K] [Algebra k K]
  [Fintype ι] [AddCommGroup U] [Module K U]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}
lemma exists_close_basis [DecidableEq ι] (L : Submodule (G.localO v) U)
    (b : Basis ι K U) {C : ℝ}
    (h : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ C)
    (b₀ : Basis ι K U) (h₀ : ∀ i, b₀ i ∈ L)
    {c : ℝ} (hc : 1 < c) :
    ∃ a : Basis ι K U, (∀ i, a i ∈ L) ∧ ∀ x ∈ L, ∀ i, G.abs v (a.repr x i) ≤ c := by
  let S := (fun w => G.abs v (b.det w)) '' {w : ι → U | ∀ i, w i ∈ L}
  have hb : BddAbove S := ⟨C, Set.forall_mem_image.mpr h⟩
  have mem : G.abs v (b.det b₀) ∈ S := ⟨b₀, h₀, rfl⟩
  have pos : 0 < sSup S :=
    ((G.abs v).pos (b.isUnit_det b₀).ne_zero).trans_le (le_csSup hb mem)
  obtain ⟨_, ⟨w, hw, rfl⟩, hi⟩ :=
    exists_lt_of_lt_csSup ⟨_, mem⟩ (div_lt_self pos hc)
  have pc := zero_lt_one.trans hc
  have pa := (div_pos pos pc).trans hi
  obtain ⟨a, rfl⟩ := Gauge.exists_basis_det b ((map_ne_zero _).mp pa.ne')
  refine ⟨a, hw, fun x hx i => ?_⟩
  exact le_of_mul_le_mul_left ((cramer_bound L b (fun _ h => le_csSup hb ⟨_, h, rfl⟩)
    a hw hx i).trans ((div_lt_iff₀ pc).mp hi).le) pa
lemma DetBound.ae_close_basis [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∀ᵐ v ∂G.μ, ∀ c : ℝ, 1 < c →
      ∃ (J : Type) (_ : Fintype J) (a : Basis J K Ω[K⁄k]),
        (∀ j, a j ∈ G.lat k τ v) ∧
        ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c := by
  classical
  obtain ⟨J, hJ, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨_, -, -, hd⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨_, -, hs⟩ := G.scale_basis τ b hb
  filter_upwards [hd] with v hv c hc
  choose x hx _ hm using hs v
  have hu (j : J) : IsUnit (x j) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero _).mp ((Real.exp_pos _).trans_le (hx j)).ne')
  exact ⟨J, hJ, exists_close_basis _ b hv (b.isUnitSMul hu)
    (fun j => by rw [Basis.isUnitSMul_apply]; exact hm j) hc⟩
lemma dualBasis_det [DecidableEq ι] (b e : Basis ι K U) :
    e.dualBasis.det b.dualBasis = b.det e := by
  have h : e.dualBasis.toMatrix b.dualBasis = (b.toMatrix e).transpose := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.dualBasis_repr, Basis.dualBasis_apply]
    rfl
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_transpose]
public def project (f : U →ₗ[K] Ω[K⁄k]) : Derivation k K K →ₗ[K] Dual K U :=
  f.dualMap.comp pair.toLinearMap
lemma project_onto {f : U →ₗ[K] Ω[K⁄k]} (hf : Function.Injective f) :
    Function.Surjective (project f) :=
  (LinearMap.dualMap_surjective_of_injective hf).comp pair.surjective
lemma quotient_det_estimate [DecidableEq ι] [Fintype J]
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    {p : UltrametricSeminorm (G.abs v) (Derivation k K K)} (hp : G.IsPolar τ v p)
    (b : Basis ι K U) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) → G.abs v (b.det w) ≤ C)
    (a : Basis J K Ω[K⁄k]) (ha : ∀ j, a j ∈ G.lat k τ v)
    {c : ℝ} (hc : ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c) :
    (p.quotient (G.nonarch v) (project f) (project_onto hf)).det b.dualBasis ≤
      C * c ^ Fintype.card ι := by
  let q := p.quotient (G.nonarch v) (project f) (project_onto hf)
  let test := a.equivFun.toLinearMap.comp f
  have hi : Function.Injective test := a.equivFun.injective.comp hf
  obtain ⟨e, piv, small⟩ := Gauge.exists_pivot_small (G.abs v) b hi
  have mem i : f (e i) ∈ G.lat k τ v := by
    rw [← a.sum_repr (f (e i))]
    exact Submodule.sum_mem _ fun j _ => lat_smul_mem (small i j) (ha j)
  have norm i : q (e.dualBasis i) ≤ c := by
    obtain ⟨j, hj⟩ := piv i
    obtain ⟨d, hd⟩ := (pair (k := k)).surjective (a.coord j)
    have eq : project f d = e.dualBasis i := by
      ext x
      change pair d (f x) = _
      rw [hd, Basis.dualBasis_apply]
      exact hj x
    rw [← eq]
    refine (p.quotient_le _ _ _ d).trans ((hp d _).mpr fun ω hω => ?_)
    rw [hd]
    exact hc ω hω j
  refine (q.det_le b.dualBasis e.dualBasis).trans ?_
  rw [dualBasis_det, ← Finset.card_univ, ← Finset.prod_const]
  exact mul_le_mul (h e mem)
    (Finset.prod_le_prod (fun _ _ => q.nonneg _) (fun i _ => norm i))
    (Finset.prod_nonneg (fun _ _ => q.nonneg _)) hC
variable [CharZero K] [FiniteDimensional K (Derivation k K K)]
  {m : AdelicMetric G (Derivation k K K)}
open Filter Topology in
lemma DetBound.deg_project [FiniteDimensional K U]
    (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (hb : ∀ i, f (b i) = D k K (t i)) :
    (m.sub (LinearMap.ker (project f))).deg ≤ m.deg := by
  classical
  obtain ⟨g, hg, hi, hd⟩ := h ht b f hf hb
  have hq := hm.quotient (project f) (project_onto hf)
  rw [hm.deg_ker_quotient (project f) (project_onto hf), le_add_iff_nonneg_right,
    hq.deg_eq b.dualBasis, neg_nonneg]
  refine (integral_mono_ae (hq.integrable_det _) hg ?_).trans hi
  filter_upwards [hd, hp, h.ae_close_basis, hq.ae_det_pos b.dualBasis]
    with v hv hp approx pos
  rw [Real.log_le_iff_le_exp pos]
  have t1 : Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (t1.pow (Fintype.card ι)).const_mul (Real.exp (g v))
  rw [one_pow, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨_, _, a, ha, hca⟩ := approx c hc
  exact quotient_det_estimate f hf hp b (Real.exp_nonneg _) hv a ha hca
lemma DetBound.deg_ker (h : G.DetBound k τ) (hm : m.Good)
    (hp : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (S : Submodule K (Derivation k K K))
    (hS : ∀ d : Derivation k K K, d ∈ S ↔ ∀ i, d (t i) = 0) :
    (m.sub S).deg ≤ m.deg := by
  let W := Submodule.span K (Set.range (D k K ∘ t))
  let b : Basis ι K W :=
    Basis.span (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp ht)
  have hb (i) : W.subtype (b i) = D k K (t i) := by rw [Basis.span_apply]; rfl
  have := finite_differentials k K
  have val d i : project W.subtype d (b i) = d (t i) := by
    change pair d (W.subtype (b i)) = _
    rw [hb, pair_D]
  have eq : S = LinearMap.ker (project W.subtype) := by
    ext d
    rw [hS, LinearMap.mem_ker]
    constructor
    · exact fun hd => b.ext (fun i => (val d i).trans (hd i))
    · intro hd i
      rw [← val, hd]
      rfl
  rw [eq]
  exact h.deg_project hm hp ht b W.subtype W.injective_subtype hb
end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
namespace OAI.NumberTheory.Vojta.Geometry
public theorem tangentBound_of_transfer
    (iso : DlogIsometry) (transfer : Foliation.Transfer) : TangentBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hs hj
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hd : G.DetBound k τ := hj.detBound hs hk iso
  obtain ⟨m, polar⟩ := hd.exists_polar
  have good := hd.good_polar hs.meas polar
  refine ⟨m, good, transfer k K V G m good ?_
    (fun _ _ _ ht => hd.deg_ker good polar ht), ?_⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.preserve, hp.bracket⟩
  · filter_upwards [polar, good.ae_nd] with v hp hnd
    exact ⟨hp.strict hnd, hp.test⟩
end OAI.NumberTheory.Vojta.Geometry
end
end

-- OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
section
namespace OAI.NumberTheory.Vojta.Geometry
public theorem tensorBound (git : InvariantTheory.TensorPrinciple) (iso : DlogIsometry) : TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)
end OAI.NumberTheory.Vojta.Geometry
end

open OAI.NumberTheory.Vojta.Geometry


end

section
 
/-!
以下引理改编自 OpenAI, openai/math（Apache-2.0），版本 0a7d702ba75db81ba09de7600adeefcd637588c1。
合并原模块并展开局部记号，适配 Lean 4.33.1。每段前附原模块名。
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
-/

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.Transcendence.Arith
public def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)
public def IntegerJacobianBound : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Nontrivial A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (P : MvPolynomial I ℤ) (H₀ : ℝ), P ≠ 0 ∧
    ∀ (x : I → ℤ) (y : A → I → ℤ),
      MvPolynomial.eval x P ≠ 0 →
      (∀ i, x i ≠ 0) →
      (∀ a i, y a i ≠ 0) →
      MvPolynomial.eval x Z ≠ 0 →
      (∀ a, MvPolynomial.eval x (clearedJacobian Z (N a)) ≠ 0) →
      (∀ a i, MvPolynomial.eval x (N a i) = MvPolynomial.eval x Z * y a i) →
      ∀ H : ℝ, H₀ ≤ H →
      (∀ i, |(x i : ℝ)| ≤ Real.exp H) →
      (∀ a i, |(y a i : ℝ)| ≤ Real.exp H) →
      ∀ c : Place ℚ → A,
      Gauge.mean (fun v : Place ℚ =>
        Real.log (v.abv (MvPolynomial.eval x (clearedJacobian Z (N (c v))))) -
        Gauge.arch v (∑ i, Real.log |(y (c v) i : ℝ)|)) ≤ ε * H
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OAI.NumberTheory.ABC.HeightBounds
section
section
namespace OAI.NumberTheory.ABC
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
variable {K ι : Type*} [Field K] [NumberField K]
private lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  apply eq_of_forall_ge_iff
  simp [Place.abvMax, ciSup_le_iff, Fin.forall_fin_two]
lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩
lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = height (a / b) := by
  rw [projectiveHeight_eq (Set.finite_range _), height_eq, Height.logHeight₁_div_eq_logHeight]
lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h
lemma abv_le_height (v : Place K) (x : K) :
    v.abv x ≤ exp (Module.finrank ℚ K * height x) := by
  have hf := Set.finite_range (fun _ : Unit => x)
  have hpos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [height, affineHeight_eq hf, mul_div_cancel₀ _ hpos.ne']
  exact Place.abv_le_exp_logHeight v hf ()
end OAI.NumberTheory.ABC
end
end

-- OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
public def logv (v : Place ℚ) (x : ℚ) : ℝ := Real.log (v.abv x)
lemma logv_mul (v : Place ℚ) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logv v (x * y) = logv v x + logv v y := by
  unfold logv
  rw [map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']
lemma logv_zpow (v : Place ℚ) (x : ℚ) (n : ℤ) :
    logv v (x ^ n) = n * logv v x := by
  rw [logv, map_zpow₀, Real.log_zpow, logv]
lemma logv_prod (v : Place ℚ) {ι : Type} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i, x i ≠ 0) :
    logv v (∏ i ∈ s, x i) = ∑ i ∈ s, logv v (x i) := by
  unfold logv
  rw [map_prod, Real.log_prod (f := fun i => v.abv (x i)) (fun i _ => (v.abv.pos (hx i)).ne')]
lemma hasMean_logv (x : ℚ) : HasMean (fun v => logv v x) 0 := hasMean_log x
lemma hasMean_pos_logv (x : ℚ) :
    HasMean (fun v => max (logv v x) 0) (height x) := by
  have h := OAI.NumberTheory.ABC.hasMean_height_div x 1
  simp only [div_one, map_one] at h
  refine (congrArg (HasMean · (height x)) (funext fun v => ?_)).mp h
  unfold logv
  rcases le_total (v.abv x) 1 with hx | hx
  · rw [max_eq_right hx, Real.log_one,
      max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  · rw [max_eq_left hx, max_eq_left (Real.log_nonneg hx)]
lemma hasMean_neg_logv (x : ℚ) :
    HasMean (fun v => max (-(logv v x)) 0) (height x) := by
  simpa only [logv, height_inv, map_inv₀, Real.log_inv] using hasMean_pos_logv x⁻¹
lemma hasMean_abs_logv (x : ℚ) :
    HasMean (fun v => |logv v x|) (2 * height x) := by
  have h (a : ℝ) : |a| = max a 0 + max (-a) 0 := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero]
    · rw [abs_of_nonpos ha, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_add]
  simp only [h, two_mul]
  exact (hasMean_pos_logv x).add (hasMean_neg_logv x)
lemma isIntegral_iff (x : ℚ) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace ℚ, logv (.fin v) x ≤ 0 := by
  simp only [FinPlace.isIntegral_iff, logv, Place.abv_fin,
    Real.log_nonpos_iff (AbsoluteValue.nonneg _ _)]
lemma exists_int {x : ℚ} (hx : IsIntegral ℤ x) : ∃ z : ℤ, z = x :=
  IsIntegrallyClosed.isIntegral_iff.mp hx
lemma logv_intCast (v : NumberField.InfinitePlace ℚ) (z : ℤ) :
    logv (.inf v) z = Real.log |(z : ℝ)| :=
  congrArg Real.log ((v.map_intCast z).trans (Int.norm_eq_abs _))
lemma logv_inf_nonneg (v : NumberField.InfinitePlace ℚ) {x : ℚ} (hx : IsIntegral ℤ x) :
    0 ≤ logv (.inf v) x := by
  obtain ⟨z, rfl⟩ := exists_int hx
  rw [logv_intCast]
  by_cases hz : z = 0
  · simp [hz]
  · apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs hz
lemma abs_le_exp_height (z : ℤ) :
    |(z : ℝ)| ≤ Real.exp (height (z : ℚ)) := by
  let v := (Classical.ofNonempty : NumberField.InfinitePlace ℚ)
  rw [← Int.norm_eq_abs, ← v.map_intCast]
  change (Place.inf v).abv z ≤ _
  simpa only [Module.finrank_self, Nat.cast_one, one_mul]
    using OAI.NumberTheory.ABC.abv_le_height (.inf v) z
public def step (v : FinPlace ℚ) : ℝ := Real.log (v.resPrime.val : ℝ)
lemma step_pos (v : FinPlace ℚ) : 0 < step v :=
  Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)
public def ord (v : FinPlace ℚ) (x : ℚ) : ℤ := - (v.valuation ℚ x).log
lemma logv_fin (v : FinPlace ℚ) (x : ℚ) :
    logv (.fin v) x = -(ord v x * step v) := by
  by_cases hx : x = 0
  · simp [hx, ord, logv]
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  rw [logv, Place.abv_fin, v.abv_eq_step hx, Real.log_zpow, FinPlace.step, he]
  simp [ord, step]
private lemma prime_ne_zero (v : FinPlace ℚ) : (v.resPrime.val : ℚ) ≠ 0 := by
  exact_mod_cast v.resPrime.property.ne_zero
lemma logv_prime (v w : FinPlace ℚ) [Decidable (w = v)] :
    logv (.fin v) w.resPrime.val = if w = v then -step v else 0 := by
  rw [logv, Place.abv_fin]
  split_ifs with h
  · subst w
    rw [v.abv_resPrime, Real.log_inv, step]
  · have hw : (w.resPrime.val : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [v.prime_mem_iff _ w.resPrime.property]
      exact fun he => h (FinPlace.rat_resPrime_injective (Subtype.ext he.symm))
    have : v.abv w.resPrime.val = 1 := by
      simpa using (v.abv_eq_one_iff _).mpr hw
    rw [this, Real.log_one]
lemma exists_prescribed {f : Place ℚ → ℝ} (hf : Light f) (hf0 : ∀ v, 0 ≤ f v)
    (hfq : ∀ v : FinPlace ℚ, ∃ n : ℤ, f (.fin v) = n * step v) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ mean f ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - f (.fin v) := by
  classical
  choose n hn using hfq
  have hf' := hf.hasFiniteSupport.comp_of_injective Place.fin_injective
  let t := hf'.toFinset
  let y (w : FinPlace ℚ) : ℚ := (w.resPrime.val : ℚ) ^ n w
  have hy w : y w ≠ 0 := zpow_ne_zero _ (prime_ne_zero w)
  let r := ∏ w ∈ t, y w
  have hr (v : FinPlace ℚ) : logv (.fin v) r = -f (.fin v) := by
    rw [logv_prod _ t hy, Finset.sum_eq_single v]
    · rw [logv_zpow, logv_prime, if_pos rfl, mul_neg, hn]
    · intro w _ hne
      rw [logv_zpow, logv_prime, if_neg hne, mul_zero]
    · intro h
      have h0 : f (.fin v) = 0 := by
        by_contra hn
        exact h (hf'.mem_toFinset.mpr hn)
      rw [logv_zpow, logv_prime, if_pos rfl, mul_neg, ← hn, h0, neg_zero]
  have hi : IsIntegral ℤ r := (isIntegral_iff r).mpr fun v => by
    rw [hr, neg_nonpos]; exact hf0 _
  refine ⟨r, Finset.prod_ne_zero_iff.mpr (fun w _ => hy w), hi,
    (hasMean_neg_logv _).le hf.hasMean (fun v => max_le ?_ (hf0 v)), hr⟩
  cases v with
  | fin v => rw [hr, neg_neg]
  | inf v => exact (neg_nonpos.mpr (logv_inf_nonneg v hi)).trans (hf0 _)
lemma exists_den (x : ℚ) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ height x ∧ IsIntegral ℤ (x * r) ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - max (logv (.fin v) x) 0 := by
  rw [← (hasMean_pos_logv x).eq]
  obtain ⟨r, h0, hi, hh, he⟩ := exists_prescribed
    (hasMean_pos_logv x).light (fun v => le_max_right _ _) (by
      intro v
      rcases le_total (logv (.fin v) x) 0 with h | h
      · exact ⟨0, by rw [max_eq_right h, Int.cast_zero, zero_mul]⟩
      · exact ⟨-ord v x, by rw [max_eq_left h, logv_fin, Int.cast_neg, neg_mul]⟩)
  refine ⟨r, h0, hi, hh, ?_, he⟩
  by_cases hx : x = 0
  · rw [hx, zero_mul]; exact isIntegral_zero
  rw [isIntegral_iff]
  intro v
  rw [logv_mul _ hx h0, he, ← sub_eq_add_neg]
  exact sub_nonpos.mpr (le_max_left _ _)
variable {A I : Type} [Fintype I]
lemma light_choice [Finite A] (c : Place ℚ → A)
    {f : A → Place ℚ → ℝ} (hf : ∀ a, Light (f a)) :
    Light fun v => f (c v) v :=
  light_iff_eventually.mpr ((eventually_all.mpr fun a => (hf a).eventually).mono
    (fun v h => h (c v)))
lemma hasMean_sum_abs_logv (y : I → ℚ) :
    HasMean (fun v => ∑ i, |logv v (y i)|) (∑ i, 2 * height (y i)) :=
  hasMean_sum (fun i _ => hasMean_abs_logv (y i))
lemma light_charge {y : I → ℚ} (hy : ∀ i, y i ≠ 0) : Light fun v => charge v y := by
  apply light_iff_eventually.mpr
  filter_upwards [eventually_all.mpr fun i => Place.eventually_one (hy i)] with v hv
  cases v with
  | inf v => rfl
  | fin v => exact if_pos hv
public def full (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin _ => ∑ i, |logv v (y i)|
lemma full_nonneg (v : Place ℚ) (y : I → ℚ) : 0 ≤ full v y := by
  cases v <;> rw [full]
  positivity
lemma full_le (v : Place ℚ) (y : I → ℚ) :
    full v y ≤ ∑ i, |logv v (y i)| := by
  cases v <;> rw [full]
  positivity
lemma light_full (y : I → ℚ) : Light fun v => full v y :=
  light_squeeze light_zero (hasMean_sum_abs_logv y).light
    (fun _ => full_nonneg ..) (fun _ => full_le ..)
lemma mean_full_le [Fintype A] (y : A → I → ℚ) (c : Place ℚ → A) :
    mean (fun v => full v (y (c v))) ≤ ∑ a, ∑ i, 2 * height (y a i) :=
  (light_choice c (fun a => light_full (y a))).hasMean.le
    (hasMean_sum (fun a _ => hasMean_sum_abs_logv (y a)))
    (fun v => (full_le ..).trans
      (Finset.single_le_sum (f := fun a => ∑ i, |logv v (y a i)|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ (c v))))
open Asymptotics
public structure Scale (S : Type) where
  u : Ultrafilter S
  H : S → ℝ
  tends : Tendsto H (u : Filter S) atTop
variable {S : Type}
namespace Scale
public abbrev l (μ : Scale S) : Filter S := μ.u
public def K (μ : Scale S) := Germ μ.l ℚ
public instance (μ : Scale S) : Field μ.K := inferInstanceAs (Field (Germ μ.l ℚ))
public instance (μ : Scale S) : CharZero μ.K := inferInstanceAs (CharZero (Germ μ.l ℚ))
public def q (μ : Scale S) : (S → ℚ) →+* μ.K := Germ.coeRingHom μ.l
variable {μ : Scale S}
lemma q_surjective (μ : Scale S) : Function.Surjective μ.q := Quotient.mk_surjective
lemma q_eq {x y : S → ℚ} : μ.q x = μ.q y ↔ ∀ᶠ s in μ.l, x s = y s := Germ.coe_eq
lemma q_ne_zero {x : S → ℚ} : μ.q x ≠ 0 ↔ ∀ᶠ s in μ.l, x s ≠ 0 := by
  rw [← map_zero μ.q, Ne, q_eq]
  exact Ultrafilter.eventually_not.symm
lemma q_zpow (μ : Scale S) (x : S → ℚ) (n : ℤ) :
    μ.q (x ^ n) = μ.q x ^ n := by
  cases n with
  | ofNat n => exact map_pow μ.q x n
  | negSucc n => exact congrArg Inv.inv (map_pow μ.q x _)
lemma nonneg (μ : Scale S) : ∀ᶠ s in μ.l, 0 ≤ μ.H s :=
  μ.tends.eventually (eventually_ge_atTop 0)
private lemma eventually_le {f : S → ℝ} {C : ℝ}
    (h : ∀ᶠ s in μ.l, ‖f s‖ ≤ C * ‖μ.H s‖) :
    ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  filter_upwards [μ.nonneg, h] with s hs h'
  rw [Real.norm_of_nonneg hs] at h'
  exact (le_abs_self _).trans h'
lemma big_bound {f : S → ℝ} (h : f =O[μ.l] μ.H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  obtain ⟨C, hC, h⟩ := h.exists_pos
  exact ⟨C, hC, eventually_le h.bound⟩
lemma little_bound {f : S → ℝ} (h : f =o[μ.l] μ.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, f s ≤ ε * μ.H s := eventually_le (h.bound hε)
public abbrev Moderate (μ : Scale S) (x : S → ℚ) : Prop := (fun s => height (x s)) =O[μ.l] μ.H
lemma moderate_of_bound {x : S → ℚ}
    (h : ∃ C : ℝ, ∀ᶠ s in μ.l, height (x s) ≤ C * μ.H s) :
    μ.Moderate x := by
  obtain ⟨C, h⟩ := h
  apply isBigO_iff.mpr
  use C
  filter_upwards [μ.nonneg, h] with s hs h'
  simpa only [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg hs]
lemma moderate_of_le {x : S → ℚ} {f : S → ℝ}
    (hf : f =O[μ.l] μ.H) (h : ∀ s, height (x s) ≤ f s) : μ.Moderate x :=
  (isBigO_of_le _ (fun s => by
    rw [Real.norm_of_nonneg (height_nonneg _)]
    exact (h s).trans (le_abs_self _))).trans hf
lemma moderate_one : μ.Moderate 1 :=
  moderate_of_bound ⟨0, by simp⟩
lemma Moderate.mul {x y : S → ℚ} (hx : μ.Moderate x) (hy : μ.Moderate y) :
    μ.Moderate (x * y) :=
  moderate_of_le (hx.add hy) (fun s => height_mul_le (x s) (y s))
lemma Moderate.zpow {x : S → ℚ} (hx : μ.Moderate x) (n : ℤ) :
    μ.Moderate (x ^ n) := by
  cases n with
  | ofNat n =>
    exact moderate_of_le (hx.const_mul_left (n : ℝ)) (fun s => (height_pow (x s) n).le)
  | negSucc n =>
    exact moderate_of_le (hx.const_mul_left (n.succ : ℝ))
      (fun s => ((height_inv _).trans (height_pow (x s) n.succ)).le)
end Scale
variable {I A : Type} [Fintype I] [DecidableEq I]
section
variable {K : Type} [Field K] [Algebra ℚ K]
public def ld (D : Derivation ℚ K K) (x : K) : K := D x / x
public def jac (D : I → Derivation ℚ K K) (y : I → K) : K :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))
lemma ne_zero_of_jac {D : I → Derivation ℚ K K} {y : I → K}
    (h : jac D y ≠ 0) (i : I) : y i ≠ 0 := by
  intro he
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero i (fun j => by simp [he, ld])
end
public structure Menu (μ : Scale S) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation ℚ μ.K μ.K
  y : A → I → S → ℚ
  j : A → S → ℚ
  jacobian (a) : μ.q (j a) = jac D (fun i => μ.q (y a i))
  j_ne (a) : μ.q (j a) ≠ 0
  moderate (a i) : μ.Moderate (y a i)
  base : A
  generates (a i) : μ.q (y a i) ∈
    IntermediateField.adjoin ℚ (Set.range fun k => μ.q (y base k))
namespace Menu
variable {μ : Scale S} (M : Menu μ I A)
public def ground : IntermediateField ℚ μ.K :=
  IntermediateField.adjoin ℚ (Set.range fun k => μ.q (M.y M.base k))
lemma y_mem (a i) : μ.q (M.y a i) ∈ M.ground := M.generates a i
lemma jac_ne (a) : jac M.D (fun i => μ.q (M.y a i)) ≠ 0 := M.jacobian a ▸ M.j_ne a
lemma y_ne (a i) : μ.q (M.y a i) ≠ 0 := ne_zero_of_jac (M.jac_ne a) i
public def values (s : S) (a : A) (i : I) : ℚ := M.y a i s
public def Integral : Prop := ∀ᶠ s in μ.l, ∀ a i, IsIntegral ℤ (M.y a i s)
public def gain (cost : Place ℚ → (I → ℚ) → ℝ)
    (s : S) (c : Place ℚ → A) (v : Place ℚ) : ℝ :=
  logv v (M.j (c v) s) - cost v (M.values s (c v))
public def Bound (cost : Place ℚ → (I → ℚ) → ℝ) : Prop :=
  ∀ (c : S → Place ℚ → A) {ε : ℝ}, 0 < ε →
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s
variable [Fintype A]
lemma eventually_ne : ∀ᶠ s in μ.l, ∀ a i, M.y a i s ≠ 0 :=
  eventually_all.mpr (fun a =>
    eventually_all.mpr (fun i => Scale.q_ne_zero.mp (M.y_ne a i)))
lemma light_gain_full (s c) : Light (M.gain full s c) :=
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub (light_full (M.values s a))
lemma light_gain_charge {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (c) :
    Light (M.gain charge s c) :=
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub
    (light_charge (y := M.values s a) (hy a))
public def total (s : S) : ℝ := ∑ a, ∑ i, 2 * height (M.y a i s)
lemma total_big : M.total =O[μ.l] μ.H :=
  .fun_sum (fun a _ => .fun_sum (fun i _ => (M.moderate a i).const_mul_left 2))
lemma height_le_total (s a i) : height (M.y a i s) ≤ M.total s := by
  let f b k := 2 * height (M.y b k s)
  have hf b k : 0 ≤ f b k := mul_nonneg (by norm_num) (height_nonneg _)
  calc
    _ ≤ f a i := le_mul_of_one_le_left (height_nonneg _) (by norm_num)
    _ ≤ ∑ k, f a k := Finset.single_le_sum (fun k _ => hf a k) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun b => ∑ k, f b k)
      (fun b _ => Finset.sum_nonneg (fun k _ => hf b k)) (Finset.mem_univ a)
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix MvPolynomial
public abbrev Coord (ι ν : Type*) := (ι × ι) ⊕ ν
variable {ι ν : Type*}
section Coordinates
variable {R : Type*}
public def block (x : Coord ι ν → R) : Matrix ι ι R :=
  .of fun i j => x (.inl (i, j))
public def glueCoords (m : Matrix ι ι R) (z : ν → R) : Coord ι ν → R :=
  Sum.elim (fun ij => m ij.1 ij.2) z
@[simp] theorem block_glueCoords (m : Matrix ι ι R) (z : ν → R) :
    block (glueCoords m z) = m := rfl
@[simp] theorem glueCoords_inl (m : Matrix ι ι R) (z : ν → R) (ij : ι × ι) :
    glueCoords m z (.inl ij) = m ij.1 ij.2 := rfl
@[simp] theorem glueCoords_inr (m : Matrix ι ι R) (z : ν → R) (j : ν) :
    glueCoords m z (.inr j) = z j := rfl
theorem coord_ext {x y : Coord ι ν → R}
    (h : block x = block y) (h' : ∀ j, x (.inr j) = y (.inr j)) : x = y := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · exact congrArg (fun m => m i j) h
  · exact h' j
variable [CommRing R] [Fintype ι]
public def translate (x : Coord ι ν → R) (g : Matrix ι ι R) : Coord ι ν → R :=
  glueCoords (block x * g) (x ∘ Sum.inr)
variable (x : Coord ι ν → R) (g : Matrix ι ι R)
@[simp] theorem block_translate : block (translate x g) = block x * g := rfl
@[simp] theorem translate_inr (j : ν) : translate x g (.inr j) = x (.inr j) := rfl
theorem translate_inl (i j : ι) :
    translate x g (.inl (i,j)) = ∑ k, x (.inl (i,k)) * g k j := rfl
theorem translate_mul (g' : Matrix ι ι R) :
    translate x (g * g') = translate (translate x g) g' := by
  apply coord_ext
  · rw [block_translate, block_translate, block_translate, Matrix.mul_assoc]
  · exact fun _ => rfl
@[simp] theorem translate_one [DecidableEq ι] : translate x 1 = x := by
  apply coord_ext
  · rw [block_translate, mul_one]
  · exact fun _ => rfl
theorem map_translate {R' F : Type*} [CommRing R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) :
    f ∘ translate x g = translate (f ∘ x) (g.map f) := by
  funext c
  rcases c with (⟨i,j⟩ | j)
  · simp only [Function.comp_apply, translate_inl, map_sum, map_mul, Matrix.map_apply]
  · rfl
end Coordinates
section Frame
variable {R : Type*} [CommRing R] {e : ℕ}
public def bFrame (i₀ : Fin e) (c : Matrix (Fin e) (Fin e) R) :
    Matrix (Fin e ⊕ Fin e) (Fin (2 * e)) R :=
  Matrix.of fun i a =>
    Sum.elim (fun j => (c ^ a.val) j i₀)
      (fun j => -(a.val : R) * (c ^ a.val) j i₀) i
theorem bFrame_map {R' : Type*} [CommRing R'] (i₀ : Fin e)
    (c : Matrix (Fin e) (Fin e) R) (f : R →+* R') :
    bFrame i₀ (c.map f) = (bFrame i₀ c).map f := by
  ext (i|i) a <;> simp [bFrame, ← Matrix.map_pow]
end Frame
public abbrev argField (x : Coord ι ν → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range x)
public structure Witness {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
    (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  w : ℂ
  e : ℕ
  d : MvPolynomial (Coord ι ν) ℤ
  u : Fin e → MvPolynomial (Coord ι ν) ℤ
  c : Matrix (Fin e) (Fin e) (MvPolynomial (Coord ι ν) ℤ)
  indep : AlgebraicIndependent ℚ x
  y_ne : y ≠ 0
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w_eq : w = D y / y
  e_pos : 0 < e
  d_ne : aeval x d ≠ 0
  linearIndependent : LinearIndependent (argField x) (fun i : Fin e => w ^ i.val)
  w_pow : aeval x d * w ^ e = ∑ i, aeval x (u i) * w ^ i.val
  y_mul (j : Fin e) :
    aeval x d * y * w ^ j.val = ∑ i, aeval x (c i j) * w ^ i.val
  moves : ∃ i, ∃ g ∈ G,
    aeval x (u i) * aeval (translate x g.val) d ≠
    aeval (translate x g.val) (u i) * aeval x d
  det_ne : c.det ≠ 0
  frame : Function.Bijective (bFrame ⟨0, e_pos⟩ (c.map (aeval x))).mulVec
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.Displacement.EquivariantDerivation
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix
variable {ι ν : Type} [Fintype ι]
public def act {R : Type} [CommRing R] (a x : Coord ι ν → R) : Coord ι ν → R :=
  glueCoords (block a * block x)
    (fun j => a (.inr j) * x (.inr j))
theorem act_inl {R : Type} [CommRing R] (a x : Coord ι ν → R) (i j : ι) :
    act a x (.inl (i,j)) = ∑ k, a (.inl (i,k)) * x (.inl (k,j)) := rfl
theorem act_inr {R : Type} [CommRing R] (a x : Coord ι ν → R) (j : ν) :
    act a x (.inr j) = a (.inr j) * x (.inr j) := rfl
theorem act_equivariance {R : Type} [CommRing R] (a x : Coord ι ν → R) (g : Matrix ι ι R) :
    act a (translate x g) = translate (act a x) g := by
  apply coord_ext
  · exact (Matrix.mul_assoc _ _ _).symm
  · exact fun _ => rfl
theorem act_add {R : Type} [CommRing R] (a b x : Coord ι ν → R) :
    act (a+b) x = act a x + act b x := by
  apply coord_ext
  · exact Matrix.add_mul (block a) (block b) (block x)
  · intro j
    exact add_mul _ _ _
theorem act_smul {R : Type} [CommRing R] (t : R) (a x : Coord ι ν → R) :
    act (t • a) x = t • act a x := by
  apply coord_ext
  · exact Matrix.smul_mul t (block a) (block x)
  · intro j
    exact mul_assoc _ _ _
public def actMatrix [DecidableEq ι] [DecidableEq ν] (a : Coord ι ν → ℤ) :
    Matrix (Coord ι ν) (Coord ι ν) ℤ :=
  .of fun
    | .inl (i,j), .inl (k,l) => if j = l then a (.inl (i,k)) else 0
    | .inr j, .inr l => if j = l then a (.inr j) else 0
    | _, _ => 0
theorem actMatrix_mul [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {R : Type} [CommRing R] (a : Coord ι ν → ℤ) (x : Coord ι ν → R) :
    ((actMatrix a).map (Int.castRingHom R)).mulVec x = act (fun i => ↑(a i)) x := by
  funext i
  rcases i with (⟨i,j⟩ | i)
  · simp [act_inl, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [act_inr, actMatrix, mulVec, dotProduct, Fintype.sum_sum_type,
      apply_ite, ite_mul]
variable (x : Coord ι ν → ℂ)
public def good : AddSubmonoid (Derivation ℚ ℂ ℂ) where
  carrier := {D | ∃ a : Coord ι ν → ℤ, ∀ i, D (x i) = act (fun k => ↑(a k)) x i}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rintro (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
  add_mem' := by
    rintro D E ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun i => ?_⟩
    rw [Derivation.add_apply, ha, hb, ← Pi.add_apply, ← act_add]
    simp only [Pi.add_apply, Int.cast_add, Pi.add_def]
theorem act_zero {R : Type} [CommRing R] (x : Coord ι ν → R) : act 0 x = 0 := by
  funext i
  rcases i with (⟨i,j⟩ | i) <;> simp [act_inl, act_inr]
variable {x}
variable [DecidableEq ι]
theorem act_surj (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (z : Coord ι ν → ℂ) :
    ∃ a, act a x = z := by
  refine ⟨glueCoords (block z * (hx'.unit⁻¹).val)
    (fun j => z (.inr j) / x (.inr j)), ?_⟩
  apply coord_ext
  · change block z * (hx'.unit⁻¹).val * hx'.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  · intro j
    exact div_mul_cancel₀ _ (hx.ne_zero _)
variable [Fintype ν]
open FieldDerivation in
theorem exists_good (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {t : ℂ} (ht : t ∉ qbar) :
    ∃ D ∈ good x, D t ≠ 0 := by
  classical
  by_contra! h
  have span (a : Coord ι ν → ℂ) :
      ∃ D : Derivation ℚ ℂ ℂ, (∀ i, D (x i) = act a x i) ∧ D t = 0 := by
    induction a using Pi.single_induction with
    | zero => exact ⟨0, by simp [act_zero], rfl⟩
    | add a b ha hb =>
      obtain ⟨D, hD, hDt⟩ := ha
      obtain ⟨E, hE, hEt⟩ := hb
      exact ⟨D + E, by simp [hD, hE, act_add], by simp [hDt, hEt]⟩
    | single i m =>
      let b : Coord ι ν → ℤ := Pi.single i 1
      let c : Coord ι ν → ℂ := fun k => ↑(b k)
      obtain ⟨D, hD⟩ := derivation_of_independent hx (act c x)
      have hz := h D ⟨b, hD⟩
      rw [show Pi.single i m = m • c by
        funext j
        by_cases i = j
        · subst j; simp [c, b]
        · simp [c, b, Ne.symm ‹i ≠ j›]]
      rw [act_smul]
      exact ⟨m • D, by simp [hD], by simp [hz]⟩
  apply ht
  rw [mem_algebraicClosure_iff]
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  obtain ⟨a, ha⟩ := act_surj hx hx' (D ∘ x)
  obtain ⟨E, hE, hEt⟩ := span a
  have hgood : D - E ∈ good x := by
    refine ⟨0, fun i => ?_⟩
    rw [Derivation.sub_apply, hE, ha]
    simp
    exact congrFun (act_zero x).symm i
  simpa [hEt] using h _ hgood
theorem exists_good_fin (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ t ∈ s, t ∉ qbar) :
    ∃ D ∈ good x, ∀ t ∈ s, D t ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert t s _ hs ih =>
    obtain ⟨D, hD, hDs⟩ := ih fun z hz => hs' z (.inr hz)
    by_cases h : D t = 0
    · obtain ⟨E, hE, hEt⟩ := exists_good hx hx' (hs' t (.inl rfl))
      obtain ⟨n, hn⟩ :=
        ((hs.image (fun z => -E z / D z)).preimage Nat.cast_injective.injOn).exists_notMem
      refine ⟨n • D + E, add_mem ((good x).nsmul_mem hD n) hE, ?_⟩
      rintro z (rfl | hz)
      · simpa [h] using hEt
      · rw [Derivation.add_apply, Derivation.smul_apply, nsmul_eq_mul]
        intro he
        apply hn
        exact ⟨z, hz, (div_eq_iff (hDs z hz)).mpr (eq_neg_of_add_eq_zero_left he).symm⟩
    · exact ⟨D, hD, Set.forall_mem_insert.mpr ⟨h, hDs⟩⟩
omit [Fintype ν] [DecidableEq ι] in
theorem algEquiv_act (a : Coord ι ν → ℤ) (τ : ℂ ≃ₐ[ℚ] ℂ) :
    τ ∘ act (fun k => ↑(a k)) x = act (fun k => ↑(a k)) (τ ∘ x) := by
  funext k
  rcases k with (⟨i,j⟩ | j) <;> simp [act_inl, act_inr]
omit [Fintype ν] [DecidableEq ι] in
open FieldDerivation in
theorem good_intertwine {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    {τ : ℂ ≃ₐ[ℚ] ℂ} {g : Matrix ι ι ℂ}
    (hg : ∀ i j, g i j ∈ qbar) (hτ : τ ∘ x = translate x g)
    {t : ℂ} (ht : IsAlgebraic (argField x) t) :
    τ (D t) = D (τ t) := by
  obtain ⟨a, ha⟩ := hD
  apply deriv_intertwine_of_isAlgebraic_adjoin τ ht
  rintro _ ⟨k, rfl⟩
  rw [ha, ← Function.comp_apply (f := τ), ← Function.comp_apply (f := τ),
    algEquiv_act, hτ, act_equivariance]
  have hgd (i j) := deriv_zero_of_isAlgebraic D (mem_algebraicClosure_iff.mp (hg i j))
  rcases k with (⟨i,j⟩ | j)
  · simp only [translate_inl, map_sum, D.leibniz, hgd, mul_zero, zero_add, smul_eq_mul, ha]
    simp [mul_comm]
  · rw [translate_inr, translate_inr, ha]
section
public def SameLine (a b : ℂ) : Prop :=
  ∃ c ∈ qbar, c ≠ 0 ∧ a = c * b
namespace SameLine
theorem refl (a : ℂ) : SameLine a a :=
  ⟨1, one_mem _, one_ne_zero, (one_mul _).symm⟩
variable {a b d : ℂ}
theorem symm (h : SameLine a b) : SameLine b a := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  exact ⟨c⁻¹, inv_mem hc, inv_ne_zero hc', (inv_mul_cancel_left₀ hc' _).symm⟩
theorem trans (h : SameLine a b) (h' : SameLine b d) : SameLine a d := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', (mul_assoc ..).symm⟩
theorem ne (h : SameLine a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨c, _, hc, rfl⟩ := h
  exact mul_ne_zero hc hb
theorem div_mem (h : SameLine a b) : a / b ∈ qbar := by
  obtain ⟨c, hc, _, rfl⟩ := h
  by_cases hb : b = 0
  · simp [hb]
  rwa [mul_div_cancel_right₀ _ hb]
theorem of_div_mem (ha : a ≠ 0) (hb : b ≠ 0) (h : a / b ∈ qbar) : SameLine a b :=
  ⟨_, h, div_ne_zero ha hb, (div_mul_cancel₀ _ hb).symm⟩
theorem map (h : SameLine a b)
    {K : Type*} [Field K] [Algebra K ℂ] (τ : ℂ ≃ₐ[K] ℂ) :
    SameLine (τ a) (τ b) := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  refine ⟨τ c, ?_, (map_ne_zero τ).mpr hc', map_mul τ c b⟩
  rw [mem_algebraicClosure_iff] at hc ⊢
  exact hc.algHom (⟨τ.toRingEquiv.toRingHom, RingHom.map_rat_algebraMap _⟩ : ℂ →ₐ[ℚ] ℂ)
theorem of_pow {n : ℕ} (hn : 0 < n) (h : SameLine (a ^ n) (b ^ n)) :
    SameLine a b := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      by_contra hne
      exact h.symm.ne (pow_ne_zero _ hne) (by rw [hb, zero_pow hn.ne'])
    rw [ha, hb]
    exact refl _
  have ha : a ≠ 0 := fun e => h.ne (pow_ne_zero _ hb) (by rw [e, zero_pow hn.ne'])
  apply of_div_mem ha hb
  rw [mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow hn
  rw [div_pow]
  exact mem_algebraicClosure_iff.mp h.div_mem
theorem mul {a' b' : ℂ} (h : SameLine a b) (h' : SameLine a' b') :
    SameLine (a * a') (b * b') := by
  obtain ⟨c, hc, hc', rfl⟩ := h
  obtain ⟨e, he, he', rfl⟩ := h'
  exact ⟨c * e, mul_mem hc he, mul_ne_zero hc' he', mul_mul_mul_comm ..⟩
theorem prod {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ i ∈ s, SameLine (f i) (g i)) :
    SameLine (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem eq_of_add_one (τ : ℂ ≃ₐ[qbar] ℂ) (h : SameLine (τ a) a)
    (h' : SameLine (τ (a+1)) (a+1)) : τ a = a := by
  obtain ⟨c, hc, _, hc'⟩ := h
  obtain ⟨e, he, _, he'⟩ := h'
  rw [map_add, map_one, hc', mul_add, mul_one] at he'
  by_cases hce : c = e
  · subst e
    rw [hc', ← add_left_cancel he', one_mul]
  have ha : a = (e-1) / (c-e) := by
    apply (eq_div_iff (sub_ne_zero.mpr hce)).mpr
    linear_combination he'
  have hqa : a ∈ qbar := ha.symm ▸ qbar.div_mem (sub_mem he (one_mem _)) (sub_mem hc he)
  exact τ.commutes ⟨a, hqa⟩
theorem pow_apply {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    (h : SameLine (τ a) a) (n : ℕ) :
    SameLine ((τ ^ n) a) a := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact refl _
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact (ih.map τ).trans h
theorem pow_apply_of_dvd {K : Type*} [Field K] [Algebra K ℂ] {τ : ℂ ≃ₐ[K] ℂ}
    {n m : ℕ} (h : SameLine ((τ ^ n) a) a) (hn : n ∣ m) :
    SameLine ((τ ^ m) a) a := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_mul]
  exact h.pow_apply _
theorem pow_apply_of_representatives {K : Type*} [Field K] [Algebra K ℂ]
    (τ : ℂ ≃ₐ[K] ℂ) {e : ℕ} (z : Fin e → ℂ)
    (h : ∀ i : ℕ, ∃ j, SameLine ((τ ^ i) a) (z j)) :
    SameLine ((τ ^ e.factorial) a) a := by
  have h' : ∀ i : Fin (e+1), ∃ j, SameLine ((τ ^ i.val) a) (z j) := fun i => h _
  choose f hf using h'
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (e+1), i.val < j.val ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hlt, he.symm⟩
  have hi := hf i
  rw [he] at hi
  have hji := (hf j).trans hi.symm
  have hpow : τ ^ j.val = τ ^ i.val * τ ^ (j.val - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [hpow, AlgEquiv.mul_apply] at hji
  have hd := hji.map (τ ^ i.val).symm
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd
  exact hd.pow_apply_of_dvd (Nat.dvd_factorial (by omega) (by omega))
end SameLine
variable {K : Type*} [Field K] [Algebra K ℂ] {y : ℂ}
theorem finite_orbit (hy : IsAlgebraic K y) :
    (Set.range fun τ : ℂ ≃ₐ[K] ℂ => τ y).Finite := by
  obtain ⟨p, hp, hp'⟩ := hy
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨τ, rfl⟩
  rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, hp', map_zero]
  exact ⟨hp, rfl⟩
theorem enum_orbit (hy : IsAlgebraic K y) :
    ∃ (e : ℕ), 0 < e ∧ ∃ z : Fin e → ℂ, Function.Injective z ∧
        Set.range z = Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y) := by
  let s := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let : Fintype s := (finite_orbit hy).fintype
  have : Nonempty s := ⟨⟨y, 1, rfl⟩⟩
  let r := (Fintype.equivFin s).symm
  exact ⟨_, Fintype.card_pos, Subtype.val ∘ r, Subtype.val_injective.comp r.injective,
    show Set.range (Subtype.val ∘ r) = s by
      rw [Set.range_comp, r.surjective.range_eq, Set.image_univ, Subtype.range_val]⟩
theorem SameLine.transfer {a : ℂ} {n : ℕ} (h : SameLine a (y ^ n)) (hn : 0 < n)
    (τ : ℂ ≃ₐ[K] ℂ) (hτ : SameLine (τ a) a) : SameLine (τ y) y := by
  apply of_pow hn
  rw [← map_pow]
  exact (h.symm.map τ).trans (hτ.trans h)
theorem exists_normalized (hy : IsAlgebraic K y) :
    ∃ a : ℂ, IsAlgebraic K a ∧ (∃ n : ℕ, 0 < n ∧ SameLine a (y ^ n)) ∧
      ∀ τ σ : ℂ ≃ₐ[K] ℂ, SameLine (τ a) (σ a) → τ a = σ a := by
  let r := Set.range (fun τ : ℂ ≃ₐ[K] ℂ => τ y)
  let H : {t ∈ r | SameLine t y}.Finite :=
    (finite_orbit hy).subset (fun _ ht => ht.1)
  let s := H.toFinset
  let a := ∏ t ∈ s, t
  have mem (t : ℂ) : t ∈ s ↔ t ∈ r ∧ SameLine t y := H.mem_toFinset
  have pos : 0 < s.card := Finset.card_pos.mpr
    ⟨y, (mem y).mpr ⟨⟨1, rfl⟩, .refl _⟩⟩
  have line : SameLine a (y ^ s.card) := by
    rw [← Finset.prod_const]
    exact .prod fun t ht => ((mem t).mp ht).2
  refine ⟨a, ?_, ⟨_, pos, line⟩, ?_⟩
  · rw [← mem_algebraicClosure_iff]
    apply prod_mem
    intro t ht
    obtain ⟨τ, rfl⟩ := ((mem t).mp ht).1
    exact mem_algebraicClosure_iff.mpr (hy.algHom τ.toAlgHom)
  · have perm (ρ : ℂ ≃ₐ[K] ℂ) (h : SameLine (ρ y) y) (t : ℂ) (ht : t ∈ s) :
        ρ t ∈ s := by
      obtain ⟨⟨σ, rfl⟩, ht'⟩ := (mem t).mp ht
      exact (mem _).mpr ⟨⟨ρ * σ, rfl⟩, (ht'.map ρ).trans h⟩
    intro τ σ h
    let ρ := σ.symm * τ
    have hρ : SameLine (ρ y) y := line.transfer pos ρ <| by
      have h' := h.map σ.symm
      rw [AlgEquiv.symm_apply_apply] at h'
      exact h'
    have hρ' := hρ.symm.map ρ.symm
    rw [AlgEquiv.symm_apply_apply] at hρ'
    apply σ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    change ρ a = a
    unfold a
    rw [map_prod]
    exact Finset.prod_bij' (fun t _ => ρ t) (fun t _ => ρ.symm t)
      (perm ρ hρ) (perm ρ.symm hρ')
      (fun _ _ => ρ.symm_apply_apply _) (fun _ _ => ρ.apply_symm_apply _) (fun _ _ => rfl)
public structure Seed (G : Subgroup (GL ι ℂ)) (x : Coord ι ν → ℂ) (y : ℂ) where
  D : Derivation ℚ ℂ ℂ
  L : Matrix (Coord ι ν) (Coord ι ν) ℤ
  D_x : D ∘ x = (L.map (Int.castRingHom ℂ)).mulVec x
  equivariance {R : Type} [CommRing R] (x' : Coord ι ν → R) (g : Matrix ι ι R) :
    (L.map (Int.castRingHom R)).mulVec (translate x' g) =
    translate ((L.map (Int.castRingHom R)).mulVec x') g
  w : ℂ
  w_eq : w = D y / y
  e : ℕ
  pos : 0 < e
  Y : Fin e → ℂ
  W : Fin e → ℂ
  injY : Function.Injective Y
  injW : Function.Injective W
  orbit : Set.range (fun i => (Y i, W i)) =
    Set.range (fun τ : ℂ ≃ₐ[argField x] ℂ => (τ y, τ w))
  moving : ∃ g ∈ G, ∃ σ : ℂ ≃ₐ[qbar] ℂ,
    σ ∘ x = translate x g.val ∧ σ w ∉ Set.range W
end
variable {G : Subgroup (GL ι ℂ)} {y : ℂ}
private theorem exists_good_log (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ a ∈ s, a ≠ 0) :
    ∃ D ∈ good x, ∀ a ∈ s, ∀ b ∈ s, D a / a = D b / b → SameLine a b := by
  let rs := Set.image2 (· / ·) s s \ (qbar : Set ℂ)
  have hrs : rs.Finite := (hs.image2 _ hs).sdiff
  obtain ⟨D, hD, hd⟩ := exists_good_fin hx hx' hrs fun _ ht => ht.2
  refine ⟨D, hD, fun a ha b hb h => ?_⟩
  have hz : D (a / b) = 0 := by
    have hcross := (div_eq_div_iff (hs' a ha) (hs' b hb)).mp h
    rw [D.leibniz_div, smul_eq_mul b, mul_comm b, hcross,
      smul_eq_mul a, mul_comm a, sub_self, smul_zero]
  apply SameLine.of_div_mem (hs' a ha) (hs' b hb)
  exact not_not.mp fun hno => hd _ ⟨⟨a, ha, b, hb, rfl⟩, hno⟩ hz
omit [Fintype ν] in
private theorem good_intertwine_orbit {D : Derivation ℚ ℂ ℂ} (hD : D ∈ good x)
    (hy : IsAlgebraic (argField x) y) (τ : ℂ ≃ₐ[argField x] ℂ) :
    τ (D y / y) = D (τ y) / τ y := by
  rw [map_div₀]
  congr 1
  refine good_intertwine hD (τ := τ.restrictScalars ℚ) (g := 1) ?_ ?_ hy
  · intro i j; rw [Matrix.one_apply]; split <;> simp
  · rw [translate_one]
    funext k
    exact τ.commutes ⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
private theorem seed_of_line_motion (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y) (hy0 : y ≠ 0)
    (hsep : ∀ τ σ : ℂ ≃ₐ[argField x] ℂ, SameLine (τ y) (σ y) → τ y = σ y)
    (g : GL ι ℂ) (hg : g ∈ G) (hg' : ∀ i j, g i j ∈ qbar)
    (σ : ℂ ≃ₐ[qbar] ℂ) (hσ : σ ∘ x = translate x g.val)
    (hmove : ∀ τ : ℂ ≃ₐ[argField x] ℂ, ¬ SameLine (σ y) (τ y)) :
    Nonempty (Seed G x y) := by
  classical
  let s := insert (σ y) (Set.range fun τ : ℂ ≃ₐ[argField x] ℂ => τ y)
  have hs0 : ∀ a ∈ s, a ≠ 0 := by
    rintro _ (rfl | ⟨τ, rfl⟩) <;> exact (map_ne_zero _).mpr hy0
  obtain ⟨D, hD, hd⟩ := exists_good_log hx hx' ((finite_orbit hy).insert _) hs0
  obtain ⟨e, he, Y, hY, horbit⟩ := enum_orbit hy
  have witness (i) : ∃ τ : ℂ ≃ₐ[argField x] ℂ, τ y = Y i :=
    horbit.subset (Set.mem_range_self i)
  obtain ⟨a, ha⟩ := hD
  have hD : D ∈ good x := ⟨a, ha⟩
  refine ⟨{
    D := D, L := actMatrix a,
    D_x := by rw [actMatrix_mul]; exact funext ha,
    equivariance := by
      intro R _ x' g'
      rw [actMatrix_mul, actMatrix_mul, act_equivariance],
    w := D y / y, w_eq := rfl, e := e, pos := he, Y := Y, W := fun i => D (Y i) / Y i,
    injY := hY, injW := ?_, orbit := ?_, moving := ⟨g, hg, σ, hσ, ?_⟩ }⟩
  · intro i j h
    apply hY
    obtain ⟨τ, ht⟩ := witness i
    obtain ⟨ρ, hr⟩ := witness j
    change D (Y i) / Y i = D (Y j) / Y j at h
    rw [← ht, ← hr] at h ⊢
    exact hsep τ ρ <| hd _ (.inr ⟨τ, rfl⟩) _ (.inr ⟨ρ, rfl⟩) h
  · apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      obtain ⟨τ, ht⟩ := witness i
      exact ⟨τ, by dsimp only; rw [good_intertwine_orbit hD hy, ht]⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨i, hi⟩ := show τ y ∈ Set.range Y from horbit.symm ▸ Set.mem_range_self τ
      exact ⟨i, by dsimp only; rw [good_intertwine_orbit hD hy, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨τ, ht⟩ := witness i
    apply hmove τ
    apply hd _ (.inl rfl) _ (.inr ⟨τ, rfl⟩)
    have hint : σ (D y) = D (σ y) :=
      good_intertwine hD (τ := σ.restrictScalars ℚ) hg' hσ hy
    dsimp only at hi ⊢
    rw [ht, hi, map_div₀, hint]
omit [Fintype ν] in
public theorem pow_translate
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ qbar)
    {σ : ℂ ≃ₐ[qbar] ℂ} (hσ : σ ∘ x = translate x g.val)
    (k : ℕ) :
    (σ ^ k) ∘ x = translate x (g ^ k).val ∧ ∀ i j, (g ^ k) i j ∈ qbar := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Units.val_one, translate_one]
    refine ⟨rfl, fun i j => ?_⟩
    change (1 : Matrix ι ι ℂ) i j ∈ qbar
    rw [Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Units.val_mul, translate_mul]
    constructor
    · change (σ ^ k) ∘ σ ∘ x = _
      have hm : g.val.map (σ ^ k) = g.val :=
        Matrix.ext fun i j => (σ ^ k).commutes ⟨_, hg i j⟩
      rw [hσ, map_translate, ih.1, hm]
    · intro i j
      exact sum_mem fun a _ => mul_mem (ih.2 i a) (hg a j)
section
theorem period_of_no_seed (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    (hy : IsAlgebraic (argField x) y)
    (h : ∀ (m : ℕ), 0 < m → ∀ a : ℂ, a ≠ 0 → SameLine a (y ^ m) → Seed G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∀ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x g.val → SameLine ((σ ^ n) y) y := by
  by_cases hy0 : y = 0
  · subst y
    refine ⟨1, by decide, fun _ _ _ _ _ => ?_⟩
    rw [map_zero]
    exact .refl _
  obtain ⟨a, ha, ⟨m, hm, hm'⟩, hsep⟩ := exists_normalized hy
  have ha0 := hm'.ne (pow_ne_zero _ hy0)
  obtain ⟨e, _, Y, _, hY⟩ := enum_orbit ha
  refine ⟨e.factorial, Nat.factorial_pos _, fun g hg hg' σ hσ => ?_⟩
  apply hm'.transfer hm
  apply SameLine.pow_apply_of_representatives σ Y
  intro k
  obtain ⟨hσk, hgk⟩ := pow_translate hg' hσ k
  by_contra! hk
  have hs : Nonempty (Seed G x a) := by
    apply seed_of_line_motion hx hx' ha ha0 hsep (g ^ k) (G.pow_mem hg k) hgk (σ ^ k) hσk
    intro τ
    obtain ⟨i, hi⟩ := show τ a ∈ Set.range Y from hY.symm ▸ Set.mem_range_self τ
    rw [← hi]
    exact hk i
  exact h m hm a ha0 hm' hs.some
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- OAI.NumberTheory.Transcendence.Fields.Automorphism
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
theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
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
theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩
theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩
theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)
end OAI.NumberTheory.Transcendence.Fields
end
end
end

-- OAI.NumberTheory.Transcendence.Groups.MatrixField
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
variable (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {n : Type*} [Fintype n] [DecidableEq n]
public def matrixField (p : GL n Ω) : IntermediateField K Ω :=
  IntermediateField.adjoin K (Set.range (fun ij : n × n => p ij.1 ij.2))
variable {K} {p q : GL n Ω} {F : IntermediateField K Ω}
theorem matrixField_le_iff : matrixField K p ≤ F ↔ ∀ i j, p i j ∈ F := by
  simp [matrixField, IntermediateField.adjoin_le_iff, Set.range_subset_iff]
theorem matrixField_mem (K : Type*) [Field K] [Algebra K Ω] (p : GL n Ω) (i j : n) :
    p i j ∈ matrixField K p :=
  matrixField_le_iff.mp le_rfl i j
theorem matrixField_le_iff_mem_range : matrixField K p ≤ F ↔
    p ∈ (GeneralLinearGroup.map F.val.toRingHom).range := by
  rw [matrixField_le_iff]
  constructor
  · intro hp
    let u : Matrix n n F := of (fun i j => ⟨p i j, hp i j⟩)
    have iu : IsUnit u := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      suffices F.val.toRingHom u.det ≠ 0 from ne_zero_of_map this
      rw [RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det p.val).mp p.isUnit).ne_zero
    exact ⟨iu.unit, Units.ext rfl⟩
  · rintro ⟨u, rfl⟩ i j
    exact (u i j).prop
theorem matrixField_mul_le (hp : matrixField K p ≤ F) (hq : matrixField K q ≤ F) :
    matrixField K (p*q) ≤ F := by
  rw [matrixField_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
@[simp] theorem matrixField_inv :
    matrixField K p⁻¹ = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [matrixField_le_iff_mem_range, matrixField_le_iff_mem_range]
  exact Subgroup.inv_mem_iff _
theorem matrixField_map {Ω' : Type*} [Field Ω'] [Algebra K Ω']
    (f : Ω →ₐ[K] Ω') (p : GL n Ω) :
    matrixField K (GeneralLinearGroup.map f.toRingHom p) = (matrixField K p).map f := by
  unfold matrixField
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rfl
end OAI.NumberTheory.Transcendence.Groups
end
end

-- OAI.NumberTheory.Transcendence.Exponential.Displacement.Interpolation
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Function
section confluent
open Polynomial
variable {e : ℕ}
private theorem double_root_vanish {p : ℂ[X]} {y : Fin e → ℂ}
    (inj : Injective y) (deg : p.degree < (↑(2 * e : ℕ) : WithBot ℕ))
    (root : ∀ i, p.IsRoot (y i) ∧ (derivative p).IsRoot (y i)) :
    p = 0 := by
  classical
  by_contra hp
  have hd : p.roots.card < 2 * e := WithBot.coe_lt_coe.mp ((card_roots hp).trans_lt deg)
  let s := Finset.univ.map (⟨y, inj⟩ : Fin e ↪ ℂ)
  apply hd.not_ge
  calc
    _ = ∑ _x ∈ s, 2 := by simp [s, Nat.mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      rw [count_roots]
      exact (one_lt_rootMultiplicity_iff_isRoot hp).mpr (root i)
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := Multiset.sum_count_eq_card (fun _ h =>
      Finset.subset_union_right (Multiset.mem_toFinset.mpr h))
private theorem confluent_vanish {v : Fin (2 * e) → ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0)
    (h : ∀ i, ∑ a, v a * y i ^ a.val = 0)
    (h' : ∀ i, ∑ a, v a * (-(a.val : ℂ)) * y i ^ a.val = 0) :
    v = 0 := by
  let p := ∑ a, monomial a.val (v a)
  have hp : p = 0 := by
    apply double_root_vanish inj
    · simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt v
    intro i
    unfold p Polynomial.IsRoot
    simp only [eval_finsetSum, map_sum, derivative_monomial, eval_monomial]
    refine ⟨h i, ?_⟩
    apply mul_right_cancel₀ (neg_ne_zero.mpr (ne i))
    rw [zero_mul, Finset.sum_mul, ← h' i]
    apply Finset.sum_congr rfl
    intro a _
    cases a.val with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ, mul_assoc, mul_neg, neg_mul]
  funext i
  have hc := congrArg (fun q => Polynomial.coeff q i.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hc
private theorem frame_bijective
    {i₀ : Fin e} {c v : Matrix (Fin e) (Fin e) ℂ} {y : Fin e → ℂ}
    (inj : Injective y) (ne : ∀ i, y i ≠ 0) (hv : ∀ i, v i i₀ = 1)
    (hc : SemiconjBy v c (diagonal y)) :
    Bijective (bFrame i₀ c).mulVec := by
  suffices h : Injective (bFrame i₀ c).mulVecLin by
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
    simp [two_mul]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have eigen (i k) : y i ^ k = ∑ j, v i j * (c ^ k) j i₀ := by
    rw [← Matrix.mul_apply, (hc.pow_right k).eq, diagonal_pow, diagonal_mul, hv,
      mul_one, Pi.pow_apply]
  have reduce (z : Fin (2 * e) → ℂ)
      (hz : ∀ j, ∑ a, z a * (c ^ a.val) j i₀ = 0) (i) :
      ∑ a, z a * y i ^ a.val = 0 := by
    simp_rw [eigen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp_rw [mul_left_comm _ (v i j), ← Finset.mul_sum, hz, mul_zero]
  apply confluent_vanish inj ne (reduce u ?_) (reduce _ ?_)
  · intro j
    convert! congrFun hu (.inl j) using 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j
    convert! congrFun hu (.inr j) using 1
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).trans (mul_comm ..)
end confluent
open MvPolynomial
section denominators
section
variable {R E κ : Type*} [CommRing R] [Field E] [Finite κ]
theorem clear_of_closure (f : R →+* E) {z : κ → E}
    (hz : ∀ i, z i ∈ Subfield.closure (Set.range f)) :
    ∃ d, f d ≠ 0 ∧ ∃ c : κ → R, ∀ i, f d * z i = f (c i) := by
  classical
  let := Fintype.ofFinite κ
  have hle : Subring.closure (Set.range f) ≤ f.range :=
    Subring.closure_le.mpr Set.Subset.rfl
  have one (i : κ) : ∃ d, f d ≠ 0 ∧ ∃ c, f d * z i = f c := by
    obtain ⟨x, hx, y, hy, he⟩ := Subfield.mem_closure_iff.mp (hz i)
    obtain ⟨c, rfl⟩ := hle hx
    obtain ⟨d, rfl⟩ := hle hy
    by_cases hd : f d = 0
    · exact ⟨1, by simp, 0, by simp [← he, hd]⟩
    exact ⟨d, hd, c, by rw [← he, mul_div_cancel₀ _ hd]⟩
  choose d hd c hc using one
  refine ⟨∏ i, d i, ?_, fun i => (∏ j ∈ Finset.univ.erase i, d j) * c i, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, hc]
variable {ν : Type*}
private theorem clear_of_adjoin_aux {K : Type*} [Field K] [Algebra K E] [Algebra R E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x))
    (hk : ∀ S : Subfield E, (∀ a : R, algebraMap R E a ∈ S) →
      ∀ a, algebraMap K E a ∈ S) :
    ∃ d : MvPolynomial ν R, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν R, ∀ i, aeval x d * z i = aeval x (c i) := by
  let f := aeval (R := R) x
  let S := Subfield.closure (Set.range f)
  have hR (a) : algebraMap R E a ∈ S :=
    Subfield.subset_closure ⟨_, f.commutes a⟩
  have le : IntermediateField.adjoin K (Set.range x) ≤ S.toIntermediateField (hk S hR) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure ⟨X i, aeval_X x i⟩
  exact clear_of_closure f.toRingHom (z := z) fun i => le (hz i)
theorem clear_of_adjoin {K : Type*} [Field K] [Algebra K E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ d : MvPolynomial ν K, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν K, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun _ => id)
theorem clear_of_rat_adjoin [CharZero E]
    {x : ν → E} {z : κ → E}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ d : MvPolynomial ν ℤ, aeval x d ≠ 0 ∧
      ∃ c : κ → MvPolynomial ν ℤ, ∀ i, aeval x d * z i = aeval x (c i) :=
  clear_of_adjoin_aux hz (fun S _ a => SubfieldClass.ratCast_mem S a)
end
end denominators
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
namespace Seed
variable (s : Seed G x y)

private theorem to_auto (i : Fin s.e) :
    ∃ τ : ℂ ≃ₐ[(argField x)] ℂ, τ y = s.Y i ∧ τ s.w = s.W i := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.subset (Set.mem_range_self i)
private theorem from_auto (τ : ℂ ≃ₐ[(argField x)] ℂ) :
    ∃ i, s.Y i = τ y ∧ s.W i = τ s.w := by
  simpa only [Set.mem_range, Prod.mk.injEq] using s.orbit.symm.subset (Set.mem_range_self τ)
private theorem base : ∃ i, s.Y i = y ∧ s.W i = s.w := s.from_auto 1
private theorem vdet : (vandermonde s.W).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr s.injW
private theorem vunit : IsUnit (vandermonde s.W) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr s.vdet)
private theorem linearIndependent :
    LinearIndependent (argField x) (fun i : Fin s.e => s.w ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices h : (fun j => (g j : ℂ)) = 0 from Subtype.ext (congrFun h i)
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [mulVec_zero]
  ext k
  change ∑ j, s.W k ^ j.val * (g j : ℂ) = 0
  obtain ⟨τ, -, hk⟩ := s.to_auto k
  have h := congrArg τ hg
  simp only [map_sum, map_mul, AlgEquiv.commutes, map_pow, map_zero, hk, Algebra.smul_def] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private theorem interpolate
    (f : ℂ → ℂ → ℂ) (hf : ∀ a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f a b) = f (τ a) (τ b)) :
    ∃ v : Fin s.e → ℂ, (∀ i, v i ∈ (argField x)) ∧
      ∀ k, f (s.Y k) (s.W k) = ∑ i, v i * s.W k ^ i.val := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr s.vunit (fun k => f (s.Y k) (s.W k))
  have hv' (k) : ∑ i, s.W k ^ i.val * v i = f (s.Y k) (s.W k) := congrFun hv k
  refine ⟨v, ?_, fun k => by rw [← hv']; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  intro i
  apply (Fields.fixed_iff_mem (argField x) _).mp
  intro τ
  suffices τ ∘ v = v from congrFun this i
  apply mulVec_injective_iff_isUnit.mpr s.vunit
  rw [hv]
  funext k
  obtain ⟨σ, hy, hw⟩ := s.to_auto k
  obtain ⟨j, hy', hw'⟩ := s.from_auto (τ.symm * σ)
  have h := congrArg τ (hv' j)
  simp only [map_sum, map_mul, map_pow, hf, hy', hw', AlgEquiv.mul_apply,
    AlgEquiv.apply_symm_apply, hy, hw] at h
  exact h
private theorem interpolate_clear {κ : Type} [Finite κ]
    (f : κ → ℂ → ℂ → ℂ)
    (hf : ∀ j a b, ∀ τ : ℂ ≃ₐ[(argField x)] ℂ, τ (f j a b) = f j (τ a) (τ b)) :
    ∃ d : MvPolynomial (Coord ι ν) ℤ, aeval x d ≠ 0 ∧
      ∃ u : κ → Fin s.e → MvPolynomial (Coord ι ν) ℤ,
      ∀ j k, aeval x d * f j (s.Y k) (s.W k) =
        ∑ i, aeval x (u j i) * s.W k ^ i.val := by
  choose v hv hv' using fun j => s.interpolate (f j) (hf j)
  obtain ⟨d, hd, u, hu⟩ := clear_of_rat_adjoin (z := uncurry v)
    (x := x) (fun ji => hv ji.1 ji.2)
  refine ⟨d, hd, curry u, fun j k => ?_⟩
  rw [hv', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curry_apply, ← hu, mul_assoc]
  rfl
private theorem no_extra {d : ℂ} {u : Fin s.e → ℂ}
    (hd : d ≠ 0)
    (hu : ∀ k, d * s.W k ^ s.e = ∑ i, u i * s.W k ^ i.val)
    {w : ℂ} (nw : w ∉ Set.range s.W) :
    d * w ^ s.e ≠ ∑ i, u i * w ^ i.val := by
  intro hw
  have inj := Fin.snoc_injective_iff.mpr ⟨s.injW, nw⟩
  have eq : (Fin.snoc u (-d) : Fin _ → ℂ) = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
    intro j
    rw [Fin.sum_univ_castSucc]
    induction j using Fin.lastCases <;> simp [← hu, ← hw]
  exact hd (by simpa using congrFun eq (Fin.last _))
variable {d : MvPolynomial (Coord ι ν) ℤ}
private theorem moves
    {u : Fin s.e → MvPolynomial (Coord ι ν) ℤ}
    (hd : aeval x d ≠ 0)
    (hu : ∀ k, aeval x d * s.W k ^ s.e = ∑ i, aeval x (u i) * s.W k ^ i.val) :
    ∃ i, ∃ g ∈ G,
      aeval x (u i) * aeval (translate x g.val) d ≠
      aeval (translate x g.val) (u i) * aeval x d := by
  obtain ⟨g, hg, σ, hσ, nw⟩ := s.moving
  by_contra! h
  have hmap (p : MvPolynomial (Coord ι ν) ℤ) :
      aeval (translate x g.val) p = σ (aeval x p) := by
    rw [← hσ]
    exact (DFunLike.congr_fun (comp_aeval x (σ.restrictScalars ℤ).toAlgHom) p).symm
  apply s.no_extra (u := fun i => aeval x (u i)) hd hu nw
  obtain ⟨k, -, hk⟩ := s.base
  have eq := congrArg σ (hu k)
  simp only [hk, map_mul, map_pow, map_sum] at eq
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hd)
  rw [mul_left_comm, eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i g hg
  simp only [hmap] at hi
  rw [← mul_assoc, ← mul_assoc, mul_comm (aeval x d), ← hi,
    mul_comm (aeval x (u i))]
private theorem det_frame (hy : y ≠ 0)
    {c : Matrix (Fin s.e) (Fin s.e) (MvPolynomial (Coord ι ν) ℤ)}
    (hd : aeval x d ≠ 0)
    (hc : ∀ k j, aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val) :
    c.det ≠ 0 ∧ Bijective (bFrame ⟨0, s.pos⟩ (c.map (aeval x))).mulVec := by
  let f := fun k => aeval x d * s.Y k
  have ne (k) : f k ≠ 0 := by
    obtain ⟨τ, hk, -⟩ := s.to_auto k
    unfold f
    rw [← hk]
    exact mul_ne_zero hd ((map_ne_zero τ).mpr hy)
  have h : vandermonde s.W * c.map (aeval x) = diagonal f * vandermonde s.W := by
    ext k j
    rw [diagonal_mul, vandermonde_apply]
    unfold f
    rw [hc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · have hdet := congrArg det h
    have hmap : aeval x c.det = (c.map (aeval x)).det := (aeval x).map_det c
    intro hz
    rw [det_mul, det_mul, ← hmap, hz, map_zero, mul_zero, det_diagonal] at hdet
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) s.vdet hdet.symm
  · refine frame_bijective ?_ ne ?_ h
    · exact fun _ _ e => s.injY (mul_left_cancel₀ hd e)
    · exact fun _ => pow_zero _
include s in
public theorem witness (hx : AlgebraicIndependent ℚ x) (hy : y ≠ 0) :
    Nonempty (Witness G x y) := by
  let f (j : Option (Fin s.e)) (y w : ℂ) : ℂ :=
    j.elim (w ^ s.e) fun i => y * w ^ i.val
  obtain ⟨d, hd, u, hu⟩ := s.interpolate_clear f (by
    rintro (_|i) a b τ <;> simp [f])
  let c := Matrix.of fun i j => u (some j) i
  have hc (k j) : aeval x d * s.Y k * s.W k ^ j.val =
      ∑ i, aeval x (c i j) * s.W k ^ i.val := by
    rw [mul_assoc]
    exact hu (some j) k
  obtain ⟨det_ne, frame⟩ := s.det_frame (c := c) hy hd hc
  obtain ⟨k, hyk, hwk⟩ := s.base
  exact ⟨{
    D := s.D
    L := s.L
    w := s.w
    e := s.e
    d := d
    u := u none
    c := c
    indep := hx
    y_ne := hy
    D_x := s.D_x
    equivariance := s.equivariance
    w_eq := s.w_eq
    e_pos := s.pos
    d_ne := hd
    linearIndependent := s.linearIndependent
    w_pow := by rw [← hwk]; exact hu none k
    y_mul := by
      intro j
      have h := hc k j
      rw [hyk, hwk] at h
      exact h
    moves := s.moves hd (hu none)
    det_ne := det_ne
    frame := frame
  }⟩
end Seed
section
open Groups IntermediateField
variable {K : IntermediateField ℚ ℂ}
theorem ai_qbar_iff {I : Type} {a : I → ℂ} :
    AlgebraicIndependent qbar a ↔ AlgebraicIndependent ℚ a := by
  rw [qbar, ← acl_bot, ai_acl_iff, ai_bot]
theorem translate_indep (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    AlgebraicIndependent K (translate x g.val) := by
  let z := translate x g.val
  let L := K.adjoinSet (Set.range z)
  have hK : K ≤ L := le_adjoinSet ..
  have hz (c) : z c ∈ L := subset_adjoinSet _ _ (Set.mem_range_self c)
  have hg' : ∀ i j, (g⁻¹) i j ∈ K := by
    rwa [← matrixField_le_iff, matrixField_inv, matrixField_le_iff]
  have he : translate z (g⁻¹).val = x := by
    rw [show z = translate x g.val from rfl, ← translate_mul, Units.mul_inv, translate_one]
  apply hx.replace_finite
  intro c
  suffices h : x c ∈ L from mem_acl.mp (le_acl _ h)
  rw [← he]
  rcases c with (⟨i,j⟩|c)
  · rw [translate_inl]
    exact sum_mem fun _ _ => mul_mem (hz _) (hK (hg' _ _))
  · exact hz (.inr c)
theorem exists_translate_auto (hx : AlgebraicIndependent K x)
    {g : GL ι ℂ} (hg : ∀ i j, g i j ∈ K) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ ∘ x = translate x g.val := by
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_ai hx (translate_indep hx hg)
  exact ⟨σ, funext hσ⟩
theorem lift_of_no_witness (hx : AlgebraicIndependent ℚ x) (hx' : IsUnit (block x))
    {s : Set ℂ} (hs : s.Finite) (hs' : ∀ y ∈ s, IsAlgebraic (argField x) y)
    (h : ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) → Witness G x a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, σ ∘ x = translate x (g ^ n).val ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  let := hs.fintype
  choose n hn hp using fun y : s =>
    period_of_no_seed (G := G) hx hx' (hs' y y.prop) (fun m hm a ha hl seed =>
      h y y.prop m hm a hl (seed.witness hx ha).some)
  refine ⟨∏ y, n y, Finset.prod_pos fun i _ => hn i, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_translate_auto (ai_qbar_iff.mpr hx) hg'
  refine ⟨_, (pow_translate hg' hσ _).1, fun y hy => ?_⟩
  exact (hp ⟨y,hy⟩ g hg hg' σ hσ).pow_apply_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
open Cardinal
theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    {s : Set ℂ} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F ℂ]
    (I : Type) [Countable I] {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ a : I → ℂ, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) ℂ).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
theorem isUnit_of_indep {F : Type*} [Field F] [Algebra F ℂ] {a : Matrix ι ι ℂ}
    (ha : AlgebraicIndependent F (fun ij : ι × ι => a ij.1 ij.2)) :
    IsUnit a := by
  let m : Matrix ι ι (MvPolynomial (ι × ι) F) := .of (fun i j => X (i,j))
  have eval (b : Matrix ι ι ℂ) :
      aeval (fun ij : ι × ι => b ij.1 ij.2) m.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    exact Matrix.ext fun i j => aeval_X _ (i,j)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hm : m.det = 0 := ha (by rw [eval, h, map_zero])
  simpa [hm] using eval 1
private abbrev entries (p : GL ι ℂ) (ij : ι × ι) : ℂ := p ij.1 ij.2
private theorem exists_pad (p : GL ι ℂ) {s : Set ℂ} (hs : ¬ s.Countable) :
    ∃ M : GL ι ℂ, (∀ i j, M i j ∈ s) ∧ AlgebraicIndependent ℚ (entries (M*p)) := by
  have : Countable (matrixField ℚ p) :=
    countable_field_adjoin ℚ (Set.countable_range _)
  obtain ⟨a, mem, ha⟩ := exists_indep_in (matrixField ℚ p) (Coord ι Empty) hs
  have u : IsUnit (block a) := isUnit_of_indep (ha.comp Sum.inl Sum.inl_injective)
  refine ⟨u.unit, fun i j => mem (.inl (i,j)), ?_⟩
  exact ai_bot.mp (((translate_indep ha (matrixField_mem ℚ p)).comp
    Sum.inl Sum.inl_injective).mono_base bot_le)
private theorem finite_basis_for
    (K : IntermediateField ℚ ℂ) (S : Set ℂ) {s : Set ℂ}
    (fin : s.Finite) (span : s ⊆ (K.adjoinSet S).acl) :
    ∃ t ⊆ S, t.Finite ∧ AlgebraicIndependent K ((↑) : t → ℂ) ∧
      s ⊆ (K.adjoinSet t).acl := by
  obtain ⟨b, sub, ind, basis⟩ := K.exists_basis_subset' S
  have e : (K.adjoinSet S).acl ≤ (K.adjoinSet b).acl :=
    acl_le_acl.mpr (adjoinSet_le_iff.mpr
      ⟨(le_adjoinSet _ _).trans (le_acl _), basis⟩)
  have h (z) (hz : z ∈ s) : z ∈ (K.adjoinSet (Set.range ((↑) : b → ℂ))).acl := by
    rw [Subtype.range_coe]
    exact e (span hz)
  choose f hf using fun z : s => mem_acl_adjoinSet_range.mp (h z z.prop)
  let t := ⋃ z, Subtype.val '' (f z : Set b)
  have ht : t ⊆ b := by
    apply Set.iUnion_subset
    rintro z _ ⟨a, -, rfl⟩
    exact a.prop
  have := fin.to_subtype
  refine ⟨t, ht.trans sub, Set.finite_iUnion (fun z => (f z).finite_toSet.image _),
    ind.mono ht, fun z hz => ?_⟩
  let i : s := ⟨z,hz⟩
  have sub' : Subtype.val '' (f i : Set b) ⊆ t :=
    Set.subset_iUnion (fun j => Subtype.val '' (f j : Set b)) i
  exact acl_mono (adjoinSet_mono (K := K) le_rfl sub') (hf i)
variable {S : IntermediateField qbar ℂ} {M p : GL ι ℂ} {s : Set ℂ}
private theorem field_le_padded (hm : ∀ i j, M i j ∈ S) :
    (S ⊔ matrixField qbar p).restrictScalars ℚ ≤
      (matrixField ℚ (M*p)).adjoinSet S := by
  rw [← restrictScalars_sup, sup_le_iff]
  refine ⟨fun _ h => subset_adjoinSet _ _ h, ?_⟩
  have hp : matrixField ℚ p ≤ (matrixField ℚ (M*p)).adjoinSet S := by
    nth_rw 1 [← inv_mul_cancel_left M p]
    refine matrixField_mul_le ?_ (le_adjoinSet _ _)
    rw [matrixField_inv]
    exact matrixField_le_iff.mpr fun i j => subset_adjoinSet _ _ (hm i j)
  refine (restrictScalars_adjoin ℚ qbar (Set.range (entries p))).le.trans (adjoin_le_iff.mpr ?_)
  exact Set.union_subset (fun a ha => subset_adjoinSet _ _ (S.algebraMap_mem ⟨a,ha⟩))
    (adjoin_le_iff.mp hp)
private theorem lift_indep_block {s : Set ℂ} (ind : AlgebraicIndependent ℚ (entries p))
    (fin : s.Finite) (alg : s ⊆ ((matrixField ℚ p).adjoinSet S).acl)
    (h : ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ y ∈ s, ∀ (m : ℕ), 0 < m → ∀ a, SameLine a (y ^ m) →
      Witness G (glueCoords p.val z) a → False) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        ∀ y ∈ s, SameLine (σ y) y := by
  obtain ⟨t, sub, ft, it, span⟩ := finite_basis_for (matrixField ℚ p) S fin alg
  let := ft.fintype
  let z : t → ℂ := Subtype.val
  let x := glueCoords p.val z
  have ix : AlgebraicIndependent ℚ x :=
    ai_sum_iff.mpr ⟨ind, it⟩
  have le : (matrixField ℚ p).adjoinSet t ≤ argField x := by
    rw [adjoinSet_le_iff, matrixField_le_iff]
    exact ⟨fun i j => subset_adjoin _ _ ⟨Sum.inl (i,j), rfl⟩,
      fun a ha => subset_adjoin _ _ ⟨Sum.inr ⟨a,ha⟩, rfl⟩⟩
  obtain ⟨n, hn, lift⟩ := lift_of_no_witness (G := G) ix p.isUnit fin
    (fun _ hy => mem_acl.mp (acl_mono le (span hy))) (h z fun i => sub i.prop)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hσ, lines⟩ := lift g hg hg'
  exact ⟨σ, Units.ext (congrArg block hσ), lines⟩
theorem lift_matrix_of_no_witness
    (hS : ¬ (S : Set ℂ).Countable)
    (hy : IsAlgebraic ↥(S ⊔ matrixField qbar p) y)
    (h : ∀ M : GL ι ℂ, (∀ i j, M i j ∈ S) →
      ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ i, z i ∈ S) →
      ∀ c ∈ S, ∀ m : ℕ, Witness G (glueCoords (M*p).val z) (c * y ^ m) → False)
    (fin : s.Finite) (small : s ⊆ S) :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : GL ι ℂ), g ∈ G → (∀ i j, g i j ∈ qbar) →
      ∃ σ : ℂ ≃ₐ[qbar] ℂ, GeneralLinearGroup.map σ.toAlgHom.toRingHom p = p * g ^ n ∧
        SameLine (σ y) y ∧ ∀ a ∈ s, σ a = a := by
  obtain ⟨M, hm, ind⟩ := exists_pad p hS
  let t := s ∪ Set.range (entries M)
  let u := t ∪ (· + 1) '' t
  have ft := fin.union (Set.finite_range (entries M))
  have fu : (insert y u).Finite := (ft.union (ft.image _)).insert _
  have st : t ⊆ S := Set.union_subset small (Set.range_subset_iff.mpr fun i => hm i.1 i.2)
  have su : u ⊆ S := Set.union_subset st (Set.image_subset_iff.mpr
    fun _ ha => add_mem (st ha) (one_mem _))
  have alg : insert y u ⊆ ((matrixField ℚ (M*p)).adjoinSet S).acl := by
    rintro _ (rfl|ha)
    · exact acl_mono (field_le_padded hm) (mem_acl.mpr hy)
    · exact le_acl _ (subset_adjoinSet _ _ (su ha))
  obtain ⟨n, hn, lift⟩ := lift_indep_block (G := G) ind fu alg (by
    intro ν _ z hz b hb m _ a ha
    obtain ⟨c, hc, -, rfl⟩ := ha
    have cs : c ∈ S := S.algebraMap_mem ⟨c,hc⟩
    rcases hb with (rfl|hb)
    · exact h M hm z hz c cs m
    · simpa only [pow_zero, mul_one] using
        h M hm z hz _ (mul_mem cs (pow_mem (su hb) m)) 0)
  refine ⟨n, hn, fun g hg hg' => ?_⟩
  obtain ⟨σ, hp, lines⟩ := lift g hg hg'
  have fixed (a) (ha : a ∈ t) : σ a = a :=
    SameLine.eq_of_add_one σ (lines _ (.inr (.inl ha)))
      (lines _ (.inr (.inr ⟨_,ha,rfl⟩)))
  refine ⟨σ, ?_, lines _ (.inl rfl), fun a ha => fixed a (.inl ha)⟩
  have hM : GeneralLinearGroup.map σ.toAlgHom.toRingHom M = M :=
    Units.ext (Matrix.ext fun i j => fixed (M i j) (.inr ⟨(i,j), rfl⟩))
  rwa [map_mul, hM, mul_assoc, mul_right_inj] at hp
end
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end

-- OAI.NumberTheory.Vojta.Geometry.Boundary.IntegralBound
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]
section
variable {K : Type} [Field K] [CharZero K]
public def diffMatrix (D : I → Derivation ℚ K K) (y : I → K) : Matrix I I K :=
  Matrix.of fun i j => D i (y j)
variable {D : I → Derivation ℚ K K} {x y : I → K}
lemma det_diffMatrix (h : jac D y ≠ 0) :
    (diffMatrix D y).det = (∏ i, y i) * jac D y := by
  rw [jac, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact (mul_div_cancel₀ _ (ne_zero_of_jac h j)).symm
lemma det_diffMatrix_ne (h : jac D y ≠ 0) : (diffMatrix D y).det ≠ 0 := by
  rw [det_diffMatrix h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne_zero_of_jac h i) h
lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent ℤ y := by
  suffices hy : AlgebraicIndependent ℚ y from hy.restrictScalars (Int.cast_injective)
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  have he : L ∘ ((KaehlerDifferential.D ℚ K) ∘ y) = (diffMatrix D y).col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diffMatrix_ne h)
omit [DecidableEq I] in
lemma chain_rule (δ : Derivation ℚ K K) (x : I → K) (p : MvPolynomial I ℤ) :
    δ (aeval x p) = ∑ j, aeval x (pderiv j p) * δ (x j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]
variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ}
omit [DecidableEq I] in
lemma chain_step (δ : Derivation ℚ K K) (z : K) (P : MvPolynomial I ℤ)
    (he : aeval x P = aeval x Z * z) :
    (∑ k, aeval x (Z * pderiv k P - P * pderiv k Z) * δ (x k)) =
      (aeval x Z)^2 * δ z := by
  simp only [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← chain_rule]
  rw [he, δ.leibniz, smul_eq_mul, smul_eq_mul]
  ring
lemma eval_clearedJac (hx : jac D x ≠ 0) (hy : jac D y ≠ 0)
    (h : ∀ i, aeval x (N i) = aeval x Z * y i) :
    aeval x (Jacobian.clearedJacobian Z N) =
      ((aeval x Z ^ 2) ^ Fintype.card I / (diffMatrix D x).det) * jac D y * ∏ i, y i := by
  let J := (aeval x).mapMatrix (Matrix.of fun i j =>
    Z * pderiv j (N i) - N i * pderiv j Z)
  have he : J * (diffMatrix D x).transpose =
      (aeval x Z ^ 2) • (diffMatrix D y).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    exact chain_step (D j) _ _ (h i)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_transpose,
    det_diffMatrix hy] at he'
  rw [Jacobian.clearedJacobian, AlgHom.map_det, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (det_diffMatrix_ne hx)]
  exact he'.trans (by ring)
end
namespace Menu
variable {A S : Type} {μ : Scale S} (M : Menu μ I A)
public def x : I → μ.K := fun i => μ.q (M.y M.base i)
public def specialize (P : MvPolynomial I ℤ) (s : S) : ℚ := aeval (M.values s M.base) P
lemma q_specialize (P : MvPolynomial I ℤ) :
    μ.q (M.specialize P) = aeval M.x P := by
  have he : M.specialize P = aeval (M.y M.base) P := funext fun s =>
    (comp_aeval_apply _ ((Pi.evalRingHom (fun _ => ℚ) s).toIntAlgHom) P).symm
  rw [he]
  exact comp_aeval_apply _ μ.q.toIntAlgHom P
lemma specializes_ne {P : MvPolynomial I ℤ} (h : P ≠ 0) :
    ∀ᶠ s in μ.l, M.specialize P s ≠ 0 := by
  have hi : AlgebraicIndependent ℤ M.x := independent (M.jac_ne M.base)
  rw [← Scale.q_ne_zero, M.q_specialize, ← map_zero (aeval (R := ℤ) M.x)]
  exact fun he => h (hi he)
lemma cast_eval {t : I → ℤ} {s : S} (h : ∀ i, (t i : ℚ) = M.y M.base i s)
    (P : MvPolynomial I ℤ) : (eval t P : ℚ) = M.specialize P s := by
  have he : (fun i => (t i : ℚ)) = M.values s M.base := funext h
  rw [← aeval_eq_eval, specialize, ← he]
  exact comp_aeval_apply _ (algebraMap ℤ ℚ).toIntAlgHom P
open OAI.NumberTheory.Transcendence.Exponential.Displacement (clear_of_rat_adjoin)
lemma presentation [Fintype A] :
    ∃ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (r : S → ℚ),
      Z ≠ 0 ∧ (∀ a i, N a i ≠ 0) ∧ (∀ a, Jacobian.clearedJacobian Z (N a) ≠ 0) ∧
      ∀ᶠ s in μ.l,
        (∀ a i, M.specialize (N a i) s = M.specialize Z s * M.y a i s) ∧
        (∀ a, M.specialize (Jacobian.clearedJacobian Z (N a)) s =
          r s * M.j a s * ∏ i, M.y a i s) := by
  obtain ⟨Z, hZ, N', he⟩ := clear_of_rat_adjoin
    (x := M.x) (z := fun p : A × I => μ.q (M.y p.1 p.2))
    (fun p => M.generates p.1 p.2)
  let N a i := N' (a, i)
  have hN (a i) :
      aeval M.x (N a i) = aeval M.x Z * μ.q (M.y a i) := (he (a, i)).symm
  have hx : jac M.D M.x ≠ 0 := M.jac_ne M.base
  obtain ⟨r, hr⟩ := μ.q_surjective
    ((aeval M.x Z ^ 2) ^ Fintype.card I / (diffMatrix M.D M.x).det)
  have hr0 : μ.q r ≠ 0 := by
    rw [hr]
    exact div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hZ)) (det_diffMatrix_ne hx)
  have hdet (a) :
      aeval M.x (Jacobian.clearedJacobian Z (N a)) = μ.q r * μ.q (M.j a) * ∏ i, μ.q (M.y a i) := by
    rw [hr, M.jacobian]
    exact eval_clearedJac hx (M.jac_ne a) (hN a)
  have nz {P : MvPolynomial I ℤ} (h : aeval M.x P ≠ 0) : P ≠ 0 := by
    rintro rfl
    exact h (map_zero _)
  refine ⟨Z, N, r, nz hZ, fun a i => nz ?_, fun a => nz ?_, eventually_and.mpr ⟨?_, ?_⟩⟩
  · rw [hN]
    exact mul_ne_zero hZ (M.y_ne a i)
  · rw [hdet]
    exact mul_ne_zero (mul_ne_zero hr0 (M.j_ne a))
      (Finset.prod_ne_zero_iff.mpr fun i _ => M.y_ne a i)
  · refine eventually_all.mpr fun a => eventually_all.mpr fun i =>
      (Scale.q_eq (y := M.specialize Z * M.y a i)).mp ?_
    rw [map_mul, M.q_specialize, M.q_specialize, hN]
  · refine eventually_all.mpr fun a => ?_
    have h : μ.q (M.specialize (Jacobian.clearedJacobian Z (N a))) = μ.q (r * M.j a * ∏ i, M.y a i) := by
      rw [map_mul, map_mul, map_prod, M.q_specialize, hdet]
    simpa only [Pi.mul_apply, Finset.prod_apply] using Scale.q_eq.mp h
omit [DecidableEq I] in
lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]
public theorem bound_integral [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) (hM : M.Integral) : M.Bound full := by
  classical
  intro c ε hε
  obtain ⟨B, hB, hB'⟩ := Scale.big_bound M.total_big
  obtain ⟨Z, N, r, hZ, hN, hd, he⟩ := M.presentation
  obtain ⟨P, H₀, hP, h⟩ := hInt I A Z N hZ hN hd _ (div_pos hε hB)
  have hH₀ : ∀ᶠ s in μ.l, H₀ ≤ B * μ.H s :=
    (μ.tends.const_mul_atTop hB).eventually (eventually_ge_atTop H₀)
  filter_upwards [hM, M.eventually_ne, he, hB', hH₀, M.specializes_ne hP,
    M.specializes_ne hZ, eventually_all.mpr (fun a => M.specializes_ne (hd a))]
    with s hi hy he' htotal hH hP' hZ' hd'
  choose t ht using fun a i => exists_int (hi a i)
  let x := t M.base
  have ht0 a i : t a i ≠ 0 :=
    Int.cast_ne_zero.mp (by rw [ht]; exact hy a i)
  have htH a i : |(t a i : ℝ)| ≤ Real.exp (B * μ.H s) := by
    apply (abs_le_exp_height _).trans
    rw [ht]
    exact Real.exp_le_exp.mpr ((M.height_le_total ..).trans htotal)
  have hcast (Q) : (eval x Q : ℚ) = M.specialize Q s := M.cast_eval (ht M.base) Q
  have nz {Q} (hQ : M.specialize Q s ≠ 0) : eval x Q ≠ 0 := by
    rwa [← hcast, Int.cast_ne_zero] at hQ
  have heval a i : eval x (N a i) = eval x Z * t a i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, hcast, hcast, ht, he'.1]
  have loc (v : Place ℚ) :
      Real.log (v.abv (eval x (Jacobian.clearedJacobian Z (N (c s v))))) -
        arch v (∑ i, Real.log |(t (c s v) i : ℝ)|) =
      logv v (r s) + M.gain full s (c s) v := by
    rw [hcast]
    exact local_identity v (ht _) (hd' _) (he'.2 _)
  have est := h x t (nz hP') (ht0 _) ht0 (nz hZ') (fun a => nz (hd' a)) heval
    _ hH (htH _) htH (c s)
  rw [funext loc, ((hasMean_logv _).add (M.light_gain_full _ _).hasMean).eq,
    zero_add, ← mul_assoc, div_mul_cancel₀ _ hB.ne'] at est
  exact est
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

-- OAI.NumberTheory.Vojta.Geometry.Boundary.AuxiliaryCoordinates
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter Asymptotics
variable {S : Type} {μ : Scale S}
variable (μ) in
public def noise (a : ℝ) (s : S) : ℕ := ⌊Real.exp a * μ.H s⌋₊ + 1
lemma noise_little (μ : Scale S) (a : ℝ) :
    (fun s => height (noise μ a s : ℚ)) =o[μ.l] μ.H := by
  have hlog : (fun s => Real.log (μ.H s)) =o[μ.l] μ.H :=
    Real.isLittleO_log_id_atTop.comp_tendsto μ.tends
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨2, ?_⟩) hlog
  filter_upwards [μ.tends.eventually (eventually_ge_atTop (Real.exp a + 1))] with s hs
  have h1 : 1 ≤ μ.H s := (le_add_of_nonneg_left (Real.exp_pos a).le).trans hs
  have h0 : 0 < μ.H s := zero_lt_one.trans_le h1
  have hn : (noise μ a s : ℝ) ≤ μ.H s ^ 2 := by
    rw [noise, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.exp a * μ.H s + μ.H s :=
        add_le_add (Nat.floor_le (by positivity)) h1
      _ ≤ _ := by
        rw [← add_one_mul, sq]
        gcongr
  rw [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg (Real.log_nonneg h1),
    ← Int.cast_natCast, height_intCast, Int.norm_eq_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), ← Real.log_rpow h0, Real.rpow_two]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h1) hn)
lemma noise_uncountable (μ : Scale S) :
    ¬ (Set.range fun a => μ.q (fun s => noise μ a s)).Countable := by
  suffices h : Function.Injective (fun a => μ.q (fun s => noise μ a s)) by
    intro hc
    exact Set.not_countable_univ (by simpa using hc.preimage h)
  apply Function.Injective.of_lt_imp_ne
  intro a b hab he
  have he' := Scale.q_eq.mp he
  have hpos : 0 < Real.exp b - Real.exp a := sub_pos.mpr (Real.exp_lt_exp.mpr hab)
  obtain ⟨s, heq, h0, h⟩ := (he'.and (μ.nonneg.and
    ((μ.tends.const_mul_atTop hpos).eventually (eventually_ge_atTop 1)))).exists
  have heq' : ⌊Real.exp a * μ.H s⌋₊ = ⌊Real.exp b * μ.H s⌋₊ :=
    Nat.add_right_cancel (Nat.cast_injective heq)
  have hl := Nat.lt_floor_add_one (Real.exp b * μ.H s)
  rw [← heq'] at hl
  rw [sub_mul] at h
  exact lt_irrefl _ (lt_of_lt_of_le hl
    ((add_le_add (Nat.floor_le (by positivity)) h).trans (add_sub_cancel _ _).le))
section
open Cardinal IntermediateField
variable {E : Type} [Field E]
theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F E]
    {s : Set E} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F E]
    (I : Type) [Countable I] {s : Set E} (hs : ¬ s.Countable) :
    ∃ a : I → E, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) E).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
end
variable {I A J : Type} [Fintype I] [DecidableEq I]
section
variable {K : Type} [Field K] [Algebra ℚ K]
lemma ld_mul (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ld D (x * y) = ld D x + ld D y := by
  unfold ld
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
lemma ld_zpow (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    ld D (x ^ n) = ld D x * n := by
  unfold ld
  rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp
lemma jac_expand [Fintype J] [DecidableEq J]
    (D : I → Derivation ℚ K K) {E : J → Derivation ℚ K K}
    {y : I → K} {z : J → K} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j k, ld (E j) (z k) = if j = k then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let A := Matrix.of fun i k => ld (D i) (y k)
  let B := Matrix.of fun i j => ld (D i) (z j)
  let C := Matrix.of fun j i => if j = key i then (n i : K) else 0
  let z' (i) := y i * z (key i) ^ n i
  have hld (δ : Derivation ℚ K K) i :
      ld δ (z' i) = ld δ (y i) + ld δ (z (key i)) * n i := by
    rw [ld_mul _ (hy _) (zpow_ne_zero _ (hz _)), ld_zpow _ (hz _)]
  have he :
      (Matrix.of fun a b => ld (Sum.elim D E a) (Sum.elim z' z b)) =
        Matrix.fromBlocks (A + B * C) B C 1 := by
    ext (i|j) (k|k)
    · simp [hld, Matrix.mul_apply, A, B, C, mul_ite]
    · rfl
    · simp [hld, hzero, hid, C, ite_mul]
    · simp [hid, Matrix.one_apply]
  rw [jac, he, Matrix.det_fromBlocks_one₂₂, add_sub_cancel_right]
  rfl
end
namespace Menu
variable {M : Menu μ I A}
section
variable [DecidableEq J]
public structure GoodAux (M : Menu μ I A) (t : J → S → ℚ) (E : J → Derivation ℚ μ.K μ.K) :
    Prop where
  ne (j) : μ.q (t j) ≠ 0
  moderate (j) : μ.Moderate (t j)
  zero (j) {x} : x ∈ M.ground → ld (E j) x = 0
  identity (j k) : ld (E j) (μ.q (t k)) = if j = k then 1 else 0
lemma exists_aux [Finite J] (M : Menu μ I A) (r : J → S → ℚ)
    (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0) :
    ∃ (u : J → S → ℚ), ∃ E,
      (∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) ∧
      (∀ j s, IsIntegral ℤ (u j s)) ∧ GoodAux M (r * u) E := by
  let U := Set.range (fun i => μ.q (M.y M.base i)) ∪ Set.range (fun j => μ.q (r j))
  let F := IntermediateField.adjoin ℚ U
  have hF : M.ground ≤ F := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have : Countable F := countable_field_adjoin ℚ
    ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨x, hx, hi⟩ := exists_indep_in F J (noise_uncountable μ)
  choose a ha using hx
  let u (j) (s) : ℚ := noise μ (a j) s
  have hx0 j : x j ≠ 0 := hi.ne_zero j
  choose d hd using fun j =>
    OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun k => if j = k then x k else 0)
  let E j := (d j).restrictScalars ℚ
  have hz j {z} (hz : z ∈ F) : ld (E j) z = 0 := by
    have hdz : E j z = 0 := (d j).map_algebraMap ⟨z, hz⟩
    rw [ld, hdz, zero_div]
  have hu j : (fun s => height (u j s)) =o[μ.l] μ.H := noise_little _ _
  have he j : μ.q ((r * u) j) = μ.q (r j) * x j := by
    rw [← ha j]
    exact map_mul μ.q (r j) (u j)
  have hr' j : μ.q (r j) ≠ 0 := Scale.q_ne_zero.mpr (.of_forall (hr0 j))
  refine ⟨u, E, hu, fun _ _ => isIntegral_natCast _,
    ⟨fun j => ?_, fun j => (hr j).mul (hu j).isBigO, fun j _ h => hz j (hF h), fun j k => ?_⟩⟩
  · rw [he]; exact mul_ne_zero (hr' j) (hx0 j)
  · have hm : μ.q (r k) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
    have hed : E j (x k) = _ := hd j k
    rw [he, ld_mul _ (hr' k) (hx0 k), hz j hm, zero_add, ld, hed]
    split
    · exact div_self (hx0 k)
    · exact zero_div _
end
section
public structure Expansion (M : Menu μ I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → S → ℚ
  w_ne (p j) : μ.q (w p j) ≠ 0
  w_mem (p j) : μ.q (w p j) ∈ M.ground
  w_mod (p j) : μ.Moderate (w p j)
variable {B : Type}
public def Expansion.z (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) (j : J) : S → ℚ :=
  e.w p j * t j
public def Expansion.coords (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) :
    I ⊕ J → S → ℚ :=
  Sum.elim (fun i => M.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)
end
namespace Expansion
variable {B : Type} (e : Expansion M J B)
lemma coords_left (t p i) :
    μ.q (e.coords t p (.inl i)) =
      μ.q (M.y p.1 i) * μ.q (e.z t p (e.key p i)) ^ e.n p i := by
  rw [coords, Sum.elim_inl, map_mul, Scale.q_zpow]
section
variable [DecidableEq J] {t : J → S → ℚ} {E : J → Derivation ℚ μ.K μ.K}
lemma z_ne (ht : GoodAux M t E) (p j) : μ.q (e.z t p j) ≠ 0 := by
  rw [z, map_mul]
  exact mul_ne_zero (e.w_ne _ _) (ht.ne j)
lemma generates (ht : GoodAux M t E) (b : B) (p k) :
    μ.q (e.coords t p k) ∈ IntermediateField.adjoin ℚ
      (Set.range fun k' => μ.q (e.coords t (M.base, b) k')) := by
  let a := (M.base, b)
  let F := IntermediateField.adjoin ℚ (Set.range fun k' => μ.q (e.coords t a k'))
  have mem k' : μ.q (e.coords t a k') ∈ F := IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : μ.q (e.z t a j) ∈ F := mem (.inr j)
  have hF : M.ground ≤ F := by
    rw [ground, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords_left, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at h
    exact h
  have ht' j : μ.q (t j) ∈ F := by
    have h := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, map_mul, mul_div_cancel_left₀ _ (e.w_ne a j)] at h
    exact h
  have hz' j : μ.q (e.z t p j) ∈ F := by
    rw [z, map_mul]
    exact F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inr j => exact hz' j
  | inl i =>
    rw [coords_left]
    exact F.mul_mem (hF (M.y_mem _ _)) (zpow_mem (hz' _) _)
public def expand [Fintype J] [Nonempty B] (ht : GoodAux M t E) : Menu μ (I ⊕ J) (A × B) where
  D := Sum.elim M.D E
  y := e.coords t
  j p := M.j p.1
  base := (M.base, Classical.ofNonempty)
  generates := e.generates ht _
  moderate p k := by
    have hz j : μ.Moderate (e.z t p j) := (e.w_mod p j).mul (ht.moderate j)
    cases k with
    | inr j => exact hz j
    | inl i => exact (M.moderate _ _).mul ((hz _).zpow _)
  j_ne p := M.j_ne p.1
  jacobian p := by
    let z' j := μ.q (e.z t p j)
    have he : (fun k => μ.q (e.coords t p k)) =
        Sum.elim (fun i => μ.q (M.y p.1 i) * z' (e.key p i) ^ e.n p i) z' := by
      funext k
      cases k with
      | inl i => exact e.coords_left t p i
      | inr => rfl
    rw [M.jacobian, he]
    symm
    apply jac_expand _ (M.y_ne _) (e.z_ne ht p)
    · exact fun j i => ht.zero j (M.y_mem _ i)
    · intro j k
      rw [z, map_mul, ld_mul _ (e.w_ne _ _) (ht.ne _),
        ht.zero j (e.w_mem p k), zero_add, ht.identity]
end
public def factor (u : J → S → ℚ) (s : S) (p : A × B) : I ⊕ J → ℚ :=
  Sum.elim (fun i => u (e.key p i) s ^ e.n p i) (fun j => u j s)
lemma coords_mul (r u : J → S → ℚ) (p k s) :
    e.coords (r * u) p k s = e.coords r p k s * e.factor u s p k := by
  cases k with
  | inr j => exact (mul_assoc (e.w p j s) _ _).symm
  | inl i =>
    simp only [coords, factor, Sum.elim_inl, z, Pi.mul_apply, Pi.pow_apply]
    rw [← mul_assoc (e.w _ _ _), mul_zpow, mul_assoc]
variable {u : J → S → ℚ}
lemma factor_integral (hu : ∀ j s, IsIntegral ℤ (u j s)) (hn : ∀ p i, 0 ≤ e.n p i) (s p k) :
    IsIntegral ℤ (e.factor u s p k) := by
  cases k with
  | inr j => exact hu j s
  | inl i =>
    rw [factor, Sum.elim_inl, ← Int.toNat_of_nonneg (hn p i), zpow_natCast]
    exact (hu _ s).pow _
lemma factor_little (hu : ∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) (p k) :
    (fun s => height (e.factor u s p k)) =o[μ.l] μ.H := by
  cases k with
  | inr j => exact hu j
  | inl i =>
    have hz (x : ℚ) (n : ℤ) : height (x ^ n) = n.natAbs * height x := by
      cases n with
      | ofNat n => exact height_pow x n
      | negSucc n => exact (height_inv _).trans (height_pow x n.succ)
    simp only [factor, Sum.elim_inl, hz]
    exact (hu _).const_mul_left _
variable [Fintype J]
lemma full_subadd (r u : J → S → ℚ) (s p v) :
    full v (fun k => e.coords (r * u) p k s) ≤
      full v (fun k => e.coords r p k s) + full v (e.factor u s p) := by
  have h (x y : ℚ) : |logv v (x * y)| ≤ |logv v x| + |logv v y| := by
    by_cases h : x * y = 0
    · simp only [h, logv, map_zero, Real.log_zero, abs_zero]; positivity
    have h := mul_ne_zero_iff.mp h
    rw [logv_mul v h.1 h.2]
    exact abs_add_le _ _
  cases v with
  | inf => simp [full]
  | fin =>
    simp only [full, coords_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => h _ _)
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
private lemma choose_place {B : Type} [Nonempty B] {P : S → Place ℚ → B → Prop}
    (h : ∀ᶠ s in μ.l, ∀ v, ∃ b, P s v b) :
    ∃ b : S → Place ℚ → B, ∀ᶠ s in μ.l, ∀ v, P s v (b s v) :=
  ⟨fun s v => Classical.epsilon (P s v),
    h.mono (fun _ hs v => Classical.epsilon_spec (hs v))⟩
public theorem transfer [Fintype A] [Fintype B] [Nonempty B] [DecidableEq J]
    (integral : Prop)
    (hstep : ∀ M' : Menu μ (I ⊕ J) (A × B), (integral → M'.Integral) → M'.Bound full)
    (r : J → S → ℚ) (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0)
    (hi : integral → (∀ p i, 0 ≤ e.n p i) ∧ ∀ p k s, IsIntegral ℤ (e.coords r p k s))
    (c : S → Place ℚ → A) {cost : Place ℚ → (I → ℚ) → ℝ}
    (hc : ∀ᶠ s in μ.l, Light (M.gain cost s (c s))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hloc : ∀ᶠ s in μ.l, ∀ v, ∃ b, full v (fun k => e.coords r (c s v, b) k s) ≤
      cost v (M.values s (c s v)) + δ * full v (M.values s (c s v)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s + δ * M.total s := by
  obtain ⟨b, hb⟩ := choose_place hloc
  let c' s v := (c s v, b s v)
  obtain ⟨u, E, hu, hui, ht⟩ := M.exists_aux r hr hr0
  let M' := e.expand ht
  have hbound : M'.Bound full := by
    apply hstep
    intro h
    refine .of_forall fun s p k => ?_
    change IsIntegral ℤ (e.coords (r * u) p k s)
    rw [e.coords_mul]
    exact ((hi h).2 p k s).mul (e.factor_integral hui (hi h).1 s p k)
  have hlittle :
      (fun s => ∑ p, ∑ k, 2 * height (e.factor u s p k)) =o[μ.l] μ.H :=
    .fun_sum fun p _ => .fun_sum fun k _ => (e.factor_little hu p k).const_mul_left _
  filter_upwards [hc, hb, hbound c' (half_pos hε), Scale.little_bound hlittle (half_pos hε)]
    with s hL hb' hM' hsmall
  have hnoise := (mean_full_le (e.factor u s) (c' s)).trans hsmall
  have hfull := mean_full_le (M.values s) (c s)
  have hm := ((M'.light_gain_full s (c' s)).hasMean.add
    (light_choice (c' s) (fun p => light_full (e.factor u s p))).hasMean).add
    ((light_choice (c s) (fun a => light_full (M.values s a))).hasMean.const_mul δ)
  conv_rhs => lhs; rw [← add_halves ε, add_mul]
  refine (hL.hasMean.le hm (fun v => ?_)).trans
    (add_le_add (add_le_add hM' hnoise) (mul_le_mul_of_nonneg_left hfull hδ))
  have h : full v (M'.values s (c' s v)) ≤ cost v (M.values s (c s v)) +
      δ * full v (M.values s (c s v)) + full v (e.factor u s (c' s v)) :=
    (e.full_subadd r u s _ v).trans (add_le_add_left (hb' v) _)
  unfold gain
  rw [show M'.j (c' s v) = M.j (c s v) from rfl]
  linarith only [h]
end Expansion
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

-- OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu
open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
variable {S I A : Type} [Fintype I] [DecidableEq I] {μ : Scale S} (M : Menu μ I A)
namespace Denominator
variable [DecidableEq A]
public def expand : M.Expansion (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact M.y_ne _ _
    · rw [map_one]; exact one_ne_zero
  w_mem p j := by
    split
    · exact M.y_mem _ _
    · rw [map_one]; exact M.ground.one_mem
  w_mod p j := by
    split
    · exact M.moderate _ _
    · exact Scale.moderate_one
variable (r : A × I → S → ℚ)
lemma right (p j s) :
    (expand M).coords r p (.inr j) s =
      if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 s * r j s else r j s := by
  change ((if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1) * r j) s = _
  split
  · rfl
  · rw [one_mul]
lemma own (p i s) : (expand M).coords r p (.inr (p.1, i)) s = r (p.1, i) s := by
  simp [right]
lemma left (p i s) :
    (expand M).coords r p (.inl i) s = M.y p.1 i s * r (p.1, i) s := by
  change (M.y p.1 i * (expand M).coords r p (.inr (p.1, i)) ^ (1 : ℤ)) s = _
  rw [zpow_one, Pi.mul_apply, own]
lemma pair (v : Place ℚ) {x d : ℚ} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : logv v d = -max (logv v x) 0) :
    |logv v (x * d)| + |logv v d| = |logv v x| := by
  rw [logv_mul v hx hd, he]
  rcases le_total (logv v x) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]
lemma choice [Fintype A] {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (hr : ∀ j, r j s ≠ 0)
    (he : ∀ j (v : FinPlace ℚ), logv (.fin v) (r j s) =
      -max (logv (.fin v) (M.y j.1 j.2 s)) 0)
    (v : Place ℚ) (a : A) :
    ∃ b, full v (fun k => (expand M).coords r (a, b) k s) = full v (M.values s a) := by
  cases v with
  | inf => exact ⟨default, rfl⟩
  | fin w =>
    let v := Place.fin w
    let b (j : A × I) := decide (0 ≤ logv v (M.y j.1 j.2 s))
    have hz (j : A × I) (hj : j.1 ≠ a) :
        logv v ((expand M).coords r (a, b) (.inr j) s) = 0 := by
      rw [right]
      dsimp only
      by_cases h : 0 ≤ logv v (M.y j.1 j.2 s)
      · rw [if_pos ⟨hj, decide_eq_true h⟩, logv_mul v (hy _ _) (hr _), he, max_eq_left h,
          add_neg_cancel]
      · rw [if_neg (fun he' => h (of_decide_eq_true he'.2)), he,
          max_eq_right (not_le.mp h).le, neg_zero]
    use b
    rw [full, full, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [left, own]
      exact pair v (hy _ _) (hr _) (he (a, i) w)
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')
end Denominator
open Denominator in
theorem bound_full [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound full := by
  classical
  intro c ε hε
  choose r hr0 hi hh hnum he using fun (j : A × I) s => exists_den (M.y j.1 j.2 s)
  have hr j : μ.Moderate (r j) :=
    Scale.moderate_of_le (M.moderate j.1 j.2) (hh j)
  have hint p k s : IsIntegral ℤ ((expand M).coords r p k s) := by
    cases k with
    | inl i =>
      rw [left]
      exact hnum (p.1, i) s
    | inr j =>
      rw [right]
      split
      · exact hnum j s
      · exact hi j s
  simpa only [zero_mul, add_zero] using
    (expand M).transfer True (fun M' hi' => M'.bound_integral hInt (hi' trivial)) r hr hr0
      (fun _ => ⟨fun _ _ => zero_le_one, hint⟩) c
      (.of_forall (fun s => M.light_gain_full s _)) 0 le_rfl (by
        filter_upwards [M.eventually_ne] with s hy v
        obtain ⟨b, hb⟩ := choice M r hy (fun j => hr0 j s) (fun j => he j s) v (c s v)
        exact ⟨b, by rw [zero_mul, add_zero, hb]⟩)
      hε
namespace Truncate
variable {N : ℤ}
lemma shift (hN : 0 < N) {d m : ℤ} (hd : |d| ≤ m) :
    ∃ n : Set.Icc (-N) N, (|d + n.val * ⌈(m : ℝ) / N⌉| : ℤ) ≤ (m : ℝ) / N := by
  rcases ((abs_nonneg d).trans hd).eq_or_lt with h | hm
  · subst m
    have hd' : d = 0 := abs_nonpos_iff.mp hd
    exact ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩, by simp [hd']⟩
  let k := ⌈(m : ℝ) / N⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have hmk : m ≤ N * k := by
    have h : (m : ℝ) ≤ N * (k : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < (N : ℝ))).mp (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨⟨-(d / k), neg_le_neg ?_, neg_le.mp ?_⟩, ?_⟩
  · exact Int.ediv_le_of_le_mul hk ((abs_le.mp hd).2.trans hmk)
  · exact Int.le_ediv_of_mul_le hk (by rw [neg_mul]; exact (neg_le_neg hmk).trans (abs_le.mp hd).1)
  · apply le_of_lt
    rw [← Int.lt_ceil]
    change |d + -(d / k) * k| < k
    rw [neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _),
      abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
    exact Int.emod_lt_of_pos _ hk
section
omit [DecidableEq I]
variable (v : FinPlace ℚ) (y : I → ℚ)
public def mass : ℤ := ∑ i, |ord v (y i)|
lemma mass_nonneg : 0 ≤ mass v y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
lemma full_mass : full (.fin v) y = mass v y * step v := by
  simp only [full, logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v),
    mass, Int.cast_sum, Int.cast_abs, Finset.sum_mul]
public def k (N : ℤ) (v : FinPlace ℚ) (y : I → ℚ) : ℤ := ⌈(mass v y : ℝ) / N⌉
public def fee (N : ℤ) (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin v => k N v y * step v
lemma fee_nonneg (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : 0 ≤ fee N v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : 0 ≤ k N v y := Int.ceil_nonneg (by positivity)
    rw [fee]
    exact mul_nonneg (by positivity) (step_pos v).le
lemma fee_le_full (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : fee N v y ≤ full v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : k N v y ≤ mass v y :=
      Int.ceil_le.mpr (div_le_self (by positivity)
        (by exact_mod_cast (show 1 ≤ N from hN)))
    rw [fee, full_mass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (step_pos v).le
lemma fee_le_charge_add :
    fee N (.fin v) y ≤ charge (.fin v) y + full (.fin v) y / N := by
  rw [charge]
  split
  · rename_i h
    have hf : full (.fin v) y = 0 := by simp [full, logv, h]
    have hm : mass v y = 0 := by
      simpa [full_mass, (step_pos v).ne'] using hf
    simp [fee, k, hm, hf]
  · rw [fee, full_mass]
    refine (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (step_pos v).le).trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm]; exact le_rfl
lemma exists_shift (hN : 0 < N) {d : ℚ} (hd : d ≠ 0)
    (he : logv (.fin v) d = - fee N (.fin v) y) (i : I) (hi : y i ≠ 0) :
    ∃ n : Set.Icc (-N) N, |logv (.fin v) (y i * d ^ n.val)| ≤ full (.fin v) y / N := by
  have hm : |ord v (y i)| ≤ mass v y :=
    Finset.single_le_sum (f := fun i => |ord v (y i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := shift hN hm
  use n
  push_cast at hn
  rw [logv_mul _ hi (zpow_ne_zero _ hd), logv_zpow, he, logv_fin, fee, mul_neg,
    ← mul_assoc, ← neg_add, abs_neg, ← add_mul, abs_mul, abs_of_pos (step_pos v),
    full_mass, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hn (step_pos v).le
end
public def expand (N : ℤ) : M.Expansion Unit (I → Set.Icc (-N) N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := by rw [map_one]; exact one_ne_zero
  w_mem _ _ := by rw [map_one]; exact M.ground.one_mem
  w_mod _ _ := Scale.moderate_one
lemma choice (hN : 0 < N) {r : S → ℚ} {s : S} {a : A} (hy : ∀ i, M.y a i s ≠ 0)
    (hr : r s ≠ 0) (v : Place ℚ)
    (he : ∀ w : FinPlace ℚ, v = .fin w → logv v (r s) = - fee N v (M.values s a)) :
    ∃ b, full v (fun k => (expand M N).coords (fun _ => r) (a, b) k s) ≤
      charge v (M.values s a) + ((Fintype.card I + 1 : ℝ)/N) * full v (M.values s a) := by
  cases v with
  | inf =>
    refine ⟨fun _ => ⟨0, neg_nonpos.mpr hN.le, hN.le⟩, ?_⟩
    simp [full, charge]
  | fin w =>
    let v := Place.fin w
    let y := M.values s a
    choose b hb using fun i => exists_shift w y hN hr (he w rfl) i (hy i)
    use b
    have hb' :
        (∑ i, |logv v (y i * r s ^ (b i).val)|) ≤ Fintype.card I * (full v y / N) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    have hd : |logv v (r s)| ≤ charge v y + full v y / N := by
      rw [he w rfl, abs_neg, abs_of_nonneg (fee_nonneg hN ..)]
      exact fee_le_charge_add _ _
    rw [full, Fintype.sum_sum_type]
    simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
      Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Fintype.sum_unique]
    refine (add_le_add hb' hd).trans ?_
    change _ ≤ charge v y + _ * full v y
    exact le_of_eq (by ring)
lemma auxiliary [Fintype A] (hN : 0 < N) (s : S) (c : Place ℚ → A) :
    ∃ d : ℚ, d ≠ 0 ∧ height d ≤ M.total s ∧
      ∀ v : FinPlace ℚ, logv (.fin v) d = - fee N (.fin v) (M.values s (c (.fin v))) := by
  let f v := fee N v (M.values s (c v))
  have hf0 v : 0 ≤ f v := fee_nonneg hN _ _
  have hf v : f v ≤ full v (M.values s (c v)) := fee_le_full hN _ _
  have hL := light_choice c (fun a => light_full (M.values s a))
  have hl : Light f := light_squeeze light_zero hL hf0 hf
  obtain ⟨d, hd, -, hh, he⟩ := exists_prescribed hl hf0
    (fun v => ⟨k N v (M.values s (c (.fin v))), rfl⟩)
  exact ⟨d, hd, (hh.trans (hl.hasMean.le hL.hasMean hf)).trans (mean_full_le _ c), he⟩
end Truncate
open Truncate
theorem bound_charge [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound charge := by
  intro c ε hε
  obtain ⟨C, hC, htot⟩ := Scale.big_bound M.total_big
  obtain ⟨N, h⟩ := exists_int_gt (((Fintype.card I : ℝ) + 1) * C / (ε / 2))
  have hN' : 0 < (N : ℝ) := lt_trans (by positivity) h
  have hN : 0 < N := by exact_mod_cast hN'
  let δ := ((Fintype.card I : ℝ) + 1) / N
  have hδ : δ * C ≤ ε / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hN').mpr ((div_le_iff₀ (half_pos hε)).mp h.le)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  choose r hr0 hh he using fun s => auxiliary M hN s (c s)
  have hr := Scale.moderate_of_le M.total_big hh
  have hL : ∀ᶠ s in μ.l, Light (M.gain charge s (c s)) :=
    M.eventually_ne.mono fun _ hy => M.light_gain_charge hy _
  have : Nonempty (Set.Icc (-N) N) := ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩⟩
  have hbound := (expand M N).transfer False (fun M' _ => M'.bound_full hInt)
    (fun _ => r) (fun _ => hr) (fun _ => hr0) False.elim c hL δ hδ0 (by
      filter_upwards [M.eventually_ne] with s hy v
      exact choice M hN (hy _) (hr0 s) v (by rintro w rfl; exact he s w)) (half_pos hε)
  filter_upwards [hbound, htot, μ.nonneg] with s hb hs h0
  have hloss : δ * M.total s ≤ ε / 2 * μ.H s := by
    refine (mul_le_mul_of_nonneg_left hs hδ0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ h0
  exact hb.trans ((add_le_add le_rfl hloss).trans (by rw [← add_mul, add_halves]))
end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open Filter OAI.NumberTheory.Transcendence.Arith
variable {S E I : Type} {μ : Scale S}
    [Field E] [Algebra ℚ E] [Fintype I] [DecidableEq I]
lemma det_ne (b : Module.Basis I E Ω[E⁄ℚ]) {x : I → E} (hx : AlgebraicIndependent ℚ x) :
    b.det (fun i => dlog ℚ (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have h : LinearIndependent E (fun i => dlog ℚ (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker
lemma det_directions (φ : E →+* μ.K) (b : Module.Basis I E Ω[E⁄ℚ]) :
    ∃ D : I → Derivation ℚ μ.K μ.K, ∀ y : I → E,
      φ (b.det (fun i => dlog ℚ (y i))) = jac D (fun i => φ (y i)) := by
  let := φ.toAlgebra
  have : IsScalarTower ℚ E μ.K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let d i := (b.coord i).compDer (KaehlerDifferential.D ℚ E)
  have h : AlgebraicIndependent E (0 : Empty → μ.K) := algebraicIndependent_empty_type
  choose D hd _ using fun i =>
    OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation h (d i) 0
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog ℚ (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D ℚ E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]
lemma Menu.Bound.uniform {A : Type} [Nonempty A] {M : Menu μ I A}
    {cost} (hb : M.Bound cost) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, ∀ c, Gauge.mean (M.gain cost s c) ≤ ε * μ.H s := by
  let P s c := Gauge.mean (M.gain cost s c) ≤ ε * μ.H s
  let c s := Classical.epsilon (fun d => ¬ P s d)
  filter_upwards [hb c hε] with s hs d
  by_contra hd
  exact Classical.epsilon_spec (p := fun d => ¬ P s d) ⟨d, hd⟩ hs
omit [Fintype I] [DecidableEq I] in
lemma generated (φ : E →+* μ.K) {x : I → E}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (z : E) :
    φ z ∈ IntermediateField.adjoin ℚ (Set.range fun i => φ (x i)) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun i => φ (x i))
  have h : ⊤ ≤ F.comap φ.toRatAlgHom := by
    rw [← hx, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change φ (x i) ∈ F
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  exact h (show z ∈ (⊤ : IntermediateField ℚ E) from trivial)
public theorem rational (hInt : Jacobian.IntegerJacobianBound) : RationalLogJacobianBound := by
  intro S u H hH E _ _ φ ev hφ hmod I _ _ x hx hgen b A _ _ y j hj hj0 ε hε
  have heq : j = _ := funext hj
  subst j
  let μ : Scale S := ⟨u, H, hH⟩
  let f : E →+* μ.K := φ
  have hf z : μ.q (ev z) = f z := (hφ z).symm
  obtain ⟨D, hd⟩ := det_directions f b
  let y' (a : Option A) := a.elim x y
  let M : Menu μ I (Option A) := {
    D := D
    y := fun a i => ev (y' a i)
    j := fun a => ev (b.det (fun i => dlog ℚ (y' a i)))
    jacobian a := by simp only [hf]; exact hd (y' a)
    j_ne a := by
      rw [hf]
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hj0 a
    moderate _ _ := Scale.moderate_of_bound (hmod _)
    base := none
    generates a i := by simp only [hf]; exact generated f hgen _
  }
  filter_upwards [(M.bound_charge hInt).uniform hε] with s hs c
  have h := hs (fun v => some (c v))
  simp only [Gauge.mean_place, Place.rat_weight, one_mul] at h
  exact h
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open MvPolynomial
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
public def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥
public abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ
variable {I : Type} {m : ℕ}
open Classical in
public def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0
public def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)
variable [Fintype I]
public def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|
public structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))
public structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)
public def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f
public def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.UniformConcentration
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Module
public def AtScale' (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L)
    (S' : Finset R) (_ : S' ⊆ S)
    (_ : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ)))
    {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S' p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f
public def LongJets' : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale' I m p (T * (p : ℝ)^m) L H δ
lemma LongJets'.weaken (h : LongJets') : LongJets := by
  intro I _ L H hH δ hδ
  obtain ⟨m₀, h⟩ := h I L H hH δ hδ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨T₀, h⟩ := h m hm
  refine ⟨T₀, ?_⟩
  intro T p hT hp k _ R _ _ _ S hS A _ hA
  exact h T p hT hp k S hS S (by exact subset_rfl) (by
    refine ⟨1, by omega, fun n => ?_⟩
    rw [one_mul, Nat.succ_mul]
    exact Nat.le_add_left _ _) hA
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {I : Type} [Fintype I] {m : ℕ}
public def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)
public def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D
public def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card
public def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)
lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh
public def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x
namespace Tilt
variable {α β : Type} {f g : α → ℝ} {c : ℝ}
lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩
lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)
lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i
lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)
lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'
end Tilt
public def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹
lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)
lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))
lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])
lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)
lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith
lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring
lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]
lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring
variable {I : Type} [Fintype I] {m : ℕ}
public def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)
public def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
public def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)
lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))
lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith
lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])
variable {p : ℕ} {q : ℝ}
lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity
lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
public def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)
public def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)
lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))
lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring
public def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)
lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [if_pos, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp
lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]
public def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))
public lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]
public def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2
public def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2
public lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)
lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring
variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}
public def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl
lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl
variable {a b c τ θ B : ℝ}
lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith
lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))
open Filter
lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _
public theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.MonomialCosts
section
section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
variable {S S' : Finset R} {r s : ℝ} {x y : R}
lemma cost_eq_pow (hr : 0 ≤ r) :
    cost k S r = Submodule.span k (insert 1 (S : Set R)) ^ ⌊r⌋₊ := if_pos hr
lemma cost_eq_bot (hr : r < 0) : cost k S r = ⊥ :=
  if_neg (not_le.mpr hr)
public instance : Module.Finite k (cost k S r) := by
  apply Module.Finite.iff_fg.mpr
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr]
    exact (Submodule.fg_span (S.finite_toSet.insert _)).pow _
  · rw [cost_eq_bot hr]; exact Submodule.fg_bot
lemma cost_zero : cost k S 0 = 1 := by
  rw [cost_eq_pow le_rfl, Nat.floor_zero, pow_zero]
lemma cost_one : cost k S 1 = Submodule.span k (insert 1 (S : Set R)) := by
  rw [cost_eq_pow zero_le_one, Nat.floor_one, pow_one]
lemma cost_mono (h : r ≤ s) : cost k S r ≤ cost k S s := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr, cost_eq_pow (hr.trans h)]
    refine pow_le_pow_right' ?_ (Nat.floor_mono h)
    exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [cost_eq_bot hr]
    exact bot_le
lemma cost_mono_gens (h : S ⊆ S') : cost k S r ≤ cost k S' r := by
  unfold cost
  split
  · exact pow_le_pow_left' (Submodule.span_mono (Set.insert_subset_insert h)) _
  · exact le_rfl
lemma gen_mem_cost (hx : x ∈ S) : x ∈ cost k S 1 := by
  rw [cost_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)
lemma one_le_cost (hr : 0 ≤ r) : 1 ≤ cost k S r := by
  rw [← cost_zero]
  exact cost_mono hr
lemma one_mem_cost (hr : 0 ≤ r) : (1 : R) ∈ cost k S r :=
  Submodule.one_le.mp (one_le_cost hr)
lemma algebraMap_mem_cost (hr : 0 ≤ r) (a : k) :
    algebraMap k R a ∈ cost k S r :=
  one_le_cost hr (Submodule.algebraMap_mem _)
lemma cost_mul_le : cost k S r * cost k S s ≤ cost k S (r + s) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr, Submodule.bot_mul]; exact bot_le
  rcases lt_or_ge s 0 with hs | hs
  · rw [cost_eq_bot hs, Submodule.mul_bot]; exact bot_le
  rw [cost_eq_pow hr, cost_eq_pow hs, ← pow_add, cost_eq_pow (add_nonneg hr hs)]
  refine pow_le_pow_right' ?_ (Nat.le_floor ?_)
  · exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [Nat.cast_add]
    exact add_le_add (Nat.floor_le hr) (Nat.floor_le hs)
lemma mul_mem_cost (hx : x ∈ cost k S r) (hy : y ∈ cost k S s) :
    x * y ∈ cost k S (r + s) :=
  cost_mul_le (Submodule.mul_mem_mul hx hy)
lemma pow_mem_cost (hx : x ∈ cost k S r) (n : ℕ) : x ^ n ∈ cost k S (n * r) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_cost le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_cost ih hx
lemma prod_mem_cost {ι : Type*} {t : Finset ι} {w : ι → ℝ} {f : ι → R}
    (hf : ∀ i ∈ t, f i ∈ cost k S (w i)) : ∏ i ∈ t, f i ∈ cost k S (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_cost le_rfl
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_cost (hf _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.BoxComparison
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Module
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
public def pencil (x : R) : Submodule k R := Submodule.span k {1, x}
public def box (S : Finset R) (n : ℕ) : Submodule k R := (∏ x ∈ S, pencil k x) ^ n
variable {k}
variable {S : Finset R} {m n : ℕ}
lemma one_le_pencil (x : R) : 1 ≤ pencil k x :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
lemma one_le_prod_pencil : 1 ≤ ∏ x ∈ S, pencil k x :=
  Finset.one_le_prod fun _ _ => one_le_pencil _
public lemma one_le_box : 1 ≤ box k S n :=
  one_le_pow_of_one_le' one_le_prod_pencil _
public lemma box_mono (h : m ≤ n) : box k S m ≤ box k S n :=
  pow_le_pow_right' one_le_prod_pencil h
public lemma box_mul : box k S m * box k S n = box k S (m + n) :=
  (pow_add _ _ _).symm
public lemma cost_le_box (r : ℝ) : cost k S r ≤ box k S ⌊r⌋₊ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr]; exact bot_le
  rw [cost_eq_pow hr]
  apply pow_le_pow_left'
  rw [Submodule.span_le]
  rintro x (rfl | hx)
  · exact Submodule.one_le.mp one_le_prod_pencil
  · have le : pencil k x ≤ ∏ y ∈ S, pencil k y :=
      Finset.single_le_prod' (fun _ _ => one_le_pencil _) hx
    exact le (Submodule.subset_span (by simp))
public lemma box_le_cost : box k S n ≤ cost k S (S.card * (n : ℝ)) := by
  rw [cost_eq_pow (by positivity), ← Nat.cast_mul, Nat.floor_natCast, pow_mul]
  apply pow_le_pow_left'
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro x hx
  apply Submodule.span_mono
  exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr hx)
public instance : Module.Finite k (box k S n) :=
  Submodule.finiteDimensional_of_le box_le_cost
lemma pencil_fg (x : R) : (pencil k x).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)
lemma pencil_mul (x : R) (V : Submodule k R) :
    pencil k x * V = V ⊔ V.map (LinearMap.mulLeft k x) := by
  rw [pencil, Submodule.span_insert, ← Submodule.one_eq_span, Submodule.sup_mul,
    one_mul, Submodule.span_singleton_mul]
  rfl
lemma concavity {U V : Submodule k R} [Module.Finite k V] (f : R →ₗ[k] R)
    (h : U ≤ V) (hf : U.map f ≤ V) :
    finrank k ↥(V ⊔ V.map f) + finrank k U ≤ 2 * finrank k V := by
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  let C := Q ⊓ V
  have h1 : U ⊔ C = V := by rw [← sup_inf_assoc_of_le Q h, hQ.sup_eq_top, top_inf_eq]
  have h2 : U ⊓ C = ⊥ := (hQ.disjoint.mono_right inf_le_left).eq_bot
  have h3 : V ⊔ V.map f = V ⊔ C.map f := by
    nth_rw 2 [← h1]
    rw [Submodule.map_sup, ← sup_assoc, sup_eq_left.mpr hf]
  rw [h3]
  have := Submodule.finiteDimensional_of_le h
  have := Submodule.finiteDimensional_of_le (show C ≤ V from inf_le_right)
  have h4 : finrank k V = finrank k U + finrank k C := by
    have e := U.finrank_sup_add_finrank_inf_eq C
    rw [h1, h2] at e
    simpa using e
  have h5 := V.finrank_sup_add_finrank_inf_eq (C.map f)
  have h6 := Submodule.finrank_map_le f C
  omega
lemma concave_ratio (a : ℕ → ℝ) (hz : a 1 ≤ 2 * a 0)
    (ha : ∀ i : ℕ, a (i+2) + a i ≤ 2 * a (i+1)) (hmn : m ≤ n) :
    a n ≤ ((n+1 : ℝ)/(m+1 : ℝ)) * a m := by
  have step (i : ℕ) : a (i+1) * (i+1) ≤ a i * ((i+1) + 1) := by
    induction i with
    | zero => push_cast; linear_combination hz
    | succ i ih =>
      push_cast
      linear_combination ((i : ℝ) + 2) * ha i + ih
  have anti : Antitone (fun i : ℕ => a i / (i+1 : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    exact step _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (a m)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (anti hmn)
lemma pencil_ratio (x : R) (V : Submodule k R) (hV : V.FG) (hmn : m ≤ n) :
    (finrank k ↥(pencil k x ^ n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) * finrank k ↥(pencil k x ^ m * V) := by
  let W := fun i => pencil k x ^ i * V
  let f := LinearMap.mulLeft k x
  have (i : ℕ) : Module.Finite k (W i) :=
    Module.Finite.iff_fg.mpr (((pencil_fg x).pow _).mul hV)
  have succ (i : ℕ) : W (i+1) = W i ⊔ (W i).map f := by
    unfold W
    rw [pow_succ', mul_assoc, pencil_mul]
  refine concave_ratio (fun i => finrank k (W i)) ?_ ?_ hmn
  · rw [succ 0]
    have e := concavity (V := W 0) f (U := ⊥) bot_le (by simp)
    exact_mod_cast (Nat.le_add_right _ _).trans e
  · intro i
    rw [succ (i+1)]
    have w : W i ⊔ (W i).map f ≤ W (i+1) := (succ _).ge
    exact_mod_cast concavity f (sup_le_iff.mp w).1 (sup_le_iff.mp w).2
lemma box_ratio_mul (hmn : m ≤ n) (V : Submodule k R) (hV : V.FG) :
    (finrank k ↥(box k S n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k ↥(box k S m * V) := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty =>
    unfold box
    rw [Finset.prod_empty, one_pow, one_pow, Finset.card_empty, pow_zero, one_mul, one_mul]
  | @insert x S hx ih =>
    have e (i : ℕ) :
        box k (insert x S) i * V = pencil k x ^ i * (box k S i * V) := by
      unfold box
      rw [Finset.prod_insert hx, mul_pow, mul_assoc]
    rw [e, e, Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
    have h : (box k S n).FG := Module.Finite.iff_fg.mp inferInstance
    apply (pencil_ratio x _ (h.mul hV) hmn).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_left_comm (pencil _ _ ^ _) (box k S n),
      mul_left_comm (pencil _ _ ^ _) (box k S m)]
    exact ih _ (((pencil_fg x).pow m).mul hV)
public lemma box_ratio (hmn : m ≤ n) :
    (finrank k (box k S n) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k (box k S m) := by
  have h : (1 : Submodule k R).FG := by
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span (Set.finite_singleton _)
  have e := box_ratio_mul (S := S) hmn _ h
  rw [mul_one, mul_one] at e
  exact e
public lemma box_mono_gens {S' : Finset R} (h : S' ⊆ S) : box k S' n ≤ box k S n := by
  apply pow_le_pow_left'
  exact Finset.prod_le_prod_of_subset_of_one_le' h (fun _ _ _ => one_le_pencil _)
lemma cost_le_box_nat : cost k S n ≤ box k S n := by
  apply le_trans (cost_le_box _)
  rw [Nat.floor_natCast]
public lemma box_compare {L : ℕ} (hS : S.card ≤ L)
    {S' : Finset R} (hS' : S'.card ≤ L)
    (hc : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ))) :
    finrank k (box k S n) ≤ (L + 1) ^ (2*L + 1) * finrank k (box k S' n) := by
  obtain ⟨c, hcl, hc⟩ := hc
  let r := (L + 1) * n
  have hr : n ≤ (L + 1) * r := by
    unfold r; rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h1 : box k S n ≤ cost k S r := by
    apply le_trans box_le_cost
    apply cost_mono
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right n (hS.trans (Nat.le_succ _)))
  apply le_trans (Submodule.finrank_mono h1)
  apply le_trans (hc r)
  rw [pow_succ', mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Submodule.finrank_mono cost_le_box_nat)
  apply le_trans (Submodule.finrank_mono (box_mono (Nat.mul_le_mul_right _ hcl)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_trans (box_ratio hr)
  gcongr
  rw [pow_mul]
  have hl : 1 ≤ ((L : ℝ) + 1)^2 := one_le_pow₀ (by simp)
  apply le_trans _ (pow_le_pow_right₀ hl hS')
  gcongr
  rw [div_le_iff₀ (by positivity)]
  unfold r; push_cast
  linear_combination hl
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.CoefficientSpaces
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Module
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
section Path
variable {V : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable {A B : Submodule k V} [Module.Finite k B]
lemma path_one (hAB : A ≤ B)
    (l : List (Module.End R V))
    (hl : ∀ t ∈ l, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + l.length * (finrank k B - finrank k A) ∧
      ∀ x ∈ C, ∃ y ∈ A, l.prod y = x := by
  induction l with
  | nil => exact ⟨A, le_rfl, Nat.le_add_right _ _, fun x hx => ⟨x, hx, rfl⟩⟩
  | cons t l ih =>
    obtain ⟨C, hCA, hr, hx⟩ := ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))
    obtain ⟨hinj, hm⟩ := hl t (List.mem_cons_self ..)
    let f := t.restrictScalars k
    let D := C.map f
    have hDB : D ≤ B := by
      rintro _ ⟨x, hxC, rfl⟩
      exact hm (hCA hxC)
    refine ⟨A ⊓ D, inf_le_left, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hAB
      have := Submodule.finiteDimensional_of_le hDB
      have h1 := A.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hAB hDB)
      have h3 : finrank k C = finrank k D := (C.equivMapOfInjective f hinj).finrank_eq
      rw [List.length_cons, Nat.succ_mul]
      omega
    · rintro _ ⟨-, x, hxC, rfl⟩
      obtain ⟨y, hyA, rfl⟩ := hx x hxC
      exact ⟨y, hyA, by rw [List.prod_cons]; rfl⟩
variable {ι : Type} {L : ℕ}
lemma path_many (hAB : A ≤ B)
    (l : ι → List (Module.End R V))
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B)
    (s : Finset ι) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + s.card * (L * (finrank k B - finrank k A)) ∧
      ∀ i ∈ s, ∀ x ∈ C, ∃ y ∈ A, (l i).prod y = x := by
  classical
  have := Submodule.finiteDimensional_of_le hAB
  induction s using Finset.induction_on with
  | empty => exact ⟨A, le_rfl, Nat.le_add_right _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hr, hx⟩ := ih
    obtain ⟨D, hD, hr', hx'⟩ := path_one hAB (l i) (hl i)
    refine ⟨C ⊓ D, inf_le_left.trans hC, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hC
      have := Submodule.finiteDimensional_of_le hD
      have h1 := C.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hC hD)
      have h3 := Nat.mul_le_mul_right (finrank k B - finrank k A) (hlen i)
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
      omega
    · intro j hj x hxCD
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx' x hxCD.2
      · exact hx j hj x hxCD.1
public lemma glue [Fintype ι] (hAB : A ≤ B)
    {K : ℕ} {A' : Submodule k V} (hA' : A' ≤ A)
    (hsize : finrank k A ≤ K * finrank k A')
    (hgap : (K * L ^ 2) * finrank k B < (K * L ^ 2 + 1) * finrank k A)
    (l : ι → List (Module.End R V)) (hi : Fintype.card ι ≤ L)
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ x : V, x ≠ 0 ∧ x ∈ A' ∧ ∀ i, ∃ y ∈ A, (l i).prod y = x := by
  obtain ⟨C, hC, hr, hx⟩ := path_many hAB l hlen hl Finset.univ
  have := Submodule.finiteDimensional_of_le hAB
  have := Submodule.finiteDimensional_of_le hA'
  have := Submodule.finiteDimensional_of_le hC
  have hc : 0 < finrank k ↥(A' ⊓ C) := by
    rw [Finset.card_univ, ← mul_assoc] at hr
    have hL : Fintype.card ι * L ≤ L ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hi
    have h1 : finrank k A ≤ finrank k C + L ^ 2 * (finrank k B - finrank k A) :=
      hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _)
    have h2 : L ^ 2 * (finrank k B - finrank k A) < finrank k A' := by
      have h3 := Nat.mul_le_mul_left (K * L ^ 2) (Submodule.finrank_mono hAB)
      by_contra! hh
      have h4 := hsize.trans (Nat.mul_le_mul_left K hh)
      rw [← mul_assoc, Nat.mul_sub] at h4
      rw [Nat.succ_mul] at hgap
      omega
    have h3 := Submodule.finrank_mono (sup_le hA' hC)
    have h4 := A'.finrank_sup_add_finrank_inf_eq C
    omega
  have := Module.finrank_pos_iff.mp hc
  obtain ⟨x, hx0⟩ := exists_ne (0 : ↥(A' ⊓ C))
  exact ⟨x, fun h => hx0 (Subtype.ext h), x.prop.1, fun i => hx i (Finset.mem_univ _) x x.prop.2⟩
end Path
section Spaces
open MvPolynomial
variable {σ : Type} (s : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → Submodule k R)
public def space : Submodule k (MvPolynomial σ R) where
  carrier := {f | f.support ⊆ s ∧ ∀ e, f.coeff e ∈ b e}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    classical
    constructor
    · exact support_add.trans (Finset.union_subset hx.1 hy.1)
    · intro e
      rw [MvPolynomial.coeff_add]
      exact (b e).add_mem (hx.2 e) (hy.2 e)
  smul_mem' z x hx := by
    constructor
    · exact support_smul.trans hx.1
    · intro e
      rw [coeff_smul]
      exact (b e).smul_mem z (hx.2 e)
public def coeffsL : (space s b) →ₗ[k] (∀ e : s, b e) where
  toFun f e := ⟨f.val.coeff e.val, f.prop.2 _⟩
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext (coeff_smul _ _ _)
public def coeffsEquiv : (space s b) ≃ₗ[k] (∀ e : s, b e) :=
  LinearEquiv.ofBijective (coeffsL s b) (by
    classical
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro f h
      apply Subtype.ext
      apply MvPolynomial.ext
      intro e
      change _ = 0
      by_contra he
      exact he (congrArg Subtype.val (congrFun h ⟨e, f.prop.1 (mem_support_iff.mpr he)⟩))
    · intro z
      let Z (e) := if h : e ∈ s then (z ⟨e, h⟩).val else 0
      let f := ∑ e ∈ s, monomial e (Z e)
      have hf (e) : f.coeff e = Z e := by
        rw [coeff_sum, Finset.sum_eq_single e]
        · rw [coeff_monomial, if_pos rfl]
        · intro y _ hy
          rw [coeff_monomial, if_neg hy]
        · intro h
          rw [coeff_monomial, if_pos rfl]
          exact dif_neg h
      refine ⟨⟨f, ?_⟩, ?_⟩
      · constructor
        · intro e he
          by_contra h
          exact mem_support_iff.mp he ((hf e).trans (dif_neg h))
        · intro e
          rw [hf]
          unfold Z
          split
          · exact (z ⟨e, ‹_›⟩).prop
          · exact (b e).zero_mem
      · exact funext fun e => Subtype.ext ((hf e.val).trans (dif_pos e.prop)))
public instance [∀ e, Module.Finite k (b e)] : Module.Finite k (space s b) :=
  Module.Finite.equiv (coeffsEquiv s b).symm
public lemma finrank_space [∀ e, Module.Finite k (b e)] :
    finrank k (space s b) = ∑ e ∈ s, finrank k (b e) := by
  rw [(coeffsEquiv s b).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_attach s (fun e => finrank k (b e))
end Spaces
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.DimensionEstimate
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open MvPolynomial Module Real
variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}
lemma dev_le_err {e : Exps I m} (he : shiftEn p e ≤ E) :
    dev p D e ≤ err p D E e :=
  le_add_of_nonneg_right (sub_nonneg.mpr he)
lemma err_nonneg {e : Exps I m} (he : shiftEn p e ≤ E) : 0 ≤ err p D E e := by
  refine le_trans ?_ (dev_le_err he)
  unfold dev
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _
public def bump (p : ℕ) (D E H τ : ℝ) (e : Exps I m) : ℕ :=
  ⌊H * (τ * D + err p D E e)⌋₊
variable {n : ℕ}
lemma move_maps {t : Module.End R (MvPolynomial (I × Fin m) R)}
    (ht : Move k S p D H t)
    (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E) (hH : 0 ≤ H) :
    Set.MapsTo t
      (space (good g p D E τ) (fun _ => box k S n))
      (space g (fun f => box k S (n + bump p D E H τ f))) := by
  intro x hx
  rw [x.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
  have heE := (hg e).mp heg
  have sm : monomial e (x.coeff e) = x.coeff e • (monomial e 1) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [sm, map_smul]
  constructor
  · intro f hf
    exact (hg f).mpr ((ht.energy e f (support_smul hf)).trans heE)
  · intro f
    beta_reduce
    rw [coeff_smul, smul_eq_mul, ← box_mul]
    apply Submodule.mul_mem_mul (hx.2 e)
    apply cost_le_box
    refine cost_mono ?_ (ht.coeff_mem e f)
    apply mul_le_mul_of_nonneg_left _ hH
    unfold err
    have h := (dev_le_err heE).trans heτ
    linear_combination h + heE
lemma space_typical (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E)
    (hc : S.card * (n : ℝ) ≤ δ * D) (hw : τ * D ≤ δ * D)
    {x : MvPolynomial (I × Fin m) R}
    (hx : x ∈ space (good g p D E τ) (fun _ => box k S n)) :
    Typical k S p D δ x where
  wt e he i := by
    obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
    apply le_trans _ (heτ.trans hw)
    apply le_trans _ (dev_le_err ((hg e).mp heg))
    exact Finset.single_le_sum (f := fun i => |rowWt p i e - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  coeff_mem e := cost_mono hc (box_le_cost (hx.2 e))
variable {α b : ℝ} {L : ℕ}
lemma ratio (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hb : b = L * H / α) (hn : α * D ≤ n + 1) (hS : S.card ≤ L)
    {e : Exps I m} (he : shiftEn p e ≤ E) :
    (finrank k (box k S (n + bump p D E H τ e)) : ℝ) ≤
      exp (b * τ) * exp (b * (err p D E e / D)) * finrank k (box k S n) := by
  have hp := err_nonneg (D := D) he
  let y := H * (τ * D + err p D E e)
  have hy : 0 ≤ y := mul_nonneg hH (add_nonneg (mul_nonneg hτ.le hD.le) hp)
  apply le_trans (box_ratio (Nat.le_add_right _ _))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : ((n : ℝ) + bump p D E H τ e + 1)/(n+1) ≤ exp (y/(α*D)) := by
    rw [add_right_comm, add_div, div_self (by positivity), add_comm]
    apply le_trans _ (add_one_le_exp _)
    gcongr
    exact Nat.floor_le hy
  rw [Nat.cast_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))
  rw [hb]
  unfold y
  exact le_of_eq (by field_simp)
public def reserve (L : ℕ) := (L+1)^(2*L+1) * L^2
lemma atScale (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hτδ : τ ≤ δ) (hαδ : L * α ≤ δ)
    (hb : b = L * H / α)
    (conc : Concentrated I m p D b τ ((reserve L : ℝ) * exp (b * τ)) ((reserve L : ℝ) + 1)) :
    AtScale' I m p D L H δ := by
  obtain ⟨E, g, hg, hgap⟩ := conc
  intro k _ R _ _ _ S hS S' hS' hc A _ hA l hlen hl
  let n := ⌊α * D⌋₊
  have hn : α * D ≤ n + 1 := (Nat.lt_floor_add_one _).le
  have hcost : S.card * (n : ℝ) ≤ δ * D := calc
    _ ≤ L * (α * D) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  let U := space (good g p D E τ) (fun _ => box k S n)
  let V := space g (fun e => box k S (n + bump p D E H τ e))
  have hUV : U ≤ V := fun _ hx =>
    ⟨hx.1.trans (Finset.filter_subset _ _),
      fun e => box_mono (Nat.le_add_right _ _) (hx.2 e)⟩
  have hUVgap : reserve L * finrank k V < (reserve L + 1) * finrank k U := by
    have hpos : 0 < (finrank k (box k S n) : ℝ) := by
      rw [Nat.cast_pos, finrank_pos_iff]
      exact ⟨⟨⟨1, Submodule.one_le.mp one_le_box⟩, 0,
        fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    unfold V U
    rw [finrank_space, finrank_space, Finset.sum_const, smul_eq_mul]
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    have bound := Finset.sum_le_sum fun e he =>
      ratio (k := k) hD hτ hH hα hb hn hS ((hg e).mp he)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at bound
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hgap hpos
  let U' := space (good g p D E τ) (fun _ => box k S' n)
  have hU' : U' ≤ U := fun _ hx => ⟨hx.1, fun e => box_mono_gens hS' (hx.2 e)⟩
  have hsize : finrank k U ≤ (L+1)^(2*L+1) * finrank k U' := by
    unfold U U'
    rw [finrank_space, finrank_space, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    exact box_compare hS ((Finset.card_le_card hS').trans hS) hc
  obtain ⟨x, hx0, hx, hy⟩ := glue hUV hU' hsize hUVgap l hA hlen fun i t ht =>
    ⟨(hl _ _ ht).inj, move_maps (hl _ _ ht) hg hH⟩
  have typ : ∀ z ∈ U, Typical k S p D δ z := fun _ =>
    space_typical hg hcost (mul_le_mul_of_nonneg_right hτδ hD.le)
  refine ⟨x, hx0, space_typical hg ?_ (mul_le_mul_of_nonneg_right hτδ hD.le) hx, fun i => ?_⟩
  · apply le_trans _ hcost
    gcongr
  obtain ⟨y, hy, h⟩ := hy i
  exact ⟨y, typ y hy, h⟩
open Filter Topology in
public lemma of_concentration (hc : Concentration) : LongJets' := by
  intro I _ L H hH δ hδ
  let α := δ / (L + 1)
  have hα : 0 < α := by unfold α; positivity
  have hαδ : L * α ≤ δ := by
    unfold α
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (L : ℝ)]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  let b := L * H / α
  have hb : 0 ≤ b := by unfold b; positivity
  have hc0 : Continuous (fun τ => (reserve L : ℝ) * exp (b * τ)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (reserve L : ℝ) * exp (b * τ) < (reserve L : ℝ) + 1 := by
    exact ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show _ < (reserve L : ℝ) + 1 from by simp))
  obtain ⟨τ, hltτ, hτ, hτδ⟩ := (hlt.and (Ioc_mem_nhdsGT hδ)).exists
  obtain ⟨m₀, h⟩ := hc I b τ _ _ hb hτ (by positivity) hltτ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨T₀, h⟩ := h m hm
  refine ⟨max T₀ 1, fun T p hT hp => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.mp hT
  exact atScale (by positivity) hτ hH hα hτδ hαδ rfl (h T p hT₁ hp)
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.LongJets
section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
public theorem long_jets' : LongJets' := of_concentration concentration
public theorem long_jets : LongJets := long_jets'.weaken
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCriterion
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
public abbrev PosPoly (I : Type) (m : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (I × Fin m) R
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]
public def Elementary (s : Set R) (M : Matrix I I R) : Prop :=
  (∃ d : I → Rˣ, M = Matrix.diagonal (fun i => (d i : R)) ∧
    ∀ i, ((d i : Rˣ) : R) ∈ s ∧ (((d i)⁻¹ : Rˣ) : R) ∈ s) ∨
  (∃ (i j : I) (a : R), i ≠ j ∧ M = Matrix.transvection i j a ∧ a ∈ s)
public def SmallMatrix (S : Finset R) (b : ℝ) : Matrix I I R → Prop :=
  Elementary (cost k S b : Set R)
public def AdmitsPath (S : Finset R) {m : ℕ} (p D : ℕ) (H : ℝ) (len : ℕ)
    (u : I × Fin m → PosPoly I m R) (M : Matrix I I R) : Prop :=
  ∃ path : List (Module.End R (PosPoly I m R)),
    path.length ≤ len ∧
    (∀ t ∈ path, Move k S p D H t) ∧
    ∀ f, aeval u f = C (M.det ^ D) * path.prod f
public def moveCost (b : ℝ) : ℝ := b*b + 4*b
public def ImplicitWittTransition : Prop :=
  ∀ {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    {p m : ℕ} [Fact p.Prime]
    {k₀ R : Type} [Field k₀] [CommRing R] [CharP R p] [Algebra k₀ R]
    (S : Finset R) (b : ℝ) (_ : 1 ≤ b)
    (F : A → MvPolynomial J (W p (m + 1) k₀)) (_ : ∀ a, (F a).totalDegree ≤ b)
    (c : J → R) (_ : ∀ j, c j ∈ cost k₀ S b)
    (x y : I → J)
    (z : J → W p (m + 1) (PosPoly I m R))
    (_ : ∀ a, eval₂Hom (W.map (C.comp (algebraMap k₀ R))) z (F a) = 0)
    (_ : ∀ j, W.base (z j) = C (c j))
    (_ : ∀ i n, (z (x i)).slot n.succ = X (i, n))
    (B : J → I → R) (_ : ∀ j i, B j i ∈ cost k₀ S b)
    (L : J → A → R) (_ : ∀ j a, L j a ∈ cost k₀ S b)
    (_ : ∀ j t, (∑ a, L j a *
        eval₂Hom ((algebraMap k₀ R).comp W.base) c (pderiv t (F a))) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B j i else 0)
    (g : I → R) (_ : ∀ i, g i ∈ cost k₀ S b)
    (M : Matrix I I R) (_ : ∀ i j, M i j = g i * B (y i) j)
    (N : Matrix I I R) (_ : M*N = 1) (_ : ∀ i j, N i j ∈ cost k₀ S b)
    (ls : List (Matrix I I R)) (_ : ls.prod = M) (_ : ∀ G ∈ ls, SmallMatrix k₀ S b G)
    (D : ℕ),
    AdmitsPath k₀ S p D (moveCost b) (ls.length + 1)
      (fun (i, n) => C (g i ^ (p ^ (n.val + 1))) * (z (y i)).slot n.succ) M
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittDifferential
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}
omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩
section
variable [CharP R p]
private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]
private theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp
public def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)
theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    apply W.ext; intro k
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => if_pos hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]
end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt
public structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)
namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}
lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)
lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx
lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h
lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)
lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)
lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd
public def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [MvPolynomial.coeff_zero]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [MvPolynomial.coeff_add]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)
lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero
lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero
section
open AddMonoidAlgebra
private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero
private def rees : Subring (AddMonoidAlgebra R ℝ) where
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one
  add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))
variable {p s : ℕ} [Fact p.Prime]
private theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm
end
public structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)
lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)
variable {p s : ℕ} [Fact p.Prime]
open AddMonoidAlgebra in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)
private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i
variable [CharP R p]
public def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero
end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.UnipotentSubstitution
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}
public def costFil : EnergyFiltration R where
  has d x := x ∈ cost k S d
  zero := Submodule.zero_mem _
  weaken h le := cost_mono le h
  add := Submodule.add_mem _
  neg := Submodule.neg_mem _
  one := one_mem_cost le_rfl
  mul := mul_mem_cost
lemma exps_induction {P : (σ →₀ ℕ) → Prop} (e : σ →₀ ℕ)
    (zero : P 0) (step : ∀ e i, P e → P (e + Finsupp.single i 1)) : P e := by
  refine Finsupp.induction₂ e zero ?_
  intro i n e _ hn ih
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih' =>
    rw [Finsupp.single_add, ← add_assoc]
    exact step _ _ ih'
lemma monomial_succ (e : σ →₀ ℕ) (i : σ) :
    monomial (e + Finsupp.single i 1) (1 : R) = monomial e 1 * X i := by
  rw [X, monomial_mul, mul_one]
section
variable (w : σ → ℝ) (u : σ → MvPolynomial σ R)

lemma subst_monomial_cost (hu : ∀ i, ((EnergyFiltration.poly (costFil k S) w)).has (w i) (u i)) (e : σ →₀ ℕ) :
    ((EnergyFiltration.poly (costFil k S) w)).has (Finsupp.weight w e) (aeval (R := R) u (monomial e 1)) := by
  induction e using exps_induction with
  | zero => simpa using ((EnergyFiltration.poly (costFil k S) w)).one
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    exact ((EnergyFiltration.poly (costFil k S) w)).mul ih (by simpa [Finsupp.weight_apply] using hu i)
private lemma subst_diff (hu : ∀ i, ((EnergyFiltration.poly (costFil k S) w)).has (w i - 1) (u i - X i)) (e : σ →₀ ℕ) :
    ((EnergyFiltration.poly (costFil k S) w)).has (Finsupp.weight w e - 1) (aeval (R := R) u (monomial e 1) - monomial e 1) := by
  have hu' (i) : ((EnergyFiltration.poly (costFil k S) w)).has (w i) (u i) := by
    rw [← sub_add_cancel (u i) (X i)]
    exact ((EnergyFiltration.poly (costFil k S) w)).add (((EnergyFiltration.poly (costFil k S) w)).weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
  induction e using exps_induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, sub_self]
    exact ((EnergyFiltration.poly (costFil k S) w)).zero
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    have h := subst_monomial_cost k S w u hu' e
    rw [show Finsupp.weight w (Finsupp.single i 1) = w i by simp [Finsupp.weight_apply],
      ← sub_add_sub_cancel _ (aeval (R := R) u (monomial e 1) * (X i : MvPolynomial _ R)),
      ← mul_sub, ← sub_mul]
    exact ((EnergyFiltration.poly (costFil k S) w)).add (((EnergyFiltration.poly (costFil k S) w)).weaken (((EnergyFiltration.poly (costFil k S) w)).mul h (hu i)) (by linarith))
      (((EnergyFiltration.poly (costFil k S) w)).weaken (((EnergyFiltration.poly (costFil k S) w)).mul ih ((costFil k S).poly_X _ _)) (by linarith))
lemma subst_injective (hu : ∀ i, ((EnergyFiltration.poly (costFil k S) w)).has (w i - 1) (u i - X i)) :
    Function.Injective (aeval (R := R) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hn
  classical
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (Finsupp.weight w)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa))
  have h : (aeval u f - f).coeff m = 0 := by
    rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb := subst_diff k S w u hu e m
    change _ ∈ cost k S _ at hb
    rw [cost_eq_bot, Submodule.mem_bot] at hb
    swap
    · linarith [hmax e he]
    rw [show monomial e (f.coeff e) = f.coeff e • monomial e (1 : R) by
        rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, ← smul_sub, coeff_smul, hb, smul_zero]
  rw [hf, zero_sub, MvPolynomial.coeff_neg, neg_eq_zero] at h
  exact mem_support_iff.mp hm h
end
public def price (p : ℕ) (H : ℝ) (s : I × Fin m) : ℝ :=
  H * ((2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1))
lemma price_weight (p : ℕ) (H : ℝ) (e : Exps I m) :
    Finsupp.weight (price p H) e = H * shiftEn p e := by
  simp only [shiftEn, Finsupp.weight_apply, Finsupp.sum, price, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
private lemma dev_nn [Fintype I] (p : ℕ) (D : ℝ) (e : Exps I m) :
    0 ≤ dev p D e := Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma move_nonlinear [Fintype I] (D H : ℝ) (hH : 0 < H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i)) :
    Move k S p D H (aeval u).toLinearMap := by
  have hc (e f : Exps I m) : (aeval u (monomial e (1 : R))).coeff f ∈
      cost k S (H * (shiftEn p e - shiftEn p f)) := by
    let F := (costFil k S).poly (price (I := I) (m := m) p H)
    have hx (i) : F.has (price p H i) (u i) := by
      rw [← sub_add_cancel (u i) (X i)]
      exact F.add (F.weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
    have hb := subst_monomial_cost k S _ u hx e f
    rw [price_weight, price_weight, ← mul_sub] at hb
    exact hb
  refine ⟨subst_injective k S _ u hu, ?_, ?_⟩
  · intro e f hf
    by_contra! he
    have := hc e f
    rw [cost_eq_bot (mul_neg_of_pos_of_neg hH (by linarith)), Submodule.mem_bot] at this
    exact mem_support_iff.mp hf this
  · intro e f
    refine cost_mono ?_ (hc e f)
    gcongr; linarith [dev_nn p D e, dev_nn p D f]
variable (p) [Fact p.Prime] [CharP R p] [Fintype I]
public def mix (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (s : I × Fin m) : PosPoly I m R :=
  ∑ j, C (iterateFrobenius R p (s.2.val + 1) (M s.1 j)) * u (j, s.2)
lemma mix_mul (M N : Matrix I I R) (u : I × Fin m → PosPoly I m R) :
    mix p (M * N) u = mix p M (mix p N u) := by
  funext s
  simp only [mix, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
private lemma mix_aeval (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (f : PosPoly I m R) :
    aeval (mix p M u) f = aeval u (aeval (mix p M X) f) := by
  suffices aeval (R := R) (mix p M u) = (aeval u).comp (aeval (mix p M X)) by rw [this]; rfl
  ext s
  simp [mix]
open OAI.NumberTheory.ABC.Witt in
private lemma mix_energy (M : Matrix I I R) (e f : Exps I m)
    (hf : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support) :
    shiftEn p f ≤ shiftEn p e := by
  unfold shiftEn
  refine Deg.aeval (Deg.monomial le_rfl) ?_ _ hf
  intro s
  refine Deg.sum fun j _ => ?_
  simpa only [zero_add] using (Deg.mul (Deg.C le_rfl) (Deg.X le_rfl))
variable [DecidableEq I]
lemma mix_one (u : I × Fin m → PosPoly I m R) : mix p 1 u = u := by
  funext s; simp [mix, Matrix.one_apply]
private lemma mix_injective (M : Matrix I I R) (hd : IsUnit M.det) :
    Function.Injective (aeval (R := R) (mix (m := m) p M X)) := by
  suffices Function.LeftInverse (aeval (mix p M⁻¹ X)) (aeval (R := R) (mix (m := m) p M X))
    from this.injective
  intro f
  rw [← mix_aeval, ← mix_mul, Matrix.mul_nonsing_inv _ hd, mix_one]
  simp
private lemma move_shear (D H : ℝ) (hH : 0 ≤ H)
    (i j : I) (hij : i ≠ j) (x : R) (hx : x ∈ cost k S H) :
    Move k S p D H
      (aeval (mix (m := m) p (Matrix.transvection i j x) X)).toLinearMap := by
  let M := Matrix.transvection i j x
  refine ⟨mix_injective p M (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact isUnit_one),
    mix_energy p M, ?_⟩
  intro e f
  change (aeval (mix p M X) (monomial e (1 : R))).coeff f ∈ _
  by_cases hn : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support
  swap
  · rw [mem_support_iff, not_not] at hn
    rw [hn]; exact Submodule.zero_mem _
  let w (s : I × Fin m) := H * (if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0)
  have ww (g) : Finsupp.weight w g = H * rowWt p i g := by
    simp only [rowWt, w, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  let F := (costFil k S).poly w
  have hu (s) : F.has (w s) (mix p M X s) := by
    have hrep : mix p M X s =
        (X s : PosPoly I m R) +
        ∑ a, C (iterateFrobenius R p (s.2.val + 1)
          ((Matrix.single i j x : Matrix I I R) s.1 a)) * X (a, s.2) := by
      simp [mix, M, Matrix.transvection, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
    rw [hrep]
    refine F.add ((costFil k S).poly_X _ _) (F.sum fun a _ => ?_)
    rw [Matrix.single, Matrix.of_apply]
    split
    next he =>
      rw [iterateFrobenius_def]
      exact F.weaken
        (F.mul ((costFil k S).poly_C _ (pow_mem_cost hx _)) ((costFil k S).poly_X _ _))
        (by simp [w, ←he.1, ←he.2, Ne.symm hij, mul_comm])
    · rw [map_zero, map_zero, zero_mul]; exact F.zero
  have h := subst_monomial_cost k S w _ hu e f
  rw [ww, ww, ← mul_sub] at h
  have hd (g) : |rowWt p i g - D| ≤ dev p D (m := m) g :=
    Finset.single_le_sum (f := fun j => |rowWt p j g - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine cost_mono ?_ h
  exact mul_le_mul_of_nonneg_left (by
    linarith only [(abs_le.mp (hd e)).2, (abs_le.mp (hd f)).1, mix_energy p M e f hn]) hH
private def zrow (i : I) : Exps I m →+ ℤ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℤ) ^ (s.2.val + 1) else 0
omit [Fact p.Prime] [Fintype I] in
private lemma zrow_cast (i : I) (e : Exps I m) :
    (zrow p i e : ℝ) = rowWt p i e := by
  simp [zrow, rowWt, Finsupp.weight_apply, Finsupp.sum]
variable (d : I → Rˣ)
private lemma diag_monomial (e : Exps I m) :
    aeval (mix p (Matrix.diagonal (fun i => (d i : R))) X)
      (monomial e (1 : R)) = monomial e (((∏ i, d i ^ zrow p i e) : Rˣ) : R) := by
  induction e using exps_induction with
  | zero => simp
  | step e s ih =>
    have h : mix p (Matrix.diagonal (fun i => (d i : R))) X s =
        monomial (Finsupp.single s 1)
          (((∏ i, d i ^ zrow p i (Finsupp.single s 1)) : Rˣ) : R) := by
      suffices C (iterateFrobenius R p (s.2.val + 1) (d s.1)) * X s =
          monomial (Finsupp.single s 1) ((d s.1 ^ ((p : ℤ) ^ (s.2.val + 1)) : Rˣ) : R) by
        simpa [mix, Matrix.diagonal_apply, zrow, Finsupp.weight_apply, apply_ite]
      rw [iterateFrobenius_def, ← Int.natCast_pow, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [X, C_mul_monomial, mul_one]
    rw [monomial_succ, map_mul, ih, aeval_X, h, monomial_mul]
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [map_add, zpow_add]
private lemma path_diag (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ i, (d i : R) ∈ cost k S H ∧ ((d i)⁻¹ : Rˣ).val ∈ cost k S H) :
    AdmitsPath k S p D H 1
      (mix (m := m) p (Matrix.diagonal (fun i => (d i : R))) X)
      (Matrix.diagonal (fun i => (d i : R))) := by
  let M := Matrix.diagonal (fun i => (d i : R))
  let u := ∏ i, d i
  have he : M.det = (u : R) := by simp [M, u, Units.coe_prod]
  let v : R := ((u ^ D)⁻¹ : Rˣ).val
  let t : Module.End R (PosPoly I m R) := v • (aeval (mix p M X)).toLinearMap
  have htrep (f : PosPoly I m R) : aeval (mix p M X) f = C (M.det ^ D) * t f := by
    rw [he, ← smul_eq_C_mul]
    dsimp [t]
    rw [smul_smul, show (u : R) ^ D * v = 1 from Units.mul_inv (u ^ D), one_smul]
  refine ⟨[t], le_rfl, ?_, by simpa only [List.prod_singleton] using htrep⟩
  simp only [List.mem_singleton, forall_eq]
  have htmon (e : Exps I m) :
      t (monomial e 1) = monomial e (((∏ i, d i ^ (zrow p i e - D)) : Rˣ) : R) := by
    change v • aeval (mix p M X) (monomial e (1 : R)) = _
    rw [diag_monomial, ← map_smul, smul_eq_mul, mul_comm]
    simp only [v, u, zpow_sub, zpow_natCast, Finset.prod_mul_distrib, ← Finset.prod_pow,
      Finset.prod_inv_distrib, Units.val_mul]
  classical
  constructor
  · intro f g h
    exact mix_injective p M (by rw [he]; exact u.isUnit)
      (by rw [htrep f, h, ← htrep g])
  · intro e f hf
    rw [mem_support_iff, htmon, coeff_monomial] at hf
    split at hf
    · subst f; exact le_rfl
    · exact (hf rfl).elim
  · intro e f
    rw [htmon, coeff_monomial]
    split
    swap
    · exact Submodule.zero_mem _
    subst f
    have hz (i) (z : ℤ) :
        ((d i ^ z : Rˣ) : R) ∈ cost k S (H * |(z : ℝ)|) := by
      rw [mul_comm]
      cases z with
      | ofNat n => simpa using pow_mem_cost (hd i).1 n
      | negSucc n =>
        rw [show (Int.negSucc n : ℝ) = -((n+1 : ℕ) : ℝ) by simp, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        simpa [zpow_negSucc, ← inv_pow] using pow_mem_cost (hd i).2 (n+1)
    refine cost_mono (show H * dev p D e ≤ _ from ?_) ?_
    · rw [sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dev_nn p D e)) hH
    · rw [dev, Finset.mul_sum, Units.coe_prod]
      exact prod_mem_cost fun i _ => by
        simpa only [Int.cast_sub, Int.cast_natCast, zrow_cast]
          using hz i (zrow p i e - D)
private lemma path_comp (D : ℕ) (H : ℝ) (n l : ℕ) (M N : Matrix I I R)
    (u : I × Fin m → PosPoly I m R)
    (hM : AdmitsPath k S p D H n (mix (m := m) p M X) M)
    (hN : AdmitsPath k S p D H l u N) :
    AdmitsPath k S p D H (n+l) (mix p M u) (M*N) := by
  obtain ⟨q, hq, mq, eq⟩ := hM
  obtain ⟨r, hr, mr, er⟩ := hN
  refine ⟨r ++ q, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (mr _) (mq _)
  · intro f
    rw [mix_aeval, eq, map_mul, aeval_C, er, Matrix.det_mul, mul_pow, map_mul,
      List.prod_append, Module.End.mul_apply, mul_assoc]
    rfl
lemma path_of_unitriangular (D : ℕ) (b H : ℝ) (hH : 0 < H) (hb : b ≤ H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i))
    (ls : List (Matrix I I R)) (hl : ∀ G ∈ ls, SmallMatrix k S b G) :
    AdmitsPath k S p D H (ls.length+1) (mix p ls.prod u) ls.prod := by
  induction ls with
  | nil =>
    rw [List.prod_nil, mix_one]
    refine ⟨[(aeval u).toLinearMap], le_rfl, ?_, ?_⟩
    · simpa using move_nonlinear k S D H hH u hu
    · simp
  | cons G ls ih =>
    simp only [List.prod_cons, List.length_cons, mix_mul]
    rw [show ls.length + 1 + 1 = 1 + (ls.length + 1) by omega]
    simp only [List.forall_mem_cons] at hl
    refine path_comp k S p D H _ _ _ _ _ ?_ (ih hl.2)
    rcases hl.1 with ⟨d, rfl, hd⟩ | ⟨i, j, x, hij, rfl, hx⟩
    · exact path_diag k S p d D H hH.le fun i =>
        ⟨cost_mono hb (hd i).1, cost_mono hb (hd i).2⟩
    · refine ⟨[(aeval (mix p (Matrix.transvection i j x) X)).toLinearMap], le_rfl, ?_, ?_⟩
      · simpa using move_shear k S p D H hH.le i j hij x (cost_mono hb hx)
      · simp [Matrix.det_transvection_of_ne _ _ hij]
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.SlotEnergy
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt WittDifferential
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}
private def capped (j : ℕ) (M : ℝ) (hM : 0 ≤ M) (hj : 0 < j) : EnergyFiltration.Allowance where
  val i := M * ((2 * i - (if i = j then 2 else 1) : ℕ) : ℝ)
  nn := by positivity
  mono := by
    intro a b h
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega
  supadd a b := by
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega
public def shiftRate (j : ℕ) : ℝ := ((2 * j - 1 : ℕ) : ℝ)
theorem slot_residual [Fintype σ] [CharP R p] (H : EnergyFiltration R)
    (φ : A →+* W p s R) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (f : MvPolynomial σ A) (D : ℝ) (hd : f.totalDegree ≤ D)
    (j : Fin s) (hj : 0 < j.val) (M b : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (x : σ → W p s R)
    (hx : ∀ i k, k < j → H.has ((b + M * shiftRate k.val) * p ^ k.val) ((x i).slot k)) :
    H.has ((D*b + M * (shiftRate j.val - 1)) * p ^ j.val)
      ((eval₂Hom φ x f).slot j -
        ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j) := by
  rw [← symbol_cut φ j hj x f]
  let a := capped j.val M hM hj
  have hx' (i) : (H.witt a).has b (cut j (x i)) := by
    intro k
    change H.has ((b + M * ((2 * k.val - (if k.val = j.val then 2 else 1) : ℕ) : ℝ)) * _)
      (if _ then _ else _)
    split
    next he =>
      rw [if_neg (by omega)]; exact H.zero
    next =>
      split
      next hkj => exact hx i k hkj
      · exact H.zero
  have hc' (c) : (H.witt a).has 0 (φ c) := by
    intro i; exact H.weaken (hc _ _) (by have := a.nonneg i.val; positivity)
  have hr : shiftRate j.val - 1 = ((2*j.val - 2 : ℕ) : ℝ) := by
    unfold shiftRate
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show 2*j.val-1 = 2*j.val-2+1 by omega))
  rw [hr, show M * ((2*j.val - 2 : ℕ) : ℝ) = a.val j.val by simp [a, capped]]
  exact (H.witt a).eval₂_of_degree φ hc' hb hx' hd j
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCoordinates
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt
private lemma combine
    {I J A R P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] (φ : R →+* P) (j : J)
    (x : I → J) (z : J → P)
    (B : I → R) (L : A → R) (d : A → J → R)
    (h : ∀ t, (∑ a, L a * d a t) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B i else 0) :
    z j - ∑ i, φ (B i) * z (x i) =
      ∑ a, φ (L a) * ∑ t, φ (d a t) * z t := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, h]
  simp_rw [map_sub, map_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite]
variable {I J A R P C₀ : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] [CommRing C₀] {p m : ℕ} [Fact p.Prime]
    [CharP P p]
section
private lemma residuals
    (H : EnergyFiltration P)
    (φ : C₀ →+* W p (m+1) P) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (b : ℝ) (hb : 1 ≤ b)
    (F : A → MvPolynomial J C₀) (hd : ∀ a, (F a).totalDegree ≤ b)
    (x : I → J) (z : J → W p (m+1) P) (he : ∀ a, eval₂Hom φ z (F a) = 0)
    (hz : ∀ j, H.has b (W.base (z j)))
    (hx : ∀ i (n : Fin m),
      H.has (price p (moveCost b) (i, n)) ((z (x i)).slot n.succ))
    (B : J → I → P) (hB : ∀ j i, H.has b (B j i))
    (L : J → A → P) (hL : ∀ j a, H.has b (L j a))
    (heq : ∀ j t, (∑ a, L j a * W.base (eval₂Hom φ z (pderiv t (F a)))) =
      (if t = j then (1 : P) else 0) - ∑ i, if t = x i then B j i else 0) :
    ∀ (l : Fin (m+1)),
      let q := (p : ℝ) ^ l.val
      let w := moveCost b * shiftRate l.val
      let Fr := iterateFrobenius P p l.val
      (∀ j, H.has ((b+w)*q) ((z j).slot l)) ∧
      (0 < l.val → ∀ j, H.has ((w - 3*b)*q)
        ((z j).slot l - ∑ i, Fr (B j i) * (z (x i)).slot l)) := by
  have hb0 : 0 ≤ b := by linarith
  have hmc : 0 ≤ moveCost b := by unfold moveCost; positivity
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro q w Fr
    by_cases h : l = 0
    · subst l
      simpa [q, w, shiftRate, W.base_apply] using hz
    have hl : 0 < l.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
    let sym (j) := ∑ i, Fr (B j i) * (z (x i)).slot l
    have err (j) : H.has ((w - 3*b)*q) ((z j).slot l - sym j) := by
      unfold sym
      rw [combine Fr j x (fun t => (z t).slot l) (B j) (L j)
        (fun a t => W.base (eval₂Hom φ z (pderiv t (F a)))) (heq j)]
      refine H.sum fun a _ => ?_
      have r := slot_residual H φ hc (F a) b (hd a) l hl (moveCost b) b hmc hb0 z
        (fun i n hn => (ih n hn).1 i)
      rw [he, W.slot_zero, zero_sub] at r
      have r' := H.neg r
      rw [neg_neg] at r'
      refine H.weaken (H.mul (H.pow (hL j a) (p ^ l.val)) r') ?_
      dsimp [w, q, moveCost]
      push_cast
      exact le_of_eq (by ring)
    refine ⟨fun j => ?_, fun _ => err⟩
    rw [← sub_add_cancel ((z j).slot l) (sym j)]
    refine H.add (H.weaken (err j) ?_) (H.sum fun i _ => ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by unfold q; positivity)
    · obtain ⟨n, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
      refine H.weaken (H.mul (H.pow (hB j i) (p ^ n.succ.val)) (hx i n)) ?_
      have sh : shiftRate (n.val + 1) = 2*(n.val : ℝ)+1 := by
        unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val + 1 by omega)
      dsimp [w, q, price]
      rw [sh]
      push_cast
      exact le_of_eq (by ring)
end
section
variable {k : Type} [Field k] [Algebra k R] [CharP R p]
private lemma undo [DecidableEq I] (S : Finset R) (b : ℝ) (hb : 1 ≤ b) (D : ℕ)
    (M : Matrix I I R) (ls : List (Matrix I I R))
    (hls : ls.prod = M) (hl : ∀ G ∈ ls, SmallMatrix k S b G)
    (N : Matrix I I R) (inv : M*N = 1) (hN : ∀ i j, N i j ∈ cost k S b)
    (v : I × Fin m → PosPoly I m R)
    (herr : ∀ i n, ((costFil k S).poly (price p (moveCost b))).has
      (price p (moveCost b) (i, n) - 2*b*(p : ℝ)^(n.val+1))
      (v (i, n) - mix p M X (i, n))) :
    AdmitsPath k S p D (moveCost b) (ls.length+1) v M := by
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  have err (s : I × Fin m) :
      H.has (price p (moveCost b) s - 1) (mix p N v s - X s) := by
    have xm : mix p N (mix p M X) s = X s := by
      rw [← mix_mul, mul_eq_one_comm.mp inv, mix_one]
    rw [← xm]
    rw [mix, mix, ← Finset.sum_sub_distrib]
    refine H.sum fun j _ => ?_
    rw [← mul_sub]
    refine H.weaken (H.mul
      ((costFil k S).poly_C _ (pow_mem_cost (hN s.1 j) (p ^ (s.2.val+1))))
      (herr j s.2)) ?_
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have h : 1 ≤ b * (p : ℝ)^(s.2.val+1) :=
      one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hp)
    dsimp [price]
    push_cast
    linarith only [h]
  have mc : b ≤ moveCost b := by unfold moveCost; nlinarith
  have path := path_of_unitriangular k S p D b (moveCost b) (by linarith) mc
    (mix p N v) err ls hl
  rw [hls, ← mix_mul, inv, mix_one] at path
  exact path
end
end OAI.NumberTheory.Vojta.Geometry.Jacobian
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count OAI.NumberTheory.ABC.Witt
public theorem implicitWittTransition : ImplicitWittTransition := by
  intro I J A _ _ _ _ _ p m _ k R _ _ _ _
    S b hb F hd c hc x y z he hz hx B hB L hL hid g hg M hM N hmn hN ls hls hl D
  let P := PosPoly I m R
  let H := (costFil k S).poly (price (I := I) (m := m) p (moveCost b))
  let ι : R →+* P := C
  let φ : W p (m+1) k →+* W p (m+1) P := W.map (ι.comp (algebraMap k R))
  let evalBase := eval₂Hom ((algebraMap k R).comp W.base) c
    (σ := J) (R := W p (m+1) k)
  have heval (f) : W.base (eval₂Hom φ z f) = ι (evalBase f) := by
    suffices W.base.comp (eval₂Hom φ z) = ι.comp evalBase from DFunLike.congr_fun this f
    apply MvPolynomial.ringHom_ext
    · intro; simp [evalBase, φ, W.base_apply]
    · intro; simp [evalBase, hz]; rfl
  have step := residuals H φ
    (fun _ _ => (costFil k S).poly_C _ (algebraMap_mem_cost le_rfl _))
    b hb F hd x z he
    (fun j => by rw [hz]; exact (costFil k S).poly_C _ (hc j))
    (fun i n => by rw [hx]; exact (costFil k S).poly_X _ _)
    (fun j i => ι (B j i)) (fun j i => (costFil k S).poly_C _ (hB j i))
    (fun j a => ι (L j a)) (fun j a => (costFil k S).poly_C _ (hL j a))
    (fun j t => by
      simp only [heval, ← map_mul, ← map_sum]
      dsimp only [evalBase]
      rw [hid]; simp [apply_ite])
  refine undo S b hb D M ls hls hl N hmn hN _ ?_
  intro i n
  have e := (step n.succ).2 (Nat.zero_lt_succ _) (y i)
  simp only [hx] at e
  have emix : mix p M X (i, n) =
      ι (g i ^ (p ^ (n.val+1))) *
        ∑ j, iterateFrobenius P p n.succ.val (ι (B (y i) j)) * X (j, n) := by
    simp only [mix, hM, map_mul, mul_assoc]
    refine Eq.trans ?_ (Finset.mul_sum ..).symm
    simp [iterateFrobenius_def, ι]
  rw [emix]
  change H.has _ (ι (g i ^ (p ^ (n.val+1))) * _ - ι _ * _)
  rw [← mul_sub]
  refine H.weaken (H.mul ((costFil k S).poly_C _ (pow_mem_cost (hg i) (p ^ (n.val+1)))) e) ?_
  have sh : shiftRate (n.val+1) = 2*(n.val : ℝ)+1 := by
    unfold shiftRate; exact_mod_cast (show 2*(n.val+1)-1 = 2*n.val+1 by omega)
  simp only [price, Fin.val_succ, sh, Nat.cast_pow]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.JacobianPolynomial
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.ABC.Witt
variable {I : Type} [Fintype I] [DecidableEq I]
public def ChartRep (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
    (δ : ℝ) (D : ℕ) {m p : ℕ} [Fact p.Prime]
    (F : WP I (m + 1) (ZMod p)) : Prop :=
  ∃ f : WP (I ⊕ I) (m + 1) (ZMod p),
    (∀ i j, (Sum.inl i, j) ∈ f.vars → j = 0) ∧
    Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * D) f ∧
    (∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * D) f) ∧
    ∀ (R : Type) [CommRing R] [CharP R p] [Algebra (ZMod p) R]
      (x y : I → W p (m + 1) R),
      IsUnit (W.base (MvPolynomial.aeval x Z)) →
      (∀ i, MvPolynomial.aeval x (N i) = MvPolynomial.aeval x Z * y i) →
      (W.base (MvPolynomial.aeval x Z)) ^ (2 * Fintype.card I * D) *
        waeval (Sum.elim x y) f =
      (W.base (MvPolynomial.aeval x (clearedJacobian Z N))) ^ D *
        waeval x F
public def HasChartPoly {A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (δ : ℝ) (m D p : ℕ) [Fact p.Prime] : Prop :=
  ∃ F : WP I (m + 1) (ZMod p), F ≠ 0 ∧ Deg (wt p) (((Fintype.card I : ℝ) + 1) * D) F ∧
    ∀ a, ChartRep Z (N a) δ D F
public def RationalCertificate : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m ≥ M, ∃ T₀ : ℕ, 0 < T₀ ∧
      ∀ T : ℕ, T₀ ∣ T → 0 < T →
      ∀ᶠ p : ℕ in Filter.atTop, ∀ _ : Fact p.Prime, HasChartPoly Z N δ m (T * p ^ m) p
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.ElementaryMatrices
section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
variable {I K T R : Type} [Fintype I] [DecidableEq I] [Field K] [CommRing T] [CommRing R]
private lemma map_transvection (φ : T →+* R) (i j : I) (a : T) :
    φ.mapMatrix (Matrix.transvection i j a) = Matrix.transvection i j (φ a) := by
  rw [Matrix.transvection, Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply,
    Matrix.map_single]
public lemma Elementary.map (φ : T →+* R) {s : Set T} (s' : Set R)
    (h : ∀ x ∈ s, φ x ∈ s') {G : Matrix I I T} (hG : Elementary s G) :
    Elementary s' (φ.mapMatrix G) := by
  rcases hG with ⟨d, rfl, hd⟩ | ⟨i, j, x, hne, rfl, hx⟩
  · exact Or.inl ⟨fun i => Units.map φ.toMonoidHom (d i), Matrix.diagonal_map (map_zero φ),
      fun i => ⟨h _ (hd i).1, h _ (hd i).2⟩⟩
  · exact Or.inr ⟨i, j, φ x, hne, map_transvection .., h _ hx⟩
public theorem factor_spread (M : Matrix I I K) (h : M.det ≠ 0) :
    ∃ (S : Finset K) (l : ℕ), ∀ {T : Type} [CommRing T]
      (ι : T →+* K) (_ : Function.Injective ι) (s : Set T) (_ : ↑S ⊆ ι '' s),
      ∃ ls : List (Matrix I I T), ls.length = l ∧ ι.mapMatrix ls.prod = M ∧
        ∀ G ∈ ls, Elementary s G := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M h
  · intro d hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    refine ⟨Finset.univ.image d ∪ Finset.univ.image (fun i => (d i)⁻¹), 1, ?_⟩
    intro T _ ι hι s hs
    choose x hx ex using fun i => show d i ∈ ι '' s from hs (by simp)
    choose y hy ey using fun i => show (d i)⁻¹ ∈ ι '' s from hs (by simp)
    have eq i : x i * y i = 1 := hι (by
      rw [map_mul, ex, ey, map_one, mul_inv_cancel₀ (hd i (Finset.mem_univ _))])
    refine ⟨[Matrix.diagonal x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ι)]
      simp only [ex]
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inl ⟨fun i => Units.mkOfMulEqOne _ _ (eq i), rfl, fun i => ⟨hx i, hy i⟩⟩
  · intro t
    refine ⟨{t.c}, 1, ?_⟩
    intro T _ ι _ s hs
    obtain ⟨x, hx, e⟩ := hs (Finset.mem_singleton_self _)
    refine ⟨[Matrix.transvection t.i t.j x], rfl, ?_, ?_⟩
    · rw [List.prod_singleton, map_transvection, e]; rfl
    · simp only [List.mem_singleton, forall_eq]
      exact Or.inr ⟨_, _, _, t.hij, rfl, hx⟩
  · intro A B _ _ ihA ihB
    obtain ⟨SA, lA, ha⟩ := ihA
    obtain ⟨SB, lB, hb⟩ := ihB
    refine ⟨SA ∪ SB, lA + lB, ?_⟩
    intro T _ ι hι s hs
    rw [Finset.coe_union, Set.union_subset_iff] at hs
    obtain ⟨as, la, ea, ha⟩ := ha ι hι s hs.1
    obtain ⟨bs, lb, eb, hb⟩ := hb ι hι s hs.2
    exact ⟨as ++ bs, by rw [List.length_append, la, lb],
      by rw [List.prod_append, map_mul, ea, eb],
      fun _ h' => (List.mem_append.mp h').elim (ha _) (hb _)⟩
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.ChartModels
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]
section chart
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
public def jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    Matrix I I R :=
  Matrix.of fun i j => (q ^ 2) * f (Z * pderiv j (N i) - N i * pderiv j Z)
public lemma det_jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    (jac Z N f q).det = q ^ (2 * Fintype.card I) * f (clearedJacobian Z N) := by
  rw [clearedJacobian, f.map_det, pow_mul, ← Matrix.det_smul]
  congr 1
omit [Fintype I] [DecidableEq I] in
private lemma map_jac {T R : Type} [CommRing T] [CommRing R]
    (f : MvPolynomial I ℤ →+* T) (q : T) (φ : T →+* R) :
    (jac Z N f q).map φ = jac Z N (φ.comp f) (φ q) := by
  ext
  simp [jac]
public def GoodChart
    (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (f : MvPolynomial I ℤ →+* R) (G : Finset R) (b : ℝ) (l : ℕ) : Prop :=
  ∃ q : R, f Z * q = 1 ∧ q ∈ cost k G b ∧
    (∀ i, f (X i) ∈ cost k G b) ∧
    (∀ i, f (N i) * q ∈ cost k G b) ∧
    (∀ i j, jac Z N f q i j ∈ cost k G b) ∧
    (∃ B, jac Z N f q * B = 1 ∧ ∀ i j, B i j ∈ cost k G b) ∧
    ∃ ls : List (Matrix I I R), ls.length = l ∧ ls.prod = jac Z N f q ∧
      ∀ A ∈ ls, SmallMatrix k G b A
private lemma goodChart_spread {K : Type} [Field K] (u : MvPolynomial I ℤ →+* K)
    (hZ : u Z ≠ 0) (hJ : u (clearedJacobian Z N) ≠ 0) :
    ∃ (S : Finset K) (l : ℕ),
    ∀ {T k R : Type} [CommRing T] [Field k] [CommRing R] [Algebra k R]
      (ι : T →+* K) (_ : Function.Injective ι) (t : MvPolynomial I ℤ →+* T)
      (_ : ι.comp t = u) (φ : T →+* R) (G : Finset R) (b : ℝ)
      (_ : ∀ a ∈ S, ∃ r, ι r = a ∧ φ r ∈ cost k G b),
      GoodChart Z N k (φ.comp t) G b l := by
  classical
  let q := (u Z)⁻¹
  let M := jac Z N u q
  have hd : M.det ≠ 0 := by
    rw [det_jac]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hZ)) hJ
  obtain ⟨S, l, h⟩ := factor_spread M hd
  let entry (A : Matrix I I K) := Finset.univ.image fun i : I × I => A i.1 i.2
  have ment (A : Matrix I I K) i j : A i j ∈ entry A :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  let S' := insert q (S ∪ entry M ∪ entry M⁻¹ ∪
    Finset.univ.image (fun i => u (X i)) ∪ Finset.univ.image (fun i => u (N i) * q))
  refine ⟨S', l, ?_⟩
  intro T k R _ _ _ _ ι hι t ht φ G b lifts
  obtain ⟨r, hr, hr'⟩ := lifts q (by simp [S'])
  have mem (a : T) (ha : ι a ∈ S') : φ a ∈ cost k G b := by
    obtain ⟨a', h', h''⟩ := lifts _ ha
    rwa [← hι h']
  have htu (P) : ι (t P) = u P := DFunLike.congr_fun ht P
  have hM : (jac Z N t r).map ι = M := by rw [map_jac, ht, hr]
  refine ⟨φ r, ?_, hr', ?_, ?_, ?_⟩
  · have : t Z * r = 1 := hι (by rw [map_mul, htu, hr, mul_inv_cancel₀ hZ, map_one])
    rw [RingHom.comp_apply, ← map_mul, this, map_one]
  · exact fun i => mem _ (by rw [htu]; simp [S'])
  · intro i
    rw [RingHom.comp_apply, ← map_mul]
    apply mem
    rw [map_mul, htu, hr]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  rw [← map_jac]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply mem
    change (jac Z N t r).map ι i j ∈ S'
    rw [hM]
    simp [S', ment]
  · choose c hc hc' using fun i j => lifts (M⁻¹ i j) (by simp [S', ment])
    have hic : (Matrix.of c).map ι = M⁻¹ := Matrix.ext hc
    have : jac Z N t r * Matrix.of c = 1 :=
      Matrix.map_injective hι (by
        beta_reduce
        rw [Matrix.map_mul, hM, hic, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
        simp)
    exact ⟨(Matrix.of c).map φ, by rw [← Matrix.map_mul, this]; simp, hc'⟩
  · let s := {x | φ x ∈ cost k G b}
    have inc : ↑S ⊆ ι '' s := by
      intro a ha
      change a ∈ S at ha
      obtain ⟨x, hxa, hxc⟩ := lifts a (by simp [S', ha])
      exact ⟨x, hxc, hxa⟩
    obtain ⟨as, la, ea, ha⟩ := h ι hι s inc
    rw [Matrix.map_injective hι (hM.trans ea.symm)]
    refine ⟨as.map φ.mapMatrix, by rw [List.length_map, la], (map_list_prod _ _).symm, ?_⟩
    intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    exact (ha B hB).map φ _ (fun _ => id)
end chart
section clearing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
public def Clears (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ q : R, q ≠ 0 ∧ ∀ a ∈ cost k G t,
    ∃ P, u P = q * a ∧ (P.totalDegree : ℝ) ≤ d * t
omit [Fintype I] [DecidableEq I] in
open scoped Pointwise in
private lemma clears_of_gens [NoZeroDivisors R] (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) (q : R) (hq : q ≠ 0)
    (h : ∀ a ∈ insert 1 (G : Set R), ∃ P, u P = q * a ∧ P.totalDegree ≤ d) :
    Clears u G d := by
  have prod (n : ℕ) (a) (ha : a ∈ (insert 1 (G : Set R)) ^ n) :
      ∃ P, u P = q ^ n * a ∧ P.totalDegree ≤ d * n := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, Set.mem_one] at ha
      exact ⟨1, by simp [ha], by simp⟩
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      obtain ⟨P, hu, hd⟩ := ih x hx
      obtain ⟨P', hu', hd'⟩ := h y hy
      refine ⟨P * P', ?_, ?_⟩
      · rw [map_mul, hu, hu', mul_mul_mul_comm, pow_succ]
      · rw [Nat.mul_succ]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  intro t ht
  refine ⟨q ^ ⌊t⌋₊, pow_ne_zero _ hq, ?_⟩
  have le : cost k G t ≤
      ((restrictTotalDegree I k (d * ⌊t⌋₊)).map u.toLinearMap).comap
        (LinearMap.mulLeft k (q ^ ⌊t⌋₊)) := by
    rw [cost_eq_pow ht, Submodule.span_pow, Submodule.span_le]
    rintro a ha
    obtain ⟨P, hu, hd⟩ := prod _ a ha
    exact ⟨P, (mem_restrictTotalDegree ..).mpr hd, hu⟩
  intro a ha
  obtain ⟨P, hd, hu⟩ := le ha
  replace hd := (mem_restrictTotalDegree I (d * ⌊t⌋₊) P).mp hd
  exact ⟨P, hu, (Nat.cast_le.mpr hd).trans
    (by rw [Nat.cast_mul]; gcongr; exact Nat.floor_le ht)⟩
end clearing
open Filter
omit [Fintype I] [DecidableEq I] in
private lemma survives (P : MvPolynomial I ℤ) (h : P ≠ 0) :
    ∀ᶠ p : ℕ in atTop, map (Int.castRingHom (ZMod p)) P ≠ 0 := by
  have : ∃ e, P.coeff e ≠ 0 := by
    by_contra! hn
    exact h (MvPolynomial.ext _ _ (by simp [hn]))
  obtain ⟨e, he⟩ := this
  filter_upwards [eventually_gt_atTop (P.coeff e).natAbs] with p hp heq
  replace heq := congrArg (fun P => P.coeff e) heq
  rw [coeff_map, MvPolynomial.coeff_zero, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
  exact hp.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero heq he)
public def integral {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (u : MvPolynomial I k →ₐ[k] R) : MvPolynomial I ℤ →+* R :=
  u.toRingHom.comp (map (Int.castRingHom k))
public lemma map_totalDegree_le {σ R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)
private def Model {K : Type} [Field K] (v : MvPolynomial I ℤ →+* K) (S : Finset K)
    {k R : Type} [Field k] [Field R] [Algebra k R] (u : MvPolynomial I k →ₐ[k] R) (G : Finset R)
    : Prop :=
  ∃ (T : Type) (_ : CommRing T) (t : MvPolynomial I ℤ →+* T)
    (ι : T →+* K) (φ : T →+* R),
    Function.Injective ι ∧ ι.comp t = v ∧ φ.comp t = integral u ∧
    ∀ a ∈ S, ∃ r, ι r = a ∧ φ r ∈ G
open scoped nonZeroDivisors
omit [Fintype I] [DecidableEq I] in
private lemma models (K : Type) [Field K] [Algebra (MvPolynomial I ℤ) K]
    [IsFractionRing (MvPolynomial I ℤ) K] (S : Finset K) :
    ∃ d : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
      (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
      ∃ G : Finset R, G.card ≤ S.card ∧ Clears u G d ∧ Model (algebraMap _ K) S u G := by
  classical
  obtain ⟨⟨P, hP⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (MvPolynomial I ℤ)⁰ (fun a : S => (a : K))
  let v := algebraMap (MvPolynomial I ℤ) K
  simp only [Algebra.smul_def] at h
  choose Q hQ using show ∀ a : S, ∃ Q, v Q = v P * a from h
  refine ⟨max P.totalDegree (Finset.univ.sup fun a => (Q a).totalDegree), ?_⟩
  have hp0 := nonZeroDivisors.ne_zero hP
  filter_upwards [survives P hp0] with p hp
  intro _ R _ _ u hu
  let f := integral u
  have hfp : f P ≠ 0 := (map_ne_zero_iff _ hu).mpr hp
  let g (a : S) := f (Q a) / f P
  refine ⟨Finset.univ.image g, Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · apply clears_of_gens _ _ _ _ hfp
    rintro _ (rfl | ha)
    · exact ⟨_, (mul_one _).symm, (map_totalDegree_le _ _).trans (le_max_left ..)⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_, (mul_div_cancel₀ _ hfp).symm,
      (map_totalDegree_le _ _).trans
        ((Finset.le_sup (f := fun a => (Q a).totalDegree) (Finset.mem_univ a)).trans
          (le_max_right ..))⟩
  have hv : Function.Injective v := IsFractionRing.injective ..
  have hvp := (map_ne_zero_iff v hv).mpr hp0
  let T := Localization.Away P
  let t := algebraMap (MvPolynomial I ℤ) T
  let ι : T →+* K := IsLocalization.Away.lift P (isUnit_iff_ne_zero.mpr hvp)
  let φ : T →+* R := IsLocalization.Away.lift P (isUnit_iff_ne_zero.mpr hfp)
  have hi A : ι (t A) = v A := IsLocalization.Away.lift_eq ..
  have hf A : φ (t A) = f A := IsLocalization.Away.lift_eq ..
  refine ⟨T, inferInstance, t, ι, φ, ?_, DFunLike.ext _ _ hi, DFunLike.ext _ _ hf, ?_⟩
  · apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers P)
    intro A hA
    change ι (t A) = 0 at hA
    rw [hi, ← map_zero v] at hA
    rw [hv hA, map_zero]
  intro a ha
  let r := IsLocalization.Away.invSelf P * t (Q ⟨a, ha⟩)
  have hr : t P * r = t (Q ⟨a, ha⟩) := by
    dsimp only [r, t]
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  refine ⟨r, mul_left_cancel₀ hvp ?_, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩⟩
  · conv_lhs => rw [← hi P, ← map_mul, hr, hi]
    exact hQ ⟨a, ha⟩
  · dsimp only [g]
    rw [div_eq_iff hfp, mul_comm]
    rw [← hf, ← hf P, ← map_mul, hr]
public lemma goodCharts {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)
    (hZ : Z ≠ 0) (hJ : ∀ a, clearedJacobian Z (N a) ≠ 0) (b : ℝ) (hb : 1 ≤ b) :
    ∃ (d C : ℕ) (l : A → ℕ),
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [Field R] [Algebra (ZMod p) R]
        (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (_ : Function.Injective u),
        ∃ G : Finset R, G.card ≤ C ∧ Clears u G d ∧
          ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a) := by
  classical
  let K := FractionRing (MvPolynomial I ℤ)
  let v := algebraMap (MvPolynomial I ℤ) K
  have hv P : v P ≠ 0 ↔ P ≠ 0 := map_ne_zero_iff v (IsFractionRing.injective ..)
  choose S l hs using fun a => goodChart_spread Z (N a) v ((hv _).mpr hZ) ((hv _).mpr (hJ a))
  obtain ⟨d, hd⟩ := models (I := I) K (Finset.univ.biUnion S)
  refine ⟨d, (Finset.univ.biUnion S).card, l, ?_⟩
  filter_upwards [hd] with p hp
  intro _ R _ _ u hu
  obtain ⟨G, hG, hc, T, _, t, ι, φ, hi, hv, hf, lifts⟩ := hp R u hu
  refine ⟨G, hG, hc, ?_⟩
  intro a
  rw [← hf]
  apply hs a ι hi t hv
  intro x hx
  obtain ⟨r, hr, hr'⟩ := lifts x (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩)
  exact ⟨r, hr, cost_mono hb (gen_mem_cost hr')⟩
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.UniversalIdentity
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {I : Type} {p m : ℕ} [Fact p.Prime]
variable {R S : Type} [CommRing R] [CommRing S]
private lemma int_eval
    (x : I → R) (φ : R →+* S) (f : MvPolynomial I ℤ →+* S)
    (h : ∀ i, φ (x i) = f (X i)) (P : MvPolynomial I ℤ) :
    φ (aeval x P) = f P := by
  have : φ.toIntAlgHom.comp (aeval x) = f.toIntAlgHom :=
    MvPolynomial.algHom_ext (fun i => by rw [AlgHom.comp_apply, aeval_X]; exact h i)
  exact DFunLike.congr_fun this P
private lemma map_waeval [Algebra (ZMod p) R] [Algebra (ZMod p) S]
    (x : I → W p (m+1) R) (x' : I → W p (m+1) S)
    (φ : R →+* S) (h : ∀ i, W.map φ (x i) = x' i)
    (P : WP I (m+1) (ZMod p)) :
    φ (waeval x P) = waeval x' P := by
  let f : R →ₐ[ZMod p] S := ⟨φ, DFunLike.congr_fun (Subsingleton.elim
    (φ.comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) S))⟩
  have : f.comp (waeval x) = waeval x' := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, n⟩
    rw [AlgHom.comp_apply, waeval, aeval_X, waeval, aeval_X]
    change φ ((x i).slot n) = _
    rw [← W.slot_map, h]
  exact DFunLike.congr_fun this P
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)
public def OnGraph (x y : I → W p (m+1) R) : Prop :=
  IsUnit (W.base (aeval x Z)) ∧ ∀ i, aeval x (N i) = aeval x Z * y i
public def diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    (x y : I → W p (m+1) R) : R :=
  W.base (aeval x Z) ^ (2 * Fintype.card I * D) * waeval (Sum.elim x y) G -
    W.base (aeval x (clearedJacobian Z N)) ^ D * waeval x F
private lemma map_diff [Fintype I] [DecidableEq I] [Algebra (ZMod p) R]
    [Algebra (ZMod p) S] [CharP S p]
    (φ : R →+* S) (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
    {x y : I → W p (m+1) R} (h : OnGraph Z N x y)
    {x' y' : I → W p (m+1) S} (h' : OnGraph Z N x' y')
    (hx : ∀ i, W.map φ (x i) = x' i) :
    φ (diff Z N D F G x y) = diff Z N D F G x' y' := by
  have hh (P : MvPolynomial I ℤ) : W.map φ (aeval x P) = aeval x' P :=
    int_eval x (W.map φ) (aeval x').toRingHom (by simpa using hx) P
  have hy i : W.map φ (y i) = y' i := by
    apply ((W.isUnit_iff _).mpr h'.1).mul_right_inj.mp
    rw [← h'.2, ← hh, ← map_mul, ← h.2, hh]
  have hh' (P : MvPolynomial I ℤ) :
      φ (W.base (aeval x P)) = W.base (aeval x' P) := by
    rw [← hh]
    rfl
  unfold diff
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hh', hh',
    map_waeval _ _ _ hx, map_waeval _ (Sum.elim x' y')]
  exact fun j => by cases j with
    | inl i => exact hx i
    | inr i => exact hy i
section symbolic
variable [Algebra (ZMod p) R] (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
public def symbolic (m : ℕ) (i : I) : W p (m+1) (PosPoly I m R) :=
  W.mk (Fin.cases (C (u (X i))) (fun n => X (i, n)))
public lemma symbolic_base (i : I) :
    W.base (symbolic u m i) = C (u (X i)) := rfl
public lemma symbolic_slot (i : I) (n : Fin m) :
    (symbolic u m i).slot n.succ = X (i, n) := rfl
private lemma integral_X (i : I) : integral u (X i) = u (X i) := by simp [integral]
public lemma symbolic_base_eval (m : ℕ) (P : MvPolynomial I ℤ) :
    W.base (aeval (symbolic u m) P) = C (integral u P) :=
  int_eval _ W.base (C.comp (integral u)) (by simp [symbolic_base, integral_X]) P
public lemma symbolic_graph [CharP R p] (h : IsUnit (integral u Z)) (m : ℕ) :
    ∃ y, OnGraph Z N (symbolic u m) y := by
  have h' : IsUnit (W.base (aeval (symbolic u m) Z)) := by
    rw [symbolic_base_eval]
    exact h.map C
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp ((W.isUnit_iff _).mpr h')
  exact ⟨fun i => a * aeval (symbolic u m) (N i), h',
    fun i => by rw [← mul_assoc, ha, one_mul]⟩
private lemma symbolic_ext (φ : PosPoly I m R →+* S) (x : I → W p (m+1) S)
    (hb : ∀ i, φ (C (u (X i))) = W.base (x i))
    (hn : ∀ i n, φ (X (i, n)) = (x i).slot n.succ) (i : I) :
    W.map φ (symbolic u m i) = x i :=
  W.ext (Fin.cases (hb i) (hn i))
variable [Fintype I] [DecidableEq I] [Algebra (ZMod p) S]
  (D : ℕ) (F : WP I (m+1) (ZMod p)) (G : WP (I ⊕ I) (m+1) (ZMod p))
  {y : I → W p (m+1) (PosPoly I m R)}
  (hy : OnGraph Z N (symbolic u m) y)
include hy
private lemma diff_descend [CharP R p] (v : MvPolynomial I (ZMod p) →ₐ[ZMod p] S)
    {ys : I → W p (m+1) (PosPoly I m S)} (hs : OnGraph Z N (symbolic v m) ys)
    (φ : S →+* R) (hi : Function.Injective φ) (h : ∀ P, φ (v P) = u P)
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G (symbolic v m) ys = 0 := by
  apply map_injective φ hi
  rw [map_zero, map_diff Z N _ D F G hs hy, h0]
  apply symbolic_ext
  · simp [h, symbolic_base]
  · simp [symbolic_slot]
private lemma diff_specialize [CharP S p]
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (φ : R →+* S) (h : ∀ i, φ (u (X i)) = W.base (x' i))
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let ψ : PosPoly I m R →+* S := eval₂Hom φ (fun j => (x' j.1).slot j.2.succ)
  rw [← map_diff Z N ψ D F G hy hs, h0, map_zero]
  exact symbolic_ext _ _ _ (by simpa [ψ]) (by simp [ψ])
public lemma diff_universal [CharP S p] [CharP R p] [Nontrivial R]
    (hu : Function.Injective u) (hzu : IsUnit (integral u Z))
    {x' y' : I → W p (m+1) S} (hs : OnGraph Z N x' y')
    (h0 : diff Z N D F G (symbolic u m) y = 0) :
    diff Z N D F G x' y' = 0 := by
  let w : MvPolynomial I (ZMod p) →ₐ[ZMod p] S := aeval (fun i => W.base (x' i))
  have hw : W.base (aeval x' Z) = integral w Z :=
    int_eval _ _ _ (by simp [integral_X, w]) _
  have hzw : IsUnit (integral w Z) := hw ▸ hs.1
  let z := map (Int.castRingHom (ZMod p)) Z
  let T := Localization.Away z
  let v := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) T
  have hzv : IsUnit (integral v Z) := IsLocalization.Away.algebraMap_isUnit z
  let ι : T →+* R := IsLocalization.Away.lift z (g := u.toRingHom) hzu
  let φ : T →+* S := IsLocalization.Away.lift z (g := w.toRingHom) hzw
  have hi P : ι (v P) = u P := IsLocalization.Away.lift_eq ..
  have hf P : φ (v P) = w P := IsLocalization.Away.lift_eq ..
  have inj : Function.Injective ι := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers z)
    intro P hP
    change ι (v P) = 0 at hP
    rw [hi, ← map_zero u] at hP
    rw [hu hP, map_zero]
  have : Nontrivial T := ι.domain_nontrivial
  have : CharP T p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) T) p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨yT, hT⟩ := symbolic_graph Z N v hzv m
  apply diff_specialize Z N v D F G hT hs φ (by simp [hf, w])
  exact diff_descend Z N u D F G hy v hT ι inj hi h0
end symbolic
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
private lemma int_eval_map (φ : S →+* R) (c : I → R) (P : MvPolynomial I ℤ) :
    eval₂Hom φ c (map (Int.castRingHom S) P) = aeval c P := by
  change eval₂ φ c _ = eval₂ (algebraMap ℤ R) c P
  rw [eval₂_map, Subsingleton.elim (φ.comp _) (algebraMap ℤ R)]
public def equations (i : I) : MvPolynomial (I ⊕ I) ℤ :=
  rename Sum.inl Z * X (Sum.inr i) - rename Sum.inl (N i)
variable [DecidableEq I]
private def clift (f : MvPolynomial I ℤ →+* R) (q : R) : I ⊕ I → R :=
  Sum.elim (fun i => f (X i)) (fun i => f (N i) * q)
private def Blift (M : Matrix I I R) : I ⊕ I → I → R :=
  Sum.elim (fun i j => if j = i then 1 else 0) (fun i => M i)
private def Llift (q : R) : I ⊕ I → I → R :=
  Sum.elim (fun _ _ => 0) (fun i j => if j = i then q else 0)
variable [Fintype I]
private lemma jacobian (f : MvPolynomial I ℤ →+* R) (q : R) (hq : f Z * q = 1)
    (j t : I ⊕ I) :
    (∑ a, Llift q j a * aeval (clift N f q) (pderiv t (equations Z N a))) =
      (if t = j then (1 : R) else 0) -
        ∑ i, if t = Sum.inl i then Blift (jac Z N f q) j i else 0 := by
  rcases j with j|j
  · cases t <;> simp [Blift, Llift]
  have he (P) : aeval (clift N f q) (rename Sum.inl P) = f P := by
    rw [aeval_rename]
    exact int_eval _ (RingHom.id _) f (fun _ => rfl) P
  have hc i : clift N f q (Sum.inr i) = f (N i) * q := rfl
  simp only [Llift, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [equations, map_sub, pderiv_mul, pderiv_X, Pi.single_apply]
  rcases t with i|i
  · rw [pderiv_rename Sum.inl_injective, pderiv_rename Sum.inl_injective]
    simp [Blift, jac, he, hc]
    linear_combination q * f (pderiv i (N j)) * hq
  · have he' (P : MvPolynomial I ℤ) :
        pderiv (Sum.inr i) (rename Sum.inl P) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      simpa using vars_rename _ _ h
    rw [he', he']
    by_cases e : i = j
    · simp [e, he, mul_comm q, hq]
    · simp [e, Ne.symm e]
public def positive (y : I → W p (m+1) S) (j : I × Fin m) : S :=
  (y j.1).slot j.2.succ
variable [CharP R p] [Algebra (ZMod p) R]
public lemma path (h : ImplicitWittTransition)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (G : Finset R) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a, (equations Z N a).totalDegree ≤ b) (l : ℕ)
    (hg : GoodChart Z N (ZMod p) (integral u) G b l)
    (m D : ℕ) :
    ∃ ls : List (Module.End R (PosPoly I m R)), ls.length ≤ l + 1 ∧
      (∀ t ∈ ls, Move (ZMod p) G p D (moveCost b) t) ∧ IsUnit (integral u Z) ∧
      ∃ y, OnGraph Z N (symbolic u m) y ∧
        ∀ g, C (integral u Z) ^ (2 * Fintype.card I * D) * aeval (positive y) g =
          C (integral u (clearedJacobian Z N)) ^ D * ls.prod g := by
  let f := integral u
  obtain ⟨q, hq, hqc, hx, hY, hM, ⟨B, hm, hB⟩, ls, hl, hp, hs⟩ := hg
  have hz : IsUnit (integral u Z) := isUnit_iff_exists_inv.mpr ⟨q, hq⟩
  obtain ⟨y, hy⟩ := symbolic_graph Z N u hz m
  let M := jac Z N f q
  let F (a) := map (Int.castRingHom (W p (m+1) (ZMod p))) (equations Z N a)
  let z := Sum.elim (symbolic u m) y
  have hu : positive y = fun (i, n) => C ((1 : R) ^ (p ^ (n.val + 1))) *
      (z (Sum.inr i)).slot n.succ := by
    funext ⟨i, n⟩
    simp [positive, z]
  have one : (1 : R) ∈ cost (ZMod p) G b := one_mem_cost (zero_le_one.trans hb)
  have H : AdmitsPath (ZMod p) G p D (moveCost b) (l+1) (positive y) M := by
    rw [hu, ← hl]
    refine h G b hb F ?_ (clift N f q) ?_ Sum.inl Sum.inr z ?_ ?_
      (fun i n => symbolic_slot u i n)
      (Blift M) ?_ (Llift q) ?_ ?_ (fun _ => 1) (fun _ => one)
      M (fun i j => (one_mul _).symm) B hm hB ls hp hs D
    · exact fun i => (Nat.cast_le.mpr (map_totalDegree_le _ _)).trans (hd i)
    · rintro (i|i)
      · exact hx i
      · exact hY i
    · intro i
      dsimp only [F]
      rw [int_eval_map, equations, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.mpr (hy.2 i).symm
    · rintro (i|i)
      · rw [clift, Sum.elim_inl]
        dsimp only [f]
        rw [integral_X]
        rfl
      · change W.base (y i) = C (integral u (N i) * q)
        have hh := congrArg W.base (hy.2 i)
        rw [map_mul, symbolic_base_eval, symbolic_base_eval] at hh
        rw [map_mul, hh, mul_right_comm, ← map_mul, hq, map_one, one_mul]
    · rintro (i|i) j
      · rw [Blift, Sum.elim_inl]
        split
        · exact one
        · exact Submodule.zero_mem _
      · exact hM _ _
    · rintro (i|i) j
      · exact Submodule.zero_mem _
      · rw [Llift, Sum.elim_inr]
        split
        · exact hqc
        · exact Submodule.zero_mem _
    · intro j t
      simp only [F, pderiv_map, int_eval_map]
      exact jacobian Z N f q hq j t
  obtain ⟨path, hlen, moves, eval⟩ := H
  refine ⟨path, hlen, moves, hz, y, hy, ?_⟩
  have eq : (integral u Z) ^ (2 * Fintype.card I) * M.det = integral u (clearedJacobian Z N) := by
    dsimp only [M, f]
    rw [det_jac, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]
  intro g
  rw [eval, ← mul_assoc, ← map_pow, ← map_mul, pow_mul _ _ D, ← mul_pow, eq, map_pow]
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.RationalChart
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Transition
variable {I : Type} [Fintype I] {m p : ℕ}
private lemma decompose_weight (v : I → ℝ) (e : Exps I m) :
    Finsupp.weight (fun j => v j.1 * (p : ℝ) ^ (j.2.val + 1)) e =
    ∑ i, v i * rowWt p i e := by
  classical
  simp only [rowWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp [mul_ite, mul_left_comm]
variable [Fact p.Prime] {R : Type} [Field R] [Algebra (ZMod p) R]
  {G : Finset R} {D ε : ℝ}
private lemma present
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (d : ℕ) (q : R)
    (hq : ∀ a ∈ cost (ZMod p) G (ε * D), ∃ P, u P = q * a ∧
      (P.totalDegree : ℝ) ≤ d * (ε * D))
    (g : PosPoly I m R) (hg : Typical (ZMod p) G p D ε g)
    {J : Type} (x y : I → J) (z : J → W p (m+1) (PosPoly I m R))
    (hz : ∀ i, W.base (z (x i)) = C (u (X i))) :
    ∃ F : WP J (m+1) (ZMod p),
      (∀ k ∈ F.vars, k.2 = 0 ∨ k.1 ∈ Set.range y) ∧
      waeval z F = C q * aeval (positive (z ∘ y)) g ∧
      ∀ (v : J → ℝ) (_ : ∀ j, 0 ≤ v j) (c : ℝ) (_ : 0 ≤ c) (_ : ∀ i, v (x i) ≤ c),
        Deg (scaledWt p v) (c * (d * (ε * D)) +
          (∑ i, v (y i)) * ((1 + ε) * D)) F := by
  choose P hP hd using fun e => hq _ (hg.coeff_mem e)
  let xb (i) : J × Fin (m+1) := (x i, 0)
  let yp (j : I × Fin m) : J × Fin (m+1) := (y j.1, j.2.succ)
  refine ⟨∑ e ∈ g.support, rename xb (P e) * rename yp (monomial e 1), ?_, ?_, ?_⟩
  · classical
    intro k hk
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hk)
    rcases Finset.mem_union.mp (vars_mul _ _ he) with h|h
    · obtain ⟨_, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inl rfl
    · obtain ⟨j, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inr ⟨j.1, rfl⟩
  · conv_rhs => rw [g.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    have base : (waeval z).comp (rename xb) =
        (IsScalarTower.toAlgHom (ZMod p) R (PosPoly I m R)).comp u :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, rename_X, waeval, aeval_X]
        exact hz i
    have he : waeval z (rename xb (P e)) = C (u (P e)) :=
      DFunLike.congr_fun base (P e)
    rw [map_mul, he, hP, map_mul, waeval, aeval_rename, aeval_monomial, aeval_monomial,
      map_one, one_mul, mul_assoc]
    rfl
  · intro v hv c hc hx
    apply Deg.sum
    intro e he
    apply Deg.mul
    · exact (((Deg.total _).mono (hd e)).scaled hc).rename
        (by simpa [xb, scaledWt, wt] using hx)
    · let w (j : I × Fin m) := v (y j.1) * (p : ℝ) ^ (j.2.val + 1)
      refine (Deg.monomial (w := w) ?_).rename (fun _ => le_refl _)
      rw [show Finsupp.weight w e = _ from decompose_weight (v ∘ y) e, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hv _)
      linarith [(abs_le.mp (hg.wt e he i)).2]
private lemma certificate [DecidableEq I] {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a i, (equations Z (N a) i).totalDegree ≤ b)
    (d D : ℕ) (δ : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ δ) (hε₂ : d * ε ≤ δ)
    (hε₃ : ((d : ℝ) + Fintype.card I) * ε ≤ 1)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (hu : Function.Injective u)
    (l : A → ℕ) (hclear : Clears u G d)
    (hcharts : ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a))
    (L : ℕ) (hL : G.card ≤ L) (hA : Fintype.card A ≤ L) (hl : ∀ a, l a + 1 ≤ L)
    (hi : ImplicitWittTransition) (hc : AtScale I m p D L (moveCost b) ε) :
    HasChartPoly Z N δ m D p := by
  have : CharP R p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) R) p (Fact.out (p := p.Prime)).ne_zero
  choose ls len moves hzu y hy twist using fun a =>
    Transition.path Z (N a) hi u G b hb (hd a) (l a) (hcharts a) m D
  obtain ⟨f, hf, htyp, charts⟩ := hc _ G hL hA ls (fun a => (len a).trans (hl a)) moves
  obtain ⟨q, hq, clear⟩ := hclear (ε * D) (by positivity)
  obtain ⟨F, _, evalF, degF⟩ := present u d q clear f htyp id id
    (symbolic u m) (symbolic_base u)
  have hx : positive (symbolic u m ∘ id) = X :=
    funext fun ⟨i, n⟩ => symbolic_slot u i n
  rw [hx, aeval_X_left_apply] at evalF
  refine ⟨F, ?_, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at evalF
    exact (mul_ne_zero (C_ne_zero.mpr hq) hf) evalF.symm
  · have hw : wt p = scaledWt p (fun _ : I => 1) (s := m+1) := by
      funext; simp [scaledWt]
    rw [hw]
    apply (degF _ (fun _ => zero_le_one) 1 zero_le_one (fun _ => le_rfl)).mono
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hε₃ (Nat.cast_nonneg (α := ℝ) D)]
  intro a
  obtain ⟨g, hg, hgf⟩ := charts a
  obtain ⟨F', varsF', evalF', degF'⟩ := present u d q clear g hg Sum.inl Sum.inr
    (Sum.elim (symbolic u m) (y a)) (symbolic_base u)
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · intro i j h
    simpa using varsF' _ h
  · refine (degF' _ ?_ 1 zero_le_one (fun _ => le_rfl)).mono ?_
    · rintro (_|_)
      · exact zero_le_one
      · exact le_rfl
    · simpa [← mul_assoc] using
        (mul_le_mul_of_nonneg_right hε₂ (Nat.cast_nonneg (α := ℝ) D))
  · intro i
    refine (degF' _ ?_ 0 le_rfl ?_).mono ?_
    · intro; split <;> norm_num
    · simp
    · simpa using (mul_le_mul_of_nonneg_right (add_le_add_right hε₁ 1)
        (Nat.cast_nonneg (α := ℝ) D))
  · intro S _ _ _ xs ys hxs hys
    refine sub_eq_zero.mp (diff_universal Z (N a) u D F F' (hy a) hu (hzu a)
      (show OnGraph Z (N a) xs ys from ⟨hxs, hys⟩) ?_)
    rw [Transition.diff, symbolic_base_eval, symbolic_base_eval, evalF, evalF']
    have : Sum.elim (symbolic u m) (y a) ∘ Sum.inr = y a := rfl
    rw [this, mul_left_comm _ (C q), twist a g, hgf,
      mul_left_comm (C q), sub_self]
public theorem rationalCertificate (hi : ImplicitWittTransition) (hc : LongJets) :
    RationalCertificate := by
  intro I A _ _ _ _ Z N hZ hJ δ hδ M
  let deg (j : A × I) := (equations Z (N j.1) j.2).totalDegree
  let b := ((Finset.univ.sup deg : ℕ) : ℝ) + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd a i : (equations Z (N a) i).totalDegree ≤ b :=
    (Nat.cast_le.mpr (Finset.le_sup (f := deg) (Finset.mem_univ (a, i)))).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨d, C, l, hgood⟩ := goodCharts Z N hZ hJ b hb
  let L := max (max C (Fintype.card A)) (Finset.univ.sup l + 1)
  have hl a : l a + 1 ≤ L :=
    (Nat.succ_le_succ (Finset.le_sup (f := l) (Finset.mem_univ a))).trans (le_max_right ..)
  let ε := min δ 1 / ((d : ℝ) + Fintype.card I + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hbound (t : ℝ) (ht : t ≤ (d : ℝ) + Fintype.card I + 1) : t * ε ≤ min δ 1 := by
    refine (mul_le_mul_of_nonneg_right ht hε.le).trans ?_
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hm : 0 ≤ moveCost b := by
    have : 0 ≤ b := zero_le_one.trans hb
    unfold moveCost; positivity
  obtain ⟨m₀, h⟩ := hc I L (moveCost b) hm ε hε
  let m := max M m₀
  obtain ⟨T₀, hscale⟩ := h m (le_max_right ..)
  refine ⟨m, le_max_left .., T₀ + 1, Nat.succ_pos _, ?_⟩
  intro T div hT
  filter_upwards [hgood] with p hp
  intro inst
  have hcount : AtScale I m p ((T * p ^ m : ℕ) : ℝ) L (moveCost b) ε := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hscale T p (Nat.le_of_succ_le (Nat.le_of_dvd hT div)) inst.out.pos
  let R := FractionRing (MvPolynomial I (ZMod p))
  let u := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) R
  have hu : Function.Injective u := IsFractionRing.injective _ _
  obtain ⟨G, hG, clear, charts⟩ := hp R u hu
  refine certificate Z N b hb hd d _ δ hε ?_ ?_ ?_ u hu l clear charts L
    (hG.trans (le_max_of_le_left (le_max_left ..)))
    (le_max_of_le_left (le_max_right ..)) hl hi hcount
  · simpa using (hbound 1 (by linarith)).trans (min_le_left ..)
  · exact (hbound _ (by linarith)).trans (min_le_left ..)
  · exact (hbound _ (by linarith)).trans (min_le_right ..)
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionCriterion
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial
variable {σ α : Type}
public def charge [Fintype σ] (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (x : σ → ℤ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval x (q a) : ℚ)) + Gauge.arch v (∑ i, c a i * log (x i))
variable {m p : ℕ} [Fact p.Prime]
public def Reps [DecidableEq σ] (pts : Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ)
    (D : ℕ) (δ : ℝ) (Ψ : WP σ (m+1) (ZMod p)) : Prop :=
  ∀ a, ∃ R : WP σ (m+1) (ZMod p),
    (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c a i * D) R) ∧
    ∀ x ∈ pts, Jet (fun i => (x i : W p (m+1) (ZMod p))) (δ * D)
      (aeval (fun i => X (i, 0)) (q a) ^ D * R) Ψ
public def ArithmeticObstruction : Prop :=
  ∀ {σ α τ : Type} [Fintype σ] [DecidableEq σ] [Fintype α] [Nontrivial α] [Fintype τ]
    (pr : τ → σ) (_ : Function.Injective pr)
    (pts : ℕ → Set (σ → ℤ)) (q : α → MvPolynomial σ ℤ) (c : α → σ → ℝ),
    (∀ a i, 0 ≤ c a i) →
    ∀ (m : ℕ) (δ B : ℝ), 10^6 ≤ m+1 → 0 < δ → 0 < B →
    (∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
        Reps (pts p) q c D δ (rename (Prod.map pr id) Ψ)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧ ∃ H₀ : ℝ,
      ∀ H ≥ H₀, ∀ x : σ → ℤ, (∀ᶠ p in atTop, p.Prime → x ∈ pts p) →
        (∀ i, |(x i : ℝ)| ≤ exp H) → eval (x ∘ pr) g ≠ 0 →
        (∀ a, eval x (q a) ≠ 0) →
        ∀ a : Place ℚ → α, -ε * H ≤ Gauge.mean fun v => charge q c x (a v) v
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.DigitScales
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
public structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a
namespace Plan
variable {σ α : Type} (g : Plan σ α)
public def price (z : σ → ℤ) (r : ℝ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval z (g.q a) : ℚ)) + Gauge.arch v (r * g.K a)
public structure Point (u k h : ℝ) (z : σ → ℤ) (r : ℝ) : Prop where
  floor : 1 ≤ u * h
  small : ∀ i, |(z i : ℝ)| ≤ exp (2 * h / k)
  nn : 0 ≤ r
  width : r ≤ h
  bound : ∀ i, |(z i : ℝ)| + 1 ≤ exp r
  width_deg : ∀ a, r * (g.q a).totalDegree ≤ h
  width_budget : ∀ a, r * g.K a ≤ h
  q_ne : ∀ a, eval z (g.q a) ≠ 0
  q_bound : ∀ a, ‖translate z (g.q a)‖ ≤ exp h
  saved : ∃ a : Place ℚ → α,
    (Gauge.mean fun v => g.price z r (a v) v) ≤ -(50 * u) * h
public def Covered (s : ℕ) [NeZero s] (E u : ℝ) (pts : Set (σ → ℤ)) : Prop :=
  ∀ sel : Finset (σ → ℤ), (sel : Set (σ → ℤ)) ⊆ pts →
    ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ (s - 1)
      let zw (z : σ → ℤ) (i : σ) : W p s (ZMod p) := z i
      ∃ Ψ : WP σ s (ZMod p),
        (∀ z ∈ sel, ¬ Low (wt p) (u * D) (shift (zw z) Ψ)) ∧
        ∀ a, ∃ R : WP σ s (ZMod p),
          Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
          ∀ z ∈ sel, Jet (zw z) (2 * u * D)
            (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ
end Plan
public def Obstruction : Prop :=
  ∀ {α : Type} [Fintype α] [Nontrivial α]
    (s : ℕ) [NeZero s] (E u : ℝ), 10^6 ≤ s → 0 ≤ E → 0 < u → u ≤ 1/100 →
    ∀ᶠ k : ℝ in atTop,
      ∀ {σ : Type} [Fintype σ] [Nonempty σ] (g : Plan σ α) (pts : Set (σ → ℤ)),
        g.Covered s E u pts → ∀ᶠ h : ℝ in atTop, ∀ z ∈ pts, ∀ r, ¬ g.Point u k h z r
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction
variable {σ α : Type}
public def J (u : ℝ) (T : ℕ) : ℕ := ⌊2 * u * T⌋₊
namespace Plan
variable (g : Plan σ α)
public def L (T j : ℕ) (a : α) : ℕ := ⌈g.K a * T + 2 * j * (g.q a).totalDegree⌉₊ + j
public abbrev Row (T j : ℕ) := (a : α) × Mon σ (g.L T j a)
public def S [DecidableEq α] (T j : ℕ) (z : σ → ℤ) (a : α) : Matrix (g.Row T j) (Mon σ j) ℤ :=
  Matrix.of fun b m => if b.1 = a then
    coeff m.val (translate z (g.q a ^ (T - 2*j) * monomial b.2.val 1)) else 0
end Plan
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
private abbrev scale (h : ℝ) : RingSeminorm (MvPolynomial σ ℤ) :=
  l1 (SeminormedRing.toRingSeminorm ℤ) (fun _ => NNReal.mk (exp (-h)) (exp_pos _).le)
private theorem scale_le_norm {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ) :
    scale h P ≤ ‖P‖ := by
  rw [norm_eq_l1, ← mul_one (l1 _ 1 P)]
  refine l1_le_of_radiusWeight_le _ fun d _ => ?_
  rw [radiusWeight_const]
  exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))
private theorem after_shrink {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ)
    (hp : constantCoeff P ≠ 0) (hbig : ‖P‖ ≤ exp h) :
    scale h P ≤ 2 * ‖constantCoeff P‖ := by
  classical
  have h0 : 0 ∈ P.support := mem_support_iff.mpr hp
  have hb : 1 ≤ ‖constantCoeff P‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (Int.one_le_abs hp)
  rw [two_mul, scale, l1_apply, ← Finset.add_sum_erase _ _ h0, radiusWeight_zero, mul_one]
  refine add_le_add le_rfl (le_trans ?_ hb)
  calc
    _ ≤ ∑ d ∈ P.support.erase 0, ‖coeff d P‖ * exp (-h) := by
      refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg (coeff d P))
      rw [radiusWeight_const]
      exact pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))
        (mt d.degree_eq_zero_iff.mp (Finset.mem_erase.mp hd).1)
    _ ≤ ‖P‖ * exp (-h) := by
      rw [← Finset.sum_mul, norm_eq_sum]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity))
        (exp_pos _).le
    _ ≤ exp h * exp (-h) := by gcongr
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
private theorem scale_coeff_le {h : ℝ} (hh : 0 ≤ h) {B : ℝ} {j : ℕ} (m : Mon σ j)
    {P : MvPolynomial σ ℤ} (hP : scale h P ≤ exp B) :
    ‖coeff m.val P‖ ≤ exp (B + j * h) := by
  have h1 := le_trans (coeff_weight_le_l1 _ _ m.val P) hP
  rw [radiusWeight_const, NNReal.coe_mk, ← exp_nat_mul] at h1
  refine (mul_le_mul_iff_left₀ (exp_pos _)).mp (h1.trans ?_)
  rw [← exp_add]
  apply exp_le_exp.mpr
  linear_combination h * ((Nat.cast_le (α := ℝ)).mpr m.le)
theorem norm_translate_le {r : ℝ} (hr : 0 ≤ r) {z : σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r) (P : MvPolynomial σ ℤ) :
    ‖translate z P‖ ≤ ‖P‖ * exp (P.totalDegree * r) := by
  rw [exp_nat_mul]
  have hb (i : σ) : ‖C (z i) + X i‖ ≤ exp r := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  exact norm_bind₁_le_pow (one_le_exp hr) hb P
namespace Plan.Point
variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt
theorem h_nn : 0 ≤ h := pt.nn.trans pt.width
theorem log_le (a : α) : log (eval z (g.q a)) ≤ h := by
  rw [← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate, constantCoeff_eq]
  have hn := pt.q_ne a
  rw [← constantCoeff_translate, constantCoeff_eq] at hn
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr
    ((norm_coeff_le ..).trans (pt.q_bound a))
private theorem scale_power (b : ℕ) (hb : b ≠ 0) (a : α) :
    scale h ((translate z (g.q a)) ^ b) ≤ exp (b * (1 + log (eval z (g.q a)))) := by
  rw [exp_nat_mul]
  refine (map_pow_le_pow _ _ hb).trans (pow_le_pow_left₀ (apply_nonneg ..) ?_ b)
  have hn := pt.q_ne a
  rw [← constantCoeff_translate] at hn
  refine (after_shrink pt.h_nn _ hn (pt.q_bound a)).trans ?_
  rw [exp_add, ← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate,
    Real.exp_log (norm_pos_iff.mpr hn)]
  gcongr
  exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
private theorem scale_monomial {d : ℕ} (i : Mon σ d) :
    scale h (translate z (monomial i.val 1)) ≤ exp (d * r) := by
  refine (scale_le_norm pt.h_nn _).trans ((norm_translate_le pt.nn pt.bound _).trans ?_)
  rw [norm_monomial, norm_one, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((totalDegree_monomial_le ..).trans i.le)) pt.nn)
private theorem arch_book {T j : ℕ} (hj : 1 ≤ j) (hjT : (j : ℝ) ≤ 2 * u * T)
    (a : α) :
    let t := log (eval z (g.q a))
    ((T : ℝ) - 2*j) * (1+t) + g.L T j a * r + j*h ≤
      ((T : ℝ) - 3*j) * (t + r * g.K a) + 19*u*T*h := by
  intro t
  have hh := pt.h_nn
  have hr := pt.nn
  have hw := pt.width
  have hK := g.K_nn a
  have hj' : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have ht : t ≤ h := pt.log_le a
  unfold L
  rw [Nat.cast_add]
  let B := g.K a * T + 2 * j * (g.q a).totalDegree
  have hB : 0 ≤ B := by unfold B; positivity
  have hceil := (Nat.ceil_lt_add_one hB).le
  unfold B at hceil
  linear_combination
    r * hceil + (j : ℝ) * ht + 3 * (j : ℝ) * pt.width_budget a + 2 * (j : ℝ) * pt.width_deg a +
    hw + h * hj' + (j : ℝ) * hw +
    9 * h * hjT + (T : ℝ) * pt.floor +
    (2 * (Nat.cast_nonneg (α := ℝ) j))
private theorem norm_S [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    ‖g.S T j z a b m‖ ≤ exp (((T : ℝ) - 3*j) *
      (log (eval z (g.q a)) + r * g.K a) + 19*u*T*h) := by
  rcases b with ⟨a', i⟩
  rw [S, Matrix.of_apply]
  by_cases h' : a' = a
  swap
  · rw [if_neg (by exact h'), norm_zero]
    exact (exp_pos _).le
  subst a'
  rw [if_pos rfl]
  refine le_trans ?_ (exp_le_exp.mpr (pt.arch_book hj hjT a))
  apply scale_coeff_le pt.h_nn m
  rw [map_mul, map_pow, Real.exp_add,
    show (T : ℝ) - 2*j = ((T - 2*j : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
  exact (map_mul_le_mul _ _ _).trans
    (mul_le_mul (pt.scale_power _ (by omega) a) (pt.scale_monomial i)
      (apply_nonneg ..) (exp_pos _).le)
omit pt in
private theorem dvd_S [DecidableEq α] (g : Plan σ α) (T j : ℕ) (z : σ → ℤ)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    eval z (g.q a) ^ (T - 3*j) ∣ g.S T j z a b m := by
  rw [S, Matrix.of_apply]
  split
  · rw [map_mul, map_pow]
    rw [show T - 3*j = T - 2*j - j by omega]
    simpa only [Finset.prod_singleton, constantCoeff_translate] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit) (fun _ => translate z (g.q a))
        (fun _ => T - 2*j) (translate z (monomial b.2.val 1)) m.val m.le
  · exact dvd_zero _
omit pt in
private theorem inf_int (v : Place ℚ) (hv : v.IsInf) (x : ℤ) : v.abv (x : ℚ) = ‖x‖ := by
  cases v with
  | inf w => exact w.map_intCast _
  | fin v => exact (Place.not_isInf_fin _ hv).elim
private theorem cost [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (v : Place ℚ) (b : g.Row T j) (m : Mon σ j) :
    v.abv (g.S T j z a b m : ℚ) ≤ exp (((T : ℝ) - 3*j) * g.price z r a v +
      Gauge.arch v (19*u*T*h)) := by
  by_cases hv : v.IsInf
  · rw [price, inf_int v hv, Gauge.arch_eq (v := v) hv, Gauge.arch_eq (v := v) hv,
      inf_int v hv, Int.norm_eq_abs (eval z _), Real.log_abs]
    exact pt.norm_S hj hjT hjt a b m
  rw [price, Gauge.arch_eq_zero (v := v) hv, Gauge.arch_eq_zero (v := v) hv, add_zero, add_zero,
    show (T : ℝ) - 3*j = ((T - 3*j : ℕ) : ℝ) by rw [Nat.cast_sub hjt]; push_cast; rfl,
    Real.exp_nat_mul]
  obtain ⟨d, hd⟩ := dvd_S g T j z a b m
  rw [hd, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _)
    ((v.isNonarchimedean hv).apply_intCast_le_one)).trans
    (pow_le_pow_left₀ (v.abv.nonneg _) (Real.le_exp_log _) _)
end Plan.Point
theorem light_select [Finite α] {f : α → Place ℚ → ℝ}
    (hf : ∀ a, Gauge.Light (f a)) (a : Place ℚ → α) :
    Gauge.Light (fun v => f (a v) v) := by
  have h (a) : (Function.support (f a)).Finite := hf a
  change (Function.support (fun v => f (a v) v)).Finite
  exact (Set.finite_iUnion h).subset (fun v hv => Set.mem_iUnion.mpr ⟨a v, hv⟩)
theorem J_le {u : ℝ} (hu : 0 ≤ u) (T : ℕ) : (J u T : ℝ) ≤ 2*u*T :=
  Nat.floor_le (by positivity)
theorem three_J_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    (3 : ℝ) * J u T ≤ T/2 := by
  linear_combination
    3 * J_le hu T + 6 * (T : ℝ) * hu' + 44/100 * (Nat.cast_nonneg (α := ℝ) T)
theorem three_J_le_nat {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    3 * J u T ≤ T := by
  exact_mod_cast (three_J_le hu hu' T).trans (half_le_self (by positivity))
namespace Plan
theorem light_price [Finite α] (g : Plan σ α) (z : σ → ℤ)
    (r : ℝ) (a : Place ℚ → α) :
    Gauge.Light (fun v => g.price z r (a v) v) :=
  light_select (f := g.price z r) (fun _ =>
    ((Gauge.hasMean_log _).add (Gauge.hasMean_arch _)).light) a
namespace Point
variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt
theorem upper [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T)
    (a : α) (v : Place ℚ) (b : g.Row T (J u T)) (m : Mon σ (J u T)) :
    v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (Gauge.arch v (3*(T*h))) := by
  by_cases hv : v.IsInf
  · rw [inf_int v hv, Gauge.arch_eq (v := v) hv]
    refine (pt.norm_S hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) a b m).trans
      (exp_le_exp.mpr ?_)
    have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
      (by exact_mod_cast three_J_le_nat hu.le hu' T)
    have hh := pt.h_nn
    have hu'' : u ≤ 1/19 := by linarith only [hu']
    linear_combination
      ((T : ℝ)-3*(J u T : ℝ)) * pt.log_le a +
      ((T : ℝ)-3*(J u T : ℝ)) * pt.width_budget a +
      (19 * (T : ℝ) * h) * hu'' +
      6 * h * (Nat.cast_nonneg (α := ℝ) (J u T))
  rw [Gauge.arch_eq_zero (v := v) hv, exp_zero]
  exact (v.isNonarchimedean hv).apply_intCast_le_one
theorem saving [Finite α] [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T) :
    ∃ f : Place ℚ → ℝ, Gauge.Light f ∧ Gauge.mean f ≤ -u * (T*h) ∧
      ∀ v, ∃ a, ∀ b m,
        v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (f v) := by
  obtain ⟨a, ha⟩ := pt.saved
  have mean := ((g.light_price z r a).hasMean.const_mul ((T : ℝ) - 3*J u T)).add
    (Gauge.hasMean_arch (19*u*T*h))
  refine ⟨_, mean.light, ?_, fun v =>
    ⟨a v, pt.cost hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) _ _⟩⟩
  rw [mean.eq]
  have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
    (by exact_mod_cast three_J_le_nat hu.le hu' T)
  have hh := pt.h_nn
  linear_combination
    ((T : ℝ)-3*(J u T : ℝ)) * ha +
    (50*u*h) * three_J_le hu.le hu' T + (5*u*h) * (Nat.cast_nonneg (α := ℝ) T)
end Point
end Plan
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- OAI.NumberTheory.ABC.Split.DisplacementEncoding
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]
public def DisplacementAgreement (p L : ℕ) (Φ Φ' : Mixed σ s K) : Prop :=
  ∀ c : RingCon (Mixed σ s K), (∀ k : σ →₀ ℕ, L < k.degree → c (displacement p s k) 0) →
    c Φ Φ'
public def DisplacementEncoded (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    DisplacementAgreement p L (ordinary h * B) Φ
variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L td : ℕ}
  {Φ Φ' : Mixed σ s K}
theorem DisplacementEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    DisplacementEncoded p L h wd td Φ :=
  ⟨0, .zero, by simp, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩
theorem DisplacementEncoded.zero : DisplacementEncoded p L h wd td (0 : Mixed σ s K) :=
  DisplacementEncoded.of_matches_zero fun c _ => c.refl _
theorem DisplacementEncoded.add (hΦ : DisplacementEncoded p L h wd td Φ)
    (hΦ' : DisplacementEncoded p L h wd td Φ') :
    DisplacementEncoded p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)
theorem DisplacementEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, DisplacementEncoded p L h wd td (a i)) :
    DisplacementEncoded p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => DisplacementEncoded.add) DisplacementEncoded.zero ha
theorem displacementEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hm : Deg (wt p) w m)
    (hw : w + P p s * L ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ L → h ∣ hasse k (h * r)) :
    DisplacementEncoded p L h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine DisplacementEncoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree L with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun c _ => c.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine DisplacementEncoded.of_matches_zero fun c hc => ?_
    refine c.trans (c.mul (c.refl _) (hc k hk')) ?_
    rw [mul_zero]; exact c.refl _
theorem displacementEncoded_residual [Fact p.Prime] [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ L →
      h ∣ hasse k (h * a * q)) :
    DisplacementEncoded p L h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine DisplacementEncoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i, j) ≤ energy p (i, j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (coeff m R)
  rw [heq]
  change DisplacementEncoded _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine displacementEncoded_term (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)
theorem displacementEncoded_prod [Fact p.Prime] [Fintype σ] {τ : Type*} [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {M E : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd) :
    let b' (e : τ) := b e - L
    let H : ℕ := ∑ e, b' e * n e
    DisplacementEncoded p L (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine displacementEncoded_residual hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk
public def rectCon [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ) :
    RingCon (Mixed σ s K) where
  r := Rect z d J
  iseqv := ⟨Rect.refl, Rect.symm, Rect.trans⟩
  add' := Rect.add
  mul' := Rect.mul
theorem DisplacementAgreement.rect [Fact p.Prime] [CharP K p] {d : ℝ} {J : ℕ}
    (h : DisplacementAgreement p (2 * J) Φ Φ') (hd : d < P p s * (J + 1)) (z : σ → W p s K) :
    Rect z d J (ordShift (center z) Φ) (ordShift (center z) Φ') := by
  refine h ((rectCon z d J).comap (ordShift (center z))) fun k hk => ?_
  rw [RingCon.comap_rel, map_zero]
  exact rect_displacement z hd hk
end OAI.NumberTheory.ABC.Split
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.PowerSplitting
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.Transcendence.PolyAction MvPolynomial
variable {σ α ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]
private theorem normalize {Row Col : Type} [Fintype Row] [DecidableEq Col]
    {z : ι → σ → W p s K} {probe : ι → α → Matrix Row Col K}
    {first : α} {target : ι} {wd width degree radius cut : ℝ}
    {G : Matrix Col Row (WP σ s K)} {Φ : WP σ s K}
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hdeg : ∀ c r, Deg (wt p) wd (G c r))
    (hagree : ∀ i a c c', Jet (z i) width
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i a).map (C (σ := σ × Fin s))) c c'))
    (htar : ∀ c c', Jet (z target) width
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      (if c = c' then Φ else 0))
    (hw : radius + cut ≤ width) (hd : wd + radius ≤ degree) :
    OAI.NumberTheory.ABC.HasCert z probe first target degree radius := by
  unfold Low OnSupp at hlow
  push Not at hlow
  obtain ⟨m, hm, hcut⟩ := hlow
  rw [mem_support_iff] at hm
  change coeff m (shift (z target) Φ) ≠ 0 at hm
  rw [← waeval_invDeriv_self] at hm
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hm) radius
  have hw' : radius ≤ width - (Finsupp.weight (wt p)) m :=
    le_sub_iff_add_le.mpr ((add_le_add le_rfl hcut.le).trans hw)
  let H : Matrix Col Row (WP σ s K) := G.map fun g => invDeriv p m g * A
  have product (Y : Matrix Row Col K) (c c' : Col) :
      (H * Y.map (C (σ := σ × Fin s))) c c' =
        invDeriv p m ((G * Y.map (C (σ := σ × Fin s))) c c') * A := by
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm, mul_comm (G c r), Matrix.map_apply,
      ← smul_eq_C_mul (G c r), map_smul, smul_eq_C_mul, mul_assoc]
    rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · have hd' : wd - (Finsupp.weight (wt p)) m ≤ wd :=
      sub_le_self _ (weight_nonneg (wt_nonneg _) _)
    exact fun c r => ((((hdeg c r).invDeriv m).mono hd').mul ha).mono hd
  · intro i a c c'
    rw [product, product]
    exact (((hagree i a c c').invDeriv m).mono hw').mul_right _
  · intro c c'
    rw [product]
    refine ((((htar c c').invDeriv m).mono hw').mul_right _).trans ?_
    rw [Matrix.one_apply]
    split
    · exact hinv
    · rw [map_zero, zero_mul]; exact Jet.of_eq rfl
private theorem pairing {Alt τ : Type} {J : ℕ} {d cut radius : ℝ}
    [Finite σ] [DecidableEq σ] [Fintype τ]
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    {Φ : WP σ s K}
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      coeff m.val (R i ℓ t * ordShift (x i) (monomial I.val 1)))
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (C Φ))
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hw : radius + cut ≤ d) (hd : D + radius ≤ bound) :
    OAI.NumberTheory.ABC.HasCert z probe first target bound radius := by
  let V (m : Mon σ J) : Mixed σ s K :=
    ordinary (translate (-x target) (monomial m.val 1))
  have hl (m : Mon σ J) : (V m).totalDegree ≤ J :=
    (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => coeff r.2.val (B r.1 * V m)
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        (coeff k.val (C Φ * ordShift (x i) (V m))) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine normalize (G := G) hlow ?_ ?_ ?_ hw hd
  · exact fun m r => (((hW r.1).mul (.ordinary _)) r.2.val).mono (add_zero D).le
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    unfold V
    rw [← ordinary_translate, MvPolynomial.translate_translate, add_neg_cancel, MvPolynomial.translate_zero,
      AlgHom.id_apply, ordinary_monomial, map_one, C_mul_monomial, mul_one,
      coeff_monomial_apply]
    apply Jet.of_eq
    simp only [Mon.val_injective.eq_iff]
variable [NeZero s]
private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) (coeff m (translate u (h * monomial I 1)))) =
      coeff m (ordShift x (ordinary h') * ordShift x (monomial I 1)) := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]
private theorem move_base (q : MvPolynomial σ ℤ) (T : ℕ) :
    (aeval (basePow p s) (map (algebraMap ℤ (ZMod p)) q)) ^ T =
      aeval (fun i => (X (i, 0) : WP σ s (ZMod p))) q ^ (T * p ^ (s - 1)) := by
  rw [mul_comm T, pow_mul, ← iterateFrobenius_def, map_aeval, aeval_map_algebraMap,
    aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (WP σ s (ZMod p)) from Subsingleton.elim ..]
  rfl
variable [Fintype σ] {T : ℕ} {u E : ℝ}
private theorem encoded {b : ℝ} {j : ℕ} {R : WP σ s (ZMod p)}
    (q : MvPolynomial σ ℤ)
    (hM : Deg (wt p) (b * (T * P p s)) R)
    (hE : Deg (energy p) (E * (T * P p s)) R)
    (hf : Fintype.card σ ≤ T) (hj : 2*j ≤ T) :
    DisplacementEncoded p (2*j) (map (algebraMap ℤ (ZMod p)) (q ^ (T - 2*j)))
      ((E + 2) * (T * P p s)) ⌈b * T + 2*j*q.totalDegree⌉₊
      (C (aeval (fun i => X (i, 0)) q ^ (T * p ^ (s - 1)) * R)) := by
  let n := q.totalDegree
  have hd : (map (algebraMap ℤ (ZMod p)) q).totalDegree ≤ n :=
    Finset.sup_mono (support_map_subset ..)
  have hw : E * (T * P p s) + Fintype.card σ * P p s + P p s * ↑(2*j) ≤
      (E + 2) * (T * P p s) := by
    have := @P_nonneg p s
    linear_combination
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hf) +
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hj)
  have h := displacementEncoded_prod (b := fun _ : Unit => T) (n := fun _ => n)
    (M := b*T + T*n) (fun _ => hd)
    (by rw [Fintype.sum_unique, add_sub_cancel_right, mul_assoc]; exact hM) hE hw
  have he : b*T + T*n - ↑((T - 2*j) * n) = b*T + 2*j*n := by
    rw [Nat.cast_mul, Nat.cast_sub hj]; push_cast; ring
  rw [map_pow]
  simpa only [Fintype.prod_unique, Fintype.sum_unique, he, move_base] using h
public theorem Plan.certificate [Fintype α] [DecidableEq α] [DecidableEq σ]
    (g : Plan σ α) {z : ι → σ → ℤ} {first : α} {target : ι}
    {degree radius : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/100) (hf : Fintype.card σ ≤ T)
    (hd : (E + 3) * (T * (p : ℝ) ^ (s - 1)) ≤ degree)
    (hr : radius ≤ u * (T * (p : ℝ) ^ (s - 1))) :
    let D := T * p ^ (s - 1)
    let zw (i : ι) (t : σ) : W p s (ZMod p) := z i t
    ∀ Ψ : WP σ s (ZMod p),
    ¬ Low (wt p) (u * D) (shift (zw target) Ψ) →
    (∀ a, ∃ R : WP σ s (ZMod p),
      Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
      ∀ i, Jet (zw i) (2 * u * D)
        (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ) →
    OAI.NumberTheory.ABC.HasCert zw (fun i a => (g.S T (J u T) (z i) a).map Int.cast)
      first target degree radius := by
  intro D zw Ψ hlow reps
  have e : (D : ℝ) = T * P p s := by rw [P, ← Nat.cast_pow, ← Nat.cast_mul]
  have hp : 0 < P p s := P_pos
  let j := J u T
  have hdj : 2 * u * D < P p s * (j + 1) := by
    rw [e, ← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hj : 2*j ≤ T :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)).trans (three_J_le_nat hu hu' T)
  let x (i : ι) := center (zw i)
  let H (a : α) : Mixed σ s (ZMod p) :=
    ordinary (map (algebraMap ℤ (ZMod p)) (g.q a ^ (T - 2*j)))
  have factors (a : α) : ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((E + 2) * D) B ∧
      B.totalDegree + j ≤ g.L T j a ∧
      ∀ i, Rect (zw i) (2 * u * D) j (ordShift (x i) (H a * B)) (C Ψ) := by
    obtain ⟨R, hM, hE, hz⟩ := reps a
    rw [e] at hM hE
    obtain ⟨B, hW, ht, hrect⟩ := encoded (g.q a) hM hE hf hj
    rw [← e] at hW
    refine ⟨B, hW, Nat.add_le_add ht le_rfl, fun i => ?_⟩
    refine (hrect.rect hdj (zw i)).trans ?_
    rw [ordShift_C]
    exact Rect.C (hz i)
  have hr' : radius ≤ u * D := by rw [e]; exact hr
  choose B hw ht hrect using factors
  refine pairing (d := 2 * u * D) x
    (fun i a t => if t = a then ordShift (x i) (H a) else 0)
    B ?_ hw ht ?_ hlow ?_ ?_
  · intro i a t I m
    rw [Matrix.map_apply, S, Matrix.of_apply]
    by_cases h : t = a
    · rw [if_pos h, if_pos h]
      exact pair_cast (z i) (g.q a ^ (T - 2*j)) I.val m.val
    · rw [if_neg h, if_neg h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i a
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect a i
  · linear_combination hr'
  · have := hu'.trans (by norm_num : (1 : ℝ)/100 ≤ 1)
    refine le_trans ?_ hd
    change _ ≤ (E + 3) * (T * P p s)
    rw [← e]
    linear_combination hr' + (D : ℝ) * this
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.FiniteObstruction
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.PolyAction NumberField Real Filter
open Fintype (card)
variable {σ α : Type} {u E : ℝ}
private theorem compare_L [Finite α] (g : Plan σ α) (hu : 0 < u) :
    ∃ k : ℕ, 0 < k ∧ ∀ (T : ℕ) (a : α),
      g.L T (J u T) a + 1 ≤ k * (J u T + 1) := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun a => g.K a / (2*u) + 2 * (g.q a).totalDegree + 4)
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  refine ⟨k, Nat.cast_pos.mp ((le_max_right ..).trans_lt hk), fun T a => ?_⟩
  have hK := g.K_nn a
  have ht : (T : ℝ) ≤ ((J u T : ℝ) + 1) / (2*u) :=
    (le_div_iff₀' (by positivity)).mpr (Nat.lt_floor_add_one _).le
  apply (Nat.cast_le (α := ℝ)).mp
  unfold Plan.L
  push_cast
  have hc := (Nat.ceil_lt_add_one (a := g.K a * T + 2 * J u T * (g.q a).totalDegree)
    (by positivity)).le
  have hm := (hM a).trans ((le_max_left ..).trans hk.le)
  linear_combination
    hc + (g.K a) * ht + ((J u T : ℝ)+1) * hm +
    3 * (Nat.cast_nonneg (α := ℝ) (J u T)) +
    2 * (Nat.cast_nonneg (α := ℝ) (g.q a).totalDegree)
local instance [Nonempty α] (g : Plan σ α) (T j : ℕ) : Nonempty (g.Row T j) :=
  ⟨⟨Classical.ofNonempty, Classical.ofNonempty⟩⟩
variable [Fintype α] [Nontrivial α]
private def Fits [Fintype σ] (g : Plan σ α) (u : ℝ) (n : ℕ) : Prop :=
  ∃ growth : ℕ, ∀ᶠ T : ℕ in atTop, 1 ≤ J u T ∧
    card (g.Row T (J u T)) ≤ T ^ growth ∧
    card (Mon σ (J u T)) ≤ T ^ growth ∧
    log (card (g.Row T (J u T))) ≤ n + log (card (Mon σ (J u T)))
private theorem fits [Fintype σ] (g : Plan σ α) (hu : 0 < u) (hu' : u ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, Fits g u n := by
  obtain ⟨k, hk, hL⟩ := compare_L g hu
  let C := card α * k ^ card σ
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop C] with n hn
  refine ⟨card σ + 1, ?_⟩
  filter_upwards [eventually_ge_atTop C,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(2*u)))] with T hT hTu
  have hj : 1 ≤ J u T := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (div_le_iff₀' (by positivity)).mp hTu)
  have ratio : card (g.Row T (J u T)) ≤ C * card (Mon σ (J u T)) := by
    unfold C
    rw [Fintype.card_sigma, mul_assoc, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => Rational.Probes.compare_card σ hk (hL T a)
  have col : card (Mon σ (J u T)) ≤ T ^ card σ := by
    have := three_J_le_nat hu.le hu' T
    exact (Mon.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ']
  refine ⟨hj, ratio.trans (Nat.mul_le_mul hT col),
    col.trans (Nat.le_mul_of_pos_left _ (hc.trans_le hT)), ?_⟩
  refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
  rw [Nat.cast_mul, log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne')]
  exact add_le_add ((log_le_self (by positivity)).trans (Nat.cast_le.mpr hn)) le_rfl
private theorem gives {b : Scale} (seed : Seed b) [NeZero seed.s]
    (hu : 0 < u) (hu' : u ≤ 1/100)
    (halt : card α ≤ b.S) (hzeta : b.zeta ≤ u)
    (hd : E + 3 ≤ b.Cstar) (hr : b.rho ≤ u)
    (g : Plan seed.Axis α) (fits : Fits g u b.n)
    (pts : Set (seed.Axis → ℤ)) (covers : g.Covered seed.s E u pts)
    (r : Fin b.N → ℝ) (pt : ∀ i, g.Point u seed.k (seed.H i) (seed.z i) (r i))
    (mem : ∀ i, seed.z i ∈ pts) :
    seed.GivesProbes ℚ := by
  classical
  let sel := Finset.univ.image seed.z
  have hs (i) : seed.z i ∈ sel := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sub : (sel : Set (seed.Axis → ℤ)) ⊆ pts := by
    intro _ hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    exact mem i
  obtain ⟨growth, hg⟩ := fits
  refine ⟨growth, ((covers sel sub).and_eventually
    (hg.and (eventually_ge_atTop (card seed.Axis)))).mono ?_⟩
  rintro T ⟨freq, ⟨hj, hrow, hcol, aspect⟩, hT⟩
  have pos (i) : 0 < T * seed.H i :=
    have hk : 0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos.trans_le hT))
      ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  let first : α := Classical.ofNonempty
  let d : ProbeData ℚ b :=
    { Row := g.Row T (J u T)
      Col := Mon seed.Axis (J u T)
      Alt := α
      first := first
      another := exists_ne _
      halt := halt
      h := fun i => T * seed.H i
      h_pos := pos
      h_sep := by
        intro i j hij
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
      probe := fun i a => (g.S T (J u T) (seed.z i) a).map Int.cast
      upper := fun i a v l m => by
        simpa only [Matrix.map_apply, map_intCast] using (pt i).upper hu hu' T hj a v l m
      saving := fun i => by
        obtain ⟨f, hf, hm, h⟩ := (pt i).saving hu hu' T hj
        refine ⟨f, hf, hm.trans (mul_le_mul_of_nonneg_right
          (neg_le_neg hzeta) (pos i).le), ?_⟩
        simpa only [Matrix.map_apply, map_intCast] using h
      disjoint := by
        intro i a ha l m hn m'
        rw [Matrix.map_apply, Plan.S, Matrix.of_apply] at hn ⊢
        by_cases he : l.1 = first
        · rw [if_neg (he ▸ ha.symm), Int.cast_zero]
        · rw [if_neg he, Int.cast_zero] at hn
          contradiction
      aspect := aspect }
  refine ⟨d, fun _ => rfl, hrow, hcol, freq.mono ?_⟩
  rintro p ⟨hp, Ψ, hlow, reps⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp, red, fun target => ?_⟩
  have hprobe : (fun i a => (d.probe i a).map red) =
      fun i a => (g.S T (J u T) (seed.z i) a).map Int.cast := by
    funext i a l m
    exact map_intCast red _
  rw [hprobe, mul_assoc, mul_assoc]
  refine g.certificate hu.le hu' hT (mul_le_mul_of_nonneg_right hd (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity)) Ψ (hlow _ (hs target)) ?_
  intro a
  obtain ⟨R, hM, hE, hz⟩ := reps a
  exact ⟨R, hM, hE, fun i => hz _ (hs i)⟩
private theorem separated {P : ℝ → Prop} (h : ∃ᶠ x in atTop, P x) (a b : ℝ) :
    ∃ H : ℕ → ℝ, (∀ i, a ≤ H i ∧ P (H i)) ∧ ∀ i j, i < j → b * H i ≤ H j := by
  refine exists_seq_of_forall_finset_exists (fun x => a ≤ x ∧ P x) (fun x y => b*x ≤ y)
    (fun s _ => ?_)
  obtain ⟨c, hc⟩ := Finite.exists_le (fun x : s => b*x)
  obtain ⟨x, hx, hle⟩ := (h.and_eventually (eventually_ge_atTop (max a c))).exists
  obtain ⟨ha, hc'⟩ := max_le_iff.mp hle
  exact ⟨x, ⟨ha, hx⟩, fun y hy => (hc ⟨y, hy⟩).trans hc'⟩
public theorem obstruction (h : FiniteObstruction) : Obstruction := by
  intro α _ _ s hne E u hs _ hu hu'
  obtain ⟨S, hS, halt, hs', hE, hsize⟩ := ((eventually_ge_atTop ((10 : ℝ)^10)).and
    ((eventually_ge_atTop (card α : ℝ)).and ((eventually_ge_atTop (s : ℝ)).and
    ((eventually_ge_atTop (E+3)).and (eventually_ge_atTop (1/u)))))).exists
  have h1 : 1 ≤ S := le_trans (by norm_num) hS
  filter_upwards [eventually_ge_atTop (exp (S^225))] with k hk
  intro σ _ _ g pts covers
  classical
  let Q := 2 ^ card σ
  have hq : card σ < Q := Nat.lt_two_pow_self
  have h2 : 2 ≤ Q := Nat.succ_le_of_lt (lt_of_le_of_lt Fintype.card_pos hq)
  have hd : ∃ᶠ n in atTop, Q^2 ∣ n := frequently_atTop.mpr fun m =>
    ⟨Q^2 * m, Nat.le_mul_of_pos_left _ (by positivity), dvd_mul_right ..⟩
  obtain ⟨n, hmult, hn, fit⟩ :=
    (hd.and_eventually ((eventually_ge_atTop 1).and (fits g hu hu'))).exists
  let b : Scale := ⟨S, hS, n, hn⟩
  by_contra! freq
  obtain ⟨H, hH, hsep⟩ := separated freq (max (k^2) (k * log (card σ))) b.separation
  choose z mem r pt using fun i => (hH i).2
  let seed : Seed b :=
    { s := s
      s_lo := hs
      s_hi := hs'
      Axis := σ
      Q := Q
      two_le_Q := h2
      power_two := ⟨_, rfl⟩
      card_le_Q := hq.le
      n_mult := hmult
      k := k
      k_lo := hk
      z := fun i => z i
      H := fun i => H i
      H_ge_sq := fun i => (max_le_iff.mp (hH i).1).1
      H_ge_log := fun i => (max_le_iff.mp (hH i).1).2
      H_sep := fun i j hij => hsep i j hij
      small := fun i => (pt i).small }
  let : NeZero seed.s := hne
  apply h b seed ℚ
  refine gives seed hu hu' halt ?_ ?_ ?_ g fit pts covers (fun i => r i)
    (fun i => pt i) (fun i => mem i)
  · exact (one_div_le (a := S) (by positivity) hu).mpr hsize
  · exact hE.trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))
  · exact (one_div_le (a := S ^ 3) (by positivity) hu).mpr
      (hsize.trans (le_self_pow₀ h1 (by decide)))
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

-- OAI.NumberTheory.Transcendence.PolyAction.Span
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

-- OAI.NumberTheory.ABC.Rational.Evaluation
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Evaluation
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} [Finite σ] {d : ℕ}
open scoped Classical in
public def evalDet {R : Type*} [CommRing R] (x : Mon σ d → σ → R) : R :=
  (Matrix.of fun i ↦ evalVec d (x i)).det
lemma map_evalDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Mon σ d → σ → R) : f (evalDet x) = evalDet (fun i ↦ f ∘ x i) := by
  classical
  rw [evalDet, evalDet, RingHom.map_det]
  congr 1
  ext i j
  exact map_evalVec f (x i) j
variable {K : Type*} [Field K]
lemma exists_evalDet (S : Set (σ → K))
    (hS : ∀ q : MvPolynomial σ K, q.totalDegree ≤ d → q ≠ 0 → ∃ x ∈ S, eval x q ≠ 0) :
    ∃ x : Mon σ d → σ → K, evalDet x ≠ 0 ∧ ∀ i, x i ∈ S := by
  classical
  have hspan := span_evalVec_of_test S d fun q hdeg h ↦ by
    by_contra hq
    obtain ⟨x, hx, hne⟩ := hS q hdeg hq
    exact hne (h x hx)
  obtain ⟨x, hx, b, hb⟩ := exists_basis_evalVec hspan
  refine ⟨x, ?_, hx⟩
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (funext hb) ▸ b.linearIndependent
lemma avoids_of_evalDet (x : Mon σ d → σ → K) (hx : evalDet x ≠ 0)
    (q : MvPolynomial σ K) (hq : q ≠ 0) (hdeg : q.totalDegree ≤ d) :
    ∃ i, eval (x i) q ≠ 0 := by
  classical
  by_contra! h
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det] at hx
  suffices coeffVec d q = 0 from hq (by rw [← fromCoeffs_coeffVec hdeg, this, map_zero])
  apply Matrix.mulVec_injective_of_isUnit hx
  rw [Matrix.mulVec_zero]
  funext i
  exact (dotProduct_comm (evalVec d (x i)) _).trans
    ((coeffVec_dotProduct _ hdeg).trans (h i))
end OAI.NumberTheory.ABC.Rational.Evaluation
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.ExceptionalPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open scoped nonZeroDivisors
variable {τ : Type}
open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.ABC.Rational.Evaluation

private theorem exists_integer_block [Finite τ] (S : Set (τ → ℤ)) (d : ℕ)
    (hS : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → ∃ x ∈ S, eval x g ≠ 0) :
    ∃ x : Mon τ d → τ → ℤ, evalDet x ≠ 0 ∧ ∀ j, x j ∈ S := by
  letI := algebraMvPolynomial (σ := τ) (R := ℤ) (S := ℚ)
  let S' := (fun x => algebraMap ℤ ℚ ∘ x) '' S
  have h (q : MvPolynomial τ ℚ) (_ : q.totalDegree ≤ d) (hq : q ≠ 0) :
      ∃ x ∈ S', eval x q ≠ 0 := by
    obtain ⟨⟨g, b⟩, he⟩ := IsLocalization.surj (ℤ⁰.map (C (σ := τ))) q
    dsimp only at he
    have hg : g ≠ 0 := by
      intro e
      rw [e, map_zero] at he
      exact mul_ne_zero hq (IsLocalization.map_units _ b).ne_zero he
    obtain ⟨x, hx, hne⟩ := hS g hg
    refine ⟨_, ⟨x, hx, rfl⟩, fun e => hne ?_⟩
    apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [map_eval, ← algebraMap_def, ← he, map_mul, e, zero_mul, map_zero]
  obtain ⟨y, hd, hy⟩ := exists_evalDet S' h
  choose x hx e using hy
  rw [← funext e, ← map_evalDet] at hd
  exact ⟨x, fun h0 => hd (by rw [h0, map_zero]), hx⟩
private theorem exceptional [Finite τ] {ι : Type} (l : Ultrafilter ι)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp : Tendsto p l atTop)
    (bad : ι → (τ → ℤ) → Prop) {d : ℕ}
    (h : ∀ᶠ i in l, ∃ q : MvPolynomial τ (ZMod (p i)),
      q ≠ 0 ∧ q.totalDegree ≤ d ∧
      ∀ x, bad i x → eval (Int.castRingHom _ ∘ x) q = 0) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ x, eval x g ≠ 0 → ∀ᶠ i in l, ¬ bad i x := by
  simp only [Ultrafilter.eventually_not]
  by_contra! hn
  obtain ⟨x, hd, hx⟩ := exists_integer_block {x | ∀ᶠ i in l, bad i x} d (fun g hg => by
    obtain ⟨x, he, hx⟩ := hn g hg
    exact ⟨x, hx, he⟩)
  have hall : ∀ᶠ i in l, ∀ j, bad i (x j) := eventually_all.mpr hx
  obtain ⟨i, ⟨q, hq, hdeg, hz⟩, hi, hbig⟩ := (h.and (hall.and
    (hp.eventually (eventually_gt_atTop (evalDet x).natAbs)))).exists
  have hdet : evalDet (fun j => Int.castRingHom (ZMod (p i)) ∘ x j) ≠ 0 := by
    rw [← map_evalDet, Int.coe_castRingHom, ne_eq, CharP.intCast_eq_zero_iff _ (p i)]
    intro hdvd
    exact hbig.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hdvd hd)
  obtain ⟨j, hj⟩ := avoids_of_evalDet _ hdet q hq hdeg
  exact hj (hz _ (hi j))
private theorem shift_integer_rename {p s t : ℕ} [Fact p.Prime]
    {R : Type} [CommRing R] (h : s ≤ t) (x : τ → ℤ) (f : WP τ s R) :
    let j := Prod.map (id : τ → τ) (Fin.castLE h)
    shift (fun i => (x i : W p t R)) (rename j f) =
      rename j (shift (fun i => (x i : W p s R)) f) := by
  intro j
  unfold shift waeval
  rw [aeval_rename]; conv_rhs => rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext ⟨i, k⟩
  simp only [map_intCast, Function.comp_apply, j, Prod.map_apply, id_eq]
  rw [← W.slot_trunc, ← W.slot_map, map_add, map_add, map_intCast, map_intCast]
  congr 2
  apply W.ext; intro l
  simp [wx]
variable {u B : ℝ}
private theorem project (τ : Type) [Fintype τ] (hu : 0 < u) (hB : 0 < B) (m : ℕ) :
    ∃ d, ∀ᶠ T : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      let D := T * p ^ m
      ∀ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 → Deg (wt p) (B * D) Ψ →
      ∃ q : MvPolynomial τ (ZMod p), q ≠ 0 ∧ q.totalDegree ≤ d ∧
        ∀ x : τ → ℤ, Low (wt p) (u * D)
            (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) →
          eval (Int.castRingHom _ ∘ x) q = 0 := by
  obtain ⟨A, hA⟩ := exists_nat_gt (B/u + B)
  refine ⟨(OAI.NumberTheory.ABC.Zero.rise (Fintype.card τ))^[m+1] A, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  filter_upwards [eventually_ge_atTop T, OAI.NumberTheory.ABC.Zero.projection (m+2) τ A] with p hp proj
  intro _ D Ψ hn hd
  let k := ⌈p/(u*T)⌉₊
  let j := Prod.map (id : τ → τ) (Fin.castLE (Nat.le_succ (m+1)))
  have hpow : rename j (Ψ ^ k) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _
      (Function.injective_id.prodMap (Fin.castLE_injective _)))).mpr (pow_ne_zero _ hn)
  have hdeg : k * (B * D) ≤ A * (p : ℝ) ^ (m+1) := by
    have h₁ : k*T ≤ p/u + (p : ℝ) := by
      rw [div_add' _ _ _ hu.ne', le_div_iff₀ hu]
      have h₂ : (k : ℝ) - 1 ≤ p/(u*T) :=
        sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
      rw [le_div_iff₀ (by positivity)] at h₂
      linear_combination h₂ + u * ((Nat.cast_le (α := ℝ)).mpr hp)
    unfold D
    push_cast
    linear_combination (B*(p : ℝ)^m) * h₁ + ((p : ℝ)^(m+1)) * hA.le
  obtain ⟨q, hq, hdegq, hz⟩ := proj _ hpow
    (((hd.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono hdeg)
  refine ⟨q, hq, hdegq, fun x hx => ?_⟩
  have hbase : (Int.castRingHom (ZMod p) ∘ x) =
      fun i => ((x i : W p (m+2) (ZMod p))).slot 0 := by
    funext
    rw [← W.base_apply, map_intCast]
    rfl
  rw [hbase]
  apply hz
  unfold j
  rw [shift_integer_rename, map_pow]
  refine ((hx.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono ?_
  have hk : p ≤ k * (u*T) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  change (p : ℝ) ^ (m+1) ≤ _
  unfold D
  push_cast
  linear_combination ((p : ℝ)^m) * hk
private structure Sample (τ : Type) (m : ℕ) (B : ℝ)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop) where
  T : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  Ψ : WP τ (m+1) (ZMod p)
  ne : Ψ ≠ 0
  deg : Deg (wt p) (B * ↑(T * p ^ m)) Ψ
  mem : P T p Ψ
local instance samplePrime {m : ℕ} {B : ℝ}
    {P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop}
    (r : Sample τ m B P) : Fact r.p.Prime := r.prime
private theorem curry_ev {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∀ᶠ t in atTop, ∀ᶠ p in atTop, Q t p) :
    ∀ᶠ i in l, Q (tp i).1 (tp i).2 :=
  ht.eventually (p := fun x => Q x.1 x.2) (eventually_curry_iff.mpr h)
private theorem curry_fr {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∃ᶠ i in l, Q (tp i).1 (tp i).2) :
    ∃ᶠ t in atTop, ∃ᶠ p in atTop, Q t p :=
  (frequently_curry_iff (fun x => Q x.1 x.2)).mp (ht.frequently h)
public theorem select [Fintype τ] {m : ℕ}
    (hu : 0 < u) (hB : 0 < B)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop)
    (h : ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧ P T p Ψ) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ sel : Finset (τ → ℤ), (∀ x ∈ sel, eval x g ≠ 0) →
        ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
          let D := T * p ^ m
          ∃ Ψ : WP τ (m+1) (ZMod p), P T p Ψ ∧ ∀ x ∈ sel,
            ¬ Low (wt p) (u * D) (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) := by
  let tp (i : Sample τ m B P) := (i.T, i.p)
  let f := comap tp (atTop.curry atTop)
  have : f.NeBot := by
    apply comap_neBot_iff_frequently.mpr
    rw [frequently_curry_iff]
    refine h.mono fun T hT => hT.mono ?_
    rintro p ⟨hp, Ψ, hn, hd, hP⟩
    exact ⟨⟨T, p, Ψ, hn, hd, hP⟩, rfl⟩
  let l := Ultrafilter.of f
  have ht : Tendsto tp l (atTop.curry atTop) :=
    map_le_iff_le_comap.mpr (Ultrafilter.of_le f)
  have hp : Tendsto (@Sample.p τ m B P) l atTop := by
    intro s hs
    exact curry_ev ht (Q := fun _ p => p ∈ s) (Eventually.of_forall fun _ => hs)
  obtain ⟨d, hd⟩ := project τ hu hB m
  let bad (i : Sample τ m B P) (x : τ → ℤ) :=
    Low (wt i.p) (u * ↑(i.T * i.p ^ m))
      (shift (fun j => (x j : W i.p (m+1) (ZMod i.p))) i.Ψ)
  obtain ⟨g, hg, hx⟩ := exceptional (d := d) l Sample.p hp bad
    ((curry_ev ht hd).mono fun i hi => @hi i.prime i.Ψ i.ne i.deg)
  refine ⟨g, hg, fun sel hs => curry_fr ht ?_⟩
  have hall : ∀ᶠ i in l, ∀ x ∈ sel, ¬ bad i x :=
    (eventually_all_finset sel).mpr fun x he => hx x (hs x he)
  exact hall.frequently.mono fun i hi => ⟨i.prime, i.Ψ, i.mem, hi⟩
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

-- OAI.NumberTheory.ABC.Rational.SignedDigits
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.SignedDigits
open MvPolynomial Real OAI.NumberTheory.ABC.Rational.Probes
variable {ι : Type*} (len : ι → ℕ)
public abbrev Vars := Option ((i : ι) × Option (Fin (len i)))
public def readDigit (i : ι) : MvPolynomial (Vars len) ℤ :=
  X (some ⟨i, none⟩) * Digits.poly none (fun j => some ⟨i, some j⟩)
lemma degree_readDigit (i : ι) : (readDigit len i).totalDegree ≤ 1 + len i :=
  (totalDegree_mul ..).trans (add_le_add (totalDegree_X _).le (Digits.degree ..))
lemma realize (h : ℝ) (m : ι → ℤ) (hm : ∀ i, |(m i : ℝ)| < exp (len i * h)) :
    ∃ z : Vars len → ℤ, (∀ v, |(z v : ℝ)| ≤ exp h + 1) ∧
      ∀ i, eval z (readDigit len i) = m i := by
  have hnat (i) : ((m i).natAbs : ℝ) < exp (len i * h) := by simpa using hm i
  choose c hc using fun i => Digits.write (σ := Vars len) none (fun j => some ⟨i, some j⟩) (hnat i)
  let z : Vars len → ℤ
    | none => Digits.base h
    | some ⟨i, none⟩ => (m i).sign
    | some ⟨i, some j⟩ => (c i j).val
  refine ⟨z, ?_, fun i => ?_⟩
  · rintro (_ | ⟨i, _ | j⟩)
    · simpa [z] using Digits.base_le h
    · refine le_trans (b := 1) ?_ (le_add_of_nonneg_left (exp_pos h).le)
      rcases Int.sign_trichotomy (m i) with hl | hl | hl <;> simp [z, hl]
    · simpa [z] using (Nat.cast_le.mpr (c i j).isLt.le).trans (Digits.base_le h)
  · rw [readDigit, map_mul, eval_X, hc i z rfl (fun _ => rfl)]
    exact Int.sign_mul_natAbs _
end OAI.NumberTheory.ABC.Rational.SignedDigits
end
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionBound
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial
open OAI.NumberTheory.ABC.Rational.SignedDigits
variable {σ α τ : Type}
private abbrev Axis (l : σ → ℕ) := Vars l ⊕ σ
private def decode (l : σ → ℕ) (i : σ) : MvPolynomial (Axis l) ℤ :=
  rename Sum.inl (readDigit l i) + X (.inr i)
private def value {l : σ → ℕ} (z : Axis l → ℤ) (i : σ) : ℤ :=
  eval z (decode l i)
private theorem decode_degree (l : σ → ℕ) (i : σ) :
    (decode l i).totalDegree ≤ 1 + l i :=
  (totalDegree_add ..).trans (max_le
    ((totalDegree_rename_le ..).trans (degree_readDigit l i))
    ((totalDegree_X _).le.trans (Nat.le_add_right ..)))
private theorem digits {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 5 * k ≤ r)
    {x : σ → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ exp (k * r)) :
    ∃ l : σ → ℕ, (∀ i, 1 + l i ≤ 2*k) ∧
      (∀ i, r * (1 + l i) ≤ log (x i) + 3*r) ∧
      ∃ z : Axis l → ℤ, value z = x ∧ ∀ j, |(z j : ℝ)| + 1 ≤ exp r := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 0 < r := by linarith only [hk', hr]
  have bounds (i) : 0 ≤ log (x i) ∧ log (x i) ≤ k*r := by
    by_cases h : x i = 0
    · simp only [h, Int.cast_zero, log_zero]; constructor <;> positivity
    rw [← Real.log_abs]
    have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact ⟨log_nonneg h1, (Real.log_le_iff_le_exp (by positivity)).mpr (hx i)⟩
  let l (i : σ) := ⌊log (x i) / r⌋₊ + 2
  have hl (i) : 1 + l i ≤ 2*k := by
    have h := Nat.floor_le_of_le ((div_le_iff₀ hr').mpr (bounds i).2)
    unfold l
    omega
  refine ⟨l, hl, fun i => ?_, ?_⟩
  · unfold l
    push_cast
    linear_combination (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg (bounds i).1 hr'.le))
  have hm (i) : |(x i : ℝ)| < exp (l i * (r-2)) := by
    refine (le_exp_log _).trans_lt (exp_lt_exp.mpr ?_)
    rw [Real.log_abs]
    have h1 : (1 : ℝ) + l i ≤ 2*k := by exact_mod_cast hl i
    unfold l at h1 ⊢
    push_cast at h1 ⊢
    linear_combination
      (div_lt_iff₀ hr').mp (Nat.lt_floor_add_one (log (x i)/r)) + 2*h1 + hr + hk'
  obtain ⟨z, hz, he⟩ := realize l (r-2) x hm
  refine ⟨Sum.elim z 0, funext fun i => ?_, ?_⟩
  · rw [value, decode, map_add, eval_rename, eval_X, Sum.elim_inr, Pi.zero_apply, add_zero]
    exact he i
  rintro (j | j)
  · rw [Sum.elim_inl]
    refine (add_le_add (hz j) le_rfl).trans ?_
    conv_rhs => rw [← sub_add_cancel r 2, Real.exp_add]
    linear_combination
      Real.exp (r-2) * Real.add_one_le_exp 2 +
      2 * Real.one_le_exp (show 0 ≤ r - 2 by linarith only [hk', hr])
  · simp only [Sum.elim_inr, Pi.zero_apply, Int.cast_zero, abs_zero, zero_add]
    exact Real.one_le_exp hr'.le
private theorem eval_plan {l : σ → ℕ} (z : Axis l → ℤ) (q : MvPolynomial σ ℤ) :
    eval z (bind₁ (decode l) q) = eval (value z) q :=
  aeval_bind₁ z (decode l) q
section
variable {p s : ℕ} [Fact p.Prime]
private def F (p s : ℕ) [Fact p.Prime] (l : σ → ℕ) (i : σ) :
    MvPolynomial (Axis l) (W p s (ZMod p)) :=
  MvPolynomial.map (Int.castRingHom _) (decode l i)
private def subst (p s : ℕ) [Fact p.Prime] (l : σ → ℕ) :
    WP σ s (ZMod p) →ₐ[ZMod p] WP (Axis l) s (ZMod p) :=
  waeval fun i => expandW (F p s l i)
private theorem eval_F {l : σ → ℕ} (z : Axis l → ℤ) (i : σ) :
    eval (fun j => (z j : W p s (ZMod p))) (F p s l i) = value z i := by
  simpa only [F, value, Function.comp_def, Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p s (ZMod p))) z (decode l i)).symm
private theorem map_subst_var {A : Type} [CommRing A] [Algebra (ZMod p) A]
    {l : σ → ℕ} (Y : Axis l → W p s A) (i : σ) :
    W.map (waeval Y) (expandW (F p s l i)) = aeval Y (decode l i) := by
  rw [map_waeval_expandW, F, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (W p s A) from Subsingleton.elim ..]
private theorem subst_base [NeZero s] (l : σ → ℕ) (q : MvPolynomial σ ℤ) :
    subst p s l (aeval (fun i => X (i, 0)) q) =
      aeval (fun j => X (j, 0)) (bind₁ (decode l) q) := by
  rw [aeval_bind₁]
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul]
    congr 1
    rw [aeval_X, aeval_X, subst, waeval_X, ← W.base_apply, base_expandW,
      F, MvPolynomial.map_map, rename_eq_aeval,
      show RingHom.comp _ _ = algebraMap ℤ (ZMod p) from Subsingleton.elim ..,
      aeval_map_algebraMap]
    rfl
private theorem eval_increment {R : Type} [CommRing R] {l : σ → ℕ}
    (z : Axis l → ℤ) (Y : Axis l → R) (hY : ∀ j, Y (.inl j) = 0) (i : σ) :
    aeval (fun j => (z j : R) + Y j) (decode l i) = value z i + Y (.inr i) := by
  have h : aeval (fun j => (z j : R)) (decode l i) = value z i := by
    rw [value]
    exact (comp_aeval_apply _ (Algebra.ofId ℤ R) _).symm
  rw [← h]
  unfold decode
  simp only [map_add, aeval_rename, aeval_X, Function.comp_def, hY, add_zero, add_assoc]
private theorem low_of_subst {l : σ → ℕ} (z : Axis l → ℤ)
    {pr : τ → σ} (hinj : Function.Injective pr)
    {Ψ : WP τ s (ZMod p)} {b : ℝ}
    (h : Low (wt p) b (shift (fun j => (z j : W p s (ZMod p)))
      (subst p s l (rename (Prod.map pr id) Ψ)))) :
    Low (wt p) b (shift (fun i => (value z (pr i) : W p s (ZMod p))) Ψ) := by
  let Y : Axis l → W p s (WP τ s (ZMod p)) :=
    Sum.elim 0 (Function.extend pr wx 0)
  have hY (j) : WLow (wt p) 1 (Y j) := by
    cases j with
    | inl => exact WLow.zero
    | inr i =>
      rw [show Y (.inr i) = Function.extend pr wx 0 i from rfl]
      by_cases he : ∃ a, pr a = i
      · obtain ⟨a, rfl⟩ := he
        rw [hinj.extend_apply]
        exact WLow.wx
      rw [Function.extend_apply' _ _ _ he]
      exact WLow.zero
  have hh := h.waeval_wt hY
  rw [waeval_shift, subst, algHom_waeval] at hh
  simp only [map_subst_var, map_intCast, eval_increment z Y (fun _ => rfl)] at hh
  rw [waeval, aeval_rename] at hh
  simpa only [shift, waeval, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    Y, Sum.elim_inr, hinj.extend_apply, map_intCast] using hh
variable [Fintype σ] [DecidableEq σ]
private theorem combine {R : WP σ s (ZMod p)} {c : σ → ℝ} {D : ℕ}
    (h : ∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c i * D) R)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Deg (scaledWt p w) ((∑ i, w i * c i) * D) R := by
  intro m hm
  rw [Finset.sum_mul]
  have hh (i : σ) : Finsupp.weight (w i • scaledWt p (Pi.single i (1 : ℝ))) m ≤
      w i * c i * D := by
    rw [mul_assoc]
    exact (h i).scaled (hw i) m hm
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun i _ => hh i))
  simp only [Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [scaledWt, Pi.single_apply, ite_mul, mul_ite]
private theorem subst_bounds {m : ℕ} {R : WP σ (m+1) (ZMod p)} {c : σ → ℝ} {D : ℕ}
    {L : ℝ} (l : σ → ℕ)
    (h : ∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c i * D) R)
    (hc : (∑ i, c i) ≤ L) :
    Deg (wt p) ((∑ i, (1 + (l i : ℝ)) * c i) * D) (subst p (m+1) l R) ∧
    Deg (energy p) ((m * L) * D) (subst p (m+1) l R) := by
  constructor
  · refine (combine h (fun i => 1 + (l i : ℝ)) (by intro; positivity)).waeval_scaled ?_
    intro i
    unfold F
    exact (((Deg.total _).mono (by exact_mod_cast decode_degree l i)).map _).expandW
  · have hd : Deg (wt p) (L * D) R := by
      have hw : scaledWt p (fun _ : σ => 1) = wt (s := m+1) p := by funext; simp [scaledWt]
      refine Deg.mono ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg D))
      simpa only [hw, one_mul] using combine h (fun _ => 1) (fun _ => zero_le_one)
    have he := hd.to_energy
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← mul_assoc] at he
    exact he.waeval_energy (fun _ => WEnergy.expandW _)
end
variable [Fintype σ]
private structure Scheme (σ α : Type) [Fintype σ] where
  q : α → MvPolynomial σ ℤ
  c : α → σ → ℝ
  L : ℝ
  hL : 1 ≤ L
  c_nn : ∀ a i, 0 ≤ c a i
  c_le : ∀ a, ∑ i, c a i ≤ L
  q_le : ∀ a, (q a).totalDegree ≤ L
namespace Scheme
variable {u : ℝ} (s : Scheme σ α)
private def plan (l : σ → ℕ) : Plan (Axis l) α where
  q a := bind₁ (decode l) (s.q a)
  K a := ∑ i, (1 + (l i : ℝ)) * s.c a i
  K_nn a := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (s.c_nn a i)
private theorem cover [DecidableEq σ] [Fintype τ] {m : ℕ} {δ B : ℝ}
    {pr : τ → σ} {pts : ℕ → Set (σ → ℤ)} (hinj : Function.Injective pr)
    (hu : 0 < u) (hd : 2 * u ≤ δ) (hB : 0 < B)
    (h : ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
        Reps (pts p) s.q s.c D δ (rename (Prod.map pr id) Ψ)) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ l, (s.plan l).Covered (m+1) (m*s.L) u (value ⁻¹' {x |
        (∀ᶠ p in atTop, p.Prime → x ∈ pts p) ∧ eval (x ∘ pr) g ≠ 0}) := by
  classical
  obtain ⟨g, hg, select⟩ := select hu hB (m := m) (fun T p _ Ψ =>
    Reps (pts p) s.q s.c (T*p^m) δ (rename (Prod.map pr id) Ψ)) h
  refine ⟨g, hg, fun l sel hs => ?_⟩
  have hf := select (sel.image (fun z => value z ∘ pr)) (by
    intro _ hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact (hs hz).2)
  have ev : ∀ᶠ p in atTop, ∀ z ∈ sel, p.Prime → value z ∈ pts p :=
    (eventually_all_finset sel).mpr fun _ hz => (hs hz).1
  refine hf.mono fun T hT => (hT.and_eventually ev).mono ?_
  rintro p ⟨⟨hp, Ψ, reps, hlow⟩, hpts⟩
  rw [Nat.add_sub_cancel]
  refine ⟨hp, subst p (m+1) l (rename (Prod.map pr id) Ψ), fun z hz => ?_, fun a => ?_⟩
  · exact mt (low_of_subst z hinj)
      (hlow (value z ∘ pr) (Finset.mem_image_of_mem _ hz))
  · obtain ⟨R, hR, hjet⟩ := reps a
    obtain ⟨hw, he⟩ := subst_bounds l hR (s.c_le a)
    refine ⟨subst p (m+1) l R, hw, he, fun z hz => ?_⟩
    rw [show (s.plan l).q a = bind₁ _ (s.q a) from rfl, ← subst_base, ← map_pow, ← map_mul]
    apply Jet.expandW
    simp only [eval_F]
    exact (hjet (value z) (hpts z hz hp.out)).mono
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
variable {l : σ → ℕ} {k : ℕ} {r ε : ℝ}
private theorem budget_le (hl : ∀ i, 1 + l i ≤ 2*k) (a : α) :
    (s.plan l).K a ≤ 2 * k * s.L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.c_le a) (by positivity : 0 ≤ 2 * (k : ℝ)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast hl i) (s.c_nn a i)
private theorem deg_le (hl : ∀ i, 1 + l i ≤ 2*k) (a : α) :
    ((s.plan l).q a).totalDegree ≤ 2 * k * s.L := by
  rw [mul_comm _ s.L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.q_le a) (by positivity : 0 ≤ 2 * (k : ℝ)))
  exact_mod_cast totalDegree_bind₁_le (fun i => (decode_degree l i).trans (hl i)) (s.q a)
private theorem price_le [Finite α] {z : Axis l → ℤ} (hr : 0 ≤ r)
    (hl : ∀ i, r * (1 + l i) ≤ log (value z i) + 3*r)
    (a : Place ℚ → α) :
    (Gauge.mean fun v => (s.plan l).price z r (a v) v) ≤
      (Gauge.mean fun v => charge s.q s.c (value z) (a v) v) + 3*r*s.L := by
  have hc := light_select (f := charge s.q s.c (value z))
    (fun _ => ((Gauge.hasMean_log _).add (Gauge.hasMean_arch _)).light) a
  refine ((s.plan l).light_price z r a).hasMean.le
    (hc.hasMean.add (Gauge.hasMean_arch _)) (fun v => ?_)
  simp only [Plan.price, plan, charge, eval_plan, add_assoc, ← Gauge.arch_add]
  refine add_le_add le_rfl (Gauge.arch_mono _ ?_)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (s.c_le (a v)) (by positivity : 0 ≤ 3*r)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := s.c_nn (a v) i
  linear_combination (s.c (a v) i) * hl i
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
private theorem charge_ge [Finite α] (hk : 3 ≤ k) (hr : 0 ≤ r)
    (hl : ∀ i, 1 + l i ≤ 2*k)
    (z : Axis l → ℤ)
    (hcost : ∀ i, r * (1 + l i) ≤ log (value z i) + 3*r)
    (hz : ∀ j, |(z j : ℝ)| + 1 ≤ exp r)
    (hne : ∀ a, eval (value z) (s.q a) ≠ 0)
    (norm : ∀ a, ‖(s.plan l).q a‖ ≤ exp r)
    (a : Place ℚ → α) :
    let h := 4 * k * s.L * r
    1 ≤ u*h → ¬ (s.plan l).Point u k h z r →
      -(50*u)*h - 3*r*s.L ≤ Gauge.mean fun v => charge s.q s.c (value z) (a v) v := by
  intro h floor np
  by_contra! hx
  apply np
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have h1 : r ≤ k * s.L * r := le_mul_of_one_le_left hr (one_le_mul_of_one_le_of_one_le hk' s.hL)
  have hw : r ≤ h := by
    unfold h
    linear_combination 4*h1 + 3*hr
  have gap : 2*k*s.L*r + r ≤ h := by
    unfold h
    linear_combination 2*h1 + hr
  have hw' := (le_add_of_nonneg_right hr).trans gap
  refine ⟨floor, ?_, hr, hw, hz, ?_, ?_, ?_, ?_, a, ?_⟩
  · intro i
    refine ((le_add_of_nonneg_right zero_le_one).trans (hz i)).trans (exp_le_exp.mpr ?_)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    unfold h
    linear_combination 8 * r * (k : ℝ) * s.hL + 7 * (k : ℝ) * hr
  · intro b
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (s.deg_le hl b) hr).trans hw'
  · intro b
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (s.budget_le hl b) hr).trans hw'
  · simpa only [plan, eval_plan] using hne
  · intro b
    refine (norm_translate_le hr hz _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm b) (exp_pos _).le).trans ?_
    rw [← exp_add, add_comm]
    exact exp_le_exp.mpr ((add_le_add (mul_le_mul_of_nonneg_right (s.deg_le hl b) hr)
      le_rfl).trans gap)
  · exact (s.price_le hr hcost a).trans (le_sub_iff_add_le.mp hx.le)
private theorem finish [Fintype α] [Nontrivial α] (ob : Obstruction)
    {t : ℕ} [NeZero t] (ht : 10^6 ≤ t) {E : ℝ} (hE : 0 ≤ E)
    (hu : 0 < u) (hu' : u ≤ 1/100) (he : 0 < ε) (hes : 200*u*s.L ≤ ε/2)
    (points : Set (σ → ℤ))
    (covered : ∀ l, (s.plan l).Covered t E u (value ⁻¹' points)) :
    ∀ᶠ H in atTop, ∀ x ∈ points,
      (∀ i, |(x i : ℝ)| ≤ exp H) → (∀ a, eval x (s.q a) ≠ 0) →
      ∀ a : Place ℚ → α, -ε * H ≤ Gauge.mean fun v => charge s.q s.c x (a v) v := by
  obtain ⟨k, hk, hek, no⟩ := ((eventually_ge_atTop 3).and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (3*s.L/(ε/2))).and
      (ob (α := α) t E u ht hE hu hu')))).exists
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hL := s.hL
  let h (r : ℝ) := 4*k*s.L*r
  have th : Tendsto h atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hf : {l : σ → ℕ | ∀ i, l i ≤ 2*k}.Finite :=
    Set.Finite.pi' (t := fun _ => Set.Iic (2*k)) (fun _ => Set.finite_Iic _)
  have hno : ∀ᶠ r in atTop, ∀ l ∈ {l : σ → ℕ | ∀ i, l i ≤ 2*k},
      (∀ a, ‖(s.plan l).q a‖ ≤ exp r) ∧
      ∀ z ∈ value ⁻¹' points, ∀ b, ¬ (s.plan l).Point u k (h r) z b :=
    (eventually_all_finite hf).mpr fun l _ =>
      (eventually_all.mpr (fun _ => tendsto_exp_atTop.eventually (eventually_ge_atTop _))).and
        (th.eventually (no (s.plan l) _ (covered l)))
  filter_upwards [(tendsto_id.atTop_div_const hk').eventually (hno.and
    ((eventually_ge_atTop (5 * (k : ℝ))).and
      ((th.const_mul_atTop hu).eventually (eventually_ge_atTop 1))))] with H good
  let r := H/k
  obtain ⟨hn, hr, floor⟩ := good
  have eq : H = k*r := (mul_div_cancel₀ H hk'.ne').symm
  rw [eq]
  intro x hx hb hne a
  obtain ⟨l, hl, hcost, z, rfl, hz⟩ := digits hk hr hb
  obtain ⟨norm, np⟩ := hn l (fun i => (Nat.le_add_left ..).trans (hl i))
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  refine le_trans ?_ (s.charge_ge hk hr' hl z hcost hz hne norm a floor (np z hx _))
  rw [div_le_iff₀ (by positivity : 0 < ε/2)] at hek
  linear_combination (k : ℝ) * r * hes + r * hek
end Scheme
public theorem arithmeticObstruction (obs : OAI.NumberTheory.ABC.FiniteObstruction) : ArithmeticObstruction := by
  intro σ α τ _ _ _ _ _ pr hinj pts q c hcnn m δ B hm hd hB h ε he
  obtain ⟨L, hL, hc, hq⟩ : ∃ L : ℝ, 1 ≤ L ∧ (∀ a, ∑ i, c a i ≤ L) ∧
      ∀ a, ((q a).totalDegree : ℝ) ≤ L :=
    ((eventually_ge_atTop 1).and
      ((eventually_all.mpr (fun _ => eventually_ge_atTop _)).and
        (eventually_all.mpr (fun _ => eventually_ge_atTop _)))).exists
  let s : Scheme σ α := ⟨q, c, L, hL, hcnn, hc, hq⟩
  obtain ⟨u, hu, hu', hud, hue⟩ :
      ∃ u : ℝ, 0 < u ∧ u ≤ 1/100 ∧ 2*u ≤ δ ∧ 200*u*L ≤ ε/2 := by
    let u := min (1/100) (min (δ/2) (ε/2/(200*L)))
    refine ⟨u, by unfold u; positivity, min_le_left .., ?_, ?_⟩
    · exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp
        ((min_le_right ..).trans (min_le_left ..))
    · rw [mul_comm 200, mul_assoc, ← le_div_iff₀ (by positivity : 0 < 200*L)]
      exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨g, hg, covered⟩ := s.cover (m := m) (pts := pts) hinj hu hud hB h
  refine ⟨g, hg, eventually_atTop.mp ?_⟩
  filter_upwards [s.finish (obstruction obs) hm (E := m*L) (by positivity)
    hu hu' he hue _ covered] with H hh
  exact fun x hp hb hx => hh x ⟨hp, hx⟩ hb
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.WittRetraction
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {p s : ℕ} [Fact p.Prime]


private def jetIdeal (z : σ → W p s (ZMod p)) (b : ℝ) : Ideal (WP σ s (ZMod p)) where
  carrier := {g | Jet z b g 0}
  zero_mem' := Jet.refl _
  add_mem' {g h} hg hh := by
    change Jet _ _ _ _
    simpa only [add_zero] using Jet.add hg hh
  smul_mem' r _ hg := by
    change Jet _ _ _ _
    simpa only [smul_eq_mul, mul_zero] using Jet.mul_left hg r
private lemma jet_test {z : σ → W p s (ZMod p)} {b : ℝ} {F G : (WP σ s (ZMod p))}
    (h : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x : σ → W p s T),
      (∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂) →
      waeval x F = waeval x G) : Jet z b F G := by
  let T := (WP σ s (ZMod p)) ⧸ jetIdeal z b
  let π : (WP σ s (ZMod p)) →ₐ[(ZMod p)] T := Ideal.Quotient.mkₐ (ZMod p) _
  have hπ {f g} : π f = π g ↔ Jet z b f g :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hπ.mp
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) T) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p π, algHom_eq_waeval p π G]
  exact h T _ fun g₁ g₂ hg => by rw [← algHom_eq_waeval, ← algHom_eq_waeval]; exact hπ.mpr hg
private def wtNat (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m
omit [Fact p.Prime] in
private lemma cast_wtNat (m : σ × Fin s →₀ ℕ) :
    (wtNat p m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt; simp [wtNat, ← weight_natCast]
private lemma scale {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (m : σ × Fin s →₀ ℕ) (a : T) (y : σ → W p s T) :
    waeval (fun i => W.teich a * y i) (monomial m (1 : (ZMod p))) =
      a ^ wtNat p m * waeval y (monomial m (1 : (ZMod p))) := by
  rw [waeval_monomial, waeval_monomial, map_one, one_mul, one_mul]
  simp only [W.slot_teich_mul, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  simp [wtNat, Finsupp.weight_apply, Finsupp.sum, mul_comm]
private def cut (f : (WP σ s (ZMod p))) (d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) : (WP σ s (ZMod p)) :=
  ∑ m ∈ invSupport p f, if wtNat p m ≤ ⌊b⌋₊ then
    invDeriv p m f * (d ^ (⌊b⌋₊ - wtNat p m) * waeval e (monomial m (1 : (ZMod p))))
    else 0
private lemma deg_cut {v : σ → ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {f d : (WP σ s (ZMod p))} {e : σ → W p s (WP σ s (ZMod p))} (b : ℝ) {B C : ℝ}
    (hf : Deg (scaledWt p v) B f)
    (hd : Deg (wt p) C d) (he : ∀ i, WDeg (wt p) C (e i)) :
    Deg (scaledWt p v) (B + ⌊b⌋₊ * C) (cut f d e b) := by
  refine Deg.sum fun m _ => ?_
  split
  · rename_i hm
    apply Deg.mul
    · exact (hf.invDeriv_scaled m).mono (sub_le_self _
        (weight_nonneg (scaledWt_nonneg p hv0) m))
    apply Deg.mono_weight (w := wt p) (h := fun i =>
      mul_le_of_le_one_left (wt_nonneg p _) (hv1 i.1))
    have hmono : Deg (scaledWt p (fun _ => C)) (C * wtNat p m) (monomial m (1 : (ZMod p))) :=
      Deg.monomial (by rw [cast_wtNat, ← weight_smul]; exact le_rfl)
    refine ((hd.pow _).mul (hmono.waeval_scaled he)).mono ?_
    rw [Nat.cast_sub hm]
    exact le_of_eq (by ring)
  · exact Deg.zero
private lemma eval_cut (f d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) {z : σ → W p s (ZMod p)}
    (he : ∀ i, WLow (wt p) 1 (W.map (shift z) (e i)))
    {T : Type} [CommRing T] [Algebra (ZMod p) T] (x : σ → W p s T)
    (hx : ∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂)
    {a : T} (ha : waeval x d * a = 1) :
    waeval x (cut f d e b) =
      waeval x d ^ ⌊b⌋₊ *
        waeval (x + fun i => W.teich a * W.map (waeval x) (e i)) f := by
  rw [cut, map_sum, waeval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scale, ← algHom_waeval]
  split
  · rename_i hm
    have h : waeval x d ^ ⌊b⌋₊ * a ^ wtNat p m = waeval x d ^ (⌊b⌋₊ - wtNat p m) := by
      nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
    rw [map_mul, map_mul, map_pow, ← h]; ac_rfl
  · rename_i hm
    have hw : b < Finsupp.weight (wt p) m := by
      rw [← cast_wtNat]
      exact lt_of_not_ge fun h => hm (Nat.le_floor h)
    have hj : Jet z b (waeval e (monomial m (1 : (ZMod p)))) 0 := by
      rw [Jet, sub_zero, algHom_waeval]
      exact ((Low.monomial le_rfl).waeval_wt he).high hw
    rw [hx _ 0 hj, map_zero, mul_zero, mul_zero, mul_zero]
public lemma zmap {T S F : Type} [CommRing T] [CommRing S] [FunLike F T S]
    [RingHomClass F T S] (φ : F) (x : σ → T) (g : MvPolynomial σ ℤ) :
    φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  refine (map_aeval x (φ : T →+* S) g).trans ?_
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ S)]
  rfl
private lemma expandZ (g : MvPolynomial σ ℤ) :
    expandW (map (algebraMap ℤ (W p s (ZMod p))) g) = aeval wx g := by
  rw [expandW, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ _)]
private lemma deg_expandZ {g : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C g) :
    WDeg (wt p) C (aeval wx g : W p s (WP σ s (ZMod p))) := by
  rw [← expandZ]
  exact (h.map _).expandW
private lemma low_expandZ {g : MvPolynomial σ ℤ} {z : σ → W p s (ZMod p)}
    (h : aeval z g = 0) :
    WLow (wt p) 1 (W.map (shift z) (aeval wx g : W p s (WP σ s (ZMod p)))) := by
  rw [← expandZ]
  exact WLow.expandW_shift ((eval_map ..).trans h)
variable [NeZero s]
variable (p s) in
public def basePoly : MvPolynomial σ ℤ →ₐ[ℤ] (WP σ s (ZMod p)) :=
  aeval fun i => X (i, 0)
private lemma basePoly_def (g : MvPolynomial σ ℤ) :
    basePoly p s g = W.base (p := p) (aeval wx g) := by
  rw [zmap]; simp_rw [base_wx]; rfl
public lemma waeval_basePoly {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (x : σ → W p s T) (g : MvPolynomial σ ℤ) :
    waeval x (basePoly p s g) = W.base (aeval x g) := by
  rw [basePoly_def, ← W.base_map, zmap]
  simp
public lemma deg_basePoly {g : MvPolynomial σ ℤ} {C : ℝ}
    (h : Deg 1 C g) : Deg (wt p) C (basePoly p s g) := by
  rw [basePoly_def]
  exact (deg_expandZ h).slot_zero
private lemma exists_multiplier {Z : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C Z) :
    ∃ w : W p s (WP σ s (ZMod p)),
      WDeg (wt p) (((s : ℝ) - 1) * C) w ∧ aeval wx Z * w = W.teich (basePoly p s Z ^ s) := by
  let d : W p s (WP σ s (ZMod p)) := W.teich (basePoly p s Z)
  let r := d - aeval wx Z
  refine ⟨∑ i ∈ Finset.range s, d ^ i * r ^ (s - 1 - i), WDeg.sum ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hd : WDeg (wt p) C d := WDeg.teich (deg_basePoly h)
    refine ((hd.pow i).mul ((hd.sub (deg_expandZ h)).pow _)).mono ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact le_of_eq (by ring)
  · have hr : r ^ s = 0 := W.pow_s_eq_zero (by simp [r, d, basePoly_def])
    rw [show aeval wx Z = d - r from (sub_sub_cancel ..).symm, mul_comm,
      geom_sum₂_mul, hr, sub_zero, map_pow]
public theorem retract {C : ℝ} {Z : MvPolynomial σ ℤ} {E : σ → MvPolynomial σ ℤ}
    (hZ : Deg 1 C Z) (hE : ∀ i, Deg 1 C (E i))
    {f Q G : (WP σ s (ZMod p))}
    (hfg : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : σ → W p s T),
      IsUnit (W.base (aeval x Z)) → (∀ i, aeval x Z * y i = aeval x (E i)) →
      waeval x Q * waeval (x + y) f = waeval x G)
    (b : ℝ) :
    ∃ R : (WP σ s (ZMod p)),
      (∀ v : σ → ℝ, 0 ≤ v → v ≤ 1 → ∀ B : ℝ, Deg (scaledWt p v) B f →
        Deg (scaledWt p v) (B + ⌊b⌋₊ * (s * C)) R) ∧
      ∀ z : σ → W p s (ZMod p), IsUnit (W.base (aeval z Z)) → (∀ i, aeval z (E i) = 0) →
        Jet z b (Q * R) (basePoly p s Z ^ (s * ⌊b⌋₊) * G) := by
  obtain ⟨w, hw, hzw⟩ := exists_multiplier (p := p) (s := s) hZ
  let d := basePoly p s Z ^ s
  let e := fun i => w * aeval wx (E i)
  refine ⟨cut f d e b, fun v v₀ v₁ B hf =>
    deg_cut v₀ v₁ b hf ((deg_basePoly hZ).pow s) (fun i =>
      (hw.mul (deg_expandZ (hE i))).mono (le_of_eq (by ring))), ?_⟩
  intro z hz hEz
  have he (i) : WLow (wt p) 1 (W.map (shift z) (e i)) := by
    dsimp only [e]
    rw [map_mul, ← zero_add (1 : ℝ)]
    exact (WLow.any (wt_nonneg p)).mul (low_expandZ (hEz i))
  apply jet_test
  intro T _ _ _ x hx
  rw [← waeval_basePoly] at hz
  have hu : IsUnit (waeval x (basePoly p s Z)) := by
    obtain ⟨g, -, hg⟩ := exists_jet_inverse hz b
    exact isUnit_iff_exists_inv.mpr ⟨waeval x g, by rw [← map_mul, hx _ _ hg, map_one]⟩
  have hud : IsUnit (waeval x d) := by unfold d; rw [map_pow]; exact hu.pow _
  rw [waeval_basePoly] at hu
  obtain ⟨a, ha⟩ := hud.exists_right_inv
  rw [map_mul, eval_cut f d e b he x hx ha, pow_mul, map_mul, map_pow _ d,
    mul_left_comm]
  rw [hfg T x _ hu]
  intro i
  have heq : aeval wx Z * e i = W.teich d * aeval wx (E i) := by
    unfold e; rw [← mul_assoc, hzw]
  apply_fun W.map (waeval x) at heq
  simp only [map_mul, zmap, map_waeval_wx, W.map_teich] at heq
  rw [mul_left_comm, heq, ← mul_assoc, ← map_mul, mul_comm a, ha, map_one, one_mul]
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.AmbientBound
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.Transcendence.Arith MvPolynomial OAI.NumberTheory.ABC.Witt Filter
variable {I A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)

open Sum (inl inr)
private def E : (I ⊕ (A × I)) → MvPolynomial (I ⊕ (A × I)) ℤ
  | .inl _ => 0
  | .inr (a, i) => rename inl (N a i) - rename inl Z * X (inr (a, i))
private def pts (p : ℕ) : Set ((I ⊕ (A × I)) → ℤ) :=
  { ξ | (eval (ξ ∘ inl) Z : ZMod p) ≠ 0 ∧ ∀ i, eval ξ (E Z N i) = 0 }
private def cost [DecidableEq A] (δ : ℝ) (a : A) : (I ⊕ (A × I)) → ℝ :=
  fun i => Sum.elim (fun _ => 0) (fun j => if j.1 = a then 1 else 0) i + δ
private lemma zEval {T : Type} [CommRing T] (x : I → ℤ) (g : MvPolynomial I ℤ) :
    aeval (fun i => (x i : T)) g = ↑(eval x g) := by
  rw [← aeval_eq_eval]
  exact (zmap (Int.castRingHom T) ..).symm
private lemma red_ne {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.natAbs] with p hp h
  apply hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) _)
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
private lemma eventually_basePoly_ne (s : ℕ) [NeZero s] {g : MvPolynomial I ℤ} (hg : g ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], basePoly p s g ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, eval x g ≠ 0 := by
    by_contra! he
    exact hg (MvPolynomial.funext fun z => by simp [he])
  filter_upwards [red_ne hx] with p hp _ h
  apply_fun waeval (fun i => (x i : W p s (ZMod p))) at h
  rw [map_zero, waeval_basePoly, zEval, map_intCast] at h
  exact hp h
private lemma waeval_rename {p s : ℕ} {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (pr : I → A) (x : A → W p s T) (f : WP I s (ZMod p)) :
    waeval x (rename (Prod.map pr id) f) = waeval (x ∘ pr) f :=
  aeval_rename ..
private lemma rename_basePoly {p s : ℕ} [NeZero s] [Fact p.Prime]
    (pr : I → A) (g : MvPolynomial I ℤ) :
    rename (Prod.map pr id) (basePoly p s g) = basePoly p s (rename pr g) := by
  rw [← waeval_wx (p := p) (rename _ _), waeval_rename,
    ← waeval_wx (p := p) (basePoly p s (rename pr g)),
    waeval_basePoly, waeval_basePoly, aeval_rename]
private def index (a : A) : I ⊕ I → (I ⊕ (A × I)) :=
  Sum.elim inl (fun i => inr (a, i))
variable [DecidableEq I] [DecidableEq A]
private lemma rename_cost {p s : ℕ} {f : WP (I ⊕ I) s (ZMod p)} {δ d : ℝ}
    (hx : Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * d) f)
    (hy : ∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * d) f)
    (a : A) (i : (I ⊕ (A × I))) :
    Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * d)
      (rename (Prod.map (index a) id) f) := by
  rcases i with i | ⟨b, i⟩
  · simp only [cost, Sum.elim_inl, zero_add]
    apply hx.rename
    rintro ⟨j | j, k⟩ <;>
      simp [scaledWt, wt, Pi.single_apply, index]
    split <;> simp
  · by_cases e : b = a
    · subst b
      simp only [cost, Sum.elim_inr, ↓reduceIte]
      apply (hy i).rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, Pi.single_apply, index]
    · simp only [cost, Sum.elim_inr, if_neg e, zero_add]
      apply hx.rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, index, Ne.symm e]
variable [Fintype I] [Fintype A]


private def other (a : A) : MvPolynomial I ℤ :=
  ∏ b ∈ Finset.univ.erase a, ((fun a => clearedJacobian Z (N a))) b
private def allJ : MvPolynomial I ℤ :=
  ∏ a, ((fun a => clearedJacobian Z (N a))) a
private def q (a : A) : MvPolynomial (I ⊕ (A × I)) ℤ :=
  rename inl (other Z N a * Z ^ ((2 * Fintype.card I)))
private lemma others (a : A) :
    allJ Z N = other Z N a * ((fun a => clearedJacobian Z (N a))) a :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ a)).symm
section reps
variable {Z N}
variable {m D p : ℕ} [Fact p.Prime] {C δ : ℝ}



private lemma uncorrected
    {F : WP I (((m+1 : ℕ))) (ZMod p)} {a : A} (ha : ChartRep Z (N a) δ D F) :
    ∃ f : (WP (I ⊕ (A × I)) (((m+1 : ℕ))) (ZMod p)),
      (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * D) f) ∧
      ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : (I ⊕ (A × I)) → W p (((m+1 : ℕ))) T),
        IsUnit (W.base (aeval x (rename inl Z))) →
        (∀ i, aeval x (rename inl Z) * y i = aeval x (E Z N i)) →
        waeval x (basePoly p (((m+1 : ℕ))) (q Z N a) ^ D) * waeval (x + y) f =
          waeval x (rename (Prod.map inl id) (basePoly p (((m+1 : ℕ))) (allJ Z N) ^ D * F)) := by
  obtain ⟨f, _, hf₁, hf₂, hf⟩ := ha
  refine ⟨_, rename_cost hf₁ hf₂ a, ?_⟩
  intro T _ _ _ x y hu hy
  rw [aeval_rename] at hu hy
  let v := fun i => (x + y) (inr (a, i))
  have hxy : (x + y) ∘ index a = Sum.elim (x ∘ inl) v := by
    funext j
    cases j with
    | inr => rfl
    | inl i =>
      have h0 : y (inl i) = 0 := ((W.isUnit_iff _).mpr hu).mul_left_cancel (by
        rw [hy, E, map_zero, mul_zero])
      exact (show x (inl i) + y (inl i) = x (inl i) by rw [h0, add_zero])
  have he (i) : aeval (x ∘ inl) (N a i) = aeval (x ∘ inl) Z * v i := by
    unfold v
    rw [Pi.add_apply, mul_add, hy, E, map_sub, map_mul, aeval_X,
      aeval_rename, aeval_rename, add_sub_cancel]
  rw [waeval_rename, hxy, waeval_rename, others Z N a]
  simp only [map_mul, map_pow, waeval_basePoly, q, aeval_rename, mul_pow]
  rw [← pow_mul, mul_assoc, hf T _ _ hu he, ← mul_assoc]
private lemma witness
    (hZ : Deg 1 C Z)
    (hJ : Deg 1 C (allJ Z N))
    (hE : ∀ i, Deg 1 C (E Z N i))
    {ρ : ℝ} (hsmall : (⌊ρ * D⌋₊ : ℝ) * ((((m+1 : ℕ))) * C) ≤ δ * D)
    (hZ0 : basePoly p (((m+1 : ℕ))) Z ≠ 0)
    (hJ0 : basePoly p (((m+1 : ℕ))) (allJ Z N) ≠ 0)
    (hpoly : HasChartPoly Z N δ m D p) :
    ∃ Ψ : WP I (((m+1 : ℕ))) (ZMod p), Ψ ≠ 0 ∧
      Deg (wt p) ((δ + C + (Fintype.card I + 1)) * D) Ψ ∧
      JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ
        (rename (Prod.map inl id) Ψ) := by
  obtain ⟨F, hF0, hF, reps⟩ := hpoly
  let b := ρ * D
  let Ψ := basePoly p (((m+1 : ℕ))) Z ^ ((((m+1 : ℕ))) * ⌊b⌋₊) * (basePoly p (((m+1 : ℕ))) (allJ Z N) ^ D * F)
  refine ⟨Ψ, mul_ne_zero (pow_ne_zero _ hZ0) (mul_ne_zero (pow_ne_zero _ hJ0) hF0), ?_, ?_⟩
  · refine (((deg_basePoly hZ).pow _).mul (((deg_basePoly hJ).pow _).mul hF)).mono ?_
    rw [Nat.cast_mul]
    linear_combination hsmall
  intro a
  obtain ⟨f, hf, heq⟩ := uncorrected (reps a)
  obtain ⟨R, hR, hj⟩ := retract (hZ.rename (j := inl) fun _ => le_rfl) hE heq b
  refine ⟨R, fun i => ?_, fun ξ hξ => ?_⟩
  · have h1 : (Pi.single i 1 : (I ⊕ (A × I)) → ℝ) ≤ 1 := by
      intro j; simp only [Pi.one_apply, Pi.single_apply]; split <;> simp
    refine (hR _ (Pi.single_nonneg.mpr zero_le_one) h1 _ (hf i)).mono ?_
    unfold cost
    linear_combination hsmall
  · unfold Ψ
    rw [map_mul, map_pow, rename_basePoly]
    apply hj
    · rw [zEval, map_intCast, eval_rename]
      exact isUnit_iff_ne_zero.mpr hξ.1
    · intro i
      rw [zEval, hξ.2 i, Int.cast_zero]
end reps
private lemma eventually_deg {τ : Type} (g : MvPolynomial τ ℤ) :
    ∀ᶠ C in atTop, Deg 1 C g :=
  (eventually_ge_atTop _).mono fun _ h => (Deg.total g).mono h
private lemma supply [Nonempty I] (hrat : RationalCertificate)
    (hZ : Z ≠ 0) (hJ : ∀ a, ((fun a => clearedJacobian Z (N a))) a ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (ρ B : ℝ), 10^6 ≤ m+1 ∧ 0 < ρ ∧ 0 < B ∧
      ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
        let D := T * p ^ m
        ∃ Ψ : WP I (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
          JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ (rename (Prod.map inl id) Ψ) := by
  obtain ⟨m, hm, t, ht, hw⟩ := hrat I A Z N hZ hJ δ hδ (10^6)
  obtain ⟨C, hcZ, hcJ, hcE, hC⟩ := ((eventually_deg Z).and
    ((eventually_deg (allJ Z N)).and ((eventually_all.mpr fun i =>
      eventually_deg (E Z N i)).and (eventually_gt_atTop 0)))).exists
  let s := m + 1
  have hs : 0 < s := Nat.succ_pos _
  let ρ := δ / (s * C)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall (D : ℕ) : (⌊ρ * D⌋₊ : ℝ) * (s * C) ≤ δ * D := by
    have h : 0 < (s : ℝ) * C := by positivity
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) h.le).trans_eq (by
      rw [mul_right_comm, div_mul_cancel₀ δ h.ne'])
  refine ⟨m, ρ, δ + C + (Fintype.card I + 1), hm.trans (Nat.le_succ _), hρ, by positivity,
    frequently_atTop.mpr fun t' => ?_⟩
  refine ⟨t * (t'+1), (Nat.le_succ t').trans (Nat.le_mul_of_pos_left _ ht), ?_⟩
  have hj : allJ Z N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hJ a
  have hf : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply (hf.and_eventually ((hw (t * (t'+1)) (dvd_mul_right ..) (by positivity)).and
    ((eventually_basePoly_ne (m+1) hZ).and (eventually_basePoly_ne (m+1) hj)))).mono
  rintro p ⟨hp, hpw, hpz, hpj⟩
  have h : Fact p.Prime := ⟨hp⟩
  exact ⟨h, witness hcZ hcJ hcE (hsmall _) hpz hpj (hpw h)⟩
open JetObstruction Gauge Real
private lemma account
    (ξ : (I ⊕ (A × I)) → ℤ)
    (hz : eval (ξ ∘ inl) Z ≠ 0)
    (hj : ∀ a, eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) a) ≠ 0)
    (c : Place ℚ → A) (δ : ℝ) :
    (∀ a, eval ξ (q Z N a) ≠ 0) ∧
    mean (fun v =>
      log ((v : Place ℚ).abv (eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) (c v)))) -
      arch v (∑ i, log |(ξ (inr (c v, i)) : ℝ)|)) =
    δ * (∑ i, log (ξ i)) - mean (fun v => charge (q Z N) (cost δ) ξ (c v) v) := by
  let r := eval (ξ ∘ inl) (allJ Z N * Z ^ ((2 * Fintype.card I)))
  have hr : r ≠ 0 := by
    unfold r; rw [map_mul, map_pow, allJ, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => hj a) (pow_ne_zero _ hz)
  have hq (a) : eval ξ (q Z N a) * eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) a) = r := by
    unfold q r
    rw [others Z N a, eval_rename, ← map_mul, mul_right_comm]
  have hq0 (a) : eval ξ (q Z N a) ≠ 0 := left_ne_zero_of_mul ((hq a).trans_ne hr)
  refine ⟨hq0, ?_⟩
  have hl (a) : Light (charge (q Z N) (cost δ) ξ a) :=
    (light_log _).add (light_arch _)
  have hc : Light (fun v => charge (q Z N) (cost δ) ξ (c v) v) :=
    light_iff_eventually.mpr
      ((eventually_all.mpr fun a => (hl a).eventually).mono fun v hv => hv (c v))
  have he := (((hasMean_log (r : ℚ)).add (hasMean_arch (δ * ∑ i, log (ξ i)))).sub hc.hasMean).eq
  rw [zero_add] at he
  refine Eq.trans (congrArg _ ?_) he
  funext v
  have hcost (a) : (∑ i, cost δ a i * log (ξ i)) =
      (∑ i, log (ξ (inr (a, i)))) + δ * ∑ i, log (ξ i) := by
    simp only [cost, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, add_left_inj]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp
  simp only [log_abs, abv_place, charge]
  rw [hcost, arch_add, ← hq (c v), Int.cast_mul, map_mul,
    log_mul (v.abv.ne_zero (Int.cast_ne_zero.mpr (hq0 _)))
      (v.abv.ne_zero (Int.cast_ne_zero.mpr (hj _)))]
  abel
public theorem bound (hrat : RationalCertificate) (hobs : JetObstruction.ArithmeticObstruction) :
    IntegerJacobianBound := by
  intro I A _ _ _ _ _ _ Z N hZ _ hJ ε hε
  let n : ℝ := Fintype.card (I ⊕ (A × I))
  have hn : 0 < 2 * n + 1 := by unfold n; positivity
  let δ := ε / (2 * n + 1)
  have hδ : 0 < δ := div_pos hε hn
  have he : δ * (2 * n + 1) = ε := div_mul_cancel₀ ε hn.ne'
  obtain ⟨m, ρ, B, hm, hρ, hB, hw⟩ := supply Z N hrat hZ hJ δ hδ
  have hc (a : A) (i : I ⊕ (A × I)) : 0 ≤ cost (δ + δ) a i := by
    apply add_nonneg _ (by positivity)
    cases i
    · exact le_rfl
    · rw [Sum.elim_inr]; split <;> simp
  obtain ⟨g, hg, H₀, hbound⟩ := hobs inl Sum.inl_injective (pts Z N) (q Z N)
    (cost (δ + δ)) hc m ρ B hm hρ hB hw δ hδ
  refine ⟨g, H₀, hg, ?_⟩
  intro x y hxg hx0 hy0 hz hj hxy H hH hx hy c
  let ξ := Sum.elim x (Function.uncurry y)
  have hpts : ∀ᶠ p : ℕ in atTop, p.Prime → ξ ∈ pts Z N p := by
    filter_upwards [red_ne hz] with p hp _
    refine ⟨hp, ?_⟩
    rintro (i | ⟨a, i⟩)
    · rw [E, map_zero]
    · rw [E, map_sub, map_mul, eval_rename, eval_rename, eval_X, sub_eq_zero]
      exact hxy a i
  have hξ (i) : |(ξ i : ℝ)| ≤ exp H := by
    rcases i with i | ⟨a, i⟩
    · exact hx i
    · exact hy a i
  obtain ⟨hq, heq⟩ := account Z N ξ hz hj c (δ + δ)
  have h := hbound H hH ξ hpts hξ hxg hq c
  have hlog (i) : log (ξ i) ≤ H := by
    have h0 : ξ i ≠ 0 := by
      rcases i with i | ⟨a, i⟩
      · exact hx0 i
      · exact hy0 a i
    rw [← log_abs, log_le_iff_le_exp (by positivity)]
    exact hξ i
  have hsum : (∑ i, log (ξ i)) ≤ n * H := by
    simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlog i)
  apply heq.trans_le
  linear_combination (δ + δ) * hsum + h + H * he
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

-- OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound
section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
public theorem integerJacobianBound (foInput : OAI.NumberTheory.ABC.FiniteObstruction) : IntegerJacobianBound :=
  have twist : RationalCertificate :=
    rationalCertificate implicitWittTransition Count.long_jets
  Ambient.bound twist (JetObstruction.arithmeticObstruction foInput)
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end

open OAI.NumberTheory.Vojta.Geometry


end

open OAI.NumberTheory.Vojta.Geometry
theorem OMA.solution : OMA.R_Green60_green_60_R4_H1_R1_H2_R1_H2_R1.H4 :=
  fun ho => ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry
    (arithLimitTheorem (Boundary.rational (Jacobian.integerJacobianBound ho)))
    (tensorBound InvariantTheory.tensorPrinciple dlogIsometry)
