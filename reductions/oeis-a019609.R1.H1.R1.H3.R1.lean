import OMAReductions.R_oeis_a019609_R1_H1_R1

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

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

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Scale.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open Filter
section Predicates
variable (h : ℕ → ℕ) (ultra : Ultrafilter ℕ)
public def ScaleModerate (z : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in ultra, ‖z n‖ ≤ (2 : ℝ) ^ (C * h n)
public def ScaleNegligible (z : ℕ → ℂ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n in ultra, ‖z n‖ < (2 : ℝ) ^ (-C * h n)
public def ScaleLight (z : ℕ → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in ultra, z n ∈ F ∧ height (z n) ≤ C * h n
public def ScaleLight' (z : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n in ultra,
    IsAlgebraic ℚ (z n) ∧ (minpoly ℚ (z n)).natDegree ≤ d ∧ height (z n) ≤ C * h n
end Predicates
public structure Scale where
  h : ℕ → ℕ
  pos : ∀ n, 0 < h n
  tends : Tendsto h atTop atTop
  ultra : Ultrafilter ℕ
  ultra_free : (ultra : Filter ℕ) ≤ atTop
  valSeq : (ℕ → ℂ) → ℂ
  valSeq_add {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x + y) = valSeq x + valSeq y
  valSeq_mul {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x * y) = valSeq x * valSeq y
  valSeq_surj (w : ℂ) : ∃ x, ScaleModerate h ultra x ∧ valSeq x = w
  valSeq_eq_zero {x} : ScaleModerate h ultra x →
    (valSeq x = 0 ↔ ScaleNegligible h ultra x)
  ι : ℂ →ₐ[qbar] ℂ
  valSeq_const (x : ℂ) : valSeq (fun _ ↦ x) = ι x
  conj : ℂ ≃+* ℂ
  conj_spec {x} : ScaleModerate h ultra x →
    conj (valSeq x) = valSeq (fun n ↦ star (x n))
  S : IntermediateField qbar ℂ
  S_spec (w : ℂ) :
    w ∈ S ↔ ∃ x, ScaleLight h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w
  S' : IntermediateField qbar ℂ
  S'_spec (w : ℂ) :
    w ∈ S' ↔ ∃ x, ScaleLight' h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w
namespace Scale
variable (σ : Scale)
public abbrev Moderate := ScaleModerate σ.h σ.ultra
public abbrev Negligible := ScaleNegligible σ.h σ.ultra
public abbrev Light := ScaleLight σ.h σ.ultra
public abbrev Light' := ScaleLight' σ.h σ.ultra
public def Rep (x : ℕ → ℂ) (w : ℂ) : Prop := σ.Moderate x ∧ σ.valSeq x = w
end Scale
public def ScaleExistence : Prop :=
  ∀ (h : ℕ → ℕ), (∀ n, 0 < h n) → Tendsto h atTop atTop →
  ∀ ultra : Ultrafilter ℕ, (ultra : Filter ℕ) ≤ atTop →
    ∃ σ : Scale, σ.h = h ∧ σ.ultra = ultra
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.LogCard ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
public def logCard (α : Type*) : ℝ := Real.log (Nat.card α)
variable (α β : Type*)
theorem logCard_nonneg : 0 ≤ logCard α := Real.log_natCast_nonneg _
theorem logCard_pos [Nontrivial α] [Finite α] : 0 < logCard α := by
  let := Fintype.ofFinite α
  apply Real.log_pos
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.one_lt_card
theorem exp_logCard [Nonempty α] [Finite α] : Real.exp (logCard α) = Nat.card α :=
  Real.exp_log (Nat.cast_pos.mpr Nat.card_pos)
theorem card_le_exp_logCard : (Nat.card α : ℝ) ≤ Real.exp (logCard α) := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with h | h
  · rw [h, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · exact (Real.exp_log (Nat.cast_pos.mpr h)).symm.le
variable {α β}
theorem logCard_congr (e : α ≃ β) : logCard α = logCard β := by
  simp only [logCard, Nat.card_congr e]
theorem logCard_le_logCard (h : Nat.card α ≤ Nat.card β) : logCard α ≤ logCard β := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with hz | hp
  · simp only [logCard, hz, Nat.cast_zero, Real.log_zero]
    exact logCard_nonneg β
  · exact Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)
theorem logCard_le_of_injective [Finite β] {f : α → β} (hf : Function.Injective f) :
    logCard α ≤ logCard β :=
  logCard_le_logCard (Nat.card_le_card_of_injective _ hf)
theorem logCard_le_of_surjective [Finite α] {f : α → β} (hf : Function.Surjective f) :
    logCard β ≤ logCard α :=
  logCard_le_logCard (Nat.card_le_card_of_surjective _ hf)
theorem logCard_le_iff_le_exp [Nonempty α] [Finite α] {x : ℝ} :
    logCard α ≤ x ↔ (Nat.card α : ℝ) ≤ Real.exp x :=
  Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)
theorem le_logCard_iff_exp_le [Nonempty α] [Finite α] {x : ℝ} :
    x ≤ logCard α ↔ Real.exp x ≤ (Nat.card α : ℝ) :=
  Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos)
theorem logCard_fin (n : ℕ) : logCard (Fin n) = Real.log n := by
  rw [logCard, Nat.card_fin]
theorem logCard_zmod (n : ℕ) : logCard (ZMod n) = Real.log n := by
  rw [logCard, Nat.card_zmod]
theorem logCard_punit : logCard PUnit = 0 := by simp [logCard]
theorem logCard_unit : logCard Unit = 0 := logCard_punit
variable (α β)
theorem logCard_prod [Nonempty α] [Finite α] [Nonempty β] [Finite β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne'
theorem logCard_fun [Finite α] :
    logCard (α → β) = Nat.card α * logCard β := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  rfl
theorem logCard_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, Nonempty (A i)] [∀ i, Finite (A i)] :
    logCard ((i : ι) → A i) = ∑ i, logCard (A i) := by
  unfold logCard
  rw [Nat.card_pi, Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'
theorem logCard_eq_log_fintype_card [Fintype α] :
    logCard α = Real.log (Fintype.card α) := by
  rw [logCard, Nat.card_eq_fintype_card]
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Mask ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
public abbrev Digs (n e : ℕ) := Fin e → ZMod n × ZMod n
theorem logCard_digs (n e : ℕ) [NeZero n] :
    logCard (Digs n e) = e * (2 * Real.log n) := by
  rw [logCard_fun, Nat.card_fin, logCard_prod, logCard_zmod, two_mul]
public structure Mask (n : ℕ) (I K : Type) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  e : ℕ
  f : ℕ
  c : I → C
  d : I → D
  E : I → Digs n e
  F : I → Digs n f
  μ : K → C → Digs n e
  ν : K → C → D → Digs n f
  inj : Function.Injective (fun i => (c i, d i, E i, F i))
public noncomputable instance _inst_6b60_finC_1 : {n : ℕ} → {I K : Type} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K) → Fintype.{0} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.finC
public noncomputable instance _inst_6b60_finD_2 : {n : ℕ} → {I K : Type} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K) → Fintype.{0} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.finD
public noncomputable instance _inst_6b60_neC_3 : ∀ {n : ℕ} {I K : Type} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K), Nonempty.{1} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.neC
public noncomputable instance _inst_6b60_neD_4 : ∀ {n : ℕ} {I K : Type} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Mask n I K), Nonempty.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Mask.neD
namespace Mask
variable {n : ℕ} {I K : Type} (L : Mask n I K)
public def front (k : K) (i : I) : Digs n L.e × Digs n L.f :=
  (L.E i + L.μ k (L.c i), L.F i + L.ν k (L.c i) (L.d i))
public def back (i : I) : L.C × Digs n L.e :=
  (L.c i, L.E i)
public structure Valid (s : ℕ) (a N : ℝ) : Prop where
  padding : logCard L.C + logCard L.D + logCard (Digs n L.e) + logCard (Digs n L.f)
    ≤ logCard I + (s : ℝ) ^ (-30 : ℤ)
  budget : logCard (Digs n L.e) + logCard (Digs n L.f) ≤ a + N / (s : ℝ)^30
  saving : N / (s : ℝ)^2 ≤ logCard L.D
end Mask
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Matrix
public class Preaffine (X : Type) where
  coords (X) : Subalgebra ℂ (X → ℂ)
export Preaffine (coords)
public def point {X : Type} [Preaffine X] (x : X) : coords X →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (coords X).val
public class Affine (X : Type) [Preaffine X] : Prop where
  fg (X) : (coords X).FG
  bijective_point (X) : Function.Bijective (@point X _)
public def Regular {X Y : Type} [Preaffine X] [Preaffine Y] (f : X → Y) : Prop :=
  ∀ ⦃g : Y → ℂ⦄, g ∈ coords Y → g ∘ f ∈ coords X
public def functionPull {X Y : Type} (f : X → Y) : (Y → ℂ) →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi (fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x))
public def Regular.pull {X Y : Type} [Preaffine X] [Preaffine Y]
    {f : X → Y} (hf : Regular f) : coords Y →ₐ[ℂ] coords X :=
  ((functionPull f).comp (coords Y).val).codRestrict (coords X) fun g => hf g.prop
public instance : Preaffine ℂ where
  coords := Algebra.adjoin ℂ {(id : ℂ → ℂ)}
public instance {X Y : Type} [Preaffine X] [Preaffine Y] : Preaffine (X × Y) where
  coords := (coords X).map (functionPull Prod.fst) ⊔ (coords Y).map (functionPull Prod.snd)
public instance {ι : Type} {X : ι → Type} [∀ i, Preaffine (X i)] : Preaffine (∀ i, X i) where
  coords := ⨆ i : ι, (coords (X i)).map (functionPull (fun x => x i))
public instance {m n X : Type} [Preaffine X] : Preaffine (Matrix m n X) :=
  inferInstanceAs (Preaffine (m → n → X))
public def Preaffine.induced {X Y : Type} [Preaffine Y] (f : X → Y) : Preaffine X where
  coords := (coords Y).map (functionPull f)
public instance {X : Type} [Preaffine X] {p : X → Prop} : Preaffine (Subtype p) :=
  .induced Subtype.val
public instance {X : Type} [Monoid X] [Preaffine X] : Preaffine Xˣ :=
  .induced fun (u : Xˣ) => ((u : X), (↑(u⁻¹) : X))
public def zariski (X : Type) [Preaffine X] : TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range (fun f : coords X => {x | f.val x ≠ 0}))
section
variable {X : Type} [Preaffine X]
public def ZClosed (s : Set X) : Prop := @IsClosed X (zariski X) s
public def ZOpen (s : Set X) : Prop := @IsOpen X (zariski X) s
public def ZConstructible (s : Set X) : Prop := @Topology.IsConstructible X (zariski X) s
public def zClosure (s : Set X) : Set X := @closure X (zariski X) s
public def ZIrreducible (s : Set X) : Prop := @IsIrreducible X (zariski X) s
public def ZConnected (s : Set X) : Prop := @IsConnected X (zariski X) s
public def zdim (s : Set X) : ℕ := (Algebra.trdeg ℂ (coords s)).toNat
end
public abbrev GalC := ℂ ≃+* ℂ
public class HasSigma (X : Type) where
  twist : GalC → X → X
  twist_refl (x : X) : twist (.refl _) x = x
  twist_trans (σ τ : GalC) (x : X) : twist (σ.trans τ) x = twist τ (twist σ x)
export HasSigma (twist twist_refl twist_trans)
public instance : HasSigma ℂ where
  twist σ x := σ x
  twist_refl _ := rfl
  twist_trans _ _ _ := rfl
public instance {X Y : Type} [HasSigma X] [HasSigma Y] : HasSigma (X × Y) where
  twist σ p := (twist σ p.1, twist σ p.2)
  twist_refl _ := Prod.ext (twist_refl _) (twist_refl _)
  twist_trans _ _ _ := Prod.ext (twist_trans _ _ _) (twist_trans _ _ _)
public instance {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] : HasSigma (∀ i, X i) where
  twist σ x i := twist σ (x i)
  twist_refl _ := funext fun _ => twist_refl _
  twist_trans _ _ _ := funext fun _ => twist_trans _ _ _
public instance {m n X : Type} [HasSigma X] : HasSigma (Matrix m n X) :=
  inferInstanceAs (HasSigma (m → n → X))
public instance : HasSigma ℂˣ where
  twist σ u := Units.map σ.toRingHom.toMonoidHom u
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl
public instance {n : Type} [Fintype n] [DecidableEq n] : HasSigma (GL n ℂ) where
  twist σ g := GeneralLinearGroup.map σ.toRingHom g
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl
public def Fixes (σ : GalC) (K : Type) [Field K] [Algebra K ℂ] : Prop :=
  ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ x
section
variable (K : Type) [Field K] [Algebra K ℂ]
variable {X Y : Type} [HasSigma X] [HasSigma Y]
public def IsRationalPoint (x : X) : Prop :=
  ∀ σ : GalC, Fixes σ K → twist σ x = x
public def DefinedOver (s : Set X) : Prop :=
  ∀ σ : GalC, Fixes σ K → MapsTo (twist σ) s s
public def EquivariantOver (f : X → Y) : Prop :=
  ∀ σ : GalC, Fixes σ K → ∀ x, twist σ (f x) = f (twist σ x)
public def RationalOn {s : Set X} (f : s → Y) : Prop :=
  ∀ σ : GalC, Fixes σ K → ∀ (x : X) hx hx', twist σ (f ⟨x, hx⟩) = f ⟨twist σ x, hx'⟩
variable [Preaffine X]
public def zClosureOver (s : Set X) : Set X :=
  zClosure (⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' s)
public def rcoords (s : Set X) : Subalgebra K (s → ℂ) where
  carrier := {f | f ∈ coords s ∧ RationalOn K f}
  add_mem' {_ _} hf hg :=
    ⟨(coords s).add_mem hf.1 hg.1, fun σ h x hx hx' =>
      (map_add σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  mul_mem' {_ _} hf hg :=
    ⟨(coords s).mul_mem hf.1 hg.1, fun σ h x hx hx' =>
      (map_mul σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  algebraMap_mem' k := ⟨(coords s).algebraMap_mem (algebraMap K ℂ k),
    fun _ h _ _ _ => h k⟩
end
public class RationalFrame (X : Type) [Preaffine X] [HasSigma X] : Prop where
  generated (X) : coords X ≤ Algebra.adjoin ℂ {f | f ∈ coords X ∧ EquivariantOver ℚ f}
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.MatrixField ===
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

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.CharObstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential
open Matrix Groups Arith
variable {n : Type} [Fintype n] [DecidableEq n]
public structure CharObstructionAt
    (G : Subgroup (GL n ℂ)) (p : G)
    (ι : ℂ →ₐ[qbar] ℂ) (K : IntermediateField qbar ℂ) : Prop where
  generic : zClosureOver K {GeneralLinearGroup.map ι.toRingHom p.val} = (G : Set (GL n ℂ))
  obstruction (β : qbar)
    (H : IsAlgebraic ↥(K ⊔ (matrixField qbar p.val).map ι) (ι (Complex.exp β))) :
    ∃ (a : ℕ), 0 < a ∧ ∃ (χ : G →* ℂˣ), Regular χ ∧ RationalOn qbar χ ∧
      IsAlgebraic K (ι ((Complex.exp β)^a / (χ p : ℂ)))
public def CharObstruction (G : Subgroup (GL n ℂ)) (p : G) : Prop :=
  ∀ (σ : Scale) (K : IntermediateField qbar ℂ), K ≤ σ.S →
    CharObstructionAt G p σ.ι K
public def TorsorCharObstruction (G : Subgroup (GL n ℂ)) (P : GL n ℂ) : Prop :=
  ∀ (p : G), IsRationalPoint qbar (P * p.val⁻¹) → CharObstruction G p
end OAI.NumberTheory.Transcendence.Exponential
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness ===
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

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Cancel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Groups Arith
public def Cancels {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ) : Prop :=
  ∀ (σ : Scale) (M : GL ι ℂ), (∀ i j, M i j ∈ σ.S) →
  ∀ {ν : Type} [Fintype ν] (z : ν → ℂ), (∀ j, z j ∈ σ.S) →
  ∀ (β : qbar) (a : ℂ), a ∈ σ.S →
  ∀ (x : Coord ι ν → ℂ) (y : ℂ),
    x = glueCoords (M.val * P.val.map σ.ι) z →
    y = a * σ.ι (Complex.exp β) →
    Witness G x y → False
public def CancelToChar : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℂ)) (P : GL ι ℂ),
    ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
    DefinedOver qbar (G : Set (GL ι ℂ)) →
    Cancels G P → TorsorCharObstruction G P
end OAI.NumberTheory.Transcendence.Exponential.Displacement
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Basic ===
section
section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
public structure Board where
  s : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  U : ℕ
  L : ℕ
  stride : ℕ
  ib : ℕ
  r : ℕ
  c : ℕ
  I : Option (Fin ib) → Type
  W : Type
  M : Type
  T : (i : Option (Fin ib)) → Fin L → Matrix W (I i) ℤ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  [nz_ib : NeZero ib]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
  [finI : ∀ i, Fintype (I i)]
  [finW : Fintype W]
  [finM : Fintype M]
  [decI : ∀ i, DecidableEq (I i)]
  [decW : DecidableEq W]
  [decM : DecidableEq M]
  [neI : ∀ i, Nonempty (I i)]
namespace Board
public noncomputable instance _inst_86a6_nz_s_1 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.s := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_s
public noncomputable instance _inst_86a6_nz_b_2 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.b := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_b
public noncomputable instance _inst_86a6_nz_n_3 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.n := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_n
public noncomputable instance _inst_86a6_nz_m_4 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_m
public noncomputable instance _inst_86a6_nz_U_5 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_U
public noncomputable instance _inst_86a6_nz_L_6 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.L := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_L
public noncomputable instance _inst_86a6_nz_stride_7 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.stride := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_stride
public noncomputable instance _inst_86a6_nz_ib_8 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.ib := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_ib
public noncomputable instance _inst_86a6_nz_r_9 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.r := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_r
public noncomputable instance _inst_86a6_nz_c_10 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board), NeZero.{0} self.c := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.nz_c
public noncomputable instance _inst_86a6_finI_11 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → (i : Option.{0} (Fin self.ib)) → Fintype.{0} (self.I i) := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.finI
public noncomputable instance _inst_86a6_finW_12 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → Fintype.{0} self.W := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.finW
public noncomputable instance _inst_86a6_finM_13 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → Fintype.{0} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.finM
public noncomputable instance _inst_86a6_decI_14 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → (i : Option.{0} (Fin self.ib)) → DecidableEq.{1} (self.I i) := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.decI
public noncomputable instance _inst_86a6_decW_15 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → DecidableEq.{1} self.W := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.decW
public noncomputable instance _inst_86a6_decM_16 : (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) → DecidableEq.{1} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.decM
public noncomputable instance _inst_86a6_neI_17 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Board) (i : Option.{0} (Fin self.ib)), Nonempty.{1} (self.I i) := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.neI
open scoped Matrix
variable (B : Board)
public abbrev Island := Option (Fin B.ib)
public abbrev Slot := Fin B.L
public abbrev Row := Fin B.r
public abbrev Col := Fin B.c
public abbrev Cell := B.Row × B.Col
public def pos (i : B.Island) (k : B.Slot) : ℕ :=
  k.val * B.stride + i.elim 0 (fun j => j.val + 1)
public abbrev Pad := (i : B.Island) → (B.M → ZMod B.n) → B.I i → ZMod B.n
public abbrev Label := (B.W → ZMod B.n) × (B.M → ZMod B.n)
public abbrev Sig := B.Cell → B.Label
public abbrev Arg (i : B.Island) := B.Cell → B.I i → Fin B.U
public abbrev Reads (i : B.Island) := B.Cell → B.I i → ZMod B.n
public abbrev Ia := B.Cell × B.I none
public abbrev Ib := (j : Fin B.ib) × B.Cell × B.I (some j)
public abbrev PayloadA := B.Ia → Fin B.m
public abbrev PayloadB := B.Ib → Fin B.m
public abbrev RailA := B.Ia → Fin B.U
public abbrev RailB := B.Ib → Fin B.U
public noncomputable def probe (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Label) :
    B.I i → ZMod B.n :=
  z.1 ᵥ* (B.T i k).map (fun a => (a : ZMod B.n)) + pad i z.2
public noncomputable def reads (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Sig) : B.Reads i :=
  fun x => B.probe pad i k (z x)
public def Reference (pad : B.Pad) : Prop :=
  ∃ t > 0, ∀ k : B.Slot, ∃ e : B.Sig ≃ ((i : B.Island) → B.Reads i) × Fin t,
    ∀ z i, (e z).1 i = B.reads pad i k z
theorem nonempty_ib : Nonempty B.Ib :=
  ⟨⟨0, Classical.choice inferInstance⟩⟩
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Valid ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board
variable (B : Board)
public def payloadA : ℝ := logCard B.PayloadA
public def payloadB : ℝ := logCard B.PayloadB
public def N : ℝ := B.payloadA + B.payloadB
public def Masked (pad : B.Pad) : Prop :=
  ∃ C : Braid.Mask B.n B.Sig B.Slot, C.Valid B.s B.payloadA B.N ∧
    (∀ k z z', C.front k z = C.front k z' →
      B.reads pad none k z = B.reads pad none k z') ∧
    (∀ i k z z', C.back z = C.back z' →
      B.reads pad (some i) k z = B.reads pad (some i) k z')
public structure Valid : Prop where
  s_low : 2 ≤ B.s
  b_low : B.s ^ 100000000 ≤ B.b
  L_eq : B.L = B.s ^ 100000000
  r_eq : B.r = 2 * B.b ^ 10000
  c_eq : B.c = B.b ^ 500
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_le : B.ib ≤ B.s
  n_low : (B.b : ℝ) ^ 100 ≤ Real.log B.n
  n_high : Real.log B.n ≤ (B.b : ℝ) ^ 101
  m_dvd : B.m ∣ B.n
  m_low : 2 ≤ B.m
  m_lt_U : B.m < B.U
  U_lt_n : B.U < B.n
  m_gap : Real.log B.n - Real.log B.m ≤ (B.b : ℝ) ^ 60
  U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.n - Real.log B.U
  m_U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.U - Real.log B.m
  card_W : Nat.card B.W ≤ B.b
  card_M : Nat.card B.M ≤ B.b
  card_I (i : B.Island) : Nat.card (B.I i) ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
  N_pos : 0 < B.N
  N_s : (B.s : ℝ) ^ 100000000 ≤ B.N
  N_low : (B.r : ℝ) * B.c * (B.b : ℝ) ^ 99 ≤ B.N
  N_high : B.N ≤ (B.b : ℝ) ^ 10610
  log_N : Real.log B.N ≤ Real.log B.n / (B.s : ℝ) ^ 30
  logCard_sig : logCard B.Sig ≤ B.N * (1 + (B.s : ℝ) ^ (-30 : ℤ))
  U_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.U / B.n ≤
    (B.s : ℝ) ^ (-3000000 : ℤ)
  m_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.m / B.U ≤
    (B.s : ℝ) ^ (-100 : ℤ)
  log_U : Real.log B.U ≤ 2 * Real.log B.m
end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
end
end
end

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

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Arith Filter
open scoped Matrix
public structure Seed (B : Board) where
  F : IntermediateField ℚ ℂ
  K : IntermediateField ℚ ℂ
  [nfF : NumberField F]
  [nfK : NumberField K]
  α : Scale
  β : qbar
  ι : Type
  [dec : DecidableEq ι]
  [fin : Fintype ι]
  V : Vertex F ι
  d : ℕ
  x : ι → ℤ
  M : (i : B.Island) → B.I i → Matrix (B.I i) (Mon ι d) ℤ
  ev : B.W → ℂ
  u : (i : B.Island) → B.Slot → B.I i → Mon ι d → ℂ
  β_mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ B.b, V.HasDecks False 1 c
  card_ι : Nat.card ι ≤ B.b
  card_Mon : Nat.card (Mon ι d) ≤ B.b
  d_le : d ≤ B.b
  x_le (t) : (x t).natAbs ≤ B.b
  M_le (i j a m) : |(M i j a m : ℝ)| ≤ Real.exp B.b
  ev_indep : LinearIndependent ℚ ev
  u_light (i k j m) :
    ∃ v, α.Light v ∧ α.Rep v (u i k j m) ∧ ∀ᶠ r in α.ultra, v r ∈ K
  law (i k j) :
    (α.ι (Complex.exp β)) ^ B.pos i k •
        (u i k j ᵥ* affMat d (V.P.val.map α.ι) 0) =
      (ev ᵥ* (B.T i k).map (Int.castRingHom ℂ)) ᵥ* (M i j).map (Int.castRingHom ℂ)
namespace Seed
public noncomputable instance _inst_8f3b_dec_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B) → DecidableEq.{1} self.ι := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.dec
public noncomputable instance _inst_8f3b_fin_2 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B) → Fintype.{0} self.ι := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.fin
public noncomputable instance _inst_8f3b_nfF_3 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B), NumberField.{0} ↥self.F := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.nfF
public noncomputable instance _inst_8f3b_nfK_4 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} (self : OAI.NumberTheory.Transcendence.Exponential.Lift.Seed B), NumberField.{0} ↥self.K := @_root_.OAI.NumberTheory.Transcendence.Exponential.Lift.Seed.nfK
variable {B : Board} (S : Seed B)
public def Activates {n : ℕ} (κ : (ZMod n)ˣ) : Prop :=
  ∀ i j, (S.M i j).map (Int.castRingHom (ZMod n)) *ᵥ
      evalVec S.d (fun t => (S.x t : ZMod n)) =
    Pi.single j (κ : ZMod n)
public def Rel {n : ℕ} [NeZero n] (σ : GK S.F) (τ : (ZMod n)ˣ) (i : B.Island)
    (a a' : B.I i → ZMod n) : Prop :=
  ∀ j,
    (a ᵥ* (S.M i j).map (Int.castRingHom (ZMod n))) ᵥ*
        affMat S.d (S.V.galMod n σ)⁻¹.val 0 =
      (τ : ZMod n) • (a' ᵥ* (S.M i j).map (Int.castRingHom (ZMod n)))
public def Saves (pad : B.Pad) : Prop :=
  Often (B.s : ℝ)⁻¹ fun σ =>
    σ ∈ GK S.K ∧ ∃ h : σ ∈ GK S.F, ∃ (pad' : B.Pad) (τ : (ZMod B.n)ˣ),
      B.Masked pad' ∧ ∀ i t, S.Rel ⟨σ, h⟩ τ i (pad i t) (pad' i t)
end Seed
public def NoLift : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ (S : Seed B) (κ : (ZMod B.n)ˣ), S.Activates κ →
      ∀ pad, B.Reference pad → S.Saves pad → False
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Packet ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board
open scoped Matrix
variable (B : Board)
public def push {q : ℕ} (i : B.Island) (k : B.Slot) (v : B.W → ZMod q) : B.I i → ZMod q :=
  v ᵥ* (B.T i k).map (fun a => (a : ZMod q))
public def InF {q : ℕ} (F : Finset B.W) (k : B.Slot) (u : B.I none → ZMod q) : Prop :=
  ∃ v : B.W → ZMod q, (∀ w, w ∉ F → v w = 0) ∧ B.push none k v = u
public structure Packet (q : ℕ) (Γ : Type) [One Γ] where
  F : Finset B.W
  d : Γ → B.M → B.I none → ZMod q
  b : Γ → B.M → B.I none → ZMod q
  surj_A (k) (r : B.I none → ZMod q) : ∃ v, B.push none k v = r
  surj_B (k) (r : (i : Fin B.ib) → B.I (some i) → ZMod q) :
    ∃ v, ∀ i, B.push (some i) k v = r i
  zero_B (k) (v : B.W → ZMod q) : (∀ w, w ∉ F → v w = 0) → ∀ i, B.push (some i) k v = 0
  fill_A (k) (r : B.I none → ZMod q) :
    ∃ t : B.M → ZMod q, B.InF F k (r - ∑ x, t x • d 1 x)
  absorbed_A (k x) : B.InF F k (b 1 x)
public def Packet.Good {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
    (σ : Γ) (x : B.M) : Prop :=
  ∃ a : ZMod q, ∀ k, B.InF P.F k (P.d σ x + a • P.b σ x)
public structure Model (C e d d' : ℕ) : Prop where
  e_pos : 0 < e
  e_le : e ≤ C
  d_le : d ≤ d'
  d_gap : (d' - d) * B.s ^ 100 ≤ d
  b_low : B.s ^ 100000000 ≤ B.b
  b_high : B.b ≤ B.s ^ C
  L_eq : B.L = B.s ^ 100000000
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_eq : B.ib = 2 * e
  card_M : Nat.card B.M = d
  card_W : Nat.card B.W = (2 * e ^ 2 + e) * d'
  card_A : Nat.card (B.I none) = (e + 1) * d
  card_B (i) : Nat.card (B.I (some i)) = e * d
  width : Nat.card B.W ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Local ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Function
public def Shiftable {X Y : Type*} [Add Y] (f : X → Y) : Prop :=
  ∀ y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y
namespace Board
section
variable (B : Board)
public abbrev Tag (q : ℕ) := (B.W → ZMod q) × (B.M → ZMod q)
public def pL (q : ℕ) (k : B.Slot) (i : B.Island) :
    (B.W → ZMod q) →ₗ[ZMod q] (B.I i → ZMod q) :=
  Matrix.vecMulLinear ((B.T i k).map (fun a => (a : ZMod q)))
end
namespace Packet
variable {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
public def tooth (σ : Γ) (x : B.M) (r : ZMod q) : B.I none → ZMod q :=
  r • P.d σ x + r ^ 2 • P.b σ x
public def foam (σ : Γ) (i : B.Island) (t : B.M → ZMod q) : B.I i → ZMod q :=
  Option.rec (motive := fun j => B.I j → ZMod q)
    (∑ x, P.tooth σ x (t x)) (fun _ => 0) i
public def tests (σ : Γ) (k : B.Slot) (z : B.Tag q) (i : B.Island) :
    B.I i → ZMod q :=
  B.push i k z.1 + P.foam σ i z.2
public def fRows : Submodule (ZMod q) (B.W → ZMod q) :=
  Submodule.pi {w | w ∉ P.F} (fun _ => ⊥)
public def imageF (k : B.Slot) := P.fRows.map (B.pL q k none)
theorem inF {k} {r : B.I none → ZMod q} (h : B.InF P.F k r) : r ∈ P.imageF k :=
  h
public def lin : (B.M → ZMod q) →ₗ[ZMod q] (B.I none → ZMod q) where
  toFun t := ∑ x, t x • P.d 1 x
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum]
theorem foam_mod (k) (t : B.M → ZMod q) :
    P.foam 1 none t - P.lin t ∈ P.imageF k := by
  change (∑ x, (t x • P.d 1 x + _)) - ∑ x, t x • P.d 1 x ∈ _
  rw [Finset.sum_add_distrib, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (P.inF (P.absorbed_A k x))
theorem tests_shiftable (k : B.Slot) : Shiftable (P.tests 1 k) := by
  intro y
  obtain ⟨w, hw⟩ := P.surj_B k (fun i => y (some i))
  let r := y none - B.pL q k none w
  obtain ⟨t, ht⟩ := P.fill_A k r
  have ht' : r - P.lin t ∈ P.imageF k := P.inF ht
  have corr (s) : r + P.foam 1 none s - P.foam 1 none (s+t) ∈ P.imageF k := by
    convert (P.imageF k).sub_mem ((P.imageF k).add_mem ht' (P.foam_mod k s))
      (P.foam_mod k (s+t)) using 1
    rw [map_add]
    abel
  choose v hv hc using corr
  refine ⟨{
    toFun z := (z.1 + (w + v z.2), z.2+t)
    invFun z := (z.1 - (w + v (z.2-t)), z.2-t)
    left_inv _ := by simp
    right_inv _ := by simp
  }, ?_⟩
  rintro ⟨a,s⟩
  funext i
  change B.pL q k i (a + (w + v s)) + P.foam 1 i (s+t) =
    B.pL q k i a + P.foam 1 i s + y i
  rw [map_add, map_add]
  cases i with
  | none =>
    rw [hc]
    unfold r
    abel
  | some i =>
    have hc₁ : B.pL q k (some i) w = _ := hw i
    have hc₂ : B.pL q k (some i) (v s) = 0 := P.zero_B k _ (hv s) i
    rw [hc₁, hc₂]
    simp only [foam, add_zero]
section linear
open Submodule
open Module (finrank)
variable {K V A I : Type*} [Field K] [Finite K] [Fintype I]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup A] [Module K A] [Finite A]
theorem avoid (p : I → Submodule K V) (hp : ∀ i, p i ≠ ⊤) (hK : Nat.card I < Nat.card K) :
    ∃ v : V, ∀ i, v ∉ p i := by
  by_contra! h
  have low : Nat.card V ≤ Nat.card ((i : I) × p i) := by
    apply Nat.card_le_card_of_surjective (fun x => x.2.1)
    intro v
    obtain ⟨i, hi⟩ := h v
    exact ⟨⟨i, v, hi⟩, rfl⟩
  rw [Nat.card_sigma] at low
  exact lt_irrefl _ (calc
    Nat.card V * Nat.card K ≤ ∑ i, Nat.card (p i) * Nat.card K := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ low
    _ ≤ ∑ _ : I, Nat.card V := Finset.sum_le_sum fun i _ => by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := p i),
        Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_succ]
      exact Nat.pow_le_pow_right Nat.card_pos (finrank_lt (hp i))
    _ = Nat.card V * Nat.card I := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hK Nat.card_pos)
theorem grow [Nonempty I]
    (g : I → V →ₗ[K] A) (hg : ∀ i, Surjective (g i)) (hK : Nat.card I < Nat.card K)
    (F : Submodule K V) (m : ℕ) (hV : finrank K F + m ≤ finrank K V)
    (hA : ∀ i, finrank K A ≤ finrank K (F.map (g i)) + m) :
    ∃ D ≥ F, finrank K D = finrank K F + m ∧ ∀ i, D.map (g i) = ⊤ := by
  classical
  induction m generalizing F with
  | zero =>
    exact ⟨F, le_rfl, rfl, fun i =>
      eq_top_of_finrank_eq ((finrank_le _).antisymm (hA i))⟩
  | succ m ih =>
    have hF : F ≠ ⊤ := by intro e; rw [e, finrank_top] at hV; omega
    let p i := if F.map (g i) = ⊤ then F else (F.map (g i)).comap (g i)
    have hp i : p i ≠ ⊤ := by
      unfold p; split
      · exact hF
      · rename_i e
        intro h
        apply e
        have t := map_comap_eq_of_surjective (hg i) (F.map (g i))
        rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr (hg i)] at t
        exact t.symm
    obtain ⟨v, hv⟩ := avoid p hp hK
    have hvF : v ∉ F := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have hFi : F ≤ p i := by
        unfold p; split
        · exact le_rfl
        · exact map_le_iff_le_comap.mp le_rfl
      exact fun h => hv i (hFi h)
    have hdim : finrank K ↥(F ⊔ K ∙ v) + m = finrank K F + (m+1) := by
      rw [finrank_sup_span_singleton hvF]; omega
    have hu i : finrank K A ≤ finrank K ((F ⊔ K ∙ v).map (g i)) + m := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      by_cases e : F.map (g i) = ⊤
      · rw [e, top_sup_eq, finrank_top]
        exact Nat.le_add_right _ _
      · have h := hv i
        rw [show p i = _ from if_neg e] at h
        have h' : g i v ∉ F.map (g i) := h
        rw [finrank_sup_span_singleton h']
        specialize hA i
        omega
    obtain ⟨D, hD, hd, h⟩ := ih _ (hdim.trans_le hV) hu
    exact ⟨D, le_trans le_sup_left hD, hd.trans hdim, h⟩
omit [Finite K] in
theorem splitFlag (F D : Submodule K V) (h : F ≤ D)
    (e f : ℕ) (hf : finrank K F = f) (hd : finrank K D = finrank K F + e) :
    ∃ (R : Submodule K V) (l : (R × (Fin e → K) × (Fin f → K)) ≃ₗ[K] V),
      (∀ v ∈ D, ∃ a b, l (0,a,b) = v) ∧
      (∀ v, v ∈ F ↔ ∃ b, l (0,0,b) = v) := by
  let F' := F.comap D.subtype
  have hf' : finrank K F' = f := (comapSubtypeEquivOfLe h).finrank_eq.trans hf
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl F'
  have he : finrank K E = e := by
    have := finrank_add_eq_of_isCompl hE
    omega
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl D
  let r : (Fin e → K) ≃ₗ[K] E := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, he])
  let s : (Fin f → K) ≃ₗ[K] F' := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hf'])
  let t := (r.prodCongr s).trans (prodEquivOfIsCompl E F' hE.symm)
  let l := ((LinearEquiv.refl K R).prodCongr t).trans (prodEquivOfIsCompl R D hR.symm)
  have lt a b : l (0,a,b) = (t (a,b) : V) := zero_add _
  have ts b : t (0,b) = (s b : D) := by
    change (r 0 : D) + (s b : D) = _
    rw [map_zero, coe_zero, zero_add]
  refine ⟨R, l, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨a,b⟩, heq⟩ := t.surjective ⟨v,hv⟩
    exact ⟨a, b, by rw [lt, heq]⟩
  · intro v; constructor
    · intro hv
      obtain ⟨b, heq⟩ := s.surjective ⟨⟨v,h hv⟩, hv⟩
      exact ⟨b, by rw [lt, ts, heq]⟩
    · rintro ⟨b,rfl⟩
      rw [lt, ts]
      exact (s b).2
end linear
theorem rank_fRows [Fact q.Prime] : Module.finrank (ZMod q) P.fRows = P.F.card := by
  let e : P.fRows ≃ₗ[ZMod q] (P.F → ZMod q) := {
    toFun v x := v.1 x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun a := ⟨fun w => if h : w ∈ P.F then a ⟨w,h⟩ else 0, by
      intro w hw
      exact dif_neg hw⟩
    left_inv v := by
      ext w
      by_cases h : w ∈ P.F
      · exact dif_pos h
      · exact (dif_neg h).trans (Eq.symm (v.2 w h))
    right_inv a := funext fun w => dif_pos w.2
  }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
public abbrev Rack (q n : ℕ) := Fin n → ZMod q
open Module (finrank) in
theorem grow_F [Fact q.Prime] {e f : ℕ} (hq : B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) :
    ∃ (R : Submodule (ZMod q) (B.W → ZMod q))
      (l : (R × Rack q e × Rack q f) ≃ₗ[ZMod q] (B.W → ZMod q)),
      (∀ k y, ∃ a b, B.pL q k none (l (0,a,b)) = y) ∧
      (∀ v, v ∈ P.fRows ↔ ∃ b, l (0,0,b) = v) := by
  have hq' : Nat.card B.Slot < Nat.card (ZMod q) := by rwa [Nat.card_fin, Nat.card_zmod]
  have hf' := P.rank_fRows.trans hf
  have hV' : finrank (ZMod q) P.fRows + e ≤ finrank (ZMod q) (B.W → ZMod q) := by
    rwa [hf', Module.finrank_pi, ← Nat.card_eq_fintype_card]
  have hA k : finrank (ZMod q) (B.I none → ZMod q) ≤
      finrank (ZMod q) (P.imageF k) + e := by
    have h : P.imageF k ⊔ P.lin.range = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨t,ht⟩ := P.fill_A k y
      exact Submodule.mem_sup.mpr
        ⟨y - P.lin t, P.inF ht, P.lin t, ⟨_,rfl⟩, sub_add_cancel ..⟩
    have hsum := (P.imageF k).finrank_sup_add_finrank_inf_eq P.lin.range
    rw [h, finrank_top] at hsum
    have hle := P.lin.finrank_range_le
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, he] at hle
    omega
  obtain ⟨D,hD,hd,hg⟩ := grow (fun k => B.pL q k none) P.surj_A hq' P.fRows e hV' hA
  obtain ⟨R,l,hl,hl'⟩ := splitFlag _ _ hD e f hf' hd
  refine ⟨R,l,fun k y => ?_,hl'⟩
  have : y ∈ D.map (B.pL q k none) := by rw [hg]; exact trivial
  obtain ⟨v,hv,rfl⟩ := this
  obtain ⟨a,b,rfl⟩ := hl v hv
  exact ⟨a,b,rfl⟩
open scoped Classical in
public def win (σ : Γ) (x : B.M) : ℝ := if P.Good σ x then 1 else 0
public structure SplitBit (σ : Γ) (x : B.M) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  dec : C → D → ZMod q
  surj (y) : ∃ c d, dec c d = y
  diff (c d d' k) :
    P.tooth σ x (dec c d) - P.tooth σ x (dec c d') ∈ P.imageF k
  cost : logCard C + logCard D ≤ logCard (ZMod q) + 2 / q
  hidden : logCard D = P.win σ x * Real.log 2
noncomputable local instance _linst_59a0_finC_1 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {σ : Γ} → {x : B.M} → (self : P.SplitBit σ x) → Fintype.{0} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.finC
noncomputable local instance _linst_59a0_neC_2 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {σ : Γ} {x : B.M} (self : P.SplitBit σ x), Nonempty.{1} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.neC
noncomputable local instance _linst_59a0_finD_3 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {σ : Γ} → {x : B.M} → (self : P.SplitBit σ x) → Fintype.{0} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.finD
noncomputable local instance _linst_59a0_neD_4 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {σ : Γ} {x : B.M} (self : P.SplitBit σ x), Nonempty.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.SplitBit.neD
theorem tooth_transfer (σ : Γ) (x : B.M) (a r r' : ZMod q) (k : B.Slot)
    (ha : B.InF P.F k (P.d σ x + a • P.b σ x)) (hr : r = r' ∨ r+r' = a) :
    P.tooth σ x r - P.tooth σ x r' ∈ P.imageF k := by
  rcases hr with rfl | rfl
  · rw [sub_self]; exact Submodule.zero_mem _
  convert (P.imageF k).smul_mem (r - r') (P.inF ha) using 1
  rw [tooth, tooth, smul_add, smul_smul, mul_comm (r-r'), ← sq_sub_sq,
    sub_smul, sub_smul]
  abel
public def branch (b : ZMod q) (i : Fin (q/2+1)) (d : Bool) : ZMod q :=
  if d then b + i.val else b - i.val
theorem branch_surj [NeZero q] (b y : ZMod q) : ∃ i d, branch b i d = y := by
  by_cases h : (y-b).val < q/2+1
  · exact ⟨⟨_,h⟩, true, by simp [branch]⟩
  have : NeZero (y-b) := ⟨by intro e; simp [e] at h⟩
  have h' : (-(y-b)).val < q/2+1 := by rw [ZMod.val_neg_of_ne_zero]; omega
  exact ⟨⟨_,h'⟩, false, by simp [branch]⟩
theorem branch_cost [NeZero q] :
    logCard (Fin (q/2+1)) + logCard Bool ≤ logCard (ZMod q) + 2 / q := by
  rw [← logCard_prod, logCard_zmod, logCard_eq_log_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ ≤ Real.log (q+2) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show (q/2+1)*2 ≤ q+2 by omega)
    _ ≤ _ := by
      rw [← sub_le_iff_le_add', ← Real.log_div (by positivity) hq.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_div, div_self hq.ne', add_sub_cancel_left]
theorem branch_flip (b : ZMod q) (i : Fin (q/2+1)) (d d' : Bool) :
    branch b i d = branch b i d' ∨ branch b i d + branch b i d' = b+b := by
  cases d <;> cases d'
  · exact Or.inl rfl
  · right; change b - _ + (b + _) = _; abel
  · right; change b + _ + (b - _) = _; abel
  · exact Or.inl rfl
theorem splitBit [Fact q.Prime] (hq : 2 < q) (σ : Γ) (x : B.M) :
    Nonempty (P.SplitBit σ x) := by
  by_cases h : P.Good σ x
  · obtain ⟨a, ha⟩ := id h
    have : NeZero (2 : ZMod q) := ⟨by
      have := ZMod.val_natCast_of_lt hq
      rw [Nat.cast_ofNat] at this
      intro e
      simp [e] at this⟩
    exact ⟨{
      C := Fin (q/2+1)
      D := Bool
      dec := branch (a/2)
      surj := branch_surj _
      diff c d d' k := P.tooth_transfer _ _ a _ _ k (ha k) (by
        exact (branch_flip (a/2) c d d').imp_right fun ht => ht.trans (add_halves a))
      cost := branch_cost
      hidden := by rw [win, if_pos h, logCard_eq_log_fintype_card]; simp
    }⟩
  · exact ⟨{
      C := ZMod q
      D := Unit
      dec c _ := c
      surj y := ⟨y, (), rfl⟩
      diff _ _ _ _ := by rw [sub_self]; exact Submodule.zero_mem _
      cost := by rw [logCard_unit]; gcongr; positivity
      hidden := by rw [win, if_neg h, zero_mul, logCard_unit]
    }⟩
public structure Codec (e f : ℕ) (σ : Γ) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  c : B.Tag q → C
  d : B.Tag q → D
  E : B.Tag q → Rack q e
  F : B.Tag q → Rack q f
  μ : B.Slot → C → Rack q e
  ν : B.Slot → C → D → Rack q f
  inj {z z'} : c z = c z' → d z = d z' → E z = E z' → F z = F z' → z = z'
  front (k z z') :
    E z + μ k (c z) = E z' + μ k (c z') →
    F z + ν k (c z) (d z) = F z' + ν k (c z') (d z') →
    P.tests σ k z none = P.tests σ k z' none
  back (i k z z') :
    c z = c z' → E z = E z' →
    P.tests σ k z (some i) = P.tests σ k z' (some i)
  cost :
    logCard C + logCard D + logCard (Rack q e) + logCard (Rack q f) ≤
      logCard (B.Tag q) + Nat.card B.M * (2 / q)
  hidden : logCard D = (∑ x, P.win σ x) * Real.log 2
public noncomputable instance _inst_59a0_finC_5 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {e f : ℕ} → {σ : Γ} → (self : P.Codec e f σ) → Fintype.{0} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.finC
public noncomputable instance _inst_59a0_neC_6 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {e f : ℕ} {σ : Γ} (self : P.Codec e f σ), Nonempty.{1} self.C := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.neC
public noncomputable instance _inst_59a0_finD_7 : {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} → {q : ℕ} → {Γ : Type} → [inst : One.{0} Γ] → {P : B.Packet q Γ} → {e f : ℕ} → {σ : Γ} → (self : P.Codec e f σ) → Fintype.{0} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.finD
public noncomputable instance _inst_59a0_neD_8 : ∀ {B : OAI.NumberTheory.Transcendence.Exponential.Probe.Board} {q : ℕ} {Γ : Type} [inst : One.{0} Γ] {P : B.Packet q Γ} {e f : ℕ} {σ : Γ} (self : P.Codec e f σ), Nonempty.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Board.Packet.Codec.neD
theorem codec [Fact q.Prime] {e f : ℕ} (hq : max 2 B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) (σ : Γ) :
    Nonempty (P.Codec e f σ) := by
  classical
  obtain ⟨R,l,hD,hF⟩ := P.grow_F (max_lt_iff.mp hq).2 he hf hV
  let L x := Classical.choice (P.splitBit (max_lt_iff.mp hq).1 σ x)
  let C' := (x : B.M) → (L x).C
  let C := R × C'
  let D := (x : B.M) → (L x).D
  choose code bit section_eq using fun x => (L x).surj
  let c (z : B.Tag q) : C := ((l.symm z.1).1, fun x => code x (z.2 x))
  let d (z : B.Tag q) : D := fun x => bit x (z.2 x)
  let E (z : B.Tag q) := (l.symm z.1).2.1
  let F (z : B.Tag q) := (l.symm z.1).2.2
  let dec (s : C) (t : D) := fun x => (L x).dec (s.2 x) (t x)
  have tag₁ z : l ((c z).1, E z, F z) = z.1 := l.apply_symm_apply _
  have tag₂ z : dec (c z) (d z) = z.2 := funext fun x => section_eq x _
  let base : D := Classical.ofNonempty
  have mask k (s : C) : ∃ a, ∀ t, ∃ b,
      B.pL q k none (l (-s.1,a,b)) = P.foam σ none (dec s t) := by
    obtain ⟨a,b₀,h₀⟩ := hD k (P.foam σ none (dec s base)
      - B.pL q k none (l (-s.1,0,0)))
    refine ⟨a, fun t => ?_⟩
    have hi : P.foam σ none (dec s t) - P.foam σ none (dec s base) ∈ P.imageF k := by
      simp only [foam, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun x _ => (L x).diff _ _ _ k
    obtain ⟨v,hv,h₁⟩ := hi
    obtain ⟨b₁,rfl⟩ := (hF v).mp hv
    refine ⟨b₀ + b₁, ?_⟩
    have ht : (-s.1,a,b₀+b₁) = (-s.1,0,0) + (0,a,b₀) + (0,0,b₁) := by simp
    rw [ht, map_add, map_add, map_add, map_add, h₀, h₁]
    abel
  choose μ hμ using mask
  choose ν hν using hμ
  have front k z : P.tests σ k z none =
      B.pL q k none (l (0,E z + μ k (c z), F z + ν k (c z) (d z))) := by
    change B.pL q k none z.1 + P.foam σ none z.2 = _
    rw [← tag₁ z, ← tag₂ z, ← hν, ← map_add, ← map_add]
    simp
  refine ⟨{
    C := C
    D := D
    c := c
    d := d
    E := E
    F := F
    μ := μ
    ν := ν
    inj := by
      intro z z' hc hd hE hF'
      apply Prod.ext
      · rw [← tag₁ z, hc, hE, hF', tag₁]
      · rw [← tag₂ z, hc, hd, tag₂]
    front := fun k z z' ha hb => by rw [front, front, ha, hb]
    back := fun i k z z' hc hE => by
      have hf' : z.1 - z'.1 ∈ P.fRows := by
        rw [← tag₁ z, ← tag₁ z', hc, hE, ← map_sub, hF]
        exact ⟨F z - F z', by simp⟩
      have h : B.pL q k (some i) (z.1 - z'.1) = 0 := P.zero_B k _ hf' i
      change B.pL q k (some i) z.1 + 0 = B.pL q k (some i) z'.1 + 0
      rw [map_sub, sub_eq_zero] at h
      rw [h]
    cost := ?_
    hidden := by
      rw [logCard_pi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (L x).hidden
  }⟩
  have u : logCard C' + logCard D ≤ logCard (B.M → ZMod q) + Nat.card B.M * (2 / q) := by
    rw [logCard_pi, logCard_pi, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun x _ => (L x).cost).trans ?_
    simp [logCard_fun, Nat.card_eq_fintype_card]
  rw [logCard_prod, logCard_prod, ← logCard_congr l.toEquiv, logCard_prod, logCard_prod]
  linarith only [u]
end Packet
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter Arith
public def Admits {B : Board} (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F)
    (q : ℕ) [NeZero q] (C f : ℕ) : Prop :=
  (∃ κ : (ZMod q)ˣ, S.Activates κ) ∧
  ∃ P : B.Packet q Γ, P.F.card = f ∧
    (∀ x, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, P.Good ⟨σ, h⟩ x) ∧
    ∀ σ : Γ, ∃ τ : (ZMod q)ˣ, ∀ x,
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.b 1 x) (P.b σ x)
public def NoPacket : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
      ∀ (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F), Γ ≤ GK S.K →
      (∀ p : Nat.Primes, Real.log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) →
        (E →+* ℚ_[p]) → Admits S Γ hF p C (e * d')) → False
end OAI.NumberTheory.Transcendence.Exponential.Probe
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

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Global ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
namespace Shiftable
variable {X Y : Type*} [AddGroup Y] {f : X → Y}
theorem uniform [Finite X] [Finite Y] (h : Shiftable f) :
    ∃ e : X ≃ Y × Fin (Nat.card X / Nat.card Y), ∀ x, (e x).1 = f x := by
  let Z := {x // f x = 0}
  choose g hg using fun y => h (-y)
  let s (y : Y) : {x // f x = y} ≃ Z :=
    (g y).subtypeEquiv fun x => by rw [hg, ← sub_eq_add_neg, sub_eq_zero]
  let t := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv s)
  have hc : Nat.card X = Nat.card Y * Nat.card Z := (Nat.card_congr t).trans (Nat.card_prod _ _)
  rw [Nat.div_eq_of_eq_mul_right Nat.card_pos hc]
  exact ⟨t.trans (.prodCongr (.refl _) (Finite.equivFin Z)), fun _ => rfl⟩
theorem reference {B : Board} {pad : B.Pad}
    (h : ∀ k, Shiftable fun z i => B.reads pad i k z) : B.Reference pad := by
  choose e he using fun k => uniform (h k)
  exact ⟨_, Nat.zero_lt_of_lt (e 0 0).2.isLt, fun k => ⟨e k, fun z i => congrFun (he k z) i⟩⟩
end Shiftable
namespace Board
variable {I : Type}
public structure CRT (B : Board) (p : I → Nat.Primes) where
  iso : ZMod B.n ≃+* ((i : I) → ZMod (p i))
namespace CRT
variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
public def red (i : I) : ZMod B.n →+* ZMod (p i) :=
  (Pi.evalRingHom _ i).comp R.iso.toRingHom
theorem ext_red (x y) (h : ∀ i, R.red i x = R.red i y) : x = y :=
  R.iso.injective (funext h)
theorem red_symm (i : I) (x) : R.red i (R.iso.symm x) = x i :=
  congrFun (R.iso.apply_symm_apply x) i
theorem lift_unit (u : (i : I) → (ZMod (p i))ˣ) :
    ∃ v : (ZMod B.n)ˣ, ∀ i, R.red i v = u i := by
  let w : ((i : I) → ZMod (p i))ˣ :=
    ⟨fun i => u i, fun i => (u i).inv, funext fun i => (u i).mul_inv, funext fun i => (u i).inv_mul⟩
  exact ⟨Units.mapEquiv R.iso.symm.toMulEquiv w, fun i => R.red_symm i w⟩
theorem exists_crt [Fintype I] (hp : Function.Injective p)
    (hn : B.n = ∏ i, (p i : ℕ)) : Nonempty (B.CRT p) := by
  refine ⟨⟨(ZMod.ringEquivCongr hn).trans (ZMod.prodEquivPi _ ?_)⟩⟩
  intro i j hij
  exact (Nat.coprime_primes (p i).2 (p j).2).mpr fun h => hij (hp (Subtype.ext h))
public def split : B.Label ≃ ((i : I) → B.Tag (p i)) where
  toFun z i := (R.red i ∘ z.1, R.red i ∘ z.2)
  invFun t := (fun a => R.iso.symm (fun i => (t i).1 a), fun a => R.iso.symm (fun i => (t i).2 a))
  left_inv _ := Prod.ext (funext fun _ => R.iso.symm_apply_apply _)
    (funext fun _ => R.iso.symm_apply_apply _)
  right_inv _ := funext fun _ => Prod.ext (funext fun _ => R.red_symm ..)
    (funext fun _ => R.red_symm ..)
public def decomp : B.Sig ≃ (B.Cell → (i : I) → B.Tag (p i)) :=
  Equiv.piCongrRight fun _ => R.split
variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)
public def pad (σ : Γ) : B.Pad :=
  fun j t a => R.iso.symm (fun i => (P i).foam σ j (R.red i ∘ t) a)
theorem red_pad (σ i j t) :
    R.red i ∘ R.pad P σ j t = (P i).foam σ j (R.red i ∘ t) :=
  funext fun _ => R.red_symm ..
theorem red_reads (σ i j k z c a) :
    R.red i (B.reads (R.pad P σ) j k z c a) =
      (P i).tests σ k (R.decomp z c i) j a := by
  rw [reads, probe, Pi.add_apply, map_add, RingHom.map_vecMul]
  simp only [Matrix.map_map, Function.comp_def, map_intCast]
  exact congrArg₂ _ rfl (R.red_symm ..)
theorem reference : B.Reference (R.pad P 1) := by
  apply Shiftable.reference
  intro k y
  choose e he using fun c i =>
    (P i).tests_shiftable k (fun j a => R.red i (y j c a))
  let f := Equiv.piCongrRight fun c => Equiv.piCongrRight (e c)
  let g := R.decomp.trans (f.trans R.decomp.symm)
  refine ⟨g, fun z => ?_⟩
  funext j c a
  apply R.ext_red
  intro i
  have hg : R.decomp (g z) = f (R.decomp z) := R.decomp.apply_symm_apply _
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add, red_reads, red_reads, hg]
  exact congrFun (congrFun (he c i _) j) a
open Braid Packet
include R in
theorem pack_digs (hc : Even (Nat.card B.Cell)) (e : ℕ) :
    ∃ (j : ℕ) (_ : (B.Cell → (i : I) → Rack (p i) e) ≃+ Digs B.n j),
      logCard (Digs B.n j) = Nat.card B.Cell * (e * Real.log B.n) := by
  obtain ⟨m,hm⟩ := hc
  let j := m * e
  let vals := (i : I) → ZMod (p i)
  let swap : ((i : I) → Rack (p i) e) ≃+ (Fin e → vals) :=
    { Equiv.piComm _ with map_add' := fun _ _ => rfl }
  let uncurry : (B.Cell → Fin e → vals) ≃+ (B.Cell × Fin e → vals) :=
    { (Equiv.curry ..).symm with map_add' := fun _ _ => rfl }
  let reindex : (B.Cell × Fin e) ≃ (Fin j × Bool) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hm, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
      dsimp [j]; ring)
  let pair : (Fin j × Bool → ZMod B.n) ≃+ Digs B.n j :=
    { (Equiv.curry ..).trans (.piCongrRight fun _ => Equiv.boolArrowEquivProd _) with
      map_add' := fun _ _ => rfl }
  refine ⟨j, (.trans (.piCongrRight fun _ => swap) (.trans uncurry
    (.trans (.arrowCongr reindex R.iso.symm.toAddEquiv) pair))), ?_⟩
  rw [logCard_digs, hm]
  dsimp [j]; push_cast; ring
end CRT
variable [Fintype I]
public structure Budget (B : Board) (p : I → Nat.Primes) (C f : ℕ) : Prop where
  valid : B.Valid
  even_cells : Even (Nat.card B.Cell)
  prime_low (i) : max 2 B.L < (p i : ℕ)
  width : f + Nat.card B.M ≤ Nat.card B.W
  padding :
    (Nat.card B.Cell : ℝ) * (∑ i, Nat.card B.M * ((2 : ℝ) / (p i : ℕ))) ≤
      (B.s : ℝ) ^ (-30 : ℤ)
  follower :
    (Nat.card B.Cell : ℝ) * ((Nat.card B.M + (f : ℝ)) * Real.log B.n) ≤
      B.payloadA + B.N / (B.s : ℝ)^30
  saving :
    B.N / (B.s : ℝ)^2 ≤ Nat.card B.Cell *
      ((Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * Real.log 2)
  cover : (B.s : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ / 2
namespace CRT
open Braid Packet
variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)
theorem logCard_cell (B : Board) (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    logCard (B.Cell → (i : I) → X i) = Nat.card B.Cell * ∑ i, logCard (X i) := by
  rw [logCard_fun, logCard_pi]
theorem masked {C f : ℕ} (h : B.Budget p C f)
    (hf : ∀ i, (P i).F.card = f) (σ : Γ)
    (hw : (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
      ∑ i, ∑ x, (P i).win σ x) :
    B.Masked (R.pad P σ) := by
  classical
  obtain ⟨j,u,hu⟩ := R.pack_digs h.even_cells (Nat.card B.M)
  obtain ⟨l,v,hv⟩ := R.pack_digs h.even_cells f
  let L i := Classical.choice ((P i).codec (h.prime_low i) rfl (hf i) h.width σ)
  let M : Mask B.n B.Sig B.Slot := {
    C := B.Cell → (i : I) → (L i).C
    D := B.Cell → (i : I) → (L i).D
    e := j
    f := l
    c z a i := (L i).c (R.decomp z a i)
    d z a i := (L i).d (R.decomp z a i)
    E z := u (fun a i => (L i).E (R.decomp z a i))
    F z := v (fun a i => (L i).F (R.decomp z a i))
    μ k s := u (fun a i => (L i).μ k (s a i))
    ν k s t := v (fun a i => (L i).ν k (s a i) (t a i))
    inj := by
      intro z z' hz
      simp only [Prod.mk.injEq] at hz
      obtain ⟨hc,hd,he,hf'⟩ := hz
      apply R.decomp.injective
      funext a i
      exact (L i).inj (congrFun (congrFun hc a) i) (congrFun (congrFun hd a) i)
        (congrFun (congrFun (u.injective he) a) i)
        (congrFun (congrFun (v.injective hf') a) i)
  }
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  ·
    dsimp only [M]
    rw [← logCard_congr u.toEquiv, ← logCard_congr v.toEquiv, logCard_congr R.decomp]
    simp only [logCard_cell, ← mul_add, ← Finset.sum_add_distrib]
    refine le_trans ?_ (add_le_add le_rfl h.padding)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (L i).cost) (Nat.cast_nonneg _)
  ·
    dsimp only [M]
    rw [hu, hv, ← mul_add, ← add_mul]
    exact h.follower
  ·
    dsimp only [M]
    rw [logCard_cell]
    simp only [Codec.hidden, ← Finset.sum_mul]
    refine h.saving.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num))
  ·
    intro k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.front, M, Prod.mk.injEq, ← map_add] at hz
    exact congrFun ((L i).front k _ _
      (congrFun (congrFun (u.injective hz.1) a) i)
      (congrFun (congrFun (v.injective hz.2) a) i)) b
  ·
    intro m k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.back, M, Prod.mk.injEq] at hz
    exact congrFun ((L i).back m k _ _
      (congrFun (congrFun hz.1 a) i)
      (congrFun (congrFun (u.injective hz.2) a) i)) b
end CRT
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter Arith
section
open MeasureTheory
open scoped Often
variable {I : Type} [Fintype I] [Nonempty I]
theorem simultaneous {δ : ℝ} (hδ : 0 < δ)
    (s : I → Set GQ) (hs : ∀ i, IsClopen (s i)) (hm : ∀ i, δ ≤ haarGQ.real (s i)) :
    Often (δ / 2) fun g =>
      (Nat.card I : ℝ) * (δ / 2) ≤ ∑ i, (s i).indicator (1 : GQ → ℝ) g := by
  let m : ℝ := Nat.card I
  have hp : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  let F (g : GQ) : ℝ := ∑ i, (s i).indicator 1 g
  let a := m * (δ / 2)
  let U := {g | a ≤ F g}
  have hU : IsClopen U := by
    let N (g : GQ) : ℕ := ∑ i, (s i).indicator 1 g
    have hN : Continuous N :=
      continuous_finsetSum _ fun i _ => (hs i).continuous_indicator continuous_const
    have hNF g : (N g : ℝ) = F g := by simp [N, F, Set.indicator]
    have hEq : U = N ⁻¹' {n | a ≤ (n : ℝ)} := by ext; simp [U, hNF]
    rw [hEq]
    exact (isClopen_discrete _).preimage hN
  refine ⟨U, hU, ?_, fun _ => id⟩
  have hsum : m*δ ≤ a + m*haarGQ.real U := by
    have hi i : Integrable ((s i).indicator (1 : GQ → ℝ)) haarGQ :=
      (integrable_const _).indicator (hs i).isOpen.measurableSet
    have ht : Integrable (fun g => m * U.indicator 1 g) haarGQ :=
      ((integrable_const _).indicator hU.isOpen.measurableSet).const_mul _
    calc
      _ = ∑ _i : I, δ := by simp [m, Nat.card_eq_fintype_card]
      _ ≤ ∫ g, F g ∂haarGQ := by
        unfold F
        rw [integral_finsetSum _ fun i _ => hi i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_indicator_one (hs i).isOpen.measurableSet]
        exact hm i
      _ ≤ ∫ g, a + m * U.indicator 1 g ∂haarGQ := by
        refine integral_mono (integrable_finsetSum _ fun i _ => hi i)
          ((integrable_const a).add ht) ?_
        intro g
        change F g ≤ a + _
        by_cases h : g ∈ U
        · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
          apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ a by unfold a; positivity))
          have : m = ∑ _i : I, (1 : ℝ) := by simp [m, Nat.card_eq_fintype_card]
          rw [this]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : g ∈ s i <;> simp [h]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          exact le_of_not_ge h
      _ = _ := by
        rw [integral_add (integrable_const a) ht, integral_const, integral_const_mul,
          integral_indicator_one hU.isOpen.measurableSet]
        simp
  apply le_of_mul_le_mul_left _ hp
  unfold a at hsum
  linarith only [hsum]
end
namespace Board
open PolyAction
open scoped Matrix
variable {B : Board}
theorem foam_covariant {Γ : Type} [One Γ] {q : ℕ} [NeZero q] {P : B.Packet q Γ}
    {S : Lift.Seed B} {g : GK S.F} {τ : (ZMod q)ˣ} {σ : Γ}
    (h : ∀ x,
      S.Rel g τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel g τ none (P.b 1 x) (P.b σ x)) (j t) :
    S.Rel g τ j (P.foam 1 j t) (P.foam σ j t) := by
  intro a
  cases j with
  | some j => simp [Packet.foam]
  | none =>
    simp only [Packet.foam, Matrix.sum_vecMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Packet.tooth, Matrix.add_vecMul, Matrix.smul_vecMul,
      (h x).1 a, (h x).2 a, smul_add]
    rw [smul_comm (t x), smul_comm (t x ^ 2)]
namespace CRT
variable {I : Type} {p : I → Nat.Primes} (R : B.CRT p) (S : Lift.Seed B)
theorem red_int {A D : Type} (M : Matrix A D ℤ) (i : I) :
    (M.map (Int.castRingHom (ZMod B.n))).map (R.red i) =
      M.map (Int.castRingHom (ZMod (p i))) := by
  ext a d
  exact map_intCast (R.red i) _
include R in
theorem activates (h : ∀ i, ∃ κ : (ZMod (p i))ˣ, S.Activates κ) :
    ∃ κ : (ZMod B.n)ˣ, S.Activates κ := by
  choose u hu using h
  obtain ⟨κ,hκ⟩ := R.lift_unit u
  refine ⟨κ, ?_⟩
  intro j a
  funext b
  apply R.ext_red
  intro i
  rw [RingHom.map_mulVec, red_int]
  simp only [Function.comp_def, map_evalVec, map_intCast]
  rw [hu i j a]
  by_cases he : b = a
  · rw [he, Pi.single_eq_same, Pi.single_eq_same, hκ]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]
theorem red_gal (g : GK S.F) (i) :
    (S.V.galMod B.n g)⁻¹.val.map (R.red i) = (S.V.galMod (p i) g)⁻¹.val := by
  ext a b
  exact DFunLike.congr_fun (ZHat.eq_mod _ ((R.red i).comp (ZHat.mod B.n)))
    ((S.V.gal g)⁻¹.val a b)
theorem pad_covariant {Γ : Type} [One Γ]
    {P : (i : I) → B.Packet (p i) Γ} {σ : Γ} {g : GK S.F}
    (h : ∀ i, ∃ τ : (ZMod (p i))ˣ, ∀ x,
      S.Rel g τ none ((P i).d 1 x) ((P i).d σ x) ∧
      S.Rel g τ none ((P i).b 1 x) ((P i).b σ x)) :
    ∃ τ : (ZMod B.n)ˣ, ∀ j t, S.Rel g τ j (R.pad P 1 j t) (R.pad P σ j t) := by
  choose u hu using h
  obtain ⟨τ,hτ⟩ := R.lift_unit u
  refine ⟨τ, ?_⟩
  intro j t a
  funext m
  apply R.ext_red
  intro i
  have inner (y) :
      R.red i ∘ (R.pad P y j t ᵥ* (S.M j a).map (Int.castRingHom (ZMod B.n))) =
        (P i).foam y j (R.red i ∘ t) ᵥ*
          (S.M j a).map (Int.castRingHom (ZMod (p i))) := by
    funext a'
    rw [Function.comp_apply, RingHom.map_vecMul, red_pad, red_int]
  rw [RingHom.map_vecMul, inner, map_affMat_linear, red_gal, Pi.smul_apply, smul_eq_mul,
    map_mul, hτ, ← Function.comp_apply (f := R.red i), inner]
  exact congrFun (foam_covariant (hu i) j _ a) m
variable [Fintype I] {C f : ℕ} {Γ : Subgroup GQ}
theorem wins (h : B.Budget p C f) (P : (i : I) → B.Packet (p i) Γ)
    (hp : ∀ i x, Often (C : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ, (P i).Good ⟨g,hg⟩ x) :
    Often (B.s : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ,
      (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
        ∑ i, ∑ x, (P i).win ⟨g,hg⟩ x := by
  have hspos : 0 < (B.s : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hδ : 0 < (C : ℝ)⁻¹ :=
    by linarith only [h.cover, inv_pos.mpr hspos]
  have : Nonempty (I × B.M) := by
    rw [← Finite.card_pos_iff]
    by_contra! e
    have ez : (Nat.card I : ℝ) * Nat.card B.M = 0 := by
      rw [← Nat.cast_mul, ← Nat.card_prod, Nat.eq_zero_of_le_zero e, Nat.cast_zero]
    have hs := h.saving
    rw [ez, zero_mul, zero_mul, mul_zero] at hs
    exact (div_pos h.valid.N_pos (by positivity)).not_ge hs
  choose s hs hm hgood using fun w : I × B.M => hp w.1 w.2
  refine (simultaneous hδ s hs hm).mono h.cover fun g hg => ?_
  have hΓ : g ∈ Γ := by
    by_contra hbad
    have hzero w : g ∉ s w := by
      intro hx
      obtain ⟨hΓ,-⟩ := hgood w g hx
      exact hbad hΓ
    rw [Finset.sum_eq_zero fun w _ => Set.indicator_of_notMem (hzero w) _] at hg
    exact (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (half_pos hδ)).not_ge hg
  refine ⟨hΓ, ?_⟩
  rw [Nat.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at hg
  refine hg.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_)
  by_cases e : g ∈ s (i,x)
  · obtain ⟨hΓ',hok⟩ := hgood _ _ e
    rw [Set.indicator_of_mem e, Pi.one_apply, Packet.win, if_pos hok]
  · rw [Set.indicator_of_notMem e, Packet.win]
    split <;> norm_num
include R in
theorem lift (h : B.Budget p C f) (hF : Γ ≤ GK S.F) (hK : Γ ≤ GK S.K)
    (ha : ∀ i, Admits S Γ hF (p i) C f) :
    (∃ κ : (ZMod B.n)ˣ, S.Activates κ) ∧ ∃ pad, B.Reference pad ∧ S.Saves pad := by
  choose P hf hp hrel using fun i => (ha i).2
  refine ⟨R.activates S (fun i => (ha i).1), R.pad P 1, R.reference P, ?_⟩
  refine (wins h P hp).mono le_rfl ?_
  rintro g ⟨hg,hw⟩
  obtain ⟨τ,hτ⟩ := R.pad_covariant S (fun i => hrel i ⟨g,hg⟩)
  exact ⟨hK hg, hF hg, _, τ, R.masked P h hf ⟨g,hg⟩ hw, hτ⟩
end CRT
end Board
public structure Kit where
  n : ℕ
  m : ℕ
  U : ℕ
  r : ℕ
  c : ℕ
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
public noncomputable instance _inst_640c_nz_n_1 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.n := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_n
public noncomputable instance _inst_640c_nz_m_2 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.m := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_m
public noncomputable instance _inst_640c_nz_U_3 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_U
public noncomputable instance _inst_640c_nz_r_4 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.r := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_r
public noncomputable instance _inst_640c_nz_c_5 : ∀ (self : OAI.NumberTheory.Transcendence.Exponential.Probe.Kit), NeZero.{0} self.c := @_root_.OAI.NumberTheory.Transcendence.Exponential.Probe.Kit.nz_c
public def Board.expand (B : Board) (K : Kit) : Board :=
  { B with
    n := K.n
    m := K.m
    U := K.U
    r := K.r
    c := K.c
    nz_n := inferInstance
    nz_m := inferInstance
    nz_U := inferInstance
    nz_r := inferInstance
    nz_c := inferInstance }
public def Supply : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
        ∃ (I : Type) (_ : Fintype I) (p : I → Nat.Primes) (K : Kit),
          Function.Injective p ∧
          (∀ i, Real.log (p i : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧
            Nonempty (E →+* ℚ_[p i])) ∧
          K.n = ∏ i, (p i : ℕ) ∧
          (B.expand K).Budget p C (e*d')
theorem NoPacket.assemblyStep (setup : Supply) (lift : Lift.NoLift) : NoPacket := by
  intro E _ C
  refine ((setup E C).and_eventually lift).mono ?_
  rintro s ⟨hs,hl⟩ B hs' e d d' hm S Γ hF hK ha
  obtain ⟨I,_,p,K,hp,hpr,hn,h⟩ := hs B hs' e d d' hm
  obtain ⟨R⟩ := Board.CRT.exists_crt (B := B.expand K) hp hn
  let S' : Lift.Seed (B.expand K) := { S with }
  have ha' (i : I) : Admits S' Γ hF (p i) C (e*d') := by
    obtain ⟨act,P,hP⟩ := ha _ (hpr i).1 (hpr i).2.some
    exact ⟨act, { P with }, hP⟩
  obtain ⟨⟨κ,hκ⟩,pad,hpad,hsave⟩ := R.lift S' h hF hK ha'
  exact hl (B.expand K) hs' h.valid S' κ hκ pad hpad hsave
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowBound ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Filter
variable {α : Type*}
public def PowBound (f B : α → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, |f x| ≤ (max 2 |B x|)^n
namespace PowBound
variable {B f g : α → ℝ}
lemma eventual (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |f x| ≤ (max 2 |B x|)^n := by
  obtain ⟨n,h⟩ := hf
  filter_upwards [eventually_ge_atTop n] with n' hn x
  exact (h x).trans (pow_le_pow_right₀ (le_max_of_le_left one_le_two) hn)
lemma bound (hf : PowBound f B) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 2 ≤ B x → f x ≤ B x ^ n := by
  filter_upwards [hf.eventual] with n h x hx
  have hx' : 0 ≤ B x := zero_le_two.trans hx
  simpa [abs_of_nonneg hx', max_eq_right hx] using (le_abs_self _).trans (h x)
lemma self (B : α → ℝ) : PowBound (B := B) B :=
  ⟨1, fun _ => by simp⟩
lemma arg : PowBound (fun x : ℝ => x) (fun x => x) := self _
lemma const (c : ℝ) : PowBound (B := B) (fun _ => c) := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |c| one_lt_two
  exact ⟨n, fun _ => h.le.trans (pow_le_pow_left₀ zero_le_two (le_max_left ..) _)⟩
lemma mono (hg : PowBound g B) (h : ∀ x, |f x| ≤ |g x|) : PowBound f B :=
  hg.imp fun _ hn x => (h x).trans (hn x)
lemma of_le (hg : PowBound g B) (h₀ : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : PowBound f B :=
  hg.mono fun x => by rw [abs_of_nonneg (h₀ x)]; exact (h x).trans (le_abs_self _)
lemma add (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x + g x) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n+1, fun x => (abs_add_le ..).trans ((add_le_add (h x) (k x)).trans ?_)⟩
  rw [← two_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right (le_max_left ..)
    (pow_nonneg (le_max_of_le_left zero_le_two) _)
lemma neg (hf : PowBound f B) : PowBound (B := B) (fun x => -f x) :=
  hf.mono fun x => by simp
lemma sub (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma mul (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => f x * g x) := by
  obtain ⟨m,h⟩ := hf
  obtain ⟨n,k⟩ := hg
  refine ⟨m+n, fun x => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))
lemma pow (hf : PowBound f B) (m : ℕ) :
    PowBound (B := B) (fun x => f x ^ m) := by
  obtain ⟨n,h⟩ := hf
  refine ⟨n*m, fun x => ?_⟩
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) _
lemma abs (hf : PowBound f B) : PowBound (B := B) (fun x => |f x|) :=
  hf.mono fun x => by simp
lemma max (hf : PowBound f B) (hg : PowBound g B) :
    PowBound (B := B) (fun x => max (f x) (g x)) := by
  obtain ⟨n,h,k⟩ := (hf.eventual.and hg.eventual).exists
  refine ⟨n, fun x => ?_⟩
  beta_reduce
  rcases le_total (f x) (g x) with hle | hle
  · rw [max_eq_right hle]; exact k x
  · rw [max_eq_left hle]; exact h x
lemma ceil (hf : PowBound f B) :
    PowBound (B := B) (fun x => ⌈f x⌉₊) :=
  (hf.abs.add (const 1)).of_le (fun _ => Nat.cast_nonneg _) fun _ =>
    (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le
lemma comp {β : Type*} (hf : PowBound f B) (u : β → α) :
    PowBound (fun x => f (u x)) (fun x => B (u x)) :=
  hf.imp fun _ h x => h (u x)
lemma trans (hf : PowBound f g) (hg : PowBound g B) :
    PowBound f B := by
  obtain ⟨n,h⟩ := hf
  exact (((const 2).max hg.abs).pow n).mono
    fun x => (h x).trans (le_abs_self _)
end PowBound
end OAI.NumberTheory.Transcendence
end
end
end

namespace OMA.R_oeis_a019609_R1_H1_R1_H3_R1

def H1 : Prop := OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar
def H2 : Prop := OAI.NumberTheory.Transcendence.Exponential.Probe.Supply
def H3 : Prop := OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift
def H4 : Prop := OAI.NumberTheory.Transcendence.Curves.ProGalois →
  OAI.NumberTheory.Transcendence.Drive.Closure →
  OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar →
  OAI.NumberTheory.Transcendence.Exponential.Probe.Supply →
  OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift →
  (∀ β : algebraicClosure ℚ ℂ, β ≠ 0 →
  Transcendental
    (IntermediateField.adjoin (algebraicClosure ℚ ℂ) {z : ℂ | Complex.exp z ∈ algebraicClosure ℚ ℂ})
    (Complex.exp (β : ℂ)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a019609_R1_H1_R1.H3 :=
  fun h1 h2 h3 h4 hPG hClos => h4 hPG hClos h1 h2 h3

end OMA.R_oeis_a019609_R1_H1_R1_H3_R1
