import OMAStatements.S_mo_361461

-- Copyright OpenAI, Apache License 2.0, https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2
-- Source: lefttosolve2/open-math-agents, Irrational.algebraicIndependent_e_pi.R1.H2.R1.H3.R1
-- Credit: @laurilehtinen for the Lean 4.33 port. Regrouped and specialized to products of logarithms.
-- Integer logarithm lemmas adapted from mo-361461.R1 and its H2 by @Smart-turtle.

section
namespace OAI361461
public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI361461
end
section
section
noncomputable section
namespace OAI361461.Arith
variable {K ι : Type*} [Field K] [CharZero K]
public def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
open Classical in
public def projectiveHeight (x : ι → K) : ℝ :=
  let F := IntermediateField.adjoin ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0
public def affineHeight (x : ι → K) : ℝ :=
  projectiveHeight (fun i ↦ Option.elim i 1 x)
public def height (x : K) : ℝ := affineHeight (fun _ : Unit ↦ x)
end OAI361461.Arith
end
end
end
section
section
namespace OAI361461.Arith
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
end OAI361461.Arith
end
end
section
section
noncomputable section
open scoped ComplexConjugate
namespace OAI361461
public def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
public def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero
@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl
@[simp]
lemma conj_tatePeriod : conj tatePeriod = -tatePeriod := by
  simp [tatePeriod, map_ofNat]
@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I
end OAI361461
end
end
end
section
noncomputable section
namespace OAI361461.Exponential
open Arith
public def BasicExclusion : Prop :=
  ∀ (σ : Scale) (β : qbar), β ≠ 0 → ∀ m : ℤ,
    Transcendental σ.S (σ.ι (Complex.exp β / tatePeriod ^ m))
end OAI361461.Exponential
end
end
section
noncomputable section
namespace OAI361461.Groups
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
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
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
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Exponential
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
end OAI361461.Exponential
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix Set
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
theorem regular_id : Regular (id : X → X) :=
  fun _ hg => hg
theorem regular_id' : Regular (fun x : X => x) := regular_id
theorem regular_const {y : Y} : Regular (fun _ : X => y) :=
  fun g _ => (coords X).algebraMap_mem (g y)
theorem Regular.comp {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular (g ∘ f) :=
  fun _ hp => hf (hg hp)
theorem Regular.comp' {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular fun x => g (f x) :=
  hg.comp hf
theorem Regular.congr {f g : X → Y} (hf : Regular f) (h : ∀ x, f x = g x) :
    Regular g :=
  funext h ▸ hf
@[simp] theorem point_apply (x : X) (f : coords X) : point x f = f.val x := rfl
@[simp] theorem Regular.pull_apply {f : X → Y} (hf : Regular f)
    (p : coords Y) (x : X) : (hf.pull p).val x = p.val (f x) :=
  rfl
theorem Regular.point_comp_pull {f : X → Y} (hf : Regular f) (x : X) :
    (point x).comp hf.pull = point (f x) :=
  rfl
theorem Regular.pull_comp {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) :
    (hg.comp hf).pull = hf.pull.comp hg.pull :=
  rfl
@[simp] theorem pull_id :
    (regular_id (X := X)).pull = AlgHom.id ℂ (coords X) := rfl
omit [Preaffine X] [Preaffine Y] in
@[simp] theorem functionPull_apply (f : X → Y) (g : Y → ℂ) (x : X) :
    functionPull f g x = g (f x) := rfl
theorem regular_iff_le_comap {f : X → Y} :
    Regular f ↔ coords Y ≤ (coords X).comap (functionPull f) :=
  .rfl
theorem regular_iff_map_le {f : X → Y} :
    Regular f ↔ (coords Y).map (functionPull f) ≤ coords X :=
  regular_iff_le_comap.trans Subalgebra.map_le.symm
theorem regular_iff {f : X → ℂ} : Regular f ↔ f ∈ coords X := by
  constructor
  · intro hf
    have h : (id : ℂ → ℂ) ∈ coords ℂ :=
      Algebra.subset_adjoin (mem_singleton _)
    exact hf h
  · intro hf
    apply regular_iff_le_comap.mpr
    apply Algebra.adjoin_le
    rintro _ rfl
    exact hf
theorem Regular.mem_coords {f : X → ℂ} (hf : Regular f) : f ∈ coords X :=
  regular_iff.mp hf
theorem regular_coord (f : coords X) : Regular f.val :=
  regular_iff.mpr f.property
public def Regular.coord {f : X → ℂ} (hf : Regular f) : coords X := ⟨f, hf.mem_coords⟩
@[simp] theorem Regular.coord_val {f : X → ℂ} (hf : Regular f) : hf.coord.val = f := rfl
theorem regular_of_generators {f : X → Y} {s : Set (Y → ℂ)}
    (hs : coords Y ≤ Algebra.adjoin ℂ s)
    (h : ∀ g ∈ s, Regular (fun x => g (f x))) : Regular f :=
  regular_iff_le_comap.mpr <| hs.trans <| Algebra.adjoin_le fun g hg => (h g hg).mem_coords
theorem regular_fst : Regular (Prod.fst : X × Y → X) :=
  regular_iff_map_le.mpr le_sup_left
theorem regular_snd : Regular (Prod.snd : X × Y → Y) :=
  regular_iff_map_le.mpr le_sup_right
theorem Regular.fst {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).1 := regular_fst.comp hf
theorem Regular.snd {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).2 := regular_snd.comp hf
theorem Regular.prodMk {f : X → Y} {g : X → Z}
    (hf : Regular f) (hg : Regular g) : Regular fun x => (f x, g x) :=
  regular_iff_le_comap.mpr <| sup_le
    (Subalgebra.map_le.mpr fun _ h => hf h)
    (Subalgebra.map_le.mpr fun _ h => hg h)
theorem regular_prod_iff {f : X → Y × Z} :
    Regular f ↔ Regular (fun x => (f x).1) ∧ Regular (fun x => (f x).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩
theorem regular_prod_swap : Regular (Prod.swap : X × Y → Y × X) :=
  regular_snd.prodMk regular_fst
section Pi
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
theorem regular_apply (i : ι) : Regular fun x : ∀ i, A i => x i :=
  regular_iff_map_le.mpr (le_iSup (fun i => (coords (A i)).map
    (functionPull (fun x : ∀ i, A i => x i))) i)
theorem Regular.apply {f : X → (∀ i, A i)} (hf : Regular f) (i : ι) :
    Regular fun x => f x i :=
  (regular_apply i).comp hf
theorem regular_pi {f : X → (∀ i, A i)} (h : ∀ i, Regular (fun x => f x i)) :
    Regular f :=
  regular_iff_le_comap.mpr <| iSup_le fun i => Subalgebra.map_le.mpr fun _ hg => h i hg
theorem regular_pi_iff {f : X → (∀ i, A i)} :
    Regular f ↔ ∀ i, Regular (fun x => f x i) :=
  ⟨fun h => h.apply, regular_pi⟩
end Pi
public def ZInducing (f : X → Y) : Prop :=
  coords X = (coords Y).map (functionPull f)
theorem ZInducing.regular {f : X → Y} (hf : ZInducing f) : Regular f :=
  regular_iff_map_le.mpr (le_of_eq hf.symm)
theorem ZInducing.exists_extend {f : X → Y} (hf : ZInducing f)
    {g : X → ℂ} (hg : Regular g) : ∃ h : Y → ℂ, Regular h ∧ h ∘ f = g := by
  have h : g ∈ (coords Y).map (functionPull f) := hf ▸ hg.mem_coords
  obtain ⟨h, hreg, heq⟩ := Subalgebra.mem_map.mp h
  exact ⟨h, regular_iff.mpr hreg, heq⟩
theorem ZInducing.surjective_pull {f : X → Y} (hf : ZInducing f) :
    Function.Surjective hf.regular.pull := by
  intro g
  obtain ⟨h, hreg, heq⟩ := hf.exists_extend (regular_coord g)
  exact ⟨hreg.coord, Subtype.ext heq⟩
theorem Regular.zInducing_iff {f : X → Y} (hf : Regular f) :
    ZInducing f ↔ Function.Surjective hf.pull := by
  refine ⟨fun h => h.surjective_pull, fun h => le_antisymm ?_ (regular_iff_map_le.mp hf)⟩
  intro g hg
  obtain ⟨p, hp⟩ := h ⟨g, hg⟩
  exact Subalgebra.mem_map.mpr ⟨p.val, p.property, congrArg Subtype.val hp⟩
theorem ZInducing.regular_iff {g : Y → Z} (hg : ZInducing g) {f : X → Y} :
    Regular f ↔ Regular (g ∘ f) := by
  refine ⟨fun h => hg.regular.comp h, fun h p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hg.exists_extend (Groups.regular_iff.mpr hp)
  exact h hq.mem_coords
theorem ZInducing.comp {f : X → Y} {g : Y → Z}
    (hg : ZInducing g) (hf : ZInducing f) : ZInducing (g ∘ f) := by
  refine (hg.regular.comp hf.regular).zInducing_iff.mpr ?_
  exact hf.surjective_pull.comp hg.surjective_pull
theorem zInducing_id : ZInducing (id : X → X) :=
  regular_id.zInducing_iff.mpr (fun x => ⟨x, rfl⟩)
theorem zInducing_subtype_val {p : X → Prop} : ZInducing (@Subtype.val X p) := rfl
theorem regular_subtype_val {p : X → Prop} : Regular (@Subtype.val X p) :=
  zInducing_subtype_val.regular
theorem Regular.subtype_mk {p : Y → Prop} {f : X → Y}
    (hf : Regular f) (h : ∀ x, p (f x)) :
    Regular fun x => (⟨f x, h x⟩ : Subtype p) :=
  zInducing_subtype_val.regular_iff.mpr hf
theorem Regular.subtype_val {p : Y → Prop} {f : X → Subtype p}
    (hf : Regular f) : Regular (fun x => (f x).val) :=
  regular_subtype_val.comp hf
theorem regular_subtype_iff {p : Y → Prop} {f : X → Subtype p} :
    Regular f ↔ Regular (fun x => (f x).val) :=
  zInducing_subtype_val.regular_iff
theorem Regular.restrict {f : X → Y} (hf : Regular f) (s : Set X) :
    Regular (s.domRestrict f) :=
  hf.comp regular_subtype_val
theorem Regular.codRestrict {f : X → Y} (hf : Regular f) {s : Set Y}
    (h : ∀ x, f x ∈ s) : Regular (s.codRestrict f h) :=
  hf.subtype_mk h
theorem Regular.mapsTo_restrict {f : X → Y} (hf : Regular f)
    {s : Set X} {t : Set Y} (h : MapsTo f s t) :
    Regular (MapsTo.restrict f s t h) :=
  regular_subtype_iff.mpr (hf.restrict s)
theorem regular_inclusion {s t : Set X} (h : s ⊆ t) :
    Regular (inclusion h) :=
  regular_subtype_iff.mpr regular_subtype_val
theorem regular_on_iff {s : Set X} {f : s → ℂ} :
    Regular f ↔ ∃ g : X → ℂ, Regular g ∧ ∀ x : s, g x.val = f x := by
  constructor
  · intro hf
    obtain ⟨g, hg, rfl⟩ := zInducing_subtype_val.exists_extend hf
    exact ⟨g, hg, fun _ => rfl⟩
  · rintro ⟨g, hg, h⟩
    exact (hg.restrict s).congr h
section Units
variable [Monoid Y]
theorem zInducing_units : ZInducing (fun x : Yˣ => ((x : Y), (↑(x⁻¹) : Y))) := rfl
theorem regular_units_iff {f : X → Yˣ} :
    Regular f ↔ Regular (fun x => (f x : Y)) ∧ Regular (fun x => (↑((f x)⁻¹) : Y)) :=
  zInducing_units.regular_iff.trans regular_prod_iff
theorem regular_units_val : Regular (fun x : Yˣ => (x : Y)) :=
  zInducing_units.regular.fst
theorem regular_units_inv : Regular (@Units.inv Y _) :=
  zInducing_units.regular.snd
theorem Regular.units_val {f : X → Yˣ} (hf : Regular f) : Regular (fun x => (f x : Y)) :=
  regular_units_val.comp hf
theorem Regular.units_mk {f g : X → Y}
    (hf : Regular f) (hg : Regular g)
    (h₁ : ∀ x, f x * g x = 1) (h₂ : ∀ x, g x * f x = 1) :
    Regular fun x => Units.mk (f x) (g x) (h₁ x) (h₂ x) :=
  regular_units_iff.mpr ⟨hf, hg⟩
end Units
public class RegularAdd (X : Type) [Preaffine X] [Add X] : Prop where
  regular_add : Regular (fun p : X × X => p.1 + p.2)
public class RegularNeg (X : Type) [Preaffine X] [Neg X] : Prop where
  regular_neg : Regular (fun x : X => -x)
public class RegularMul (X : Type) [Preaffine X] [Mul X] : Prop where
  regular_mul : Regular (fun p : X × X => p.1 * p.2)
public class RegularInv (X : Type) [Preaffine X] [Inv X] : Prop where
  regular_inv : Regular (fun x : X => x⁻¹)
public class RegularSMul (X Y : Type) [Preaffine X] [Preaffine Y] [SMul X Y] : Prop where
  regular_smul : Regular (fun p : X × Y => p.1 • p.2)
export RegularMul (regular_mul)
export RegularAdd (regular_add)
export RegularInv (regular_inv)
export RegularNeg (regular_neg)
export RegularSMul (regular_smul)
theorem Regular.mul [Mul Y] [RegularMul Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x * g x :=
  regular_mul.comp (hf.prodMk hg)
theorem Regular.inv [Inv Y] [RegularInv Y]
    {f : X → Y} (hf : Regular f) :
    Regular fun x => (f x)⁻¹ :=
  regular_inv.comp hf
theorem Regular.div [DivInvMonoid Y]
    [RegularMul Y] [RegularInv Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x / g x :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm
theorem Regular.smul [SMul Y Z] [RegularSMul Y Z]
    {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x • g x :=
  regular_smul.comp (hf.prodMk hg)
theorem Regular.pow [Monoid Y] [RegularMul Y]
    {f : X → Y} (hf : Regular f) (n : ℕ) :
    Regular fun x => (f x)^n := by
  induction n with
  | zero => simpa only [pow_zero] using (regular_const (X := X) (y := (1 : Y)))
  | succ _ ih => simpa only [pow_succ] using ih.mul hf
theorem Regular.zpow [DivInvMonoid Y]
    [RegularMul Y] [RegularInv Y] {f : X → Y}
    (hf : Regular f) (n : ℤ) :
    Regular fun x => (f x)^n := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n+1)).inv
theorem regular_finsetProd
    [CommMonoid Y] [RegularMul Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Regular (f i)) :
    Regular fun x => ∏ i ∈ s, f i x := by
  have h := Finset.prod_induction f Regular (fun _ _ => Regular.mul) regular_const hf
  exact h.congr fun _ => Finset.prod_apply _ _ _
public instance : RegularMul ℂ where
  regular_mul := regular_iff.mpr <| (coords (ℂ × ℂ)).mul_mem
    regular_fst.mem_coords regular_snd.mem_coords
public instance : RegularSMul ℂ ℂ where
  regular_smul := regular_mul
public instance : RegularAdd ℂ where
  regular_add := regular_iff.mpr <| (coords (ℂ × ℂ)).add_mem
    regular_fst.mem_coords regular_snd.mem_coords
public instance : RegularNeg ℂ where
  regular_neg := regular_iff.mpr <| (coords ℂ).neg_mem regular_id.mem_coords
public instance [Mul X] [Mul Y] [RegularMul X] [RegularMul Y] : RegularMul (X × Y) where
  regular_mul := (regular_fst.fst.mul regular_snd.fst).prodMk
    (regular_fst.snd.mul regular_snd.snd)
public instance [Inv X] [Inv Y] [RegularInv X] [RegularInv Y] : RegularInv (X × Y) where
  regular_inv := regular_fst.inv.prodMk regular_snd.inv
public instance [SMul X Y] [SMul X Z] [RegularSMul X Y] [RegularSMul X Z] :
    RegularSMul X (Y × Z) where
  regular_smul := (regular_fst.smul regular_snd.fst).prodMk
    (regular_fst.smul regular_snd.snd)
section Pi
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
public instance [∀ i, Mul (A i)] [∀ i, RegularMul (A i)] : RegularMul (∀ i, A i) where
  regular_mul := regular_pi fun i => (regular_fst.apply i).mul (regular_snd.apply i)
public instance [∀ i, Inv (A i)] [∀ i, RegularInv (A i)] : RegularInv (∀ i, A i) where
  regular_inv := regular_pi fun i => (regular_apply i).inv
section
open OAI361461.Groups
variable {X Y : Type} [Preaffine X] [Preaffine Y]
theorem _root_.OAI361461.Groups.Regular.add [Add Y] [RegularAdd Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x + g x :=
  RegularAdd.regular_add.comp (hf.prodMk hg)
theorem _root_.OAI361461.Groups.Regular.neg [Neg Y] [RegularNeg Y]
    {f : X → Y} (hf : Regular f) :
    Regular fun x => -f x :=
  RegularNeg.regular_neg.comp hf
theorem _root_.OAI361461.Groups.Regular.sub [SubNegMonoid Y]
    [RegularAdd Y] [RegularNeg Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x - g x :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm
theorem _root_.OAI361461.Groups.Regular.nsmul [AddMonoid Y] [RegularAdd Y]
    {f : X → Y} (hf : Regular f) (n : ℕ) :
    Regular fun x => n • f x := by
  induction n with
  | zero => simpa only [zero_nsmul] using (regular_const (X := X) (y := (0 : Y)))
  | succ n ih => simpa only [succ_nsmul] using ih.add hf
theorem _root_.OAI361461.Groups.Regular.zsmul [SubNegMonoid Y]
    [RegularAdd Y] [RegularNeg Y] {f : X → Y} (hf : Regular f) (n : ℤ) :
    Regular fun x => n • f x := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using hf.nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (hf.nsmul (n + 1)).neg
theorem _root_.OAI361461.Groups.regular_finsetSum
    [AddCommMonoid Y] [RegularAdd Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Regular (f i)) :
    Regular fun x => ∑ i ∈ s, f i x := by
  have h := Finset.sum_induction f Regular (fun _ _ => Regular.add) regular_const hf
  exact h.congr fun x => Finset.sum_apply x s f
public instance _instRegularAddProd [Add X] [Add Y] [RegularAdd X] [RegularAdd Y] : RegularAdd (X × Y) where
  regular_add := (regular_fst.fst.add regular_snd.fst).prodMk
    (regular_fst.snd.add regular_snd.snd)
public instance _instRegularNegProd [Neg X] [Neg Y] [RegularNeg X] [RegularNeg Y] : RegularNeg (X × Y) where
  regular_neg := regular_fst.neg.prodMk regular_snd.neg
public instance _instRegularAddForall {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, Add (A i)] [∀ i, RegularAdd (A i)] : RegularAdd (∀ i, A i) where
  regular_add := regular_pi fun i => (regular_fst.apply i).add (regular_snd.apply i)
public instance _instRegularNegForall {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, Neg (A i)] [∀ i, RegularNeg (A i)] : RegularNeg (∀ i, A i) where
  regular_neg := regular_pi fun i => (regular_apply i).neg
end
public instance [∀ i, SMul X (A i)] [∀ i, RegularSMul X (A i)] :
    RegularSMul X (∀ i, A i) where
  regular_smul := regular_pi fun i => regular_fst.smul (regular_snd.apply i)
end Pi
public instance [Monoid X] : RegularInv Xˣ where
  regular_inv := regular_units_iff.mpr
    ⟨regular_units_inv, by simpa only [inv_inv] using (regular_units_val (Y := X))⟩
public instance [Monoid X] [RegularMul X] : RegularMul Xˣ where
  regular_mul := regular_units_iff.mpr
    ⟨regular_fst.units_val.mul regular_snd.units_val,
      by simp only [_root_.mul_inv_rev, Units.val_mul]; exact (regular_units_inv.comp regular_snd).mul (regular_units_inv.comp regular_fst)⟩
public instance [Monoid X] [SMul X Y] [RegularSMul X Y] : RegularSMul Xˣ Y where
  regular_smul := regular_fst.units_val.smul regular_snd
theorem Regular.if {p : Prop} [Decidable p]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => if p then f x else g x := by
  split <;> assumption
theorem Regular.sumElim {ι κ : Type} {f : X → ι → Y} {g : X → κ → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => Sum.elim (f x) (g x) :=
  regular_pi <| by
    rintro (i|j)
    · exact hf.apply i
    · exact hg.apply j
variable {l m n o : Type}
theorem regular_matrix_iff {A : X → Matrix m n Y} :
    Regular A ↔ ∀ i j, Regular fun x => A x i j :=
  show Regular (fun x i j => A x i j) ↔ _ by simp only [regular_pi_iff]
theorem regular_matrix {A : X → Matrix m n Y}
    (h : ∀ i j, Regular fun x => A x i j) : Regular A :=
  regular_matrix_iff.mpr h
theorem Regular.matrix_apply {A : X → Matrix m n Y} (h : Regular A)
    (i : m) (j : n) : Regular fun x => A x i j :=
  regular_matrix_iff.mp h i j
theorem Regular.matrix_of {A : X → m → n → Y} (h : Regular A) :
    Regular fun x => Matrix.of (A x) :=
  h
public instance [Add X] [RegularAdd X] : RegularAdd (Matrix m n X) :=
  inferInstanceAs (RegularAdd (m → n → X))
public instance [Neg X] [RegularNeg X] : RegularNeg (Matrix m n X) :=
  inferInstanceAs (RegularNeg (m → n → X))
public instance [SMul X Y] [RegularSMul X Y] : RegularSMul X (Matrix m n Y) :=
  inferInstanceAs (RegularSMul X (m → n → Y))
theorem Regular.matrix_transpose {A : X → Matrix m n Y}
    (h : Regular A) : Regular fun x => (A x)ᵀ :=
  regular_matrix fun i j => h.matrix_apply j i
theorem Regular.matrix_submatrix {A : X → Matrix m n Y}
    (h : Regular A) (f : l → m) (g : o → n) :
    Regular fun x => (A x).submatrix f g :=
  regular_matrix fun i j => h.matrix_apply (f i) (g j)
theorem Regular.matrix_reindex {A : X → Matrix m n Y}
    (h : Regular A) (f : m ≃ l) (g : n ≃ o) :
    Regular fun x => (A x).reindex f g :=
  h.matrix_submatrix _ _
theorem Regular.matrix_diagonal [DecidableEq n] [Zero Y]
    {d : X → n → Y} (hd : Regular d) :
    Regular fun x => Matrix.diagonal (d x) :=
  regular_matrix fun i j => by
    simp only [Matrix.diagonal_apply]
    exact (hd.apply i).if regular_const
theorem Regular.matrix_updateRow [DecidableEq m] {A : X → Matrix m n Y}
    {d : X → n → Y} (h : Regular A) (i : m) (hd : Regular d) :
    Regular fun x => (A x).updateRow i (d x) :=
  regular_matrix fun r c => by
    simp only [Matrix.updateRow_apply]
    exact (hd.apply c).if (h.matrix_apply r c)
theorem Regular.matrix_fromBlocks {A : X → Matrix l n Y} {B : X → Matrix l o Y}
    {C : X → Matrix m n Y} {D : X → Matrix m o Y}
    (hA : Regular A) (hB : Regular B) (hC : Regular C) (hD : Regular D) :
    Regular fun x => Matrix.fromBlocks (A x) (B x) (C x) (D x) :=
  regular_matrix <| by
    rintro (i|i) (j|j)
    · exact hA.matrix_apply i j
    · exact hB.matrix_apply i j
    · exact hC.matrix_apply i j
    · exact hD.matrix_apply i j
theorem Regular.matrix_kronecker [Mul Y] [RegularMul Y]
    {A : X → Matrix m n Y} {B : X → Matrix l o Y}
    (hA : Regular A) (hB : Regular B) :
    Regular fun x => Matrix.kronecker (A x) (B x) :=
  regular_matrix fun i j => (hA.matrix_apply i.1 j.1).mul (hB.matrix_apply i.2 j.2)
theorem Regular.matrix_trace [Fintype n] [AddCommMonoid Y] [RegularAdd Y]
    {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).trace := by
  change Regular fun x => ∑ i, A x i i
  exact regular_finsetSum _ fun i _ => h.matrix_apply i i
theorem Regular.matrix_mul [Fintype n] [Mul Y] [AddCommMonoid Y]
    [RegularMul Y] [RegularAdd Y] {A : X → Matrix m n Y} {B : X → Matrix n o Y}
    (hA : Regular A) (hB : Regular B) :
    Regular fun x => A x * B x := by
  apply regular_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact regular_finsetSum _ fun k _ => (hA.matrix_apply i k).mul (hB.matrix_apply k j)
public instance [Fintype n] [Mul X] [AddCommMonoid X] [RegularMul X] [RegularAdd X] :
    RegularMul (Matrix n n X) where
  regular_mul := regular_fst.matrix_mul regular_snd
theorem Regular.dotProduct [Fintype n] [Mul Y] [AddCommMonoid Y]
    [RegularMul Y] [RegularAdd Y] {a b : X → n → Y}
    (ha : Regular a) (hb : Regular b) :
    Regular fun x => a x ⬝ᵥ b x := by
  unfold _root_.dotProduct
  exact regular_finsetSum _ fun i _ => (ha.apply i).mul (hb.apply i)
theorem Regular.matrix_mulVec [Fintype n] [NonUnitalNonAssocSemiring Y]
    [RegularMul Y] [RegularAdd Y]
    {A : X → Matrix m n Y} {v : X → n → Y} (hA : Regular A) (hv : Regular v) :
    Regular fun x => A x *ᵥ v x :=
  regular_pi fun i => (regular_pi fun j => hA.matrix_apply i j).dotProduct hv
theorem Regular.matrix_vecMul [Fintype m] [NonUnitalNonAssocSemiring Y]
    [RegularMul Y] [RegularAdd Y]
    {v : X → m → Y} {A : X → Matrix m n Y} (hv : Regular v) (hA : Regular A) :
    Regular fun x => v x ᵥ* A x :=
  regular_pi fun j => hv.dotProduct (regular_pi fun i => hA.matrix_apply i j)
public instance [Fintype n] [DecidableEq n] [Semiring X] [RegularMul X] [RegularAdd X] :
    RegularSMul (Matrix n n X) (n → X) where
  regular_smul := regular_fst.matrix_mulVec regular_snd
section Determinant
variable [Fintype n] [DecidableEq n] [CommRing Y] [RegularMul Y] [RegularAdd Y]
theorem Regular.matrix_det {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact regular_finsetSum _ fun σ _ =>
    regular_const.mul (regular_finsetProd _ fun i _ => h.matrix_apply (σ i) i)
theorem Regular.matrix_adjugate {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).adjugate :=
  regular_matrix fun i j => by
    simp only [Matrix.adjugate_apply]
    exact (h.matrix_updateRow j regular_const).matrix_det
theorem Regular.gl_det {A : X → GL n Y} (h : Regular A) :
    Regular fun x => GeneralLinearGroup.det (A x) := by
  refine regular_units_iff.mpr ⟨h.units_val.matrix_det, ?_⟩
  simp only [← map_inv]
  exact h.inv.units_val.matrix_det
end Determinant
theorem Regular.gl_row [Fintype n] [DecidableEq n] [Semiring Y]
    {A : X → GL n Y} (h : Regular A) (i : n) :
    Regular fun x => A x i :=
  regular_pi fun j => h.units_val.matrix_apply i j
theorem Regular.subtype_pi_apply {A : n → Type} [∀ i, Preaffine (A i)]
    {p : (∀ i, A i) → Prop} {f : X → Subtype p} (hf : Regular f) (i : n) :
    Regular fun x => (f x).val i :=
  hf.subtype_val.apply i
theorem Regular.subtype_matrix_row {p : Matrix m n Y → Prop}
    {f : X → Subtype p} (hf : Regular f) (i : m) :
    Regular fun x => (f x).val i :=
  regular_pi fun j => hf.subtype_val.matrix_apply i j
theorem Regular.units_pi_apply {A : n → Type} [∀ i, Preaffine (A i)]
    [Monoid (∀ i, A i)] {f : X → (∀ i, A i)ˣ} (hf : Regular f) (i : n) :
    Regular fun x => (f x).val i :=
  hf.units_val.apply i
theorem regular_coord' (f : coords X) : Regular fun x => f.val x := regular_coord f
section
variable [CommSemiring Y] [RegularAdd Y] [RegularMul Y]
    {R : Type*} [CommSemiring R] [Algebra R Y]
theorem Regular.aeval {f : X → Y} (hf : Regular f) (p : Polynomial R) :
    Regular fun x => Polynomial.aeval (f x) p := by
  induction p using Polynomial.induction_on with
  | C r => simpa only [Polynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | monomial n r _ =>
    simpa only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] using
      (regular_const (y := algebraMap R Y r)).mul (hf.pow (n+1))
theorem Regular.mv_aeval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n R) : Regular fun x => MvPolynomial.aeval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hf.apply i)
theorem Regular.mv_eval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n Y) : Regular fun x => MvPolynomial.eval (f x) p :=
  hf.mv_aeval p
theorem Regular.poly_eval {f : X → Y} (hf : Regular f)
    (p : Polynomial Y) : Regular fun x => Polynomial.eval (f x) p :=
  hf.aeval p
end
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set Matrix
variable {X Y Z : Type} [HasSigma X] [HasSigma Y] [HasSigma Z]
@[simp] theorem twist_refl_apply (x : X) : twist (.refl _) x = x :=
  twist_refl x
@[simp] theorem twist_symm_twist (σ : GalC) (x : X) :
    twist σ.symm (twist σ x) = x := by
  rw [← twist_trans, RingEquiv.self_trans_symm, twist_refl]
@[simp] theorem twist_twist_symm (σ : GalC) (x : X) :
    twist σ (twist σ.symm x) = x := by
  rw [← twist_trans, RingEquiv.symm_trans_self, twist_refl]
public def twistEquiv (σ : GalC) : X ≃ X where
  toFun := twist σ
  invFun := twist σ.symm
  left_inv := twist_symm_twist _
  right_inv := twist_twist_symm _
@[simp] theorem twistEquiv_apply (σ : GalC) (x : X) :
    twistEquiv σ x = twist σ x := rfl
@[simp] theorem twistEquiv_symm (σ : GalC) :
    (twistEquiv σ : X ≃ X).symm = twistEquiv σ.symm := by ext; rfl
theorem twist_injective (σ : GalC) : Function.Injective (twist σ : X → X) :=
  (twistEquiv σ).injective
@[simp] theorem twist_inj (σ : GalC) {x y : X} : twist σ x = twist σ y ↔ x = y :=
  (twist_injective σ).eq_iff
theorem twist_surjective (σ : GalC) : Function.Surjective (twist σ : X → X) :=
  (twistEquiv σ).surjective
@[simp] theorem twist_complex (σ : GalC) (x : ℂ) : twist σ x = σ x := rfl
@[simp] theorem twist_fst (σ : GalC) (p : X × Y) : (twist σ p).1 = twist σ p.1 := rfl
@[simp] theorem twist_snd (σ : GalC) (p : X × Y) : (twist σ p).2 = twist σ p.2 := rfl
@[simp] theorem twist_prod (σ : GalC) (x : X) (y : Y) :
    twist σ (x, y) = (twist σ x, twist σ y) := rfl
@[simp] theorem twist_pi_apply {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    (σ : GalC) (f : ∀ i, A i) (i : ι) :
    twist σ f i = twist σ (f i) := rfl
@[simp] theorem twist_matrix_apply {m n : Type} (σ : GalC) (x : Matrix m n X)
    (i : m) (j : n) : twist σ x i j = twist σ (x i j) := rfl
@[simp] theorem twist_units_val (σ : GalC) (x : ℂˣ) : (twist σ x : ℂ) = σ x := rfl
@[simp] theorem twist_gl_val {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    (twist σ x : Matrix n n ℂ) = twist σ (x : Matrix n n ℂ) := rfl
theorem twist_matrix_eq_map {m n : Type} (σ : GalC) (x : Matrix m n ℂ) :
    twist σ x = x.map σ := rfl
theorem twist_gl_eq_map {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    twist σ x = GeneralLinearGroup.map σ.toRingHom x := rfl
public class TwistAdd (X : Type) [HasSigma X] [Add X] : Prop where
  twist_add : ∀ (σ : GalC) (x y : X), twist σ (x + y) = twist σ x + twist σ y
public class TwistMul (X : Type) [HasSigma X] [Mul X] : Prop where
  twist_mul : ∀ (σ : GalC) (x y : X), twist σ (x * y) = twist σ x * twist σ y
export TwistMul (twist_mul)
export TwistAdd (twist_add)
@[simp] theorem _simp_b7bd_twist_mul_1 : ∀ {X : Type} {inst : OAI361461.Groups.HasSigma X} {inst_1 : Mul.{0} X} [self : OAI361461.Groups.TwistMul X] (σ : OAI361461.Groups.GalC) (x y : X), Eq.{1} (OAI361461.Groups.HasSigma.twist σ (HMul.hMul.{0, 0, 0} x y)) (HMul.hMul.{0, 0, 0} (OAI361461.Groups.HasSigma.twist σ x) (OAI361461.Groups.HasSigma.twist σ y)) := @_root_.OAI361461.Groups.TwistMul.twist_mul
@[simp] theorem _simp_b7bd_twist_add_2 : ∀ {X : Type} {inst : OAI361461.Groups.HasSigma X} {inst_1 : Add.{0} X} [self : OAI361461.Groups.TwistAdd X] (σ : OAI361461.Groups.GalC) (x y : X), Eq.{1} (OAI361461.Groups.HasSigma.twist σ (HAdd.hAdd.{0, 0, 0} x y)) (HAdd.hAdd.{0, 0, 0} (OAI361461.Groups.HasSigma.twist σ x) (OAI361461.Groups.HasSigma.twist σ y)) := @_root_.OAI361461.Groups.TwistAdd.twist_add
public def twistMulEquiv [Mul X] [TwistMul X] (σ : GalC) : X ≃* X where
  __ := twistEquiv σ
  map_mul' := twist_mul _
@[simp] theorem twistMulEquiv_apply [Mul X] [TwistMul X]
    (σ : GalC) (x : X) : twistMulEquiv σ x = twist σ x := rfl
section
open OAI361461.Groups
variable {X Y : Type} [HasSigma X] [HasSigma Y]
public def _root_.OAI361461.Groups.twistAddEquiv [Add X] [TwistAdd X] (σ : GalC) : X ≃+ X where
  __ := twistEquiv σ
  map_add' := twist_add _
@[simp] theorem _root_.OAI361461.Groups.twistAddEquiv_apply [Add X] [TwistAdd X]
    (σ : GalC) (x : X) : twistAddEquiv σ x = twist σ x := rfl
@[simp] theorem _root_.OAI361461.Groups.twist_zero [AddMonoid X] [TwistAdd X] (σ : GalC) :
    twist σ (0 : X) = 0 :=
  map_zero (twistAddEquiv σ : X ≃+ X)
@[simp] theorem _root_.OAI361461.Groups.twist_neg [AddGroup X] [TwistAdd X] (σ : GalC) (x : X) :
    twist σ (-x) = -twist σ x :=
  map_neg (twistAddEquiv σ) x
@[simp] theorem _root_.OAI361461.Groups.twist_sub [AddGroup X] [TwistAdd X] (σ : GalC) (x y : X) :
    twist σ (x - y) = twist σ x - twist σ y :=
  map_sub (twistAddEquiv σ) x y
@[simp] theorem _root_.OAI361461.Groups.twist_nsmul [AddMonoid X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (n • x) = n • twist σ x :=
  map_nsmul (twistAddEquiv σ) n x
@[simp] theorem _root_.OAI361461.Groups.twist_zsmul [AddGroup X] [TwistAdd X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (n • x) = n • twist σ x :=
  map_zsmul (twistAddEquiv σ) n x
@[simp] theorem _root_.OAI361461.Groups.twist_finsetSum [AddCommMonoid X] [TwistAdd X] {ι : Type*}
    (σ : GalC) (s : Finset ι) (f : ι → X) :
    twist σ (∑ i ∈ s, f i) = ∑ i ∈ s, twist σ (f i) :=
  map_sum (twistAddEquiv σ) f s
public instance _instTwistAddProd [Add X] [Add Y] [TwistAdd X] [TwistAdd Y] :
    TwistAdd (X × Y) where
  twist_add σ x y := Prod.ext (twist_add σ x.1 y.1) (twist_add σ x.2 y.2)
public instance _instTwistAddForall {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    [∀ i, Add (A i)] [∀ i, TwistAdd (A i)] : TwistAdd (∀ i, A i) where
  twist_add σ x y := funext fun i => twist_add σ (x i) (y i)
end
public def twistRingEquiv [Add X] [Mul X] [TwistAdd X] [TwistMul X] (σ : GalC) :
    X ≃+* X where
  __ := twistMulEquiv σ
  map_add' := twist_add _
@[simp] theorem twistRingEquiv_apply [Add X] [Mul X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (x : X) : twistRingEquiv σ x = twist σ x := rfl
@[simp] theorem twist_one [Monoid X] [TwistMul X] (σ : GalC) :
    twist σ (1 : X) = 1 :=
  map_one (twistMulEquiv σ : X ≃* X)
@[simp] theorem twist_inv [Group X] [TwistMul X] (σ : GalC) (x : X) :
    twist σ x⁻¹ = (twist σ x)⁻¹ :=
  map_inv (twistMulEquiv σ) x
@[simp] theorem twist_div [Group X] [TwistMul X] (σ : GalC) (x y : X) :
    twist σ (x / y) = twist σ x / twist σ y :=
  map_div (twistMulEquiv σ) x y
@[simp] theorem twist_pow [Monoid X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_pow (twistMulEquiv σ) x n
@[simp] theorem twist_zpow [Group X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_zpow (twistMulEquiv σ) x n
@[simp] theorem twist_finsetProd [CommMonoid X] [TwistMul X] {ι : Type*}
    (σ : GalC) (s : Finset ι) (f : ι → X) :
    twist σ (∏ i ∈ s, f i) = ∏ i ∈ s, twist σ (f i) :=
  map_prod (twistMulEquiv σ) f s
public instance : TwistMul ℂ where
  twist_mul σ := map_mul σ
public instance : TwistAdd ℂ where
  twist_add σ := map_add σ
public instance [Mul X] [Mul Y] [TwistMul X] [TwistMul Y] :
    TwistMul (X × Y) where
  twist_mul σ x y := Prod.ext (twist_mul σ x.1 y.1) (twist_mul σ x.2 y.2)
public instance {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    [∀ i, Mul (A i)] [∀ i, TwistMul (A i)] : TwistMul (∀ i, A i) where
  twist_mul σ x y := funext fun i => twist_mul σ (x i) (y i)
public instance : TwistMul ℂˣ where
  twist_mul σ := map_mul (Units.map σ.toRingHom.toMonoidHom)
section Matrices
variable {l m n : Type}
public instance [Add X] [TwistAdd X] : TwistAdd (Matrix m n X) :=
  inferInstanceAs (TwistAdd (m → n → X))
@[simp] theorem twist_matrix_mul [Fintype m] [AddCommMonoid X] [Mul X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix l m X) (b : Matrix m n X) :
    twist σ (a * b) = twist σ a * twist σ b := by
  ext
  simp only [Matrix.mul_apply, twist_matrix_apply, twist_finsetSum, twist_mul]
public instance [Fintype n] [AddCommMonoid X] [Mul X] [TwistAdd X] [TwistMul X] :
    TwistMul (Matrix n n X) where
  twist_mul := twist_matrix_mul
public instance [Fintype n] [DecidableEq n] : TwistMul (GL n ℂ) where
  twist_mul σ := map_mul (GeneralLinearGroup.map σ.toRingHom)
@[simp] theorem twist_matrix_mulVec [Fintype n] [Semiring X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (a : Matrix m n X) (v : n → X) :
    twist σ (a *ᵥ v) = twist σ a *ᵥ twist σ v :=
  funext fun i => (twistRingEquiv σ).toRingHom.map_mulVec a v i
theorem twist_matrix_det [Fintype n] [DecidableEq n] [CommRing X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix n n X) :
    twist σ a.det = (twist σ a).det :=
  (twistRingEquiv σ).toRingHom.map_det a
@[simp] theorem twist_matrix_transpose (σ : GalC) (a : Matrix m n X) :
    twist σ aᵀ = (twist σ a)ᵀ := rfl
@[simp] theorem twist_gl_smul [Fintype n] [DecidableEq n]
    (σ : GalC) (g : GL n ℂ) (v : n → ℂ) :
    twist σ (g • v) = twist σ g • twist σ v :=
  twist_matrix_mulVec σ g.val v
end Matrices
variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]
theorem Fixes.refl (K : Type) [Field K] [Algebra K ℂ] :
    Fixes (.refl _) K := fun _ => rfl
theorem Fixes.symm {σ : GalC} (h : Fixes σ K) : Fixes σ.symm K := by
  intro x
  exact σ.injective ((σ.apply_symm_apply _).trans (h x).symm)
theorem Fixes.trans {σ τ : GalC} (h : Fixes σ K) (h' : Fixes τ K) :
    Fixes (σ.trans τ) K := by
  intro x
  rw [RingEquiv.trans_apply, h, h']
theorem Fixes.of_range_subset {σ : GalC} (hσ : Fixes σ L)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    Fixes σ K := by
  intro x
  obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
  rw [← hy]
  exact hσ y
theorem Fixes.of_tower (K : Type) [Field K] [Algebra K ℂ]
    [Algebra K L] [IsScalarTower K L ℂ] {σ : GalC} (h : Fixes σ L) :
    Fixes σ K := by
  intro x
  rw [IsScalarTower.algebraMap_apply K L ℂ]
  exact h _
@[simp] theorem Fixes.rat (σ : GalC) : Fixes σ ℚ := by
  intro x
  rw [eq_ratCast, map_ratCast]
theorem fixes_complex_iff {σ : GalC} : Fixes σ ℂ ↔ σ = .refl _ :=
  ⟨fun h => RingEquiv.ext h, by rintro rfl; exact Fixes.refl _⟩
theorem fixes_algEquiv (e : ℂ ≃ₐ[K] ℂ) : Fixes e.toRingEquiv K := e.commutes
public def Fixes.algEquiv {σ : GalC} (h : Fixes σ K) : ℂ ≃ₐ[K] ℂ where
  __ := σ
  commutes' := h
theorem IsRationalPoint.mono_range {x : X} (hx : IsRationalPoint K x)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_range_subset h)
theorem DefinedOver.mono_range {s : Set X} (hs : DefinedOver K s)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_range_subset h)
theorem EquivariantOver.mono_range {f : X → Y} (hf : EquivariantOver K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
theorem RationalOn.mono_range {s : Set X} {f : s → Y} (hf : RationalOn K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)
section
variable (L) [Algebra K L] [IsScalarTower K L ℂ]
theorem IsRationalPoint.mono {x : X} (hx : IsRationalPoint K x) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_tower K)
theorem DefinedOver.mono {s : Set X} (hs : DefinedOver K s) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_tower K)
theorem EquivariantOver.mono {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
theorem RationalOn.mono {s : Set X} {f : s → Y} (hf : RationalOn K f) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_tower K)
end
theorem IsRationalPoint.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {x : X} (hx : IsRationalPoint ℚ x) : IsRationalPoint K x :=
  fun σ _ => hx σ (.rat σ)
theorem DefinedOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} (hs : DefinedOver ℚ s) : DefinedOver K s :=
  fun σ _ => hs σ (.rat σ)
theorem EquivariantOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {f : X → Y} (hf : EquivariantOver ℚ f) : EquivariantOver K f :=
  fun σ _ => hf σ (.rat σ)
theorem RationalOn.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} {f : s → Y} (hf : RationalOn ℚ f) : RationalOn K f :=
  fun σ _ => hf σ (.rat σ)
@[simp] theorem isRationalPoint_complex (x : X) : IsRationalPoint ℂ x := by
  intro σ h
  rw [fixes_complex_iff.mp h, twist_refl]
@[simp] theorem definedOver_complex (s : Set X) : DefinedOver ℂ s := by
  intro σ h x hx
  rwa [fixes_complex_iff.mp h, twist_refl]
@[simp] theorem equivariantOver_complex (f : X → Y) : EquivariantOver ℂ f := by
  intro σ h x
  rw [fixes_complex_iff.mp h, twist_refl, twist_refl]
@[simp] theorem rationalOn_complex {s : Set X} (f : s → Y) : RationalOn ℂ f := by
  intro σ h
  rw [fixes_complex_iff.mp h]
  intro x hx hx'
  rw [twist_refl]
  exact congrArg f (Subtype.ext (twist_refl _).symm)
@[simp] theorem definedOver_univ : DefinedOver K (univ : Set X) :=
  fun _ _ _ _ => mem_univ _
@[simp] theorem definedOver_empty : DefinedOver K (∅ : Set X) :=
  fun _ _ _ h => h
variable {s t : Set X}
theorem DefinedOver.twist_mem_iff (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) {x : X} :
    twist σ x ∈ s ↔ x ∈ s :=
  ⟨fun hx => by simpa using hs σ.symm h.symm hx, fun hx => hs σ h hx⟩
theorem DefinedOver.preimage_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ ⁻¹' s = s :=
  Set.ext fun _ => hs.twist_mem_iff h
theorem DefinedOver.image_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ '' s = s := by
  calc
    _ = twist σ '' (twist σ ⁻¹' s) := by rw [hs.preimage_twist h]
    _ = _ := image_preimage_eq _ (twist_surjective σ)
theorem DefinedOver.compl (hs : DefinedOver K s) : DefinedOver K sᶜ :=
  fun _ h _ hx => mt (hs.twist_mem_iff h).mp hx
theorem DefinedOver.inter (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∩ t) :=
  fun σ h _ hx => ⟨hs σ h hx.1, ht σ h hx.2⟩
theorem DefinedOver.union (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∪ t) :=
  fun σ h _ hx => Or.imp (fun h' => hs σ h h') (fun h' => ht σ h h') hx
theorem definedOver_iInter {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋂ i, u i) :=
  fun σ h _ hx => mem_iInter.mpr fun i => hu i σ h (mem_iInter.mp hx i)
theorem definedOver_iUnion {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋃ i, u i) := by
  intro σ h x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, hu i σ h hi⟩
theorem DefinedOver.prod {u : Set Y} (hs : DefinedOver K s) (hu : DefinedOver K u) :
    DefinedOver K (s ×ˢ u) :=
  fun σ h _ hx => ⟨hs σ h hx.1, hu σ h hx.2⟩
theorem DefinedOver.image {f : X → Y} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f '' s) := by
  intro σ h
  rintro _ ⟨x, hx, rfl⟩
  rw [hf σ h]
  exact ⟨_, hs σ h hx, rfl⟩
theorem DefinedOver.preimage {f : Y → X} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f ⁻¹' s) := by
  intro σ h y hy
  change f (twist σ y) ∈ s
  rw [← hf σ h]
  exact hs σ h hy
theorem definedOver_singleton_iff {x : X} : DefinedOver K {x} ↔ IsRationalPoint K x := by
  constructor
  · intro h σ hσ
    exact h σ hσ (mem_singleton _)
  · intro h σ hσ
    rintro _ rfl
    exact h σ hσ
theorem DefinedOver.of_isRationalPoint (h : ∀ x ∈ s, IsRationalPoint K x) : DefinedOver K s := by
  intro σ hσ x hx
  rwa [h x hx σ hσ]
theorem DefinedOver.range {f : s → Y} (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Set.range f) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact ⟨_, (hf σ h x hx (hs σ h hx)).symm⟩
theorem DefinedOver.preimage_on {u : Set Y} {f : s → Y} (hu : DefinedOver K u)
    (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Subtype.val '' (f ⁻¹' u)) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, hx', rfl⟩
  refine ⟨⟨_, hs σ h hx⟩, ?_, rfl⟩
  rw [mem_preimage, ← hf σ h x hx]
  exact hu σ h hx'
theorem IsRationalPoint.map {f : X → Y} {x : X} (hx : IsRationalPoint K x)
    (hf : EquivariantOver K f) : IsRationalPoint K (f x) := by
  intro σ h
  rw [hf σ h, hx σ h]
theorem RationalOn.isRationalPoint {f : s → Y} (hf : RationalOn K f)
    {x : s} (hx : IsRationalPoint K x.val) : IsRationalPoint K (f x) := by
  intro σ h
  have hm : twist σ x.val ∈ s := by rw [hx σ h]; exact x.prop
  exact (hf σ h x.val x.prop hm).trans (congrArg f (Subtype.ext (hx σ h)))
theorem isRationalPoint_algebraMap (x : K) :
    IsRationalPoint K (algebraMap K ℂ x) :=
  fun _ h => h x
@[simp] theorem isRationalPoint_one [Monoid X] [TwistMul X] :
    IsRationalPoint K (1 : X) :=
  fun σ _ => twist_one σ
theorem IsRationalPoint.mul [Mul X] [TwistMul X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x * y) := by
  intro σ h
  rw [twist_mul, hx σ h, hy σ h]
theorem IsRationalPoint.inv [Group X] [TwistMul X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K x⁻¹ := by
  intro σ h
  rw [twist_inv, hx σ h]
theorem isRationalPoint_prod_iff {x : X × Y} :
    IsRationalPoint K x ↔ IsRationalPoint K x.1 ∧ IsRationalPoint K x.2 :=
  ⟨fun h => ⟨fun σ hσ => congrArg Prod.fst (h σ hσ), fun σ hσ => congrArg Prod.snd (h σ hσ)⟩,
    fun h σ hσ => Prod.ext (h.1 σ hσ) (h.2 σ hσ)⟩
theorem isRationalPoint_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)] {x : ∀ i, A i} :
    IsRationalPoint K x ↔ ∀ i, IsRationalPoint K (x i) :=
  ⟨fun h i σ hσ => congrFun (h σ hσ) i,
    fun h σ hσ => funext fun i => h i σ hσ⟩
theorem isRationalPoint_matrix_iff {m n : Type} {a : Matrix m n X} :
    IsRationalPoint K a ↔ ∀ i j, IsRationalPoint K (a i j) :=
  isRationalPoint_pi_iff.trans (forall_congr' fun _ => isRationalPoint_pi_iff)
theorem isRationalPoint_units_iff {x : ℂˣ} :
    IsRationalPoint K x ↔ IsRationalPoint K (x : ℂ) :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem isRationalPoint_gl_iff {n : Type} [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ IsRationalPoint K g.val :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩
theorem equivariantOver_id : EquivariantOver K (id : X → X) :=
  fun _ _ _ => rfl
theorem equivariantOver_const {y : Y} (hy : IsRationalPoint K y) :
    EquivariantOver K (fun _ : X => y) :=
  fun σ h _ => hy σ h
theorem EquivariantOver.comp {f : X → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : EquivariantOver K f) :
    EquivariantOver K (g ∘ f) :=
  fun σ h x => (hg σ h (f x)).trans (congrArg g (hf σ h x))
theorem equivariantOver_prod_iff {f : X → Y × Z} :
    EquivariantOver K f ↔ EquivariantOver K (fun x => (f x).1) ∧
      EquivariantOver K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x => congrArg Prod.fst (h σ hσ x),
    fun σ hσ x => congrArg Prod.snd (h σ hσ x)⟩,
    fun h σ hσ x => Prod.ext (h.1 σ hσ x) (h.2 σ hσ x)⟩
theorem equivariantOver_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : X → (∀ i, A i)} :
    EquivariantOver K f ↔ ∀ i, EquivariantOver K (fun x => f x i) :=
  ⟨fun h i σ hσ x => congrFun (h σ hσ x) i,
    fun h σ hσ x => funext fun i => h i σ hσ x⟩
theorem EquivariantOver.mul [Mul Y] [TwistMul Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x * g x) := by
  intro σ h x
  rw [twist_mul, hf σ h, hg σ h]
theorem EquivariantOver.inv [Group Y] [TwistMul Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => (f x)⁻¹) := by
  intro σ h x
  rw [twist_inv, hf σ h]
theorem EquivariantOver.restrict {f : X → Y} (hf : EquivariantOver K f) (s : Set X) :
    RationalOn K (s.domRestrict f) :=
  fun σ h x _ _ => hf σ h x
theorem rationalOn_val : RationalOn K (Subtype.val : s → X) :=
  equivariantOver_id.restrict s
theorem rationalOn_const {y : Y} (hy : IsRationalPoint K y) :
    RationalOn K (fun _ : s => y) :=
  (equivariantOver_const hy).restrict s
theorem rationalOn_iff {f : s → Y} :
    RationalOn K f ↔ ∀ σ : GalC, Fixes σ K → ∀ ⦃x x' : s⦄,
      twist σ x.val = x'.val → twist σ (f x) = f x' := by
  constructor
  · intro h σ hσ
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ (e : twist σ x = x')
    subst x'
    exact h σ hσ x hx hx'
  · intro h σ hσ x hx hx'
    exact h σ hσ rfl
theorem RationalOn.twist_eq {f : s → Y} (hf : RationalOn K f)
    {σ : GalC} (hσ : Fixes σ K) {x x' : s} (h : twist σ x.val = x'.val) :
    twist σ (f x) = f x' :=
  rationalOn_iff.mp hf σ hσ h
theorem RationalOn.comp {u : Set Y} {f : s → u} {g : u → Z}
    (hg : RationalOn K g) (hf : RationalOn K (fun x => (f x).val)) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun _ hσ _ _ h => hg.twist_eq hσ (hf.twist_eq hσ h)
theorem RationalOn.subset {f : s → Y} (hf : RationalOn K f) (h : t ⊆ s) :
    RationalOn K (f ∘ Set.inclusion h) :=
  hf.comp rationalOn_val
theorem EquivariantOver.comp_rationalOn {f : s → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : RationalOn K f) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun σ hσ x _ h =>
    (hg σ hσ (f x)).trans (congrArg g (hf.twist_eq hσ h))
theorem rationalOn_prod_iff {f : s → Y × Z} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).1) ∧ RationalOn K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x hx hx' => congrArg Prod.fst (h σ hσ x hx hx'),
    fun σ hσ x hx hx' => congrArg Prod.snd (h σ hσ x hx hx')⟩,
    fun h σ hσ x hx hx' => Prod.ext (h.1 σ hσ x hx hx') (h.2 σ hσ x hx hx')⟩
theorem rationalOn_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : s → (∀ i, A i)} :
    RationalOn K f ↔ ∀ i, RationalOn K (fun x => f x i) :=
  ⟨fun h i σ hσ x hx hx' => congrFun (h σ hσ x hx hx') i,
    fun h σ hσ x hx hx' => funext fun i => h i σ hσ x hx hx'⟩
theorem rationalOn_matrix_iff {m n : Type} {f : s → Matrix m n Y} :
    RationalOn K f ↔ ∀ i j, RationalOn K (fun x => f x i j) :=
  rationalOn_pi_iff.trans (forall_congr' fun _ => rationalOn_pi_iff)
theorem rationalOn_gl_iff {n : Type} [Fintype n] [DecidableEq n] {f : s → GL n ℂ} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).val) :=
  ⟨fun h σ hσ x hx hx' => congrArg Units.val (h σ hσ x hx hx'),
    fun h σ hσ x hx hx' => Units.ext (h σ hσ x hx hx')⟩
theorem RationalOn.mul [Mul Y] [TwistMul Y]
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x * g x) := by
  intro σ h x hx hx'
  rw [twist_mul, hf σ h x hx hx', hg σ h x hx hx']
theorem RationalOn.inv [Group Y] [TwistMul Y]
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => (f x)⁻¹) := by
  intro σ h x hx hx'
  rw [twist_inv, hf σ h x hx hx']
end OAI361461.Groups
section
open OAI361461.Groups
variable {X Y : Type} [HasSigma X] [HasSigma Y] {K : Type} [Field K] [Algebra K ℂ]
@[simp] theorem _root_.OAI361461.Groups.isRationalPoint_zero [AddMonoid X] [TwistAdd X] :
    IsRationalPoint K (0 : X) :=
  fun σ _ => twist_zero σ
theorem _root_.OAI361461.Groups.IsRationalPoint.add [Add X] [TwistAdd X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x + y) := by
  intro σ h
  rw [twist_add, hx σ h, hy σ h]
theorem _root_.OAI361461.Groups.IsRationalPoint.neg [AddGroup X] [TwistAdd X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K (-x) := by
  intro σ h
  rw [twist_neg, hx σ h]
theorem _root_.OAI361461.Groups.EquivariantOver.add [Add Y] [TwistAdd Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x + g x) := by
  intro σ h x
  rw [twist_add, hf σ h, hg σ h]
theorem _root_.OAI361461.Groups.EquivariantOver.neg [AddGroup Y] [TwistAdd Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => -f x) := by
  intro σ h x
  rw [twist_neg, hf σ h]
theorem _root_.OAI361461.Groups.RationalOn.add [Add Y] [TwistAdd Y] {s : Set X}
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x + g x) := by
  intro σ h x hx hx'
  rw [twist_add, hf σ h x hx hx', hg σ h x hx hx']
theorem _root_.OAI361461.Groups.RationalOn.neg [AddGroup Y] [TwistAdd Y] {s : Set X}
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => -f x) := by
  intro σ h x hx hx'
  rw [twist_neg, hf σ h x hx hx']
end
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix Set
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
theorem Regular.map_range_pull {f : X → Y} (hf : Regular f) :
    hf.pull.range.map (coords X).val = (coords Y).map (functionPull f) := by
  rw [← AlgHom.range_comp]
  change ((functionPull f).comp (coords Y).val).range = _
  rw [AlgHom.range_comp, Subalgebra.range_val]
theorem ZInducing.of_comp {f : X → Y} {g : Y → Z}
    (h : ZInducing (g ∘ f)) (hf : Regular f) (hg : Regular g) :
    ZInducing f :=
  hf.zInducing_iff.mpr <| Function.Surjective.of_comp
    (show Function.Surjective (hf.pull ∘ hg.pull) from h.surjective_pull)
theorem Regular.zInducing_of_leftInverse {f : X → Y} {g : Y → X}
    (hf : Regular f) (hg : Regular g) (h : Function.LeftInverse g f) :
    ZInducing f :=
  ZInducing.of_comp (by rw [h.id]; exact zInducing_id) hf hg
theorem ZInducing.comp_iff {g : Y → Z} (hg : ZInducing g) {f : X → Y} :
    ZInducing (g ∘ f) ↔ ZInducing f :=
  ⟨fun h => h.of_comp (hg.regular_iff.mpr h.regular) hg.regular, hg.comp⟩
theorem ZInducing.of_factors {f : X → Y} {g : Y → Z} {h : X → Z}
    (hh : ZInducing h) (hf : Regular f) (hg : Regular g)
    (he : ∀ x, g (f x) = h x) : ZInducing f :=
  ZInducing.of_comp ((funext he : g ∘ f = h).symm ▸ hh) hf hg
theorem ZInducing.restrict {f : X → Y} (hf : ZInducing f) (s : Set X) :
    ZInducing (s.domRestrict f) :=
  hf.comp zInducing_subtype_val
theorem zInducing_inclusion {s t : Set X} (h : s ⊆ t) :
    ZInducing (inclusion h) :=
  zInducing_subtype_val.comp_iff.mp zInducing_subtype_val
theorem ZInducing.fg {f : X → Y} (hf : ZInducing f) (hy : (coords Y).FG) :
    (coords X).FG := by
  rw [hf]
  exact hy.map _
theorem sup_range_pull_prod :
    (regular_fst (X := X) (Y := Y)).pull.range ⊔ regular_snd.pull.range = ⊤ := by
  apply Subalgebra.map_injective (f := (coords (X × Y)).val) Subtype.val_injective
  rw [Algebra.map_sup, Regular.map_range_pull, Regular.map_range_pull, Algebra.map_top,
    Subalgebra.range_val]
  rfl
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
theorem iSup_range_pull_pi :
    ⨆ i, (regular_apply (A := A) i).pull.range = ⊤ := by
  apply Subalgebra.map_injective (f := (coords (∀ i, A i)).val) Subtype.val_injective
  rw [(Subalgebra.gc_map_comap _).l_iSup, Algebra.map_top, Subalgebra.range_val]
  simp_rw [Regular.map_range_pull]
  rfl
omit [Preaffine X] in
theorem ZInducing.map_le_of_square {W : Type} [Preaffine W]
    {g : Z → W} {p : X → Z} {q : Y → W} {f : X → Y}
    (hg : ZInducing g) (hq : Regular q) (h : ∀ x, q (f x) = g (p x)) :
    (coords Z).map (functionPull p) ≤ (coords Y).map (functionPull f) := by
  apply Subalgebra.map_le.mpr
  intro a ha
  obtain ⟨b, hb, rfl⟩ := hg.exists_extend (Groups.regular_iff.mpr ha)
  exact Subalgebra.mem_map.mpr ⟨_, (hb.comp hq).mem_coords, funext fun x => congrArg b (h x)⟩
theorem ZInducing.prodMap {W : Type} [Preaffine W]
    {f : X → Z} {g : Y → W} (hf : ZInducing f) (hg : ZInducing g) :
    ZInducing (Prod.map f g) :=
  le_antisymm (sup_le
    (hf.map_le_of_square regular_fst fun _ => rfl)
    (hg.map_le_of_square regular_snd fun _ => rfl))
    (regular_iff_map_le.mp ((hf.regular.comp regular_fst).prodMk
      (hg.regular.comp regular_snd)))
theorem zInducing_piMap {B : ι → Type} [∀ i, Preaffine (B i)]
    {f : ∀ i, A i → B i} (hf : ∀ i, ZInducing (f i)) :
    ZInducing (fun x : ∀ i, A i => fun i => f i (x i)) :=
  le_antisymm (iSup_le fun i => (hf i).map_le_of_square (regular_apply i) fun _ => rfl)
    (regular_iff_map_le.mp (regular_pi fun i => (hf i).regular.comp (regular_apply i)))
theorem coords_complex : coords ℂ = Algebra.adjoin ℂ {id} := rfl
theorem coords_pi_complex :
    coords (ι → ℂ) = Algebra.adjoin ℂ (range fun i x => x i) := by
  refine le_antisymm (iSup_le fun i => ?_) (Algebra.adjoin_le ?_)
  · rw [coords_complex, AlgHom.map_adjoin_singleton]
    exact Algebra.adjoin_mono (singleton_subset_iff.mpr (mem_range.mpr ⟨i, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    exact (regular_apply i).mem_coords
theorem zInducing_pi_complex_iff {g : X → ι → ℂ} :
    ZInducing g ↔ Algebra.adjoin ℂ (range fun i x => g x i) = coords X := by
  rw [ZInducing, coords_pi_complex, AlgHom.map_adjoin, ← range_comp, eq_comm]
  rfl
theorem zInducing_of_adjoin {s : Set (X → ℂ)} (hs : Algebra.adjoin ℂ s = coords X) :
    ZInducing (fun x (f : s) => f.val x) := by
  apply zInducing_pi_complex_iff.mpr
  simpa using hs
section Algebra
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
theorem adjoin_eq_top_iff {S : Subalgebra k R} {s : Set S} :
    Algebra.adjoin k s = ⊤ ↔ Algebra.adjoin k (S.val '' s) = S := by
  rw [← (Subalgebra.map_injective (f := S.val) Subtype.val_injective).eq_iff,
    AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
theorem exists_finite_of_mem_adjoin {s : Set R} {x : R} (hx : x ∈ Algebra.adjoin k s) :
    ∃ t : Set R, t.Finite ∧ t ⊆ s ∧ x ∈ Algebra.adjoin k t := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨{y}, finite_singleton _, singleton_subset_iff.mpr hy,
      Algebra.subset_adjoin (mem_singleton _)⟩
  | algebraMap c =>
    exact ⟨∅, finite_empty, empty_subset _, (Algebra.adjoin k _).algebraMap_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨t, ft, ht, hx⟩ := hx
    obtain ⟨u, fu, hu, hy⟩ := hy
    exact ⟨_, ft.union fu, union_subset ht hu, add_mem
      (Algebra.adjoin_mono subset_union_left hx)
      (Algebra.adjoin_mono subset_union_right hy)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨t, ft, ht, hx⟩ := hx
    obtain ⟨u, fu, hu, hy⟩ := hy
    exact ⟨_, ft.union fu, union_subset ht hu, mul_mem
      (Algebra.adjoin_mono subset_union_left hx)
      (Algebra.adjoin_mono subset_union_right hy)⟩
theorem exists_fin_generators {S : Subalgebra k R} (hfg : S.FG)
    {s : Set R} (hs : Algebra.adjoin k s = S) :
    ∃ (n : ℕ) (f : Fin n → R), Algebra.adjoin k (range f) = S ∧ ∀ i, f i ∈ s := by
  obtain ⟨t, ht, rfl⟩ := Subalgebra.fg_def.mp hfg
  have := ht.fintype
  have h (i : t) : i.val ∈ Algebra.adjoin k s := hs.symm ▸ Algebra.subset_adjoin i.prop
  choose u fu hu hu' using fun i => exists_finite_of_mem_adjoin (h i)
  let v := ⋃ i, u i
  have hv : v ⊆ s := iUnion_subset hu
  have := (finite_iUnion fu).fintype
  let e := Fintype.equivFin v
  refine ⟨_, Subtype.val ∘ e.symm, ?_, fun _ => hv (e.symm _).prop⟩
  have he : range (Subtype.val ∘ e.symm) = v := by simp [range_comp]
  rw [he]
  refine le_antisymm ((Algebra.adjoin_mono hv).trans (le_of_eq hs)) (Algebra.adjoin_le ?_)
  exact fun x hx => Algebra.adjoin_mono (subset_iUnion u _) (hu' ⟨x, hx⟩)
end Algebra
theorem zInducing_coord_iff {f : ι → coords X} :
    ZInducing (fun x i => (f i).val x) ↔ Algebra.adjoin ℂ (range f) = ⊤ := by
  rw [adjoin_eq_top_iff, ← range_comp, zInducing_pi_complex_iff]
  rfl
theorem zInducing_coords :
    ZInducing (fun (x : X) (f : coords X) => f.val x) :=
  (zInducing_coord_iff (f := id)).mpr (by simp)
theorem coords_fg_iff :
    (coords X).FG ↔ ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f := by
  constructor
  · intro h
    obtain ⟨n, g, hg, -⟩ := exists_fin_generators h (Algebra.adjoin_eq _)
    exact ⟨n, fun x i => g i x, zInducing_pi_complex_iff.mpr hg⟩
  · rintro ⟨_, _, h⟩
    exact Subalgebra.fg_def.mpr ⟨_, finite_range _, zInducing_pi_complex_iff.mp h⟩
theorem ZInducing.adjoin_eq_top {g : X → ι → ℂ} (hg : ZInducing g) :
    Algebra.adjoin ℂ (range fun i => (hg.regular.apply i).coord) = ⊤ :=
  zInducing_coord_iff.mp hg
theorem zInducing_iff_surjective_aeval {f : ι → coords X} :
    ZInducing (fun x i => (f i).val x) ↔
      Function.Surjective (MvPolynomial.aeval (R := ℂ) f) := by
  rw [zInducing_coord_iff, ← MvPolynomial.aeval_range, AlgHom.range_eq_top]
theorem ZInducing.surjective_aeval {g : X → ι → ℂ} (hg : ZInducing g) :
    Function.Surjective
      (MvPolynomial.aeval (R := ℂ) fun i => (hg.regular.apply i).coord) :=
  zInducing_iff_surjective_aeval.mp hg
variable {R : Type*} [CommSemiring R] [Algebra R ℂ]
theorem coord_mv_aeval_apply (g : ι → coords X) (p : MvPolynomial ι R) (x : X) :
    (MvPolynomial.aeval g p).val x = MvPolynomial.aeval (fun i => (g i).val x) p :=
  MvPolynomial.comp_aeval_apply g ((point x).restrictScalars R) p
theorem coord_aeval_apply (g : coords X) (p : Polynomial R) (x : X) :
    (Polynomial.aeval g p).val x = Polynomial.aeval (g.val x) p :=
  (Polynomial.aeval_algHom_apply ((point x).restrictScalars R) g p).symm
theorem ZInducing.regular_iff_polynomial {g : X → ι → ℂ} (hg : ZInducing g) {f : X → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval (g x) p = f x := by
  constructor
  · intro hf
    obtain ⟨p, hp⟩ := hg.surjective_aeval hf.coord
    refine ⟨p, fun x => ?_⟩
    have hx := congrFun (congrArg Subtype.val hp) x
    rw [coord_mv_aeval_apply] at hx
    exact hx
  · rintro ⟨p, hp⟩
    exact (hg.regular.mv_eval p).congr hp
theorem regular_pi_complex_iff {f : (ι → ℂ) → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval x p = f x :=
  zInducing_id.regular_iff_polynomial
public def mvPolyEquivCoords (ι : Type) : MvPolynomial ι ℂ ≃ₐ[ℂ] coords (ι → ℂ) :=
  AlgEquiv.ofBijective
    (MvPolynomial.aeval fun i => (regular_apply i).coord)
    ⟨by
      intro p q h
      apply MvPolynomial.funext
      intro x
      have hx := congrFun (congrArg Subtype.val h) x
      rw [coord_mv_aeval_apply, coord_mv_aeval_apply] at hx
      exact hx,
    zInducing_iff_surjective_aeval.mp zInducing_id⟩
@[simp] theorem mvPolyEquivCoords_apply (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    (mvPolyEquivCoords ι p).val x = MvPolynomial.eval x p :=
  coord_mv_aeval_apply (fun i => (regular_apply i).coord) p x
@[simp] theorem mvPolyEquivCoords_X (i : ι) :
    mvPolyEquivCoords ι (MvPolynomial.X i) = (regular_apply i).coord :=
  MvPolynomial.aeval_X _ _
theorem mvPolyEquivCoords_toAlgHom :
    (mvPolyEquivCoords ι).toAlgHom = MvPolynomial.aeval fun i => (regular_apply i).coord :=
  rfl
@[simp] theorem eval_mvPolyEquivCoords_symm (f : coords (ι → ℂ)) (x : ι → ℂ) :
    MvPolynomial.eval x ((mvPolyEquivCoords ι).symm f) = f.val x := by
  rw [← mvPolyEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem adjoin_complex_coord :
    Algebra.adjoin ℂ {(regular_id (X := ℂ)).coord} = ⊤ := by
  rw [adjoin_eq_top_iff, image_singleton]
  rfl
public def polyEquivCoords : Polynomial ℂ ≃ₐ[ℂ] coords ℂ :=
  AlgEquiv.ofBijective (Polynomial.aeval regular_id.coord)
    ⟨by
      intro p q h
      apply Polynomial.funext
      intro x
      have hx := congrFun (congrArg Subtype.val h) x
      rw [coord_aeval_apply, coord_aeval_apply] at hx
      exact hx, by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
      exact adjoin_complex_coord⟩
@[simp] theorem polyEquivCoords_apply (p : Polynomial ℂ) (x : ℂ) :
    (polyEquivCoords p).val x = p.eval x :=
  coord_aeval_apply regular_id.coord p x
@[simp] theorem polyEquivCoords_X :
    polyEquivCoords Polynomial.X = regular_id.coord :=
  Polynomial.aeval_X _
theorem polyEquivCoords_toAlgHom :
    polyEquivCoords.toAlgHom = Polynomial.aeval regular_id.coord := rfl
@[simp] theorem eval_polyEquivCoords_symm (f : coords ℂ) (x : ℂ) :
    (polyEquivCoords.symm f).eval x = f.val x := by
  rw [← polyEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem regular_complex_iff {f : ℂ → ℂ} :
    Regular f ↔ ∃ p : Polynomial ℂ, ∀ x, p.eval x = f x :=
  ⟨fun hf => ⟨_, eval_polyEquivCoords_symm hf.coord⟩,
   fun ⟨p, hp⟩ => (regular_id.poly_eval p).congr hp⟩
section
variable [HasSigma X] [HasSigma Y]
theorem Regular.map_le_adjoin_rat [RationalFrame Y]
    {f : X → Y} (hf : Regular f) (he : EquivariantOver ℚ f) :
    (coords Y).map (functionPull f) ≤
      Algebra.adjoin ℂ {g | g ∈ coords X ∧ EquivariantOver ℚ g} := by
  apply Subalgebra.map_le.mpr
  refine (RationalFrame.generated Y).trans (Algebra.adjoin_le ?_)
  rintro g ⟨hg, he'⟩
  exact Algebra.subset_adjoin ⟨hf hg, he'.comp he⟩
theorem ZInducing.rationalFrame [RationalFrame Y] {f : X → Y}
    (hf : ZInducing f) (he : EquivariantOver ℚ f) :
    RationalFrame X :=
  ⟨(le_of_eq hf).trans (hf.regular.map_le_adjoin_rat he)⟩
public instance : RationalFrame ℂ where
  generated :=
    Algebra.adjoin_mono (singleton_subset_iff.mpr ⟨regular_id.mem_coords, equivariantOver_id⟩)
public instance [RationalFrame X] [RationalFrame Y] : RationalFrame (X × Y) where
  generated := sup_le
    (regular_fst.map_le_adjoin_rat fun _ _ _ => rfl)
    (regular_snd.map_le_adjoin_rat fun _ _ _ => rfl)
public instance [∀ i, HasSigma (A i)] [∀ i, RationalFrame (A i)] :
    RationalFrame (∀ i, A i) where
  generated := iSup_le fun i => (regular_apply i).map_le_adjoin_rat fun _ _ _ => rfl
public instance {m n : Type} [RationalFrame X] : RationalFrame (Matrix m n X) :=
  inferInstanceAs (RationalFrame (m → n → X))
public instance : RationalFrame ℂˣ :=
  zInducing_units.rationalFrame fun _ _ _ => rfl
public instance {n : Type} [Fintype n] [DecidableEq n] : RationalFrame (GL n ℂ) :=
  zInducing_units.rationalFrame fun _ _ _ => rfl
variable [RationalFrame X]
theorem adjoin_rat :
    Algebra.adjoin ℂ {f | f ∈ coords X ∧ EquivariantOver ℚ f} = coords X :=
  le_antisymm (Algebra.adjoin_le fun _ hf => hf.1) (RationalFrame.generated X)
theorem exists_zInducing_rat (X : Type) [Preaffine X] [HasSigma X] [RationalFrame X] :
    ∃ (ι : Type) (f : X → ι → ℂ), ZInducing f ∧ EquivariantOver ℚ f :=
  ⟨_, _, zInducing_of_adjoin adjoin_rat, equivariantOver_pi_iff.mpr fun i => i.prop.2⟩
theorem exists_zInducing_fin_rat (hfg : (coords X).FG) :
    ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f ∧ EquivariantOver ℚ f := by
  obtain ⟨n, g, hg, he⟩ := exists_fin_generators hfg adjoin_rat
  exact ⟨n, fun x i => g i x, zInducing_pi_complex_iff.mpr hg,
    equivariantOver_pi_iff.mpr fun i => (he i).2⟩
theorem Regular.conjugate_scalar {f : X → ℂ} (hf : Regular f) (σ : GalC) :
    Regular (fun x => σ (f (twist σ.symm x))) := by
  replace hf := RationalFrame.generated X hf.mem_coords
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine (regular_iff.mpr hg.1).congr fun x => ?_
    exact ((hg.2 σ (.rat σ) _).trans (congrArg g (twist_twist_symm σ x))).symm
  | algebraMap c => exact regular_const (X := X) (y := σ c)
  | add _ _ _ _ hx hy => exact (hx.add hy).congr fun _ => (map_add σ _ _).symm
  | mul _ _ _ _ hx hy => exact (hx.mul hy).congr fun _ => (map_mul σ _ _).symm
theorem Regular.conjugate [RationalFrame Y]
    {f : X → Y} (hf : Regular f) (σ : GalC) :
    Regular (fun x => twist σ (f (twist σ.symm x))) := by
  apply regular_of_generators (RationalFrame.generated Y)
  rintro g ⟨hg, he⟩
  exact (((regular_iff.mpr hg).comp hf).conjugate_scalar σ).congr fun _ => he σ (.rat σ) _
theorem Regular.conjugate_on [RationalFrame Y] {s t : Set X} {f : s → Y} (hf : Regular f)
    (σ : GalC) (h : MapsTo (twist σ.symm) t s) :
    Regular (fun x : t => twist σ (f ⟨_, h x.prop⟩)) := by
  apply regular_of_generators (RationalFrame.generated Y)
  rintro g ⟨hg, he⟩
  obtain ⟨a, ha, ha'⟩ := regular_on_iff.mp ((regular_iff.mpr hg).comp hf)
  exact ((ha.conjugate_scalar σ).restrict t).congr fun x =>
    (congrArg σ (ha' ⟨_, h x.prop⟩)).trans (he σ (.rat σ) _)
end
public class ZFiniteType (X : Type) [Preaffine X] : Prop where
  fg (X) : (coords X).FG
public instance [ZFiniteType X] : Algebra.FiniteType ℂ (coords X) :=
  (Subalgebra.fg_iff_finiteType _).mp (ZFiniteType.fg X)
public instance [ZFiniteType X] : IsNoetherianRing (coords X) :=
  isNoetherianRing_of_fg (ZFiniteType.fg X)
public instance (priority := 100) [Affine X] : ZFiniteType X := ⟨Affine.fg X⟩
public instance : ZFiniteType ℂ :=
  ⟨Subalgebra.fg_def.mpr ⟨_, finite_singleton _, coords_complex.symm⟩⟩
public instance [ZFiniteType X] [ZFiniteType Y] : ZFiniteType (X × Y) :=
  ⟨((ZFiniteType.fg X).map _).sup ((ZFiniteType.fg Y).map _)⟩
theorem subalgebra_fg_iSup {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    [Finite ι] {S : ι → Subalgebra k R} (h : ∀ i, (S i).FG) :
    (⨆ i, S i).FG := by
  choose t ft ht using fun i => Subalgebra.fg_def.mp (h i)
  exact Subalgebra.fg_def.mpr ⟨_, finite_iUnion ft,
    by rw [Algebra.adjoin_iUnion]; simp_rw [ht]⟩
public instance [Finite ι] [∀ i, ZFiniteType (A i)] : ZFiniteType (∀ i, A i) :=
  ⟨subalgebra_fg_iSup fun i => (ZFiniteType.fg (A i)).map _⟩
public instance {m n : Type} [Finite m] [Finite n] [ZFiniteType X] :
    ZFiniteType (Matrix m n X) :=
  inferInstanceAs (ZFiniteType (m → n → X))
theorem ZInducing.finiteType [ZFiniteType Y] {f : X → Y} (hf : ZInducing f) :
    ZFiniteType X :=
  ⟨hf.fg (ZFiniteType.fg Y)⟩
public instance [ZFiniteType X] {p : X → Prop} : ZFiniteType (Subtype p) :=
  zInducing_subtype_val.finiteType
public instance [ZFiniteType X] [Monoid X] : ZFiniteType Xˣ :=
  zInducing_units.finiteType
theorem exists_zInducing_fin (X : Type) [Preaffine X] [ZFiniteType X] :
    ∃ (n : ℕ) (f : X → Fin n → ℂ), ZInducing f :=
  coords_fg_iff.mp (ZFiniteType.fg X)
public class ZSeparated (X : Type) [Preaffine X] : Prop where
  point_injective : Function.Injective (@point X _)
export ZSeparated (point_injective)
public instance (priority := 100) [Affine X] : ZSeparated X :=
  ⟨(Affine.bijective_point X).injective⟩
@[simp] theorem point_inj [ZSeparated X] {x y : X} : point x = point y ↔ x = y :=
  point_injective.eq_iff
theorem eq_of_coords [ZSeparated X] {x y : X}
    (h : ∀ f : coords X, f.val x = f.val y) : x = y :=
  point_injective (AlgHom.ext h)
theorem ZInducing.injective [ZSeparated X] {f : X → Y} (hf : ZInducing f) :
    Function.Injective f := by
  intro x y he
  apply eq_of_coords
  intro g
  obtain ⟨p, rfl⟩ := hf.surjective_pull g
  exact congrArg p.val he
theorem Regular.congr_of_point_eq [ZSeparated Y] {f : X → Y}
    (hf : Regular f) {x y : X} (h : point x = point y) : f x = f y :=
  eq_of_coords fun g => DFunLike.congr_fun h (hf.pull g)
theorem Regular.zSeparated [ZSeparated Y] {f : X → Y}
    (hf : Regular f) (hi : Function.Injective f) : ZSeparated X :=
  ⟨fun _ _ h => hi (hf.congr_of_point_eq h)⟩
public instance : ZSeparated ℂ :=
  ⟨fun _ _ h => DFunLike.congr_fun h regular_id.coord⟩
public instance [ZSeparated X] [ZSeparated Y] : ZSeparated (X × Y) :=
  ⟨fun _ _ h => Prod.ext (regular_fst.congr_of_point_eq h)
    (regular_snd.congr_of_point_eq h)⟩
public instance [∀ i, ZSeparated (A i)] : ZSeparated (∀ i, A i) :=
  ⟨fun _ _ h => funext fun i => (regular_apply i).congr_of_point_eq h⟩
public instance {m n : Type} [ZSeparated X] : ZSeparated (Matrix m n X) :=
  inferInstanceAs (ZSeparated (m → n → X))
public instance [ZSeparated X] {p : X → Prop} : ZSeparated (Subtype p) :=
  regular_subtype_val.zSeparated Subtype.val_injective
public instance [ZSeparated X] [Monoid X] : ZSeparated Xˣ :=
  regular_units_val.zSeparated Units.val_injective
theorem Regular.ext_of_pull [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : hf.pull = hg.pull) : f = g :=
  funext fun x => eq_of_coords fun p =>
    congrFun (congrArg Subtype.val (DFunLike.congr_fun h p)) x
section
variable {S : Type*} [Semiring S] [Algebra ℂ S]
theorem coords_complex_hom_ext {φ ψ : coords ℂ →ₐ[ℂ] S}
    (h : φ regular_id.coord = ψ regular_id.coord) : φ = ψ :=
  AlgHom.ext_of_adjoin_eq_top adjoin_complex_coord (by rintro _ rfl; exact h)
theorem coords_prod_hom_ext {φ ψ : coords (X × Y) →ₐ[ℂ] S}
    (h₁ : φ.comp regular_fst.pull = ψ.comp regular_fst.pull)
    (h₂ : φ.comp regular_snd.pull = ψ.comp regular_snd.pull) :
    φ = ψ := by
  have h : ⊤ ≤ φ.equalizer ψ := by
    rw [← sup_range_pull_prod]
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h₁ x
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h₂ x
  exact AlgHom.ext fun _ => h Algebra.mem_top
theorem coords_pi_hom_ext {φ ψ : coords (∀ i, A i) →ₐ[ℂ] S}
    (h : ∀ i, φ.comp (regular_apply i).pull = ψ.comp (regular_apply i).pull) :
    φ = ψ := by
  have hh : ⊤ ≤ φ.equalizer ψ := by
    rw [← iSup_range_pull_pi]
    apply iSup_le
    rintro i _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (h i) x
  exact AlgHom.ext fun _ => hh Algebra.mem_top
end
theorem point_surjective [Affine X] : Function.Surjective (@point X _) :=
  (Affine.bijective_point X).surjective
theorem affine_of_point_surjective [ZFiniteType X] [ZSeparated X]
    (h : Function.Surjective (@point X _)) : Affine X :=
  ⟨ZFiniteType.fg X, point_injective, h⟩
public instance : Affine ℂ :=
  affine_of_point_surjective fun φ => ⟨φ regular_id.coord, coords_complex_hom_ext rfl⟩
public instance [Affine X] [Affine Y] : Affine (X × Y) := by
  apply affine_of_point_surjective
  intro φ
  obtain ⟨x, hx⟩ := point_surjective (φ.comp regular_fst.pull)
  obtain ⟨y, hy⟩ := point_surjective (φ.comp regular_snd.pull)
  exact ⟨(x, y), coords_prod_hom_ext hx hy⟩
public instance [Finite ι] [∀ i, Affine (A i)] : Affine (∀ i, A i) := by
  apply affine_of_point_surjective
  intro φ
  choose x hx using fun i => point_surjective (φ.comp (regular_apply i).pull)
  exact ⟨x, coords_pi_hom_ext hx⟩
public instance {m n : Type} [Finite m] [Finite n] [Affine X] :
    Affine (Matrix m n X) :=
  inferInstanceAs (Affine (m → n → X))
theorem exists_regular_pull [Affine Y] (φ : coords Y →ₐ[ℂ] coords X) :
    ∃ (f : X → Y) (hf : Regular f), hf.pull = φ := by
  choose f hf using fun x => point_surjective ((point x).comp φ)
  have e (p : coords Y) : p.val ∘ f = (φ p).val :=
    funext fun x => DFunLike.congr_fun (hf x) p
  have hr : Regular f := by
    rintro p hp
    exact (e ⟨p, hp⟩).symm ▸ (φ ⟨p, hp⟩).prop
  exact ⟨f, hr, AlgHom.ext fun p => Subtype.ext (e p)⟩
public def regularPullEquiv (X Y : Type) [Preaffine X] [Preaffine Y] [Affine Y] :
    {f : X → Y // Regular f} ≃ (coords Y →ₐ[ℂ] coords X) :=
  Equiv.ofBijective (fun f => f.prop.pull)
    ⟨fun f g h => Subtype.ext (f.prop.ext_of_pull g.prop h), fun φ => by
      obtain ⟨f, hf, h⟩ := exists_regular_pull φ
      exact ⟨⟨f, hf⟩, h⟩⟩
@[simp] theorem regularPullEquiv_apply [Affine Y] (f : {f : X → Y // Regular f}) :
    regularPullEquiv X Y f = f.prop.pull := rfl
@[simp] theorem pull_regularPullEquiv_symm [Affine Y] (φ : coords Y →ₐ[ℂ] coords X) :
    ((regularPullEquiv X Y).symm φ).prop.pull = φ :=
  (regularPullEquiv X Y).apply_symm_apply φ
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_0ccb_zariski_1 : (X : Type) → [OAI361461.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI361461.Groups.zariski
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X} {x : X}
theorem ZOpen.isOpen (h : ZOpen s) : IsOpen s := h
theorem ZClosed.isClosed (h : ZClosed s) : IsClosed s := h
@[simp] theorem zClosed_univ : ZClosed (univ : Set X) := isClosed_univ
@[simp] theorem zClosed_empty : ZClosed (∅ : Set X) := isClosed_empty
@[simp] theorem zOpen_univ : ZOpen (univ : Set X) := isOpen_univ
@[simp] theorem zOpen_empty : ZOpen (∅ : Set X) := isOpen_empty
theorem ZClosed.compl (h : ZClosed s) : ZOpen sᶜ := h.isClosed.isOpen_compl
theorem ZOpen.compl (h : ZOpen s) : ZClosed sᶜ := h.isOpen.isClosed_compl
@[simp] theorem zClosed_compl_iff : ZClosed sᶜ ↔ ZOpen s := isClosed_compl_iff
@[simp] theorem zOpen_compl_iff : ZOpen sᶜ ↔ ZClosed s := isOpen_compl_iff
theorem ZClosed.union (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∪ t) :=
  hs.isClosed.union ht
theorem ZClosed.inter (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∩ t) :=
  hs.isClosed.inter ht
theorem ZOpen.union (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∪ t) :=
  hs.isOpen.union ht
theorem ZOpen.inter (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∩ t) :=
  hs.isOpen.inter ht
theorem ZClosed.sdiff (hs : ZClosed s) (ht : ZOpen t) : ZClosed (s \ t) :=
  hs.isClosed.sdiff ht
theorem ZOpen.sdiff (hs : ZOpen s) (ht : ZClosed t) : ZOpen (s \ t) :=
  hs.isOpen.sdiff ht
section
variable {ι : Sort*} {u : ι → Set X}
theorem zClosed_iInter (hu : ∀ i, ZClosed (u i)) : ZClosed (⋂ i, u i) :=
  isClosed_iInter hu
theorem zClosed_sInter {U : Set (Set X)} (h : ∀ t ∈ U, ZClosed t) : ZClosed (⋂₀ U) :=
  isClosed_sInter h
theorem zOpen_iUnion (hu : ∀ i, ZOpen (u i)) : ZOpen (⋃ i, u i) :=
  isOpen_iUnion hu
theorem zClosed_iUnion [Finite ι] (hu : ∀ i, ZClosed (u i)) : ZClosed (⋃ i, u i) :=
  isClosed_iUnion_of_finite hu
theorem zOpen_iInter [Finite ι] (hu : ∀ i, ZOpen (u i)) : ZOpen (⋂ i, u i) :=
  isOpen_iInter_of_finite hu
theorem zClosed_setOf_forall {p : X → ι → Prop} (hp : ∀ i, ZClosed {x | p x i}) :
    ZClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact zClosed_iInter hp
end
theorem subset_zClosure : s ⊆ zClosure s := subset_closure
theorem zClosed_zClosure : ZClosed (zClosure s) := isClosed_closure
theorem ZClosed.zClosure_eq (h : ZClosed s) : zClosure s = s := h.isClosed.closure_eq
theorem zClosure_minimal (h : s ⊆ t) (ht : ZClosed t) : zClosure s ⊆ t := closure_minimal h ht
theorem zClosure_mono (h : s ⊆ t) : zClosure s ⊆ zClosure t := closure_mono h
@[simp] theorem zClosure_zClosure : zClosure (zClosure s) = zClosure s :=
  zClosed_zClosure.zClosure_eq
@[simp] theorem zClosure_empty : zClosure (∅ : Set X) = ∅ := zClosed_empty.zClosure_eq
@[simp] theorem zClosure_univ : zClosure (univ : Set X) = univ := zClosed_univ.zClosure_eq
theorem zClosure_union : zClosure (s ∪ t) = zClosure s ∪ zClosure t := closure_union
@[simp] theorem zClosure_nonempty : (zClosure s).Nonempty ↔ s.Nonempty := closure_nonempty_iff
theorem ZOpen.inter_zClosure (hs : ZOpen s) :
    s ∩ zClosure t ⊆ zClosure (s ∩ t) :=
  hs.isOpen.inter_closure
theorem isTopologicalBasis_zariski :
    IsTopologicalBasis (range fun f : coords X => {x | f.val x ≠ 0}) := by
  have h : univ ∈ range fun f : coords X => {x | f.val x ≠ 0} := by
    refine ⟨1, ?_⟩
    exact eq_univ_of_forall fun _ => (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [← insert_eq_of_mem h]
  apply isTopologicalBasis_of_subbasis_of_inter rfl
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  exact ⟨f * g, Set.ext fun _ => mul_ne_zero_iff⟩
theorem zOpen_coord_ne_zero (f : coords X) : ZOpen {x | f.val x ≠ 0} :=
  isTopologicalBasis_zariski.isOpen (mem_range_self f)
theorem zClosed_coord_eq_zero (f : coords X) : ZClosed {x | f.val x = 0} :=
  zOpen_compl_iff.mp (zOpen_coord_ne_zero f)
theorem Regular.zClosed_eq_zero {f : X → ℂ} (hf : Regular f) : ZClosed {x | f x = 0} :=
  zClosed_coord_eq_zero hf.coord
theorem Regular.zOpen_ne_zero {f : X → ℂ} (hf : Regular f) : ZOpen {x | f x ≠ 0} :=
  zOpen_coord_ne_zero hf.coord
theorem ZOpen.exists_coord (hs : ZOpen s) (hx : x ∈ s) :
    ∃ f : coords X, f.val x ≠ 0 ∧ {x | f.val x ≠ 0} ⊆ s := by
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := isTopologicalBasis_zariski.exists_subset_of_mem_open hx hs
  exact ⟨f, h⟩
theorem ZClosed.exists_coord (hs : ZClosed s) (hx : x ∉ s) :
    ∃ f : coords X, (∀ y ∈ s, f.val y = 0) ∧ f.val x ≠ 0 := by
  obtain ⟨f, hx', h⟩ := hs.compl.exists_coord hx
  exact ⟨f, fun _ hy => of_not_not fun hy' => h hy' hy, hx'⟩
theorem mem_zClosure_iff :
    x ∈ zClosure s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  constructor
  · intro hx f hf
    exact zClosure_minimal (fun y hy => hf y hy) (zClosed_coord_eq_zero f) hx
  · intro h
    by_contra hx
    obtain ⟨f, hf, hf'⟩ := zClosed_zClosure.exists_coord hx
    exact hf' (h f fun y hy => hf y (subset_zClosure hy))
theorem ZClosed.mem_iff (hs : ZClosed s) :
    x ∈ s ↔ ∀ f : coords X, (∀ y ∈ s, f.val y = 0) → f.val x = 0 := by
  rw [← mem_zClosure_iff, hs.zClosure_eq]
theorem mem_zClosure_iff_regular :
    x ∈ zClosure s ↔
      ∀ f : X → ℂ, Regular f → (∀ y ∈ s, f y = 0) → f x = 0 :=
  mem_zClosure_iff.trans
    ⟨fun h _ hf => h hf.coord, fun h f => h f.val (regular_coord f)⟩
theorem ZInducing.mem_zClosure_iff_polynomial {ι : Type} {g : X → ι → ℂ}
    (hg : ZInducing g) :
    x ∈ zClosure s ↔ ∀ p : MvPolynomial ι ℂ,
      (∀ y ∈ s, MvPolynomial.eval (g y) p = 0) → MvPolynomial.eval (g x) p = 0 := by
  rw [mem_zClosure_iff_regular]
  refine ⟨fun h p => h _ (hg.regular.mv_eval p), fun h f hf hz => ?_⟩
  obtain ⟨p, hp⟩ := hg.regular_iff_polynomial.mp hf
  exact (hp x).symm.trans (h p fun y hy => (hp y).trans (hz y hy))
theorem Regular.continuous {f : X → Y} (hf : Regular f) : Continuous f := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  exact zOpen_coord_ne_zero (hf.pull p)
theorem ZInducing.isInducing {f : X → Y} (hf : ZInducing f) : IsInducing f := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp hf.regular.continuous)
    (le_generateFrom ?_)⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := hf.surjective_pull p
  exact ⟨_, zOpen_coord_ne_zero q, rfl⟩
theorem zariski_subtype {p : X → Prop} :
    zariski (Subtype p) = induced Subtype.val (zariski X) :=
  zInducing_subtype_val.isInducing.eq_induced
variable {u : Set Y}
theorem ZClosed.preimage {f : X → Y} (h : ZClosed u) (hf : Regular f) :
    ZClosed (f ⁻¹' u) :=
  h.isClosed.preimage hf.continuous
theorem ZOpen.preimage {f : X → Y} (h : ZOpen u) (hf : Regular f) :
    ZOpen (f ⁻¹' u) :=
  h.isOpen.preimage hf.continuous
theorem Regular.mapsTo_zClosure {f : X → Y} (hf : Regular f) (h : MapsTo f s u) :
    MapsTo f (zClosure s) (zClosure u) :=
  h.closure hf.continuous
theorem Regular.image_zClosure_subset {f : X → Y} (hf : Regular f) :
    f '' zClosure s ⊆ zClosure (f '' s) :=
  (hf.mapsTo_zClosure (mapsTo_image _ _)).image_subset
theorem Regular.zClosure_image_zClosure {f : X → Y} (hf : Regular f) :
    zClosure (f '' zClosure s) = zClosure (f '' s) :=
  Subset.antisymm (zClosure_minimal hf.image_zClosure_subset zClosed_zClosure)
    (zClosure_mono (image_mono subset_zClosure))
theorem ZInducing.zClosure_eq {f : X → Y} (hf : ZInducing f) :
    zClosure s = f ⁻¹' zClosure (f '' s) :=
  hf.isInducing.closure_eq_preimage_closure_image _
theorem ZInducing.zClosed_iff {f : X → Y} (hf : ZInducing f) :
    ZClosed s ↔ ∃ t, ZClosed t ∧ f ⁻¹' t = s :=
  hf.isInducing.isClosed_iff
theorem ZInducing.zOpen_iff {f : X → Y} (hf : ZInducing f) :
    ZOpen s ↔ ∃ t, ZOpen t ∧ f ⁻¹' t = s :=
  hf.isInducing.isOpen_iff
theorem ZClosed.image_val (hs : ZClosed s) {v : Set s} (hv : ZClosed v) :
    ZClosed (Subtype.val '' v) :=
  zInducing_subtype_val.isInducing.isClosedMap (by simpa using hs.isClosed) v hv
theorem zClosure_subtype {v : Set s} :
    zClosure v = Subtype.val ⁻¹' zClosure (Subtype.val '' v) :=
  zInducing_subtype_val.zClosure_eq
theorem zClosure_subtype_preimage (h : t ⊆ s) :
    zClosure ((Subtype.val : s → X) ⁻¹' t) = Subtype.val ⁻¹' zClosure t := by
  rw [zClosure_subtype, image_preimage_eq_of_subset (by simpa using h)]
theorem zClosure_eq_univ_subtype_iff {v : Set s} :
    zClosure v = univ ↔ s ⊆ zClosure (Subtype.val '' v) := by
  rw [zClosure_subtype, preimage_eq_univ_iff]
  simp
theorem Regular.injective_pull_iff {f : X → Y} (hf : Regular f) :
    Function.Injective hf.pull ↔ zClosure (range f) = univ := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi
    apply eq_univ_of_forall
    intro y
    apply mem_zClosure_iff.mpr
    intro p hp
    have h := hi p (Subtype.ext (funext fun x => hp _ (mem_range_self x)))
    rw [h]
    rfl
  · intro hd p hp
    refine Subtype.ext (funext fun y => ?_)
    refine mem_zClosure_iff.mp (show y ∈ zClosure (range f) by rw [hd]; trivial) p ?_
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val hp) x
theorem ZClosed.prod (hs : ZClosed s) (hu : ZClosed u) : ZClosed (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)
theorem ZOpen.prod (hs : ZOpen s) (hu : ZOpen u) : ZOpen (s ×ˢ u) :=
  (hs.preimage regular_fst).inter (hu.preimage regular_snd)
theorem zClosure_prod : zClosure (s ×ˢ u) = zClosure s ×ˢ zClosure u := by
  refine Subset.antisymm (zClosure_minimal (prod_mono subset_zClosure subset_zClosure)
    (zClosed_zClosure.prod zClosed_zClosure)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine zClosure_minimal ?_ (zClosed_zClosure.preimage
    (regular_id'.prodMk (regular_const (y := y)))) hx
  intro x' hx'
  exact ((regular_const (y := x')).prodMk regular_id').mapsTo_zClosure
    (u := s ×ˢ u) (fun _ hu => ⟨hx', hu⟩) hy
theorem ZOpen.image_fst {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.fst '' v) := by
  have e : Prod.fst '' v = ⋃ y, (fun x => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_id'.prodMk regular_const)
theorem ZOpen.image_snd {v : Set (X × Y)} (hv : ZOpen v) :
    ZOpen (Prod.snd '' v) := by
  have e : Prod.snd '' v = ⋃ x, (fun y => (x, y)) ⁻¹' v := by ext; simp
  rw [e]
  exact zOpen_iUnion fun _ => hv.preimage (regular_const.prodMk regular_id')
theorem Regular.zClosed_eq [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) : ZClosed {x | f x = g x} := by
  have e : {x | f x = g x} =
      {x | ∀ p : coords Y, p.val (f x) - p.val (g x) = 0} :=
    Set.ext fun _ => ⟨fun h p => sub_eq_zero.mpr (congrArg p.val h),
      fun h => eq_of_coords fun p => sub_eq_zero.mp (h p)⟩
  rw [e]
  exact zClosed_setOf_forall fun p =>
    (((regular_coord p).comp hf).sub ((regular_coord p).comp hg)).zClosed_eq_zero
@[simp] theorem zClosed_singleton [ZSeparated X] : ZClosed ({x} : Set X) :=
  regular_id.zClosed_eq regular_const
public instance [ZSeparated X] : T1Space X :=
  ⟨fun _ => zClosed_singleton⟩
theorem zClosed_of_finite [ZSeparated X] (hs : s.Finite) : ZClosed s :=
  hs.isClosed
theorem Regular.eqOn_zClosure [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : EqOn f g s) :
    EqOn f g (zClosure s) :=
  fun _ hx => zClosure_minimal (fun _ hy => h hy) (hf.zClosed_eq hg) hx
theorem Regular.ext_of_dense [ZSeparated Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (hd : zClosure s = univ) (h : EqOn f g s) :
    f = g :=
  funext fun _ => hf.eqOn_zClosure hg h (by rw [hd]; trivial)
theorem ZInducing.mem_zClosure_range_iff {f : X → Y}
    (hf : ZInducing f) {y : Y} :
    y ∈ zClosure (range f) ↔
      ∃ φ : coords X →ₐ[ℂ] ℂ, φ.comp hf.regular.pull = point y := by
  rw [mem_zClosure_iff]
  constructor
  · intro h
    refine ⟨_, AlgHom.liftOfSurjective_comp _ hf.surjective_pull _ ?_⟩
    intro p hp
    apply h p
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val (show hf.regular.pull p = 0 from hp)) x
  · rintro ⟨φ, e⟩ p hp
    have h : hf.regular.pull p = 0 :=
      Subtype.ext (funext fun x => hp _ (mem_range_self x))
    change point y p = 0
    rw [← e, AlgHom.comp_apply, h, map_zero]
theorem ZInducing.zClosed_range [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) : ZClosed (range f) := by
  have e : zClosure (range f) = range f := by
    refine Subset.antisymm ?_ subset_zClosure
    intro y hy
    obtain ⟨φ, hφ⟩ := hf.mem_zClosure_range_iff.mp hy
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, point_injective hφ⟩
  rw [← e]
  exact zClosed_zClosure
theorem ZInducing.zClosed_image [Affine X] [ZSeparated Y] {f : X → Y}
    (hf : ZInducing f) (hs : ZClosed s) : ZClosed (f '' s) :=
  hf.isInducing.isClosedMap hf.zClosed_range _ hs
theorem ZInducing.affine [Affine Y] {f : X → Y}
    (hf : ZInducing f) (hi : Function.Injective f) (hc : ZClosed (range f)) :
    Affine X := by
  have := hf.finiteType
  have := hf.regular.zSeparated hi
  apply affine_of_point_surjective
  intro φ
  obtain ⟨y, hy⟩ := point_surjective (φ.comp hf.regular.pull)
  have h := hf.mem_zClosure_range_iff.mpr ⟨φ, hy.symm⟩
  rw [hc.zClosure_eq] at h
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, (AlgHom.cancel_right hf.surjective_pull).mp hy⟩
theorem ZClosed.affine [Affine X] (h : ZClosed s) : Affine s :=
  zInducing_subtype_val.affine Subtype.val_injective (by simpa using h)
theorem zClosed_of_affine [ZSeparated X] (s : Set X) [Affine s] : ZClosed s := by
  simpa using (zInducing_subtype_val (p := fun x => x ∈ s)).zClosed_range
theorem affine_iff_zClosed [Affine X] : Affine s ↔ ZClosed s :=
  ⟨fun _ => zClosed_of_affine s, ZClosed.affine⟩
public instance [Affine X] (s : Set X) : Affine (zClosure s) :=
  zClosed_zClosure.affine
public instance [Affine X] : Affine (univ : Set X) :=
  zClosed_univ.affine
theorem affine_iff_exists_closed_embedding :
    Affine X ↔ ∃ (n : ℕ) (f : X → Fin n → ℂ),
      ZInducing f ∧ Function.Injective f ∧ ZClosed (range f) := by
  constructor
  · intro _
    obtain ⟨n, f, hf⟩ := exists_zInducing_fin X
    exact ⟨n, f, hf, hf.injective, hf.zClosed_range⟩
  · rintro ⟨_, _, hf, hi, hc⟩
    exact hf.affine hi hc
public instance [Monoid X] [RegularMul X] [Affine X] : Affine Xˣ := by
  apply zInducing_units.affine
  · exact fun _ _ h => Units.ext (congrArg Prod.fst h)
  · have e : range (fun x : Xˣ => ((x : X), (↑(x⁻¹) : X))) =
        {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1} := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val_inv, x.inv_val⟩
      · exact fun h => ⟨⟨p.1, p.2, h.1, h.2⟩, rfl⟩
    rw [e]
    exact (regular_mul.zClosed_eq regular_const).inter
      ((regular_snd.mul regular_fst).zClosed_eq regular_const)
public def ZInducing.coordsEquiv {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ) :
    coords Y ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofBijective hf.regular.pull ⟨hf.regular.injective_pull_iff.mpr hd, hf.surjective_pull⟩
theorem ZInducing.exists_extension {Z : Type} [Preaffine Z] [Affine Z]
    {f : X → Y} (hf : ZInducing f) (hd : zClosure (range f) = univ)
    {g : X → Z} (hg : Regular g) :
    ∃ h : Y → Z, Regular h ∧ h ∘ f = g := by
  let e := hf.coordsEquiv hd
  obtain ⟨h, hh, he⟩ := exists_regular_pull (e.symm.toAlgHom.comp hg.pull)
  refine ⟨h, hh, (hh.comp hf.regular).ext_of_pull hg ?_⟩
  rw [Regular.pull_comp hh hf.regular, he]
  exact AlgHom.ext fun _ => e.apply_symm_apply _
theorem zClosure_range_inclusion (h : s ⊆ t) :
    zClosure (range (inclusion h)) = Subtype.val ⁻¹' zClosure s := by
  rw [range_inclusion]
  exact zClosure_subtype_preimage h
theorem zClosure_range_inclusion_eq_univ (h : s ⊆ t) (h' : t ⊆ zClosure s) :
    zClosure (range (inclusion h)) = univ := by
  rw [zClosure_range_inclusion]
  exact eq_univ_of_forall fun x => h' x.prop
public def coordsZClosureEquiv (s : Set X) : coords (zClosure s) ≃ₐ[ℂ] coords s :=
  (zInducing_inclusion subset_zClosure).coordsEquiv
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _))
@[simp] theorem coordsZClosureEquiv_apply (f : coords (zClosure s)) (x : s) :
    (coordsZClosureEquiv s f).val x = f.val (inclusion subset_zClosure x) := rfl
theorem Regular.exists_extension_zClosure [Affine Y] {f : s → Y} (hf : Regular f) :
    ∃ g : zClosure s → Y, Regular g ∧ g ∘ inclusion subset_zClosure = f :=
  (zInducing_inclusion subset_zClosure).exists_extension
    (zClosure_range_inclusion_eq_univ _ (Subset.refl _)) hf
variable [HasSigma X]
variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]
theorem zClosed_zClosureOver : ZClosed (zClosureOver K s) := zClosed_zClosure
public instance [Affine X] (K : Type) [Field K] [Algebra K ℂ] (s : Set X) :
    Affine (zClosureOver K s) :=
  zClosed_zClosureOver.affine
theorem twist_mem_zClosureOver {σ : GalC} (h : Fixes σ K) (hx : x ∈ s) :
    twist σ x ∈ zClosureOver K s :=
  subset_zClosure (mem_iUnion₂.mpr ⟨σ, h, x, hx, rfl⟩)
theorem subset_zClosureOver : s ⊆ zClosureOver K s := by
  intro x hx
  simpa only [twist_refl] using twist_mem_zClosureOver (Fixes.refl K) hx
theorem zClosure_subset_zClosureOver : zClosure s ⊆ zClosureOver K s :=
  zClosure_minimal subset_zClosureOver zClosed_zClosureOver
theorem zClosureOver_minimal (h : s ⊆ t) (hc : ZClosed t) (hd : DefinedOver K t) :
    zClosureOver K s ⊆ t :=
  zClosure_minimal (iUnion₂_subset fun σ hσ => image_subset_iff.mpr fun _ hx =>
    hd σ hσ (h hx)) hc
theorem zClosureOver_mono (h : s ⊆ t) : zClosureOver K s ⊆ zClosureOver K t :=
  zClosure_mono (iUnion_mono fun _ => iUnion_mono fun _ => image_mono h)
theorem DefinedOver.zClosureOver_eq (hs : DefinedOver K s) :
    zClosureOver K s = zClosure s :=
  Subset.antisymm (zClosure_mono (iUnion₂_subset fun σ hσ => (hs σ hσ).image_subset))
    zClosure_subset_zClosureOver
theorem ZClosed.zClosureOver_eq (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosureOver K s = s :=
  hd.zClosureOver_eq.trans hs.zClosure_eq
@[simp] theorem zClosureOver_complex : zClosureOver ℂ s = zClosure s :=
  (definedOver_complex s).zClosureOver_eq
@[simp] theorem zClosureOver_univ : zClosureOver K (univ : Set X) = univ :=
  zClosed_univ.zClosureOver_eq definedOver_univ
@[simp] theorem zClosureOver_empty : zClosureOver K (∅ : Set X) = ∅ :=
  zClosed_empty.zClosureOver_eq definedOver_empty
@[simp] theorem zClosure_zClosureOver : zClosure (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosure_eq
theorem zClosureOver_anti_of_fixes (h : ∀ σ : GalC, Fixes σ L → Fixes σ K) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosure_mono (iUnion_mono fun σ => iUnion_subset fun hσ => subset_iUnion
    (fun _ => twist σ '' s) (h σ hσ))
theorem zClosureOver_anti_range
    (h : range (algebraMap K ℂ) ⊆ range (algebraMap L ℂ)) :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_range_subset h
theorem zClosureOver_anti [Algebra K L] [IsScalarTower K L ℂ] :
    zClosureOver L s ⊆ zClosureOver K s :=
  zClosureOver_anti_of_fixes fun _ hσ => hσ.of_tower K
theorem Regular.mapsTo_zClosureOver [HasSigma Y] {f : X → Y}
    (hf : Regular f) (he : EquivariantOver K f) (h : MapsTo f s u) :
    MapsTo f (zClosureOver K s) (zClosureOver K u) := by
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he σ hσ y⟩
theorem Regular.mapsTo_zClosureOver_on [HasSigma Y] {v : Set t} {f : t → Y}
    (hf : Regular f) (he : RationalOn K f) (ht : DefinedOver K t)
    (h : MapsTo f v u) :
    MapsTo f (Subtype.val ⁻¹' zClosureOver K (Subtype.val '' v)) (zClosureOver K u) := by
  let w := ⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' (Subtype.val '' v)
  have hw : w ⊆ t := by
    intro x hx
    obtain ⟨σ, hσ, _, ⟨y, -, rfl⟩, rfl⟩ := mem_iUnion₂.mp hx
    exact ht σ hσ y.prop
  change MapsTo f (Subtype.val ⁻¹' zClosure w) _
  rw [← zClosure_subtype_preimage hw]
  apply hf.mapsTo_zClosure
  intro x hx
  obtain ⟨σ, hσ, _, ⟨y, hy, rfl⟩, e⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨σ, hσ, _, h hy, he.twist_eq hσ e⟩
variable [RationalFrame X]
theorem zariski_continuous_twist (σ : GalC) : Continuous (twist σ : X → X) := by
  apply isTopologicalBasis_zariski.continuous_iff.mpr
  rintro _ ⟨p, rfl⟩
  have e : twist σ ⁻¹' {x | p.val x ≠ 0} =
      {x | σ.symm (p.val (twist σ x)) ≠ 0} := by ext; simp
  rw [e]
  exact ((regular_coord p).conjugate_scalar σ.symm).zOpen_ne_zero
public def zariskiTwist (σ : GalC) : X ≃ₜ X where
  toEquiv := twistEquiv σ
  continuous_toFun := zariski_continuous_twist σ
  continuous_invFun := zariski_continuous_twist σ.symm
@[simp] theorem zariskiTwist_apply (σ : GalC) (x : X) : zariskiTwist σ x = twist σ x := rfl
theorem ZClosed.image_twist (hs : ZClosed s) (σ : GalC) : ZClosed (twist σ '' s) :=
  (zariskiTwist σ).isClosedMap s hs
theorem image_twist_zClosure (σ : GalC) : twist σ '' zClosure s = zClosure (twist σ '' s) :=
  (zariskiTwist σ).image_closure s
theorem DefinedOver.zClosure (hs : DefinedOver K s) : DefinedOver K (zClosure s) :=
  fun σ h => (hs σ h).closure (zariski_continuous_twist _)
theorem definedOver_zClosureOver : DefinedOver K (zClosureOver K s) := by
  apply DefinedOver.zClosure
  intro σ hσ x hx
  obtain ⟨τ, hτ, y, hy, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨_, hτ.trans hσ, y, hy, twist_trans _ _ _⟩
@[simp] theorem zClosureOver_zClosureOver :
    zClosureOver K (zClosureOver K s) = zClosureOver K s :=
  zClosed_zClosureOver.zClosureOver_eq definedOver_zClosureOver
@[simp] theorem zClosureOver_zClosure : zClosureOver K (zClosure s) = zClosureOver K s :=
  Subset.antisymm
    (zClosureOver_minimal zClosure_subset_zClosureOver zClosed_zClosureOver
      definedOver_zClosureOver)
    (zClosureOver_mono subset_zClosure)
theorem zClosureOver_singleton_eq_of_twist {σ : GalC} (h : Fixes σ K) :
    zClosureOver K {twist σ x} = zClosureOver K {x} := by
  apply Subset.antisymm <;>
    apply zClosureOver_minimal _ zClosed_zClosureOver definedOver_zClosureOver <;>
    apply singleton_subset_iff.mpr
  · exact twist_mem_zClosureOver h (mem_singleton _)
  · simpa only [twist_symm_twist] using twist_mem_zClosureOver h.symm (mem_singleton (twist σ x))
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
variable {X : Type} [Group X] [Preaffine X]
public def zSubgroupClosure (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X)}
public def zSubgroupClosureOver (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
    (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X) ∧ DefinedOver K (G : Set X)}
public def zIdentityComponent (G : Subgroup X) : Subgroup X :=
  Subgroup.closure (@connectedComponentIn X (zariski X) G 1)
lemma subset_zSubgroupClosure (s : Set X) : s ⊆ zSubgroupClosure s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
lemma zSubgroupClosure_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) :
    zSubgroupClosure s ≤ G := by
  apply sInf_le
  exact ⟨h, hG⟩
lemma zClosed_zSubgroupClosure (s : Set X) : ZClosed (zSubgroupClosure s : Set X) := by
  rw [zSubgroupClosure, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2
lemma zSubgroupClosure_mono {s t : Set X} (h : s ⊆ t) : zSubgroupClosure s ≤ zSubgroupClosure t :=
  zSubgroupClosure_minimal (h.trans (subset_zSubgroupClosure t)) (zClosed_zSubgroupClosure t)
lemma ZClosed.zSubgroupClosure_eq {G : Subgroup X} (h : ZClosed (G : Set X)) :
    zSubgroupClosure (G : Set X) = G :=
  le_antisymm (zSubgroupClosure_minimal (Subset.refl _) h) (subset_zSubgroupClosure _)
section
variable (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
lemma subset_zSubgroupClosureOver (s : Set X) : s ⊆ zSubgroupClosureOver K s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
variable {K} in
lemma zSubgroupClosureOver_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G := by
  apply sInf_le
  exact ⟨h, hG, hK⟩
lemma zClosed_zSubgroupClosureOver (s : Set X) : ZClosed (zSubgroupClosureOver K s : Set X) := by
  rw [zSubgroupClosureOver, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2.1
lemma definedOver_zSubgroupClosureOver (s : Set X) :
    DefinedOver K (zSubgroupClosureOver K s : Set X) := by
  intro σ hσ x hx
  exact Subgroup.mem_sInf.mpr fun G h => h.2.2 σ hσ (Subgroup.mem_sInf.mp hx G h)
lemma zSubgroupClosureOver_mono {s t : Set X} (h : s ⊆ t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal (h.trans (subset_zSubgroupClosureOver K t))
    (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
variable {K} in
lemma ZClosed.zSubgroupClosureOver_eq {G : Subgroup X} (h : ZClosed (G : Set X))
    (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K (G : Set X) = G :=
  le_antisymm (zSubgroupClosureOver_minimal (Subset.refl _) h hK) (subset_zSubgroupClosureOver ..)
lemma zSubgroupClosure_le_zSubgroupClosureOver (s : Set X) :
    zSubgroupClosure s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosure_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
end
lemma zIdentityComponent_le (G : Subgroup X) : zIdentityComponent G ≤ G := by
  let := zariski X
  exact (Subgroup.closure_le G).mpr (connectedComponentIn_subset ..)
lemma zIdentityComponent_mono {G H : Subgroup X} (h : G ≤ H) :
    zIdentityComponent G ≤ zIdentityComponent H := by
  let := zariski X
  exact Subgroup.closure_mono (connectedComponentIn_mono _ h)
lemma ZConnected.subset_zIdentityComponent {s : Set X} (hs : ZConnected s) {G : Subgroup X}
    (h : s ⊆ G) (h1 : 1 ∈ s) : s ⊆ zIdentityComponent G := by
  let := zariski X
  exact (hs.2.subset_connectedComponentIn h1 h).trans Subgroup.subset_closure
lemma ZConnected.le_zIdentityComponent {G H : Subgroup X} (hG : ZConnected (G : Set X))
    (h : G ≤ H) : G ≤ zIdentityComponent H :=
  hG.subset_zIdentityComponent h G.one_mem
lemma ZConnected.zIdentityComponent_eq {G : Subgroup X} (hG : ZConnected (G : Set X)) :
    zIdentityComponent G = G :=
  le_antisymm (zIdentityComponent_le G) (hG.le_zIdentityComponent le_rfl)
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
section Subgroup
variable [Group X]
public instance [RegularMul X] (G : Subgroup X) : RegularMul G where
  regular_mul := regular_subtype_iff.mpr (regular_fst.subtype_val.mul regular_snd.subtype_val)
public instance [RegularInv X] (G : Subgroup X) : RegularInv G where
  regular_inv := regular_subtype_iff.mpr regular_subtype_val.inv
public instance [SMul X Y] [RegularSMul X Y] (G : Subgroup X) : RegularSMul G Y where
  regular_smul := regular_fst.subtype_val.smul regular_snd
theorem regular_subgroup_subtype (G : Subgroup X) : Regular G.subtype :=
  regular_subtype_val
theorem regular_subgroup_inclusion {G H : Subgroup X} (h : G ≤ H) :
    Regular (Subgroup.inclusion h) :=
  regular_inclusion h
end Subgroup
section
variable [MulOneClass X] [MulOneClass Y] [MulOneClass Z]
theorem Regular.monoidHom_restrict {S : Type*} [SetLike S X] [SubmonoidClass S X]
    {f : X →* Y} (hf : Regular f) (s : S) :
    Regular (f.domRestrict s) :=
  hf.comp regular_subtype_val
theorem Regular.monoidHom_codRestrict {S : Type*} [SetLike S Y] [SubmonoidClass S Y]
    {f : X →* Y} (hf : Regular f) (s : S) (h : ∀ x, f x ∈ s) :
    Regular (f.codRestrict s h) :=
  regular_subtype_iff.mpr hf
theorem Regular.monoidHom_comp {g : Y →* Z} {f : X →* Y} (hg : Regular g) (hf : Regular f) :
    Regular (g.comp f) :=
  hg.comp hf
theorem regular_monoidHom_id : Regular (MonoidHom.id X) := regular_id
theorem regular_monoidHom_one : Regular (1 : X →* Y) := regular_const
theorem regular_monoidHom_fst : Regular (MonoidHom.fst X Y) := regular_fst
theorem regular_monoidHom_snd : Regular (MonoidHom.snd X Y) := regular_snd
theorem regular_monoidHom_inl : Regular (MonoidHom.inl X Y) :=
  regular_id.prodMk regular_const
theorem regular_monoidHom_inr : Regular (MonoidHom.inr X Y) :=
  regular_const.prodMk regular_id
theorem Regular.monoidHom_prod {f : X →* Y} {g : X →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prod g) :=
  hf.prodMk hg
theorem Regular.monoidHom_prodMap {W : Type} [Preaffine W] [MulOneClass W]
    {f : X →* Y} {g : W →* Z} (hf : Regular f) (hg : Regular g) :
    Regular (f.prodMap g) :=
  (hf.comp regular_fst).prodMk (hg.comp regular_snd)
theorem regular_monoidHom_pi {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    [∀ i, MulOneClass (A i)] {f : ∀ i, X →* (A i)}
    (hf : ∀ i, Regular (f i)) :
    Regular (MonoidHom.pi f) :=
  regular_pi hf
end
theorem Regular.monoidHom_mul [MulOneClass X] [CommMonoid Y] [RegularMul Y]
    {f g : X →* Y} (hf : Regular f) (hg : Regular g) :
    Regular (f * g : X →* Y) :=
  hf.mul hg
theorem Regular.monoidHom_inv [MulOneClass X] [CommGroup Y] [RegularInv Y]
    {f : X →* Y} (hf : Regular f) :
    Regular (f⁻¹ : X →* Y) :=
  hf.inv
section
variable [Group X] [Group Y]
theorem Regular.subgroupMap {f : X →* Y} (hf : Regular f) (G : Subgroup X) :
    Regular (f.subgroupMap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)
theorem Regular.subgroupComap {f : X →* Y} (hf : Regular f) (G : Subgroup Y) :
    Regular (f.subgroupComap G) :=
  regular_subtype_iff.mpr (hf.comp regular_subtype_val)
theorem Regular.monoidHom_rangeRestrict {f : X →* Y} (hf : Regular f) :
    Regular f.rangeRestrict :=
  regular_subtype_iff.mpr hf
end
theorem Regular.mulEquiv_toMonoidHom [MulOneClass X] [MulOneClass Y]
    {f : X ≃* Y} (hf : Regular f) : Regular (f : X →* Y) :=
  hf
section
variable [Group Y] [RegularMul Y] [RegularInv Y]
theorem Regular.mulAut_conj {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conj (f x) (g x) :=
  (hf.mul hg).mul hf.inv
theorem Regular.mulAut_conjNormal {H : Subgroup Y} [H.Normal] {f : X → Y} {g : X → H}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => MulAut.conjNormal (f x) (g x) :=
  regular_subtype_iff.mpr (hf.mulAut_conj hg.subtype_val)
open scoped commutatorElement in
theorem Regular.commutatorElement {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => ⁅f x, g x⁆ :=
  ((hf.mul hg).mul hf.inv).mul hg.inv
end
end OAI361461.Groups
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
public def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F
section
variable (K s)
theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]
theorem le_adjoinSet : K ≤ K.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left
theorem subset_adjoinSet : s ⊆ K.adjoinSet s := subset_adjoin K s
@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]
@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]
@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]
theorem map_adjoinSet (f : E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, map_sup, adjoin_map]
end
theorem adjoinSet_le_iff : K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]
theorem adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩
theorem adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]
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
theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]
theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h
theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)
theorem _root_.AlgebraicIndependent.mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h
theorem ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)
theorem ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]
theorem ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff
end
public def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F
theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff
theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩
theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E
theorem _root_.IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))
theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩
@[simp] theorem acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)
theorem acl_le_acl : K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl, fun h => L.acl_acl ▸ acl_mono h⟩
theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)
theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h
theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2
theorem isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]
public instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K
theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this
theorem isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv
theorem map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl := by
  have := isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))
theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA
theorem mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl
theorem exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩
theorem ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => h.mono_base (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (inclusion (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]
theorem mem_acl_iSup : x ∈ (iSup A).acl ↔ ∃ i, x ∈ (A i).acl := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]
end
section
variable {ι : Type*} {a : ι → E}
theorem adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    K.adjoinSet (range a) = ⨆ t : Finset ι, K.adjoinSet (a '' t) := by
  let f := fun t : Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)
theorem mem_acl_adjoinSet_range : x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t : Finset ι, x ∈ (K.adjoinSet (a '' t)).acl := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))
end
open AlgebraicIndependent
public def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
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
theorem relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl
theorem relDegree_top (K : IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]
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
theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
theorem relDegree_of_le (h : K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]
set_option synthInstance.maxHeartbeats 80000 in
private theorem tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L := by
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl
theorem relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')
theorem relDegree_add (K L M : IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this
theorem relDegree_triangle (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))
theorem relDegree_sup_le (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))
theorem le_acl_of_relDegree_le (h : K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin : K.relDegree L < ℵ₀) : M ≤ (K ⊔ L).acl := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]
theorem exists_ai_of_le_cRk (h : #I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩
theorem trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ #I := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le
theorem trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = #I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))
theorem ai_of_le_trdeg [Finite I] (h : #I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb
theorem le_relDegree_iff :
    #I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩
theorem relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    K.relDegree (K.adjoinSet (range a)) ≤ #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..
theorem relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h
theorem ai_of_le_relDegree [Finite I] (h : #I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h
theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : #I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩
theorem relDegree_le_mk (h : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L ≤ #I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)
theorem relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl)
    (hs : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L = #I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)
theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure
theorem exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s
theorem exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = #I := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (K.adjoinSet (range ((↑) : t → E))).acl := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩
theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩
theorem exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs
theorem relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)
theorem _root_.AlgebraicIndependent.replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)
theorem _root_.AlgebraicIndependent.replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)
theorem _root_.AlgebraicIndependent.replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩
end IntermediateField
end
end
end
section
noncomputable section
namespace OAI361461.Exponential
open Complex
public def LogAI.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    AlgebraicIndependent qbar ℓ
end OAI361461.Exponential
end
end
section
section
noncomputable section
namespace OAI361461.Groups
open Matrix
open scoped Kronecker TensorProduct
public structure FI where
  α : Type
  [dec : DecidableEq α]
  [fin : Fintype α]
public noncomputable instance _inst_6123_dec_1 : (self : OAI361461.Groups.FI) → DecidableEq.{1} self.α := @_root_.OAI361461.Groups.FI.dec
public noncomputable instance _inst_6123_fin_2 : (self : OAI361461.Groups.FI) → Fintype.{0} self.α := @_root_.OAI361461.Groups.FI.fin
public instance : CoeSort FI Type := ⟨FI.α⟩
public abbrev FI.of (n : Type) [DecidableEq n] [Fintype n] : FI := ⟨n⟩
public inductive TensorExpr
  | x
  | one
  | plus (e f : TensorExpr)
  | tens (e f : TensorExpr)
  | dual (e : TensorExpr)
namespace TensorExpr
public abbrev idxFI (e : TensorExpr) (n : FI) : FI :=
  TensorExpr.rec (motive := fun _ => FI) n (.of Unit)
    (fun _ _ i j => .of (i ⊕ j)) (fun _ _ i j => .of (i × j)) (fun _ i => i) e
public abbrev idx (e : TensorExpr) (n : Type) [DecidableEq n] [Fintype n] : Type :=
  e.idxFI (.of n)
end TensorExpr
section linear
variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
public def glSum : GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ fromBlocks x.1.val 0 0 x.2.val
      map_one' := fromBlocks_one
      map_mul' := fun x y ↦ by simp [fromBlocks_multiply] }
@[simp]
lemma glSum_val (x : GL m R × GL n R) :
    (glSum x).val = fromBlocks x.1.val 0 0 x.2.val := rfl
@[simp]
lemma glSum_inv_val (x : GL m R × GL n R) :
    ((glSum x)⁻¹).val = fromBlocks (x.1⁻¹).val 0 0 (x.2⁻¹).val := rfl
lemma glSum_injective : Function.Injective (glSum (m := m) (n := n) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glSum_val, glSum_val, fromBlocks_inj] at h
  exact Prod.ext (Units.ext h.1) (Units.ext h.2.2.2)
public def glTens : GL m R × GL n R →* GL (m × n) R where
  toFun x := x.1.kronecker x.2
  map_one' := Units.ext one_kronecker_one
  map_mul' x y := Units.ext (mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val)
@[simp]
lemma glTens_val (x : GL m R × GL n R) :
    (glTens x).val = x.1.val ⊗ₖ x.2.val := rfl
@[simp]
lemma glTens_inv_val (x : GL m R × GL n R) :
    ((glTens x)⁻¹).val = (x.1⁻¹).val ⊗ₖ (x.2⁻¹).val := rfl
public def glDual : GL n R →* GL n R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ (x⁻¹).valᵀ
      map_one' := transpose_one
      map_mul' := fun x y ↦ (transpose_mul (y⁻¹).val (x⁻¹).val) }
@[simp]
lemma glDual_val (x : GL n R) : (glDual x).val = (x⁻¹).valᵀ := rfl
@[simp]
lemma glDual_inv_val (x : GL n R) : ((glDual x)⁻¹).val = x.valᵀ := rfl
@[simp]
lemma glDual_glDual (x : GL n R) : glDual (glDual x) = x := rfl
public def glReindex (e : m ≃ n) : GL m R ≃* GL n R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv
@[simp]
lemma glReindex_symm (e : m ≃ n) : (glReindex (R := R) e).symm = glReindex e.symm := rfl
@[simp]
lemma glReindex_val (e : m ≃ n) (x : GL m R) :
    (glReindex e x).val = reindex e e x.val := rfl
@[simp]
lemma glReindex_inv_val (e : m ≃ n) (x : GL m R) :
    ((glReindex e x)⁻¹).val = reindex e e (x⁻¹).val := rfl
lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ
lemma map_glTens (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glTens (x, y)) =
      glTens (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  exact map_mul σ _ _
lemma map_glDual (σ : R →+* S) (x : GL n R) :
    GeneralLinearGroup.map σ (glDual x) = glDual (GeneralLinearGroup.map σ x) :=
  rfl
lemma map_glReindex (σ : R →+* S) (e : m ≃ n) (x : GL m R) :
    GeneralLinearGroup.map σ (glReindex e x) = glReindex e (GeneralLinearGroup.map σ x) :=
  rfl
public def glLinear : GL n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)
lemma glLinear_apply (x : GL n R) (v : n → R) :
    glLinear x v = x.val *ᵥ v := rfl
lemma glLinear_eq_smul (x : GL n R) (v : n → R) :
    glLinear x v = x • v := rfl
lemma glLinear_toLinearMap (x : GL n R) :
    (glLinear x).toLinearMap = x.val.toLin' := rfl
lemma glLinear_symm_val (e : (n → R) ≃ₗ[R] (n → R)) :
    (glLinear.symm e).val = LinearMap.toMatrix' e.toLinearMap := rfl
@[simp]
lemma glLinear_symm_mulVec (e : (n → R) ≃ₗ[R] (n → R)) (v : n → R) :
    (glLinear.symm e).val *ᵥ v = e v :=
  congrArg (fun e => DFunLike.coe e v) (glLinear.apply_symm_apply e)
end linear
namespace TensorExpr
variable {n : Type} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]
public def eval (e : TensorExpr) : GL n R →* GL (e.idx n) R :=
  TensorExpr.rec (motive := fun e => GL n R →* GL (e.idx n) R)
    (.id _) 1 (fun _ _ g h => glSum.comp (g.prod h)) (fun _ _ g h => glTens.comp (g.prod h))
    (fun _ g => glDual.comp g) e
lemma eval_x (g : GL n R) : x.eval g = g := rfl
lemma eval_one (g : GL n R) : one.eval g = 1 := rfl
lemma eval_plus (e f : TensorExpr) (g : GL n R) :
    (plus e f).eval g = glSum (e.eval g, f.eval g) := rfl
lemma eval_tens (e f : TensorExpr) (g : GL n R) :
    (tens e f).eval g = glTens (e.eval g, f.eval g) := rfl
lemma eval_dual (e : TensorExpr) (g : GL n R) : e.dual.eval g = glDual (e.eval g) := rfl
lemma map_eval (σ : R →+* S) (e : TensorExpr) (g : GL n R) :
    GeneralLinearGroup.map σ (e.eval g) = e.eval (GeneralLinearGroup.map σ g) := by
  induction e with
  | x => rfl
  | one => exact map_one (GeneralLinearGroup.map σ)
  | plus _ _ ih jh => rw [eval_plus, eval_plus, map_glSum, ih, jh]
  | tens _ _ ih jh => rw [eval_tens, eval_tens, map_glTens, ih, jh]
  | dual _ ih => rw [eval_dual, eval_dual, map_glDual, ih]
end TensorExpr
variable {m n m' n' R : Type*} [CommRing R]
section sum
variable (m n R) in
public def vecSumEquiv : ((m → R) × (n → R)) ≃ₗ[R] (m ⊕ n → R) :=
  (LinearEquiv.sumArrowLequivProdArrow ..).symm
@[simp]
lemma vecSumEquiv_apply (p : (m → R) × (n → R)) :
    vecSumEquiv m n R p = Sum.elim p.1 p.2 := rfl
@[simp]
lemma vecSumEquiv_symm_apply (v : m ⊕ n → R) :
    (vecSumEquiv m n R).symm v = (v ∘ Sum.inl, v ∘ Sum.inr) := rfl
variable [Fintype m] [Fintype n]
lemma fromBlocks_mulVec_sumElim
    (A : Matrix m' m R) (B : Matrix m' n R) (C : Matrix n' m R) (D : Matrix n' n R)
    (x : m → R) (y : n → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) :=
  fromBlocks_mulVec ..
lemma fromBlocks_mulVec_sumElim_diag
    (A : Matrix m' m R) (D : Matrix n' n R) (x : m → R) (y : n → R) :
    fromBlocks A 0 0 D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (D *ᵥ y) := by
  rw [fromBlocks_mulVec_sumElim, zero_mulVec, zero_mulVec, add_zero, zero_add]
lemma fromBlocks_mulVec_vecSumEquiv
    (A : Matrix m' m R) (D : Matrix n' n R) (p : (m → R) × (n → R)) :
    fromBlocks A 0 0 D *ᵥ vecSumEquiv m n R p =
      vecSumEquiv m' n' R ((A.mulVecLin.prodMap D.mulVecLin) p) :=
  fromBlocks_mulVec_sumElim_diag ..
end sum
section tensor
public def vecTensor : (m → R) →ₗ[R] (n → R) →ₗ[R] (m × n → R) :=
  LinearMap.mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..) (fun _ _ _ => funext fun _ => mul_left_comm ..)
@[simp]
lemma vecTensor_apply (x : m → R) (y : n → R) (i : m × n) :
    vecTensor x y i = x i.1 * y i.2 := rfl
lemma vecTensor_add_left (x x' : m → R) (y : n → R) :
    vecTensor (x + x') y = vecTensor x y + vecTensor x' y := by
  rw [map_add, LinearMap.add_apply]
lemma vecTensor_smul_left (r : R) (x : m → R) (y : n → R) :
    vecTensor (r • x) y = r • vecTensor x y := by
  rw [map_smul, LinearMap.smul_apply]
lemma vecTensor_single_single [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a b : R) :
    vecTensor (Pi.single i a) (Pi.single j b) = Pi.single (i, j) (a * b) := by
  funext ⟨k, l⟩
  by_cases h : l = j <;> simp [Pi.single_apply, h, ite_mul]
section equivalence
variable [Finite m] [Finite n]
variable (m n R) in
public def vecTensorEquiv : (m → R) ⊗[R] (n → R) ≃ₗ[R] (m × n → R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun
@[simp]
lemma vecTensorEquiv_tmul (x : m → R) (y : n → R) :
    vecTensorEquiv m n R (x ⊗ₜ[R] y) = vecTensor x y := by
  funext ⟨i, j⟩
  rw [vecTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, Pi.basisFun_repr]
  exact _root_.mul_comm ..
@[simp]
lemma vecTensorEquiv_symm_vecTensor (x : m → R) (y : n → R) :
    (vecTensorEquiv m n R).symm (vecTensor x y) = x ⊗ₜ[R] y := by
  rw [← vecTensorEquiv_tmul, LinearEquiv.symm_apply_apply]
lemma vecTensor_induction {motive : (m × n → R) → Prop} (v : m × n → R)
    (tmul : ∀ x y, motive (vecTensor x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive v := by
  obtain ⟨t, rfl⟩ := (vecTensorEquiv m n R).surjective v
  induction t with
  | zero => simpa [vecTensor] using tmul 0 0
  | tmul x y => rw [vecTensorEquiv_tmul]; exact tmul ..
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh
end equivalence
variable [Fintype m] [Fintype n]
lemma dotProduct_vecTensor_vecTensor (x : m → R) (y : n → R) (x' : m → R) (y' : n → R) :
    vecTensor x y ⬝ᵥ vecTensor x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma kronecker_mulVec_vecTensor
    (A : Matrix m' m R) (B : Matrix n' n R) (x : m → R) (y : n → R) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  funext i
  exact dotProduct_vecTensor_vecTensor (A i.1) (B i.2) x y
lemma kronecker_mulVec_vecTensorEquiv [Finite m'] [Finite n']
    (A : Matrix m' m R) (B : Matrix n' n R) (t : (m → R) ⊗[R] (n → R)) :
    (A ⊗ₖ B) *ᵥ vecTensorEquiv m n R t =
      vecTensorEquiv m' n' R (TensorProduct.map A.mulVecLin B.mulVecLin t) := by
  induction t with
  | zero => simp
  | tmul x y =>
    rw [vecTensorEquiv_tmul, TensorProduct.map_tmul, vecTensorEquiv_tmul]
    exact kronecker_mulVec_vecTensor ..
  | add x y ih jh => rw [map_add, mulVec_add, map_add, map_add, ih, jh]
end tensor
section dual
variable [Fintype m] [Fintype n]
lemma transpose_mulVec_dotProduct (A : Matrix m n R) (x : m → R) (y : n → R) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_mulVec]
variable [DecidableEq m] [DecidableEq n]
lemma dotProductEquiv_transpose_mulVec (A : Matrix m n R) (x : m → R) :
    dotProductEquiv R n (Aᵀ *ᵥ x) =
      A.mulVecLin.dualMap (dotProductEquiv R m x) :=
  LinearMap.ext fun _ => transpose_mulVec_dotProduct ..
lemma dotProduct_glDual_mulVec (g : GL n R) (x y : n → R) :
    ((glDual g).val *ᵥ x) ⬝ᵥ (g.val *ᵥ y) = x ⬝ᵥ y := by
  rw [glDual_val, transpose_mulVec_dotProduct, mulVec_mulVec, Units.inv_mul, one_mulVec]
end dual
end OAI361461.Groups
end
end
end
section
section
noncomputable section
namespace OAI361461.Groups
open Matrix
variable {ι : Type*} {d : ι → Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
variable {R S : Type*} [CommRing R] [CommRing S]
public def glBlock : (∀ i, GL (d i) R) →* GL (Σ i, d i) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => blockDiagonal' fun i => (x i).val
      map_one' := blockDiagonal'_one
      map_mul' := fun _ _ => blockDiagonal'_mul _ _ }
@[simp]
lemma glBlock_val (x : ∀ i, GL (d i) R) :
    (glBlock x).val = blockDiagonal' fun i => (x i).val := rfl
@[simp]
lemma glBlock_inv_val (x : ∀ i, GL (d i) R) :
    ((glBlock x)⁻¹).val = blockDiagonal' fun i => (x i)⁻¹.val := rfl
lemma glBlock_injective : Function.Injective (glBlock (d := d) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glBlock_val, glBlock_val, blockDiagonal'_inj] at h
  exact funext fun i => Units.ext (congrFun h i)
lemma map_glBlock (σ : R →+* S) (x : ∀ i, GL (d i) R) :
    GeneralLinearGroup.map σ (glBlock x) =
      glBlock (fun i => GeneralLinearGroup.map σ (x i)) :=
  Units.ext (blockDiagonal'_map (fun i => (x i).val) σ (map_zero σ))
section Continuous
variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [TopologicalSpace R]
lemma continuous_glBlock :
    Continuous (glBlock (d := d) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨(continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_blockDiagonal',
     (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_blockDiagonal'⟩
lemma continuous_glSum :
    Continuous (glSum (m := m) (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_val.comp continuous_snd),
     (Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks
      continuous_const continuous_const (Units.continuous_coe_inv.comp continuous_snd)⟩
lemma continuous_glReindex (e : m ≃ n) :
    Continuous (glReindex (R := R) e) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_val.matrix_reindex _ _, Units.continuous_coe_inv.matrix_reindex _ _⟩
lemma continuous_glDual :
    Continuous (glDual (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
lemma continuous_glTens [ContinuousMul R] :
    Continuous (glTens (m := m) (n := n) (R := R)) :=
  Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j =>
      ((Units.continuous_val.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_val.comp continuous_snd).matrix_elem i.2 j.2),
     continuous_matrix fun i j =>
      ((Units.continuous_coe_inv.comp continuous_fst).matrix_elem i.1 j.1).mul
        ((Units.continuous_coe_inv.comp continuous_snd).matrix_elem i.2 j.2)⟩
end Continuous
section Split
public def blockSplit (d : ι → Type*) (i : ι) :
    (Σ j : ι, d j) ≃ d i ⊕ (Σ j : {j // j ≠ i}, d j) where
  toFun
    | ⟨j, k⟩ => if h : j = i then .inl (h ▸ k) else .inr ⟨⟨j, h⟩, k⟩
  invFun := Sum.elim (fun k => ⟨i, k⟩) (fun ⟨j, k⟩ => ⟨j, k⟩)
  left_inv := by
    rintro ⟨j, k⟩
    dsimp
    split_ifs with h
    · subst j; rfl
    · rfl
  right_inv := by
    rintro (k | ⟨⟨j, h⟩, k⟩) <;> simp_all
lemma glBlock_split (x : ∀ i, GL (d i) R) (i : ι) :
    glReindex (blockSplit d i) (glBlock x) =
      glSum (x i, glBlock (fun j : {j // j ≠ i} => x j)) := by
  apply Units.ext
  apply Matrix.ext
  rintro (k | ⟨j, k⟩) (l | ⟨j', l⟩)
  · exact blockDiagonal'_apply_eq (fun j => (x j).val) _ _ _
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j'.2.symm
  · exact blockDiagonal'_apply_ne (fun j => (x j).val) _ _ j.2
  · change blockDiagonal' (fun a => (x a).val) ⟨j, k⟩ ⟨j', l⟩ =
      blockDiagonal' (fun a : {j // j ≠ i} => (x a).val) ⟨j, k⟩ ⟨j', l⟩
    rcases eq_or_ne j j' with h|h
    · subst j'
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
    · rw [blockDiagonal'_apply_ne _ _ _ (fun e => h (Subtype.ext e)),
          blockDiagonal'_apply_ne _ _ _ h]
end Split
section Copies
variable (J : Type*) [DecidableEq J] [Fintype J]
public def glCopies : GL ι R →* GL (J × ι) R :=
  glTens.comp (MonoidHom.inr _ _)
lemma glCopies_val (x : GL ι R) :
    (glCopies J x).val = kronecker 1 x.val := rfl
lemma glCopies_val_apply (x : GL ι R) (ij kl : J × ι) :
    (glCopies J x).val ij kl = if ij.1 = kl.1 then x.val ij.2 kl.2 else 0 := by
  simp [glCopies_val, one_apply]
lemma map_glCopies (σ : R →+* S) (x : GL ι R) :
    GeneralLinearGroup.map σ (glCopies J x) =
      glCopies J (GeneralLinearGroup.map σ x) := by
  simpa [glCopies] using map_glTens σ (1 : GL J R) x
lemma glCopies_mulVec (x : GL ι R) (v : J × ι → R) (j : J) (i : ι) :
    ((glCopies J x).val *ᵥ v) (j, i) = (x.val *ᵥ (fun k => v (j, k))) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, glCopies_val_apply, ite_mul]
lemma glCopies_eq_block (x : GL ι R) :
    glCopies J x = glReindex (Equiv.sigmaEquivProd J ι)
      (glBlock (fun _ : J => x)) := by
  apply Units.ext
  ext ⟨j, i⟩ ⟨l, k⟩
  rw [glCopies_val_apply, glReindex_val, glBlock_val]
  change (if j = l then _ else _) =
    blockDiagonal' (fun _ : J => x.val) ⟨j, i⟩ ⟨l, k⟩
  split_ifs with h
  · subst l; rw [blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ h]
lemma continuous_glCopies [TopologicalSpace R] :
    Continuous (glCopies J (ι := ι) (R := R)) := by
  simp_rw [show ⇑(glCopies J (ι := ι) (R := R)) = _ from
    funext (glCopies_eq_block (R := R) (ι := ι) J)]
  exact (continuous_glReindex _).comp
    (continuous_glBlock.comp (continuous_pi fun _ => continuous_id))
end Copies
end OAI361461.Groups
end
end
end
section
noncomputable section
namespace OAI361461.Groups
open Matrix
variable {ι : Type} [DecidableEq ι]
theorem Regular.matrix_blockDiagonal' {d e : ι → Type} {X : Type} [Preaffine X]
    {A : ∀ i, X → Matrix (d i) (e i) ℂ} (h : ∀ i, Regular (A i)) :
    Regular (fun x => blockDiagonal' fun i => A i x) := by
  apply regular_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases eq_or_ne i j with rfl | hne
  · simp only [blockDiagonal'_apply_eq]
    exact (h _).matrix_apply ..
  · simp_rw [blockDiagonal'_apply_ne _ _ _ hne]
    exact regular_const
variable {d : ι → Type} [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
theorem regular_glBlock :
    Regular (glBlock (d := d) (R := ℂ)) := by
  apply regular_units_iff.mpr
  simp only [glBlock_val, glBlock_inv_val]
  exact ⟨.matrix_blockDiagonal' fun i => (regular_apply i).units_val,
    .matrix_blockDiagonal' fun i => (regular_apply i).inv.units_val⟩
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_d60f_zariski_1 : (X : Type) → [OAI361461.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI361461.Groups.zariski
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t u : Set X} {x : X}
public instance : IsReduced (coords X) := by
  constructor
  rintro f ⟨n, hn⟩
  refine Subtype.ext (funext fun x => ?_)
  change point x f = 0
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩
public def coordsRestrict (s : Set X) : coords X →ₐ[ℂ] coords s := regular_subtype_val.pull
@[simp] theorem coordsRestrict_apply (f : coords X) (x : s) :
    (coordsRestrict s f).val x = f.val x.val := rfl
theorem coordsRestrict_surjective (s : Set X) : Function.Surjective (coordsRestrict s) :=
  zInducing_subtype_val.surjective_pull
public def vanishingIdeal (s : Set X) : Ideal (coords X) := RingHom.ker (coordsRestrict s)
theorem mem_vanishingIdeal {f : coords X} :
    f ∈ vanishingIdeal s ↔ ∀ x ∈ s, f.val x = 0 :=
  ⟨fun h x hx => congrFun (congrArg Subtype.val (show coordsRestrict s f = 0 from h)) ⟨x, hx⟩,
    fun h => Subtype.ext (funext fun x => h x.val x.prop)⟩
theorem vanishingIdeal_anti (h : s ⊆ t) : vanishingIdeal t ≤ vanishingIdeal s :=
  fun _ hf => mem_vanishingIdeal.mpr fun x hx => mem_vanishingIdeal.mp hf x (h hx)
theorem isRadical_vanishingIdeal (s : Set X) : (vanishingIdeal s).IsRadical :=
  Ideal.isRadical_bot.comap (coordsRestrict s)
theorem vanishingIdeal_singleton (x : X) :
    vanishingIdeal {x} = RingHom.ker (point x) := by
  ext
  simp [mem_vanishingIdeal, RingHom.mem_ker]
@[simp] theorem vanishingIdeal_univ : vanishingIdeal (univ : Set X) = ⊥ :=
  eq_bot_iff.mpr fun _ hf =>
    Subtype.ext (funext fun x => mem_vanishingIdeal.mp hf x (mem_univ _))
@[simp] theorem vanishingIdeal_eq_top_iff : vanishingIdeal s = ⊤ ↔ s = ∅ := by
  rw [Ideal.eq_top_iff_one, mem_vanishingIdeal, eq_empty_iff_forall_notMem]
  simp
@[simp] theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set X) = ⊤ :=
  vanishingIdeal_eq_top_iff.mpr rfl
theorem vanishingIdeal_union :
    vanishingIdeal (s ∪ t) = vanishingIdeal s ⊓ vanishingIdeal t := by
  ext
  simp [or_imp, forall_and, mem_vanishingIdeal]
@[simp] theorem vanishingIdeal_zClosure : vanishingIdeal (zClosure s) = vanishingIdeal s :=
  le_antisymm (vanishingIdeal_anti subset_zClosure) fun f hf =>
    mem_vanishingIdeal.mpr fun _ hx => mem_zClosure_iff.mp hx f (mem_vanishingIdeal.mp hf)
theorem Regular.vanishingIdeal_image {f : X → Y} (hf : Regular f) (s : Set X) :
    vanishingIdeal (f '' s) = (vanishingIdeal s).comap hf.pull := by
  ext
  simp [mem_vanishingIdeal]
theorem Regular.vanishingIdeal_range {f : X → Y} (hf : Regular f) :
    vanishingIdeal (range f) = RingHom.ker hf.pull := by
  rw [← image_univ, hf.vanishingIdeal_image, vanishingIdeal_univ]
  rfl
public def quotientVanishingIdealEquiv (s : Set X) :
    ((coords X) ⧸ vanishingIdeal s) ≃ₐ[ℂ] coords s :=
  Ideal.quotientKerAlgEquivOfSurjective (coordsRestrict_surjective s)
@[simp] theorem quotientVanishingIdealEquiv_mk (s : Set X) (f : coords X) :
    quotientVanishingIdealEquiv s (Ideal.Quotient.mk _ f) = coordsRestrict s f :=
  rfl
public def zeroLocus (I : Ideal (coords X)) : Set X := {x | ∀ f ∈ I, f.val x = 0}
variable {I J : Ideal (coords X)}
theorem mem_zeroLocus : x ∈ zeroLocus I ↔ ∀ f ∈ I, f.val x = 0 := .rfl
theorem mem_zeroLocus_iff : x ∈ zeroLocus I ↔ I ≤ RingHom.ker (point x) := .rfl
theorem zClosed_zeroLocus : ZClosed (zeroLocus I) :=
  zClosed_setOf_forall fun f => zClosed_setOf_forall fun _ => zClosed_coord_eq_zero f
public instance [Affine X] (I : Ideal (coords X)) : Affine (zeroLocus I) :=
  zClosed_zeroLocus.affine
theorem zeroLocus_anti (h : I ≤ J) : zeroLocus J ⊆ zeroLocus I :=
  fun _ hx f hf => hx f (h hf)
theorem le_vanishingIdeal_iff : I ≤ vanishingIdeal s ↔ s ⊆ zeroLocus I :=
  ⟨fun h x hx _ hf => mem_vanishingIdeal.mp (h hf) x hx,
    fun h f hf => mem_vanishingIdeal.mpr fun _ hx => h hx f hf⟩
@[simp] theorem zeroLocus_vanishingIdeal : zeroLocus (vanishingIdeal s) = zClosure s := by
  ext
  simp only [mem_zeroLocus, mem_vanishingIdeal, mem_zClosure_iff]
theorem vanishingIdeal_le_iff : vanishingIdeal s ≤ vanishingIdeal t ↔ t ⊆ zClosure s := by
  rw [le_vanishingIdeal_iff, zeroLocus_vanishingIdeal]
@[simp] theorem zeroLocus_bot : zeroLocus (⊥ : Ideal (coords X)) = univ :=
  eq_univ_of_forall fun _ => mem_zeroLocus_iff.mpr bot_le
@[simp] theorem zeroLocus_top : zeroLocus (⊤ : Ideal (coords X)) = ∅ := by
  rw [← vanishingIdeal_empty, zeroLocus_vanishingIdeal, zClosure_empty]
theorem vanishingIdeal_eq_bot_iff : vanishingIdeal s = ⊥ ↔ zClosure s = univ := by
  rw [eq_bot_iff, ← vanishingIdeal_univ, vanishingIdeal_le_iff, univ_subset_iff]
theorem zeroLocus_sup : zeroLocus (I ⊔ J) = zeroLocus I ∩ zeroLocus J := by
  ext
  simp [mem_zeroLocus_iff]
@[simp] theorem zeroLocus_radical : zeroLocus I.radical = zeroLocus I :=
  Subset.antisymm (zeroLocus_anti Ideal.le_radical)
    (le_vanishingIdeal_iff.mp ((Ideal.radical_mono (le_vanishingIdeal_iff.mpr (Subset.refl _))).trans
      (le_of_eq (isRadical_vanishingIdeal _).radical)))
theorem zeroLocus_span (S : Set (coords X)) :
    zeroLocus (Ideal.span S) = {x | ∀ f ∈ S, f.val x = 0} :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.span_le
theorem Regular.zeroLocus_map {f : Y → X} (hf : Regular f) (I : Ideal (coords X)) :
    zeroLocus (I.map hf.pull) = f ⁻¹' zeroLocus I :=
  Set.ext fun _ => mem_zeroLocus_iff.trans Ideal.map_le_iff_le_comap
theorem ZClosed.vanishingIdeal_lt (hs : ZClosed s) (h : s ⊂ t) :
    vanishingIdeal t < vanishingIdeal s :=
  lt_of_le_not_ge (vanishingIdeal_anti h.1) (by
    rw [vanishingIdeal_le_iff, hs.zClosure_eq]
    exact h.2)
public instance [ZFiniteType X] : NoetherianSpace X :=
  ((noetherianSpace_TFAE X).out 0 1).mpr <|
    StrictAnti.wellFoundedLT (f := fun s : Closeds X => vanishingIdeal (s : Set X))
      (fun s _ h => ZClosed.vanishingIdeal_lt s.isClosed h)
section
variable [ZFiniteType X]
theorem isCompact_zariski (s : Set X) : IsCompact s :=
  noetherianSpace_iff_isCompact.mp inferInstance s
theorem ZClosed.induction {P : Set X → Prop} (hs : ZClosed s)
    (step : ∀ s, ZClosed s → (∀ t, ZClosed t → t ⊂ s → P t) → P s) :
    P s := by
  let S : Closeds X := ⟨s, hs⟩
  exact wellFounded_lt.induction (C := fun s : Closeds X => P s) S fun t ih =>
    step t t.isClosed (fun u hu => ih ⟨u, hu⟩)
theorem exists_minimal_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ i, ∀ j, f j ⊆ f i → f i ⊆ f j := by
  let g (i : ι) : Closeds X := ⟨f i, hf i⟩
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := wellFounded_lt.has_min (range g) (range_nonempty g)
  exact ⟨i, fun j hj => of_not_not fun hj' => h (g j) (mem_range_self j) ⟨hj, hj'⟩⟩
theorem exists_least_zClosed {ι : Sort*} [Nonempty ι] {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) (h : Directed (· ⊇ ·) f) :
    ∃ i, ∀ j, f i ⊆ f j := by
  obtain ⟨i, hi⟩ := exists_minimal_zClosed hf
  refine ⟨i, fun j => ?_⟩
  obtain ⟨k, hk, hk'⟩ := h i j
  exact (hi k hk).trans hk'
theorem exists_finite_iInter_zClosed {ι : Type*} {f : ι → Set X}
    (hf : ∀ i, ZClosed (f i)) :
    ∃ t : Finset ι, (⋂ i ∈ t, f i) = ⋂ i, f i := by
  obtain ⟨t, ht⟩ := (isCompact_zariski (⋂ i, f i)ᶜ).elim_finite_subfamily_closed f hf
    (Set.disjoint_iff_inter_eq_empty.mp disjoint_compl_left)
  refine ⟨t, Subset.antisymm ?_ (subset_iInter₂ fun i _ => iInter_subset f i)⟩
  intro x hx
  by_contra hx'
  exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr ht) hx' hx
theorem ZClosed.finite_equations (hs : ZClosed s) :
    ∃ t : Finset (coords X), s = {x | ∀ f ∈ t, f.val x = 0} := by
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing (vanishingIdeal s)
  change Ideal.span (t : Set (coords X)) = vanishingIdeal s at ht
  refine ⟨t, (hs.zClosure_eq).symm.trans ?_⟩
  rw [← zeroLocus_vanishingIdeal, ← ht, zeroLocus_span]
  rfl
end
theorem ZConnected.isConnected (h : ZConnected s) : IsConnected s := h
theorem ZConnected.nonempty (h : ZConnected s) : s.Nonempty := h.isConnected.nonempty
theorem ZConnected.image (h : ZConnected s) {f : X → Y} (hf : Regular f) :
    ZConnected (f '' s) :=
  h.isConnected.image f hf.continuous.continuousOn
theorem ZConnected.zClosure (h : ZConnected s) : ZConnected (zClosure s) :=
  h.isConnected.closure
theorem ZInducing.zConnected_image {f : X → Y} (hf : ZInducing f) :
    ZConnected (f '' s) ↔ ZConnected s :=
  ⟨fun h => ⟨image_nonempty.mp h.nonempty,
      hf.isInducing.isPreconnected_image.mp h.isConnected.isPreconnected⟩,
    fun h => h.image hf.regular⟩
theorem ZConnected.prod {t : Set Y} (hs : ZConnected s) (ht : ZConnected t) :
    ZConnected (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, isPreconnected_of_forall_pair ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
  refine ⟨(fun a => (a, y)) '' s ∪ (fun b => (x', b)) '' t, ?_,
    Or.inl ⟨_, hx, rfl⟩, Or.inr ⟨_, hy', rfl⟩, ?_⟩
  · exact union_subset (image_subset_iff.mpr fun _ ha => ⟨ha, hy⟩)
      (image_subset_iff.mpr fun _ hb => ⟨hx', hb⟩)
  · refine IsPreconnected.union (x', y) ⟨_, hx', rfl⟩ ⟨_, hy, rfl⟩ ?_ ?_
    · exact (hs.image (regular_id'.prodMk regular_const)).isConnected.isPreconnected
    · exact (ht.image (regular_const.prodMk regular_id')).isConnected.isPreconnected
theorem ZIrreducible.isIrreducible (h : ZIrreducible s) : IsIrreducible s := h
theorem ZIrreducible.nonempty (h : ZIrreducible s) : s.Nonempty := h.isIrreducible.nonempty
theorem ZIrreducible.zConnected (h : ZIrreducible s) : ZConnected s :=
  h.isIrreducible.isConnected
theorem ZIrreducible.image (h : ZIrreducible s) {f : X → Y} (hf : Regular f) :
    ZIrreducible (f '' s) :=
  h.isIrreducible.image f hf.continuous.continuousOn
@[simp] theorem zIrreducible_zClosure_iff :
    ZIrreducible (zClosure s) ↔ ZIrreducible s :=
  isIrreducible_iff_closure
theorem ZIrreducible.zClosure (h : ZIrreducible s) : ZIrreducible (zClosure s) :=
  zIrreducible_zClosure_iff.mpr h
@[simp] theorem zIrreducible_singleton : ZIrreducible ({x} : Set X) :=
  isIrreducible_singleton
theorem ZIrreducible.nonempty_inter (hs : ZIrreducible s) (ht : ZOpen t) (hu : ZOpen u)
    (h : (s ∩ t).Nonempty) (h' : (s ∩ u).Nonempty) :
    (s ∩ (t ∩ u)).Nonempty :=
  hs.isIrreducible.isPreirreducible t u ht hu h h'
theorem ZIrreducible.zClosure_inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) :
    Groups.zClosure (s ∩ t) = Groups.zClosure s :=
  Subset.antisymm (zClosure_mono inter_subset_left)
    (zClosure_minimal
      (subset_closure_inter_of_isPreirreducible_of_isOpen
        hs.isIrreducible.isPreirreducible ht h) zClosed_zClosure)
theorem ZIrreducible.inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) : ZIrreducible (s ∩ t) := by
  rwa [← zIrreducible_zClosure_iff, hs.zClosure_inter ht h, zIrreducible_zClosure_iff]
theorem zIrreducible_iff_union :
    ZIrreducible s ↔ s.Nonempty ∧
      ∀ t u : Set X, ZClosed t → ZClosed u → s ⊆ t ∪ u → s ⊆ t ∨ s ⊆ u :=
  and_congr_right' isPreirreducible_iff_isClosed_union_isClosed
theorem ZIrreducible.subset_union (hs : ZIrreducible s) (ht : ZClosed t) (hu : ZClosed u)
    (h : s ⊆ t ∪ u) : s ⊆ t ∨ s ⊆ u :=
  (zIrreducible_iff_union.mp hs).2 t u ht hu h
theorem ZIrreducible.subset_sUnion (hs : ZIrreducible s) {S : Set (Set X)} (hf : S.Finite)
    (hS : ∀ t ∈ S, ZClosed t) (h : s ⊆ ⋃₀ S) : ∃ t ∈ S, s ⊆ t := by
  simpa using isIrreducible_iff_sUnion_isClosed.mp hs hf.toFinset
    (fun t ht => hS t (by simpa using ht)) (by simpa using h)
theorem ZIrreducible.subset_iUnion (hs : ZIrreducible s)
    {ι : Type*} [Finite ι] {S : ι → Set X} (hS : ∀ i, ZClosed (S i))
    (h : s ⊆ ⋃ i, S i) : ∃ i, s ⊆ S i := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hs.subset_sUnion (finite_range S)
    (by rintro _ ⟨i, rfl⟩; exact hS i) h
  exact ⟨i, hi⟩
theorem ZInducing.zIrreducible_image {f : X → Y} (hf : ZInducing f) :
    ZIrreducible (f '' s) ↔ ZIrreducible s := by
  refine ⟨fun hs => zIrreducible_iff_union.mpr ⟨image_nonempty.mp hs.nonempty, ?_⟩,
    fun hs => hs.image hf.regular⟩
  intro t u ht hu h
  obtain ⟨t, ht', rfl⟩ := hf.zClosed_iff.mp ht
  obtain ⟨u, hu', rfl⟩ := hf.zClosed_iff.mp hu
  exact (hs.subset_union ht' hu' (image_subset_iff.mpr h)).imp
    image_subset_iff.mp image_subset_iff.mp
theorem zIrreducible_univ_subtype_iff :
    ZIrreducible (univ : Set s) ↔ ZIrreducible s := by
  rw [← zInducing_subtype_val.zIrreducible_image, image_univ, Subtype.range_val]
theorem ZIrreducible.prod {t : Set Y} (hs : ZIrreducible s) (ht : ZIrreducible t) :
    ZIrreducible (s ×ˢ t) := by
  refine ⟨hs.nonempty.prod ht.nonempty, ?_⟩
  rintro u v (hu : ZOpen u) (hv : ZOpen v)
    ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, h'⟩
  obtain ⟨a, ha, hay, hay'⟩ := hs.nonempty_inter
    (hu.preimage (regular_id'.prodMk (regular_const (y := y))))
    (hv.preimage (regular_id'.prodMk (regular_const (y := y'))))
    ⟨x, hx, h⟩ ⟨x', hx', h'⟩
  obtain ⟨b, hb, hab, hab'⟩ := ht.nonempty_inter
    (hu.preimage ((regular_const (y := a)).prodMk regular_id'))
    (hv.preimage ((regular_const (y := a)).prodMk regular_id'))
    ⟨y, hy, hay⟩ ⟨y', hy', hay'⟩
  exact ⟨(a, b), ⟨ha, hb⟩, hab, hab'⟩
theorem ZIrreducible.image_twist [HasSigma X] [RationalFrame X]
    (hs : ZIrreducible s) (σ : GalC) : ZIrreducible (twist σ '' s) :=
  hs.isIrreducible.image _ (zariski_continuous_twist σ).continuousOn
theorem zIrreducible_iff_isPrime :
    ZIrreducible s ↔ (vanishingIdeal s).IsPrime := by
  constructor
  · intro hs
    refine ⟨mt vanishingIdeal_eq_top_iff.mp hs.nonempty.ne_empty, ?_⟩
    intro f g h
    rw [mem_vanishingIdeal, mem_vanishingIdeal]
    rcases hs.subset_union (zClosed_coord_eq_zero f) (zClosed_coord_eq_zero g)
      (fun x hx => mul_eq_zero.mp (mem_vanishingIdeal.mp h x hx)) with hf|hg
    · exact .inl fun _ hx => hf hx
    · exact .inr fun _ hx => hg hx
  · intro hs
    refine ⟨nonempty_iff_ne_empty.mpr (mt vanishingIdeal_eq_top_iff.mpr hs.ne_top), ?_⟩
    rintro u v (hu : ZOpen u) (hv : ZOpen v) ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    obtain ⟨f, hfx, hf⟩ := hu.exists_coord hx'
    obtain ⟨g, hgy, hg⟩ := hv.exists_coord hy'
    have hfg : f * g ∉ vanishingIdeal s := fun h =>
      (hs.mem_or_mem h).elim (fun h => hfx (mem_vanishingIdeal.mp h _ hx))
        (fun h => hgy (mem_vanishingIdeal.mp h _ hy))
    rw [mem_vanishingIdeal] at hfg
    push Not at hfg
    obtain ⟨z, hz, he⟩ := hfg
    obtain ⟨hfz, hgz⟩ := mul_ne_zero_iff.mp (show f.val z * g.val z ≠ 0 from he)
    exact ⟨z, hz, hf hfz, hg hgz⟩
theorem zIrreducible_iff_isDomain :
    ZIrreducible s ↔ IsDomain (coords s) := by
  rw [zIrreducible_iff_isPrime, ← Ideal.Quotient.isDomain_iff_prime]
  exact (quotientVanishingIdealEquiv s).toMulEquiv.isDomain_iff
theorem ZIrreducible.isDomain (hs : ZIrreducible s) : IsDomain (coords s) :=
  zIrreducible_iff_isDomain.mp hs
public def coordsUnivEquiv (X : Type) [Preaffine X] :
    coords X ≃ₐ[ℂ] coords (univ : Set X) :=
  zInducing_subtype_val.coordsEquiv (by simp)
theorem zIrreducible_univ_iff_isDomain :
    ZIrreducible (univ : Set X) ↔ IsDomain (coords X) :=
  zIrreducible_iff_isDomain.trans (coordsUnivEquiv X).toMulEquiv.isDomain_iff.symm
theorem zIrreducible_univ_complex : ZIrreducible (univ : Set ℂ) :=
  zIrreducible_univ_iff_isDomain.mpr
    (polyEquivCoords.toMulEquiv.isDomain_iff.mp inferInstance)
theorem zIrreducible_univ_pi_complex {ι : Type} : ZIrreducible (univ : Set (ι → ℂ)) :=
  zIrreducible_univ_iff_isDomain.mpr
    ((mvPolyEquivCoords ι).toMulEquiv.isDomain_iff.mp inferInstance)
theorem Regular.zIrreducible_of_dense_image {f : X → Y} (hf : Regular f)
    (hs : ZIrreducible s) {t : Set Y} (h : MapsTo f s t) (hd : t ⊆ zClosure (f '' s)) :
    ZIrreducible t := by
  have e : zClosure t = zClosure (f '' s) :=
    Subset.antisymm (zClosure_minimal hd zClosed_zClosure) (zClosure_mono h.image_subset)
  rw [← zIrreducible_zClosure_iff, e, zIrreducible_zClosure_iff]
  exact hs.image hf
theorem zIrreducible_univ_matrix {m n : Type} :
    ZIrreducible (univ : Set (Matrix m n ℂ)) := by
  let f (x : m × n → ℂ) : Matrix m n ℂ := Matrix.of fun i j => x (i, j)
  have hs : Function.Surjective f := fun y => ⟨fun ij => y ij.1 ij.2, rfl⟩
  have hr : Regular f := regular_matrix (fun i j => regular_apply (i, j))
  rw [← hs.range_eq, ← image_univ]
  exact zIrreducible_univ_pi_complex.image hr
public structure ZIsComponent (t s : Set X) : Prop where
  irreducible : ZIrreducible t
  subset : t ⊆ s
  maximal : ∀ ⦃u⦄, ZIrreducible u → u ⊆ s → t ⊆ u → u ⊆ t
theorem ZIsComponent.eq (ht : ZIsComponent t s) (hu : ZIrreducible u)
    (hu' : u ⊆ s) (h : t ⊆ u) : t = u :=
  h.antisymm (ht.maximal hu hu' h)
public def zComponents (s : Set X) : Set (Set X) := {t | ZIsComponent t s}
theorem mem_zComponents : t ∈ zComponents s ↔ ZIsComponent t s := .rfl
theorem ZIsComponent.zClosed (h : ZIsComponent t s) (hs : ZClosed s) : ZClosed t := by
  rw [h.eq h.irreducible.zClosure (zClosure_minimal h.subset hs) subset_zClosure]
  exact zClosed_zClosure
theorem zComponents_univ :
    zComponents (univ : Set X) = irreducibleComponents X :=
  Set.ext fun _ => mem_zComponents.trans
    ⟨fun h => ⟨h.irreducible, fun _ hu => h.maximal hu (subset_univ _)⟩,
      fun h => ⟨h.1, subset_univ _, fun _ hu _ => h.2 hu⟩⟩
theorem zIsComponent_image_val {u : Set s}
    (hu : u ∈ irreducibleComponents s) :
    ZIsComponent (Subtype.val '' u) s := by
  refine ⟨ZIrreducible.image hu.1 regular_subtype_val,
    image_subset_iff.mpr (fun x _ => x.prop), ?_⟩
  intro t ht hts h
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using hts)
  have hi := zInducing_subtype_val.zIrreducible_image.mp (e.symm ▸ ht)
  exact (subset_of_eq e.symm).trans (image_mono (hu.2 hi (image_subset_iff.mp h)))
theorem ZIsComponent.preimage_val (ht : ZIsComponent t s) :
    Subtype.val ⁻¹' t ∈ irreducibleComponents s := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using ht.subset)
  refine ⟨zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht.irreducible), ?_⟩
  intro u hu h
  exact image_subset_iff.mp (ht.maximal (ZIrreducible.image hu regular_subtype_val)
    (image_subset_iff.mpr fun x _ => x.prop)
    ((subset_of_eq e.symm).trans (image_mono h)))
theorem ZIrreducible.exists_component (ht : ZIrreducible t) (h : t ⊆ s) :
    ∃ u, ZIsComponent u s ∧ t ⊆ u := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using h)
  obtain ⟨u, hu, hu'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ((Subtype.val : s → X) ⁻¹' t)
    (zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht))
  exact ⟨_, zIsComponent_image_val hu, (subset_of_eq e.symm).trans (image_mono hu')⟩
theorem sUnion_zComponents : ⋃₀ zComponents s = s := by
  refine Subset.antisymm (sUnion_subset fun _ hu => (mem_zComponents.mp hu).subset) ?_
  intro x hx
  obtain ⟨u, hu, hu'⟩ := zIrreducible_singleton.exists_component (singleton_subset_iff.mpr hx)
  exact ⟨u, hu, hu' (mem_singleton _)⟩
theorem zComponents_eq_image :
    zComponents s = (fun u => Subtype.val '' u) '' irreducibleComponents s := by
  ext t
  rw [mem_zComponents]
  refine ⟨fun ht => ⟨_, ht.preimage_val,
    image_preimage_eq_of_subset (by simpa using ht.subset)⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  exact zIsComponent_image_val hu
theorem finite_zComponents [ZFiniteType X] : (zComponents s).Finite := by
  rw [zComponents_eq_image]
  exact NoetherianSpace.finite_irreducibleComponents.image _
theorem ZIsComponent.exists_open [ZFiniteType X] (ht : ZIsComponent t s) :
    ∃ u, ZOpen u ∧ (s ∩ u).Nonempty ∧ s ∩ u ⊆ t := by
  obtain ⟨v, hv, hv', hv''⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ ht.preimage_val
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp hv
  obtain ⟨x, hx⟩ := hv'
  exact ⟨u, hu, ⟨x.val, x.prop, hx⟩, fun y hy => @hv'' ⟨y, hy.1⟩ hy.2⟩
theorem ZClosed.finite_decomposition [ZFiniteType X] (hs : ZClosed s) :
    ∃ S : Set (Set X), S.Finite ∧
      (∀ t ∈ S, ZClosed t) ∧ (∀ t ∈ S, ZIrreducible t) ∧ s = ⋃₀ S :=
  NoetherianSpace.exists_finite_set_isClosed_irreducible hs
theorem ZIsComponent.image_twist [HasSigma X] [RationalFrame X]
    (ht : ZIsComponent t s) (σ : GalC) :
    ZIsComponent (twist σ '' t) (twist σ '' s) := by
  refine ⟨ht.irreducible.image_twist σ, image_mono ht.subset, ?_⟩
  intro u hu hus h x hx
  have h' : twist σ.symm '' u ⊆ t := by
    apply ht.maximal (hu.image_twist _)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨_, hz, rfl⟩ := hus hy
      rwa [twist_symm_twist]
    · exact fun _ hy => ⟨_, h (mem_image_of_mem _ hy), twist_symm_twist σ _⟩
  exact ⟨_, h' (mem_image_of_mem _ hx), twist_twist_symm σ _⟩
theorem ZConstructible.isConstructible (hs : ZConstructible s) : IsConstructible s := hs
@[simp] theorem zConstructible_univ : ZConstructible (univ : Set X) := IsConstructible.univ
@[simp] theorem zConstructible_empty : ZConstructible (∅ : Set X) := IsConstructible.empty
theorem ZConstructible.compl (hs : ZConstructible s) : ZConstructible sᶜ :=
  isConstructible_compl.mpr hs
theorem ZConstructible.union (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∪ t) :=
  hs.isConstructible.union ht
theorem ZConstructible.inter (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ∩ t) :=
  hs.isConstructible.inter ht
theorem ZConstructible.sdiff (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s \ t) :=
  hs.isConstructible.sdiff ht
theorem zConstructible_iUnion {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋃ i, f i) :=
  IsConstructible.iUnion hf
theorem zConstructible_iInter {ι : Sort*} [Finite ι] {f : ι → Set X}
    (hf : ∀ i, ZConstructible (f i)) : ZConstructible (⋂ i, f i) :=
  IsConstructible.iInter hf
theorem ZConstructible.induction {P : Set X → Prop} (hs : ZConstructible s)
    (op : ∀ s, ZOpen s → P s)
    (union : ∀ s t, P s → P t → P (s ∪ t))
    (compl : ∀ s, P s → P sᶜ) :
    P s :=
  IsConstructible.empty_union_induction (p := fun s _ => P s)
    (fun s h _ => op s h) (fun s _ t _ => union s t) (fun s _ => compl s) hs
theorem ZConstructible.dense_compl_frontier (hs : ZConstructible s) :
    Dense (frontier s)ᶜ := by
  refine hs.induction (P := fun s => Dense (frontier s)ᶜ) ?_ ?_ ?_
  · intro u hu
    rw [hu.isOpen.frontier_eq]
    intro x
    by_cases hx : x ∈ closure u
    · refine closure_mono ?_ hx
      exact fun _ hy h => h.2 hy
    · exact subset_closure (fun h => hx h.1)
  · intro u v hu hv
    refine (hu.inter_of_isOpen_left hv isClosed_frontier.isOpen_compl).mono ?_
    exact fun _ hx h => (frontier_union_subset u v h).elim (fun h => hx.1 h.1) (fun h => hx.2 h.2)
  · intro u hu
    rwa [frontier_compl]
theorem ZConstructible.exists_dense_open (hs : ZConstructible s) (hd : zClosure s = univ) :
    ∃ t, ZOpen t ∧ zClosure t = univ ∧ t ⊆ s := by
  refine ⟨_, isOpen_interior, ?_, interior_subset⟩
  rw [← closure_sdiff_frontier, show closure s = univ from hd, sdiff_eq, univ_inter]
  exact hs.dense_compl_frontier.closure_eq
variable [ZFiniteType X]
theorem ZOpen.zConstructible (hs : ZOpen s) : ZConstructible s :=
  IsRetrocompact.isConstructible hs (fun _ _ _ => isCompact_zariski _)
theorem ZClosed.zConstructible (hs : ZClosed s) : ZConstructible s :=
  isConstructible_compl.mp hs.compl.zConstructible
theorem ZConstructible.preimage {u : Set Y} (hu : ZConstructible u)
    {f : X → Y} (hf : Regular f) : ZConstructible (f ⁻¹' u) :=
  IsConstructible.preimage hf.continuous (fun _ _ _ _ _ _ => isCompact_zariski _) hu
theorem ZInducing.zConstructible_iff [ZFiniteType Y] {f : X → Y} (hf : ZInducing f) :
    ZConstructible s ↔ ∃ t, ZConstructible t ∧ f ⁻¹' t = s := by
  constructor
  · intro hs
    refine hs.induction (P := fun s => ∃ t, ZConstructible t ∧ f ⁻¹' t = s) ?_ ?_ ?_
    · intro u hu
      obtain ⟨_, h, rfl⟩ := hf.zOpen_iff.mp hu
      exact ⟨_, h.zConstructible, rfl⟩
    · rintro _ _ ⟨_, hu, rfl⟩ ⟨_, hv, rfl⟩
      exact ⟨_, hu.union hv, rfl⟩
    · rintro _ ⟨_, hu, rfl⟩
      exact ⟨_, hu.compl, rfl⟩
  · rintro ⟨_, ht, rfl⟩
    exact ht.preimage hf.regular
theorem ZInducing.zConstructible_image [ZFiniteType Y] {f : X → Y} (hf : ZInducing f)
    (hr : ZConstructible (range f)) (hs : ZConstructible s) : ZConstructible (f '' s) := by
  obtain ⟨_, ht, rfl⟩ := hf.zConstructible_iff.mp hs
  rw [image_preimage_eq_inter_range]
  exact ht.inter hr
theorem ZConstructible.image_val (hs : ZConstructible s)
    {t : Set s} (ht : ZConstructible t) :
    ZConstructible (Subtype.val '' t) :=
  zInducing_subtype_val.zConstructible_image (by simpa using hs) ht
theorem ZConstructible.exists_relative_dense_open (hs : ZConstructible s)
    (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ∃ u, ZOpen u ∧ t ∩ u ⊆ s ∧ t ⊆ zClosure (t ∩ u) := by
  have hd' : zClosure ((Subtype.val : t → X) ⁻¹' s) = univ := by
    rw [zClosure_subtype_preimage h]
    exact eq_univ_of_forall fun x => hd x.prop
  obtain ⟨_, ho, hd, h⟩ := (hs.preimage regular_subtype_val).exists_dense_open hd'
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp ho
  refine ⟨u, hu, fun x hx => @h ⟨x, hx.1⟩ hx.2, ?_⟩
  simpa [image_preimage_eq_inter_range, inter_comm u] using zClosure_eq_univ_subtype_iff.mp hd
theorem ZConstructible.induction_piece {P : Set X → Prop} (hs : ZConstructible s)
    (piece : ∀ s, ZClosed s → ∀ f : coords X, P (s ∩ {x | f.val x ≠ 0}))
    (union : ∀ s t, P s → P t → P (s ∪ t)) : P s := by
  have : QuasiSeparatedSpace X := ⟨fun _ _ _ _ _ _ => isCompact_zariski _⟩
  let b (f : coords X) := {x | f.val x ≠ 0}
  refine IsConstructible.induction_of_isTopologicalBasis (P := fun s _ => P s)
    b isTopologicalBasis_zariski (fun _ => isCompact_zariski _) ?_
    (fun s _ t _ => union s t) s hs
  intro i t _
  rw [sdiff_eq, inter_comm]
  exact piece _ (zOpen_iUnion fun j => zOpen_iUnion fun _ => zOpen_coord_ne_zero j).compl i
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
noncomputable local instance (priority := high) _lhinst_2b95_zariski_1 : (X : Type) → [OAI361461.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI361461.Groups.zariski
variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable {G H : Subgroup X} {s : Set X}
@[simp] theorem zClosed_subgroup_top : ZClosed ((⊤ : Subgroup X) : Set X) :=
  zClosed_univ
@[simp] theorem zClosed_subgroup_bot [ZSeparated X] : ZClosed ((⊥ : Subgroup X) : Set X) :=
  zClosed_singleton
theorem ZClosed.comap {H : Subgroup Y} (hH : ZClosed (H : Set Y))
    {f : X →* Y} (hf : Regular f) :
    ZClosed (H.comap f : Set X) :=
  hH.preimage hf
theorem Regular.zClosed_ker [ZSeparated Y] {f : X →* Y} (hf : Regular f) :
    ZClosed (f.ker : Set X) :=
  hf.zClosed_eq regular_const
theorem ZClosed.inf (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X)) :
    ZClosed ((G ⊓ H : Subgroup X) : Set X) :=
  hG.inter hH
theorem zClosed_iInf {ι : Sort*} {G : ι → Subgroup X} (h : ∀ i, ZClosed (G i : Set X)) :
    ZClosed ((⨅ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.coe_iInf]
  exact zClosed_iInter h
theorem ZClosed.subgroupOf (hG : ZClosed (G : Set X)) (H : Subgroup X) :
    ZClosed (G.subgroupOf H : Set H) :=
  hG.comap (regular_subgroup_subtype H)
theorem ZClosed.map_subtype (hG : ZClosed (G : Set X)) {H : Subgroup G}
    (hH : ZClosed (H : Set G)) :
    ZClosed (H.map G.subtype : Set X) :=
  hG.image_val hH
theorem ZClosed.of_subgroupOf (hH : ZClosed (H : Set X)) (h : G ≤ H)
    (hG : ZClosed (G.subgroupOf H : Set H)) :
    ZClosed (G : Set X) := by
  rw [← Subgroup.map_subgroupOf_eq_of_le h]
  exact hH.map_subtype hG
theorem ZClosed.prod_subgroup (hG : ZClosed (G : Set X)) {H : Subgroup Y}
    (hH : ZClosed (H : Set Y)) :
    ZClosed (G.prod H : Set (X × Y)) :=
  hG.prod hH
theorem ZClosed.affine_subgroup [Affine X] (hG : ZClosed (G : Set X)) : Affine G :=
  hG.affine
theorem affine_subgroup_iff [Affine X] :
    Affine G ↔ ZClosed (G : Set X) :=
  affine_iff_zClosed
private instance sepCont [RegularMul X] : SeparatelyContinuousMul X where
  continuous_const_mul := (regular_const.mul regular_id').continuous
  continuous_mul_const := (regular_id'.mul regular_const).continuous
section
variable [RegularMul X]
theorem ZOpen.zClosed_subgroup (hG : ZOpen (G : Set X)) : ZClosed (G : Set X) :=
  G.isClosed_of_isOpen hG
theorem ZOpen.zOpen_subgroup (hs : ZOpen s) (hn : s.Nonempty) (h : s ⊆ G) :
    ZOpen (G : Set X) := by
  obtain ⟨_, hx⟩ := hn
  exact G.isOpen_of_mem_nhds (Filter.mem_of_superset (hs.isOpen.mem_nhds hx) h)
theorem ZOpen.subgroup_mono (hG : ZOpen (G : Set X)) (h : G ≤ H) :
    ZOpen (H : Set X) :=
  hG.zOpen_subgroup ⟨_, G.one_mem⟩ h
theorem ZClosed.zOpen_of_finiteIndex (hG : ZClosed (G : Set X)) [G.FiniteIndex] :
    ZOpen (G : Set X) :=
  G.isOpen_of_isClosed_of_finiteIndex hG
theorem ZOpen.finiteIndex [ZFiniteType X] (hG : ZOpen (G : Set X)) : G.FiniteIndex :=
  Subgroup.finiteIndex_iff_finite_quotient.mpr (G.quotient_finite_of_isOpen hG)
theorem zOpen_subgroup_iff [ZFiniteType X] :
    ZOpen (G : Set X) ↔ ZClosed (G : Set X) ∧ G.FiniteIndex :=
  ⟨fun h => ⟨h.zClosed_subgroup, h.finiteIndex⟩,
    fun ⟨h, _⟩ => h.zOpen_of_finiteIndex⟩
end
theorem zSubgroupClosure_le_iff (hG : ZClosed (G : Set X)) :
    zSubgroupClosure s ≤ G ↔ s ⊆ G :=
  ⟨fun h => (subset_zSubgroupClosure s).trans h, fun h => zSubgroupClosure_minimal h hG⟩
theorem zClosure_subset_zSubgroupClosure (s : Set X) :
    zClosure s ⊆ zSubgroupClosure s :=
  zClosure_minimal (subset_zSubgroupClosure s) (zClosed_zSubgroupClosure s)
theorem closure_le_zSubgroupClosure (s : Set X) :
    Subgroup.closure s ≤ zSubgroupClosure s :=
  (Subgroup.closure_le _).mpr (subset_zSubgroupClosure s)
@[simp] theorem zSubgroupClosure_zClosure (s : Set X) :
    zSubgroupClosure (zClosure s) = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosure_minimal (zClosure_subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s)) (zSubgroupClosure_mono subset_zClosure)
@[simp] theorem zSubgroupClosure_closure (s : Set X) :
    zSubgroupClosure (Subgroup.closure s : Set X) = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosure_minimal (closure_le_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s)) (zSubgroupClosure_mono Subgroup.subset_closure)
@[simp] theorem zSubgroupClosure_zSubgroupClosure (s : Set X) :
    zSubgroupClosure (zSubgroupClosure s : Set X) = zSubgroupClosure s :=
  (zClosed_zSubgroupClosure s).zSubgroupClosure_eq
theorem Regular.mapsTo_zSubgroupClosure {t : Set Y} {f : X →* Y}
    (hf : Regular f) (h : MapsTo f s t) :
    MapsTo f (zSubgroupClosure s) (zSubgroupClosure t) :=
  (zSubgroupClosure_le_iff ((zClosed_zSubgroupClosure t).comap hf)).mpr
    (fun _ hx => subset_zSubgroupClosure t (h hx))
theorem Regular.map_zSubgroupClosure_le {f : X →* Y} (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f ≤ zSubgroupClosure (f '' s) :=
  (hf.mapsTo_zSubgroupClosure (mapsTo_image _ _)).image_subset
public instance [Affine X] (s : Set X) : Affine (zSubgroupClosure s) :=
  (zClosed_zSubgroupClosure s).affine_subgroup
theorem mul_mem_zClosure [RegularMul X] {x y : X} (hx : x ∈ zClosure (G : Set X))
    (hy : y ∈ zClosure (G : Set X)) :
    x * y ∈ zClosure (G : Set X) := by
  have hm : MapsTo (fun p => p.1 * p.2) ((G : Set X) ×ˢ G) G := fun _ h => G.mul_mem h.1 h.2
  exact regular_mul.mapsTo_zClosure hm (show (x, y) ∈ _ by rw [zClosure_prod]; exact ⟨hx, hy⟩)
theorem inv_mem_zClosure [RegularInv X] {x : X} (hx : x ∈ zClosure (G : Set X)) :
    x⁻¹ ∈ zClosure (G : Set X) :=
  regular_inv.mapsTo_zClosure (fun _ => G.inv_mem) hx
section
variable [RegularMul X] [RegularInv X]
theorem coe_zSubgroupClosure (G : Subgroup X) :
    (zSubgroupClosure (G : Set X) : Set X) = zClosure (G : Set X) := by
  let H : Subgroup X :=
    { carrier := zClosure (G : Set X)
      one_mem' := subset_zClosure G.one_mem
      mul_mem' := mul_mem_zClosure
      inv_mem' := inv_mem_zClosure }
  have hH : ZClosed (H : Set X) := zClosed_zClosure
  exact Subset.antisymm ((zSubgroupClosure_le_iff hH).mpr subset_zClosure)
    (zClosure_subset_zSubgroupClosure _)
theorem mem_zSubgroupClosure {x : X} :
    x ∈ zSubgroupClosure (G : Set X) ↔ x ∈ zClosure (G : Set X) :=
  Set.ext_iff.mp (coe_zSubgroupClosure G) x
theorem coe_zSubgroupClosure_eq (s : Set X) :
    (zSubgroupClosure s : Set X) = zClosure (Subgroup.closure s : Set X) := by
  rw [← coe_zSubgroupClosure, zSubgroupClosure_closure]
theorem zClosure_range_zSubgroupClosure (G : Subgroup X) :
    zClosure (range (Subgroup.inclusion
      (show G ≤ zSubgroupClosure (G : Set X) from subset_zSubgroupClosure _))) = univ :=
  zClosure_range_inclusion_eq_univ (subset_zSubgroupClosure _) (subset_of_eq (coe_zSubgroupClosure G))
open scoped Pointwise in
theorem ZConstructible.mul_self_eq_subgroup [ZFiniteType X] (hs : ZConstructible s)
    (h : s ⊆ G) (hd : (G : Set X) ⊆ zClosure s) : s * s = (G : Set X) := by
  apply Subset.antisymm (Set.mul_subset_iff.mpr (fun _ hx _ hy => G.mul_mem (h hx) (h hy)))
  obtain ⟨U, hU, hsU, hdU⟩ := hs.exists_relative_dense_open h hd
  obtain ⟨u, hu⟩ := zClosure_nonempty.mp ⟨_, hdU G.one_mem⟩
  intro x hx
  have ho : ZOpen {y | y⁻¹ * x ∈ U} := hU.preimage (regular_inv.mul regular_const)
  have he : (x * u⁻¹)⁻¹ * x = u := by simp
  obtain ⟨y, hy, hys⟩ := zClosure_nonempty.mp ⟨_, ho.inter_zClosure
    ⟨show (x * u⁻¹)⁻¹ * x ∈ U from he.symm ▸ hu.2, hd (G.mul_mem hx (G.inv_mem hu.1))⟩⟩
  exact ⟨y, hys, _, hsU ⟨G.mul_mem (G.inv_mem (h hys)) hx, hy⟩, mul_inv_cancel_left ..⟩
open scoped Pointwise in
theorem ZConstructible.zClosed_subgroup [ZFiniteType X] (hG : ZConstructible (G : Set X)) :
    ZClosed (G : Set X) := by
  have h := hG.mul_self_eq_subgroup (subset_zSubgroupClosure _)
    (subset_of_eq (coe_zSubgroupClosure G))
  have h' : (G : Set X) = _ := G.toSubmonoid.coe_mul_self_eq.symm.trans h
  rw [h']
  exact zClosed_zSubgroupClosure _
end
theorem zConnected_subgroup_iff :
    ZConnected (univ : Set G) ↔ ZConnected (G : Set X) := by
  rw [← zInducing_subtype_val.zConnected_image, image_univ]
  simp
theorem ZConnected.univ_subgroup (hG : ZConnected (G : Set X)) :
    ZConnected (univ : Set G) :=
  zConnected_subgroup_iff.mpr hG
theorem ZConnected.map (hG : ZConnected (G : Set X)) {f : X →* Y} (hf : Regular f) :
    ZConnected (G.map f : Set Y) :=
  hG.image hf
theorem Regular.zConnected_monoidHom_range {f : X →* Y} (hf : Regular f)
    (h : ZConnected (univ : Set X)) : ZConnected (f.range : Set Y) := by
  change ZConnected (range f)
  rw [← image_univ]
  exact h.image hf
theorem Regular.zConnected_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZConnected (G : Set X)) : ZConnected (f.range : Set Y) :=
  hf.zConnected_monoidHom_range hG.univ_subgroup
theorem ZConnected.subgroupOf (hG : ZConnected (G : Set X)) (h : G ≤ H) :
    ZConnected (G.subgroupOf H : Set H) :=
  zInducing_subtype_val.zConnected_image.mp (show ZConnected ((G.subgroupOf H).map H.subtype : Set X)
    from (Subgroup.map_subgroupOf_eq_of_le h).symm ▸ hG)
theorem ZOpen.zConnected_le [RegularMul X] (hH : ZOpen (H : Set X))
    (hG : ZConnected (G : Set X)) : G ≤ H :=
  hG.isConnected.isPreconnected.subset_isClopen
    ⟨hH.zClosed_subgroup, hH⟩ ⟨_, G.one_mem, H.one_mem⟩
section
variable [RegularMul X] [RegularInv X]
private theorem subgroup_of_maximal {P : Set X → Prop}
    (hs1 : 1 ∈ s) (hs : s ⊆ G)
    (hmax : ∀ t, P t → t ⊆ G → s ⊆ t → t ⊆ s)
    (hP : ∀ {f : X × X → X}, Regular f → P (f '' (s ×ˢ s))) :
    ∃ H : Subgroup X, (H : Set X) = s := by
  have h := hmax _ (hP (regular_fst.mul regular_snd.inv))
    (image_subset_iff.mpr (fun _ h => G.mul_mem (hs h.1) (G.inv_mem (hs h.2))))
    (fun x hx => ⟨(x, 1), ⟨hx, hs1⟩, by simp⟩)
  exact ⟨Subgroup.ofDiv s ⟨_, hs1⟩ (fun x hx y hy => h ⟨(x, y), ⟨hx, hy⟩, rfl⟩), rfl⟩
theorem coe_zIdentityComponent (G : Subgroup X) :
    (zIdentityComponent G : Set X) = connectedComponentIn (G : Set X) 1 := by
  have h1 : 1 ∈ connectedComponentIn (G : Set X) 1 := mem_connectedComponentIn G.one_mem
  have hc : ZConnected (connectedComponentIn (G : Set X) 1) :=
    ⟨⟨_, h1⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨H, hH⟩ := subgroup_of_maximal (P := ZConnected) h1 (connectedComponentIn_subset ..)
    (fun _ ht h h' => ht.isConnected.isPreconnected.subset_connectedComponentIn (h' h1) h)
    (fun hf => (hc.prod hc).image hf)
  rw [zIdentityComponent, ← hH, Subgroup.closure_eq]
theorem zConnected_zIdentityComponent (G : Subgroup X) :
    ZConnected (zIdentityComponent G : Set X) := by
  rw [coe_zIdentityComponent]
  exact ⟨⟨1, mem_connectedComponentIn G.one_mem⟩, isPreconnected_connectedComponentIn⟩
@[simp] theorem zIdentityComponent_zIdentityComponent (G : Subgroup X) :
    zIdentityComponent (zIdentityComponent G) = zIdentityComponent G :=
  (zConnected_zIdentityComponent G).zIdentityComponent_eq
theorem zConnected_iff_zIdentityComponent :
    ZConnected (G : Set X) ↔ zIdentityComponent G = G :=
  ⟨ZConnected.zIdentityComponent_eq, fun h => h ▸ zConnected_zIdentityComponent G⟩
theorem zConnected_iff_le_zIdentityComponent :
    ZConnected (G : Set X) ↔ G ≤ zIdentityComponent G :=
  zConnected_iff_zIdentityComponent.trans ⟨le_of_eq ∘ Eq.symm, le_antisymm (zIdentityComponent_le G)⟩
theorem ZClosed.zIdentityComponent (hG : ZClosed (G : Set X)) :
    ZClosed (zIdentityComponent G : Set X) := by
  let s : Set X := Groups.zIdentityComponent G
  have hs : zClosure s ⊆ G := zClosure_minimal (zIdentityComponent_le G) hG
  have h : zClosure s = s :=
    Subset.antisymm ((zConnected_zIdentityComponent G).zClosure.subset_zIdentityComponent hs
      (subset_zClosure (Groups.zIdentityComponent G).one_mem)) subset_zClosure
  exact (show ZClosed s from h ▸ zClosed_zClosure)
theorem ZConnected.subgroup_closure (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (Subgroup.closure s : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr ((Subgroup.closure_le _).mpr
    (hs.subset_zIdentityComponent Subgroup.subset_closure h1))
theorem ZConnected.zSubgroupClosure (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (zSubgroupClosure s : Set X) := by
  rw [coe_zSubgroupClosure_eq]
  exact (hs.subgroup_closure h1).zClosure
theorem zConnected_iSup {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, ZConnected (G i : Set X)) :
    ZConnected ((⨆ i, G i : Subgroup X) : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr (iSup_le fun i => (h i).le_zIdentityComponent (le_iSup _ i))
theorem ZConnected.sup (hG : ZConnected (G : Set X)) (hH : ZConnected (H : Set X)) :
    ZConnected ((G ⊔ H : Subgroup X) : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr
    (sup_le (hG.le_zIdentityComponent le_sup_left) (hH.le_zIdentityComponent le_sup_right))
theorem zIdentityComponent_eq_of_le (h : G ≤ H) (h' : zIdentityComponent H ≤ G) :
    zIdentityComponent G = zIdentityComponent H :=
  le_antisymm (zIdentityComponent_mono h) ((zConnected_zIdentityComponent H).le_zIdentityComponent h')
theorem Regular.map_zIdentityComponent_le {f : X →* Y} (hf : Regular f) (G : Subgroup X) :
    (zIdentityComponent G).map f ≤ zIdentityComponent (G.map f) :=
  ((zConnected_zIdentityComponent G).map hf).le_zIdentityComponent
    (Subgroup.map_mono (zIdentityComponent_le G))
theorem zIdentityComponent_subgroupOf (h : G ≤ H) :
    zIdentityComponent (G.subgroupOf H) = (zIdentityComponent G).subgroupOf H := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mp
    simpa only [Subgroup.map_subgroupOf_eq_of_le h] using
      (regular_subgroup_subtype H).map_zIdentityComponent_le (G.subgroupOf H)
  · exact ((zConnected_zIdentityComponent G).subgroupOf
      ((zIdentityComponent_le G).trans h)).le_zIdentityComponent
      (Subgroup.comap_mono (zIdentityComponent_le G))
theorem zIdentityComponent_top (G : Subgroup X) :
    zIdentityComponent (⊤ : Subgroup G) = (zIdentityComponent G).subgroupOf G := by
  simpa using zIdentityComponent_subgroupOf (le_refl G)
theorem Regular.map_zIdentityComponent_le_range {f : G →* Y} (hf : Regular f) :
    ((zIdentityComponent G).subgroupOf G).map f ≤ zIdentityComponent f.range := by
  simpa [zIdentityComponent_top, MonoidHom.range_eq_map] using hf.map_zIdentityComponent_le ⊤
theorem ZOpen.zIdentityComponent_le (h : ZOpen (G.subgroupOf H : Set H)) :
    zIdentityComponent H ≤ G :=
  fun x hx => h.zConnected_le
    ((zConnected_zIdentityComponent H).subgroupOf (Groups.zIdentityComponent_le H))
    (show (⟨x, Groups.zIdentityComponent_le H hx⟩ : H) ∈ _ from hx)
theorem ZClosed.zIdentityComponent_le (hG : ZClosed (G : Set X))
    (hf : G.relIndex H ≠ 0) :
    Groups.zIdentityComponent H ≤ G := by
  have : (G.subgroupOf H).FiniteIndex := Subgroup.finiteIndex_iff.mpr hf
  exact (hG.subgroupOf H).zOpen_of_finiteIndex.zIdentityComponent_le
end
section
variable [RegularMul X] [RegularInv X] [ZFiniteType X]
theorem ZIsComponent.eq_zIdentityComponent (hs : ZIsComponent s (G : Set X)) (h1 : 1 ∈ s) :
    s = (zIdentityComponent G : Set X) := by
  obtain ⟨H, rfl⟩ := subgroup_of_maximal h1 hs.subset (fun _ ht => hs.maximal ht)
    (fun hf => (hs.irreducible.prod hs.irreducible).image hf)
  apply Subset.antisymm (hs.irreducible.zConnected.subset_zIdentityComponent hs.subset h1)
  obtain ⟨u, hu, ⟨x, hxG, hxu⟩, h⟩ := hs.exists_open
  have : ZOpen (H.subgroupOf G : Set G) :=
    (hu.preimage (regular_subgroup_subtype G)).zOpen_subgroup ⟨⟨x, hxG⟩, hxu⟩
      (fun y hy => h ⟨y.prop, hy⟩)
  exact this.zIdentityComponent_le
theorem zIsComponent_zIdentityComponent (G : Subgroup X) :
    ZIsComponent (zIdentityComponent G : Set X) (G : Set X) := by
  obtain ⟨s, hs, h⟩ := zIrreducible_singleton.exists_component
    (singleton_subset_iff.mpr (show 1 ∈ (G : Set X) from G.one_mem))
  rwa [← hs.eq_zIdentityComponent (singleton_subset_iff.mp h)]
theorem zIrreducible_zIdentityComponent (G : Subgroup X) :
    ZIrreducible (zIdentityComponent G : Set X) :=
  (zIsComponent_zIdentityComponent G).irreducible
theorem ZConnected.zIrreducible_subgroup (hG : ZConnected (G : Set X)) :
    ZIrreducible (G : Set X) := by
  rw [← hG.zIdentityComponent_eq]
  exact zIrreducible_zIdentityComponent G
theorem ZConnected.zIrreducible_univ (h : ZConnected (univ : Set X)) :
    ZIrreducible (univ : Set X) :=
  ZConnected.zIrreducible_subgroup (G := ⊤) h
theorem zIrreducible_subgroup_iff :
    ZIrreducible (G : Set X) ↔ ZConnected (G : Set X) :=
  ⟨ZIrreducible.zConnected, ZConnected.zIrreducible_subgroup⟩
theorem zOpen_zIdentityComponent_top :
    ZOpen (zIdentityComponent (⊤ : Subgroup X) : Set X) := by
  obtain ⟨u, hu, hn, h⟩ := (zIsComponent_zIdentityComponent (⊤ : Subgroup X)).exists_open
  rw [Subgroup.coe_top, univ_inter] at hn h
  exact hu.zOpen_subgroup hn h
theorem zOpen_zIdentityComponent (G : Subgroup X) :
    ZOpen ((zIdentityComponent G).subgroupOf G : Set G) := by
  rw [← zIdentityComponent_top]
  exact zOpen_zIdentityComponent_top
theorem zIdentityComponent_relIndex_ne_zero (G : Subgroup X) :
    (zIdentityComponent G).relIndex G ≠ 0 :=
  Subgroup.finiteIndex_iff.mp (zOpen_zIdentityComponent G).finiteIndex
theorem zOpen_subgroupOf_iff :
    ZOpen (G.subgroupOf H : Set H) ↔ zIdentityComponent H ≤ G :=
  ⟨ZOpen.zIdentityComponent_le,
    fun h => (zOpen_zIdentityComponent H).subgroup_mono (Subgroup.comap_mono h)⟩
theorem ZClosed.relIndex_ne_zero_iff (hG : ZClosed (G : Set X)) :
    G.relIndex H ≠ 0 ↔ Groups.zIdentityComponent H ≤ G :=
  ⟨hG.zIdentityComponent_le,
    fun h => Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩
end
section
variable [RegularMul X] [RegularInv X]
open scoped Pointwise
omit [RegularInv X] in
theorem ZConnected.subset_smul_zIdentityComponent (hs : ZConnected s) (h : s ⊆ G)
    {x : X} (hx : x ∈ s) :
    s ⊆ x • (zIdentityComponent G : Set X) := by
  have h' := (hs.image ((regular_const (y := x⁻¹)).mul regular_id')).subset_zIdentityComponent
    (G := G) (image_subset_iff.mpr (fun _ hy => G.mul_mem (G.inv_mem (h hx)) (h hy)))
    ⟨x, hx, inv_mul_cancel x⟩
  exact fun y hy => ⟨_, h' (mem_image_of_mem _ hy), mul_inv_cancel_left x y⟩
theorem smul_zIdentityComponent_eq {x : X} (hx : x ∈ G) :
    x • (zIdentityComponent G : Set X) = connectedComponentIn (G : Set X) x := by
  have hc : ZConnected (connectedComponentIn (G : Set X) x) :=
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  apply Subset.antisymm _
    (hc.subset_smul_zIdentityComponent (connectedComponentIn_subset ..) (mem_connectedComponentIn hx))
  exact ((zConnected_zIdentityComponent G).image ((regular_const (y := x)).mul regular_id')).2.subset_connectedComponentIn
    ⟨1, (zIdentityComponent G).one_mem, mul_one x⟩
    (image_subset_iff.mpr (fun _ hy => G.mul_mem hx (zIdentityComponent_le G hy)))
variable [ZFiniteType X]
theorem zIsComponent_smul_zIdentityComponent {x : X} (hx : x ∈ G) :
    ZIsComponent (x • (zIdentityComponent G : Set X)) (G : Set X) where
  irreducible := (zIrreducible_zIdentityComponent G).image ((regular_const (y := x)).mul regular_id')
  subset := by rw [smul_zIdentityComponent_eq hx]; exact connectedComponentIn_subset ..
  maximal _ hu hus h := hu.zConnected.subset_smul_zIdentityComponent hus
    (h ⟨1, (zIdentityComponent G).one_mem, mul_one x⟩)
theorem ZIsComponent.eq_smul_zIdentityComponent (hs : ZIsComponent s (G : Set X))
    {x : X} (hx : x ∈ s) :
    s = x • (zIdentityComponent G : Set X) :=
  let ht := zIsComponent_smul_zIdentityComponent (hs.subset hx)
  hs.eq ht.irreducible ht.subset
    (hs.irreducible.zConnected.subset_smul_zIdentityComponent hs.subset hx)
end
section
omit [Preaffine X]
public def subgroupCenter (G : Subgroup X) : Subgroup X :=
  G ⊓ Subgroup.centralizer (G : Set X)
theorem subgroupCenter_le (G : Subgroup X) : subgroupCenter G ≤ G :=
  inf_le_left
theorem subgroupCenter_le_centralizer (G : Subgroup X) :
    subgroupCenter G ≤ Subgroup.centralizer (G : Set X) :=
  inf_le_right
theorem mem_subgroupCenter {x : X} :
    x ∈ subgroupCenter G ↔ x ∈ G ∧ ∀ g ∈ G, g * x = x * g :=
  .rfl
@[simp] theorem subgroupCenter_subgroupOf (G : Subgroup X) :
    (subgroupCenter G).subgroupOf G = Subgroup.center G := by
  ext x
  rw [Subgroup.mem_center_iff, Subgroup.mem_subgroupOf, mem_subgroupCenter]
  exact ⟨fun h y => Subtype.ext (h.2 y y.prop),
    fun h => ⟨x.prop, fun y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩⟩
theorem map_subtype_center (G : Subgroup X) :
    (Subgroup.center G).map G.subtype = subgroupCenter G := by
  rw [← subgroupCenter_subgroupOf, Subgroup.map_subgroupOf_eq_of_le (subgroupCenter_le G)]
theorem le_normalizer_subgroupCenter (G : Subgroup X) :
    G ≤ Subgroup.normalizer (subgroupCenter G : Set X) := by
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (subgroupCenter_le G),
    subgroupCenter_subgroupOf]
  infer_instance
end
section
variable [RegularMul X] [ZSeparated X]
theorem zClosed_centralizer (s : Set X) :
    ZClosed (Subgroup.centralizer s : Set X) :=
  zClosed_setOf_forall (p := fun x y => y ∈ s → y * x = x * y)
    fun _ => zClosed_setOf_forall fun _ =>
      (regular_const.mul regular_id').zClosed_eq (regular_id'.mul regular_const)
theorem ZClosed.subgroupCenter (hG : ZClosed (G : Set X)) :
    ZClosed (subgroupCenter G : Set X) :=
  hG.inf (zClosed_centralizer _)
@[simp] theorem centralizer_zClosure (s : Set X) :
    Subgroup.centralizer (zClosure s) = Subgroup.centralizer s := by
  apply le_antisymm (Subgroup.centralizer_le subset_zClosure)
  intro x hx
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  exact fun _ hy =>
    (regular_id'.mul regular_const).eqOn_zClosure (regular_const.mul regular_id')
      (fun _ hz => hx _ hz) hy
@[simp] theorem centralizer_zSubgroupClosure (s : Set X) :
    Subgroup.centralizer (zSubgroupClosure s : Set X) = Subgroup.centralizer s := by
  apply le_antisymm (Subgroup.centralizer_le (subset_zSubgroupClosure s))
  rw [Subgroup.le_centralizer_iff, zSubgroupClosure_le_iff (zClosed_centralizer _)]
  exact fun _ hx _ hy => (hy _ hx).symm
end
theorem regular_mulAut_conj [RegularMul X] (x : X) :
    Regular (MulAut.conj x) :=
  (regular_const.mul regular_id').mul regular_const
section
variable [RegularMul X] [RegularInv X]
theorem ZClosed.normalizer (hs : ZClosed s) :
    ZClosed (Subgroup.normalizer s : Set X) := by
  let t := {x : X | ∀ y ∈ s, x * y * x⁻¹ ∈ s}
  have ht : ZClosed t := zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
    hs.preimage ((regular_id'.mul regular_const).mul regular_inv)
  have e : (Subgroup.normalizer s : Set X) = t ∩ (fun x => x⁻¹) ⁻¹' t := by
    ext x
    constructor
    · intro hx
      exact ⟨fun y hy => (hx y).mp hy, fun y hy => ((Subgroup.normalizer s).inv_mem hx y).mp hy⟩
    · exact fun hx y => ⟨hx.1 y, fun hy => by simpa [mul_assoc] using hx.2 _ hy⟩
  rw [e]
  exact ht.inter (ht.preimage regular_inv)
theorem normalizer_le_normalizer_zIdentityComponent (G : Subgroup X) :
    Subgroup.normalizer (G : Set X) ≤ Subgroup.normalizer (zIdentityComponent G : Set X) := by
  rw [Subgroup.le_normalizer_iff]
  intro x hx y hy
  have h := (regular_mulAut_conj x).mulEquiv_toMonoidHom.map_zIdentityComponent_le G
  rw [Subgroup.mem_normalizer_iff_map_conj_eq.mp hx] at h
  exact h ⟨y, hy, rfl⟩
theorem le_normalizer_zIdentityComponent (G : Subgroup X) :
    G ≤ Subgroup.normalizer (zIdentityComponent G : Set X) :=
  Subgroup.le_normalizer.trans (normalizer_le_normalizer_zIdentityComponent G)
public instance normal_zIdentityComponent_subgroupOf (G : Subgroup X) :
    ((zIdentityComponent G).subgroupOf G).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (zIdentityComponent_le G)).mpr
    (le_normalizer_zIdentityComponent G)
omit [RegularInv X] in
theorem normalizer_le_normalizer_zSubgroupClosure (s : Set X) :
    Subgroup.normalizer s ≤ Subgroup.normalizer (zSubgroupClosure s : Set X) :=
  Subgroup.le_normalizer_iff.mpr fun x hx _ hy =>
    (regular_mulAut_conj x).mulEquiv_toMonoidHom.mapsTo_zSubgroupClosure
      (fun _ hz => (hx _).mp hz) hy
theorem zSubgroupClosure_le_normalizer {t : Set X} (h : s ⊆ Subgroup.normalizer t) :
    zSubgroupClosure s ≤ Subgroup.normalizer (zSubgroupClosure t : Set X) :=
  zSubgroupClosure_minimal (h.trans (normalizer_le_normalizer_zSubgroupClosure t))
    (zClosed_zSubgroupClosure t).normalizer
end
section
variable [RegularMul X] [RegularInv X] [ZFiniteType X]
theorem zIdentityComponent_of_dense (h : G ≤ H) (hd : (H : Set X) ⊆ zClosure (G : Set X)) :
    zIdentityComponent G = zIdentityComponent H ⊓ G ∧
      (zIdentityComponent H : Set X) ⊆ zClosure (zIdentityComponent G : Set X) := by
  obtain ⟨u, hu, he⟩ := zInducing_subtype_val.zOpen_iff.mp (zOpen_zIdentityComponent H)
  have e (x : X) (hx : x ∈ H) : x ∈ u ↔ x ∈ zIdentityComponent H :=
    Set.ext_iff.mp he ⟨x, hx⟩
  have hd' : (zIdentityComponent H : Set X) ⊆ zClosure ((zIdentityComponent H ⊓ G : Subgroup X) : Set X) := by
    intro x hx
    have hx' := zIdentityComponent_le H hx
    exact zClosure_mono (t := ((zIdentityComponent H ⊓ G : Subgroup X) : Set X))
      (fun y (hy : y ∈ u ∩ (G : Set X)) => ⟨(e y (h hy.2)).mp hy.1, hy.2⟩)
      (hu.inter_zClosure ⟨(e x hx').mpr hx, hd hx'⟩)
  have he' : zIdentityComponent G = zIdentityComponent H ⊓ G := by
    refine le_antisymm (le_inf (zIdentityComponent_mono h) (zIdentityComponent_le G))
      (ZConnected.le_zIdentityComponent (ZIrreducible.zConnected ?_) inf_le_right)
    rw [← zIrreducible_zClosure_iff,
      Subset.antisymm (zClosure_mono (fun _ hx => hx.1)) (zClosure_minimal hd' zClosed_zClosure)]
    exact (zIrreducible_zIdentityComponent H).zClosure
  exact ⟨he', he'.symm ▸ hd'⟩
theorem zIdentityComponent_zSubgroupClosure (G : Subgroup X) :
    zIdentityComponent (zSubgroupClosure (G : Set X)) = zSubgroupClosure (zIdentityComponent G : Set X) :=
  le_antisymm
    ((zIdentityComponent_of_dense (subset_zSubgroupClosure _) (subset_of_eq (coe_zSubgroupClosure G))).2.trans
      (zClosure_subset_zSubgroupClosure _))
    (zSubgroupClosure_minimal (zIdentityComponent_mono (subset_zSubgroupClosure _))
      (zClosed_zSubgroupClosure _).zIdentityComponent)
theorem zIdentityComponent_zSubgroupClosure_mono (hf : G.relIndex H ≠ 0) :
    zIdentityComponent (zSubgroupClosure (H : Set X)) ≤
      zIdentityComponent (zSubgroupClosure (G : Set X)) := by
  apply (zConnected_zIdentityComponent _).le_zIdentityComponent
  rw [zIdentityComponent_zSubgroupClosure]
  apply (zSubgroupClosure_le_iff (zClosed_zSubgroupClosure _)).mpr
  exact (zClosed_zSubgroupClosure _).zIdentityComponent_le
    (ne_zero_of_dvd_ne_zero hf (Subgroup.relIndex_dvd_of_le_left H (subset_zSubgroupClosure _)))
theorem zIdentityComponent_zSubgroupClosure_eq (h : G ≤ H) (hf : G.relIndex H ≠ 0) :
    zIdentityComponent (zSubgroupClosure (G : Set X)) =
      zIdentityComponent (zSubgroupClosure (H : Set X)) :=
  le_antisymm (zIdentityComponent_mono (zSubgroupClosure_mono h))
    (zIdentityComponent_zSubgroupClosure_mono hf)
end
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
variable {X Y : Type} [Preaffine X] [Preaffine Y]
public structure PrincipalChart (f : X → Y) (d : Y → ℂ) : Prop where
  regular_d : Regular d
  inducing : ZInducing (fun x => (f x, (d (f x))⁻¹))
  range : Set.range f = {y | d y ≠ 0}
  injective : Function.Injective f
namespace PrincipalChart
variable {f : X → Y} {d : Y → ℂ}
theorem regular (h : PrincipalChart f d) : Regular f := h.inducing.regular.fst
theorem regular_inv (h : PrincipalChart f d) :
    Regular (fun x => (d (f x))⁻¹) :=
  h.inducing.regular.snd
theorem ne_zero (h : PrincipalChart f d) (x : X) : d (f x) ≠ 0 :=
  show f x ∈ {y | d y ≠ 0} by rw [← h.range]; exact mem_range_self x
theorem coords_le (h : PrincipalChart f d) {A : Subalgebra ℂ (X → ℂ)}
    (h₁ : ∀ g ∈ coords Y, g ∘ f ∈ A)
    (h₂ : (fun x => (d (f x))⁻¹) ∈ A) :
    coords X ≤ A := by
  rw [h.inducing]
  refine Subalgebra.map_le.mpr (sup_le (Subalgebra.map_le.mpr fun _ hg => h₁ _ hg) ?_)
  refine Subalgebra.map_le.mpr (Algebra.adjoin_le ?_)
  rintro _ rfl
  exact h₂
theorem exists_mul_pow (h : PrincipalChart f d) {g : X → ℂ} (hg : Regular g) :
    ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x) := by
  let A : Subalgebra ℂ (X → ℂ) :=
    { carrier := {g | ∃ (p : Y → ℂ) (n : ℕ), Regular p ∧ ∀ x, g x * d (f x) ^ n = p (f x)}
      algebraMap_mem' := fun c => ⟨_, 0, regular_const (y := c), by intro x; rw [pow_zero, mul_one]; rfl⟩
      add_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, (hp.mul (h.regular_d.pow m)).add (hq.mul (h.regular_d.pow n)), ?_⟩
        intro x
        rw [Pi.add_apply, ← he, ← he', pow_add]
        ring
      mul_mem' := by
        rintro a b ⟨p, n, hp, he⟩ ⟨q, m, hq, he'⟩
        refine ⟨_, n+m, hp.mul hq, ?_⟩
        intro x
        rw [Pi.mul_apply, ← he, ← he', pow_add]
        ring }
  refine h.coords_le (A := A) ?_ ?_ hg.mem_coords
  · exact fun a ha => ⟨a, 0, regular_iff.mpr ha, by simp⟩
  · exact ⟨_, 1, regular_const (y := 1), fun x => by rw [pow_one, inv_mul_cancel₀ (h.ne_zero x)]⟩
section
open Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_03e7_zariski_1 : (X : Type) → [OAI361461.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI361461.Groups.zariski
theorem isOpenEmbedding (h : PrincipalChart f d) : IsOpenEmbedding f := by
  have hi : IsInducing f := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp h.regular.continuous)
      (le_generateFrom ?_)⟩
    rintro _ ⟨g, rfl⟩
    obtain ⟨p, n, hp, he⟩ := h.exists_mul_pow (regular_coord g)
    refine ⟨_, hp.zOpen_ne_zero, Set.ext fun x => ?_⟩
    change p (f x) ≠ 0 ↔ _
    rw [← he, mul_ne_zero_iff, and_iff_left (pow_ne_zero _ (h.ne_zero x))]
    rfl
  refine ⟨⟨hi, h.injective⟩, ?_⟩
  rw [h.range]
  exact h.regular_d.zOpen_ne_zero
theorem zIrreducible_univ [Nonempty X] (h : PrincipalChart f d)
    (hi : ZIrreducible (univ : Set Y)) : ZIrreducible (univ : Set X) :=
  hi.isIrreducible.preimage h.isOpenEmbedding (by rw [univ_inter]; exact range_nonempty f)
theorem zClosure_eq (h : PrincipalChart f d) (s : Set X) :
    zClosure s = f ⁻¹' zClosure (f '' s) :=
  h.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _
end
end PrincipalChart
public def rabinowitsch (d : Y → ℂ) : Set (Y × ℂ) := {p | d p.1 * p.2 = 1}
theorem Regular.zClosed_rabinowitsch {d : Y → ℂ} (hd : Regular d) :
    ZClosed (rabinowitsch d) :=
  ((hd.comp regular_fst).mul regular_snd).zClosed_eq regular_const
theorem Regular.principalChart {d : Y → ℂ} (hd : Regular d) :
    PrincipalChart (fun x : rabinowitsch d => x.val.1) d := by
  have h (x : rabinowitsch d) : (d x.val.1)⁻¹ = x.val.2 :=
    inv_eq_of_mul_eq_one_right x.prop
  refine ⟨hd, ?_, Set.ext fun y => ?_, ?_⟩
  · simp_rw [h]
    exact zInducing_subtype_val
  · constructor
    · rintro ⟨x, rfl⟩
      exact left_ne_zero_of_mul (ne_zero_of_eq_one x.prop)
    · exact fun hy => ⟨⟨(y, (d y)⁻¹), mul_inv_cancel₀ hy⟩, rfl⟩
  · exact fun x y e => Subtype.ext (Prod.ext e (by rw [← h, ← h, e]))
theorem PrincipalChart.range_pair {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) :
    Set.range (fun x => (f x, (d (f x))⁻¹)) = rabinowitsch d := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact mul_inv_cancel₀ (h.ne_zero x)
  · rcases p with ⟨y, z⟩
    intro hp
    obtain ⟨x, rfl⟩ : y ∈ Set.range f := by
      rw [h.range]
      exact left_ne_zero_of_mul (ne_zero_of_eq_one hp)
    exact ⟨x, Prod.ext rfl (inv_eq_of_mul_eq_one_right hp)⟩
theorem PrincipalChart.affine [Affine Y] {d : Y → ℂ} {f : X → Y}
    (h : PrincipalChart f d) : Affine X :=
  h.inducing.affine (fun _ _ e => h.injective (congrArg Prod.fst e))
    (by rw [h.range_pair]; exact h.regular_d.zClosed_rabinowitsch)
theorem principalChart_units : PrincipalChart (Units.val : ℂˣ → ℂ) id := by
  refine ⟨regular_id, ?_, Set.ext fun x => isUnit_iff_ne_zero, Units.val_injective⟩
  simpa only [id_eq, Units.val_inv_eq_inv_val] using (zInducing_units (Y := ℂ))
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
theorem regular_inv_det_gl : Regular (fun g : GL n ℂ => g.val.det⁻¹) := by
  simpa only [id_eq, GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val] using
    (regular_id (X := GL n ℂ)).gl_det.inv.units_val
theorem principalChart_GL : PrincipalChart (Units.val : GL n ℂ → _) Matrix.det := by
  refine ⟨regular_id.matrix_det, ?_, Set.ext fun x =>
    (Matrix.isUnit_iff_isUnit_det x).trans isUnit_iff_ne_zero, Units.val_injective⟩
  refine zInducing_units.of_factors (regular_units_val.prodMk regular_inv_det_gl)
    (regular_fst.prodMk (regular_snd.smul regular_fst.matrix_adjugate)) ?_
  intro g
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
theorem zIrreducible_univ_units : ZIrreducible (univ : Set ℂˣ) :=
  principalChart_units.zIrreducible_univ zIrreducible_univ_complex
theorem zIrreducible_univ_GL : ZIrreducible (univ : Set (GL n ℂ)) :=
  principalChart_GL.zIrreducible_univ zIrreducible_univ_matrix
theorem zClosure_eq_univ_of_infinite {s : Set ℂ} (hs : s.Infinite) :
    zClosure s = univ := by
  refine eq_univ_of_forall fun x => mem_zClosure_iff_regular.mpr fun f hf h => ?_
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hf
  have hz := p.eq_zero_of_infinite_isRoot (hs.mono fun y hy => (hp y).trans (h y hy))
  rw [← hp, hz, Polynomial.eval_zero]
theorem zClosure_eq_univ_of_infinite_units {s : Set ℂˣ} (hs : s.Infinite) :
    zClosure s = univ := by
  rw [principalChart_units.zClosure_eq,
    zClosure_eq_univ_of_infinite (hs.image Units.val_injective.injOn), preimage_univ]
theorem Regular.exists_polynomial_units {f : ℂˣ → ℂ} (hf : Regular f) :
    ∃ (p : Polynomial ℂ) (n : ℕ), ∀ x : ℂˣ, f x * x.val ^ n = p.eval x.val := by
  obtain ⟨g, n, hg, h⟩ := principalChart_units.exists_mul_pow hf
  obtain ⟨p, hp⟩ := regular_complex_iff.mp hg
  exact ⟨p, n, fun x => (h x).trans (hp _).symm⟩
open LaurentPolynomial
public def laurentEval (x : ℂˣ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ where
  __ := eval₂ (.id _) x
  commutes' c := by
    rw [← C_eq_algebraMap]
    exact eval₂_C (.id _) _ _
@[simp] theorem laurentEval_C (x : ℂˣ) (c : ℂ) : laurentEval x (C c) = c :=
  eval₂_C _ _ _
@[simp] theorem laurentEval_T (x : ℂˣ) (k : ℤ) :
    laurentEval x (T k) = x.val ^ k :=
  (eval₂_T _ _ _).trans (Units.val_zpow_eq_zpow_val x k)
@[simp] theorem laurentEval_toLaurent (x : ℂˣ) (p : Polynomial ℂ) :
    laurentEval x (Polynomial.toLaurent p) = p.eval x.val :=
  eval₂_toLaurent _ _ _
theorem Regular.laurentEval {f : X → ℂˣ} (hf : Regular f)
    (p : LaurentPolynomial ℂ) :
    Regular (fun x => laurentEval (f x) p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T k c =>
    simp only [map_mul, laurentEval_C, laurentEval_T, ← Units.val_zpow_eq_zpow_val]
    exact regular_const.mul (hf.zpow k).units_val
theorem regular_units_complex_iff {f : ℂˣ → ℂ} :
    Regular f ↔ ∃ p : LaurentPolynomial ℂ, ∀ x, laurentEval x p = f x := by
  constructor
  · intro hf
    obtain ⟨p, n, hp⟩ := hf.exists_polynomial_units
    refine ⟨Polynomial.toLaurent p * T (-(n : ℤ)), fun x => ?_⟩
    rw [map_mul, laurentEval_toLaurent, laurentEval_T, ← hp, _root_.zpow_neg, zpow_natCast,
      mul_inv_cancel_right₀ (pow_ne_zero _ x.ne_zero)]
  · rintro ⟨p, h⟩
    exact (regular_id.laurentEval p).congr h
theorem infinite_complex_units : Infinite ℂˣ := by
  rw [← infinite_range_iff Units.val_injective, principalChart_units.range]
  exact (finite_singleton (0 : ℂ)).infinite_compl
theorem laurent_eq_zero_of_forall_eval {p : LaurentPolynomial ℂ}
    (hp : ∀ x, laurentEval x p = 0) : p = 0 := by
  obtain ⟨n, q, h⟩ := exists_T_pow p
  have hq : q = 0 := by
    apply q.eq_zero_of_infinite_isRoot
    have := infinite_complex_units
    refine (infinite_range_of_injective (f := Units.val) Units.val_injective).mono ?_
    rintro _ ⟨x, rfl⟩
    change q.eval x.val = 0
    rw [← laurentEval_toLaurent x, h, map_mul, hp, zero_mul]
  apply (isUnit_T (R := ℂ) n).mul_right_cancel
  rw [← h, hq, map_zero, zero_mul]
public def laurentEquivCoords : LaurentPolynomial ℂ ≃ₐ[ℂ] coords ℂˣ :=
  AlgEquiv.ofBijective
    ((AlgHom.pi laurentEval).codRestrict (coords ℂˣ) fun p =>
      (regular_id.laurentEval p).mem_coords)
    ⟨(injective_iff_map_eq_zero _).mpr fun _ h =>
      laurent_eq_zero_of_forall_eval (congrFun (congrArg Subtype.val h)),
      fun f => by
        obtain ⟨p, hp⟩ := regular_units_complex_iff.mp (regular_coord f)
        exact ⟨p, Subtype.ext (funext hp)⟩⟩
@[simp] theorem laurentEquivCoords_apply (p : LaurentPolynomial ℂ) (x : ℂˣ) :
    (laurentEquivCoords p).val x = laurentEval x p := rfl
@[simp] theorem laurentEval_equiv_symm (f : coords ℂˣ) (x : ℂˣ) :
    laurentEval x (laurentEquivCoords.symm f) = f.val x := by
  rw [← laurentEquivCoords_apply, AlgEquiv.apply_symm_apply]
theorem Regular.exists_const_mul_zpow {f : ℂˣ → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0) :
    ∃ (c : ℂ) (k : ℤ), ∀ x : ℂˣ, f x = c * x.val ^ k := by
  obtain ⟨p, n, hp⟩ := hf.exists_polynomial_units
  have hz (x : ℂˣ) : p.eval x.val ≠ 0 :=
    (hp x) ▸ mul_ne_zero (h x) (pow_ne_zero n x.ne_zero)
  have hmap : p.roots.map (fun a => Polynomial.X - Polynomial.C a) =
      p.roots.map (fun _ => Polynomial.X) := by
    refine Multiset.map_congr rfl fun a ha => ?_
    have : a = 0 := of_not_not fun hn =>
      hz (Units.mk0 a hn) (Polynomial.isRoot_of_mem_roots ha)
    rw [this, map_zero, sub_zero]
  have e := (IsAlgClosed.splits p).eq_prod_roots
  rw [hmap, Multiset.map_const', Multiset.prod_replicate] at e
  refine ⟨p.leadingCoeff, (p.roots.card : ℤ) - n, fun x => ?_⟩
  rw [zpow_sub₀ x.ne_zero, zpow_natCast, zpow_natCast, ← mul_div_assoc,
    eq_div_iff (pow_ne_zero _ x.ne_zero), hp]
  exact (congrArg (Polynomial.eval x.val) e).trans (by simp)
theorem Regular.exists_zpow {f : ℂˣ → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0)
    (h1 : f 1 = 1) :
    ∃ k : ℤ, ∀ x : ℂˣ, f x = x.val ^ k := by
  obtain ⟨c, k, e⟩ := hf.exists_const_mul_zpow h
  have : c = 1 := by simpa [h1] using (e 1).symm
  exact ⟨k, fun x => by rw [e, this, one_mul]⟩
theorem Regular.exists_zpow_units {f : ℂˣ → ℂˣ} (hf : Regular f) (h1 : f 1 = 1) :
    ∃ k : ℤ, ∀ x, f x = x ^ k := by
  obtain ⟨k, hk⟩ := hf.units_val.exists_zpow (fun x => (f x).ne_zero) (by simp [h1])
  exact ⟨k, fun x => Units.ext ((hk x).trans (Units.val_zpow_eq_zpow_val _ _).symm)⟩
public def Regular.pullAlgebra {f : X → Y} (hf : Regular f) :
    Algebra (coords Y) (coords X) :=
  hf.pull.toRingHom.toAlgebra
theorem Regular.pullAlgebra_tower {f : X → Y} (hf : Regular f) :
    letI := hf.pullAlgebra; IsScalarTower ℂ (coords Y) (coords X) := by
  let := hf.pullAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c => (hf.pull.commutes c).symm
namespace PrincipalChart
variable {f : X → Y} {d : Y → ℂ}
theorem isUnit_pull (h : PrincipalChart f d) :
    IsUnit (h.regular.pull h.regular_d.coord) :=
  IsUnit.of_mul_eq_one h.regular_inv.coord
    (Subtype.ext (funext fun x => mul_inv_cancel₀ (h.ne_zero x)))
theorem isLocalization (h : PrincipalChart f d) :
    letI := h.regular.pullAlgebra; IsLocalization.Away h.regular_d.coord (coords X) := by
  let := h.regular.pullAlgebra
  refine IsLocalization.Away.mk _ h.isUnit_pull (fun g => ?_) ?_
  · obtain ⟨p, n, hp, he⟩ := h.exists_mul_pow (regular_coord g)
    exact ⟨n, hp.coord, Subtype.ext (funext he)⟩
  · intro a b he
    refine ⟨1, ?_⟩
    rw [pow_one]
    refine Subtype.ext (funext fun y => ?_)
    change d y * a.val y = d y * b.val y
    by_cases hy : d y = 0
    · simp only [hy, zero_mul]
    · obtain ⟨x, rfl⟩ : y ∈ Set.range f := by rwa [h.range]
      exact congrArg (_ * ·) (congrFun (congrArg Subtype.val he) x)
variable {A : Type*} [CommSemiring A] [Algebra ℂ A]
theorem algHom_ext (h : PrincipalChart f d) {φ ψ : coords X →ₐ[ℂ] A}
    (he : φ.comp h.regular.pull = ψ.comp h.regular.pull) : φ = ψ := by
  let := h.regular.pullAlgebra
  have := h.regular.pullAlgebra_tower
  have := h.isLocalization
  exact IsLocalization.algHom_ext (Submonoid.powers h.regular_d.coord) he
theorem exists_algHom (h : PrincipalChart f d) {φ : coords Y →ₐ[ℂ] A}
    (hu : IsUnit (φ h.regular_d.coord)) :
    ∃ ψ : coords X →ₐ[ℂ] A, ψ.comp h.regular.pull = φ := by
  let := h.regular.pullAlgebra
  have := h.regular.pullAlgebra_tower
  have := h.isLocalization
  have H : ∀ y : Submonoid.powers h.regular_d.coord, IsUnit (φ y.val) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (φ (_ ^ n))
    rw [map_pow]
    exact hu.pow _
  refine ⟨IsLocalization.liftAlgHom H, AlgHom.ext fun x => ?_⟩
  change IsLocalization.liftAlgHom H (algebraMap _ (coords X) x) = φ x
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl
end PrincipalChart
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Groups
open Set
section
variable (k K : Type*) [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
theorem exists_algHom_ker {m : Ideal A} (hm : m.IsMaximal) :
    ∃ φ : A →ₐ[k] K, RingHom.ker φ = m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let i : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨i.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun x => ?_⟩
  exact (map_eq_zero_iff _ i.injective).trans Ideal.Quotient.eq_zero_iff_mem
theorem mem_radical_iff_forall_algHom {I : Ideal A} {a : A} :
    a ∈ I.radical ↔ ∀ φ : A →ₐ[k] K, I ≤ RingHom.ker φ → φ a = 0 := by
  constructor
  · intro ha φ hφ
    change a ∈ RingHom.ker φ
    rw [← (RingHom.ker_isPrime φ).radical]
    exact Ideal.radical_mono hφ ha
  · intro h
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hle, hm⟩
    obtain ⟨φ, rfl⟩ := exists_algHom_ker k K hm
    exact h φ hle
theorem eq_zero_of_forall_algHom [IsReduced A] {a : A}
    (h : ∀ φ : A →ₐ[k] K, φ a = 0) : a = 0 := by
  have ha : a ∈ (⊥ : Ideal A).radical :=
    (mem_radical_iff_forall_algHom k K).mpr fun φ _ => h φ
  rw [Ideal.isRadical_bot.radical] at ha
  exact ha
end
variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X}
variable {I J : Ideal (coords X)}
theorem isMaximal_ker_point (x : X) : (RingHom.ker (point x)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, (point x).commutes c⟩
theorem injective_ker_point [ZSeparated X] :
    Function.Injective (fun x : X => RingHom.ker (point x)) := by
  intro x y h
  change RingHom.ker (point x) = RingHom.ker (point y) at h
  rw [← vanishingIdeal_singleton, ← vanishingIdeal_singleton] at h
  have he := congrArg zeroLocus h
  rw [zeroLocus_vanishingIdeal, zeroLocus_vanishingIdeal, zClosed_singleton.zClosure_eq,
    zClosed_singleton.zClosure_eq, singleton_eq_singleton_iff] at he
  exact he
section
variable [Affine X]
theorem isMaximal_iff_ker_point :
    I.IsMaximal ↔ ∃ x : X, RingHom.ker (point x) = I := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_algHom_ker ℂ ℂ h
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, hφ⟩
  · rintro ⟨x, rfl⟩
    exact isMaximal_ker_point x
theorem vanishingIdeal_zeroLocus (I : Ideal (coords X)) :
    vanishingIdeal (zeroLocus I) = I.radical := by
  ext
  rw [mem_vanishingIdeal, mem_radical_iff_forall_algHom ℂ ℂ, point_surjective.forall]
  rfl
@[simp] theorem zeroLocus_eq_empty : zeroLocus I = ∅ ↔ I = ⊤ := by
  rw [← vanishingIdeal_eq_top_iff, vanishingIdeal_zeroLocus, Ideal.radical_eq_top]
theorem zIrreducible_zeroLocus_iff :
    ZIrreducible (zeroLocus I) ↔ I.radical.IsPrime := by
  rw [zIrreducible_iff_isPrime, vanishingIdeal_zeroLocus]
theorem zIrreducible_zeroLocus (hI : I.IsPrime) : ZIrreducible (zeroLocus I) := by
  rwa [zIrreducible_zeroLocus_iff, hI.radical]
theorem zeroLocus_subset_iff : zeroLocus I ⊆ zeroLocus J ↔ J ≤ I.radical := by
  rw [← le_vanishingIdeal_iff, vanishingIdeal_zeroLocus]
theorem ideal_eq_top_of_no_common_zero (h : ∀ x, ∃ f ∈ I, f.val x ≠ 0) :
    I = ⊤ := by
  apply zeroLocus_eq_empty.mp
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨f, hf, hf'⟩ := h x
  exact hf' (hx f hf)
theorem span_eq_top_iff {S : Set (coords X)} :
    Ideal.span S = ⊤ ↔ ∀ x, ∃ f ∈ S, f.val x ≠ 0 := by
  rw [← zeroLocus_eq_empty, zeroLocus_span, eq_empty_iff_forall_notMem]
  simp
theorem isUnit_coord_iff {f : coords X} : IsUnit f ↔ ∀ x, f.val x ≠ 0 := by
  rw [← Ideal.span_singleton_eq_top, span_eq_top_iff]
  simp
theorem Regular.inv_of_ne_zero {f : X → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0) :
    Regular (fun x => (f x)⁻¹) := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp (isUnit_coord_iff (f := hf.coord) |>.mpr h)
  exact (regular_coord g).congr fun x =>
    (inv_eq_of_mul_eq_one_right (congrFun (congrArg Subtype.val hg) x)).symm
theorem PrincipalChart.regular_iff {Z : Type} [Preaffine Z] {f : Y → Z} {d : Z → ℂ}
    (hf : PrincipalChart f d) {g : X → Y} :
    Regular g ↔ Regular (f ∘ g) :=
  ⟨fun h => hf.regular.comp h,
    fun h => hf.inducing.regular_iff.mpr (h.prodMk
      ((hf.regular_d.comp h).inv_of_ne_zero fun x => hf.ne_zero (g x)))⟩
theorem regular_units_complex_iff_val {f : X → ℂˣ} :
    Regular f ↔ Regular (fun x => (f x : ℂ)) :=
  principalChart_units.regular_iff
open Matrix in
theorem regular_GL_iff_val {n : Type} [Fintype n] [DecidableEq n] {f : X → GL n ℂ} :
    Regular f ↔ Regular (fun x => (f x).val) :=
  principalChart_GL.regular_iff
theorem regular_of_denominators {f : X → ℂ}
    (h : ∀ x, ∃ d : X → ℂ, Regular d ∧ d x ≠ 0 ∧ Regular (fun y => f y * d y)) :
    Regular f := by
  let I : Ideal (coords X) :=
    { carrier := {d | Regular (fun y => f y * d.val y)}
      zero_mem' := by
        change Regular (fun y => f y * 0)
        simp only [mul_zero]
        exact regular_const
      add_mem' := fun {a b} (ha : Regular _) (hb : Regular _) =>
        (ha.add hb).congr fun _ => (mul_add ..).symm
      smul_mem' := fun a b (hb : Regular _) =>
        ((regular_coord a).mul hb).congr fun y => mul_left_comm (a.val y) _ _ }
  have hI : I = ⊤ := by
    apply ideal_eq_top_of_no_common_zero
    intro x
    obtain ⟨d, hd, hn, hr⟩ := h x
    exact ⟨hd.coord, hr, hn⟩
  have h1 : 1 ∈ I := by rw [hI]; trivial
  change Regular (fun y => f y * 1) at h1
  simpa only [mul_one] using h1
theorem regular_of_local_fraction {f : X → ℂ}
    (h : ∀ x, ∃ p q : X → ℂ, Regular p ∧ Regular q ∧ q x ≠ 0 ∧
      ∃ u, ZOpen u ∧ x ∈ u ∧ ∀ y ∈ u, f y * q y = p y) :
    Regular f := by
  apply regular_of_denominators
  intro x
  obtain ⟨p, q, hp, hq, hn, u, hu, hx, h⟩ := h x
  obtain ⟨d, hd, hd'⟩ := hu.exists_coord hx
  refine ⟨_, hq.mul (regular_coord d), mul_ne_zero hn hd,
    (hp.mul (regular_coord d)).congr fun y => ?_⟩
  by_cases hy : d.val y = 0
  · simp only [hy, mul_zero]
  · rw [← mul_assoc, h y (hd' hy)]
theorem regular_of_local {f : X → Y}
    (h : ∀ x, ∃ u : Set X, ZOpen u ∧ x ∈ u ∧ Regular (u.domRestrict f)) :
    Regular f := by
  intro g hg
  apply regular_iff.mp
  apply regular_of_local_fraction
  intro x
  obtain ⟨u, hu, hx, hr⟩ := h x
  obtain ⟨p, hp, he⟩ := regular_on_iff.mp ((regular_iff.mpr hg).comp hr)
  exact ⟨p, fun _ => 1, hp, regular_const, one_ne_zero, u, hu, hx,
    fun y hy => (mul_one _).trans (he ⟨y, hy⟩).symm⟩
theorem regular_of_principal {f : X → Y}
    (h : ∀ x, ∃ d : X → ℂ, Regular d ∧ d x ≠ 0 ∧
      Regular (fun p : rabinowitsch d => f p.val.1)) :
    Regular f := by
  intro g hg
  apply regular_iff.mp
  apply regular_of_local_fraction
  intro x
  obtain ⟨d, hd, hx, hr⟩ := h x
  obtain ⟨p, n, hp, he⟩ := hd.principalChart.exists_mul_pow
    ((regular_iff.mpr hg).comp hr)
  exact ⟨p, _, hp, hd.pow n, pow_ne_zero n hx, _, hd.zOpen_ne_zero, hx,
    fun y hy => he ⟨(y, _), mul_inv_cancel₀ hy⟩⟩
theorem Regular.piecewise [DecidablePred (· ∈ s)] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : ZOpen s) (h' : ZClosed s) :
    Regular (s.piecewise f g) := by
  apply regular_of_local
  intro x
  by_cases hx : x ∈ s
  · exact ⟨s, h, hx, (hf.restrict s).congr fun y => (piecewise_eq_of_mem _ _ _ y.prop).symm⟩
  · exact ⟨_, h'.compl, hx,
      (hg.restrict sᶜ).congr fun y => (piecewise_eq_of_notMem _ _ _ y.prop).symm⟩
theorem ZClosed.exists_regular_separating (hs : ZClosed s) (ht : ZClosed t)
    (h : Disjoint s t) :
    ∃ f : X → ℂ, Regular f ∧ (∀ x ∈ s, f x = 0) ∧ ∀ x ∈ t, f x = 1 := by
  have hI : vanishingIdeal s ⊔ vanishingIdeal t = ⊤ := by
    rw [← zeroLocus_eq_empty, zeroLocus_sup, zeroLocus_vanishingIdeal,
      zeroLocus_vanishingIdeal, hs.zClosure_eq, ht.zClosure_eq]
    exact h.inter_eq
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hI)
  refine ⟨_, regular_coord a, mem_vanishingIdeal.mp ha, fun x hx => ?_⟩
  have ex : a.val x + b.val x = 1 := congrFun (congrArg Subtype.val e) x
  rwa [mem_vanishingIdeal.mp hb x hx, add_zero] at ex
end
open Topology TopologicalSpace
noncomputable local instance (priority := high) _lhinst_e14b_zariski_1 : (X : Type) → [OAI361461.Groups.Preaffine X] → TopologicalSpace.{0} X := @_root_.OAI361461.Groups.zariski
public def toSpec (x : X) : PrimeSpectrum (coords X) :=
  ⟨RingHom.ker (point x), (isMaximal_ker_point x).isPrime⟩
@[simp] theorem toSpec_asIdeal (x : X) : (toSpec x).asIdeal = RingHom.ker (point x) := rfl
theorem preimage_toSpec_zeroLocus (I : Ideal (coords X)) :
    toSpec ⁻¹' PrimeSpectrum.zeroLocus (I : Set (coords X)) = zeroLocus I :=
  Set.ext fun x => (PrimeSpectrum.mem_zeroLocus (toSpec x) _).trans mem_zeroLocus_iff.symm
theorem continuous_toSpec : Continuous (toSpec (X := X)) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  obtain ⟨t, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).mp hs
  rw [← PrimeSpectrum.zeroLocus_span, preimage_toSpec_zeroLocus]
  exact zClosed_zeroLocus
theorem Regular.comap_toSpec {f : X → Y} (hf : Regular f) (x : X) :
    PrimeSpectrum.comap hf.pull.toRingHom (toSpec x) = toSpec (f x) :=
  PrimeSpectrum.ext (by ext; rfl)
theorem Regular.image_zeroLocus [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) (I : Ideal (coords X)) :
    f '' zeroLocus I =
      toSpec ⁻¹' (PrimeSpectrum.comap hf.pull.toRingHom ''
        PrimeSpectrum.zeroLocus (I : Set (coords X))) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨toSpec x, (PrimeSpectrum.mem_zeroLocus _ _).mpr (mem_zeroLocus_iff.mp hx),
      hf.comap_toSpec x⟩
  · rintro y ⟨p, hp, e⟩
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hm
    have hle : RingHom.ker (point y) ≤ RingHom.ker (point (f x)) := by
      rw [← toSpec_asIdeal y, ← e, ← toSpec_asIdeal (f x), ← hf.comap_toSpec]
      exact Ideal.comap_mono hpm
    have heq := (isMaximal_ker_point y).eq_of_le (isMaximal_ker_point (f x)).ne_top hle
    refine ⟨x, mem_zeroLocus_iff.mpr (le_trans ?_ hpm), injective_ker_point heq.symm⟩
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp hp
theorem Regular.range_eq_preimage_toSpec [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) :
    range f = toSpec ⁻¹' range (PrimeSpectrum.comap hf.pull.toRingHom) := by
  simpa using hf.image_zeroLocus ⊥
theorem Regular.zClosed_image_of_integral [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) (hi : hf.pull.toRingHom.IsIntegral)
    (hs : ZClosed s) : ZClosed (f '' s) := by
  rw [← hs.zClosure_eq, ← zeroLocus_vanishingIdeal, hf.image_zeroLocus]
  exact (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hi _
    (PrimeSpectrum.isClosed_zeroLocus _)).preimage continuous_toSpec
theorem Regular.pull_finitePresentation [ZFiniteType X] [ZFiniteType Y]
    {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FinitePresentation := by
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have h := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (coords Y) (coords X)
  exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp h)
theorem Regular.zConstructible_range [Affine X] [ZFiniteType Y] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) : ZConstructible (range f) := by
  rw [hf.range_eq_preimage_toSpec]
  exact (PrimeSpectrum.isConstructible_range_comap hf.pull_finitePresentation).preimage
    continuous_toSpec (fun _ _ _ _ _ _ => isCompact_zariski _)
theorem ZConstructible.image [Affine X] [ZFiniteType Y] [ZSeparated Y]
    (hs : ZConstructible s) {f : X → Y} (hf : Regular f) :
    ZConstructible (f '' s) := by
  refine hs.induction_piece (P := fun s => ZConstructible (f '' s)) ?_ ?_
  · intro t ht d
    have := ht.affine
    have c := ((regular_coord d).restrict t).principalChart
    have := c.affine
    have h := ((hf.restrict t).comp c.regular).zConstructible_range
    rw [range_comp, c.range] at h
    have e : t ∩ {x | d.val x ≠ 0} =
        Subtype.val '' {x : t | t.domRestrict d.val x ≠ 0} := by
      ext x
      simp [Set.domRestrict, and_comm]
    rw [e, image_image]
    exact h
  · intro u v hu hv
    rw [image_union]
    exact hu.union hv
theorem Regular.exists_open_range [Affine X] [ZFiniteType Y] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) :
    ∃ u, ZOpen u ∧ zClosure (range f) ∩ u ⊆ range f ∧
      zClosure (range f) ⊆ zClosure (zClosure (range f) ∩ u) :=
  hf.zConstructible_range.exists_relative_dense_open subset_zClosure (Subset.refl _)
public structure SpecPoints (A : Type) [CommRing A] [Algebra ℂ A] where
  hom : A →ₐ[ℂ] ℂ
namespace SpecPoints
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
theorem ext {x y : SpecPoints A} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; congr
public instance : Preaffine (SpecPoints A) where
  coords := (AlgHom.pi hom).range
public def eval (A : Type) [CommRing A] [Algebra ℂ A] :
    A →ₐ[ℂ] coords (SpecPoints A) :=
  (AlgHom.pi hom).rangeRestrict
@[simp] theorem eval_apply (a : A) (x : SpecPoints A) :
    (eval A a).val x = x.hom a := rfl
theorem surjective_eval : Function.Surjective (eval A) := by
  rintro ⟨_, ⟨a, rfl⟩⟩
  exact ⟨a, rfl⟩
theorem injective_eval [Algebra.FiniteType ℂ A] [IsReduced A] :
    Function.Injective (eval A) :=
  (injective_iff_map_eq_zero _).mpr fun _ h =>
    eq_zero_of_forall_algHom ℂ ℂ (fun φ => congrFun (congrArg Subtype.val h) ⟨φ⟩)
public def coordsEquiv (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsReduced A] : A ≃ₐ[ℂ] coords (SpecPoints A) :=
  AlgEquiv.ofBijective (eval A) ⟨injective_eval, surjective_eval⟩
@[simp] theorem coordsEquiv_apply [Algebra.FiniteType ℂ A] [IsReduced A]
    (a : A) (x : SpecPoints A) :
    (coordsEquiv A a).val x = x.hom a := rfl
theorem comp_eval (x : SpecPoints A) : (point x).comp (eval A) = x.hom := rfl
public instance : ZSeparated (SpecPoints A) :=
  ⟨fun _ _ h => ext (by rw [← comp_eval, ← comp_eval, h])⟩
public instance [Algebra.FiniteType ℂ A] : Affine (SpecPoints A) where
  fg := (Subalgebra.fg_iff_finiteType _).mpr
    (Algebra.FiniteType.of_surjective (eval A) surjective_eval)
  bijective_point := ⟨point_injective, fun φ =>
    ⟨⟨φ.comp (eval A)⟩, (AlgHom.cancel_right surjective_eval).mp rfl⟩⟩
theorem regular_iff {f : X → SpecPoints A} :
    Regular f ↔ ∀ a, Regular (fun x => (f x).hom a) := by
  constructor
  · exact fun hf a => (regular_coord (eval A a)).comp hf
  · rintro h _ ⟨a, rfl⟩
    exact (h a).mem_coords
public def comap (f : A →ₐ[ℂ] B) (x : SpecPoints B) : SpecPoints A := ⟨x.hom.comp f⟩
theorem regular_comap (f : A →ₐ[ℂ] B) : Regular (comap f) :=
  regular_iff.mpr fun a => regular_coord (eval B (f a))
@[simp] theorem pull_eval (f : A →ₐ[ℂ] B) (a : A) :
    (regular_comap f).pull (eval A a) = eval B (f a) := rfl
public def ofPoint (x : X) : SpecPoints (coords X) := ⟨point x⟩
theorem regular_ofPoint : Regular (ofPoint (X := X)) :=
  regular_iff.mpr regular_coord
theorem zInducing_ofPoint : ZInducing (ofPoint (X := X)) :=
  regular_ofPoint.zInducing_iff.mpr fun g => ⟨eval _ g, rfl⟩
theorem zClosure_range_ofPoint :
    zClosure (range (ofPoint (X := X))) = univ := by
  apply eq_univ_of_forall
  rintro ⟨φ⟩
  apply zInducing_ofPoint.mem_zClosure_range_iff.mpr
  exact ⟨φ, (AlgHom.cancel_right surjective_eval).mp rfl⟩
theorem bijective_ofPoint [Affine X] : Function.Bijective (ofPoint (X := X)) :=
  ⟨zInducing_ofPoint.injective, by
    rintro ⟨φ⟩; obtain ⟨x, rfl⟩ := point_surjective φ; exact ⟨x, rfl⟩⟩
theorem comap_ofPoint {f : X → Y} (hf : Regular f) (x : X) :
    comap hf.pull (ofPoint x) = ofPoint (f x) := rfl
end SpecPoints
end OAI361461.Groups
end
end
section
noncomputable section
namespace OAI361461.Exponential.Kummer
open Groups Matrix
variable {R S : Type} [CommRing R] [CommRing S]
public def entry (a : Rˣ) (b : R) : GL (Fin 2) R where
  val := !![a.val, b; 0, 1]
  inv := !![(a⁻¹ : Rˣ), -((a⁻¹ : Rˣ).val * b); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
@[simp] theorem entry_val (a : Rˣ) (b : R) :
    (entry a b).val = !![a.val, b; 0, 1] := rfl
@[simp] theorem entry_one_zero : entry (1 : Rˣ) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
theorem entry_mul (a c : Rˣ) (b d : R) :
    entry a b * entry c d = entry (a * c) (a * d + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
theorem entry_inv (a : Rˣ) (b : R) :
    (entry a b)⁻¹ = entry a⁻¹ (-((a⁻¹ : Rˣ).val * b)) := Units.ext rfl
theorem map_entry (a : Rˣ) (b : R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (entry a b) = entry (Units.map σ a) (σ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
variable {X : Type} [Preaffine X]
theorem regular_entry {a : X → ℂˣ} {b : X → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => entry (a x) (b x)) := by
  rw [regular_units_iff]
  constructor
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_val, Fin.isValue, of_apply, cons_val_zero,
      Fin.zero_eta, cons_val_one, Fin.mk_one] <;> first | exact ha.units_val | exact hb | exact regular_const
  · apply regular_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [entry_inv, entry_val, Fin.isValue, of_apply,
      cons_val_zero, Fin.zero_eta, cons_val_one, Fin.mk_one] <;> first | exact (regular_units_inv.comp ha) | exact ((regular_units_inv.comp ha).mul hb).neg | exact regular_const
variable {ι : Type} [Fintype ι] [DecidableEq ι]
public abbrev Rows (ι : Type) := Σ _ : ι, Fin 2
public def point (a : Rˣ) (b : ι → R) : GL (Rows ι) R :=
  glBlock (fun i => entry a (b i))
@[simp] theorem point_one_zero : point (1 : Rˣ) (0 : ι → R) = 1 := by
  unfold point
  simp
  exact map_one (glBlock (d := fun _ : ι => Fin 2) (R := R))
theorem point_mul (a c : Rˣ) (b d : ι → R) :
    point a b * point c d = point (a * c) (a.val • d + b) := by
  unfold point
  rw [← map_mul]
  exact congrArg glBlock (funext fun _ => entry_mul ..)
theorem point_inv (a : Rˣ) (b : ι → R) :
    (point a b)⁻¹ = point a⁻¹ (-((a⁻¹ : Rˣ).val • b)) := by
  unfold point
  rw [← map_inv]
  exact congrArg glBlock (funext fun _ => entry_inv ..)
@[simp] theorem point_apply (a : Rˣ) (b : ι → R) (i : ι) (j k : Fin 2) :
    (point a b).val ⟨i,j⟩ ⟨i,k⟩ = !![a.val,b i;0,1] j k :=
  by simp [point]
theorem map_point (a : Rˣ) (b : ι → R) (σ : R →+* S) :
    GeneralLinearGroup.map σ (point a b) = point (Units.map σ a) (σ ∘ b) := by
  simp [point, map_glBlock, map_entry]
theorem regular_point {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => point (a x) (b x)) :=
  regular_glBlock.comp (regular_pi fun i => regular_entry ha ((regular_apply i).comp hb))
variable (ι) in
public def group : Subgroup (GL (Rows ι) ℂ) where
  carrier := Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2)
  one_mem' := ⟨(1,0), point_one_zero⟩
  mul_mem' := by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨(_,_), (point_mul ..).symm⟩
  inv_mem' := by rintro _ ⟨_,rfl⟩; exact ⟨(_,_), (point_inv ..).symm⟩
theorem point_mem (a : ℂˣ) (b : ι → ℂ) : point a b ∈ group ι :=
  ⟨(a,b),rfl⟩
public def elt (a : ℂˣ) (b : ι → ℂ) : group ι :=
  ⟨point a b, point_mem ..⟩
section
variable (ι)
theorem group_range :
    (group ι : Set (GL (Rows ι) ℂ)) = Set.range (fun x : ℂˣ × (ι → ℂ) => point x.1 x.2) := rfl
theorem group_closed : ZClosed (group ι : Set (GL (Rows ι) ℂ)) := by
  apply ZConstructible.zClosed_subgroup
  rw [group_range]
  exact Regular.zConstructible_range (regular_point regular_fst regular_snd)
theorem group_irreducible : ZIrreducible (group ι : Set (GL (Rows ι) ℂ)) := by
  rw [group_range, ← Set.image_univ, ← Set.univ_prod_univ]
  exact (zIrreducible_univ_units.prod zIrreducible_univ_pi_complex).image (regular_point regular_fst regular_snd)
theorem group_connected : ZConnected (group ι : Set (GL (Rows ι) ℂ)) :=
  (group_irreducible _).zConnected
theorem group_definedOver : DefinedOver ℚ (group ι : Set (GL (Rows ι) ℂ)) := by
  intro σ _
  rintro _ ⟨⟨a,b⟩, rfl⟩
  change GeneralLinearGroup.map σ.toRingHom (point a b) ∈ group ι
  rw [map_point]
  exact point_mem ..
end
@[simp] theorem elt_one_zero : elt 1 (0 : ι → ℂ) = 1 := Subtype.ext point_one_zero
theorem elt_mul (a c : ℂˣ) (b d : ι → ℂ) :
    elt a b * elt c d = elt (a * c) (a.val • d + b) := Subtype.ext (point_mul ..)
theorem regular_elt {a : X → ℂˣ} {b : X → ι → ℂ} (ha : Regular a) (hb : Regular b) :
    Regular (fun x => elt (a x) (b x)) :=
  (regular_point ha hb).subtype_mk _
theorem char_eq (χ : group ι →* ℂˣ) (h : Regular χ) :
    ∃ m : ℤ, ∀ a b, χ (elt a b) = a ^ m := by
  have hd : Regular (fun a => χ (elt a 0)) :=
    h.comp (regular_elt regular_id' regular_const)
  obtain ⟨m,hm⟩ := hd.exists_zpow_units (by simp)
  refine ⟨m, fun a b => ?_⟩
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  have eq : elt u 0 * elt 1 b = elt 1 b * (elt 1 b * elt u 0) := by
    simp [elt_mul, u, two_smul ℂ]
  have hb : χ (elt 1 b) = 1 := by
    have := congrArg χ eq.symm
    rw [map_mul, map_mul, map_mul, mul_comm _ (χ _)] at this
    exact mul_right_cancel (this.trans (one_mul _).symm)
  rw [show elt a b = elt 1 b * elt a 0 by simp [elt_mul], map_mul, hb, one_mul, hm]
end OAI361461.Exponential.Kummer
end
end
section
noncomputable section
namespace OAI361461.Exponential.Kummer
public def Obstruction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ℓ : ι → ℂ),
    (∀ i, Complex.exp (ℓ i) ∈ qbar) →
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) →
    CharObstruction (group ι) (elt tatePeriodUnit ℓ)
end OAI361461.Exponential.Kummer
end
end
section
noncomputable section
namespace OAI361461
open Complex
public def logSpace : Submodule ℚ ℂ where
  carrier := {z | exp z ∈ qbar}
  zero_mem' := show exp 0 ∈ qbar by rw [exp_zero]; exact qbar.one_mem
  add_mem' {x y} hx hy :=
    show exp (x + y) ∈ qbar by rw [exp_add]; exact qbar.mul_mem hx hy
  smul_mem' r z hz := by
    change IsIntegral ℚ (exp (r • z))
    apply IsIntegral.of_pow r.den_pos
    rw [← exp_nat_mul, Rat.smul_def, ← mul_assoc,
      show (r.den : ℂ) * r = (r.num : ℂ) by exact_mod_cast r.den_mul_eq_num]
    rw [exp_int_mul]
    exact zpow_mem (show exp z ∈ qbar from hz) _
@[simp] theorem mem_logSpace (z : ℂ) : z ∈ logSpace ↔ exp z ∈ qbar := Iff.rfl
theorem two_pi_I_mem_logSpace : (2 * Real.pi * I : ℂ) ∈ logSpace := by simp
public def logField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | exp z ∈ qbar}
theorem mem_logField {z : ℂ} (h : exp z ∈ qbar) : z ∈ logField :=
  IntermediateField.subset_adjoin qbar _ h
theorem logField_le {F : IntermediateField qbar ℂ} :
    logField ≤ F ↔ ∀ ⦃z : ℂ⦄, exp z ∈ qbar → z ∈ F :=
  IntermediateField.adjoin_le_iff
end OAI361461
end
end
section
section
noncomputable section
namespace OAI361461.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem _simp_0273_mat_inv_1.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI361461.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su0 + 1} m], Eq.{max (_su0 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su0 _su2} (OAI361461.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self) (OAI361461.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self)) 1 := @_root_.OAI361461.MatrixApprox.Coord.mat_inv.{_su0, _su1, _su2}
@[simp] theorem _simp_0273_inv_mat_2.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI361461.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su1 + 1} n], Eq.{max (_su1 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su1 _su2} (OAI361461.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self) (OAI361461.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self)) 1 := @_root_.OAI361461.MatrixApprox.Coord.inv_mat.{_su0, _su1, _su2}
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI361461.MatrixApprox
end
end
end
section
section
noncomputable section
open IntermediateField Filter
open scoped Topology
namespace OAI361461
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
public abbrev GQ := Gal(qbar/ℚ)
public def galRes : Gal(ℂ/ℚ) →* GQ :=
  AlgEquiv.restrictNormalHom qbar
@[simp]
theorem coe_galRes (g : Gal(ℂ/ℚ)) (x : qbar) : (galRes g x : ℂ) = g x :=
  AlgEquiv.restrictNormalHom_apply _ _ _
theorem continuous_galRes : Continuous galRes := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (show IsAlgebraic ℚ (x : ℂ) from hx.algHom qbar.val) g]
    with h hh
  apply Subtype.ext
  rwa [coe_galRes, coe_galRes]
variable (K : IntermediateField ℚ ℂ)
public def qPart : IntermediateField ℚ qbar := K.comap qbar.val
@[simp]
theorem mem_qPart {x : qbar} : x ∈ qPart K ↔ (x : ℂ) ∈ K := Iff.rfl
public def GK : Subgroup GQ := (qPart K).fixingSubgroup
theorem mem_GK {g : GQ} : g ∈ GK K ↔ ∀ x : qbar, (x : ℂ) ∈ K → g x = x :=
  (qPart K).mem_fixingSubgroup_iff _
theorem GK_antitone : Antitone GK := by
  intro S T h g hg
  exact (mem_GK S).mpr fun x hx => (mem_GK T).mp hg x (h hx)
theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)
public instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact
@[simp]
theorem fixedField_GK : fixedField (GK K) = qPart K :=
  InfiniteGalois.fixedField_fixingSubgroup _
theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm
@[simp]
theorem qPart_map (L : IntermediateField ℚ qbar) : qPart (L.map qbar.val) = L :=
  IntermediateField.comap_map ..
@[simp]
theorem GK_map (L : IntermediateField ℚ qbar) : GK (L.map qbar.val) = L.fixingSubgroup := by
  rw [GK, qPart_map]
@[simp]
theorem qPart_bot : qPart ⊥ = ⊥ := by
  ext x
  simp only [mem_qPart, IntermediateField.mem_bot]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩, fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩⟩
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
public instance numberField_bot : NumberField (⊥ : IntermediateField ℚ L) :=
  NumberField.of_module_finite ℚ _
public instance numberField_sup : NumberField ↥(S ⊔ T) :=
  NumberField.of_module_finite ℚ _
public instance numberField_map (i : L →ₐ[ℚ] M) : NumberField (S.map i) :=
  NumberField.of_ringEquiv _ _ (S.equivMap i).toRingEquiv
end Instances
section Finite
variable [NumberField K]
theorem nf_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K
public def inclQbar : K →ₐ[ℚ] qbar := inclusion (nf_le_qbar K)
@[simp]
theorem coe_inclQbar (x : K) : (inclQbar K x : ℂ) = x := rfl
theorem inclQbar_injective : Function.Injective (inclQbar K) := (inclQbar K).injective
public def equivQPart : K ≃ₐ[ℚ] qPart K where
  __ := (inclQbar K).codRestrict (qPart K).toSubalgebra (fun x => x.prop)
  invFun x := ⟨x.1.1, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem coe_equivQPart (x : K) : (equivQPart K x : qbar) = inclQbar K x := rfl
public instance numberField_qPart : NumberField (qPart K) :=
  NumberField.of_ringEquiv _ _ (equivQPart K).toRingEquiv
theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _
theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm
public instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'
theorem normal_GK_iff : (GK K).Normal ↔ IsGalois ℚ K :=
  (InfiniteGalois.normal_iff_isGalois (qPart K)).trans (equivQPart K).transfer_galois.symm
public instance normal_GK [IsGalois ℚ K] : (GK K).Normal := (normal_GK_iff K).mpr inferInstance
theorem mem_GK_iff_incl {g : GQ} :
    g ∈ GK K ↔ ∀ x, g (inclQbar K x) = inclQbar K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x, hx⟩⟩
@[simp]
theorem apply_inclQbar (g : GK K) (x : K) : (g : GQ) (inclQbar K x) = inclQbar K x :=
  (mem_GK_iff_incl K).mp g.prop x
theorem galRes_mem_GK {g : Gal(ℂ/ℚ)} :
    galRes g ∈ GK K ↔ ∀ x ∈ K, g x = x := by
  simp_rw [mem_GK_iff_incl, Subtype.ext_iff, coe_galRes, coe_inclQbar]
  exact Subtype.forall
theorem comap_galRes_GK : (GK K).comap galRes = K.fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, galRes_mem_GK, K.mem_fixingSubgroup_iff]
variable (L : IntermediateField ℚ ℂ) [NumberField L]
omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _
@[simp]
theorem map_qPart : (qPart K).map qbar.val = K := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨inclQbar K ⟨x, hx⟩, hx, rfl⟩⟩
theorem qPart_sup : qPart (K ⊔ L) = qPart K ⊔ qPart L := by
  have h : (qPart K ⊔ qPart L).map qbar.val = K ⊔ L :=
    (IntermediateField.map_sup (qPart K) (qPart L) qbar.val).trans
      (congrArg₂ (· ⊔ ·) (map_qPart K) (map_qPart L))
  exact (congrArg qPart h).symm.trans (qPart_map (qPart K ⊔ qPart L))
theorem GK_sup : GK (K ⊔ L) = GK K ⊓ GK L := by
  unfold GK
  rw [qPart_sup, IntermediateField.fixingSubgroup_sup]
end Finite
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  haveI : FiniteDimensional ℚ L := hL
  haveI : Normal ℚ L := hLn
  haveI hnf : NumberField L := NumberField.of_module_finite ℚ _
  have hnf_map : NumberField (L.map qbar.val) :=
    NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv
  have hgal_map : IsGalois ℚ (L.map qbar.val) := by
    have : IsGalois ℚ L := { to_isSeparable := inferInstance, to_normal := hLn }
    exact @IsGalois.of_algEquiv ℚ _ _ _ _ _ _ _ this (L.equivMap qbar.val)
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨L.map qbar.val, hnf_map, hgal_map,
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  haveI : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, NumberField.of_ringEquiv _ _ (L.equivMap qbar.val).toRingEquiv,
    (GK_map L).trans he⟩
theorem exists_galois_GK_subset' [NumberField K] {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, Subgroup.inclusion (GK_antitone h) g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨L, hL, hG, hK, hLt⟩ := exists_galois_GK_subset K ht
  exact ⟨L, hL, hG, hK, fun g => hts (hLt g.prop)⟩
section Restrict
variable [NumberField K] [Normal ℚ K]
public def restrictK : GQ →* Gal(K/ℚ) :=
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
theorem restrictK_surjective : Function.Surjective (restrictK K) :=
  letI := (inclQbar K).toRingHom.toAlgebra
  AlgEquiv.restrictNormalHom_surjective _
@[simp]
theorem ker_restrictK : (restrictK K).ker = GK K := by
  ext g
  rw [MonoidHom.mem_ker, mem_GK_iff_incl, AlgEquiv.ext_iff]
  simp_rw [← inclQbar_restrictK, (inclQbar_injective K).eq_iff]
  rfl
theorem continuous_restrictK : Continuous (restrictK K) := by
  refine continuous_krull_iff.mpr fun x hx g => ?_
  filter_upwards [eventually_krull_apply_eq (hx.algHom (inclQbar K)) g] with h hh
  apply inclQbar_injective K
  rwa [inclQbar_restrictK, inclQbar_restrictK]
end Restrict
end OAI361461
end
end
end
section
section
noncomputable section
open Matrix
namespace OAI361461
public structure AGL (ι R : Type*) [DecidableEq ι] [Fintype ι] [CommRing R] where
  lin : GL ι R
  offset : ι → R
theorem _root_.OAI361461.AGL.ext.{_su0, _su1} {ι : Type _su0} {R : Type _su1} [inst : DecidableEq.{_su0 + 1} ι] [inst_1 : Fintype.{_su0} ι] [inst_2 : CommRing.{_su1} R] {g h : OAI361461.AGL.{_su0, _su1} ι R} : Eq.{max (_su0 + 1) (_su1 + 1)} (OAI361461.AGL.lin.{_su0, _su1} g) (OAI361461.AGL.lin.{_su0, _su1} h) → Eq.{max (_su0 + 1) (_su1 + 1)} (OAI361461.AGL.offset.{_su0, _su1} g) (OAI361461.AGL.offset.{_su0, _su1} h) → Eq.{max (_su0 + 1) (_su1 + 1)} g h := by cases g; cases h; intros; simp_all
namespace AGL
variable {ι R S T : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S] [CommRing T]
public def act (g : AGL ι R) (x : ι → R) : ι → R :=
  g.lin.val *ᵥ x + g.offset
public instance : Mul (AGL ι R) := ⟨fun g h => ⟨g.lin * h.lin, g.act h.offset⟩⟩
public instance : One (AGL ι R) := ⟨⟨1, 0⟩⟩
public instance : Inv (AGL ι R) := ⟨fun g => ⟨g.lin⁻¹, -(g.lin⁻¹.val *ᵥ g.offset)⟩⟩
section
variable (g h : AGL ι R)
@[simp] lemma lin_mul : (g * h).lin = g.lin * h.lin := rfl
@[simp] lemma lin_one : (1 : AGL ι R).lin = 1 := rfl
@[simp] lemma lin_inv : g⁻¹.lin = g.lin⁻¹ := rfl
@[simp] lemma offset_mul : (g * h).offset = g.act h.offset := rfl
@[simp] lemma offset_one : (1 : AGL ι R).offset = 0 := rfl
lemma offset_inv : g⁻¹.offset = -(g.lin⁻¹.val *ᵥ g.offset) := rfl
@[simp] lemma act_zero : g.act 0 = g.offset := by simp [act]
@[simp] lemma act_one (x : ι → R) : (1 : AGL ι R).act x = x := by simp [act]
lemma act_mul (x : ι → R) : (g * h).act x = g.act (h.act x) := by
  simp [act, mulVec_add, add_assoc]
end
public instance : Group (AGL ι R) where
  one_mul g := AGL.ext (by simp) (by simp)
  mul_one g := AGL.ext (by simp) (by simp)
  mul_assoc g h i := AGL.ext (by simp [mul_assoc]) (by simp [act_mul])
  inv_mul_cancel g := AGL.ext (by simp) (by simp [act, offset_inv])
lemma ext_act {g h : AGL ι R} (H : ∀ x, g.act x = h.act x) : g = h := by
  have hb : g.offset = h.offset := by simpa using H 0
  exact AGL.ext (Units.ext <| mulVec_injective <| funext fun x => by
    simpa [act, hb] using H x) hb
public def linear : GL ι R →* AGL ι R where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' A B := AGL.ext rfl (by simp)
@[simp] lemma lin_linear (A : GL ι R) : (linear A).lin = A := rfl
@[simp] lemma offset_linear (A : GL ι R) : (linear A).offset = 0 := rfl
@[simp] lemma act_linear (A : GL ι R) (x) : (linear A).act x = A.val *ᵥ x := by simp [act]
public def shift (x : ι → R) : AGL ι R := ⟨1, x⟩
section
variable (x y : ι → R)
@[simp] lemma lin_shift : (shift x).lin = 1 := rfl
@[simp] lemma offset_shift : (shift x).offset = x := rfl
@[simp] lemma act_shift : (shift x).act y = y + x := by simp [act]
@[simp] lemma shift_zero : shift (0 : ι → R) = 1 := rfl
lemma shift_add : shift (x + y) = shift x * shift y :=
  AGL.ext (by simp) (by simp [add_comm])
lemma shift_neg : shift (-x) = (shift x)⁻¹ :=
  inv_eq_of_mul_eq_one_left (by simp [← shift_add]) |>.symm
lemma conj_shift (g : AGL ι R) (x : ι → R) :
    g * shift x * g⁻¹ = shift (g.lin.val *ᵥ x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact AGL.ext (by simp) (by simp [act, add_comm])
lemma decompose (g : AGL ι R) :
    shift g.offset * linear g.lin = g :=
  AGL.ext (by simp) (by simp)
end
public def map (f : R →+* S) : AGL ι R →* AGL ι S where
  toFun g := ⟨GeneralLinearGroup.map f g.lin, f ∘ g.offset⟩
  map_one' := AGL.ext (by simp) (by ext; simp)
  map_mul' g h := AGL.ext (by simp) (by
    funext i
    simp [act, RingHom.map_mulVec])
section
variable (f : R →+* S) (g : AGL ι R)
@[simp] lemma lin_map : (map f g).lin = GeneralLinearGroup.map f g.lin := rfl
@[simp] lemma offset_map : (map f g).offset = f ∘ g.offset := rfl
@[simp] lemma map_linear (A : GL ι R) :
    map f (linear A) = linear (GeneralLinearGroup.map f A) :=
  AGL.ext rfl (by ext; simp)
@[simp] lemma map_shift (x : ι → R) : map f (shift x) = shift (f ∘ x) :=
  AGL.ext (by simp) rfl
lemma map_act (x : ι → R) : f ∘ g.act x = (map f g).act (f ∘ x) := by
  exact congrArg offset (_root_.map_mul (map f) g (shift x))
@[simp] lemma map_id : map (RingHom.id R) g = g := rfl
lemma map_map (f : S →+* T) (h : R →+* S) (g : AGL ι R) :
    map f (map h g) = map (f.comp h) g := rfl
end
public inductive Coord (ι : Type*)
  | lin (i j : ι)
  | linInv (i j : ι)
  | offset (i : ι)
  | offsetInv (i : ι)
  deriving DecidableEq, Fintype
@[simp]
public def coord (g : AGL ι R) : Coord ι → R
  | .lin i j => g.lin.val i j
  | .linInv i j => g.lin⁻¹.val i j
  | .offset i => g.offset i
  | .offsetInv i => g⁻¹.offset i
lemma coord_injective : Function.Injective (coord (ι := ι) (R := R)) := by
  intro g h e
  exact AGL.ext (Units.ext <| Matrix.ext fun i j => congrFun e (.lin i j))
    (funext fun i => congrFun e (.offset i))
lemma coord_map (f : R →+* S) (g : AGL ι R) :
    (map f g).coord = f ∘ g.coord := by
  funext v
  cases v with
  | offsetInv => rw [coord, ← map_inv]; rfl
  | _ => rfl
public instance [Finite R] : Finite (AGL ι R) :=
  .of_injective coord coord_injective
public instance [Finite R] : Fintype (AGL ι R) := Fintype.ofFinite _
lemma card_le [Fintype R] :
    Fintype.card (AGL ι R) ≤ Fintype.card R ^ Fintype.card (Coord ι) := by
  simpa using Fintype.card_le_of_injective (coord (ι := ι) (R := R)) coord_injective
end AGL
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461
public instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
public abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]
public abbrev QZ := AddCircle (1 : ℚ)
namespace ZHat
open Function Topology Filter
public def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _
@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl
lemma continuous_proj (p : Nat.Primes) : Continuous (proj p) :=
  continuous_apply p
lemma surjective_proj (p : Nat.Primes) : Surjective (proj p) := by
  classical
  exact fun x => ⟨Pi.single p x, by simp⟩
lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩
lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd
public instance : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h
lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)
public def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose
section Mod
variable (m : ℕ) [NeZero m]
lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp
lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]
lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp
lemma ker_mod : RingHom.ker (mod m) = Ideal.span {(m : ZHat)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, mod_eq_zero]
lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _
lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod
lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _
lemma mod_eq_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) {x y : ZHat}
    (e : mod n x = mod n y) : mod m x = mod m y := by
  rw [← cast_mod h x, ← cast_mod h y, e]
lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _
lemma mod_prime (p : Nat.Primes) (x : ZHat) :
    mod p.val x = PadicInt.toZMod (x p) :=
  DFunLike.congr_fun (eq_mod _ (PadicInt.toZMod.comp (proj p))).symm _
lemma eq_of_mod {x y : ZHat} (h : ∀ m : ℕ, [NeZero m] → mod m x = mod m y) :
    x = y := by
  funext p
  refine PadicInt.ext_of_toZModPow.mp (fun k => ?_)
  rw [← mod_prime_pow, ← mod_prime_pow, h]
lemma exists_all_pnat {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ+ → Set X) (hc : ∀ m, IsClosed (s m)) (hne : ∀ m, (s m).Nonempty)
    (hd : ∀ (m n : ℕ+), m.val ∣ n.val → s n ⊆ s m) :
    ∃ x, ∀ m, x ∈ s m := by
  simp only [← Set.mem_iInter]
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s ?_ hne
    (fun m => (hc m).isCompact) hc
  intro m n
  exact ⟨m*n, hd _ _ (dvd_mul_right m.val n.val), hd _ _ (dvd_mul_left n.val m.val)⟩
lemma exists_of_compatible (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) :
    ∃ x, ∀ m : ℕ+, mod m x = f m := by
  apply exists_all_pnat (fun m => {x | mod m x = f m}) (fun m =>
    isClosed_eq (continuous_mod _) continuous_const) (fun m => surjective_mod _ _)
  intro m n d x hx
  change mod m x = f m
  rw [← cast_mod d, show mod n x = f n from hx, h _ _ d]
public def lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m) : ZHat :=
  (exists_of_compatible f h).choose
@[simp]
lemma mod_lift (f : ∀ m : ℕ+, ZMod m)
    (h : ∀ m n : ℕ+, m.val ∣ n.val → (f n).cast = f m)
    (m : ℕ+) : mod m (lift f h) = f m :=
  (exists_of_compatible f h).choose_spec m
lemma hasBasis_mod (x : ZHat) :
    (𝓝 x).HasBasis (fun _ : ℕ+ => True) (fun m => {y | mod m y = mod m x}) := by
  constructor
  intro s
  simp only [true_and]
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hx⟩ := mem_nhds_iff.mp hs
    by_contra! h
    let t (m : ℕ+) := {y | mod m y = mod m x} ∩ uᶜ
    have hc m : IsClosed (t m) :=
      (isClosed_eq (continuous_mod _) continuous_const).inter hu.isClosed_compl
    have hn m : (t m).Nonempty := by
      obtain ⟨y, h₁, h₂⟩ := Set.not_subset.mp (h m)
      exact ⟨y, h₁, fun hy => h₂ (hus hy)⟩
    obtain ⟨y, hy⟩ := exists_all_pnat t hc hn
      (fun _ _ d _ hz => ⟨mod_eq_of_dvd d hz.1, hz.2⟩)
    have he : y = x := eq_of_mod (fun m _ => (hy ⟨m, NeZero.pos _⟩).1)
    subst y
    exact (hy 1).2 hx
  · rintro ⟨m, hm⟩
    exact mem_of_superset ((continuous_mod (m:ℕ)).continuousAt
      (show {mod m x} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)) hm
lemma tendsto_iff {X : Type*} {l : Filter X} {f : X → ZHat} {x : ZHat} :
    Tendsto f l (𝓝 x) ↔ ∀ m : ℕ+, ∀ᶠ i in l, mod m (f i) = mod m x := by
  simp only [(hasBasis_mod x).tendsto_right_iff, true_implies, Set.mem_ofPred_eq]
lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ZHat} :
    Continuous f ↔ ∀ m : ℕ+, Continuous (mod m ∘ f) := by
  refine ⟨fun h m => (continuous_mod _).comp h, fun h => ?_⟩
  exact continuous_iff_continuousAt.mpr (fun x => tendsto_iff.mpr (fun m =>
    (h m).continuousAt (show {mod m (f x)} ∈ 𝓝 _ from (isOpen_discrete _).mem_nhds rfl)))
lemma denseRange_natCast : DenseRange (Nat.cast : ℕ → ZHat) := by
  intro x
  refine mem_closure_iff_nhds.mpr (fun t ht => ?_)
  obtain ⟨m, _, hm⟩ := (hasBasis_mod x).mem_iff.mp ht
  exact ⟨(mod m x).val, hm (by simp), (mod m x).val, rfl⟩
lemma denseRange_intCast : DenseRange (Int.cast : ℤ → ZHat) := by
  intro x
  refine closure_mono ?_ (denseRange_natCast x)
  rintro _ ⟨n, rfl⟩
  exact ⟨(n:ℤ), by simp⟩
end ZHat
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461.Drive
open Matrix MatrixApprox
public structure Vertex (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] where
  P : GL ι ℂ
  gal : GK K →* GL ι ZHat
theorem _root_.OAI361461.Drive.Vertex.ext {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI361461.Drive.Vertex K ι} : Eq.{1} x.P y.P → Eq.{1} x.gal y.gal → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI361461.Drive.Vertex.ext_iff {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} {inst : DecidableEq.{1} ι} {inst_1 : Fintype.{0} ι} {x y : OAI361461.Drive.Vertex K ι} : Eq.{1} x y ↔ Eq.{1} x.P y.P ∧ Eq.{1} x.gal y.gal := by cases x; cases y; simp
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
public def Vertex.galMod (V : Vertex K ι) (n : ℕ) [NeZero n] :
    GK K →* GL ι (ZMod n) :=
  (GeneralLinearGroup.map (ZHat.mod n)).comp V.gal
public def Vertex.dR (V : Vertex K ι) : AGL ι ℤ →* AGL ι ℂ :=
  (MulAut.conj (AGL.linear V.P)).toMonoidHom.comp (AGL.map (Int.castRingHom ℂ))
lemma Vertex.dR_shift (V : Vertex K ι) (x : ι → ℤ) :
    V.dR (AGL.shift x) = AGL.shift (V.P.val *ᵥ fun i => (x i : ℂ)) := by
  simp [Vertex.dR, AGL.conj_shift, Function.comp_def]
public structure Deck (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  H : Type
  [decEq : DecidableEq H]
  [fin : Fintype H]
  [ne : Nonempty H]
  frame : H → AGL ι (ZMod n)
  gal : GK K →* Equiv.Perm H
  move : (ι → ℤ) → Equiv.Perm H
  threshold : ℕ
  tile : ℕ → H → AGL ι ℤ
public noncomputable instance _inst_2dcb_decEq_1 : {K : IntermediateField.{0, 0} ℚ ℂ} → {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {n : ℕ} → (self : OAI361461.Drive.Deck K ι n) → DecidableEq.{1} self.H := @_root_.OAI361461.Drive.Deck.decEq
public noncomputable instance _inst_2dcb_fin_2 : {K : IntermediateField.{0, 0} ℚ ℂ} → {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {n : ℕ} → (self : OAI361461.Drive.Deck K ι n) → Fintype.{0} self.H := @_root_.OAI361461.Drive.Deck.fin
public noncomputable instance _inst_2dcb_ne_3 : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {ι : Type} [inst : DecidableEq.{1} ι] [inst_1 : Fintype.{0} ι] {n : ℕ} (self : OAI361461.Drive.Deck K ι n), Nonempty.{1} self.H := @_root_.OAI361461.Drive.Deck.ne
variable {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]
public structure SmallRep (d : ℕ) (ρ : AGL ι ℂ →* Matrix J J ℂ) : Prop where
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  polynomial (i j : J) :
    ∃ p : MvPolynomial (AGL.Coord ι) ℤ, p.totalDegree ≤ d ∧
      (∑ e ∈ p.support, ‖p.coeff e‖) ≤ Real.exp d ∧
      ∀ g, MvPolynomial.aeval g.coord p = ρ g i j
public def Cube (ι : Type) (A : ℕ) :=
  {a : ι → ℤ // ∀ i, (a i).natAbs ≤ A}
public instance {A : ℕ} : Fintype (Cube ι A) := by
  let f : Cube ι A → ι → Set.Icc (-(A : ℤ)) (A : ℤ) :=
    fun a i => ⟨a.1 i, by have := a.2 i; constructor <;> omega⟩
  exact Fintype.ofInjective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
namespace Deck
variable (D : Deck K ι n)
public def center (B : ℕ) (h : D.H) : AGL ι (ZMod n) :=
  (AGL.map (Int.castRingHom _) (D.tile B h))⁻¹ * D.frame h
public structure Good [NeZero n] (V : Vertex K ι) (c A : ℕ) : Prop where
  card : Fintype.card D.H ≤ (n * A)^c
  small {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) (h : D.H) (i : AGL.Coord ι) :
    ((D.tile B h).coord i).natAbs ≤ B^c
  frame_gal (σ : GK K) (h : D.H) :
    D.frame (D.gal σ h) = AGL.linear (V.galMod n σ) * D.frame h
  frame_move (a : ι → ℤ) (h : D.H) :
    D.frame (D.move a h) = AGL.shift (fun i => (a i : ZMod n)) * D.frame h
  move_add (a b : ι → ℤ) : D.move (a + b) = D.move a * D.move b
public abbrev State (m : ℕ) (J : Type) := (D.H × Fin m) × J
variable {m : ℕ}
public def Invariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) h' b' j' h b j, (σ : GQ) (M ((h', b'), j') ((h, b), j)) =
    M ((D.gal σ h', b'), j') ((D.gal σ h, b), j)
variable (V : Vertex K ι) (ρ : AGL ι ℂ →* Matrix J J ℂ)
public def ideal (m : ℕ) (a : ι → ℤ) : Matrix (D.State m J) (D.State m J) ℂ :=
  of fun ((h', b'), j') ((h, b), j) =>
    if h' = D.move a h ∧ b' = b then ρ (V.dR (AGL.shift a)) j' j else 0
public def Localizes (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ h' b' h b, ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
    ∀ j' j,
      M ((h', b'), j') ((h, b), j) = z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) j' j
end Deck
public structure Gate (V : Vertex K ι) (D : Deck K ι n) (ρ : AGL ι ℂ →* Matrix J J ℂ)
    (k c A d m : ℕ) where
  mat : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  invariant (a) : D.Invariant (mat a)
  height :
    Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      mat t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n : ℝ) * d * A)
  ref (a) :
    MatSmall (-((k : ℝ) * m)) ((mat a).map qbar.val - D.ideal V ρ m a.1)
  loc (a : Cube ι A) {B : ℕ} :
    2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ) / B) (-((B : ℝ) * m)) ((mat a).map qbar.val) M
public structure Deck.Works (D : Deck K ι n) [NeZero n] (V : Vertex K ι) (Q : Prop)
    (k c A : ℕ) : Prop extends D.Good V c A where
  quant : Q → D.threshold = 0
  gate {J : Type} [DecidableEq J] [Fintype J] {d m : ℕ}
      {ρ : AGL ι ℂ →* Matrix J J ℂ} :
    2 ≤ d → (n * d * A)^c ≤ m → D.threshold ≤ m →
      SmallRep d ρ → Nonempty (Gate V D ρ k c A d m)
public def Vertex.HasDecks (V : Vertex K ι) (Q : Prop) (k c : ℕ) : Prop :=
  ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A →
    ∃ D : Deck K ι n, D.Works V Q k c A
public def Vertex.Ready (V : Vertex K ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 2 ≤ c ∧ V.HasDecks Q k c
variable {Q Q' : Prop}
lemma Vertex.HasDecks.mono {V : Vertex K ι} {k c : ℕ} (hv : V.HasDecks Q k c)
    (h : Q' → Q) : V.HasDecks Q' k c := by
  intro n A _ hn hA
  obtain ⟨D, hd⟩ := hv hn hA
  exact ⟨D, { hd with quant := hd.quant ∘ h }⟩
lemma Vertex.Ready.mono {V : Vertex K ι} (hv : V.Ready Q)
    (h : Q' → Q) : V.Ready Q' := by
  intro k
  obtain ⟨c, hc, hv'⟩ := hv k
  exact ⟨c, hc, hv'.mono h⟩
end OAI361461.Drive
end
end
end
section
section
namespace OAI361461.Curves
public abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ
@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl
lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl
public abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))
end OAI361461.Curves
end
end
section
section
noncomputable section
namespace OAI361461.Analytic
open Set Topology Filter
open scoped ContDiff
public abbrev Cn (n : ℕ) := Fin n → ℂ
public inductive Reg where
| smooth
| hol
deriving DecidableEq
namespace Reg
public instance : PartialOrder Reg where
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
public def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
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
public def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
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
public class Plots (X : Type*) [TopologicalSpace X] where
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
alias const := Plots.const
alias mono := Plots.mono
alias precomp := Plots.precomp
end Plots.PlotAt
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]
public def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t
public abbrev SmoothAt (f : X → Y) (x : X) : Prop := RegAt Reg.smooth f x
public abbrev HolAt (f : X → Y) (x : X) : Prop := RegAt Reg.hol f x
public def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x
public abbrev SmoothOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.smooth f s
public abbrev HolOn (f : X → Y) (s : Set X) : Prop := RegOn Reg.hol f s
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
lemma smoothAt (h : RegAt k f x) : SmoothAt f x := h.mono (Reg.smooth_le k)
lemma of_holAt (h : HolAt f x) : RegAt k f x := h.mono (Reg.le_hol k)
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
lemma fun_comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (fun y => g (f y)) x :=
  hg.comp hf
lemma regOn (h : RegAt k f x) : ∃ s ∈ 𝓝 x, RegOn k f s :=
  ⟨{y | RegAt k f y}, h.eventually, fun _ hy => hy⟩
end RegAt
lemma isOpen_regAt : IsOpen {x | RegAt k f x} :=
  isOpen_iff_mem_nhds.2 fun _ h => RegAt.eventually h
lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩
lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩
variable {s t : Set X} {u : Set Y}
namespace RegOn
protected lemma regAt (h : RegOn k f s) (hx : x ∈ s) : RegAt k f x := h hx
protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt
protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)
protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le
protected lemma smoothOn (h : RegOn k f s) : SmoothOn f s := h.of_le (Reg.smooth_le k)
lemma congr' (h : RegOn k f s) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] f') : RegOn k f' s :=
  fun _ hx => (h hx).congr (he _ hx)
protected lemma congr (h : RegOn k f s) (hs : IsOpen s) (he : EqOn f f' s) : RegOn k f' s :=
  h.congr' fun _ hx => (hs.eventually_mem hx).mono fun _ hy => he hy
protected lemma comp (hg : RegOn k g u) (hf : RegOn k f s) (hm : MapsTo f s u) :
    RegOn k (g ∘ f) s :=
  fun _ hx => (hg (hm hx)).comp (hf hx)
end RegOn
lemma regOn_const {c : Y} : RegOn k (fun _ => c) s := fun _ _ => regAt_const
lemma regOn_id : RegOn k id s := fun _ _ => regAt_id
section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)
public def Plots.initial : Plots A where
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
public def Plots.induced : Plots A :=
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
public instance {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val
lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))
lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val
lemma RegAt.subtype_val {p : Y → Prop} {h : X → Subtype p} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : Y)) x := regAt_subtype.mp hh
lemma RegAt.subtype_mk {p : Y → Prop} (hf : RegAt k f x) (hp : ∀ x, p (f x)) :
    RegAt k (fun x => (⟨f x, hp x⟩ : Subtype p)) x :=
  regAt_subtype.mpr hf
lemma RegAt.restrict (hf : RegAt k f x) (hx : x ∈ s) :
    RegAt k (s.domRestrict f) ⟨x, hx⟩ :=
  hf.comp (f := Subtype.val) regAt_subtype_val
end Subtype
public instance : Plots (X × Y) where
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
lemma RegAt.fst {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh
lemma RegAt.snd {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh
lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩
lemma regAt_prod {h : X → Y × Z} :
    RegAt k h x ↔ RegAt k (fun x => (h x).1) x ∧ RegAt k (fun x => (h x).2) x :=
  ⟨fun hh => ⟨hh.fst, hh.snd⟩, fun hh => hh.1.prodMk hh.2⟩
section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}
public instance : Plots (∀ i, T i) :=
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
public class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x
public class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x
export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)
section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
public def Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear
public instance : @IsSmoothModel E _ _ (Plots.ofReal E) := by
  let := Plots.ofReal E
  exact { plotAt_smooth := .rfl }
variable [NormedSpace ℂ E] [CompleteSpace E]
public def Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp
public instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }
end
public instance : Plots ℂ := Plots.ofComplex ℂ
public instance : IsHolModel ℂ := isHolModel_ofComplex ℂ
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol
public instance [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩
public instance [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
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
public instance [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]
public instance [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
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
public instance : Plots ℝ := Plots.induced Complex.ofReal
lemma regAt_ofReal_iff {h : X → ℝ} :
    RegAt k (fun x => (h x : ℂ)) x ↔ RegAt k h x :=
  (regAt_induced_iff _ Complex.isometry_ofReal.isEmbedding.isInducing).symm
lemma RegAt.ofReal {h : X → ℝ} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : ℂ)) x := regAt_ofReal_iff.mpr hh
public instance : IsSmoothModel ℝ where
  plotAt_smooth := by
    intro n p t
    rw [← regAt_cn, ← regAt_ofReal_iff, regAt_cn, plotAt_smooth]
    exact ⟨fun h => (SmoothNear.of_contDiff Complex.reCLM.contDiff).comp h,
      fun h => (SmoothNear.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩
lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))
lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt
section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}
lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))
lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : HolAt f x :=
  ModelRegAt.regAt h
end
end OAI361461.Analytic
end
end
end
section
section
noncomputable section
namespace OAI361461.Analytic
open Set Topology Filter
open scoped ContDiff
variable {k : Reg}
public structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x
@[simp] theorem _simp_1e5e_proj_inc_1.{_su0} : ∀ {E : Type _su0} [inst : NormedAddCommGroup.{_su0} E] [inst_1 : NormedSpace.{0, _su0} ℝ E] (self : OAI361461.Analytic.CnSplit.{_su0} E) (x : E), Eq.{_su0 + 1} ((OAI361461.Analytic.CnSplit.proj.{_su0} self) ((OAI361461.Analytic.CnSplit.inc.{_su0} self) x)) x := @_root_.OAI361461.Analytic.CnSplit.proj_inc.{_su0}
public def CnSplit.ofFiniteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CnSplit E :=
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let i : (Fin n → ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let p : Cn n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  ⟨n, i.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp p, e.symm_apply_apply⟩
section Model
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}
section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]
lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff
variable [FiniteDimensional ℝ E]
lemma RegAt.smoothNear (hf : RegAt k f x) : SmoothNear f x := by
  let S := CnSplit.ofFiniteDimensional E
  have h : SmoothNear (f ∘ S.proj) (S.inc x) :=
    plotAt_smooth.mp (((S.proj_inc x).symm ▸ hf.smoothAt : SmoothAt f (S.proj (S.inc x))).comp
      (smoothAt_clm S.proj)).plotAt
  refine (h.comp (.of_contDiff S.inc.contDiff)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg f (S.proj_inc y)
lemma RegAt.contDiffAt (hf : RegAt k f x) : ContDiffAt ℝ ∞ f x :=
  hf.smoothNear.contDiffAt
lemma RegAt.differentiableAt (hf : RegAt k f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)
lemma smoothAt_iff : SmoothAt f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  ⟨RegAt.smoothNear, SmoothNear.smoothAt⟩
lemma RegOn.contDiffOn {s : Set E} (hf : RegOn k f s) : ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf hx).contDiffAt.contDiffWithinAt
lemma smoothOn_iff {s : Set E} (hs : IsOpen s) :
    SmoothOn f s ↔ ContDiffOn ℝ ∞ f s :=
  ⟨RegOn.contDiffOn, fun hf _ hx => smoothAt_iff.mpr <|
    (hs.eventually_mem hx).mono fun _ hy => hf.contDiffAt (hs.mem_nhds hy)⟩
lemma forall_smoothAt : (∀ x, SmoothAt f x) ↔ ContDiff ℝ ∞ f := by
  rw [← contDiffOn_univ, ← smoothOn_iff isOpen_univ]
  exact ⟨fun h _ _ => h _, fun h _ => h (mem_univ _)⟩
end Smooth
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))
lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt
lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt
variable [FiniteDimensional ℂ E]
lemma RegAt.analyticAt (hf : HolAt f x) : AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf' : HolAt f (e.symm (e x)) := by simpa using hf
  have h : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))
lemma RegOn.analyticOnNhd {s : Set E} (hf : HolOn f s) : AnalyticOnNhd ℂ f s :=
  fun _ hx => (hf hx).analyticAt
variable [CompleteSpace F]
lemma holAt_iff : HolAt f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt, holAt_of_analyticAt⟩
lemma holOn_iff {s : Set E} : HolOn f s ↔ AnalyticOnNhd ℂ f s :=
  ⟨RegOn.analyticOnNhd, fun hf _ hx => holAt_iff.mpr (hf _ hx)⟩
end Model
public class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y
public class RegNeg (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Neg Y] : Prop where
  regAt_neg {y : Y} : RegAt k Neg.neg y
public class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y
public class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y
public class RegSMul (k : Reg) (R Y : Type*) [TopologicalSpace R] [Plots R]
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
protected lemma sub [AddGroup Y] [RegAdd k Y] [RegNeg k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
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
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
end RegAt
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]
section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]
public instance : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd
public instance : RegNeg k E where
  regAt_neg := regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg
public instance : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E] : RegSMul k A E where
  regAt_smul := regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd
end Complex
variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]
public instance : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)
public instance : RegNeg .smooth E where
  regAt_neg := smoothAt_of_contDiff contDiff_id.neg
public instance : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)
public instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] : RegSMul .smooth A E where
  regAt_smul := smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)
end
public instance : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt
public instance : RegAdd k ℝ where
  regAt_add := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal
public instance : RegNeg k ℝ where
  regAt_neg := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg
public instance : RegMul k ℝ where
  regAt_mul := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal
public instance : RegInv₀ k ℝ where
  regAt_inv h := by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)
public instance : RegSMul k ℝ ℝ where
  regAt_smul := RegMul.regAt_mul
public instance (priority := 900) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] : RegSMul k ℝ E where
  regAt_smul := by
    intro y
    have h : RegAt k (fun z : ℝ × E => (z.1 : ℂ) • z.2) y := regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)
lemma RegAt.re {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).re) x :=
  (smoothAt_clm Complex.reCLM).comp hf
lemma RegAt.im {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).im) x :=
  (smoothAt_clm Complex.imCLM).comp hf
lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI361461.Analytic
end
end
end
section
section
namespace OAI361461
variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]
public structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r
namespace Sol
variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
public instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl
public instance : RingHomClass (Sol ι A) A L where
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
public def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩
@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl
public def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl
@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl
public def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩
@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl
public def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩
@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl
public def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩
@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl
section Topology
open Topology
variable [TopologicalSpace L]
public instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance
theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩
public instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space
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
public def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight
@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl
public noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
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
public noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext; intro v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro _; simp
public noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simpa only [map_zero] using continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)
end Tensor
end Sol
end OAI361461
end
end
section
section
noncomputable section
open Topology Filter OAI361461.Analytic
namespace OAI361461.Sol
variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  {ι : R →+* ℂ}
  {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {k : Reg}
public instance : Plots (Sol ι A) :=
  Plots.induced (fun y => (y : A → ℂ))
theorem regAt_coe_iff {f : X → Sol ι A} :
    OAI361461.Analytic.RegAt k (fun x => (f x : A → ℂ)) x ↔ OAI361461.Analytic.RegAt k f x :=
  (regAt_induced_iff _ isEmbedding.isInducing).symm
theorem regAt_iff {f : X → Sol ι A} :
    OAI361461.Analytic.RegAt k f x ↔ ∀ᶠ y in 𝓝 x, ∀ a : A, OAI361461.Analytic.RegAt k (fun x => f x a) y :=
  regAt_coe_iff.symm.trans regAt_pi'
theorem regOn_iff {f : X → Sol ι A} {s : Set X} (hs : IsOpen s) :
    RegOn k f s ↔ ∀ a : A, RegOn k (fun x => f x a) s :=
  ⟨fun h a _ hx => (regAt_iff.mp (h hx)).self_of_nhds a,
   fun h _ hx => regAt_iff.mpr <| (hs.eventually_mem hx).mono fun _ hy a => h a hy⟩
theorem regAt_apply (p : Sol ι A) (a : A) : OAI361461.Analytic.RegAt k (fun y => y a) p :=
  (regAt_coe_iff.mpr regAt_id).apply a
theorem regAt_comp (p : Sol ι B) (f : A →ₐ[R] B) :
    OAI361461.Analytic.RegAt k (fun y => y.comp f) p :=
  regAt_iff.mpr <| Eventually.of_forall fun _ a => regAt_apply _ (f a)
end OAI361461.Sol
end
end
end
section
section
noncomputable section
open KaehlerDifferential
namespace OAI361461.Curves
public class SmoothCurve (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop
    extends Algebra.Smooth k A where
  rankAtStalk : Module.rankAtStalk (R := A) Ω[A⁄k] = 1
public abbrev HdR (k A : Type*) [Field k] [CommRing A] [Algebra k A] :=
  Ω[A⁄k] ⧸ LinearMap.range (D k A).toLinearMap
public abbrev classOf (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Ω[A⁄k] →ₗ[k] HdR k A :=
  Submodule.mkQ _
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
open Set Topology Filter Analytic
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D] [Plots C] [Plots D]
  {p q : ℂ → C} {z : ℂ}
public structure FormLaws (v : (ℂ → C) → ℂ → ℂ) : Prop where
  analytic {p : ℂ → C} {z : ℂ} : HolAt p z → AnalyticAt ℂ (v p) z
  congr {p q : ℂ → C} {z : ℂ} : HolAt p z → p =ᶠ[𝓝 z] q → v p z = v q z
  comp {p : ℂ → C} {f : ℂ → ℂ} {z : ℂ} :
    HolAt p (f z) → AnalyticAt ℂ f z →
    v (p ∘ f) z = v p (f z) * deriv f z
variable (C) in
public def formSubmodule : Submodule ℂ ((ℂ → C) → ℂ → ℂ) where
  carrier := {v | FormLaws v ∧ ∀ ⦃p z⦄, ¬ HolAt p z → v p z = 0}
  zero_mem' :=
    ⟨⟨fun _ => analyticAt_const, fun _ _ => rfl, fun _ _ => by simp⟩, fun _ _ _ => rfl⟩
  add_mem' {v w} h k :=
    ⟨⟨fun hp => (h.1.analytic hp).add (k.1.analytic hp),
      fun hp e => congrArg₂ (· + ·) (h.1.congr hp e) (k.1.congr hp e),
      fun hp hf => by simp only [Pi.add_apply, h.1.comp hp hf, k.1.comp hp hf, add_mul]⟩,
      fun _ _ hp => by simp only [Pi.add_apply, h.2 hp, k.2 hp, add_zero]⟩
  smul_mem' c _ h :=
    ⟨⟨fun hp => analyticAt_const.mul (h.1.analytic hp),
      fun hp e => congrArg (c * ·) (h.1.congr hp e),
      fun hp hf => by simp only [Pi.smul_apply, h.1.comp hp hf, smul_eq_mul, mul_assoc]⟩,
      fun _ _ hp => by simp only [Pi.smul_apply, h.2 hp, smul_zero]⟩
public def OneForm (C : Type*) [TopologicalSpace C] [Plots C] : Type _ := formSubmodule C
deriving AddCommGroup, Module ℂ
namespace OneForm
public def eval (ω : OneForm C) : (ℂ → C) → ℂ → ℂ := ω.1
variable (ω η : OneForm C)
theorem laws : FormLaws ω.eval := ω.2.1
theorem analytic (hp : HolAt p z) : AnalyticAt ℂ (ω.eval p) z :=
  ω.laws.analytic hp
theorem congr (hp : HolAt p z) (e : p =ᶠ[𝓝 z] q) :
    ω.eval p z = ω.eval q z := ω.laws.congr hp e
theorem comp {f : ℂ → ℂ} (hp : HolAt p (f z)) (hf : AnalyticAt ℂ f z) :
    ω.eval (p ∘ f) z = ω.eval p (f z) * deriv f z :=
  ω.laws.comp hp hf
theorem eval_zero_of_not (hp : ¬ HolAt p z) : ω.eval p z = 0 := ω.2.2 hp
theorem ext (h : ∀ p z, HolAt p z → ω.eval p z = η.eval p z) : ω = η := by
  apply Subtype.ext
  funext p z
  change ω.eval p z = η.eval p z
  by_cases hp : HolAt p z
  · exact h p z hp
  · rw [ω.eval_zero_of_not hp, η.eval_zero_of_not hp]
@[simp] theorem zero_eval : (0 : OneForm C).eval p z = 0 := rfl
@[simp] theorem add_eval : (ω + η).eval p z = ω.eval p z + η.eval p z := rfl
@[simp] theorem neg_eval : (-ω).eval p z = -ω.eval p z := rfl
@[simp] theorem smul_eval (c : ℂ) : (c • ω).eval p z = c * ω.eval p z := rfl
@[simp] theorem sub_eval : (ω - η).eval p z = ω.eval p z - η.eval p z := rfl
public def evalₗ (p : ℂ → C) (z : ℂ) : OneForm C →ₗ[ℂ] ℂ where
  toFun ω := ω.eval p z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem evalₗ_apply : evalₗ p z ω = ω.eval p z := rfl
open Classical in
public def ofLaws (v : (ℂ → C) → ℂ → ℂ) (h : FormLaws v) : OneForm C :=
  ⟨fun p z => if HolAt p z then v p z else 0, ⟨{
    analytic := fun hp => (h.analytic hp).congr (hp.eventually.mono fun _ h' => (if_pos h').symm)
    congr := fun hp e => by rw [if_pos hp, if_pos (hp.congr e), h.congr hp e]
    comp := fun hp hf => by
      rw [if_pos (hp.comp (holAt_of_analyticAt hf)), if_pos hp, h.comp hp hf]
  }, fun _ _ hp => if_neg hp⟩⟩
theorem ofLaws_eval (v : (ℂ → C) → ℂ → ℂ) (h : FormLaws v) (hp : HolAt p z) :
    (ofLaws v h).eval p z = v p z := by
  classical
  exact if_pos hp
section
variable (f : C → ℂ) (hf : ∀ x, HolAt f x)
public def d (hf : ∀ x, HolAt f x) : OneForm C :=
  ofLaws (fun p => deriv (f ∘ p)) {
    analytic := fun hp => ((hf _).comp hp).analyticAt.deriv
    congr := fun _ e => (e.fun_comp f).deriv_eq
    comp := fun {_ _ z} hp hg =>
      deriv_comp z ((hf _).comp hp).analyticAt.differentiableAt hg.differentiableAt
  }
theorem d_eval (hp : HolAt p z) : (d f hf).eval p z = deriv (f ∘ p) z :=
  ofLaws_eval _ _ hp
public def mul (f : C → ℂ) (hf : ∀ x, HolAt f x) (ω : OneForm C) : OneForm C :=
  ofLaws (fun p z => f (p z) * ω.eval p z) {
    analytic := fun hp => ((hf _).comp hp).analyticAt.mul (ω.analytic hp)
    congr := fun hp e => by rw [ω.congr hp e, e.self_of_nhds]
    comp := fun hp hg => by rw [ω.comp hp hg, mul_assoc]; rfl
  }
@[simp] theorem mul_eval : (mul f hf ω).eval p z = f (p z) * ω.eval p z := by
  by_cases hp : HolAt p z
  · exact ofLaws_eval _ _ hp
  · rw [eval_zero_of_not _ hp, eval_zero_of_not _ hp, mul_zero]
public def ofFun (f g : C → ℂ) (hf : ∀ x, HolAt f x) (hg : ∀ x, HolAt g x) : OneForm C :=
  mul f hf (d g hg)
end
public def pull (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) : OneForm C :=
  ofLaws (fun p => ω.eval (f ∘ p)) {
    analytic := fun hp => ω.analytic ((hf _).comp hp)
    congr := fun hp e => ω.congr ((hf _).comp hp) (e.fun_comp _)
    comp := fun hp hg => ω.comp ((hf _).comp hp) hg
  }
theorem pull_eval (f : C → D) (hf : ∀ x, HolAt f x) (ω : OneForm D) (hp : HolAt p z) :
    (pull f hf ω).eval p z = ω.eval (f ∘ p) z :=
  ofLaws_eval _ _ hp
end OneForm
end OAI361461.Curves
namespace OAI361461.Curves
open OneForm Analytic KaehlerDifferential
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (ι : k →+* ℂ)
theorem analytic_eval {ι : k →+* ℂ} {p : ℂ → Sol ι A} {z} (hp : HolAt p z) (a : A) :
    AnalyticAt ℂ (fun t => p t a) z :=
  ((Sol.regAt_apply _ a).comp hp).analyticAt
section
local instance : Module k (OneForm (Sol ι A)) := Module.compHom _ ι
local instance : SMul A (OneForm (Sol ι A)) :=
  ⟨fun a => OneForm.mul _ (fun x => x.regAt_apply a)⟩
private theorem eval_smul_left (a : A) (ω : OneForm (Sol ι A)) (p z) :
    (a • ω).eval p z = p z a * ω.eval p z :=
  mul_eval ..
local instance : Module A (OneForm (Sol ι A)) where
  one_smul _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
  mul_smul _ _ _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left, mul_assoc]
  add_smul _ _ _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left, add_mul]
  zero_smul _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
  smul_add _ _ _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left, mul_add]
  smul_zero _ := by apply OneForm.ext; intro _ _ _; simp [eval_smul_left]
local instance : IsScalarTower k A (OneForm (Sol ι A)) :=
  .of_algebraMap_smul fun r ω => by
    change _ = ι r • ω
    apply OneForm.ext; intro _ _ _
    simp [eval_smul_left]
public def oneFormDerivation : Derivation k A (OneForm (Sol ι A)) where
  toFun a := d _ (fun x => x.regAt_apply a)
  map_add' a b := by
    apply OneForm.ext; intro p z hp
    simp only [add_eval, d_eval _ _ hp, Function.comp_def, map_add]
    exact deriv_fun_add (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt
  map_smul' r a := by
    change _ = ι r • d _ _
    apply OneForm.ext; intro p z hp
    simp only [smul_eval, d_eval _ _ hp, Function.comp_def, Sol.map_smul]
    exact deriv_const_mul _ (analytic_eval hp a).differentiableAt
  map_one_eq_zero' := by
    apply OneForm.ext; intro p z hp
    simp [d_eval _ _ hp, Function.comp_def]
  leibniz' a b := by
    apply OneForm.ext; intro p z hp
    simp only [add_eval, LinearMap.coe_mk, AddHom.coe_mk, eval_smul_left, d_eval _ _ hp,
      Function.comp_def, map_mul]
    rw [deriv_fun_mul (analytic_eval hp a).differentiableAt (analytic_eval hp b).differentiableAt,
      add_comm, mul_comm _ (p z b)]
public def oneForm : Ω[A⁄k] →ₛₗ[ι] OneForm (Sol ι A) where
  toFun := (oneFormDerivation ι).liftKaehlerDifferential
  map_add' := map_add _
  map_smul' r := ((oneFormDerivation ι).liftKaehlerDifferential.restrictScalars k).map_smul r
theorem oneForm_D (a : A) :
    oneForm ι (D k A a) = d _ (fun x => x.regAt_apply a) :=
  (oneFormDerivation ι).liftKaehlerDifferential_comp_D a
theorem oneForm_smul (a : A) (ω : Ω[A⁄k]) :
    oneForm ι (a • ω) = OneForm.mul _ (fun x => x.regAt_apply a) (oneForm ι ω) :=
  (oneFormDerivation ι).liftKaehlerDifferential.map_smul a ω
end
theorem oneForm_eval_D {p : ℂ → Sol ι A} {z : ℂ} (hp : HolAt p z) (a : A) :
    (oneForm ι (D k A a)).eval p z = deriv (fun t => p t a) z := by
  rw [oneForm_D, d_eval _ _ hp]
  rfl
theorem oneForm_eval_smul (a : A) (ω : Ω[A⁄k]) (p z) :
    (oneForm ι (a • ω)).eval p z = p z a * (oneForm ι ω).eval p z := by
  rw [oneForm_smul, OneForm.mul_eval]
theorem differential_induction {motive : Ω[A⁄k] → Prop}
    (d : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (a : A) b, motive b → motive (a • b)) (ω : Ω[A⁄k]) :
    motive ω := by
  have h : ω ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact d a
  | zero => simpa using d 0
  | add _ _ _ _ h₁ h₂ => exact add _ _ h₁ h₂
  | smul _ _ _ h => exact smul _ _ h
theorem oneForm_map {L B : Type*} [CommRing L] [CommRing B]
    [Algebra L B] [Algebra A B] [Algebra k L] [Algebra k B]
    [IsScalarTower k A B] [IsScalarTower k L B] [SMulCommClass L A B]
    (κ : L →+* ℂ)
    (f : Sol κ B → Sol ι A) (hf : ∀ x, HolAt f x)
    (hf' : ∀ x a, f x a = x (algebraMap A B a)) (ω : Ω[A⁄k]) :
    oneForm κ (KaehlerDifferential.map k L A B ω) = pull f hf (oneForm ι ω) := by
  apply OneForm.ext; intro p z hp
  rw [pull_eval _ _ _ hp]
  induction ω using differential_induction with
  | d a =>
    rw [map_D, oneForm_eval_D _ hp, oneForm_eval_D _ ((hf _).comp hp)]
    simp only [Function.comp_apply, hf']
  | add _ _ h₁ h₂ => simp only [map_add, add_eval, h₁, h₂]
  | smul a ω h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul B a, oneForm_eval_smul, oneForm_eval_smul, h]
    simp only [Function.comp_apply, hf']
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open Set Topology Filter
namespace OAI361461.Curves
open Analytic
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z : C}
public abbrev PathFn (x : C) (A : Type*) := ∀ ⦃y : C⦄, πpath x y → A
variable {A B : Type*} {F : PathFn x A} {g : C → A} {γ : πpath x y}
public def Continues (F : PathFn x A) (γ : πpath x y) (g : C → A) : Prop :=
  ∃ U ∈ 𝓝 y, ∀ ⦃z : C⦄ (p : Path y z), (∀ t, p t ∈ U) → F (γ.trans (.mk p)) = g z
namespace Continues
theorem self (h : Continues F γ g) : g y = F γ := by
  obtain ⟨U, hU, h⟩ := h
  have := (h (Path.refl y) (fun _ => mem_of_mem_nhds hU)).symm
  simpa using this
theorem congr (h : Continues F γ g) {g' : C → A} (e : g =ᶠ[𝓝 y] g') :
    Continues F γ g' := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨_, inter_mem hU e, fun z p hp =>
    (h p (fun t => (hp t).1)).trans ?_⟩
  simpa using (hp 1).2
theorem comp (h : Continues F γ g) (f : A → B) :
    Continues (fun _ δ => f (F δ)) γ (fun x => f (g x)) := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨U, hU, fun _ p hp => congrArg f (h p hp)⟩
theorem comp₂ {E : Type*} {F' : PathFn x B} {g' : C → B}
    (h : Continues F γ g) (h' : Continues F' γ g') (f : A → B → E) :
    Continues (fun _ δ => f (F δ) (F' δ)) γ (fun x => f (g x) (g' x)) := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  exact ⟨U ∩ V, inter_mem hU hV, fun _ p hp =>
    congrArg₂ f (h p (fun t => (hp t).1)) (h' p (fun t => (hp t).2))⟩
theorem unique [LocallyPathConnectedSpace C] {g' : C → A}
    (h : Continues F γ g) (h' : Continues F γ g') :
    g =ᶠ[𝓝 y] g' := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  filter_upwards [pathComponentIn_mem_nhds (inter_mem hU hV)] with z hz
  obtain ⟨p, hp⟩ := hz
  exact (h p (fun t => (hp t).1)).symm.trans (h' p (fun t => (hp t).2))
theorem propagate (h : Continues F γ g) :
    ∃ U ∈ 𝓝 y, ∀ ⦃z⦄ (p : Path y z), (∀ t, p t ∈ U) →
      Continues F (γ.trans (.mk p)) g := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨U, hUV, hU, hy⟩ := mem_nhds_iff.mp hV
  refine ⟨U, hU.mem_nhds hy, fun z p hp =>
    ⟨U, hU.mem_nhds (by simpa using hp 1), fun t q hq => ?_⟩⟩
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  apply h
  rw [← range_subset_iff, Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq) |>.trans hUV
theorem exists_eventually [LocallyPathConnectedSpace C] (h : Continues F γ g) :
    ∀ᶠ z in 𝓝 y, ∃ δ : πpath y z, Continues F (γ.trans δ) g := by
  obtain ⟨U, hU, hu⟩ := h.propagate
  filter_upwards [pathComponentIn_mem_nhds hU] with z hz
  obtain ⟨p, hp⟩ := hz
  exact ⟨_, hu p hp⟩
end Continues
section
variable {T : Type*} [TopologicalSpace T] {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
public def BranchAt (p : T → C) (q : ∀ t, πpath x (p t)) (t : T) : Prop :=
  ∀ U ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, ∃ r : Path (p t) (p s),
    (∀ u, r u ∈ U) ∧ q s = (q t).trans (.mk r)
theorem Continues.branch (h : Continues F (q t) g) (hq : BranchAt p q t) :
    ∀ᶠ s in 𝓝 t, F (q s) = g (p s) := by
  obtain ⟨U, hU, hu⟩ := h
  filter_upwards [hq U hU] with s hs
  obtain ⟨r, hr, eq⟩ := hs
  rw [eq, hu r hr]
theorem BranchAt.comp {S : Type*} [TopologicalSpace S] {f : S → T} {s}
    (hq : BranchAt p q (f s)) (hf : ContinuousAt f s) :
    BranchAt (p ∘ f) (fun s => q (f s)) s :=
  fun U hU => hf.tendsto.eventually (hq U hU)
theorem BranchAt.trans (hq : BranchAt p q t) (γ : πpath y x) :
    BranchAt p (fun t => γ.trans (q t)) t := by
  intro U hU
  filter_upwards [hq U hU] with s hs
  obtain ⟨r, hr, e⟩ := hs
  exact ⟨r, hr, by rw [e, Path.Homotopic.Quotient.trans_assoc]⟩
end
open unitInterval
theorem branchAt_subpath (p : Path x y) (a t : I) :
    BranchAt p (fun s => .mk (p.subpath a s)) t := by
  intro U hU
  have hc : Continuous (fun z : I × I => p.subpath t z.1 z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᶠ s in 𝓝 t, ∀ u ∈ (univ : Set I), p.subpath t s u ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto (t, u)).eventually (by simpa [Path.subpath_self] using hU)
  filter_upwards [h] with s hs
  refine ⟨p.subpath t s, fun u => hs u trivial, ?_⟩
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩).symm
theorem full_subpath_induction {motive : ∀ {x y : C}, Path x y → Prop}
    (h : ∀ ⦃x y⦄ (p : Path x y), motive (p.subpath 0 1)) (p : Path x y) : motive p := by
  have step : ∀ {a b} (hx : a = x) (hy : b = y), motive (p.cast hx hy) → motive p := by
    rintro _ _ rfl rfl; exact id
  have := h p
  rw [Path.subpath_zero_one] at this
  exact step _ _ this
theorem PathFn.constant
    (h : ∀ ⦃y⦄ (γ : πpath x y), Continues F γ (fun _ => F γ)) :
    F γ = F (.refl x) := by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    induction p using full_subpath_induction with
    | _ p =>
      have hl : IsLocallyConstant (fun t => F (.mk (p.subpath 0 t))) :=
        (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
          (h _).branch (branchAt_subpath p 0 t)
      simpa [Path.subpath_self] using hl.apply_eq_of_preconnectedSpace 1 0
variable [Plots C]
public def HasPathDerivAt (F : PathFn x ℂ) (γ : πpath x y) (ω : (ℂ → C) → ℂ → ℂ) : Prop :=
  ∃ g, Continues F γ g ∧ ∀ ⦃p z⦄, p z = y → HolAt p z →
    HasDerivAt (fun t => g (p t)) (ω p z) z
namespace HasPathDerivAt
variable {F G : PathFn x ℂ} {ω η : (ℂ → C) → ℂ → ℂ}
protected theorem congr (h : HasPathDerivAt F γ ω)
    (he : ∀ p z, p z = y → HolAt p z → ω p z = η p z) : HasPathDerivAt F γ η := by
  obtain ⟨g, hg, d⟩ := h
  exact ⟨g, hg, fun p z e hp => he p z e hp ▸ d e hp⟩
protected theorem const (γ : πpath x y) (c : ℂ) :
    HasPathDerivAt (fun _ _ => c) γ (fun _ _ => 0) :=
  ⟨fun _ => c, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun _ _ _ _ => hasDerivAt_const ..⟩
protected theorem add (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ + G δ) γ (fun p z => ω p z + η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· + ·), fun _ _ e hp => (dg e hp).add (df e hp)⟩
protected theorem sub (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ - G δ) γ (fun p z => ω p z - η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· - ·), fun _ _ e hp => (dg e hp).sub (df e hp)⟩
protected theorem mul (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ * G δ) γ (fun p z => ω p z * G γ + F γ * η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  refine ⟨_, hg.comp₂ hf (· * ·), fun p z e hp => ?_⟩
  simpa only [e, hf.self, hg.self] using! (dg e hp).mul (df e hp)
protected theorem mul_const (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => F δ * c) γ (fun p z => ω p z * c) := by
  simpa using h.mul (.const γ c)
protected theorem const_mul (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => c * F δ) γ (fun p z => c * ω p z) := by
  simpa using (HasPathDerivAt.const γ c).mul h
protected theorem sum {ι : Type*} {F : ι → PathFn x ℂ} {ω : ι → (ℂ → C) → ℂ → ℂ}
    {s : Finset ι} (h : ∀ i ∈ s, HasPathDerivAt (F i) γ (ω i)) :
    HasPathDerivAt (fun _ δ => ∑ i ∈ s, F i δ) γ (fun p z => ∑ i ∈ s, ω i p z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .const ..
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))
theorem deriv [LocallyPathConnectedSpace C] (h : HasPathDerivAt F γ ω)
    {g : C → ℂ} (hg : Continues F γ g)
    {p : ℂ → C} {t} (hp : HolAt p t) (e : p t = y) :
    HasDerivAt (fun u => g (p u)) (ω p t) t := by
  obtain ⟨f, hf, df⟩ := h
  apply (df e hp).congr_of_eventuallyEq
  exact hp.continuousAt.tendsto.eventually (e ▸ hg.unique hf)
theorem branch {p : ℂ → C} {q : ∀ t, πpath x (p t)} {t : ℂ}
    (h : HasPathDerivAt F (q t) ω) (hp : HolAt p t) (hq : BranchAt p q t) :
    HasDerivAt (fun u => F (q u)) (ω p t) t := by
  obtain ⟨g, hg, d⟩ := h
  exact (d rfl hp).congr_of_eventuallyEq (hg.branch hq)
theorem along {δ : πpath y z} (h : HasPathDerivAt F (γ.trans δ) ω) :
    HasPathDerivAt (fun _ p => F (γ.trans p)) δ ω := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  exact ⟨g, ⟨U, hU, fun _ p hp => by
    beta_reduce
    rw [← Path.Homotopic.Quotient.trans_assoc, c p hp]⟩, d⟩
theorem map [Plots D] {f : C(C, D)} {F : PathFn (f x) ℂ} {ω : (ℂ → D) → ℂ → ℂ}
    (h : HasPathDerivAt F (γ.map f) ω) (hf : HolAt f y) :
    HasPathDerivAt (fun _ p => F (p.map f)) γ (fun p => ω (f ∘ p)) := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  refine ⟨g ∘ f, ⟨_, hf.continuousAt hU, fun _ p hp => ?_⟩, ?_⟩
  · beta_reduce
    have eq : (γ.trans (.mk p)).map f =
        (γ.map f).trans (.mk (p.map f.continuous)) := by
      clear c
      induction γ using Path.Homotopic.Quotient.ind with
      | _ _ =>
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
          Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map]
    rw [eq]
    exact c _ hp
  · rintro p t rfl hp
    exact d (p := f ∘ p) rfl (hf.comp hp)
end HasPathDerivAt
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open Set Topology
namespace OAI361461.Curves
namespace LocalSolve
variable {X : Type*} {S : X → Type*}
public structure IsDomain (ok : (∀ x, S x) → X → Prop) (U : Set X) : Prop where
  existence : ∀ x ∈ U, ∀ s : S x, ∃ f, (∀ y ∈ U, ok f y) ∧ f x = s
  uniqueness : ∀ {f g}, (∀ y ∈ U, ok f y) → (∀ y ∈ U, ok g y) →
    ∀ x ∈ U, f x = g x → ∀ y ∈ U, f y = g y
end LocalSolve
public structure LocalSolve (X : Type*) [TopologicalSpace X] (S : X → Type*) where
  ok : (∀ x, S x) → X → Prop
  domains : ∀ x U, IsOpen U → x ∈ U →
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ LocalSolve.IsDomain ok V
namespace LocalSolve
variable {X : Type*} [TopologicalSpace X] {S : X → Type*}
  (P : LocalSolve X S) {x y z : X} {U V : Set X} {f g : (x : X) → S x}
theorem eventually_eq (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) (hg : ∀ y ∈ U, P.ok g y)
    (hx : x ∈ U) (he : f x = g x) : ∀ᶠ y in 𝓝 x, f y = g y := by
  obtain ⟨V, hxV, hV, hVU, h⟩ := P.domains x U hU hx
  exact Filter.eventually_of_mem (hV.mem_nhds hxV)
    (h.uniqueness (fun y hy => hf y (hVU hy)) (fun y hy => hg y (hVU hy)) x hxV he)
public structure Space (P : LocalSolve X S) where
  base : X
  val : S base
public def proj : P.Space → X := Space.base
public def graph (f : ∀ x, S x) (x : X) : P.Space := ⟨x, f x⟩
public instance : TopologicalSpace P.Space where
  IsOpen W := ∀ (U : Set X), IsOpen U → ∀ f, (∀ y ∈ U, P.ok f y) →
    ∀ x ∈ U, P.graph f x ∈ W → ∀ᶠ y in 𝓝 x, P.graph f y ∈ W
  isOpen_univ := by simp
  isOpen_inter _ _ hw hw' _ hu _ hf _ hx h :=
    (hw _ hu _ hf _ hx h.1).and (hw' _ hu _ hf _ hx h.2)
  isOpen_sUnion _ h _ hu _ hf _ hx := by
    rintro ⟨s, hs, hxs⟩
    exact (h s hs _ hu _ hf _ hx hxs).mono fun _ hh => ⟨s, hs, hh⟩
theorem proj_continuous : Continuous P.proj := by
  apply continuous_def.2
  intro W hW U _ f _ x _ hx
  exact hW.mem_nhds hx
theorem graph_continuous (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    ContinuousOn (P.graph f) U := by
  rw [hU.continuousOn_iff]
  intro x hx
  rw [continuousAt_def]
  intro W hW
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.mp hW
  exact (hV U hU f hf x hx hxV).mono fun _ hh => hVW hh
theorem graph_open (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpen (P.graph f '' U) := by
  rintro V hV g hg x hx ⟨y, hy, h⟩
  have e : y = x := congrArg P.proj h
  subst y
  have hxfg : f x = g x := by simpa [graph] using h
  have he := P.eventually_eq (hU.inter hV)
    (fun y hy => hf y hy.1) (fun y hy => hg y hy.2) ⟨hy, hx⟩ hxfg
  filter_upwards [hU.mem_nhds hy, he] with y hy hef
  exact ⟨y, hy, by simp [graph, hef]⟩
theorem graph_isOpenMap (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpenMap (fun x : U => P.graph f x) := by
  intro V hV
  rw [← image_image]
  exact P.graph_open (hU.isOpenMap_subtype_val V hV)
    (by rintro _ ⟨x, _, rfl⟩; exact hf x x.property)
private lemma isOpenMap_pair {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (h : A × B → C) (hh : ∀ b, IsOpenMap fun a => h (a, b)) :
    IsOpenMap h := by
  intro U hU
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨⟨a, b⟩, ha, rfl⟩
  have hopen : IsOpen ((fun a => h (a, b)) '' ((fun a => (a, b)) ⁻¹' U)) :=
    hh b _ (hU.preimage (continuous_id.prodMk continuous_const))
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨a, ha, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, b), hu, rfl⟩
theorem covering : IsCoveringMap P.proj := by
  intro x
  obtain ⟨U, hx, hU, _, h⟩ := P.domains x univ isOpen_univ (mem_univ x)
  choose f hf hinit using h.existence x hx
  let j : U × S x → P.proj ⁻¹' U :=
    fun (y, s) => ⟨P.graph (f s) y, y.property⟩
  have hbij : Function.Bijective j := by
    constructor
    · rintro ⟨y, s⟩ ⟨z, t⟩ he
      have eq : y = z := Subtype.ext (congrArg (P.proj ∘ Subtype.val) he)
      subst z
      have eq : f s y = f t y := by simpa [j, graph] using he
      have eq := h.uniqueness (hf s) (hf t) y y.property eq x hx
      simpa [hinit] using eq
    · rintro ⟨⟨y, t⟩, hy⟩
      obtain ⟨g, hg, hgy⟩ := h.existence y hy t
      refine ⟨(⟨y, hy⟩, g x), Subtype.ext ?_⟩
      change P.graph (f (g x)) y = _
      have eq := h.uniqueness (hf (g x)) hg x hx (hinit _) y hy
      simp [graph, eq, hgy]
  let : TopologicalSpace (S x) := ⊥
  have : DiscreteTopology (S x) := ⟨rfl⟩
  have hc : Continuous j := continuous_prod_of_discrete_right.2 fun s =>
    (P.graph_continuous hU (hf s)).domRestrict.subtype_mk _
  have ho : IsOpenMap j := isOpenMap_pair _ fun s =>
    (P.graph_isOpenMap hU (hf s)).subtype_mk _
  let e := (Equiv.ofBijective j hbij).toHomeomorphOfContinuousOpen hc ho
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := S x)
  refine ⟨inferInstance, U, hx, hU, hU.preimage P.proj_continuous, e.symm, ?_⟩
  intro t
  obtain ⟨a, rfl⟩ := e.surjective t
  rw [e.symm_apply_apply]
  rfl
public def fiber (x : X) : S x ≃ P.proj ⁻¹' {x} :=
  Equiv.ofBijective (fun s => ⟨⟨x, s⟩, rfl⟩) <| by
    constructor
    · intro a b he
      have h := congrArg Subtype.val he
      exact eq_of_heq (Space.mk.inj h).2
    · rintro ⟨⟨y, s⟩, hy⟩
      change y = x at hy
      subst y
      exact ⟨s, rfl⟩
public def transport (p : Path.Homotopic.Quotient x y) : S x ≃ S y :=
  (P.fiber x).trans ((Equiv.ofBijective _ (P.covering.monodromy_bijective p)).trans
    (P.fiber y).symm)
theorem fiber_transport (p : Path.Homotopic.Quotient x y) (s : S x) :
    P.fiber y (P.transport p s) = P.covering.monodromy p (P.fiber x s) := by simp [transport]
@[simp]
theorem transport_refl (x : X) (s : S x) :
    P.transport (.refl x) s = s := (P.fiber x).injective <| by
  rw [P.fiber_transport, P.covering.monodromy_refl, id_eq]
theorem transport_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (s : S x) :
    P.transport (p.trans q) s = P.transport q (P.transport p s) :=
  (P.fiber z).injective <| by
    rw [P.fiber_transport, P.covering.monodromy_trans_apply, P.fiber_transport, P.fiber_transport]
theorem transport_solution (p : Path x y) (hU : IsOpen U) (hp : ∀ t, p t ∈ U)
    (hf : ∀ y ∈ U, P.ok f y) : P.transport (.mk p) (f x) = f y := by
  let q : Path (P.graph f x) (P.graph f y) :=
    p.map' <| (P.graph_continuous hU hf).mono (by rintro _ ⟨t, rfl⟩; exact hp t)
  apply (P.fiber y).injective
  rw [P.fiber_transport]
  apply P.covering.monodromy_eq_of_map_eq (.mk q)
  erw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl
end LocalSolve
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Analytic
open Set Topology Filter
open scoped ContDiff
public structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target
public abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y
variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}
namespace RegChart
variable (e : RegChart k X Y)
public def coeFn : X → Y := e.toOpenPartialHomeomorph
public instance : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩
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
lemma smoothAt (hx : x ∈ e.source) : SmoothAt e x := (e.regAt hx).smoothAt
protected lemma continuousAt (hx : x ∈ e.source) : ContinuousAt e x :=
  (e.regAt hx).continuousAt
lemma map_nhds_eq (hx : x ∈ e.source) : Filter.map e (𝓝 x) = 𝓝 (e x) :=
  e.toOpenPartialHomeomorph.map_nhds_eq hx
lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)
lemma regAt_postcomp_iff (le : l ≤ k) {f : Z → X} {z : Z}
    (h : ∀ᶠ w in 𝓝 z, f w ∈ e.source) :
    RegAt l (e ∘ f) z ↔ RegAt l f z :=
  ⟨fun hf => (((e.symm_regAt (e.map_source h.self_of_nhds)).mono le).comp (f := e ∘ f) hf).congr
      (h.mono fun _ hw => e.left_inv hw),
    fun hf => ((e.regAt h.self_of_nhds).mono le).comp hf⟩
public def ofLE (le : l ≤ k) : RegChart l X Y :=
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
public def ofHomeomorph : RegChart k X Y :=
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
public def RegChart.ofPartialEquiv : RegChart k X Y where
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
public def Chart.subtype : Chart s X := by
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
lemma regAt_restrict {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) {f : X → Y} :
    RegAt k (s.domRestrict f) x ↔ RegAt k f (x : X) :=
  (Chart.subtype s ⟨_,x.2⟩).regAt_comp_iff (g := f) (x := x) (Reg.le_hol k)
    (mem_interior_iff_mem_nhds.mpr hs)
namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))
public def ofAtlas : Plots A :=
  initial (fun i => e i) (fun i => (e i).source)
public def chartOfAtlas
    (h : ∀ i j, RegOn k ((e j) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (e j).source))
    (i : I) : letI := ofAtlas e; RegChart k A (T i) := by
  letI := ofAtlas e
  refine ⟨e i, ?_, ?_⟩
  · exact regOn_initial (fun j => e j) (fun j => (e j).source) i
      (e i).open_source (e i).continuousOn
  · intro y hy
    exact regAt_initial (fun j => e j) (fun j => (e j).source)
      (((e i).open_target.eventually_mem hy).mono fun _ hz =>
        ⟨(e i).symm.continuousAt hz, fun j hj => h i j ⟨hz,hj⟩⟩)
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
public def fderivEquivOf (hx : x ∈ e.source)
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
public def fderivEquiv (hx : x ∈ e.source) : E ≃L[ℝ] F :=
  e.fderivEquivOf hx (e.regAt hx).differentiableAt
    (e.symm_regAt (e.map_source hx)).differentiableAt
lemma fderivEquiv_eq (hx : x ∈ e.source) :
    (e.fderivEquiv hx).toContinuousLinearMap = fderiv ℝ e x := rfl
end
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e : Chart E F)
public def fderivEquivC (hx : x ∈ e.source) : E ≃L[ℂ] F :=
  e.fderivEquivOf hx (e.regAt hx).analyticAt.differentiableAt
    (e.symm_regAt (e.map_source hx)).analyticAt.differentiableAt
lemma fderivEquivC_eq (hx : x ∈ e.source) :
    (e.fderivEquivC hx).toContinuousLinearMap = fderiv ℂ e x := rfl
end RegChart
namespace Chart
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)
public def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)
@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl
end Chart
end
public def HasDim (x : X) (n : ℕ) : Prop :=
  ∃ e : Chart X (Cn n), x ∈ e.source
public class CManifold (X : Type*) [TopologicalSpace X] [Plots X] : Prop where
  exists_dim (x : X) : ∃ n, HasDim x n
public def PureDim (X : Type*) [TopologicalSpace X] [Plots X] (n : ℕ) : Prop :=
  ∀ x : X, HasDim x n
public def cdim (x : X) : ℕ :=
  open scoped Classical in
  if h : ∃ n, HasDim x n then h.choose else 0
variable {n m : ℕ}
lemma PureDim.cManifold (h : PureDim X n) : CManifold X :=
  ⟨fun x => ⟨n, h x⟩⟩
lemma HasDim.eventually (h : HasDim x n) : ∀ᶠ z in 𝓝 x, HasDim z n := by
  obtain ⟨e,hx⟩ := h
  exact (e.open_source.eventually_mem hx).mono fun _ hz => ⟨e,hz⟩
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
lemma cdim_eventually [CManifold X] (x : X) : ∀ᶠ z in 𝓝 x, cdim z = cdim x :=
  (hasDim_cdim x).eventually.mono fun _ hz => hz.cdim_eq
lemma hasDim_iff [CManifold X] : HasDim x n ↔ cdim x = n :=
  ⟨HasDim.cdim_eq, fun h => h ▸ hasDim_cdim x⟩
section Model
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]
lemma pureDim_model : PureDim E (Module.finrank ℂ E) :=
  fun x => ⟨Chart.ofCLE (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv, mem_univ x⟩
public instance (priority := 100) : CManifold E :=
  (pureDim_model E).cManifold
lemma cdim_model (x : E) : cdim x = Module.finrank ℂ E := (pureDim_model E x).cdim_eq
end Model
lemma pureDim_cn (n : ℕ) : PureDim (Cn n) n :=
  fun x => ⟨RegChart.refl _ _, mem_univ x⟩
lemma pureDim_complex : PureDim ℂ 1 := by simpa using pureDim_model ℂ
lemma HasDim.prod (hx : HasDim x n) (hy : HasDim y m) : HasDim (x,y) (n+m) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨f,hy⟩ := hy
  apply ((e.prod f).hasDim_iff (x := (x,y)) ⟨hx,hy⟩).mp
  have hd : PureDim (Cn n × Cn m) (n + m) := by
    simpa only [Cn, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using
      pureDim_model (Cn n × Cn m)
  exact hd _
lemma PureDim.prod (h : PureDim X n) (h' : PureDim Y m) : PureDim (X × Y) (n+m) :=
  fun z => (h z.1).prod (h' z.2)
public instance [CManifold X] [CManifold Y] : CManifold (X × Y) :=
  ⟨fun z => ⟨_, (hasDim_cdim z.1).prod (hasDim_cdim z.2)⟩⟩
lemma cdim_prod [CManifold X] [CManifold Y] (z : X × Y) :
    cdim z = cdim z.1 + cdim z.2 :=
  ((hasDim_cdim z.1).prod (hasDim_cdim z.2)).cdim_eq
lemma hasDim_subtype {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) :
    HasDim x n ↔ HasDim (x : X) n :=
  ((Chart.subtype s ⟨_,x.2⟩).hasDim_iff (x := x) (mem_interior_iff_mem_nhds.mpr hs)).symm
lemma PureDim.subtype (h : PureDim X n) {s : Set X} (hs : IsOpen s) : PureDim s n :=
  fun x => (hasDim_subtype (hs.mem_nhds x.2)).mpr (h x)
lemma cManifold_subtype [CManifold X] {s : Set X} (hs : IsOpen s) : CManifold s :=
  ⟨fun x => ⟨_, (hasDim_subtype (hs.mem_nhds x.2)).mpr (hasDim_cdim _)⟩⟩
public instance [CManifold X] (s : TopologicalSpace.Opens X) : CManifold s :=
  cManifold_subtype s.isOpen
end OAI361461.Analytic
end
end
end
section
section
noncomputable section
open Set Topology Filter
namespace OAI361461.Curves
open Analytic
public class IsAnalyticCurve (C : Type*) [TopologicalSpace C] [Plots C] : Prop where
  charts (x : C) : ∃ e : Chart C ℂ, x ∈ e.source
variable {C : Type*} [TopologicalSpace C] [Plots C]
public instance : IsAnalyticCurve ℂ := ⟨fun _ => ⟨RegChart.refl .., mem_univ _⟩⟩
theorem isAnalyticCurve_iff : IsAnalyticCurve C ↔ PureDim C 1 := by
  constructor
  · intro h x
    obtain ⟨e, hx⟩ := h.charts x
    exact (e.hasDim_iff hx).mp (pureDim_complex _)
  · intro h
    constructor
    intro x
    obtain ⟨e, hx⟩ := h x
    obtain ⟨L : Cn 1 ≃L[ℂ] ℂ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℂ) (E := Cn 1) (F := ℂ) (by simp [Cn])
    refine ⟨e.trans (Chart.ofCLE L), ?_⟩
    simpa using hx
namespace IsAnalyticCurve
theorem of_isOpen [h : IsAnalyticCurve C] {U : Set C} (hU : IsOpen U) :
    IsAnalyticCurve U :=
  isAnalyticCurve_iff.mpr ((isAnalyticCurve_iff.mp h).subtype hU)
variable [IsAnalyticCurve C]
theorem disk (x : C) {U : Set C} (hU : U ∈ 𝓝 x) :
    ∃ (e : Chart C ℂ) (r : ℝ), x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = Metric.ball (e x) r := by
  obtain ⟨f, hx⟩ := charts x
  have hf : f.target ∩ (f.symm ⁻¹' U) ∈ 𝓝 (f x) := inter_mem
    (f.open_target.mem_nhds (f.map_source hx))
    ((f.symm.continuousAt (f.map_source hx)) (by rwa [f.left_inv hx]))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨(f.symm.restr (Metric.ball (f x) r)).symm, r, ?_, ?_, ?_⟩
  · simpa [Metric.isOpen_ball.interior_eq] using And.intro hx hr
  · simp only [RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
      RegChart.symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy, hfy⟩
    have : f.symm (f y) ∈ U := (h hfy).2
    rwa [f.left_inv hy] at this
  · simp only [RegChart.symm_target, RegChart.restr_source,
      Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
theorem locally : LocallyPathConnectedSpace C := by
  refine ⟨fun x => ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩⟩
  · obtain ⟨e, _, hx, hsub, ht⟩ := disk x hU
    refine ⟨e.source, ⟨e.open_source.mem_nhds hx, ?_⟩, hsub⟩
    have he : Convex ℝ e.target := ht ▸ convex_ball ..
    have := (he.isPathConnected ⟨_, e.map_source hx⟩).image' e.symm.regOn.continuousOn
    rw [← show _ = e.source from e.symm.image_source_eq_target]; exact this
  · rintro ⟨_, ⟨h, _⟩, h'⟩
    exact mem_of_superset h h'
end IsAnalyticCurve
theorem chart_const {e : Chart C ℂ} (hc : IsPreconnected e.target)
    {g : C → ℂ}
    (hd : ∀ (p : ℂ → C) z, p z ∈ e.source → HolAt p z →
      HasDerivAt (fun t => g (p t)) 0 z)
    {x y : C} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    g x = g y := by
  have h : ∀ z ∈ e.target, HasDerivAt (fun t => g (e.symm t)) 0 z :=
    fun _ hz => hd _ _ (e.map_target hz) (e.symm_regAt hz)
  have := e.open_target.is_const_of_deriv_eq_zero hc
    (fun _ hz => (h _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h _ hz).deriv) (e.map_source hx) (e.map_source hy)
  rwa [e.left_inv hx, e.left_inv hy] at this
section
variable [IsAnalyticCurve C] {x : C}
theorem PathFn.const_of_deriv_zero {F : PathFn x ℂ}
    (h : ∀ ⦃y⦄ (γ : πpath x y), HasPathDerivAt F γ (fun _ _ => 0))
    {y} (γ : πpath x y) : F γ = F (.refl x) := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  apply constant
  intro y γ
  obtain ⟨g, hg, _⟩ := h γ
  obtain ⟨e, _, hy, hsub, ht⟩ := IsAnalyticCurve.disk y hg.exists_eventually
  apply hg.congr
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  refine (chart_const ?_ ?_ hz hy).trans hg.self
  · exact ht ▸ (convex_ball ..).isPreconnected
  · intro p t hpt hp
    obtain ⟨δ, hδ⟩ := hsub hpt
    exact (h _).deriv hδ hp rfl
theorem PathFn.unique (F G : PathFn x ℂ)
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω)
    {y} (γ : πpath x y) : F γ = G γ := by
  rw [← sub_eq_zero]
  refine (const_of_deriv_zero (F := fun _ δ => F δ - G δ) ?_ γ).trans (sub_eq_zero.mpr hx)
  intro y δ
  obtain ⟨_, h₁, h₂⟩ := h δ
  simpa using h₁.sub h₂
theorem PathFn.unique_all {F G : PathFn x ℂ}
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω) :
    ∀ ⦃y⦄ (γ : πpath x y), F γ = G γ :=
  fun _ γ => unique F G hx h γ
end
namespace Iterated
public def rhs (s : List (OneForm C) → ℂ) (l : List (OneForm C)) (p : ℂ → C) (z : ℂ) : ℂ :=
  match l with
  | [] => 0
  | ω :: t => ω.eval p z * s t
public def Solves (g : C → List (OneForm C) → ℂ) (x : C) : Prop :=
  ∀ ⦃p z⦄, p z = x → HolAt p z → ∀ l,
    HasDerivAt (fun t => g (p t) l) (rhs (g x) l p z) z
private theorem disk_solution
    (p : ℂ → C) (B : Set ℂ) (hB : ∃ a r, B = Metric.ball a r) (hp : HolOn p B)
    (z₀ : ℂ) (s : List (OneForm C) → ℂ) :
    ∃ f : ℂ → List (OneForm C) → ℂ, f z₀ = s ∧
      ∀ l z, z ∈ B → HasDerivAt (fun t => f t l) (rhs (f z) l p z) z := by
  let D := {g : ℂ → ℂ // DifferentiableOn ℂ g B}
  have step (g : D) (ω : OneForm C) (c : ℂ) :
      ∃ h : D, h.1 z₀ = c ∧ ∀ z ∈ B, HasDerivAt h.1 (ω.eval p z * g.1 z) z := by
    have hd : DifferentiableOn ℂ (fun z => ω.eval p z * g.1 z) B :=
      (fun z hz =>
        (ω.analytic (hp hz)).differentiableAt.differentiableWithinAt.mul (g.2 z hz))
    obtain ⟨a, r, rfl⟩ := hB
    obtain ⟨h, h₀, hh⟩ := hd.isExactOn_ball.with_val_at z₀ c
    exact ⟨⟨h, fun z hz => (hh z hz).differentiableAt.differentiableWithinAt⟩, h₀, hh⟩
  choose stepFn init der using step
  let f : List (OneForm C) → D := List.rec
    ⟨fun _ => s [], differentiableOn_const _⟩
    (fun ω t g => stepFn g ω (s (ω :: t)))
  refine ⟨fun z l => (f l).1 z, ?_, ?_⟩
  · funext l
    cases l with
    | nil => rfl
    | cons ω t => exact init (f t) ω _
  · rintro (_|⟨ω, t⟩) z hz
    · exact hasDerivAt_const ..
    · exact der (f t) ω _ z hz
private theorem domain {e : Chart C ℂ} (ht : ∃ a r, e.target = Metric.ball a r) :
    LocalSolve.IsDomain (S := fun _ => _) Solves e.source := by
  constructor
  · intro x hx s
    obtain ⟨f, hfx, hf⟩ := disk_solution e.symm e.target ht e.symm.regOn (e x) s
    refine ⟨fun y => f (e y), ?_, hfx⟩
    rintro _ hy p z rfl hp l
    let q := fun t => e (p t)
    have hq : AnalyticAt ℂ q z := ((e.regAt hy).comp hp).analyticAt
    have hqz : q z ∈ e.target := e.map_source hy
    have eq : p =ᶠ[𝓝 z] e.symm ∘ q :=
      (hp.continuousAt.tendsto.eventually (e.eventually_left_inv hy)).mono fun _ h => h.symm
    have dr : rhs (f (q z)) l p z = rhs (f (q z)) l e.symm (q z) * deriv q z := by
      cases l with
      | nil => simp [rhs]
      | cons ω t =>
        simp only [rhs]
        rw [ω.congr hp eq, ω.comp (e.symm_regAt hqz) hq]
        ring
    rw [dr]
    exact (hf l _ hqz).comp z hq.differentiableAt.hasDerivAt
  · intro f g hf hg x hx he y hy
    funext l
    have aux (l : List (OneForm C)) (hr : ∀ p z, p z ∈ e.source →
        rhs (f (p z)) l p z = rhs (g (p z)) l p z) (y) (hy : y ∈ e.source) :
        f y l = g y l := by
      have hc : IsPreconnected e.target := by
        obtain ⟨a, r, eq⟩ := ht
        exact eq ▸ (convex_ball ..).isPreconnected
      rw [← sub_eq_zero, chart_const (g := fun y => f y l - g y l) hc _ hy hx, he, sub_self]
      intro p z hzp hp
      have := (hf _ hzp rfl hp l).sub (hg _ hzp rfl hp l)
      rw [hr p z hzp, sub_self] at this
      exact this
    induction l generalizing y with
    | nil => exact aux [] (fun _ _ _ => rfl) y hy
    | cons ω l ih =>
      exact aux _ (fun p z h => by simp [rhs, ih (p z) h]) y hy
public def ode [IsAnalyticCurve C] : LocalSolve C (fun _ => List (OneForm C) → ℂ) where
  ok := Solves
  domains x _ h hx := by
    obtain ⟨e, r, hxe, hsub, ht⟩ := IsAnalyticCurve.disk x (h.mem_nhds hx)
    exact ⟨e.source, hxe, e.open_source, hsub, domain ⟨_, r, ht⟩⟩
public def initial : List (OneForm C) → ℂ
  | [] => 1
  | _ :: _ => 0
end Iterated
open Iterated
variable {x y : C}
open Classical in
public def iteratedIntegral (γ : πpath x y) : List (OneForm C) → ℂ :=
  if _ : IsAnalyticCurve C then ode.transport γ initial else 0
variable [IsAnalyticCurve C]
theorem iteratedIntegral_eq (γ : πpath x y) :
    iteratedIntegral γ = ode.transport γ initial :=
  dif_pos (show IsAnalyticCurve C from inferInstance)
theorem iteratedIntegral_refl (x : C) :
    iteratedIntegral (.refl x) = initial := by
  rw [iteratedIntegral_eq, LocalSolve.transport_refl]
@[simp] theorem iteratedIntegral_refl_cons (x : C) (ω : OneForm C) (l) :
    iteratedIntegral (.refl x) (ω :: l) = 0 := by rw [iteratedIntegral_refl]; rfl
theorem iteratedIntegral_deriv (γ : πpath x y) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ l) γ (rhs (iteratedIntegral γ) l) := by
  obtain ⟨U, hy, hU, _, h⟩ := ode.domains y univ isOpen_univ (mem_univ y)
  obtain ⟨g, hg, init⟩ := h.existence y hy (iteratedIntegral γ)
  refine ⟨fun x => g x l, ⟨U, hU.mem_nhds hy, ?_⟩, ?_⟩
  · intro _ p hp
    beta_reduce
    rw [iteratedIntegral_eq, LocalSolve.transport_trans, ← iteratedIntegral_eq,
      ← init, ode.transport_solution p hU hp hg]
  · rw [← init]
    exact fun _ _ e hp => hg y hy e hp l
theorem iteratedIntegral_deriv_cons (γ : πpath x y) (ω : OneForm C) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ (ω :: l)) γ
      (fun p z => ω.eval p z * iteratedIntegral γ l) :=
  iteratedIntegral_deriv γ _
@[simp] theorem iteratedIntegral_nil (γ : πpath x y) :
    iteratedIntegral γ [] = 1 := by
  refine (PathFn.const_of_deriv_zero
    (fun _ δ => iteratedIntegral_deriv δ []) γ).trans ?_
  rw [iteratedIntegral_refl]
  rfl
theorem iteratedIntegral_add (γ : πpath x y) (u : List (OneForm C)) (ω η : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (ω + η) :: v) =
      iteratedIntegral γ (u ++ ω :: v) + iteratedIntegral γ (u ++ η :: v) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by simp [add_mul])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
          (fun _ _ _ _ => by rw [ih, mul_add])⟩
theorem iteratedIntegral_smul (γ : πpath x y) (u : List (OneForm C)) (c : ℂ) (ω : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (c • ω) :: v) =
      c * iteratedIntegral γ (u ++ ω :: v) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by simp [mul_assoc])⟩
  | cons α u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).const_mul c).congr
          (fun _ _ _ _ => by rw [ih, mul_left_comm])⟩
public def iteratedSlot (γ : πpath x y) (u v : List (OneForm C)) : OneForm C →ₗ[ℂ] ℂ where
  toFun ω := iteratedIntegral γ (u ++ ω :: v)
  map_add' _ _ := iteratedIntegral_add ..
  map_smul' _ _ := iteratedIntegral_smul ..
section Map
variable {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
theorem iteratedIntegral_map (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x)
    (l : List (OneForm D)) :
    iteratedIntegral (γ.map f) l = iteratedIntegral γ (l.map (OneForm.pull f hf)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    simp only [List.map_cons]
    revert y
    apply PathFn.unique_all
    · have : (Path.Homotopic.Quotient.refl x).map f = .refl (f x) := rfl
      simp [this]
    · intro y γ
      refine ⟨_, (iteratedIntegral_deriv_cons ..).map (hf _),
        (iteratedIntegral_deriv_cons ..).congr ?_⟩
      intro p z _ hp
      rw [OneForm.pull_eval _ _ _ hp, ih]
end Map
theorem single_deriv (γ : πpath x y) (ω : OneForm C) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ [ω]) γ ω.eval :=
  (iteratedIntegral_deriv_cons γ ω []).congr fun _ _ _ _ => by simp
theorem single_trans {z : C} (γ : πpath x y) (δ : πpath y z) (ω : OneForm C) :
    iteratedIntegral (γ.trans δ) [ω] = iteratedIntegral γ [ω] + iteratedIntegral δ [ω] := by
  revert z
  apply PathFn.unique_all
  · simp
  · intro _ δ
    exact ⟨_, (single_deriv ..).along,
      ((HasPathDerivAt.const ..).add (single_deriv ..)).congr
        (fun _ _ _ _ => by simp)⟩
omit [IsAnalyticCurve C] in
theorem pathDeriv_of_hol (f : C → ℂ) (hf : ∀ x, HolAt f x) (γ : πpath x y) :
    HasPathDerivAt (fun z _ => f z) γ (OneForm.d f hf).eval := by
  refine ⟨f, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun p z _ hp => ?_⟩
  rw [OneForm.d_eval _ _ hp]
  exact ((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt
theorem single_d (γ : πpath x y) (f : C → ℂ) (hf : ∀ x, HolAt f x) :
    iteratedIntegral γ [OneForm.d f hf] = f y - f x := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    exact ⟨_, single_deriv ..,
      ((pathDeriv_of_hol f hf γ).sub (.const ..)).congr (fun _ _ _ _ => by simp)⟩
theorem exists_primitive [ConnectedSpace C] (x : C) (ω : OneForm C)
    (h : ∀ γ : πpath x x, iteratedIntegral γ [ω] = 0) :
    ∃ f, ∃ hf, OneForm.d f hf = ω := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  have hpc : PathConnectedSpace C := .of_locallyPathConnectedSpace
  let γ (y : C) : πpath x y := .mk (PathConnectedSpace.somePath x y)
  let f y := iteratedIntegral (γ y) [ω]
  have u {y} (δ : πpath x y) : iteratedIntegral δ [ω] = f y := by
    apply add_right_cancel (b := iteratedIntegral (γ y).symm [ω])
    simp only [f, ← single_trans, h]
  have der (p : ℂ → C) z (hp : HolAt p z) :
      HasDerivAt (fun t => f (p t)) (ω.eval p z) z :=
    (single_deriv (γ (p z)) ω).deriv ⟨_, univ_mem, fun _ _ _ => u _⟩ hp rfl
  have hf y : HolAt f y := by
    obtain ⟨e, hy⟩ := IsAnalyticCurve.charts y
    rw [← e.left_inv hy]; dsimp only [HolAt]
    rw [← e.symm.regAt_comp_iff le_rfl (e.map_source hy)]; change HolAt _ _; rw [holAt_iff]
    have hd : DifferentiableOn ℂ (f ∘ e.symm) e.target :=
      fun z hz => (der _ _ (e.symm_regAt hz)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd e.open_target _ (e.map_source hy)
  refine ⟨f, hf, ?_⟩
  apply OneForm.ext; intro p z hp
  rw [OneForm.d_eval _ _ hp]
  exact (der p z hp).deriv
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
public inductive Bound where
  | fin (n : ℕ)
  | top
deriving DecidableEq
variable {α R S T : Type*} {b c : Bound} {m n : ℕ}
namespace Bound
public def Allows (b : Bound) (n : ℕ) : Prop :=
  match b with
  | .fin m => n ≤ m
  | .top => True
public instance : Decidable (b.Allows n) := by cases b <;> unfold Allows <;> infer_instance
@[simp] theorem fin_allows : (fin m).Allows n ↔ n ≤ m := Iff.rfl
@[simp] theorem top_allows : top.Allows n := trivial
theorem Allows.mono (h : b.Allows n) (hle : m ≤ n) : b.Allows m := by
  cases b
  · exact hle.trans h
  · trivial
@[simp] theorem allows_zero (b : Bound) : b.Allows 0 := by cases b <;> simp
public instance : PartialOrder Bound where
  le b c := ∀ ⦃n⦄, b.Allows n → c.Allows n
  le_refl _ _ := id
  le_trans _ _ _ hf hg _ h := hg (hf h)
  le_antisymm b c h g := by
    cases b <;> cases c
    · rename_i m n
      exact congrArg fin (Nat.le_antisymm (@h m le_rfl) (@g n le_rfl))
    · rename_i m
      exact (Nat.not_succ_le_self m (@g (m+1) trivial)).elim
    · rename_i n
      exact (Nat.not_succ_le_self n (@h (n+1) trivial)).elim
    · rfl
@[simp] theorem le_top (b : Bound) : b ≤ top := fun _ _ => trivial
@[simp] theorem fin_le : fin n ≤ b ↔ b.Allows n :=
  ⟨fun h => @h n le_rfl, fun h _ hi => h.mono hi⟩
theorem Allows.of_le (h : b.Allows n) (hle : b ≤ c) : c.Allows n := hle h
end Bound
public structure BWord (α : Type*) (b : Bound) where
  val : List α
  isLe : b.Allows val.length
deriving DecidableEq
theorem _root_.OAI361461.Curves.BWord.ext_iff.{_su0} {α : Type _su0} {b : OAI361461.Curves.Bound} {x y : OAI361461.Curves.BWord.{_su0} α b} : Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (OAI361461.Curves.BWord.val.{_su0} x) (OAI361461.Curves.BWord.val.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI361461.Curves.BWord.ext.{_su0} {α : Type _su0} {b : OAI361461.Curves.Bound} {x y : OAI361461.Curves.BWord.{_su0} α b} : Eq.{_su0 + 1} (OAI361461.Curves.BWord.val.{_su0} x) (OAI361461.Curves.BWord.val.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
public instance : CoeOut (BWord α b) (List α) := ⟨BWord.val⟩
public instance : Inhabited (BWord α b) := ⟨⟨[], b.allows_zero⟩⟩
public abbrev Word (α : Type*) (n : ℕ) := BWord α (.fin n)
@[simp] theorem BWord.allows_length (w : BWord α b) : b.Allows w.val.length := w.isLe
@[simp] theorem Word.length_le (w : Word α n) : w.val.length ≤ n := w.isLe
public structure Series (R : Type*) (α : Type*) (b : Bound) where
  ofFn ::
  coeff : BWord α b → R
public abbrev Words (R : Type*) (α : Type*) := Series R α .top
public abbrev TWords (R : Type*) (α : Type*) (n : ℕ) := Series R α (.fin n)
namespace Series
variable {l : List α}
public def coeffEquiv : Series R α b ≃ (BWord α b → R) where
  toFun := coeff
  invFun := ofFn
theorem coeff_injective : Function.Injective (coeff : Series R α b → _) := coeffEquiv.injective
public def of (f : List α → R) : Series R α b := ⟨fun w => f w⟩
section
variable [Zero R] (f : Series R α b)
public def get (l : List α) : R := if h : b.Allows l.length then f.coeff ⟨l, h⟩ else 0
public instance : CoeFun (Series R α b) (fun _ => List α → R) := ⟨get⟩
@[simp] theorem coeff_eq (w : BWord α b) : f.coeff w = f w :=
  by rw [get, dif_pos w.isLe]
theorem apply_long (hl : ¬ b.Allows l.length) : f l = 0 := dif_neg hl
theorem ext {f g : Series R α b}
    (h : ∀ (l : List α), b.Allows l.length → f l = g l) : f = g :=
  coeff_injective <| funext fun w => by rw [coeff_eq, coeff_eq]; exact h _ w.isLe
@[simp] theorem of_apply (p : List α → R) (hl : b.Allows l.length) :
    (of p : Series R α b) l = p l := dif_pos hl
@[simp] theorem of_get : (of f : Series R α b) = f :=
  ext fun _ hl => of_apply _ hl
@[simp] theorem ofFn_apply (p : BWord α b → R) (w : BWord α b) :
    ofFn p w = p w := (coeff_eq _ w).symm
theorem get_injective : Function.Injective (get : Series R α b → _) :=
  fun _ _ h => ext fun _ _ => congrFun h _
end
public instance [Zero R] : Zero (Series R α b) := ⟨⟨0⟩⟩
public instance [Zero R] : Inhabited (Series R α b) := ⟨0⟩
public instance [Add R] : Add (Series R α b) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
public instance [Neg R] : Neg (Series R α b) := ⟨fun f => ⟨-f.coeff⟩⟩
public instance [Sub R] : Sub (Series R α b) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
public instance [SMul S R] : SMul S (Series R α b) := ⟨fun s f => ⟨s • f.coeff⟩⟩
public instance [AddCommMonoid R] : AddCommMonoid (Series R α b) :=
  Function.Injective.addCommMonoid coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommGroup R] : AddCommGroup (Series R α b) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
public instance [AddCommMonoid R] [Semiring S] [Module S R] : Module S (Series R α b) :=
  Function.Injective.module S (M := BWord α b → R)
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)
public instance [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] :
    IsScalarTower S T (Series R α b) where
  smul_assoc s t f := coeff_injective <| smul_assoc s t f.coeff
public instance [SMul S R] [SMul T R] [SMulCommClass S T R] :
    SMulCommClass S T (Series R α b) where
  smul_comm s t f := coeff_injective <| smul_comm s t f.coeff
@[simp] theorem zero_apply [Zero R] (l : List α) : (0 : Series R α b) l = 0 := by
  unfold get; split <;> rfl
@[simp] theorem add_apply [AddZeroClass R] (f g : Series R α b) (l : List α) :
    (f + g) l = f l + g l := by
  unfold get; split
  · rfl
  · rw [add_zero]
@[simp] theorem neg_apply [AddGroup R] (f : Series R α b) (l : List α) :
    (-f) l = -f l := by
  unfold get; split
  · rfl
  · rw [neg_zero]
@[simp] theorem sub_apply [AddGroup R] (f g : Series R α b) (l : List α) :
    (f - g) l = f l - g l := by
  unfold get; split
  · rfl
  · rw [sub_zero]
@[simp] theorem smul_apply [Zero R] [SMulZeroClass S R] (s : S)
    (f : Series R α b) (l : List α) : (s • f) l = s • f l := by
  unfold get; split
  · rfl
  · rw [smul_zero]
@[simp] theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → Series R α b) (l : List α) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l :=
  map_sum (⟨⟨fun f => f l, zero_apply l⟩, fun _ _ => add_apply _ _ _⟩ :
    Series R α b →+ R) f s
open scoped Classical in
public def splits (l : List α) : Finset (List α × List α) :=
  (Finset.range (l.length + 1)).image (fun i => (l.take i, l.drop i))
@[simp] theorem mem_splits {p : List α × List α} :
    p ∈ splits l ↔ p.1 ++ p.2 = l := by
  classical
  obtain ⟨x, y⟩ := p
  rw [splits, Finset.mem_image]
  constructor
  · rintro ⟨_, _, h⟩; cases h; simp
  · rintro rfl; exact ⟨x.length, by simp [Nat.lt_succ_iff], by simp⟩
@[simp] theorem splits_nil : splits ([] : List α) = {([], [])} := by
  classical
  simp [splits]
theorem split_lengths {p : List α × List α} (hp : p ∈ splits l) :
    p.1.length + p.2.length = l.length := by rw [← mem_splits.mp hp, List.length_append]
theorem allows_split (hl : b.Allows l.length)
    {p : List α × List α} (hp : p ∈ splits l) :
    b.Allows p.1.length ∧ b.Allows p.2.length := by
  rw [← split_lengths hp] at hl
  exact ⟨hl.mono (Nat.le_add_right ..), hl.mono (Nat.le_add_left ..)⟩
private theorem splits_injOn (l : List α) :
    Set.InjOn (fun i => (l.take i, l.drop i))
      (Finset.range (l.length + 1) : Set ℕ) := by
  intro i hi j hj h
  simpa only [List.length_take,
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] using
    congrArg (fun p => p.1.length) h
@[simp] theorem card_splits (l : List α) : (splits l).card = l.length + 1 := by
  classical
  rw [splits, Finset.card_image_of_injOn (splits_injOn l), Finset.card_range]
section
variable [AddCommMonoid R]
theorem sum_splits (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits l, f p = ∑ i ∈ Finset.range (l.length+1), f (l.take i, l.drop i) := by
  classical
  exact Finset.sum_image (splits_injOn l)
theorem sum_splits_cons (a : α) (l : List α) (f : List α × List α → R) :
    ∑ p ∈ splits (a::l), f p =
      f ([], a::l) + ∑ p ∈ splits l, f (a::p.1, p.2) := by
  rw [sum_splits, sum_splits, List.length_cons, Finset.sum_range_succ', add_comm]
  simp
theorem sum_splits_assoc (l : List α) (f : List α → List α → List α → R) :
    ∑ p ∈ splits l, ∑ q ∈ splits p.1, f q.1 q.2 p.2 =
      ∑ p ∈ splits l, ∑ q ∈ splits p.2, f p.1 q.1 q.2 := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [sum_splits_cons, splits_nil, Finset.sum_singleton, Finset.sum_add_distrib]
    rw [ih (fun x y z => f (a::x) y z), ← add_assoc]
end
section
variable [Semiring R]
public instance : Mul (Series R α b) :=
  ⟨fun f g => of fun l => ∑ p ∈ splits l, f p.1 * g p.2⟩
theorem mul_apply (f g : Series R α b) (hl : b.Allows l.length) :
    (f * g) l = ∑ p ∈ splits l, f p.1 * g p.2 :=
  of_apply _ hl
@[simp] theorem mul_apply_nil (f g : Series R α b) :
    (f * g) [] = f [] * g [] := by simp [mul_apply]
private theorem assoc (f g h : Series R α b) : f * g * h = f * (g * h) := by
  apply Series.ext; intro l hl
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  refine Eq.trans ?_ ((sum_splits_assoc l (fun x y z => f x * g y * h z)).trans ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).1, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_apply _ _ (allows_split hl hp).2, Finset.mul_sum]
    simp_rw [mul_assoc]
public def const (r : R) : Series R α b :=
  of (fun l => match l with
    | [] => r
    | _ => 0)
@[simp] theorem const_apply_nil (r : R) : (const r : Series R α b) [] = r := by simp [const]
@[simp] theorem const_apply_cons (r : R) (a : α) (l : List α) :
    (const r : Series R α b) (a::l) = 0 := by
  by_cases h : b.Allows (a :: l).length
  · exact of_apply _ h
  · exact apply_long _ h
theorem const_apply (r : R) (l : List α) :
    (const r : Series R α b) l = if l = [] then r else 0 := by cases l <;> simp
@[simp] theorem const_mul_apply (r : R) (f : Series R α b) (l : List α) :
    (const r * f : Series R α b) l = r * f l := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem ([], l) (by simp)]
    · simp
    · rintro ⟨_|_, q⟩ hp hne
      · simp only [mem_splits, List.nil_append] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, mul_zero]
@[simp] theorem mul_const_apply (f : Series R α b) (r : R) (l : List α) :
    (f * const r : Series R α b) l = f l * r := by
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h, Finset.sum_eq_single_of_mem (l, []) (by simp)]
    · simp
    · rintro ⟨q, _|_⟩ hp hne
      · simp only [mem_splits, List.append_nil] at hp; subst q; contradiction
      · simp
  · rw [apply_long _ h, apply_long _ h, zero_mul]
public instance : One (Series R α b) := ⟨const 1⟩
@[simp] theorem const_zero : const (0 : R) = (0 : Series R α b) := by apply Series.ext; intro l _; simp [const_apply]
@[simp] theorem const_add (r s : R) :
    const (r+s) = (const r + const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem const_one : const (1 : R) = (1 : Series R α b) := rfl
@[simp] theorem const_mul (r s : R) :
    const (r*s) = (const r * const s : Series R α b) := by
  apply Series.ext; intro l _
  cases l <;> simp
@[simp] theorem one_apply (l : List α) : (1 : Series R α b) l = if l = [] then 1 else 0 :=
  const_apply 1 l
public instance : Semiring (Series R α b) where
  mul_assoc := by exact assoc
  one_mul f := by apply Series.ext; intro _ _; rw [← const_one, const_mul_apply, one_mul]
  mul_one f := by apply Series.ext; intro _ _; rw [← const_one, mul_const_apply, mul_one]
  zero_mul f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  mul_zero f := by apply Series.ext; intro l h; rw [mul_apply _ _ h]; simp
  left_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    apply Series.ext; intro l hl
    simp only [add_apply, mul_apply _ _ hl, add_mul, Finset.sum_add_distrib]
  natCast n := const n
  natCast_zero := by change const _ = _; simp
  natCast_succ n := by change const _ = const _ + _; simp
public def C : R →+* Series R α b where
  toFun := const
  map_add' := const_add
  map_zero' := const_zero
  map_mul' := const_mul
  map_one' := const_one
public instance [CommSemiring S] [Algebra S R] : Algebra S (Series R α b) where
  algebraMap := C.comp (algebraMap S R)
  commutes' s f := by
    change (const _ * f : Series R α b) = f * const _
    apply Series.ext; intro _ _; rw [const_mul_apply, mul_const_apply, Algebra.commutes]
  smul_def' s f := by
    change _ = (const _ * f : Series R α b)
    apply Series.ext; intro _ _; rw [const_mul_apply, smul_apply, Algebra.smul_def]
theorem algebraMap_eq [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (Series R α b) s = const (algebraMap S R s) := rfl
@[simp] theorem algebraMap_apply [CommSemiring S] [Algebra S R] (s : S) (l : List α) :
    algebraMap S (Series R α b) s l = if l = [] then algebraMap S R s else 0 :=
  const_apply _ _
@[simp] theorem natCast_apply (n : ℕ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
public instance [Nontrivial R] : Nontrivial (Series R α b) :=
  ⟨0, 1, fun he => by simpa using congrArg (fun f => f []) he⟩
end
public instance [Ring R] : Ring (Series R α b) where
  intCast n := const n
  intCast_ofNat n := by change const _ = _; rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by
    change const _ = - const _
    apply Series.ext; intro l _; cases l <;> simp
@[simp] theorem intCast_apply [Ring R] (n : ℤ) (l : List α) :
    (n : Series R α b) l = if l = [] then (n : R) else 0 :=
  const_apply _ _
section
variable [Semiring R]
@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] (l : List α) :
    (ofNat(n) : Series R α b) l = if l = [] then ofNat(n) else 0 :=
  natCast_apply n l
open scoped Classical in
public def W (l : List α) : Series R α b := of (fun q => if l = q then 1 else 0)
@[simp] theorem W_apply [DecidableEq α] (l q : List α) :
    (W l : Series R α b) q = if l = q ∧ b.Allows q.length then 1 else 0 := by
  by_cases h : b.Allows q.length
  · rw [W, of_apply _ h]
    by_cases hl : l = q <;> simp [hl, h]
  · rw [apply_long _ h]; simp [h]
theorem W_long (hl : ¬ b.Allows l.length) : W l = (0 : Series R α b) := by
  classical
  apply Series.ext; intro q hq
  have hne : l ≠ q := by rintro rfl; contradiction
  simp [hne]
@[simp] theorem W_nil : W [] = (1 : Series R α b) := by
  classical
  apply Series.ext; intro q _
  cases q <;> simp
@[simp] theorem W_mul_W (l q : List α) :
    (W l * W q : Series R α b) = W (l ++ q) := by
  classical
  apply Series.ext; intro s hs
  rw [mul_apply _ _ hs]
  calc
    _ = ∑ p ∈ splits s, if (l,q) = p then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := allows_split hs hp
      simp [h1, h2, Prod.ext_iff, and_comm, ← ite_and]
    _ = _ := by simp [hs]
public def X (a : α) : Series R α b := W [a]
theorem W_singleton (a : α) : (W [a] : Series R α b) = X a := rfl
@[simp] theorem X_apply [DecidableEq α] (a : α) (q : List α) :
    (X a : Series R α b) q = if [a] = q ∧ b.Allows q.length then 1 else 0 :=
  W_apply _ _
@[simp] theorem X_apply_nil (a : α) : (X a : Series R α b) [] = 0 := by
  classical
  simp
theorem W_cons (a : α) (l : List α) : W (a :: l) = (X a * W l : Series R α b) :=
  (W_mul_W [a] l).symm
@[simp] theorem prod_X (l : List α) :
    (l.map X).prod = (W l : Series R α b) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, W_cons]
end
section
variable [CommSemiring R]
public def aug : Series R α b →ₐ[R] R where
  toFun f := f []
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp
  commutes' := by simp
theorem aug_apply (f : Series R α b) : aug f = f [] := rfl
@[simp] theorem aug_X (a : α) : aug (X a : Series R α b) = 0 := X_apply_nil _
@[simp] theorem aug_W (l : List α) :
    aug (W l : Series R α b) = if l = [] then 1 else 0 := by
  classical
  simp [aug_apply]
end
section
variable [Semiring R] [Semiring S] [Semiring T]
public def map (φ : R →+* S) : Series R α b →+* Series S α b where
  toFun f := of (fun l => φ (f l))
  map_zero' := by apply Series.ext; intro _ h; simp [h]
  map_one' := by apply Series.ext; intro _ h; simp [h, apply_ite φ]
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_mul' f g := by
    apply Series.ext; intro _ h
    rw [of_apply _ h, mul_apply _ _ h, mul_apply _ _ h, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul, of_apply _ (allows_split h hp).1, of_apply _ (allows_split h hp).2]
@[simp] theorem map_apply (φ : R →+* S) (f : Series R α b) (l : List α) :
    map φ f l = φ (f l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => φ (f l)) h
  · rw [apply_long _ h, apply_long _ h, map_zero]
@[simp] theorem map_id (f : Series R α b) : map (.id R) f = f := by apply Series.ext; intro _ _; simp
theorem map_map (ψ : S →+* T) (φ : R →+* S) (f : Series R α b) :
    map ψ (map φ f) = map (ψ.comp φ) f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_W (φ : R →+* S) (l : List α) :
    map φ (W l : Series R α b) = W l := by
  classical
  apply Series.ext; intro _ _; simp [apply_ite φ]
@[simp] theorem map_X (φ : R →+* S) (a : α) :
    map φ (X a : Series R α b) = X a := map_W _ _
theorem map_smul_coeff (φ : R →+* S) (r : R) (f : Series R α b) :
    map φ (r • f) = φ r • map φ f := by apply Series.ext; intro _ _; simp
@[simp] theorem map_const (φ : R →+* S) (r : R) :
    map φ (const r : Series R α b) = const (φ r) := by apply Series.ext; intro l _; cases l <;> simp
theorem map_injective {φ : R →+* S} (h : Function.Injective φ) :
    Function.Injective (map φ : Series R α b → _) := by
  intro f g he
  apply Series.ext; intro l _
  apply h
  rw [← map_apply, ← map_apply, he]
theorem map_surjective {φ : R →+* S} (h : Function.Surjective φ) :
    Function.Surjective (map φ : Series R α b → _) := by
  intro f
  choose g hg using fun l => h (f l)
  exact ⟨of g, ext fun l hl => by rw [map_apply, of_apply _ hl, hg]⟩
end
public def mapₐ [CommSemiring T] [Semiring R] [Semiring S] [Algebra T R] [Algebra T S]
    (φ : R →ₐ[T] S) : Series R α b →ₐ[T] Series S α b where
  __ := map φ.toRingHom
  toFun := map φ.toRingHom
  commutes' t := by rw [algebraMap_eq, map_const, algebraMap_eq]; simp
@[simp] theorem mapₐ_apply [CommSemiring T] [Semiring R] [Semiring S]
    [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (f : Series R α b) :
    mapₐ φ f = map φ.toRingHom f := rfl
@[simp] theorem aug_map [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : Series R α b) : aug (map φ f) = φ (aug f) := map_apply _ _ _
variable [CommSemiring R]
public def trunc (h : b ≤ c) : Series R α c →ₐ[R] Series R α b where
  toFun f := of f
  map_zero' := by apply Series.ext; intro _ hl; simp [hl]
  map_one' := by apply Series.ext; intro _ hl; simp [hl]
  map_add' _ _ := by apply Series.ext; intro _ hl; simp [hl]
  commutes' _ := by apply Series.ext; intro _ hl; simp [hl]
  map_mul' _ _ := by
    apply Series.ext; intro _ hl
    rw [of_apply _ hl, mul_apply _ _ (hl.of_le h), mul_apply _ _ hl]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [of_apply _ (allows_split hl hp).1, of_apply _ (allows_split hl hp).2]
@[simp] theorem trunc_apply (h : b ≤ c) (f : Series R α c) (hl : b.Allows l.length) :
    trunc h f l = f l := of_apply _ hl
@[simp] theorem trunc_refl (f : Series R α b) : trunc (le_refl b) f = f := of_get _
@[simp] theorem trunc_trunc {d : Bound} (g : b ≤ c) (h : c ≤ d) (f : Series R α d) :
    trunc g (trunc h f) = trunc (le_trans g h) f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le g]
@[simp] theorem trunc_of (h : b ≤ c) (f : List α → R) :
    trunc h (of f) = of f := by
  apply Series.ext; intro _ hl; simp [hl, hl.of_le h]
theorem trunc_surjective (h : b ≤ c) :
    Function.Surjective (trunc h : Series R α c → _) :=
  fun f => ⟨of f, by rw [trunc_of, of_get]⟩
@[simp] theorem trunc_W (h : b ≤ c) (l : List α) :
    trunc h (W l : Series R α c) = W l := trunc_of _ _
@[simp] theorem trunc_X (h : b ≤ c) (a : α) :
    trunc h (X a : Series R α c) = X a := trunc_W _ _
@[simp] theorem trunc_const (h : b ≤ c) (r : R) :
    trunc h (const r : Series R α c) = const r := trunc_of _ _
@[simp] theorem aug_trunc (h : b ≤ c) (f : Series R α c) :
    aug (trunc h f) = aug f := trunc_apply _ _ (by simp)
@[simp] theorem trunc_map [CommSemiring S] (h : b ≤ c) (φ : R →+* S)
    (f : Series R α c) : trunc h (map φ f) = map φ (trunc h f) := by
  apply Series.ext; intro _ hl; simp [hl]
theorem trunc_ext {f g : Series R α b}
    (h : ∀ n (hn : Bound.fin n ≤ b), trunc hn f = trunc hn g) : f = g := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [← trunc_apply hle f (Bound.fin_allows.mpr le_rfl), h]
  exact trunc_apply _ _ le_rfl
public def ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n) : Series R α b :=
  ofFn (fun w => f w.val.length (Bound.fin_le.mpr w.isLe) w.val)
theorem trunc_ofTrunc (f : ∀ n, Bound.fin n ≤ b → TWords R α n)
    (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b),
      trunc g (f n h) = f m (g.trans h))
    (n : ℕ) (hn : Bound.fin n ≤ b) :
    trunc hn (ofTrunc f) = f n hn := by
  apply Series.ext; intro l hl
  have hle := Bound.fin_le.mpr hl
  rw [trunc_apply _ _ hl, get, dif_pos (hl.of_le hn)]
  change f l.length _ l = _
  rw [← hf _ _ hle hn]
  exact trunc_apply _ _ le_rfl
public abbrev cut (n : ℕ) : Words R α →ₐ[R] TWords R α n := trunc (Bound.le_top _)
theorem cut_ext {f g : Words R α} (h : ∀ n, cut n f = cut n g) : f = g :=
  trunc_ext fun n _ => h n
end Series
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open Set Filter Path.Homotopic.Quotient
open scoped Topology
namespace OAI361461.Curves
namespace πpath
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}
protected theorem ind {motive : πpath x y → Prop}
    (mk : (p : Path x y) → motive (mk p)) (p : πpath x y) : motive p :=
  Path.Homotopic.Quotient.ind mk p
@[simp] lemma symm_refl (x : X) : (refl x).symm = refl x := rfl
@[simp] lemma symm_symm (p : πpath x y) : p.symm.symm = p := by
  induction p using πpath.ind with
  | mk p => exact congrArg mk p.symm_symm
@[simp] lemma symm_of_trans (p : πpath x y) (q : πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (Path.trans_symm p q)
@[simp] lemma trans_symm_trans (p : πpath x y) (q : πpath x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]
@[simp] lemma symm_trans_trans (p : πpath x y) (q : πpath y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]
@[simp] lemma map_refl (x : X) (f : C(X,Y)) :
    (refl x).map f = refl (f x) := rfl
@[simp] lemma map_symm (p : πpath x y) (f : C(X,Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using πpath.ind with
  | mk p => rfl
@[simp] lemma map_trans (p : πpath x y) (q : πpath y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)
@[simp] lemma map_id (p : πpath x y) :
    p.map (.id X) = p := by
  induction p using πpath.ind with
  | mk p => rfl
lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp
lemma cast_symm {x' y' : X} (p : πpath x y) (hx : x' = x) (hy : y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm := by
  subst x' y'; simp
lemma trans_left_cancel (p : πpath x y) {q₁ q₂ : πpath y z}
    (h : p.trans q₁ = p.trans q₂) : q₁ = q₂ := by
  simpa using congrArg p.symm.trans h
lemma trans_right_cancel {p₁ p₂ : πpath x y} (q : πpath y z)
    (h : p₁.trans q = p₂.trans q) : p₁ = p₂ := by
  simpa using congrArg (·.trans q.symm) h
end πpath
section segments
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}
lemma πpath.eq_of_segment {x y : s} (p q : Path x y)
    (h : ∀ b, segment ℝ (p b : E) (q b : E) ⊆ s) : mk p = mk q := by
  let f (a b : unitInterval) : E := Path.segment (p b : E) (q b : E) a
  have hf (a b) : f a b ∈ s := by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f := Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun := fun (a,b) => ⟨f a b, hf a b⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb, f]
lemma πpath.eq_of_convex {x y : s} {p q : Path x y}
    (ht : Convex ℝ t) (hts : t ⊆ s)
    (hp : ∀ b, (p b : E) ∈ t)
    (hq : ∀ b, (q b : E) ∈ t) : mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts
lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p using πpath.ind with | mk p =>
    induction q using πpath.ind with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)
public def segPathRep (x y : s) (h : segment ℝ (x : E) y ⊆ s) : Path x y where
  toFun b := ⟨Path.segment (x : E) y b, h (Path.range_segment (x : E) y ▸ mem_range_self b)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)
public def segPath (x y : s) (h : segment ℝ (x : E) y ⊆ s) : πpath x y :=
  mk (segPathRep x y h)
variable {x y z : s}
lemma segPathRep_apply (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) = Path.segment (x : E) y b := rfl
lemma segPathRep_mem (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) ∈ segment ℝ (x : E) y := by
  rw [segPathRep_apply, ← Path.range_segment]
  exact mem_range_self b
@[simp] lemma segPath_refl (x : s) (h : segment ℝ (x : E) x ⊆ s) :
    segPath x x h = refl x := by
  apply congrArg mk
  ext b
  rw [segPathRep_apply, Path.segment_same]
  rfl
lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)
lemma segPath_inclusion (hst : s ⊆ t) (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst) := rfl
lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]
lemma segPath_cast (h : segment ℝ (x : E) y ⊆ s) {x' y' : s}
    (hx : x' = x) (hy : y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]) := by
  subst x' y'; simp
lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩
lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub
lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)
end segments
variable (A : Finset ℂ)
lemma isPathConnected_U : IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
public instance U_pathConnectedSpace : PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)
public instance U_locPathConnectedSpace : LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace
open Classical in
public def toU (z : ℂ) : U A :=
  if h : z ∈ U A then ⟨z, h⟩ else Classical.ofNonempty
variable {A}
lemma toU_of_mem {z : ℂ} (h : z ∈ U A) : toU A z = ⟨z, h⟩ := dif_pos h
lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]
@[simp] lemma toU_coe (x : U A) : toU A x = x := toU_of_mem x.prop
lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)
lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]
lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le
lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU
private def fallbackLeg (x : U A) : πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)
open Classical in
public def direct (x y : U A) : πpath x y :=
  if h : segment ℝ (x : ℂ) y ⊆ U A then segPath x y h
  else (fallbackLeg x).symm.trans (fallbackLeg y)
variable {x y z : U A}
lemma direct_eq (h : segment ℝ (x : ℂ) y ⊆ U A) :
    direct x y = segPath x y h := dif_pos h
@[simp] lemma direct_refl (x : U A) : direct x x = refl x := by
  rw [direct_eq, segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop
lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dif_neg h, dif_neg (by rwa [segment_symm])]
    simp
lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz
lemma direct_inclusion {B : Finset ℂ} (hAB : U A ⊆ U B)
    (h : segment ℝ (x : ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _ := by
  rw [direct_eq h, direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h
lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp
lemma eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {p : Path x y} (hp : ∀ b, (p b : ℂ) ∈ s) : mk p = direct x y := by
  have hx : (x : ℂ) ∈ s := p.source ▸ hp 0
  have hy : (y : ℂ) ∈ s := p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)
lemma map_inclusion_eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {a b : s} (p : πpath a b) : p.map (.inclusion hsU) = direct _ _ := by
  induction p using πpath.ind with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)
lemma eventually_segment_subset_U (x : U A) :
    ∀ᶠ y : U A in 𝓝 x, segment ℝ (x : ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)
lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz
lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz
lemma eventually_direct_square (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y), (direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2) := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho' := ho.preimage (continuous_subtype_val (p := (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x := (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}
public def Word.equiv : Word α n ≃ (Σ i : Fin (n+1), List.Vector α i.val) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_iff.mpr w.isLe⟩, w.val, rfl⟩
  invFun
    | ⟨i, v⟩ => ⟨v.val, by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_,_⟩, l, h⟩
    cases h
    rfl
public instance [Finite α] : Fintype (Word α n) := by
  letI := Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm
theorem Word.card [Fintype α] :
    Fintype.card (Word α n) =
      ∑ i : Fin (n+1), Fintype.card α ^ i.val := by
  rw [Fintype.card_congr Word.equiv]
  simp
namespace Series
public instance [Finite α] [Finite R] : Fintype (TWords R α n) := by
  classical
  letI := Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm
theorem card [Finite α] [Fintype R] :
    Fintype.card (TWords R α n) = Fintype.card R ^ Fintype.card (Word α n) := by
  classical
  rw [Fintype.card_congr coeffEquiv, Fintype.card_fun]
section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]
public def coeffEquivₗ : Series R α b ≃ₗ[S] (BWord α b → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem coeffEquivₗ_apply (f : Series R α b) : coeffEquivₗ S f = f.coeff := rfl
@[simp] theorem coeffEquivₗ_symm_apply (f : BWord α b → R) :
    (coeffEquivₗ S).symm f = ofFn f := rfl
public def coeffₗ (l : List α) : Series R α b →ₗ[S] R where
  toFun f := f l
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..
@[simp] theorem coeffₗ_apply (l : List α) (f : Series R α b) : coeffₗ S l f = f l := rfl
public instance [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm
end
theorem W_of_length_gt [Semiring R] (hl : n < l.length) :
    W l = (0 : TWords R α n) := W_long (by simpa using hl)
theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)
section
variable [Semiring R] [Finite α]
public def basis (R α : Type*) [Semiring R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)
public instance : Module.Free R (TWords R α n) := Module.Free.of_basis (basis R α n)
@[simp] theorem basis_repr (f : TWords R α n) (w : Word α n) :
    (basis R α n).repr f w = f w := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]
@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R := Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_apply (w : Word α n) :
    basis R α n w = W w := by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply, basis_repr, W_apply]
  simp [BWord.ext_iff]
theorem sum_W (f : TWords R α n) :
    ∑ w : Word α n, f w • W w = f := by
  simpa using (basis R α n).sum_repr f
theorem induction {P : TWords R α n → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (word : ∀ (l : List α), l.length ≤ n → P (W l))
    (f : TWords R α n) : P f := by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))
variable {M : Type*} [AddCommMonoid M] [Module R M]
theorem linear_ext {f g : TWords R α n →ₗ[R] M}
    (h : ∀ (l : List α), l.length ≤ n → f (W l) = g (W l)) : f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe
public def constr (x : Word α n → M) : TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x
@[simp] theorem constr_W (x : Word α n → M) (hl : l.length ≤ n) :
    (constr x : TWords R α n →ₗ[R] M) (W l) = x ⟨l, hl⟩ := by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l, hl⟩
theorem constr_apply (x : Word α n → M) (f : TWords R α n) :
    constr x f = ∑ w : Word α n, f w • x w := by
  simp [constr]
end
section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]
theorem alg_ext {f g : TWords R α n →ₐ[R] S}
    (h : ∀ a, f (X a) = g (X a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons, map_mul, map_mul, h, ih]
variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx
private theorem eval_aux (l : List α) :
    constr (fun w => (w.val.map x).prod) (W l : TWords R α n) = (l.map x).prod := by
  by_cases h : l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h), map_zero, hx _ (Nat.lt_of_not_ge h)]
public def eval : TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil, eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | smul _ _ i => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | smul _ _ i => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, i]
        | word _ _ => simp only [W_mul_W, eval_aux x hx, List.map_append, List.prod_append])
@[simp] theorem eval_W (l : List α) :
    eval x hx (W l : TWords R α n) = (l.map x).prod := eval_aux x hx l
@[simp] theorem eval_X (a : α) :
    eval x hx (X a : TWords R α n) = x a := by simp [X]
theorem eval_apply (f : TWords R α n) :
    eval x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := constr_apply _ _
end
public def OrderGE [Zero R] (f : Series R α b) (n : ℕ) : Prop :=
  ∀ l : List α, l.length < n → f l = 0
section
variable [Zero R] {f : Series R α b}
@[simp] theorem orderGE_zero (f : Series R α b) : f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim
theorem OrderGE.mono (hf : f.OrderGE n) (hm : m ≤ n) : f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)
@[simp] theorem OrderGE.zero (n : ℕ) : (0 : Series R α b).OrderGE n :=
  fun _ _ => zero_apply _
theorem OrderGE.eq_zero (hf : f.OrderGE n) (h : ¬ b.Allows n) : f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))), zero_apply]
@[simp] theorem orderGE_succ_iff (f : TWords R α n) : f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp), by rintro rfl; simp⟩
theorem orderGE_one_nil : f.OrderGE 1 ↔ f [] = 0 := by
  simp [OrderGE]
end
@[simp] theorem orderGE_one [CommSemiring R] {f : Series R α b} :
    f.OrderGE 1 ↔ aug f = 0 := orderGE_one_nil
namespace OrderGE
variable {f g : Series R α b}
theorem add [AddZeroClass R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f+g).OrderGE n := fun l hl => by rw [add_apply, hf _ hl, hg _ hl, add_zero]
theorem neg [AddGroup R] (hf : f.OrderGE n) :
    (-f).OrderGE n := fun l hl => by rw [neg_apply, hf _ hl, neg_zero]
theorem sub [AddGroup R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f-g).OrderGE n := fun l hl => by rw [sub_apply, hf _ hl, hg _ hl, sub_zero]
theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl
theorem smul [Zero R] [SMulZeroClass S R] (hf : f.OrderGE n) (s : S) :
    (s • f).OrderGE n := fun l hl => by rw [smul_apply, hf _ hl, smul_zero]
variable [Semiring R]
theorem mul (hf : f.OrderGE m) (hg : g.OrderGE n) :
    (f*g).OrderGE (m+n) := by
  intro l hl
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm : p.1.length < m
    · rw [hf _ hm, zero_mul]
    · rw [hg _ (by have := split_lengths hp; omega), mul_zero]
  · exact apply_long _ h
theorem mul_right (hf : f.OrderGE n) (g : Series R α b) :
    (f*g).OrderGE n := hf.mul (orderGE_zero _)
theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg
theorem pow (hf : f.OrderGE m) (n : ℕ) : (f^n).OrderGE (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf
theorem map [Semiring S] (hf : f.OrderGE n) (φ : R →+* S) :
    (map φ f).OrderGE n := fun l hl => by rw [map_apply, hf _ hl, map_zero]
end OrderGE
section
variable [Semiring R]
@[simp] theorem orderGE_W (l : List α) : (W l : Series R α b).OrderGE l.length := by
  classical
  intro q hq
  have : l ≠ q := by rintro rfl; exact lt_irrefl _ hq
  simp [this]
theorem orderGE_X (a : α) : (X a : Series R α b).OrderGE 1 := orderGE_W [a]
end
section
variable [CommSemiring R]
theorem OrderGE.trunc {f : Series R α b} (hf : f.OrderGE n) (h : c ≤ b) :
    (trunc h f).OrderGE n := by
  intro l hl
  by_cases h' : c.Allows l.length
  · rw [trunc_apply _ _ h', hf _ hl]
  · exact apply_long _ h'
theorem trunc_eq_zero (h : Bound.fin n ≤ b) {f : Series R α b} :
    trunc h f = 0 ↔ f.OrderGE (n+1) := by
  constructor
  · intro hf l hl
    have hm : (Bound.fin n).Allows l.length := Nat.lt_succ_iff.mp hl
    rw [← trunc_apply h f hm, hf, zero_apply]
  · intro hf
    exact (hf.trunc h).eq_zero (by simp)
theorem orderGE_pow {f : Series R α b} (hf : aug f = 0) (n : ℕ) :
    (f^n).OrderGE n := by simpa using (orderGE_one.mpr hf).pow n
theorem pow_eq_zero {f : TWords R α n} (hf : aug f = 0) :
    f^(n+1) = 0 := (orderGE_succ_iff _).mp (orderGE_pow hf _)
theorem orderGE_prod {x : β → Series R α b} (hx : ∀ i, aug (x i) = 0) (l : List β) :
    (l.map x).prod.OrderGE l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih
theorem prod_eq_zero {x : β → TWords R α n} (hx : ∀ i, aug (x i) = 0)
    (l : List β) (hl : n < l.length) : (l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)
end
section
variable [Semiring R] [DecidableEq α]
theorem X_mul_apply_cons (a a' : α) (f : Series R α b)
    (hl : b.Allows (a' :: l).length) :
    (X a * f : Series R α b) (a' :: l) = if a = a' then f l else 0 := by
  have hb : b.Allows 1 := hl.mono (by simp)
  rw [mul_apply _ _ hl, sum_splits_cons, X_apply_nil, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha : a = a' <;> simp [ha, hb]
  · rintro ⟨_|_, q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp
end
section
variable [CommSemiring R]
public def tail (a : α) : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => f (a :: l))
  map_add' _ _ := by apply Series.ext; intro _ h; simp [h]
  map_smul' _ _ := by apply Series.ext; intro _ h; simp [h]
@[simp] theorem tail_apply (a : α) (f : Series R α b) (l : List α) :
    tail a f l = f (a :: l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h, apply_long _ (fun h' => h (h'.mono (by simp)))]
theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]
theorem split_tail [Fintype α] (f : Series R α b) :
    const (aug f) + ∑ a : α, X a * tail a f = f := by
  classical
  apply Series.ext; intro l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]
end
section
variable [CommSemiring R] [CommSemiring S] [Finite α]
theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))
theorem ring_ext_aug {φ ψ : Series R α b →+* Series S β c}
    (hC : ∀ r, φ (const r) = ψ (const r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ := by
  let := Fintype.ofFinite α
  suffices hm : ∀ n (f : Series R α b) (l : List β), l.length < n → φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc : c.Allows l.length
    · rw [← split_tail f, map_add, map_add, hC, map_sum, map_sum, add_apply, add_apply,
          sum_apply, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← hX, mul_apply _ _ hc, mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0 : p.1 = []
      · rw [hp0, ← aug_apply, h, zero_mul, zero_mul]
      · have : p.2.length < n := by
          have hne : 0 < p.1.length := Nat.pos_of_ne_zero (by simpa)
          have := split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc, apply_long _ hc]
variable [Algebra R S]
omit [Finite α] in
theorem alg_const (φ : Series R α b →ₐ[R] Series S β c) (r : R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r
theorem alg_ext_aug {φ ψ : Series R α b →ₐ[R] Series S β c}
    (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h
theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx
theorem aug_alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0) (f : Series R α b) :
    aug (φ f) = algebraMap R S (aug f) := by
  let := Fintype.ofFinite α
  have hc (s : S) : aug (const s : Series S β c) = s := const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx, alg_const, hc]
end
section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f : ∀ n, Bound.fin n ≤ b → S →ₐ[R] TWords R α n)
  (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b) (s : S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf
public def ofTruncAlg : S →ₐ[R] Series R α b where
  toFun s := ofTrunc (fun n h => f n h s)
  map_zero' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_zero, map_zero])
  map_one' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_one, map_one])
  map_add' s t := trunc_ext (by
    intro n h
    rw [map_add, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t := trunc_ext (by
    intro n h
    rw [map_mul, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), AlgHom.commutes, AlgHom.commutes])
theorem trunc_ofTruncAlg (n : ℕ) (h : Bound.fin n ≤ b) (s : S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h
end
section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx
public def subst : Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])
@[simp] theorem subst_X (i : α) : subst x hx (X i) = x i := by
  refine trunc_ext fun n h => ?_
  rw [subst, trunc_ofTruncAlg, AlgHom.comp_apply, trunc_X, eval_X]
@[simp] theorem aug_subst (f : Series R α b) : aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _
@[simp] theorem subst_const (r : R) : subst x hx (const r) = const r := alg_const _ _
@[simp] theorem subst_W (l : List α) : subst x hx (W l) = (l.map x).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons, map_mul, subst_X, ih, List.map_cons, List.prod_cons]
theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])
theorem trunc_subst (h : c ≤ b) (f : Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f) := by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem subst_subst [Finite β] (y : β → Series R γ b) (hy : ∀ i, aug (y i) = 0)
    (f : Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f := by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]
theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]
omit hx in
@[simp] theorem subst_id (f : Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g := AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f
end
section
variable [CommSemiring R] [Finite α]
theorem subst_fin (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx) := alg_ext (by simp)
theorem subst_fin_apply (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (f : TWords R α n) :
    subst x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := by
  rw [subst_fin, eval_apply]
theorem subst_apply (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (l : List β) :
    subst x hx f l = ∑ w : Word α l.length, f w • (w.val.map x).prod l := by
  by_cases hl : b.Allows l.length
  · have h := Bound.fin_le.mpr hl
    have h' : (Bound.fin l.length).Allows l.length := le_rfl
    rw [← trunc_apply h _ h', trunc_subst, subst_fin_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply, trunc_apply _ _ w.isLe, ← trunc_apply h (w.val.map x).prod h',
        map_list_prod, List.map_map, Function.comp_def]
  · simp [apply_long _ hl]
end
theorem map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ : F) {x : M} (h : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))
variable [CommRing R]
private theorem geom {f : TWords R α n} (hf : aug f = 1) :
    let g := ∑ i ∈ Finset.range (n+1), (1 - f)^i
    f * g = 1 ∧ g * f = 1 := by
  have hz : (1-f)^(n+1) = 0 := pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)
private theorem unit_fin {f : TWords R α n} (hf : aug f = 1) : IsUnit f :=
  isUnit_iff_exists.mpr ⟨_, geom hf⟩
theorem isUnit_of_aug_one {f : Series R α b} (hf : aug f = 1) : IsUnit f := by
  let g := ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h : Bound.fin n ≤ b) : IsUnit (trunc h f) := unit_fin (by simp [hf])
  have hg (n) (h : Bound.fin n ≤ b) : trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..), trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g, trunc_ext fun n h => ?_, trunc_ext fun n h => ?_⟩
  · rw [map_mul, map_one, hg, Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul, map_one, hg, Ring.inverse_mul_cancel _ (hu n h)]
theorem isUnit_iff {f : Series R α b} : IsUnit f ↔ IsUnit (aug f) := by
  refine ⟨fun h => h.map aug, ?_⟩
  rintro ⟨u, hu⟩
  have h : aug (C (↑(u⁻¹ : Rˣ) : R) * f) = 1 := by
    rw [map_mul, ← hu]
    rw [show aug (C (↑(u⁻¹ : Rˣ) : R) : Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc, ← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)
theorem inverse_eq_sum {f : TWords R α n} (hf : aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1), (1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1
@[simp] theorem aug_inverse (f : Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f) := by
  by_cases h : IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt isUnit_iff.mpr h), map_zero]
@[simp] theorem trunc_inverse (h : c ≤ b) (f : Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (trunc h f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
@[simp] theorem subst_inverse [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (f : Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (subst x hx f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]
public def principal (R α : Type*) [CommRing R] (b : Bound) : Submonoid (Series R α b) where
  carrier := {f | aug f = 1}
  one_mem' := map_one aug
  mul_mem' := by simp +contextual
@[simp] theorem mem_principal {f : Series R α b} :
    f ∈ principal R α b ↔ aug f = 1 := Iff.rfl
@[simp] theorem aug_principal (f : principal R α b) : aug (f : Series R α b) = 1 := f.property
public instance : Group (principal R α b) where
  inv f := ⟨Ring.inverse f.val, by simp [Ring.inverse_one]⟩
  inv_mul_cancel f := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))
@[simp] theorem coe_principal_inv (f : principal R α b) :
    ((f⁻¹ : principal R α b) : Series R α b) = Ring.inverse f.val := rfl
end Series
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
open Path.Homotopic.Quotient Series
public structure PathBasis (C : Type*) [TopologicalSpace C] (α : Type*) where
  equiv {x y : C} : πpath x y ≃ FreeGroup α
  equiv_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    equiv (p.trans q) = equiv q * equiv p
theorem _root_.OAI361461.Curves.PathBasis.ext_iff.{_su0, _su1} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {α : Type _su1} {x y : OAI361461.Curves.PathBasis.{_su0, _su1} C α} : Eq.{max (_su0 + 1) (_su1 + 1)} x y ↔ Eq.{max (_su0 + 1) (_su1 + 1)} (@OAI361461.Curves.PathBasis.equiv.{_su0, _su1} C inst α x) (@OAI361461.Curves.PathBasis.equiv.{_su0, _su1} C inst α y) := by cases x; cases y; simp
theorem _root_.OAI361461.Curves.PathBasis.ext.{_su0, _su1} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {α : Type _su1} {x y : OAI361461.Curves.PathBasis.{_su0, _su1} C α} : Eq.{max (_su0 + 1) (_su1 + 1)} (@OAI361461.Curves.PathBasis.equiv.{_su0, _su1} C inst α x) (@OAI361461.Curves.PathBasis.equiv.{_su0, _su1} C inst α y) → Eq.{max (_su0 + 1) (_su1 + 1)} x y := by cases x; cases y; intros; simp_all
@[simp] theorem _simp_a73b_equiv_trans_1.{_su0, _su1} : ∀ {C : Type _su0} [inst : TopologicalSpace.{_su0} C] {α : Type _su1} (self : OAI361461.Curves.PathBasis.{_su0, _su1} C α) {x y z : C} (p : OAI361461.Curves.πpath.{_su0} x y) (q : OAI361461.Curves.πpath.{_su0} y z), Eq.{_su1 + 1} ((OAI361461.Curves.PathBasis.equiv.{_su0, _su1} self) (Path.Homotopic.Quotient.trans.{_su0} p q)) (HMul.hMul.{_su1, _su1, _su1} ((OAI361461.Curves.PathBasis.equiv.{_su0, _su1} self) q) ((OAI361461.Curves.PathBasis.equiv.{_su0, _su1} self) p)) := @_root_.OAI361461.Curves.PathBasis.equiv_trans.{_su0, _su1}
variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}
namespace PathBasis
variable (b : PathBasis C α)
@[simp] theorem equiv_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.equiv (p.cast hx hy) = b.equiv p := by subst u v; simp
public def loops (x : C) : FundamentalGroup C x ≃* FreeGroup α where
  __ := b.equiv
  map_mul' p q := b.equiv_trans q p
theorem loops_apply (p : FundamentalGroup C x) :
    b.loops x p = b.equiv p := rfl
@[simp] theorem equiv_refl (x : C) : b.equiv (refl x) = 1 := map_one (b.loops x)
@[simp] theorem equiv_symm (p : πpath x y) :
    b.equiv p.symm = (b.equiv p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← equiv_trans, trans_symm, equiv_refl])
public def refPath (x y : C) : πpath x y := b.equiv.symm 1
@[simp] theorem equiv_refPath (x y : C) : b.equiv (b.refPath x y) = 1 :=
  b.equiv.apply_symm_apply _
@[simp] theorem refPath_self (x : C) : b.refPath x x = refl x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_symm (x y : C) : (b.refPath x y).symm = b.refPath y x :=
  b.equiv.injective (by simp)
@[simp] theorem refPath_trans (x y z : C) :
    (b.refPath x y).trans (b.refPath y z) = b.refPath x z :=
  b.equiv.injective (by simp)
include b in
theorem joined (x y : C) : Joined x y := by
  obtain ⟨p, _⟩ := mk_surjective (b.refPath x y)
  exact ⟨p⟩
public def gen (x : C) (i : α) : πpath x x := b.equiv.symm (FreeGroup.of i)
@[simp] theorem equiv_gen (x : C) (i : α) :
    b.equiv (b.gen x i) = FreeGroup.of i := b.equiv.apply_symm_apply _
theorem gen_change_point (x y : C) (i : α) :
    b.gen y i =
      (b.refPath y x).trans ((b.gen x i).trans (b.refPath x y)) :=
  b.equiv.injective (by simp)
theorem hom_ext {M : Type*} [Monoid M] {f g : FundamentalGroup C x →* M}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  let e := (b.loops x).symm
  have he : f.comp e.toMonoidHom = g.comp e.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MonoidHom.ext fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    exact DFunLike.congr_fun he q
public def reindex (e : α ≃ β) : PathBasis C β where
  equiv := b.equiv.trans (FreeGroup.freeGroupCongr e).toEquiv
  equiv_trans p q := by
    change FreeGroup.freeGroupCongr e (b.equiv _) = _
    rw [equiv_trans, map_mul]
    rfl
theorem reindex_equiv (e : α ≃ β) (p : πpath x y) :
    (b.reindex e).equiv p = FreeGroup.freeGroupCongr e (b.equiv p) := rfl
@[simp] theorem reindex_refPath (e : α ≃ β) (x y : C) :
    (b.reindex e).refPath x y = b.refPath x y :=
  (b.reindex e).equiv.injective (by rw [equiv_refPath, reindex_equiv]; simp)
@[simp] theorem reindex_gen (e : α ≃ β) (x : C) (i : β) :
    (b.reindex e).gen x i = b.gen x (e.symm i) :=
  (b.reindex e).equiv.injective (by rw [equiv_gen, reindex_equiv]; simp)
public def toLoop (path : ∀ x : C, πpath a x) (x y : C) :
    πpath x y ≃ FundamentalGroup C a :=
  show πpath x y ≃ πpath a a from
  { toFun := fun p => (path x).trans (p.trans (path y).symm)
    invFun := fun q => (path x).symm.trans (q.trans (path y))
    left_inv := by intro; simp
    right_inv := by intro; simp }
section
variable (path : ∀ x : C, πpath a x) (e : FundamentalGroup C a ≃* FreeGroup α)
public def ofFundamentalGroup : PathBasis C α where
  equiv := (toLoop path _ _).trans e.toEquiv
  equiv_trans {x y z} p q := by
    change e ((path x).trans ((p.trans q).trans (path z).symm)) =
      e ((path y).trans (q.trans (path z).symm)) *
        e ((path x).trans (p.trans (path y).symm))
    rw [← map_mul, FundamentalGroup.mul_def]
    simp
theorem ofFundamentalGroup_equiv (p : πpath x y) :
    (ofFundamentalGroup path e).equiv p =
      e ((path x).trans (p.trans (path y).symm)) := rfl
theorem ofFundamentalGroup_refPath (x y : C) :
    (ofFundamentalGroup path e).refPath x y = (path x).symm.trans (path y) := by
  apply (ofFundamentalGroup path e).equiv.injective
  rw [equiv_refPath, ofFundamentalGroup_equiv]
  simp
  exact (map_one e).symm
theorem ofFundamentalGroup_loops (h : path a = refl a) :
    (ofFundamentalGroup path e).loops a = e := by
  ext p
  rw [loops_apply, ofFundamentalGroup_equiv, h]
  simp
theorem ofFundamentalGroup_gen (h : path a = refl a) (i : α) :
    (ofFundamentalGroup path e).gen a i = e.symm (FreeGroup.of i) :=
  congrArg (fun f => MulEquiv.symm f (FreeGroup.of i)) (ofFundamentalGroup_loops path e h)
end
theorem exists_ofFundamentalGroup [PathConnectedSpace C]
    (e : FundamentalGroup C a ≃* FreeGroup α) :
    ∃ b : PathBasis C α, b.loops a = e := by
  classical
  let p : ∀ x : C, πpath a x := fun x => .mk (PathConnectedSpace.somePath a x)
  exact ⟨ofFundamentalGroup (Function.update p a (refl a)) e,
    ofFundamentalGroup_loops _ _ (Function.update_self ..)⟩
end PathBasis
public structure PathSeries (C : Type*) [TopologicalSpace C] (R : Type*) [CommRing R]
    (β : Type*) (n : ℕ) where
  app {x y : C} : πpath x y → TWords R β n
  aug_app {x y : C} (p : πpath x y) : aug (app p) = 1
  app_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    app (p.trans q) = app q * app p
theorem _root_.OAI361461.Curves.PathSeries.ext_iff.{_su0, _su1, _su2} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {R : Type _su1} {inst_1 : CommRing.{_su1} R} {β : Type _su2} {n : ℕ} {x y : OAI361461.Curves.PathSeries.{_su0, _su1, _su2} C R β n} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (@OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n x) (@OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n y) := by cases x; cases y; simp
theorem _root_.OAI361461.Curves.PathSeries.ext.{_su0, _su1, _su2} {C : Type _su0} {inst : TopologicalSpace.{_su0} C} {R : Type _su1} {inst_1 : CommRing.{_su1} R} {β : Type _su2} {n : ℕ} {x y : OAI361461.Curves.PathSeries.{_su0, _su1, _su2} C R β n} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (@OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n x) (@OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} C inst R inst_1 β n y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
@[simp] theorem _simp_a73b_app_trans_2.{_su0, _su1, _su2} : ∀ {C : Type _su0} [inst : TopologicalSpace.{_su0} C] {R : Type _su1} [inst_1 : CommRing.{_su1} R] {β : Type _su2} {n : ℕ} (self : OAI361461.Curves.PathSeries.{_su0, _su1, _su2} C R β n) {x y z : C} (p : OAI361461.Curves.πpath.{_su0} x y) (q : OAI361461.Curves.πpath.{_su0} y z), Eq.{max (_su1 + 1) (_su2 + 1)} (OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} self (Path.Homotopic.Quotient.trans.{_su0} p q)) (HMul.hMul.{max _su1 _su2, max _su1 _su2, max _su1 _su2} (OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} self q) (OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} self p)) := @_root_.OAI361461.Curves.PathSeries.app_trans.{_su0, _su1, _su2}
@[simp] theorem _simp_a73b_aug_app_3.{_su0, _su1, _su2} : ∀ {C : Type _su0} [inst : TopologicalSpace.{_su0} C] {R : Type _su1} [inst_1 : CommRing.{_su1} R] {β : Type _su2} {n : ℕ} (self : OAI361461.Curves.PathSeries.{_su0, _su1, _su2} C R β n) {x y : C} (p : OAI361461.Curves.πpath.{_su0} x y), Eq.{_su1 + 1} (OAI361461.Curves.Series.aug.{_su2, _su1} (OAI361461.Curves.PathSeries.app.{_su0, _su1, _su2} self p)) 1 := @_root_.OAI361461.Curves.PathSeries.aug_app.{_su0, _su1, _su2}
namespace PathSeries
variable [CommRing R] (s : PathSeries C R β n)
@[simp] theorem app_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    s.app (p.cast hx hy) = s.app p := by subst u v; simp
theorem isUnit_app (p : πpath x y) : IsUnit (s.app p) := isUnit_of_aug_one (s.aug_app p)
@[simp] theorem app_refl (x : C) : s.app (refl x) = 1 :=
  (s.isUnit_app (refl x)).mul_left_cancel (by rw [← app_trans, refl_trans, mul_one])
@[simp] theorem app_symm (p : πpath x y) :
    s.app p.symm = Ring.inverse (s.app p) :=
  (s.isUnit_app p).mul_left_cancel (by
    rw [Ring.mul_inverse_cancel _ (s.isUnit_app p), ← app_trans]
    simp)
public def loopHom (x : C) : FundamentalGroup C x →* TWords R β n where
  toFun := s.app
  map_one' := s.app_refl x
  map_mul' p q := s.app_trans q p
theorem loopHom_apply (p : FundamentalGroup C x) :
    s.loopHom x p = s.app p := rfl
public def pull (f : C(D,C)) : PathSeries D R β n where
  app p := s.app (p.map f)
  aug_app := by simp
  app_trans := by simp
@[simp] theorem pull_app (f : C(D,C)) {x y : D} (p : πpath x y) :
    (s.pull f).app p = s.app (p.map f) := rfl
end PathSeries
namespace Series
variable [CommRing R] {d : Bound}
public def magnusPrincipal (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* principal R α d :=
  FreeGroup.lift (fun i => ⟨1 + X i, by simp⟩)
public def magnus (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* Series R α d :=
  (principal R α d).subtype.comp (magnusPrincipal R d)
@[simp] theorem aug_magnus (g : FreeGroup α) :
    aug (magnus R d g) = 1 := aug_principal (magnusPrincipal R d g)
@[simp] theorem magnus_of (i : α) :
    magnus R d (FreeGroup.of i) = 1 + X i := by
  simp [magnus, magnusPrincipal]
@[simp] theorem trunc_magnus {c : Bound} (h : c ≤ d) (g : FreeGroup α) :
    trunc h (magnus R d g) = magnus R c g :=
  DFunLike.congr_fun (f := (trunc h).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
@[simp] theorem map_magnus [CommRing S] (φ : R →+* S) (g : FreeGroup α) :
    map φ (magnus R d g) = magnus S d g :=
  DFunLike.congr_fun (f := (map φ).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g
end Series
namespace PathBasis
variable (b : PathBasis C α)
public def betti (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : TWords R α n :=
  magnus R _ (b.equiv p)
variable [CommRing R]
@[simp] theorem betti_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.betti R n (p.cast hx hy) = b.betti R n p := by subst u v; simp
@[simp] theorem aug_betti (p : πpath x y) : aug (b.betti R n p) = 1 := aug_magnus _
@[simp] theorem betti_nil (p : πpath x y) : b.betti R n p [] = 1 :=
  (b.aug_betti (R := R) (n := n) p)
@[simp] theorem betti_refl (x : C) : b.betti R n (refl x) = 1 := by simp [betti]
@[simp] theorem betti_refPath (x y : C) : b.betti R n (b.refPath x y) = 1 := by simp [betti]
@[simp] theorem betti_gen (x : C) (i : α) : b.betti R n (b.gen x i) = 1 + X i := by simp [betti]
@[simp] theorem betti_trans (p : πpath x y) (q : πpath y z) :
    b.betti R n (p.trans q) = b.betti R n q * b.betti R n p := by simp [betti]
@[simp] theorem map_betti [CommRing S] (φ : R →+* S) (p : πpath x y) :
    Series.map φ (b.betti R n p) = b.betti S n p := map_magnus φ _
@[simp] theorem trunc_betti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : πpath x y) :
    trunc h (b.betti R n p) = b.betti R m p := trunc_magnus h _
public def bettiSeries (R : Type*) [CommRing R] (n : ℕ) : PathSeries C R α n where
  app := b.betti R n
  aug_app := b.aug_betti
  app_trans := b.betti_trans
@[simp] theorem bettiSeries_app (p : πpath x y) :
    (b.bettiSeries R n).app p = b.betti R n p := rfl
theorem isUnit_betti (p : πpath x y) : IsUnit (b.betti R n p) :=
  isUnit_of_aug_one (b.aug_betti p)
@[simp] theorem betti_symm (p : πpath x y) :
    b.betti R n p.symm = Ring.inverse (b.betti R n p) :=
  (b.bettiSeries R n).app_symm p
variable [Finite α]
theorem betti_induction (x y : C) ⦃R : Type*⦄ [CommRing R] {n : ℕ}
    {P : TWords R α n → Prop}
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (path : ∀ p : πpath x y, P (b.betti R n p))
    (f : TWords R α n) : P f := by
  refine Series.induction ?_ add smul ?_ f
  · simpa using smul 0 _ (path (b.refPath x y))
  · intro l hl
    clear hl
    suffices h : ∀ p : πpath x y, P (b.betti R n p * W l) by
      simpa using h (b.refPath x y)
    induction l with
    | nil => simpa
    | cons i l ih =>
      intro p
      have h := add _ _ (ih ((b.gen x i).trans p)) (smul (-1) _ (ih p))
      rw [betti_trans, betti_gen, mul_add, mul_one, add_mul, neg_one_smul,
          add_comm _ (_ * _ * _), add_assoc, add_neg_cancel, add_zero, mul_assoc,
          ← W_cons] at h
      exact h
theorem span_betti (x y : C) :
    Submodule.span R (Set.range (b.betti R n : πpath x y → _)) = ⊤ := by
  refine top_unique fun f hf => ?_
  clear hf
  induction f using b.betti_induction x y with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p, rfl⟩
theorem betti_ext (x y : C) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : πpath x y, f (b.betti R n p) = g (b.betti R n p)) : f = g := by
  refine LinearMap.ext fun u => ?_
  induction u using b.betti_induction x y with
  | add _ _ i j => rw [map_add, map_add, i, j]
  | smul _ _ i => rw [map_smul, map_smul, i]
  | path p => exact h p
section
variable (s : PathSeries C R β n)
public def liftLoop (x : C) : TWords R α n →ₐ[R] TWords R β n :=
  Series.subst (fun i => s.app (b.gen x i) - 1) (by simp)
@[simp] theorem liftLoop_X (x : C) (i : α) :
    b.liftLoop s x (X i) = s.app (b.gen x i) - 1 := subst_X ..
@[simp] theorem liftLoop_betti (p : πpath x x) :
    b.liftLoop s x (b.betti R n p) = s.app p := by
  have h : (b.liftLoop s x).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      s.loopHom x := by
    apply b.hom_ext
    intro i
    change b.liftLoop s x (b.betti R n _) = s.app _
    simp
  exact DFunLike.congr_fun h p
public def lift (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  (LinearMap.mulLeft R (s.app (b.refPath x y))).comp (b.liftLoop s x).toLinearMap
theorem lift_apply (x y : C) (f : TWords R α n) :
    b.lift s x y f = s.app (b.refPath x y) * b.liftLoop s x f := rfl
theorem lift_self (x : C) :
    b.lift s x x = (b.liftLoop s x).toLinearMap :=
  LinearMap.ext fun _ => by simp [lift_apply]
@[simp] theorem lift_one (x y : C) :
    b.lift s x y 1 = s.app (b.refPath x y) := by simp [lift_apply]
@[simp] theorem lift_betti (p : πpath x y) :
    b.lift s x y (b.betti R n p) = s.app p := by
  have h : b.betti R n p = b.betti R n (p.trans (b.refPath y x)) := by simp
  rw [h, lift_apply, liftLoop_betti, ← s.app_trans]
  simp
theorem lift_mul (x y z : C) (f g : TWords R α n) :
    b.lift s x z (f * g) = b.lift s y z f * b.lift s x y g := by
  induction f using b.betti_induction y z with
  | add _ _ i j => rw [add_mul, map_add, i, j, map_add, add_mul]
  | smul _ _ i => rw [smul_mul_assoc, map_smul, i, map_smul, smul_mul_assoc]
  | path q =>
    induction g using b.betti_induction x y with
    | add _ _ i j => rw [mul_add, map_add, i, j, map_add, mul_add]
    | smul _ _ i => rw [mul_smul_comm, map_smul, i, map_smul, mul_smul_comm]
    | path p => rw [← betti_trans, lift_betti, s.app_trans, lift_betti, lift_betti]
@[simp] theorem aug_liftLoop (x : C) (f : TWords R α n) :
    aug (b.liftLoop s x f) = aug f := aug_subst ..
@[simp] theorem aug_lift (x y : C) (f : TWords R α n) :
    aug (b.lift s x y f) = aug f := by simp [lift_apply]
theorem orderGE_lift (x y : C) {f : TWords R α n} {m : ℕ}
    (hf : f.OrderGE m) : (b.lift s x y f).OrderGE m := by
  rw [lift_apply, liftLoop]
  exact (hf.subst _ _).mul_left _
theorem lift_W (x y : C) (l : List α) :
    b.lift s x y (W l) =
      s.app (b.refPath x y) * (l.map (fun i => s.app (b.gen x i) - 1)).prod := by
  rw [lift_apply, liftLoop, subst_W]
theorem map_lift [CommRing S] (s' : PathSeries C S β n) (φ : R →+* S)
    (x y : C) (h : ∀ p : πpath x y, Series.map φ (s.app p) = s'.app p)
    (f : TWords R α n) :
    Series.map φ (b.lift s x y f) = b.lift s' x y (Series.map φ f) := by
  induction f using b.betti_induction x y with
  | add _ _ i j => simp only [map_add, i, j]
  | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
  | path _ => rw [lift_betti, h, map_betti, lift_betti]
theorem trunc_lift {m : ℕ} (s' : PathSeries C R β m) (hle : Bound.fin m ≤ .fin n)
    (x y : C) (h : ∀ p : πpath x y, trunc hle (s.app p) = s'.app p)
    (f : TWords R α n) :
    trunc hle (b.lift s x y f) = b.lift s' x y (trunc hle f) := by
  induction f using b.betti_induction x y <;> simp [*]
end
public def push (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis D β)
    (f : C(C,D)) (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  b.lift ((b'.bettiSeries R n).pull f) x y
section
variable (b' : PathBasis D β) (f : C(C,D))
@[simp] theorem push_betti (p : πpath x y) :
    b.push R n b' f x y (b.betti R n p) = b'.betti R n (p.map f) :=
  b.lift_betti ((b'.bettiSeries R n).pull f) p
@[simp] theorem aug_push (x y : C) (v : TWords R α n) :
    aug (b.push R n b' f x y v) = aug v := b.aug_lift ..
theorem orderGE_push (x y : C) {v : TWords R α n} {m : ℕ} (h : v.OrderGE m) :
    (b.push R n b' f x y v).OrderGE m := b.orderGE_lift _ x y h
theorem push_mul (x y z : C) (v w : TWords R α n) :
    b.push R n b' f x z (v * w) =
      b.push R n b' f y z v * b.push R n b' f x y w :=
  b.lift_mul ..
theorem map_push [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.push R n b' f x y v) = b.push S n b' f x y (Series.map φ v) := by
  apply map_lift
  simp
theorem trunc_push {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v : TWords R α n) :
    trunc h (b.push R n b' f x y v) = b.push R m b' f x y (trunc h v) := by
  apply trunc_lift
  simp
variable [Finite β]
theorem push_surjective (x y : C) (h : Function.Surjective (fun p : πpath x y => p.map f)) :
    Function.Surjective (b.push R n b' f x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q, rfl⟩ := h p
    exact ⟨_, b.push_betti b' f q⟩
theorem push_push {E γ : Type*} [TopologicalSpace E]
    (b'' : PathBasis E γ) (g : C(D,E)) (x y : C) (v : TWords R α n) :
    b'.push R n b'' g (f x) (f y) (b.push R n b' f x y v) =
      b.push R n b'' (g.comp f) x y v := by
  induction v using b.betti_induction x y <;> simp [*, map_comp]
end
@[simp] theorem push_id (x y : C) (v : TWords R α n) :
    b.push R n b (.id C) x y v = v := by
  induction v using b.betti_induction x y <;> simp [*]
theorem push_bijective [Finite β] (b' : PathBasis D β) (e : C ≃ₜ D) (x y : C) :
    Function.Bijective (b.push R n b' e x y) := by
  have h : Function.LeftInverse (b'.push R n b e.symm (e x) (e y)) (b.push R n b' e x y) := by
    intro v
    simpa [show (e.symm : C(D,C)).comp e = .id C from ContinuousMap.ext e.left_inv] using
      b.push_push b' e b e.symm x y v
  refine ⟨h.injective, fun w => ⟨b'.push R n b e.symm (e x) (e y) w, ?_⟩⟩
  simpa [show (e : C(C,D)).comp e.symm = .id D from ContinuousMap.ext e.right_inv] using
    b'.push_push b e.symm b' e (e x) (e y) w
variable [Finite β]
public def changeBasis (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (x y : C) : TWords R α n ≃ₗ[R] TWords R β n :=
  LinearEquiv.ofLinearMap (b.lift (b'.bettiSeries R n) x y) (b'.lift (b.bettiSeries R n) x y)
    (b'.betti_ext x y (by simp)) (b.betti_ext x y (by simp))
section
variable (b' : PathBasis C β)
variable {γ : Type*} [Finite γ]
@[simp] theorem changeBasis_symm (x y : C) :
    (b.changeBasis R n b' x y).symm = b'.changeBasis R n b x y := rfl
theorem changeBasis_apply (x y : C) (v : TWords R α n) :
    b.changeBasis R n b' x y v = b.lift (b'.bettiSeries R n) x y v := rfl
@[simp] theorem changeBasis_betti (p : πpath x y) :
    b.changeBasis R n b' x y (b.betti R n p) = b'.betti R n p :=
  b.lift_betti (b'.bettiSeries R n) p
@[simp] theorem changeBasis_self (x y : C) :
    b.changeBasis R n b x y = .refl R _ :=
  LinearEquiv.toLinearMap_injective (b.betti_ext x y (by simp))
@[simp] theorem changeBasis_changeBasis (b'' : PathBasis C γ) (x y : C)
    (v : TWords R α n) :
    b'.changeBasis R n b'' x y (b.changeBasis R n b' x y v) =
      b.changeBasis R n b'' x y v := by
  induction v using b.betti_induction x y <;> simp [*]
@[simp] theorem changeBasis_one (x y : C) :
    b.changeBasis R n b' x y 1 = b'.betti R n (b.refPath x y) :=
  b.lift_one (b'.bettiSeries R n) x y
theorem changeBasis_mul (x y z : C) (u v : TWords R α n) :
    b.changeBasis R n b' x z (u * v) =
      b.changeBasis R n b' y z u * b.changeBasis R n b' x y v :=
  b.lift_mul (b'.bettiSeries R n) x y z u v
@[simp] theorem aug_changeBasis (x y : C) (v : TWords R α n) :
    aug (b.changeBasis R n b' x y v) = aug v := b.aug_lift ..
@[simp] theorem orderGE_changeBasis (x y : C) (v : TWords R α n) (m : ℕ) :
    (b.changeBasis R n b' x y v).OrderGE m ↔ v.OrderGE m := by
  refine ⟨fun h => ?_, b.orderGE_lift _ x y⟩
  rw [← (b.changeBasis R n b' x y).symm_apply_apply v, changeBasis_symm]
  exact b'.orderGE_lift _ x y h
theorem map_changeBasis [CommRing S] (φ : R →+* S) (x y : C) (v : TWords R α n) :
    Series.map φ (b.changeBasis R n b' x y v) =
      b.changeBasis S n b' x y (Series.map φ v) := by
  simp only [changeBasis_apply]
  apply map_lift
  simp
theorem trunc_changeBasis {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v : TWords R α n) :
    trunc h (b.changeBasis R n b' x y v) =
      b.changeBasis R m b' x y (trunc h v) := by
  simp only [changeBasis_apply]
  apply trunc_lift
  simp
theorem push_id_eq (x y : C) :
    b.push R n b' (.id C) x y = (b.changeBasis R n b' x y).toLinearMap :=
  b.betti_ext x y (by simp)
end
public def transport (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (a : C) (p : πpath x y) : TWords R α n ≃ₗ[R] TWords R β n :=
  (b.changeBasis R n b' a x).trans (Units.mulLeftLinearEquiv R _ (b'.isUnit_betti p).unit)
variable (b' : PathBasis C β)
theorem transport_apply (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b' a p v =
      b'.betti R n p * b.changeBasis R n b' a x v := rfl
@[simp] theorem transport_betti (p : πpath x y) (q : πpath a x) :
    b.transport R n b' a p (b.betti R n q) = b'.betti R n (q.trans p) := by
  rw [transport_apply, changeBasis_betti, betti_trans]
@[simp] theorem transport_refl (a x : C) :
    b.transport R n b' a (refl x) = b.changeBasis R n b' a x :=
  LinearEquiv.ext fun _ => by simp [transport_apply]
theorem transport_same (a : C) (p : πpath x y) (v : TWords R α n) :
    b.transport R n b a p v = b.betti R n p * v := by simp [transport_apply]
theorem transport_transport {γ : Type*} [Finite γ] (b'' : PathBasis C γ)
    (a : C) (p : πpath x y) (q : πpath y z) (v : TWords R α n) :
    b'.transport R n b'' a q (b.transport R n b' a p v) =
      b.transport R n b'' a (p.trans q) v := by
  induction v using b.betti_induction a x <;> simp [*, -betti_trans]
@[simp] theorem transport_symm (a : C) (p : πpath x y) :
    (b.transport R n b' a p).symm = b'.transport R n b a p.symm :=
  LinearEquiv.ext fun _ => (b.transport R n b' a p).injective (by simp [transport_transport])
@[simp] theorem aug_transport (a : C) (p : πpath x y) (v : TWords R α n) :
    aug (b.transport R n b' a p v) = aug v := by simp [transport_apply]
@[simp] theorem orderGE_transport (a : C) (p : πpath x y) (v : TWords R α n) (m : ℕ) :
    (b.transport R n b' a p v).OrderGE m ↔ v.OrderGE m := by
  constructor
  · intro h
    rw [← (b.transport R n b' a p).symm_apply_apply v, transport_symm, transport_apply]
    exact OrderGE.mul_left (by simpa) _
  · intro h
    rw [transport_apply]
    exact OrderGE.mul_left (by simpa) _
theorem map_transport [CommRing S] (φ : R →+* S) (a : C) (p : πpath x y) (v : TWords R α n) :
    Series.map φ (b.transport R n b' a p v) =
      b.transport S n b' a p (Series.map φ v) := by
  simp [transport_apply, map_changeBasis]
theorem trunc_transport {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (a : C) (p : πpath x y) (v : TWords R α n) :
    trunc h (b.transport R n b' a p v) =
      b.transport R m b' a p (trunc h v) := by
  simp [transport_apply, trunc_changeBasis]
end PathBasis
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
open Polynomial
public structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
public def R : Type := Localization.Away L.d
public instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
public instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
public instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
public instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
public instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
public instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d
public instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance
public def t : L.R := algebraMap k[X] L.R X
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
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
public def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset
theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]
public def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩
public def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩
end Line
public structure Cover (L : Line k) where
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
public noncomputable instance _inst_8183_ring_1 : {k : Type} → [inst : Field.{0} k] → {L : OAI361461.Curves.Line k} → (self : OAI361461.Curves.Cover L) → CommRing.{0} self.carrier := @_root_.OAI361461.Curves.Cover.ring
public noncomputable instance _inst_8183_alg_2 : {k : Type} → [inst : Field.{0} k] → {L : OAI361461.Curves.Line k} → (self : OAI361461.Curves.Cover L) → Algebra.{0, 0} L.R self.carrier := @_root_.OAI361461.Curves.Cover.alg
public noncomputable instance _inst_8183_poly_3 : {k : Type} → [inst : Field.{0} k] → {L : OAI361461.Curves.Line k} → (self : OAI361461.Curves.Cover L) → Algebra.{0, 0} (Polynomial.{0} k) self.carrier := @_root_.OAI361461.Curves.Cover.poly
public noncomputable instance _inst_8183_base_4 : {k : Type} → [inst : Field.{0} k] → {L : OAI361461.Curves.Line k} → (self : OAI361461.Curves.Cover L) → Algebra.{0, 0} k self.carrier := @_root_.OAI361461.Curves.Cover.base
public noncomputable instance _inst_8183_towerPoly_5 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI361461.Curves.Line k} (self : OAI361461.Curves.Cover L), IsScalarTower.{0, 0, 0} (Polynomial.{0} k) L.R self.carrier := @_root_.OAI361461.Curves.Cover.towerPoly
public noncomputable instance _inst_8183_tower_6 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI361461.Curves.Line k} (self : OAI361461.Curves.Cover L), IsScalarTower.{0, 0, 0} k L.R self.carrier := @_root_.OAI361461.Curves.Cover.tower
public noncomputable instance _inst_8183_finite_7 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI361461.Curves.Line k} (self : OAI361461.Curves.Cover L), Module.Finite.{0, 0} L.R self.carrier := @_root_.OAI361461.Curves.Cover.finite
public noncomputable instance _inst_8183_etale_8 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI361461.Curves.Line k} (self : OAI361461.Curves.Cover L), Algebra.Etale.{0, 0} L.R self.carrier := @_root_.OAI361461.Curves.Cover.etale
public instance : CoeSort (Cover L) Type := ⟨carrier⟩
variable (A : Cover L)
public instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]
public instance : Module.Free L.R A := by infer_instance
public def deg : ℕ := Module.finrank L.R A
public def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _
public def t : A := algebraMap L.R A L.t
theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M : Type*} [CommRing M]
public abbrev Pt (ι : k →+* M) := Sol ι A
public def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t
public abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}
public def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)
theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)
theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero
theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _
variable {A} {B : Cover L}
public def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)
@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl
@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]
theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _
public def unit (L : Line k) : Cover L where carrier := L.R
public def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz
public def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }
variable (A) {ι : k →+* M}
public def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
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
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAI361461.Curves
section Omega
variable {k A B C : Type*} [CommRing k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma omega_induction {P : Ω[A⁄k] → Prop} (w : Ω[A⁄k])
    (term : ∀ a b : A, P (a • D k A b)) (add : ∀ w v, P w → P v → P (w+v)) : P w := by
  obtain ⟨w,rfl⟩ := tensorProductTo_surjective k A w
  induction w with
  | zero => simpa using term 0 0
  | tmul a b => rw [Derivation.tensorProductTo_tmul]; exact term a b
  | add w v hw hv => rw [map_add]; exact add _ _ hw hv
noncomputable local instance _linst_510f_of_commMonoid_1.{_su0, _su1, _su2} : ∀ (A : Type _su0) (B : Type _su1) (G : Type _su2) [inst : CommMonoid.{_su2} G] [inst_1 : SMul.{_su0, _su2} A G] [inst_2 : SMul.{_su1, _su2} B G] [IsScalarTower.{_su0, _su2, _su2} A G G] [IsScalarTower.{_su1, _su2, _su2} B G G], SMulCommClass.{_su0, _su1, _su2} A B G := @_root_.SMulCommClass.of_commMonoid.{_su0, _su1, _su2}
section
variable (K : Type*) [CommRing K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def omegaMapTo (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄K] :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  (KaehlerDifferential.map k K A B).restrictScalars k
@[simp]
lemma omegaMapTo_D (f : A →ₐ[k] B) (a : A) :
    omegaMapTo K f (D k A a) = D K B (f a) :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  map_D k K A B a
@[simp]
lemma omegaMapTo_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMapTo K f (a • w) = f a • omegaMapTo K f w := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  change _ = algebraMap A B a • _
  rw [algebraMap_smul]
  exact LinearMap.map_smul (KaehlerDifferential.map k K A B) a w
lemma omegaMapTo_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    omegaMapTo K (IsScalarTower.toAlgHom k A B) =
      (KaehlerDifferential.map k K A B).restrictScalars k := by
  refine LinearMap.ext ?_
  intro w
  change _ = KaehlerDifferential.map k K A B w
  induction w using omega_induction with
  | term a b => rw [omegaMapTo_smul, omegaMapTo_D,
      LinearMap.map_smul, map_D, IsScalarTower.toAlgHom_apply, algebraMap_smul]; rfl
  | add w v hw hv => rw [map_add, map_add, hw, hv]
end
public def omegaMap (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄k] := omegaMapTo k f
@[simp]
lemma omegaMap_D (f : A →ₐ[k] B) (a : A) :
    omegaMap f (D k A a) = D k B (f a) :=
  omegaMapTo_D _ f a
@[simp]
lemma omegaMap_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMap f (a • w) = f a • omegaMap f w :=
  omegaMapTo_smul _ f a w
@[simp]
lemma omegaMap_id (w : Ω[A⁄k]) : omegaMap (AlgHom.id k A) w = w := by
  induction w using omega_induction <;> simp [*]
lemma omegaMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    omegaMap (g.comp f) w = omegaMap g (omegaMap f w) := by
  induction w using omega_induction <;> simp [*]
public def omegaExpr (k : Type*) [CommRing k] [Algebra k A] (l : List (A × A)) : Ω[A⁄k] :=
  (l.map fun p => p.1 • D k A p.2).sum
lemma exists_omegaExpr (w : Ω[A⁄k]) : ∃ l, omegaExpr k l = w := by
  induction w using omega_induction with
  | term a b => exact ⟨[(a,b)], by simp [omegaExpr]⟩
  | add w v hw hv =>
    obtain ⟨l,rfl⟩ := hw
    obtain ⟨m,rfl⟩ := hv
    exact ⟨l++m, by simp [omegaExpr]⟩
end Omega
variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma classOf_eq_zero (w : Ω[A⁄k]) :
    classOf k A w = 0 ↔ ∃ a, D k A a = w :=
  Submodule.Quotient.mk_eq_zero _
@[simp]
lemma classOf_D (a : A) : classOf k A (D k A a) = 0 :=
  (classOf_eq_zero _).mpr ⟨a,rfl⟩
variable (k A) in
lemma classOf_surjective : Function.Surjective (classOf k A) :=
  Submodule.mkQ_surjective _
namespace HdR
section
variable (K : Type*) [Field K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def mapTo (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR K B :=
  Submodule.liftQ _ (((classOf K B).restrictScalars k).comp (omegaMapTo K f)) <| by
    rintro _ ⟨x,rfl⟩
    change classOf K B (omegaMapTo K f (D k A x)) = 0
    rw [omegaMapTo_D, classOf_D]
@[simp]
lemma mapTo_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    mapTo K f (classOf k A w) = classOf K B (omegaMapTo K f w) := rfl
end
public def map (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR k B := mapTo k f
@[simp]
lemma map_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    map f (classOf k A w) = classOf k B (omegaMap f w) := rfl
@[simp]
lemma map_id (x : HdR k A) : map (AlgHom.id k A) x = x := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, omegaMap_id]
lemma map_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (x : HdR k A) :
    map (g.comp f) x = map g (map f x) := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, map_classOf, map_classOf, omegaMap_comp]
end HdR
section Pushout
variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]
noncomputable local instance _linst_510f_of_commMonoid_2.{_su0, _su1, _su2} : ∀ (A : Type _su0) (B : Type _su1) (G : Type _su2) [inst : CommMonoid.{_su2} G] [inst_1 : SMul.{_su0, _su2} A G] [inst_2 : SMul.{_su1, _su2} B G] [IsScalarTower.{_su0, _su2, _su2} A G G] [IsScalarTower.{_su1, _su2, _su2} B G G], SMulCommClass.{_su0, _su1, _su2} A B G := @_root_.SMulCommClass.of_commMonoid.{_su0, _su1, _su2}
namespace HdR
public def mapBase : HdR k A →ₗ[k] HdR K B :=
  mapTo K (IsScalarTower.toAlgHom k A B)
@[simp]
lemma mapBase_classOf (w : Ω[A⁄k]) :
    mapBase k K A B (classOf k A w) = classOf K B (KaehlerDifferential.map k K A B w) := by
  rw [mapBase, mapTo_classOf, omegaMapTo_toAlgHom]; rfl
lemma isBaseChange [h : Algebra.IsPushout k K A B] :
    IsBaseChange K (mapBase k K A B) := by
  refine IsBaseChange.of_right_exact K _ _ _ (f := (D k A).toLinearMap)
    (g := classOf k A) (f' := (D K B).toLinearMap) (g' := classOf K B)
    ?_ ?_ h.out (KaehlerDifferential.isBaseChange k K A B)
    classOf_eq_zero (classOf_surjective k A) classOf_eq_zero (classOf_surjective K B)
  · exact LinearMap.ext fun a => map_D k K A B a
  · exact LinearMap.ext fun w => mapBase_classOf k K A B w
end HdR
lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl
end Pushout
noncomputable local instance _linst_510f_rightAlgebra_3.{_su0, _su1, _su2} : {R : Type _su0} → {A : Type _su1} → {B : Type _su2} → [inst : CommSemiring.{_su0} R] → [inst_1 : Semiring.{_su1} A] → [inst_2 : Algebra.{_su0, _su1} R A] → [inst_3 : CommSemiring.{_su2} B] → [inst_4 : Algebra.{_su0, _su2} R B] → Algebra.{_su2, max _su2 _su1} B (TensorProduct.{_su0, _su1, _su2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_su0, _su1, _su2}
public instance (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _
noncomputable local instance _linst_510f_rightAlgebra_4.{_su0, _su1, _su2} : {R : Type _su0} → {A : Type _su1} → {B : Type _su2} → [inst : CommSemiring.{_su0} R] → [inst_1 : Semiring.{_su1} A] → [inst_2 : Algebra.{_su0, _su1} R A] → [inst_3 : CommSemiring.{_su2} B] → [inst_4 : Algebra.{_su0, _su2} R B] → Algebra.{_su2, max _su2 _su1} B (TensorProduct.{_su0, _su1, _su2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_su0, _su1, _su2}
lemma HdR.isBaseChange_tensor (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    IsBaseChange K (HdR.mapTo K (Algebra.TensorProduct.includeRight :
      A →ₐ[k] (K ⊗[k] A))) :=
  HdR.isBaseChange k K A _
variable (k A B) in
lemma SmoothCurve.of_etale [SmoothCurve k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B] : SmoothCurve k B := by
  let := Algebra.Smooth.comp k A B
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquivOfFormallyEtale k A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl
public instance [SmoothCurve k A] (a : A) : SmoothCurve k (Localization.Away a) :=
  SmoothCurve.of_etale k A _
public instance (k : Type*) [Field k] : SmoothCurve k (Polynomial k) where
  rankAtStalk := by
    rw [Module.rankAtStalk_eq_of_equiv (polynomialEquiv k),
      Module.rankAtStalk_self]
section Line
variable {k : Type} [Field k]
public instance (L : Line k) : SmoothCurve k L.R := by
  let : Algebra.Etale (Polynomial k) L.R :=
    Algebra.Etale.of_isLocalizationAway L.d
  exact SmoothCurve.of_etale k (Polynomial k) _
public instance {L : Line k} (A : Cover L) : SmoothCurve k A :=
  SmoothCurve.of_etale k L.R A
end Line
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open Topology Filter
namespace OAI361461.Sol
variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
section Restrict
variable {ι : R →+* L}
variable (A) in
public def restrict (q : Sol ι B) : Sol ι A := q.comp (IsScalarTower.toAlgHom R A B)
@[simp] theorem restrict_apply (q : Sol ι B) (a : A) :
    q.restrict A a = q (algebraMap _ _ a) := rfl
variable (A) in
theorem continuous_restrict [TopologicalSpace L] : Continuous (restrict A (ι := ι) (B := B)) :=
  continuous_comp _
variable (A) in
public def restrictC [TopologicalSpace L] : C(Sol ι B, Sol ι A) :=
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
public def liftAway (q : Sol ι A) (h : IsUnit (q s)) : Sol ι B :=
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
theorem range_restrict_away :
    Set.range (restrict A (ι := ι) (B := B)) = {x | IsUnit (x s)} :=
  Set.ext fun x => ⟨by rintro ⟨q,rfl⟩; exact q.restrict_isUnit s,
    fun h => ⟨x.liftAway B s h, restrict_liftAway ..⟩⟩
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
public def awayHomeo : Sol ι B ≃ₜ {x : Sol ι A | x s ≠ 0} where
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
theorem regAt_awayHomeo {k : Reg} (q : Sol ι B) :
    RegAt k (awayHomeo B s) q :=
  regAt_subtype.mpr (regAt_restrict ..)
theorem regAt_awayHomeo_symm {k : Reg} (x : {x : Sol ι A | x s ≠ 0}) :
    RegAt k (awayHomeo B s).symm x := by
  rw [← regAt_restrict_iff (Submonoid.powers s)]
  simpa only [Function.comp_def, restrict_awayHomeo_symm] using
    (regAt_subtype_val (k := k) (x := x))
theorem isOpen_away : IsOpen {x : Sol ι A | x s ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const
include s in
theorem isOpenEmbedding_restrict_away :
    IsOpenEmbedding (restrict A (ι := ι) (B := B)) :=
  (isOpen_away _).isOpenEmbedding_subtypeVal.comp (awayHomeo (ι := ι) B s).isOpenEmbedding
theorem exists_chart_away (hne : Nonempty (Sol ι B)) :
    ∃ e : Chart (Sol ι B) (Sol ι A),
      ⇑e = restrict A ∧ e.source = Set.univ ∧ e.target = {x | x s ≠ 0} := by
  let e := RegChart.ofHomeomorph (k := .hol) (awayHomeo (ι := ι) B s)
    (regAt_awayHomeo B s) (regAt_awayHomeo_symm B s)
  obtain ⟨q⟩ := hne
  refine ⟨e.trans (Chart.subtype _ ⟨_,(e q).property⟩), rfl, ?_, ?_⟩
  · erw [RegChart.trans_source, Chart.subtype_source, (isOpen_away _).interior_eq,
      Subtype.coe_preimage_self, Set.preimage_univ, Set.inter_univ]
    rfl
  · erw [RegChart.trans_target, Chart.subtype_target, (isOpen_away _).interior_eq,
      show e.target = Set.univ from rfl, Set.preimage_univ, Set.inter_univ]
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
public def restrictFiberEquiv (p : Sol ι A) :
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
public def polynomialEquiv (ι : R →+* L) : Sol ι R[X] ≃ L where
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
public def polynomialHomeo (ι : R →+* ℂ) : Sol ι R[X] ≃ₜ ℂ where
  toEquiv := polynomialEquiv ι
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (regAt_polynomialEquiv_symm (k := .hol) ι z).continuousAt
@[simp] theorem polynomialHomeo_apply (ι : R →+* ℂ) (p) : polynomialHomeo ι p = p X := rfl
@[simp] theorem polynomialHomeo_symm_apply (ι : R →+* ℂ) (z) (a : R[X]) :
    (polynomialHomeo ι).symm z a = a.eval₂ ι z := rfl
end Poly
end OAI361461.Sol
end
end
end
section
section
noncomputable section
open Polynomial TensorProduct
namespace OAI361461.Curves
public def GeoConn (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (K ⊗[k] A))
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
public structure Projection (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  t : A
  finite : (aeval (R := k) t).Finite
  L : Line k
  B : Cover L
  [alg : Algebra A B]
  [tower : IsScalarTower k A B]
  t_map : algebraMap A B t = B.t
  away : IsLocalization.Away (aeval t L.d) B
  good : L.d.eval 0 ≠ 0
  one : L.d.eval 1 = 0
  neg_one : L.d.eval (-1) = 0
public noncomputable instance _inst_2ecc_alg_1 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI361461.Curves.Projection k A) → Algebra.{0, 0} A self.B.carrier := @_root_.OAI361461.Curves.Projection.alg
public noncomputable instance _inst_2ecc_tower_2 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI361461.Curves.Projection k A), IsScalarTower.{0, 0, 0} k A self.B.carrier := @_root_.OAI361461.Curves.Projection.tower
namespace Projection
variable (P : Projection k A)
public def s : A := aeval P.t P.L.d
public instance : IsLocalization.Away P.s P.B := P.away
variable {K : Type} [Field K] {ι : k →+* K}
public def z (x : Sol ι A) := x P.t
@[simp]
lemma z_restrict (y : Sol ι P.B) :
    P.z (y.restrict A) = P.B.z y := by
  rw [z, Sol.restrict_apply, P.t_map]; rfl
lemma apply_s (x : Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x) := by
  let := ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl
lemma ne_zero_of_z {x : Sol ι A} (h : P.z x = 0) : x P.s ≠ 0 := by
  rw [P.apply_s, h, ← map_zero ι, eval₂_at_apply]
  exact ι.injective.ne P.good
section
variable [Algebra k[X] A] [IsScalarTower k k[X] A]
private lemma z_eq (h : algebraMap k[X] A X = P.t) :
    P.z (ι := ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X] := by
  funext x
  simp only [z, Function.comp_apply, Sol.polynomialEquiv_apply, Sol.restrict_apply, h]
end
lemma finite_fiber (a : K) : {x : Sol ι A | P.z x = a}.Finite := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  simp_rw [P.z_eq (aeval_X ..), Function.comp_apply, ← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..
variable (σ : k →+* ℂ)
lemma isProperMap : IsProperMap (P.z (ι := σ)) := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  rw [P.z_eq (aeval_X ..)]
  exact (Sol.polynomialHomeo σ).isProperMap.comp (Sol.isProperMap_restrict _)
lemma mem_poles (x : Sol σ A) : P.z x ∈ P.L.poles σ ↔ x P.s = 0 := by
  rw [P.apply_s, P.L.mem_poles]
lemma range_restrict :
    Set.range (Sol.restrict A (ι := σ) (B := P.B)) = P.z ⁻¹' U (P.L.poles σ) := by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]
lemma finite_compl :
    (Set.range (Sol.restrict A (ι := σ) (B := P.B)))ᶜ.Finite := by
  rw [P.range_restrict, ← Set.preimage_compl, U, compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z
lemma one_mem_poles : 1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, eval₂_at_apply, P.one, map_zero]
lemma neg_one_mem_poles : -1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, ← map_neg, eval₂_at_apply, P.neg_one, map_zero]
lemma two_le_poles : 2 ≤ (P.L.poles σ).card :=
  Finset.one_lt_card.mpr ⟨_,P.one_mem_poles σ,_,P.neg_one_mem_poles σ,by norm_num⟩
end Projection
public class Shrinking : Prop where
  projection (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal
  inside (k : Type) {A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (p : Ideal A) [p.IsPrime] (x : A) (hx : x ∉ p) :
    ∃ (L : Line k) (B : Cover L) (_ : Algebra A B) (s : A),
      IsScalarTower k A B ∧ IsLocalization.Away s B ∧ x ∣ s ∧ s ∉ p
lemma Shrinking.rational [Shrinking] [CharZero k] [SmoothCurve k A]
    (S : Finset (Sol (RingHom.id k) A)) :
    ∃ P : Projection k A, ∀ x ∈ S, P.z x = 0 := by
  classical
  let m (x : Sol (RingHom.id k) A) : MaximalSpectrum A :=
    ⟨RingHom.ker x, RingHom.ker_isMaximal_of_surjective x fun a => ⟨_, x.commutes a⟩⟩
  obtain ⟨P,h⟩ := Shrinking.projection k A (S.image m)
  exact ⟨P,fun x hx => h (m x) (Finset.mem_image_of_mem m hx)⟩
open Analytic Topology
public class CurveTopo : Prop where
  chart {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} (x : Sol σ A) :
    ∃ e : Chart (Sol σ A) ℂ, x ∈ e.source
  loc {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    LocallyPathConnectedSpace (Sol σ A)
  finite {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} {X : Type} [TopologicalSpace X]
      (f : C(X, Sol σ A)) (hf : IsOpenEmbedding f) (hfin : (Set.range f)ᶜ.Finite) :
    DenseRange f ∧ (ConnectedSpace X ↔ ConnectedSpace (Sol σ A)) ∧
    ∀ x y : X, Function.Surjective (fun p : πpath x y => p.map f)
public class CurveConn : Prop where
  iff_connected {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    GeoConn k A ↔ ConnectedSpace (Sol σ A)
variable [SmoothCurve k A]
lemma GeoConn.connected [CurveConn] (h : GeoConn k A) (σ : k →+* ℂ) :
    ConnectedSpace (Sol σ A) :=
  (CurveConn.iff_connected A σ).mp h
lemma GeoConn.pathConnected [CurveConn] [CurveTopo] (h : GeoConn k A) (σ : k →+* ℂ) :
    PathConnectedSpace (Sol σ A) := by
  have := CurveTopo.loc A σ
  exact pathConnectedSpace_iff_connectedSpace.mpr (h.connected σ)
namespace Projection
variable [CurveTopo] (P : Projection k A) (σ : k →+* ℂ)
lemma denseRange : DenseRange (Sol.restrict A (B := P.B) (ι := σ)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).1
lemma connected_iff : ConnectedSpace (Sol σ P.B) ↔ ConnectedSpace (Sol σ A) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.1
lemma surjective_path (x y : Sol σ P.B) :
    Function.Surjective (fun p : πpath x y => p.map (Sol.restrictC A)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.2 x y
include σ in
lemma geoConn_iff [CurveConn] : GeoConn k P.B ↔ GeoConn k A := by
  rw [CurveConn.iff_connected _ σ, CurveConn.iff_connected A σ, P.connected_iff]
end Projection
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAI361461.Curves
open Analytic
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}
public def regularWord (γ : πpath x y) (w : List Ω[A⁄k]) : ℂ :=
  iteratedIntegral γ (w.map (oneForm ι))
lemma analyticCurve [CurveTopo] [SmoothCurve k A] : IsAnalyticCurve (Sol ι A) :=
  ⟨CurveTopo.chart⟩
namespace regularWord
variable [IsAnalyticCurve (Sol ι A)]
@[simp]
lemma nil (γ : πpath x y) : regularWord γ [] = 1 :=
  iteratedIntegral_nil γ
lemma single_trans {z : Sol ι A} (γ : πpath x y) (δ : πpath y z) (w) :
    regularWord (γ.trans δ) [w] = regularWord γ [w] + regularWord δ [w] :=
  Curves.single_trans γ δ _
@[simp]
lemma single_d (γ : πpath x y) (a : A) :
    regularWord γ [D k A a] = y a - x a := by
  rw [regularWord, List.map_cons, List.map_nil, oneForm_D, Curves.single_d]
public def slot (γ : πpath x y) (u v : List Ω[A⁄k]) :
    Ω[A⁄k] →ₛₗ[ι] ℂ :=
  (iteratedSlot γ (u.map (oneForm ι)) (v.map (oneForm ι))).comp (oneForm ι)
@[simp]
lemma slot_apply (γ : πpath x y) (u v : List Ω[A⁄k]) (w) :
    slot γ u v w = regularWord γ (u ++ w :: v) := by
  rw [regularWord, List.map_append]
  rfl
lemma add (γ : πpath x y) (u : List Ω[A⁄k]) (s t : Ω[A⁄k]) (v : List Ω[A⁄k]) :
    regularWord γ (u ++ (s+t) :: v) =
    regularWord γ (u ++ s :: v) + regularWord γ (u ++ t :: v) := by
  simp only [← slot_apply, map_add]
lemma smul (γ : πpath x y) (u : List Ω[A⁄k]) (a : k) (s : Ω[A⁄k]) (v : List Ω[A⁄k]) :
    regularWord γ (u ++ (a • s) :: v) =
    ι a * regularWord γ (u ++ s :: v) := by
  simp only [← slot_apply, map_smulₛₗ, smul_eq_mul]
section
variable {K B : Type} [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]
  {σ : K →+* ℂ} [IsAnalyticCurve (Sol σ B)] {y z : Sol σ B}
lemma mapTo (γ : πpath y z) (f : A →ₐ[k] B) (g : C(Sol σ B, Sol ι A))
    (h : ∀ p a, g p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map g) w = regularWord γ (w.map (omegaMapTo K f)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : SMulCommClass K A B := .of_commMonoid ..
  have hg (p) : HolAt g p := by
    refine Sol.regAt_iff.mpr (.of_forall fun q a => ?_)
    simp_rw [h]
    exact Sol.regAt_apply ..
  rw [regularWord, regularWord, iteratedIntegral_map γ g hg,
    List.map_map, List.map_map]
  congr 2
  funext v
  exact (oneForm_map ι σ g hg h v).symm
end
section
variable {B : Type} [CommRing B] [Algebra k B]
  [IsAnalyticCurve (Sol ι B)] {y z : Sol ι B}
lemma comp (γ : πpath y z) (f : A →ₐ[k] B) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, Sol.continuous_comp f⟩) w =
    regularWord γ (w.map (omegaMap f)) :=
  mapTo γ f _ (fun _ _ => rfl) w
lemma restrict [Algebra A B] [IsScalarTower k A B] (γ : πpath y z) (w : List Ω[A⁄k]) :
    regularWord (γ.map (Sol.restrictC A)) w =
    regularWord γ (w.map (omegaMap (IsScalarTower.toAlgHom k A B))) :=
  comp γ _ w
end
omit [IsAnalyticCurve (Sol ι A)] in
@[simp] lemma cast (γ : πpath x y) {x' y'} (hx : x' = x) (hy : y' = y) (w) :
    regularWord (γ.cast hx hy) w = regularWord γ w := by subst_vars; simp
end regularWord
section LoopChar
variable {X : Type*} [TopologicalSpace X]
public def loopChars (x : X) : Submodule ℂ (πpath x x → ℂ) where
  carrier := {f | ∀ p q, f (p.trans q) = f p + f q}
  zero_mem' := by simp
  add_mem' := fun hf hg p q => by simp only [Pi.add_apply, hf p q, hg p q]; abel
  smul_mem' := fun a f hf p q => by simp only [Pi.smul_apply, hf p q, smul_add]
public def LoopChar (x : X) : Type _ := loopChars x
deriving AddCommGroup, Module ℂ
namespace LoopChar
variable {x : X}
public instance : FunLike (LoopChar x) (πpath x x) ℂ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
public def mk (f : πpath x x → ℂ) (h : ∀ p q, f (p.trans q) = f p + f q) : LoopChar x := ⟨f,h⟩
lemma ext {f g : LoopChar x} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h
@[simp] lemma mk_apply (f : πpath x x → ℂ) (h) (p) : mk f h p = f p := rfl
@[simp] lemma trans (f : LoopChar x) (p q) : f (p.trans q) = f p + f q := f.2 p q
@[simp] lemma refl (f : LoopChar x) : f (.refl x) = 0 := by
  simpa only [Path.Homotopic.Quotient.refl_trans, left_eq_add] using f.trans (.refl x) (.refl x)
@[simp] lemma zero_apply (p) : (0 : LoopChar x) p = 0 := rfl
@[simp] lemma add_apply (f g : LoopChar x) (p) : (f+g) p = f p + g p := rfl
@[simp] lemma sub_apply (f g : LoopChar x) (p) : (f-g) p = f p - g p := rfl
@[simp] lemma smul_apply (a : ℂ) (f : LoopChar x) (p) : (a • f) p = a * f p := rfl
public def eval (p : πpath x x) : LoopChar x →ₗ[ℂ] ℂ where
  toFun f := f p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] lemma eval_apply (p : πpath x x) (f) : eval p f = f p := rfl
variable {Y : Type*} [TopologicalSpace Y]
public def pull (g : C(X,Y)) (f : LoopChar (g x)) : LoopChar x :=
  mk (fun p => f (p.map g)) <| by
    rintro ⟨p⟩ ⟨q⟩
    rw [← f.trans]
    exact congrArg (fun r => f (.mk r)) (p.map_trans q g.continuous)
@[simp] lemma pull_apply (g : C(X,Y)) (f : LoopChar (g x)) (p) : pull g f p = f (p.map g) := rfl
end LoopChar
end LoopChar
namespace HdR
variable [IsAnalyticCurve (Sol ι A)]
public def formIntegral (x : Sol ι A) : Ω[A⁄k] →ₛₗ[ι] LoopChar x where
  toFun w := .mk (fun γ => regularWord γ [w]) (fun p q => regularWord.single_trans p q w)
  map_add' s t := LoopChar.ext fun γ => regularWord.add γ [] s t []
  map_smul' a s := LoopChar.ext fun γ => regularWord.smul γ [] a s []
@[simp] lemma formIntegral_apply (x : Sol ι A) (w γ) :
    formIntegral x w γ = regularWord γ [w] := rfl
public def integral (x : Sol ι A) : HdR k A →ₛₗ[ι] LoopChar x :=
  Submodule.liftQ _ (formIntegral x) <| by
    rintro _ ⟨a,rfl⟩
    change formIntegral x (D k A a) = 0
    apply LoopChar.ext; intro _; simp
@[simp] lemma integral_classOf (x : Sol ι A) (w γ) :
    integral x (classOf k A w) γ = regularWord γ [w] := rfl
end HdR
public class Perfect : Prop where
  equiv_exists {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      [Algebra k ℂ] [ConnectedSpace (Sol (algebraMap k ℂ) A)] (x : Sol (algebraMap k ℂ) A) :
    ∃ e : ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ, e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w]
public class PerfectCover : Prop where
  bijective {L : Line ℂ} (B : Cover L)
      [IsAnalyticCurve (Sol (RingHom.id ℂ) B)]
      [ConnectedSpace (Sol (RingHom.id ℂ) B)]
      (x : Sol (RingHom.id ℂ) B) :
    Function.Bijective (HdR.integral x)
theorem classOf_inj [Perfect] [SmoothCurve k A] [ConnectedSpace (Sol ι A)]
    (x : Sol ι A) (s t : Ω[A⁄k])
    (h : ∀ γ : πpath x x, regularWord γ [s] = regularWord γ [t]) :
    classOf k A s = classOf k A t := by
  let := ι.toAlgebra
  obtain ⟨e,he⟩ := Perfect.equiv_exists x
  apply Module.Flat.tensorProduct_mk_injective k _ ℂ
  change 1 ⊗ₜ[k] _ = 1 ⊗ₜ[k] _
  apply e.injective
  exact LoopChar.ext fun γ => (he s γ).trans ((h γ).trans (he t γ).symm)
theorem Projection.injective_dR [CurveTopo] [Perfect] [SmoothCurve k A]
    (P : Projection k A) (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Function.Injective (HdR.map (IsScalarTower.toAlgHom k A P.B)) := by
  intro s t h
  obtain ⟨s,rfl⟩ := classOf_surjective _ _ s
  obtain ⟨t,rfl⟩ := classOf_surjective _ _ t
  rw [HdR.map_classOf, HdR.map_classOf] at h
  have : IsAnalyticCurve (Sol ι A) := analyticCurve
  have : IsAnalyticCurve (Sol ι P.B) := analyticCurve
  have := (P.connected_iff ι).mpr inferInstance
  obtain ⟨y⟩ := (inferInstance : Nonempty (Sol ι P.B))
  refine classOf_inj ((Sol.restrictC A) y) s t fun γ => ?_
  obtain ⟨γ,rfl⟩ := P.surjective_path ι y y γ
  rw [regularWord.restrict, regularWord.restrict]
  exact congrArg (fun w => HdR.integral y w γ) h
lemma cast_map_map_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) {x y : X} (γ : πpath x y) :
    ((γ.map ⟨_,e.symm.continuous⟩).map ⟨_,e.continuous⟩).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm = γ := by
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext <| funext fun t =>
    e.apply_symm_apply (p t))
lemma regularWord.homeo {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {σ : K →+* ℂ} [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol σ B)]
    (γ : πpath x y) (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (h : ∀ p a, e p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, e.symm.continuous⟩) (w.map (omegaMapTo K f)) =
      regularWord γ w := by
  rw [← regularWord.mapTo _ f ⟨_,e.continuous⟩ h, ← regularWord.cast _
    (show x = _ from (e.apply_symm_apply x).symm)
    (show y = _ from (e.apply_symm_apply y).symm), cast_map_map_symm]
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
public class FreeCurve : Prop where
  exists_basis {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis (Sol ι A) α)
section
variable {C : Type*} [TopologicalSpace C]
public def LoopChar.hom {x : C} (f : LoopChar x) :
    FundamentalGroup C x →* Multiplicative ℂ where
  toFun p := Multiplicative.ofAdd (f p)
  map_one' := congrArg Multiplicative.ofAdd f.refl
  map_mul' p q := congrArg Multiplicative.ofAdd ((f.trans q p).trans (add_comm ..))
namespace PathBasis
variable {α : Type*} (b : PathBasis C α)
theorem char_ext {x : C} {f g : LoopChar x}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  have he : f.hom = g.hom := b.hom_ext (fun i => congrArg Multiplicative.ofAdd (h i))
  exact LoopChar.ext fun p => congrArg Multiplicative.toAdd (DFunLike.congr_fun he p)
public def equivLoopChar (x : C) : LoopChar x ≃ₗ[ℂ] (α → ℂ) where
  toFun f i := f (b.gen x i)
  invFun u :=
    LoopChar.mk
      (fun p => (FreeGroup.lift (fun i => Multiplicative.ofAdd (u i))
        (b.equiv p)).toAdd)
      (by simp [add_comm])
  left_inv f := b.char_ext (by simp)
  right_inv u := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem equivLoopChar_apply (x : C) (f : LoopChar x) (i : α) :
    b.equivLoopChar x f i = f (b.gen x i) := rfl
@[simp] theorem equivLoopChar_symm_gen (x : C) (u : α → ℂ) (i : α) :
    (b.equivLoopChar x).symm u (b.gen x i) = u i :=
  congrFun ((b.equivLoopChar x).apply_symm_apply u) i
include b in
theorem finite_loopChar [Finite α] (x : C) : Module.Finite ℂ (LoopChar x) :=
  Module.Finite.equiv (b.equivLoopChar x).symm
include b in
theorem finrank_loopChar [Finite α] (x : C) :
    Module.finrank ℂ (LoopChar x) = Nat.card α := by
  let := Fintype.ofFinite α
  rw [(b.equivLoopChar x).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
public def indexEquiv {β : Type*} [Nonempty C] (b' : PathBasis C β) : α ≃ β :=
  let x := Classical.ofNonempty (α := C)
  Equiv.ofFreeGroupEquiv ((b.loops x).symm.trans (b'.loops x))
end PathBasis
end
public class FreeCover : Prop where
  basis_card {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
      [ConnectedSpace (A.Pt ι)] :
    ∃ β : Type, Finite β ∧ Nonempty (PathBasis (A.Pt ι) β) ∧
      0 < A.deg ∧ Nat.card β + A.deg = 1 + A.deg * (L.poles ι).card
namespace PathBasis
section
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : k →+* ℂ}
  [ConnectedSpace (A.Pt ι)] [FreeCover] {α : Type*} (b : PathBasis (A.Pt ι) α)
include b
theorem card_cover :
    Nat.card α + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨β, _, ⟨b'⟩, _, he⟩ := FreeCover.basis_card A ι
  rwa [Nat.card_congr (b.indexEquiv b')]
theorem card_poles_le : (L.poles ι).card ≤ Nat.card α := by
  obtain ⟨β,_,_,hd,_⟩ := FreeCover.basis_card A ι
  have he := b.card_cover
  cases hc : (L.poles ι).card with
  | zero => exact Nat.zero_le _
  | succ c =>
    rw [hc, Nat.mul_succ] at he
    have : c ≤ A.deg * c := Nat.le_mul_of_pos_left _ hd
    omega
end
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} [ConnectedSpace (Sol ι A)] {α β : Type*}
    (b : PathBasis (Sol ι A) α)
include b in
theorem finite_index [FreeCurve] : Finite α := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  exact Finite.of_equiv β (b.indexEquiv b').symm
variable [Perfect]
include b in
theorem finrank_hdR [Finite α] :
    Module.finrank k (HdR k A) = Nat.card α := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  calc
    _ = Module.finrank ℂ (LoopChar x) :=
      (Module.finrank_baseChange (R := ℂ)).symm.trans e.finrank_eq
    _ = _ := b.finrank_loopChar x
include b in
theorem indices_equiv [Finite α] (c : Module.Basis β k (HdR k A)) : Nonempty (α ≃ β) := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  exact ⟨(Module.Basis.ofEquivFun (b.equivLoopChar x)).indexEquiv ((c.baseChange ℂ).map e)⟩
variable [FreeCurve]
variable (ι)
theorem nonempty_of_basis (c : Module.Basis α k (HdR k A)) :
    Nonempty (PathBasis (Sol ι A) α) := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  obtain ⟨e⟩ := b'.indices_equiv c
  exact ⟨b'.reindex e⟩
include ι in
theorem finite_hdR : Module.Finite k (HdR k A) := by
  let c := Module.Free.chooseBasis k (HdR k A)
  obtain ⟨b'⟩ := nonempty_of_basis ι c
  have := b'.finite_index
  exact Module.Finite.of_basis c
theorem nonempty_finrank :
    Nonempty (PathBasis (Sol ι A) (Fin (Module.finrank k (HdR k A)))) := by
  have := finite_hdR (A := A) ι
  exact nonempty_of_basis ι (Module.finBasis ..)
end PathBasis
theorem FreeCover.loopChar [FreeCover] {k : Type} [Field k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) [ConnectedSpace (A.Pt ι)] (x : A.Pt ι) :
    Module.Finite ℂ (LoopChar x) ∧
      Module.finrank ℂ (LoopChar x) + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨α, _, ⟨b⟩, _, he⟩ := FreeCover.basis_card A ι
  exact ⟨b.finite_loopChar x, by rwa [b.finrank_loopChar x]⟩
public def PositiveAround {s : Set ℂ} (a : ℂ) {x : s} (γ : πpath x x) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (u : ℂ) (y : s) (p : πpath x y) (q : Path y y),
    u ≠ 0 ∧ ‖u‖ < ε ∧
    (∀ t, (q t : ℂ) = a + u * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) ∧
    γ = (p.trans (.mk q)).trans p.symm
public class FreeLine : Prop where
  positive {α : Type} [Finite α] (s : Set ℂ) (p : α ↪ ℂ)
    (hs : s = (Set.range p)ᶜ) :
    ∃ b : PathBasis s α, ∀ (x : s) (i : α), PositiveAround (p i) (b.gen x i)
theorem FreeLine.basis_U [FreeLine] (S : Finset ℂ) :
    Nonempty (PathBasis (U S) S) := by
  obtain ⟨b,_⟩ := FreeLine.positive (U S) (Function.Embedding.subtype fun x => x ∈ S)
    (by simp [U])
  exact ⟨b⟩
end OAI361461.Curves
end
end
end

namespace OMA.R_mo_361461_R2

open OMA.S_mo_361461

private lemma above_one {x : ℕ} (hx : 0 < x) (hn : ¬ IsPerfectPower x) : 1 < x := by
  have h : x ≠ 1 := fun e => hn ⟨1, 2, le_rfl, by simp [e]⟩
  omega

/-- Clear the rational denominator while keeping both exponents natural. -/
lemma nat_ratio {z : ℝ} (hz : 0 < z) (h : ¬ Irrational z) :
    ∃ m n : ℕ, n ≠ 0 ∧ z = (m : ℝ) / n := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  refine ⟨q.num.natAbs, q.den, q.den_ne_zero, ?_⟩
  rw [← abs_of_pos hz, hq, Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ q.den by positivity)]

private lemma independent_pair (a b : ℝ) (hb : b ≠ 0) (h : Irrational (a / b)) :
    LinearIndependent ℚ ![(a : ℂ), (b : ℂ)] := by
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · change (b : ℂ) ≠ 0
    exact_mod_cast hb
  · intro q e
    change q • (b : ℂ) = (a : ℂ) at e
    rw [Rat.smul_def] at e
    have f : (q : ℝ) * b = a := by exact_mod_cast e
    exact h ⟨q, (eq_div_iff hb).mpr f⟩

private lemma primitive :
  ∀ x y : ℕ, 1 < x → 1 < y → ¬ IsPerfectPower x → ¬ IsPerfectPower y →
    x ≠ y → Irrational (Real.log x / Real.log y) := by
  intro x y hx hy nx ny ne
  have px : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have py : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  by_contra hr
  obtain ⟨m, n, hn, he⟩ := nat_ratio (div_pos px py) hr
  have cross := (div_eq_div_iff py.ne' (Nat.cast_ne_zero.mpr hn)).mp he
  rw [mul_comm (Real.log x)] at cross
  have powers : x ^ n = y ^ m := by
    have h := congrArg Real.exp cross
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
    exact_mod_cast h
  obtain ⟨b, ex, ey⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hn) powers
  have base : ∀ u k : ℕ, 1 < u → ¬ IsPerfectPower u → u = b ^ k → u = b := by
    intro u k hu nu e
    have hsmall : ¬ 2 ≤ k := fun hk => nu ⟨b, k, hk, e.symm⟩
    have hzero : k ≠ 0 := by
      intro h
      rw [h, pow_zero] at e
      omega
    rw [show k = 1 by omega, pow_one] at e
    exact e
  exact ne ((base x _ hx nx ex).trans (base y _ hy ny ey).symm)

open OAI361461
open OAI361461.Curves OAI361461.Exponential

private lemma log_mem {n : ℕ} (hn : 0 < n) : (Real.log n : ℂ) ∈ logSpace := by
  rw [mem_logSpace, ← Complex.ofReal_exp, Real.exp_log (by positivity), Complex.ofReal_natCast]
  exact (show IsAlgebraic ℚ (n : ℂ) from isAlgebraic_natCast n).isIntegral

def H1 : Prop := Kummer.Obstruction →
  ∀ a b c d : ℂ, a ∈ logSpace → b ∈ logSpace → c ∈ logSpace → d ∈ logSpace →
    LinearIndependent ℚ ![a,c] → LinearIndependent ℚ ![b,c] →
    ∀ q : ℚ, a * b ≠ (q : ℂ) * (c * d)
def H2 : Prop := CurveTopo ∧ Shrinking ∧ FreeLine
def H3 : Prop := CurveTopo → Shrinking → FreeLine → Kummer.Obstruction

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_361461.main := by
  intro bilinear curves kummer a b c d ha hb hc hd na nb nc nd hsets
  have a1 := above_one ha na
  have b1 := above_one hb nb
  have c1 := above_one hc nc
  have d1 := above_one hd nd
  have pa : 0 < Real.log a := Real.log_pos (by exact_mod_cast a1)
  have pb : 0 < Real.log b := Real.log_pos (by exact_mod_cast b1)
  have pc : 0 < Real.log c := Real.log_pos (by exact_mod_cast c1)
  have pd : 0 < Real.log d := Real.log_pos (by exact_mod_cast d1)
  by_cases ac : a = c
  · subst a
    rw [mul_div_mul_left _ _ pc.ne']
    exact primitive b d b1 d1 nb nd (fun e => hsets (by rw [e]))
  by_cases bc : b = c
  · subst b
    rw [mul_comm (Real.log a), mul_div_mul_left _ _ pc.ne']
    exact primitive a d a1 d1 na nd (fun e => hsets (by rw [e, Finset.pair_comm]))
  by_contra hr
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hr
  have h := (div_eq_iff (mul_pos pc pd).ne').mp hq
  apply bilinear (kummer curves.1 curves.2.1 curves.2.2) _ _ _ _
    (log_mem ha) (log_mem hb) (log_mem hc) (log_mem hd)
    (independent_pair _ _ pc.ne' (primitive a c a1 c1 na nc ac))
    (independent_pair _ _ pc.ne' (primitive b c b1 c1 nb nc bc)) q
  exact_mod_cast h

end OMA.R_mo_361461_R2
